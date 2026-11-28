open BinNums
open Clight
open Cop
open Camlcoq

type fallback_reason =
  | UnknownPointerOrigin
  | AddressEscapes
  | UnknownCall
  | CrossTypeCast
  | UnsupportedOffset
  | PossibleAlias
  | UnsupportedElementType
  | InvalidArraySize
  | CallReceivesAllocation
  | RangeUnknown
  | RangeInsufficient

type call_effect =
  | NoAccessToAllocation
  | ReadOnlyAccess
  | MayWrite
  | MayEscape
  | UnknownEffect

type parameter_representation =
  | RuntimePtr
  | NativeReadOnlySlice
  | UnknownRepresentation

type access_decision =
  | NativeArrayAccess of {
      decision_function: AST.ident;
      decision_allocation: AST.ident;
    }
  | NativeReadOnlySliceAccess of {
      decision_function: AST.ident;
      decision_parameter: AST.ident;
      decision_element_type: Ctypes.coq_type;
      decision_offset: int64;
      decision_required_range: int64 * int64;
    }
  | NativeReadOnlySliceCall of {
      decision_caller: AST.ident;
      decision_callee: AST.ident;
      decision_parameter_index: int;
      decision_allocation: AST.ident;
      decision_base_offset: int64;
      decision_required_range: int64 * int64;
    }
  | RuntimeFallback of fallback_reason

type summary = {
  total_arrays: int;
  static_direct_arrays: int;
  dynamic_arrays: int;
  static_accesses: int;
  reasons: (fallback_reason * int) list;
  call_effects: (call_effect * int) list;
}

type candidate = {
  function_id: AST.ident;
  array_id: AST.ident;
  mutable reason: fallback_reason option;
  mutable accesses: int;
  mutable no_access_calls: int;
  mutable read_only_calls: int;
  mutable may_write_calls: int;
  mutable may_escape_calls: int;
  mutable unknown_effect_calls: int;
  mutable indirectly_reachable: bool;
  element_type: Ctypes.coq_type option;
  array_length: int64 option;
  mutable hard_fallback: bool;
  mutable address_calls: int;
  mutable native_calls: int;
}

let candidates : ((AST.ident * AST.ident), candidate) Hashtbl.t = Hashtbl.create 97
let function_effects : (AST.ident, call_effect list) Hashtbl.t = Hashtbl.create 97
let function_params : (AST.ident, (AST.ident * Ctypes.coq_type) list) Hashtbl.t = Hashtbl.create 97
let native_params : ((AST.ident * AST.ident), unit) Hashtbl.t = Hashtbl.create 31
let native_param_positions : ((AST.ident * int), unit) Hashtbl.t = Hashtbl.create 31
let native_functions : (AST.ident, unit) Hashtbl.t = Hashtbl.create 31
let native_allocations : ((AST.ident * AST.ident), unit) Hashtbl.t = Hashtbl.create 31
let required_ranges : ((AST.ident * AST.ident), (int64 * int64)) Hashtbl.t = Hashtbl.create 31
let native_access_decisions : ((AST.ident * AST.ident * int64), access_decision) Hashtbl.t = Hashtbl.create 97
let native_call_decisions : ((AST.ident * AST.ident * int * AST.ident * int64), access_decision) Hashtbl.t = Hashtbl.create 97
let active_function : AST.ident option ref = ref None

type call_site = {
  caller: AST.ident;
  callee: AST.ident;
  args: Clight.expr list;
}

let call_sites : call_site list ref = ref []
let function_address_taken : (AST.ident, unit) Hashtbl.t = Hashtbl.create 31
let range_unknown_fallbacks = ref 0
let range_insufficient_calls = ref 0

let reset () =
  Hashtbl.clear candidates;
  Hashtbl.clear function_effects;
  Hashtbl.clear function_params;
  Hashtbl.clear native_params;
  Hashtbl.clear native_param_positions;
  Hashtbl.clear native_functions;
  Hashtbl.clear native_allocations;
  Hashtbl.clear required_ranges;
  Hashtbl.clear native_access_decisions;
  Hashtbl.clear native_call_decisions;
  Hashtbl.clear function_address_taken;
  call_sites := [];
  range_unknown_fallbacks := 0;
  range_insufficient_calls := 0;
  active_function := None

let string_of_reason = function
  | UnknownPointerOrigin -> "UnknownPointerOrigin"
  | AddressEscapes -> "AddressEscapes"
  | UnknownCall -> "UnknownCall"
  | CrossTypeCast -> "CrossTypeCast"
  | UnsupportedOffset -> "UnsupportedOffset"
  | PossibleAlias -> "PossibleAlias"
  | UnsupportedElementType -> "UnsupportedElementType"
  | InvalidArraySize -> "InvalidArraySize"
  | CallReceivesAllocation -> "CallReceivesAllocation"
  | RangeUnknown -> "RangeUnknown"
  | RangeInsufficient -> "RangeInsufficient"

let string_of_call_effect = function
  | NoAccessToAllocation -> "NoAccessToAllocation"
  | ReadOnlyAccess -> "ReadOnlyAccess"
  | MayWrite -> "MayWrite"
  | MayEscape -> "MayEscape"
  | UnknownEffect -> "UnknownEffect"

let is_primitive = function
  | Ctypes.Tint (_, _, attr)
  | Ctypes.Tlong (_, attr)
  | Ctypes.Tfloat (_, attr) -> not attr.Ctypes.attr_volatile
  | _ -> false

let valid_size = function
  | Z0 | Zpos _ -> true
  | Zneg _ -> false

let exact_int64 value =
  let converted = Z.to_int64 value in
  if Z.compare value (Z.of_sint64 converted) = 0 then Some converted else None

let add_candidate function_id (array_id, ty) =
  match ty with
  | Ctypes.Tarray (elem, size, attr) ->
      let array_length = exact_int64 size in
      let initial_reason =
        if not (valid_size size) || array_length = None then Some InvalidArraySize
        else if attr.Ctypes.attr_volatile || not (is_primitive elem)
        then Some UnsupportedElementType
        else None
      in
      Hashtbl.replace candidates (function_id, array_id)
        { function_id; array_id; reason = initial_reason; accesses = 0;
          no_access_calls = 0; read_only_calls = 0; may_write_calls = 0;
          may_escape_calls = 0; unknown_effect_calls = 0;
          indirectly_reachable = false; element_type = Some elem;
          array_length;
          hard_fallback = initial_reason <> None; address_calls = 0;
          native_calls = 0 }
  | _ -> ()

let find_active_candidate id =
  match !active_function with
  | Some function_id -> Hashtbl.find_opt candidates (function_id, id)
  | None -> None

let mark id reason =
  match find_active_candidate id with
  | Some candidate ->
      if candidate.reason = None then candidate.reason <- Some reason;
      (match reason with
       | CallReceivesAllocation -> ()
       | UnknownPointerOrigin | AddressEscapes | UnknownCall | CrossTypeCast
       | UnsupportedOffset | PossibleAlias | UnsupportedElementType
       | InvalidArraySize | RangeUnknown | RangeInsufficient -> candidate.hard_fallback <- true);
      (match reason with
       | AddressEscapes | UnsupportedOffset | PossibleAlias | CrossTypeCast
       | UnknownCall -> candidate.indirectly_reachable <- true
       | UnknownPointerOrigin | UnsupportedElementType | InvalidArraySize
       | CallReceivesAllocation | RangeUnknown | RangeInsufficient -> ())
  | _ -> ()

let record_access id =
  match find_active_candidate id with
  | Some candidate -> candidate.accesses <- candidate.accesses + 1
  | None -> ()

let rec candidate_id = function
  | Evar (id, _) when find_active_candidate id <> None -> Some id
  | Eaddrof (e, _) -> candidate_id e
  | _ -> None

let rec mark_arrays reason = function
  | Evar (id, _) when find_active_candidate id <> None -> mark id reason
  | Ederef (e, _) | Eaddrof (e, _) | Eunop (_, e, _) | Ecast (e, _) ->
      mark_arrays reason e
  | Ebinop (_, e1, e2, _) ->
      mark_arrays reason e1;
      mark_arrays reason e2
  | Efield (e, _, _) -> mark_arrays reason e
  | Econst_int _ | Econst_float _ | Econst_single _ | Econst_long _
  | Evar _ | Etempvar _ | Esizeof _ | Ealignof _ -> ()

let rec contains_candidate id = function
  | Evar (other, _) -> id = other
  | Ederef (e, _) | Eaddrof (e, _) | Eunop (_, e, _) | Ecast (e, _)
  | Efield (e, _, _) -> contains_candidate id e
  | Ebinop (_, e1, e2, _) ->
      contains_candidate id e1 || contains_candidate id e2
  | Econst_int _ | Econst_float _ | Econst_single _ | Econst_long _
  | Etempvar _ | Esizeof _ | Ealignof _ -> false

let pointer_valued e =
  match Clight.typeof e with
  | Ctypes.Tpointer _ | Ctypes.Tarray _ -> true
  | _ -> false

let effect_rank = function
  | NoAccessToAllocation -> 0
  | ReadOnlyAccess -> 1
  | MayWrite -> 2
  | MayEscape -> 3
  | UnknownEffect -> 4

let join_effect left right =
  if effect_rank left >= effect_rank right then left else right

let rec expression_mentions id = function
  | Evar (other, _) | Etempvar (other, _) -> id = other
  | Ederef (e, _) | Eaddrof (e, _) | Eunop (_, e, _) | Ecast (e, _)
  | Efield (e, _, _) -> expression_mentions id e
  | Ebinop (_, e1, e2, _) ->
      expression_mentions id e1 || expression_mentions id e2
  | Econst_int _ | Econst_float _ | Econst_single _ | Econst_long _
  | Esizeof _ | Ealignof _ -> false

(* Shared by the Clight analysis and the Rustlight printer.  Keeping integer
   interpretation and overflow behavior here prevents the two stages from
   silently assigning different mathematical offsets to the same constant. *)
let canonical_int32 signed value =
  exact_int64
    (if signed then Integers.Int.signed value else Integers.Int.unsigned value)

let canonical_int64 signed value =
  exact_int64
    (if signed then Integers.Int64.signed value else Integers.Int64.unsigned value)

(* Recognize only integer constants whose mathematical value fits in int64.
   Pointer offsets are measured in elements: Clight's pointer arithmetic has
   already accounted for the pointed-to type, so no byte scaling belongs here. *)
let constant_int64 = function
  | Econst_int (n, ty) ->
      canonical_int32
        (match ty with Ctypes.Tint (_, Ctypes.Unsigned, _) -> false | _ -> true)
        n
  | Econst_long (n, ty) ->
      canonical_int64
        (match ty with Ctypes.Tlong (Ctypes.Unsigned, _) -> false | _ -> true)
        n
  | _ -> None

let checked_add_int64 left right =
  let result = Int64.add left right in
  if (Int64.compare right 0L > 0 && Int64.compare result left < 0)
     || (Int64.compare right 0L < 0 && Int64.compare result left > 0)
  then None else Some result

let checked_neg_int64 value =
  if value = Int64.min_int then None else Some (Int64.neg value)

let checked_offset_add = checked_add_int64
let checked_offset_neg = checked_neg_int64

(* Decompose a pointer expression rooted at [parameter_id].  This deliberately
   excludes casts, pointer-valued temporaries, comparisons and non-constant
   offsets; those require provenance/data-flow facts not established here. *)
let rec parameter_pointer_offset parameter_id = function
  | Evar (id, _) when id = parameter_id -> Some 0L
  | Ebinop (Oadd, pointer, offset, _) ->
      (match parameter_pointer_offset parameter_id pointer,
             constant_int64 offset with
       | Some base, Some delta -> checked_add_int64 base delta
       | _ ->
           (match constant_int64 pointer,
                  parameter_pointer_offset parameter_id offset with
            | Some delta, Some base -> checked_add_int64 base delta
            | _ -> None))
  | Ebinop (Osub, pointer, offset, _) ->
      (match parameter_pointer_offset parameter_id pointer,
             constant_int64 offset with
       | Some base, Some delta ->
           (match checked_neg_int64 delta with
            | Some negative -> checked_add_int64 base negative
            | None -> None)
       | _ -> None)
  | _ -> None

let read_effect id e =
  if expression_mentions id e then ReadOnlyAccess else NoAccessToAllocation

let write_effect id lhs =
  if expression_mentions id lhs then MayWrite else NoAccessToAllocation

let rec parameter_effect_statement id = function
  | Sskip | Sbreak | Scontinue | Sgoto _ -> NoAccessToAllocation
  | Sassign (lhs, rhs) ->
      let rhs_effect =
        if expression_mentions id rhs && pointer_valued rhs
        then MayEscape else read_effect id rhs
      in
      join_effect (write_effect id lhs) rhs_effect
  | Sset (_, rhs) ->
      if expression_mentions id rhs then
        if pointer_valued rhs then MayEscape else ReadOnlyAccess
      else NoAccessToAllocation
  | Scall (_, fn, args) ->
      let base = read_effect id fn in
      List.fold_left
        (fun effect arg ->
          if expression_mentions id arg then
            join_effect effect
              (if pointer_valued arg then UnknownEffect else ReadOnlyAccess)
          else effect)
        base args
  | Sbuiltin (_, _, _, args) ->
      List.fold_left
        (fun effect arg ->
          if expression_mentions id arg then
            join_effect effect
              (if pointer_valued arg then UnknownEffect else ReadOnlyAccess)
          else effect)
        NoAccessToAllocation args
  | Ssequence (s1, s2) | Sloop (s1, s2) ->
      join_effect (parameter_effect_statement id s1)
        (parameter_effect_statement id s2)
  | Sifthenelse (cond, yes, no) ->
      join_effect (read_effect id cond)
        (join_effect (parameter_effect_statement id yes)
           (parameter_effect_statement id no))
  | Sreturn None -> NoAccessToAllocation
  | Sreturn (Some e) ->
      if expression_mentions id e then
        if pointer_valued e then MayEscape else ReadOnlyAccess
      else NoAccessToAllocation
  | Sswitch (e, cases) ->
      join_effect (read_effect id e) (parameter_effect_cases id cases)
  | Slabel (_, statement) -> parameter_effect_statement id statement

and parameter_effect_cases id = function
  | LSnil -> NoAccessToAllocation
  | LScons (_, statement, rest) ->
      join_effect (parameter_effect_statement id statement)
        (parameter_effect_cases id rest)

let summarize_function function_id f =
  let effects =
    List.map
      (fun (id, ty) ->
        if match ty with Ctypes.Tpointer _ | Ctypes.Tarray _ -> true | _ -> false
        then parameter_effect_statement id f.fn_body
        else NoAccessToAllocation)
      f.fn_params
  in
  Hashtbl.replace function_effects function_id effects;
  Hashtbl.replace function_params function_id f.fn_params

let direct_callee = function
  | Evar (id, _) -> Some id
  | _ -> None

let effect_at_call fn argument_index =
  match direct_callee fn with
  | None -> UnknownEffect
  | Some function_id ->
      (match Hashtbl.find_opt function_effects function_id with
       | None -> UnknownEffect
       | Some effects ->
           try List.nth effects argument_index with Failure _ -> UnknownEffect)

let record_call_effect candidate = function
  | NoAccessToAllocation ->
      candidate.no_access_calls <- candidate.no_access_calls + 1
  | ReadOnlyAccess -> candidate.read_only_calls <- candidate.read_only_calls + 1
  | MayWrite -> candidate.may_write_calls <- candidate.may_write_calls + 1
  | MayEscape -> candidate.may_escape_calls <- candidate.may_escape_calls + 1
  | UnknownEffect ->
      candidate.unknown_effect_calls <- candidate.unknown_effect_calls + 1

let has_indirect_reachability candidate =
  candidate.indirectly_reachable

let rec visit_expr = function
  | Ederef (Ebinop (Oadd, base, index, _), _) ->
      begin match candidate_id base, candidate_id index with
      | Some id, None -> record_access id; visit_expr index
      | None, Some id -> record_access id; visit_expr base
      | Some id1, Some id2 -> mark id1 PossibleAlias; mark id2 PossibleAlias
      | None, None -> visit_expr base; visit_expr index
      end
  | Eaddrof (e, _) -> mark_arrays AddressEscapes e; visit_expr e
  | Ecast (e, _) -> mark_arrays CrossTypeCast e; visit_expr e
  | Ebinop (_, e1, e2, _) ->
      (match candidate_id e1 with
       | Some id -> mark id UnsupportedOffset
       | None -> visit_expr e1);
      (match candidate_id e2 with
       | Some id -> mark id UnsupportedOffset
       | None -> visit_expr e2)
  | Evar (id, _) when find_active_candidate id <> None -> mark id AddressEscapes
  | Ederef (e, _) | Eunop (_, e, _) -> visit_expr e
  | Efield (e, _, _) -> visit_expr e
  | Econst_int _ | Econst_float _ | Econst_single _ | Econst_long _
  | Evar _ | Etempvar _ | Esizeof _ | Ealignof _ -> ()

let classify_call function_id fn args =
  Hashtbl.iter
    (fun _ candidate ->
      if candidate.function_id = function_id then
        let carries_allocation =
          List.exists
            (fun arg -> pointer_valued arg && contains_candidate candidate.array_id arg)
            args
        in
        if carries_allocation then
          candidate.address_calls <- candidate.address_calls + 1;
        let effect =
          List.mapi
            (fun index arg ->
              if pointer_valued arg && contains_candidate candidate.array_id arg
              then effect_at_call fn index
              else NoAccessToAllocation)
            args
          |> List.fold_left join_effect NoAccessToAllocation
        in
        let effect =
          if effect = NoAccessToAllocation && has_indirect_reachability candidate
          then UnknownEffect else effect
        in
        begin
          record_call_effect candidate effect;
          (match effect with
           | MayEscape | UnknownEffect -> candidate.indirectly_reachable <- true
           | NoAccessToAllocation | ReadOnlyAccess | MayWrite -> ());
          if effect <> NoAccessToAllocation then
          mark candidate.array_id CallReceivesAllocation
        end)
    candidates

let visit_call_arg e =
  if pointer_valued e then
    mark_arrays CallReceivesAllocation e
  else
    visit_expr e

let rec visit_statement function_id = function
  | Sskip | Sbreak | Scontinue | Sgoto _ -> ()
  | Sassign (lhs, rhs) -> visit_expr lhs; visit_expr rhs
  | Sset (_, rhs) -> visit_expr rhs
  | Scall (_, fn, args) ->
      visit_expr fn;
      classify_call function_id fn args;
      List.iter visit_call_arg args
  | Sbuiltin (_, _, _, args) ->
      classify_call function_id (Econst_int (Integers.Int.zero, Ctypes.type_int32s)) args;
      List.iter visit_call_arg args
  | Ssequence (s1, s2) | Sloop (s1, s2) ->
      visit_statement function_id s1;
      visit_statement function_id s2
  | Sifthenelse (cond, yes, no) ->
      visit_expr cond;
      visit_statement function_id yes;
      visit_statement function_id no
  | Sreturn None -> ()
  | Sreturn (Some e) -> mark_arrays AddressEscapes e; visit_expr e
  | Sswitch (e, cases) -> visit_expr e; visit_cases function_id cases
  | Slabel (_, s) -> visit_statement function_id s

and visit_cases function_id = function
  | LSnil -> ()
  | LScons (_, s, rest) ->
      visit_statement function_id s;
      visit_cases function_id rest

let rec readonly_index_expr parameter_id = function
  | Ederef (pointer, _) when expression_mentions parameter_id pointer ->
      ((match parameter_pointer_offset parameter_id pointer with
        | Some offset -> Int64.compare offset 0L >= 0
        | None -> false)
       || match pointer with
          | Ebinop (Oadd, Evar (id, _), index, _) when id = parameter_id ->
              not (expression_mentions parameter_id index)
              && readonly_index_expr parameter_id index
          | _ -> false)
  | Ederef (e, _) when not (expression_mentions parameter_id e) -> true
  | Ederef _ -> false
  | Evar (id, _) | Etempvar (id, _) -> id <> parameter_id
  | Eaddrof (e, _) ->
      not (expression_mentions parameter_id e)
      && readonly_index_expr parameter_id e
  | Ecast (e, target) ->
      (* Scalar widening/narrowing of a loaded value does not change pointer
         provenance.  Pointer-to-pointer and pointer/integer casts remain a
         hard rejection. *)
      if pointer_valued e ||
         (match target with Ctypes.Tpointer _ | Ctypes.Tarray _ -> true | _ -> false)
      then not (expression_mentions parameter_id e)
      else readonly_index_expr parameter_id e
  | Eunop (_, e, _) | Efield (e, _, _) -> readonly_index_expr parameter_id e
  | Ebinop (_, e1, e2, _) ->
      readonly_index_expr parameter_id e1 && readonly_index_expr parameter_id e2
  | Econst_int _ | Econst_float _ | Econst_single _ | Econst_long _
  | Esizeof _ | Ealignof _ -> true

let rec readonly_index_statement parameter_id = function
  | Sskip | Sbreak | Scontinue | Sgoto _ -> true
  | Sassign (lhs, rhs) ->
      not (expression_mentions parameter_id lhs)
      && readonly_index_expr parameter_id rhs
  | Sset (_, rhs) -> readonly_index_expr parameter_id rhs
  | Scall (_, fn, args) ->
      readonly_index_expr parameter_id fn
      && List.for_all
           (fun arg ->
             not (expression_mentions parameter_id arg)
             && readonly_index_expr parameter_id arg)
           args
  | Sbuiltin (_, _, _, args) ->
      List.for_all
        (fun arg ->
          not (expression_mentions parameter_id arg)
          && readonly_index_expr parameter_id arg)
        args
  | Ssequence (s1, s2) | Sloop (s1, s2) ->
      readonly_index_statement parameter_id s1
      && readonly_index_statement parameter_id s2
  | Sifthenelse (cond, yes, no) ->
      readonly_index_expr parameter_id cond
      && readonly_index_statement parameter_id yes
      && readonly_index_statement parameter_id no
  | Sreturn None -> true
  | Sreturn (Some e) -> readonly_index_expr parameter_id e
  | Sswitch (e, cases) ->
      readonly_index_expr parameter_id e
      && readonly_index_cases parameter_id cases
  | Slabel (_, statement) -> readonly_index_statement parameter_id statement

and readonly_index_cases parameter_id = function
  | LSnil -> true
  | LScons (_, statement, rest) ->
      readonly_index_statement parameter_id statement
      && readonly_index_cases parameter_id rest

type range_accumulator = {
  mutable range_min: int64 option;
  mutable range_max_exclusive: int64 option;
  mutable range_unknown: bool;
  mutable range_offsets: int64 list;
}

let add_required_index accumulator index =
  match checked_add_int64 index 1L with
  | None -> accumulator.range_unknown <- true
  | Some upper ->
      if not (List.mem index accumulator.range_offsets) then
        accumulator.range_offsets <- index :: accumulator.range_offsets;
      accumulator.range_min <-
        Some (match accumulator.range_min with
              | None -> index | Some old -> if index < old then index else old);
      accumulator.range_max_exclusive <-
        Some (match accumulator.range_max_exclusive with
              | None -> upper | Some old -> if upper > old then upper else old)

let rec collect_required_range_expr parameter_id accumulator = function
  | Ederef (pointer, _) when expression_mentions parameter_id pointer ->
      (match parameter_pointer_offset parameter_id pointer with
       | Some index -> add_required_index accumulator index
       | None -> accumulator.range_unknown <- true)
  | Ederef (e, _) | Eaddrof (e, _) | Eunop (_, e, _) | Ecast (e, _)
  | Efield (e, _, _) -> collect_required_range_expr parameter_id accumulator e
  | Ebinop (_, left, right, _) ->
      collect_required_range_expr parameter_id accumulator left;
      collect_required_range_expr parameter_id accumulator right
  | Econst_int _ | Econst_float _ | Econst_single _ | Econst_long _
  | Evar _ | Etempvar _ | Esizeof _ | Ealignof _ -> ()

let rec collect_required_range_statement parameter_id accumulator = function
  | Sskip | Sbreak | Scontinue | Sgoto _ -> ()
  | Sassign (left, right) ->
      collect_required_range_expr parameter_id accumulator left;
      collect_required_range_expr parameter_id accumulator right
  | Sset (_, value) -> collect_required_range_expr parameter_id accumulator value
  | Scall (_, fn, args) ->
      collect_required_range_expr parameter_id accumulator fn;
      List.iter (collect_required_range_expr parameter_id accumulator) args
  | Sbuiltin (_, _, _, args) ->
      List.iter (collect_required_range_expr parameter_id accumulator) args
  | Ssequence (left, right) | Sloop (left, right) ->
      collect_required_range_statement parameter_id accumulator left;
      collect_required_range_statement parameter_id accumulator right
  | Sifthenelse (condition, yes, no) ->
      collect_required_range_expr parameter_id accumulator condition;
      collect_required_range_statement parameter_id accumulator yes;
      collect_required_range_statement parameter_id accumulator no
  | Sreturn None -> ()
  | Sreturn (Some value) ->
      collect_required_range_expr parameter_id accumulator value
  | Sswitch (value, cases) ->
      collect_required_range_expr parameter_id accumulator value;
      collect_required_range_cases parameter_id accumulator cases
  | Slabel (_, body) ->
      collect_required_range_statement parameter_id accumulator body

and collect_required_range_cases parameter_id accumulator = function
  | LSnil -> ()
  | LScons (_, statement, rest) ->
      collect_required_range_statement parameter_id accumulator statement;
      collect_required_range_cases parameter_id accumulator rest

let required_evidence parameter_id body =
  let accumulator =
    { range_min = None; range_max_exclusive = None; range_unknown = false;
      range_offsets = [] }
  in
  collect_required_range_statement parameter_id accumulator body;
  if accumulator.range_unknown then None
  else match accumulator.range_min, accumulator.range_max_exclusive with
       | Some lower, Some upper -> Some ((lower, upper), accumulator.range_offsets)
       | _ -> None

let rec collect_function_values_expr = function
  | Evar (id, Ctypes.Tfunction _) -> Hashtbl.replace function_address_taken id ()
  | Ederef (e, _) | Eaddrof (e, _) | Eunop (_, e, _) | Ecast (e, _)
  | Efield (e, _, _) -> collect_function_values_expr e
  | Ebinop (_, e1, e2, _) ->
      collect_function_values_expr e1;
      collect_function_values_expr e2
  | Econst_int _ | Econst_float _ | Econst_single _ | Econst_long _
  | Evar _ | Etempvar _ | Esizeof _ | Ealignof _ -> ()

let rec collect_calls caller = function
  | Sskip | Sbreak | Scontinue | Sgoto _ -> ()
  | Sassign (lhs, rhs) ->
      collect_function_values_expr lhs;
      collect_function_values_expr rhs
  | Sset (_, rhs) -> collect_function_values_expr rhs
  | Scall (_, fn, args) ->
      (match fn with
       | Evar (callee, Ctypes.Tfunction _) ->
           call_sites := { caller; callee; args } :: !call_sites
       | _ -> collect_function_values_expr fn);
      List.iter collect_function_values_expr args
  | Sbuiltin (_, _, _, args) -> List.iter collect_function_values_expr args
  | Ssequence (s1, s2) | Sloop (s1, s2) ->
      collect_calls caller s1;
      collect_calls caller s2
  | Sifthenelse (cond, yes, no) ->
      collect_function_values_expr cond;
      collect_calls caller yes;
      collect_calls caller no
  | Sreturn None -> ()
  | Sreturn (Some e) -> collect_function_values_expr e
  | Sswitch (e, cases) ->
      collect_function_values_expr e;
      collect_call_cases caller cases
  | Slabel (_, statement) -> collect_calls caller statement

and collect_call_cases caller = function
  | LSnil -> ()
  | LScons (_, statement, rest) ->
      collect_calls caller statement;
      collect_call_cases caller rest

let pointed_element = function
  | Ctypes.Tpointer (elem, _) -> Some elem
  | Ctypes.Tarray (elem, _, _) -> Some elem
  | _ -> None

let rec candidate_pointer_offset = function
  | Evar (id, _) when find_active_candidate id <> None -> Some (id, 0L)
  | Eaddrof (e, _) -> candidate_pointer_offset e
  | Ebinop (Oadd, pointer, offset, _) ->
      (match candidate_pointer_offset pointer, constant_int64 offset with
       | Some (id, base), Some delta ->
           Option.map (fun total -> (id, total)) (checked_add_int64 base delta)
       | _ ->
           (match constant_int64 pointer, candidate_pointer_offset offset with
            | Some delta, Some (id, base) ->
                Option.map (fun total -> (id, total)) (checked_add_int64 base delta)
            | _ -> None))
  | Ebinop (Osub, pointer, offset, _) ->
      (match candidate_pointer_offset pointer, constant_int64 offset with
       | Some (id, base), Some delta ->
           (match checked_neg_int64 delta with
            | Some negative ->
                Option.map (fun total -> (id, total))
                  (checked_add_int64 base negative)
            | None -> None)
       | _ -> None)
  | _ -> None

let compatible_call_argument caller element (lower, upper) arg =
  active_function := Some caller;
  let result =
    match candidate_pointer_offset arg with
    | Some (array_id, base_offset) ->
        (match find_active_candidate array_id with
         | Some candidate ->
             let typed =
               match candidate.element_type with
               | Some actual -> Ctypes.type_eq element actual
               | None -> false
             in
             let within =
               match candidate.array_length,
                     checked_add_int64 base_offset lower,
                     checked_add_int64 base_offset upper with
               | Some length, Some actual_lower, Some actual_upper ->
                   actual_lower >= 0L && actual_upper <= length
               | _ -> false
             in
             if typed && not within then incr range_insufficient_calls;
             not candidate.hard_fallback && typed && within
         | None -> false)
    | None -> false
  in
  active_function := None;
  result

let analyze_native_readonly program =
  let internal_functions : (AST.ident, Clight.coq_function) Hashtbl.t =
    Hashtbl.create 97
  in
  List.iter
    (fun (id, def) ->
      match def with
      | AST.Gfun (Ctypes.Internal f) ->
          Hashtbl.replace internal_functions id f;
          collect_calls id f.fn_body
      | AST.Gfun (Ctypes.External _) | AST.Gvar _ -> ())
    program.Ctypes.prog_defs;
  Hashtbl.iter
    (fun function_id f ->
      let effects = Hashtbl.find function_effects function_id in
      List.iteri
        (fun index (parameter_id, parameter_type) ->
          match pointed_element parameter_type with
          | Some element when is_primitive element
                              && List.nth effects index = ReadOnlyAccess ->
              let strict = readonly_index_statement parameter_id f.fn_body in
              let evidence = required_evidence parameter_id f.fn_body in
              let range = Option.map fst evidence in
              if strict && evidence = None then incr range_unknown_fallbacks;
              let address_taken = Hashtbl.mem function_address_taken function_id in
              let sites =
                List.filter (fun site -> site.callee = function_id) !call_sites
              in
              let compatible_calls =
                sites <> [] && strict && range <> None && not address_taken
                && List.for_all
                     (fun site ->
                       site.caller <> function_id
                       && index < List.length site.args
                       && compatible_call_argument site.caller element
                            (Option.get range) (List.nth site.args index))
                     sites
              in
              Printf.eprintf
                "[static-direct] readonly-candidate %s::%s strict=%b range=%s address-taken=%b calls=%d compatible=%b\n"
                (Camlcoq.extern_atom function_id)
                (Camlcoq.extern_atom parameter_id) strict
                (match range with None -> "unknown"
                 | Some (lower, upper) -> Printf.sprintf "[%Ld,%Ld)" lower upper)
                address_taken
                (List.length sites) compatible_calls;
              if compatible_calls then begin
                Hashtbl.replace required_ranges (function_id, parameter_id)
                  (Option.get range);
                let (_, offsets) = Option.get evidence in
                List.iter
                  (fun offset ->
                    Hashtbl.replace native_access_decisions
                      (function_id, parameter_id, offset)
                      (NativeReadOnlySliceAccess {
                         decision_function = function_id;
                         decision_parameter = parameter_id;
                         decision_element_type = element;
                         decision_offset = offset;
                         decision_required_range = Option.get range }))
                  offsets;
                Hashtbl.replace native_params (function_id, parameter_id) ();
                Hashtbl.replace native_param_positions (function_id, index) ();
                Hashtbl.replace native_functions function_id ()
                ; List.iter
                    (fun site ->
                      if index < List.length site.args then begin
                        active_function := Some site.caller;
                        (match candidate_pointer_offset (List.nth site.args index) with
                         | Some (array_id, base_offset) ->
                             Hashtbl.replace native_call_decisions
                               (site.caller, function_id, index, array_id, base_offset)
                               (NativeReadOnlySliceCall {
                                  decision_caller = site.caller;
                                  decision_callee = function_id;
                                  decision_parameter_index = index;
                                  decision_allocation = array_id;
                                  decision_base_offset = base_offset;
                                  decision_required_range = Option.get range })
                         | None -> ());
                        active_function := None
                      end)
                    sites
              end
          | _ -> ())
        f.fn_params)
    internal_functions;
  List.iter
    (fun site ->
      active_function := Some site.caller;
      List.iteri
        (fun index arg ->
          if Hashtbl.mem native_param_positions (site.callee, index) then
            match candidate_pointer_offset arg with
            | Some (array_id, _) ->
                (match find_active_candidate array_id with
                 | Some candidate -> candidate.native_calls <- candidate.native_calls + 1
                 | None -> ())
            | None -> ())
        site.args;
      active_function := None)
    !call_sites;
  Hashtbl.iter
    (fun key candidate ->
      if not candidate.hard_fallback
         && candidate.address_calls > 0
         && candidate.address_calls = candidate.native_calls
      then begin
        candidate.reason <- None;
        Hashtbl.replace native_allocations key ()
      end)
    candidates

let analyze_function function_id f =
  active_function := Some function_id;
  List.iter (add_candidate function_id) f.fn_vars;
  visit_statement function_id f.fn_body;
  active_function := None

let analyze_program (program : Clight.program) =
  reset ();
  List.iter
    (fun (id, def) ->
      match def with
      | AST.Gfun (Ctypes.Internal f) -> summarize_function id f
      | AST.Gfun (Ctypes.External _) | AST.Gvar _ -> ())
    program.Ctypes.prog_defs;
  List.iter
    (fun (id, def) ->
      match def with
      | AST.Gfun (Ctypes.Internal f) -> analyze_function id f
      | AST.Gfun (Ctypes.External _) | AST.Gvar _ -> ())
    program.Ctypes.prog_defs;
  analyze_native_readonly program

let is_static_direct function_id id =
  match Hashtbl.find_opt candidates (function_id, id) with
  | Some { reason = None; accesses; _ } ->
      accesses > 0 || Hashtbl.mem native_allocations (function_id, id)
  | _ -> false

let native_array_decision function_id allocation_id =
  if is_static_direct function_id allocation_id
     && not (Hashtbl.mem native_allocations (function_id, allocation_id))
  then Some (NativeArrayAccess {
      decision_function = function_id;
      decision_allocation = allocation_id })
  else None

let native_readonly_access_decision function_id parameter_id offset =
  Hashtbl.find_opt native_access_decisions (function_id, parameter_id, offset)

let native_readonly_call_decision caller callee parameter_index allocation_id base_offset =
  Hashtbl.find_opt native_call_decisions
    (caller, callee, parameter_index, allocation_id, base_offset)

let is_native_readonly_param function_id parameter_id =
  Hashtbl.mem native_params (function_id, parameter_id)

let parameter_representation function_id parameter_id =
  if Hashtbl.mem native_params (function_id, parameter_id) then
    NativeReadOnlySlice
  else
    match Hashtbl.find_opt function_params function_id with
    | Some params when List.exists (fun (id, _) -> id = parameter_id) params -> RuntimePtr
    | Some _ | None -> UnknownRepresentation

let is_native_readonly_function function_id =
  Hashtbl.mem native_functions function_id

let is_native_readonly_call_param function_id index =
  Hashtbl.mem native_param_positions (function_id, index)

let native_readonly_allocations () = Hashtbl.length native_allocations
let native_readonly_functions () = Hashtbl.length native_functions
let range_unknown_fallback_count () = !range_unknown_fallbacks
let range_insufficient_call_count () = !range_insufficient_calls

let native_readonly_required_range function_id parameter_id =
  Hashtbl.find_opt required_ranges (function_id, parameter_id)

let all_reasons = [
  UnknownPointerOrigin; AddressEscapes; UnknownCall; CrossTypeCast;
  UnsupportedOffset; PossibleAlias; UnsupportedElementType; InvalidArraySize;
  CallReceivesAllocation; RangeUnknown; RangeInsufficient
]

let all_call_effects = [
  NoAccessToAllocation; ReadOnlyAccess; MayWrite; MayEscape; UnknownEffect
]

let summary () =
  let total_arrays = Hashtbl.length candidates in
  let static_direct_arrays =
    Hashtbl.fold
      (fun _ candidate count ->
        if candidate.reason = None
           && (candidate.accesses > 0
               || Hashtbl.mem native_allocations
                    (candidate.function_id, candidate.array_id))
        then count + 1 else count)
      candidates 0
  in
  let static_accesses =
    Hashtbl.fold
      (fun _ candidate count ->
        if candidate.reason = None then count + candidate.accesses else count)
      candidates 0
  in
  let reasons =
    List.map
      (fun reason ->
        let count = Hashtbl.fold
          (fun _ candidate n ->
            let effective_reason =
              match candidate.reason with
              | None when candidate.accesses = 0 -> Some UnknownPointerOrigin
              | other -> other
            in
            if effective_reason = Some reason then n + 1 else n)
          candidates 0
        in
        (reason, count))
      all_reasons
  in
  let call_effects =
    List.map
      (fun effect ->
        let count = Hashtbl.fold
          (fun _ candidate n ->
            n + (match effect with
                | NoAccessToAllocation -> candidate.no_access_calls
                | ReadOnlyAccess -> candidate.read_only_calls
                | MayWrite -> candidate.may_write_calls
                | MayEscape -> candidate.may_escape_calls
                | UnknownEffect -> candidate.unknown_effect_calls))
          candidates 0
        in
        (effect, count))
      all_call_effects
  in
  { total_arrays; static_direct_arrays;
    dynamic_arrays = total_arrays - static_direct_arrays;
    static_accesses; reasons; call_effects }

let print_summary () =
  let s = summary () in
  Printf.eprintf
    "[static-direct] arrays=%d static=%d dynamic=%d accesses=%d native-functions=%d native-allocations=%d\n"
    s.total_arrays s.static_direct_arrays s.dynamic_arrays s.static_accesses
    (native_readonly_functions ()) (native_readonly_allocations ());
  Printf.eprintf
    "[static-direct] required-range unknown=%d insufficient-calls=%d\n"
    !range_unknown_fallbacks !range_insufficient_calls;
  Printf.eprintf
    "[static-direct] decisions native-access=%d native-call=%d\n"
    (Hashtbl.length native_access_decisions)
    (Hashtbl.length native_call_decisions);
  List.iter
    (fun (reason, count) ->
      if count > 0 then
        Printf.eprintf "[static-direct] fallback %s=%d\n"
          (string_of_reason reason) count)
    s.reasons;
  List.iter
    (fun (effect, count) ->
      if count > 0 then
        Printf.eprintf "[static-direct] call-effect %s=%d\n"
          (string_of_call_effect effect) count)
    s.call_effects;
  Hashtbl.iter
    (fun _ candidate ->
      let fn = Camlcoq.extern_atom candidate.function_id in
      let name = Camlcoq.extern_atom candidate.array_id in
      match candidate.reason with
      | None when Hashtbl.mem native_allocations
                    (candidate.function_id, candidate.array_id) ->
          Printf.eprintf
            "[static-direct] NativeReadOnlySlice %s::%s accesses=%d calls=%d\n"
            fn name candidate.accesses candidate.native_calls
      | None when candidate.accesses > 0 ->
          Printf.eprintf
            "[static-direct] StaticDirect %s::%s accesses=%d calls(no-access=%d read-only=%d may-write=%d may-escape=%d unknown=%d)\n"
            fn name candidate.accesses candidate.no_access_calls
            candidate.read_only_calls candidate.may_write_calls
            candidate.may_escape_calls
            candidate.unknown_effect_calls
      | None ->
          Printf.eprintf
            "[static-direct] Dynamic %s::%s reason=UnknownPointerOrigin calls(no-access=%d read-only=%d may-write=%d may-escape=%d unknown=%d)\n"
            fn name candidate.no_access_calls candidate.read_only_calls
            candidate.may_write_calls candidate.may_escape_calls
            candidate.unknown_effect_calls
      | Some reason ->
          Printf.eprintf
            "[static-direct] Dynamic %s::%s reason=%s calls(no-access=%d read-only=%d may-write=%d may-escape=%d unknown=%d)\n"
            fn name (string_of_reason reason) candidate.no_access_calls
            candidate.read_only_calls candidate.may_write_calls
            candidate.may_escape_calls
            candidate.unknown_effect_calls)
    candidates
