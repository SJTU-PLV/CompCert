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

val reset : unit -> unit
val analyze_program : Clight.program -> unit
val is_static_direct : AST.ident -> AST.ident -> bool
val native_array_decision : AST.ident -> AST.ident -> access_decision option
val native_readonly_access_decision : AST.ident -> AST.ident -> int64 -> access_decision option
val native_readonly_call_decision : AST.ident -> AST.ident -> int -> AST.ident -> int64 -> access_decision option
val is_native_readonly_param : AST.ident -> AST.ident -> bool
val parameter_representation : AST.ident -> AST.ident -> parameter_representation
val is_native_readonly_function : AST.ident -> bool
val is_native_readonly_call_param : AST.ident -> int -> bool
val native_readonly_allocations : unit -> int
val native_readonly_functions : unit -> int
val range_unknown_fallback_count : unit -> int
val range_insufficient_call_count : unit -> int
val native_readonly_required_range : AST.ident -> AST.ident -> (int64 * int64) option
val summary : unit -> summary
val string_of_reason : fallback_reason -> string
val string_of_call_effect : call_effect -> string
val print_summary : unit -> unit
val canonical_int32 : bool -> Integers.Int.int -> int64 option
val canonical_int64 : bool -> Integers.Int64.int -> int64 option
val checked_offset_add : int64 -> int64 -> int64 option
val checked_offset_neg : int64 -> int64 option
