COQC ?= coqc
ROOT := ../..
PROJECT_COQFLAGS := \
	-R $(ROOT)/lib compcert.lib -R $(ROOT)/common compcert.common \
	-R $(ROOT)/x86_64 compcert.x86_64 -R $(ROOT)/x86 compcert.x86 \
	-R $(ROOT)/backend compcert.backend -R $(ROOT)/cfrontend compcert.cfrontend \
	-R $(ROOT)/driver compcert.driver -R $(ROOT)/export compcert.export \
	-R $(ROOT)/cparser compcert.cparser -R $(ROOT)/cklr compcert.cklr \
	-R $(ROOT)/rustfrontend compcert.rustfrontend \
	-R $(ROOT)/rustparser compcert.rustparser \
	-R $(ROOT)/clight2rustlight compcert.clight2rustlight \
	-R $(ROOT)/coqrel coqrel -R $(ROOT)/flocq Flocq \
	-R $(ROOT)/MenhirLib MenhirLib -Q . ''

.PHONY: all clean assumptions-check

all: FusedAccessModel.vo FusedAccessExamples.vo FusedCaptureSemantics.vo FusedEligibility.vo assumptions-check

FusedAccessModel.vo: FusedAccessModel.v
	$(COQC) FusedAccessModel.v

FusedAccessExamples.vo: FusedAccessExamples.v FusedAccessModel.vo
	$(COQC) FusedAccessExamples.v

FusedCaptureSemantics.vo: FusedCaptureSemantics.v
	$(COQC) FusedCaptureSemantics.v

FusedEligibility.vo: FusedEligibility.v FusedCaptureSemantics.vo
	$(COQC) $(PROJECT_COQFLAGS) FusedEligibility.v

assumptions-check:
	@! grep -nE '^[[:space:]]*(Admitted\.|Axiom |Conjecture |Parameter )|\badmit\b' *.v

clean:
	rm -f *.vo *.glob *.vok *.vos .*.aux
