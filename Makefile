LX := .lake/packages/leanexe
TOOLS := $(LX)/tests/verified
MODULES := $(subst /,.,$(basename $(wildcard Imu/*.lean)))

.PHONY: test build audit

test: audit

build:
	lake -R build Imu

audit: build
	lake env $(TOOLS)/checked-env.sh lean -j1 checks/Axioms.lean
	@set -e; for mod in $(MODULES) Imu; do \
		echo "Replaying $$mod"; \
		REPLAY_MODULE=$$mod lake env $(TOOLS)/checked-env.sh lean -j1 -s 65536 $(TOOLS)/Replay.lean; \
	done
