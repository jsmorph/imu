LX := .lake/packages/leanexe
TOOLS := $(LX)/tests/verified
CHECK := lake env $(TOOLS)/checked-env.sh lean -j1 -s 65536
MODULES := $(subst /,.,$(basename $(wildcard Imu/*.lean)))
NATIVE := build/native
CCOMP ?= ccomp
CLIGHTGEN ?= clightgen
export CCOMP CLIGHTGEN

.PHONY: test build audit wasm file-test host-test native native-test

test: audit file-test host-test

build:
	lake -R build Imu LeanExe.Pipeline.FileBytes

audit: build
	$(CHECK) checks/Axioms.lean
	@set -e; for mod in $(MODULES) Imu; do \
		echo "Replaying $$mod"; \
		REPLAY_MODULE=$$mod $(CHECK) $(TOOLS)/Replay.lean; \
	done

wasm: build
	mkdir -p build
	lake env lean --run $(LX)/tools/Emit.lean Imu.Compiled Imu.compiled.module build/velocity.wasm

file-test: wasm
	cmp build/velocity.wasm dist/velocity.wasm
	$(CHECK) checks/File.lean

host-test: build
	python3 -B checks/run.py --source
	python3 -B checks/replay.py

native: build
	lake -R build leanexe/native-verified
	mkdir -p $(NATIVE)
	lake env $(LX)/.lake/build/bin/native-verified build Imu.Compiled Imu.compiled.module velocity $(NATIVE)
	$(CCOMP) $(if $(CCOMP_STDLIB),-stdlib $(CCOMP_STDLIB)) -I $(LX)/hosts -o $(NATIVE)/velocity \
		$(NATIVE)/velocity.o $(NATIVE)/velocity_glue.c $(LX)/hosts/native-host.c

native-test: native file-test
	python3 -B checks/run.py --source --native $(NATIVE)/velocity
