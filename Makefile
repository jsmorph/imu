LAKE ?= lake
LX := .lake/packages/leanexe
TOOLS := $(LX)/tests/verified
CHECK := $(LAKE) env $(TOOLS)/checked-env.sh lean -j1 -s 65536
MODULES := $(subst /,.,$(basename $(wildcard Imu/*.lean)))
NATIVE := build/native
CCOMP ?= ccomp
CLIGHTGEN ?= clightgen
export LAKE CCOMP CLIGHTGEN

.PHONY: test build audit wasm file-test host-test compiler native native-test cortex-test

test: audit file-test host-test

build:
	$(LAKE) -R build Imu LeanExe.Pipeline.FileBytes

audit: build
	$(CHECK) checks/Axioms.lean
	@set -e; for mod in $(MODULES) Imu; do \
		echo "Replaying $$mod"; \
		REPLAY_MODULE=$$mod $(CHECK) $(TOOLS)/Replay.lean; \
	done

wasm: build
	mkdir -p build
	$(LAKE) env lean --run $(LX)/tools/Emit.lean Imu.Compiled Imu.compiled.module build/velocity.wasm
	$(LAKE) env lean --run $(LX)/tools/Emit.lean Imu.MotionCompiled Imu.Motion.compiled.module build/motion.wasm
	$(LAKE) env lean --run $(LX)/tools/Emit.lean Imu.StorageCompiled Imu.Storage.compiled.module build/storage.wasm
	$(LAKE) env lean --run $(LX)/tools/Emit.lean Imu.FusionCompiled Imu.Fusion.compiled.module build/fusion.wasm

file-test: wasm
	cmp build/velocity.wasm dist/velocity.wasm
	cmp build/motion.wasm dist/motion.wasm
	cmp build/storage.wasm dist/storage.wasm
	cmp build/fusion.wasm dist/fusion.wasm
	$(CHECK) checks/File.lean

host-test: build
	python3 -B checks/run.py --source
	python3 -B checks/motion.py --source
	python3 -B checks/storage.py --source
	python3 -B checks/fusion.py --source
	python3 -B checks/replay.py
	python3 -B checks/roll.py | node checks/schedule.mjs --cases | $(CHECK) --run checks/Deadline.lean
	python3 -B checks/wing.py
	python3 -B checks/trial.py
	python3 -B checks/continuous.py

compiler: build
	$(LAKE) -R build leanexe/native-verified

native: compiler
	mkdir -p $(NATIVE)
	$(LAKE) env $(LX)/.lake/build/bin/native-verified build Imu.Compiled Imu.compiled.module velocity $(NATIVE)
	$(CCOMP) $(if $(CCOMP_STDLIB),-stdlib $(CCOMP_STDLIB)) -I $(LX)/hosts -o $(NATIVE)/velocity \
		$(NATIVE)/velocity.o $(NATIVE)/velocity_glue.c $(LX)/hosts/native-host.c

native-test: native file-test
	python3 -B checks/run.py --source --native $(NATIVE)/velocity

cortex-test: compiler file-test
	mkdir -p build/arm
	$(LAKE) env $(LX)/.lake/build/bin/native-verified build Imu.Compiled Imu.compiled.module velocity build/arm
	bash checks/cortex.sh "$(LX)"
