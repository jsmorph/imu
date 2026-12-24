module

public import Imu.Master
public import Imu.FusionMaster
public import Imu.MotionMaster
public import Imu.StorageMaster
public import LeanExe.Pipeline.FileBytes

@[expose] public section

namespace Imu
file_theorems velocity compiled "../dist/velocity.wasm" from compiled.bytes
namespace Motion
file_theorems motion compiled "../dist/motion.wasm" from compiled.bytes
end Motion
namespace Storage
file_theorems storage compiled "../dist/storage.wasm" from compiled.bytes
end Storage
namespace Fusion
file_theorems fusion compiled "../dist/fusion.wasm" from compiled.bytes
end Fusion
end Imu

open Lean in
run_cmd do
  for n in [``Imu.velocity_file, ``Imu.velocity_file_decode,
            ``Imu.Motion.motion_file, ``Imu.Motion.motion_file_decode,
            ``Imu.Storage.storage_file, ``Imu.Storage.storage_file_decode,
            ``Imu.Fusion.fusion_file, ``Imu.Fusion.fusion_file_decode] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} uses the unapproved axiom {ax}"
