module

public import Imu.Correction
public import Imu.Input
public import Imu.Positive

@[expose] public section

namespace Imu

/-- One velocity observation at the prediction epoch.  Only status 0 and verdict 1
return estimates.  The caller retains ownership of all input arrays. -/
def velocity (v R g b r z prior noise : Array Float) (threshold : Float) : Result :=
  if validObservation v R g b r z threshold then
    if positive prior 15 then
      if positive noise 3 then correct v R g b r z prior noise threshold
      else withhold 3 0 0.0 0.0
    else withhold 2 0 0.0 0.0
  else withhold 1 0 0.0 0.0

end Imu
