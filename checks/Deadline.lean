import Imu.Deadline
import Lean.Data.Json

open Lean Imu.Deadline

deriving instance FromJson for Imu.Deadline.Key
deriving instance FromJson for Kind
deriving instance FromJson for Epoch
deriving instance FromJson for Imu.Deadline.Record

structure Trial where
  epoch : Epoch
  records : List (Imu.Deadline.Record Nat)
  status : String
  packets : List Nat
  deriving FromJson

def main : IO Unit := do
  let json ← IO.ofExcept (Json.parse (← (← IO.getStdin).readToEnd))
  let trials : List Trial ← IO.ofExcept (fromJson? json)
  if trials.isEmpty then throw (IO.userError "No packet schedules")
  for trial in trials, i in [0:trials.length] do
    let result := match observation trial.epoch trial.records with
      | .pending => ("pending", [])
      | .withheld => ("withheld", [])
      | .eligible pvt cov => ("eligible", [pvt.data, cov.data])
    unless result == (trial.status, trial.packets) do
      throw (IO.userError s!"Schedule {i}, Lean {result}, host {(trial.status, trial.packets)}")
  IO.println "The host and Lean agreed on status and packet identity."
