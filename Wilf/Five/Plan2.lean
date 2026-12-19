module

public import Wilf.Five.Price

@[expose] public section

namespace Wilf.Five

set_option linter.unusedVariables false

def plan2 : Plan where
  kind := 2
  x := fun j => if j = 1 then (802) else if j = 2 then (551) else if j = 3 then (509) else if j = 4 then (509) else if j = 5 then (509) else if j = 6 then (509) else if j = 7 then (384) else if j = 8 then (75) else 0
  mass := 0
  letters := 0
  axes := 1203965
  shift := 963740
  step := 0
  L := fun s => if s = 1 then (-793925) else if s = 2 then (-142774) else 0
  P := fun s => 0
  Z := fun s j => if s = 2 then (if j = 1 then (774908) else if j = 2 then (529690) else if j = 3 then (3416) else 0) else if s = 3 then (if j = 1 then (256736) else if j = 2 then (138249) else 0) else 0
  E := fun s q => if s = 1 then (if q = 1 then (⟨-534115, 0, 0, 0⟩) else if q = 2 then (⟨233885, 0, 0, 0⟩) else if q = 3 then (⟨383885, 0, 0, 0⟩) else if q = 4 then (⟨255300, 81145, 0, 0⟩) else if q = 5 then (⟨126715, 81145, 0, 0⟩) else if q = 6 then (⟨176025, 0, 0, 0⟩) else if q = 7 then (⟨47440, 81145, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else if s = 2 then (if q = 2 then (⟨-746585, 0, 0, 0⟩) else if q = 3 then (⟨-185723, 0, 0, 0⟩) else if q = 6 then (⟨-78648, 0, 0, 10923⟩) else ⟨0, 0, 0, 0⟩) else if s = 3 then (if q = 2 then (⟨0, 450184, 0, 0⟩) else if q = 3 then (⟨0, 0, 359939, 0⟩) else if q = 6 then (⟨-26180, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩
  U := fun s q => if s = 2 then (if q = 2 then (⟨447723, 0, 0, 0⟩) else if q = 3 then (⟨92862, 0, 0, 0⟩) else if q = 6 then (⟨19350, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else if s = 3 then (if q = 3 then (⟨-185038, 204966, 0, 0⟩) else if q = 4 then (⟨0, 231906, 0, 0⟩) else if q = 5 then (⟨0, 124103, 0, 4265⟩) else if q = 6 then (⟨0, 97148, 0, 0⟩) else if q = 7 then (⟨-32092, 75585, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩
  bonus := fun s h r => if s = 1 then ((if r = 0 then (-2405530) else if r = 1 then (-486675) else if r = 2 then (857660) else if r = 3 then (-1552115) else 0) + (if 2 ≤ h then 2000000 else 0)) else if s = 2 then ((-918000) + (if r = 0 then 0 else if r = 1 then 268271 else 0)) else if s = 3 then (-341024) else 0
  target := 270569

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

theorem margin2 : plan2.Margin := by decide +kernel

theorem checked2 : checked plan2 = true := by decide +kernel

end Wilf.Five
