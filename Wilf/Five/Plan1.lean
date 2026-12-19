module

public import Wilf.Five.Price

@[expose] public section

namespace Wilf.Five

set_option linter.unusedVariables false

def plan1 : Plan where
  kind := 1
  x := fun j => if j = 1 then (825) else if j = 2 then (525) else if j = 3 then (525) else if j = 4 then (525) else if j = 5 then (525) else if j = 6 then (475) else if j = 7 then (425) else 0
  mass := 0
  letters := 652425
  axes := 0
  shift := 0
  step := 0
  L := fun s => if s = 1 then (-1771244) else if s = 2 then (-444104) else 0
  P := fun s => if s = 2 then (627495) else 0
  Z := fun s j => if s = 2 then (if j = 1 then (581055) else if j = 2 then (351441) else if j = 3 then (31922) else 0) else if s = 3 then (if j = 1 then (257930) else if j = 2 then (160682) else 0) else 0
  E := fun s q => if s = 1 then (if q = 1 then (⟨198575, 0, 1403850, 0⟩) else if q = 2 then (⟨1877227, 575198, 0, 0⟩) else if q = 3 then (⟨1761069, 0, 0, 0⟩) else if q = 4 then (⟨1262847, 0, 0, 0⟩) else if q = 7 then (⟨0, 0, 0, 116158⟩) else ⟨0, 0, 0, 0⟩) else if s = 2 then (if q = 1 then (⟨0, 0, 298075, 0⟩) else if q = 2 then (⟨-503589, 0, 0, 0⟩) else if q = 5 then (⟨382230, 0, 0, 0⟩) else if q = 7 then (⟨-46305, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else if s = 3 then (if q = 2 then (⟨0, 329173, 44199, 0⟩) else if q = 4 then (⟨0, 0, 53560, 0⟩) else ⟨0, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩
  U := fun s q => if s = 2 then (if q = 2 then (⟨-94681, 276217, 0, 0⟩) else if q = 3 then (⟨0, 41231, 0, 0⟩) else if q = 4 then (⟨127355, 31129, 0, 0⟩) else if q = 5 then (⟨0, 0, 48366, 0⟩) else if q = 6 then (⟨82440, 0, 0, 42925⟩) else if q = 7 then (⟨7586, 0, 0, 77500⟩) else ⟨0, 0, 0, 0⟩) else if s = 3 then (if q = 3 then (⟨0, 226468, 53560, 0⟩) else if q = 4 then (⟨0, 191887, 0, 0⟩) else if q = 5 then (⟨0, 149050, 0, 0⟩) else if q = 6 then (⟨-150, 0, 86126, 0⟩) else if q = 7 then (⟨-32241, 144010, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩
  bonus := fun s h r => if s = 1 then ((if r = 0 then (-5878756) else 0) + (if 2 ≤ h then 5541064 else 0)) else if s = 2 then ((-2536214) + (if r = 0 then 0 else if r = 1 then (-326058) else 0)) else 0
  target := 8036376

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

theorem margin1 : plan1.Margin := by decide +kernel

theorem checked1 : checked plan1 = true := by decide +kernel

end Wilf.Five
