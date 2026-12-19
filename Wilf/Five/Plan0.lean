module

public import Wilf.Five.Price

@[expose] public section

namespace Wilf.Five

set_option linter.unusedVariables false

def plan0 : Plan where
  kind := 0
  x := fun j => if j = 1 then (771) else if j = 2 then (624) else if j = 3 then (569) else if j = 4 then (569) else if j = 5 then (569) else if j = 6 then (546) else if j = 7 then (133) else 0
  mass := 165248
  letters := -1363176
  axes := 1071176
  shift := 1046471
  step := 0
  L := fun s => if s = 1 then (-951176) else 0
  P := fun s => if s = 2 then (415589) else 0
  Z := fun s j => if s = 2 then (if j = 1 then (96213) else 0) else 0
  E := fun s q => if s = 1 then (if q = 1 then (⟨-266000, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else if s = 2 then (if q = 1 then (⟨-548588, 0, 0, 0⟩) else if q = 2 then (⟨0, 16588, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩
  U := fun s q => if s = 2 then (if q = 2 then (⟨-149588, 0, 0, 0⟩) else if q = 4 then (⟨0, 56596, 0, 0⟩) else if q = 5 then (⟨0, 34766, 0, 0⟩) else if q = 6 then (⟨0, 18394, 0, 0⟩) else if q = 7 then (⟨5660, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩
  bonus := fun s h r => 0
  target := 0

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

theorem margin0 : plan0.Margin := by decide +kernel

theorem checked0 : checked plan0 = true := by decide +kernel

end Wilf.Five
