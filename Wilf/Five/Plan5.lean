module

public import Wilf.Five.Price

@[expose] public section

namespace Wilf.Five

set_option linter.unusedVariables false

def plan5 : Plan where
  kind := 5
  x := fun j => if j = 1 then (819) else if j = 2 then (463) else if j = 3 then (447) else if j = 4 then (447) else if j = 5 then (447) else if j = 6 then (447) else if j = 7 then (445) else if j = 8 then (199) else if j = 9 then (62) else 0
  mass := 0
  letters := -5054931
  axes := 155737
  shift := 2014007
  step := 0
  L := fun s => if s = 1 then (233085) else if s = 2 then (-842323) else 0
  P := fun s => if s = 3 then (320502) else 0
  Z := fun s j => if s = 1 then (if j = 1 then (220276) else 0) else if s = 2 then (if j = 1 then (64817) else 0) else if s = 3 then (if j = 1 then (533871) else if j = 2 then (489605) else if j = 3 then (224012) else 0) else 0
  E := fun s q => if s = 1 then (if q = 1 then (⟨-4730575, 0, 0, 0⟩) else if q = 2 then (⟨-246732, 172952, 0, 0⟩) else if q = 3 then (⟨-1561240, 1339172, 546288, 0⟩) else if q = 4 then (⟨-1086533, 1402106, 0, 0⟩) else if q = 5 then (⟨-660316, 806920, 0, 0⟩) else if q = 6 then (⟨0, 448220, 0, 0⟩) else if q = 7 then (⟨-220276, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else if s = 2 then (if q = 1 then (⟨-170936, 0, 0, 0⟩) else if q = 2 then (⟨-5220424, 0, 0, 0⟩) else if q = 3 then (⟨277639, 0, 0, 0⟩) else if q = 4 then (⟨-547664, 0, 0, 0⟩) else if q = 5 then (⟨-531557, 0, 0, 0⟩) else if q = 6 then (⟨-527422, 0, 0, 0⟩) else if q = 7 then (⟨145975, 174879, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else if s = 3 then (if q = 2 then (⟨-4099279, 0, 0, 0⟩) else if q = 3 then (⟨1299248, 0, 0, 0⟩) else if q = 4 then (⟨58478, 0, 0, 0⟩) else if q = 5 then (⟨-936856, 0, 0, 0⟩) else if q = 6 then (⟨-333876, 0, 0, 0⟩) else if q = 7 then (⟨157754, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩
  U := fun s q => if s = 2 then (if q = 2 then (⟨3662992, 0, 0, 0⟩) else if q = 3 then (⟨97712, 0, 0, 0⟩) else if q = 4 then (⟨326610, 106481, 0, 0⟩) else if q = 5 then (⟨326667, 28873, 0, 0⟩) else if q = 6 then (⟨244498, 59069, 0, 0⟩) else if q = 7 then (⟨-44596, 54155, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else if s = 3 then (if q = 3 then (⟨-1871600, 465537, 0, 0⟩) else if q = 4 then (⟨-342078, 50589, 0, 0⟩) else if q = 5 then (⟨269445, 38732, 0, 0⟩) else if q = 6 then (⟨7252, 0, 0, 44266⟩) else if q = 7 then (⟨-99220, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩
  bonus := fun s h r => if s = 2 then (0 + (if r = 0 then (-4217438) else if r = 1 then 0 else 0) + (if h > 1 then (if r = 0 then 1220864 else if r = 1 then 1870368 else 0) else 0) + (if h > 2 ∧ r = 1 then 1197415 else 0)) else if s = 3 then (9852825 - (if h ≥ 1 then 4351168 else 0) - (if h ≥ 2 then 2394830 else 0)) else 0
  target := 15488212

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

theorem margin5 : plan5.Margin := by decide +kernel

theorem checked5 : checked plan5 = true := by decide +kernel

end Wilf.Five
