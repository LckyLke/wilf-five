module

public import Wilf.Five.Price

@[expose] public section

namespace Wilf.Five

set_option linter.unusedVariables false

def plan7 : Plan where
  kind := 7
  x := fun j => if j = 1 then (794) else if j = 2 then (518) else if j = 3 then (442) else if j = 4 then (442) else if j = 5 then (442) else if j = 6 then (442) else if j = 7 then (442) else if j = 8 then (257) else if j = 9 then (65) else 0
  mass := 0
  letters := -82715
  axes := -1706734
  shift := 2314665
  step := 0
  L := fun s => if s = 1 then (71821) else if s = 2 then (-341385) else 0
  P := fun s => if s = 3 then (100813) else 0
  Z := fun s j => if s = 1 then (if j = 1 then (439925) else 0) else if s = 2 then (if j = 1 then (179023) else 0) else if s = 3 then (if j = 1 then (609625) else if j = 2 then (524061) else if j = 3 then (310152) else 0) else 0
  E := fun s q => if s = 1 then (if q = 1 then (⟨30347, 0, 0, 0⟩) else if q = 2 then (⟨-731362, 1120152, 797630, 295595⟩) else if q = 3 then (⟨-352702, 1340020, 1008697, 0⟩) else if q = 4 then (⟨666068, 960215, 371451, 128281⟩) else if q = 5 then (⟨1404583, 0, 721432, 0⟩) else if q = 6 then (⟨0, 0, 1307517, 0⟩) else if q = 7 then (⟨50381, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else if s = 2 then (if q = 1 then (⟨-482539, 0, 0, 0⟩) else if q = 2 then (⟨-491768, 0, 0, 0⟩) else if q = 3 then (⟨-1220766, 0, 0, 0⟩) else if q = 4 then (⟨-1398781, 144393, 0, 0⟩) else if q = 5 then (⟨-1134308, 85916, 0, 0⟩) else if q = 6 then (⟨-22583, 0, 0, 0⟩) else if q = 7 then (⟨19193, 0, 24732, 0⟩) else ⟨0, 0, 0, 0⟩) else if s = 3 then (if q = 3 then (⟨-970848, 57042, 0, 0⟩) else if q = 4 then (⟨-681855, 0, 0, 0⟩) else if q = 5 then (⟨-388125, 0, 0, 0⟩) else if q = 6 then (⟨137695, 0, 0, 0⟩) else if q = 7 then (⟨245054, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩
  U := fun s q => if s = 2 then (if q = 2 then (⟨300819, 0, 0, 0⟩) else if q = 3 then (⟨649694, 68919, 0, 0⟩) else if q = 4 then (⟨614340, 0, 0, 0⟩) else if q = 5 then (⟨443284, 0, 0, 0⟩) else if q = 6 then (⟨45926, 40944, 0, 0⟩) else if q = 7 then (⟨-4798, 24517, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else if s = 3 then (if q = 3 then (⟨526839, 0, 0, 0⟩) else if q = 4 then (⟨316240, 12223, 0, 0⟩) else if q = 5 then (⟨108005, 0, 0, 35652⟩) else if q = 6 then (⟨-103270, 0, 0, 15454⟩) else if q = 7 then (⟨-104497, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩
  bonus := fun s h r => if s = 2 then (0 + (if r = 0 then 1184819 else if r = 1 then 0 else 0)) else if s = 3 then (-1248872) else 0
  target := 2113426

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

theorem margin7 : plan7.Margin := by decide +kernel

theorem checked7 : checked plan7 = true := by decide +kernel

end Wilf.Five
