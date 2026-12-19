module

public import Wilf.Five.Price

@[expose] public section

namespace Wilf.Five

set_option linter.unusedVariables false

def plan6 : Plan where
  kind := 6
  x := fun j => if j = 1 then (808) else if j = 2 then (531) else if j = 3 then (466) else if j = 4 then (466) else if j = 5 then (466) else if j = 6 then (466) else if j = 7 then (466) else if j = 8 then (181) else if j = 9 then (33) else 0
  mass := 0
  letters := -4328060
  axes := -1751728
  shift := 2567318
  step := 0
  L := fun s => if s = 1 then (29832) else if s = 2 then (-282095) else 0
  P := fun s => if s = 3 then (118377) else 0
  Z := fun s j => if s = 1 then (if j = 1 then (493682) else 0) else if s = 2 then (if j = 1 then (318086) else 0) else if s = 3 then (if j = 1 then (604586) else if j = 2 then (513344) else if j = 3 then (281478) else 0) else 0
  E := fun s q => if s = 1 then (if q = 1 then (⟨-4637718, 0, 0, 0⟩) else if q = 2 then (⟨978112, 481642, 0, 0⟩) else if q = 3 then (⟨7209, 120162, 1694383, 0⟩) else if q = 4 then (⟨-1309375, 1719656, 1477473, 0⟩) else if q = 5 then (⟨-83401, 1009064, 962091, 0⟩) else if q = 6 then (⟨1887754, 0, 0, 0⟩) else if q = 7 then (⟨0, 0, 1804310, 0⟩) else ⟨0, 0, 0, 0⟩) else if s = 2 then (if q = 1 then (⟨-582155, 0, 0, 0⟩) else if q = 2 then (⟨-7394944, 0, 0, 0⟩) else if q = 3 then (⟨-389533, 0, 0, 0⟩) else if q = 4 then (⟨-222900, 0, 23596, 0⟩) else if q = 5 then (⟨-1689971, 0, 0, 0⟩) else if q = 6 then (⟨-1418947, 0, 0, 0⟩) else if q = 7 then (⟨-74830, 0, 97845, 0⟩) else ⟨0, 0, 0, 0⟩) else if s = 3 then (if q = 2 then (⟨-5924196, 1304231, 0, 0⟩) else if q = 3 then (⟨1508230, 0, 0, 0⟩) else if q = 4 then (⟨-898384, 0, 0, 0⟩) else if q = 5 then (⟨-524754, 0, 0, 0⟩) else if q = 6 then (⟨-303804, 0, 0, 0⟩) else if q = 7 then (⟨165261, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩
  U := fun s q => if s = 2 then (if q = 2 then (⟨4837626, 14900, 0, 0⟩) else if q = 3 then (⟨27793, 199396, 0, 0⟩) else if q = 4 then (⟨118860, 0, 0, 0⟩) else if q = 5 then (⟨595939, 0, 0, 0⟩) else if q = 6 then (⟨433369, 0, 0, 0⟩) else if q = 7 then (⟨18708, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else if s = 3 then (if q = 3 then (⟨-1326683, 31041, 0, 0⟩) else if q = 4 then (⟨430758, 13572, 0, 0⟩) else if q = 5 then (⟨203189, 0, 0, 0⟩) else if q = 6 then (⟨87120, 0, 0, 9260⟩) else if q = 7 then (⟨-76770, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩
  bonus := fun s h r => if s = 2 then (0 + (if r = 0 then (-6123465) else if r = 1 then 0 else 0)) else if s = 3 then (12721640) else 0
  target := 19794525

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

theorem margin6 : plan6.Margin := by decide +kernel

theorem checked6 : checked plan6 = true := by decide +kernel

end Wilf.Five
