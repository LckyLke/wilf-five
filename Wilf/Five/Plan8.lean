module

public import Wilf.Five.Price

@[expose] public section

namespace Wilf.Five

set_option linter.unusedVariables false

def plan8 : Plan where
  kind := 8
  x := fun j => if j = 1 then (691) else if j = 2 then (517) else if j = 3 then (339) else if j = 4 then (339) else if j = 5 then (339) else if j = 6 then (339) else if j = 7 then (339) else if j = 8 then (319) else if j = 9 then (96) else 0
  mass := 0
  letters := 3371670
  axes := -3583999
  shift := 2886110
  step := 2175926
  L := fun s => if s = 1 then (344331) else if s = 2 then (229554) else if s = 3 then (-2080718) else 0
  P := fun s => if s = 4 then (496751) else 0
  Z := fun s j => if s = 1 then (if j = 1 then (254786) else 0) else if s = 2 then (if j = 1 then (183730) else 0) else if s = 3 then (if j = 1 then (176093) else 0) else if s = 4 then (if j = 1 then (25556) else 0) else 0
  E := fun s q => if s = 1 then (if q = 1 then (⟨-6234393, 0, 0, 0⟩) else if q = 2 then (⟨-370393, 1490429, 0, 0⟩) else if q = 3 then (⟨0, 872134, 0, 1831202⟩) else if q = 4 then (⟨19376, 581824, 2294136, 0⟩) else if q = 5 then (⟨0, 2793208, 0, 0⟩) else if q = 6 then (⟨0, 0, 471286, 0⟩) else ⟨0, 0, 0, 0⟩) else if s = 2 then (if q = 1 then (⟨2224688, 0, 0, 0⟩) else if q = 2 then (⟨-7966000, 0, 0, 0⟩) else if q = 3 then (⟨-1742087, 0, 0, 0⟩) else if q = 4 then (⟨-69397, 0, 0, 0⟩) else if q = 5 then (⟨184783, 0, 0, 0⟩) else if q = 7 then (⟨46192, 343430, 68902, 0⟩) else ⟨0, 0, 0, 0⟩) else if s = 3 then (if q = 2 then (⟨-130863, 0, 0, 0⟩) else if q = 3 then (⟨-1242667, 0, 0, 0⟩) else if q = 4 then (⟨-70324, 0, 0, 0⟩) else if q = 5 then (⟨-394609, 0, 0, 0⟩) else if q = 6 then (⟨-344568, 117395, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else if s = 4 then (if q = 3 then (⟨-942471, 273532, 0, 0⟩) else if q = 4 then (⟨246116, 0, 0, 0⟩) else if q = 5 then (⟨-124188, 0, 0, 0⟩) else if q = 6 then (⟨-248375, 0, 0, 0⟩) else if q = 7 then (⟨-124188, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩
  U := fun s q => if s = 2 then (if q = 2 then (⟨5034000, 0, 0, 0⟩) else if q = 3 then (⟨641289, 181754, 0, 0⟩) else if q = 4 then (⟨-171758, 199517, 0, 0⟩) else if q = 5 then (⟨-175094, 113500, 0, 0⟩) else if q = 6 then (⟨-68870, 68870, 0, 0⟩) else if q = 7 then (⟨-115095, 464, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else if s = 3 then (if q = 3 then (⟨712980, 171020, 0, 0⟩) else if q = 4 then (⟨-45276, 67981, 0, 19489⟩) else if q = 5 then (⟨129531, 51825, 12181, 0⟩) else if q = 6 then (⟨97271, 0, 89, 0⟩) else if q = 7 then (⟨-22862, 22862, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else if s = 4 then (if q = 4 then (⟨-594293, 0, 0, 0⟩) else if q = 5 then (⟨-165584, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩) else ⟨0, 0, 0, 0⟩
  bonus := fun s h r => 0
  target := 0

set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

theorem margin8 : plan8.Margin := by decide +kernel

theorem checked8 : checked plan8 = true := by decide +kernel

end Wilf.Five
