module

public import Wilf.Five.Masks
public import Wilf.Five.Plan0
public import Wilf.Five.Plan1
public import Wilf.Five.Plan2
public import Wilf.Five.Plan3
public import Wilf.Five.Plan4
public import Wilf.Five.Plan5
public import Wilf.Five.Plan6
public import Wilf.Five.Plan7
public import Wilf.Five.Plan8

@[expose] public section

namespace Wilf.Five

/-! A squarefree signature. The four triple entries are zero when absent
    and one plus the height capped at two when present. -/
structure Shape where
  full : Bool
  ab : Bool
  ac : Bool
  bc : Bool
  ad : Bool
  bd : Bool
  cd : Bool
  abc : ℕ
  abd : ℕ
  acd : ℕ
  bcd : ℕ

namespace Shape

def entry (D : Shape) (i : ℕ) : ℕ :=
  if i = 3 then D.ab.toNat else
  if i = 5 then D.ac.toNat else
  if i = 6 then D.bc.toNat else
  if i = 7 then D.abc else
  if i = 9 then D.ad.toNat else
  if i = 10 then D.bd.toNat else
  if i = 11 then D.abd else
  if i = 12 then D.cd.toNat else
  if i = 13 then D.acd else
  if i = 14 then D.bcd else
  if i = 15 then D.full.toNat else 1

def required (D : Shape) (a b : ℕ) : Bool := D.entry a == 0 || 0 < D.entry b

def closed (D : Shape) : Bool :=
  D.required 7 3 && D.required 7 5 && D.required 7 6 &&
  D.required 11 3 && D.required 11 9 && D.required 11 10 &&
  D.required 13 5 && D.required 13 9 && D.required 13 12 &&
  D.required 14 6 && D.required 14 10 && D.required 14 12 &&
  D.required 15 7 && D.required 15 11 && D.required 15 13 && D.required 15 14

def pairs (D : Shape) :=
  D.ab.toNat + D.ac.toNat + D.bc.toNat + D.ad.toNat + D.bd.toNat + D.cd.toNat

def triples (D : Shape) :=
  min 1 D.abc + min 1 D.abd + min 1 D.acd + min 1 D.bcd

def choose (D : Shape) : Plan :=
  if D.full then plan8 else
  if D.triples = 0 then plan0 else
  if D.triples = 1 then
    if D.pairs = 3 then plan1 else if D.pairs = 4 then plan2 else
    if D.pairs = 5 then plan3 else plan4
  else if D.triples = 2 then plan5 else if D.triples = 3 then plan6 else plan7

theorem plan_valid (D : Shape) :
    checked D.choose = true ∧ D.choose.Margin ∧ D.choose.L 0 = 0 := by
  unfold choose
  split_ifs
  · exact ⟨checked8,margin8,rfl⟩
  · exact ⟨checked0,margin0,rfl⟩
  · exact ⟨checked1,margin1,rfl⟩
  · exact ⟨checked2,margin2,rfl⟩
  · exact ⟨checked3,margin3,rfl⟩
  · exact ⟨checked4,margin4,rfl⟩
  · exact ⟨checked5,margin5,rfl⟩
  · exact ⟨checked6,margin6,rfl⟩
  · exact ⟨checked7,margin7,rfl⟩

def absent (D : Shape) (i j : ℕ) : ℕ :=
  if digit i j = 0 ∧ D.entry (i+2^j) = 0 then 1 else 0

def r (D : Shape) (i : ℕ) :=
  D.absent i 0 + D.absent i 1 + D.absent i 2 + D.absent i 3

def forced (D : Shape) (i k : ℕ) :=
  if submask i k && 0 < D.entry k then
    min 4 ((pop k + (D.entry k - 1)) - pop i) else 0

def low (D : Shape) (i : ℕ) :=
  max (max (D.forced i 7) (D.forced i 11))
      (max (D.forced i 13) (max (D.forced i 14) (D.forced i 15)))

def pay (D : Shape) (i h : ℕ) :=
  D.choose.bonus (pop i) h (D.r i) + (if pop i = 1 then D.choose.letters else 0)

def charge (D : Shape) (i : ℕ) : ℤ :=
  if D.entry i = 0 then 0 else D.pay i (D.low i)

def localCheck (D : Shape) (i : ℕ) : Bool :=
  if D.entry i = 0 then true else
    allowed D.choose.kind (pop i) (D.low i) (pop i) (D.r i) &&
    allTo 4 (fun h => h < D.low i || (pop i == 3 && D.entry i != min h 2 + 1) ||
      decide (D.pay i (D.low i) ≤ D.pay i h))

def addCharges (D : Shape) : ℕ → ℤ
  | 0 => 0
  | k+1 => D.addCharges k + D.charge (k+1)

def check (D : Shape) : Bool :=
  !D.closed || ((allTo 14 fun k => D.localCheck (k+1)) &&
     decide (D.choose.target + 4*D.choose.letters ≤ D.addCharges 15))

def both (f : Bool → Bool) := f false && f true

def batch (q : Bool) (a : ℕ) :=
  allTo 3 fun b => allTo 3 fun c => allTo 3 fun d =>
    both fun ab => both fun ac => both fun bc => both fun ad => both fun bd => both fun cd =>
      check ⟨q,ab,ac,bc,ad,bd,cd,a,b,c,d⟩

end Shape
end Wilf.Five
