module

public import Wilf.Five.Layers

@[expose] public section

namespace Wilf.Five

/-! Integer linear combinations. The price of an edge is a base value
    plus one nonnegative bonus for each height threshold above its target. -/

structure Rate where
  base : ℤ
  a : ℕ
  b : ℕ
  c : ℕ

def Rate.get (v : Rate) (h : ℕ) : ℤ :=
  v.base + (if h < 1 then (v.a : ℤ) else 0) +
    (if h < 2 then (v.b : ℤ) else 0) + (if h < 3 then (v.c : ℤ) else 0)

structure Plan where
  kind : ℕ
  x : ℕ → ℕ
  mass : ℕ
  letters : ℤ
  axes : ℤ
  shift : ℕ
  step : ℕ
  L : ℕ → ℤ
  P : ℕ → ℤ
  Z : ℕ → ℕ → ℕ
  E : ℕ → ℕ → Rate
  U : ℕ → ℕ → Rate
  bonus : ℕ → ℕ → ℕ → ℤ
  target : ℤ

structure Word where
  s : ℕ
  h : ℕ
  l : ℕ
  t : ℕ
  r : ℕ
  d : ℕ

def Word.b (p : Word) : ℕ := p.t + p.r + p.d

def marks (s t r : ℕ) : ℕ :=
  if t+r = 0 then 5-s else if t+r = 1 ∧ t = 0 then 1 else 0

def stepVal (s h d : ℕ) : ℤ :=
  (if 3 ≤ s ∧ 0 < h then (d : ℤ) else 0) - (if s = 4 then 3 else 0)

def zVal (i j : ℕ) (p : Word) : ℤ :=
  if p.s = i then ((if j ≤ p.h then (i : ℤ) else 0) -
    (if p.h = j then (p.l : ℤ) else 0)) else 0

namespace Plan

def rate (f : ℕ → ℕ → Rate) (s l h : ℕ) : ℤ :=
  if 2 ≤ l ∧ l ≤ 8 then (f s (l-1)).get h else 0

def flow (C : Plan) (p : Word) : ℤ :=
  let s := p.s
  let l := p.l
  let h := p.h
  let a := s - p.t
  let b := 4 - s - p.r
  (s : ℤ)*rate C.E s l h + (l : ℤ)*rate C.U s l h -
    ((a : ℤ)*rate C.E s (l+1) (h-1) +
     ((l-p.d+a : ℕ) : ℤ)*rate C.U s (l+1) (h-1) +
     (b : ℤ)*(rate C.E (s+1) (l+1) (h-1) + rate C.U (s+1) (l+1) (h-1)))

def layer (C : Plan) (j : ℕ) (p : Word) : ℤ :=
  (C.Z p.s j : ℤ) * zVal p.s j p

def lines (C : Plan) (p : Word) : ℤ :=
  (↑(4-p.s-p.r : ℕ) : ℤ)*C.L p.s - (p.t : ℤ)*C.L (p.s-1) +
      ((p.s : ℤ) - p.d)*C.P p.s

def graph (C : Plan) (p : Word) : ℤ :=
  if p.l = p.s then C.bonus p.s p.h p.r else 0

def cost (C : Plan) (p : Word) : ℤ :=
  C.mass + (if p.l = 1 then C.letters else 0) +
  (if p.s = 1 then (p.t : ℤ)*C.axes else 0) +
  (1 - (marks p.s p.t p.r : ℤ)) * C.shift +
  stepVal p.s p.h p.d * C.step +
  C.lines p + C.layer 1 p + C.layer 2 p + C.layer 3 p + C.graph p + C.flow p

def rhs (C : Plan) : ℤ :=
  15*(C.mass : ℤ) + 4*C.letters + 4*C.axes + 4*(C.shift : ℤ) + C.target

def sum9 (f : ℕ → ℕ) : ℕ := f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9

def sq (C : Plan) : ℕ := sum9 fun i => C.x i ^ 2

def credit (C : Plan) (b : ℕ) : ℕ :=
  sum9 fun i => if i ≤ b then C.x i else 0

def limit (C : Plan) (p : Word) : ℤ :=
  ((2000000*p.h*p.b + 2000*C.credit p.b : ℕ) : ℤ) - 3008000 - C.sq

def Good (C : Plan) (p : Word) : Prop := C.cost p ≤ C.limit p

def Margin (C : Plan) : Prop :=
  (C.sq : ℤ) + 1000*(sum9 C.x : ℤ) + 140625 < C.rhs + 1896000

instance (C : Plan) (p : Word) : Decidable (C.Good p) := by unfold Good; infer_instance
instance (C : Plan) : Decidable C.Margin := by unfold Margin; infer_instance

end Plan

/-- Kinds 0, 1..4, 5, 6, 7, 8 correspond to no triple,
one triple and three to six pairs, two, three, four triples, and a quadruple. -/
def allowed (k s h l r : ℕ) : Bool :=
  if k == 8 then l != s || (r == 0 && 4-s ≤ h)
  else s ≤ 3 && (s != 3 || r == 1) &&
    (k != 0 || (s ≤ 2 && (s != 2 || r == 2))) &&
    (k == 0 || k ≥ 5 || s != 2 || r != 0) &&
    (l != 1 || k < 5 || (2 ≤ h && (k < 6 || r == 0)))

def allTo : ℕ → (ℕ → Bool) → Bool
  | 0, f => f 0
  | n+1, f => f (n+1) && allTo n f

def inc (C : Plan) (s h t r d δ : ℕ) : Bool :=
  decide (C.cost ⟨s,h,10,t,r,d+δ⟩ ≤ C.cost ⟨s,h,9,t,r,d⟩ + ↑(2000000*h*δ : ℕ))

def cell (C : Plan) (s l h t r : ℕ) : Bool :=
  if (t+r == 4) != (h == 0) || !allowed C.kind s h l r then true
  else allTo (if t == 0 || t == s then 0 else l-s) fun u =>
    let d := if t == s then l else t+u
    decide (C.Good ⟨s,h,l,t,r,d⟩) &&
      (l != 9 || ((t == s || inc C s h t r d 0) && (t == 0 || inc C s h t r d 1)))

def segment (C : Plan) (s l : ℕ) : Bool :=
  allTo 4 fun h => allTo s fun t => allTo (4-s) fun r => cell C s l h t r

def checked (C : Plan) : Bool :=
  allTo 3 fun i => allTo (8-i) fun q => segment C (i+1) (i+1+q)

end Wilf.Five
