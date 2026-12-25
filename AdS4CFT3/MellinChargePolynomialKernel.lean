import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic
/-!
# Checked dense polynomials for symbolic charge calculations

The old symbolic charge theorem proves existence of a rational germ; it
does not compute the leading coefficient after cancellations. Here polynomials
are dense lists with exact rational coefficients, allowing Lean to compute
small Mack/charge rows. A Euclidean cancellation is only a proposal: the next
module verifies its two-polynomial cross identity before using it. No gcd or
external CAS correctness is treated as an axiom.
-/
namespace AdS4CFT3.MellinChargePolynomialKernel
open Polynomial Filter
abbrev P := List ℚ

def trim : P → P
  | [] => []
  | a::t =>
    let q := trim t
    if q=[] ∧ a=0 then [] else a::q

def eval (x : ℚ) : P → ℚ
  | [] => 0
  | a::p => a+x*eval x p

def plus : P → P → P
  | [],p => p
  | p,[] => p
  | a::p,b::q => (a+b)::plus p q

def scale (a : ℚ) (p : P) : P := p.map (a*·)
def neg (p : P) : P := scale (-1) p
def times : P → P → P
  | [],_ => []
  | a::p,q => plus (scale a q) (0::times p q)

theorem eval_trim (p : P) (x : ℚ) : eval x (trim p)=eval x p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [trim]
    split_ifs with h
    · simp only [eval]; rw [←ih,h.1,h.2]; simp [eval]
    · simp only [eval,ih]

theorem eval_plus (p q : P) (x : ℚ) : eval x (plus p q)=eval x p+eval x q := by
  induction p generalizing q with
  | nil => simp [plus,eval]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,eval]
    | cons b q => simp only [plus,eval,ih]; ring

theorem eval_scale (a : ℚ) (p : P) (x : ℚ) : eval x (scale a p)=a*eval x p := by
  induction p with
  | nil => simp [scale,eval]
  | cons b p ih => change a*b+x*eval x (scale a p) = _; rw [ih,eval]; ring

theorem eval_times (p q : P) (x : ℚ) : eval x (times p q)=eval x p*eval x q := by
  induction p with
  | nil => simp [times,eval]
  | cons a p ih => rw [times,eval_plus,eval_scale,eval,ih,eval]; ring

/-- Standard polynomial semantics used only to justify behavior on the
physical large-charge tail, not for implementing arithmetic. -/
noncomputable def poly : P → ℚ[X]
  | [] => 0
  | a::p => C a + X * poly p

theorem eval_poly (p : P) (x : ℚ) : (poly p).eval x=eval x p := by
  induction p with
  | nil => simp [poly,eval]
  | cons a p ih => simp only [poly,Polynomial.eval_add,eval_C,eval_mul,eval_X,ih,eval]

theorem poly_cons_zero (a : ℚ) (p : P) : poly (a::p)=0 ↔ a=0 ∧ poly p=0 := by
  constructor
  · intro h
    have e:=congrArg (fun f:ℚ[X]=>f.eval 0) h
    simp only [poly,Polynomial.eval_add,eval_C,eval_mul,eval_X,zero_mul,add_zero,eval_zero] at e
    refine ⟨e,?_⟩
    rw [poly,e,C_0,zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left Polynomial.X_ne_zero
  · rintro ⟨rfl,h⟩; simp [poly,h]

theorem trim_zero (p : P) : trim p=[] ↔ poly p=0 := by
  induction p with
  | nil => simp [trim,poly]
  | cons a p ih =>
    rw [poly_cons_zero]
    simp only [trim]
    split_ifs with h
    · simp [h.2,ih.mp h.1]
    · have h' : ¬(a=0 ∧ poly p=0) := fun e=>h ⟨ih.mpr e.2,e.1⟩
      simp [h']

theorem ev_zero {p : P} (E : trim p=[]) (x : ℚ) : eval x p=0 := by
  rw [←eval_poly,(trim_zero p).1 E]; simp

theorem eventually_nonzero {p : P} (E : trim p≠[]) :
    ∀ᶠ x : ℚ in atTop, eval x p≠0 := by
  have u : poly p≠0 := fun z=>E ((trim_zero _).2 z)
  filter_upwards [Polynomial.eventually_atTop_not_isRoot u] with x hx
  exact (show (poly p).eval x≠0 from hx) ∘ (eval_poly p x).trans

/-- Exact polynomial equality certificate, independent of how the two
sides were proposed or simplified. -/
theorem equal_of_trim {p q : P} (H : trim p=trim q) (x : ℚ) : eval x p=eval x q := by
  rw [←eval_trim p x,←eval_trim q x,H]

/-- Shifted, scaled monomial: dense storage with low coefficients first. -/
def shift (n : ℕ) (p : P) : P := List.replicate n 0 ++ p

/-- Bounded long division. It is safe to use merely as a search routine:
if it fails, the independent product-identity check rejects its output. -/
def divisionLoop (b : P) : ℕ → P → P → P × P
  | 0, r, q => (q,r)
  | fuel+1, r, q =>
    if b=[] ∨ r.length < b.length then (q,r)
    else
      let k:=r.length-b.length
      let c:=r.getLastD 0/b.getLastD 0
      let s:=shift k (scale c b)
      divisionLoop b fuel (trim (plus r (neg s))) (plus q (shift k [c]))

def divide (a b : P) : P × P :=
  divisionLoop (trim b) (a.length+1) (trim a) []

def gcdLoop : ℕ → P → P → P
  | 0, a,_ => a
  | t+1, a,b =>
    if b=[] then a
    else gcdLoop t b (divide a b).2

def common (a b : P) : P := gcdLoop (b.length+2) (trim a) (trim b)

/-- Normalize the arbitrary overall scale to a monic denominator.
The division candidate remains untrusted until the cross product is checked. -/
def candidate (a b : P) : P × P :=
  let g:=common a b
  let A:=(divide a g).1
  let B:=(divide b g).1
  let k:=(B.getLastD 0)⁻¹
  (trim (scale k A),trim (scale k B))

end AdS4CFT3.MellinChargePolynomialKernel
