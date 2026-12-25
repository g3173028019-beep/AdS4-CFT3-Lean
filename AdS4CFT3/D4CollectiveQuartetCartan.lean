import AdS4CFT3.D4CollectiveSupercurrentColor
import AdS4CFT3.D4CollectiveColorCartan

/-! # Cartan-dressing test of the actual rank-two kinetic quartet

The occupation q=3 of the wrapped-brane quartet must not be confused
with the number n of determinant-charged *copies* of its colored
kinetic symbol. One such current carries one determinant charge, not
three. In the standard product U(2)×U(2) global form an integral bare
CS flux neutralizes n copies iff k divides n. In particular k=2
enhancement by other monopole operators is not contradicted or
represented by a single copy of this particular charged tensor.

This only tests electric Cartan characters, not locality, dynamical
supersymmetry or interacting operator existence. Powers below are
powers of nonzero tested coefficients; physically distinct insertions
would have independent Grassmann slots, not an odd field squared. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveQuartetCartan
open MvPolynomial
open D4CollectiveSupercurrentColor (Fields colors candidate candidate_color)
open D4CollectiveSupercurrentSymbol (S)
open D4CollectiveColorCartan (left right)
open DibaryonCartanDressing (Flux Torus detChar monopole residual Cancels)

/-- A single local spin/color polarization of the current's
coefficient, before integration over either gauge group. -/
structure Experiment where
  boson : Fields
  spinor : Fields
  scalarMomentum : S
  spinorMomentum : S
  externalSpin : S

def readout (p : Experiment) :=
  eval p.externalSpin (candidate p.boson p.spinor p.scalarMomentum p.spinorMomentum)

def rotate (g h : Torus 2) (p : Experiment) : Experiment :=
  {p with boson:=colors (left g) (right h) p.boson,spinor:=colors (left g) (right h) p.spinor}

theorem character (g h : Torus 2) (p : Experiment) :
    readout (rotate g h p)=detChar g h*readout p := by
  simp only [readout,rotate,candidate_color,map_mul,eval_C,left,right,Matrix.det_diagonal,
    DibaryonCartanDressing.actual_determinants]

theorem nonzero : ∃ p,readout p≠0 := by
  obtain ⟨a,b,u,v,z,h⟩:=D4CollectiveSupercurrentColor.distinct_from_pure.2
  exact ⟨⟨a,b,u,v,z⟩,h⟩

/-- Independent tested positions of n current insertions. This lets
the phase be probed at nonzero coefficient even for a fermionic
current; there is no coincident operator-product assumption. -/
def product (n : ℕ) (p : Fin n→Experiment) := ∏ i,readout (p i)

theorem independent_phase (n : ℕ) (g h : Torus 2) (p : Fin n→Experiment) :
    product n (fun i=>rotate g h (p i))=(detChar g h)^n*product n p := by
  simp [product,character,Finset.prod_mul_distrib]

def neutral (k n : ℕ) (l r : Flux 2) : Prop :=
  ∀ (g h : Torus 2) (p : Fin n→Experiment),
    product n (fun i=>rotate g h (p i))*monopole k l r g h=product n p

theorem cancellation (k n : ℕ) (l r : Flux 2) : neutral k n l r ↔ Cancels k n l r := by
  constructor
  · intro e g h
    obtain ⟨X,hX⟩:=nonzero
    have q:=e g h (fun _=>X)
    rw [independent_phase] at q
    have nz:product n (fun _=>X)≠0:=Finset.prod_ne_zero_iff.mpr (fun _ _=>hX)
    apply mul_right_cancel₀ nz
    rw [one_mul,DibaryonCartanDressing.residual]
    linear_combination q
  · intro e g h p;rw [independent_phase]
    have q:=e g h
    change (detChar g h)^n*monopole k l r g h=1 at q
    calc
      _ = ((detChar g h)^n*monopole k l r g h)*product n p:=by ring
      _ = _:=by rw [q,one_mul]

theorem flux_weights (k n : ℕ) (l r : Flux 2) :
    neutral k n l r ↔ ∀ i,(k:ℤ)*l i= -(n:ℤ) ∧ (k:ℤ)*r i= -(n:ℤ) := by
  rw [cancellation,DibaryonCartanDressing.pointwise]

theorem all_copies (k n : ℕ) : (∃ l r,neutral k n l r) ↔ k∣n := by
  simpa only [cancellation] using DibaryonCartanDressing.exists_iff (N:=2) (by decide) k n

theorem single (k : ℕ) : (∃ l r,neutral k 1 l r) ↔ k=1 := by rw [all_copies,Nat.dvd_one]

theorem unique_single {l r : Flux 2} :
    neutral 1 1 l r ↔ l=(fun _=> -1) ∧ r=(fun _=> -1) := by
  rw [flux_weights]
  constructor
  · intro h;constructor
    · funext i;simpa using (h i).1
    · funext i;simpa using (h i).2
  · rintro ⟨rfl,rfl⟩ i;simp

theorem level_two : (¬∃ l r,neutral 2 1 l r) ∧ neutral 2 2 (fun _=> -1) (fun _=> -1) := by
  refine ⟨by rw [single];decide,?_⟩
  rw [flux_weights];norm_num

end AdS4CFT3.D4CollectiveQuartetCartan
#print axioms AdS4CFT3.D4CollectiveQuartetCartan.all_copies
#print axioms AdS4CFT3.D4CollectiveQuartetCartan.level_two
