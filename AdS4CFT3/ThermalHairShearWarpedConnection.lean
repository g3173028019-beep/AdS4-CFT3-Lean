import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# First metric variation of the Levi-Civita connection, axial perturbation

At a fixed event use intrinsic normal frames on the two-dimensional
Lorentzian orbit and on the unit hyperbolic fiber. The *warped*
four-dimensional Christoffels do not vanish. The freely specified
B_a, D_a B_b, V_i, ∇_i V_j are values of tensor jets at this event.
A direct variation of Γ for h_ai=r² B_a V_i gives the six possible
blocks below. This calculation does not use the wave equation or
assume an Einstein–vector projection.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.AxialGeometry

abbrev I := Fin 2
abbrev C := Sum I I
abbrev V1 := I→ℝ
abbrev V2 := I→I→ℝ

def signO (a : I) : ℝ := if a=0 then -1 else 1
def delta (i j : I) : ℝ := if i=j then 1 else 0

/-- Product normal frame, orbit and fiber slots labelled separately. -/
def inv (r : ℝ) : C→ℝ
  | .inl a => signO a
  | .inr _ => (r^2)⁻¹

def dg (r : ℝ) (dr : V1) : C→C→C→ℝ
  | .inl a,.inr i,.inr j => 2*r*dr a*delta i j
  | _,_,_ => 0

def hMetric (r : ℝ) (B V : V1) : C→C→ℝ
  | .inl a,.inr i => r^2*B a*V i
  | .inr i,.inl a => r^2*B a*V i
  | _,_ => 0

def dh (r : ℝ) (dr B V : V1) (DB DV : V2) : C→C→C→ℝ
  | .inl a,.inl b,.inr i => (2*r*dr a*B b+r^2*DB a b)*V i
  | .inl a,.inr i,.inl b => (2*r*dr a*B b+r^2*DB a b)*V i
  | .inr j,.inl a,.inr i => r^2*B a*DV j i
  | .inr j,.inr i,.inl a => r^2*B a*DV j i
  | _,_,_ => 0

def koszul (v : C→C→C→ℝ) (p m n : C) := v m n p+v n m p-v p m n

def gamma (r : ℝ) (dr : V1) (p m n : C) :=
  inv r p/2 * koszul (dg r dr) p m n

/-- δg⁻¹=−g⁻¹ h g⁻¹, contracted with ∂g, plus g⁻¹∂h. -/
def dGamma (r : ℝ) (dr B V : V1) (DB DV : V2) (p m n : C) :=
  inv r p/2*koszul (dh r dr B V DB DV) p m n -
  inv r p* ∑ l:C,hMetric r B V p l*gamma r dr l m n

def innerO (a b : V1) := ∑ i:I,signO i*a i*b i

/-- Cᵇₐ = r² Kₐᵇ/2 − r (Dᵇr) Bₐ. -/
def mixedC (r : ℝ) (dr B : V1) (DB : V2) (a b : I) :=
  r^2/2*signO b*(DB a b-DB b a)-r*signO b*dr b*B a

/-- P_ab = D_(a B_b) + 2 r_(a B_b)/r. -/
def mixedP (r : ℝ) (dr B : V1) (DB : V2) (a b : I) :=
  (DB a b+DB b a)/2+(dr a*B b+dr b*B a)/r

variable {r : ℝ} (dr B V : V1) (DB DV : V2)

private lemma select_delta (f : I→ℝ) (j : I) : ∑ i:I,f i*delta i j=f j := by
  simp [delta]

private lemma select_delta' (f : I→ℝ) (j : I) : ∑ i:I,f i*delta j i=f j := by
  simp [delta]

theorem connection_orbit (a b c : I) :
    dGamma r dr B V DB DV (.inl a) (.inl b) (.inl c)=0 := by
  simp [dGamma,inv,koszul,dh,hMetric,gamma,dg,Fintype.sum_sum_type]

theorem connection_orbit_mixed (hr : r≠0) (b a i : I) :
    dGamma r dr B V DB DV (.inl b) (.inl a) (.inr i)=mixedC r dr B DB a b*V i := by
  simp [dGamma,inv,koszul,dh,hMetric,gamma,dg,Fintype.sum_sum_type,mixedC,Fin.sum_univ_two,delta]
  fin_cases i <;> simp <;> field_simp <;> ring

theorem connection_angular_orbit (hr : r≠0) (i a b : I) :
    dGamma r dr B V DB DV (.inr i) (.inl a) (.inl b)=mixedP r dr B DB a b*V i := by
  simp [dGamma,inv,koszul,dh,hMetric,gamma,dg,Fintype.sum_sum_type,mixedP]
  field_simp <;> ring

theorem connection_orbit_angular (hr : r≠0) (a i j : I) :
    dGamma r dr B V DB DV (.inl a) (.inr i) (.inr j)=
      r^2/2*signO a*B a*(DV i j+DV j i) := by
  simp [dGamma,inv,koszul,dh,hMetric,gamma,dg,Fintype.sum_sum_type] <;> ring

theorem connection_angular_mixed (hr : r≠0) (i a j : I) :
    dGamma r dr B V DB DV (.inr i) (.inl a) (.inr j)=B a/2*(DV j i-DV i j) := by
  simp [dGamma,inv,koszul,dh,hMetric,gamma,dg,Fintype.sum_sum_type]
  field_simp <;> ring

theorem connection_angular (hr : r≠0) (i j k : I) :
    dGamma r dr B V DB DV (.inr i) (.inr j) (.inr k)=
      r*innerO dr B*delta j k*V i := by
  simp [dGamma,inv,koszul,dh,hMetric,gamma,dg,Fintype.sum_sum_type,innerO,Fin.sum_univ_two]
  field_simp <;> ring

theorem dh_symmetric (r : ℝ) (a b c : C) :
    dh r dr B V DB DV a b c=dh r dr B V DB DV a c b := by
  cases a <;> cases b <;> cases c <;> rfl

theorem dg_symmetric (r : ℝ) (a b c : C) : dg r dr a b c=dg r dr a c b := by
  cases a <;> cases b <;> cases c <;> simp [dg,delta,eq_comm]

theorem dGamma_symmetric (p m n : C) :
    dGamma r dr B V DB DV p m n=dGamma r dr B V DB DV p n m := by
  have eq (v : C→C→C→ℝ) (s : ∀ a b c,v a b c=v a c b) (l : C) :
      koszul v l m n=koszul v l n m:=by
    unfold koszul; rw [s l m n] <;> ring
  unfold dGamma gamma
  rw [eq _ (dh_symmetric dr B V DB DV r) p]
  congr 1; congr 1; apply Finset.sum_congr rfl; intro l _
  rw [eq _ (dg_symmetric dr r) l]

/-- The differentiated volume form is unchanged: δΓᴾ_MP=0
for each base or angular index. This removes the second derivative
of the connection trace in δRicci, without requiring field equations. -/
theorem connection_trace (hr : r≠0) (m : C) :
    ∑ p:C,dGamma r dr B V DB DV p m p=0 := by
  rw [Fintype.sum_sum_type]
  cases m with
  | inl a =>
    simp [connection_orbit,connection_angular_mixed dr B V DB DV hr]
  | inr i =>
    have eq (a : I) : dGamma r dr B V DB DV (.inl a) (.inr i) (.inl a)=
      mixedC r dr B DB a a*V i:=by
      rw [dGamma_symmetric]; exact connection_orbit_mixed dr B V DB DV hr a a i
    simp only [eq,connection_angular dr B V DB DV hr,Fin.sum_univ_two,innerO,mixedC]
    fin_cases i <;> simp [delta] <;> ring

#print axioms connection_orbit_mixed
#print axioms connection_trace
end AdS4CFT3.Scalar.Thermal.AxialGeometry
