import AdS4CFT3.VaidyaMembraneNearExtremal

/-!
# The two-sided half-space HRT area in horizon-regular coordinates

On the translationally invariant Hartman–Maldacena sheet, one tangent
runs in the y direction and the other follows (v,z). In the actual
RN–AdS₄ metric its Gram determinant fixes the Lagrangian, its Killing
charge, and the first integral. The explicit ingoing branch has no
Schwarzschild-coordinate pole at the horizon. This is an extremal
sheet calculation, not a global comparison against arbitrary surfaces.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.ThermofieldHRT
open AdS4CFT3.VaidyaMembrane


def lapse := AdS4CFT3.VaidyaMembrane.Charged.f
def radQ (α z V Z : ℝ) := -lapse α z*V^2-2*V*Z
def areaRate (α z V Z : ℝ) := sqrt (radQ α z V Z)/z^2
def energy (α z V Z : ℝ) := (lapse α z*V+Z)/(z^2*sqrt (radQ α z V Z))
def radialPoly (α e z : ℝ) := lapse α z+e^2*z^4
def vPrime (α e z : ℝ) := -1/(sqrt (radialPoly α e z)*(sqrt (radialPoly α e z)+e*z^2))
def aPrime (α e z : ℝ) := 1/(z^2*sqrt (radialPoly α e z))

theorem full_Lorentz_gram (α z V Z : ℝ) :
    sqrt (AdS4CFT3.VaidyaMembrane.Charged.rnInner α z (vector V 0 0 Z) (vector V 0 0 Z)*AdS4CFT3.VaidyaMembrane.Charged.rnInner α z (vector 0 0 1 0) (vector 0 0 1 0)-
      AdS4CFT3.VaidyaMembrane.Charged.rnInner α z (vector V 0 0 Z) (vector 0 0 1 0)^2)=areaRate α z V Z := by
  have E : AdS4CFT3.VaidyaMembrane.Charged.rnInner α z (vector V 0 0 Z) (vector V 0 0 Z)*AdS4CFT3.VaidyaMembrane.Charged.rnInner α z (vector 0 0 1 0) (vector 0 0 1 0)-
      AdS4CFT3.VaidyaMembrane.Charged.rnInner α z (vector V 0 0 Z) (vector 0 0 1 0)^2=(1/z^2)^2*radQ α z V Z := by
    unfold AdS4CFT3.VaidyaMembrane.Charged.rnInner vector radQ lapse; dsimp; ring
  rw [E,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity : 0≤1/z^2)]
  unfold areaRate; ring

theorem killing_momentum {α z v k : ℝ} (Q : 0<radQ α z v k) :
    HasDerivAt (fun p=>areaRate α z p k) (-energy α z v k) v := by
  have H : HasDerivAt (fun p=>radQ α z p k) (-2*(lapse α z*v+k)) v := by
    apply ((((hasDerivAt_id' v).fun_pow 2).const_mul (-lapse α z)).fun_sub
      (((hasDerivAt_id' v).const_mul 2).mul_const k)).congr_deriv; ring
  apply ((H.sqrt Q.ne').div_const (z^2)).congr_deriv
  unfold energy; ring

theorem radial_first_integral {α z v k : ℝ} (Z : z≠0) (Q : 0<radQ α z v k) :
    k^2=radQ α z v k*radialPoly α (energy α z v k) z := by
  have R := sq_sqrt Q.le
  have S := (sqrt_pos.mpr Q).ne'
  unfold radialPoly energy
  rw [div_pow,mul_pow,R]
  field_simp [Q.ne',Z]
  unfold radQ; ring

theorem branch_id {α e z : ℝ} (ep : 0<e) (zp : 0<z) (P : 0<radialPoly α e z) :
    1+lapse α z*vPrime α e z=e*z^2/sqrt (radialPoly α e z) := by
  let h:=sqrt (radialPoly α e z)
  have hp : 0<h := sqrt_pos.mpr P
  have K : h^2=lapse α z+e^2*z^4 := sq_sqrt P.le
  have H : 0<h+e*z^2 := by positivity
  change 1+lapse α z*(-1/(h*(h+e*z^2)))=e*z^2/h
  field_simp [hp.ne',H.ne']
  linarith only [K]

theorem regular_spacelike {α e z : ℝ} (ep : 0<e) (zp : 0<z) (P : 0<radialPoly α e z) :
    radQ α z (vPrime α e z) 1=1/radialPoly α e z := by
  let h:=sqrt (radialPoly α e z)
  have hp : 0<h := sqrt_pos.mpr P
  have K : h^2=radialPoly α e z := sq_sqrt P.le
  have H : 0<h+e*z^2 := by positivity
  have F : lapse α z=h^2-(e*z^2)^2 := by unfold radialPoly at K; nlinarith only [K]
  change -lapse α z*(-1/(h*(h+e*z^2)))^2-2*(-1/(h*(h+e*z^2)))*1=1/radialPoly α e z
  rw [F,←K]; field_simp [hp.ne',H.ne']; ring

theorem actual_branch {α e z : ℝ} (ep : 0<e) (zp : 0<z) (P : 0<radialPoly α e z) :
    areaRate α z (vPrime α e z) 1=aPrime α e z ∧ energy α z (vPrime α e z) 1=e := by
  unfold areaRate energy aPrime; rw [regular_spacelike ep zp P,sqrt_div zero_le_one,sqrt_one]
  have H := branch_id ep zp P
  rw [add_comm] at H
  rw [H]
  field_simp [(sqrt_pos.mpr P).ne',zp.ne'] <;> simp

theorem horizon_finite (α : ℝ) {e : ℝ} (E : 0<e) :
    vPrime α e 1= -1/(2*e^2) ∧ aPrime α e 1=1/e := by
  have F : lapse α 1=0 := by simp [lapse,AdS4CFT3.VaidyaMembrane.Charged.f] <;> ring
  simp only [vPrime,aPrime,radialPoly,F,one_pow,mul_one,zero_add,sqrt_sq E.le,one_mul]
  constructor
  · ring
  · trivial

theorem subtracted_radial_identity {α e z : ℝ} (E : 0<e) (Z : 0<z) (P : 0<radialPoly α e z) :
    aPrime α e z-e*(-vPrime α e z)=1/(z^2*(sqrt (radialPoly α e z)+e*z^2)) := by
  unfold aPrime vPrime
  let h:=sqrt (radialPoly α e z)
  have hp : 0<h := sqrt_pos.mpr P
  have H : 0<h+e*z^2 := by positivity
  change 1/(z^2*h)-e*(-(-1/(h*(h+e*z^2))))=_
  change _=1/(z^2*(h+e*z^2))
  field_simp [hp.ne',H.ne',Z.ne'] <;> ring

#print axioms radial_first_integral
#print axioms actual_branch
#print axioms subtracted_radial_identity
end AdS4CFT3.ThermofieldHRT
