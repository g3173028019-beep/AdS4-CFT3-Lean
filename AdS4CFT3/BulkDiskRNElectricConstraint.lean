import AdS4CFT3.BulkDiskRNCoordinates
import AdS4CFT3.BulkDiskMaxwellMode
import AdS4CFT3.BulkDiskEinsteinConstraint

/-!
# Recovering the RN electric normalization from the geometric constraint

This calculation uses the full time-symmetric exterior slice, not its
FG Taylor expansion. For dZ/du=−Z√f/L its two warp derivatives are
W′=√f/L and W″=−Zf′/(2L²). The true scalar curvature then reads
R^(3)+6/L²=(2Zf′−6f+6)/L². Contracting the Maxwell tensor with
the unit normal independently fixes the charge coefficient. Only
the Hamiltonian constraint is needed for this disk comparison.
-/
noncomputable section
open Real Set
open scoped BigOperators
namespace AdS4CFT3.BulkDiskModular.RN

def staticLapse (m q z : ℝ) := 1+perturb m q z
def staticSlope (m q z : ℝ) := -3*m*z^2+4*q*z^3
def properHeight (L : ℝ) (Z : ℝ→ℝ) (u : ℝ) := log (L/Z u)
def properRate (L : ℝ) (f Z : ℝ→ℝ) (u : ℝ) := sqrt (f (Z u))/L

theorem lapse_radial_deriv (m q z : ℝ) : HasDerivAt (staticLapse m q) (staticSlope m q z) z := by
  have i:=hasDerivAt_id' z
  apply ((((i.fun_pow 3).const_mul (-m)).fun_add ((i.fun_pow 4).const_mul q)).const_add 1).congr_deriv
  unfold staticSlope; ring

theorem proper_first {L u : ℝ} {f Z : ℝ→ℝ} (LP : 0<L) (zp : 0<Z u)
    (P : HasDerivAt Z (-Z u*sqrt (f (Z u))/L) u) :
    HasDerivAt (properHeight L Z) (properRate L f Z u) u := by
  apply (((hasDerivAt_const u L).fun_div P zp.ne').log (div_ne_zero LP.ne' zp.ne')).congr_deriv
  unfold properRate; field_simp [LP.ne',zp.ne'] <;> ring

theorem proper_second {L u : ℝ} {f Z : ℝ→ℝ} {p : ℝ} (LP : 0<L) (fp : 0<f (Z u))
    (P : HasDerivAt Z (-Z u*sqrt (f (Z u))/L) u) (F : HasDerivAt f p (Z u)) :
    HasDerivAt (properRate L f Z) (-Z u*p/(2*L^2)) u := by
  apply (((F.comp u P).sqrt fp.ne').div_const L).congr_deriv
  simp only [Function.comp_apply]; field_simp [LP.ne',(sqrt_pos.2 fp).ne'] <;> ring

theorem exterior_curvature {L z : ℝ} (LP : 0<L) (Z : 0<z) {f : ℝ} (F : 0<f) (p : ℝ) :
    scalarCurv ((L/z)^2) (sqrt f/L) (-z*p/(2*L^2))+6/L^2=(2*z*p-6*f+6)/L^2 := by
  rw [actual_spatial_R (sq_pos_of_pos (div_pos LP Z))]
  have s:=sq_sqrt F.le
  field_simp [LP.ne'] <;> ring_nf <;> rw [s] <;> ring

theorem RN_curvature {L z : ℝ} (LP : 0<L) (Z : 0<z) (m q : ℝ) (F : 0<staticLapse m q z) :
    scalarCurv ((L/z)^2) (sqrt (staticLapse m q z)/L) (-z*staticSlope m q z/(2*L^2))+6/L^2=
      2*q*z^4/L^2 := by
  rw [exterior_curvature LP Z F]; unfold staticLapse staticSlope perturb; ring

def invWeight (f : ℝ) (i : Fin 4) := if i=0 then -1/f else if i=3 then f else 1
def blackInner (L z f : ℝ) (U V : Vec) :=
  L^2/z^2*(-f*(U 0)*(V 0)+U 1*V 1+U 2*V 2+U 3*V 3/f)
def observer (L z f : ℝ) := v4 (z/(L*sqrt f)) 0 0 0
def electricMode (e : ℝ) : Maxwell.Mode := ⟨e,0,0⟩
def invariantF (L z f e : ℝ) :=
  (z^2/L^2)^2*∑i:Fin 4,∑k:Fin 4,invWeight f i*invWeight f k*Maxwell.component (electricMode e) i k^2
def measuredStress (L z f g2 e : ℝ) := let n:=observer L z f
  (1/g2)*((z^2/L^2)*(∑i:Fin 4,invWeight f i*Maxwell.field (electricMode e) n (Maxwell.frame i)^2)-
    blackInner L z f n n/4*invariantF L z f e)

theorem normal_unit {L z f : ℝ} (LP : 0<L) (Z : 0<z) (F : 0<f) :
    blackInner L z f (observer L z f) (observer L z f)= -1 := by
  simp [blackInner,observer,v4]
  field_simp [LP.ne',Z.ne',(sqrt_pos.2 F).ne'] <;> ring_nf <;> rw [sq_sqrt F.le]

theorem electric_norm {f : ℝ} (F : 0<f) (L z e : ℝ) :
    invariantF L z f e = -2*(z^2/L^2)^2*e^2 := by
  simp [invariantF,Fin.sum_univ_four,Maxwell.component,Maxwell.field,Maxwell.cov,Maxwell.frame,invWeight,electricMode]
  field_simp [F.ne'] <;> ring

theorem measured_electric {L z f g2 : ℝ} (LP : 0<L) (Z : 0<z) (F : 0<f) (g : 0<g2) (e : ℝ) :
    measuredStress L z f g2 e=z^4*e^2/(2*g2*L^4) := by
  unfold measuredStress; dsimp only; rw [normal_unit LP Z F,electric_norm F]
  simp [Fin.sum_univ_four,Maxwell.field,Maxwell.cov,Maxwell.frame,invWeight,electricMode,observer,v4]
  field_simp [LP.ne',g.ne',(sqrt_pos.2 F).ne'] <;> ring_nf <;> rw [sq_sqrt F.le] <;> ring

theorem constraint_fixes_charge {L z g2 : ℝ} (LP : 0<L) (Z : 0<z) (g : 0<g2)
    (G m q e : ℝ) (F : 0<staticLapse m q z) :
    (scalarCurv ((L/z)^2) (sqrt (staticLapse m q z)/L) (-z*staticSlope m q z/(2*L^2))+6/L^2=
      16*π*G*measuredStress L z (staticLapse m q z) g2 e) ↔ q=4*π*G*e^2/(g2*L^2) := by
  rw [RN_curvature LP Z m q F,measured_electric LP Z F g]
  field_simp [LP.ne',Z.ne',g.ne']
  constructor <;> intro H <;> first | nlinarith only [H] | linear_combination (norm:=ring_nf) H

#print axioms proper_second
#print axioms RN_curvature
#print axioms measured_electric
#print axioms constraint_fixes_charge
end AdS4CFT3.BulkDiskModular.RN
