import AdS4CFT3.D4FluxTTConstraintWeylCommutators
import AdS4CFT3.D4FluxOrdinaryPolynomialOrbit

/-! # The shifted angular operator as a polynomial Clifford rotation sum

The full Clifford anticommutator reduces half the antisymmetrized
orbital generator to X-slash D−Euler before any restriction to the
sphere. Its evaluation coincides with the true rotation Dirac
from the independently checked polynomial orbit derivatives. -/
noncomputable section
namespace AdS4CFT3.D4FluxPolynomialOrbitalOperator
open D4FluxRaritaWeylCliffordAlgebra
open D4FluxTTConstraintWeylCommutators (L L_apply)
variable {V:Type*} [AddCommGroup V] [Module ℂ V]
theorem orbital (A:Ops V) (f:V):
    L A f=(1/2:ℂ) • (∑i:Axis,∑j:Axis,A.Γ i (A.Γ j
      (A.X i (A.deriv j f)-A.X j (A.deriv i f)))):=by
  let U:=∑i:Axis,∑j:Axis,A.X i (A.Γ i (A.Γ j (A.deriv j f)))
  let W:=∑i:Axis,∑j:Axis,A.X j (A.Γ i (A.Γ j (A.deriv i f)))
  have Z:W=∑i:Axis,∑j:Axis,A.X i (A.Γ j (A.Γ i (A.deriv j f))):=Finset.sum_comm
  have H:U+W=(2:ℂ) • Euler A f:=by
    rw [Z,Euler_apply,Finset.smul_sum]
    unfold U
    simp only [←Finset.sum_add_distrib,←map_add,A.ΓΓ]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hij;simp [Ne.symm hij]
    · simp
  have UX:U=slash A (D A f):=by simp [U,slash_apply,D_apply,map_sum]; exact Finset.sum_comm
  rw [L_apply,←UX]
  have R:(∑i:Axis,∑j:Axis,A.Γ i (A.Γ j
      (A.X i (A.deriv j f)-A.X j (A.deriv i f))))=U-W:=by
    simp only [map_sub,←A.XΓ,Finset.sum_sub_distrib,U,W]
  rw [R]
  have HW:W=(2:ℂ) • Euler A f-U:=eq_sub_of_add_eq (by rwa [add_comm] at H)
  rw [HW]
  module

open D4FluxRaritaActualPolynomialOps (F actual dp_apply x_apply gp_apply)
open D4FluxOrdinaryPolynomialOrbit (orbit)
open D4FluxOrdinarySphereContinuousCore (Fun evF)
open D4FluxOrdinarySpinorGreen (gammaC angular)
open D4FluxRealSphereRotationalGreen (generator)
theorem eval_gamma (a:Axis) (f:F):evF (actual.Γ a f)=gammaC a (evF f):=by
  funext c s
  change D4FluxRealSpherePolynomialDensity.evalPoly (D4FluxRaritaActualPolynomialOps.gp a f c s)=_
  rw [gp_apply,map_mul]
  rw [show D4FluxRealSpherePolynomialDensity.evalPoly
      (MvPolynomial.C (D4FluxEightCliffordChiralRealization.roots
        (D4FluxEightCliffordChiralRealization.phase c a s))) =
      (D4FluxEightCliffordChiralRealization.roots
        (D4FluxEightCliffordChiralRealization.phase c a s)) • 1 by
      ext n;simp [D4FluxRealSpherePolynomialDensity.eval_apply]]
  rw [smul_mul_assoc,one_mul]
  rfl
theorem eval_orbit (i j:Axis) (f:F):evF (actual.X i (actual.deriv j f)-
    actual.X j (actual.deriv i f))=orbit f i j:=by
  funext c s
  rfl
theorem continuous_T (f:F):evF (L actual f)=angular (evF f) (orbit f)+(7/2:ℂ) • evF f:=by
  rw [orbital,map_smul,map_sum]
  simp only [map_sum,eval_gamma,eval_orbit,angular,sub_add_cancel]
end D4FluxPolynomialOrbitalOperator
#print axioms AdS4CFT3.D4FluxPolynomialOrbitalOperator.continuous_T
