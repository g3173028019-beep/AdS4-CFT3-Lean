import AdS4CFT3.DiskQESCovariantRadialScaledJacobi

/-! # Actual five-component Jacobi matrix, reconstructed from its basis

The true normalized radial-background Hessian is a symmetric
real bilinear form, not just a quadratic diagonal identity.
Its exact finite five-component basis expansion is used to
transport the true mixed Lorentzian coefficients into bounded
measured physical Hilbert operators.
-/
noncomputable section
open Real Set
open scoped BigOperators
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

def radialScaledJacobiBilinear (t h p a : ℝ):
    ScaledNormalJet→ₗ[ℝ] ScaledNormalJet→ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (radialScaledHessianPair t h p a)
    (fun x y z=>by
      unfold radialScaledHessianPair radialScaledSecondPair radialScaledFirst
      simp only [Pi.add_apply];ring)
    (fun c x y=>by
      unfold radialScaledHessianPair radialScaledSecondPair radialScaledFirst
      simp only [Pi.smul_apply,smul_eq_mul];ring)
    (fun x y z=>by
      unfold radialScaledHessianPair radialScaledSecondPair radialScaledFirst
      simp only [Pi.add_apply];ring)
    (fun c x y=>by
      unfold radialScaledHessianPair radialScaledSecondPair radialScaledFirst
      simp only [Pi.smul_apply,smul_eq_mul];ring)

def scaledNormalBasis (i : Fin 5):ScaledNormalJet:=fun j=>if i=j then 1 else 0

theorem scaled_normal_basis_expansion (x : ScaledNormalJet):
    (∑i:Fin 5,x i • scaledNormalBasis i)=x := by
  funext j
  rw [Finset.sum_apply]
  simp [Pi.smul_apply,smul_eq_mul,scaledNormalBasis,mul_ite,Finset.sum_ite_eq']

theorem radial_scaled_hessian_matrix_expand (t h p a : ℝ) (x y : ScaledNormalJet):
    radialScaledHessianPair t h p a x y=
      ∑i:Fin 5,∑j:Fin 5,radialScaledHessianPair t h p a (scaledNormalBasis i) (scaledNormalBasis j)*x i*y j := by
  let B:=radialScaledJacobiBilinear t h p a
  change B x y=∑i:Fin 5,∑j:Fin 5,B (scaledNormalBasis i) (scaledNormalBasis j)*x i*y j
  calc
    B x y=B (∑i:Fin 5,x i • scaledNormalBasis i) (∑j:Fin 5,y j • scaledNormalBasis j):=by
      rw [scaled_normal_basis_expansion,scaled_normal_basis_expansion]
    _=∑i:Fin 5,∑j:Fin 5,B (scaledNormalBasis i) (scaledNormalBasis j)*x i*y j:=by
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

#print axioms radial_scaled_hessian_matrix_expand
end AdS4CFT3.DiskQES.Covariant
