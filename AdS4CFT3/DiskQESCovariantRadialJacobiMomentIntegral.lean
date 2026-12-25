import AdS4CFT3.DiskQESCovariantRadialWeakCompactModeVector
import AdS4CFT3.DiskQESAngularWeakFourierHeightMoments

/-! # Exact angular moment pairing of arbitrary weak normal components

The actual bilinear Jacobi coefficient form commutes with
finite-dimensional component integration at fixed physical
depth. This is the analytic bridge needed to project an
arbitrary measured weak (not assumed single-mode) solution
against an actual compact Fourier test pair.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped BigOperators
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

theorem radial_scaled_hessian_left_expand (t h p a:ℝ) (x y:ScaledNormalJet):
    radialScaledHessianPair t h p a x y=
      ∑i:Fin 5,x i*radialScaledHessianPair t h p a (scaledNormalBasis i) y := by
  let B:=radialScaledJacobiBilinear t h p a
  change B x y=∑i:Fin 5,x i*B (scaledNormalBasis i) y
  calc
    B x y=B (∑i:Fin 5,x i • scaledNormalBasis i) y:=by rw [scaled_normal_basis_expansion]
    _=∑i:Fin 5,x i*B (scaledNormalBasis i) y:=by simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

theorem radial_scaled_hessian_right_mix (t h p a:ℝ) (x y z:ScaledNormalJet) (c d:ℝ):
    radialScaledHessianPair t h p a x (c • y+d • z)=
      c*radialScaledHessianPair t h p a x y+d*radialScaledHessianPair t h p a x z:=by
  let B:=radialScaledJacobiBilinear t h p a
  change B x (c • y+d • z)=c*B x y+d*B x z
  simp only [map_add,map_smul,smul_eq_mul]

theorem radial_jacobi_weighted_moment_integrable {μ:Measure ℝ}
    (t h p a:ℝ) (g:Fin 5→ℝ→ℝ) (w:ℝ→ℝ) (y:ScaledNormalJet)
    (I:∀i,Integrable (fun φ=>g i φ*w φ) μ):
    Integrable (fun φ=>w φ*radialScaledHessianPair t h p a (fun i=>g i φ) y) μ:=by
  have E:(fun φ=>w φ*radialScaledHessianPair t h p a (fun i=>g i φ) y)=
      fun φ=>∑i:Fin 5,(g i φ*w φ)*radialScaledHessianPair t h p a (scaledNormalBasis i) y:=by
    funext φ
    rw [radial_scaled_hessian_left_expand,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [E]
  exact integrable_finsetSum _ (fun i _=>(I i).mul_const _)

theorem radial_jacobi_weighted_moment_integral {μ:Measure ℝ}
    (t h p a:ℝ) (g:Fin 5→ℝ→ℝ) (w:ℝ→ℝ) (y:ScaledNormalJet)
    (I:∀i,Integrable (fun φ=>g i φ*w φ) μ):
    (∫φ,w φ*radialScaledHessianPair t h p a (fun i=>g i φ) y ∂μ)=
      radialScaledHessianPair t h p a (fun i=>∫φ,g i φ*w φ ∂μ) y:=by
  have E:(fun φ=>w φ*radialScaledHessianPair t h p a (fun i=>g i φ) y)=
      fun φ=>∑i:Fin 5,(g i φ*w φ)*radialScaledHessianPair t h p a (scaledNormalBasis i) y:=by
    funext φ
    rw [radial_scaled_hessian_left_expand,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [E,integral_finsetSum _ (fun i _=>(I i).mul_const _),radial_scaled_hessian_left_expand]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_mul_const]

theorem radial_jacobi_two_weight_moment_integral {μ:Measure ℝ}
    (t h p a:ℝ) (g:Fin 5→ℝ→ℝ) (w z:ℝ→ℝ) (y v:ScaledNormalJet)
    (I:∀i,Integrable (fun φ=>g i φ*w φ) μ)
    (J:∀i,Integrable (fun φ=>g i φ*z φ) μ):
    (∫φ,radialScaledHessianPair t h p a (fun i=>g i φ) (w φ • y+z φ • v) ∂μ)=
      radialScaledHessianPair t h p a (fun i=>∫φ,g i φ*w φ ∂μ) y+
      radialScaledHessianPair t h p a (fun i=>∫φ,g i φ*z φ ∂μ) v:=by
  simp_rw [radial_scaled_hessian_right_mix]
  rw [integral_add (radial_jacobi_weighted_moment_integrable t h p a g w y I)
    (radial_jacobi_weighted_moment_integrable t h p a g z v J),
    radial_jacobi_weighted_moment_integral t h p a g w y I,
    radial_jacobi_weighted_moment_integral t h p a g z v J]

#print axioms radial_jacobi_two_weight_moment_integral
end AdS4CFT3.DiskQES.Covariant
