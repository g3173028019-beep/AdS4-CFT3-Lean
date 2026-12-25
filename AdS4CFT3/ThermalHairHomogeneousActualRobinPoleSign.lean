import AdS4CFT3.ThermalHairHomogeneousActualRealNormalization
import AdS4CFT3.ThermalHairHomogeneousPhysicalWeylSign

/-!
# Physical real Robin susceptibility has the same strict sign as Dirichlet

For actual normalized scalar BF coefficients α,β at Re z>0,
the two boundary conditions read β/α and α/(κ α−β).
Their imaginary parts share the same physical flux numerator
−Im(conj β α), but have different positive absolute-square
denominators. This proves the Robin anti-Herglotz sign and
the reality of the Robin response on the positive real axis.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex ComplexConjugate
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem BF_robin_imaginary_readout_identity (κ:ℝ) (α β:ℂ):
    (α/((κ:ℂ)*α-β)).im= -(conj β*α).im/Complex.normSq ((κ:ℂ)*α-β):=by
  rw [Complex.div_im,←sub_div]
  congr 1
  simp [Complex.mul_im,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.sub_re,
    Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem ActualHomogeneousJostData.actual_Robin_Weyl_strict_sign
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {z:ℂ} (zp:z∈openLaplace) (zi:z.im≠0) (κ:ℝ):
    z.im*(actualRobinResponse κ J.α J.β z).im<0:=by
  have W:=J.actual_Weyl_strict_sign B T zp zi
  unfold actualDirichletResponse at W
  rw [BF_dirichlet_imaginary_readout_identity,←mul_div_assoc] at W
  have sign:=neg_of_div_neg_left W (Complex.normSq_nonneg _)
  have rn:actualRobinSource κ J.α J.β z≠0:=((J.response B T).no_nonreal_growth z
    (show z∈closedLaplace from (show 0<z.re from zp).le) zi).2 κ
  unfold actualRobinResponse actualRobinSource
  rw [BF_robin_imaginary_readout_identity,←mul_div_assoc]
  exact div_neg_of_neg_of_pos sign (Complex.normSq_pos.mpr rn)

theorem ActualHomogeneousJostData.actual_Robin_Weyl_real_growth_axis
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {n:ℝ} (np:0≤n) (κ:ℝ):
    (actualRobinResponse κ J.α J.β (n:ℂ)).im=0:=by
  obtain ⟨A,B'⟩:=J.actual_real_BF_normalization B T np
  unfold actualRobinResponse actualRobinSource
  rw [BF_robin_imaginary_readout_identity]
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im,A,B',neg_zero,mul_zero,zero_mul,add_zero,zero_div]

#print axioms ActualHomogeneousJostData.actual_Robin_Weyl_strict_sign
#print axioms ActualHomogeneousJostData.actual_Robin_Weyl_real_growth_axis
end AdS4CFT3.Scalar.Thermal.Homogeneous
