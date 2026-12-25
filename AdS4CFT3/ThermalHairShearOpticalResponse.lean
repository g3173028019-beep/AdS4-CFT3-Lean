import AdS4CFT3.ThermalHairShearNoSourcePole

/-!
# Optical identity of the finite-hair separated odd radial pencil

For unit regular advanced-time amplitude the dissipative spectral
weight is exactly −Im χ=ω/(R² |j|²), where χ=π/j is determined by
the actual solution. The subtraction-height contact frees the real
part but cannot affect this equality. It applies at every nonzero
real frequency, not just in a hydrodynamic expansion. Embedding the
radial label into a compact quotient requires an admissible vector harmonic.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Shear
open Set Filter
open scoped Topology ComplexConjugate

variable {R k D0 : ℝ} {D S τ : ℝ→ℝ} {z : ℂ}

def susceptibility (R : ℝ) (S : ℝ→ℝ) (ψ : ℝ→ℂ) := boundaryMomentum R S ψ/boundarySource R S ψ

lemma oscillatory_unit_modulus (τ : ℝ→ℝ) (Z : z.re=0) (r : ℝ) :
    Complex.normSq (Jost.clockFactor z τ r)=1 := by
  rw [Complex.normSq_eq_norm_sq]; simp [Jost.clockFactor,Complex.norm_exp,Complex.mul_re,Z]

lemma purely_oscillatory_power (G : ArealData R k D0 D S τ) (q : ℝ) (Z : z.re=0) {r : ℝ} (e : R<r) :
    power z S (staticShear G q 1 z) r=Complex.normSq z/R^2 := by
  have H:=incoming_master G q 1 Z.ge
  have j:Tendsto (power z S (staticShear G q 1 z)) (𝓝[>]R) (𝓝 (Complex.normSq z/R^2)):=by
    apply (incoming_credit G q Z.ge).congr'
    filter_upwards [self_mem_nhdsWithin] with x p
    rw [staticShear,factorized_power G p (incoming_differentiable G q 1 Z.ge p),oscillatory_unit_modulus τ Z,one_mul]
  have c:Tendsto (power z S (staticShear G q 1 z)) (𝓝[>]R) (𝓝 (power z S (staticShear G q 1 z) r)):=by
    apply tendsto_const_nhds.congr'; filter_upwards [self_mem_nhdsWithin] with x p using H.power_conserved Z e p
  exact tendsto_nhds_unique c j

lemma imaginary_contact (Z : z.re=0) (u v : ℂ) (f : ℝ) :
    (star z*star (u-(f:ℂ)*v)*v).re=(star z*star u*v).re := by
  simp [Complex.mul_re,Complex.mul_im,Complex.star_def,Z]; ring

theorem optical_identity (G : ArealData R k D0 D S τ) (U : AdSEnd R D S) (q : ℝ) (Z : z.re=0) :
    let ψ:=staticShear G q 1 z
    (star z*star (boundaryMomentum R S ψ)*boundarySource R S ψ).re=Complex.normSq z/R^2 := by
  let ψ:=staticShear G q 1 z
  obtain ⟨src,π⟩:=(incoming_master G q 1 Z.ge).boundary_readout U
  have p:=Complex.continuous_re.continuousAt.tendsto.comp ((π.star.const_mul (star z)).mul src)
  apply tendsto_nhds_unique p
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop R] with x e
  change Complex.normSq z/R^2=(star z*star (ψ x-(height R S x:ℂ)*flux S ψ x)*flux S ψ x).re
  rw [imaginary_contact Z]; exact (purely_oscillatory_power G q Z e).symm

lemma spectral_quadrature (z u v : ℂ) (Z : z.re=0) (n : v≠0) :
    (star z*star u*v).re= -z.im*Complex.normSq v*(u/v).im := by
  let χ:=u/v
  change (star z*star u*v).re= -z.im*Complex.normSq v*χ.im
  have d:u=χ*v:=(div_mul_cancel₀ _ n).symm
  rw [d]
  simp [Complex.star_def,Complex.mul_re,Complex.mul_im,Complex.normSq_apply,Z]; ring

theorem dissipative_susceptibility (G : ArealData R k D0 D S τ) (U : AdSEnd R D S) (q : ℝ)
    (lapse : ∀ r,R<r → 0≤D r) (Z : z.re=0) (w : z.im≠0) :
    let ψ:=staticShear G q 1 z;
    -(susceptibility R S ψ).im=z.im/(R^2*Complex.normSq (boundarySource R S ψ)) := by
  let ψ:=staticShear G q 1 z
  have nz:z≠0:=fun e=>w (by rw [e]; rfl)
  have n:=nonzero_boundary_drive G U q Z.ge nz lapse
  have e:=optical_identity G U q Z
  change (star z*star (boundaryMomentum R S ψ)*boundarySource R S ψ).re=Complex.normSq z/R^2 at e
  rw [spectral_quadrature _ _ _ Z n,Complex.normSq_apply z,Z,zero_mul,zero_add] at e
  change -(boundaryMomentum R S ψ/boundarySource R S ψ).im=_
  have sn:=Complex.normSq_eq_zero.not.mpr n
  have rn:=G.optical.radius.ne'
  field_simp [rn] at e
  apply (eq_div_iff (mul_ne_zero (pow_ne_zero 2 rn) sn)).mpr
  dsimp only [ψ] at e ⊢
  linear_combination e

#print axioms optical_identity
#print axioms dissipative_susceptibility
end AdS4CFT3.Scalar.Thermal.Shear
