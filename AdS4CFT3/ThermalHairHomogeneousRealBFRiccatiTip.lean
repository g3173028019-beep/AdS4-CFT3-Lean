import AdS4CFT3.ThermalHairHomogeneousRealBFRiccatiCore

/-!
# Genuine regular advanced seed dominates the homogeneous BF Riccati barrier

The true normalized ingoing field has psi=exp(n tau)b and
eta=exp(n tau)(n b+S c), b_H=R. Its real BF field and weighted
normal are exp(n tau) times strictly positive advanced data
near the tip. Their quotient tends to R/n, independently of
the redshift's divergent phase. For C>0 and n²>C this is
strictly below R/sqrt(n²-C). The exact global positive-pair
and supersolution results therefore apply to the actual
nonzero normalized finite-hair wave, not an assumed Riccati
branch or static nodal reference.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def realAdvancedBFValue (b:ℝ→ℂ) (r:ℝ):ℝ:=Real.sqrt r*(b r).re

def realAdvancedBFWeightedNormal (n:ℝ) (s:ℝ→ℝ) (b c:ℝ→ℂ) (r:ℝ):ℝ:=
  Real.sqrt r/r*(n*(b r).re+s r*(c r).re)+s r/r^2*(realAdvancedBFValue b r/2)

theorem homogeneous_BF_advanced_real_limits {R n:ℝ} (Rp:0<R)
    {s τ:ℝ→ℝ} {ψ η b c:ℝ→ℂ} {cH:ℂ}
    (A:HomogeneousAdvancedTrace R s τ (n:ℂ) ψ η b c R cH)
    (st:Tendsto s (𝓝[>]R) (𝓝 0)):
    Tendsto (realAdvancedBFValue b) (𝓝[>]R) (𝓝 (Real.sqrt R*R))∧
      Tendsto (realAdvancedBFWeightedNormal n s b c) (𝓝[>]R) (𝓝 (n*Real.sqrt R)):=by
  have r:Tendsto (fun r:ℝ=>r) (𝓝[>]R) (𝓝 R):=nhdsWithin_le_nhds
  have sqrt:Tendsto Real.sqrt (𝓝[>]R) (𝓝 (Real.sqrt R)):=
    Real.continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have b0:Tendsto (fun r=>(b r).re) (𝓝[>]R) (𝓝 R):=
    Complex.continuous_re.continuousAt.tendsto.comp A.size
  have c0:Tendsto (fun r=>(c r).re) (𝓝[>]R) (𝓝 cH.re):=
    Complex.continuous_re.continuousAt.tendsto.comp A.gradient
  have X:Tendsto (realAdvancedBFValue b) (𝓝[>]R) (𝓝 (Real.sqrt R*R)):=sqrt.mul b0
  refine ⟨X,?_⟩
  have W:=((sqrt.div r Rp.ne').mul ((b0.const_mul n).add (st.mul c0))).add
    ((st.div (r.pow 2) (pow_ne_zero 2 Rp.ne')).mul (X.div_const 2))
  have eq:Real.sqrt R/R*(n*R+0*cH.re)+0/R^2*(Real.sqrt R*R/2)=n*Real.sqrt R:=by
    field_simp [Rp.ne'] <;> ring
  rw [eq] at W
  exact W

theorem actual_homogeneous_BF_real_advanced_readouts {R n:ℝ} (Rp:0<R)
    {s τ:ℝ→ℝ} {ψ η b c:ℝ→ℂ} {cH:ℂ}
    (A:HomogeneousAdvancedTrace R s τ (n:ℂ) ψ η b c R cH)
    (sp:∀r>R,0<s r):
    ∀ᶠ r in 𝓝[>]R,
      (homogeneousBFValue ψ r).re=Real.exp (n*τ r)*realAdvancedBFValue b r∧
      (homogeneousBFWeightedNormal s ψ η r).re=Real.exp (n*τ r)*realAdvancedBFWeightedNormal n s b c r:=by
  filter_upwards [self_mem_nhdsWithin,A.field,A.normal] with r hr ef en
  have rp:R<r:=hr
  have phase:Complex.exp ((n:ℂ)*(τ r:ℂ))=(Real.exp (n*τ r):ℂ):=by
    rw [←Complex.ofReal_mul,Complex.ofReal_exp]
  rw [phase] at ef en
  have X:(homogeneousBFValue ψ r).re=Real.exp (n*τ r)*realAdvancedBFValue b r:=by
    unfold homogeneousBFValue realAdvancedBFValue
    rw [ef]
    simp [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    rw [phase]
    simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero]
    ring
  refine ⟨X,?_⟩
  rw [actual_homogeneous_weighted_normal_readout (Rp.trans rp) (sp r rp).ne',en]
  unfold realAdvancedBFWeightedNormal
  simp [Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.normSq_apply,←Complex.ofReal_pow,X]
  rw [phase]
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
  field_simp [(Rp.trans rp).ne'] <;> ring

theorem actual_homogeneous_BF_real_tip_positive_and_ratio {R n:ℝ}
    (Rp:0<R) (np:0<n)
    {s τ:ℝ→ℝ} {ψ η b c:ℝ→ℂ} {cH:ℂ}
    (A:HomogeneousAdvancedTrace R s τ (n:ℂ) ψ η b c R cH)
    (st:Tendsto s (𝓝[>]R) (𝓝 0)) (sp:∀r>R,0<s r):
    (∀ᶠ r in 𝓝[>]R,0<(homogeneousBFValue ψ r).re∧0<(homogeneousBFWeightedNormal s ψ η r).re)∧
      Tendsto (homogeneousRealBFRatio (fun r=>(homogeneousBFValue ψ r).re)
        (fun r=>(homogeneousBFWeightedNormal s ψ η r).re)) (𝓝[>]R) (𝓝 (R/n)):=by
  obtain ⟨X,W⟩:=homogeneous_BF_advanced_real_limits Rp A st
  have sr:=Real.sqrt_pos.mpr Rp
  have first:∀ᶠ r in 𝓝[>]R,0<realAdvancedBFValue b r:=
    X.eventually (Ioi_mem_nhds (mul_pos sr Rp))
  have second:∀ᶠ r in 𝓝[>]R,0<realAdvancedBFWeightedNormal n s b c r:=
    W.eventually (Ioi_mem_nhds (mul_pos np sr))
  have data:=actual_homogeneous_BF_real_advanced_readouts Rp A sp
  constructor
  · filter_upwards [data,first,second] with r h x w
    rw [h.1,h.2]
    exact ⟨mul_pos (Real.exp_pos _) x,mul_pos (Real.exp_pos _) w⟩
  · have Q:=X.div W (mul_pos np sr).ne'
    have v:Real.sqrt R*R/(n*Real.sqrt R)=R/n:=by field_simp [np.ne',sr.ne'] <;> ring
    rw [v] at Q
    apply Q.congr'
    filter_upwards [data,second] with r h w
    change realAdvancedBFValue b r/realAdvancedBFWeightedNormal n s b c r=(homogeneousBFValue ψ r).re/(homogeneousBFWeightedNormal s ψ η r).re
    rw [h.1,h.2]
    field_simp [(Real.exp_pos (n*τ r)).ne',w.ne'] <;> ring

theorem actual_homogeneous_large_growth_BF_ratio {P:PhysicalWeylProblem}
    (B:WeylBackground P)
    {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {τ:ℝ→ℝ} {n C:ℝ} (np:0<n) (Cp:0<C) (nc:C<n^2)
    (lower:∀r>P.R,-C≤actualHomogeneousDeformedPotential P r)
    {ψ η b c:ℝ→ℂ} {cH:ℂ}
    (H:RealOpticalMasterRows P.R (n:ℂ) P.s (actualHomogeneousPotential P) ψ η)
    (A:HomogeneousAdvancedTrace P.R P.s τ (n:ℂ) ψ η b c P.R cH):
    let x:=fun r=>(homogeneousBFValue ψ r).re
    let w:=fun r=>(homogeneousBFWeightedNormal P.s ψ η r).re
    (∀r>P.R,0<x r∧0<w r)∧(∀r>P.R,homogeneousRealBFRatio x w r<r/Real.sqrt (n^2-C))∧
      (∀r>P.R,deriv (homogeneousRealBFRatio x w) r≤r/P.s r):=by
  let x:=fun r=>(homogeneousBFValue ψ r).re
  let w:=fun r=>(homogeneousBFWeightedNormal P.s ψ η r).re
  have rows:=actual_homogeneous_real_parts_BF_pair B H
  obtain ⟨st,_⟩:=StaticFrequency.actual_horizon_real_speed_redshift_limits T B.geom
  obtain ⟨tip,ratio⟩:=actual_homogeneous_BF_real_tip_positive_and_ratio T.radius np A st T.speed
  have mass(r:ℝ)(hr:P.R<r):0<n^2+actualHomogeneousDeformedPotential P r:=by linarith [lower r hr]
  have global:=positive_real_BF_pair_global T.radius rows T.speed mass tip
  have Kp:0<Real.sqrt (n^2-C):=Real.sqrt_pos.mpr (sub_pos.mpr nc)
  have Klt:Real.sqrt (n^2-C)<n:=by
    nlinarith [Real.sq_sqrt (sub_nonneg.mpr nc.le),sq_nonneg (n-Real.sqrt (n^2-C))]
  have e:P.R/n<P.R/Real.sqrt (n^2-C):=div_lt_div_of_pos_left T.radius Kp Klt
  have rt0:Tendsto (fun r:ℝ=>r) (𝓝[>]P.R) (𝓝 P.R):=nhdsWithin_le_nhds
  have rt:Tendsto (fun r=>r/Real.sqrt (n^2-C)) (𝓝[>]P.R)
      (𝓝 (P.R/Real.sqrt (n^2-C))):=rt0.div_const _
  have barrier:∀ᶠ r in 𝓝[>]P.R,
      homogeneousRealBFRatio x w r<r/Real.sqrt (n^2-C):=ratio.eventually_lt rt e
  exact ⟨global,actual_real_BF_ratio_linear_barrier T.radius nc rows T.speed lower
      (fun r hr=>(global r hr).2) barrier,
    real_BF_ratio_upper_derivative T.radius rows T.speed mass (fun r hr=>(global r hr).2)⟩

#print axioms actual_homogeneous_BF_real_tip_positive_and_ratio
#print axioms actual_homogeneous_large_growth_BF_ratio
end AdS4CFT3.Scalar.Thermal.Homogeneous
