import AdS4CFT3.ThermalHairHomogeneousPhysicalBFEulerSystem

/-!
# Exact resonance subtraction of the physical homogeneous BF Euler system

For L=log(r/mu), set Q=N and P=X-L N. The true first-order
Euler equations imply Q'=[A Q+B(P+LQ)]/r and P'=-L Q'.
Both derivatives have a common integrable C/r² bound times
the two-component state norm, uniformly for bounded complex
frequency on the actual finite-hair exterior. The physical
logarithm has norm at most sqrt(r) on a sufficiently large
tail. This quantitative bound is derived from the exact
compactified potential and real BF scale, not assumed of
the asymptotic response.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def homogeneousBFSubtracted (μ:ℝ) (s:ℝ→ℝ) (ψ η:ℝ→ℂ) (r:ℝ):ℂ:=
  homogeneousBFValue ψ r-dynBFLog μ r*homogeneousBFNormal s ψ η r

def subtractedSlopeRow (P:PhysicalWeylProblem) (z:ℂ) (Y Q:ℝ→ℂ) (r:ℝ):ℂ:=
  ((homogeneousBFDrift P r:ℂ)*Q r+homogeneousBFMassRow P z r*(Y r+dynBFLog P.mu r*Q r))/(r:ℂ)

def subtractedValueRow (P:PhysicalWeylProblem) (z:ℂ) (Y Q:ℝ→ℂ) (r:ℝ):ℂ:=
  -dynBFLog P.mu r*subtractedSlopeRow P z Y Q r

theorem actual_homogeneous_BF_log_jet {r μ:ℝ} (rp:0<r) (mp:0<μ):
    HasDerivAt (dynBFLog μ) ((r:ℂ)⁻¹) r:=by
  have J:HasDerivAt (fun t:ℝ=>Real.log (t/μ)) (r⁻¹) r:=by
    apply ((Real.hasDerivAt_log (div_pos rp mp).ne').comp r ((hasDerivAt_id' r).div_const μ)).congr_deriv
    field_simp [rp.ne',mp.ne'] <;> ring
  change HasDerivAt (fun t:ℝ=>(Real.log (t/μ):ℂ)) ((r:ℂ)⁻¹) r
  simpa only [Complex.ofReal_inv] using J.ofReal_comp

theorem actual_homogeneous_subtracted_BF_rows (B:WeylBackground P)
    {z:ℂ} {ψ η:ℝ→ℂ}
    (H:RealOpticalMasterRows P.R z P.s (actualHomogeneousPotential P) ψ η)
    {r:ℝ} (hr:P.R<r):
    let Y:=homogeneousBFSubtracted P.mu P.s ψ η
    let Q:=homogeneousBFNormal P.s ψ η
    HasDerivAt Y (subtractedValueRow P z Y Q r) r∧
      HasDerivAt Q (subtractedSlopeRow P z Y Q r) r:=by
  obtain ⟨Xj,Qj⟩:=actual_homogeneous_BF_euler_rows B H hr
  let Y:=homogeneousBFSubtracted P.mu P.s ψ η
  let Q:=homogeneousBFNormal P.s ψ η
  have L:=actual_homogeneous_BF_log_jet (B.exterior.radius.trans hr) B.mupos
  have eq:homogeneousBFValue ψ r=Y r+dynBFLog P.mu r*Q r:=by
    unfold Y Q homogeneousBFSubtracted
    ring
  have N:HasDerivAt Q (subtractedSlopeRow P z Y Q r) r:=by
    unfold subtractedSlopeRow
    rw [←eq]
    exact Qj
  refine ⟨?_,N⟩
  apply (Xj.fun_sub (L.fun_mul N)).congr_deriv
  unfold subtractedValueRow Q
  ring

theorem actual_BF_log_sqrt_bound {μ:ℝ} (mp:0<μ):
    ∀ᶠ r in atTop,‖dynBFLog μ r‖≤Real.sqrt r:=by
  have H:Tendsto (fun r:ℝ=>‖dynBFLog μ r*((r:ℂ)/dynBFWeight r)‖) atTop (𝓝 (0:ℝ)):=by
    simpa only [norm_zero] using (actual_mixed_log_ratio mp).norm
  filter_upwards [eventually_gt_atTop (0:ℝ),
    H.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with r rp e
  have sp:0<Real.sqrt r:=Real.sqrt_pos.mpr rp
  have eq:‖dynBFLog μ r*((r:ℂ)/dynBFWeight r)‖=‖dynBFLog μ r‖/Real.sqrt r:=by
    unfold dynBFWeight
    rw [norm_mul,norm_div,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg rp.le,Real.norm_of_nonneg sp.le]
    field_simp [rp.ne',sp.ne']
  rw [eq] at e
  exact le_of_lt (by simpa only [one_mul] using (div_lt_iff₀ sp).mp e)

theorem subtracted_scalar_row_norm_bound
    {r C:ℝ} (rp:1≤r) (Cp:0≤C) {A B L Y Q:ℂ}
    (Ab:‖A‖≤C/r^2) (Bb:‖B‖≤C/r^2) (Lb:‖L‖≤Real.sqrt r):
    ‖-L*((A*Q+B*(Y+L*Q))/(r:ℂ))‖≤4*C/r^2*(‖Y‖+‖Q‖)∧
    ‖(A*Q+B*(Y+L*Q))/(r:ℂ)‖≤4*C/r^2*(‖Y‖+‖Q‖):=by
  have r0:0<r:=zero_lt_one.trans_le rp
  have s1:1≤Real.sqrt r:=Real.one_le_sqrt.mpr rp
  have lbound:0≤‖L‖:=norm_nonneg _
  have sum:‖A*Q+B*(Y+L*Q)‖≤(C/r^2)*(1+‖L‖)*(‖Y‖+‖Q‖):=by
    calc
      _ ≤ ‖A*Q‖+‖B*(Y+L*Q)‖:=norm_add_le _ _
      _ ≤ (C/r^2)*‖Q‖+(C/r^2)*(‖Y‖+‖L‖*‖Q‖):=by
        rw [norm_mul,norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right Ab (norm_nonneg _))
          (mul_le_mul Bb ((norm_add_le _ _).trans_eq (by rw [norm_mul])) (norm_nonneg _) (by positivity))
      _ ≤ _:=by
        have h:0≤(C/r^2)*‖L‖*‖Y‖:=by positivity
        linarith
  have square:(1+‖L‖)^2≤4*r:=by
    calc
      _ ≤ (2*Real.sqrt r)^2:=pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = 4*r:=by nlinarith [Real.sq_sqrt r0.le]
  let q:ℂ:=(A*Q+B*(Y+L*Q))/(r:ℂ)
  have Qb:‖q‖≤(C/r^2)*(1+‖L‖)*(‖Y‖+‖Q‖)/r:=by
    dsimp only [q]
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg r0.le]
    exact div_le_div_of_nonneg_right sum r0.le
  have large:(1+‖L‖)*‖q‖≤4*C/r^2*(‖Y‖+‖Q‖):=by
    calc
      _ ≤ (1+‖L‖)*((C/r^2)*(1+‖L‖)*(‖Y‖+‖Q‖)/r):=
        mul_le_mul_of_nonneg_left Qb (by positivity)
      _ = (C/r^3)*(‖Y‖+‖Q‖)*(1+‖L‖)^2:=by ring
      _ ≤ (C/r^3)*(‖Y‖+‖Q‖)*(4*r):=mul_le_mul_of_nonneg_left square (by positivity)
      _ = _ :=by field_simp [r0.ne'] <;> ring
  constructor
  · change ‖-L*q‖≤_
    rw [norm_mul,norm_neg]
    exact (mul_le_mul_of_nonneg_right (by linarith : ‖L‖≤1+‖L‖) (norm_nonneg _)).trans large
  · change ‖q‖≤_
    exact (by linarith [mul_nonneg lbound (norm_nonneg q)] :
      ‖q‖≤(1+‖L‖)*‖q‖).trans large

theorem actual_homogeneous_subtracted_row_uniform_bound (B:WeylBackground P)
    {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    (Z:ℝ) (Zp:0≤Z):
    ∃C a:ℝ,0≤C∧max P.R 1<a∧∀r≥a,∀z:ℂ,‖z‖≤Z→∀Y Q:ℝ→ℂ,
      ‖subtractedValueRow P z Y Q r‖≤C/r^2*(‖Y r‖+‖Q r‖)∧
      ‖subtractedSlopeRow P z Y Q r‖≤C/r^2*(‖Y r‖+‖Q r‖):=by
  obtain ⟨C,a,Cp,aa,H⟩:=actual_homogeneous_euler_coefficient_bound B T Z Zp
  obtain ⟨d,D⟩:=eventually_atTop.mp (actual_BF_log_sqrt_bound B.mupos)
  let b:=max a d
  refine ⟨4*C,b,by positivity,aa.trans_le (le_max_left a d),?_⟩
  intro r rb z hz Y Q
  have ra:a≤r:=(le_max_left a d).trans rb
  obtain ⟨A,Bb⟩:=H r ra z hz
  have logB:=D r ((le_max_right a d).trans rb)
  have r1:1≤r:=((le_max_right P.R 1).trans aa.le).trans ra
  have Ac:‖(homogeneousBFDrift P r:ℂ)‖≤C/r^2:=by exact_mod_cast A
  exact subtracted_scalar_row_norm_bound r1 Cp Ac Bb logB

#print axioms actual_homogeneous_subtracted_BF_rows
#print axioms actual_homogeneous_subtracted_row_uniform_bound
end AdS4CFT3.Scalar.Thermal.Homogeneous
