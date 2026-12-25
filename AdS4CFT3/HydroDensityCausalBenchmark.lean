import AdS4CFT3.HydroSpectralDispersionModel

/-!
# Explicit global causal benchmark for the thermal static-dispersion interface

A relaxational pole plus a propagating resonance pair realizes the
separate diffusive and acoustic scales. Widths are strictly positive
at nonzero momentum; all poles lie in the lower half-plane. The finite-q
dispersion law is **proved** from the holomorphic functions by ordinary
absolutely convergent integration, not supplied as an experimental axiom.
The model has an unrestricted ultraviolet tail and is not a global RN
solution or a claim about microscopic CFT dynamics.
-/
noncomputable section
set_option maxHeartbeats 650000
open Real Complex Filter Set MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.Benchmark

def relax (w : ℝ) (z : ℂ) : ℂ := 1/((w:ℂ)-I*z)
def relaxKernel (w ω : ℝ) : ℝ := 1/(w^2+ω^2)

theorem relax_analytic {w : ℝ} (wp : 0<w) {z : ℂ} (zp : 0≤z.im) :
    AnalyticAt ℂ (relax w) z := by
  have n : (w:ℂ)-I*z≠0 := by
    intro e; have h := congrArg Complex.re e
    simp [Complex.mul_re] at h; linarith
  unfold relax; fun_prop (disch := exact n)

theorem relax_parts (w ω : ℝ) :
    (relax w (ω:ℂ)).re=w/(w^2+ω^2) ∧ (relax w (ω:ℂ)).im=ω/(w^2+ω^2) := by
  unfold relax
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  constructor <;> ring_nf

theorem relax_integrable {w : ℝ} (wp : 0<w) : Integrable (relaxKernel w) := by
  have e : relaxKernel w=line (1/w) w := by
    funext ω; unfold relaxKernel line; field_simp [wp.ne']
  rw [e]; exact line_integrable _ wp

theorem relax_mass {w : ℝ} (wp : 0<w) :
    (∫ ω, relaxKernel w ω)=π/w := by
  have e : relaxKernel w=line (1/w) w := by
    funext ω; unfold relaxKernel line; field_simp [wp.ne']
  rw [e,line_mass _ wp]; ring

def response (h b d γ c q : ℝ) (z : ℂ) : ℂ :=
  ((h^2*q^2:ℝ):ℂ)*relax (d*q^2) z +
    ((b*c*q:ℝ):ℂ)*Dispersive.polePair (c*q) (γ*q^2) z

def realResponse (h b d γ c q ω : ℝ) : ℂ := response h b d γ c q (ω:ℂ)

def budgetKernel (h b d γ c q ω : ℝ) : ℝ :=
  h^2*q^2*relaxKernel (d*q^2) ω +
    b*c*q*Dispersive.kernel (c*q) (γ*q^2) ω

theorem analytic_response {h b d γ c q : ℝ} (dp : 0<d) (gp : 0<γ) (qn : q≠0)
    {z : ℂ} (zp : 0≤z.im) : AnalyticAt ℂ (response h b d γ c q) z :=
  (analyticAt_const.fun_mul (relax_analytic (mul_pos dp (sq_pos_of_ne_zero qn)) zp)).add
    (analyticAt_const.fun_mul (Dispersive.pair_holomorphic _ (mul_pos gp (sq_pos_of_ne_zero qn)) zp))

theorem absorption {h b d γ c q : ℝ} (gp : 0<γ) (ω : ℝ) :
    (realResponse h b d γ c q ω).im = ω*budgetKernel h b d γ c q ω := by
  by_cases qn : q=0
  · simp [realResponse,response,budgetKernel,qn]
  by_cases wn : ω=0
  · subst ω
    have e := Dispersive.boundary_absorption (c*q) (γ*q^2) (0:ℝ)
    have e' : (Dispersive.polePair (c*q) (γ*q^2) ((0:ℝ):ℂ)).im=0 := by
      rw [e]; simp [Dispersive.den]
    simp only [realResponse,response,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,add_zero,(relax_parts _ _).2,e',zero_div,mul_zero,add_zero]
  have p := Dispersive.divided (c*q) (mul_pos gp (sq_pos_of_ne_zero qn)) wn
  have p' : (Dispersive.polePair (c*q) (γ*q^2) (ω:ℂ)).im=
      Dispersive.kernel (c*q) (γ*q^2) ω*ω := (div_eq_iff wn).mp p
  simp only [realResponse,response,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,add_zero,(relax_parts _ _).2,p',budgetKernel,relaxKernel]
  ring

theorem kernel_positive {h b d γ c q : ℝ} (bn : 0≤b) (gp : 0<γ) (qn : q≠0)
    (ω : ℝ) : 0≤budgetKernel h b d γ c q ω := by
  unfold budgetKernel
  apply add_nonneg
  · unfold relaxKernel; positivity
  · unfold Dispersive.kernel
    rw [← mul_div_assoc]
    have pos : 0≤b*c*q*(4*(c*q)*(γ*q^2)) := by
      rw [show b*c*q*(4*(c*q)*(γ*q^2))=4*b*(c*q)^2*γ*q^2 by ring]; positivity
    exact div_nonneg pos (mul_pos (Dispersive.den_pos _ _ (mul_pos gp (sq_pos_of_ne_zero qn)))
      (Dispersive.den_pos _ _ (mul_pos gp (sq_pos_of_ne_zero qn)))).le

theorem budget_integrable {h b d γ c q : ℝ} (dp : 0<d) (gp : 0<γ) (qn : q≠0) :
    Integrable (budgetKernel h b d γ c q) :=
  ((relax_integrable (mul_pos dp (sq_pos_of_ne_zero qn))).const_mul (h^2*q^2)).add
    ((Dispersive.kernel_integrable (c*q) (mul_pos gp (sq_pos_of_ne_zero qn))).const_mul (b*c*q))

theorem budget_mass {h b d γ c q : ℝ} (dp : 0<d) (gp : 0<γ) (qn : q≠0) :
    (∫ ω, budgetKernel h b d γ c q ω) = π*(realResponse h b d γ c q 0).re := by
  have dd := mul_pos dp (sq_pos_of_ne_zero qn)
  have gg := mul_pos gp (sq_pos_of_ne_zero qn)
  have i₁ : Integrable (fun ω => h^2*q^2*relaxKernel (d*q^2) ω) := (relax_integrable dd).const_mul _
  have i₂ : Integrable (fun ω => b*c*q*Dispersive.kernel (c*q) (γ*q^2) ω) :=
    (Dispersive.kernel_integrable _ gg).const_mul _
  unfold budgetKernel
  rw [integral_add i₁ i₂,integral_const_mul,integral_const_mul,relax_mass dd,Dispersive.kernel_mass _ gg]
  have er := (relax_parts (d*q^2) (0:ℝ)).1
  have erv : (relax (d*q^2) 0).re=1/(d*q^2) := by
    rw [← Complex.ofReal_zero,er]; simp only [zero_pow (by decide : 2≠0), add_zero]
    field_simp [dp.ne',qn]
  simp only [realResponse,response,Complex.ofReal_zero,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Dispersive.static_value,erv]
  ring


/-- A positive Wightman completion of this causal toy response. We divide
by the nonvanishing entire real thermal kernel rather than the Bose
denominator, so the ω=0 value is also defined continuously. -/
def forward (β h b d γ c q ω : ℝ) :=
  (2/β)*budgetKernel h b d γ c q ω/Kubo.kernel β ω
def reverse (β h b d γ c q ω : ℝ) :=
  Real.exp (-β*ω)*forward β h b d γ c q ω

theorem measured_pair {β : ℝ} (hb : 0<β) (h b d : ℝ) {γ : ℝ} (gp : 0<γ)
    (c q ω : ℝ) :
    Gibbs.PairAt β ω (forward β h b d γ c q ω) (reverse β h b d γ c q ω)
      (realResponse h b d γ c q ω).im := by
  constructor
  · rfl
  · rw [absorption gp]; unfold reverse forward
    by_cases z : ω=0
    · simp [z]
    · rw [Kubo.kernel,ite_eq_right z]
      have en := Gibbs.thermal_ne hb.ne' z
      have pair : (1-Real.exp (-β*ω))*((2/β)*budgetKernel h b d γ c q ω/
          ((1-Real.exp (-β*ω))/(β*ω)))=2*(ω*budgetKernel h b d γ c q ω) := by
        rw [div_div_eq_mul_div,← mul_div_assoc]
        apply (div_eq_iff en).mpr
        field_simp [hb.ne']
      linarith only [pair]

theorem genuine_dispersion {β h b d γ c : ℝ} (hb : 0<β) (dp : 0<d) (gp : 0<γ)
    (q : ℕ → ℝ) (qn : ∀ n, q n≠0) :
    StaticDispersion β (realResponse h b d γ c)
      (forward β h b d γ c) (reverse β h b d γ c) q := by
  have ae (n : ℕ) : (fun ω => (realResponse h b d γ c (q n) ω).im/ω) =ᵐ[volume]
      budgetKernel h b d γ c (q n) := by
    filter_upwards [volume.ae_ne (0:ℝ)] with ω wn
    rw [absorption gp]; field_simp [wn]
  exact ⟨fun n => ae_of_all _ (fun ω => measured_pair hb h b d gp c (q n) ω),
    fun n => (budget_integrable dp gp (qn n)).congr (ae n).symm,fun n => by
      rw [integral_congr_ae (ae n),budget_mass dp gp (qn n)]; field_simp [Real.pi_ne_zero]⟩

end AdS4CFT3.Planar.Hydro.Spectral.Benchmark
