import AdS4CFT3.ThermalHairPolarPhysicalAxis

/-!
# From real background geometry to the complex polar concomitant

The inputs here are the areal ODEs in the archive, real endpoint
limits, and the BF cut scale. In particular the geometrical coefficient
of H∧C in the current is not assumed to have its own independent law.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux
open Set Filter Complex
open scoped Topology

theorem enthalpy_from_metric {R γ : ℝ} {d s Z p : ℝ→ℝ} {r : ℝ}
    (rr : 0<r) (hs : HasDerivAt s (Z r-γ*r*(p r)^2*s r) r)
    (hZ : HasDerivAt Z (2*(d r+s r)/r^2-2*γ*(p r)^2*s r) r) :
    HasDerivAt (fun r : ℝ=>r^2*Z r/2-r*s r) (d r) r := by
  have q:=hasDerivAt_id' r
  apply ((((q.fun_pow 2).fun_mul hZ).div_const 2).fun_sub (q.fun_mul hs)).congr_deriv
  field_simp [rr.ne'];ring

theorem product_from_lapse {γ : ℝ} {d s Z p : ℝ→ℝ} {r : ℝ}
    (hd : HasDerivAt d (d r*γ*r*(p r)^2) r) (hs : HasDerivAt s (Z r-γ*r*(p r)^2*s r) r) :
    HasDerivAt (fun r=>d r*s r) (d r*Z r) r := by
  apply (hd.fun_mul hs).congr_deriv;ring

theorem background_of_real_jets {R : ℝ} {d s Z p b : ℝ→ℝ} (rp : 0<R) (sp : ∀r,R<r → 0<s r)
    (a : ∀r,R<r → HasDerivAt (fun r : ℝ=>r^2*Z r/2-r*s r) (d r) r)
    (k : ∀r,R<r → HasDerivAt (fun r : ℝ=>r^2*s r*p r) (r^2*d r*b r) r)
    (u : ∀r,R<r → HasDerivAt (fun r=>d r*s r) (d r*Z r) r) :
    Background R (reField d) (reField s) (reField Z) (reField p) (reField b) := by
  refine ⟨rp,fun r e=>Complex.ofReal_ne_zero.mpr (sp r e).ne',?_,?_,?_⟩
  · intro r e;simpa [reField,Function.comp_def] using (a r e).ofReal_comp
  · intro r e;simpa [reField,Function.comp_def] using (k r e).ofReal_comp
  · intro r e;simpa [reField,Function.comp_def] using (u r e).ofReal_comp

theorem background_of_areal_odes {R γ : ℝ} {d s Z p b : ℝ→ℝ} (rp : 0<R) (sp : ∀r,R<r → 0<s r)
    (ld : ∀r,R<r → HasDerivAt d (d r*γ*r*(p r)^2) r)
    (ss : ∀r,R<r → HasDerivAt s (Z r-γ*r*(p r)^2*s r) r)
    (rz : ∀r,R<r → HasDerivAt Z (2*(d r+s r)/r^2-2*γ*(p r)^2*s r) r)
    (kg : ∀r,R<r → HasDerivAt (fun r : ℝ=>r^2*s r*p r) (r^2*d r*b r) r) :
    Background R (reField d) (reField s) (reField Z) (reField p) (reField b) := by
  apply background_of_real_jets rp sp (fun r e=>enthalpy_from_metric (R:=R) (rp.trans e) (ss r e) (rz r e)) kg
  exact fun r e=>product_from_lapse (ld r e) (ss r e)

theorem infinity_of_enthalpy {d s Z p : ℝ→ℝ} {e₀ : ℝ}
    (v : Tendsto (fun r : ℝ=>s r/r^2) atTop (𝓝 1)) (l : Tendsto d atTop (𝓝 1))
    (n : Tendsto (fun r : ℝ=>r*(r*p r)) atTop (𝓝 0))
    (e : Tendsto (fun r : ℝ=>(r^2*Z r/2-r*s r)-r) atTop (𝓝 e₀)) :
    MetricInfinity (reField d) (reField s) (reField Z) (reField p) := by
  have E:Tendsto (fun r : ℝ=>(r^2*Z r/2-r*s r)/r) atTop (𝓝 1):=by
    apply (show Tendsto (fun r : ℝ=>((r^2*Z r/2-r*s r)-r)*r⁻¹+1) atTop (𝓝 1) by
      simpa only [mul_zero,zero_add] using (e.mul (tendsto_inv_atTop_zero (𝕜:=ℝ))).add_const 1).congr'
    filter_upwards [eventually_ne_atTop (0:ℝ)] with r nr;field_simp [nr] <;> ring
  constructor
  · simpa [reField,Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp v
  · change Tendsto (fun r=>(d r:ℂ)) atTop (𝓝 1)
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp l
  · simpa [reField,Function.comp_def,pow_two,mul_assoc] using Complex.continuous_ofReal.continuousAt.tendsto.comp n
  · simpa [reField,Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp E

theorem scale_of_real {log weight : ℝ→ℝ} (L : Tendsto log atTop atTop)
    (sq : ∀r : ℝ,0<r → (weight r)^2=r^3) : Scale (reField log) (reField weight) := by
  constructor
  · filter_upwards [L.eventually (eventually_ne_atTop (0:ℝ))] with r e using Complex.ofReal_ne_zero.mpr e
  · simpa [reField,Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_inv_atTop_zero (𝕜:=ℝ)).comp L)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with r e
    simpa [reField] using congrArg (fun x : ℝ=>(x:ℂ)) (sq r e)

theorem geometry_of_real_limits {R D k p₀ b₀ : ℝ} {d s Z p b : ℝ→ℝ}
    (hd : Tendsto d (𝓝[>]R) (𝓝 D)) (hs : Tendsto s (𝓝[>]R) (𝓝 0))
    (hz : Tendsto Z (𝓝[>]R) (𝓝 k)) (hp : Tendsto p (𝓝[>]R) (𝓝 p₀))
    (hb : Tendsto b (𝓝[>]R) (𝓝 b₀)) (row : k*p₀=D*b₀) :
    HorizonGeometry R (reField d) (reField s) (reField Z) (reField p) (reField b) D k p₀ b₀ := by
  constructor
  · apply tendsto_pi_nhds.mpr;intro i;fin_cases i <;> dsimp [geometry,geometryTip,reField]
    · exact Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · exact Complex.continuous_ofReal.continuousAt.tendsto.comp hd
    · simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hs
    · exact Complex.continuous_ofReal.continuousAt.tendsto.comp hz
    · exact Complex.continuous_ofReal.continuousAt.tendsto.comp hp
    · exact Complex.continuous_ofReal.continuousAt.tendsto.comp hb
  · exact_mod_cast row

#print axioms background_of_areal_odes
#print axioms infinity_of_enthalpy
end AdS4CFT3.Scalar.Thermal.Polar.Flux
