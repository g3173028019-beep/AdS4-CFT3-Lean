import AdS4CFT3.HydroElectricRNDyonicTensorHydroUniform
import AdS4CFT3.HydroElectricRNDyonicTensorCausalExistence
/-!
# The actual stress Kubo limit of hot dyonic AdS₄/CFT₃

For the globally defined, intrinsically renormalized retarded stress,
the two-sided real-frequency dissipative slope equals h². The proof
does not assume a Taylor expansion of the correlator or commute the
horizon and UV limits: the genuine unit-horizon source converges to one
uniformly through the full exterior. At nonzero frequency the flux
fixes the spectral slope divided by |source|², and its ω→0 limit gives
η/s=1/(4π) in the physical Einstein–Maxwell thermodynamic normalization.
-/
noncomputable section
open Set Filter Complex Real
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
open AdS4CFT3.Scalar.Thermal UV

lemma causal_axis (w:ℝ):(axis w).re≤0:=by simp [axis,Complex.mul_re]
lemma axis_size (w:ℝ):‖axis w‖=|w|:=by simp [axis,Real.norm_eq_abs]

lemma seed_with_source {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (w:ℝ):
    ∃H:ℝ→ℂ,∃s:ℂ,seed h n b (axis w) H ∧ingoing h H ∧shell h n b (axis w) H ∧Tendsto H atTop (𝓝 s):=by
  let bg:=jost_background hp hot
  have side:0≤(-(axis w)).re:=by simpa using neg_nonneg.mpr (causal_axis w)
  obtain ⟨H,E,M⟩:=bg.exists_master_seed side 1
  have D:=E.regular_derivative bg side
  have C:=E.continuous.continuousWithinAt (x:=h) (s:=Ioi h)
  have jet:=hasDerivWithinAt_Ici_of_tendsto_deriv (fun r (R:r∈Ioi h)=>(M.field r R).differentiableWithinAt) C self_mem_nhdsWithin D
  have S:=jost_shell hp hot M
  obtain ⟨s,L⟩:=source_exists hp S
  exact ⟨H,s,E,⟨E.continuous.continuousWithinAt,_,jet,D⟩,S,L⟩

lemma unit_horizon_ratio {h n b w:ℝ} {G s:ℂ} {H:ℝ→ℂ} (hp:0<h) (non:w≠0)
    (zero:s≠0) (E:seed h n b (axis w) H) (I:ingoing h H) (S:shell h n b (axis w) H)
    (L:Tendsto H atTop (𝓝 s)) (law:∀x T:ℂ,response h n b (axis w) x T↔T=x*G):
    -G.im/w=h^2/Complex.normSq s:=by
  obtain ⟨T,J,_⟩:=intrinsic_dictionary hp S L
  have out: T=s*G :=(law s T).mp ⟨H,I,S,L,J⟩
  have j:Tendsto (cut h n b w (fun r:ℝ=> -w^2*r) H) atTop (𝓝 T):=by rw [intrinsic_real];exact J
  have e:=spectral_identity hp non S I _ s T L j
  have conv:wedge s (s*G)=Complex.normSq s*G.im:=by
    unfold wedge;rw [Complex.normSq_apply];simp only [Complex.mul_re,Complex.mul_im];ring
  rw [out,conv,E.horizon,Complex.normSq_one,mul_one] at e
  apply (eq_div_iff (show Complex.normSq s≠0 from (Complex.normSq_pos.mpr zero).ne')).mpr
  linear_combination (norm:=ring) e

theorem stress_kubo {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b):
    ∃G:ℝ→ℂ,(∀w:ℝ,∀s T:ℂ,response h n b (axis w) s T↔T=s*G w) ∧
      Tendsto (fun w:ℝ=> -(G w).im/w) (𝓝[≠](0:ℝ)) (𝓝 (h^2)):=by
  classical
  choose G g using fun w:ℝ=>causal_solution hp hot (causal_axis w)
  choose H s E I S L using seed_with_source hp hot
  have abs0:Tendsto (fun w:ℝ=>|w|) (𝓝 0) (𝓝 0):=by simpa using (continuous_abs.continuousAt (x:=(0:ℝ))).tendsto
  have small:∀ᶠw:ℝ in 𝓝 0,widthCost h n b*|w|≤1/2:=by
    have t:=(abs0.const_mul (widthCost h n b));rw [mul_zero] at t
    exact (t.eventually_lt_const (by norm_num : (0:ℝ)<1/2)).mono (fun _ U=>U.le)
  have source:Tendsto s (𝓝 0) (𝓝 1):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun w=>norm_nonneg (s w-1)))
    · filter_upwards [small] with w W
      simpa only [axis_size] using uniform_source hp hot (causal_axis w) (E w) (L w) (by rw [axis_size];exact W)
    · simpa only [mul_zero] using abs0.const_mul (2*widthCost h n b)
  have sq:Tendsto (fun w=>Complex.normSq (s w)) (𝓝 0) (𝓝 1):=by
    simpa only [Function.comp_def,Complex.normSq_one] using Complex.continuous_normSq.continuousAt.tendsto.comp source
  have go:Tendsto (fun w:ℝ=>h^2/Complex.normSq (s w)) (𝓝[≠]0) (𝓝 (h^2)):=by
    have c:Tendsto (fun _:ℝ=>h^2) (𝓝 (0:ℝ)) (𝓝 (h^2)):=tendsto_const_nhds
    have q:=c.div sq one_ne_zero
    rw [div_one] at q
    exact (q.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))).congr' (Eventually.of_forall (fun _=>rfl))
  refine ⟨G,g,go.congr' ?_⟩
  have n:∀ᶠw:ℝ in 𝓝[≠]0,s w≠0:=(source.mono_left nhdsWithin_le_nhds).eventually_ne one_ne_zero
  filter_upwards [n,self_mem_nhdsWithin] with w ws wn
  exact (unit_horizon_ratio hp wn ws (E w) (I w) (S w) (L w) (g w)).symm

theorem entropy_kubo {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b):
    ∃G:ℝ→ℂ,(∀w:ℝ,∀s T:ℂ,response h n b (axis w) s T↔T=s*G w) ∧
      Tendsto (fun w:ℝ=>(-(G w).im/w)/entropy h) (𝓝[≠](0:ℝ)) (𝓝 (1/(4*Real.pi))):=by
  obtain ⟨G,g,k⟩:=stress_kubo hp hot
  have s:h^2/entropy h=1/(4*Real.pi):=by unfold entropy;field_simp [hp.ne',Real.pi_ne_zero]
  exact ⟨G,g,s ▸ k.div_const (entropy h)⟩

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
