import AdS4CFT3.HydroSpectralGlobalRNAbsorptionBudget
import AdS4CFT3.HydroSpectralGlobalRNExperiment

/-!
# Which bare thermal cross-correlations have a finite total?

The universal diagonal continuum makes every nonzero same-source
Wightman total diverge. This does not imply divergence for a polarized
off-diagonal measurement. We give the sharp criterion for arbitrary
real bulk sources, and the absolutely convergent stress-current moment.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Mixed

theorem nonintegrable_linear_tail {f : ℝ → ℝ} {d : ℝ} (ne : d≠0)
    (lim : Tendsto (fun y:ℝ=>y*f y) atTop (𝓝 d)) (R : ℝ) : ¬IntegrableOn f (Ioi R) := by
  let A:=‖d‖/2
  have p:0<A := half_pos (norm_pos_iff.mpr ne)
  have T:Tendsto (fun y:ℝ=>y*‖f y‖) atTop (𝓝 ‖d‖) := lim.norm.congr' (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with y h
    rw [norm_mul,Real.norm_of_nonneg h.le])
  obtain ⟨r,hr⟩:=eventually_atTop.mp (T.eventually_const_lt (half_lt_self (norm_pos_iff.mpr ne)))
  let b:=max 1 (max r R)
  have one:1≤b := le_max_left ..
  have rr:r≤b := (le_max_left ..).trans (le_max_right ..)
  have Rb:R≤b := (le_max_right ..).trans (le_max_right ..)
  intro I
  have dom:=((I.mono_set (Ioi_subset_Ioi Rb)).norm.const_mul A⁻¹)
  apply not_integrableOn_Ioi_inv (a:=b)
  apply dom.mono' measurable_inv.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=b))] with y e
  have yb : b<y := e
  have yp:0<y := by linarith
  have lo:=hr y (rr.trans yb.le)
  rw [Real.norm_eq_abs,abs_inv,abs_of_pos yp,←div_eq_inv_mul]
  apply (le_div_iff₀ p).mpr
  rw [inv_mul_eq_div]; exact (div_le_iff₀ yp).mpr (by simpa only [mul_comm y] using lo.le)

theorem off_diagonal_obstruction {a ν β q : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0)
    (vn : ν≠0) (bp : 0<β) (u v : Source) (nz : uvMatrix a (q^2) ν u v≠0) (R : ℝ) :
    ¬IntegrableOn (noise ha ν β u v q) (Ioi R) :=
  nonintegrable_linear_tail (mul_ne_zero (by norm_num) nz) (thermal_uv ap ha vn bp qn u v) R

theorem bose_denominator_gap {β : ℝ} (b : 0<β) :
    ∃d>0,∀ω:ℝ,1≤|ω| → d≤|1-Real.exp (-β*ω)| := by
  let P:=1-Real.exp (-β); let N:=Real.exp β-1
  have pp:0<P := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr b))
  have np:0<N := sub_pos.mpr (Real.one_lt_exp_iff.mpr b)
  refine ⟨min P N,lt_min pp np,?_⟩; intro ω h
  by_cases p:0≤ω
  · rw [abs_of_nonneg p] at h
    have e:Real.exp (-β*ω)≤Real.exp (-β) := Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left h b.le])
    have g:P≤1-Real.exp (-β*ω) := sub_le_sub_left e _
    exact (min_le_left _ _).trans (g.trans (le_abs_self _))
  · rw [abs_of_neg (lt_of_not_ge p)] at h
    have e:Real.exp β≤Real.exp (-β*ω) := Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left h b.le])
    have g:N≤ -(1-Real.exp (-β*ω)) := by unfold N; linarith
    exact (min_le_right _ _).trans (g.trans (neg_le_abs _))

theorem noise_measurable {a ν β q : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0)
    (vn : ν≠0) (bp : 0<β) (u v : Source) : AEStronglyMeasurable (noise ha ν β u v q) volume := by
  let w:=Kubo.kernel β
  have C : Continuous (fun y:ℝ=>(w y)⁻¹) := (Kubo.kernel_continuous bp).inv₀ (fun y=>(Kubo.kernel_positive bp y).ne')
  have M:=(physical_kubo_weight ap ha qn vn bp u v).1.aestronglyMeasurable
  apply (C.aestronglyMeasurable.mul M).congr (ae_of_all _ _)
  intro x; change (w x)⁻¹*(w x*noise ha ν β u v q x)=_
  rw [inv_mul_cancel_left₀ (Kubo.kernel_positive bp x).ne']

/-- The criterion concerns ordinary absolute integrability of the bare
Wightman correlator, not conditional convergence with symmetric cutoffs. -/
theorem bare_noise_iff {a ν β q : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (vn : ν≠0) (bp : 0<β)
    (u v : Source) : Integrable (noise ha ν β u v q) ↔ uvMatrix a (q^2) ν u v=0 := by
  constructor
  · intro I
    by_contra n; exact off_diagonal_obstruction ap ha qn vn bp u v n 1 I.integrableOn
  intro z
  let F:=noise ha ν β u v q; let K:=band 1
  let M:=fun ω:ℝ=>ω*(boundary ha ν u v q ω).im
  have e : absorptionRemainder ha ν u v q=M := by funext y; simp [M,absorptionRemainder,z]
  have I:Integrable M := e ▸ absolute_first_moment ap ha qn vn u v
  obtain ⟨d,p,h⟩:=bose_denominator_gap bp
  rw [←integrableOn_univ,←union_compl_self K,integrableOn_union]
  refine ⟨finite_band_integrable ap ha vn bp qn u v 1,?_⟩
  have km:MeasurableSet K := measurableSet_Ioo
  have G:=(I.norm.const_mul (2/d)).integrableOn (s:=Kᶜ)
  apply G.mono' (noise_measurable ap ha qn vn bp u v).restrict
  filter_upwards [ae_restrict_mem (μ:=volume) km.compl] with ω n
  have one:1≤|ω| := by by_contra! w; exact n ((abs_lt.mp w):ω∈K)
  have wn:ω≠0 := abs_pos.mp (lt_of_lt_of_le zero_lt_one one)
  have wd:=h ω one
  rw [(full_frequency_pair ap ha vn bp qn u v ω).unsymmetrized bp.ne' wn]
  change ‖2*(boundary ha ν u v q ω).im/(1-Real.exp (-β*ω))‖≤2/d*‖ω*(boundary ha ν u v q ω).im‖
  rw [norm_div,norm_mul,norm_mul,Real.norm_eq_abs (1-Real.exp (-β*ω)),Real.norm_eq_abs ω]
  norm_num only [Real.norm_ofNat]
  calc 2*‖(boundary ha ν u v q ω).im‖/|1-Real.exp (-β*ω)|≤2*‖(boundary ha ν u v q ω).im‖/d :=
        div_le_div_of_nonneg_left (by positivity) p wd
       _≤2/d*(|ω| * ‖(boundary ha ν u v q ω).im‖) := by
         rw [div_mul_eq_mul_div]; apply (div_le_div_iff_of_pos_right p).mpr
         nlinarith only [mul_le_mul_of_nonneg_right one (norm_nonneg (boundary ha ν u v q ω).im)]

/-- The off-diagonal row has zero leading continuum, but its finite
signed absorption budget is nonzero and fixed by the charge mixing. -/
theorem stress_charge_budget {a ν β q : ℝ} (ap : 0<a) (ha : a<3) (qn : q≠0) (vn : ν≠0) (bp : 0<β) :
    Integrable (noise ha ν β metric electricSource q) ∧
    Integrable (fun ω:ℝ=>ω*(boundary ha ν metric electricSource q ω).im) ∧
    (∫ω:ℝ,ω*(boundary ha ν metric electricSource q ω).im)= -Real.pi*a*q^2/(2*ν) := by
  have U:uvMatrix a (q^2) ν metric electricSource=0 := by simp [metric,electricSource,uvMatrix]
  have V:secondMatrix a (q^2) ν metric electricSource= -(a*q^2)/(2*ν) := by simp [metric,electricSource,secondMatrix,neg_div]
  obtain ⟨I,E⟩:=first_absorption_sum ap ha qn vn metric electricSource
  have e:absorptionRemainder ha ν metric electricSource q=(fun ω:ℝ=>ω*(boundary ha ν metric electricSource q ω).im) := by
    funext y; simp [absorptionRemainder,U]
  rw [e] at I E; rw [V] at E
  refine ⟨(bare_noise_iff ap ha qn vn bp metric electricSource).mpr U,I,E.trans (by ring)⟩

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
