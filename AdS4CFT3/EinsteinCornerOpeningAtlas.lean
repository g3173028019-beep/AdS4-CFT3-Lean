import AdS4CFT3.EinsteinCornerSmoothAngle

/-!
# Every convex opening has exactly one dilatation-invariant wedge branch

Blowing up the angular Poisson peak by y=u x fixes the domain and
eliminates the singular endpoint at u=0. At every x the integrand
strictly decreases with u=1/H: one factor is nonincreasing and the
other strictly decreasing. Thus the formal solution does not leave
a separate branch-selection hypothesis for 0<Ω<π. This identifies
the unique member of the scale-invariant connected family; it is not
a hidden comparison with nonsymmetric global Plateau competitors.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.EinsteinCorner

def profileDamp (u x : ℝ) :=
  sqrt (((1+u^2)/(1+u^2*(1+x^2)))*(1+u^2*(2+x^2))⁻¹)
def angleWeight (u x : ℝ) := (1+x^2)⁻¹*profileDamp u x
def continuousOpening (u : ℝ) := 2*∫x in Ioi (0:ℝ),angleWeight u x

theorem damp_rescales (u x : ℝ) : damping u (u*x)=profileDamp u x := by
  apply (sq_eq_sq₀ (damping_pos _ _).le (sqrt_nonneg _)).mp
  rw [damping_square,sq_sqrt (by positivity)]
  unfold radialSq
  have A : 1+u^2+(u*x)^2=1+u^2*(1+x^2) := by ring
  have B : 1+(u^2+(u*x)^2)+u^2=1+u^2*(2+x^2) := by ring
  rw [B,show 1+(u^2+(u*x)^2)=1+u^2*(1+x^2) by ring]; simp only [div_eq_mul_inv,mul_inv_rev]; ring

theorem weight_scaled {u : ℝ} (P : 0<u) (x : ℝ) :
    u*(peak u (u*x)*damping u (u*x))=angleWeight u x := by
  rw [damp_rescales]; unfold peak angleWeight radialSq
  have A : u^2+(u*x)^2≠0 := by positivity
  have B : 1+x^2≠0 := by positivity
  field_simp [A,B,P.ne'] <;> ring

theorem atlas_matches {u : ℝ} (P : 0<u) : continuousOpening u=opening u := by
  unfold continuousOpening opening; congr 1
  simp_rw [←weight_scaled P]; rw [integral_const_mul]
  simpa only [mul_zero,smul_eq_mul] using integral_comp_mul_left_Ioi' (fun y=>peak u y*damping u y) 0 P

theorem damping_factors (u x : ℝ) :
    0<profileDamp u x ∧ profileDamp u x≤1 := by
  have A : 0<1+u^2*(1+x^2) := by positivity
  have B : 0<1+u^2*(2+x^2) := by positivity
  have C : (1+u^2)/(1+u^2*(1+x^2))≤1 := by
    rw [div_le_one A]; nlinarith only [mul_nonneg (sq_nonneg u) (sq_nonneg x)]
  have D : (1+u^2*(2+x^2))⁻¹≤1 := (inv_le_one₀ B).mpr (le_add_of_nonneg_right (mul_nonneg (sq_nonneg u) (by positivity)))
  refine ⟨sqrt_pos.mpr (by positivity),?_⟩
  unfold profileDamp; apply (sqrt_le_iff).mpr; refine ⟨zero_le_one,?_⟩
  simpa only [one_pow,one_mul] using mul_le_mul C D (inv_nonneg.mpr B.le) zero_le_one

theorem profile_strict {u v : ℝ} (P : 0≤u) (Q : u<v) (x : ℝ) :
    profileDamp v x<profileDamp u x := by
  have z : u^2<v^2 := (sq_lt_sq₀ P (P.trans Q.le)).mpr Q
  let a:=1+x^2; let b:=2+x^2
  have a0 : 1≤a := by dsimp [a]; nlinarith only [sq_nonneg x]
  have b0 : 0<b := by unfold b; positivity
  have A (j : ℝ) : 0<1+j^2*a := by dsimp [a]; positivity
  have B (j : ℝ) : 0<1+j^2*b := by positivity
  have W : (1+v^2)/(1+v^2*a)≤(1+u^2)/(1+u^2*a) := by
    rw [div_le_div_iff₀ (A _) (A _)]; nlinarith only [mul_nonneg (sub_nonneg.mpr z.le) (sub_nonneg.mpr a0)]
  have E : (1+v^2*b)⁻¹<(1+u^2*b)⁻¹ :=
    (inv_lt_inv₀ (B _) (B _)).mpr (by linarith only [mul_lt_mul_of_pos_right z b0])
  unfold profileDamp; apply sqrt_lt_sqrt (by positivity)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right W (inv_pos.mpr (B _)).le)
    (mul_lt_mul_of_pos_left E (div_pos (by positivity) (A _)))

theorem weight_l1 (u : ℝ) : Integrable (angleWeight u) := by
  have meas : Measurable (angleWeight u) := by unfold angleWeight profileDamp; fun_prop
  apply integrable_inv_one_add_sq.mono' meas.aestronglyMeasurable
  apply ae_of_all _; intro x
  have p : 0<(1+x^2)⁻¹ := by positivity
  have f:=damping_factors u x
  unfold angleWeight; rw [Real.norm_eq_abs,abs_of_pos (mul_pos p f.1)]
  exact mul_le_of_le_one_right p.le f.2

theorem opening_strict : StrictAntiOn continuousOpening (Ici (0:ℝ)) := by
  intro u U v _ Q
  have diff (x : ℝ) : 0<angleWeight u x-angleWeight v x :=
    sub_pos.mpr (mul_lt_mul_of_pos_left (profile_strict U Q x) (by positivity))
  have W:=((weight_l1 u).sub (weight_l1 v)).integrableOn (s:=Ioi (0:ℝ))
  have I : 0<∫x in Ioi (0:ℝ),angleWeight u x-angleWeight v x := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ (fun x=>(diff x).le)) W).mpr
    rw [show Function.support (fun x=>angleWeight u x-angleWeight v x)=univ by
      ext x; simp [Function.mem_support,(diff x).ne'],univ_inter]
    exact isOpen_Ioi.measure_pos volume ⟨1,by norm_num⟩
  rw [integral_sub (weight_l1 u).integrableOn (weight_l1 v).integrableOn] at I
  unfold continuousOpening; linarith only [I]

theorem actual_unique_height {u v : ℝ} (P : 0<u) (Q : 0<v)
    (E : opening u=opening v) : u=v :=
  opening_strict.injOn P.le Q.le ((atlas_matches P).trans (E.trans (atlas_matches Q).symm))

theorem weight_bound (u x : ℝ) : ‖angleWeight u x‖≤(1+x^2)⁻¹ := by
  have F:=damping_factors u x
  unfold angleWeight; rw [Real.norm_eq_abs,abs_of_pos (mul_pos (by positivity) F.1)]
  exact mul_le_of_le_one_right (by positivity) F.2

theorem opening_continuous : Continuous continuousOpening := continuous_iff_continuousAt.mpr (by
  intro u
  have T : Tendsto (fun v=>∫x in Ioi (0:ℝ),angleWeight v x) (𝓝 u) (𝓝 (∫x in Ioi (0:ℝ),angleWeight u x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x:ℝ=>(1+x^2)⁻¹)
    · exact Eventually.of_forall fun v=>(weight_l1 v).integrableOn.aestronglyMeasurable
    · exact Eventually.of_forall fun v=>ae_of_all _ fun x=>weight_bound v x
    · exact integrable_inv_one_add_sq.integrableOn
    · apply ae_of_all _; intro x; apply ContinuousAt.tendsto; unfold angleWeight profileDamp
      fun_prop (disch:=positivity)
  exact T.const_mul 2)

theorem straight_limit : continuousOpening 0=π := by
  have F (x : ℝ) : angleWeight 0 x=(1+x^2)⁻¹ := by simp [angleWeight,profileDamp]
  unfold continuousOpening; simp_rw [F]; rw [integral_Ioi_inv_one_add_sq,arctan_zero,sub_zero]; ring

theorem sharp_point_limit (x : ℝ) : Tendsto (fun u=>angleWeight u x) atTop (𝓝 0) := by
  have b0 : 0<2+x^2 := by positivity
  have top : Tendsto (fun u:ℝ=>1+u^2*(2+x^2)) atTop atTop := by
    apply tendsto_atTop.2; intro k
    have T : Tendsto (fun u:ℝ=>u^2*(2+x^2)) atTop atTop :=
      (tendsto_pow_atTop (by decide : (2:ℕ)≠0)).atTop_mul_const b0
    filter_upwards [T.eventually_ge_atTop (k-1)] with u U; linarith only [U]
  have lim:=(tendsto_inv_atTop_zero.comp top).sqrt
  rw [sqrt_zero] at lim
  have P : Tendsto (fun u=>profileDamp u x) atTop (𝓝 0) := by
    apply squeeze_zero (fun u=>(damping_factors u x).1.le) _ lim
    intro u; unfold profileDamp; apply sqrt_le_sqrt
    have n : 0<1+u^2*(1+x^2) := by positivity
    apply mul_le_of_le_one_left (by positivity); rw [div_le_one n]
    nlinarith only [mul_nonneg (sq_nonneg u) (sq_nonneg x)]
  simpa only [angleWeight,mul_zero] using P.const_mul ((1+x^2)⁻¹)

theorem sharp_limit : Tendsto continuousOpening atTop (𝓝 0) := by
  have T : Tendsto (fun u=>∫x in Ioi (0:ℝ),angleWeight u x) atTop (𝓝 (∫_x:ℝ in Ioi 0,(0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x:ℝ=>(1+x^2)⁻¹)
    · exact Eventually.of_forall fun v=>(weight_l1 v).integrableOn.aestronglyMeasurable
    · exact Eventually.of_forall fun v=>ae_of_all _ fun x=>weight_bound v x
    · exact integrable_inv_one_add_sq.integrableOn
    · exact ae_of_all _ sharp_point_limit
  change Tendsto (fun u=>2*∫x in Ioi (0:ℝ),angleWeight u x) atTop (𝓝 0)
  simpa using T.const_mul (2:ℝ)

theorem convex_wedge_atlas {Ω : ℝ} (L : 0<Ω) (U : Ω<π) : ∃!u:ℝ,0<u ∧ opening u=Ω := by
  obtain ⟨q,q0,qΩ⟩:=((eventually_gt_atTop (0:ℝ)).and (sharp_limit.eventually_lt_const L)).exists
  obtain ⟨u,B,E⟩:=intermediate_value_Icc' q0.le opening_continuous.continuousOn
    (show Ω∈Icc (continuousOpening q) (continuousOpening 0) from ⟨qΩ.le,straight_limit.symm ▸ U.le⟩)
  have u0 : 0<u := lt_of_le_of_ne B.1 (by intro Z; rw [←Z,straight_limit] at E; linarith only [E,U])
  refine ⟨u,⟨u0,(atlas_matches u0).symm.trans E⟩,?_⟩
  intro v hv; exact actual_unique_height hv.1 u0 (hv.2.trans ((atlas_matches u0).symm.trans E).symm)

#print axioms convex_wedge_atlas
#print axioms atlas_matches
#print axioms actual_unique_height
end AdS4CFT3.EinsteinCorner
