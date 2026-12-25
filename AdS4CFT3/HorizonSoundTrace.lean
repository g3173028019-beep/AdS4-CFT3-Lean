import AdS4CFT3.HorizonSoundFlux
/-! # Horizon regularity and continuity of both UV coefficients -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hor.SoundK
lemma fweight {u:ℝ}(h:u∈Icc (0:ℝ) 1):1-u≤Master.ff u:=by
  rw [Master.factor];have a:1≤Master.gg u:=by unfold Master.gg;nlinarith [h.1,sq_nonneg u]
  nlinarith [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr h.2)]
lemma flux_form {s u:ℝ}(hu:u∈Ico (0:ℝ) 1)(Y:X):
    flux s Y u=∫v in u..1,decay s (gap u v)*raw Y v:=by
  unfold flux plus tail;rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr;intro v hv
  rw [uIcc_of_le hu.2.le] at hv;dsimp only
  rcases hv.2.eq_or_lt with rfl|vl
  · simp [raw1]
  have H:v∈Ico (0:ℝ) 1:=⟨hu.1.trans hv.1,vl⟩
  have d:0≤dep v-dep u:=by rw [depE H,depE hu];exact sub_nonneg.mpr (ComplexMode.depth_mono (by norm_num) hu H hv.1)
  unfold gap decay;rw [max_eq_right d,depE hu,←mul_assoc,←Real.exp_add];congr 2;ring
lemma flux_bound{s u:ℝ}(h:0≤s)(Y:X)(hu:u∈Ico (0:ℝ) 1):‖flux s Y u‖≤(1-u)*‖Y‖*(1-u):=by
  rw [flux_form hu]
  have a:=intervalIntegral.norm_integral_le_of_norm_le_const (f:=fun v=>decay s (gap u v)*raw Y v) (a:=u) (b:=1) (C:=(1-u)*‖Y‖) (fun v hv=>by
    have h':v∈Icc u 1:=by simpa only [uIcc_of_le hu.2.le] using (show v∈uIcc u 1 from uIoc_subset_uIcc hv)
    have v0:v∈Icc (0:ℝ) 1:=⟨hu.1.trans h'.1,h'.2⟩
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (show 0<decay s (gap u v) from Real.exp_pos _)]
    apply (mul_le_mul_of_nonneg_right (decay_le h (le_max_left ..)) (norm_nonneg _)).trans
    rw [one_mul,raw,norm_mul,Real.norm_eq_abs,DC.clip_val v0,abs_of_nonneg (sub_nonneg.mpr h'.2)]
    exact mul_le_mul (by linarith [h'.1]) (Y.norm_coe_le_norm _) (norm_nonneg _) (sub_nonneg.mpr hu.2.le))
  simpa [abs_of_nonneg (sub_nonneg.mpr hu.2.le)] using a
lemma slope_bound{s u:ℝ}(hs:1≤s)(h:u∈Ico (0:ℝ) 1):‖slopeY s u‖≤(1-u)*‖mode s‖:=by
  rw [slopeY,norm_div,Real.norm_of_nonneg (fpos h).le]
  apply (div_le_iff₀ (fpos h)).2
  exact (flux_bound (by linarith) _ h).trans (mul_le_mul_of_nonneg_left (fweight ⟨h.1,h.2.le⟩) (mul_nonneg (sub_nonneg.mpr h.2.le) (norm_nonneg _)))
lemma mode_bound{s:ℝ}(hs:1≤s):‖mode s‖≤2:=by
  have d:=norm_sub_le (1:X) (op s hs (mode s))
  change ‖phi s hs (mode s)‖≤_ at d
  rw [fixed hs,norm_one] at d;linarith [normV s hs (mode s)]
lemma y_lower{s u:ℝ}(hs:1≤s)(h:u∈Icc (0:ℝ) 1):u≤y s u:=by
  have a:=bound s hs (mode s) h
  rw [Real.norm_eq_abs] at a;unfold y
  have m:=mode_bound hs
  nlinarith [le_abs_self (V s (mode s) u),mul_le_mul_of_nonneg_right m (sub_nonneg.mpr h.2)]
lemma psi_positive{s u:ℝ}(hs:1≤s)(h:u∈Ioo (0:ℝ) 1):0<psi s u:=
  mul_pos (sub_pos.mpr h.2) (lt_of_lt_of_le h.1 (y_lower hs ⟨h.1.le,h.2.le⟩))
lemma left_dom : ∀ᶠ u:ℝ in 𝓝[<]1,u∈Ioo (0:ℝ) 1:=
  ((lt_mem_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
lemma y_limit {s:ℝ}(hs:1≤s):Tendsto (y s) (𝓝[<]1) (𝓝 1):=by
  have c:ContinuousWithinAt (y s) (Icc (0:ℝ) 1) 1:=radial_cont s hs 1 (by norm_num)
  have l:𝓝[<](1:ℝ)≤𝓝[Icc (0:ℝ) 1]1:=le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (left_dom.mono fun _ h=>⟨h.1.le,h.2.le⟩))
  simpa only [y1] using c.tendsto.mono_left l
lemma slope_limit{s:ℝ}(hs:1≤s):Tendsto (slopeY s) (𝓝[<]1) (𝓝 0):=by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) (left_dom.mono (fun u h=>slope_bound hs ⟨h.1.le,h.2⟩))
  have c:Continuous (fun v:ℝ=>(1-v)*‖mode s‖):=by fun_prop
  simpa using (c.continuousAt (x:=1)).tendsto.mono_left nhdsWithin_le_nhds
theorem incoming{s:ℝ}(hs:1≤s):
  Tendsto (psi s) (𝓝[<]1) (𝓝 0) ∧ Tendsto (dpsi s) (𝓝[<]1) (𝓝 (-1)) ∧
  Tendsto (fun u=>psi s u/(1-u)) (𝓝[<]1) (𝓝 1):=by
  have tc:Continuous (fun v:ℝ=>1-v):=by fun_prop
  have c:Tendsto (fun v:ℝ=>1-v) (𝓝[<]1) (𝓝 0):=by simpa only [sub_self] using (tc.continuousAt (x:=1)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  refine ⟨?_,?_,?_⟩
  · change Tendsto (fun u:ℝ=>(1-u)*y s u) _ _;simpa using c.mul (y_limit hs)
  · change Tendsto (fun u:ℝ=>(1-u)*slopeY s u-y s u) _ _;simpa using (c.mul (slope_limit hs)).sub (y_limit hs)
  · apply (y_limit hs).congr';filter_upwards [left_dom] with u h;unfold psi;field_simp [(sub_pos.mpr h.2).ne']
lemma tVar{s t:ℝ}(hs:1≤s)(ht:1≤t)(Y Z:X):
  ‖tail s Y 0-tail t Z 0‖≤‖Y-Z‖+‖s-t‖*‖Z‖:=by
  unfold tail;rw [←intervalIntegral.integral_sub (tailInt (by linarith) _ ..) (tailInt (by linarith) _ ..)]
  have d:=intervalIntegral.norm_integral_le_of_norm_le_const
    (f:=fun p=>decay s (dep p)*raw Y p-decay t (dep p)*raw Z p) (C:=‖Y-Z‖+‖s-t‖*‖Z‖) (a:=(0:ℝ)) (b:=1) (fun v _=>by
      have e:decay s (dep v)*raw Y v-decay t (dep v)*raw Z v=
        decay s (dep v)*raw (Y-Z) v+(decay s (dep v)-decay t (dep v))*raw Z v:=by simp [raw];ring
      rw [e];apply (norm_add_le ..).trans;rw [norm_mul,norm_mul]
      apply add_le_add
      · have k:=decay_le (show 0≤s by linarith) (dep_pos v)
        rw [Real.norm_eq_abs,abs_of_pos (show 0<decay s (dep v) from Real.exp_pos _)]
        simpa using mul_le_mul k (raw_le (Y-Z) v) (norm_nonneg _) zero_le_one
      · exact mul_le_mul (decay_lip hs ht (dep_pos v)) (raw_le Z v) (norm_nonneg _) (norm_nonneg _))
  simpa using d
lemma dpsi_cont{t:ℝ}(h:1<t):ContinuousAt (fun s=>dpsi s 0) t:=by
  have q:ContinuousAt (fun s:ℝ=>tail s (mode s) 0) t:=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ (show Tendsto (fun s:ℝ=>‖mode s-mode t‖+‖s-t‖*‖mode t‖) (𝓝 t) (𝓝 0) by
      have m:=mode_cont h
      have c:ContinuousAt (fun s:ℝ=>‖mode s-mode t‖+‖s-t‖*‖mode t‖) t:=by fun_prop
      simpa [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,id_eq] using c.tendsto)
    filter_upwards [lt_mem_nhds h] with s hs using tVar hs.le h.le (mode s) (mode t)
  simp only [at0];exact q.sub (boundary_cont h)
end AdS4CFT3.Planar.Hor.SoundK
