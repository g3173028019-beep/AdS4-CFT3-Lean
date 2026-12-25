import AdS4CFT3.TwistedForceLog
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
/-! # Angular derivative of the actual continued imaginary dilogarithm
The unit-circle derivative is obtained as a left radial limit away from
the cut. Uniformity near each angle follows from the jointly continuous
logarithmic modulus, not the false absolute convergence of its boundary
Fourier derivative. The inverse-radius branch is then differentiated with
its mandatory linear correction. -/
noncomputable section
namespace AdS4CFT3.Twisted.RadialBethe
open Complex Set Filter MeasureTheory
open scoped Topology
theorem radial_t {θ:ℝ}(H:θ∈Ioo 0 (2*Real.pi))(t:ℝ):HasDerivAt (radial θ) (logSlope θ t) t:=by
  have C:=continuous_logSlope H.1 H.2
  exact (intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable (0:ℝ) t) C.aestronglyMeasurable.stronglyMeasurableAtFilter C.continuousAt).const_add _
theorem radial_angle_inside {t:ℝ}(ht:t<0)(θ:ℝ):HasDerivAt (fun x=>radial x t) (realLog θ t) θ:=by
  let f:=fun (n:ℕ)(y:ℝ)=>liTerm y t n
  let d:=fun (n:ℕ)(y:ℝ)=>Real.cos (n*y)/(n:ℝ)*Real.exp (n*t)
  have E(n:ℕ)(y:ℝ):HasDerivAt (f n) (d n y) y:=by
    by_cases z:n=0
    · subst n;simpa [f,d,liTerm] using hasDerivAt_const y (0:ℝ)
    have nn:(n:ℝ)≠0:=by exact_mod_cast z
    apply ((((Real.hasDerivAt_sin ((n:ℝ)*y)).comp y ((hasDerivAt_id' y).const_mul (n:ℝ))).div_const ((n:ℝ)^2)).mul_const (Real.exp (n*t))).congr_deriv
    unfold d;field_simp [nn]
  have M(n:ℕ)(y:ℝ):‖d n y‖≤Real.exp (n*t):=by
    by_cases h:n=0
    · simp [h,d]
    have nn:1≤(n:ℝ):=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    unfold d;rw [Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos (Real.exp_pos _),abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le ((div_le_one (by positivity:(0:ℝ)<n)).mpr ((Real.abs_cos_le_one _).trans nn))
  have Z:Summable (fun n:ℕ=>f n 0):=by simp [f,liTerm]
  have R:=hasDerivAt_tsum (Real.summable_exp_nat_mul_iff.mpr ht) E M Z θ
  have val:(∑'n,d n θ)=realLog θ t:=(real_log_series ht).tsum_eq
  have eq:(fun y=> ∑'n,f n y)=fun y=>radial y t:=funext fun y=>(inside (θ:=y) ht.le).symm
  rw [eq,val] at R;exact R
theorem joint_realLog {θ t:ℝ}(H:node θ t≠0):ContinuousAt (fun p:ℝ×ℝ=>realLog p.2 p.1) (t,θ):=by
  have Z:Continuous (fun p:ℝ×ℝ=>node p.2 p.1):=by unfold node phase;fun_prop
  let g:ℝ×ℝ→ℝ:=fun p=>‖node p.2 p.1‖
  have cg:Continuous g:=Z.norm
  have ng:g (t,θ)≠0:=norm_ne_zero_iff.mpr H
  have c:ContinuousAt (fun p:ℝ×ℝ=>Real.log (g p)) (t,θ):=cg.continuousAt.log ng
  exact c.neg
theorem radial_angle_circle {θ:ℝ}(H:θ∈Ioo 0 (2*Real.pi)):HasDerivAt (fun x=>radial x 0) (realLog θ 0) θ:=by
  let l:Filter ℝ:=𝓝[<] 0
  let f:=fun (t x:ℝ)=>radial x t
  let f':=fun (t x:ℝ)=>realLog x t
  have Hd:∀ᶠ p:ℝ×ℝ in l×ˢ𝓝 θ,HasDerivAt (f p.1) (f' p.1 p.2) p.2:=by
    exact eventually_prod_iff.mpr ⟨(fun t:ℝ=>t<0),self_mem_nhdsWithin,(fun _:ℝ=>True),Eventually.of_forall (fun _=>trivial),fun {t} ht {x} _=>radial_angle_inside ht x⟩
  have V:∀ᶠ x in 𝓝 θ,Tendsto (fun t=>f t x) l (𝓝 (radial x 0)):=by
    filter_upwards [isOpen_Ioo.mem_nhds H] with x hx
    exact (radial_t hx 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have n:node θ 0≠0:=(Complex.mem_slitPlane_iff_arg.mp (nSlit_public H 0)).2
  have fst:Tendsto (fun p:ℝ×ℝ=>p.1) (l×ˢ𝓝 θ) (𝓝 (0:ℝ)):=tendsto_fst.mono_right nhdsWithin_le_nhds
  have snd:Tendsto (fun p:ℝ×ℝ=>p.2) (l×ˢ𝓝 θ) (𝓝 θ):=tendsto_snd
  have U:TendstoUniformlyOnFilter f' (fun x=>realLog x 0) l (𝓝 θ):=by
    rw [tendstoUniformlyOnFilter_iff_tendsto]
    exact (((cont_real_log n).tendsto.comp snd).prodMk_nhds ((joint_realLog n).tendsto.comp (fst.prodMk_nhds snd))).mono_right (nhds_le_uniformity _)
  exact hasDerivAt_of_tendstoUniformlyOnFilter U Hd V
theorem radial_angle {θ:ℝ}(H:θ∈Ioo 0 (2*Real.pi))(t:ℝ):HasDerivAt (fun x=>radial x t) (realLog θ t) θ:=by
  rcases lt_trichotomy t 0 with ht|rfl|ht
  · exact radial_angle_inside ht θ
  · exact radial_angle_circle H
  · have n:node θ (-t)≠0:=(Complex.mem_slitPlane_iff_arg.mp (nSlit_public H (-t))).2
    have D:=radial_angle_inside (neg_lt_zero.mpr ht) θ
    have T:HasDerivAt (fun x:ℝ=>(Real.pi-x)*t) (-t) θ:=by simpa using (((hasDerivAt_id' θ).const_sub Real.pi).mul_const t)
    have DT:HasDerivAt (fun x=>radial x (-t)+(Real.pi-x)*t) (realLog θ t) θ:=by
      rw [real_log_reflection n];simpa only [sub_eq_add_neg,Pi.add_def] using D.add T
    refine DT.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds H] with x hx
    rw [continued_branch hx.1 hx.2 ht.le,inside (neg_nonpos.mpr ht.le)]
#print axioms radial_angle
end AdS4CFT3.Twisted.RadialBethe

