import AdS4CFT3.HydroElectricRNDyonicTensorLowFrequencyKernel
import AdS4CFT3.HydroElectricRNDyonicTensorVolterraTail
/-!
# Uniform all-frequency horizon-to-boundary bounds in the closed half-plane

Exponentiating the integrable kernel 2|z|/(cr²) controls the complete
horizon-normalized dyonic tensor solution, not just small frequency.
The growing comparison function exp[C(1/h−1/r)] saturates at finite
radius-independent height. In particular the error when reading the
Dirichlet boundary source at a finite outer radius is O(1/r), uniformly
on bounded causal-frequency sets. This is strong enough for a complex
normal-family limit, rather than a separate pointwise limit at each z.
-/
noncomputable section
open Set Filter Real Complex
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
open AdS4CFT3.Scalar.Thermal UV

def barrier (h C r:ℝ):ℝ:=Real.exp (C*(h⁻¹-r⁻¹))
lemma barrierD {r:ℝ} (rp:0<r) (h C:ℝ):
    HasDerivAt (barrier h C) (C/r^2*barrier h C r) r:=by
  apply ((((hasDerivAt_inv rp.ne').const_sub h⁻¹).const_mul C).exp).congr_deriv
  unfold barrier;field_simp [rp.ne'] <;>ring

lemma barrier_mono {h C t u:ℝ} (C0:0≤C) (up:0<u) (ut:u≤t):
    barrier h C u≤barrier h C t:=by
  apply Real.exp_le_exp.mpr;apply mul_le_mul_of_nonneg_left _ C0
  exact sub_le_sub_left (inv_anti₀ up ut) _

theorem exponential_envelope {h n b:ℝ} {z:ℂ} {H:ℝ→ℂ} (hp:0<h) (hot:0<temperature h n b)
    (causal:z.re≤0) (E:seed h n b z H) {x:ℝ} (hx:h≤x):
    ‖H x‖≤barrier h (2/coercivity h n b*‖z‖) x:=by
  let C:=2/coercivity h n b*‖z‖
  have c:0≤C:=mul_nonneg (div_nonneg (by norm_num) (coercive hp hot).le) (norm_nonneg _)
  let P:=barrier h C
  have p (u:ℝ):0<P u:=Real.exp_pos _
  have pd {u:ℝ} (pos:0<u):HasDerivAt P (C/u^2*P u) u:=barrierD pos h C
  have p0:P h=1:=by simp [P,barrier]
  have cont:ContinuousOn (fun t=>‖H t‖/P t) (Icc h x):=fun t T=>
    (E.continuous.continuousAt.norm.div (pd (hp.trans_le T.1)).continuousAt (p t).ne').continuousWithinAt
  obtain ⟨y,Y,top⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hx) cont
  let M:=‖H y‖/P y
  have m:0≤M:=div_nonneg (norm_nonneg _) (p y).le
  have cap:∀u∈Icc h x,‖H u‖≤M*P u:=fun u U=>(div_le_iff₀ (p u)).mp (top U)
  have hY:‖H y‖=M*P y:=(div_eq_iff (p y).ne').mp rfl
  have d:=E.master (jost_background hp hot) (show 0≤(-z).re by simpa using neg_nonneg.mpr causal)
  have growth:‖H y‖≤1+M*(P y-1):=by
    by_cases eq:h=y
    · subst y;simp [E.horizon,p0]
    have hy:h<y:=lt_of_le_of_ne Y.1 eq
    have t:Tendsto H (𝓝[>]h) (𝓝 1):=E.horizon ▸ E.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have pc: Tendsto P (𝓝[>]h) (𝓝 1):=p0 ▸ (pd hp).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have L:=t.norm.add ((pc.const_sub (P y)).const_mul M)
    rw [norm_one] at L;apply ge_of_tendsto L
    filter_upwards [Ioo_mem_nhdsGT hy] with a ha
    let A:=fun u:ℝ=>‖H a‖+M*(P u-P a)
    have ad {u:ℝ} (up:0<u):HasDerivAt A (M*(C/u^2*P u)) u:=
      (((pd up).sub_const (P a)).const_mul M).const_add _
    apply image_norm_le_of_norm_deriv_right_le_deriv_boundary' E.continuous.continuousOn
      (fun u (U:u∈Ico a y)=>(d.field u (ha.1.trans_le U.1)).hasDerivAt.hasDerivWithinAt)
      (show ‖H a‖≤A a by simp [A])
      (fun u (U:u∈Icc a y)=>(ad (hp.trans_le (ha.1.le.trans U.1))).continuousAt.continuousWithinAt)
      (fun u U=>(ad (hp.trans_le (ha.1.le.trans U.1))).hasDerivWithinAt) _ ⟨ha.2.le,le_rfl⟩
    intro u U
    have ub:∀t∈Icc h u,‖H t‖≤M*P u:=by
      intro t T;exact (cap t ⟨T.1,T.2.trans (U.2.le.trans Y.2)⟩).trans
        (mul_le_mul_of_nonneg_left (barrier_mono c (hp.trans_le T.1) T.2) m)
    exact (global_slope_control hp hot causal E (ha.1.trans_le U.1) (mul_nonneg m (p u).le) ub).trans_eq (by dsimp [C];ring)
  have M1:M≤1:=by rw [hY] at growth;linarith only [growth]
  exact (cap x ⟨hx,le_rfl⟩).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right M1 (p x).le)

def globalCap (h n b R:ℝ):ℝ:=Real.exp ((2/coercivity h n b*R)/h)
theorem compact_bound {h n b R:ℝ} {z:ℂ} {H:ℝ→ℂ} (hp:0<h) (hot:0<temperature h n b)
    (causal:z.re≤0) (E:seed h n b z H) (size:‖z‖≤R) {u:ℝ} (hu:h≤u):
    ‖H u‖≤globalCap h n b R:=by
  apply (exponential_envelope hp hot causal E hu).trans
  apply Real.exp_le_exp.mpr
  have K:0≤2/coercivity h n b:=div_nonneg (by norm_num) (coercive hp hot).le
  have first:=mul_le_mul_of_nonneg_left (sub_le_self h⁻¹ (inv_nonneg.mpr (hp.trans_le hu).le)) (mul_nonneg K (norm_nonneg z))
  exact first.trans (by rw [div_eq_mul_inv];exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left size K) (inv_nonneg.mpr hp.le))

theorem compact_source_error {h n b R r:ℝ} {z s:ℂ} {H:ℝ→ℂ} (hp:0<h) (hot:0<temperature h n b)
    (causal:z.re≤0) (E:seed h n b z H) (size:‖z‖≤R) (hr:h<r) (L:Tendsto H atTop (𝓝 s)):
    ‖s-H r‖≤(2/coercivity h n b*R*globalCap h n b R)/r:=by
  let cap:=globalCap h n b R
  have cp:0<cap:=Real.exp_pos _
  let K:=2/coercivity h n b*R*cap
  have c:0≤2/coercivity h n b:=div_nonneg (by norm_num) (coercive hp hot).le
  have kp:0≤K:=mul_nonneg (mul_nonneg c ((norm_nonneg _).trans size)) cp.le
  have d:=E.master (jost_background hp hot) (show 0≤(-z).re by simpa using neg_nonneg.mpr causal)
  apply le_of_tendsto (L.sub_const (H r)).norm
  filter_upwards [eventually_ge_atTop r] with t rt
  have y:=field_cap (H:=fun a=>H a-H r) (D:=deriv H) (hp.trans hr) rt kp
    (fun a A=>(d.field a (hr.trans_le A.1)).hasDerivAt.sub_const (H r))
    (fun a A=>(global_slope_control hp hot causal E (hr.trans_le A.1) cp.le
      (fun u U=>compact_bound hp hot causal E size U.1)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left size c) cp.le) (sq_nonneg _)))
  simpa only [sub_self,norm_zero,zero_add] using y

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
