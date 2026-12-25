import AdS4CFT3.HorizonShearResolvent
import AdS4CFT3.HorizonDarboux
import AdS4CFT3.HorizonBoundaryPaths
/-! # Actual shear solution, regular sound image, and exact finite UV observables -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hor.OddK
open SoundK Master
def field(s K u:ℝ):=1+Green.val s (profile K (H s K)) u
def mom(s K u:ℝ):= -(Green.flux s (profile K (H s K)) u/Master.ff u)
def sec(s K u:ℝ):=((2*s+3*u^2)*mom s K u+(K-3*u)*field s K u)/Master.ff u
lemma chart{s K:ℝ}(hs:1≤s)(hk:allowed K)(u:DC.Dom):field s K u=Z s K u:=by
  have e:=congrArg (fun V:X=>V u) (fixed hs hk)
  change weight u+weight u*Green.val s (profile K (H s K)) u=H s K u at e
  change 1+Green.val s (profile K (H s K)) u=H s K u/weight u
  exact (eq_div_iff (wpos _).ne').2 (by linarith)
lemma coeff{s K u:ℝ}(hs:1≤s)(hk:allowed K)(hu:u∈Ico (0:ℝ) 1):
    Green.atom (profile K (H s K)) u=(K-3*u)*field s K u:=by
  have h:u∈Icc (0:ℝ) 1:=⟨hu.1,hu.2.le⟩
  rw[Green.atom,if_neg hu.2.ne]
  have v:=chart hs hk (DC.clip u);rw [DC.clip_val h] at v
  rw[v];simp [profile,Z,DC.clip_val h];ring
lemma fieldC{s K:ℝ}(hs:1≤s)(hk:allowed K):ContinuousOn (field s K) (Icc (0:ℝ) 1):=by
  apply continuousOn_iff_continuous_restrict.mpr
  exact (Z s K).continuous.congr (fun u=>(chart hs hk u).symm)
@[simp] lemma field1(s K:ℝ):field s K 1=1:=by simp [field,Green.val,Green.flux,Green.base,Green.tail]
lemma fieldD{s K u:ℝ}(hs:1≤s)(h:u∈Ico (0:ℝ) 1):HasDerivAt (field s K) (mom s K u) u:=by
  apply ((hasDerivAt_const u (1:ℝ)).fun_add (Green.valD hs _ h)).congr_deriv;unfold mom;ring
lemma momD{s K u:ℝ}(hs:1≤s)(hk:allowed K)(h:u∈Ico (0:ℝ) 1):HasDerivAt (mom s K) (sec s K u) u:=by
  apply (((Green.fluxD (show 0≤s by linarith) (profile K (H s K)) h).fun_div (SoundK.ffD u) (fpos h).ne').neg).congr_deriv
  rw[coeff hs hk h];unfold sec mom;field_simp [(fpos h).ne'] <;> ring
theorem odd{s K:ℝ}(hs:1≤s)(hk:allowed K):Darboux.Odd K s (field s K) (mom s K) (sec s K):=by
  refine ⟨fun u h=>fieldD hs h,fun u h=>momD hs hk h,?_⟩
  intro u h;unfold Darboux.shear sec;field_simp [(fpos h).ne'] <;> ring
lemma profile_norm{s K:ℝ}(hs:1≤s)(hk:allowed K):‖profile K (H s K)‖≤7*‖Z s K‖:=by
  apply (ContinuousMap.norm_le _ (by positivity)).2;intro u
  change ‖(K-3*(u:ℝ))*H s K u/weight u‖≤_
  rw [mul_div_assoc,norm_mul]
  exact mul_le_mul (potential_bound hk _) ((Z s K).norm_coe_le_norm _) (norm_nonneg _) (by norm_num)
lemma mom_bound{s K u:ℝ}(hs:1≤s)(hk:allowed K)(h:u∈Ico (0:ℝ) 1):
  ‖mom s K u‖≤7*‖Z s K‖:=by
  rw [mom,norm_neg,norm_div,Real.norm_of_nonneg (fpos h).le]
  apply (div_le_iff₀ (fpos h)).2
  exact (Green.flux_bound (show 0≤s by linarith) _ h).trans
    (mul_le_mul (profile_norm hs hk) (fweight ⟨h.1,h.2.le⟩) (sub_nonneg.mpr h.2.le) (by positivity))
lemma field_bound{s K u:ℝ}(hs:1≤s)(hk:allowed K)(h:u∈Icc (0:ℝ) 1):
    ‖field s K u‖≤‖Z s K‖:=calc
    _=‖Z s K (⟨u,h⟩:DC.Dom)‖:=congrArg norm (chart hs hk (⟨u,h⟩:DC.Dom))
    _≤_ := (Z s K).norm_coe_le_norm (⟨u,h⟩:DC.Dom)
lemma field_limit{s K:ℝ}(hs:1≤s)(hk:allowed K):Tendsto (field s K) (𝓝[<]1) (𝓝 1):=by
  have e:𝓝[<](1:ℝ)≤𝓝[Icc (0:ℝ) 1]1:=le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (left_dom.mono fun _ h=>⟨h.1.le,h.2.le⟩))
  simpa only [field1] using ((fieldC hs hk 1 (by norm_num)).tendsto.mono_left e)
def sound(s K u:ℝ):=Darboux.even K s u (field s K u) (mom s K u)
def soundP(s K u:ℝ):=Darboux.one K s u (field s K u) (mom s K u)
def soundB(s K u:ℝ):=Darboux.two K s u (sec s K u)
theorem equation{s K:ℝ}(hs:1≤s)(hk:allowed K):Incoming.Equation K s (sound s K) (soundP s K) (soundB s K):=Darboux.intertwiner (odd hs hk)
lemma fm_limit{s K:ℝ}(hs:1≤s)(hk:allowed K):Tendsto (fun u=>ff u*mom s K u) (𝓝[<]1) (𝓝 0):=by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have c:Continuous (fun u:ℝ=>‖ff u‖*(7*‖Z s K‖)):=by unfold ff;fun_prop
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) _ (show Tendsto (fun u:ℝ=>‖ff u‖*(7*‖Z s K‖)) (𝓝[<]1) (𝓝 0) by simpa [ff] using (c.continuousAt (x:=1)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ))))
  filter_upwards [left_dom] with u h;rw[norm_mul];gcongr;exact mom_bound hs hk ⟨h.1.le,h.2⟩
lemma sound_limit{s K:ℝ}(hs:1≤s)(hk:allowed K):Tendsto (sound s K) (𝓝[<]1) (𝓝 (-(s+Darboux.special K)*Darboux.delta K)):=by
  have d:Continuous (den K):=by unfold den;fun_prop
  have g:Continuous (fun u:ℝ=>(s+Darboux.special K)*den K u+3*ff u):=by unfold den ff;fun_prop
  have t:=((d.continuousAt (x:=1)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))).mul (fm_limit hs hk)
  have h:=t.sub (((g.continuousAt (x:=1)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))).mul (field_limit hs hk))
  convert h using 1
  · funext u;unfold sound Darboux.even;change _=den K u*(ff u*mom s K u)-((s+Darboux.special K)*den K u+3*ff u)*field s K u;ring
  · congr 1;unfold Darboux.delta den ff;ring
def A(s K:ℝ):=sound s K 0
def B(s K:ℝ):=soundP s K 0
def L(s K:ℝ):=K*field s K 0+6*(∫u in (0:ℝ)..1,field s K u)
def M(s K:ℝ):=K*mom s K 0-3*field s K 0
theorem B_trace (s K:ℝ):B s K=Darboux.x s K*M s K:=by unfold B soundP M;rw[Darboux.uvP]
theorem A_trace{s K:ℝ}(hs:1≤s)(hk:allowed K):A s K= -2*s*Darboux.delta K+Darboux.x s K*L s K:=by
  let Q:=fun u:ℝ=>sound s K u-Darboux.x s K*den K u*field s K u
  let F:=fun u:ℝ=>∫t in (0:ℝ)..u,(Z s K) (DC.clip t)
  have c:Continuous (fun t=>(Z s K) (DC.clip t)):=(Z s K).continuous.comp DC.clipC
  have fd(t:ℝ)(h:t∈Ico (0:ℝ) 1):HasDerivAt F (field s K t) t:=by
    have e:=chart hs hk (DC.clip t);rw [DC.clip_val ⟨h.1,h.2.le⟩] at e;rw[e]
    exact (c.integral_hasStrictDerivAt 0 t).hasDerivAt
  have dd(t:ℝ):HasDerivAt (den K) 3 t:=by unfold den;apply ((hasDerivAt_const t K).fun_add ((hasDerivAt_id' t).const_mul 3)).congr_deriv;ring
  have D(t:ℝ)(h:t∈Ico (0:ℝ) 1):HasDerivAt (fun u=>Q u+6*Darboux.x s K*F u) 0 t:=by
    apply ((((equation hs hk).yd t h).fun_sub (((dd t).const_mul (Darboux.x s K)).fun_mul (fieldD hs h))).fun_add ((fd t h).const_mul _)).congr_deriv
    unfold soundP Darboux.one;ring
  have denC:Continuous (den K):=by unfold den;fun_prop
  have dL:=((sound_limit hs hk).sub (((tendsto_const_nhds (x:=Darboux.x s K)).mul ((denC.continuousAt (x:=1)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ))))).mul (field_limit hs hk))).add
    ((tendsto_const_nhds (x:=6*Darboux.x s K)).mul ((c.integral_hasStrictDerivAt 0 1).hasDerivAt.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))))
  have E:Tendsto (fun _:ℝ=>Q 0+6*Darboux.x s K*F 0) (𝓝[<]1) (𝓝 (-(s+Darboux.special K)*Darboux.delta K-(Darboux.x s K*den K 1)*1+6*Darboux.x s K*F 1)):=by
    apply dL.congr';filter_upwards[left_dom] with u h;exact Paths.constant (convex_Ico 0 1) D ⟨h.1.le,h.2⟩ (by norm_num)
  have e:=tendsto_nhds_unique tendsto_const_nhds E
  have endF:F 1=∫u in (0:ℝ)..1,field s K u:=by
    apply intervalIntegral.integral_congr;intro u hu
    have h:u∈Icc (0:ℝ) 1:=by simpa only [uIcc_of_le zero_le_one] using hu
    have z:=chart hs hk (DC.clip u);rw [DC.clip_val h] at z;exact z.symm
  have f0:F 0=0:=by simp[F]
  rw[f0,endF] at e;dsimp [Q] at e
  unfold A L Darboux.x Darboux.delta den at *;linear_combination (norm:=ring) e
end AdS4CFT3.Planar.Hor.OddK
