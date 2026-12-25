import AdS4CFT3.HorizonVolterraData
/-! # Whole-interval, uniform weighted contraction for the neutral shear master
The odd potential is not small (it equals −6 at the chaos horizon).
Conjugating by exp(8(u−1)) gives norm ≤7/16 on K∈[−4,−2], s≥1. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hor.OddK
open SoundK
def allowed(K:ℝ):Prop:=K∈Icc (-4:ℝ) (-2)
def weight(u:ℝ):=Real.exp (8*(u-1))
def w:X:=⟨fun u=>weight u,by unfold weight;fun_prop⟩
lemma wpos(u:ℝ):0<weight u:=Real.exp_pos _
lemma wnorm:‖w‖≤1:=by
  apply (ContinuousMap.norm_le _ zero_le_one).2;intro u
  change ‖weight u‖≤1
  rw [Real.norm_eq_abs,abs_of_pos (wpos _)]
  exact Real.exp_le_one_iff.2 (by linarith [u.property.2])
def gain(u v:ℝ):=Real.exp (-8*(max 0 (v-u)))
lemma gain_le(u v:ℝ):gain u v≤1:=Real.exp_le_one_iff.2 (by linarith [le_max_left (0:ℝ) (v-u)])
lemma gain_ratio{u v:ℝ}(uv:u≤v):weight u/weight v=gain u v:=by
  unfold weight gain;rw [max_eq_right (sub_nonneg.mpr uv),←Real.exp_sub];congr 1;ring
lemma gC(u:ℝ):Continuous (gain u):=by unfold gain;fun_prop
lemma gmass{u:ℝ}(h:u≤1):∫v in u..1,gain u v ≤ 1/8:=by
  let a:=fun v:ℝ=>Real.exp (-8*(v-u))
  have c:Continuous a:=by unfold a;fun_prop
  have d(v:ℝ):HasDerivAt (fun z=> -(a z)/8) (a v) v:=by
    apply (((((hasDerivAt_id' v).sub_const u).const_mul (-8:ℝ)).exp.neg).div_const 8).congr_deriv
    unfold a;ring
  have p:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=u) (b:=1) (fun v _=>d v) (c.intervalIntegrable ..)
  have eq:(∫v in u..1,gain u v)=∫v in u..1,a v:=by
    apply intervalIntegral.integral_congr;intro v hv;rw [uIcc_of_le h] at hv;unfold gain a;rw[max_eq_right (sub_nonneg.mpr hv.1)]
  have au:a u=1:=by simp[a]
  rw [eq,p,au];have ap:0<a 1:=Real.exp_pos _;linarith
def profile(K:ℝ)(Y:X):X:=⟨fun u=>(K-3*(u:ℝ))*Y u/weight u,by
  unfold weight;fun_prop (disch:=intro u;exact (Real.exp_pos _).ne')⟩
def T(s:ℝ)(hs:1≤s)(K:ℝ)(Y:X):X:=⟨fun u=>weight u*Green.val s (profile K Y) u,
  (show Continuous (fun u:DC.Dom=>weight u) by unfold weight;fun_prop).mul (Green.valC hs _)⟩
def integrand(s K u:ℝ)(Y:X)(v:ℝ):=gain u v*kernel s u v*(K-3*(DC.clip v:ℝ))*Green.atom Y v
lemma ik_bound{s K:ℝ}(hs:1≤s)(hK:allowed K)(Y:X)(u v:ℝ):
    ‖integrand s K u Y v‖≤gain u v*(7/2)*‖Y‖:=by
  have a:|K-3*(DC.clip v:ℝ)|≤7:=by apply abs_le.2;have t:0≤(DC.clip v:ℝ):=(DC.clip v).property.1;have l:(DC.clip v:ℝ)≤1:=(DC.clip v).property.2;constructor <;> linarith [hK.1,hK.2]
  have b:‖kernel s u v‖≤1/2:=by rw[Real.norm_eq_abs,abs_of_nonneg (show 0≤kernel s u v from (theta_bound hs (le_max_left _ _)).1)];exact (theta_bound hs (le_max_left ..)).2
  have aa:‖K-3*(DC.clip v:ℝ)‖≤7:=by simpa using a
  have p:0≤gain u v:=(Real.exp_pos _).le
  unfold integrand;rw [norm_mul,norm_mul,norm_mul,Real.norm_of_nonneg p]
  calc _ ≤ ((gain u v*(1/2))*7)*‖Y‖:=by gcongr <;> first | exact aa | exact Green.atom_le Y v
       _ = _:=by ring
lemma intG{s K:ℝ}(hs:1≤s)(hK:allowed K)(u:ℝ)(Y:X)(a b:ℝ):IntervalIntegrable (integrand s K u Y) volume a b:=by
  apply boundInt (C:=(7/2)*‖Y‖)
  · unfold integrand;exact ((((gC u).measurable.mul (kernM s u)).mul
      (measurable_const.sub (measurable_const.mul (continuous_subtype_val.comp DC.clipC).measurable))).mul (Green.atomM Y))
  · intro v;apply (ik_bound hs hK Y u v).trans
    have h:=mul_le_mul_of_nonneg_right (gain_le u v) (show 0≤(7/2:ℝ)*‖Y‖ by positivity)
    simpa only [mul_assoc,one_mul] using h
lemma form{s:ℝ}(hs:1≤s)(K:ℝ)(Y:X)(u:DC.Dom):
    T s hs K Y u=∫v in (u:ℝ)..1,integrand s K u Y v:=by
  change weight u*Green.val s (profile K Y) u=_
  rw [Green.val_form hs _ u.property,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr;intro v hv;rw [uIcc_of_le u.property.2] at hv
  by_cases e:v=1
  · simp [integrand,Green.atom,e]
  · have vv:v∈Icc (0:ℝ) 1:=⟨u.property.1.trans hv.1,hv.2⟩
    simp only [Green.atom,if_neg e,profile,ContinuousMap.coe_mk,DC.clip_val vv,integrand]
    have w:=gain_ratio hv.1;rw [←w];ring
lemma opnorm{s K:ℝ}(hs:1≤s)(hK:allowed K)(Y:X):‖T s hs K Y‖≤(7/16)*‖Y‖:=by
  apply (ContinuousMap.norm_le _ (by positivity)).2;intro u;rw [form]
  have h:=intervalIntegral.norm_integral_le_integral_norm (μ:=volume) (f:=integrand s K u Y) u.property.2
  have i:=intG hs hK u Y (u:ℝ) 1
  have w:Continuous (fun v=>gain u v*((7/2)*‖Y‖)):=by have c:=gC (u:ℝ);fun_prop
  have p:=intervalIntegral.integral_mono_on u.property.2 i.norm (w.intervalIntegrable ..) (fun t _=>by simpa [mul_assoc] using ik_bound hs hK Y u t)
  rw [intervalIntegral.integral_mul_const] at p
  have q:=mul_le_mul_of_nonneg_right (gmass u.property.2) (show 0≤(7/2:ℝ)*‖Y‖ by positivity)
  linarith
lemma tsub{s K:ℝ}(hs:1≤s)(hK:allowed K)(Y Z:X):T s hs K Y-T s hs K Z=T s hs K (Y-Z):=by
  ext u;simp only [ContinuousMap.sub_apply,form]
  rw [←intervalIntegral.integral_sub (intG hs hK ..) (intG hs hK ..)]
  apply intervalIntegral.integral_congr;intro v _
  by_cases e:v=1 <;> simp [integrand,Green.atom,e,mul_sub]
end AdS4CFT3.Planar.Hor.OddK
