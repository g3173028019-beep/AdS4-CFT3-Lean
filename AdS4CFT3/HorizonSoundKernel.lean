import AdS4CFT3.PlanarComplexLag
/-! # Uniform incoming sound kernel near positive imaginary frequency
Single-integral Green operator for (fy′)′−2sy′+(1−u)y=0.
The logarithmic horizon depth appears only in a nonnegative lag. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hor.SoundK
open DC ComplexMode
abbrev X:=C(DC.Dom,ℝ)
def raw(Y:X)(v:ℝ):=(1-(DC.clip v:ℝ))*Y (DC.clip v)
def dep(v:ℝ):=ComplexMode.ext 0 v
def decay(s L:ℝ):=Real.exp (-2*s*L)
def theta(s L:ℝ):=(1-decay s L)/(2*s)
def gap(u v:ℝ):=max 0 (dep v-dep u)
def kernel(s u v:ℝ):=theta s (gap u v)
def base(Y:X)(u:ℝ):=∫v in u..1,raw Y v
def tail(s:ℝ)(Y:X)(u:ℝ):=∫v in u..1,decay s (dep v)*raw Y v
def V(s:ℝ)(Y:X)(u:ℝ):=(base Y u-Real.exp (2*s*(DC.depth 0 u))*tail s Y u)/(2*s)
lemma rawC(Y:X):Continuous (raw Y):=by
  unfold raw;exact (continuous_const.sub (continuous_subtype_val.comp DC.clipC)).mul (Y.continuous.comp DC.clipC)
lemma raw_le(Y:X)(v:ℝ):‖raw Y v‖≤‖Y‖:=by
  have a:0≤1-(DC.clip v:ℝ):=sub_nonneg.mpr (DC.clip v).property.2
  have b:1-(DC.clip v:ℝ)≤1:=sub_le_self _ (DC.clip v).property.1
  rw [raw,norm_mul,Real.norm_eq_abs,abs_of_nonneg a]
  calc _ ≤ 1*‖Y (DC.clip v)‖:=mul_le_mul_of_nonneg_right b (norm_nonneg _)
       _ ≤ ‖Y‖:=by simpa using Y.norm_coe_le_norm (DC.clip v)
lemma raw1(Y:X):raw Y 1=0:=by simp[raw,DC.clip,projIcc_of_mem zero_le_one (show (1:ℝ)∈Icc 0 1 by norm_num)]
lemma depM:Measurable dep:=ComplexMode.ext_m (by norm_num: (0:ℝ)<3)
lemma depE{v:ℝ}(h:v∈Ico (0:ℝ) 1):dep v=DC.depth 0 v:=by simp [dep,ComplexMode.ext,h]
lemma dep_pos(v:ℝ):0≤dep v:=by
  by_cases h:v∈Ico (0:ℝ) 1
  · rw [depE h];simpa [DC.depth] using ComplexMode.depth_mono (by norm_num: (0:ℝ)<3) (show (0:ℝ)∈Ico 0 1 by norm_num) h h.1
  · simp [dep,ComplexMode.ext,h]
lemma decay_le{s L:ℝ}(s0:0≤s)(l:0≤L):decay s L≤1:=by unfold decay;apply Real.exp_le_one_iff.mpr;nlinarith [mul_nonneg s0 l]
lemma theta_bound{s L:ℝ}(h:1≤s)(l:0≤L):0≤theta s L ∧ theta s L≤1/2:=by
  have e:=decay_le (show 0≤s by linarith) l
  have p:0<decay s L:=Real.exp_pos _
  constructor
  · unfold theta;exact div_nonneg (sub_nonneg.mpr e) (by linarith)
  · unfold theta;apply (div_le_iff₀ (by linarith)).2;linarith
lemma decayD(s L:ℝ):HasDerivAt (fun t=>decay t L) ((-2*L)*decay s L) s:=by
  convert ((((hasDerivAt_id' s).const_mul (-2:ℝ)).mul_const L).exp) using 1 <;> simp [decay] <;> ring
lemma decay_control{s L:ℝ}(h:1≤s)(l:0≤L):‖(-2*L)*decay s L‖≤1:=by
  have p:0<decay s L:=Real.exp_pos _
  have b:2*L≤Real.exp (2*s*L):=by nlinarith [Real.add_one_le_exp (2*s*L),mul_nonneg (sub_nonneg.mpr h) l]
  have e:=mul_le_mul_of_nonneg_right b p.le
  rw [show Real.exp (2*s*L)*decay s L=1 by unfold decay; rw [←Real.exp_add];convert Real.exp_zero using 2;ring] at e
  rw [Real.norm_eq_abs,abs_of_nonpos (by nlinarith [mul_nonneg l p.le])];linarith
lemma decay_lip{s t L:ℝ}(hs:1≤s)(ht:1≤t)(l:0≤L):‖decay s L-decay t L‖≤‖s-t‖:=by
  simpa using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (fun x (_:x∈Ici (1:ℝ))=>(decayD x L).hasDerivWithinAt)
    (fun _ h=>decay_control h l) (convex_Ici 1) ht hs
lemma thetaD{s:ℝ}(h:s≠0)(L:ℝ):HasDerivAt (fun t=>theta t L)
    (((1+2*s*L)*decay s L-1)/(2*s^2)) s:=by
  apply (((hasDerivAt_const s (1:ℝ)).fun_sub (decayD s L)).fun_div ((hasDerivAt_id' s).const_mul 2) (by simpa)).congr_deriv
  field_simp [h] <;> ring
lemma theta_control{s L:ℝ}(h:1≤s)(l:0≤L):‖((1+2*s*L)*decay s L-1)/(2*s^2)‖≤1/2:=by
  have p:0<decay s L:=Real.exp_pos _
  have b:1+2*s*L≤Real.exp (2*s*L):=by linarith [Real.add_one_le_exp (2*s*L)]
  have e:=mul_le_mul_of_nonneg_right b p.le
  rw [show Real.exp (2*s*L)*decay s L=1 by unfold decay;rw [←Real.exp_add];convert Real.exp_zero using 2;ring] at e
  rw [Real.norm_eq_abs,abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)),←neg_div]
  apply (div_le_iff₀ (by positivity)).2
  nlinarith [mul_nonneg (show 0≤1+2*s*L by nlinarith [mul_nonneg (show 0≤s by linarith) l]) p.le,sq_nonneg (s-1)]
lemma theta_lip{s t L:ℝ}(hs:1≤s)(ht:1≤t)(l:0≤L):‖theta s L-theta t L‖≤(1/2)*‖s-t‖:=by
  apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=fun z:ℝ=>theta z L) (f':=fun z:ℝ=>((1+2*z*L)*decay z L-1)/(2*z^2)) _ _ (convex_Ici 1) ht hs
  · intro z hz;apply (thetaD (s:=z) (by change 1≤z at hz;linarith) L).hasDerivWithinAt
  · intro z hz;exact theta_control hz l
lemma boundInt{g:ℝ→ℝ}{C:ℝ}(m:Measurable g)(h:∀t,‖g t‖≤C)(x z:ℝ):IntervalIntegrable g volume x z:=by
  rw [intervalIntegrable_iff];exact Measure.integrableOn_of_bounded (measure_Ioc_lt_top.ne) m.aestronglyMeasurable (ae_of_all _ h)
lemma tailInt{s:ℝ}(hs:0≤s)(Y:X)(x z:ℝ):IntervalIntegrable (fun v=>decay s (dep v)*raw Y v) volume x z:=by
  apply boundInt (C:=‖Y‖)
  · exact (Real.continuous_exp.measurable.comp (measurable_const.mul depM)).mul (rawC Y).measurable
  · intro t;rw [norm_mul,Real.norm_eq_abs,abs_of_pos (show 0<decay s (dep t) from Real.exp_pos _)]
    simpa using mul_le_mul (decay_le hs (dep_pos t)) (raw_le Y t) (norm_nonneg _) zero_le_one
lemma primitiveC{g:ℝ→ℝ}(h:∀a b,IntervalIntegrable g volume a b):Continuous (fun u:ℝ=>∫t in u..1,g t):=by
  have c:=intervalIntegral.continuous_primitive h 1
  convert c.neg using 1;funext x;rw[intervalIntegral.integral_symm];rfl
lemma baseC(Y:X):Continuous (base Y):=primitiveC ((rawC Y).intervalIntegrable)
lemma tailC{s:ℝ}(hs:0≤s)(Y:X):Continuous (tail s Y):=primitiveC (tailInt hs Y)
end AdS4CFT3.Planar.Hor.SoundK
