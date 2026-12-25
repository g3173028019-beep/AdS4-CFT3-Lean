import AdS4CFT3.StarTriangle
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # The convergent scalar three-leg EAdS₄ contact integral
We first put the third boundary insertion at infinity. This is a position-space bulk
integral over the actual Poincaré half-space, with its z⁻⁴ volume; positivity supplies the
Fubini certificates. Endpoints on the extremal/divergent loci are not defined by continuation. -/
namespace AdS4CFT3.AdSContactThree
noncomputable section
open CFT Scalar MeasureTheory Set Real Filter
open scoped Topology

abbrev rayMeasure : Measure ℝ := volume.restrict (Ioi 0)
def beta (a b : ℝ) := Gamma a*Gamma b/Gamma (a+b)
def ray (a b t : ℝ) := t^(a-1)*(1+t)^(-(a+b))
theorem beta_pos {a b : ℝ} (ha : 0<a) (hb : 0<b) : 0<beta a b :=
  div_pos (mul_pos (Gamma_pos_of_pos ha) (Gamma_pos_of_pos hb)) (Gamma_pos_of_pos (add_pos ha hb))

def toRay (x : ℝ) := x/(1-x)
lemma toRay_image : toRay '' Ioo 0 1=Ioi 0 := by
  ext y;constructor
  · rintro ⟨x,h,rfl⟩;exact div_pos h.1 (sub_pos.mpr h.2)
  · intro h;have hy : 0<y := h
    refine ⟨y/(1+y),⟨div_pos hy (by positivity),(div_lt_one (by positivity)).2 (by linarith)⟩,?_⟩
    unfold toRay;field_simp;ring

lemma toRay_inj : InjOn toRay (Ioo 0 1) := by
  intro x hx y hy h;change x/(1-x)=y/(1-y) at h
  rw [div_eq_div_iff (sub_pos.mpr hx.2).ne' (sub_pos.mpr hy.2).ne'] at h;nlinarith

lemma toRay_deriv {x : ℝ} (hx : x∈Ioo 0 1) : HasDerivAt toRay (1/(1-x)^2) x := by
  have h:=(hasDerivAt_id x).div ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)) (sub_pos.mpr hx.2).ne'
  convert h using 1
  · rfl
  · dsimp;ring

lemma euler_pull (a b : ℝ) {x : ℝ} (hx : x∈Ioo 0 1) :
    (1/(1-x)^2)*ray a b (toRay x)=x^(a-1)*(1-x)^(b-1) := by
  have hy : 0<1-x := sub_pos.mpr hx.2
  have hsum : 1+x/(1-x)=(1-x)⁻¹ := by field_simp <;> ring
  have hJ : 1/(1-x)^2=(1-x)^(-2:ℝ) := by rw [rpow_neg hy.le];norm_num
  have hb : (1-x)^(-2:ℝ)*(1-x)^(-(a-1))*(1-x)^(a+b)=(1-x)^(b-1) := by
    rw [←rpow_add hy,←rpow_add hy];congr 1;ring
  have hu : x^(a-1)/(1-x)^(a-1)=x^(a-1)*(1-x)^(-(a-1)) := by rw [div_eq_mul_inv,rpow_neg hy.le]
  have hv : ((1-x)⁻¹)^(-(a+b))=(1-x)^(a+b) := by rw [inv_rpow hy.le,←rpow_neg hy.le,neg_neg]
  rw [←hb,hJ,ray,toRay,hsum,div_rpow hx.1.le hy.le,hu,hv];ring

theorem beta_ray {a b : ℝ} (ha : 0<a) (hb : 0<b) : (∫ t,ray a b t ∂rayMeasure)=beta a b := by
  have h:=integral_image_eq_integral_abs_deriv_smul (s:=Ioo 0 1) (f:=toRay) measurableSet_Ioo
    (fun x hx=>(toRay_deriv hx).hasDerivWithinAt) toRay_inj (ray a b)
  rw [toRay_image] at h
  change (∫ t in Ioi 0,ray a b t)=_
  rw [h];calc
    _=∫ x in Ioo (0:ℝ) 1,x^(a-1)*(1-x)^(b-1) := by
      apply setIntegral_congr_fun measurableSet_Ioo;intro x hx
      change abs (1/(1-x)^2) * ray a b (toRay x)=_
      rw [abs_of_nonneg (by positivity : 0≤1/(1-x)^2),euler_pull _ _ hx]
    _=beta a b := by
      rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one]
      exact JacobiNorm.beta_integral ha hb

def mixedDen (A B a b t : ℝ) := t^(b-1)*(A+t*B)^(-(a+b))

lemma feynman_scale {A B : ℝ} (hA : 0<A) (hB : 0<B) (a b : ℝ) {t : ℝ} (ht : 0<t) :
    (A/B)*mixedDen A B a b ((A/B)*t)=A^(-a)*B^(-b)*ray b a t := by
  have hr : 0<A/B := div_pos hA hB
  have hlink : A+A/B*t*B=A*(1+t) := by field_simp <;> ring
  have hpow : A/B*(A/B)^(b-1)=(A/B)^b := by
    rw [mul_comm,←rpow_add_one hr.ne'];congr 1;ring
  have hC : (A/B)^b*A^(-(a+b))=A^(-a)*B^(-b) := by
    rw [div_rpow hA.le hB.le,div_eq_mul_inv,←rpow_neg hB.le,mul_right_comm,←rpow_add hA]
    congr 2;ring
  unfold mixedDen ray
  rw [hlink,mul_rpow hr.le ht.le,mul_rpow hA.le (by positivity),show b+a=a+b by ring,←hC,←hpow];ring

/-- Positive real Feynman parameter formula, before any spacetime integration. -/
theorem feynman {A B a b : ℝ} (hA : 0<A) (hB : 0<B) (ha : 0<a) (hb : 0<b) :
    (∫ t,mixedDen A B a b t ∂rayMeasure)=A^(-a)*B^(-b)*beta b a := by
  change (∫ t in Ioi 0,mixedDen A B a b t)=_
  calc _=∫ t in Ioi 0,(A/B)*mixedDen A B a b ((A/B)*t) := by
          rw [integral_const_mul];simpa only [smul_eq_mul,mul_zero] using (integral_comp_mul_left_Ioi' (mixedDen A B a b) 0 (div_pos hA hB)).symm
       _=∫ t in Ioi 0,(A^(-a)*B^(-b))*ray b a t :=
          setIntegral_congr_fun measurableSet_Ioi (fun t ht=>feynman_scale hA hB a b ht)
       _=_ := by rw [integral_const_mul,beta_ray hb ha]


lemma radial_power {u v M : ℝ} (hu : 0<u) (hv : 0<v) (hM : 0<M) :
    (∫ z in Ioi (0:ℝ),z^(2*u-1)*(M+z^2)^(-(u+v)))= 1/2*M^(-v)*beta u v := by
  let g:=mixedDen M 1 v u
  have ht:=integral_comp_rpow_Ioi_of_pos (g:=g) (by norm_num : (0:ℝ)<2)
  have h (z : ℝ) (hz : z∈Ioi 0) : (2*z^((2:ℝ)-1)) • g (z^(2:ℝ))=
      2*(z^(2*u-1)*(M+z^2)^(-(u+v))) := by
    have hpow : z*(z^2)^(u-1)=z^(2*u-1) := by
      rw [←rpow_two,←rpow_mul (le_of_lt hz),mul_comm,←rpow_add_one (ne_of_gt hz)];congr 1;ring
    simp only [g,mixedDen,smul_eq_mul,rpow_two,mul_one,show (2:ℝ)-1=1 by norm_num,rpow_one,
      show v+u=u+v by ring,←hpow];ring
  rw [setIntegral_congr_fun measurableSet_Ioi h,integral_const_mul] at ht
  have hg:=feynman hM (by norm_num : (0:ℝ)<1) hv hu
  change (∫ t in Ioi 0,g t)=_ at hg
  rw [hg,one_rpow,mul_one] at ht;linarith

lemma centered {d M : ℝ} (hM : 0<M) (p : E3) :
    (∫ y:E3,(dist y p^2+M)^(-d))=M^(3/2-d)*kernelMass d := by
  let r:=sqrt M
  have hr : 0<r:=sqrt_pos.mpr hM
  have hr2 : r^2=M:=sq_sqrt hM.le
  have he (y:E3) : (dist y p^2+M)^(-d)=M^(-d)*kernelShape d (r⁻¹ • (p-y)) := by
    rw [dist_comm y p,dist_eq_norm,kernelShape,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    have a : ‖p-y‖^2+M=M*(1+(r⁻¹*‖p-y‖)^2) := by rw [←hr2];field_simp [hr.ne'] <;> ring
    rw [a,mul_rpow hM.le (by positivity)]
  have h3 : r^3=M^(3/2:ℝ) := by
    change (sqrt M)^3=_;rw [sqrt_eq_rpow,←rpow_natCast,←rpow_mul hM.le];congr 1;norm_num
  simp_rw [he];rw [integral_const_mul,
    integral_sub_left_eq_self (fun y:E3=>kernelShape d (r⁻¹ • y)) volume p,
    Measure.integral_comp_inv_smul_of_nonneg volume (kernelShape d) hr.le,
    show Module.finrank ℝ E3=3 by simp [E3],smul_eq_mul,h3]
  change M^(-d)*(M^(3/2:ℝ)*kernelMass d)=_;rw [←mul_assoc,←rpow_add hM];congr 2;ring

def center (t : ℝ) (x y : E3) := (1/(1+t)) • x + (1-1/(1+t)) • y
def shiftMass (t : ℝ) (r : ℝ) := t/(1+t)^2*r^2

lemma square {t : ℝ} (ht : 0<t) (z : ℝ) (v x y : E3) :
    (z^2+dist v x^2)+t*(z^2+dist v y^2)=
    (1+t)*(dist v (center t x y)^2+(z^2+shiftMass t (dist x y))) := by
  have h:=StarConvolution.complete_square x y v (1/(1+t))
  change 1/(1+t)*dist v x^2+(1-1/(1+t))*dist v y^2=
    dist v (center t x y)^2+1/(1+t)*(1-1/(1+t))*dist x y^2 at h
  unfold shiftMass;field_simp [show 1+t≠0 by positivity] at h ⊢
  linear_combination h

lemma shift_pos {t r : ℝ} (ht : 0<t) (hr : 0<r) : 0<shiftMass t r := by unfold shiftMass;positivity

lemma shift_scale {t r : ℝ} (ht : 0<t) (hr : 0<r) (A b c s : ℝ) (hs : s-2*A=c) :
    t^(b-1)*(1+t)^(-s)*(shiftMass t r)^(-A)=
    (r^(-2*A))*(t^(b-A-1)*(1+t)^(-c)) := by
  have hp : 0<1+t:=by positivity
  have ht2 : ((1+t)^2)^(-A)=(1+t)^(-2*A) := by
    rw [←rpow_two,←rpow_mul hp.le];congr 1;ring
  have hr2 : (r^2)^(-A)=r^(-2*A) := by rw [←rpow_two,←rpow_mul hr.le];congr 1;ring
  rw [shiftMass,mul_rpow (by positivity) (sq_nonneg r),div_rpow ht.le (sq_nonneg _),ht2,hr2,
    div_eq_mul_inv,←rpow_neg hp.le]
  have h1 : t^(b-1)*t^(-A)=t^(b-A-1) := by rw [←rpow_add ht];congr 1;ring
  have h2 : (1+t)^(-s)*(1+t)^(-(-2*A))=(1+t)^(-c) := by rw [←rpow_add hp];congr 1;linarith
  rw [←h1,←h2];ring


/-- Pairwise conformal weights: the dimensions are a=p+r, b=p+q, c=q+r.
These strict inequalities are precisely the non-extremal convergence conditions together
with the condition that their sum exceeds the boundary dimension three. -/
structure Data where
  p : ℝ
  q : ℝ
  r : ℝ
  hp : 0<p
  hq : 0<q
  hr : 0<r
  total : 3/2<p+q+r

namespace Data
def a (d : Data) := d.p+d.r
def b (d : Data) := d.p+d.q
def c (d : Data) := d.q+d.r
def s (d : Data) := d.a+d.b
def u (d : Data) := d.p+d.q+d.r-3/2
lemma hu (d : Data) : 0<d.u := sub_pos.mpr d.total
lemma hs (d : Data) : 3/2<d.s := by unfold s a b;linarith [d.hp,d.total]
lemma ha (d : Data) : 0<d.a := add_pos d.hp d.hr
lemma hb (d : Data) : 0<d.b := add_pos d.hp d.hq
lemma bal (d : Data) : d.s-2*d.p=d.c := by unfold s a b c;ring
lemma radial (d : Data) : 3/2-d.s = -(d.u+d.p) := by unfold s a b u;ring
lemma volume (d : Data) : 2*d.u-1=d.a+d.b+d.c-4 := by unfold u a b c;ring
end Data

abbrev Point := ℝ×E3
abbrev halfSpace : Measure Point := rayMeasure.prod volume

def joint (d : Data) (x y : E3) (t : ℝ) (Z : Point) :=
  Z.1^(2*d.u-1)*mixedDen (Z.1^2+dist Z.2 x^2) (Z.1^2+dist Z.2 y^2) d.a d.b t

def fixedScale (d : Data) (t : ℝ) := t^(d.b-1)*(1+t)^(-d.s)*kernelMass d.s
def frameScale (d : Data) (L : ℝ) := (1/2)*kernelMass d.s*beta d.u d.p*L^(-2*d.p)

lemma space_integral (d : Data) {x y : E3} (hxy : x≠y) {t : ℝ} (ht : 0<t) (z : ℝ) :
    (∫ v:E3,joint d x y t (z,v))=fixedScale d t*
      (z^(2*d.u-1)*(shiftMass t (dist x y)+z^2)^(-(d.u+d.p))) := by
  let M:=shiftMass t (dist x y)
  have hM : 0<M:=shift_pos ht (dist_pos.mpr hxy)
  have hzm : 0<z^2+M:=by positivity
  let k:=z^(2*d.u-1)*t^(d.b-1)*(1+t)^(-d.s)
  have he (v:E3) : joint d x y t (z,v)=k*(dist v (center t x y)^2+(z^2+M))^(-d.s) := by
    unfold joint mixedDen;rw [square ht,mul_rpow (by positivity) (by change 0≤dist v _^2+(z^2+M);positivity)]
    change z^_*(t^_*((1+t)^(-d.s)*_))=_;dsimp only [k,M,Data.s];ring
  simp_rw [he];rw [integral_const_mul,centered hzm,d.radial]
  unfold fixedScale k;change _= _*(z^_*(M+z^2)^_);rw [add_comm M];ring

lemma integrated_spatial (d : Data) {x y : E3} (hxy : x≠y) {t : ℝ} (ht : 0<t) :
    (∫ z, (∫ v:E3,joint d x y t (z,v)) ∂rayMeasure)=frameScale d (dist x y)*ray d.q d.r t := by
  simp_rw [space_integral d hxy ht];rw [integral_const_mul,radial_power d.hu d.hp (shift_pos ht (dist_pos.mpr hxy))]
  have e:=shift_scale ht (dist_pos.mpr hxy) d.p d.b d.c d.s d.bal
  have hq : d.b-d.p-1=d.q-1 := by unfold Data.b;ring
  rw [hq] at e
  unfold fixedScale frameScale ray
  change _= _ * (t^(d.q-1)*(1+t)^(-d.c))
  linear_combination kernelMass d.s*beta d.u d.p/2 * e

lemma frameScale_pos (d : Data) {L : ℝ} (hL : 0<L) : 0<frameScale d L := by
  unfold frameScale;exact mul_pos (mul_pos (mul_pos (by norm_num) (kernelMass_pos d.hs)) (beta_pos d.hu d.hp))
    (rpow_pos_of_pos hL _)

lemma ray_pos {t : ℝ} (ht : 0<t) (u v : ℝ) : 0<ray u v t := by unfold ray;positivity

section Fubini
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SFinite ν]
lemma positive_fubini (f : X→Y→ℝ) (hm : Measurable (Function.uncurry f))
    (hn : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν,0≤f x y) (hsec : ∀ᵐ x ∂μ, 0<∫ y,f x y ∂ν)
    (htot : 0<∫ x,(∫ y,f x y ∂ν) ∂μ) : Integrable (Function.uncurry f) (μ.prod ν) := by
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr;constructor
  · filter_upwards [hsec] with x hx;exact Integrable.of_integral_ne_zero hx.ne'
  · apply (Integrable.of_integral_ne_zero htot.ne').congr
    filter_upwards [hn] with x hx
    apply integral_congr_ae;filter_upwards [hx] with y hy;exact (Real.norm_of_nonneg hy).symm
end Fubini

lemma joint_nonneg (d : Data) (x y : E3) {t z : ℝ} (ht : 0<t) (hz : 0<z) (v : E3) :
    0≤joint d x y t (z,v) := by unfold joint mixedDen;positivity

lemma bulk_integrable (d : Data) {x y : E3} (hxy : x≠y) {t : ℝ} (ht : 0<t) :
    Integrable (joint d x y t) halfSpace := by
  apply positive_fubini (fun z v=>joint d x y t (z,v))
  · unfold joint mixedDen Function.uncurry;fun_prop
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with z hz
    exact ae_of_all _ (fun v=>joint_nonneg d x y ht hz v)
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with z hz
    rw [space_integral d hxy ht]
    have hm:=shift_pos ht (dist_pos.mpr hxy);have hk:=kernelMass_pos d.hs
    unfold fixedScale;change 0<z at hz;positivity
  · rw [integrated_spatial d hxy ht];exact mul_pos (frameScale_pos d (dist_pos.mpr hxy)) (ray_pos ht _ _)

lemma bulk_integral (d : Data) {x y : E3} (hxy : x≠y) {t : ℝ} (ht : 0<t) :
    (∫ Z,joint d x y t Z ∂halfSpace)=frameScale d (dist x y)*ray d.q d.r t := by
  rw [integral_prod _ (bulk_integrable d hxy ht)];exact integrated_spatial d hxy ht

lemma parameter_integral (d : Data) {x y : E3} (hxy : x≠y) :
    (∫ t,(∫ Z,joint d x y t Z ∂halfSpace) ∂rayMeasure)=frameScale d (dist x y)*beta d.q d.r := by
  calc _=∫ t,frameScale d (dist x y)*ray d.q d.r t ∂rayMeasure := by
          apply setIntegral_congr_fun measurableSet_Ioi;intro t ht;exact bulk_integral d hxy ht
       _=_ := by rw [integral_const_mul,beta_ray d.hq d.hr]

lemma all_integrable (d : Data) {x y : E3} (hxy : x≠y) :
    Integrable (Function.uncurry (joint d x y)) (rayMeasure.prod halfSpace) := by
  apply positive_fubini
  · unfold joint mixedDen Function.uncurry;fun_prop
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    have hz : ∀ᵐ Z : Point ∂halfSpace,0<Z.1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
    filter_upwards [hz] with Z hZ;exact joint_nonneg d x y ht hZ Z.2
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    rw [bulk_integral d hxy ht];exact mul_pos (frameScale_pos d (dist_pos.mpr hxy)) (ray_pos ht _ _)
  · rw [parameter_integral d hxy];exact mul_pos (frameScale_pos d (dist_pos.mpr hxy)) (beta_pos d.hq d.hr)


/-- Genuine position-space product of two propagators and the third leg inserted at infinity.
The last factor is the exact infinite-boundary leg; the first is the AdS volume density. -/
def frameDensity (d : Data) (x y : E3) (Z : Point) :=
  Z.1^(-(4:ℝ))*scalarBulkKernel d.a Z.1 Z.2 x*scalarBulkKernel d.b Z.1 Z.2 y*Z.1^d.c

def frameIntegral (d : Data) (x y : E3) := ∫ Z,frameDensity d x y Z ∂halfSpace

lemma frame_factor (d : Data) (x y v : E3) {z : ℝ} (hz : 0<z) :
    frameDensity d x y (z,v)=z^(2*d.u-1)*
       ((z^2+dist v x^2)^(-d.a)*(z^2+dist v y^2)^(-d.b)) := by
  have hx : 0<z^2+dist v x^2 := by positivity
  have hy : 0<z^2+dist v y^2 := by positivity
  have h := d.volume
  have hzpow : z^(-(4:ℝ))*z^d.a*z^d.b*z^d.c=z^(2*d.u-1) := by
    rw [←rpow_add hz,←rpow_add hz,←rpow_add hz];congr 1;linarith
  unfold frameDensity
  rw [scalarBulkKernel_formula _ hz,scalarBulkKernel_formula _ hz,
    add_comm (dist v x^2),add_comm (dist v y^2),div_rpow hz.le hx.le,div_rpow hz.le hy.le,
    rpow_neg hx.le,rpow_neg hy.le,←hzpow];ring

lemma feed (d : Data) (x y v : E3) {z : ℝ} (hz : 0<z) :
    (∫ t,joint d x y t (z,v) ∂rayMeasure)=beta d.b d.a*frameDensity d x y (z,v) := by
  unfold joint;rw [integral_const_mul,feynman (by positivity) (by positivity) d.ha d.hb,frame_factor d x y v hz];ring

theorem frame_equation (d : Data) {x y : E3} (hxy : x≠y) :
    beta d.b d.a*frameIntegral d x y=frameScale d (dist x y)*beta d.q d.r := by
  calc _=∫ Z,(∫ t,joint d x y t Z ∂rayMeasure) ∂halfSpace := by
          rw [frameIntegral,←integral_const_mul];apply integral_congr_ae
          have hz : ∀ᵐ Z : Point ∂halfSpace,0<Z.1 :=
            Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
          filter_upwards [hz] with Z hZ;exact (feed d x y Z.2 hZ).symm
       _=∫ t,(∫ Z,joint d x y t Z ∂halfSpace) ∂rayMeasure := (integral_integral_swap (all_integrable d hxy)).symm
       _=_ := parameter_integral d hxy

def contactCoefficient (d : Data) :=
  π^(3/2:ℝ)/2*(Gamma d.u*Gamma d.p*Gamma d.q*Gamma d.r)/(Gamma d.a*Gamma d.b*Gamma d.c)

/-- Convergent D-function at x₃=∞ for all positive pair weights and Δsum>3, with the full
π^(3/2)/2 times four-gamma numerator. No continuation, regularization or assumed Witten integral. -/
theorem contact_at_infinity (d : Data) {x y : E3} (hxy : x≠y) :
    frameIntegral d x y=contactCoefficient d*(dist x y)^(-2*d.p) := by
  apply mul_left_cancel₀ (beta_pos d.hb d.ha).ne'
  rw [frame_equation d hxy,frameScale,kernelMass_gamma d.hs,contactCoefficient,beta,beta,beta]
  have hs : d.b+d.a=d.s := add_comm .. 
  have hC : d.q+d.r=d.c := rfl
  have hU : d.s-3/2=d.u+d.p := by linarith [d.radial]
  rw [hs,hC,hU]
  have ga := (Gamma_pos_of_pos d.ha).ne'
  have gb := (Gamma_pos_of_pos d.hb).ne'
  have gc := (Gamma_pos_of_pos (add_pos d.hq d.hr)).ne'
  have gs := (Gamma_pos_of_pos (show 0<d.s by linarith [d.hs])).ne'
  have gu := (Gamma_pos_of_pos (add_pos d.hu d.hp)).ne'
  field_simp [ga,gb,gc,gs,gu] <;> ring

theorem frame_integrable (d : Data) {x y : E3} (hxy : x≠y) : Integrable (frameDensity d x y) halfSpace := by
  apply Integrable.of_integral_ne_zero
  change frameIntegral d x y≠0;rw [contact_at_infinity d hxy]
  have hp : 0<contactCoefficient d := by
    have hc : 0<Gamma d.c:=Gamma_pos_of_pos (add_pos d.hq d.hr)
    exact div_pos (mul_pos (div_pos (rpow_pos_of_pos pi_pos _) (by norm_num))
      (mul_pos (mul_pos (mul_pos (Gamma_pos_of_pos d.hu) (Gamma_pos_of_pos d.hp))
        (Gamma_pos_of_pos d.hq)) (Gamma_pos_of_pos d.hr)))
      (mul_pos (mul_pos (Gamma_pos_of_pos d.ha) (Gamma_pos_of_pos d.hb)) hc)
  exact (mul_pos hp (rpow_pos_of_pos (dist_pos.mpr hxy) _)).ne'


section BulkInversion
open EuclideanGeometry
abbrev Ambient := WithLp 2 Point
def flat (x : E3) : Ambient := WithLp.toLp 2 (0,x)
def upper : Set Ambient := {Z|0<Z.fst}
def inversion4 (c : E3) : Ambient→Ambient := inversion (flat c) 1
def inversion3 (c : E3) : E3→E3 := inversion c 1

lemma integral_upper (F : Ambient→ℝ) :
    (∫ Z:Point,F (WithLp.toLp 2 Z) ∂halfSpace)=∫ Z in upper,F Z := by
  have hh: (WithLp.toLp 2 : Point→Ambient) ⁻¹' upper=Ioi 0 ×ˢ (univ : Set E3) := by ext Z;simp [upper]
  have q:=(WithLp.volume_preserving_toLp ℝ E3).setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 Point).measurableEmbedding F upper
  rw [hh] at q;unfold halfSpace rayMeasure;rw [Measure.restrict_prod_eq_prod_univ];exact q

lemma flat_dist_sq (Z : Ambient) (x : E3) :
    dist Z (flat x)^2=Z.fst^2+dist Z.snd x^2 := by
  simp only [dist_eq_norm,WithLp.prod_norm_sq_eq_of_L2,WithLp.sub_fst,WithLp.sub_snd]
  change ‖Z.fst-0‖^2+‖Z.snd-x‖^2=_
  rw [sub_zero,Real.norm_eq_abs,sq_abs]

lemma boundary_distance (x y : E3) : dist (flat x) (flat y)=dist x y := by
  have h:=flat_dist_sq (flat x) y
  change _=(0:ℝ)^2+dist x y^2 at h
  nlinarith [sq_nonneg (dist (flat x) (flat y)-dist x y),dist_nonneg (x:=flat x) (y:=flat y),dist_nonneg (x:=x) (y:=y)]

lemma fst_inverse (c : E3) (Z : Ambient) :
    (inversion4 c Z).fst=(1/dist Z (flat c))^2*Z.fst := by
  change (1/dist Z (flat c))^2*(Z.fst-0)+0=_;ring

lemma inverse_flat (c x : E3) : inversion4 c (flat x)=flat (inversion3 c x) := by
  apply (WithLp.ofLp_injective 2);apply Prod.ext
  · change (inversion4 c (flat x)).fst=0;rw [fst_inverse];change _=(0:ℝ);simp [flat]
  · change (1/dist (flat x) (flat c))^2 • (x-c)+c=(1/dist x c)^2 • (x-c)+c
    rw [boundary_distance]

lemma away {Z : Ambient} (hz : Z∈upper) (c : E3) : Z≠flat c := by
  rintro rfl;exact (lt_irrefl (0:ℝ)) hz

lemma inv_upper {Z : Ambient} (hz : Z∈upper) (c : E3) : inversion4 c Z∈upper := by
  change 0<(inversion4 c Z).fst;rw [fst_inverse]
  have hd := dist_pos.mpr (away hz c);exact mul_pos (by positivity) hz

lemma invert_image (c : E3) : inversion4 c '' upper = upper := by
  ext Z;constructor
  · rintro ⟨u,hu,rfl⟩;exact inv_upper hu c
  · intro hz;exact ⟨inversion4 c Z,inv_upper hz c,inversion_involutive _ one_ne_zero _⟩

lemma upper_measurable : MeasurableSet upper := measurableSet_lt measurable_const (show Continuous (fun Z : Ambient=>Z.fst) by fun_prop).measurable

lemma ambient_rank : Module.finrank ℝ Ambient=4 := by
  rw [(WithLp.linearEquiv 2 ℝ Point).finrank_eq];simp [Point,E3,Module.finrank_prod]

lemma jac4 (c : E3) (Z : Ambient) : |(fderiv ℝ (inversion4 c) Z).det|=1/(dist Z (flat c))^8 := by
  rw [inversion4,fderiv_inversion]
  let U:Submodule ℝ Ambient:=(ℝ ∙ (Z-flat c))ᗮ
  change |LinearMap.det (((1:ℝ)/dist Z (flat c))^2 • U.reflection.toLinearMap)|=_
  simp only [LinearMap.det_smul,U.det_reflection,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,
    abs_of_nonneg (by positivity : 0≤1/dist Z (flat c)),ambient_rank];ring

lemma invert_integral (c : E3) (F : Ambient→ℝ) :
    (∫ Z in upper,F Z)=∫ Z in upper,(1/dist Z (flat c)^8)*F (inversion4 c Z) := by
  have h:=integral_image_eq_integral_abs_det_fderiv_smul volume (s:=upper) (f:=inversion4 c)
    (f':=fun Z=>fderiv ℝ (inversion4 c) Z) upper_measurable
    (fun Z hz=>(hasFDerivAt_inversion (c:=flat c) (R:=1) (x:=Z) (away hz c)).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
    (inversion_injective (flat c) one_ne_zero).injOn F
  simpa only [invert_image,jac4,smul_eq_mul] using h
end BulkInversion


section ThreeFinite
open EuclideanGeometry

def leg4 (δ : ℝ) (x : E3) (Z : Ambient) := (Z.fst/dist Z (flat x)^2)^δ
def volume4 (Z : Ambient) := Z.fst^(-(4:ℝ))
def two4 (d : Data) (x y : E3) (Z : Ambient) := volume4 Z*leg4 d.a x Z*leg4 d.b y Z*Z.fst^d.c
def three4 (d : Data) (x y w : E3) (Z : Ambient) := volume4 Z*leg4 d.a x Z*leg4 d.b y Z*leg4 d.c w Z

lemma leg_realized (δ : ℝ) (x : E3) {Z : Ambient} (hz : Z∈upper) :
    leg4 δ x Z=scalarBulkKernel δ Z.fst Z.snd x := by
  change 0<Z.fst at hz
  rw [scalarBulkKernel_formula δ hz,leg4,flat_dist_sq,add_comm]

lemma coord_transport (f : Point→ℝ) (F : Ambient→ℝ) (h : ∀ Z∈upper,f Z.ofLp=F Z) :
    (∫ P,f P ∂halfSpace)=∫ Z in upper,F Z := by
  rw [←integral_upper]
  apply integral_congr_ae
  have hz : ∀ᵐ P : Point ∂halfSpace,0<P.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
  filter_upwards [hz] with P hP;exact h (WithLp.toLp 2 P) hP

lemma inverse_dist {Z : Ambient} (hz : Z∈upper) {a c : E3} (ha : a≠c) :
    dist (inversion4 c Z) (flat a) =
    dist a c/dist Z (flat c)*dist Z (flat (inversion3 c a)) := by
  have hac : flat a≠flat c := fun h=>ha (congrArg WithLp.snd h)
  have haa : inversion4 c (flat a)≠flat c := fun h=>hac ((inversion_eq_center one_ne_zero).mp h)
  have q:=dist_inversion_inversion (away hz c) haa (1:ℝ)
  change dist (inversion4 c Z) (inversion4 c (inversion4 c (flat a))) =
      1^2/(dist Z (flat c)*dist (inversion4 c (flat a)) (flat c))*dist Z (inversion4 c (flat a)) at q
  rw [show inversion4 c (inversion4 c (flat a))=flat a from inversion_involutive _ one_ne_zero _,
    show dist (inversion4 c (flat a)) (flat c)=1^2/dist (flat a) (flat c) from dist_inversion_center ..,
    boundary_distance,inverse_flat,one_pow] at q
  rw [q];field_simp [(dist_pos.mpr (away hz c)).ne',(dist_pos.mpr ha).ne']

lemma other_inverse_leg (δ : ℝ) {Z : Ambient} (hz : Z∈upper) {a c : E3} (ha : a≠c) :
    leg4 δ a (inversion4 c Z)=(dist a c)^(-2*δ)*leg4 δ (inversion3 c a) Z := by
  have hA:=dist_pos.mpr ha
  have hD:=dist_pos.mpr (away hz c)
  have hU:=dist_pos.mpr (away hz (inversion3 c a))
  have h : (inversion4 c Z).fst / dist (inversion4 c Z) (flat a)^2 =
      (Z.fst/dist Z (flat (inversion3 c a))^2)/(dist a c)^2 := by
    rw [fst_inverse,inverse_dist hz ha];field_simp <;> ring
  have hc : ((dist a c)^2)^δ=(dist a c)^(2*δ) := by rw [←rpow_two,←rpow_mul hA.le]
  change 0<Z.fst at hz
  unfold leg4;rw [h,div_rpow (div_nonneg (le_of_lt hz) (sq_nonneg _)) (sq_nonneg _),hc,
    show (-2:ℝ)*δ=-(2*δ) by ring,rpow_neg hA.le];ring

lemma center_leg (δ : ℝ) {Z : Ambient} (hz : Z∈upper) (c : E3) :
    leg4 δ c (inversion4 c Z)=Z.fst^δ := by
  unfold leg4;rw [fst_inverse,show dist (inversion4 c Z) (flat c)=1^2/dist Z (flat c) from dist_inversion_center ..]
  congr 1;field_simp [(dist_pos.mpr (away hz c)).ne']

lemma volume_inverse {Z : Ambient} (hz : Z∈upper) (c : E3) :
    (1/dist Z (flat c)^8)*volume4 (inversion4 c Z)=volume4 Z := by
  have hi:=inv_upper hz c
  change 0<(inversion4 c Z).fst at hi
  change 0<Z.fst at hz
  unfold volume4;rw [rpow_neg hi.le,rpow_neg (le_of_lt hz),fst_inverse]
  norm_num only [Real.rpow_ofNat]
  field_simp [(dist_pos.mpr (away hz c)).ne',ne_of_gt hz]

def fullDensity (d : Data) (x y w : E3) (Z : Point) :=
  Z.1^(-(4:ℝ))*scalarBulkKernel d.a Z.1 Z.2 x*scalarBulkKernel d.b Z.1 Z.2 y*scalarBulkKernel d.c Z.1 Z.2 w
def fullIntegral (d : Data) (x y w : E3) := ∫ Z,fullDensity d x y w Z ∂halfSpace

lemma move_to_infinity (d : Data) {x y w : E3} (hx : x≠w) (hy : y≠w) :
    fullIntegral d x y w=(dist x w)^(-2*d.a)*(dist y w)^(-2*d.b)*
      frameIntegral d (inversion3 w x) (inversion3 w y) := by
  have hthree : fullIntegral d x y w=∫ Z in upper,three4 d x y w Z :=
    coord_transport _ _ (fun Z hZ=>by simp only [fullDensity,three4,volume4,leg_realized _ _ hZ];rfl)
  have htwo : frameIntegral d (inversion3 w x) (inversion3 w y)=
      ∫ Z in upper,two4 d (inversion3 w x) (inversion3 w y) Z :=
    coord_transport _ _ (fun Z hZ=>by simp only [frameDensity,two4,volume4,leg_realized _ _ hZ];rfl)
  rw [hthree,invert_integral w,htwo,←integral_const_mul]
  apply setIntegral_congr_fun upper_measurable;intro Z hz
  change _*((volume4 _*leg4 _ _ _*leg4 _ _ _)*leg4 _ _ _)=_*(volume4 _*leg4 _ _ _*leg4 _ _ _*_)
  rw [other_inverse_leg d.a hz hx,other_inverse_leg d.b hz hy,center_leg d.c hz]
  linear_combination (dist x w)^(-2*d.a) * (dist y w)^(-2*d.b) * leg4 d.a (inversion3 w x) Z *
    leg4 d.b (inversion3 w y) Z * Z.fst^d.c * volume_inverse hz w

lemma distance_scale (d : Data) {X Y D : ℝ} (hx : 0<X) (hy : 0<Y) (hD : 0<D) :
    X^(-2*d.a)*Y^(-2*d.b)*(D/(X*Y))^(-2*d.p)=
      D^(-2*d.p)*Y^(-2*d.q)*X^(-2*d.r) := by
  rw [div_rpow hD.le (by positivity),mul_rpow hx.le hy.le,div_eq_mul_inv,mul_inv_rev,
    ←rpow_neg hx.le,←rpow_neg hy.le]
  have ax : X^(-2*d.a)*X^(-(-2*d.p))=X^(-2*d.r) := by rw [←rpow_add hx];congr 1;unfold Data.a;ring
  have byy : Y^(-2*d.b)*Y^(-(-2*d.p))=Y^(-2*d.q) := by rw [←rpow_add hy];congr 1;unfold Data.b;ring
  rw [←ax,←byy];ring

/-- Full finite-position three-point Witten diagram with no boundary point at infinity.
The proof uses the honest four-dimensional inversion Jacobian on the upper half-space. -/
theorem contact_three (d : Data) {x y w : E3} (hxy : x≠y) (hyw : y≠w) (hxw : x≠w) :
    fullIntegral d x y w=contactCoefficient d*
      ((dist x y)^(-2*d.p)*(dist y w)^(-2*d.q)*(dist x w)^(-2*d.r)) := by
  have hi : inversion3 w x≠inversion3 w y := fun h=>hxy (inversion_injective w one_ne_zero h)
  have hd:=dist_inversion_inversion hxw hyw (1:ℝ)
  change dist (inversion3 w x) (inversion3 w y)=_ at hd
  rw [one_pow,one_div,←div_eq_inv_mul] at hd
  rw [move_to_infinity d hxw hyw,contact_at_infinity d hi,hd,
    ←distance_scale d (dist_pos.mpr hxw) (dist_pos.mpr hyw) (dist_pos.mpr hxy)];ring
end ThreeFinite


theorem full_integrable (d : Data) {x y w : E3} (hxy : x≠y) (hyw : y≠w) (hxw : x≠w) :
    Integrable (fullDensity d x y w) halfSpace := by
  apply Integrable.of_integral_ne_zero
  change fullIntegral d x y w≠0
  rw [move_to_infinity d hxw hyw]
  have hi : inversion3 w x≠inversion3 w y :=
    fun h=>hxy (EuclideanGeometry.inversion_injective w one_ne_zero h)
  have h0 := frame_equation d hi
  have h1:=mul_pos (frameScale_pos d (dist_pos.mpr hi)) (beta_pos d.hq d.hr)
  have h2 : frameIntegral d (inversion3 w x) (inversion3 w y)≠0 := by
    intro h;rw [h,mul_zero] at h0;linarith
  exact mul_ne_zero (mul_ne_zero (rpow_pos_of_pos (dist_pos.mpr hxw) _).ne'
    (rpow_pos_of_pos (dist_pos.mpr hyw) _).ne') h2

#print axioms contact_three
#print axioms full_integrable
end
end AdS4CFT3.AdSContactThree

