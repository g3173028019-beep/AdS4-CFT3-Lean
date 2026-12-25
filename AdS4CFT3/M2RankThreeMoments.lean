import AdS4CFT3.M2RankThreeFourier
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
/-! # Tilted sech measures for the exact three-brane protected integral -/
namespace AdS4CFT3.M2RankThreeMoments
noncomputable section
open Real Filter MeasureTheory Set ProbabilityTheory
open M2RankThreeFourier M2RankThreeMeasure
open scoped Topology BigOperators NNReal ENNReal
def w (m:ℕ) (x:ℝ):ℝ≥0:=⟨S x^m,pow_nonneg (Sb x).1.le _⟩
def μ (m:ℕ):Measure ℝ:=volume.withDensity (fun x=>(w m x:ℝ≥0∞))
lemma wm (m:ℕ):Measurable (w m):=by
  apply measurable_coe_nnreal_real_iff.mp
  exact (cont_S.pow m).measurable
lemma w_int (m:ℕ) (f:ℝ→ℝ):Integrable f (μ m) ↔ Integrable (fun x=>S x^m*f x):=by
  exact integrable_withDensity_iff_integrable_coe_smul (wm m)
lemma w_val (m:ℕ) (f:ℝ→ℝ):(∫x,f x ∂μ m)=∫x:ℝ,S x^m*f x:=
  integral_withDensity_eq_integral_smul (wm m) f
lemma actual_real (m:ℕ) (a x:ℝ): (M2RankThreeFourier.ker m a x).re=S x^m*exp (a*x):=by
  unfold M2RankThreeFourier.ker S
  norm_cast
  ring
lemma open_strip {m:ℕ} {a:ℝ} (ha:|a|<(m:ℝ)):
    a∈interior (integrableExpSet (fun x:ℝ=>x) (μ m)):=by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(isOpen_lt continuous_abs continuous_const).eventually_mem ha] with v hv
  change Integrable (fun x:ℝ=>exp (v*x)) (μ m)
  rw [w_int]
  have hi:=fint (m:=m) (v:=(v:ℂ)) hv
  exact hi.re.congr (.of_forall fun x=>actual_real m v x)
def raw (m d:ℕ) (a x:ℝ):ℝ:=S x^m*(x^d*exp (a*x))
def M (m d:ℕ) (a:ℝ):ℝ:=∫x:ℝ,raw m d a x
lemma raw_int {m:ℕ} {a:ℝ} (ha:|a|<(m:ℝ)) (d:ℕ):Integrable (raw m d a):=
  (w_int m _).mp (integrable_pow_mul_exp_of_mem_interior_integrableExpSet (open_strip ha) d)
lemma jet {m:ℕ} {a:ℝ} (ha:|a|<(m:ℝ)) (d:ℕ):
    iteratedDeriv d (mgf (fun x:ℝ=>x) (μ m)) a=M m d a:=by
  rw [iteratedDeriv_mgf (open_strip ha) d,w_val];rfl
lemma tilted {m:ℕ} {a:ℝ} (ha:|a|<(m:ℝ)):
    mgf (fun x:ℝ=>x) (μ m) a=(∫x:ℝ,M2RankThreeFourier.ker m (a:ℂ) x).re:=by
  unfold mgf;rw [w_val,←RCLike.re_eq_complex_re,←integral_re (fint ha)]
  exact integral_congr_ae (.of_forall fun x=>(actual_real m a x).symm)
def co (a:ℝ):ℝ:=cos (π*a/2)
def rhs (a:ℝ):ℝ:=π/2*(1-a^2)
lemma base {a:ℝ} (ha:|a|<3) (hm:a≠ -1) (hp:a≠1):
    mgf (fun x:ℝ=>x) (μ 3) a=rhs a/co a:=by
  rw [tilted (by simpa using ha),third (by simpa using ha) (by exact_mod_cast hm) (by exact_mod_cast hp)]
  have he:((1-(a:ℂ)^2)/2*((π:ℂ)/Complex.cos (π*a/2)))=(((1-a^2)/2*(π/cos (π*a/2)):ℝ):ℂ):=by push_cast;rfl
  rw [he,Complex.ofReal_re];unfold rhs co;ring
def mon (m d:ℕ) (a q:ℝ):ℝ:=(Dd q)⁻¹^m*(q^d*exp (a*(π*q)))
lemma mon_eq (m d:ℕ) (a q:ℝ):mon m d a q=(π^d)⁻¹*raw m d a (π*q):=by
  unfold mon raw Dd S;rw [mul_pow];field_simp [pi_ne_zero]
lemma mon_int {m:ℕ} {a:ℝ} (ha:|a|<(m:ℝ)) (d:ℕ):Integrable (mon m d a):=by
  simp_rw [show mon m d a=fun q=>(π^d)⁻¹*raw m d a (π*q) from funext (mon_eq m d a)]
  exact ((raw_int ha d).comp_mul_left' pi_ne_zero).const_mul _
lemma mon_val (m d:ℕ) (a:ℝ):(∫q:ℝ,mon m d a q)=M m d a/π^(d+1):=by
  simp_rw [mon_eq];rw [integral_const_mul,Measure.integral_comp_mul_left];unfold M;rw [abs_inv,abs_of_pos pi_pos,smul_eq_mul,pow_succ];ring
def quad : ℕ→ℝ→ℝ
|0=>rhs
|1=>fun a=> -π*a
|2=>fun _=> -π
|_+3=>fun _=>0
lemma quadD (d:ℕ) (a:ℝ):HasDerivAt (quad d) (quad (d+1) a) a:=by
  rcases d with _|n
  · unfold quad rhs;convert ((((hasDerivAt_const a (1:ℝ)).sub ((hasDerivAt_id a).pow 2)).const_mul (π/2))) using 1 <;>simp <;>ring
  rcases n with _|n
  · unfold quad;simpa using (hasDerivAt_id a).const_mul (-π)
  rcases n with _|n <;>apply hasDerivAt_const
lemma rhs_jet (d:ℕ) (a:ℝ):iteratedDeriv d rhs a=quad d a:=by
  induction d generalizing a with
  | zero=>simp [quad]
  | succ n ih=>rw [iteratedDeriv_succ,show iteratedDeriv n rhs=quad n from funext ih];exact (quadD _ _).deriv
def wave : ℕ→ℝ→ℝ×ℝ
|0=>fun a=>(co a,sin (π*a/2))
|d+1=>fun a=>(-(wave d a).2,(wave d a).1)
lemma waveD (d:ℕ) (a:ℝ):
    HasDerivAt (fun u=>(wave d u).1) (π/2*(wave (d+1) a).1) a ∧
    HasDerivAt (fun u=>(wave d u).2) (π/2*(wave (d+1) a).2) a:=by
  induction d with
  | zero=>
    have hp:HasDerivAt (fun u:ℝ=>π*u/2) (π/2) a:=by simpa using ((hasDerivAt_id a).const_mul π).div_const 2
    constructor
    · convert hp.cos using 1 <;>simp [wave,co] <;>ring
    · convert hp.sin using 1 <;>simp [wave,co] <;>ring
  | succ n ih=>
    constructor
    · convert ih.2.neg using 1 <;>first | rfl | (simp [wave] <;>ring)
    · exact ih.1
lemma co_jet (d:ℕ) (a:ℝ):iteratedDeriv d co a=(π/2)^d*(wave d a).1:=by
  induction d generalizing a with
  | zero=>simp [wave]
  | succ n ih=>
    rw [iteratedDeriv_succ,show iteratedDeriv n co=fun u=>(π/2)^n*(wave n u).1 from funext ih]
    rw [((waveD n a).1.const_mul ((π/2)^n)).deriv,pow_succ];ring
lemma leibniz {a:ℝ} (ha:|a|<3) (hm:a≠ -1) (hp:a≠1) (hc:co a≠0) (d:ℕ):
    ∑i∈Finset.range (d+1),(d.choose i:ℝ)*M 3 i a*((π/2)^(d-i)*(wave (d-i) a).1)=quad d a:=by
  have hco:Continuous co:=by unfold co;fun_prop
  have he:(mgf (fun x:ℝ=>x) (μ 3)*co)=ᶠ[𝓝 a]rhs:=by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).eventually_mem ha,
      eventually_ne_nhds hm,eventually_ne_nhds hp,hco.continuousAt.eventually_ne hc] with y hy hm hp hc
    rw [Pi.mul_apply,base hy hm hp,div_mul_cancel₀ _ hc]
  have ht:=he.iteratedDeriv_eq d
  rw [iteratedDeriv_mul ((analyticAt_mgf (open_strip (by simpa using ha))).contDiffAt)
    (show ContDiffAt ℝ d co a from by unfold co;fun_prop),rhs_jet] at ht
  simpa only [jet (by simpa using ha : |a|<((3:ℕ):ℝ)),co_jet] using ht
def spin : ℕ→ℝ→ℝ×ℝ
|0=>fun s=>(1,s)
|d+1=>fun s=>(-(spin d s).2,(spin d s).1)
lemma ratios {a s:ℝ} (hs:sin (π*a/2)=s*co a) (n:ℕ):
    wave n a=(co a*(spin n s).1,co a*(spin n s).2):=by
  induction n with
  | zero=>simp only [wave,spin,mul_one,Prod.mk.injEq,true_and,hs];ring
  | succ n ih=>simp only [wave,spin,ih,mul_neg]
def lead (a:ℝ) (d:ℕ):ℝ:=π^2*co a*M 3 d a/π^(d+1)
lemma scaled {a s:ℝ} (ha:|a|<3) (hm:a≠ -1) (hp:a≠1) (hc:co a≠0)
    (hs:sin (π*a/2)=s*co a) (d:ℕ):
    ∑i∈Finset.range (d+1),(d.choose i:ℝ)*lead a i/(2:ℝ)^(d-i)*(spin (d-i) s).1=
      π^2*quad d a/π^(d+1):=by
  rw [←leibniz ha hm hp hc d,Finset.mul_sum,Finset.sum_div]
  apply Finset.sum_congr rfl;intro i hi
  have hd:d+1=(d-i)+(i+1):=by simp only [Finset.mem_range] at hi;omega
  rw [ratios hs,lead,hd,pow_add,div_pow];field_simp [pi_ne_zero];ring
def a₁:ℝ:=1/2
def a₃:ℝ:=3/2
lemma faces1:co a₁=sqrt 2/2 ∧ sin (π*a₁/2)=co a₁:=by
  unfold co a₁;rw [show π*(1/2)/2=π/4 by ring,cos_pi_div_four,sin_pi_div_four];exact ⟨rfl,rfl⟩
lemma faces3:co a₃= -sqrt 2/2 ∧ sin (π*a₃/2)= -co a₃:=by
  unfold co a₃;rw [show π*(3/2)/2=π-π/4 by ring,cos_sub,sin_sub,cos_pi_div_four,sin_pi_div_four]
  simp;ring
lemma rec₁ (d:ℕ):∑i∈Finset.range (d+1),(d.choose i:ℝ)*lead a₁ i/(2:ℝ)^(d-i)*(spin (d-i) 1).1=
      π^2*quad d a₁/π^(d+1):=by
  exact scaled (by norm_num [a₁]) (by norm_num [a₁]) (by norm_num [a₁])
    (by rw [faces1.1];positivity) (by simpa using faces1.2) d
lemma rec₃ (d:ℕ):∑i∈Finset.range (d+1),(d.choose i:ℝ)*lead a₃ i/(2:ℝ)^(d-i)*(spin (d-i) (-1)).1=
      π^2*quad d a₃/π^(d+1):=by
  exact scaled (by norm_num [a₃]) (by norm_num [a₃]) (by norm_num [a₃])
    (by rw [faces3.1];exact div_ne_zero (neg_ne_zero.mpr (sqrt_pos.2 (by norm_num:0<(2:ℝ))).ne') (by norm_num)) (by simpa using faces3.2) d
lemma v1_0:lead a₁ 0=((3:ℝ)*π^2+(0:ℝ)*π+(0:ℝ))/8:=by
  have ht:=rec₁ 0
  have hb:π^2*quad 0 a₁/π^(0+1)=π^2*(3:ℝ)/8:=by norm_num [quad,rhs,a₁] <;>field_simp [pi_ne_zero] <;>ring
  rw [hb] at ht
  norm_num [Finset.sum_range_succ,spin,Nat.choose_succ_succ] at ht
  linear_combination ht
lemma v1_1:lead a₁ 1=((3:ℝ)*π^2+(-8:ℝ)*π+(0:ℝ))/16:=by
  have ht:=rec₁ 1
  have hb:π^2*quad 1 a₁/π^(1+1)=-π*1/2:=by norm_num [quad,rhs,a₁] <;>field_simp [pi_ne_zero] <;>ring
  rw [hb] at ht
  norm_num [Finset.sum_range_succ,spin,Nat.choose_succ_succ,v1_0] at ht
  linear_combination ht
lemma v1_2:lead a₁ 2=((9:ℝ)*π^2+(-16:ℝ)*π+(-32:ℝ))/32:=by
  have ht:=rec₁ 2
  have hb:π^2*quad 2 a₁/π^(2+1)=(-1:ℝ):=by norm_num [quad,rhs,a₁] <;>field_simp [pi_ne_zero] <;>ring
  rw [hb] at ht
  norm_num [Finset.sum_range_succ,spin,Nat.choose_succ_succ,v1_0,v1_1] at ht
  linear_combination ht
lemma v1_3:lead a₁ 3=((33:ℝ)*π^2+(-72:ℝ)*π+(-96:ℝ))/64:=by
  have ht:=rec₁ 3
  have hb:π^2*quad 3 a₁/π^(3+1)=0:=by norm_num [quad,rhs,a₁] <;>field_simp [pi_ne_zero] <;>ring
  rw [hb] at ht
  norm_num [Finset.sum_range_succ,spin,Nat.choose_succ_succ,v1_0,v1_1,v1_2] at ht
  linear_combination ht
lemma v1_4:lead a₁ 4=((171:ℝ)*π^2+(-352:ℝ)*π+(-576:ℝ))/128:=by
  have ht:=rec₁ 4
  have hb:π^2*quad 4 a₁/π^(4+1)=0:=by norm_num [quad,rhs,a₁] <;>field_simp [pi_ne_zero] <;>ring
  rw [hb] at ht
  norm_num [Finset.sum_range_succ,spin,Nat.choose_succ_succ,v1_0,v1_1,v1_2,v1_3] at ht
  linear_combination ht
lemma v1_5:lead a₁ 5=((1083:ℝ)*π^2+(-2280:ℝ)*π+(-3520:ℝ))/256:=by
  have ht:=rec₁ 5
  have hb:π^2*quad 5 a₁/π^(5+1)=0:=by norm_num [quad,rhs,a₁] <;>field_simp [pi_ne_zero] <;>ring
  rw [hb] at ht
  norm_num [Finset.sum_range_succ,spin,Nat.choose_succ_succ,v1_0,v1_1,v1_2,v1_3,v1_4] at ht
  linear_combination ht
lemma v1_6:lead a₁ 6=((8289:ℝ)*π^2+(-17328:ℝ)*π+(-27360:ℝ))/512:=by
  have ht:=rec₁ 6
  have hb:π^2*quad 6 a₁/π^(6+1)=0:=by norm_num [quad,rhs,a₁] <;>field_simp [pi_ne_zero] <;>ring
  rw [hb] at ht
  norm_num [Finset.sum_range_succ,spin,Nat.choose_succ_succ,v1_0,v1_1,v1_2,v1_3,v1_4,v1_5] at ht
  linear_combination ht
lemma v3_0:lead a₃ 0=((-5:ℝ)*π^2+(0:ℝ)*π+(0:ℝ))/8:=by
  have ht:=rec₃ 0
  have hb:π^2*quad 0 a₃/π^(0+1)=π^2*(-5:ℝ)/8:=by norm_num [quad,rhs,a₃] <;>field_simp [pi_ne_zero] <;>ring
  rw [hb] at ht
  norm_num [Finset.sum_range_succ,spin,Nat.choose_succ_succ] at ht
  linear_combination ht
lemma v3_1:lead a₃ 1=((5:ℝ)*π^2+(-24:ℝ)*π+(0:ℝ))/16:=by
  have ht:=rec₃ 1
  have hb:π^2*quad 1 a₃/π^(1+1)=-π*3/2:=by norm_num [quad,rhs,a₃] <;>field_simp [pi_ne_zero] <;>ring
  rw [hb] at ht
  norm_num [Finset.sum_range_succ,spin,Nat.choose_succ_succ,v3_0] at ht
  linear_combination ht
lemma v3_2:lead a₃ 2=((-15:ℝ)*π^2+(48:ℝ)*π+(-32:ℝ))/32:=by
  have ht:=rec₃ 2
  have hb:π^2*quad 2 a₃/π^(2+1)=(-1:ℝ):=by norm_num [quad,rhs,a₃] <;>field_simp [pi_ne_zero] <;>ring
  rw [hb] at ht
  norm_num [Finset.sum_range_succ,spin,Nat.choose_succ_succ,v3_0,v3_1] at ht
  linear_combination ht
lemma v3_3:lead a₃ 3=((55:ℝ)*π^2+(-216:ℝ)*π+(96:ℝ))/64:=by
  have ht:=rec₃ 3
  have hb:π^2*quad 3 a₃/π^(3+1)=0:=by norm_num [quad,rhs,a₃] <;>field_simp [pi_ne_zero] <;>ring
  rw [hb] at ht
  norm_num [Finset.sum_range_succ,spin,Nat.choose_succ_succ,v3_0,v3_1,v3_2] at ht
  linear_combination ht
lemma v3_4:lead a₃ 4=((-285:ℝ)*π^2+(1056:ℝ)*π+(-576:ℝ))/128:=by
  have ht:=rec₃ 4
  have hb:π^2*quad 4 a₃/π^(4+1)=0:=by norm_num [quad,rhs,a₃] <;>field_simp [pi_ne_zero] <;>ring
  rw [hb] at ht
  norm_num [Finset.sum_range_succ,spin,Nat.choose_succ_succ,v3_0,v3_1,v3_2,v3_3] at ht
  linear_combination ht
lemma v3_5:lead a₃ 5=((1805:ℝ)*π^2+(-6840:ℝ)*π+(3520:ℝ))/256:=by
  have ht:=rec₃ 5
  have hb:π^2*quad 5 a₃/π^(5+1)=0:=by norm_num [quad,rhs,a₃] <;>field_simp [pi_ne_zero] <;>ring
  rw [hb] at ht
  norm_num [Finset.sum_range_succ,spin,Nat.choose_succ_succ,v3_0,v3_1,v3_2,v3_3,v3_4] at ht
  linear_combination ht
lemma v3_6:lead a₃ 6=((-13815:ℝ)*π^2+(51984:ℝ)*π+(-27360:ℝ))/512:=by
  have ht:=rec₃ 6
  have hb:π^2*quad 6 a₃/π^(6+1)=0:=by norm_num [quad,rhs,a₃] <;>field_simp [pi_ne_zero] <;>ring
  rw [hb] at ht
  norm_num [Finset.sum_range_succ,spin,Nat.choose_succ_succ,v3_0,v3_1,v3_2,v3_3,v3_4,v3_5] at ht
  linear_combination ht
def tab₁ : ℕ→ℝ
|0=>((3:ℝ)*π^2+(0:ℝ)*π+(0:ℝ))/8
|1=>((3:ℝ)*π^2+(-8:ℝ)*π+(0:ℝ))/16
|2=>((9:ℝ)*π^2+(-16:ℝ)*π+(-32:ℝ))/32
|3=>((33:ℝ)*π^2+(-72:ℝ)*π+(-96:ℝ))/64
|4=>((171:ℝ)*π^2+(-352:ℝ)*π+(-576:ℝ))/128
|5=>((1083:ℝ)*π^2+(-2280:ℝ)*π+(-3520:ℝ))/256
|6=>((8289:ℝ)*π^2+(-17328:ℝ)*π+(-27360:ℝ))/512
|_+7=>0
lemma table₁ {n:ℕ} (hn:n≤6):lead a₁ n=tab₁ n:=by
  interval_cases n <;>first | exact v1_0 | exact v1_1 | exact v1_2 | exact v1_3 | exact v1_4 | exact v1_5 | exact v1_6
lemma moment₁ {n:ℕ} (hn:n≤6):(∫q:ℝ,mon 3 n a₁ q)=sqrt 2/π^2*tab₁ n:=by
  have h:co a₁ ≠0:=by rw [faces1.1];positivity
  calc _=lead a₁ n/(π^2*co a₁):=by rw [mon_val,lead];field_simp [pi_ne_zero,h]
       _=_:=by rw [table₁ hn,faces1.1];field_simp [pi_ne_zero,(sqrt_pos.2 (by norm_num:0<(2:ℝ))).ne'];linear_combination -(tab₁ n)*sq_sqrt (by norm_num:0≤(2:ℝ))
def tab₃ : ℕ→ℝ
|0=>((-5:ℝ)*π^2+(0:ℝ)*π+(0:ℝ))/8
|1=>((5:ℝ)*π^2+(-24:ℝ)*π+(0:ℝ))/16
|2=>((-15:ℝ)*π^2+(48:ℝ)*π+(-32:ℝ))/32
|3=>((55:ℝ)*π^2+(-216:ℝ)*π+(96:ℝ))/64
|4=>((-285:ℝ)*π^2+(1056:ℝ)*π+(-576:ℝ))/128
|5=>((1805:ℝ)*π^2+(-6840:ℝ)*π+(3520:ℝ))/256
|6=>((-13815:ℝ)*π^2+(51984:ℝ)*π+(-27360:ℝ))/512
|_+7=>0
lemma table₃ {n:ℕ} (hn:n≤6):lead a₃ n=tab₃ n:=by
  interval_cases n <;>first | exact v3_0 | exact v3_1 | exact v3_2 | exact v3_3 | exact v3_4 | exact v3_5 | exact v3_6
lemma moment₃ {n:ℕ} (hn:n≤6):(∫q:ℝ,mon 3 n a₃ q)=-sqrt 2/π^2*tab₃ n:=by
  have h:co a₃ ≠0:=by rw [faces3.1];exact div_ne_zero (neg_ne_zero.mpr (sqrt_pos.2 (by norm_num:0<(2:ℝ))).ne') (by norm_num)
  calc _=lead a₃ n/(π^2*co a₃):=by rw [mon_val,lead];field_simp [pi_ne_zero,h]
       _=_:=by rw [table₃ hn,faces3.1];field_simp [pi_ne_zero,(sqrt_pos.2 (by norm_num:0<(2:ℝ))).ne'];linear_combination (tab₃ n)*sq_sqrt (by norm_num:0≤(2:ℝ))
lemma reflected (m n:ℕ) (a:ℝ):(∫q:ℝ,mon m n (-a) q)=(-1:ℝ)^n*∫q:ℝ,mon m n a q:=by
  have hh(q:ℝ):mon m n (-a) (-q)=(-1:ℝ)^n*mon m n a q:=by
    simp only [mon,Dd,mul_neg,Real.cosh_neg,neg_mul_neg,show -q=(-1:ℝ)*q by ring,mul_pow];ring_nf;simp <;>ring
  calc _=(∫q:ℝ,mon m n (-a) (-q)):=(integral_neg_eq_self (mon m n (-a)) volume).symm
       _=_:=by simp_rw [hh];rw [integral_const_mul]
#print axioms leibniz
#print axioms moment₁
#print axioms moment₃
#print axioms reflected
end
end AdS4CFT3.M2RankThreeMoments

