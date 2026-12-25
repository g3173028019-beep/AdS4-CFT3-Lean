import AdS4CFT3.RealMassCondensate
/-! # Smooth physical real-mass slice of the Euclidean STU BPS ball
Freedman–Pufu, arXiv:1302.7310v2, §§5–6 (upper branch). Independent Euclidean
z and z-tilde are not constrained to be complex conjugates. In the physical
one-real-mass direction c₁=c₂=i u, c₃=u², and the metric remains real.
The reduced BPS system is the supergravity interface, not a new axiom. -/
noncomputable section
namespace AdS4CFT3.STU
open Real Filter Set
open scoped Topology

def rapid (m:ℝ) := m/(1+sqrt (1+m^2))
def source (u:ℝ) := 2*u/(1-u^2)
def factor (u:ℝ) := (1+u^2)/(1-u^2)
def parm (u:ℝ) := -(u^4)
def d (p y:ℝ) := 1+p*y
def f (p y:ℝ) := (1-y)/d p y
def sig (p y:ℝ) := 1+p*f p y^2
def warp (p y:ℝ) := 4*(1+p)*(1+p*y^2)/((1-y)^2*d p y^2)
def jcorr (p y:ℝ) := -2*p*y/(d p y*d p (y^2))
def slope (p y:ℝ) := (1+y)/(1-y)+(1-y)*jcorr p y
def fp (p r:ℝ) := -2*r*(1+p)/(d p (r^2))^2
lemma rapid_strict (m:ℝ) : |rapid m|<1 := by
  have hl:|m|<sqrt (1+m^2) := by rw [←sqrt_sq_eq_abs];apply sqrt_lt_sqrt (sq_nonneg _);linarith
  unfold rapid;rw [abs_div,abs_of_pos (show 0<1+sqrt (1+m^2) by positivity)];apply (div_lt_one (by positivity)).mpr;linarith
lemma rapid_inverse (m:ℝ) : source (rapid m)=m ∧ factor (rapid m)=sqrt (1+m^2) := by
  let v:=sqrt (1+m^2)
  have hv:0<v:=sqrt_pos.mpr (by positivity)
  have h2:v^2=1+m^2:=sq_sqrt (by positivity)
  have h1:0<1+v:=by positivity
  have hQ:1-(m/(1+v))^2=2/(1+v) := by field_simp;linear_combination h2
  change 2*(m/(1+v))/(1-(m/(1+v))^2)=m ∧ (1+(m/(1+v))^2)/(1-(m/(1+v))^2)=v
  rw [hQ];constructor
  · field_simp
  · field_simp;linear_combination -h2
lemma p_range {u:ℝ} (hu:|u|<1) : -1<parm u ∧ parm u≤0 := by
  have h':u^2<1 := by rw [←sq_abs];exact pow_lt_one₀ (abs_nonneg _) hu (by decide)
  have h'':(u^2)^2<1:=pow_lt_one₀ (sq_nonneg _) h' (by decide)
  unfold parm;constructor <;> nlinarith only [h'',sq_nonneg (u^2)]
lemma d_pos {p y:ℝ} (hp:-1<p) (hp':p≤0) (hy:y≤1) : 0<d p y := by
  unfold d;nlinarith only [mul_nonneg (neg_nonneg.mpr hp') (sub_nonneg.mpr hy),hp]
lemma f_range {p y:ℝ} (hp:-1<p) (hp':p≤0) (hy:0≤y) (hy':y≤1) : 0≤f p y ∧ f p y≤1 := by
  have hd:=d_pos hp hp' hy';unfold f;refine ⟨div_nonneg (sub_nonneg.mpr hy') hd.le,(div_le_one hd).mpr ?_⟩
  unfold d;nlinarith only [mul_nonneg (show 0≤1+p by linarith) hy]
lemma sig_pos {p y:ℝ} (hp:-1<p) (hp':p≤0) (hy:0≤y) (hy':y≤1) : 0<sig p y := by
  have h:=f_range hp hp' hy hy';have hf2:f p y^2≤1:=pow_le_one₀ h.1 h.2
  exact d_pos hp hp' hf2
lemma warp_factor {p y:ℝ} (hd:d p y≠0) : warp p y=4*sig p y/(1-y)^2 := by
  unfold warp sig f d at *;by_cases h:y=1
  · simp [h]
  · field_simp;ring
lemma profile_has {p r:ℝ} (hd:d p (r^2)≠0) : HasDerivAt (fun t:ℝ=>f p (t^2)) (fp p r) r := by
  have hy:=(hasDerivAt_id' r).fun_pow 2
  have H:=(hy.const_sub 1).div ((hy.const_mul p).const_add 1) hd
  apply H.congr_deriv;unfold fp d;dsimp;ring
lemma radius_log_has {p r:ℝ} (hr:0<r) (hy:r^2<1) (hp:-1<p) (hp':p≤0) :
    HasDerivAt (fun t:ℝ=>log (t^2*warp p (t^2))/2) (slope p (r^2)/r) r := by
  let y:=r^2
  have ha:d p y≠0:=(d_pos hp hp' hy.le).ne'
  have hb:d p (y^2)≠0:=(d_pos hp hp' (pow_le_one₀ (sq_nonneg r) hy.le)).ne'
  have ht:1-y≠0:=sub_ne_zero.mpr hy.ne.symm
  have h1:0<1+p:=by linarith
  have hW:0<warp p y:=by rw [warp_factor ha];exact div_pos (mul_pos (by norm_num) (sig_pos hp hp' (sq_nonneg _) hy.le)) (sq_pos_of_ne_zero ht)
  let Y:=fun t:ℝ=>t^2
  have hyD:= (hasDerivAt_id' r).fun_pow 2
  have hnum:=(hyD.fun_pow 2).const_mul p
  have hden:=(hyD.const_sub 1).fun_pow 2
  have hne:(1-r^2)^2*(1+p*r^2)^2≠0:=mul_ne_zero (pow_ne_zero 2 ht) (pow_ne_zero 2 ha)
  have H:=hyD.mul (((hnum.const_add 1).const_mul (4*(1+p))).div (hden.mul (((hyD.const_mul p).const_add 1).fun_pow 2)) hne)
  have J:=(H.log (mul_pos (sq_pos_of_pos hr) hW).ne').div_const 2
  apply J.congr_deriv
  unfold slope jcorr d;dsimp [y] at *;unfold d at ha hb
  have hden2:1+r^2*p+r^4*p+r^6*p^2≠0:=by
    convert mul_ne_zero ha hb using 1 <;> ring
  field_simp [ha,hb,ht,hr.ne',h1.ne'];ring_nf <;> field_simp [hden2] <;> ring
end AdS4CFT3.STU
