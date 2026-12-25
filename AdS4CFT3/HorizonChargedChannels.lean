import AdS4CFT3.HorizonComplexMaster
/-! # Exact charged mixed gravitational–electric Darboux sectors
Unit RN horizon: α=Q_e²=μ²/4, f=1−(1+α)u³+αu⁴. In each sector the
odd potential is f(K−cu+4αu²), with c²−3(1+α)c−4αK=0.
This is the Einstein–Maxwell KI master interface, not a claim that a
single mixed channel is the physical energy correlator. -/
noncomputable section
open Real Complex Set Filter
namespace AdS4CFT3.Planar.Hor.RN
def f(α u:ℂ):=1-(1+α)*u^3+α*u^4
def fp(α u:ℂ):= -3*(1+α)*u^2+4*α*u^3
def d(K c u:ℂ):=K+c*u
def v(α K c u:ℂ):=K-c*u+4*α*u^2
def Sector(α K c b:ℂ):Prop:=c^2=3*(1+α)*c+4*α*K ∧ 2*c*b=K^2
def odd(α K c s u Y P Z:ℂ):=f α u*Z+(fp α u-2*s)*P-v α K c u*Y
def even(α K c b s u Y P:ℂ):=d K c u*f α u*P-((s+b)*d K c u+c*f α u)*Y
def one(K c b s u Y P:ℂ):=(s-b)*(d K c u*P-c*Y)
def two(K c b s u Z:ℂ):=(s-b)*d K c u*Z
def equation(α K c b s u Y P Z:ℂ):=f α u*d K c u*Z+((fp α u-2*s)*d K c u-2*c*f α u)*P+2*c*(s-b)*Y
lemma fd(α u:ℂ):HasDerivAt (f α) (fp α u) u:=by
  unfold f fp
  apply (((hasDerivAt_const u (1:ℂ)).fun_sub ((hasDerivAt_pow 3 u).const_mul (1+α))).fun_add ((hasDerivAt_pow 4 u).const_mul α)).congr_deriv;norm_num <;> ring
lemma dd(K c u:ℂ):HasDerivAt (d K c) c u:=by unfold d;apply ((hasDerivAt_const u K).fun_add ((hasDerivAt_id' u).const_mul c)).congr_deriv;ring
theorem intertwiner{α K c b s u:ℂ}{Y P:ℂ→ℂ}{Z:ℂ}(sc:Sector α K c b)
 (dy:HasDerivAt Y (P u) u)(dp:HasDerivAt P Z u)(eq:odd α K c s u (Y u) (P u) Z=0):
 HasDerivAt (fun x=>even α K c b s x (Y x) (P x)) (one K c b s u (Y u) (P u)) u ∧
 HasDerivAt (fun x=>one K c b s x (Y x) (P x)) (two K c b s u Z) u ∧
 equation α K c b s u (even α K c b s u (Y u) (P u)) (one K c b s u (Y u) (P u)) (two K c b s u Z)=0:=by
  obtain ⟨root,sp⟩:=sc;refine ⟨?_,?_,?_⟩
  · apply ((((dd K c u).fun_mul (fd α u)).fun_mul dp).fun_sub
      ((((dd K c u).const_mul (s+b)).fun_add ((fd α u).const_mul c)).fun_mul dy)).congr_deriv
    unfold one odd d f fp v at *;linear_combination (norm:=ring) (K+c*u)*eq-Y u*sp-u^2*Y u*root
  · apply ((((dd K c u).fun_mul dp).fun_sub (dy.const_mul c)).const_mul (s-b)).congr_deriv;unfold two;ring
  · unfold equation even one two odd d f fp v at *
    linear_combination (norm:=ring) (s-b)*(K+c*u)^2*eq-(s-b)*(K+c*u)*Y u*sp-(s-b)*(K+c*u)*u^2*Y u*root
lemma horizon(α K c b s Y P:ℂ):even α K c b s 1 Y P= -(s+b)*(K+c)*Y:=by unfold even d f;ring
def chi(a:ℝ):=3-a
def disc(a k:ℝ):=9*(1+a)^2+16*a*k
def large(a k:ℝ):=(3*(1+a)+Real.sqrt (disc a k))/2
def smallR(a k:ℝ):=(3*(1+a)-Real.sqrt (disc a k))/2
lemma disc_chaos(a:ℝ):disc a (-(chi a))=(3-5*a)^2:=by unfold disc chi;ring
theorem root_exchange(a:ℝ):large a (-(chi a))=max (chi a) (4*a) ∧ smallR a (-(chi a))=min (chi a) (4*a):=by
  unfold large smallR;rw[disc_chaos,Real.sqrt_sq_eq_abs];unfold chi
  by_cases h:3-5*a≥0
  · rw[abs_of_nonneg h,max_eq_left (by linarith),min_eq_right (by linarith)];constructor <;> ring
  · rw[abs_of_nonpos (by linarith),max_eq_right (by linarith),min_eq_left (by linarith)];constructor <;> ring
lemma chaos_sector(a:ℝ):Sector (a:ℂ) (-(chi a):ℂ) (chi a:ℂ) ((chi a:ℂ)/2):=by
  unfold Sector chi;push_cast;constructor <;> ring
lemma companion_sector {a:ℝ}(ap:0<a):Sector (a:ℂ) (-(chi a):ℂ) (4*(a:ℂ)) ((chi a:ℂ)^2/(8*(a:ℂ))):=by
  unfold Sector chi;push_cast;constructor
  · ring
  · field_simp [Complex.ofReal_ne_zero.mpr ap.ne'] <;> ring
theorem collision {a:ℝ}(ap:0<a)(ne:a<3):
 (chi a=4*a ↔ a=3/5) ∧ ((chi a)^2/(8*a)=chi a/2 ↔ a=3/5):=by
  have c:0<chi a:=by unfold chi;linarith
  constructor
  · unfold chi;constructor <;> intro h <;> linarith
  · rw[div_eq_iff (by positivity : 8*a≠0)]
    have e:(chi a)^2-chi a/2*(8*a)=(chi a)*(3-5*a):=by unfold chi;ring
    constructor
    · intro h;have z:chi a*(3-5*a)=0:=by rw[←e,h,sub_self]
      linarith [(mul_eq_zero.mp z).resolve_left c.ne']
    · rintro rfl;norm_num [chi]
end AdS4CFT3.Planar.Hor.RN
