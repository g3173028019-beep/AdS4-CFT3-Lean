import AdS4CFT3.RenyiMatrixSaddle
/-! # ABJM with four unequal trial charges: piecewise min–max certificate
In dimensionless variables the two-density functional after summing the
four chiral polynomials is 2xyv + y²D(v), with y≥0 and −b≤v≤d.
The principal branch saddle changes character at four distinct endpoints.
The finite-dimensional microscopic → continuum step is not assumed proved. -/
noncomputable section
namespace AdS4CFT3.Renyi.FlavorMatrix
open Real Set MeasureTheory
structure Trial where
  a:ℝ
  b:ℝ
  c:ℝ
  d:ℝ
  pb:0<b
  pd:0<d
  ab:b<a
  cd:d<c
  sum:a+b+c+d=2
variable (p:Trial)
def w:=p.a*p.b-p.c*p.d
def e:=p.a*p.b*p.c+p.a*p.b*p.d+p.a*p.c*p.d+p.b*p.c*p.d
def K:=(p.a+p.c)*(p.a+p.d)*(p.b+p.c)*(p.b+p.d)
def D(v:ℝ):=e p-2*w p*v-2*v^2
def poly(A B v:ℝ):=(2-A)*(A*(4-A)/3-(2*v+B)^2)
lemma chirals(v:ℝ):poly (p.a+p.d) (p.a-p.d) v+poly (p.b+p.c) (p.b-p.c) v=4*D p v:=by
  have h:p.d=2-p.a-p.b-p.c:=by linarith [p.sum]
  unfold poly D w e;rw [h];ring
lemma discriminant:K p=2*e p+(w p)^2:=by
  have h:p.d=2-p.a-p.b-p.c:=by linarith [p.sum]
  unfold K e w;rw [h];ring
lemma ends:D p (-p.b)=(p.a-p.b)*(p.b+p.c)*(p.b+p.d) ∧ D p p.d=(p.c-p.d)*(p.a+p.d)*(p.b+p.d) ∧
    2*p.b-w p=(p.b+p.c)*(p.b+p.d) ∧ 2*p.d+w p=(p.a+p.d)*(p.b+p.d) ∧
    e p+p.b*w p=p.a*(2*p.b-w p) ∧ e p-p.d*w p=p.c*(2*p.d+w p):=by
  have h:p.d=2-p.a-p.b-p.c:=by linarith [p.sum]
  unfold D e w;rw [h];constructor <;> repeat' first | constructor | ring
lemma kpos:0<K p:=by have a:=p.pb.trans p.ab;have b:=p.pb;have c:=p.pd.trans p.cd;have d:=p.pd;unfold K;positivity
lemma dpos {v:ℝ}(h: -p.b≤v)(h':v≤p.d):0<D p v:=by
  have a:=p.pb.trans p.ab;have b:=p.pb;have c:=p.pd.trans p.cd;have d:=p.pd
  have hl:0<D p (-p.b):=by rw [(ends p).1];exact mul_pos (mul_pos (sub_pos.mpr p.ab) (by positivity)) (by positivity)
  have hr:0<D p p.d:=by rw [(ends p).2.1];exact mul_pos (mul_pos (sub_pos.mpr p.cd) (by positivity)) (by positivity)
  have le:0≤v+p.b:=by linarith
  have ep:(p.b+p.d)*D p v=(p.d-v)*D p (-p.b)+(v+p.b)*D p p.d+2*(p.b+p.d)*(v+p.b)*(p.d-v):=by unfold D;ring
  have pos':0<(p.d-v)*D p (-p.b)+(v+p.b)*D p p.d:=by
    rcases eq_or_lt_of_le h' with rfl|hh
    · simpa using mul_pos (show 0<p.d+p.b by linarith) hr
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hh) hl) (mul_nonneg le hr.le)
  exact pos_of_mul_pos_right (by rw [ep];exact add_pos_of_pos_of_nonneg pos' (by positivity)) (by positivity)
def obj(x y v:ℝ):=2*x*y*v+y^2*D p v-2*y
structure Cert (x y v:ℝ):Prop where
  density:0≤y
  low:-p.b≤v
  high:v≤p.d
  radial:0≤x*v+y*D p v-1
  complementary:y*(x*v+y*D p v-1)=0
  phase:∀u∈Icc (-p.b) p.d,(x-y*(w p+2*v))*(u-v)≤0
theorem saddle_of {x y v:ℝ}(h:Cert p x y v){u t:ℝ}(hu:u∈Icc (-p.b) p.d)(ht:0≤t):
    obj p x y u≤obj p x y v ∧ obj p x y v≤obj p x t v:=by
  have dec:=mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num:0≤(2:ℝ)) h.density) (h.phase u hu)
  have sq:=sq_nonneg (y*(u-v))
  constructor
  · unfold obj D at *;nlinarith only [dec,sq]
  · have hq:=mul_nonneg (dpos p h.low h.high).le (sq_nonneg (t-y))
    have hg:=mul_nonneg ht h.radial
    unfold obj;nlinarith only [hq,hg,h.complementary]
def leftY(x:ℝ):=(1+p.b*x)/D p (-p.b)
def rightY(x:ℝ):=(1-p.d*x)/D p p.d
def midY(x:ℝ):=(2+w p*x)/K p
def midZ(x:ℝ):=(e p*x-w p)/K p
def midV(x:ℝ):=midZ p x/midY p x
lemma mid_factors(x:ℝ):midZ p x+p.b*midY p x=(p.b+p.c)*(p.b+p.d)*(1+p.a*x)/K p ∧
    p.d*midY p x-midZ p x=(p.a+p.d)*(p.b+p.d)*(1-p.c*x)/K p:=by
  have h:=ends p
  constructor
  · unfold midZ midY;field_simp [(kpos p).ne'];linear_combination x*h.2.2.2.2.1+(1+p.a*x)*h.2.2.1
  · unfold midZ midY;field_simp [(kpos p).ne'];linear_combination -x*h.2.2.2.2.2+(1-p.c*x)*h.2.2.2.1
lemma central_density {x:ℝ}(hl: -1/p.a≤x)(hr:x≤1/p.c):
    0<midY p x ∧ -p.b≤midV p x ∧ midV p x≤p.d:=by
  have a:=p.pb.trans p.ab;have b:=p.pb;have c:=p.pd.trans p.cd;have d:=p.pd
  have l:0≤1+p.a*x:=by have h:=(div_le_iff₀ a).mp hl;linarith
  have r:0≤1-p.c*x:=by have h:=(le_div_iff₀ c).mp hr;linarith
  have L:0≤midZ p x+p.b*midY p x:=by rw [(mid_factors p x).1];exact div_nonneg (by positivity) (kpos p).le
  have R:0≤p.d*midY p x-midZ p x:=by rw [(mid_factors p x).2];exact div_nonneg (by positivity) (kpos p).le
  have pos:0<midY p x:=by
    apply pos_of_mul_pos_right (a:=p.b+p.d) _ (by positivity)
    rcases le_or_gt x 0 with hx|hx
    · have h:0<p.d*midY p x-midZ p x:=by rw [(mid_factors p x).2];exact div_pos (by nlinarith [mul_nonpos_of_nonneg_of_nonpos c.le hx, mul_pos (add_pos a d) (add_pos b d), mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg (add_pos a d).le (add_pos b d).le) c.le) hx]) (kpos p)
      linarith
    · have h:0<midZ p x+p.b*midY p x:=by rw [(mid_factors p x).1];exact div_pos (by positivity) (kpos p)
      linarith
  exact ⟨pos,(le_div_iff₀ pos).2 (by linarith),(div_le_iff₀ pos).2 (by linarith)⟩
theorem central {x:ℝ}(hl: -1/p.a≤x)(hr:x≤1/p.c):Cert p x (midY p x) (midV p x):=by
  obtain ⟨hp,hL,hR⟩:=central_density p hl hr
  have k:=(kpos p).ne'
  have hv:midY p x*midV p x=midZ p x:=by unfold midV;field_simp [hp.ne']
  have h1:x=midY p x*(w p+2*midV p x):=by
    calc x=w p*midY p x+2*midZ p x:=by unfold midY midZ;field_simp [k];linear_combination x*discriminant p
         _=_:=by rw [←hv];ring
  have h2:x*midV p x+midY p x*D p (midV p x)=1:=by
    calc _=e p*midY p x-w p*midZ p x:=by unfold D;linear_combination (midV p x)*h1-(w p)*hv
         _=1:=by unfold midY midZ;field_simp [k];linear_combination -discriminant p
  refine ⟨hp.le,hL,hR,by rw [h2];linarith,by rw [h2];ring,?_⟩
  intro u hu;rw [←h1];simp
end AdS4CFT3.Renyi.FlavorMatrix
