import AdS4CFT3.HorizonDarboux
import Mathlib.Analysis.Complex.LocallyUniformLimit
/-! # Global Frobenius expansion of the complex retarded shear mode
For t=1−u, regularity fixes a₀=1 and
(n+1)(3n+3+2s)aₙ₊₁=[3n(n+1)+K−3]aₙ−(n²−4)aₙ₋₁.
These bounds are uniform on a complex neighborhood of the physical point. -/
noncomputable section
open Real Complex Set Filter
namespace AdS4CFT3.Planar.Hor.Frob
def Window(s K:ℂ):Prop:=1≤s.re ∧ ‖s‖≤2 ∧ ‖K‖≤4
def D(s:ℂ)(t:ℝ):ℂ:=(t:ℂ)*(3*(t:ℂ)+2*s)
def ca(s K:ℂ)(t:ℝ):ℂ:=(3*((t:ℂ)-1)*(t:ℂ)+K-3)/D s t
def cb(s:ℂ)(t:ℝ):ℂ:= -(((t:ℂ)-1)^2-4)/D s t
def v(s K:ℂ)(n:ℕ):ℂ × ℂ:=Nat.rec (motive:=fun _=>ℂ × ℂ) (1,0) (fun m (p:ℂ × ℂ)=>(ca s K ((m:ℝ)+1)*p.1+cb s ((m:ℝ)+1)*p.2,p.1)) n
def a(s K:ℂ)(n:ℕ):=(v s K n).1
def prev(s K:ℂ)(n:ℕ):=(v s K n).2
@[simp] lemma a0(s K:ℂ):a s K 0=1:=rfl
@[simp] lemma prev0(s K:ℂ):prev s K 0=0:=rfl
@[simp] lemma prevS(s K:ℂ)(n:ℕ):prev s K (n+1)=a s K n:=rfl
lemma step(s K:ℂ)(n:ℕ):a s K (n+1)=ca s K (n+1)*a s K n+cb s (n+1)*prev s K n:=rfl
lemma Dnorm{s:ℂ}(re:1≤s.re){t:ℝ}(ht:1≤t):3*t^2≤‖D s t‖:=by
  have r:=Complex.re_le_norm (3*(t:ℂ)+2*s)
  norm_num [Complex.mul_re] at r
  rw[D,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left r (show 0≤t by linarith),mul_nonneg (show 0≤t by linarith) (show 0≤s.re by linarith)]
lemma D_ne{s:ℂ}(re:1≤s.re){t:ℝ}(ht:1≤t):D s t≠0:=by
  apply norm_pos_iff.mp;have tp:0<t:=by linarith
  exact lt_of_lt_of_le (by positivity) (Dnorm re ht)
lemma ca_shift{s K:ℂ}(w:Window s K){t:ℝ}(ht:1≤t):
 ca s K t-1=(K-3-(t:ℂ)*(3+2*s))/D s t:=by
  unfold ca;field_simp [D_ne w.1 ht];unfold D;ring
lemma cb_shift{s K:ℂ}(w:Window s K){t:ℝ}(ht:1≤t):
 cb s t+1/3=(2*(t:ℂ)+3+((2/3:ℂ)*(t:ℂ))*s)/D s t:=by
  unfold cb;field_simp [D_ne w.1 ht];unfold D;ring
lemma ca_error{s K:ℂ}(w:Window s K){t:ℝ}(ht:1≤t):‖ca s K t-1‖≤8/t:=by
  have tp:0<t:=by linarith
  have d:=Dnorm w.1 ht;have dp:0<‖D s t‖:=norm_pos_iff.mpr (D_ne w.1 ht)
  have kt:‖K-3‖≤7:=by apply (norm_sub_le ..).trans;norm_num;linarith [w.2.2]
  have sp:‖(3:ℂ)+2*s‖≤7:=by apply (norm_add_le ..).trans;rw[norm_mul];norm_num;linarith [w.2.1]
  have num:‖K-3-(t:ℂ)*(3+2*s)‖≤7+t*7:=by
    apply (norm_sub_le ..).trans;rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg tp.le]
    exact add_le_add kt (mul_le_mul_of_nonneg_left sp tp.le)
  rw[ca_shift w ht,norm_div];apply (div_le_div_iff₀ dp tp).2
  nlinarith [mul_le_mul_of_nonneg_right num tp.le,mul_nonneg tp.le (sub_nonneg.mpr ht)]
lemma cb_error{s K:ℂ}(w:Window s K){t:ℝ}(ht:1≤t):‖cb s t+1/3‖≤4/t:=by
  have tp:0<t:=by linarith
  have d:=Dnorm w.1 ht;have dp:0<‖D s t‖:=norm_pos_iff.mpr (D_ne w.1 ht)
  have l:‖(2:ℂ)*(t:ℂ)+3‖≤2*t+3:=by apply (norm_add_le ..).trans;rw[norm_mul,Complex.norm_real,Real.norm_of_nonneg tp.le];norm_num
  have r:‖((2/3:ℂ)*(t:ℂ))*s‖≤(2/3*t)*2:=by
    rw[norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg tp.le]
    norm_num;exact mul_le_mul_of_nonneg_left w.2.1 (by positivity)
  have num:‖2*(t:ℂ)+3+((2/3:ℂ)*(t:ℂ))*s‖≤2*t+3+(2/3*t)*2:=(norm_add_le ..).trans (add_le_add l r)
  rw[cb_shift w ht,norm_div];apply (div_le_div_iff₀ dp tp).2
  nlinarith [mul_le_mul_of_nonneg_right num tp.le,mul_nonneg tp.le (sub_nonneg.mpr ht)]
lemma recurrence{s K:ℂ}(w:Window s K)(n:ℕ):
 D s ((n:ℝ)+1)*a s K (n+1)=(3*(n:ℂ)*((n:ℂ)+1)+K-3)*a s K n-((n:ℂ)^2-4)*prev s K n:=by
  rw[step];unfold ca cb;field_simp [D_ne w.1 (show 1≤(n:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) n])]
  push_cast;ring
end AdS4CFT3.Planar.Hor.Frob
