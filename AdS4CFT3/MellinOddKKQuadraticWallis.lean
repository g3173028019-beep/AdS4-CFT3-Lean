import AdS4CFT3.MellinOddKKSubleadingProfile
/-!
# Rational Wallis envelope through the second relative order

For f_a(x)=x+1/4+1/[32(x+a)], the exact signed one-step residual
f_a(x)−[(x+1/2)/(x+1)]²f_a(x+1) changes its sign between a=1/4
and a=1/2. Consequently ratios of these two elementary functions bound
the *entire* normalized primary product, uniformly in external charge.
The matching 1/(32x) term in both envelopes makes the next correction
identifiable without a Stirling expansion or an infinite-product exchange.
-/
namespace AdS4CFT3.MellinOddKKQuadraticWallis
open Real
open MellinOddKKWallisEnvelope (step amp shape)
noncomputable section

def model (a x:ℝ):ℝ:=x+1/4+1/(32*(x+a))

theorem model_pos {a x:ℝ} (a0:0<a) (x0:0≤x) : 0<model a x:=by unfold model;positivity

theorem residual_step {a x:ℝ} (ap:0<a) (xp:0≤x) :
    model a x-step x^2*model a (x+1)=
      -(8*a^2+12*a*x+5*a-3*x-4)/(128*(a+x)*(x+1)^2*(a+x+1)) := by
  unfold model step
  field_simp (disch:=positivity)
  ring

theorem step_pair {x:ℝ} (xp:0≤x) :
    model (1/2) x/model (1/2) (x+1)≤step x^2 ∧
    step x^2≤model (1/4) x/model (1/4) (x+1) := by
  have lo:=residual_step (a:=1/2) (by norm_num) xp
  have hi:=residual_step (a:=1/4) (by norm_num) xp
  have L: -(8*(1/2:ℝ)^2+12*(1/2)*x+5*(1/2)-3*x-4)≤0:=by linarith
  have U: 0≤ -(8*(1/4:ℝ)^2+12*(1/4)*x+5*(1/4)-3*x-4):=by linarith
  constructor
  · apply (div_le_iff₀ (model_pos (by norm_num) (by positivity))).2
    exact sub_nonpos.mp (lo.trans_le (div_nonpos_of_nonpos_of_nonneg L (by positivity)))
  · apply (le_div_iff₀ (model_pos (by norm_num) (by positivity))).2
    exact sub_nonneg.mp (hi.symm ▸ div_nonneg U (by positivity))

def bound (a:ℝ) (j n:ℕ):ℝ:=model a j/model a ((j:ℝ)+n)

theorem bound_pos {a:ℝ} (ha:0<a) (j n:ℕ):0<bound a j n := by
  unfold bound;exact div_pos (model_pos ha (by positivity)) (model_pos ha (by positivity))

theorem bound_succ {a:ℝ} (ha:0<a) (j n:ℕ) :
    bound a j (n+1) = model a ((j:ℝ)+n)/model a (j+n+1)*bound a j n := by
  unfold bound
  rw [Nat.cast_succ,←add_assoc]
  field_simp [(model_pos ha (by positivity:0≤(j:ℝ)+n)).ne',
    (model_pos ha (by positivity:0≤(j:ℝ)+n+1)).ne']

theorem bound_zero {a:ℝ} (ha:0<a) (j:ℕ):bound a j 0=1 := by
  unfold bound;simp [(model_pos ha (Nat.cast_nonneg j)).ne']

theorem envelope (j n:ℕ) : bound (1/2) j n≤amp j n^2 ∧ amp j n^2≤bound (1/4) j n := by
  induction n with
  | zero => rw [bound_zero (by norm_num:0<(1/2:ℝ)),bound_zero (by norm_num:0<(1/4:ℝ))];norm_num [amp]
  | succ n ih =>
    simp only [amp,mul_pow]
    rw [bound_succ (by norm_num:0<(1/2:ℝ)),bound_succ (by norm_num:0<(1/4:ℝ))]
    obtain ⟨l,u⟩:=step_pair (by positivity:0≤(j:ℝ)+n)
    exact ⟨mul_le_mul l ih.1 (bound_pos (by norm_num) ..).le (sq_nonneg _),
      mul_le_mul u ih.2 (sq_nonneg _) (le_trans (sq_nonneg _) u)⟩

/-- The homogeneous rescaling isolates inverse spin u=1/j and
w=j/(j+n). Its limit w may be zero (unbounded charge-to-spin ratio). -/
def small (a u:ℝ):ℝ:=1+u/4+u^2/(32*(1+a*u))

theorem small_pos {a u:ℝ} (a0:0≤a) (u0:0≤u):0<small a u:=by unfold small;positivity

theorem scaled_model {a x:ℝ} (ha:0<a) (hx:0<x) : model a x=x*small a (1/x) := by
  unfold model small;field_simp (disch:=positivity) <;> ring

theorem scaled_bound {a:ℝ} (ha:0<a) {j:ℕ} (hj:0<j) (n:ℕ) :
    bound a j n/shape j n=small a (1/(j:ℝ))/small a ((1/(j:ℝ))*shape j n) := by
  have jp:(0:ℝ)<j:=by exact_mod_cast hj
  have zp:(0:ℝ)<j+n:=by positivity
  have inv:(1/(j:ℝ))*shape j n=1/((j:ℝ)+n):=by unfold shape;field_simp (disch:=positivity)
  rw [inv]
  unfold bound shape
  rw [scaled_model ha jp,scaled_model ha zp]
  field_simp [jp.ne',zp.ne',(small_pos ha.le (show 0≤1/((j:ℝ)+n) by positivity)).ne']

/-- Relative second divided difference; its denominator is smooth at zero
inverse spin, so both sides of the discrete envelope share the same limit. -/
def second (a u w:ℝ):ℝ:=
  (1/(32*(1+a*u))-w^2/(32*(1+a*u*w))-(1-w)*w/16-
    (1-w)*u*w^2/(128*(1+a*u*w)))/small a (u*w)

theorem scaled_split {a u w:ℝ} (ha:0≤a) (hu:0≤u) (hw:0≤w) :
    small a u/small a (u*w) =
      1+u*(1-w)/4+u^2*second a u w := by
  unfold second small
  have d:0<(1+u*w/4+(u*w)^2/(32*(1+a*(u*w)))):=small_pos ha (mul_nonneg hu hw)
  field_simp (disch:=positivity);ring

theorem second_zero (a w:ℝ):second a 0 w=(1-w)^2/32 := by unfold second small;ring

#print axioms envelope
#print axioms scaled_split
end
end AdS4CFT3.MellinOddKKQuadraticWallis
