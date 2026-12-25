import AdS4CFT3.RenyiDiskDictionary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
/-! # A once-cusped, nearly circular disk with exactly normalized turning angle
g(φ)=|sin(φ/2)| is periodic and smooth except for the seam. Its actual cosine
Fourier coefficients, not their asymptotic ansatz, are evaluated by integration.
The two tangent slopes are ±ε/2, so ε agrees at first order with the turn. -/
noncomputable section
namespace AdS4CFT3.Renyi.Corner
open Real Set Filter MeasureTheory
open scoped Topology
def cusp(φ:ℝ):=|sin (φ/2)|
def amp(n:ℕ):= -4/(π*(4*(n:ℝ)^2-1))
def prim(n:ℕ)(x:ℝ):= -cos (((n:ℝ)+1/2)*x)/(2*((n:ℝ)+1/2))-cos ((1/2-(n:ℝ))*x)/(2*(1/2-(n:ℝ)))
lemma denominators(n:ℕ):(n:ℝ)+1/2≠0 ∧ 1/2-(n:ℝ)≠0 ∧ 4*(n:ℝ)^2-1≠0:=by
  cases n with
  | zero=>norm_num
  | succ n=>push_cast;have p:0≤(n:ℝ):=Nat.cast_nonneg _;constructor
            · linarith
            · constructor <;> intro h <;> nlinarith [sq_nonneg (n:ℝ)]
lemma primitiveD(n:ℕ)(x:ℝ):HasDerivAt (prim n) (sin (x/2)*cos ((n:ℝ)*x)) x:=by
  let a:ℝ:=(n:ℝ)+1/2;let b:ℝ:=1/2-(n:ℝ)
  have d(c:ℝ):HasDerivAt (fun t:ℝ=>cos (c*t)) (-(sin (c*x))*(c*1)) x:=((hasDerivAt_id' x).const_mul c).cos
  apply (((d a).neg.div_const (2*a)).fun_sub ((d b).div_const (2*b))).congr_deriv
  rw [show a*x=x/2+(n:ℝ)*x by dsimp [a];ring,show b*x=x/2-(n:ℝ)*x by dsimp [b];ring,sin_add,sin_sub]
  have z: a≠0:=(denominators n).1;have z':b≠0:=(denominators n).2.1
  field_simp [z,z'] <;> ring
lemma harmonic_integral(n:ℕ):(∫x in 0..2*π,cusp x*cos ((n:ℝ)*x))= -4/(4*(n:ℝ)^2-1):=by
  have c:Continuous (fun x:ℝ=>sin (x/2)*cos ((n:ℝ)*x)):=by fun_prop
  have e:(∫x in 0..2*π,cusp x*cos ((n:ℝ)*x))=∫x in 0..2*π,sin (x/2)*cos ((n:ℝ)*x):=by
    apply intervalIntegral.integral_congr;intro x hx;rw [uIcc_of_le (by positivity)] at hx
    dsimp only [cusp];rw [abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1]) (by linarith [hx.2]))]
  rw [e,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>primitiveD n x) (c.intervalIntegrable _ _)]
  unfold prim
  rw [show ((n:ℝ)+1/2)*(2*π)=π+(n:ℝ)*(2*π) by ring,show (1/2-(n:ℝ))*(2*π)=π-(n:ℝ)*(2*π) by ring,
      cos_add_nat_mul_two_pi,cos_sub_nat_mul_two_pi,cos_pi]
  simp only [mul_zero,cos_zero];set a:ℝ:=(n:ℝ)+1/2 with ea;set b:ℝ:=1/2-(n:ℝ) with eb
  have h:4*(n:ℝ)^2-1= -4*a*b:=by rw [ea,eb];ring
  rw [h];have az:a≠0:=(denominators n).1;have bz:b≠0:=(denominators n).2.1
  have eq:a+b=1:=by rw [ea,eb];ring
  field_simp [az,bz] <;> linarith
theorem cosine_coefficient(n:ℕ):(1/π)*(∫x in 0..2*π,cusp x*cos ((n:ℝ)*x))=amp n:=by
  rw [harmonic_integral];unfold amp;set d:=4*(n:ℝ)^2-1;have nz:d≠0:=(denominators n).2.2
  field_simp [pi_ne_zero,nz] <;> ring
lemma even(φ:ℝ):cusp (-φ)=cusp φ:=by simp [cusp,neg_div]
lemma period:Function.Periodic cusp (2*π):=by
  intro t;unfold cusp;rw [show (t+2*π)/2=t/2+π by ring,sin_add_pi,abs_neg]
def X(ε φ:ℝ):=exp (ε*cusp φ)*cos φ
def Y(ε φ:ℝ):=exp (ε*cusp φ)*sin φ
def turn(ε:ℝ):=2*arctan (ε/2)
lemma rightD:HasDerivWithinAt cusp (1/2) (Ici 0) 0:=by
  have d:HasDerivAt (fun t:ℝ=>sin (t/2)) (1/2) 0:=by simpa using ((hasDerivAt_id' (0:ℝ)).div_const 2).sin
  apply d.hasDerivWithinAt.congr_of_eventuallyEq _ (by simp [cusp])
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0<2*π by positivity))] with t ht hb
  exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi (by linarith [show 0≤t from ht]) (by linarith [show t<2*π from hb]))
lemma leftD:HasDerivWithinAt cusp (-(1/2)) (Iic 0) 0:=by
  have d:HasDerivAt (fun t:ℝ=> -sin (t/2)) (-(1/2)) 0:=by
    have h:HasDerivAt (fun t:ℝ=>sin (t/2)) (1/2) 0:=by simpa using ((hasDerivAt_id' (0:ℝ)).div_const 2).sin
    simpa only [Pi.neg_def] using h.neg
  apply d.hasDerivWithinAt.congr_of_eventuallyEq _ (by simp [cusp])
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show -(2*π)<0 by linarith [pi_pos]))] with t ht hb
  exact abs_of_nonpos (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [show t≤0 from ht]) (by linarith [show -(2*π)<t from hb]))
theorem tangents(ε:ℝ):HasDerivWithinAt (X ε) (ε/2) (Ici 0) 0 ∧ HasDerivWithinAt (Y ε) 1 (Ici 0) 0 ∧
    HasDerivWithinAt (X ε) (-ε/2) (Iic 0) 0 ∧ HasDerivWithinAt (Y ε) 1 (Iic 0) 0:=by
  have d:=Real.hasDerivAt_cos (0:ℝ);have d':=Real.hasDerivAt_sin (0:ℝ)
  refine ⟨?_,?_,?_,?_⟩
  · apply (((rightD.const_mul ε).exp).fun_mul d.hasDerivWithinAt).congr_deriv;simp [cusp];ring
  · apply (((rightD.const_mul ε).exp).fun_mul d'.hasDerivWithinAt).congr_deriv;simp [cusp]
  · apply (((leftD.const_mul ε).exp).fun_mul d.hasDerivWithinAt).congr_deriv;simp [cusp];ring
  · apply (((leftD.const_mul ε).exp).fun_mul d'.hasDerivWithinAt).congr_deriv;simp [cusp]
theorem turn_normalization:HasDerivAt turn 1 0:=by
  apply ((((hasDerivAt_id' (0:ℝ)).div_const 2).arctan).const_mul 2).congr_deriv;norm_num
end AdS4CFT3.Renyi.Corner
