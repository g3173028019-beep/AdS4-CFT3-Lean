import AdS4CFT3.HorizonRankLoss
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! # Neutral longitudinal gauge-invariant master and the special-point transfer
Physical interface: standard neutral Einstein sound master and holographic
energy-density dictionary of Blake–Davison–Grozdanov–Liu, arXiv:1809.01169,
(26)–(29), with horizon radius one and scalar/charge background zero.
Here u=1/r, K=k², s=−iω; contact terms are not included.
We check the coordinate reduction, solve the exact exceptional equation across
the entire exterior, and determine its boundary source/response map. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hor.Master
def ff(u:ℝ):=1-u^3
def gg(u:ℝ):=1+u+u^2
def den(K u:ℝ):=K+3*u
def omega(K s:ℝ):=K^2-6*s
def reduced(K s u Y P B:ℝ):=
  ff u*den K u*B+(-3*u^2*den K u-6*ff u-2*s*den K u)*P-omega K s*Y
def response(K s A B:ℝ):=K^2*A/(B-s*A)
/-- d_r of the master flux, plus the remaining two terms of (27).  This
uses the radial field P(u)=∂_uY and its actual derivative at the point. -/
def radial(K s:ℝ)(Y P:ℝ→ℝ)(r:ℝ):=
  deriv (fun x:ℝ=> -(ff (1/x)*P (1/x))/(den K (1/x))^2) r+
    2*s*((-(1/r)^2*P (1/r))/(den K (1/r))^2)-omega K s*Y (1/r)/(r^2*(den K (1/r))^3)
theorem reduction(K s:ℝ)(Y P:ℝ→ℝ){r B:ℝ}(r0:r≠0)(d:den K (1/r)≠0)
    (hp:HasDerivAt P B (1/r)):
    radial K s Y P r=(1/r)^2*reduced K s (1/r) (Y (1/r)) (P (1/r)) B/(den K (1/r))^3:=by
  let u:=1/r
  have u':HasDerivAt (fun z:ℝ=>1/z) (-(1/r)^2) r:=by
    convert (hasDerivAt_const r (1:ℝ)).fun_div (hasDerivAt_id' r) r0 using 1 <;> field_simp <;> ring
  have f':HasDerivAt (fun x:ℝ=>ff (1/x)) ((-3*u^2)*(-(1/r)^2)) r:=by
    convert (hasDerivAt_const r (1:ℝ)).fun_sub (u'.fun_pow 3) using 1 <;> simp [u,ff] <;> ring
  have d':HasDerivAt (fun x:ℝ=>den K (1/x)) (3*(-(1/r)^2)) r:=by
    convert (hasDerivAt_const r K).fun_add (u'.const_mul 3) using 1 <;> simp [den] <;> ring
  have der:=(((f'.fun_mul (hp.comp r u')).neg).fun_div (d'.fun_pow 2) (pow_ne_zero _ d)).deriv
  unfold radial;rw [show deriv (fun x:ℝ=> -(ff (1/x)*P (1/x))/(den K (1/x))^2) r=_ from der]
  unfold reduced omega;dsimp [u];field_simp [r0,d] <;> ring
lemma factor(u:ℝ):ff u=(1-u)*gg u:=by unfold ff gg;ring
lemma gg_pos(u:ℝ):0<gg u:=by unfold gg;nlinarith [sq_nonneg (u+1/2)]
lemma exceptional(u Y P B:ℝ):reduced (-3) (3/2) u Y P B=
  -3*(1-u)^2*(gg u*B-(1-u)*P):=by unfold reduced den ff gg omega;ring
/-- At K=−3 but arbitrary s, extract the compulsory simple horizon zero.
y obeys (fy′)′−2sy′+(1−u)y=0. -/
def shifted(s u y p b:ℝ):=ff u*b+(-3*u^2-2*s)*p+(1-u)*y
lemma along_vertical(s u y p b:ℝ):reduced (-3) s u ((1-u)*y) ((1-u)*p-y) ((1-u)*b-2*p)=
  -3*(1-u)^2*shifted s u y p b:=by simp only [reduced,den,ff,omega,shifted];ring
lemma along_constant(K u:ℝ):reduced K (K^2/6) u 1 0 0=0:=by unfold reduced omega;ring
lemma forced_zero{s Y P B:ℝ}(h:s≠3/2)(e:reduced (-3) s 1 Y P B=0):Y=0:=by
  norm_num [reduced,den,ff,omega] at e;rcases e with e|e
  · exact (h (by linarith)).elim
  · exact e
def bcoef(u:ℝ):=(1-u)/gg u
def accum(u:ℝ):=∫t in (0:ℝ)..u,bcoef t
def weight(u:ℝ):=Real.exp (accum u)
def transfer(u:ℝ):=∫t in (1:ℝ)..u,weight t
def total:ℝ:=∫t in (0:ℝ)..1,weight t
lemma bC:Continuous bcoef:=by unfold bcoef gg;fun_prop (disch:=intro x;exact (gg_pos x).ne')
lemma accumD(u:ℝ):HasDerivAt accum (bcoef u) u:=(bC.integral_hasStrictDerivAt 0 u).hasDerivAt
lemma wtD(u:ℝ):HasDerivAt weight (weight u*bcoef u) u:=(accumD u).exp
lemma wtC:Continuous weight:=continuous_iff_continuousAt.2 (fun u=>(wtD u).continuousAt)
lemma trD(u:ℝ):HasDerivAt transfer (weight u) u:=(wtC.integral_hasStrictDerivAt 1 u).hasDerivAt
lemma total_pos:0<total:=intervalIntegral.integral_pos (by norm_num) wtC.continuousOn
  (fun _ _=> (Real.exp_pos _).le) ⟨0,by norm_num,Real.exp_pos _⟩
def solution(A B u:ℝ):=A+B*transfer u
lemma solD(A B u:ℝ):HasDerivAt (solution A B) (B*weight u) u:=by
  unfold solution
  apply ((hasDerivAt_const u A).fun_add ((trD u).const_mul B)).congr_deriv;ring
theorem propagates(A B u:ℝ):
    reduced (-3) (3/2) u (solution A B u) (deriv (solution A B) u)
      (deriv (deriv (solution A B)) u)=0:=by
  have d:deriv (solution A B)=fun t=>B*weight t:=funext (fun t=>(solD A B t).deriv)
  rw [d,((wtD u).const_mul B).deriv,exceptional];unfold bcoef
  field_simp[(gg_pos u).ne'] <;> ring
@[simp] lemma wt0:weight 0=1:=by simp [weight,accum]
theorem endpoints(A B:ℝ):
    solution A B 1=A ∧ deriv (solution A B) 1=B*weight 1 ∧
    solution A B 0=A-B*total ∧ deriv (solution A B) 0=B:=by
  rw [(solD A B 1).deriv,(solD A B 0).deriv,wt0,mul_one]
  simp only [solution,transfer,intervalIntegral.integral_same,mul_zero,add_zero,true_and,
    and_true];unfold total;rw [intervalIntegral.integral_symm (a:=1) (b:=0)];ring
/-- Nonzero determinant: the independent horizon solutions realize *every*
UV source and response at the exact point. This alone is not a two-path
retarded result. -/
theorem onto_boundary(AUV BUV:ℝ):∃A B,solution A B 0=AUV ∧ deriv (solution A B) 0=BUV:=by
  refine ⟨AUV+BUV*total,BUV,?_,(endpoints ..).2.2.2⟩
  rw [(endpoints ..).2.2.1];ring
lemma distinct_values : -6 < response (-3) (3/2) (-total) 1 ∧ response (-3) (3/2) (-total) 1<0:=by
  have h:=total_pos;unfold response
  have d:0<1-(3/2:ℝ)*(-total):=by linarith
  constructor
  · apply (lt_div_iff₀ d).2;nlinarith
  · apply (div_lt_iff₀ d).2;nlinarith
end AdS4CFT3.Planar.Hor.Master
