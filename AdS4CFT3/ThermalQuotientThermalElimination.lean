import AdS4CFT3.ThermalQuotientFixedTemperature

/-! Removable isothermal radius variable. For quadratic amplitude s
we need c=(1-R⁻²)/s at and away from s=0. Rationalization and the
analytic divided difference of exp remove both spurious divisions. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set
open scoped Topology
noncomputable section

def qExpR:ℝ→ℝ:=dslope Real.exp 0
lemma qExpR_smooth:ContDiff ℝ 1 qExpR:=by
  apply contDiff_iff_contDiffAt.mpr;intro x
  exact ((analyticAt_dslope.mpr (analyticAt_rexp (x:=x)) : AnalyticAt ℝ (dslope Real.exp 0) x)).contDiffAt
lemma qExpR_zero:qExpR 0=1:=by simp[qExpR,dslope_same,Real.deriv_exp]
lemma qExpR_exact (x:ℝ):x*qExpR x=Real.exp x-1:=by simpa[qExpR,smul_eq_mul] using sub_smul_dslope Real.exp 0 x
def qRootSq (s L V:ℝ):ℝ:=Real.exp (s*L)^2+3-2*s*V
def qHInv (s L V:ℝ):ℝ:=sqrt (qRootSq s L V)-Real.exp (s*L)
def qShapeC (s L V:ℝ):ℝ:=2*(1+qHInv s L V)*(L*qExpR (s*L)+V)/(1+Real.exp (s*L)+sqrt (qRootSq s L V))
lemma qHInv_zero (L V:ℝ):qHInv 0 L V=1:=by norm_num[qHInv,qRootSq]
lemma qShapeC_zero (L V:ℝ):qShapeC 0 L V=L+V:=by rw[qShapeC,qHInv_zero];norm_num[qRootSq,qExpR_zero]
lemma qShapeC_smooth {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]{s l v:E→ℝ}{x:E}
    (S:ContDiffAt ℝ 1 s x)(L:ContDiffAt ℝ 1 l x)(V:ContDiffAt ℝ 1 v x)(Z:s x=0):
    ContDiffAt ℝ 1 (fun w=>qShapeC (s w) (l w) (v w)) x:=by
  have D:ContDiffAt ℝ 1 (fun w=>Real.exp (s w*l w)) x:=(S.mul L).exp
  have A:ContDiffAt ℝ 1 (fun w=>qRootSq (s w) (l w) (v w)) x:=((D.pow 2).add contDiffAt_const).sub ((contDiffAt_const.mul S).mul V)
  have U:0<qRootSq (s x) (l x) (v x):=by norm_num[Z,qRootSq]
  have B:=A.sqrt U.ne'
  have X:=qExpR_smooth.contDiffAt.comp x (S.mul L)
  exact ((contDiffAt_const.mul (contDiffAt_const.add (B.sub D))).mul ((L.mul X).add V)).div ((contDiffAt_const.add D).add B) (by change 1+Real.exp (s x*l x)+sqrt (qRootSq (s x) (l x) (v x))≠0;positivity)
lemma qShapeC_exact (s L V:ℝ)(C:0<3-2*s*V):
    0<qHInv s L V ∧ 1-qHInv s L V^2=s*qShapeC s L V ∧
    (3-2*s*V)/qHInv s L V-qHInv s L V=2*Real.exp (s*L):=by
  let e:=Real.exp (s*L);let b:=sqrt (qRootSq s L V)
  have P:0<qRootSq s L V:=by unfold qRootSq;linarith [sq_nonneg e]
  have Q:b^2=e^2+(3-2*s*V):=by change (sqrt _)^2=_;rw[Real.sq_sqrt P.le];unfold qRootSq e;ring
  have B:0≤b:=Real.sqrt_nonneg _;have E:0<e:=Real.exp_pos _
  have H:0<b-e:=by by_contra! N;nlinarith [mul_nonpos_of_nonpos_of_nonneg N (show 0≤b+e by linarith)]
  have D:1+e+b≠0:=by linarith
  have K:s*L*qExpR (s*L)=e-1:=qExpR_exact _
  refine ⟨H,?_,?_⟩
  · change 1-(b-e)^2=s*(2*(1+(b-e))*(L*qExpR (s*L)+V)/(1+e+b));field_simp[D];linear_combination (norm:=ring_nf) -(1+b-e)*Q-2*(1+b-e)*K
  · change (3-2*s*V)/(b-e)-(b-e)=2*e;field_simp[H.ne'];linear_combination -Q
#print axioms qShapeC_exact
end
end AdS4CFT3.Scalar.Thermal
