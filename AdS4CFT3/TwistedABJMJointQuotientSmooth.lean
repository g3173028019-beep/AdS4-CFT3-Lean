import AdS4CFT3.TwistedABJMCharacteristicJacobianCore
import Mathlib.Topology.Algebra.Group.Matrix
/-! # Quotient Jacobian depends continuously on the physical fugacities
The symmetric remainder is universally polynomial in the
fugacities, their inverse parameters, and the monic coefficients.
On the open set of nonzero physical fugacities the inverse map
is smooth, hence the true quotient-coordinate Jacobian is
continuous jointly in the four chemical variables and the
2N monic coefficients. This matters for mass-deformed physical
families approaching a matter-regular Weyl-collision stratum. -/
noncomputable section
open scoped Classical Matrix Polynomial Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Matrix Polynomial
variable {N:ℕ}
abbrev JointVar(N:ℕ):=Fin 4⊕(Fin 4⊕CoeffIndex N)
abbrev JointParam(N:ℕ):=Flavors×CoeffPoint N

def jointAssign(p:JointParam N):JointVar N→ℂ:=
  Sum.elim p.1 (Sum.elim (fun a=>(p.1 a)⁻¹) p.2)
def jointQuotientRows(k:ℕ)(τ:ℂ)(p:JointParam N):CoeffPoint N:=quotientRows k τ p.1 p.2

def jointY(a:Fin 4):MvPolynomial (JointVar N) ℂ:=MvPolynomial.X (.inl a)
def jointYi(a:Fin 4):MvPolynomial (JointVar N) ℂ:=MvPolynomial.X (.inr (.inl a))
def jointC(u:CoeffIndex N):MvPolynomial (JointVar N) ℂ:=MvPolynomial.X (.inr (.inr u))

theorem joint_assign_Y(p:JointParam N):(MvPolynomial.eval (jointAssign p))∘(jointY (N:=N))=p.1:=by
  funext a;simp [jointAssign,jointY]
theorem joint_assign_Yi(p:JointParam N):(MvPolynomial.eval (jointAssign p))∘(jointYi (N:=N))=(fun a=>(p.1 a)⁻¹):=by
  funext a;simp [jointAssign,jointYi]
theorem joint_assign_C(p:JointParam N):(MvPolynomial.eval (jointAssign p))∘jointC=p.2:=by
  funext u;simp [jointAssign,jointC]

theorem jointLowerCoefficient(k:ℕ)(p:JointParam N)(m:ℕ):
    (quotientLowerR k p.1 (fun a=>(p.1 a)⁻¹) p.2).coeff m=
      MvPolynomial.eval (jointAssign p) ((quotientLowerR k (jointY (N:=N)) jointYi jointC).coeff m):=by
  have E:=quotientLowerR_map (MvPolynomial.eval (jointAssign p)) k (jointY (N:=N)) jointYi jointC
  rw [joint_assign_Y,joint_assign_Yi,joint_assign_C] at E
  rw [←E,Polynomial.coeff_map]

theorem jointUpperCoefficient(k:ℕ)(τ:ℂ)(p:JointParam N)(m:ℕ):
    (quotientUpperR k τ p.1 (fun a=>(p.1 a)⁻¹) p.2).coeff m=
      MvPolynomial.eval (jointAssign p) ((quotientUpperR k (MvPolynomial.C τ) (jointY (N:=N)) jointYi jointC).coeff m):=by
  have E:=quotientUpperR_map (MvPolynomial.eval (jointAssign p)) k (MvPolynomial.C τ) (jointY (N:=N)) jointYi jointC
  rw [joint_assign_Y,joint_assign_Yi,joint_assign_C,MvPolynomial.eval_C] at E
  rw [←E,Polynomial.coeff_map]

theorem joint_assignment_smooth_at(p:JointParam N)(ny:∀a,p.1 a≠0):
    ContDiffAt ℂ 2 (jointAssign (N:=N)) p:=by
  apply contDiffAt_pi.mpr
  rintro (a|(b|u))
  · change ContDiffAt ℂ 2 (fun q:JointParam N=>q.1 a) p
    fun_prop
  · change ContDiffAt ℂ 2 (fun q:JointParam N=>(q.1 b)⁻¹) p
    exact (show ContDiffAt ℂ 2 (fun q:JointParam N=>q.1 b) p by fun_prop).inv (ny b)
  · change ContDiffAt ℂ 2 (fun q:JointParam N=>q.2 u) p
    fun_prop

theorem joint_quotient_smooth_at(k:ℕ)(τ:ℂ)(p:JointParam N)(ny:∀a,p.1 a≠0):
    ContDiffAt ℂ 2 (jointQuotientRows k τ) p:=by
  apply contDiffAt_pi.mpr
  rintro (i|j)
  · change ContDiffAt ℂ 2 (fun q:JointParam N=>(quotientLowerR k q.1 (fun a=>(q.1 a)⁻¹) q.2).coeff i.val) p
    simp_rw [jointLowerCoefficient]
    exact (mvPolynomial_eval_contDiff _).contDiffAt.comp p (joint_assignment_smooth_at p ny)
  · change ContDiffAt ℂ 2 (fun q:JointParam N=>(quotientUpperR k τ q.1 (fun a=>(q.1 a)⁻¹) q.2).coeff j.val) p
    simp_rw [jointUpperCoefficient]
    exact (mvPolynomial_eval_contDiff _).contDiffAt.comp p (joint_assignment_smooth_at p ny)

theorem quotient_partial_derivative(k:ℕ)(τ:ℂ)(p:JointParam N)(ny:∀a,p.1 a≠0)(v:CoeffPoint N):
    (fderiv ℂ (quotientRows k τ p.1) p.2) v=(fderiv ℂ (jointQuotientRows k τ) p) (0,v):=by
  have H:HasFDerivAt (jointQuotientRows k τ) (fderiv ℂ (jointQuotientRows k τ) p) p:=
    ((joint_quotient_smooth_at k τ p ny).differentiableAt (by norm_num)).hasFDerivAt
  have D:=H.comp p.2 (hasFDerivAt_prodMk_right (𝕜:=ℂ) p.1 p.2)
  have E:=congrArg (fun f:CoeffPoint N→L[ℂ]CoeffPoint N=>f v) D.fderiv
  exact E

theorem quotientJacobian_joint_continuousAt(k:ℕ)(τ:ℂ)(p:JointParam N)(ny:∀a,p.1 a≠0):
    ContinuousAt (fun q:JointParam N=>quotientJacobian k τ q.1 q.2) p:=by
  have C:ContinuousAt (fderiv ℂ (jointQuotientRows k τ)) p:=
    (joint_quotient_smooth_at k τ p ny).continuousAt_fderiv (by norm_num)
  have NZ:∀ᶠq:JointParam N in 𝓝 p,∀a,q.1 a≠0:=by
    apply eventually_all.mpr;intro a
    exact (show ContinuousAt (fun q:JointParam N=>q.1 a) p by fun_prop).eventually_ne (ny a)
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  have T:ContinuousAt (fun q:JointParam N=>(fderiv ℂ (jointQuotientRows k τ) q) (0,Pi.single j 1) i) p:=
    ((continuous_apply i).continuousAt).comp (C.clm_apply continuousAt_const)
  exact T.congr_of_eventuallyEq (NZ.mono (fun q H=>by
    change (LinearMap.toMatrix' (fderiv ℂ (quotientRows k τ q.1) q.2).toLinearMap) i j=
      (fderiv ℂ (jointQuotientRows k τ) q) (0,Pi.single j 1) i
    rw [LinearMap.toMatrix'_apply]
    exact congrFun (quotient_partial_derivative k τ q H (Pi.single j 1)) i))

#print axioms quotientJacobian_joint_continuousAt
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
