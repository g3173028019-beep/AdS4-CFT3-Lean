import AdS4CFT3.TwistedABJMJointQuotientSmooth
import Mathlib.Analysis.Calculus.ImplicitContDiff
/-! # Joint analytic original quotient dependence on Y and τ

The true symmetric remainder rows are polynomial in the
four fugacities, their inverse values, the topological
holonomy τ, and the original monic coefficients. Extend the
existing joint chemical polynomial chart by one genuine
τ generator. On nonzero Y this is smooth jointly in
(Y,τ,c), with the partial derivative in c exactly the
existing quotient Jacobian—not a τ=constant approximation.
This permits a true complex IFT branch varying chemical
and topological sources simultaneously. -/
noncomputable section
open scoped Classical Matrix Polynomial Topology ContDiff
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Matrix Polynomial
variable {N:ℕ}

abbrev JointFlavorHolonomyParam:=Prod Flavors ℂ
abbrev JointFlavorHolonomyRootParam(N:ℕ):=JointFlavorHolonomyParam×CoeffPoint N
abbrev JointFlavorHolonomyVar(N:ℕ):=Unit⊕JointVar N

def jointFlavorHolonomyAssign(p:JointFlavorHolonomyRootParam N):JointFlavorHolonomyVar N→ℂ:=
  Sum.elim (fun _=>p.1.2) (jointAssign (p.1.1,p.2))

def jointFlavorHolonomyY(a:Fin 4):MvPolynomial (JointFlavorHolonomyVar N) ℂ:=
  MvPolynomial.X (.inr (.inl a))
def jointFlavorHolonomyYi(a:Fin 4):MvPolynomial (JointFlavorHolonomyVar N) ℂ:=
  MvPolynomial.X (.inr (.inr (.inl a)))
def jointFlavorHolonomyC(u:CoeffIndex N):MvPolynomial (JointFlavorHolonomyVar N) ℂ:=
  MvPolynomial.X (.inr (.inr (.inr u)))
def jointFlavorHolonomyTau: MvPolynomial (JointFlavorHolonomyVar N) ℂ:=
  MvPolynomial.X (.inl ())

def jointFlavorHolonomyRows(k:ℕ)(p:JointFlavorHolonomyRootParam N):CoeffPoint N:=
  quotientRows k p.1.2 p.1.1 p.2

theorem joint_flavor_holonomy_assign_Y(p:JointFlavorHolonomyRootParam N):
    (MvPolynomial.eval (jointFlavorHolonomyAssign p))∘(jointFlavorHolonomyY (N:=N))=p.1.1:=by
  funext a;simp [jointFlavorHolonomyAssign,jointFlavorHolonomyY,jointAssign]
theorem joint_flavor_holonomy_assign_Yi(p:JointFlavorHolonomyRootParam N):
    (MvPolynomial.eval (jointFlavorHolonomyAssign p))∘(jointFlavorHolonomyYi (N:=N))=(fun a=>(p.1.1 a)⁻¹):=by
  funext a;simp [jointFlavorHolonomyAssign,jointFlavorHolonomyYi,jointAssign]
theorem joint_flavor_holonomy_assign_C(p:JointFlavorHolonomyRootParam N):
    (MvPolynomial.eval (jointFlavorHolonomyAssign p))∘jointFlavorHolonomyC=p.2:=by
  funext a;simp [jointFlavorHolonomyAssign,jointFlavorHolonomyC,jointAssign]
theorem joint_flavor_holonomy_assign_tau(p:JointFlavorHolonomyRootParam N):
    MvPolynomial.eval (jointFlavorHolonomyAssign p) jointFlavorHolonomyTau=p.1.2:=by
  simp [jointFlavorHolonomyAssign,jointFlavorHolonomyTau]

theorem joint_flavor_holonomy_lower_coefficient(k:ℕ)(p:JointFlavorHolonomyRootParam N)(m:ℕ):
    (quotientLowerR k p.1.1 (fun a=>(p.1.1 a)⁻¹) p.2).coeff m=
      MvPolynomial.eval (jointFlavorHolonomyAssign p)
        ((quotientLowerR k (jointFlavorHolonomyY (N:=N)) jointFlavorHolonomyYi jointFlavorHolonomyC).coeff m):=by
  have E:=quotientLowerR_map (MvPolynomial.eval (jointFlavorHolonomyAssign p)) k
    (jointFlavorHolonomyY (N:=N)) jointFlavorHolonomyYi jointFlavorHolonomyC
  rw [joint_flavor_holonomy_assign_Y,joint_flavor_holonomy_assign_Yi,joint_flavor_holonomy_assign_C] at E
  rw [←E,Polynomial.coeff_map]

theorem joint_flavor_holonomy_upper_coefficient(k:ℕ)(p:JointFlavorHolonomyRootParam N)(m:ℕ):
    (quotientUpperR k p.1.2 p.1.1 (fun a=>(p.1.1 a)⁻¹) p.2).coeff m=
      MvPolynomial.eval (jointFlavorHolonomyAssign p)
        ((quotientUpperR k jointFlavorHolonomyTau (jointFlavorHolonomyY (N:=N))
          jointFlavorHolonomyYi jointFlavorHolonomyC).coeff m):=by
  have E:=quotientUpperR_map (MvPolynomial.eval (jointFlavorHolonomyAssign p)) k jointFlavorHolonomyTau
    (jointFlavorHolonomyY (N:=N)) jointFlavorHolonomyYi jointFlavorHolonomyC
  rw [joint_flavor_holonomy_assign_Y,joint_flavor_holonomy_assign_Yi,joint_flavor_holonomy_assign_C,
    joint_flavor_holonomy_assign_tau] at E
  rw [←E,Polynomial.coeff_map]

theorem joint_flavor_holonomy_assignment_smooth(p:JointFlavorHolonomyRootParam N)(ny:∀a,p.1.1 a≠0):
    ContDiffAt ℂ 2 (jointFlavorHolonomyAssign (N:=N)) p:=by
  apply contDiffAt_pi.mpr
  rintro (a|(b|(c|u)))
  · change ContDiffAt ℂ 2 (fun q:JointFlavorHolonomyRootParam N=>q.1.2) p
    fun_prop
  · change ContDiffAt ℂ 2 (fun q:JointFlavorHolonomyRootParam N=>q.1.1 b) p
    fun_prop
  · change ContDiffAt ℂ 2 (fun q:JointFlavorHolonomyRootParam N=>(q.1.1 c)⁻¹) p
    exact (show ContDiffAt ℂ 2 (fun q:JointFlavorHolonomyRootParam N=>q.1.1 c) p by fun_prop).inv (ny c)
  · change ContDiffAt ℂ 2 (fun q:JointFlavorHolonomyRootParam N=>q.2 u) p
    fun_prop

theorem joint_flavor_holonomy_rows_smooth(k:ℕ)(p:JointFlavorHolonomyRootParam N)(ny:∀a,p.1.1 a≠0):
    ContDiffAt ℂ 2 (jointFlavorHolonomyRows k) p:=by
  apply contDiffAt_pi.mpr
  rintro (i|j)
  · change ContDiffAt ℂ 2 (fun q:JointFlavorHolonomyRootParam N=>
      (quotientLowerR k q.1.1 (fun a=>(q.1.1 a)⁻¹) q.2).coeff i.val) p
    simp_rw [joint_flavor_holonomy_lower_coefficient]
    exact (mvPolynomial_eval_contDiff _).contDiffAt.comp p (joint_flavor_holonomy_assignment_smooth p ny)
  · change ContDiffAt ℂ 2 (fun q:JointFlavorHolonomyRootParam N=>
      (quotientUpperR k q.1.2 q.1.1 (fun a=>(q.1.1 a)⁻¹) q.2).coeff j.val) p
    simp_rw [joint_flavor_holonomy_upper_coefficient]
    exact (mvPolynomial_eval_contDiff _).contDiffAt.comp p (joint_flavor_holonomy_assignment_smooth p ny)

theorem joint_flavor_holonomy_partial_c_derivative(k:ℕ)(p:JointFlavorHolonomyRootParam N)(ny:∀a,p.1.1 a≠0)(v:CoeffPoint N):
    (fderiv ℂ (quotientRows k p.1.2 p.1.1) p.2) v=(fderiv ℂ (jointFlavorHolonomyRows k) p) (0,v):=by
  have H:HasFDerivAt (jointFlavorHolonomyRows k) (fderiv ℂ (jointFlavorHolonomyRows k) p) p:=
    ((joint_flavor_holonomy_rows_smooth k p ny).differentiableAt (by norm_num)).hasFDerivAt
  have D:=H.comp p.2 (hasFDerivAt_prodMk_right (𝕜:=ℂ) p.1 p.2)
  exact congrArg (fun f:CoeffPoint N→L[ℂ]CoeffPoint N=>f v) D.fderiv

theorem joint_flavor_holonomy_quotientJacobian_continuous(k:ℕ)(p:JointFlavorHolonomyRootParam N)(ny:∀a,p.1.1 a≠0):
    ContinuousAt (fun q:JointFlavorHolonomyRootParam N=>quotientJacobian k q.1.2 q.1.1 q.2) p:=by
  have C:ContinuousAt (fderiv ℂ (jointFlavorHolonomyRows k)) p:=
    (joint_flavor_holonomy_rows_smooth k p ny).continuousAt_fderiv (by norm_num)
  have NZ:∀ᶠq:JointFlavorHolonomyRootParam N in 𝓝 p,∀a,q.1.1 a≠0:=by
    apply eventually_all.mpr;intro a
    exact (show ContinuousAt (fun q:JointFlavorHolonomyRootParam N=>q.1.1 a) p by fun_prop).eventually_ne (ny a)
  apply continuousAt_pi.mpr
  intro i
  apply continuousAt_pi.mpr
  intro j
  have T:ContinuousAt (fun q:JointFlavorHolonomyRootParam N=>(fderiv ℂ (jointFlavorHolonomyRows k) q) (0,Pi.single j 1) i) p:=
    ((continuous_apply i).continuousAt).comp (C.clm_apply continuousAt_const)
  exact T.congr_of_eventuallyEq (NZ.mono (fun q H=>by
    change (LinearMap.toMatrix' (fderiv ℂ (quotientRows k q.1.2 q.1.1) q.2).toLinearMap) i j=
      (fderiv ℂ (jointFlavorHolonomyRows k) q) (0,Pi.single j 1) i
    rw [LinearMap.toMatrix'_apply]
    exact congrFun (joint_flavor_holonomy_partial_c_derivative k q H (Pi.single j 1)) i))

#print axioms joint_flavor_holonomy_rows_smooth
#print axioms joint_flavor_holonomy_partial_c_derivative
#print axioms joint_flavor_holonomy_quotientJacobian_continuous
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
