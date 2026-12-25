import AdS4CFT3.D4MixedVacuumNormalForm
import AdS4CFT3.D4MixedVelocityClassification

/-! # Every finite-rank vacuum: algebraic test for a genuine differential velocity

Given an arbitrary, possibly nondiagonal, possibly multiply singular ABJM
vacuum Y, select one biunitary stack frame from Y alone. For **every**
perturbation Z, the vanishing true Hessian together with explicit occupied-
stack quadratic and empty-stack cubic equations is necessary and sufficient
for an unrestricted differentiable vacuum path with initial data (Y,Z).
There is no unproved integration assumption, simple-spectrum proviso, or
need to choose a different frame for each perturbation. -/
noncomputable section
namespace AdS4CFT3.D4MixedEveryVacuumCone
open ABJM (UN ColorMatrix normalizedPotential)
open D4VacuumMatterVariation (Field quadratic)
open D4VacuumBiunitaryHessian (transform)
open D4VacuumTangentCone (IsVelocity HasVelocity)
open D4MixedBlockLayout (Layout)
open D4MixedLayoutSlice (Distinct LocalTests background)
open D4CollectiveCSDiagonalVacua (V)
open D4MixedTimeDependentGauge (vel)
theorem fixed_derivative {n:ℕ} (p:UN n×UN n) {f:ℝ→Field n} {Z:Field n} (d:HasVelocity f Z) :
    HasVelocity (fun t=>transform p (f t)) (transform p Z) := by
  intro a
  have left:vel (fun _=>p.1.val) 0:=fun _ _=>hasDerivAt_const 0 _
  have right:vel (fun _=>star p.2.val) 0:=fun _ _=>hasDerivAt_const 0 _
  have dm:vel (fun t=>f t a) (Z a):=d a
  have u:=D4MixedTimeDependentGauge.product (D4MixedTimeDependentGauge.product left dm) right
  change vel (fun t=>p.1.val*f t a*star p.2.val) (p.1.val*Z a*star p.2.val)
  simpa only [zero_mul,zero_add,mul_zero,add_zero] using u
theorem fixed_curve {n:ℕ} (p:UN n×UN n) {Y Z:Field n} (h:IsVelocity Y Z) :
    IsVelocity (transform p Y) (transform p Z) := by
  obtain ⟨f,start,df,v⟩:=h
  refine ⟨fun t=>transform p (f t),congrArg (transform p) start,fixed_derivative p df,?_⟩
  exact v.mono fun t e=>(D4VacuumBiunitaryHessian.action_invariant p (f t)).trans e
theorem in_frame {n:ℕ} (p:UN n×UN n) (Y Z:Field n) :
    IsVelocity (transform p Y) Z ↔ IsVelocity Y (transform p⁻¹ Z) := by
  constructor
  · intro h;simpa only [D4VacuumBiunitaryHessian.comp,inv_mul_cancel,D4VacuumBiunitaryHessian.unit] using fixed_curve p⁻¹ h
  · intro h;simpa only [D4VacuumBiunitaryHessian.transportBack] using fixed_curve p h
theorem measured {n:ℕ} (p:UN n×UN n) (Y Z:Field n) :
    quadratic (transform p Y) Z=quadratic Y (transform p⁻¹ Z) := by
  have e:=D4VacuumBiunitaryHessian.Hessian_invariant p Y (transform p⁻¹ Z)
  simpa only [D4VacuumBiunitaryHessian.transportBack] using e
theorem frame_cone {n:ℕ} (P:Layout n) {a:Fin P.count→V} (sep:Distinct P a) (p:UN n×UN n) (Z:Field n) :
    IsVelocity (transform p (background P a)) Z ↔
      quadratic (transform p (background P a)) Z=0 ∧ LocalTests P a (transform p⁻¹ Z) := by
  rw [in_frame,D4MixedVelocityClassification.cone P sep,measured]

theorem every {n:ℕ} {Y:Field n} (vac:normalizedPotential Y=0) :
    ∃(P:Layout n) (a:Fin P.count→V) (p:UN n×UN n),
      Distinct P a ∧ (∀c,0<P.rank c) ∧ Y=transform p (background P a) ∧
      ∀Z:Field n,IsVelocity Y Z ↔
        deriv (deriv (D4VacuumActualHessian.path Y Z)) 0=0 ∧ LocalTests P a (transform p⁻¹ Z) := by
  obtain ⟨P,a,p,sep,r,y⟩:=D4MixedVacuumNormalForm.every_vacuum vac
  refine ⟨P,a,p,sep,r,y,?_⟩;intro Z
  rw [(D4VacuumActualHessian.actual vac Z).2,mul_eq_zero,y,frame_cone P sep]
  norm_num

/-- Even if a degenerate block basis is changed or the stacks relabeled, all
valid frame-specific tests agree on Hessian-null source directions. -/
theorem independent {n:ℕ} {Y Z:Field n} (null:quadratic Y Z=0)
    (P Q:Layout n) {a:Fin P.count→V} {b:Fin Q.count→V} (d:Distinct P a) (e:Distinct Q b)
    (p q:UN n×UN n) (yp:Y=transform p (background P a)) (yq:Y=transform q (background Q b)) :
    LocalTests P a (transform p⁻¹ Z) ↔ LocalTests Q b (transform q⁻¹ Z) := by
  have hp:=frame_cone P d p Z;have hq:=frame_cone Q e q Z
  rw [←yp,null] at hp;rw [←yq,null] at hq
  simpa only [true_and] using hp.symm.trans hq

end AdS4CFT3.D4MixedEveryVacuumCone
#print axioms AdS4CFT3.D4MixedEveryVacuumCone.every
#print axioms AdS4CFT3.D4MixedEveryVacuumCone.independent
