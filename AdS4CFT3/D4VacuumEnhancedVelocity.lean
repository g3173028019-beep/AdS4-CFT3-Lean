import AdS4CFT3.D4VacuumTangentCone
import AdS4CFT3.D4VacuumEnhancedCommutators
import AdS4CFT3.D4VacuumBiunitaryHessian
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Complete differentiable velocity cone at an occupied stack

At an occupied coincident stack, the quartic commuting constraints
are not just necessary. Removing the anti-Hermitian part of the
longitudinal matrix gives an exact straight vacuum ray; a genuine
time-dependent compact unitary gauge transformation restores the
missing velocity. Explicitly the path is exp(tK)(Y+tZₛ), with
K=(Z⁰−Z⁰†)/2. Its derivative is the original unrestricted Z even
when Z itself is not a straight vacuum ray. This is an exact
finite-N classical matrix result, not quantum integration-out. -/
noncomputable section
namespace AdS4CFT3.D4VacuumEnhancedVelocity
set_option backward.isDefEq.respectTransparency false
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.Operator
open ABJM (UN ColorMatrix normalizedPotential)
open D4VacuumMatterVariation (Field)
open D4VacuumEnhancedCommutators
open D4VacuumTangentCone (IsVelocity HasVelocity)
open D4VacuumFlatDirectionOrders (quartic)

def rot {n : ℕ} (K : ColorMatrix n) (t:ℝ) := exp (t • K)
def path {n : ℕ} (Z : Field n) (t:ℝ) : Field n :=
  fun a=>rot (anti (Z 0)) t*(axis n a+t • slice Z a)

theorem compact {n : ℕ} {K : ColorMatrix n} (h:star K= -K) (t:ℝ) : rot K t∈UN n := by
  have s:(t • K).conjTranspose= -(t • K):=by
    change star (t • K)= -(t • K);simp [star_smul,h]
  have e:star (rot K t)=exp (-(t • K)):=by
    change (exp (t • K)).conjTranspose=_
    rw [← Matrix.exp_conjTranspose,s]
  rw [Unitary.mem_iff,e,rot,← Matrix.exp_add_of_commute _ _ (Commute.refl _).neg_left,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl _).neg_right]
  simp

theorem lift {n : ℕ} (Z : Field n) (t:ℝ) :
    ∃ p : UN n × UN n,path Z t=D4VacuumBiunitaryHessian.transform p (axis n+t • slice Z) := by
  refine ⟨(⟨_,compact (skew_anti (Z 0)) t⟩,1),?_⟩
  funext a;simp [D4VacuumBiunitaryHessian.transform,ABJM.bifundamental,path]

theorem vac {n : ℕ} {Z : Field n} (R : Relations Z) (t:ℝ) : normalizedPotential (path Z t)=0 := by
  obtain ⟨p,h⟩:=lift Z t
  rw [h,D4VacuumBiunitaryHessian.action_invariant,slice_ray R]

theorem start {n : ℕ} (Z : Field n) : path Z 0=axis n := by funext a;simp [path,rot]

theorem rotating {n : ℕ} (K : ColorMatrix n) : HasDerivAt (rot K) K (0:ℝ) := by
  change HasDerivAt (fun t:ℝ=>exp (t • K)) K 0
  convert hasDerivAt_exp_smul_const K (0:ℝ) using 1 <;> first | rfl | simp

theorem entry_derivative {n : ℕ} {f : ℝ→ColorMatrix n} {M : ColorMatrix n} {t:ℝ}
    (h : HasDerivAt f M t) (i j : Fin n) : HasDerivAt (fun s=>f s i j) (M i j) t := by
  let E:ColorMatrix n→L[ℝ]ℂ:=(Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  exact E.hasFDerivAt.comp_hasDerivAt t h

theorem velocity {n : ℕ} (Z : Field n) : HasVelocity (path Z) Z := by
  intro a i j
  have l:=rotating (anti (Z 0))
  have r:HasDerivAt (fun t:ℝ=>axis n a+t • slice Z a) (slice Z a) 0:=by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (slice Z a)).const_add (axis n a)
  have e:=l.mul r
  have coef:anti (Z 0)*axis n a+slice Z a=Z a:=by
    have H:=congrFun (eaten Z) a
    change Z a-slice Z a=anti (Z 0)*axis n a at H;rw [← H];abel
  apply entry_derivative (f:=fun t=>path Z t a)
  simpa [path,rot,Pi.mul_def,coef] using e

theorem complete {n : ℕ} (Z : Field n) : IsVelocity (axis n) Z ↔ Relations Z := by
  constructor
  · intro c
    exact (equations Z).mp (D4VacuumTangentCone.at_flat (axis_vac n) (axis_flat n) c)
  · intro R
    exact ⟨path Z,start Z,velocity Z,Filter.Eventually.of_forall (vac R)⟩

/-- The entire Hessian vanishes here, but the quartic term cuts out
the true differentiable cone exactly. -/
theorem quartic_iff_curve {n : ℕ} (Z : Field n) : quartic (axis n) Z=0 ↔ IsVelocity (axis n) Z :=
  (quartic_flat Z).trans (complete Z).symm

end AdS4CFT3.D4VacuumEnhancedVelocity
#print axioms AdS4CFT3.D4VacuumEnhancedVelocity.quartic_iff_curve
