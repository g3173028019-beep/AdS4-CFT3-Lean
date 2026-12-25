import AdS4CFT3.TwistedABJMJointQuotientSmooth
import AdS4CFT3.TwistedABJMOriginalClearedJacobian
import Mathlib.Analysis.Calculus.ImplicitContDiff
/-! # Local continuation in symmetric coordinates at a nonsingular quotient
All the original regular Bethe equations are recovered from zero
monic quotient coefficients, even before any root-ordering choice.
If the actual quotient-coordinate Jacobian is invertible, the
standard implicit function theorem gives a unique nearby
symmetric coefficient branch as the physical fugacities vary.
The branch is well-defined even when the limiting characteristic
has repeated roots. A root realization is a genuine Weyl-distinct
physical orbit only where its roots are distinct and its true
chiral factors regular; this is not asserted merely from the IFT. -/
noncomputable section
open scoped Classical Topology Matrix Polynomial ContDiff
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Matrix Polynomial
variable {N:ℕ}

theorem zero_quotient_recovers_original {k:ℕ}{τ:ℂ}{Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)
    (z:CoeffPoint N)(R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (Q:quotientRows k τ Y (coefficientMap z)=0):
    solutions k τ Y (lowerTuple z) (upperTuple z):=by
  have Z(u:CoeffIndex N):clearedRows k τ Y z u=0:=by
    rcases u with i|j
    · change (lowerRowPolynomial k Y (upperTuple z)).eval (lowerTuple z i)=0
      rw [actual_lower_evaluation_of_quotient k τ ny B z i,Q]
      simp
    · change (upperRowPolynomial k τ Y (lowerTuple z)).eval (upperTuple z j)=0
      rw [actual_upper_evaluation_of_quotient k τ ny z j,Q]
      simp
  have row(u:CoeffIndex N):trueRows k τ Y z u=1:=by
    have D:=cleared_eq_original_minus_one (k:=k) (τ:=τ) z R.1
      (fun i j=>(regular_homogeneous_edge (R.1 i) (R.2.2 i j)).2) u
    rw [Z u] at D
    exact sub_eq_zero.mp ((mul_eq_zero.mp D.symm).resolve_right (genuine_denominator_rows_nonzero R u))
  exact ⟨fun i=>row (.inl i),fun j=>row (.inr j)⟩

theorem quotient_derivative_invertible(k:ℕ)(τ:ℂ)(Y:Flavors)(c:CoeffPoint N)
    (H:(quotientJacobian k τ Y c).det≠0):
    (fderiv ℂ (quotientRows k τ Y) c).IsInvertible:=by
  let L:=fderiv ℂ (quotientRows k τ Y) c
  have M:Function.Injective (quotientJacobian k τ Y c).mulVec:=
    Matrix.mulVec_injective_iff_isUnit.mpr ((quotientJacobian k τ Y c).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr H))
  have inj:Function.Injective L.toLinearMap:=by
    intro a b E
    apply M
    unfold quotientJacobian
    rw [derivativeMatrix_action,derivativeMatrix_action]
    exact E
  exact ⟨(L.toLinearMap.linearEquivOfInjective inj rfl).toContinuousLinearEquiv,rfl⟩

theorem actual_quotient_local_implicit_branch(k:ℕ)(τ:ℂ)(Y:Flavors)(c:CoeffPoint N)
    (ny:∀a,Y a≠0)(Z:quotientRows k τ Y c=0)(H:(quotientJacobian k τ Y c).det≠0):
    ∃G:Flavors→CoeffPoint N,G Y=c∧ContDiffAt ℂ 2 G Y∧
      (∀ᶠy in 𝓝 Y,quotientRows k τ y (G y)=0)∧
      (∀ᶠp:JointParam N in 𝓝 (Y,c),quotientRows k τ p.1 p.2=0↔G p.1=p.2):=by
  let p:JointParam N:=(Y,c)
  let f:=jointQuotientRows (N:=N) k τ
  have smooth:ContDiffAt ℂ 2 f p:=joint_quotient_smooth_at k τ p ny
  have vert:(fderiv ℂ f p).comp (ContinuousLinearMap.inr ℂ Flavors (CoeffPoint N))=
      fderiv ℂ (quotientRows k τ Y) c:=by
    apply ContinuousLinearMap.ext
    intro v
    exact (quotient_partial_derivative k τ p ny v).symm
  have inv:((fderiv ℂ f p).comp (ContinuousLinearMap.inr ℂ Flavors (CoeffPoint N))).IsInvertible:=by
    rw [vert]
    exact quotient_derivative_invertible k τ Y c H
  let G:=smooth.implicitFunction (by norm_num) inv
  have E:f p=0:=Z
  refine ⟨G,smooth.implicitFunction_apply_self (by norm_num) inv,
    smooth.contDiffAt_implicitFunction (by norm_num) inv,?_,?_⟩
  · filter_upwards [smooth.eventually_apply_implicitFunction (by norm_num) inv] with y h
    exact h.trans E
  · filter_upwards [smooth.eventually_apply_eq_iff_implicitFunction (by norm_num) inv] with q h
    change quotientRows k τ q.1 q.2=f p↔G q.1=q.2 at h
    rw [E] at h
    exact h

#print axioms zero_quotient_recovers_original
#print axioms actual_quotient_local_implicit_branch
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
