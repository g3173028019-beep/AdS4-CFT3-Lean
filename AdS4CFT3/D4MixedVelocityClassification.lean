import AdS4CFT3.D4MixedLayoutSlice
import AdS4CFT3.D4MixedZeroStackVelocity

/-! # Exact unrestricted velocity cone at an arbitrary mixed ABJM stack layout

In a phase-normalized biunitary frame, a perturbation is the velocity of
a differentiable vacuum curve iff (1) its scalar Hessian is null on all
off-stack modes, (2) every occupied stack satisfies its quadratic
three-bracket equations, and (3) the *entire* empty stack satisfies the
ordinary cubic vacuum equations. Conditions (2) and (3) concern full
noncommuting matrices of the cluster rank, not individual color entries.
The iff is for unconstrained paths and arbitrary cross-stack velocities. -/
noncomputable section
namespace AdS4CFT3.D4MixedVelocityClassification
open ABJM (normalizedPotential)
open D4VacuumMatterVariation (Field quadratic)
open D4VacuumColorBlocks (diagonalField)
open D4VacuumTangentCone (IsVelocity)
open D4CollectiveCSDiagonalVacua (V)
open D4MixedBlockLayout (Layout Fields assemble restrictField)
open D4MixedLayoutSlice (Distinct positions background LocalTests)
open D4MixedZeroStackVelocity (emptyVelocity)
theorem empty_entry {n:ℕ} (v:Fin n→V) (Z:Field n) (a:Fin 4) (i j:Fin n) :
    emptyVelocity v Z a i j=if v i=0 ∧ v j=0 then Z a i j else 0 := by
  by_cases h:v i=0 <;> by_cases q:v j=0 <;>
    simp [emptyVelocity,D4MixedZeroStackPolynomial.zeroProjector,Matrix.mul_diagonal,Matrix.diagonal_mul,h,q]
def empties {n:ℕ} (P:Layout n) (a:Fin P.count→V) (Z:Field n):Fields P:=
  fun c=>if a c=0 then restrictField P Z c else 0
theorem unique_zero {n:ℕ} (P:Layout n) {a:Fin P.count→V} (d:Distinct P a) {i j:Fin P.count}
    (e:a i=0) (f:a j=0) : i=j := by
  by_contra ne
  exact d i j ne (by rw [e,f,D4MixedOrbitSlice.gap_self])
theorem full_compression {n:ℕ} (P:Layout n) {a:Fin P.count→V} (sep:Distinct P a) (Z:Field n) :
    emptyVelocity (positions P a) Z=assemble P (empties P a Z) := by
  funext b;ext i j;obtain ⟨⟨c,i⟩,rfl⟩:=P.index.surjective i;obtain ⟨⟨d,j⟩,rfl⟩:=P.index.surjective j
  rw [empty_entry,D4MixedLayoutSlice.slot,D4MixedLayoutSlice.slot]
  by_cases same:c=d
  · subst d;by_cases zero:a c=0
    · simp only [assemble,D4MixedBlockLayout.inner,empties,zero,if_pos,and_self];rfl
    · simp only [assemble,D4MixedBlockLayout.inner,empties,zero,if_false,Pi.zero_apply,Matrix.zero_apply,and_self]
  · rw [assemble,D4MixedBlockLayout.outer P _ same,if_neg]
    exact fun ⟨x,y⟩=>same (unique_zero P sep x y)
theorem empty_necessity {n:ℕ} (P:Layout n) {a:Fin P.count→V} (sep:Distinct P a) (Z:Field n)
    (h:IsVelocity (background P a) Z) (c:Fin P.count) (zero:a c=0) :
    normalizedPotential (restrictField P Z c)=0 := by
  rw [D4MixedLayoutSlice.diagonal] at h
  have u:=D4MixedZeroStackVelocity.cubic_necessary (positions P a) h
  rw [full_compression P sep] at u
  simpa only [empties,if_pos zero] using (D4MixedBlockLayout.vacuum P _).mp u c
theorem cone {n:ℕ} (P:Layout n) {a:Fin P.count→V} (sep:Distinct P a) (Z:Field n) :
    IsVelocity (background P a) Z ↔ quadratic (background P a) Z=0 ∧ LocalTests P a Z := by
  refine ⟨?_,fun ⟨q,h⟩=>D4MixedLayoutSlice.sufficient P sep Z q h⟩
  intro h
  obtain ⟨q,sec⟩:=D4MixedLayoutSlice.occupied_necessity P sep Z h
  refine ⟨q,?_⟩;intro c
  by_cases zero:a c=0
  · rw [if_pos zero];exact empty_necessity P sep Z h c zero
  · rw [if_neg zero];exact sec c
theorem hessian_cone {n:ℕ} (P:Layout n) {a:Fin P.count→V} (sep:Distinct P a) (Z:Field n) :
    IsVelocity (background P a) Z ↔
      deriv (deriv (D4VacuumActualHessian.path (background P a) Z)) 0=0 ∧ LocalTests P a Z := by
  have vac:normalizedPotential (background P a)=0:=by rw [D4MixedLayoutSlice.diagonal];apply ABJM.diagonal_vacuum
  rw [cone P sep,(D4VacuumActualHessian.actual vac Z).2,mul_eq_zero]
  norm_num

end AdS4CFT3.D4MixedVelocityClassification
#print axioms AdS4CFT3.D4MixedVelocityClassification.hessian_cone
