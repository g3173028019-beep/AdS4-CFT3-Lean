import AdS4CFT3.D4VacuumSeparatedIntegrability

/-! # Removing orbit velocities along unrestricted differentiable vacuum curves

A time-dependent compact biunitary gauge rotation adds its infinitesimal
orbit vector to the derivative of any vacuum path. Entrywise differentiability
at t=0 suffices; no differentiability on an interval, analytic gauge fixing,
or smooth choice of a diagonalizing basis is assumed. The inverse rotation
subtracts the same orbit velocity. -/
noncomputable section
namespace AdS4CFT3.D4MixedTimeDependentGauge
open Matrix Filter Topology
open scoped Matrix.Norms.Operator
open ABJM (UN ColorMatrix normalizedPotential)
open D4VacuumMatterVariation (Field)
open D4VacuumEnhancedVelocity (rot rotating compact entry_derivative)
open D4VacuumBiunitaryHessian (transform)
open D4VacuumSeparatedOrbitTangent (act)
open D4VacuumTangentCone (IsVelocity HasVelocity)
def vel {n:ℕ} (f:ℝ→ColorMatrix n) (A:ColorMatrix n):Prop :=
  ∀ i j,HasDerivAt (fun t=>f t i j) (A i j) 0
theorem product {n:ℕ} {f g:ℝ→ColorMatrix n} {A B:ColorMatrix n} (df:vel f A) (dg:vel g B) :
    vel (fun t=>f t*g t) (A*g 0+f 0*B) := by
  intro i j
  simp only [Matrix.mul_apply,Matrix.add_apply,←Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun k _=>(df i k).mul (dg k j))
theorem left_rot {n:ℕ} (K:ColorMatrix n):vel (rot K) K :=
  fun _ _=>entry_derivative (rotating K) _ _
def move {n:ℕ} (L R:ColorMatrix n) (f:ℝ→Field n) (t:ℝ):Field n:=fun a=>
  rot L t*f t a*rot (-R) t
theorem initial {n:ℕ} (L R:ColorMatrix n) (f:ℝ→Field n) : move L R f 0=f 0 := by
  funext a;simp [move,rot]
theorem unitary {n:ℕ} {L R:ColorMatrix n} (l:star L= -L) (r:star R= -R)
    (f:ℝ→Field n) (t:ℝ) : ∃p:UN n×UN n,move L R f t=transform p (f t) := by
  let U:UN n:=⟨_,compact l t⟩
  let V:UN n:=⟨_,compact (K:=-R) (by simp [r]) t⟩
  refine ⟨(U,star V),?_⟩;funext a
  change rot L t*f t a*rot (-R) t=U.val*f t a*star (star V.val)
  rw [star_star]
theorem velocity {n:ℕ} (L R:ColorMatrix n) {f:ℝ→Field n} {Z:Field n} (h:HasVelocity f Z) :
    HasVelocity (move L R f) (Z+act L R (f 0)) := by
  intro a
  have d:vel (fun t=>f t a) (Z a):=h a
  have e:=product (product (left_rot L) d) (left_rot (-R))
  change vel (fun t=>rot L t*f t a*rot (-R) t) _
  convert e using 1
  simp [rot,act,sub_eq_add_neg,add_comm,add_assoc,add_left_comm]
theorem add_orbit {n:ℕ} {Y Z:Field n} {L R:ColorMatrix n} (l:star L= -L) (r:star R= -R)
    (h:IsVelocity Y Z) : IsVelocity Y (Z+act L R Y) := by
  obtain ⟨f,f0,df,ev⟩:=h
  refine ⟨move L R f,(initial ..).trans f0,?_,?_⟩
  · simpa only [f0] using velocity L R df
  · filter_upwards [ev] with t e;obtain ⟨p,u⟩:=unitary l r f t
    rw [u,D4VacuumBiunitaryHessian.action_invariant,e]
theorem negate {n:ℕ} (L R:ColorMatrix n) (Y:Field n) : act (-L) (-R) Y= -act L R Y := by
  funext a;simp [act];abel
theorem add_iff {n:ℕ} (Y Z:Field n) {L R:ColorMatrix n} (l:star L= -L) (r:star R= -R) :
    IsVelocity Y (Z+act L R Y) ↔ IsVelocity Y Z := by
  refine ⟨?_,add_orbit l r⟩;intro h
  have q:=add_orbit (L:=-L) (R:=-R) (by simp [l]) (by simp [r]) h
  simpa only [negate,add_neg_cancel_right] using q
theorem sub_iff {n:ℕ} (Y Z:Field n) {L R:ColorMatrix n} (l:star L= -L) (r:star R= -R) :
    IsVelocity Y (Z-act L R Y) ↔ IsVelocity Y Z := by
  simpa only [negate,sub_eq_add_neg] using add_iff Y Z (L:=-L) (R:=-R) (by simp [l]) (by simp [r])

end AdS4CFT3.D4MixedTimeDependentGauge
#print axioms AdS4CFT3.D4MixedTimeDependentGauge.sub_iff
