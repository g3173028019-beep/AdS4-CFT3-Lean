import AdS4CFT3.D4VacuumSeparatedOrbitTangent
import AdS4CFT3.D4VacuumEnhancedVelocity

/-! # The actual differentiable cone at every separated finite-N vacuum

Integrate the reconstructed simultaneous color generators by two
compact unitary exponentials and move all N diagonal eigenvalues
along arbitrary independent lines. Thus on separated spectra the
quadratic-null criterion is not just necessary; it is sufficient
for actual differentiable vacuum paths. Only *one* compact gauge
transformation acts on all flavors at each time. The theorem also
covers projectively aligned but radially separated branes. -/
noncomputable section
namespace AdS4CFT3.D4VacuumSeparatedIntegrability
set_option backward.isDefEq.respectTransparency false
open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.Operator
open ABJM (ColorMatrix UN normalizedPotential)
open D4CollectiveCSDiagonalVacua (V)
open D4VacuumMatterVariation (Field quadratic)
open D4VacuumColorBlocks (diagonalField)
open D4VacuumTangentCone (IsVelocity HasVelocity)
open D4VacuumEnhancedVelocity (rot compact rotating entry_derivative)
open D4VacuumSeparatedOrbitTangent (act Separated)
open D4VacuumBiunitaryHessian (transform)

def innerField {n : ℕ} (v z:Fin n→V) (t:ℝ) : Field n :=diagonalField v+t • diagonalField z
def curve {n : ℕ} (v z:Fin n→V) (L R:ColorMatrix n) (t:ℝ) : Field n :=
  fun a=>rot L t*innerField v z t a*rot (-R) t

theorem moving_diag {n : ℕ} (v z:Fin n→V) (t:ℝ) :
    innerField v z t=diagonalField (v+t • z) := by
  funext a;ext i j
  by_cases h:i=j <;> simp [innerField,diagonalField,Matrix.diagonal_apply,h]

theorem unitary_path {n : ℕ} (v z:Fin n→V) {L R:ColorMatrix n} (l:star L= -L) (r:star R= -R) (t:ℝ) :
    ∃ p:UN n × UN n,curve v z L R t=transform p (diagonalField (v+t • z)) := by
  let U:UN n:=⟨_,compact l t⟩
  let W:UN n:=⟨_,compact (K:=-R) (by simp [r]) t⟩
  refine ⟨(U,star W),?_⟩
  rw [← moving_diag]
  funext a
  change rot L t*innerField v z t a*rot (-R) t=U.val*innerField v z t a*star (star W.val)
  rw [star_star]

theorem start {n : ℕ} (v z:Fin n→V) (L R:ColorMatrix n) : curve v z L R 0=diagonalField v := by
  funext a;simp [curve,innerField,rot]

theorem vac {n : ℕ} (v z:Fin n→V) {L R:ColorMatrix n} (l:star L= -L) (r:star R= -R) (t:ℝ) :
    normalizedPotential (curve v z L R t)=0 := by
  obtain ⟨p,e⟩:=unitary_path v z l r t
  rw [e,D4VacuumBiunitaryHessian.action_invariant];exact ABJM.diagonal_vacuum _

theorem velocity {n : ℕ} (v z:Fin n→V) (L R:ColorMatrix n) :
    HasVelocity (curve v z L R) (diagonalField z+act L R (diagonalField v)) := by
  intro a i j
  have m:HasDerivAt (fun t:ℝ=>diagonalField v a+t • diagonalField z a) (diagonalField z a) 0:=by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (diagonalField z a)).const_add (diagonalField v a)
  have e:=((rotating L).mul m).mul (rotating (-R))
  have eq:L*diagonalField v a+diagonalField z a+diagonalField v a*(-R)=
      diagonalField z a+act L R (diagonalField v) a:=by simp [act];abel
  apply entry_derivative (f:=fun t=>curve v z L R t a)
  simpa [curve,rot,innerField,Pi.mul_def,eq,act,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using e

theorem complete {n : ℕ} {v:Fin n→V} (s:Separated v) (Z:Field n) :
    IsVelocity (diagonalField v) Z ↔ quadratic (diagonalField v) Z=0 := by
  constructor
  · exact D4VacuumSeparatedOrbitTangent.necessary (ABJM.diagonal_vacuum v)
  · intro h
    obtain ⟨L,R,z,l,r,_,_,e⟩:=D4VacuumSeparatedOrbitTangent.decompose s h
    refine ⟨curve v z L R,start _ _ _ _,?_,Filter.Eventually.of_forall (vac v z l r)⟩
    rw [e];exact velocity _ _ _ _

/-- The diagonal entries and the zero-diagonal compact orbit legs
can be read directly from a quadratic null, independently of
singular flavor minors. -/
theorem recover_real_curve {n : ℕ} {v:Fin n→V} (s:Separated v) {Z:Field n}
    (h:quadratic (diagonalField v) Z=0) :
    ∃ L R:ColorMatrix n,star L= -L ∧ star R= -R ∧
      HasVelocity (curve v (fun i a=>Z a i i) L R) Z ∧
      ∀ t:ℝ,normalizedPotential (curve v (fun i a=>Z a i i) L R t)=0 := by
  obtain ⟨L,R,z,l,r,_,p,e⟩:=D4VacuumSeparatedOrbitTangent.decompose s h
  refine ⟨L,R,l,r,?_,vac v _ l r⟩
  rw [← p]
  exact e ▸ velocity v z L R

end AdS4CFT3.D4VacuumSeparatedIntegrability
#print axioms AdS4CFT3.D4VacuumSeparatedIntegrability.complete
