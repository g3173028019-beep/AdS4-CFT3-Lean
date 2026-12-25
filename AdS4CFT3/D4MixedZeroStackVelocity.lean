import AdS4CFT3.D4MixedZeroStackPolynomial
import AdS4CFT3.D4MixedTimeDependentGauge

/-! # The cubic empty-stack obstruction along completely unrestricted curves

The two dynamical spectral filters vary with the field. Their first
derivatives need *not* vanish: they disappear from the derivative of the
filtered field because the reference field is annihilated on both sides.
The surviving velocity is P₀ Z P₀. The already-proven tangent cone at the
zero vacuum then forces all cubic brackets of this compression to vanish.
This argument needs only a first derivative at one time, not a differentiable
choice of instantaneous brane eigenvectors or a twice differentiable path. -/
noncomputable section
namespace AdS4CFT3.D4MixedZeroStackVelocity
open Matrix Filter Topology
open ABJM (ColorMatrix normalizedPotential)
open D4VacuumMatterVariation (Field)
open D4VacuumColorBlocks (diagonalField)
open D4CollectiveCSDiagonalVacua (V)
open D4VacuumTangentCone (IsVelocity HasVelocity)
open D4MixedZeroStackPolynomial (polynomial filtered left right roots zeroProjector)
open D4MixedTimeDependentGauge (vel)
def Jet {n:ℕ} (f:ℝ→ColorMatrix n):Prop:=∃A,vel f A
theorem constant {n:ℕ} (A:ColorMatrix n):Jet (fun _=>A) := ⟨0,fun _ _=>hasDerivAt_const 0 _⟩
theorem add {n:ℕ} {f g:ℝ→ColorMatrix n} (x:Jet f) (y:Jet g):Jet (fun t=>f t+g t) := by
  obtain ⟨A,d⟩:=x;obtain ⟨B,b⟩:=y
  exact ⟨A+B,fun i j=>(d i j).add (b i j)⟩
theorem sub {n:ℕ} {f g:ℝ→ColorMatrix n} (x:Jet f) (y:Jet g):Jet (fun t=>f t-g t) := by
  obtain ⟨A,d⟩:=x;obtain ⟨B,b⟩:=y
  exact ⟨A-B,fun i j=>(d i j).sub (b i j)⟩
theorem mul {n:ℕ} {f g:ℝ→ColorMatrix n} (x:Jet f) (y:Jet g):Jet (fun t=>f t*g t) := by
  obtain ⟨A,d⟩:=x;obtain ⟨B,b⟩:=y;exact ⟨_,D4MixedTimeDependentGauge.product d b⟩
theorem adj {n:ℕ} {f:ℝ→ColorMatrix n} (x:Jet f):Jet (fun t=>star (f t)) := by
  obtain ⟨A,d⟩:=x
  exact ⟨star A,fun i j=>Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (d j i)⟩
theorem scal {n:ℕ} (c:ℂ) {f:ℝ→ColorMatrix n} (x:Jet f):Jet (fun t=>c • f t) := by
  obtain ⟨A,d⟩:=x;exact ⟨c • A,fun i j=>(d i j).const_mul c⟩
theorem finite_sum {n:ℕ} {ι:Type*} [Fintype ι] (f:ι→ℝ→ColorMatrix n) (x:∀a,Jet (f a)) :
    Jet (fun t=>∑a,f a t) := by
  choose A d using x;refine ⟨∑a,A a,?_⟩;intro i j
  simp only [Matrix.sum_apply];exact HasDerivAt.fun_sum fun a _=>d a i j
theorem left_jet {n:ℕ} {f:ℝ→Field n} {Z:Field n} (h:HasVelocity f Z):Jet (fun t=>left (f t)) :=
  finite_sum _ fun a=>mul (x:=⟨Z a,h a⟩) (adj (x:=⟨Z a,h a⟩))
theorem right_jet {n:ℕ} {f:ℝ→Field n} {Z:Field n} (h:HasVelocity f Z):Jet (fun t=>right (f t)) :=
  finite_sum _ fun a=>mul (adj (x:=⟨Z a,h a⟩)) (y:=⟨Z a,h a⟩)
theorem polynomial_jet {n:ℕ} {H:ℝ→ColorMatrix n} (h:Jet H) (zs:List ℂ) :
    Jet (fun t=>polynomial (H t) zs) := by
  induction zs with
  | nil=>exact constant 1
  | cons z zs ih=>
    by_cases e:z=0
    · simpa only [polynomial,if_pos e] using ih
    · simp only [polynomial,if_neg e];exact mul (sub (constant 1) (scal _ h)) ih

def emptyVelocity {n:ℕ} (v:Fin n→V) (Z:Field n):Field n:=fun a=>zeroProjector v*Z a*zeroProjector v
theorem derivative {n:ℕ} (v:Fin n→V) {f:ℝ→Field n} {Z:Field n}
    (f0:f 0=diagonalField v) (h:HasVelocity f Z) :
    HasVelocity (fun t=>filtered (roots v) (f t)) (emptyVelocity v Z) := by
  let L:=fun t=>polynomial (left (f t)) (roots v)
  let R:=fun t=>polynomial (right (f t)) (roots v)
  obtain ⟨A,d⟩:Jet L:=polynomial_jet (left_jet h) _
  obtain ⟨B,b⟩:Jet R:=polynomial_jet (right_jet h) _
  have l0:L 0=zeroProjector v:=by simp only [L,f0,D4MixedZeroStackPolynomial.left_diag,D4MixedZeroStackPolynomial.projector_at]
  have r0:R 0=zeroProjector v:=by simp only [R,f0,D4MixedZeroStackPolynomial.right_diag,D4MixedZeroStackPolynomial.projector_at]
  intro a;have ht:vel (fun t=>f t a) (Z a):=h a
  have m:=D4MixedTimeDependentGauge.product (D4MixedTimeDependentGauge.product d ht) b
  change vel (fun t=>L t*f t a*R t) (zeroProjector v*Z a*zeroProjector v)
  have eq: (A*f 0 a+L 0*Z a)*R 0+(L 0*f 0 a)*B=zeroProjector v*Z a*zeroProjector v:=by
    rw [f0,l0,r0,add_mul,mul_assoc A,(D4MixedZeroStackPolynomial.annihilates v a).1,
      (D4MixedZeroStackPolynomial.annihilates v a).2];simp
  simpa only [eq] using m
theorem origin_curve {n:ℕ} (v:Fin n→V) {Z:Field n} (path:IsVelocity (diagonalField v) Z) :
    IsVelocity 0 (emptyVelocity v Z) := by
  obtain ⟨f,start,vel,vac⟩:=path
  refine ⟨fun t=>filtered (roots v) (f t),?_,derivative v start vel,vac.mono fun _=>D4MixedZeroStackPolynomial.vacuum _⟩
  simp only [start,D4MixedZeroStackPolynomial.initial]
theorem cubic_necessary {n:ℕ} (v:Fin n→V) {Z:Field n} (path:IsVelocity (diagonalField v) Z) :
    normalizedPotential (emptyVelocity v Z)=0 := (D4VacuumTangentCone.at_origin _).mp (origin_curve v path)

end AdS4CFT3.D4MixedZeroStackVelocity
#print axioms AdS4CFT3.D4MixedZeroStackVelocity.cubic_necessary
