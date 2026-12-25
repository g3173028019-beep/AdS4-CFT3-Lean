import AdS4CFT3.D4CollectiveCSFrame
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Noether pairing and the unbroken gauge algebra at a scalar background

The fixed-background four-flavor calculation need not be extrapolated
to a singular or diagonal ABJM vacuum. At *any* scalar configuration
the annihilator of all bosonic Gauss momenta is exactly the
infinitesimal stabilizer of that configuration. The theorem is the
pointwise kinetic Noether identity with a faithful test in the color
entries; it is valid at vanishing fields, rank jumps and enhanced
stabilizers as well as the full frame. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveCSNoether
open Matrix
open scoped ComplexOrder
open D4CollectiveSupercurrentColor (Color)
open D4CollectiveCSColorSource (left right leftTotal rightTotal)
open D4CollectiveCSFrame (skew)
open D4CollectiveCurvatureWard (act)

/-- Opposite CS levels account for the minus between the two
density pairings. Complex trace is real on the indicated inputs;
the complex identity avoids a normalization convention for Re. -/
def test (L R P Q : Color) := (L*P).trace-(R*Q).trace
def kinetic (D A : Color) := (D.conjTranspose*A).trace

theorem dagger_kinetic (D A : Color) :
    star (kinetic D A)=kinetic A D := by
  simp [kinetic,← Matrix.trace_conjTranspose]

theorem noether {L R : Color} (l : skew L) (r : skew R) (Y D : Color) :
    test L R (left Y D) (right Y D)=kinetic D (act L R Y)+star (kinetic D (act L R Y)) := by
  change L.conjTranspose= -L at l
  change R.conjTranspose= -R at r
  rw [dagger_kinetic]
  simp only [test,left,right,act,kinetic,Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub,
    Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,l,r,Matrix.neg_mul,Matrix.mul_neg,
    Matrix.trace_neg]
  have a:=Matrix.trace_mul_cycle' L Y D.conjTranspose
  have b:=Matrix.trace_mul_cycle' L D Y.conjTranspose
  have c:=Matrix.trace_mul_cycle' D.conjTranspose Y R
  simp only [Matrix.mul_assoc]
  linear_combination a-b+c

variable {ι : Type*} [Fintype ι]
theorem summed_test (L R : Color) (Y D : ι→Color) :
    test L R (leftTotal Y D) (rightTotal Y D)=∑ i,test L R (left (Y i) (D i)) (right (Y i) (D i)) := by
  simp [test,leftTotal,rightTotal,Finset.mul_sum,Matrix.trace_sum,Finset.sum_sub_distrib]

theorem noether_total {L R : Color} (l : skew L) (r : skew R) (Y D : ι→Color) :
    test L R (leftTotal Y D) (rightTotal Y D)=
      ∑ i,(kinetic (D i) (act L R (Y i))+star (kinetic (D i) (act L R (Y i)))) := by
  rw [summed_test];apply Finset.sum_congr rfl
  intro i _;exact noether l r _ _

theorem pairing_test (A : Color) : kinetic A A+star (kinetic A A)=0 ↔ A=0 := by
  rw [dagger_kinetic]
  constructor
  · intro h
    apply (Matrix.trace_conjTranspose_mul_self_eq_zero_iff (A:=A)).mp
    change kinetic A A=0
    linear_combination h/2
  · rintro rfl;simp [kinetic]

def unbroken (Y : ι→Color) (L R : Color) := ∀ i,L*Y i=Y i*R
def annihilator (Y : ι→Color) (L R : Color) :=
  ∀ D : ι→Color,test L R (leftTotal Y D) (rightTotal Y D)=0

/-- No hidden color component of the derivative fields is needed:
a single excited flavor, with derivative equal to the orbit tangent,
detects every generator not fixing Y. -/
theorem annihilator_iff {L R : Color} (l : skew L) (r : skew R) (Y : ι→Color) :
    annihilator Y L R ↔ unbroken Y L R := by
  classical
  constructor
  · intro h i
    let A:=act L R (Y i)
    have q:=h (fun j=>if j=i then A else 0)
    rw [noether_total l r] at q
    have e:(∑ j,(kinetic (if j=i then A else 0) (act L R (Y j))+
      star (kinetic (if j=i then A else 0) (act L R (Y j)))))=kinetic A A+star (kinetic A A) := by
      rw [Finset.sum_eq_single i]
      · simp [A]
      · intro b _ neq;simp [neq,kinetic]
      · simp
    rw [e] at q;exact sub_eq_zero.mp ((pairing_test A).mp q)
  · intro h D;rw [noether_total l r]
    apply Finset.sum_eq_zero;intro i _
    simp [act,h i,kinetic]

/-- A witness can require just one flavor even when the background
has a gauge stabilizer. The equality as an independently determined
Noether trace is stronger than a dimension argument. -/
theorem detects_broken {L R : Color} (l : skew L) (r : skew R) {Y : ι→Color}
    (h : ¬unbroken Y L R) :
    ∃ D : ι→Color,test L R (leftTotal Y D) (rightTotal Y D)≠0 := by
  have ne:¬ annihilator Y L R:=fun z=>h ((annihilator_iff l r Y).mp z)
  exact Classical.not_forall.mp ne

theorem zero_vacuum (L R : Color) : annihilator (fun _ : ι=>(0:Color)) L R := by
  intro D;simp [test,leftTotal,rightTotal,left,right]

end AdS4CFT3.D4CollectiveCSNoether
#print axioms AdS4CFT3.D4CollectiveCSNoether.noether_total
#print axioms AdS4CFT3.D4CollectiveCSNoether.annihilator_iff
