import AdS4CFT3.D4VacuumFinitePotential

/-! # What quadratic null directions of the ABJM potential mean

The exact cubic bracket separates second, fourth and sixth leading
orders. In particular a zero Hessian is *not* sufficient for an
actual modulus at coincident colors. A straight ray is an exact
vacuum ray precisely when every remaining bracket coefficient
vanishes. The criterion uses both +t and -t and therefore cannot
mistake a cancellation at one endpoint for an exact ray. -/
noncomputable section
namespace AdS4CFT3.D4VacuumFlatDirectionOrders
open ABJM (normalizedPotential)
open D4VacuumMatterVariation (Field Tensor raw tangent project size quadratic)
open D4CollectiveCSDiagonalVacua (V aligned)
open D4VacuumColorBlocks (diagonalField block)

def secondTensor {n : ℕ} (Y Z : Field n) := project n (tangent Z Y)
def cubicTensor {n : ℕ} (Z : Field n) := project n (raw Z)
def quartic {n : ℕ} (Y Z : Field n) := size (secondTensor Y Z)
def FlatBackground {n : ℕ} (Y : Field n) : Prop := ∀ Z,tangent Y Z=0

theorem quartic_zero {n : ℕ} (Y Z : Field n) : quartic Y Z=0 ↔ tangent Z Y=0 := by
  rw [quartic,secondTensor,D4VacuumMatterVariation.size_zero,D4VacuumMatterVariation.projected_zero]

theorem cubic_free {n : ℕ} (Z : Field n) : size (cubicTensor Z)=normalizedPotential Z := rfl

theorem fourth_factorization {n : ℕ} {Y Z : Field n} (vac : normalizedPotential Y=0)
    (null : quadratic Y Z=0) (t : ℝ) :
    normalizedPotential (Y+t • Z)=t^4*size (secondTensor Y Z+t • cubicTensor Z) := by
  have E:project n (tangent Y Z)=0:=by rw [(D4VacuumMatterVariation.quadratic_zero ..).mp null,map_zero]
  rw [D4VacuumMatterVariation.vacuum_factorization vac,E,zero_add]
  have S:t • project n (tangent Z Y)+t^2 • project n (raw Z)=t • (secondTensor Y Z+t • cubicTensor Z):=by
    simp only [secondTensor,cubicTensor,smul_add,smul_smul,pow_two]
  rw [S,D4VacuumMatterVariation.size_smul];ring

theorem sixth_exact {n : ℕ} {Y Z : Field n} (vac : normalizedPotential Y=0)
    (null : quadratic Y Z=0) (fourth : quartic Y Z=0) (t : ℝ) :
    normalizedPotential (Y+t • Z)=t^6*normalizedPotential Z := by
  have E:secondTensor Y Z=0:=(D4VacuumMatterVariation.size_zero _).mp fourth
  rw [fourth_factorization vac null,E,zero_add,D4VacuumMatterVariation.size_smul,cubic_free];ring

theorem same_phase_flat {n : ℕ} (v : Fin n→V) (h : ∀ i j,aligned (v i) (v j)) :
    FlatBackground (diagonalField v) := by
  intro Z;funext b c d;ext i j
  change tangent (diagonalField v) Z b c d i j=0
  rw [D4VacuumColorBlocks.upper,D4VacuumHorizontalSplit.enhanced_top (h i j)];rfl

def central {n : ℕ} (a : V) : Field n := diagonalField fun _=>a

theorem central_flat {n : ℕ} (a : V) : FlatBackground (central (n:=n) a) :=
  same_phase_flat _ fun _ _=>⟨1,by simp,by simp⟩

theorem central_vac {n : ℕ} (a : V) : normalizedPotential (central (n:=n) a)=0 :=
  ABJM.diagonal_vacuum _

theorem zero_raw {n : ℕ} : raw (0:Field n)=0 := by
  funext b c d;simp [raw,ABJM.threeBracket]

theorem zero_tangent_left {n : ℕ} (Z : Field n) : tangent 0 Z=0 := by
  funext b c d;simp [tangent,ABJM.threeBracket]

theorem zero_tangent_right {n : ℕ} (Z : Field n) : tangent Z 0=0 := by
  funext b c d;simp [tangent,ABJM.threeBracket]

theorem raw_homogeneous {n : ℕ} (Z : Field n) (t : ℝ) : raw (t • Z)=t^3 • raw Z := by
  simpa [zero_raw,zero_tangent_left,zero_tangent_right] using D4VacuumMatterVariation.cubic (0:Field n) Z t

theorem sextic_homogeneous {n : ℕ} (Z : Field n) (t : ℝ) :
    normalizedPotential (t • Z)=t^6*normalizedPotential Z := by
  rw [D4VacuumMatterVariation.actual_potential,raw_homogeneous,map_smul,D4VacuumMatterVariation.size_smul,
    ← D4VacuumMatterVariation.actual_potential];ring

/-- Quadratic nulls define an entire affine vacuum ray iff the
quartic obstruction and the sextic directional potential both
vanish. Checking two opposite unit displacements suffices. -/
theorem test_opposites {n : ℕ} {Y Z : Field n} (vac : normalizedPotential Y=0)
    (null : quadratic Y Z=0) :
    (normalizedPotential (Y+(1:ℝ) • Z)=0 ∧ normalizedPotential (Y+(-1:ℝ) • Z)=0) ↔
      quartic Y Z=0 ∧ normalizedPotential Z=0 := by
  rw [fourth_factorization vac null,fourth_factorization vac null]
  rw [show (1:ℝ)^4=1 by norm_num,show (-1:ℝ)^4=1 by norm_num,one_mul,one_mul,
    one_smul,neg_one_smul,D4VacuumMatterVariation.size_zero,D4VacuumMatterVariation.size_zero]
  constructor
  · rintro ⟨p,m⟩
    have A:secondTensor Y Z=0:=by
      funext b c d;ext i j
      have ep:=congrArg (fun T:Tensor n=>T b c d i j) p
      have em:=congrArg (fun T:Tensor n=>T b c d i j) m
      change secondTensor Y Z b c d i j+cubicTensor Z b c d i j=0 at ep
      change secondTensor Y Z b c d i j+-cubicTensor Z b c d i j=0 at em
      change secondTensor Y Z b c d i j=0
      linear_combination ep/2+em/2
    rw [A,zero_add] at p
    exact ⟨(D4VacuumMatterVariation.size_zero _).mpr A,(D4VacuumMatterVariation.size_zero _).mpr p⟩
  · rintro ⟨p,q⟩
    have A:secondTensor Y Z=0:=(D4VacuumMatterVariation.size_zero _).mp p
    have B:cubicTensor Z=0:=(D4VacuumMatterVariation.size_zero _).mp q
    simp [A,B]

theorem exact_ray {n : ℕ} {Y Z : Field n} (vac : normalizedPotential Y=0)
    (null : quadratic Y Z=0) :
    (∀ t:ℝ,normalizedPotential (Y+t • Z)=0) ↔ quartic Y Z=0 ∧ normalizedPotential Z=0 := by
  constructor
  · intro E;exact (test_opposites vac null).mp ⟨E 1,E (-1)⟩
  · rintro ⟨f,s⟩ t;rw [sixth_exact vac null f,s,mul_zero]

end AdS4CFT3.D4VacuumFlatDirectionOrders
#print axioms AdS4CFT3.D4VacuumFlatDirectionOrders.fourth_factorization
#print axioms AdS4CFT3.D4VacuumFlatDirectionOrders.exact_ray
