import AdS4CFT3.D4CollectiveCharacter

/-! # A center-charge test for the bulk/ABJM descendant dictionary

The numerical equality between even and odd collective ranks does not
make the two SU(4) actions equivalent. The central element iI fixes
the projective hyperplane; its action on the hyperplane itself is i,
and on the internal Goldstino bivector it is −1. The charge-N
prequantum line contributes i^N. We compute the resulting selection
rule also from the *signed*, effective twists of each actual sector;
in particular a negative residual twist cannot be handled by natural
subtraction. The resulting obstruction rules out any center-equivariant
even/odd identification. This checks a necessary flavor label for a
boundary descendant match; it does not construct the ABJM operators.
-/
noncomputable section
namespace AdS4CFT3.D4CollectiveCenter
open DibaryonSections (NZ C4)
open D4GoldstinoLevels (sections)
open D4CollectiveCharacter (even odd)
open Complex (I)

abbrev Four := Matrix (Fin 4) (Fin 4) ℂ

def central (z : ℂ) : Four := z • (1:Four)

theorem commutes (z : ℂ) (a : Four) : central z*a=a*central z := by
  simp [central,Matrix.smul_mul,Matrix.mul_smul]

theorem det_one : (central I).det=1 := by
  simp [central,Matrix.det_smul,Complex.I_pow_four]

theorem unitary : (central I).conjTranspose*central I=1 := by
  simp [central,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,Complex.star_def,Complex.conj_I,Complex.I_mul_I]

theorem action_vector (z : ℂ) (v : C4) : (central z).mulVec v=z • v := by
  simp [central,Matrix.smul_mulVec]

def scale (z : ℂ) (hz : z≠0) (f : NZ) : NZ := ⟨z • f.1,smul_ne_zero hz f.2⟩

theorem section_action {t : ℤ} (p : sections t) (z : ℂ) (hz : z≠0) (f : NZ) :
    p.1 (scale z hz f)=z^t*p.1 f := by
  rcases p.2 with ⟨g,h,eq⟩
  rw [←eq,←eq]
  exact h.2 z f.1 hz f.2

/-- z sends e_i∧e_j to z² e_i∧e_j. The numerical matrix in the
moving trivector chart is the actual second exterior power. -/
theorem creator_weight (z : ℂ) :
    D4CollectiveTransitionCore.cof (z • (1 : D4CollectiveTransitionCore.M))=
      z^2 • (1 : D4CollectiveTransitionCore.M) := by
  rw [D4CollectiveTransitionCore.cof_scalar,D4CollectiveTransitionCore.cof_id]

theorem creator_at_center :
    D4CollectiveTransitionCore.cof (I • (1 : D4CollectiveTransitionCore.M))=
      -(1 : D4CollectiveTransitionCore.M) := by
  rw [creator_weight,Complex.I_sq,neg_one_smul]

/-- Independent chart realizations. In occupation four both pieces
have the same shift and ambient tensor weight; the two weights of
each external doublet have the same flavor action. -/
inductive Piece where
  | vacuum | one | twoTriplet | twoSinglet | threeLine | threeMixed
  | four | five | filled
deriving DecidableEq, Fintype

def occupation : Piece → ℕ
  | .vacuum => 0 | .one => 1 | .twoTriplet | .twoSinglet => 2
  | .threeLine | .threeMixed => 3 | .four => 4 | .five => 5 | .filled => 6

def shift : Piece → ℤ
  | .vacuum | .one | .twoSinglet => 0
  | .twoTriplet | .threeMixed => 1
  | .threeLine | .four => 2
  | .five => 3 | .filled => 4

/-- Ambient primal tensor ranks (using the volume identification for
the double forms). z and z⁻³ agree on the SU(4) center. -/
def tensorWeight : Piece → ℤ
  | .vacuum | .threeLine | .filled => 0
  | .one | .four => 2
  | .twoTriplet | .five => 1
  | .twoSinglet => 4
  | .threeMixed => 3

def transform {t : ℤ} (w : ℤ) (p : sections t) (f : NZ) : ℂ :=
  I^w*p.1 (scale I Complex.I_ne_zero f)

theorem effective_phase (N : ℕ) (s : Piece) :
    I^(((N:ℤ)-shift s)+tensorWeight s)=I^N*(-1:ℂ)^occupation s := by
  rw [show ((N:ℤ)-shift s)+tensorWeight s=(N:ℤ)+(tensorWeight s-shift s) by omega,
    zpow_add₀ Complex.I_ne_zero,zpow_natCast]
  congr 1
  cases s <;> norm_num [tensorWeight,shift,occupation,Complex.I_sq,
    Complex.I_pow_four,Complex.I_mul_I,Complex.inv_I,pow_succ]

theorem sector_action (N : ℕ) (s : Piece) (p : sections ((N:ℤ)-shift s)) (f : NZ) :
    transform (tensorWeight s) p f=(I^N*(-1:ℂ)^occupation s)*p.1 f := by
  rw [transform,section_action,← mul_assoc,← zpow_add₀ Complex.I_ne_zero,
    add_comm (tensorWeight s),effective_phase]

/-- Independently, the determinant flavor weight and any string of q
antisymmetric supercharge indices give exactly the same central
selection rule. This is necessary but not sufficient for matching
multiplets or checking a boundary equation of motion. -/
theorem determinant_descendant (N q : ℕ) :
    I^N*(I^2)^q=I^N*(-1:ℂ)^q := by rw [Complex.I_sq]

theorem even_weight (N k : ℕ) : I^N*(-1:ℂ)^(2*k)=I^N := by
  rw [pow_mul]; norm_num

theorem odd_weight (N k : ℕ) : I^N*(-1:ℂ)^(2*k+1)= -I^N := by
  rw [pow_succ,pow_mul]; norm_num

/-- An intertwiner between the even and odd pieces for this one
central element already vanishes. Equal dimension at large N is not
enough for a flavor-equivariant identification. -/
theorem no_intertwiner {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (N : ℕ) (L : V →ₗ[ℂ] W)
    (h : ∀ v, L (I^N • v)=(-I^N) • L v) : L=0 := by
  ext v
  have e := h v
  rw [map_smul,neg_smul] at e
  have a : (2*I^N) • L v=0 := by
    rw [mul_smul,show (2:ℂ)=1+1 by norm_num,add_smul,one_smul]
    exact eq_neg_iff_add_eq_zero.mp e
  exact (smul_eq_zero.mp a).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ Complex.I_ne_zero))

def centralTrace (N : ℕ) : ℂ := I^N*(even N:ℂ)+(-I^N)*(odd N:ℂ)
def centralSupertrace (N : ℕ) : ℂ := I^N*(even N:ℂ)-(-I^N)*(odd N:ℂ)

theorem refined_trace {N : ℕ} (h : 3≤N) :
    centralTrace N=0 ∧ centralSupertrace N=I^N*(64:ℂ)*((N+1).choose 3:ℕ) := by
  have a := D4CollectiveCharacter.stable h
  rw [centralTrace,centralSupertrace,a.1,a.2]
  push_cast; constructor <;> ring

theorem refined_trace_nonzero {N : ℕ} (h : 3≤N) : centralSupertrace N≠0 := by
  rw [(refined_trace h).2]
  apply mul_ne_zero (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (by norm_num))
  exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos (by omega : 3≤N+1)))

end AdS4CFT3.D4CollectiveCenter
#print axioms AdS4CFT3.D4CollectiveCenter.sector_action
#print axioms AdS4CFT3.D4CollectiveCenter.no_intertwiner
#print axioms AdS4CFT3.D4CollectiveCenter.refined_trace_nonzero
