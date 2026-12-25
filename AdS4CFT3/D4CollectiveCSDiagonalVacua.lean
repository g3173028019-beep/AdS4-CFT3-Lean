import AdS4CFT3.D4CollectiveCSNoether

/-! # The exact off-diagonal gauge-enhancement criterion at diagonal rank two

Put the four scalar flavor vectors on two diagonal color slots, a,b.
A broken off-diagonal generator can reappear in the annihilator of
the bosonic Gauss variations iff b=c a with |c|=1. Mere complex
collinearity with unequal lengths does not suffice. At such a
nonzero background the entire unbroken algebra is a twisted
diagonal copy of u(2). At unequal nonzero slots it is just the two
diagonal u(1)s. One empty slot retains an extra independent u(1).
These are stabilizers of local scalar values, not equivalences in
the quantum moduli space after CS/Wilson/monopole identifications. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveCSDiagonalVacua
open Matrix
open D4CollectiveSupercurrentColor (F Fields Color)
open D4CollectiveCSFrame (skew)
open D4CollectiveCSNoether (unbroken annihilator annihilator_iff)
abbrev V := F→ℂ
def vacuum (a b : V) : Fields := fun i=>diagonal ![a i,b i]
def aligned (a b : V) : Prop := ∃ c : ℂ,star c*c=1 ∧ ∀ i,b i=c*a i

theorem entries (a b : V) (L R : Color) : unbroken (vacuum a b) L R ↔
    (∀ i,L 0 0*a i=a i*R 0 0) ∧ (∀ i,L 0 1*b i=a i*R 0 1) ∧
    (∀ i,L 1 0*a i=b i*R 1 0) ∧ (∀ i,L 1 1*b i=b i*R 1 1) := by
  constructor
  · intro h;refine ⟨?_,?_,?_,?_⟩
    · intro i;simpa [vacuum,mul_diagonal,diagonal_mul] using congrFun (congrFun (h i) 0) 0
    · intro i;simpa [vacuum,mul_diagonal,diagonal_mul] using congrFun (congrFun (h i) 0) 1
    · intro i;simpa [vacuum,mul_diagonal,diagonal_mul] using congrFun (congrFun (h i) 1) 0
    · intro i;simpa [vacuum,mul_diagonal,diagonal_mul] using congrFun (congrFun (h i) 1) 1
  · rintro ⟨p,q,r,s⟩ i;ext j k;fin_cases j <;> fin_cases k <;>
      simp [vacuum,mul_diagonal,diagonal_mul,p,q,r,s]

theorem lower {A : Color} (h : skew A) : A 1 0= -star (A 0 1) := by
  have e:=congrFun (congrFun h 1) 0
  change star (A 0 1)= -A 1 0 at e;rw [e,neg_neg]

theorem nonzero_slot {a : V} (h : a≠0) : ∃ i,a i≠0 := by
  by_contra! e;exact h (funext e)

theorem unit_ratio {u w : ℂ} (n : u≠0) (t : star w*w=star u*u) :
    star (w/u)*(w/u)=1 := by
  rw [star_div₀,div_mul_div_comm,t,div_self (mul_ne_zero (star_ne_zero.mpr n) n)]

theorem proportional_of_mixing {a b : V} {L R : Color} (sL : skew L) (sR : skew R)
    (e : unbroken (vacuum a b) L R) (mix : L 0 1≠0 ∨ R 0 1≠0) : aligned a b := by
  obtain ⟨_,p,q,_⟩:=(entries a b L R).mp e
  have Q (i : F) : star (L 0 1)*a i=b i*star (R 0 1) := by
    have f:=q i;rw [lower sL,lower sR] at f;linear_combination -f
  by_cases zero:a=0
  · subst a
    have bz (i : F):b i=0:=by
      rcases mix with h|h
      · have E:=p i;simp at E;exact E.resolve_left h
      · have E:=Q i;simp at E;exact E.resolve_right h
    exact ⟨1,by simp,by intro i;simp [bz]⟩
  · obtain ⟨j,hj⟩:=nonzero_slot zero
    have n:L 0 1≠0:=by
      rcases mix with n|m
      · exact n
      · intro h;have z:=p j;rw [h,zero_mul] at z
        exact m ((mul_eq_zero.mp z.symm).resolve_left hj)
    have prop (i : F) : b i=(R 0 1/L 0 1)*a i := by
      field_simp [n];linear_combination p i
    have eqs:(star (R 0 1)*R 0 1)*a j=(star (L 0 1)*L 0 1)*a j := by
      have eq:=Q j;rw [prop] at eq
      field_simp [n] at eq
      linear_combination -a j*eq
    exact ⟨_,unit_ratio n (mul_right_cancel₀ hj eqs),prop⟩

def mixingWitness (c : ℂ) : Color := !![0,c;-star c,0]

theorem witness_skew (c : ℂ) : skew (mixingWitness c) := by
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [mixingWitness,Matrix.conjTranspose_apply]

theorem exactly_enhanced (a b : V) :
    (∃ L R : Color,skew L ∧ skew R ∧ annihilator (vacuum a b) L R ∧
      (L 0 1≠0 ∨ R 0 1≠0)) ↔ aligned a b := by
  constructor
  · rintro ⟨L,R,l,r,h,m⟩
    exact proportional_of_mixing l r ((annihilator_iff l r _).mp h) m
  · rintro ⟨c,unit,along⟩
    let L:=mixingWitness 1;let R:=mixingWitness c
    have l:skew L:=witness_skew 1;have r:skew R:=witness_skew c
    refine ⟨L,R,l,r,(annihilator_iff l r _).mpr ?_,Or.inl (by simp [L,mixingWitness])⟩
    rw [entries];refine ⟨?_,?_,?_,?_⟩ <;> intro i
    · simp [L,R,mixingWitness]
    · simp [L,R,mixingWitness,along,mul_comm]
    · change -(star (1:ℂ))*a i=b i*(-star c)
      rw [along];simp only [star_one,neg_one_mul,mul_neg,neg_inj]
      linear_combination -a i*unit
    · simp [L,R,mixingWitness]

theorem equal_diagonal {a b : V} {L R : Color} (e : unbroken (vacuum a b) L R) :
    (a≠0 → L 0 0=R 0 0) ∧ (b≠0 → L 1 1=R 1 1) := by
  obtain ⟨u,_,_,w⟩:=(entries a b L R).mp e
  constructor
  · intro h;obtain ⟨i,n⟩:=nonzero_slot h
    apply mul_right_cancel₀ n;simpa [mul_comm] using u i
  · intro h;obtain ⟨i,n⟩:=nonzero_slot h
    apply mul_right_cancel₀ n;simpa [mul_comm] using w i

/-- Separates two generic occupied slots from one empty slot
without artificially identifying the two empty-color phases. -/
theorem generic_stabilizer {a b : V} (h : ¬aligned a b) {L R : Color}
    (l : skew L) (r : skew R) :
    annihilator (vacuum a b) L R ↔
      L 0 1=0 ∧ R 0 1=0 ∧ (a≠0 → L 0 0=R 0 0) ∧ (b≠0 → L 1 1=R 1 1) := by
  rw [annihilator_iff l r]
  constructor
  · intro e
    have no:¬(L 0 1≠0 ∨ R 0 1≠0):=fun H=>h (proportional_of_mixing l r e H)
    push_neg at no
    exact ⟨no.1,no.2,equal_diagonal e⟩
  · rintro ⟨p,q,u,w⟩
    rw [entries];refine ⟨?_,?_,?_,?_⟩ <;> intro i
    · by_cases z:a=0
      · simp [z]
      · rw [u z,mul_comm]
    · simp [p,q]
    · simp [lower l,lower r,p,q]
    · by_cases z:b=0
      · simp [z]
      · rw [w z,mul_comm]

def twist (c : ℂ) : Color := diagonal ![1,c]

theorem twist_unit {c : ℂ} (e : star c*c=1) : (twist c).conjTranspose*twist c=1 := by
  rw [twist,diagonal_conjTranspose,diagonal_mul_diagonal]
  ext i j;fin_cases i <;> fin_cases j <;> simp <;> exact e

theorem vacuum_twist {a b : V} {c : ℂ} (along : ∀ i,b i=c*a i) (i : F) :
    vacuum a b i=a i • twist c := by
  ext j k;fin_cases j <;> fin_cases k <;> simp [vacuum,twist,along,smul_eq_mul,mul_comm]

/-- At a nonempty enhanced background L is arbitrary anti-Hermitian,
and R must be its phase-twisted conjugate. -/
theorem enhanced_stabilizer {a b : V} (live : a≠0) {c : ℂ} (e : star c*c=1)
    (along : ∀ i,b i=c*a i) {L R : Color} (l : skew L) (r : skew R) :
    annihilator (vacuum a b) L R ↔ R=(twist c).conjTranspose*L*twist c := by
  rw [annihilator_iff l r]
  have U:=twist_unit e
  have U':=mul_eq_one_comm.mp U
  constructor
  · intro h;obtain ⟨i,n⟩:=nonzero_slot live
    have z:=h i;rw [vacuum_twist along,Matrix.mul_smul,Matrix.smul_mul] at z
    have eq:L*twist c=twist c*R:=(smul_right_injective _ n) z
    rw [Matrix.mul_assoc,eq,← Matrix.mul_assoc,U,Matrix.one_mul]
  · intro H i;rw [vacuum_twist along,Matrix.mul_smul,Matrix.smul_mul,H]
    rw [← Matrix.mul_assoc (twist c),← Matrix.mul_assoc,U',Matrix.one_mul]

end AdS4CFT3.D4CollectiveCSDiagonalVacua
#print axioms AdS4CFT3.D4CollectiveCSDiagonalVacua.exactly_enhanced
#print axioms AdS4CFT3.D4CollectiveCSDiagonalVacua.enhanced_stabilizer
