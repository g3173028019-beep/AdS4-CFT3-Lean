import AdS4CFT3.D4CollectiveHiggsGram

/-! # Projective geometry and Hopf blindness of the perturbative mass

For two nonzero eigenvalue vectors, normalized overlap measures their
standard Fubini–Study angle on CP³ (normalization cos d=|a†b|/|a||b|).
The off-diagonal Higgs gap is the cosine law with *twice* that
angle and radii |a|², |b|². Its angular part is equivalently the
chord measured between the actual Hermitian rank-one projectors.
For every positive CS level there is an explicit pair of distinct
points modulo the finite Z_k phase group with gap zero. This is an
exact obstruction to recovering the finite orbifold fiber from
the perturbative mass; it is not a degeneracy claim about all
nonperturbative observables. -/
noncomputable section
namespace AdS4CFT3.D4CollectiveHopfGap
open Matrix Complex
open D4CollectiveSupercurrentColor (F Fl)
open D4CollectiveCSDiagonalVacua (V aligned)
open D4CollectiveHiggsGram (radius overlap wedgeSq gap star_norm)
def outer (a : V) : Fl := fun i j=>a i*star (a j)
def projector (a : V) : Fl := ((radius a:ℂ)⁻¹) • outer a

theorem outer_hermitian (a : V) : (outer a).conjTranspose=outer a := by
  ext i j;simp [outer,Matrix.conjTranspose_apply,mul_comm]

theorem outer_trace (a : V) : (outer a).trace=(radius a:ℂ) := by
  simp [outer,Matrix.trace,radius,Complex.ofReal_sum,star_norm,mul_comm]

theorem outer_product (a b : V) (i j : F) :
    (outer a*outer b) i j=a i*overlap a b*star (b j) := by
  simp [Matrix.mul_apply,outer,overlap,Finset.mul_sum,Finset.sum_mul,mul_assoc]

theorem self_overlap (a : V) : overlap a a=(radius a:ℂ) := by
  simp [overlap,radius,Complex.ofReal_sum,star_norm]

theorem radius_pos {a : V} (h : a≠0) : 0<radius a :=
  lt_of_le_of_ne (D4CollectiveHiggsGram.radius_nonnegative a)
    (Ne.symm fun e=>h ((D4CollectiveHiggsGram.radius_zero a).mp e))

theorem projector_properties {a : V} (h : a≠0) :
    (projector a).conjTranspose=projector a ∧ projector a*projector a=projector a ∧
      (projector a).trace=1 := by
  have n:(radius a:ℂ)≠0:=by exact_mod_cast (radius_pos h).ne'
  refine ⟨?_,?_,?_⟩
  · simp [projector,Matrix.conjTranspose_smul,outer_hermitian]
  · ext i j
    simp [projector,Matrix.mul_smul,Matrix.smul_mul,outer_product,self_overlap,outer,
      smul_eq_mul];field_simp [n] <;> simp
  · simp [projector,Matrix.trace_smul,outer_trace,smul_eq_mul,n]

theorem phase_rescaling (c : ℂ) {a : V} (n : c≠0) :
    projector (fun i=>c*a i)=projector a := by
  have ns:star c≠0:=star_ne_zero.mpr n
  ext i j
  simp only [projector,Matrix.smul_apply,smul_eq_mul,outer,D4CollectiveHiggsGram.homogeneous_radius,
    Complex.ofReal_mul,star_norm,star_mul,_root_.mul_inv_rev]
  field_simp [n,ns]

/-- Projective overlap and Fubini–Study angle. R and S are squared
rather than unsquared radial coordinates. -/
def cosine (a b : V) := ‖overlap a b‖/Real.sqrt (radius a*radius b)
def angle (a b : V) := Real.arccos (cosine a b)

theorem cauchy_schwarz (a b : V) : normSq (overlap a b)≤radius a*radius b := by
  have q:=D4CollectiveHiggsGram.wedge_nonnegative a b
  rw [D4CollectiveHiggsGram.gram] at q
  linarith

theorem cosine_bounds {a b : V} (A : a≠0) (B : b≠0) :
    0≤cosine a b ∧ cosine a b≤1 := by
  have p:=mul_pos (radius_pos A) (radius_pos B)
  have s:=Real.sqrt_pos.mpr p
  have n:=cauchy_schwarz a b
  rw [Complex.normSq_eq_norm_sq] at n
  constructor
  · exact div_nonneg (norm_nonneg _) s.le
  · rw [cosine,div_le_one s];nlinarith [Real.sq_sqrt p.le,norm_nonneg (overlap a b)]

theorem fs_cos {a b : V} (A : a≠0) (B : b≠0) :
    Real.cos (angle a b)=cosine a b :=
  Real.cos_arccos (by linarith [(cosine_bounds A B).1]) (cosine_bounds A B).2

theorem projected_overlap {a b : V} (A : a≠0) (B : b≠0) :
    (projector a*projector b).trace=(cosine a b:ℂ)^2 := by
  have p:=mul_pos (radius_pos A) (radius_pos B)
  have s:=Real.sqrt_pos.mpr p
  have scal (a b : V):(outer a*outer b).trace=(normSq (overlap a b):ℂ) := by
    calc
      _ = (overlap a b)*(∑ i,star (b i)*a i):=by
        rw [Matrix.trace,Finset.mul_sum];apply Finset.sum_congr rfl;intro i _
        rw [Matrix.diag_apply,outer_product];ring
      _ = _:=by rw [star_norm];simp only [overlap,star_sum,star_mul,star_star];ring
  have rr:(cosine a b)^2=normSq (overlap a b)/(radius a*radius b) := by
    rw [cosine,div_pow,Real.sq_sqrt p.le,Complex.normSq_eq_norm_sq]
  calc
    _ = (radius a:ℂ)⁻¹*(radius b:ℂ)⁻¹*(normSq (overlap a b):ℂ):=by
      simp [projector,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,scal,smul_eq_mul];ring
    _ = _:=by rw [← Complex.ofReal_pow,rr];push_cast;ring

theorem cone_law {a b : V} (A : a≠0) (B : b≠0) :
    gap a b=(radius a)^2+(radius b)^2-2*radius a*radius b*Real.cos (2*angle a b) := by
  rw [Real.cos_two_mul,fs_cos A B,gap,cosine,div_pow,Complex.normSq_eq_norm_sq,
    Real.sq_sqrt (mul_pos (radius_pos A) (radius_pos B)).le]
  field_simp [(radius_pos A).ne',(radius_pos B).ne'];ring

/-- Finite orbifold phase equivalence (not continuous U(1)). -/
def sameOrbifold (k : ℕ) (a b : V) := ∃ c : ℂ,c^k=1 ∧ ∀ i,b i=c*a i

def halfStep (k : ℕ) : ℂ := Complex.exp ((Real.pi/(k:ℝ):ℝ)*I)

theorem halfStep_unit (k : ℕ) : star (halfStep k)*halfStep k=1 := by
  rw [← star_norm,Complex.normSq_eq_norm_sq,halfStep,Complex.norm_exp_ofReal_mul_I];norm_num

theorem halfStep_power {k : ℕ} (n : 0<k) : (halfStep k)^k= -1 := by
  rw [halfStep,← Complex.exp_nat_mul]
  have h:(k:ℂ)≠0:=by exact_mod_cast n.ne'
  have e:(k:ℂ)*((Real.pi/(k:ℝ):ℝ)*I)=(Real.pi:ℂ)*I:=by push_cast;field_simp [h]
  rw [e,Complex.exp_pi_mul_I]

/-- There is a genuine, explicitly measured degeneracy between
distinct finite-orbifold points for every nonzero level and every
nonzero starting scalar vector. -/
theorem finite_fiber_blind {k : ℕ} (n : 0<k) {a : V} (A : a≠0) :
    ∃ b : V,¬sameOrbifold k a b ∧ gap a b=0 ∧ projector a=projector b := by
  let c:=halfStep k
  have u:star c*c=1:=halfStep_unit k
  have nc:c≠0:=by intro z;rw [z,mul_zero] at u;norm_num at u
  refine ⟨fun i=>c*a i,?_,(D4CollectiveHiggsGram.signature _ _).mpr ⟨c,u,by simp⟩,
    (phase_rescaling c nc).symm⟩
  rintro ⟨d,D,h⟩
  obtain ⟨i,j⟩:=D4CollectiveCSDiagonalVacua.nonzero_slot A
  have z:c=d:=mul_right_cancel₀ j (h i)
  have wrong:c^k=1:=by rw [z,D]
  rw [show c^k= -1 from halfStep_power n] at wrong
  norm_num at wrong

end AdS4CFT3.D4CollectiveHopfGap
#print axioms AdS4CFT3.D4CollectiveHopfGap.projected_overlap
#print axioms AdS4CFT3.D4CollectiveHopfGap.cone_law
#print axioms AdS4CFT3.D4CollectiveHopfGap.finite_fiber_blind
