import AdS4CFT3.D4CollectiveCSDiagonalVacua

/-! # Gram determinant and radial/angular gap for two ABJM eigenvalues

The classical off-diagonal mass polynomial for two four-component
scalar eigenvalues is not their squared Euclidean separation. It is
a radial norm mismatch plus twice the sum over ordered squared
complex two-minors. In particular arbitrary relative Hopf phases
are invisible in this perturbative polynomial, whereas unequal
radii on the same complex line are detected. The equality locus
is exactly the previously independently obtained enhancement locus
of the bosonic Noether stabilizer.
Reference: Berenstein–Trancanelli, arXiv:0808.2503, eq. (66). -/
noncomputable section
namespace AdS4CFT3.D4CollectiveHiggsGram
open D4CollectiveCSDiagonalVacua (V aligned)
open D4CollectiveSupercurrentColor (F)
open Complex
def radius (a : V) : ℝ := ∑ i,normSq (a i)
def overlap (a b : V) : ℂ := ∑ i,star (a i)*b i
def minor (a b : V) (i j : F) := a i*b j-a j*b i
def wedgeSq (a b : V) : ℝ := ∑ i,∑ j,normSq (minor a b i j)
def gap (a b : V) := (radius a+radius b)^2-4*normSq (overlap a b)

theorem star_norm (z : ℂ) : (normSq z : ℂ)=star z*z := Complex.normSq_eq_conj_mul_self

theorem radius_nonnegative (a : V) : 0≤radius a :=
  Finset.sum_nonneg fun i _=>Complex.normSq_nonneg (a i)

theorem radius_zero (a : V) : radius a=0 ↔ a=0 := by
  constructor
  · intro e;funext i
    have t:normSq (a i)≤radius a:=Finset.single_le_sum (fun j _=>normSq_nonneg (a j))
      (Finset.mem_univ i)
    apply Complex.normSq_eq_zero.mp
    exact le_antisymm (t.trans_eq e) (Complex.normSq_nonneg _)
  · rintro rfl;simp [radius]

theorem wedge_nonnegative (a b : V) : 0≤wedgeSq a b :=
  Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>normSq_nonneg (minor a b i j)

theorem local_minor_le (a b : V) (i j : F) : normSq (minor a b i j)≤wedgeSq a b := by
  have h₁ : normSq (minor a b i j)≤∑ k : F,normSq (minor a b i k):=
    Finset.single_le_sum (f:=fun k=>normSq (minor a b i k)) (fun k _=>normSq_nonneg _) (Finset.mem_univ j)
  have h₂ : (∑ k : F,normSq (minor a b i k))≤wedgeSq a b:=
    Finset.single_le_sum (f:=fun k : F=>∑ m : F,normSq (minor a b k m))
      (fun k _=>Finset.sum_nonneg fun m _=>normSq_nonneg _) (Finset.mem_univ i)
  exact h₁.trans h₂

theorem wedge_zero (a b : V) : wedgeSq a b=0 ↔ ∀ i j,minor a b i j=0 := by
  constructor
  · intro h i j;apply Complex.normSq_eq_zero.mp
    exact le_antisymm ((local_minor_le a b i j).trans_eq h) (normSq_nonneg _)
  · intro h;simp [wedgeSq,h]

/-- Complex Lagrange identity for the four actual bifundamental
scalar flavors. Ordered pairs contribute twice the exterior norm. -/
theorem gram (a b : V) :
    wedgeSq a b=2*(radius a*radius b-normSq (overlap a b)) := by
  apply Complex.ofReal_injective
  simp only [wedgeSq,minor,radius,overlap,Fin.sum_univ_four,Complex.ofReal_add,Complex.ofReal_sub,
    Complex.ofReal_mul,Complex.ofReal_ofNat,star_norm,star_add,star_sub,star_mul,star_star]
  ring

theorem radial_angular (a b : V) :
    gap a b=(radius a-radius b)^2+2*wedgeSq a b := by
  rw [gap,gram];ring

theorem gap_nonnegative (a b : V) : 0≤gap a b := by
  rw [radial_angular];positivity [wedge_nonnegative a b]

theorem homogeneous_radius (z : ℂ) (a : V) :
    radius (fun i=>z*a i)=normSq z*radius a := by
  simp [radius,Complex.normSq_mul,Finset.mul_sum]

theorem flat_directions {a b : V} (h : a≠0) (w : wedgeSq a b=0) :
    ∃ c : ℂ,∀ i,b i=c*a i := by
  obtain ⟨j,n⟩:=D4CollectiveCSDiagonalVacua.nonzero_slot h
  refine ⟨b j/a j,?_⟩;intro i
  have z:=(wedge_zero a b).mp w j i
  unfold minor at z
  field_simp [n];linear_combination z

theorem signature (a b : V) : gap a b=0 ↔ aligned a b := by
  constructor
  · intro h
    rw [radial_angular] at h
    have q:=wedge_nonnegative a b
    have w:wedgeSq a b=0:=by nlinarith [sq_nonneg (radius a-radius b)]
    have rho:radius a=radius b:=by nlinarith [sq_nonneg (radius a-radius b)]
    by_cases z:a=0
    · subst a
      have bz:b=0:=(radius_zero b).mp (rho.symm.trans ((radius_zero 0).mpr rfl))
      subst b;exact ⟨1,by simp,by simp⟩
    · obtain ⟨c,P⟩:=flat_directions z w
      have r:0<radius a:=lt_of_le_of_ne (radius_nonnegative a) (Ne.symm fun e=>z ((radius_zero a).mp e))
      have eq:b=fun i=>c*a i:=funext P
      rw [eq,homogeneous_radius] at rho
      have n:normSq c=1:=by nlinarith
      refine ⟨c,?_,P⟩
      rw [← star_norm,n];norm_num
  · rintro ⟨c,n,P⟩
    have eq:b=fun i=>c*a i:=funext P
    have n':normSq c=1:=by
      apply Complex.ofReal_injective
      rw [star_norm,n];norm_num
    have w:wedgeSq a b=0:=(wedge_zero a b).mpr fun i j=>by rw [minor,P,P];ring
    rw [radial_angular,w,eq,homogeneous_radius,n'];ring

theorem strict_iff (a b : V) : 0<gap a b ↔ ¬aligned a b := by
  rw [← signature]
  exact ⟨ne_of_gt,fun n=>lt_of_le_of_ne (gap_nonnegative a b) (Ne.symm n)⟩

theorem independent_obstruction (a b : V) (i j : F) :
    2*normSq (minor a b i j)≤gap a b := by
  rw [radial_angular];nlinarith [local_minor_le a b i j,sq_nonneg (radius a-radius b)]

theorem collinear (a : V) (c : ℂ) :
    gap a (fun i=>c*a i)=((1-normSq c)*radius a)^2 := by
  rw [radial_angular,homogeneous_radius]
  have z:wedgeSq a (fun i=>c*a i)=0:=(wedge_zero _ _).mpr fun i j=>by unfold minor;ring
  rw [z];ring

/-- Orthogonal flavor directions and relative Hopf phases with
equal radii are sharply distinguished by the same mass polynomial. -/
theorem orthogonal {a b : V} (h : overlap a b=0) :
    gap a b=(radius a+radius b)^2 := by simp [gap,h]

theorem level_sphere (a b : V) (k : ℝ) (n : k≠0) :
    (1/4+gap a b/(4*k^2)=1/4) ↔ aligned a b := by
  rw [← signature];constructor
  · intro h;field_simp [n] at h;linarith
  · intro h;rw [h];ring

end AdS4CFT3.D4CollectiveHiggsGram
#print axioms AdS4CFT3.D4CollectiveHiggsGram.gram
#print axioms AdS4CFT3.D4CollectiveHiggsGram.signature
