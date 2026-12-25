import AdS4CFT3.D4VacuumFlatDirectionOrders

/-! # First nonlinear equations on a coincident occupied stack

At the flavor-axis vacuum Y⁰=I and Y¹=Y²=Y³=0 the quadratic matter
Hessian vanishes in *all* matrix directions. Its next equation says
that the three complex transverse matrices commute with one another
and all their adjoints, while the Hermitian part of the longitudinal
matrix commutes with them. Its anti-Hermitian part is absent. This
is the seven-real-scalar adjoint commuting condition on an occupied
stack, derived from the actual finite-N sextic bracket, not supplied
as a Yang--Mills ansatz. -/
noncomputable section
namespace AdS4CFT3.D4VacuumEnhancedCommutators
open Matrix
open ABJM (normalizedPotential ColorMatrix threeBracket)
open D4VacuumMatterVariation (Field Tensor raw tangent quadratic)
open D4VacuumFlatDirectionOrders
abbrev F:=Fin 4

def axis (n : ℕ) : Field n := fun i=>if i=0 then 1 else 0

theorem axis_central (n : ℕ) : axis n=central (n:=n) (fun i=>if i=0 then 1 else 0) := by
  funext i;by_cases h:i=0 <;> simp [axis,central,D4VacuumColorBlocks.diagonalField,h]

theorem axis_vac (n : ℕ) : normalizedPotential (axis n)=0 := by rw [axis_central];exact central_vac _
theorem axis_flat (n : ℕ) : FlatBackground (axis n) := by rw [axis_central];exact central_flat _
theorem all_quadratic_zero {n : ℕ} (Z : Field n) : quadratic (axis n) Z=0 :=
  (D4VacuumMatterVariation.quadratic_zero ..).mpr (axis_flat n Z)

def comm {n : ℕ} (A B : ColorMatrix n) := A*B-B*A
theorem comm_zero {n : ℕ} (A B : ColorMatrix n) : comm A B=0 ↔ Commute A B :=
  sub_eq_zero

theorem skew {n : ℕ} (Y Z : Field n) (k i j : F) :
    tangent Z Y k j i= -tangent Z Y k i j := by
  simp only [tangent,threeBracket];abel

theorem along_holomorphic {n : ℕ} (Z : Field n) {i j : F} (hi:i≠0) (hj:j≠0) :
    tangent Z (axis n) 0 i j=comm (Z i) (Z j) := by
  simp [tangent,axis,hi,hj,threeBracket,comm]

theorem along_mixed {n : ℕ} (Z : Field n) {k j : F} (hk:k≠0) (hj:j≠0) :
    tangent Z (axis n) k 0 j=comm (star (Z k)) (Z j) := by
  simp [tangent,axis,hk,hj,threeBracket,comm]

theorem along_longitudinal {n : ℕ} (Z : Field n) {j : F} (hj:j≠0) :
    tangent Z (axis n) 0 0 j=comm (Z 0+star (Z 0)) (Z j) := by
  simp [tangent,axis,hj,threeBracket,comm,add_mul,mul_add];abel

structure Relations {n : ℕ} (Z : Field n) : Prop where
  transverse : ∀ i j,i≠0 → j≠0 → Commute (Z i) (Z j)
  mixed : ∀ i j,i≠0 → j≠0 → Commute (star (Z i)) (Z j)
  longitudinal : ∀ i,i≠0 → Commute (Z 0+star (Z 0)) (Z i)

theorem equations {n : ℕ} (Z : Field n) : tangent Z (axis n)=0 ↔ Relations Z := by
  constructor
  · intro h
    have e (b c d : F):tangent Z (axis n) b c d=0:=congrFun (congrFun (congrFun h b) c) d
    exact ⟨fun i j p q=>(comm_zero ..).mp ((along_holomorphic Z p q).symm.trans (e 0 i j)),
      fun i j p q=>(comm_zero ..).mp ((along_mixed Z p q).symm.trans (e i 0 j)),
      fun i p=>(comm_zero ..).mp ((along_longitudinal Z p).symm.trans (e 0 0 i))⟩
  · intro R
    have left (b j:F) (h:j≠0):tangent Z (axis n) b 0 j=0:=by
      by_cases e:b=0
      · subst b;rw [along_longitudinal Z h];exact (comm_zero ..).mpr (R.longitudinal j h)
      · rw [along_mixed Z e h];exact (comm_zero ..).mpr (R.mixed b j e h)
    funext b c d
    change tangent Z (axis n) b c d=0
    by_cases C:c=0
    · subst c
      by_cases D:d=0
      · subst d;simp [tangent,axis,threeBracket]
      · exact left b d D
    · by_cases D:d=0
      · subst d;rw [skew,left b c C,neg_zero]
      · by_cases B:b=0
        · subst b;rw [along_holomorphic Z C D];exact (comm_zero ..).mpr (R.transverse c d C D)
        · simp [tangent,axis,B,C,D,threeBracket]

theorem quartic_flat {n : ℕ} (Z : Field n) : quartic (axis n) Z=0 ↔ Relations Z :=
  (quartic_zero ..).trans (equations Z)

def herm {n : ℕ} (M : ColorMatrix n) := (1/2:ℂ) • (M+star M)
def anti {n : ℕ} (M : ColorMatrix n) := M-herm M
theorem self_herm {n : ℕ} (M : ColorMatrix n) : star (herm M)=herm M := by
  unfold herm;simp [star_smul,star_add,add_comm]
theorem twice_herm {n : ℕ} (M : ColorMatrix n) : herm M+herm M=M+star M := by
  ext i j;simp [herm,Matrix.smul_apply,smul_eq_mul];ring
theorem skew_anti {n : ℕ} (M : ColorMatrix n) : star (anti M)= -anti M := by
  rw [anti,star_sub,self_herm]
  have h:=twice_herm M;abel_nf at h ⊢;linear_combination (norm:=abel) -h

def slice {n : ℕ} (Z : Field n) : Field n := fun i=>if i=0 then herm (Z 0) else Z i
def velocityGauge {n : ℕ} (M : ColorMatrix n) : Field n := fun i=>M*axis n i

theorem eaten {n : ℕ} (Z : Field n) : Z-slice Z=velocityGauge (anti (Z 0)) := by
  funext i;by_cases h:i=0 <;> simp [slice,anti,velocityGauge,axis,h]

theorem slice_relations {n : ℕ} {Z : Field n} (R : Relations Z) : Relations (slice Z) := by
  refine ⟨fun i j p q=>?_,fun i j p q=>?_,fun i p=>?_⟩
  · simpa [slice,p,q] using R.transverse i j p q
  · simpa [slice,p,q] using R.mixed i j p q
  · simpa [slice,p,self_herm,twice_herm] using R.longitudinal i p

theorem slice_commutes {n : ℕ} {Z : Field n} (R : Relations Z) (i j : F) :
    Commute (slice Z i) (slice Z j) := by
  by_cases I:i=0 <;> by_cases J:j=0
  · simp [I,J]
  · simp only [slice,I,J,ite_true,ite_false,herm];exact (R.longitudinal j J).smul_left (1/2:ℂ)
  · simp only [slice,I,J,ite_true,ite_false,herm];exact (R.longitudinal i I).symm.smul_right (1/2:ℂ)
  · simpa [slice,I,J] using R.transverse i j I J

theorem slice_star_commutes {n : ℕ} {Z : Field n} (R : Relations Z) (i j : F) :
    Commute (star (slice Z i)) (slice Z j) := by
  by_cases I:i=0
  · simpa [slice,I,self_herm] using slice_commutes R i j
  · by_cases J:j=0
    · have h:Commute (star (slice Z i)) (star (slice Z j)):=(slice_commutes R i j).star_star
      simpa [slice,J,self_herm] using h
    · simpa [slice,I,J] using R.mixed i j I J

theorem slice_vac {n : ℕ} {Z : Field n} (R : Relations Z) : normalizedPotential (slice Z)=0 := by
  apply (ABJM.potential_zero_iff_triples _).mpr
  intro c d b
  apply sub_eq_zero.mpr
  calc
    _ = star (slice Z b)*slice Z c*slice Z d:=by rw [(slice_star_commutes R b c).symm.eq]
    _ = star (slice Z b)*slice Z d*slice Z c:=by rw [mul_assoc,(slice_commutes R c d).eq,← mul_assoc]
    _ = _:=by rw [(slice_star_commutes R b d).eq]

/-- Every allowed velocity in the Hermitian gauge slice exponentiates
to an *exact straight vacuum line* at every rank. -/
theorem slice_ray {n : ℕ} {Z : Field n} (R : Relations Z) (t : ℝ) :
    normalizedPotential (axis n+t • slice Z)=0 :=
  (exact_ray (axis_vac n) (all_quadratic_zero (slice Z))).mpr
    ⟨(quartic_flat _).mpr (slice_relations R),slice_vac R⟩ t

end AdS4CFT3.D4VacuumEnhancedCommutators
#print axioms AdS4CFT3.D4VacuumEnhancedCommutators.quartic_flat
#print axioms AdS4CFT3.D4VacuumEnhancedCommutators.slice_ray
