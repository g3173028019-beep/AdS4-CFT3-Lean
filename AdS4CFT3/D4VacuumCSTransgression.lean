import AdS4CFT3.D4VacuumEnhancedCommutators

/-! # Opposite-level Chern--Simons densities split into BF + B³ + divergence

Work with local first jets, anti-Hermitian gauge-potential
conventions, the ordered color trace, and orientation 012. Write
A_L=C+B and A_R=C−B. The **exact** difference of the two classical
Chern--Simons densities contains the full curvature of C, a cubic
auxiliary interaction, and the explicit local total divergence.
No boundary condition discarding that divergence is built in.
The standard product-group action being expanded is the starting
physical input, cf. Pang--Wang arXiv:0807.1444, eqs. (3), (8). -/
noncomputable section
namespace AdS4CFT3.D4VacuumCSTransgression
open Matrix
open ABJM (ColorMatrix)
open D4VacuumEnhancedCommutators (comm)
abbrev I3:=Fin 3
abbrev One (n:ℕ) := I3→ColorMatrix n
abbrev Jet (n:ℕ) := I3→I3→ColorMatrix n

def cyclic (f : I3→I3→I3→ℂ) := f 0 1 2+f 1 2 0+f 2 0 1
def pair {n : ℕ} (A B : ColorMatrix n) := (A*B).trace
def triple {n : ℕ} (A B C : ColorMatrix n) := (A*B*C).trace
def alternating {n : ℕ} (A B C : ColorMatrix n) := pair A (comm B C)

theorem pair_sym {n : ℕ} (A B : ColorMatrix n) : pair A B=pair B A:=Matrix.trace_mul_comm _ _
theorem triple_cycle {n : ℕ} (A B C : ColorMatrix n) : triple A B C=triple C A B := by
  rw [triple,Matrix.trace_mul_comm,triple,mul_assoc]
theorem triple_cycle2 {n : ℕ} (A B C : ColorMatrix n) : triple A B C=triple B C A :=
  (triple_cycle A B C).trans (triple_cycle C A B)

theorem alt_words {n : ℕ} (A B C : ColorMatrix n) : alternating A B C=triple A B C-triple A C B := by
  simp only [alternating,pair,D4VacuumEnhancedCommutators.comm,triple,mul_sub,Matrix.trace_sub,mul_assoc]
theorem alt_cycle {n : ℕ} (A B C : ColorMatrix n) : alternating A B C=alternating C A B := by
  simp only [alt_words,triple_cycle,triple_cycle2]
theorem alt_cycle2 {n : ℕ} (A B C : ColorMatrix n) : alternating A B C=alternating B C A :=
  (alt_cycle A B C).trans (alt_cycle C A B)

def curl {n : ℕ} (D : Jet n) (i j:I3) := D i j-D j i
def curvature {n : ℕ} (C : One n) (D : Jet n) (i j:I3) :=curl D i j+comm (C i) (C j)
def linearCS {n : ℕ} (A : One n) (D : Jet n) :=cyclic fun i j k=>pair (A i) (curl D j k)
def cubicCS {n : ℕ} (A : One n) :=cyclic fun i j k=>alternating (A i) (A j) (A k)
def cs {n : ℕ} (A : One n) (D : Jet n) :=linearCS A D+(2/3:ℂ)*cubicCS A
def bf {n : ℕ} (B C : One n) (DC : Jet n) :=cyclic fun i j k=>pair (B i) (curvature C DC j k)
def boundary {n : ℕ} (C B : One n) (DC DB : Jet n) :=
  cyclic fun i j k=>pair (DC i j) (B k)+pair (C j) (DB i k)-pair (DC i k) (B j)-pair (C k) (DB i j)

theorem pair_add_r {n : ℕ} (A B C:ColorMatrix n) : pair A (B+C)=pair A B+pair A C := by simp [pair,mul_add]
theorem pair_add_l {n : ℕ} (A B C:ColorMatrix n) : pair (A+B) C=pair A C+pair B C := by simp [pair,add_mul]
theorem pair_sub_r {n : ℕ} (A B C:ColorMatrix n) : pair A (B-C)=pair A B-pair A C := by simp [pair,mul_sub]
theorem pair_sub_l {n : ℕ} (A B C:ColorMatrix n) : pair (A-B) C=pair A C-pair B C := by simp [pair,sub_mul]

theorem boundary_eq {n : ℕ} (C B : One n) (DC DB : Jet n) :
    boundary C B DC DB=linearCS B DC-linearCS C DB := by
  simp only [boundary,linearCS,cyclic,curl,pair_sub_r];simp only [pair_sym];ring

theorem odd_derivatives {n : ℕ} (C B : One n) (DC DB : Jet n) :
    linearCS (C+B) (DC+DB)-linearCS (C-B) (DC-DB)=4*linearCS B DC-2*boundary C B DC DB := by
  rw [boundary_eq]
  simp only [linearCS,cyclic,curl,Pi.add_apply,Pi.sub_apply,pair_add_r,pair_add_l,pair_sub_r,pair_sub_l]
  ring

theorem cubic_single {n : ℕ} (C : One n) : cubicCS C=3*alternating (C 0) (C 1) (C 2) := by
  simp only [cubicCS,cyclic,alt_cycle,alt_cycle2];ring

theorem alt_add_r {n : ℕ} (A B C D:ColorMatrix n) :
    alternating A B (C+D)=alternating A B C+alternating A B D := by
  simp only [alternating,D4VacuumEnhancedCommutators.comm,mul_add,add_mul,pair_add_r,pair_sub_r];ring
theorem alt_sub_r {n : ℕ} (A B C D:ColorMatrix n) :
    alternating A B (C-D)=alternating A B C-alternating A B D := by
  simp only [alternating,D4VacuumEnhancedCommutators.comm,mul_sub,sub_mul,pair_sub_r];ring
theorem alt_add_l {n : ℕ} (A B C D:ColorMatrix n) :
    alternating (A+B) C D=alternating A C D+alternating B C D := by simp only [alternating,pair_add_l]
theorem alt_sub_l {n : ℕ} (A B C D:ColorMatrix n) :
    alternating (A-B) C D=alternating A C D-alternating B C D := by simp only [alternating,pair_sub_l]
theorem alt_add_m {n : ℕ} (A B C D:ColorMatrix n) :
    alternating A (B+C) D=alternating A B D+alternating A C D := by
  rw [alt_cycle A (B+C),alt_add_r,alt_cycle2 D,alt_cycle2 D]
theorem alt_sub_m {n : ℕ} (A B C D:ColorMatrix n) :
    alternating A (B-C) D=alternating A B D-alternating A C D := by
  rw [alt_cycle A (B-C),alt_sub_r,alt_cycle2 D,alt_cycle2 D]

theorem odd_cubic {n : ℕ} (C B : One n) :
    (2/3:ℂ)*(cubicCS (C+B)-cubicCS (C-B))=
      4*cyclic (fun i j k=>alternating (B i) (C j) (C k))+4*alternating (B 0) (B 1) (B 2) := by
  simp only [cubic_single,cyclic,Pi.add_apply,Pi.sub_apply,alt_add_l,alt_add_m,alt_add_r,
    alt_sub_l,alt_sub_m,alt_sub_r,alt_cycle,alt_cycle2];ring

theorem bf_full {n : ℕ} (B C : One n) (DC : Jet n) :
    bf B C DC=linearCS B DC+cyclic (fun i j k=>alternating (B i) (C j) (C k)) := by
  simp only [bf,curvature,linearCS,cyclic,alternating,pair_add_r];ring

theorem transgression {n : ℕ} (C B : One n) (DC DB : Jet n) :
    cs (C+B) (DC+DB)-cs (C-B) (DC-DB)=
      4*bf B C DC+4*alternating (B 0) (B 1) (B 2)-2*boundary C B DC DB := by
  rw [cs,cs,bf_full]
  linear_combination odd_derivatives C B DC DB+odd_cubic C B

end AdS4CFT3.D4VacuumCSTransgression
#print axioms AdS4CFT3.D4VacuumCSTransgression.transgression
