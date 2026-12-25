import AdS4CFT3.SO8Protected
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Gluing the physical 35v cubic with the inverse two-point tensor
Only the exchanged scalar superprimary is summed here. There are no claims
about the full graviton/vector exchange, crossed-channel double traces, or
a complete four-point Witten amplitude. -/
namespace AdS4CFT3.StressGlue
open Matrix
open scoped Matrix
noncomputable section
variable {K:Type*} [Field K] [CharZero K]
abbrev M (K:Type*) := Matrix (Fin 8) (Fin 8) K
abbrev V (K:Type*) := Fin 8→K

def proj (A:M K) := A-(A.trace/8) • (1:M K)
def J (A B:M K) := proj (A*B+B*A)
def tensor (A B C:M K) := (A*B*C).trace+(A*C*B).trace
def glue (A B C D:M K) := (J A B*J C D).trace

theorem traceless (A:M K) : (proj A).trace=0 := by
  simp [proj,Matrix.trace_one]
theorem fixed {A:M K} (ha:A.trace=0) : proj A=A := by simp [proj,ha]
theorem symm_j {A B:M K} (ha:A.IsSymm) (hb:B.IsSymm) : (J A B).IsSymm := by
  change (proj (A*B+B*A))ᵀ=_
  simp [J,proj,Matrix.transpose_sub,Matrix.transpose_add,Matrix.transpose_mul,ha.eq,hb.eq,
    add_comm]

/-- The exchange current is the unique trace-dual of the physical cubic on
the traceless subspace; this is the functional identity that glues two 3pts. -/
theorem current (A B Z:M K) (hz:Z.trace=0) :
    (J A B*Z).trace=tensor A B Z := by
  simp only [J,proj,sub_mul,add_mul,smul_mul_assoc,one_mul,Matrix.trace_sub,Matrix.trace_add,
    Matrix.trace_smul,hz,smul_zero,sub_zero,tensor]
  rw [Matrix.trace_mul_cycle B A Z,Matrix.trace_mul_cycle Z B A]

/-- Symmetric traceless projector applied to an elementary Cartesian tensor.
The 64 projected elements form a tight frame, not 64 independent states. -/
def frame (i j:Fin 8) : M K := proj ((1/2:K) • (Matrix.single i j 1+Matrix.single j i 1))

theorem frame_sym (i j:Fin 8) : (frame (K:=K) i j).IsSymm := by
  change (frame i j)ᵀ=_
  simp [frame,proj,Matrix.transpose_sub,Matrix.transpose_add,Matrix.transpose_smul,
    Matrix.transpose_single,add_comm]

theorem component {A:M K} (ha:A.IsSymm) (ht:A.trace=0) (i j:Fin 8) :
    (A*frame i j).trace=A i j := by
  simp only [frame,proj,mul_sub,mul_smul_comm,mul_add,mul_one,Matrix.trace_sub,
    Matrix.trace_add,Matrix.trace_smul,ht,smul_zero,sub_zero,smul_eq_mul,Matrix.trace_mul_single]
  simp [ha.apply i j];ring

theorem frame_sum {A B:M K} (ha:A.IsSymm) (hta:A.trace=0) (hb:B.IsSymm) (htb:B.trace=0) :
    (∑i,∑j,(A*frame i j).trace*(B*frame i j).trace)=(A*B).trace := by
  simp only [component ha hta,component hb htb]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;rw [hb.apply i j]

theorem complete {A B C D:M K} (ha:A.IsSymm) (hb:B.IsSymm) (hc:C.IsSymm) (hd:D.IsSymm) :
    (∑i,∑j,tensor A B (frame i j)*tensor C D (frame i j))=glue A B C D := by
  have hf (i j:Fin 8) : (frame (K:=K) i j).trace=0:=traceless _
  simp_rw [←current _ _ _ (hf _ _)]
  exact frame_sum (symm_j ha hb) (traceless _) (symm_j hc hd) (traceless _)

/-- Complex null R-polarization is bilinear, without Hermitian conjugation. -/
def dyad (v w:V K) : M K := Matrix.vecMulVec v w
def pol (v:V K) := dyad v v
def dot (v w:V K) := v ⬝ᵥ w

theorem tr_dyad (v w:V K) : (dyad v w).trace=dot v w := Matrix.trace_vecMulVec _ _
theorem dyad_mul (a b c d:V K) : dyad a b*dyad c d=dot b c • dyad a d := by
  unfold dyad dot;rw [Matrix.vecMulVec_mul_vecMulVec,Matrix.vecMulVec_smul]
theorem dot_symm (a b:V K) : dot a b=dot b a := dotProduct_comm _ _

theorem jpol (a b:V K) : J (pol a) (pol b)=
    dot a b • (dyad a b+dyad b a) - (dot a b^2/4) • (1:M K) := by
  rw [J,proj,pol,pol,dyad_mul,dyad_mul,dot_symm b a]
  simp only [smul_add,Matrix.trace_add,Matrix.trace_smul,tr_dyad,smul_eq_mul,dot_symm b a]
  congr 2 <;>ring

theorem r_harmonic (a b c d:V K) :
    glue (pol a) (pol b) (pol c) (pol d)=
    2*dot a b*dot c d*(dot a c*dot b d+dot a d*dot b c)-(dot a b)^2*(dot c d)^2/2 := by
  rw [glue,jpol,jpol]
  simp only [sub_mul,mul_sub,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
    Matrix.trace_sub,Matrix.trace_add,Matrix.trace_smul,dyad_mul,tr_dyad,smul_eq_mul,
    Matrix.trace_one,Fintype.card_fin,Nat.cast_ofNat]
  rw [dot_symm b a,dot_symm d c];ring

def Y₁₁ (σ τ:K) := σ+τ-1/4

/-- The SO(8) harmonic σ+τ−1/4 follows from the actual intermediate-state
sum, not from importing a Clebsch/Gegenbauer table. If each vector is null,
pol is traceless and this is the physical polarized channel. -/
theorem stripped (a b c d:V K) (h:dot a b*dot c d≠0) :
    glue (pol a) (pol b) (pol c) (pol d)/(dot a b*dot c d)^2=
      2*Y₁₁ (dot a c*dot b d/(dot a b*dot c d)) (dot a d*dot b c/(dot a b*dot c d)) := by
  rw [r_harmonic,Y₁₁];field_simp [h,left_ne_zero_of_mul h,right_ne_zero_of_mul h] <;>ring

theorem reflection_nonnegative (A B:ProtectedThreePoint.Polar) : 0≤glue A.val B.val A.val B.val := by
  rw [←complete A.symm B.symm A.symm B.symm]
  exact Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun j _=>mul_self_nonneg _

#print axioms complete
#print axioms stripped
end
end AdS4CFT3.StressGlue
