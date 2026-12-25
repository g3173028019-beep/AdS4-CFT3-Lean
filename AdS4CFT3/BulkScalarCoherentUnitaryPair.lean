import AdS4CFT3.BulkScalarWeylRelative

/-!
# Exact comparison of two displaced vacuum density matrices

Simultaneous unitary conjugation preserves the regulated Umegaki trace.
Consequently comparison of two coherent states depends only on their
relative Weyl displacement U†V, and a scalar Weyl phase drops out of
both the density matrix and its logarithm. This is derived for actual
matrices, before a continuum modular-generator identification.
-/
noncomputable section
open Real Matrix ComplexConjugate
namespace AdS4CFT3.WeylRelative
variable {n : Type*} [Fintype n] [DecidableEq n]

def compare (p : n→ℝ) (V U : Matrix n n ℂ) := (trace
  (moved V (diagR p)*(moved V (diagR (logP p))-moved U (diagR (logP p))))).re

theorem moved_one (D : Matrix n n ℂ) : moved 1 D=D := by simp [moved]
theorem moved_mul (U V D : Matrix n n ℂ) : moved (U*V) D=moved U (moved V D) := by
  simp [moved,Matrix.conjTranspose_mul,Matrix.mul_assoc]
theorem moved_sub (W A B : Matrix n n ℂ) : moved W (A-B)=moved W A-moved W B := by
  unfold moved; rw [mul_sub,sub_mul]

theorem simultaneous_unitary (p : n→ℝ) (U V W : Matrix n n ℂ) (unit : W.conjTranspose*W=1) :
    compare p (W*V) (W*U)=compare p V U := by
  unfold compare; simp_rw [moved_mul,←moved_sub]
  rw [trace_moved_product W _ _ unit]

theorem relative_product (p : n→ℝ) (V U : Matrix n n ℂ) (left : U.conjTranspose*U=1) (right : U*U.conjTranspose=1) :
    compare p V U=traceRelative p (U.conjTranspose*V) := by
  have J:=simultaneous_unitary p U V U.conjTranspose (by simpa using right)
  rw [left] at J
  simpa [compare,traceRelative,moved_one] using J.symm

theorem scalar_phase (c : ℂ) (unit : c*star c=1) (W D : Matrix n n ℂ) :
    moved (c • W) D=moved W D := by
  unfold moved
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  rw [mul_comm,unit,one_smul]

theorem relative_phase (p : n→ℝ) (c : ℂ) (unit : c*star c=1) (U : Matrix n n ℂ) :
    traceRelative p (c • U)=traceRelative p U := by
  unfold traceRelative; rw [scalar_phase c unit U _,scalar_phase c unit U _]

theorem phase_cancelled (p : n→ℝ) (V U W : Matrix n n ℂ) (c : ℂ) (phase : c*star c=1)
    (left : U.conjTranspose*U=1) (right : U*U.conjTranspose=1) (groupLaw : U.conjTranspose*V=c • W) :
    compare p V U=traceRelative p W := by
  rw [relative_product p V U left right,groupLaw,relative_phase p c phase W]

theorem faithful_pair_iff (p : n→ℝ) (pp : ∀i,0<p i) (V U : Matrix n n ℂ)
    (Ul : U.conjTranspose*U=1) (Ur : U*U.conjTranspose=1)
    (Vl : V.conjTranspose*V=1) (Vr : V*V.conjTranspose=1) :
    compare p V U=0 ↔ ∀i j,(U.conjTranspose*V) i j≠0 → p i=p j := by
  let W:=U.conjTranspose*V
  have Wl : W.conjTranspose*W=1 := by
    unfold W; rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    calc _=V.conjTranspose*(U*U.conjTranspose)*V := by noncomm_ring
         _=_ := by rw [Ur]; simpa using Vl
  have Wr : W*W.conjTranspose=1 := by
    unfold W; rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    calc _=U.conjTranspose*(V*V.conjTranspose)*U := by noncomm_ring
         _=_ := by rw [Vr]; simpa using Ul
  rw [relative_product p V U Ul Ur]
  exact relative_zero_iff p pp W Wr Wl

#print axioms phase_cancelled
#print axioms faithful_pair_iff
end AdS4CFT3.WeylRelative
