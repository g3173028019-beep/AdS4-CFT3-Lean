import AdS4CFT3.S3Bogomolny
/-! # Single-spinor KWY vector-multiplet variation on the unit round sphere
Use the actual two Clifford matrices columns for the constant spinor (1,0).
Curvature is the nonabelian connection curvature in its noncoordinate frame.
Matrices are written anti-Hermitian (multiply the usual Hermitian fields by i).
The derivation does not infer a functional-integral localization theorem. -/
noncomputable section
namespace AdS4CFT3.OneLoop.BPS
open Frame Matrix MatrixModes Complex
open scoped Matrix
abbrev CM (N:ℕ):=Matrix (Fin N) (Fin N) ℂ
def pauli3 (j:Fin 3):Matrix (Fin 2) (Fin 2) ℂ:=(-I) • clif j
def pauli2 (j k:Fin 3):Matrix (Fin 2) (Fin 2) ℂ:=(1/2:ℂ) • (pauli3 j*pauli3 k-pauli3 k*pauli3 j)
theorem dual_clifford (i:Fin 3)(s:Fin 2) :
    (∑j:Fin 3,∑k:Fin 3,(eps j k i:ℂ)*pauli2 j k s 0/2)=clif i s 0 := by
  fin_cases i <;> fin_cases s <;>
    norm_num [Fin.sum_univ_three,Fin.sum_univ_two,eps,pauli2,pauli3,clif,Matrix.mul_apply,Complex.I_sq] <;> ring
def residual {N:ℕ}(A:Connection N)(s:M N)(i:Fin 3):M N:=cov A i s-magnetic A i
/-- δλ for the stabilizing spinor (1,0), after the proved Hodge-Clifford
contraction. The scalar term is the auxiliary field plus σ on a unit sphere. -/
def variation {N:ℕ}(A:Connection N)(s d:M N)(q:S3)(a:Fin 2):CM N :=
  -(if a=0 then evalM q.val (d+s) else 0)+∑i:Fin 3,clif i a 0 • evalM q.val (residual A s i)
def fixed {N:ℕ}(A:Connection N)(s d:M N):Prop:=∀(q:S3)(a:Fin 2), variation A s d q a=0
theorem variation_up {N:ℕ}(A:Connection N)(s d:M N)(q:S3):
    variation A s d q 0= -evalM q.val (d+s)+I • evalM q.val (residual A s 2) := by
  simp [variation,Fin.sum_univ_three,clif]
theorem variation_down {N:ℕ}(A:Connection N)(s d:M N)(q:S3):
    variation A s d q 1= -evalM q.val (residual A s 1)+I • evalM q.val (residual A s 0) := by
  simp [variation,Fin.sum_univ_three,clif];abel
private theorem skew_split {N:ℕ}{X Y:CM N}(hx:Xᴴ= -X)(hy:Yᴴ= -Y)
    (h:-X+I • Y=0):X=0 ∧ Y=0 := by
  have hc:=congrArg (fun M:CM N=>Mᴴ) h
  change (-X+I • Y)ᴴ=(0:CM N)ᴴ at hc
  simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_neg,Matrix.conjTranspose_smul,Matrix.conjTranspose_zero,
    hx,hy,neg_neg,Complex.star_def,Complex.conj_I,neg_smul,smul_neg] at hc
  have hdiff:X= -X:=add_right_cancel (hc.trans h.symm)
  have h0:X=0:=by
    apply Matrix.ext;intro j k
    have H:X j k= -(X j k):=congrArg (fun m:CM N=>m j k) hdiff
    change X j k=0;linear_combination (1/2:ℂ)*H
  have h1:I • Y=0:=by simpa [h0] using h
  exact ⟨h0,(smul_eq_zero.mp h1).resolve_left I_ne_zero⟩
theorem curvature_real {N:ℕ}(A:Connection N)(ha:compactReal A) (i:Fin 3):
    (magnetic A i)ᴴ= -magnetic A i := by
  have H(j k l:Fin 3):(F A j k l)ᴴ= -F A j k l:=by
    unfold F bracket
    simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,←md_dagger,
      ha j,ha k,ha l,map_neg,Matrix.mul_neg,Matrix.neg_mul,neg_neg]
    abel
  fin_cases i <;> apply H
theorem residual_real {N:ℕ}(A:Connection N)(ha:compactReal A){s:M N}(hs:sᴴ= -s)(i:Fin 3):
    (residual A s i)ᴴ= -residual A s i := by
  unfold residual;rw [Matrix.conjTranspose_sub,cov_dagger A ha,hs,curvature_real A ha]
  simp only [cov,bracket,map_neg,Matrix.mul_neg,Matrix.neg_mul];abel
theorem fixed_iff_bogomolny {N:ℕ}(A:Connection N)(ha:compactReal A)(s d:M N)(hs:sᴴ= -s)(hd:dᴴ= -d) :
    fixed A s d ↔ bogomolny A s ∧ ∀q:S3,evalM q.val d= -evalM q.val s := by
  have hr (i:Fin 3)(q:S3):(evalM q.val (residual A s i))ᴴ= -evalM q.val (residual A s i):=by
    rw [←evalM_dagger,residual_real _ ha hs,map_neg]
  have hx (q:S3):(evalM q.val (d+s))ᴴ= -evalM q.val (d+s):=by
    rw [←evalM_dagger,Matrix.conjTranspose_add,hs,hd,map_add,map_add,map_neg,map_neg];abel
  constructor
  · intro hw
    have hU (q:S3):evalM q.val (d+s)=0∧evalM q.val (residual A s 2)=0:=
      skew_split (hx q) (hr 2 q) ((variation_up A s d q).symm.trans (hw q 0))
    have hD (q:S3):evalM q.val (residual A s 1)=0∧evalM q.val (residual A s 0)=0:=
      skew_split (hr 1 q) (hr 0 q) ((variation_down A s d q).symm.trans (hw q 1))
    constructor
    · intro i q
      have hh:evalM q.val (residual A s i)=0:=by
        fin_cases i;exact (hD q).2;exact (hD q).1;exact (hU q).2
      exact (sub_eq_zero.mp (by simpa only [residual,map_sub] using hh)).symm
    · intro q;exact eq_neg_of_add_eq_zero_left (by simpa using (hU q).1)
  · rintro ⟨hb,hh⟩ q a
    have hr0 (i:Fin 3):evalM q.val (residual A s i)=0:=by
      rw [residual,map_sub,←hb i q,sub_self]
    fin_cases a
    · change variation A s d q 0=0
      simp only [variation_up,hr0,map_add,hh,neg_add_cancel,neg_zero,smul_zero,add_zero]
    · change variation A s d q 1=0
      simp only [variation_down,hr0,neg_zero,smul_zero,add_zero]
theorem vector_fixed_locus {N:ℕ}(A:Connection N)(ha:compactReal A)(s d:M N)(hs:sᴴ= -s)(hd:dᴴ= -d) :
    fixed A s d ↔ (∀(i:Fin 3)(q:S3),evalM q.val (magnetic A i)=0) ∧
      (∀(i:Fin 3)(q:S3),evalM q.val (cov A i s)=0) ∧ ∀q:S3,evalM q.val d= -evalM q.val s := by
  rw [fixed_iff_bogomolny A ha s d hs hd]
  constructor
  · rintro ⟨hb,haux⟩;obtain ⟨hf,hp⟩:=bogomolny_flat A ha s hb;exact ⟨hf,hp,haux⟩
  · rintro ⟨hf,hp,haux⟩;exact ⟨fun i q=>(hf i q).trans (hp i q).symm,haux⟩
#print axioms dual_clifford
#print axioms vector_fixed_locus
end AdS4CFT3.OneLoop.BPS
