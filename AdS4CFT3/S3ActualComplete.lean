import AdS4CFT3.S3ModesDense
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
/-! # Passing from matrix-coefficient completeness to actual differential modes
Finite Lagrange interpolation expresses each coefficient as an explicit finite
combination of the genuine (1,t)-row modes on which Dirac and curl act. -/
noncomputable section
namespace AdS4CFT3.OneLoop.MatrixModes
open Polynomial MeasureTheory AdS4CFT3.OneLoop.Frame
open scoped Quaternion
def actual (t : ℂ) (r s : ℕ) : CC :=
  ⟨fun q => mode 1 t r s q.val,(((aCL 1 t).continuous.pow r).mul ((bCL 1 t).continuous.pow s)).comp continuous_subtype_val⟩
def actualSpan : Submodule ℂ CC := Submodule.span ℂ {f | ∃t r s,f=actual t r s}
private theorem af (x y:ℂ) (q:H) :
    aCL x y q=x*((q.re:ℂ)-Complex.I*q.imK)+y*(-Complex.I*q.imI+q.imJ) := rfl
private theorem bf (x y:ℂ) (q:H) :
    bCL x y q=x*(-Complex.I*q.imI-q.imJ)+y*((q.re:ℂ)+Complex.I*q.imK) := rfl
private theorem evaluated (q:S3) (t:ℂ) (r s:ℕ) :
    (p (qa q) (qb q) (qc q) (qd q) r s).eval t=actual t r s q := by
  unfold p;simp only [eval_mul,eval_pow,eval_add,eval_C,eval_X]
  change (aCL 1 0 q.val+t*aCL 0 1 q.val)^r*(bCL 1 0 q.val+t*bCL 0 1 q.val)^s=
    (aCL 1 t q.val)^r*(bCL 1 t q.val)^s
  simp [af,bf]
theorem coeff_at (q:S3) (r s m:ℕ) :
    (p qa qb qc qd r s).coeff m q=(p (qa q) (qb q) (qc q) (qd q) r s).coeff m := by
  let ev:= (ContinuousMap.evalAlgHom ℂ ℂ q).toRingHom
  have h : (p qa qb qc qd r s).map ev=p (qa q) (qb q) (qc q) (qd q) r s := by simp [p,ev]
  change ev ((p qa qb qc qd r s).coeff m)=_
  simpa only [coeff_map] using congrArg (fun z:ℂ[X]=>z.coeff m) h
private theorem deg_p (a b c d : ℂ) (r s : ℕ) : (p a b c d r s).natDegree≤r+s := by
  have h1 (u v:ℂ) : (C u+X*C v).natDegree≤1 := by
    apply (natDegree_add_le _ _).trans; apply max_le (by simp)
    exact (natDegree_mul_le.trans (by simp))
  unfold p
  apply natDegree_mul_le.trans
  exact Nat.add_le_add (natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left r (h1 a c)))
    (natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left s (h1 b d)))
theorem coefficient_beyond (r s m:ℕ) (h:r+s<m) : (p qa qb qc qd r s).coeff m=0 := by
  ext q;rw [coeff_at];exact coeff_eq_zero_of_natDegree_lt ((deg_p ..).trans_lt h)
def node {n:ℕ} (i:Fin n) : ℂ := (i.val:ℂ)
theorem interpolation_le (n r s m : ℕ) (hdeg:r+s≤n) :
    (p qa qb qc qd r s).coeff m=
      ∑i : Fin (n+1),(Lagrange.basis Finset.univ node i).coeff m • actual (node i) r s := by
  ext q
  let P:=p (qa q) (qb q) (qc q) (qd q) r s
  have hin : Function.Injective (@node (n+1)) := by
    intro a b e;apply Fin.ext;unfold node at e;exact_mod_cast e
  have hd : P.degree<(Finset.univ : Finset (Fin (n+1))).card := by
    simp only [Finset.card_univ,Fintype.card_fin]
    apply degree_le_natDegree.trans_lt;exact_mod_cast Nat.lt_succ_of_le ((deg_p (qa q) (qb q) (qc q) (qd q) r s).trans hdeg)
  have h:=congrArg (fun z:ℂ[X]=>z.coeff m) (Lagrange.eq_interpolate hin.injOn hd)
  simp only [Lagrange.interpolate_apply,finsetSum_coeff,coeff_C_mul,P,evaluated] at h
  simpa only [coeff_at,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,mul_comm] using h
theorem interpolation (r s m : ℕ) :
    (p qa qb qc qd r s).coeff m=
      ∑i : Fin (r+s+1),(Lagrange.basis Finset.univ node i).coeff m • actual (node i) r s := by
  ext q
  let P:=p (qa q) (qb q) (qc q) (qd q) r s
  have hin : Function.Injective (@node (r+s+1)) := by
    intro a b e;apply Fin.ext;unfold node at e;exact_mod_cast e
  have hd : P.degree<(Finset.univ : Finset (Fin (r+s+1))).card := by
    simp only [Finset.card_univ,Fintype.card_fin]
    apply degree_le_natDegree.trans_lt;exact_mod_cast Nat.lt_succ_of_le (deg_p ..)
  have h:=congrArg (fun z:ℂ[X]=>z.coeff m) (Lagrange.eq_interpolate hin.injOn hd)
  simp only [Lagrange.interpolate_apply,finsetSum_coeff,coeff_C_mul,P,evaluated] at h
  simpa only [coeff_at,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,mul_comm] using h
theorem actual_modes_dense : Dense (actualSpan : Set CC) := by
  apply matrix_modes_dense.mono
  apply Submodule.span_le.mpr
  rintro _ ⟨r,s,m,rfl⟩;rw [interpolation]
  apply actualSpan.sum_mem;intro i _
  exact actualSpan.smul_mem _ (Submodule.subset_span ⟨node i,r,s,rfl⟩)

local instance : MeasurableSpace H := borel H
local instance : BorelSpace H := ⟨rfl⟩
def area : Measure S3 := (volume:Measure H).toSphere
instance : IsFiniteMeasure area := by unfold area;infer_instance
def actualL2 : Submodule ℂ (Lp ℂ 2 area) := actualSpan.map (ContinuousMap.toLp 2 area ℂ).toLinearMap
theorem actual_L2_complete : actualL2.topologicalClosure=⊤ := by
  let T : CC →L[ℂ] Lp ℂ 2 area := ContinuousMap.toLp 2 area ℂ
  have hd : DenseRange T := ContinuousMap.toLp_denseRange ℂ area ℂ (by norm_num)
  exact SetLike.ext' (hd.dense_image T.continuous actual_modes_dense).closure_eq
#print axioms actual_L2_complete
end AdS4CFT3.OneLoop.MatrixModes

