import AdS4CFT3.ChargedGaussian
import AdS4CFT3.FieldPolynomial

/-! # Charge decomposition of the full real SO(8) field functional -/
namespace AdS4CFT3.SO8Fields
open RPolarization RChargeVertex ChargedGaussian MesonGaussian FieldPolynomial MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {ι:Type*} [Fintype ι]
abbrev Sample (ι:Type*) := ι×Idx→ℂ

/-- The three SU(4) field pieces of the canonically normalized real observable. -/
def piece (u:ι→ℂ) (H S:M4) (z:Sample ι) : Fin 3→ℂ :=
  ![2*neutralQuad H (Z u z),plus S (Z u z),conj (plus S (Z u z))]
def charge : Fin 3→ℤ := ![0,2,-2]
def op (u:ι→ℂ) (H S:M4) (z:Sample ι) := ∑ i,piece u H S z i

theorem hermitian_value {H:M4} (hH:H.IsHermitian) (z:Idx→ℂ) :
    conj (neutralQuad H z)=neutralQuad H z := by
  simp only [neutralQuad,map_sum,map_mul,Complex.conj_conj]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _
  rw [show conj (H j i)=H i j from hH.apply i j];ring

/-- This is exactly twice the actual real quadratic form on Re z, Im z,
as required for unit covariance on the eight canonically normalized fields. -/
theorem op_coordinates (u:ι→ℂ) (H:Neutral) (S:Charged) (z:Sample ι) :
    op u H.val S.val z= (2*realQuad (block H.val+charged S.val) (Z u z):ℝ) := by
  have hh:=congrArg Complex.im (hermitian_value H.herm (Z u z))
  simp only [Complex.conj_im] at hh
  simp only [op,Fin.sum_univ_three,piece,Matrix.cons_val_zero,Matrix.cons_val_one,vtwo,fields]
  apply Complex.ext <;> simp <;>linarith

theorem piece_poly (u:ι→ℂ) (H S:M4) (i:Fin 3) : Poly (ι×Idx) (fun z=>piece u H S z i) := by
  have hn : Poly (ι×Idx) (fun z=>neutralQuad H (Z u z)) :=
    sumP Finset.univ _ fun a _=>sumP Finset.univ _ fun b _=>
      FieldPolynomial.mul (FieldPolynomial.mul (conjugate (fieldP _)) (constP _)) (fieldP _)
  have hp : Poly (ι×Idx) (fun z=>plus S (Z u z)) :=
    sumP Finset.univ _ fun a _=>sumP Finset.univ _ fun b _=>
      FieldPolynomial.mul (FieldPolynomial.mul (fieldP _) (constP _)) (fieldP _)
  fin_cases i
  · exact Poly.scale 2 hn
  · exact hp
  · exact conjugate hp

theorem Z_rotate (t:Circle) (u:ι→ℂ) (z:Sample ι) : Z u (rotate t z)=fun i=>(t:ℂ)*Z u z i := by
  funext i;simp only [Z,field,rotate,Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;ring

theorem phase_piece (t:Circle) (u:ι→ℂ) (H S:M4) (z:Sample ι) (i:Fin 3) :
    piece u H S (rotate t z) i=(t:ℂ)^(charge i)*piece u H S z i := by
  have hu : conj (t:ℂ)*(t:ℂ)=1 := by rw [←Circle.coe_inv_eq_conj,Circle.coe_inv,inv_mul_cancel₀ t.coe_ne_zero]
  have hs:=phase H S (Z u z) (t:ℂ) hu
  unfold piece;rw [Z_rotate,hs.1,hs.2]
  fin_cases i <;> simp [charge,vtwo,map_pow,←Circle.coe_inv_eq_conj,inv_pow]

structure Data (ι:Type*) where
  u : ι→ℂ
  H : Neutral
  S : Charged

def part (A:Data ι) (i:Fin 3) := fun z=>piece A.u A.H.val A.S.val z i
def resp (A B C:Data ι) (i j k:Fin 3) := ∫z,part A i z*part B j z*part C k z ∂samples (ι×Idx)
def full (A B C:Data ι) := ∫z,op A.u A.H.val A.S.val z*op B.u B.H.val B.S.val z*
  op C.u C.H.val C.S.val z ∂samples (ι×Idx)

theorem component_rule (A B C:Data ι) (i j k:Fin 3) (hq:charge i+charge j+charge k≠0) :
    resp A B C i j k=0 := by
  apply selection (FieldPolynomial.mul (FieldPolynomial.mul (piece_poly _ _ _ i) (piece_poly _ _ _ j))
    (piece_poly _ _ _ k)) hq
  intro t z
  simp only [phase_piece,zpow_add₀ t.coe_ne_zero];ring

/-- Only seven of 27 ordered U(1) components survive: 000 and the six
orderings of the neutral, +2, −2 traceless tensors. -/
theorem split (A B C:Data ι) :
    full A B C=resp A B C 0 0 0+resp A B C 0 1 2+resp A B C 0 2 1+
      resp A B C 1 0 2+resp A B C 2 0 1+resp A B C 1 2 0+resp A B C 2 1 0 := by
  let f (i j k:Fin 3) (z:Sample ι):=part A i z*part B j z*part C k z
  have hi i j k : Integrable (f i j k) (samples (ι×Idx)) :=
    intg (FieldPolynomial.mul (FieldPolynomial.mul (piece_poly _ _ _ i) (piece_poly _ _ _ j)) (piece_poly _ _ _ k))
  have hw z : op A.u A.H.val A.S.val z*op B.u B.H.val B.S.val z*op C.u C.H.val C.S.val z=
      ∑ i,∑ j,∑ k,f i j k z := by
    simp only [op,Fin.sum_univ_three,f,part];ring
  rw [full];simp_rw [hw,integral_finsetSum _ (fun i _=>integrable_finsetSum _ fun j _=>integrable_finsetSum _ fun k _=>hi i j k),
    integral_finsetSum _ (fun j _=>integrable_finsetSum _ fun k _=>hi _ j k),
    integral_finsetSum _ (fun k _=>hi _ _ k)]
  change (∑i,∑j,∑k,resp A B C i j k)=_
  have hv i j k : resp A B C i j k=if charge i+charge j+charge k=0 then resp A B C i j k else 0:=by
    split_ifs with h
    · rfl
    · exact component_rule _ _ _ _ _ _ h
  conv_lhs=>arg 2;ext i;arg 2;ext j;arg 2;ext k;rw [hv]
  simp only [Fin.sum_univ_three,charge,Matrix.cons_val_zero,Matrix.cons_val_one,vtwo]
  norm_num <;>ring

#print axioms split
end
end AdS4CFT3.SO8Fields
