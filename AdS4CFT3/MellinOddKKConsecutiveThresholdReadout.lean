import AdS4CFT3.MellinOddKKConsecutiveThresholdBasis
import AdS4CFT3.MellinOddKKThresholdChargeRank
/-!
# Exact seven-channel determinant on consecutive physical charges

Sample seven adjacent physical odd charges p,p+2,…,p+12, rather than
the more separated charge/spin Gram diagonal. The independent contour
and the dynamical Barnes/Mack reconstruction both enter. A fixed
charge-independent Vandermonde numerator and the explicit positive
finite-charge denominators determine the actual determinant.
-/
namespace AdS4CFT3.MellinOddKKConsecutiveThresholdReadout
open Finset Matrix
open MellinOddKKConsecutiveThresholdBasis (Mat B)
open MellinOddKKPrimaryExactProfile (R)
open MellinOddKKChargeSpinHankelMeasure (h pos)
open MellinOddKKCrossedContourThreshold (rising_pos)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKChargeReadout (spectrum)
noncomputable section

def data (b:ℕ) (l:Fin 7→ℕ):Mat:=fun i j=>spectrum (oddCharge (b+i.val)) 0 (l j)
def t (b:ℕ) (l:Fin 7→ℕ) (j:Fin 7):ℕ:=b+1+2*l j
def col (b:ℕ) (l:Fin 7→ℕ) (j:Fin 7):ℚ:=R 6 ((t b l j:ℚ)+1)*h (2*l j)/h (t b l j)
def row (b:ℕ) (i:Fin 7):ℚ:=h (b+i.val+1)

theorem col_pos (b:ℕ) (l:Fin 7→ℕ) (j:Fin 7):0<col b l j:=by
  unfold col;exact div_pos (mul_pos (rising_pos _ (by positivity)) (pos _)) (pos _)

theorem normalized (b:ℕ) (l:Fin 7→ℕ) (allowed:∀j,l j≤6):
    diagonal (row b)*data b l*diagonal (col b l)=B*(vandermonde (fun j=>(t b l j:ℚ))).transpose :=by
  ext i j
  rw [mul_diagonal,diagonal_mul,Matrix.mul_apply]
  simp only [transpose_apply,vandermonde_apply,data,MellinOddKKSixthSpinTwelveRay.complete_spin _ _ (allowed _),
    MellinOddKKChargeSpinHankelMeasure.measure_ratio]
  have e:b+i.val+1+2*l j=t b l j+i.val:=by unfold t;omega
  rw [e,MellinOddKKConsecutiveThresholdBasis.shift,←MellinOddKKConsecutiveThresholdBasis.clear _ (Nat.cast_nonneg _)]
  unfold row col
  field_simp [(pos (b+i.val+1)).ne',(pos (2*l j)).ne',(pos (t b l j)).ne',
    (rising_pos i (show 0<(t b l j:ℚ)+1 by positivity)).ne'] <;> ring

def flux (b:ℕ) (l:Fin 7→ℕ):ℚ:=(∏i,row b i)*(∏i,col b l i)
def vander (l:Fin 7→ℕ):ℚ:=∏i:Fin 7,∏j∈Ioi i,((2:ℚ)*l j-2*l i)

theorem flux_pos (b:ℕ) (l:Fin 7→ℕ):0<flux b l:=mul_pos
  (Finset.prod_pos fun i _=>pos (b+i.val+1)) (Finset.prod_pos fun i _=>col_pos b l i)

theorem evaluated (b:ℕ) (l:Fin 7→ℕ) (allowed:∀j,l j≤6):
    (data b l).det=B.det*vander l/flux b l :=by
  have E:=congrArg Matrix.det (normalized b l allowed)
  simp only [det_mul,det_diagonal,det_transpose,det_vandermonde] at E
  have v (i j:Fin 7):(t b l j:ℚ)-(t b l i:ℚ)=(2:ℚ)*l j-2*l i:=by unfold t;push_cast;ring
  simp only [v] at E
  apply (eq_div_iff (flux_pos b l).ne').2
  unfold flux vander;linear_combination E

theorem nonsingular (b:ℕ) {l:Fin 7→ℕ} (inj:Function.Injective l) (allowed:∀j,l j≤6):(data b l).det≠0 :=by
  have V:vander l≠0:=by
    apply Finset.prod_ne_zero_iff.mpr;intro i _;apply Finset.prod_ne_zero_iff.mpr;intro j hj
    have ne:l j≠l i:=inj.ne (mem_Ioi.mp hj).ne'
    intro h;apply ne;exact_mod_cast (show (l j:ℚ)=(l i:ℚ) by linarith only [h])
  rw [evaluated b l allowed];exact div_ne_zero (mul_ne_zero (by rw [MellinOddKKConsecutiveThresholdBasis.determinant];norm_num) V) (flux_pos b l).ne'

theorem seven_real (b:ℕ):((data b (fun i=>i.val)).map (fun x:ℚ=>(x:ℝ))).rank=7 :=by
  let A:=data b (fun i=>i.val)
  have h:A.det≠0:=nonsingular b Fin.val_injective (fun i=>by have:=i.isLt;omega)
  have hz:(A.map (fun x:ℚ=>(x:ℝ))).det≠0:=by rw [←Rat.cast_det];exact_mod_cast h
  exact (Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.mpr hz))).trans (Fintype.card_fin _)

#print axioms evaluated
#print axioms seven_real
end
end AdS4CFT3.MellinOddKKConsecutiveThresholdReadout
