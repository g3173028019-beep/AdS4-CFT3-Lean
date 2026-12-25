import AdS4CFT3.MellinOddKKSixthSpinTwelveRay
import AdS4CFT3.MellinOddKKChargeSpinHankelMeasure
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Block
/-!
# Fixed polynomial decoder for seven consecutive external KK charges

After the common physical denominator (z+1)₆ has been restored, the
ith consecutive-charge response, i=0,…,6, is the degree-six polynomial
(z+1/2)ᵢ(z+1+i)₆₋ᵢ. Rather than treating the OPE samples as an abstract
positive Gram matrix, their coefficient matrix is explicit and
nonsingular. The same decoder works at every starting physical charge.
-/
namespace AdS4CFT3.MellinOddKKConsecutiveThresholdBasis
open Finset Matrix
open MellinOddKKPrimaryExactProfile (R)
open MellinOddKKChargeSpinHankelMeasure (h cocycle)
open MellinOddKKCrossedContourThreshold (rising_pos)
abbrev Mat:=Matrix (Fin 7) (Fin 7) ℚ
def B:Mat:=![![720,1764,1624,735,175,21,1],
  ![360,1242,1334,1315/2,165,41/2,1],
  ![270,1953/2,4533/4,1187/2,623/4,20,1],
  ![225,3315/4,7949/8,4329/8,589/4,39/2,1],
  ![1575/8,11715/16,14297/16,997/2,279/2,19,1],
  ![2835/16,21213/32,13089/16,1855/4,265/2,37/2,1],
  ![10395/64,4881/8,12139/16,435,505/4,18,1]]
def L:Mat:=![![1,0,0,0,0,0,0],
  ![1/2,1,0,0,0,0,0],
  ![3/8,7/8,1,0,0,0,0],
  ![5/16,37/48,67/54,1,0,0,0],
  ![35/128,533/768,2233/1728,823/512,1,0,0],
  ![63/256,1627/2560,36971/28800,1247559/640000,12341/6250,1,0],
  ![231/1024,18107/30720,433451/345600,5479493/2560000,1850789/675000,218531/93312,1]]
def U:Mat:=![![720,1764,1624,735,175,21,1],
  ![0,360,522,290,155/2,10,1/2],
  ![0,0,135/2,513/8,357/16,27/8,3/16],
  ![0,0,0,25/3,185/36,25/24,5/72],
  ![0,0,0,0,1575/2048,1155/4096,105/4096],
  ![0,0,0,0,0,567/10000,189/20000],
  ![0,0,0,0,0,0,385/110592]]

theorem lu:B=L*U :=by ext i j;fin_cases i <;> fin_cases j <;> decide +kernel

theorem lower:L.IsLowerTriangular :=by
  intro i j h;fin_cases i <;> fin_cases j <;> first | decide +kernel | exact False.elim (by revert h;decide +kernel)
theorem upper:U.IsUpperTriangular :=by
  intro i j h;fin_cases i <;> fin_cases j <;> first | decide +kernel | exact False.elim (by revert h;decide +kernel)

theorem determinant:B.det=46414974375/2097152 :=by
  rw [lu,det_mul,det_of_isLowerTriangular L lower,det_of_isUpperTriangular upper];decide +kernel

theorem clear (i:Fin 7) {t:ℚ} (h0:0≤t):
    R i (t+1/2)/R i (t+1)*R 6 (t+1)=∑k:Fin 7,B i k*t^k.val :=by
  fin_cases i <;> norm_num [R,B,Fin.sum_univ_succ] <;> field_simp (disch:=positivity) <;> ring

theorem shift (n i:ℕ):h (n+i)=h n*R i ((n:ℚ)+1/2)/R i ((n:ℚ)+1) :=by
  unfold h;rw [cocycle n i,cocycle n i,add_comm (1/2:ℚ) _,add_comm (1:ℚ) _]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev];ring

#print axioms determinant
end AdS4CFT3.MellinOddKKConsecutiveThresholdBasis
