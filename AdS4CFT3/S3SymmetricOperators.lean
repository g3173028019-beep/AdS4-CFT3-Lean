import AdS4CFT3.S3SkewFrame
/-! # Genuine symmetry of geometric Dirac/curl on the round L² polynomial core
The measure, geometric connection, quaternionic directional derivatives and
integration by parts have all been implemented independently. -/
noncomputable section
namespace AdS4CFT3.OneLoop.S3Skew
open AdS4CFT3.OneLoop.Frame AdS4CFT3.OneLoop.MatrixModes AdS4CFT3.SphereHilbertCasimir
open MvPolynomial Matrix Complex MeasureTheory
open scoped InnerProductSpace
def pDirac (v:Fin 2→MP) : Fin 2→MP :=
  ![C I*J 0 (v 1)+J 1 (v 1)+C I*J 2 (v 0)+C (3/2:ℂ)*v 0,
    C I*J 0 (v 0)-J 1 (v 0)-C I*J 2 (v 1)+C (3/2:ℂ)*v 1]
def pCurl (v:Fin 3→MP) : Fin 3→MP :=
  ![C 2*v 0-J 1 (v 2)+J 2 (v 1),C 2*v 1-J 2 (v 0)+J 0 (v 2),C 2*v 2-J 0 (v 1)+J 1 (v 0)]
theorem geometric_dirac_polynomial (v:Fin 2→MP) {q:H} (hq:‖q‖=1) :
    geometricDirac (fun j=>ambient (v j)) q=(fun j=>ambient (pDirac v j) q) := by
  funext j;fin_cases j <;> simp [geometricDirac,round_spin_connection hq,clif,Fin.sum_univ_three,
    mulVec,dotProduct,Fin.sum_univ_two,Matrix.one_apply,pDirac,frame_polynomial,ambient] <;> ring
theorem geometric_curl_polynomial (v:Fin 3→MP) {q:H} (hq:‖q‖=1) :
    geoCurl (fromCart (fun j=>ambient (v j))) q=(fun j=>ambient (pCurl v j) q) := by
  have hn:q≠0:=by intro e;simp [e] at hq
  rw [fromCart_curl hn (fun j=>ambient_diff _ _)]
  funext j;fin_cases j <;> simp [cartCurl,pCurl,frame_polynomial,ambient]
/-- L² product of body-frame components, using the actual round angular measure. -/
def parts {n:ℕ} (v w:Fin n→MP) : ℂ := ∑i,AdS4CFT3.OneLoop.S3Skew.pair (v i) (w i)
private theorem lin_left_add (p q r:MP): S3Skew.pair (p+q) r=S3Skew.pair p r+S3Skew.pair q r := by
  simp [pair_euclidean,SphereHilbertCasimir.pair,inner_add_left]
private theorem lin_left_sub (p q r:MP): S3Skew.pair (p-q) r=S3Skew.pair p r-S3Skew.pair q r := by
  simp [pair_euclidean,SphereHilbertCasimir.pair,inner_sub_left]
private theorem lin_right_add (p q r:MP): S3Skew.pair p (q+r)=S3Skew.pair p q+S3Skew.pair p r := by
  simp [pair_euclidean,SphereHilbertCasimir.pair,inner_add_right]
private theorem lin_right_sub (p q r:MP): S3Skew.pair p (q-r)=S3Skew.pair p q-S3Skew.pair p r := by
  simp [pair_euclidean,SphereHilbertCasimir.pair,inner_sub_right]
private theorem lin_left_C (c:ℂ) (p q:MP): S3Skew.pair (C c*p) q=star c*S3Skew.pair p q := by
  simp [pair_euclidean,SphereHilbertCasimir.pair,←smul_eq_C_mul,inner_smul_left]
private theorem lin_right_C (c:ℂ) (p q:MP): S3Skew.pair p (C c*q)=c*S3Skew.pair p q := by
  simp [pair_euclidean,SphereHilbertCasimir.pair,←smul_eq_C_mul,inner_smul_right]
private theorem moveJ (i:Fin 3) (p q:MP) : S3Skew.pair (J i p) q= -S3Skew.pair p (J i q) := by
  linear_combination skew i p q
theorem dirac_symmetric (v w:Fin 2→MP) : parts (pDirac v) w=parts v (pDirac w) := by
  simp [parts,pDirac,Fin.sum_univ_two,lin_left_add,lin_left_sub,lin_right_add,
    lin_right_sub,lin_left_C,lin_right_C,moveJ,Complex.star_def]
  ring
theorem curl_symmetric (v w:Fin 3→MP) : parts (pCurl v) w=parts v (pCurl w) := by
  simp [parts,pCurl,Fin.sum_univ_three,lin_left_add,lin_left_sub,lin_right_add,
    lin_right_sub,lin_left_C,lin_right_C,moveJ,Complex.star_def]
  ring
#print axioms geometric_dirac_polynomial
#print axioms geometric_curl_polynomial
#print axioms dirac_symmetric
#print axioms curl_symmetric
end AdS4CFT3.OneLoop.S3Skew
