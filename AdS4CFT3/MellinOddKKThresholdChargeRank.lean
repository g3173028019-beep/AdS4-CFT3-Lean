import AdS4CFT3.MellinOddKKChargeSpinHankelMeasure
import Mathlib.LinearAlgebra.Matrix.PosDef
/-!
# Strict rank of charge-resolved threshold data from independent contour moments

Use spin labels s_i and external charges b+s_i. After positive
row/column normalizations the measured threshold matrix is a real Gram
matrix for distinct monomials in the arcsine moment measure. Thus all
ordered principal determinants of the normalized matrix are positive,
and the original threshold data have full rank for any selected even
spins ≤10. In particular SIX independent charge/spin channels are
exhibited at q=0. This does not detect six individual eigenoperators.
-/
namespace AdS4CFT3.MellinOddKKThresholdChargeRank
open Real Polynomial Finset Matrix MeasureTheory
open MellinOddKKChargeSpinHankelMeasure (h pos x real_moment strict measured)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKChargeReadout (spectrum)
noncomputable section

def gram {k:ℕ} (n:ℕ) (s:Fin k→ℕ):Matrix (Fin k) (Fin k) ℝ:=fun i j=>(h (n+s i+s j):ℝ)
def wave {k:ℕ} (s:Fin k→ℕ) (a:Fin k→ℝ):ℝ[X]:=∑i,monomial (s i) (a i)

theorem nonzero_wave {k:ℕ} {s:Fin k→ℕ} (inj:Function.Injective s) {a:Fin k→ℝ} (nz:a≠0):wave s a≠0:=by
  intro eq;apply nz;funext i
  have g:=congrArg (fun P:ℝ[X]=>P.coeff (s i)) eq
  simpa [wave,finsetSum_coeff,coeff_monomial_apply,Finsupp.single_apply,inj.eq_iff] using g

theorem quadratic {k:ℕ} (n:ℕ) (s:Fin k→ℕ) (a:Fin k→ℝ) :
    (∫θ in 0..π,x θ^n*((wave s a).eval (x θ))^2)=π*(star a ⬝ᵥ (gram n s *ᵥ a)) := by
  have identity (θ:ℝ):x θ^n*((wave s a).eval (x θ))^2=
      ∑i,∑j,(a i*a j)*x θ^(n+s i+s j) := by
    simp only [wave,eval_finsetSum,eval_monomial,pow_two,Finset.sum_mul,Finset.mul_sum,pow_add]
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _;ring
  have c (i j:Fin k):Continuous (fun θ=>(a i*a j)*x θ^(n+s i+s j)):=by unfold x;fun_prop
  simp_rw [identity]
  rw [intervalIntegral.integral_finsetSum (fun i _=>(continuous_finsetSum _ (fun j _=>c i j)).intervalIntegrable ..)]
  simp_rw [intervalIntegral.integral_finsetSum (fun j _=>(c _ j).intervalIntegrable ..),
    intervalIntegral.integral_const_mul,real_moment]
  simp only [dotProduct,mulVec,gram,Pi.star_apply,star_trivial,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _;ring

theorem definite {k:ℕ} (n:ℕ) {s:Fin k→ℕ} (inj:Function.Injective s):(gram n s).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j;simp [gram,Matrix.conjTranspose_apply,add_assoc,add_comm,add_left_comm]
  · intro a nz
    have P:=strict n (nonzero_wave inj nz)
    rw [quadratic] at P
    exact pos_of_mul_pos_right P pi_pos.le

/-- Rows b+2ℓᵢ, columns spin 2ℓⱼ, raw normalized-primary convention. -/
def data {k:ℕ} (b:ℕ) (l:Fin k→ℕ):Matrix (Fin k) (Fin k) ℝ:=
  fun i j=>(spectrum (oddCharge (b+2*l i)) 0 (l j):ℝ)

theorem scaled {k:ℕ} (b:ℕ) {l:Fin k→ℕ} (inRange:∀j,l j≤5):
    diagonal (fun i=>(h (b+2*l i+1):ℝ))*data b l*diagonal (fun j=>(h (2*l j):ℝ))=
      gram (b+1) (fun i=>2*l i) := by
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [data,gram,measured _ _ (inRange j),Rat.cast_div,Rat.cast_mul]
  have v:(h (b+2*l i+1):ℝ)≠0:=by exact_mod_cast (pos _).ne'
  have w:(h (2*l j):ℝ)≠0:=by exact_mod_cast (pos _).ne'
  rw [show b+1+2*l i=b+2*l i+1 by omega];field_simp

theorem full_det {k:ℕ} (b:ℕ) {l:Fin k→ℕ} (inj:Function.Injective l) (small:∀i,l i≤5):
    0<(data b l).det := by
  have I:Function.Injective (fun i=>2*l i):=by
    intro i j E;change 2*l i=2*l j at E;exact inj (by omega)
  have D:=(definite (b+1) I).det_pos
  rw [←scaled b small,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal] at D
  have posh (t:ℕ):0<(h t:ℝ):=by exact_mod_cast pos t
  have row:0<∏i:Fin k,(h (b+2*l i+1):ℝ):=Finset.prod_pos fun _ _=>posh _
  have col:0<∏j:Fin k,(h (2*l j):ℝ):=Finset.prod_pos fun _ _=>posh _
  exact pos_of_mul_pos_right (pos_of_mul_pos_left D col.le) row.le

theorem full_rank {k:ℕ} (b:ℕ) {l:Fin k→ℕ} (inj:Function.Injective l) (small:∀i,l i≤5):
    (data b l).rank=k := by
  have unit:IsUnit (data b l):=(Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.mpr (full_det b inj small).ne')
  simpa only [Fintype.card_fin] using Matrix.rank_of_isUnit _ unit

theorem six_channels (b:ℕ):(data b (fun i:Fin 6=>i.val)).rank=6:=
  full_rank b Fin.val_injective (fun i=>by have:=i.isLt;omega)

#print axioms definite
#print axioms six_channels
end
end AdS4CFT3.MellinOddKKThresholdChargeRank
