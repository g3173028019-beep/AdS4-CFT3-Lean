import AdS4CFT3.D4FluxHalfBPSLaguerreGram
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Absolute radial L² normalization from the actual continuous oscillator measure

In the two-dimensional zero-angular-momentum sector, the radial measure
is r dr, not dr. Change variables x=r² in the Bochner integral and reduce
the positive measure e^{-x} dx to its honest gamma moments. Combined
with the finite Gram proof this gives every overlap (including off
diagonals) and a nonzero norm for each radial state. -/
noncomputable section
namespace AdS4CFT3.D4FluxHalfBPSLaguerreMeasure
open MeasureTheory Set
open D4FluxHalfBPSRadialLaguerre (P wave poly coeff gaussian shape)
open D4FluxHalfBPSLaguerreGram (gram mono)
def moment (d:ℕ) (x:ℝ):ℝ:=Real.exp (-x)*x^d
theorem exists_moment (d:ℕ):IntegrableOn (moment d) (Ioi 0) := by
  have E:=Real.GammaIntegral_convergent (s:=(d:ℝ)+1) (by positivity)
  unfold moment
  simpa [Real.rpow_natCast,mul_comm] using E
theorem true_moment (d:ℕ):(∫x in Ioi (0:ℝ),moment d x)=(d.factorial:ℝ) := by
  have E:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(d:ℝ)+1) (r:=1) (by positivity) (by norm_num)
  simpa [moment,Real.rpow_natCast,Real.Gamma_nat_eq_factorial,mul_comm] using E
def weighted (n m:ℕ) (x:ℝ):ℝ:=Real.exp (-x)*(poly n).eval x*(poly m).eval x
def doubleSum (n m:ℕ) (x:ℝ):ℝ:=
  ∑j∈Finset.range (m+1),∑i∈Finset.range (n+1),(coeff m j*coeff n i)*moment (j+i) x
theorem evaluate (n:ℕ) (x:ℝ):(poly n).eval x=∑i∈Finset.range (n+1),coeff n i*x^i:=by
  simp [poly,Polynomial.eval_finsetSum]
theorem expand (n m:ℕ) (x:ℝ):weighted n m x=doubleSum n m x:=by
  unfold weighted doubleSum
  rw [evaluate,evaluate,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j _
  simp only [Finset.mul_sum,Finset.sum_mul,moment,pow_add]
  apply Finset.sum_congr rfl;intro i _;ring
theorem integrable (n m:ℕ):IntegrableOn (weighted n m) (Ioi 0) := by
  simp_rw [show weighted n m=doubleSum n m from funext (expand n m)];unfold doubleSum
  apply integrable_finsetSum;intro j _
  apply integrable_finsetSum;intro i _
  exact (exists_moment (j+i)).const_mul _
theorem gram_integral (n m:ℕ):(∫x in Ioi (0:ℝ),weighted n m x)=gram n m := by
  simp_rw [expand,doubleSum]
  rw [integral_finsetSum _ (fun j _=>integrable_finsetSum _ (fun i _=>(exists_moment (j+i)).const_mul _))]
  rw [gram];apply Finset.sum_congr rfl;intro j _
  rw [integral_finsetSum _ (fun i _=>(exists_moment (j+i)).const_mul _),mono,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  rw [integral_const_mul,true_moment];ring
theorem two_factors (x:ℝ):gaussian x*gaussian x=Real.exp (-x):=by
  rw [gaussian,←Real.exp_add];congr 1;ring
theorem square_substitution (n m:ℕ) (r:ℝ):weighted n m (r^2)=wave n r*wave m r := by
  rw [weighted,←two_factors];unfold wave shape;ring
def overlap (n m:ℕ):ℝ:=∫r in Ioi (0:ℝ),r*wave n r*wave m r
theorem radial (n m:ℕ):overlap n m=if n=m then 1/2 else 0 := by
  have E:=integral_comp_rpow_Ioi_of_pos (g:=weighted n m) (by norm_num : 0<(2:ℝ))
  have H:(∫r in Ioi (0:ℝ),2*(r*wave n r*wave m r))=gram n m:=by
    rw [←gram_integral,←E]
    apply setIntegral_congr_fun measurableSet_Ioi;intro x _
    norm_num [Real.rpow_two,square_substitution,smul_eq_mul];ring
  rw [integral_const_mul,D4FluxHalfBPSLaguerreGram.orthonormal] at H
  unfold overlap;split_ifs at H ⊢ <;>linarith
theorem positive (n:ℕ):0<overlap n n:=by rw [radial,if_pos rfl];norm_num
end AdS4CFT3.D4FluxHalfBPSLaguerreMeasure
#print axioms AdS4CFT3.D4FluxHalfBPSLaguerreMeasure.radial
