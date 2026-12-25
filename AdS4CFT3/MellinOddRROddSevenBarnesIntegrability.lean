import AdS4CFT3.MellinOddRROddSevenLiteralMatch
/-!
# Actual contour integrability follows from its positive Barnes expansion

The explicit Barnes resolvent theorem already supplies
the integrated row as a nonzero sum of positive Gamma
coefficients. A nonintegrable Bochner kernel integrates to
zero; hence the ordinary integrability premise in the
literal source-to-spin match is redundant. This uses no
assumed OPE coefficient or further asymptotic bound.
-/
namespace AdS4CFT3.MellinOddRROddSevenBarnesIntegrability
open Real Finset MeasureTheory
open MellinOddRROddAnalyticInputs (BarnesInput barnesKernel)
open MellinOddRROddSevenBarnesCrossing (ker)
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
noncomputable section

def coef (n k j:ℕ):ℝ:=
  Gamma (7/2+(j:ℝ))^2*Gamma (7/2+(n:ℝ))^2/
    (Gamma (7+(n:ℝ)+j)*(poch ((k:ℚ)+4) (j+1):ℝ))

theorem coef_pos (n k j:ℕ):0<coef n k j:=by
  unfold coef
  have F:0<(poch ((k:ℚ)+4) (j+1):ℝ):=by
    exact_mod_cast positive (by positivity:0<(k:ℚ)+4) (j+1)
  have A:0<Gamma (7/2+(j:ℝ)):=Gamma_pos_of_pos (by positivity)
  have B:0<Gamma (7/2+(n:ℝ)):=Gamma_pos_of_pos (by positivity)
  have C:0<Gamma (7+(n:ℝ)+j):=Gamma_pos_of_pos (by positivity)
  positivity

theorem coef_sum_pos (B:BarnesInput) (n k:ℕ):0<∑'j,coef n k j:=by
  have S:Summable (coef n k):=(B n k).1
  have H:=S.sum_le_tsum {0} (fun j _=>(coef_pos n k j).le)
  rw [sum_singleton] at H
  exact (coef_pos n k 0).trans_le H

theorem kernel_integrable (B:BarnesInput) (n k:ℕ):Integrable (barnesKernel n k):=by
  by_contra H
  have E: (1/(2*π:ℂ))*(∫y:ℝ,barnesKernel n k y)=((∑'j,coef n k j:ℝ):ℂ):=(B n k).2
  rw [integral_undef H,mul_zero] at E
  have T:=congrArg Complex.re E
  simp only [Complex.zero_re,Complex.ofReal_re] at T
  exact (coef_sum_pos B n k).ne' T.symm

theorem actual (B:BarnesInput) (n k:ℕ):Integrable (ker false n k):=by
  unfold ker
  simp only [Bool.false_eq_true,ite_false]
  exact (kernel_integrable B n k).div_const _

#print axioms actual
end
end AdS4CFT3.MellinOddRROddSevenBarnesIntegrability
