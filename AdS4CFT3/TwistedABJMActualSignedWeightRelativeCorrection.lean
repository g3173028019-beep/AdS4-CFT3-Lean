import AdS4CFT3.TwistedABJMActualComplexWeightFactorCorrection
import AdS4CFT3.TwistedABJMActualJacobianComplexCorrection
/-! # Exact complex original fixed-g/integer-flux orbital correction

For balanced integral twists, use compatible logarithmic gauge half
lifts, whose change to the chosen representative leaves the true
weight unchanged. The full original ratio is exactly the true gauge
ratio raised to g−1 times the four actual Ramond ratios to their
integer exponents. Suppose the complex gauge ratio error bG and
each matter product ratio error bM are ≤1/2. Then the exact complex
weight ratio error is bounded by
  (1+2bG)^|g−1| (1+2bM)^(Σ|1−g−n_a|) −1.
The previously derived actual physical factors supply bG and bM,
with the true determinant ratio controlled by the same-preconditioned
derivative variation. This is phase-sensitive, unlike pressure
modulus transfer. Uniform smallness for a candidate family and a
separate omitted-orbit bound is still necessary for a lower bound on
the complete signed index.
-/
noncomputable section
open scoped Classical NNReal
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

def actualFluxExponentNatAbsSum(g:ℕ)(n:Fin 4→ℤ):ℕ:=
  ∑a:Fin 4,(1-(g:ℤ)-n a).natAbs

def actualSignedWeightRelativeBudget(g:ℕ)(n:Fin 4→ℤ)(bG bM:ℝ):ℝ:=
  (1+2*bG)^((g:ℤ)-1).natAbs*(1+2*bM)^(actualFluxExponentNatAbsSum g n)-1

theorem actual_signed_weight_ratio_factorization(g:ℕ)(n:Fin 4→ℤ)
    (Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(l w:CoeffPoint N):
    rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint w)/
      rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint l)=
      (physicalGaugeFactor k τ Y (actualExpCartanLogPoint w)/
        physicalGaugeFactor k τ Y (actualExpCartanLogPoint l))^((g:ℤ)-1)*
      ∏a:Fin 4,(liftedMatterProducts H (actualLogLowerHalf w) (actualLogUpperHalf w) a/
        liftedMatterProducts H (actualLogLowerHalf l) (actualLogUpperHalf l) a)^(1-(g:ℤ)-n a):=by
  rw [actual_log_half_lifts_representative_weight g n Bn w,actual_log_half_lifts_representative_weight g n Bn l]
  unfold actualAllGenusLiftedTerm
  rw [mul_div_mul_comm,←div_zpow,←Finset.prod_div_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro a _
  rw [div_zpow]

theorem actual_signed_weight_relative_correction_bound(g:ℕ)(n:Fin 4→ℤ)
    (Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(l w:CoeffPoint N)
    {bG bM:ℝ}(bG0:0≤bG)(bM0:0≤bM)(bGh:bG≤1/2)(bMh:bM≤1/2)
    (G:‖physicalGaugeFactor k τ Y (actualExpCartanLogPoint w)/
      physicalGaugeFactor k τ Y (actualExpCartanLogPoint l)-1‖≤bG)
    (M:∀a:Fin 4,‖liftedMatterProducts H (actualLogLowerHalf w) (actualLogUpperHalf w) a/
      liftedMatterProducts H (actualLogLowerHalf l) (actualLogUpperHalf l) a-1‖≤bM):
    ‖rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint w)/
      rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint l)-1‖≤
      actualSignedWeightRelativeBudget g n bG bM:=by
  rw [actual_signed_weight_ratio_factorization g n Bn l w]
  let x:=physicalGaugeFactor k τ Y (actualExpCartanLogPoint w)/
    physicalGaugeFactor k τ Y (actualExpCartanLogPoint l)
  let y(a:Fin 4):ℂ:=liftedMatterProducts H (actualLogLowerHalf w) (actualLogUpperHalf w) a/
    liftedMatterProducts H (actualLogLowerHalf l) (actualLogUpperHalf l) a
  let e(a:Fin 4):ℤ:=1-(g:ℤ)-n a
  let aG:ℝ:=(1+2*bG)^((g:ℤ)-1).natAbs-1
  let aM:ℝ:=(1+2*bM)^(actualFluxExponentNatAbsSum g n)-1
  have X:‖x^((g:ℤ)-1)-1‖≤aG:=complex_relative_integer_power_deviation x bGh G _
  have Y':‖(∏a:Fin 4,y a^e a)-1‖≤aM:=
    complex_finite_integer_product_deviation univ y e bMh bM0 (fun a _=>M a)
  have aG0:0≤aG:=sub_nonneg.mpr (one_le_pow₀ (by linarith))
  have aM0:0≤aM:=sub_nonneg.mpr (one_le_pow₀ (by linarith))
  change ‖x^((g:ℤ)-1)*(∏a:Fin 4,y a^e a)-1‖≤_
  exact (relative_product_deviation aG0 aM0 X Y').trans_eq (by
    unfold aG aM actualSignedWeightRelativeBudget; ring)

theorem actual_physical_signed_weight_correction_from_jacobian_and_letters(g:ℕ)(n:Fin 4→ℤ)
    (Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(HL:PhysicalHalfLift Y H)(ny:∀a,Y a≠0)
    (l w:CoeffPoint N)(R:actualLogChartRegular Y l)(W:actualLogChartRegular Y w)
    (B:CoeffPoint N→L[ℂ]CoeffPoint N){c:ℝ≥0}(c1:c<1)
    (Q:‖ContinuousLinearMap.id ℂ (CoeffPoint N)-B.comp
      (fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l)‖₊≤c)
    {K h qC qW:ℝ}(K0:0≤K)(h0:0≤h)(h1:h≤1)(qC0:0≤qC)(qW0:0≤qW)(qCh:qC≤1/2)
    (Deriv:‖fderiv ℂ (actualLogMultiplicativeResidual k τ Y) w-
      fderiv ℂ (actualLogMultiplicativeResidual k τ Y) l‖≤K)
    (D:‖w-l‖≤h)(QC:actualNormalizedChiralRelativeErrors Y l w qC)
    (L:actualVectorRelativeErrors (lowerTuple (actualExpCartanLogPoint l))
      (lowerTuple (actualExpCartanLogPoint w)) qW)
    (U:actualVectorRelativeErrors (upperTuple (actualExpCartanLogPoint l))
      (upperTuple (actualExpCartanLogPoint w)) qW)
    (Wh:actualCombinedVectorRelativeBudget N qW≤1/2)
    (Gh:actualGaugeRelativeBudget N ((1+‖B‖*K/(1-(c:ℝ)))^(2*N)-1) qW≤1/2)
    (Mh:actualRamondProductRelativeBudget N h qC≤1/2):
    ‖rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint w)/
      rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint l)-1‖≤
      actualSignedWeightRelativeBudget g n
        (actualGaugeRelativeBudget N ((1+‖B‖*K/(1-(c:ℝ)))^(2*N)-1) qW)
        (actualRamondProductRelativeBudget N h qC):=by
  let bJ:ℝ:=(1+‖B‖*K/(1-(c:ℝ)))^(2*N)-1
  let bG:=actualGaugeRelativeBudget N bJ qW
  let bM:=actualRamondProductRelativeBudget N h qC
  have J:=actual_original_jacobian_complex_ratio_correction ny l w R W B c1 Q K0 Deriv
  have J0:0≤bJ:=(norm_nonneg _).trans J
  have G:=actual_gauge_complex_relative_budget l w J0 qW0 J L U Wh
  have M(a:Fin 4):‖liftedMatterProducts H (actualLogLowerHalf w) (actualLogUpperHalf w) a/
      liftedMatterProducts H (actualLogLowerHalf l) (actualLogUpperHalf l) a-1‖≤bM:=
    actual_ramond_product_complex_relative_budget HL ny l w R W h0 h1 D qC0 qCh QC a
  have G0:0≤bG:=(norm_nonneg _).trans G
  have M0:0≤bM:=(norm_nonneg _).trans (M 0)
  exact actual_signed_weight_relative_correction_bound g n Bn l w G0 M0 Gh Mh G M

#print axioms actual_physical_signed_weight_correction_from_jacobian_and_letters
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
