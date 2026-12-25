import AdS4CFT3.TwistedABJMActualSplitBaryonicSourceLimit
import AdS4CFT3.TwistedABJMActualAllGenusNormalizedLogFactors
/-! # Actual original Ramond difference-flux coefficient

The envelope derivative is the log modulus of the literal original
microscopic matter ratio. On the same active original Cartan root,
changing balanced integer flux by (+1,+1,-1,-1) cancels the entire
gauge determinant, Weyl measure, relative radial monomial, and all
other flux exponents in the log-weight difference. The remaining
four normalized chiral divisor logs are exactly the negative of
the original real matter row sum. Thus the preceding source limit
gives a genuine physical log-weight *difference*, for any genus
and initial flux, not the absolute universal handle coefficient.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Finset Filter Complex
open AdS4CFT3.Twisted.CyclicSector
variable {N k:ℕ}

theorem actual_split_paired_original_matter_log(θ:Fin 4→ℝ)(P:∀i,0<θ i∧θ i<Real.pi)
    (Bal:∑i:Fin 4,θ i=2*Real.pi)(x δ:ActualPairedRealPoint N)
    (OK:δ∈actualSplitPairedAllowed N (actualSplitLowerAngle θ) (actualSplitUpperAngle θ))
    (i j:Fin N):
    let w:=actualSplitPairedCartan k (actualSplitAngleCenter θ) x δ
    Real.log ‖matter (actualPhysicalAngleFugacity θ) (actualLogChartRatio w (.inl i) (.inr j))‖=
      actualSplitPairedR (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) x δ i j:=by
  dsimp only
  let w:=actualSplitPairedCartan k (actualSplitAngleCenter θ) x δ
  let s:=actualFixedAngleLogPoint (actualPairedAngleAvg δ i j) (actualPairedRadialDiff x i j)
  have Strip:actualSplitNaturalStrip (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) s:=
    (actual_split_allowed_angle_strip _ _ _ _).mpr
      (actual_split_paired_angle_allowed_avg _ _ δ OK i j)
  have E:=actual_split_physical_log_exp θ P Bal s Strip
  have Z:actualLogChartRatio w (.inl i) (.inr j)=Complex.exp (s+I*(actualSplitAngleCenter θ:ℂ)):=by
    unfold actualLogChartRatio
    have F:=actual_split_paired_cartan_shifted_pair k θ x δ i j
    change actualSplitShiftedPair θ w i j=s at F
    unfold actualSplitShiftedPair at F
    congr 1
    linear_combination F
  rw [Z,←E,Complex.norm_exp,Real.log_exp]
  rfl

theorem actual_split_paired_original_divisor_difference(θ:Fin 4→ℝ)(P:∀i,0<θ i∧θ i<Real.pi)
    (Bal:∑i:Fin 4,θ i=2*Real.pi)(x δ:ActualPairedRealPoint N)
    (OK:δ∈actualSplitPairedAllowed N (actualSplitLowerAngle θ) (actualSplitUpperAngle θ)):
    let w:=actualSplitPairedCartan k (actualSplitAngleCenter θ) x δ
    let Y:=actualPhysicalAngleFugacity θ
    actualFlavorDivisorLogSum Y w 2+actualFlavorDivisorLogSum Y w 3-
      actualFlavorDivisorLogSum Y w 0-actualFlavorDivisorLogSum Y w 1=
      ∑i:Fin N,∑j:Fin N,actualSplitPairedR (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) x δ i j:=by
  dsimp only
  let w:=actualSplitPairedCartan k (actualSplitAngleCenter θ) x δ
  let Y:=actualPhysicalAngleFugacity θ
  have R:=actual_split_strip_original_regular θ P Bal w (actual_split_paired_cartan_in_strip k θ x δ OK)
  have Yn:∀a,Y a≠0:=fun _=>Complex.exp_ne_zero _
  let F(i j:Fin N)(a:Fin 4):ℝ:=Real.log ‖normalizedMatterFactor Y (actualLogChartRatio w (.inl i) (.inr j)) a‖
  have H(i j:Fin N):F i j 2+F i j 3-F i j 0-F i j 1=
      actualSplitPairedR (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) x δ i j:=by
    have T:=actual_split_paired_original_matter_log (k:=k) θ P Bal x δ OK i j
    change Real.log ‖matter Y (actualLogChartRatio w (.inl i) (.inr j))‖=_ at T
    have Reg:regular Y (actualLogChartRatio w (.inl i) (.inr j)):=by rw [actual_log_chart_ratio_eq];exact R.2.2 i j
    have Nz(a:Fin 4):normalizedMatterFactor Y (actualLogChartRatio w (.inl i) (.inr j)) a≠0:=
      actual_normalized_matter_factor_nonzero Y _ Yn Reg a
    rw [actual_normalized_matter_factorization Y _ Yn,norm_div,
      Real.log_div (norm_ne_zero_iff.mpr (mul_ne_zero (Nz 2) (Nz 3)))
        (norm_ne_zero_iff.mpr (mul_ne_zero (Nz 0) (Nz 1))),
      norm_mul,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (Nz 2)) (norm_ne_zero_iff.mpr (Nz 3)),
      Real.log_mul (norm_ne_zero_iff.mpr (Nz 0)) (norm_ne_zero_iff.mpr (Nz 1))] at T
    unfold F
    linarith
  change (∑i:Fin N,∑j:Fin N,F i j 2)+(∑i:Fin N,∑j:Fin N,F i j 3)-
      (∑i:Fin N,∑j:Fin N,F i j 0)-(∑i:Fin N,∑j:Fin N,F i j 1)=_
  simp_rw [←Finset.sum_add_distrib,←Finset.sum_sub_distrib,H]

def actualSplitBaryonicFlux:Fin 4→ℤ:=![1,1,-1,-1]

theorem actual_split_original_baryonic_flux_log_change(hN:0<N)(hk:0<k)(θ:Fin 4→ℝ)
    (P:∀i,0<θ i∧θ i<Real.pi)(Bal:∑i:Fin 4,θ i=2*Real.pi)
    (S:ActualSplitControlledSaddle N k (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) (actualSplitAngleCenter θ))
    (g:ℕ)(n:Fin 4→ℤ)(H:Flavors)(HL:PhysicalHalfLift (actualPhysicalAngleFugacity θ) H):
    let x:=actualSplitPhysicalRadialPoint hN S
    let w:=actualSplitPairedCartan k (actualSplitAngleCenter θ) x S.δ
    let Y:=actualPhysicalAngleFugacity θ
    Real.log ‖rootRepresentativeWeight g (n+actualSplitBaryonicFlux) k 1 Y H (actualExpCartanLogPoint w)‖-
      Real.log ‖rootRepresentativeWeight g n k 1 Y H (actualExpCartanLogPoint w)‖=
      -(∑i:Fin N,∑j:Fin N,actualSplitPairedR (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) x S.δ i j):=by
  dsimp only
  let x:=actualSplitPhysicalRadialPoint hN S
  let w:=actualSplitPairedCartan k (actualSplitAngleCenter θ) x S.δ
  let z:=actualExpCartanLogPoint w
  let Y:=actualPhysicalAngleFugacity θ
  have A:=actual_split_physical_active_of_saddle hN hk θ P Bal S
  change ActiveOriginalVacuum k 1 Y z at A
  have R:actualLogChartRegular Y w:=A.1.2.2.1
  have X:actualLogChartDistinct w:=⟨A.1.1,A.1.2.1⟩
  have J:(originalJacobian k 1 Y (lowerTuple z) (upperTuple z)).det≠0:=by
    intro E
    apply A.2
    simp [handleElement,E]
  have U:∀a,‖Y a‖=1:=by
    intro a
    unfold Y actualPhysicalAngleFugacity
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have Yn:∀a,Y a≠0:=fun _=>Complex.exp_ne_zero _
  have E1:=actual_all_genus_weight_log_modulus g (n+actualSplitBaryonicFlux) U Yn HL w R X J
  have E0:=actual_all_genus_weight_log_modulus g n U Yn HL w R X J
  change Real.log ‖rootRepresentativeWeight g (n+actualSplitBaryonicFlux) k 1 Y H z‖-
    Real.log ‖rootRepresentativeWeight g n k 1 Y H z‖=_
  rw [E1,E0]
  have Q:=actual_split_paired_original_divisor_difference (k:=k) θ P Bal x S.δ (actual_split_saddle_allowed S)
  change actualFlavorDivisorLogSum Y w 2+actualFlavorDivisorLogSum Y w 3-
    actualFlavorDivisorLogSum Y w 0-actualFlavorDivisorLogSum Y w 1=_ at Q
  rw [←Q]
  simp only [Fin.sum_univ_four,Pi.add_apply,Int.cast_add,actualSplitBaryonicFlux]
  norm_num
  ring


theorem actual_split_original_baryonic_flux_limit(k:ℕ)(hk:0<k)(θ:Fin 4→ℝ)
    (P:∀i,0<θ i∧θ i<Real.pi)(Bal:∑i:Fin 4,θ i=2*Real.pi)
    (S:∀m:ℕ,ActualSplitControlledSaddle (m+1) k (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) (actualSplitAngleCenter θ))
    (g:ℕ)(n:Fin 4→ℤ)(H:Flavors)(HL:PhysicalHalfLift (actualPhysicalAngleFugacity θ) H):
    Tendsto (fun m:ℕ=>
      let x:=actualSplitPhysicalRadialPoint (Nat.succ_pos m) (S m)
      let w:=actualSplitPairedCartan k (actualSplitAngleCenter θ) x (S m).δ
      let Y:=actualPhysicalAngleFugacity θ
      (Real.log ‖rootRepresentativeWeight g (n+actualSplitBaryonicFlux) k 1 Y H (actualExpCartanLogPoint w)‖-
        Real.log ‖rootRepresentativeWeight g n k 1 Y H (actualExpCartanLogPoint w)‖)/
          (((m+1:ℕ):ℝ)*Real.sqrt ((m+1:ℕ):ℝ))) atTop
      (𝓝 (-(Real.sqrt (2*(k:ℝ)*(∏i:Fin 4,θ i))/3)*
        (1/θ 0+1/θ 1-1/θ 2-1/θ 3))) :=by
  let a:=actualSplitLowerAngle θ
  let b:=actualSplitUpperAngle θ
  let d:=actualSplitAngleCenter θ
  let D:=actualSplitOrderedCharges θ
  obtain ⟨Hpos,Hord,Hbal⟩:=actual_split_ordered_charges θ P Bal
  obtain ⟨A,B,C,F⟩:=actual_split_physical_charge_center θ Bal
  change D.a=a+d at A
  change D.b=Real.pi-a+d at B
  change D.c=b-d at C
  change D.d=Real.pi-b-d at F
  have BL:D.b<Real.pi:=max_lt (P 0).2 (P 1).2
  have BU:D.d<Real.pi:=max_lt (P 2).2 (P 3).2
  have Dom:d∈actualSplitBaryonicDomain a b:=by
    refine ⟨?_,?_⟩
    · change -min a b<d
      rcases le_total a b with h|h
      · rw [min_eq_left h];linarith [A,Hpos.1]
      · rw [min_eq_right h];linarith [F,BU]
    · exact lt_min (by linarith [B,BL]) (by linarith [C,Hpos.2.2.1])
  have Prod:actualSplitBaryonicProd a b d=∏i:Fin 4,θ i:=by
    rw [Fin.prod_univ_four]
    have Q:actualSplitBaryonicProd a b d=D.prod:=by
      unfold actualSplitBaryonicProd AdS4CFT3.Twisted.Charges.prod
      rw [←A,←B,←C,←F]
    rw [Q]
    unfold D actualSplitOrderedCharges AdS4CFT3.Twisted.Charges.prod
    dsimp
    rcases le_total (θ 0) (θ 1) with h|h <;>rcases le_total (θ 2) (θ 3) with j|j
    · rw [min_eq_left h,max_eq_right h,min_eq_left j,max_eq_right j] <;>ring
    · rw [min_eq_left h,max_eq_right h,min_eq_right j,max_eq_left j] <;>ring
    · rw [min_eq_right h,max_eq_left h,min_eq_left j,max_eq_right j] <;>ring
    · rw [min_eq_right h,max_eq_left h,min_eq_right j,max_eq_left j] <;>ring
  have Inv:actualSplitBaryonicInverseDifference a b d=1/θ 0+1/θ 1-1/θ 2-1/θ 3:=by
    unfold actualSplitBaryonicInverseDifference
    rw [←A,←B,←C,←F]
    unfold D actualSplitOrderedCharges
    dsimp
    rcases le_total (θ 0) (θ 1) with h|h <;>rcases le_total (θ 2) (θ 3) with j|j
    · rw [min_eq_left h,max_eq_right h,min_eq_left j,max_eq_right j] <;>ring
    · rw [min_eq_left h,max_eq_right h,min_eq_right j,max_eq_left j] <;>ring
    · rw [min_eq_right h,max_eq_left h,min_eq_left j,max_eq_right j] <;>ring
    · rw [min_eq_right h,max_eq_left h,min_eq_right j,max_eq_left j] <;>ring
  have L0:=actual_split_baryonic_real_matter_rows_limit hk (actual_split_centered_parameters θ P Bal).1 Dom S
  have L:=L0.const_mul (-(2*Real.pi))
  change Tendsto _ atTop (𝓝 (-(2*Real.pi)*(actualSplitBaryonicContinuumValue k a b d/2*
    actualSplitBaryonicInverseDifference a b d))) at L
  have Q:-(2*Real.pi)*(actualSplitBaryonicContinuumValue k a b d/2*actualSplitBaryonicInverseDifference a b d)=
      -(Real.sqrt (2*(k:ℝ)*(∏i:Fin 4,θ i))/3)*(1/θ 0+1/θ 1-1/θ 2-1/θ 3):=by
    unfold actualSplitBaryonicContinuumValue
    rw [Prod,Inv]
    field_simp [Real.pi_ne_zero]
  rw [Q] at L
  apply L.congr
  intro m
  dsimp only
  rw [actual_split_original_baryonic_flux_log_change (Nat.succ_pos m) hk θ P Bal (S m) g n H HL]
  have M0:((m+1:ℕ):ℝ)≠0:=by positivity
  have R0:Real.sqrt ((m+1:ℕ):ℝ)≠0:=by positivity
  field_simp [Real.pi_ne_zero,M0,R0] <;>ring

#print axioms actual_split_original_baryonic_flux_limit

#print axioms actual_split_paired_original_matter_log
#print axioms actual_split_original_baryonic_flux_log_change
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
