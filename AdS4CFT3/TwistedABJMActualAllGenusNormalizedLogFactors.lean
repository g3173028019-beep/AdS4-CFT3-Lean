import AdS4CFT3.TwistedABJMActualHandleNormalizedLogFactors
import AdS4CFT3.TwistedABJMQuantitativeRadialEdge
import AdS4CFT3.TwistedABJMFullAllGenusQuotientSum
/-! # Exact normalized modulus of the original integer-flux Ramond weight

On physical unit fugacities, for BOTH matter doublets the actual
Ramond lift factor has log modulus
  (Re v_j − Re u_i)/2 − log|1−L_a|,
where L is the normalized letter (r/Y₀,r/Y₁,Y₂r,Y₃r).
For the lower doublet the actual squared lift ratio is L_a⁻¹,
and the inverse divisor contributes the compensating log |L_a|.
No square-root branch is chosen in this real log modulus identity.

With the original unsquared gauge factor, arbitrary fixed genus
and integer magnetic flux then give exactly
 log|W_{g,n}|=(g−1)(log|det J|−log Weyl_lower−log Weyl_upper)
 + Σ_a (1−g−n_a) [N/2 Σ(v.re−u.re)−logDivisorSum_a].
The formula concerns the true Ramond lifted original weight. It
also holds at regular distinct off-shell candidates with nonzero
original Jacobian determinant.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex Matrix
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

def actualFlavorDivisorLogSum(Y:Flavors)(l:CoeffPoint N)(a:Fin 4):ℝ:=
  ∑i:Fin N,∑j:Fin N,Real.log ‖normalizedMatterFactor Y (actualLogChartRatio l (.inl i) (.inr j)) a‖

def actualRelativeRadialLogSum(l:CoeffPoint N):ℝ:=
  (∑j:Fin N,(l (.inr j)).re)-(∑i:Fin N,(l (.inl i)).re)

theorem actual_ramond_pair_log_modulus(U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)
    (HL:PhysicalHalfLift Y H)(l:CoeffPoint N)(R:actualLogChartRegular Y l)(i j:Fin N)(a:Fin 4):
    Real.log ‖liftedRamond H (chosenLowerGaugeLift (actualExpCartanLogPoint l) i)
      (chosenUpperGaugeLift (actualExpCartanLogPoint l) j) a‖=
      ((l (.inr j)).re-(l (.inl i)).re)/2-
        Real.log ‖normalizedMatterFactor Y (actualLogChartRatio l (.inl i) (.inr j)) a‖:=by
  let z:=actualExpCartanLogPoint l
  let p:=chosenLowerGaugeLift z i
  let q:=chosenUpperGaugeLift z j
  let t:=actualLogChartRatio l (.inl i) (.inr j)
  let L:=normalizedLetter Y t a
  let S:=physicalHalfRatio H p q a
  have nx:z (.inl i)≠0:=R.1 i
  have nz:z (.inr j)≠0:=R.2.1 j
  have TR:regular Y t:=by dsimp [t];rw [actual_log_chart_ratio_eq];exact R.2.2 i j
  have Tn:t≠0:=Complex.exp_ne_zero _
  have Ln:L≠0:=by
    have M:‖L‖=‖t‖:=normalizedLetter_unit_modulus Y t U a
    apply norm_ne_zero_iff.mp; rw [M]; exact norm_ne_zero_iff.mpr Tn
  have Dn:1-L≠0:=actual_normalized_matter_factor_nonzero Y t ny TR a
  have M:Real.log ‖L‖=(l (.inr j)).re-(l (.inl i)).re:=by
    rw [show ‖L‖=‖t‖ from normalizedLetter_unit_modulus Y t U a]
    simp [t,actualLogChartRatio,Complex.norm_exp,Complex.sub_re]
  have Sq:S^2=if a.val<2 then Y a*(z (.inl i)/z (.inr j)) else Y a*(z (.inr j)/z (.inl i)):=
    physical_halfRatio_square HL (chosenLowerGaugeLift_square z i) (chosenUpperGaugeLift_square z j) a
  have invT:z (.inl i)/z (.inr j)=t⁻¹:=by
    rw [show t=z (.inr j)/z (.inl i) from actual_log_chart_ratio_eq l (.inl i) (.inr j)]
    rw [inv_div]
  have eqT:z (.inr j)/z (.inl i)=t:=(actual_log_chart_ratio_eq l (.inl i) (.inr j)).symm
  have E:S^2=if a.val<2 then L⁻¹ else L:=by
    rw [Sq,invT,eqT]
    fin_cases a <;> simp [L,normalizedLetter,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]
  have Sn:S≠0:=by
    intro bad
    rw [bad,zero_pow (by decide)] at E
    by_cases A:a.val<2
    · simp only [if_pos A] at E
      exact (inv_ne_zero Ln) E.symm
    · simp only [if_neg A] at E
      exact Ln E.symm
  have Ds:1-S^2≠0:=by
    rw [E]
    by_cases A:a.val<2
    · rw [if_pos A]
      intro F
      have T:1=L⁻¹:=sub_eq_zero.mp F
      apply Dn
      have G:=congrArg Inv.inv T
      have G':(1:ℂ)=L:=by simpa using G
      exact sub_eq_zero.mpr G'
    · simpa only [if_neg A] using Dn
  have logSq:Real.log ‖S^2‖=2*Real.log ‖S‖:=by rw [norm_pow,Real.log_pow];norm_num
  change Real.log ‖S/(1-S^2)‖=((l (.inr j)).re-(l (.inl i)).re)/2-Real.log ‖1-L‖
  rw [norm_div,Real.log_div (norm_ne_zero_iff.mpr Sn) (norm_ne_zero_iff.mpr Ds)]
  by_cases A:a.val<2
  · rw [if_pos A] at E
    have F:1-S^2= -(1-L)/L:=by rw [E];field_simp [Ln] <;> ring
    rw [E,norm_inv,Real.log_inv] at logSq
    rw [F,norm_div,norm_neg,Real.log_div (norm_ne_zero_iff.mpr Dn) (norm_ne_zero_iff.mpr Ln)]
    linarith
  · rw [if_neg A] at E
    rw [E] at logSq ⊢
    linarith

theorem actual_ramond_matter_log_modulus(U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)
    (HL:PhysicalHalfLift Y H)(l:CoeffPoint N)(R:actualLogChartRegular Y l)(a:Fin 4):
    Real.log ‖liftedMatterProducts H (chosenLowerGaugeLift (actualExpCartanLogPoint l))
      (chosenUpperGaugeLift (actualExpCartanLogPoint l)) a‖=
      (N:ℝ)/2*actualRelativeRadialLogSum l-actualFlavorDivisorLogSum Y l a:=by
  let z:=actualExpCartanLogPoint l
  let f(i j:Fin N):ℂ:=liftedRamond H (chosenLowerGaugeLift z i) (chosenUpperGaugeLift z j) a
  have nz(i j:Fin N):f i j≠0:=
    lifted_pair_nonzero HL (chosenLowerGaugeLift_square z i) (chosenUpperGaugeLift_square z j)
      (R.1 i) (R.2.1 j) (regular_homogeneous_edge (R.1 i) (R.2.2 i j)) a
  change Real.log ‖∏i:Fin N,∏j:Fin N,f i j‖=_
  rw [complex_log_norm_prod _ _ (fun i _=>prod_ne_zero_iff.mpr (fun j _=>nz i j))]
  have row(i:Fin N):Real.log ‖∏j:Fin N,f i j‖=∑j:Fin N,Real.log ‖f i j‖:=
    complex_log_norm_prod _ _ (fun j _=>nz i j)
  have pair(i j:Fin N):Real.log ‖f i j‖=
      ((l (.inr j)).re-(l (.inl i)).re)/2-
        Real.log ‖normalizedMatterFactor Y (actualLogChartRatio l (.inl i) (.inr j)) a‖:=
    actual_ramond_pair_log_modulus U ny HL l R i j a
  simp_rw [row,pair]
  unfold actualRelativeRadialLogSum actualFlavorDivisorLogSum
  simp only [sum_sub_distrib]
  simp_rw [←Finset.sum_div]
  simp only [sum_sub_distrib,Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum]
  ring

theorem actual_gauge_log_modulus_expansion(l:CoeffPoint N)(R:actualLogChartRegular Y l)(X:actualLogChartDistinct l)
    (J:(originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint l))).det≠0):
    Real.log ‖physicalGaugeFactor k τ Y (actualExpCartanLogPoint l)‖=
      Real.log ‖(originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint l))).det‖-
      actualVectorLogSum (lowerTuple (actualExpCartanLogPoint l))-actualVectorLogSum (upperTuple (actualExpCartanLogPoint l)):=by
  let z:=actualExpCartanLogPoint l
  have L:vectorWeyl (lowerTuple z)≠0:=prod_ne_zero_iff.mpr (fun i _=>prod_ne_zero_iff.mpr
    (fun j _=>actual_vector_entry_nonzero _ X.1 R.1 i j))
  have U':vectorWeyl (upperTuple z)≠0:=prod_ne_zero_iff.mpr (fun i _=>prod_ne_zero_iff.mpr
    (fun j _=>actual_vector_entry_nonzero _ X.2 R.2.1 i j))
  unfold physicalGaugeFactor
  rw [norm_div,Real.log_div (norm_ne_zero_iff.mpr J) (norm_ne_zero_iff.mpr (mul_ne_zero L U')),
    norm_mul,Real.log_mul (norm_ne_zero_iff.mpr L) (norm_ne_zero_iff.mpr U'),
    actual_vector_log_expansion _ X.1 R.1,actual_vector_log_expansion _ X.2 R.2.1]
  ring

theorem actual_all_genus_weight_log_modulus(g:ℕ)(n:Fin 4→ℤ)
    (U:∀a,‖Y a‖=1)(ny:∀a,Y a≠0)(HL:PhysicalHalfLift Y H)
    (l:CoeffPoint N)(R:actualLogChartRegular Y l)(X:actualLogChartDistinct l)
    (J:(originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint l))).det≠0):
    Real.log ‖rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint l)‖=
      ((g:ℝ)-1)*(Real.log ‖(originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint l))
        (upperTuple (actualExpCartanLogPoint l))).det‖-
        actualVectorLogSum (lowerTuple (actualExpCartanLogPoint l))-actualVectorLogSum (upperTuple (actualExpCartanLogPoint l)))+
      ∑a:Fin 4,(1-(g:ℝ)-(n a:ℝ))*((N:ℝ)/2*actualRelativeRadialLogSum l-actualFlavorDivisorLogSum Y l a):=by
  let z:=actualExpCartanLogPoint l
  let G:=physicalGaugeFactor k τ Y z
  let M(a:Fin 4):ℂ:=liftedMatterProducts H (chosenLowerGaugeLift z) (chosenUpperGaugeLift z) a
  have Gn:G≠0:=by
    unfold G physicalGaugeFactor
    exact div_ne_zero J (mul_ne_zero (prod_ne_zero_iff.mpr (fun i _=>prod_ne_zero_iff.mpr
      (fun j _=>actual_vector_entry_nonzero _ X.1 R.1 i j))) (prod_ne_zero_iff.mpr (fun i _=>prod_ne_zero_iff.mpr
      (fun j _=>actual_vector_entry_nonzero _ X.2 R.2.1 i j))))
  have Mn(a:Fin 4):M a≠0:=liftedMatterProducts_nonzero HL (chosenLowerGaugeLift_square z)
    (chosenUpperGaugeLift_square z) R.1 R.2.1 (fun i j=>regular_homogeneous_edge (R.1 i) (R.2.2 i j)) a
  have PP:∏a:Fin 4,M a^(1-(g:ℤ)-n a)≠0:=prod_ne_zero_iff.mpr (fun a _=>zpow_ne_zero _ (Mn a))
  change Real.log ‖G^((g:ℤ)-1)*(∏a:Fin 4,M a^(1-(g:ℤ)-n a))‖=_
  rw [norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (zpow_ne_zero _ Gn)) (norm_ne_zero_iff.mpr PP),
    norm_zpow,Real.log_zpow,complex_log_norm_prod _ _ (fun a _=>zpow_ne_zero _ (Mn a))]
  have F(a:Fin 4):Real.log ‖M a^(1-(g:ℤ)-n a)‖=
      (1-(g:ℝ)-(n a:ℝ))*((N:ℝ)/2*actualRelativeRadialLogSum l-actualFlavorDivisorLogSum Y l a):=by
    rw [norm_zpow,Real.log_zpow]
    push_cast
    rw [show Real.log ‖M a‖=_ from actual_ramond_matter_log_modulus U ny HL l R a]
  simp only [F,Int.cast_sub,Int.cast_natCast,Int.cast_one]
  rw [show Real.log ‖G‖=_ from actual_gauge_log_modulus_expansion l R X J]
#print axioms actual_all_genus_weight_log_modulus
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
