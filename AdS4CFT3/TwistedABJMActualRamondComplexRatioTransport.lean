import AdS4CFT3.TwistedABJMActualAllGenusNormalizedLogFactors
/-! # Signed physical Ramond transport between actual log configurations

Choose compatible gauge half-lifts exp(u_i/2), exp(v_j/2).
For every true normalized matter letter L_a at t=y/x, the actual
Ramond factor equals
  C_a exp((v_j−u_i)/2)/(1−L_a),
where C_a=−H_a⁻¹ for a=0,1 and C_a=H_a for a=2,3.
This is an exact COMPLEX identity, with the lower-doublet minus
sign and half-fugacity phase retained.

For balanced integral twist the original complete representative
weight is independent of these gauge half-lift signs. Comparing
two genuine log points, fixed C_a cancels from each Ramond ratio,
so the signed weight transport can be controlled via actual
normalized complex factor ratios rather than log-modulus alone.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

def actualLogLowerHalf(l:CoeffPoint N)(i:Fin N):ℂ:=Complex.exp (l (.inl i)/2)
def actualLogUpperHalf(l:CoeffPoint N)(j:Fin N):ℂ:=Complex.exp (l (.inr j)/2)
def actualRamondFixedPhase(H:Flavors)(a:Fin 4):ℂ:=if a.val<2 then -(H a)⁻¹ else H a

theorem actual_log_lower_half_square(l:CoeffPoint N)(i:Fin N):
    (actualLogLowerHalf l i)^2=lowerTuple (actualExpCartanLogPoint l) i:=by
  change (Complex.exp (l (.inl i)/2))^2=Complex.exp (l (.inl i))
  rw [←Complex.exp_natCast_mul]
  congr 1
  push_cast;ring

theorem actual_log_upper_half_square(l:CoeffPoint N)(j:Fin N):
    (actualLogUpperHalf l j)^2=upperTuple (actualExpCartanLogPoint l) j:=by
  change (Complex.exp (l (.inr j)/2))^2=Complex.exp (l (.inr j))
  rw [←Complex.exp_natCast_mul]
  congr 1
  push_cast;ring

theorem actual_log_half_lifts_representative_weight(g:ℕ)(n:Fin 4→ℤ)
    (B:∑a:Fin 4,n a=2*(1-(g:ℤ)))(l:CoeffPoint N):
    rootRepresentativeWeight g n k τ Y H (actualExpCartanLogPoint l)=
      actualAllGenusLiftedTerm g n k τ Y H (actualExpCartanLogPoint l)
        (actualLogLowerHalf l) (actualLogUpperHalf l):=
  actual_all_genus_independent_gauge_lifts g n B k τ Y H (actualExpCartanLogPoint l)
    (actualLogLowerHalf l) (chosenLowerGaugeLift (actualExpCartanLogPoint l))
    (actualLogUpperHalf l) (chosenUpperGaugeLift (actualExpCartanLogPoint l))
    (fun i=>(chosenLowerGaugeLift_square _ i).trans (actual_log_lower_half_square l i).symm)
    (fun j=>(chosenUpperGaugeLift_square _ j).trans (actual_log_upper_half_square l j).symm)
    (fun _=>Complex.exp_ne_zero _) (fun _=>Complex.exp_ne_zero _)

theorem actual_log_ramond_complex_normalization(HL:PhysicalHalfLift Y H)(ny:∀a,Y a≠0)
    (l:CoeffPoint N)(R:actualLogChartRegular Y l)(i j:Fin N)(a:Fin 4):
    liftedRamond H (actualLogLowerHalf l i) (actualLogUpperHalf l j) a=
      actualRamondFixedPhase H a*Complex.exp ((l (.inr j)-l (.inl i))/2)/
        normalizedMatterFactor Y (actualLogChartRatio l (.inl i) (.inr j)) a:=by
  let p:=actualLogLowerHalf l i
  let q:=actualLogUpperHalf l j
  let z:=actualExpCartanLogPoint l
  let t:=actualLogChartRatio l (.inl i) (.inr j)
  let x:=normalizedLetter Y t a
  let b:=Complex.exp ((l (.inr j)-l (.inl i))/2)
  let v:=physicalHalfRatio H p q a
  have hn:H a≠0:=half_lift_nonzero HL a
  have bn:b≠0:=Complex.exp_ne_zero _
  have pq:q/p=b:=by
    dsimp [q,p,b,actualLogLowerHalf,actualLogUpperHalf]
    rw [←Complex.exp_sub]
    congr 1;ring
  have qp:p/q=b⁻¹:=by rw [←pq,inv_div]
  have E:v^2=if a.val<2 then x⁻¹ else x:=by
    rw [show v^2=if a.val<2 then Y a*(z (.inl i)/z (.inr j)) else Y a*(z (.inr j)/z (.inl i)) from
      physical_halfRatio_square HL (actual_log_lower_half_square l i) (actual_log_upper_half_square l j) a]
    rw [show z (.inr j)/z (.inl i)=t from (actual_log_chart_ratio_eq l (.inl i) (.inr j)).symm,
      show z (.inl i)/z (.inr j)=t⁻¹ from by
        rw [show t=z (.inr j)/z (.inl i) from actual_log_chart_ratio_eq l (.inl i) (.inr j),inv_div]]
    fin_cases a
    · change Y 0*t⁻¹=(t/Y 0)⁻¹;rw [inv_div,div_eq_mul_inv]
    · change Y 1*t⁻¹=(t/Y 1)⁻¹;rw [inv_div,div_eq_mul_inv]
    · rfl
    · rfl
  have TR:regular Y t:=by dsimp [t];rw [actual_log_chart_ratio_eq];exact R.2.2 i j
  have xn:x≠0:=by
    have tn:t≠0:=Complex.exp_ne_zero _
    fin_cases a
    · exact div_ne_zero tn (ny 0)
    · exact div_ne_zero tn (ny 1)
    · exact mul_ne_zero (ny 2) tn
    · exact mul_ne_zero (ny 3) tn
  have DN:1-x≠0:=actual_normalized_matter_factor_nonzero Y t ny TR a
  change v/(1-v^2)=actualRamondFixedPhase H a*b/(1-x)
  by_cases A:a.val<2
  · have V:v=H a*b⁻¹:=by unfold v physicalHalfRatio;rw [if_pos A,qp]
    have F:v^2=x⁻¹:=by simpa only [if_pos A] using E
    have v0:v≠0:=by rw [V];exact mul_ne_zero hn (inv_ne_zero bn)
    have identity:1-v^2=-(v^2)*(1-x):=by
      rw [F];field_simp [xn] <;> ring
    have IV:v⁻¹=(H a)⁻¹*b:=by rw [V,mul_inv_rev,inv_inv];ring
    rw [identity]
    simp only [actualRamondFixedPhase,if_pos A]
    have E':v/( -(v^2)*(1-x))= -v⁻¹/(1-x):=by field_simp [v0,DN] <;> ring
    rw [E',IV,neg_mul]
  · have V:v=H a*b:=by unfold v physicalHalfRatio;rw [if_neg A,pq]
    have F:v^2=x:=by simpa only [if_neg A] using E
    rw [F,V,actualRamondFixedPhase,if_neg A]

theorem actual_log_ramond_complex_pair_ratio(HL:PhysicalHalfLift Y H)(ny:∀a,Y a≠0)
    (l w:CoeffPoint N)(R:actualLogChartRegular Y l)(W:actualLogChartRegular Y w)
    (i j:Fin N)(a:Fin 4):
    liftedRamond H (actualLogLowerHalf w i) (actualLogUpperHalf w j) a/
      liftedRamond H (actualLogLowerHalf l i) (actualLogUpperHalf l j) a=
      Complex.exp (((w (.inr j)-l (.inr j))-(w (.inl i)-l (.inl i)))/2)*
        (normalizedMatterFactor Y (actualLogChartRatio l (.inl i) (.inr j)) a/
          normalizedMatterFactor Y (actualLogChartRatio w (.inl i) (.inr j)) a):=by
  rw [actual_log_ramond_complex_normalization HL ny w W i j a,
    actual_log_ramond_complex_normalization HL ny l R i j a]
  have C:actualRamondFixedPhase H a≠0:=by
    unfold actualRamondFixedPhase
    by_cases Q:a.val<2
    · simp [Q,half_lift_nonzero HL a]
    · simp [Q,half_lift_nonzero HL a]
  let A:=Complex.exp ((w (.inr j)-w (.inl i))/2)
  let B:=Complex.exp ((l (.inr j)-l (.inl i))/2)
  let d:=normalizedMatterFactor Y (actualLogChartRatio w (.inl i) (.inr j)) a
  let e:=normalizedMatterFactor Y (actualLogChartRatio l (.inl i) (.inr j)) a
  let F:=actualRamondFixedPhase H a
  change (F*A/d)/(F*B/e)=Complex.exp (((w (.inr j)-l (.inr j))-(w (.inl i)-l (.inl i)))/2)*(e/d)
  have G:(F*A/d)/(F*B/e)=A/B*(e/d):=by
    rw [div_div_div_comm,mul_div_mul_left _ _ C]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  rw [G]
  congr 1
  change Complex.exp ((w (.inr j)-w (.inl i))/2)/Complex.exp ((l (.inr j)-l (.inl i))/2)=_
  rw [←Complex.exp_sub]
  congr 1;ring

#print axioms actual_log_half_lifts_representative_weight
#print axioms actual_log_ramond_complex_pair_ratio
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
