import AdS4CFT3.TwistedABJMActualPrincipalRadialRealTail
import AdS4CFT3.TwistedABJMActualRadialShellCounting
import AdS4CFT3.TwistedABJMActualPrincipalAdditiveCLM
/-! # Physical real Bethe rows bound the actual radial support

The exact real-CS equation has no integer-label term. Summing
the genuine localized logarithmic matter force gives a finite
cross-shell bound C(d)B/(1−e⁻¹). Thus every on- or off-shell
strict-strip profile with measured true additive residual ε
satisfies
  k |x_lower| ≤ ε+C(d)B/(1−e⁻¹),
  k |x_upper| ≤ ε+|Re η|+C(d)B/(1−e⁻¹).
At fixed k,d and a genuine B=O(√N), the true radial support
is O(√N), not a radial support ansatz. The same inequalities
provide necessary actual residual bounds for trial profiles.
They do not automatically establish B=O(√N) or near-wall d.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}

def actualPrincipalRadialForceBudget(d B:ℝ):ℝ:=
  actualPrincipalRealTailConstant d*(B/(1-Real.exp (-1)))

theorem actual_principal_real_tail_constant_nonneg{d:ℝ}(d0:0<d)(d1:d≤1):
    0≤actualPrincipalRealTailConstant d:=by
  have Q:0≤Real.log 3-Real.log d:=sub_nonneg.mpr (Real.log_le_log d0 (by linarith))
  unfold actualPrincipalRealTailConstant
  linarith

theorem actual_principal_radial_real_row_edge(θ:Fin 4→ℝ)(w:CoeffPoint N)(S:actualPrincipalCartanStrip θ w)
    {d:ℝ}(d0:0<d)(d1:d≤1)(P:actualCompactRadialClearance (actualPhysicalAngleFugacity θ) w d)(i j:Fin N):
    |(actualPrincipalCartanLogEdges θ w i j).re|≤actualPrincipalRealTailConstant d*
      min (actualCandidateRadialModulus w i j) (actualCandidateRadialModulus w i j)⁻¹:=by
  let s:=actualPrincipalPairDifference w i j
  have E:actualCandidateRadialModulus w i j=Real.exp s.re:=actual_log_cartan_ratio_modulus w i j
  have F:actualLogChartRatio w (.inl i) (.inr j)=Complex.exp s:=rfl
  have C:1/2<Real.exp s.re→Real.exp s.re<2→∀a:Fin 4,d≤‖1-actualPrincipalLogLetter θ s a‖:=by
    intro L U a
    rw [actual_principal_log_letter_normalized,←F]
    exact P i j (by rwa [E]) (by rwa [E]) a
  rw [actual_radial_tail_weight_eq]
  exact actual_principal_matter_radial_real_tail θ s (S i j) d0 d1 C

theorem actual_principal_lower_real_force_row(θ:Fin 4→ℝ)(w:CoeffPoint N)(S:actualPrincipalCartanStrip θ w)
    {d B:ℝ}(d0:0<d)(d1:d≤1)(B0:0≤B)
    (P:actualCompactRadialClearance (actualPhysicalAngleFugacity θ) w d)
    (H:actualRadialRowShellPopulationBound w B)(i:Fin N):
    |∑j:Fin N,(actualPrincipalCartanLogEdges θ w i j).re|≤actualPrincipalRadialForceBudget d B:=by
  calc
    _≤∑j:Fin N,|(actualPrincipalCartanLogEdges θ w i j).re|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑j:Fin N,actualPrincipalRealTailConstant d*min (actualCandidateRadialModulus w i j) (actualCandidateRadialModulus w i j)⁻¹:=
      Finset.sum_le_sum (fun j _=>actual_principal_radial_real_row_edge θ w S d0 d1 P i j)
    _=actualPrincipalRealTailConstant d*(∑j:Fin N,min (actualCandidateRadialModulus w i j) (actualCandidateRadialModulus w i j)⁻¹):=by rw [Finset.mul_sum]
    _≤_:=mul_le_mul_of_nonneg_left ((actual_radial_row_tail_population_bound w B0 H).1 i)
      (actual_principal_real_tail_constant_nonneg d0 d1)

theorem actual_principal_upper_real_force_row(θ:Fin 4→ℝ)(w:CoeffPoint N)(S:actualPrincipalCartanStrip θ w)
    {d B:ℝ}(d0:0<d)(d1:d≤1)(B0:0≤B)
    (P:actualCompactRadialClearance (actualPhysicalAngleFugacity θ) w d)
    (H:actualRadialRowShellPopulationBound w B)(j:Fin N):
    |∑i:Fin N,(actualPrincipalCartanLogEdges θ w i j).re|≤actualPrincipalRadialForceBudget d B:=by
  calc
    _≤∑i:Fin N,|(actualPrincipalCartanLogEdges θ w i j).re|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑i:Fin N,actualPrincipalRealTailConstant d*min (actualCandidateRadialModulus w i j) (actualCandidateRadialModulus w i j)⁻¹:=
      Finset.sum_le_sum (fun i _=>actual_principal_radial_real_row_edge θ w S d0 d1 P i j)
    _=actualPrincipalRealTailConstant d*(∑i:Fin N,min (actualCandidateRadialModulus w i j) (actualCandidateRadialModulus w i j)⁻¹):=by rw [Finset.mul_sum]
    _≤_:=mul_le_mul_of_nonneg_left ((actual_radial_row_tail_population_bound w B0 H).2 j)
      (actual_principal_real_tail_constant_nonneg d0 d1)

theorem actual_principal_additive_lower_real_row(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)(n:CoeffIndex N→ℤ)(w:CoeffPoint N)(i:Fin N):
    (actualPrincipalAdditiveResidual k η θ n w (.inl i)).re=
      (k:ℝ)*(w (.inl i)).re+∑j:Fin N,(actualPrincipalCartanLogEdges θ w i j).re:=by
  change ((k:ℂ)*w (.inl i)+∑j:Fin N,actualPrincipalCartanLogEdges θ w i j-
    (n (.inl i):ℂ)*(2*(Real.pi:ℂ)*I)).re=_
  simp [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.re_sum]

theorem actual_principal_additive_upper_real_row(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)(n:CoeffIndex N→ℤ)(w:CoeffPoint N)(j:Fin N):
    (actualPrincipalAdditiveResidual k η θ n w (.inr j)).re=
      η.re+((k:ℝ)*(w (.inr j)).re+∑i:Fin N,(actualPrincipalCartanLogEdges θ w i j).re):=by
  change (η+((k:ℂ)*w (.inr j)+∑i:Fin N,actualPrincipalCartanLogEdges θ w i j)-
    (n (.inr j):ℂ)*(2*(Real.pi:ℂ)*I)).re=_
  simp [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.re_sum]

theorem actual_principal_additive_residual_radial_support(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)(n:CoeffIndex N→ℤ)
    (w:CoeffPoint N)(S:actualPrincipalCartanStrip θ w){d B ε:ℝ}
    (d0:0<d)(d1:d≤1)(B0:0≤B)(P:actualCompactRadialClearance (actualPhysicalAngleFugacity θ) w d)
    (H:actualRadialRowShellPopulationBound w B)(Err:‖actualPrincipalAdditiveResidual k η θ n w‖≤ε):
    (∀i:Fin N,(k:ℝ)*|(w (.inl i)).re|≤ε+actualPrincipalRadialForceBudget d B)∧
    (∀j:Fin N,(k:ℝ)*|(w (.inr j)).re|≤ε+|η.re|+actualPrincipalRadialForceBudget d B):=by
  let res:=actualPrincipalAdditiveResidual k η θ n w
  have R(u:CoeffIndex N):|(res u).re|≤ε:=
    (Complex.abs_re_le_norm _).trans ((norm_le_pi_norm res u).trans Err)
  have K0:0≤(k:ℝ):=by positivity
  constructor
  · intro i
    have L:=actual_principal_lower_real_force_row θ w S d0 d1 B0 P H i
    have E:=actual_principal_additive_lower_real_row k η θ n w i
    change (res (.inl i)).re=_ at E
    have Q:(k:ℝ)*(w (.inl i)).re=(res (.inl i)).re-∑j:Fin N,(actualPrincipalCartanLogEdges θ w i j).re:=by linarith
    rw [←abs_of_nonneg K0,←abs_mul,Q]
    exact (abs_sub _ _).trans (add_le_add (R (.inl i)) L)
  · intro j
    have L:=actual_principal_upper_real_force_row θ w S d0 d1 B0 P H j
    have E:=actual_principal_additive_upper_real_row k η θ n w j
    change (res (.inr j)).re=_ at E
    have Q:(k:ℝ)*(w (.inr j)).re=(res (.inr j)).re-η.re-∑i:Fin N,(actualPrincipalCartanLogEdges θ w i j).re:=by linarith
    rw [←abs_of_nonneg K0,←abs_mul,Q]
    calc
      _≤|(res (.inr j)).re-η.re|+|∑i:Fin N,(actualPrincipalCartanLogEdges θ w i j).re|:=abs_sub _ _
      _≤|(res (.inr j)).re|+|η.re|+|∑i:Fin N,(actualPrincipalCartanLogEdges θ w i j).re|:=by
        linarith [abs_sub (res (.inr j)).re η.re]
      _≤_:=by linarith [R (.inr j),L]

theorem actual_principal_vacuum_radial_support(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)(w:CoeffPoint N)
    (S:actualPrincipalCartanStrip θ w){d B:ℝ}(d0:0<d)(d1:d≤1)(B0:0≤B)
    (P:actualCompactRadialClearance (actualPhysicalAngleFugacity θ) w d)
    (H:actualRadialRowShellPopulationBound w B)
    (V:solutions k (Complex.exp η) (actualPhysicalAngleFugacity θ)
      (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w))):
    (∀i:Fin N,(k:ℝ)*|(w (.inl i)).re|≤actualPrincipalRadialForceBudget d B)∧
    (∀j:Fin N,(k:ℝ)*|(w (.inr j)).re|≤|η.re|+actualPrincipalRadialForceBudget d B):=by
  obtain ⟨n,L⟩:=(actual_principal_vacuum_iff_labels k η θ w S).mp V
  have R:actualPrincipalAdditiveResidual k η θ n w=0:=(actual_principal_additive_residual_zero_iff k η θ n w).mpr L
  have Err:‖actualPrincipalAdditiveResidual k η θ n w‖≤0:=by rw [R,norm_zero]
  simpa only [zero_add] using actual_principal_additive_residual_radial_support k η θ n w S d0 d1 B0 P H Err

#print axioms actual_principal_additive_residual_radial_support
#print axioms actual_principal_vacuum_radial_support
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
