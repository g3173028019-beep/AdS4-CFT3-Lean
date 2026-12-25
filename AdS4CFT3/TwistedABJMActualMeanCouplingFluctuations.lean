import AdS4CFT3.TwistedABJMActualTransverseInverseNormReduction
/-! # True microscopic mean coupling is controlled by edge-row fluctuations

Let R_i and C_j be the original actual tangent-edge row and column
sums, and m their common average. Applying the original log
Jacobian to the unit relative-node shift gives lower R_i and
upper k+C_j. Its projected centered coupling is exactly
(R_i−m,C_j−m), whereas its lower mean is m.

For a genuine zero-mean node fluctuation v, the lower mean of
Jv is
  (Σ_j(C_j−m)v_upper,j−Σ_i(R_i−m)v_lower,i)/N.
The constant average cancels, as does the CS k mean. Thus
if all row/column fluctuations are bounded by μ, the mean
coupling from a transverse perturbation is bounded by
2μ ||v||∞; the average m need not be small.
These identities make the actual inverse norm depend on the
genuine microscopic edge-row fluctuations, not a worst-edge
times N estimate.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Matrix
variable {N k:ℕ}{Y:Flavors}

def actualTangentEdgeRowSum(Y:Flavors)(z:CoeffPoint N)(i:Fin N):ℂ:=
  ∑j:Fin N,tangentEdge Y (z (.inr j)/z (.inl i))
def actualTangentEdgeColumnSum(Y:Flavors)(z:CoeffPoint N)(j:Fin N):ℂ:=
  ∑i:Fin N,tangentEdge Y (z (.inr j)/z (.inl i))
def actualTangentEdgeAverage(Y:Flavors)(z:CoeffPoint N):ℂ:=
  (∑i:Fin N,actualTangentEdgeRowSum Y z i)/N

theorem actual_edge_row_column_sum_eq(Y:Flavors)(z:CoeffPoint N):
    (∑i:Fin N,actualTangentEdgeRowSum Y z i)=∑j:Fin N,actualTangentEdgeColumnSum Y z j:=by
  unfold actualTangentEdgeRowSum actualTangentEdgeColumnSum
  exact sum_comm

theorem actual_original_relative_unit_action(k:ℕ)(Y:Flavors)(z:CoeffPoint N):
    actualLogJacobianAction k Y z (actualRelativeLogVector 1)=
      Sum.elim (actualTangentEdgeRowSum Y z) (fun j=>(k:ℂ)+actualTangentEdgeColumnSum Y z j):=by
  funext u
  unfold actualLogJacobianAction actualTangentEdgeRowSum actualTangentEdgeColumnSum
  cases u with
  | inl i=>rw [original_lower_log_action];simp [actualRelativeLogVector]
  | inr j=>rw [original_upper_log_action];simp [actualRelativeLogVector]

theorem actual_original_relative_unit_lower_mean(k:ℕ)(Y:Flavors)(z:CoeffPoint N):
    actualLowerLogMean (actualLogJacobianAction k Y z (actualRelativeLogVector 1))=actualTangentEdgeAverage Y z:=by
  rw [actual_original_relative_unit_action]
  rfl

theorem actual_original_relative_unit_upper_mean(hN:0<N)(k:ℕ)(Y:Flavors)(z:CoeffPoint N):
    actualUpperLogMean (actualLogJacobianAction k Y z (actualRelativeLogVector 1))=
      (k:ℂ)+actualTangentEdgeAverage Y z:=by
  rw [actual_original_relative_unit_action]
  change (∑j:Fin N,((k:ℂ)+actualTangentEdgeColumnSum Y z j))/N=_
  unfold actualTangentEdgeAverage
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←actual_edge_row_column_sum_eq]
  have Nn:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
  field_simp [Nn]

theorem actual_original_relative_unit_centered(hN:0<N)(k:ℕ)(Y:Flavors)(z:CoeffPoint N):
    actualCenteredLogVector (actualLogJacobianAction k Y z (actualRelativeLogVector 1))=
      Sum.elim (fun i=>actualTangentEdgeRowSum Y z i-actualTangentEdgeAverage Y z)
        (fun j=>actualTangentEdgeColumnSum Y z j-actualTangentEdgeAverage Y z):=by
  funext u
  cases u with
  | inl i=>
    change actualLogJacobianAction k Y z (actualRelativeLogVector 1) (.inl i)-
      actualLowerLogMean (actualLogJacobianAction k Y z (actualRelativeLogVector 1))=_
    rw [actual_original_relative_unit_lower_mean,actual_original_relative_unit_action]
    rfl
  | inr j=>
    change actualLogJacobianAction k Y z (actualRelativeLogVector 1) (.inr j)-
      actualUpperLogMean (actualLogJacobianAction k Y z (actualRelativeLogVector 1))=_
    rw [actual_original_relative_unit_upper_mean hN,actual_original_relative_unit_action]
    change (k:ℂ)+actualTangentEdgeColumnSum Y z j-((k:ℂ)+actualTangentEdgeAverage Y z)=
      actualTangentEdgeColumnSum Y z j-actualTangentEdgeAverage Y z
    ring

theorem actual_zero_node_means_sums_zero(hN:0<N)(v:CoeffPoint N)(V:actualZeroNodeMeans v):
    (∑i:Fin N,v (.inl i))=0∧(∑j:Fin N,v (.inr j))=0:=by
  have Nn:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
  constructor
  · exact (div_eq_zero_iff.mp V.1).resolve_right Nn
  · exact (div_eq_zero_iff.mp V.2).resolve_right Nn

theorem actual_original_lower_mean_transverse_fluctuation(hN:0<N)(k:ℕ)(Y:Flavors)(z v:CoeffPoint N)
    (V:actualZeroNodeMeans v):
    actualLowerLogMean (actualLogJacobianAction k Y z v)=
      ((∑j:Fin N,(actualTangentEdgeColumnSum Y z j-actualTangentEdgeAverage Y z)*v (.inr j))-
        (∑i:Fin N,(actualTangentEdgeRowSum Y z i-actualTangentEdgeAverage Y z)*v (.inl i)))/N:=by
  obtain ⟨L,U⟩:=actual_zero_node_means_sums_zero hN v V
  unfold actualLowerLogMean actualLogJacobianAction
  simp_rw [original_lower_log_action,sum_add_distrib,←mul_sum,mul_sub,sum_sub_distrib]
  -- Move the upper velocity to its actual column sum, and lower to its row sum.
  have E:(∑i:Fin N,∑j:Fin N,tangentEdge Y (z (.inr j)/z (.inl i))*v (.inr j))=
      ∑j:Fin N,actualTangentEdgeColumnSum Y z j*v (.inr j):=by
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [actualTangentEdgeColumnSum,sum_mul]
  have F:(∑i:Fin N,∑j:Fin N,tangentEdge Y (z (.inr j)/z (.inl i))*v (.inl i))=
      ∑i:Fin N,actualTangentEdgeRowSum Y z i*v (.inl i):=by
    apply sum_congr rfl
    intro i _
    rw [actualTangentEdgeRowSum,sum_mul]
  rw [E,F,L,mul_zero,zero_add]
  simp_rw [sub_mul,sum_sub_distrib,←mul_sum,L,U,mul_zero,sub_zero]

theorem actual_mean_couplings_from_row_fluctuation(hN:0<N)(k:ℕ)(Y:Flavors)(z:CoeffPoint N)
    {μ:ℝ}(μ0:0≤μ)
    (R:∀i,‖actualTangentEdgeRowSum Y z i-actualTangentEdgeAverage Y z‖≤μ)
    (C:∀j,‖actualTangentEdgeColumnSum Y z j-actualTangentEdgeAverage Y z‖≤μ):
    ‖actualCenteredLogVector (actualLogJacobianAction k Y z (actualRelativeLogVector 1))‖≤μ∧
    (∀v,actualZeroNodeMeans v→‖actualLowerLogMean (actualLogJacobianAction k Y z v)‖≤2*μ*‖v‖):=by
  constructor
  · rw [actual_original_relative_unit_centered hN]
    apply (pi_norm_le_iff_of_nonneg μ0).mpr
    intro u
    cases u with
    | inl i=>exact R i
    | inr j=>exact C j
  · intro v V
    rw [actual_original_lower_mean_transverse_fluctuation hN k Y z v V,norm_div,Complex.norm_natCast]
    have n0:0<(N:ℝ):=by exact_mod_cast hN
    rw [div_le_iff₀ n0]
    have L(i:Fin N):‖(actualTangentEdgeRowSum Y z i-actualTangentEdgeAverage Y z)*v (.inl i)‖≤μ*‖v‖:=by
      rw [norm_mul]
      exact mul_le_mul (R i) (norm_le_pi_norm v (.inl i)) (norm_nonneg _) μ0
    have U(j:Fin N):‖(actualTangentEdgeColumnSum Y z j-actualTangentEdgeAverage Y z)*v (.inr j)‖≤μ*‖v‖:=by
      rw [norm_mul]
      exact mul_le_mul (C j) (norm_le_pi_norm v (.inr j)) (norm_nonneg _) μ0
    calc
      _≤(∑j:Fin N,‖(actualTangentEdgeColumnSum Y z j-actualTangentEdgeAverage Y z)*v (.inr j)‖)+
          (∑i:Fin N,‖(actualTangentEdgeRowSum Y z i-actualTangentEdgeAverage Y z)*v (.inl i)‖):=
        (norm_sub_le _ _).trans (add_le_add (norm_sum_le _ _) (norm_sum_le _ _))
      _≤(∑_:Fin N,μ*‖v‖)+(∑_:Fin N,μ*‖v‖):=add_le_add (sum_le_sum fun j _=>U j) (sum_le_sum fun i _=>L i)
      _=_:=by simp;ring

theorem actual_original_inverse_reduction_by_row_fluctuations(hN:0<N)(hk:0<k)
    (Y:Flavors)(z w b:CoeffPoint N)(E:actualLogJacobianAction k Y z w=b)
    {A μ:ℝ}(A0:0≤A)(μ0:0≤μ)
    (R:∀i,‖actualTangentEdgeRowSum Y z i-actualTangentEdgeAverage Y z‖≤μ)
    (C:∀j,‖actualTangentEdgeColumnSum Y z j-actualTangentEdgeAverage Y z‖≤μ)
    (T:∀v,actualZeroNodeMeans v→‖v‖≤A*‖actualCenteredLogVector (actualLogJacobianAction k Y z v)‖):
    ‖w‖≤(A*(2+2*μ/k)+2/k+
      (1+2*‖actualTangentEdgeAverage Y z‖/k+2*μ*A*(2+2*μ/k))/k)*‖b‖:=by
  have M:=actual_mean_couplings_from_row_fluctuation hN k Y z μ0 R C
  exact actual_original_log_inverse_action_reduction hN hk Y z w b E A0 μ0 (norm_nonneg _) (by positivity) T M.1
    (by rw [actual_original_relative_unit_lower_mean]) M.2

#print axioms actual_original_lower_mean_transverse_fluctuation
#print axioms actual_original_inverse_reduction_by_row_fluctuations
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
