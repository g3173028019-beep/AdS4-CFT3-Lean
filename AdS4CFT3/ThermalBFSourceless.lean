import AdS4CFT3.ThermalBFQuasinormal
import AdS4CFT3.ThermalBFHorizonPolynomial

/-! The BF poles with the logarithmic source set to zero are also genuine
bulk waves: exact KG, zero logarithmic source, unit normalizable boundary
coefficient, and a finite nonvanishing future-horizon field in EF time. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology
noncomputable section

lemma bfQ_pure (n:ℕ)(k:ℝ):
    Tendsto (fun u:ℝ=>qField n 0 k u/posPower ((betaMinus 0:ℝ):ℂ) u) (𝓝[>]0) (𝓝 1):=by
  have H:=(q_strip_deriv n 0 k).continuousAt.continuousWithinAt.tendsto (s:=Ioi (0:ℝ));rw[q_strip_zero] at H
  apply H.congr;intro u;simpa only[neg_zero] using (q_stripped n 0 k u).symm
lemma bfQ_no_log (n:ℕ)(k:ℝ):Tendsto (fun u:ℝ=>qField n 0 k u/(posPower ((betaMinus 0:ℝ):ℂ) u*(Real.log u:ℂ))) (𝓝[>]0) (𝓝 0):=by
  have T:=Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsGT_zero)
  have V:=(bfQ_pure n k).mul T;rw[Complex.ofReal_zero,mul_zero] at V
  apply V.congr;intro u;simp only[Function.comp_apply,Complex.ofReal_inv,div_eq_mul_inv,mul_inv];ring
theorem saturated_bulk_qnm (n:ℕ)(k μ v:ℝ):
    (∀u∈Ioo (0:ℝ) 1,compactKG (qnm n 0 k) (-(9/4)) (angularSpec k) (qField n 0 k) u=0) ∧
    Tendsto (fun u:ℝ=>qField n 0 k u/posPower ((betaMinus 0:ℝ):ℂ) u) (𝓝[>]0) (𝓝 1) ∧
    Tendsto (fun u:ℝ=>qField n 0 k u/(posPower ((betaMinus 0:ℝ):ℂ) u*(Real.log u:ℂ))) (𝓝[>]0) (𝓝 0) ∧
    (∃C:ℂ,C≠0 ∧ Tendsto (fun r:ℝ=>phase (qnm n 0 k) (v-tortoise r)*qField n 0 k (depth r)) (𝓝[>]1) (𝓝 C)) ∧
    (qPoly n 0 k).eval 1=Ring.choose (2*(n:ℂ)+I*(k:ℂ)) n ∧
    meromorphicOrderAt (fun z=>bfScheme k z μ) (qnm n 0 k)= -1 ∧
    Tendsto (fun z:ℂ=>(z-qnm n 0 k)*bfScheme k z μ) (𝓝[≠] (qnm n 0 k)) (𝓝 (bfPoleResidue k)):=by
  refine ⟨fun u U=>?_,bfQ_pure n k,bfQ_no_log n k,q_EF_of_horizon_value n k v (bf_qhorizon_nonzero n k),saturated_horizon_amplitude n k,bf_qnm_order n k μ,bf_pole_residue n k μ⟩
  simpa only[thermalMass,zero_pow (by norm_num:2≠0),zero_sub] using q_compact_solution n (s:=0) k (by norm_num) U
#print axioms saturated_bulk_qnm
end
end AdS4CFT3.Scalar.Thermal
