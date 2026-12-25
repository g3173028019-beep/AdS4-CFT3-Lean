import AdS4CFT3.ThermalHairHomogeneousStrictDerivativeBarrier

/-! Focused continuation of the exact homogeneous physical proof. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open scoped Topology

theorem actual_real_BF_ratio_linear_barrier
    {R n C:ℝ} (Rp:0<R) (nc:C<n^2)
    {s U x w:ℝ→ℝ} (H:RealBFPair R n s U x w) (sp:∀r>R,0<s r)
    (lower:∀r>R,-C≤U r)
    (wp:∀r>R,0<w r)
    (tip:∀ᶠ r in 𝓝[>]R,homogeneousRealBFRatio x w r<r/Real.sqrt (n^2-C)):
    ∀r>R,homogeneousRealBFRatio x w r<r/Real.sqrt (n^2-C):=by
  let K:=Real.sqrt (n^2-C)
  have Kp:0<K:=Real.sqrt_pos.mpr (sub_pos.mpr nc)
  have Ksq:K^2=n^2-C:=Real.sq_sqrt (sub_nonneg.mpr nc.le)
  let F:=fun r=>homogeneousRealBFRatio x w r-r/K
  have J(r:ℝ)(hr:R<r):HasDerivAt F
      (r/s r*(1-(n^2+U r)*(homogeneousRealBFRatio x w r)^2/r^2)-1/K) r:=
    (real_BF_ratio_jet H hr (Rp.trans hr) (sp r hr) (wp r hr)).sub ((hasDerivAt_id' r).div_const K)
  have T:∀ᶠ r in 𝓝[>]R,F r<0:=tip.mono (fun _ h=>sub_neg.mpr h)
  have cmp(r:ℝ)(hr:R<r)(P:0≤F r):deriv F r<0:=by
    have rp:=Rp.trans hr
    have e:r/K≤homogeneousRealBFRatio x w r:=sub_nonneg.mp P
    have e0:0≤r/K:=div_nonneg rp.le Kp.le
    have q:(r/K)^2≤(homogeneousRealBFRatio x w r)^2:=pow_le_pow_left₀ e0 e 2
    have low:K^2≤n^2+U r:=by rw [Ksq];linarith [lower r hr]
    have W:r^2≤(n^2+U r)*(homogeneousRealBFRatio x w r)^2:=by
      calc
        _ = K^2*(r/K)^2:=by field_simp [Kp.ne'] <;> ring
        _ ≤ (n^2+U r)*(homogeneousRealBFRatio x w r)^2:=
          mul_le_mul low q (sq_nonneg _) ((sq_nonneg K).trans low)
    have Q:1≤(n^2+U r)*(homogeneousRealBFRatio x w r)^2/r^2:=
      (le_div_iff₀ (sq_pos_of_pos rp)).mpr (by simpa only [one_mul] using W)
    have neg:r/s r*(1-(n^2+U r)*(homogeneousRealBFRatio x w r)^2/r^2)≤0:=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg rp.le (sp r hr).le) (sub_nonpos.mpr Q)
    rw [(J r hr).deriv]
    exact sub_neg.mpr (neg.trans_lt (div_pos zero_lt_one Kp))
  intro r hr
  exact sub_neg.mp (strict_derivative_barrier (fun r hr=>(J r hr).differentiableAt) T cmp r hr)

#print axioms actual_real_BF_ratio_linear_barrier
end AdS4CFT3.Scalar.Thermal.Homogeneous
