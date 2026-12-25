import AdS4CFT3.ThermalHairHomogeneousQuotientReferenceWeightedBounds

/-! # Stronger genuine quotient BF weights for positive polar modes

The homogeneous small-hair criterion needed only r²φ′ and
rV′. The coupled polar UV estimates also require the
enhanced weights r^(3/8) r²φ′ and r^(3/8) rV′.
With u=(R/r)² the corresponding exact reference weights
are qStatic/u^(11/16) and u^(5/16) qStatic′. Both reduce
to u^(1/16) qRed times the bounded physical log slope.
The genuine BF asymptotic formula gives their finite uniform
bounds over the full compact radial interval. No independent
stronger UV profile assumption is required.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter Set
open scoped Topology

theorem compact_reference_log_power_zero
    {red:ℝ→ℝ} {β η:ℝ} (ep:0<η)
    (BF:Tendsto (fun u=>red u+Real.log u/2) (𝓝[>](0:ℝ)) (𝓝 β)):
    Tendsto (fun u=>u^η*red u) (𝓝[>](0:ℝ)) (𝓝 0):=by
  have P:Tendsto (fun u:ℝ=>u^η) (𝓝[>](0:ℝ)) (𝓝 0):=by
    have H:ContinuousAt (fun u:ℝ=>u^η) 0:=Real.continuousAt_rpow_const _ _ (Or.inr ep.le)
    simpa [Real.zero_rpow ep.ne'] using H.tendsto.mono_left nhdsWithin_le_nhds
  have G:=tendsto_log_mul_rpow_nhdsGT_zero ep
  have E:=(P.mul BF).sub (G.const_mul (1/2:ℝ))
  simp only [zero_mul,mul_zero,sub_zero] at E
  apply E.congr'
  filter_upwards with u
  ring

theorem quotient_reference_polar_weights
    {red slope base baseD:ℝ→ℝ} {β L:ℝ} (Lp:0≤L)
    (C:ContinuousOn red (Ioc (0:ℝ) 1))
    (BF:Tendsto (fun u=>red u+Real.log u/2) (𝓝[>](0:ℝ)) (𝓝 β))
    (slopeBound:∀u∈Ioc (0:ℝ) 1,|slope u|≤L)
    (baseEq:∀u∈Ioc (0:ℝ) 1,base u=u^(3/4:ℝ)*red u)
    (slopeEq:∀u∈Ioc (0:ℝ) 1,baseD u=slope u*base u/u):
    ∃K:ℝ,0≤K∧
      (∀u∈Ioc (0:ℝ) 1,|base u/u^(11/16:ℝ)|≤K)∧
      (∀u∈Ioc (0:ℝ) 1,|u^(5/16:ℝ)*baseD u|≤K*L):=by
  have C0:ContinuousOn (fun u=>u^(1/16:ℝ)*red u) (Ioc (0:ℝ) 1):=
    (Real.continuous_rpow_const (by norm_num:0≤(1/16:ℝ))).continuousOn.mul C
  obtain ⟨K,Kp,B⟩:=compact_open_tip_finite_bound C0 (compact_reference_log_power_zero (η:=1/16) (by norm_num) BF)
  refine ⟨K,Kp,?_,?_⟩
  · intro u U
    have e:u^(3/4:ℝ)/u^(11/16:ℝ)=u^(1/16:ℝ):=by rw [←Real.rpow_sub U.1];norm_num
    rw [baseEq u U,show u^(3/4:ℝ)*red u/u^(11/16:ℝ)=(u^(3/4:ℝ)/u^(11/16:ℝ))*red u by ring,e]
    exact B u U
  · intro u U
    have e:u^(5/16:ℝ)*baseD u=(u^(1/16:ℝ)*red u)*slope u:=by
      rw [slopeEq u U,baseEq u U]
      have p:(u^(5/16:ℝ)*u^(3/4:ℝ))/u=u^(1/16:ℝ):=by
        calc
          _=u^(17/16:ℝ)/u:=by rw [←Real.rpow_add U.1];norm_num
          _=u^(17/16:ℝ)/u^(1:ℝ):=by rw [Real.rpow_one]
          _=u^(1/16:ℝ):=by rw [←Real.rpow_sub U.1];norm_num
      calc
        _=((u^(5/16:ℝ)*u^(3/4:ℝ))/u)*(red u*slope u):=by ring
        _=_:=by rw [p];ring
    rw [e,abs_mul]
    exact mul_le_mul (B u U) (slopeBound u U) (abs_nonneg _) Kp

#print axioms quotient_reference_polar_weights
end AdS4CFT3.Scalar.Thermal.Homogeneous
