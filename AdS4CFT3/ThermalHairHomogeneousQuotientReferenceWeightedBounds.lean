import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! # Fixed logarithmic BF reference weights are uniformly bounded on the compact interval

The historical reference qStatic=u^(3/4) qRed has the true
logarithmic BF limit qRed+log u/2→finite, with bounded normalized
logarithmic slope. These standard reference inputs imply all
three fixed weights needed by the raw quotient small-hair
envelope: qStatic/√u, √u qStatic_u, and √u qRed² qLogSlope.
Their UV limits are zero by exact powers versus logarithms,
and their compact-away-from-zero bounds follow from continuity.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter
open scoped Topology

theorem compact_open_tip_finite_bound
    {f:ℝ→ℝ} (C:ContinuousOn f (Ioc (0:ℝ) 1))
    (L:Tendsto f (𝓝[>](0:ℝ)) (𝓝 0)):
    ∃K:ℝ,0≤K∧∀u∈Ioc (0:ℝ) 1,|f u|≤K:=by
  have near:∀ᶠ u in 𝓝[>](0:ℝ),|f u|<1:=by
    have Q:=L.abs
    exact Q.eventually (Iio_mem_nhds (show |(0:ℝ)|<1 by norm_num))
  obtain ⟨b,bp,B⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp near
  have bp0:0<b:=bp
  let c:=min (b/2) (1/2)
  have cp:0<c:=lt_min (by linarith [bp0]) (by norm_num)
  have cb:c<b:=lt_of_le_of_lt (min_le_left _ _) (by linarith [bp0])
  have c1:c≤1:=(min_le_right _ _).trans (by norm_num)
  have subset:Icc c 1⊆Ioc (0:ℝ) 1:=fun u hu=>⟨cp.trans_le hu.1,hu.2⟩
  obtain ⟨z,hz,Z⟩:=isCompact_Icc.exists_isMaxOn ⟨c,le_rfl,c1⟩ ((C.mono subset).abs)
  refine ⟨max 1 |f z|,le_max_of_le_left zero_le_one,?_⟩
  intro u hu
  by_cases hc:c≤u
  · exact (Z ⟨hc,hu.2⟩).trans (le_max_right _ _)
  · exact (B ⟨hu.1,(lt_of_not_ge hc).trans cb⟩).le.trans (le_max_left _ _)

theorem compact_reference_BF_weight_zero
    {red:ℝ→ℝ} {b:ℝ}
    (BF:Tendsto (fun u=>red u+Real.log u/2) (𝓝[>](0:ℝ)) (𝓝 b)):
    Tendsto (fun u=>u^(1/4:ℝ)*red u) (𝓝[>](0:ℝ)) (𝓝 0):=by
  have P:Tendsto (fun u:ℝ=>u^(1/4:ℝ)) (𝓝[>](0:ℝ)) (𝓝 0):=by
    have H:ContinuousAt (fun u:ℝ=>u^(1/4:ℝ)) 0:=Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))
    simpa [Real.zero_rpow (by norm_num:(1/4:ℝ)≠0)] using H.tendsto.mono_left nhdsWithin_le_nhds
  have G:=tendsto_log_mul_rpow_nhdsGT_zero (show 0<(1/4:ℝ) by norm_num)
  have E:= (P.mul BF).sub (G.const_mul (1/2:ℝ))
  simp only [zero_mul,mul_zero,sub_zero] at E
  apply E.congr'
  filter_upwards with u
  ring

theorem quotient_reference_three_weight_bounds
    {red slope base baseD:ℝ→ℝ} {b L:ℝ} (Lp:0≤L)
    (C:ContinuousOn red (Ioc (0:ℝ) 1))
    (BF:Tendsto (fun u=>red u+Real.log u/2) (𝓝[>](0:ℝ)) (𝓝 b))
    (slopeBound:∀u∈Ioc (0:ℝ) 1,|slope u|≤L)
    (baseEq:∀u∈Ioc (0:ℝ) 1,base u=u^(3/4:ℝ)*red u)
    (slopeEq:∀u∈Ioc (0:ℝ) 1,baseD u=slope u*base u/u):
    ∃KV KD KM:ℝ,0≤KV∧0≤KD∧0≤KM∧
      (∀u∈Ioc (0:ℝ) 1,|base u/Real.sqrt u|≤KV)∧
      (∀u∈Ioc (0:ℝ) 1,|Real.sqrt u*baseD u|≤KD)∧
      (∀u∈Ioc (0:ℝ) 1,|Real.sqrt u*(red u)^2*slope u|≤KM):=by
  have CT:ContinuousOn (fun u=>u^(1/4:ℝ)*red u) (Ioc (0:ℝ) 1):=by
    exact ((Real.continuous_rpow_const (by norm_num:0≤(1/4:ℝ))).continuousOn).mul C
  obtain ⟨K,Kp,KB⟩:=compact_open_tip_finite_bound CT (compact_reference_BF_weight_zero BF)
  refine ⟨K,K*L,K^2*L,Kp,mul_nonneg Kp Lp,mul_nonneg (sq_nonneg _) Lp,?_,?_,?_⟩
  · intro u hu
    have E:u^(3/4:ℝ)/Real.sqrt u=u^(1/4:ℝ):=by
      rw [Real.sqrt_eq_rpow,←Real.rpow_sub hu.1]
      norm_num
    rw [baseEq u hu,show u^(3/4:ℝ)*red u/Real.sqrt u=(u^(3/4:ℝ)/Real.sqrt u)*red u by ring,E]
    exact KB u hu
  · intro u hu
    have E:Real.sqrt u*baseD u=(u^(1/4:ℝ)*red u)*slope u:=by
      rw [slopeEq u hu,baseEq u hu,Real.sqrt_eq_rpow]
      have P:(u^(1/2:ℝ)*u^(3/4:ℝ))/u=u^(1/4:ℝ):=by
        calc
          _=u^(5/4:ℝ)/u:=by rw [←Real.rpow_add hu.1];norm_num
          _=u^(5/4:ℝ)/u^(1:ℝ):=by rw [Real.rpow_one]
          _=u^(1/4:ℝ):=by rw [←Real.rpow_sub hu.1];norm_num
      calc
        _=((u^(1/2:ℝ)*u^(3/4:ℝ))/u)*(red u*slope u):=by ring
        _=_:=by rw [P];ring
    rw [E,abs_mul]
    exact mul_le_mul (KB u hu) (slopeBound u hu) (abs_nonneg _) Kp
  · intro u hu
    have E:Real.sqrt u*(red u)^2=(u^(1/4:ℝ)*red u)^2:=by
      rw [Real.sqrt_eq_rpow,mul_pow,←Real.rpow_mul_natCast hu.1.le]
      norm_num
    rw [E,abs_mul,abs_of_nonneg (sq_nonneg _)]
    have le:(u^(1/4:ℝ)*red u)^2≤K^2:=by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) Kp).mpr (KB u hu)
    exact mul_le_mul le (slopeBound u hu) (abs_nonneg _) (sq_nonneg _)

#print axioms quotient_reference_three_weight_bounds
end AdS4CFT3.Scalar.Thermal.Homogeneous
