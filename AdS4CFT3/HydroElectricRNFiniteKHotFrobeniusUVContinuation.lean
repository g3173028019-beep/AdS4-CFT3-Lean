import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusActualGlue
import AdS4CFT3.HydroElectricRNFiniteKAnalyticResponse
/-!
# Actual hot retarded source admits a physical local analytic continuation across Re s=0
For every fixed hot RN background and master root, the
regular horizon power series provides the genuine
analytic branch on |s|<κ/4. Its true finite radial
propagation reaches the original UV boundary u=0.
Gluing produces an actual regular EF solution on all
u∈[0,1], with horizon normalization 1. On the causal
overlap, genuine global horizon uniqueness identifies
the continued source and canonical slope with the
original incoming physical radial quantities. No pole or
zero of the analytic continuation is assumed.
-/
noncomputable section
set_option maxHeartbeats 210000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer

theorem continued_causal_readouts {a K c:ℝ} (ha:0≤a) (hot:a<3) {s U C:ℂ}
    {Y D:ℝ→ℂ} (B:RegularEF a K c s Y D) (H:Y 1=1)
    (YU:Y 0=U) (DU:canonical s Y D=C) (S:s∈closedRight):
    U=sourceCurve a K c ha hot s∧C=slopeCurve a K c ha hot s-s*sourceCurve a K c ha hot s:=by
  obtain ⟨A,A1,_⟩:=incoming_spec (K:=K) (c:=c) ha hot S 1
  have EQ:=horizon_unique ha hot S B A (H.trans A1.symm)
  have E0:=EQ (show (0:ℝ)∈Icc 0 1 by norm_num)
  have Ed:=slope_eqOn B A EQ (show (0:ℝ)∈Icc 0 1 by norm_num)
  have U0:U=sourceCurve a K c ha hot s:=YU.symm.trans
    (E0.trans (actual_readouts (K:=K) (c:=c) ha hot S).1.symm)
  refine ⟨U0,?_⟩
  rw [←DU]
  unfold canonical
  rw [E0,Ed,(actual_readouts (K:=K) (c:=c) ha hot S).1.symm,
    (actual_readouts (K:=K) (c:=c) ha hot S).2.symm]

theorem actual_hot_UV_continued_germ {a K c:ℝ} (ha:0≤a) (hot:a<3)
    {s₀:ℂ} (S₀:s₀∈frobOpenDisk a):
    ∃U C:ℂ→ℂ, AnalyticAt ℂ U s₀∧AnalyticAt ℂ C s₀∧
      ∀ᶠ s in 𝓝 s₀,
        (∃Y D:ℝ→ℂ,RegularEF a K c s Y D∧Y 1=1∧Y 0=U s∧canonical s Y D=C s)∧
        (s∈closedRight→U s=sourceCurve a K c ha hot s∧
          C s=slopeCurve a K c ha hot s-s*sourceCurve a K c ha hot s):=by
  let r:=min (1/2:ℝ) (frobRadius a K c/2)
  have R0:0<r:=lt_min (by norm_num) (by linarith [frobRadius_pos hot K c])
  have R1:r<1:=(min_le_left _ _).trans_lt (by norm_num)
  have R:r<frobRadius a K c:=(min_le_right _ _).trans_lt (by linarith [frobRadius_pos hot K c])
  obtain ⟨W,A,B⟩:=actual_rn_analytic_exterior_germ ha hot R0 R1 R (H:=1) S₀
  let U:=fun s=>rnUVSource R1.le (W s)
  let C:=fun s=>rnUVCanonical R1.le s (W s)
  refine ⟨U,C,rnUVSource_analytic R1.le A,rnUVCanonical_analytic R1.le A,?_⟩
  filter_upwards [B,(frobOpenDisk_isOpen a).mem_nhds S₀] with s Ext Sd
  have D:=actual_reflected_glued_RN ha hot R0 R1 R (frobDisk_mem_of_norm_lt Sd) Ext
  let Y:=reverseField (gluedHorizonField a K c r s 1 (extField R1.le (W s)))
  let P:=reverseSlope (gluedHorizonSlope a K c r s 1 (extSlope R1.le (W s)))
  have Reg:RegularEF a K c s Y P:=D.1
  have H1:Y 1=1:=D.2.1
  have A0:Y 0=extField R1.le (W s) 1:=D.2.2.1
  have B0:P 0= -extSlope R1.le (W s) 1:=D.2.2.2
  have YU:Y 0=U s:=by
    rw [A0]
    unfold extField U rnUVSource
    rw [extRad_at (W s) ⟨R1.le,le_rfl⟩]
  have PC:canonical s Y P=C s:=by
    unfold canonical C rnUVCanonical
    rw [B0,YU]
    unfold extSlope U rnUVSource
    rw [extRad_at (W s) ⟨R1.le,le_rfl⟩]
  exact ⟨⟨Y,P,Reg,H1,YU,PC⟩,fun Sc=>continued_causal_readouts ha hot Reg H1 YU PC Sc⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
