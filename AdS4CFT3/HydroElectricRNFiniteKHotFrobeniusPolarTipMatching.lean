import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarContinueFourth
/-!
# Exact canonical second and third polar horizon jets
The actual continued analytic polar branch has the same
numerically explicit canonical horizon jets as the causal
comparison theorem. The once/twice differentiated physical
equations extend continuously to x=0. Their nonresonant
coefficients 2κ+2s and 3κ+2s uniquely identify the earlier
canonical tip values, with no causal premise.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar ComponentCompat

lemma continued_tip_den_nonzero {a:ℝ} (hot:a<3) {s:ℂ} (S:s∈frobDisk a)
    {n:ℕ} (N:0<n):((n:ℂ)*(tipK a:ℂ)+2*s)≠0:=by
  intro H
  apply frobDen_ne_zero hot S N
  unfold frobDen
  have E:(hotKappa a:ℂ)=(tipK a:ℂ):=rfl
  rw [E,mul_comm (tipK a:ℂ) (n:ℂ),H,mul_zero]

lemma left_zero_of_open {F:ℝ→ℂ} (C:ContinuousOn F (Icc 0 1))
    (Z:∀x∈Ioo (0:ℝ) 1,F x=0):F 0=0:=by
  have A:=end_left C
  have B:Tendsto F (𝓝[>](0:ℝ)) (𝓝 0):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with x X
    exact (Z x X).symm
  exact tendsto_nhds_unique A B

lemma continued_light_second_value {a K c:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (rt:rootEq a K c) {s:ℂ} (S:s∈frobDisk a)
    {Y D Z W:ℝ→ℂ}
    (R:LightThirdRegular a K c s (lightFieldOf Y) (lightSlopeOf D) Z W):
    Z 0=lightSecondValue a K c s Y D:=by
  let y:=lightFieldOf Y
  let q:=lightSlopeOf D
  let F:=fun x=>(p a x:ℂ)*W x+higherB a s 1 x*Z x-lightThirdSource a K c y q x
  have Pc:ContinuousOn (fun x=>(p a x:ℂ)) (Icc 0 1):=
    fun x _=>(pD a x).ofReal_comp.continuousAt.continuousWithinAt
  have Bc:ContinuousOn (higherB a s 1) (Icc 0 1):=
    fun x _=>(higherB_D a s 1 x).continuousAt.continuousWithinAt
  have Lc:=load_continuous ha hot K0 rt
  have Ld:ContinuousOn (lightLoadD a K c) (Icc 0 1):=
    fun x X=>(light_load_DD ha hot K0 rt X).continuousAt.continuousWithinAt
  have Pd:ContinuousOn (lightPdd a) (Icc 0 1):=fun x _=>(lightPdd_D a x).continuousAt.continuousWithinAt
  have Gc:ContinuousOn (lightThirdSource a K c y q) (Icc 0 1):=
    (Ld.mul R.yC).add ((Lc.sub Pd).mul R.qC)
  have FC:ContinuousOn F (Icc 0 1):=((Pc.mul R.wC).add (Bc.mul R.zC)).sub Gc
  have E:F 0=0:=left_zero_of_open FC (fun x X=>sub_eq_zero.mpr (R.thirdEquation x X))
  have B0:higherB a s 1 0=2*(tipK a:ℂ)+2*s:=by
    unfold higherB;rw [lightB0,lightB0];norm_num <;>ring
  have P0:(p a 0:ℂ)=0:=by simp [p,f]
  have D0:lightLoadD a K c 0=lightLoadSlope a K c:=
    (light_load_D ha hot K0 rt (by norm_num: (0:ℝ)∈Icc 0 1)).unique (lightLoadD0 ha hot K0 rt)
  have N:2*(tipK a:ℂ)+2*s≠0:=by
    simpa only [Nat.cast_ofNat] using continued_tip_den_nonzero hot S (n:=2) (by norm_num)
  unfold F at E
  rw [P0,B0,zero_mul,zero_add] at E
  unfold lightThirdSource y q lightFieldOf lightSlopeOf lightPdd at E
  rw [D0] at E
  simp only [sub_zero] at E
  unfold lightSecondValue
  apply (eq_div_iff N).mpr
  linear_combination (norm:=ring) E

lemma continued_light_third_value {a K c:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (rt:rootEq a K c) {s:ℂ} (S:s∈frobDisk a) {y q z w t:ℝ→ℂ}
    (R:LightFourthRegular a K c s y q z w t):
    w 0=lightThirdValue a K c s y q z:=by
  let F:=fun x=>(p a x:ℂ)*t x+higherB a s 2 x*w x-lightFourthSource a K c y q z x
  have Pc:ContinuousOn (fun x=>(p a x:ℂ)) (Icc 0 1):=
    fun x _=>(pD a x).ofReal_comp.continuousAt.continuousWithinAt
  have Bc:ContinuousOn (higherB a s 2) (Icc 0 1):=fun x _=>(higherB_D a s 2 x).continuousAt.continuousWithinAt
  have Lc:=load_continuous ha hot K0 rt
  have Ld:ContinuousOn (lightLoadD a K c) (Icc 0 1):=
    fun x X=>(light_load_DD ha hot K0 rt X).continuousAt.continuousWithinAt
  have Ldd:ContinuousOn (lightLoadDD a K c) (Icc 0 1):=
    fun x X=>(light_load_DDD ha hot K0 rt X).continuousAt.continuousWithinAt
  have Pd:ContinuousOn (lightPdd a) (Icc 0 1):=fun x _=>(lightPdd_D a x).continuousAt.continuousWithinAt
  have Pdd:ContinuousOn (lightPddd a) (Icc 0 1):=fun x _=>(lightPddd_D a x).continuousAt.continuousWithinAt
  have Gc:ContinuousOn (lightFourthSource a K c y q z) (Icc 0 1):=
    ((Ldd.mul R.third.yC).add (((Ld.const_mul 2).sub Pdd).mul R.third.qC)).add
      ((Lc.sub (Pd.const_mul 3)).mul R.third.zC)
  have FC:ContinuousOn F (Icc 0 1):=((Pc.mul R.tC).add (Bc.mul R.third.wC)).sub Gc
  have E:F 0=0:=left_zero_of_open FC (fun x X=>sub_eq_zero.mpr (R.fourthEquation x X))
  have B0:higherB a s 2 0=3*(tipK a:ℂ)+2*s:=by
    unfold higherB;rw [lightB0,lightB0];norm_num <;>ring
  have P0:(p a 0:ℂ)=0:=by simp [p,f]
  have N:3*(tipK a:ℂ)+2*s≠0:=by
    simpa only [Nat.cast_ofNat] using continued_tip_den_nonzero hot S (n:=3) (by norm_num)
  unfold F at E
  rw [P0,B0,zero_mul,zero_add] at E
  unfold lightFourthSource at E
  unfold lightThirdValue
  apply (eq_div_iff N).mpr
  linear_combination (norm:=ring) E

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
