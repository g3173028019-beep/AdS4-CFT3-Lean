import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusBanachAccel
/-!
# Closure of the true physical polar equation under radial norm limits

The normalized special-frequency limit is a regular physical
solution. This lemma supplies the actual ordinary second radial
derivative by uniform convergence on each nonsingular compact
subinterval, at fixed limit frequency. Continuous endpoint
fields are inherited from the full path norm.
-/
noncomputable section
set_option maxHeartbeats 180000
open Real Complex Set Filter Metric
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar

lemma polar_regular_congr_closed {a K c:ℝ} {s:ℂ} {Y D X Q:ℝ→ℂ}
    (R:Regular a K c s Y D) (E:EqOn Y X (Icc 0 1)) (F:EqOn D Q (Icc 0 1)):
    Regular a K c s X Q:=by
  refine ⟨R.fieldC.congr (fun u U=>(E U).symm),R.slopeC.congr (fun u U=>(F U).symm),?_⟩
  intro u U
  obtain ⟨Z,Yd,Dd,H⟩:=R.equation u U
  have A:X=ᶠ[𝓝 u]Y:=by
    filter_upwards [isOpen_Ioo.mem_nhds U] with x X0
    exact (E (Ioo_subset_Icc_self X0)).symm
  have B:Q=ᶠ[𝓝 u]D:=by
    filter_upwards [isOpen_Ioo.mem_nhds U] with x X0
    exact (F (Ioo_subset_Icc_self X0)).symm
  have Xd:HasDerivAt X (Q u) u:=(Yd.congr_of_eventuallyEq A).congr_deriv (F (Ioo_subset_Icc_self U))
  have Qd:HasDerivAt Q Z u:=Dd.congr_of_eventuallyEq B
  refine ⟨Z,Xd,Qd,?_⟩
  rw [←E (Ioo_subset_Icc_self U),←F (Ioo_subset_Icc_self U)]
  exact H

theorem polar_regular_path_limit {a K c:ℝ} (ha:0≤a) (hot:a<3) (K0:0<K)
    (Rt:rootEq a K c) {ι:Type*} {L:Filter ι} [NeBot L]
    {s:ι→ℂ} {Y D:ι→FullRadial} {s₀:ℂ} {Y₀ D₀:FullRadial}
    (S:Tendsto s L (𝓝 s₀)) (F:Tendsto Y L (𝓝 Y₀)) (G:Tendsto D L (𝓝 D₀))
    (A:∀ᶠ n in L,Regular a K c (s n) (fullPathAt (Y n)) (fullPathAt (D n))):
    Regular a K c s₀ (fullPathAt Y₀) (fullPathAt D₀):=by
  have C:Continuous (fullPathAt Y₀):=interval_path_continuous zero_le_one Y₀
  have D0:Continuous (fullPathAt D₀):=interval_path_continuous zero_le_one D₀
  refine ⟨C.continuousOn,D0.continuousOn,?_⟩
  intro u U
  have X:HasDerivAt (fullPathAt Y₀) (fullPathAt D₀ u) u:=by
    apply hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo
      ((full_path_uniform G).tendstoUniformlyOn (s:=Ioo (0:ℝ) 1)) ?_
      (fun x _=>full_path_tendsto_point F x) U
    filter_upwards [A] with n N
    intro x X
    exact (N.equation x X).choose_spec.1
  let R:ℝ:=(u+1)/2
  have R0:0<R:=by dsimp [R];linarith [U.1]
  have R1:R<1:=by dsimp [R];linarith [U.2]
  have UR:u∈Ioo 0 R:=⟨U.1,by dsimp [R];linarith [U.2]⟩
  have E:HasDerivAt (fullPathAt D₀)
      (masterAccel a K c s₀ (fullPathAt Y₀) (fullPathAt D₀) u) u:=by
    apply hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo
      ((actual_short_accel_uniform ha hot K0 Rt R0.le R1 S F G).mono Ioo_subset_Icc_self) ?_
      (fun x _=>full_path_tendsto_point G x) UR
    filter_upwards [A] with n N
    intro x X
    exact masterAccel_actual ha hot N ⟨X.1,X.2.trans R1⟩
  refine ⟨_,X,E,?_⟩
  have NZ:(f a u:ℂ)≠0:=ofReal_ne_zero.mpr (exterior_positive ha hot ⟨U.1.le,U.2⟩).ne'
  unfold masterAccel
  field_simp [NZ]
  ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
