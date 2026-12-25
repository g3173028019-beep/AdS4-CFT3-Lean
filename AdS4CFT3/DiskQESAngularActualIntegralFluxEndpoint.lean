import AdS4CFT3.DiskQESAngularPhysicalAxisReflectionFTC
import AdS4CFT3.DiskQESAngularFiniteModeRimSourceIntegrable

/-!
# Endpoint extension of an actual integral flux relation
The actual AC state mode flux has its exact compact
integral relation, with an integrable right hand side on
the rim strip. This suffices for the genuine one-sided
limit, with no differentiability of the flux required at
every interior point. The same interval argument gives
a finite axis limit under integrability there.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular

theorem actual_integral_flux_rim_limit {F G : ℝ→ℝ} {b : ℝ}
    (B : 0<b) (I : IntervalIntegrable G volume 0 b)
    (D : ∀r s,0 < r → r ≤ s → s < b →F s-F r=∫x in r..s,G x):
    ∃ℓ:ℝ,Tendsto F (𝓝[>] (0:ℝ)) (𝓝 ℓ) := by
  let c:=b/2
  have C:0<c:=by dsimp [c];linarith only [B]
  have CB:c<b:=by dsimp [c];linarith only [B]
  have J:IntervalIntegrable G volume 0 c:=I.mono_set (by rw [uIcc_of_le C.le,uIcc_of_le B.le];exact Icc_subset_Icc_right CB.le)
  let h:=fun t=>∫x in (0:ℝ)..t,G x
  have HC:ContinuousOn h (Icc (0:ℝ) c):=by
    simpa only [uIcc_of_le C.le] using intervalIntegral.continuousOn_primitive_interval' J (a:=(0:ℝ)) left_mem_uIcc
  have T:Tendsto h (𝓝[>] (0:ℝ)) (𝓝 0):=by
    have A:Tendsto h (𝓝[Icc (0:ℝ) c] 0) (𝓝 (h 0)):=HC 0 ⟨le_rfl,C.le⟩
    have B0:𝓝[>] (0:ℝ)≤𝓝[Icc (0:ℝ) c] 0:=
      nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT C) Ioo_subset_Icc_self)
    simpa only [h,intervalIntegral.integral_same] using A.mono_left B0
  refine ⟨F c-h c,?_⟩
  have E:∀t∈Ioo (0:ℝ) c,F t=F c-h c+h t:=by
    intro t T0
    have K:IntervalIntegrable G volume t c:=I.mono_set (by rw [uIcc_of_le T0.2.le,uIcc_of_le B.le];exact Icc_subset_Icc T0.1.le CB.le)
    have K0:IntervalIntegrable G volume 0 t:=J.mono_set (by rw [uIcc_of_le T0.1.le,uIcc_of_le C.le];exact Icc_subset_Icc_right T0.2.le)
    have M:=intervalIntegral.integral_add_adjacent_intervals K0 K
    change h t+(∫x in t..c,G x)=h c at M
    linarith only [D t c T0.1 T0.2.le CB,M]
  have L0:=T.const_add (F c-h c)
  rw [add_zero] at L0
  apply L0.congr'
  filter_upwards [Ioo_mem_nhdsGT C] with t X
  exact (E t X).symm

theorem actual_integral_flux_axis_limit {F G : ℝ→ℝ}
    (I : IntervalIntegrable G volume 0 1)
    (D : ∀r s,0 < r → r ≤ s → s < 1 →F s-F r=∫x in r..s,G x):
    ∃ℓ:ℝ,Tendsto F (𝓝[<] (1:ℝ)) (𝓝 ℓ) := by
  let f:=fun s=>F (1-s)
  let g:=fun s=> -G (1-s)
  have I0:IntervalIntegrable g volume 0 1:=by
    change IntervalIntegrable (-(fun s=>G (1-s))) volume 0 1
    simpa only [sub_self,sub_zero] using ((I.comp_sub_left 1).symm).neg
  have D0:∀r s,0 < r → r ≤ s → s < 1 →f s-f r=∫x in r..s,g x:=by
    intro r s R RS S
    have X:=D (1-s) (1-r) (sub_pos.mpr S) (by linarith only [RS]) (by linarith only [R])
    unfold f g
    rw [intervalIntegral.integral_neg,intervalIntegral.integral_comp_sub_left]
    linarith only [X]
  obtain ⟨ℓ,E⟩:=actual_integral_flux_rim_limit zero_lt_one I0 D0
  refine ⟨ℓ,?_⟩
  apply (E.comp actual_reflect_rim_from_axis).congr
  intro t
  change F (1-(1-t))=F t
  rw [sub_sub_cancel]

#print axioms actual_integral_flux_axis_limit
end AdS4CFT3.DiskQES.Angular
