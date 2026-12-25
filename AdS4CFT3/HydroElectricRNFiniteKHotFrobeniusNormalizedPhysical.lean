import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusNormalizedScalar
/-!
# Genuine physical normalized polar readouts including s=−b

The holomorphic normalized source and value are identified with
the true continuous radial divided-difference solution at the
special point by uniqueness of the punctured frequency limit.
This gives the same analytic functions an actual unit-horizon
regular master interpretation at every half-strip frequency.
-/
noncomputable section
set_option maxHeartbeats 190000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar HotDarboux

def normalizedGlobalY (a K c:ℝ) (ha:0<a) (hot:a<3) (K0:0<K) (Rt:rootEq a K c) (s:ℂ):ℝ→ℂ:=
  if s= -(b K c:ℂ) then fullPathAt (specialNormalizedY a K c ha hot K0 Rt s)
  else fun u=>(s+(b K c:ℂ))⁻¹*partnerY a K c s
    (incomingGlobalY a K c ha.le hot s) (incomingGlobalD a K c ha.le hot s) u
def normalizedGlobalD (a K c:ℝ) (ha:0<a) (hot:a<3) (K0:0<K) (Rt:rootEq a K c) (s:ℂ):ℝ→ℂ:=
  if s= -(b K c:ℂ) then fullPathAt (specialNormalizedD a K c ha hot K0 Rt s)
  else fun u=>(s+(b K c:ℂ))⁻¹*partnerD a K c s
    (incomingGlobalY a K c ha.le hot s) (incomingGlobalD a K c ha.le hot s) u

theorem special_normalized_UV {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) (Rt:rootEq a K c)
    (S:-(b K c:ℂ)∈incomingOpenHalfStrip a):
    let s₀:=-(b K c:ℂ)
    let y:=fullPathAt (specialNormalizedY a K c ha hot K0 Rt s₀)
    let d:=fullPathAt (specialNormalizedD a K c ha hot K0 Rt s₀)
    y 0=normalizedPolarValue a K c ha.le hot s₀∧
      robin K c s₀ y d=normalizedPolarSource a K c ha.le hot s₀:=by
  let s₀:=-(b K c:ℂ)
  let A:=frequencyChart a K c ha.le hot s₀
  let Y:=specialNormalizedY a K c ha hot K0 Rt
  let D:=specialNormalizedD a K c ha hot K0 Rt
  let L:=fun z=>fullPathAt (Y z) 0
  let M:=fun z=>robin K c z (fullPathAt (Y z)) (fullPathAt (D z))
  have P:s₀∈A.incomingDomain K c:=incoming_frequency_chart_center ha.le hot S
  have Q:A.incomingDomain K c∈𝓝 s₀:=incoming_frequency_neighborhood ha.le hot S
  obtain ⟨Ya,Da⟩:=special_normalized_analytic ha hot K0 Rt P
  have YC:Tendsto Y (𝓝[≠] s₀) (𝓝 (Y s₀)):=Ya.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have DC:Tendsto D (𝓝[≠] s₀) (𝓝 (D s₀)):=Da.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have LT:Tendsto L (𝓝[≠] s₀) (𝓝 (L s₀)):=full_path_tendsto_point YC 0
  have DT:=full_path_tendsto_point DC 0
  have I:Tendsto id (𝓝[≠] s₀) (𝓝 s₀):=tendsto_id.mono_left nhdsWithin_le_nhds
  have MT:Tendsto M (𝓝[≠] s₀) (𝓝 (M s₀)):=
    DT.add ((tendsto_const_nhds.sub I).mul LT)
  have T:∀ᶠ z in 𝓝[≠] s₀,L z=normalizedPolarValue a K c ha.le hot z∧
      M z=normalizedPolarSource a K c ha.le hot z:=by
    filter_upwards [mem_nhdsWithin_of_mem_nhds Q,self_mem_nhdsWithin] with z Z N
    obtain ⟨U,C⟩:=incoming_global_local_readouts ha.le hot A Z
    have G:chartPolarSource A K c z=incomingGlobalPolarSource a K c ha.le hot z:=by
      unfold chartPolarSource incomingGlobalPolarSource
      rw [U,C]
    have H:chartPolarValue A K c z=incomingGlobalPolarValue a K c ha.le hot z:=by
      unfold chartPolarValue incomingGlobalPolarValue
      rw [U,C]
    obtain ⟨_,_,V,R⟩:=actual_incoming_polar_partner ha hot K0 Rt A Z
    obtain ⟨E,F⟩:=special_normalized_offpoint ha hot K0 Rt S Z N
      (⟨0,by norm_num⟩:Icc (0:ℝ) 1)
    obtain ⟨NU,NV⟩:=normalized_polar_offpoint_values (K:=K) (c:=c) ha.le hot N
    have X0:(0:ℝ)∈Icc 0 1:=by norm_num
    have EY:fullPathAt (Y z) 0=(z+(b K c:ℂ))⁻¹*chartPolarY A K c z 0:=by
      rw [full_path_at _ X0]
      exact E
    have ED:fullPathAt (D z) 0=(z+(b K c:ℂ))⁻¹*chartPolarD A K c z 0:=by
      rw [full_path_at _ X0]
      exact F
    refine ⟨?_,?_⟩
    · dsimp [L]
      rw [EY,V,H,NV]
    · change robin K c z (fullPathAt (Y z)) (fullPathAt (D z))=_
      rw [NU,←G,←R]
      unfold robin
      rw [EY,ED]
      ring
  obtain ⟨Ua,Va⟩:=normalized_polar_analytic ha hot K0 Rt
  have VT:Tendsto (normalizedPolarValue a K c ha.le hot) (𝓝[≠] s₀)
      (𝓝 (normalizedPolarValue a K c ha.le hot s₀)):=
    (Va s₀ S).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have UT:Tendsto (normalizedPolarSource a K c ha.le hot) (𝓝[≠] s₀)
      (𝓝 (normalizedPolarSource a K c ha.le hot s₀)):=
    (Ua s₀ S).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact ⟨tendsto_nhds_unique LT (VT.congr' (T.mono fun z Z=>Z.1.symm)),
    tendsto_nhds_unique MT (UT.congr' (T.mono fun z Z=>Z.2.symm))⟩

theorem actual_normalized_global_polar {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) (Rt:rootEq a K c)
    {s:ℂ} (S:s∈incomingOpenHalfStrip a):
    let Y:=normalizedGlobalY a K c ha hot K0 Rt s
    let D:=normalizedGlobalD a K c ha hot K0 Rt s
    Regular a K c s Y D∧Y 1=1∧Y 0=normalizedPolarValue a K c ha.le hot s∧
      robin K c s Y D=normalizedPolarSource a K c ha.le hot s:=by
  by_cases E:s= -(b K c:ℂ)
  · subst s
    unfold normalizedGlobalY normalizedGlobalD
    simp only [if_pos rfl]
    have A:=actual_special_normalized_polar ha hot K0 Rt S
    have B:=special_normalized_UV ha hot K0 Rt S
    exact ⟨A.1,A.2,B.1,B.2⟩
  · unfold normalizedGlobalY normalizedGlobalD
    simp only [if_neg E]
    obtain ⟨R,H,V,U⟩:=actual_incoming_global_polar ha hot K0 Rt S
    obtain ⟨NU,NV⟩:=normalized_polar_offpoint_values (K:=K) (c:=c) ha.le hot E
    have N:s+(b K c:ℂ)≠0:=by intro Z;exact E (eq_neg_of_add_eq_zero_left Z)
    refine ⟨R.scale _,?_,?_,?_⟩
    · rw [H,add_comm (b K c:ℂ) s,inv_mul_cancel₀ N]
    · rw [V,NV]
    · rw [robin_scale,U,NU]

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
