import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusBanachPartner
import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusBanachRegularLimit
/-!
# True normalized polar field through the algebraically special zero

Take the Banach-valued divided difference at s*=−b of the whole
actual polar path, which was proved to vanish identically at s*.
For s≠s* it is precisely the physically unit-horizon incoming
polar field. At s* the analytic divided difference has a uniform
limit in both actual field and slope; the closed-path ODE limit
theorem proves the genuine regular master equation and horizon
normalization there. No formal differentiation of a boundary
ratio is substituted for the actual bulk equation.
-/
noncomputable section
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 100000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open Polar HotDarboux

def specialNormalizedY (a K c:ℝ) (ha:0<a) (hot:a<3) (K0:0<K) (Rt:rootEq a K c):ℂ→FullRadial:=
  let s₀:=-(b K c:ℂ)
  let A:=frequencyChart a K c ha.le hot s₀
  dslope (A.banachPolarY (ha:=ha) K0 Rt) s₀
def specialNormalizedD (a K c:ℝ) (ha:0<a) (hot:a<3) (K0:0<K) (Rt:rootEq a K c):ℂ→FullRadial:=
  let s₀:=-(b K c:ℂ)
  let A:=frequencyChart a K c ha.le hot s₀
  dslope (A.banachPolarD (ha:=ha) K0 Rt) s₀

theorem special_normalized_analytic {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) (Rt:rootEq a K c)
    {s:ℂ} (P:s∈(frequencyChart a K c ha.le hot (-(b K c:ℂ))).incomingDomain K c):
    AnalyticAt ℂ (specialNormalizedY a K c ha hot K0 Rt) s ∧
      AnalyticAt ℂ (specialNormalizedD a K c ha hot K0 Rt) s:=by
  let A:=frequencyChart a K c ha.le hot (-(b K c:ℂ))
  obtain ⟨Y,D⟩:=A.banach_polar_analytic (ha:=ha) K0 Rt P
  exact ⟨Y.dslope _,D.dslope _⟩

theorem special_normalized_offpoint {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) (Rt:rootEq a K c)
    (S:-(b K c:ℂ)∈incomingOpenHalfStrip a) {s:ℂ}
    (P:s∈(frequencyChart a K c ha.le hot (-(b K c:ℂ))).incomingDomain K c)
    (N:s≠ -(b K c:ℂ)) (u:Icc (0:ℝ) 1):
    let A:=frequencyChart a K c ha.le hot (-(b K c:ℂ))
    let g:=(s+(b K c:ℂ))⁻¹
    specialNormalizedY a K c ha hot K0 Rt s u=g*chartPolarY A K c s u ∧
      specialNormalizedD a K c ha hot K0 Rt s u=g*chartPolarD A K c s u:=by
  let A:=frequencyChart a K c ha.le hot (-(b K c:ℂ))
  obtain ⟨Y0,D0⟩:=incoming_special_banach_zero ha hot K0 Rt S
  obtain ⟨Y,D⟩:=A.banach_polar_values (ha:=ha) K0 Rt P u
  dsimp only
  unfold specialNormalizedY specialNormalizedD
  rw [dslope_of_ne _ N,dslope_of_ne _ N,slope_def_module,slope_def_module,Y0,D0,sub_zero,sub_zero]
  constructor
  · change (s-(-(b K c:ℂ)))⁻¹*A.banachPolarY (ha:=ha) K0 Rt s u=_
    rw [Y,sub_neg_eq_add]
  · change (s-(-(b K c:ℂ)))⁻¹*A.banachPolarD (ha:=ha) K0 Rt s u=_
    rw [D,sub_neg_eq_add]

theorem special_normalized_regular_offpoint {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) (Rt:rootEq a K c)
    (S:-(b K c:ℂ)∈incomingOpenHalfStrip a) {s:ℂ}
    (P:s∈(frequencyChart a K c ha.le hot (-(b K c:ℂ))).incomingDomain K c)
    (N:s≠ -(b K c:ℂ)):
    let Y:=fullPathAt (specialNormalizedY a K c ha hot K0 Rt s)
    let D:=fullPathAt (specialNormalizedD a K c ha hot K0 Rt s)
    Regular a K c s Y D∧Y 1=1:=by
  let A:=frequencyChart a K c ha.le hot (-(b K c:ℂ))
  let g:=(s+(b K c:ℂ))⁻¹
  obtain ⟨R,H,_,_⟩:=actual_incoming_polar_partner ha hot K0 Rt A P
  have E:∀u∈Icc (0:ℝ) 1,
      fullPathAt (specialNormalizedY a K c ha hot K0 Rt s) u=g*chartPolarY A K c s u ∧
        fullPathAt (specialNormalizedD a K c ha hot K0 Rt s) u=g*chartPolarD A K c s u:=by
    intro u U
    rw [full_path_at _ U,full_path_at _ U]
    exact special_normalized_offpoint ha hot K0 Rt S P N ⟨u,U⟩
  refine ⟨polar_regular_congr_closed (R.scale g)
    (fun u U=>(E u U).1.symm) (fun u U=>(E u U).2.symm),?_⟩
  change fullPathAt (specialNormalizedY a K c ha hot K0 Rt s) 1=1
  rw [(E 1 (by norm_num)).1,H]
  have J:s+(b K c:ℂ)≠0:=by intro Z;apply N;exact eq_neg_of_add_eq_zero_left Z
  unfold g
  rw [add_comm (b K c:ℂ) s,inv_mul_cancel₀ J]

theorem actual_special_normalized_polar {a K c:ℝ} (ha:0<a) (hot:a<3) (K0:0<K) (Rt:rootEq a K c)
    (S:-(b K c:ℂ)∈incomingOpenHalfStrip a):
    let s₀:=-(b K c:ℂ)
    let Y:=fullPathAt (specialNormalizedY a K c ha hot K0 Rt s₀)
    let D:=fullPathAt (specialNormalizedD a K c ha hot K0 Rt s₀)
    Regular a K c s₀ Y D∧Y 1=1:=by
  let s₀:=-(b K c:ℂ)
  let A:=frequencyChart a K c ha.le hot s₀
  let Y:=specialNormalizedY a K c ha hot K0 Rt
  let D:=specialNormalizedD a K c ha hot K0 Rt
  have P:s₀∈A.incomingDomain K c:=incoming_frequency_chart_center ha.le hot S
  have Q:A.incomingDomain K c∈𝓝 s₀:=incoming_frequency_neighborhood ha.le hot S
  obtain ⟨YA,DA⟩:=special_normalized_analytic ha hot K0 Rt P
  have YC:Tendsto Y (𝓝[≠] s₀) (𝓝 (Y s₀)):=YA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have DC:Tendsto D (𝓝[≠] s₀) (𝓝 (D s₀)):=DA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have F:∀ᶠ z in 𝓝[≠] s₀,
      Regular a K c z (fullPathAt (Y z)) (fullPathAt (D z))∧fullPathAt (Y z) 1=1:=by
    filter_upwards [mem_nhdsWithin_of_mem_nhds Q,self_mem_nhdsWithin] with z Z N
    exact special_normalized_regular_offpoint ha hot K0 Rt S Z N
  have T:Regular a K c s₀ (fullPathAt (Y s₀)) (fullPathAt (D s₀)):=
    polar_regular_path_limit ha.le hot K0 Rt (tendsto_id.mono_left nhdsWithin_le_nhds) YC DC
      (F.mono fun z Z=>Z.1)
  have V:Tendsto (fun z=>fullPathAt (Y z) 1) (𝓝[≠] s₀) (𝓝 (1:ℂ)):=
    tendsto_const_nhds.congr' (F.mono fun z Z=>Z.2.symm)
  exact ⟨T,tendsto_nhds_unique (full_path_tendsto_point YC 1) V⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
