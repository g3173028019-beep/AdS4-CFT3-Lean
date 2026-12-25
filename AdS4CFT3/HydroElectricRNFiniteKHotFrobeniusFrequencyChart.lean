import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusCrossingChart
/-!
# Genuine analytic radial chart about an arbitrary interior Frobenius frequency
The common matching radius is fixed from (a,K,c). Enlarge the
physical Bielecki damping to exceed the matrix bounds at both
static center and the specified s₀ in the rigorous open
nonresonant Frobenius disk. The resulting actual radial chart
contains s₀ and an open complex neighborhood of it, including
both frequency half-planes when s₀ is purely imaginary.
-/
noncomputable section
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 100000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
open AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer

def frequencyChart (a K c:ℝ) (ha:0≤a) (hot:a<3) (s₀:ℂ):CrossingChart a ha hot:=by
  let B:=CrossingChart.standard ha hot K c
  let σ:=B.σ+‖rnJointMatrix a B.r ha hot B.rpos (K,c,s₀)‖+1
  have H:0≤‖rnJointMatrix a B.r ha hot B.rpos (K,c,s₀)‖:=@norm_nonneg (Coeff B.r 1) _ _
  have S:0<σ:=by dsimp [σ];linarith [B.σpos]
  have T:‖rnJointMatrix a B.r ha hot B.rpos (B.Kstar,B.cstar,0)‖<σ:=by
    dsimp [σ]
    linarith [B.σbound]
  exact { B with σ:=σ, σpos:=S, σbound:=T }

lemma frequency_chart_matrix_bound {a K c:ℝ} (ha:0≤a) (hot:a<3) (s₀:ℂ):
    let A:=frequencyChart a K c ha hot s₀
    ‖rnJointMatrix a A.r ha hot A.rpos (K,c,s₀)‖<A.σ:=by
  dsimp only
  let B:=CrossingChart.standard ha hot K c
  change ‖rnJointMatrix a B.r ha hot B.rpos (K,c,s₀)‖<
    B.σ+‖rnJointMatrix a B.r ha hot B.rpos (K,c,s₀)‖+1
  linarith [B.σpos]

lemma frequency_chart_center_mem_domain {a K c:ℝ} (ha:0≤a) (hot:a<3) {s₀:ℂ}
    (S:s₀∈frobOpenDisk a):
    (K,c,s₀)∈(frequencyChart a K c ha hot s₀).domain:=by
  let A:=frequencyChart a K c ha hot s₀
  have T:s₀∈frobDisk a:=(show ‖s₀‖<hotKappa a/4 from S).le
  have C:frobGrowth a K c≤A.cap:=by
    change frobGrowth a K c≤frobGrowth a K c+1
    linarith
  have B:=frequency_chart_matrix_bound (K:=K) (c:=c) ha hot s₀
  exact ⟨⟨T,C⟩,S,rnJointOperator_small ha hot A.rpos A.rlt.le A.σpos B⟩

theorem frequency_chart_fixed_neighborhood {a K c:ℝ} (ha:0≤a) (hot:a<3) {s₀:ℂ}
    (S:s₀∈frobOpenDisk a):
    {s|(K,c,s)∈(frequencyChart a K c ha hot s₀).domain}∈𝓝 s₀:=by
  let A:=frequencyChart a K c ha hot s₀
  have P:(K,c,s₀)∈A.domain:=frequency_chart_center_mem_domain ha hot S
  have C:frobGrowth a K c≤A.cap:=P.1.2
  have OC:Continuous A.op:=rnJointOperator_continuous a A.r A.σ ha hot A.rpos A.rlt.le A.σpos
  have PC:Continuous (fun s:ℂ=>(K,c,s)):=continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have NC:Continuous (fun t:Traj A.r 1→L[ℂ]Traj A.r 1=>‖t‖):=@continuous_norm (Traj A.r 1→L[ℂ]Traj A.r 1) _
  have N:Continuous (fun s:ℂ=>‖A.op (K,c,s)‖):=NC.comp (OC.comp PC)
  have E:∀ᶠ s in 𝓝 s₀,‖A.op (K,c,s)‖<1:=(N.tendsto s₀).eventually (Iio_mem_nhds P.2.2)
  have U:frobOpenDisk a∈𝓝 s₀:=(frobOpenDisk_isOpen a).mem_nhds S
  filter_upwards [E,U] with s T H
  exact ⟨⟨(show ‖s‖<hotKappa a/4 from H).le,C⟩,H,T⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotFrobenius
