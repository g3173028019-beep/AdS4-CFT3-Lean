import AdS4CFT3.HydroElectricRNShearUVCompactJost
import AdS4CFT3.HydroElectricRNShearUVDimensionalReadout
/-!
# Exact physical Euclidean RN tensor Dirichlet-to-Neumann asymptotics

The quotient below is obtained from the global horizon-normalized
Einstein tensor Jost solution. At each radial regulator its logarithmic
momentum really equals the infimum of the full Euclidean action.
After the regulator is removed, the separately proved large-frequency
estimate therefore applies to a *measured radial response*, not only to
an abstract action or a formal high-frequency ODE substitution.
-/
noncomputable section
set_option maxHeartbeats 325000
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV

def dirichletToNeumann {a:ℝ} (hot:a<3) (k δ:ℝ):ℝ:=
  waveP hot k (1/δ)/wave hot k (1/δ)
def physicalSubtracted {a:ℝ} (hot:a<3) (k δ:ℝ):ℝ:=
  dirichletToNeumann hot k δ-k^2/(δ*(1+k*δ))

def normalizedPath {a k δ:ℝ} (hot:a<3) (high:3-a<k) (dp:0<δ) (dh:δ<1):Stationary a k δ:=by
  let S:=compactField hot k δ
  have kp:0<k:=(sub_pos.mpr hot).trans high
  have ok:S≠0:=by
    change cap (wave hot k) δ≠0;rw [inside_cap dh]
    exact (no_nodes hot kp (inverse_domain dp dh)).2.1
  have G:=compact_continuity hot high dp
  refine ⟨fun z=>compactField hot k z/S,fun z=>compactD hot k z/S,
    fun z=>compactP hot k z/S,fun z=>compactQ hot k z/S,
    G.1.div_const S,G.2.1.div_const S,G.2.2.1.div_const S,G.2.2.2.div_const S,?_,?_,?_,?_,?_,?_⟩
  · intro x hx;exact (compact_system hot kp (dp.trans hx.1) hx.2).1.div_const S
  · intro x hx;exact (compact_system hot kp (dp.trans hx.1) hx.2).2.1.div_const S
  · intro x hx;rw [(compact_system hot kp (dp.trans_le hx.1) hx.2).2.2.1];ring
  · intro x hx;rw [(compact_system hot kp (dp.trans_le hx.1) hx.2).2.2.2];ring
  · exact div_self ok
  · simp [compactField,compactP,compactD,compactQ,cap_at]

theorem physical_at_cutoff {a k δ:ℝ} (hot:a<3) (high:3-a<k) (dp:0<δ) (db:δ≤b):
    action a k δ 1=dirichletToNeumann hot k δ:=by
  have dh:δ<1:=db.trans_lt (by norm_num [b]:b<1)
  let S:=normalizedPath hot high dp dh
  have H:=classical_dirichlet hot ((sub_pos.mpr hot).trans high) dp db S
  change action a k δ 1= -(compactP hot k δ/compactField hot k δ) at H
  rw [H];unfold compactP compactField dirichletToNeumann
  rw [inside_cap dh,inside_cap dh];ring

theorem uv_response_limit {a k:ℝ} (an:0≤a) (hot:a<3) (high:3-a<k):
    Tendsto (physicalSubtracted hot k) (𝓝[>](0:ℝ)) (𝓝 (boundaryValue a k)):=by
  have K:=unit_source_limit an hot ((sub_pos.mpr hot).trans high)
  apply K.congr';filter_upwards [Ioo_mem_nhdsGT (show 0<b by norm_num [b])] with δ h
  unfold unitSubtraction physicalSubtracted;rw [physical_at_cutoff hot high h.1 h.2.le]

theorem rn_measured_asymptotic {a:ℝ} (an:0≤a) (hot:a<3):
    (∀ᶠ k:ℝ in atTop,Tendsto (physicalSubtracted hot k) (𝓝[>](0:ℝ)) (𝓝 (boundaryValue a k)) ∧
      |boundaryValue a k-(uvCoefficient a-a/k)|≤325/k^3) ∧
    Tendsto (boundaryValue a) atTop (𝓝 (3*DC.energy a/8)) ∧
    Tendsto (fun k=>k*(boundaryValue a k-3*DC.energy a/8)) atTop (𝓝 (-a)):=by
  have H:3*DC.energy a/8=uvCoefficient a:=by unfold DC.energy uvCoefficient;ring
  rw [H];refine ⟨?_,shear_uv_limits an hot⟩
  filter_upwards [eventually_gt_atTop (3-a),cubic_remainder an hot] with k h b using ⟨uv_response_limit an hot h,b⟩

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
