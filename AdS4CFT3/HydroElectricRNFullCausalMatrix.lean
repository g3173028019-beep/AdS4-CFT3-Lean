import AdS4CFT3.HydroElectricRNCausalRows
import AdS4CFT3.HydroElectricRNPhysicalScaling
import AdS4CFT3.HydroNonlinearRNPhysicalMoments

/-!
# Fifth-order UV expansion of the actual retarded two-source response

The longitudinal electric and stress sources share this jet, with real
first two matrices fixed by the radial source map. The result is first
computed for the diagonalized ingoing fields, then for the reduced
analytic causal response without its spurious algebraic-sheet pole.
-/
noncomputable section
set_option maxHeartbeats 520000
set_option backward.isDefEq.respectTransparency false
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet
open GlobalRN Grand Mixed

def dimensionfulMatrixJet (T P N K : ℝ) (u v : Source) :=
  Transfer.matrixJet (physicalContinuum T K u v) (physicalSubleading T P N K u v)
    (K^2) (3*K^4/8+N^2/4)

def dimensionalCausal {Q : ℝ} (hot : Q^2<3) (r K : ℝ) (u v : Source) (s : ℂ) :=
  ((r*RN.horizonTemp Q r:ℝ):ℂ)*physical hot (electricUnit Q r) (forceSource u) (forceSource v) (K/r) (s/(r:ℂ))

/-- Dimensionful complex-frequency endpoint. Both the normalization
and all five coefficients are those of the calibrated force sources. -/
theorem physical_expansion {ι : Type*} {l : Filter ι} {Q r K : ℝ} (qp : 0<Q) (rp : 0<r)
    (hot : Q^2<3) (kn : K≠0) (u v : Source) {s : ι→ℂ} (hs : ∀i,0≤(s i).re)
    (lg : Tendsto (fun i=>‖s i‖) l atTop) :
    Tendsto (fun i=>(dimensionalCausal hot r K u v (s i)-dimensionfulMatrixJet (RN.horizonTemp Q r)
      (RN.pressure Q r) (RN.numberDensity Q r) K u v (s i)⁻¹)/((s i)⁻¹)^5) l (𝓝 0) := by
  let T:=RN.horizonTemp Q r; let ν:=electricUnit Q r; let a:=Q^2; let q:=K/r; let k:=q^2
  let U:=uvMatrix a k ν (forceSource u) (forceSource v); let V:=secondMatrix a k ν (forceSource u) (forceSource v)
  let z:=fun i=>s i/(r:ℂ)
  have hp (i:ι):0≤(z i).re := by simp only [z,Complex.div_ofReal_re]; exact div_nonneg (hs i) rp.le
  have large:Tendsto (fun i=>‖z i‖) l atTop := by
    simpa only [z,norm_div,Complex.norm_real,Real.norm_of_nonneg rp.le] using lg.atTop_div_const rp
  have hi (i:ι):(z i)⁻¹=(r:ℂ)*(s i)⁻¹ := by change (s i/(r:ℂ))⁻¹=_; rw [inv_div,div_eq_mul_inv]
  have h:=causal_expansion (sq_pos_of_pos qp) hot (div_ne_zero kn rp.ne') (unit_positive qp rp).ne'
    (forceSource u) (forceSource v) hp large
  simp only [hi,dimensionlessMatrixJet] at h
  have E:=Transfer.scaled_matrix_limit rp.ne' Q T K U V
    ((lg.eventually_gt_atTop 0).mono fun i p=>inv_ne_zero (norm_pos_iff.mp p)) h
  have cu:r^2*T*U=physicalContinuum T K u v := continuum_units qp rp K u v
  have cv:r^3*T*V=physicalSubleading T (RN.pressure Q r) (RN.numberDensity Q r) K u v := subleading_units qp rp K u v
  rw [cu,cv] at E; exact E

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet
