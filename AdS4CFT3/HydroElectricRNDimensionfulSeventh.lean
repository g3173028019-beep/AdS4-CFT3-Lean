import AdS4CFT3.HydroElectricRNPhysicalSeventhBound
import AdS4CFT3.HydroElectricRNPressureReadout

/-!
# Bounded subleading error with the two horizon units restored

The two finite-bias states can have different horizon radii even at
the same physical temperature. Hence their seventh error constants
are rescaled separately before a common physical frequency is taken.
-/
noncomputable section
set_option maxHeartbeats 390000
set_option backward.isDefEq.respectTransparency false
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet
open GlobalRN Mixed Grand

theorem scaled_six_jet {r : ℝ} (rn : r≠0) (Q T K U V : ℝ) (t : ℂ) :
    ((r*T:ℝ):ℂ)*(Transfer.matrixJet U V ((K/r)^2) (3*((K/r)^2)^2/8+Q^2) ((r:ℂ)*t)+
      ((((K/r)^2)^2*V/2+3*(1+Q^2)*(K/r)^2*U/8:ℝ):ℂ)*((r:ℂ)*t)^6)=
      Transfer.matrixJet (r^2*T*U) (r^3*T*V) (K^2) (3*K^4/8+(2*Q*r^2)^2/4) t+
        ((K^4*(r^3*T*V)/2+3*((1+Q^2)*r^3)*K^2*(r^2*T*U)/8:ℝ):ℂ)*t^6 := by
  rw [mul_add,Transfer.dimensional_scaling rn,←physical_units_sixth rn];push_cast;ring

theorem dimensional_seventh_bound {ι : Type*} {l : Filter ι} {Q r K : ℝ} (qp : 0<Q) (rp : 0<r)
    (hot : Q^2<3) (kn : K≠0) (u v : Source) {s : ι→ℂ} (hs : ∀i,0≤(s i).re) (lg : Tendsto (fun i=>‖s i‖) l atTop) :
    let T:=RN.horizonTemp Q r;let P:=RN.pressure Q r;let N:=RN.numberDensity Q r
    ∃C≥0,∀ᶠ i in l,‖dimensionalCausal hot r K u v (s i)-(dimensionfulMatrixJet T P N K u v (s i)⁻¹+
      ((dimensionfulSixth T P N K u v:ℝ):ℂ)*((s i)⁻¹)^6)‖≤C*‖(s i)⁻¹‖^7 := by
  let T:=RN.horizonTemp Q r;let ν:=electricUnit Q r;let k:=(K/r)^2
  let U:=uvMatrix (Q^2) k ν (forceSource u) (forceSource v);let V:=secondMatrix (Q^2) k ν (forceSource u) (forceSource v)
  let z:=fun i=>s i/(r:ℂ)
  have hp (i:ι):0≤(z i).re := by simp only [z,Complex.div_ofReal_re];exact div_nonneg (hs i) rp.le
  have large:Tendsto (fun i=>‖z i‖) l atTop := by simpa only [z,norm_div,Complex.norm_real,Real.norm_of_nonneg rp.le] using lg.atTop_div_const rp
  have hi (i:ι):(z i)⁻¹=(r:ℂ)*(s i)⁻¹ := by change (s i/(r:ℂ))⁻¹=_;rw [inv_div,div_eq_mul_inv]
  obtain ⟨C,cp,B⟩:=actual_source_seventh_bound (sq_pos_of_pos qp) hot (div_ne_zero kn rp.ne') (unit_positive qp rp).ne'
    (forceSource u) (forceSource v) hp large
  let c:=((r*T:ℝ):ℂ)
  refine ⟨‖c‖*C*‖(r:ℂ)‖^7,by positivity,?_⟩
  filter_upwards [B] with i b
  let t:=(s i)⁻¹; let X:=physical hot ν (forceSource u) (forceSource v) (K/r) (z i)
  let P:=dimensionlessMatrixJet (Q^2) k ν (forceSource u) (forceSource v) ((r:ℂ)*t)+
    ((sixthRow (Q^2) k ν (forceSource u) (forceSource v):ℝ):ℂ)*((r:ℂ)*t)^6
  rw [hi i] at b; change ‖X-P‖≤C*‖(r:ℂ)*t‖^7 at b
  have eq:=scaled_six_jet rp.ne' Q T K U V t
  have cu:r^2*T*U=physicalContinuum T K u v := continuum_units qp rp K u v
  have cv:r^3*T*V=physicalSubleading T (RN.pressure Q r) (RN.numberDensity Q r) K u v := subleading_units qp rp K u v
  rw [cu,cv] at eq
  change ‖c*X-(dimensionfulMatrixJet T (RN.pressure Q r) (RN.numberDensity Q r) K u v t+
    ((dimensionfulSixth T (RN.pressure Q r) (RN.numberDensity Q r) K u v:ℝ):ℂ)*t^6)‖≤_
  change c*P=dimensionfulMatrixJet T (RN.pressure Q r) (RN.numberDensity Q r) K u v t+
    ((dimensionfulSixth T (RN.pressure Q r) (RN.numberDensity Q r) K u v:ℝ):ℂ)*t^6 at eq
  rw [←eq,←mul_sub,norm_mul];refine (mul_le_mul_of_nonneg_left b (norm_nonneg c)).trans_eq ?_
  rw [norm_mul,mul_pow];ring

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet
