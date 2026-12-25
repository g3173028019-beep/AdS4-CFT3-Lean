import AdS4CFT3.HydroElectricRNDispersiveSixthRow
import AdS4CFT3.HydroElectricRNAllMomentumCrossing

/-!
# Reading pressure from dispersive pure-electric high-frequency data

After the source calibration the sixth retarded coefficient is
`K⁴ V/2 + 3 P K² U/8`. In the JJ channel V vanishes identically:
the leading visible real dispersive signal is therefore order ω⁻⁶
and measures the physical pressure, in contrast to the preceding
absorptive coefficient which measures density squared.
-/
noncomputable section
set_option maxHeartbeats 380000
set_option backward.isDefEq.respectTransparency false
open Real Complex Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet
open GlobalRN Mixed Grand

def dimensionfulSixth (T P N K : ℝ) (u v : Source) :=
  K^4*physicalSubleading T P N K u v/2+3*P*K^2*physicalContinuum T K u v/8

theorem scale_sixth_limit {ι : Type*} {l : Filter ι} {r : ℝ} (rp : r≠0) (Q T K U V : ℝ)
    {t Z : ι→ℂ} (nn : ∀ᶠ i in l,t i≠0)
    (base : Tendsto (fun i=>(Z i-Transfer.matrixJet U V ((K/r)^2) (3*((K/r)^2)^2/8+Q^2) ((r:ℂ)*t i))/
      ((r:ℂ)*t i)^6) l (𝓝 (((((K/r)^2)^2*V/2+3*(1+Q^2)*(K/r)^2*U/8):ℝ):ℂ))) :
    Tendsto (fun i=>(((r*T:ℝ):ℂ)*Z i-Transfer.matrixJet (r^2*T*U) (r^3*T*V) (K^2)
      (3*K^4/8+(2*Q*r^2)^2/4) (t i))/(t i)^6) l
      (𝓝 (((K^4*(r^3*T*V)/2+3*((1+Q^2)*r^3)*K^2*(r^2*T*U)/8):ℝ):ℂ)) := by
  have e:=base.const_mul (((r^7*T:ℝ):ℂ))
  rw [←Complex.ofReal_mul,physical_units_sixth rp] at e
  apply e.congr'; filter_upwards [nn] with i n
  rw [←Transfer.dimensional_scaling rp Q T K U V];push_cast;field_simp [Complex.ofReal_ne_zero.mpr rp,n]

theorem physical_sixth_expansion {ι : Type*} {l : Filter ι} {Q r K : ℝ} (qp : 0<Q) (rp : 0<r)
    (hot : Q^2<3) (kn : K≠0) (u v : Source) {s : ι→ℂ} (hs : ∀i,0≤(s i).re) (lg : Tendsto (fun i=>‖s i‖) l atTop) :
    let T:=RN.horizonTemp Q r; let P:=RN.pressure Q r; let N:=RN.numberDensity Q r
    Tendsto (fun i=>(dimensionalCausal hot r K u v (s i)-dimensionfulMatrixJet T P N K u v (s i)⁻¹)/((s i)⁻¹)^6) l
      (𝓝 ((dimensionfulSixth T P N K u v:ℝ):ℂ)) := by
  let T:=RN.horizonTemp Q r; let ν:=electricUnit Q r; let k:=(K/r)^2
  let U:=uvMatrix (Q^2) k ν (forceSource u) (forceSource v); let V:=secondMatrix (Q^2) k ν (forceSource u) (forceSource v)
  let z:=fun i=>s i/(r:ℂ)
  have hp (i:ι):0≤(z i).re := by simp only [z,Complex.div_ofReal_re]; exact div_nonneg (hs i) rp.le
  have large:Tendsto (fun i=>‖z i‖) l atTop := by simpa only [z,norm_div,Complex.norm_real,Real.norm_of_nonneg rp.le] using lg.atTop_div_const rp
  have hi (i:ι):(z i)⁻¹=(r:ℂ)*(s i)⁻¹ := by change (s i/(r:ℂ))⁻¹=_; rw [inv_div,div_eq_mul_inv]
  have h:=physical_row_sixth (sq_pos_of_pos qp) hot (div_ne_zero kn rp.ne') (unit_positive qp rp).ne' (forceSource u) (forceSource v) hp large
  simp only [hi,dimensionlessMatrixJet,sixthRow] at h
  have e:=scale_sixth_limit rp.ne' Q T K U V ((lg.eventually_gt_atTop 0).mono fun i p=>inv_ne_zero (norm_pos_iff.mp p)) h
  have cu:r^2*T*U=physicalContinuum T K u v := continuum_units qp rp K u v
  have cv:r^3*T*V=physicalSubleading T (RN.pressure Q r) (RN.numberDensity Q r) K u v := subleading_units qp rp K u v
  rw [cu,cv] at e; exact e

theorem edge_sixth_real (z : ℂ) (ω : ℝ) : (z/(Transfer.edge ω⁻¹)^6).re= -(ω^6*z.re) := by
  have h:(Transfer.edge ω⁻¹)^6= -(((ω⁻¹)^6:ℝ):ℂ) := by unfold Transfer.edge; rw [mul_pow]; norm_num [pow_succ,Complex.I_sq]
  rw [h,div_neg,Complex.neg_re,Complex.div_ofReal_re];simp [div_eq_mul_inv,inv_pow,mul_comm]

theorem pure_current_pressure {Q r K : ℝ} (qp : 0<Q) (rp : 0<r) (hot : Q^2<3) (kn : K≠0) :
    let T:=RN.horizonTemp Q r; let P:=RN.pressure Q r
    Tendsto (fun ω:ℝ=> -ω^6*(dimensionalAxis hot r K electricSource electricSource ω).re) atTop
      (𝓝 (3*P*T*K^4/8)) := by
  have lg:Tendsto (fun ω:ℝ=>‖lap ω‖) atTop atTop := by
    simpa only [lap,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs] using tendsto_abs_atTop_atTop
  have E:=physical_sixth_expansion qp rp hot kn electricSource electricSource realAxis lg
  simp_rw [physical_axis qp rp hot kn electricSource electricSource] at E
  simp only [lap,Transfer.edge_inversion] at E
  have h:=Complex.continuous_re.continuousAt.tendsto.comp E
  let T:=RN.horizonTemp Q r; let P:=RN.pressure Q r; let N:=RN.numberDensity Q r
  let R:=dimensionalAxis hot r K electricSource electricSource
  change Tendsto (fun ω:ℝ=>((R ω-dimensionfulMatrixJet T P N K electricSource electricSource
    (Transfer.edge ω⁻¹))/(Transfer.edge ω⁻¹)^6).re) atTop (𝓝 (dimensionfulSixth T P N K electricSource electricSource)) at h
  have zero (ω:ℝ) : (dimensionfulMatrixJet T P N K electricSource electricSource (Transfer.edge ω⁻¹)).re=0 := by
    rw [dimensionfulMatrixJet,Transfer.dispersive_jet];simp [physicalSubleading,electricSource]
  have coeff:dimensionfulSixth T P N K electricSource electricSource=3*P*T*K^4/8 := by
    simp [dimensionfulSixth,physicalSubleading,physicalContinuum,electricSource];ring
  rw [coeff] at h; apply h.congr; intro ω
  rw [edge_sixth_real,Complex.sub_re,zero,sub_zero];ring

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet
