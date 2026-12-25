import AdS4CFT3.HydroDensityMixedCovariance

/-!
# Independent grand-canonical check of the coupled energy/charge covariance

Use thermodynamic force coordinates β=1/T and α=βμ. At fixed α the
horizon charge Q is constant and r varies. At fixed β we use the true
isotherm r(Q+t) supplied by the equation of state. The two cross
derivatives coincide without invoking any retarded correlator, and
the resulting squared thermodynamic correlation agrees exactly with
the two-vertex response. Densities use the common unit g=1.
-/
noncomputable section
set_option maxHeartbeats 600000
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.Grand
open RN Charge

def βforce (Q r : ℝ) := 1/horizonTemp Q r
def αforce (Q r : ℝ) := βforce Q r*Thermo.chemical Q r
def energy (Q r : ℝ) := 2*pressure Q r
def massieu (Q r : ℝ) := βforce Q r*pressure Q r

def alongAlpha (f : ℝ → ℝ → ℝ) (Q r t : ℝ) := f Q (r+t)
def alongBeta (f : ℝ → ℝ → ℝ) (Q r t : ℝ) := f (Q+t) (Thermo.rt Q r t)

/-- Thermodynamic derivatives are ratios of actual tangent measurements
on these two curves, not entries defined by the final covariance formula. -/
def onAlpha (f : ℝ → ℝ → ℝ) (Q r : ℝ) :=
  deriv (alongAlpha f Q r) 0 / deriv (alongAlpha βforce Q r) 0
def onBeta (f : ℝ → ℝ → ℝ) (Q r : ℝ) :=
  deriv (alongBeta f Q r) 0 / deriv (alongBeta αforce Q r) 0

theorem temperature_positive {Q r : ℝ} (rp : 0<r) (hot : Q^2<3) :
    0<horizonTemp Q r := by unfold horizonTemp; have := sub_pos.mpr hot; positivity

theorem force_levels {Q r : ℝ} (rp : 0<r) (hot : Q^2<3) :
    (∀ᶠ t in 𝓝 (0:ℝ), alongAlpha αforce Q r t=αforce Q r) ∧
    (∀ᶠ t in 𝓝 (0:ℝ), alongBeta βforce Q r t=βforce Q r) := by
  constructor
  · have t : Tendsto (fun t : ℝ => r+t) (𝓝 0) (𝓝 r) := by
      simpa using (tendsto_id (x:=𝓝 (0:ℝ))).const_add r
    filter_upwards [t.eventually_ne rp.ne'] with x xn
    unfold alongAlpha αforce βforce horizonTemp Thermo.chemical
    field_simp [rp.ne',(sub_pos.mpr hot).ne',xn,Real.pi_ne_zero]
  · obtain ⟨_,_,T⟩ := Thermo.variations (Q:=Q) (r:=r) (g:=(1:ℝ)) hot one_ne_zero
    filter_upwards [T] with x tx
    change 1/Thermo.temp (Q+x) (Thermo.rt Q r x)=1/Thermo.temp Q r
    rw [tx]

private theorem radial_tangents {Q r : ℝ} (rp : 0<r) (hot : Q^2<3) :
    HasDerivAt (alongAlpha βforce Q r) (-(4*π)/(r^2*(3-Q^2))) 0 ∧
    HasDerivAt (alongAlpha energy Q r) (6*(1+Q^2)*r^2) 0 ∧
    HasDerivAt (alongAlpha numberDensity Q r) (4*Q*r) 0 := by
  have R : HasDerivAt (fun t : ℝ => r+t) 1 0 := (hasDerivAt_id' _).const_add _
  have dn : (r+0)*(3-Q^2)/(4*π)≠0 := by
    rw [add_zero]; exact (temperature_positive rp hot).ne'
  refine ⟨?_,?_,?_⟩
  · have dt := (R.mul_const (3-Q^2)).div_const (4*π)
    apply ((hasDerivAt_const (0:ℝ) (1:ℝ)).fun_div dt dn).congr_deriv
    simp only [add_zero,one_mul,zero_mul,zero_sub]
    field_simp [rp.ne',(sub_pos.mpr hot).ne',Real.pi_ne_zero]
  · apply (((R.fun_pow 3).const_mul (1+Q^2)).const_mul 2).congr_deriv
    simp; ring
  · apply ((R.fun_pow 2).const_mul (2*Q)).congr_deriv
    simp; ring

private theorem isothermal_tangents {Q r : ℝ} (rp : 0<r) (hot : Q^2<3) :
    HasDerivAt (alongBeta αforce Q r) (βforce Q r*(2*r*(3+Q^2)/(3-Q^2))) 0 ∧
    HasDerivAt (alongBeta energy Q r) (8*Q*r^3*(3+Q^2)/(3-Q^2)) 0 ∧
    HasDerivAt (alongBeta numberDensity Q r) (6*r^2*(1+Q^2)/(3-Q^2)) 0 := by
  obtain ⟨n,μ,_⟩ := Thermo.variations (Q:=Q) (r:=r) (g:=(1:ℝ)) hot one_ne_zero
  have dq : HasDerivAt (fun t : ℝ => Q+t) 1 0 := (hasDerivAt_id' _).const_add _
  have den := (hasDerivAt_const (0:ℝ) (3:ℝ)).fun_sub (dq.fun_pow 2)
  have nz : 3-(Q+0)^2≠0 := by simpa using (sub_pos.mpr hot).ne'
  have R : HasDerivAt (Thermo.rt Q r) (2*r*Q/(3-Q^2)) 0 := by
    apply ((hasDerivAt_const (0:ℝ) (r*(3-Q^2))).fun_div den nz).congr_deriv
    simp only [add_zero]; field_simp [(sub_pos.mpr hot).ne']; ring
  refine ⟨?_,?_,?_⟩
  · apply (μ.const_mul (βforce Q r)).congr_of_eventuallyEq
    filter_upwards [(force_levels rp hot).2] with t eq
    change βforce (Q+t) (Thermo.rt Q r t)*Thermo.chemical (Q+t) (Thermo.rt Q r t)=_
    rw [show βforce (Q+t) (Thermo.rt Q r t)=βforce Q r from eq]
  · have p := (((dq.fun_pow 2).const_add 1).fun_mul (R.fun_pow 3)).const_mul 2
    apply p.congr_deriv
    rw [Thermo.rt0 hot]; simp only [add_zero]
    field_simp [(sub_pos.mpr hot).ne']; ring
  · change HasDerivAt (fun t : ℝ => 2*(Q+t)*(Thermo.rt Q r t)^2) _ _
    simpa only [Thermo.rho,one_pow,div_one,mul_one] using n

/-- Covariance measured using the inverse temperature at fixed α. The
minus sign comes from ∂β log Z|α = −E. -/
theorem fixed_alpha_fluctuations {Q r : ℝ} (rp : 0<r) (hot : Q^2<3) :
    -onAlpha energy Q r=6*pressure Q r*horizonTemp Q r ∧
    -onAlpha numberDensity Q r=2*numberDensity Q r*horizonTemp Q r := by
  obtain ⟨db,de,dn⟩ := radial_tangents rp hot
  unfold onAlpha pressure numberDensity horizonTemp
  rw [db.deriv,de.deriv]
  change _ ∧ -(deriv (alongAlpha numberDensity Q r) 0 / _) = _
  rw [dn.deriv]
  constructor <;> field_simp [rp.ne',(sub_pos.mpr hot).ne',Real.pi_ne_zero]
  all_goals ring

/-- Charge response and reciprocal energy/charge response measured by
changing α while keeping β fixed. -/
theorem fixed_beta_fluctuations {Q r : ℝ} (rp : 0<r) (hot : Q^2<3) :
    onBeta energy Q r=2*numberDensity Q r*horizonTemp Q r ∧
    onBeta numberDensity Q r=horizonTemp Q r*r*RN.isoSuscept (Q^2) := by
  obtain ⟨da,de,dn⟩ := isothermal_tangents rp hot
  unfold onBeta
  rw [da.deriv,de.deriv,dn.deriv]
  unfold βforce horizonTemp numberDensity RN.isoSuscept
  constructor <;> field_simp [rp.ne',(sub_pos.mpr hot).ne',Real.pi_ne_zero,
    show 3+Q^2≠0 by positivity] <;> ring

/-- Actual reciprocity of the two thermodynamic derivative measurements;
the conclusion does not use equality of mixed partials as an extra axiom. -/
theorem thermo_reciprocity {Q r : ℝ} (rp : 0<r) (hot : Q^2<3) :
    onBeta energy Q r = -onAlpha numberDensity Q r := by
  rw [(fixed_beta_fluctuations rp hot).1,(fixed_alpha_fluctuations rp hot).2]

/-- Confirm that these forces really are conjugate to energy and number
using both first derivatives of the grand-canonical Massieu potential. -/
theorem massieu_gradient {Q r : ℝ} (rp : 0<r) (hot : Q^2<3) :
    onAlpha massieu Q r= -energy Q r ∧ onBeta massieu Q r=numberDensity Q r := by
  obtain ⟨db,de,_⟩ := radial_tangents rp hot
  obtain ⟨da,ie,_⟩ := isothermal_tangents rp hot
  have eα : HasDerivAt (alongAlpha pressure Q r) (6*(1+Q^2)*r^2/2) 0 := by
    apply (de.div_const 2).congr_of_eventuallyEq
    apply Eventually.of_forall; intro t; unfold alongAlpha energy; ring
  have eβ : HasDerivAt (alongBeta pressure Q r) ((8*Q*r^3*(3+Q^2)/(3-Q^2))/2) 0 := by
    apply (ie.div_const 2).congr_of_eventuallyEq
    apply Eventually.of_forall; intro t; unfold alongBeta energy; ring
  have ca := db.fun_mul eα
  have cb : HasDerivAt (alongBeta βforce Q r) 0 0 :=
    (hasDerivAt_const (0:ℝ) (βforce Q r)).congr_of_eventuallyEq (force_levels rp hot).2
  have cc := cb.fun_mul eβ
  unfold onAlpha onBeta
  rw [db.deriv,da.deriv,show deriv (alongAlpha massieu Q r) 0=_ from ca.deriv,
    show deriv (alongBeta massieu Q r) 0=_ from cc.deriv]
  simp only [alongAlpha,alongBeta,Thermo.rt0 hot,add_zero,βforce,horizonTemp,energy,pressure,numberDensity]
  constructor <;> field_simp [rp.ne',(sub_pos.mpr hot).ne',Real.pi_ne_zero,
    show 3+Q^2≠0 by positivity] <;> ring

/-- Thermodynamic correlation computed from the three independently
differentiated Hessian entries. Compare to the normalized bulk source
matrix, allowing arbitrary (nonzero) electric unit ν. -/
theorem holographic_correlation {Q r ν : ℝ} (qp : 0<Q) (rp : 0<r)
    (hot : Q^2<3) (nn : ν≠0) :
    (onBeta energy Q r)^2 / ((-onAlpha energy Q r)*onBeta numberDensity Q r) =
      Mixed.corrSq (Q^2) ν := by
  obtain ⟨ee,_⟩ := fixed_alpha_fluctuations rp hot
  obtain ⟨en,n⟩ := fixed_beta_fluctuations rp hot
  rw [ee,en,n,Mixed.corr_acoustic_fraction (sq_pos_of_pos qp) nn]
  unfold pressure numberDensity RN.isoSuscept RN.soundWeight horizonTemp
  field_simp [rp.ne',Real.pi_ne_zero,(sub_pos.mpr hot).ne',
    show 1+Q^2≠0 by positivity,show 3+Q^2≠0 by positivity]; ring

/-- Squared grand-canonical correlation equals the fixed-density/fixed-
pressure heat-capacity ratio. All quantities on the right came from
entropy derivatives on different thermodynamic paths. -/
theorem correlation_heat_capacities {Q r ν : ℝ} (qp : 0<Q) (rp : 0<r)
    (hot : Q^2<3) (nn : ν≠0) :
    Mixed.corrSq (Q^2) ν = RN.cn Q r/RN.cp Q r := by
  have caps := RN.capacity_values qp rp
  rw [Mixed.corr_acoustic_fraction (sq_pos_of_pos qp) nn,caps.1,caps.2]
  unfold RN.soundWeight RN.isoSuscept
  field_simp [qp.ne',Real.pi_ne_zero,(sub_pos.mpr hot).ne',show 1+Q^2≠0 by positivity,
    show 3+Q^2≠0 by positivity]

end AdS4CFT3.Planar.Hydro.Spectral.Grand
