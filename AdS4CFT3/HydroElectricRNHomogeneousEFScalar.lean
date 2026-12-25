import AdS4CFT3.HydroElectricRNFiniteKPolarEFDirectEinsteinRowsA
import AdS4CFT3.HydroElectricRNFiniteKPolarEFDirectEinsteinRowsB
import AdS4CFT3.HydroElectricRNFiniteKPolarEFDirectEinsteinUUPhysical
import AdS4CFT3.HydroElectricRNFiniteKPolarEFDirectEinsteinVVRelation
import AdS4CFT3.HydroElectricRNHomogeneousEFOpticalSolution
/-!
# Homogeneous RN scalar sector in regular null gauge

At q=0 the scalar regular EF gauge retains h_vv=A, h_vu=B
and A_v=E, with transverse trace and radial-radial metric
perturbations removed. Direct Maxwell and Einstein constraints
fix B'=0, E'−aB=Q constant, and
A=2Bf+M u³+2Q u⁴. The two independent homogeneous thermodynamic
normal directions are allowed only at s=0: sQ=sM=0. This
makes the homogeneous scalar Ward degeneracy explicit rather
than imposing the singular finite-momentum invariant formula.
-/
noncomputable section
set_option maxHeartbeats 700000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous.Scalar

structure ScalarFields where
  A:ℂ
  B:ℂ
  E:ℂ

def pack (e:ScalarFields):EFComponents:=⟨e.A,e.B,0,0,e.E,0⟩

def metricValue (a:ℝ) (B M Q:ℂ) (u:ℝ):ℂ:=
  2*B*(f a u:ℂ)+M*(u:ℂ)^3+2*Q*(u:ℂ)^4
def metricSlope (a:ℝ) (B M Q:ℂ) (u:ℝ):ℂ:=
  2*B*(fp a u:ℂ)+3*M*(u:ℂ)^2+8*Q*(u:ℂ)^3
def metricSecond (a:ℝ) (B M Q:ℂ) (u:ℝ):ℂ:=
  2*B*(fppRN a u:ℂ)+6*M*(u:ℂ)+24*Q*(u:ℂ)^2

def scalarField (a:ℝ) (B M Q E0:ℂ) (u:ℝ):ScalarFields:=
  ⟨metricValue a B M Q u,B,E0+((a:ℂ)*B+Q)*(u:ℂ)⟩
def scalarSlope (a:ℝ) (B M Q:ℂ) (u:ℝ):ScalarFields:=
  ⟨metricSlope a B M Q u,0,(a:ℂ)*B+Q⟩
def scalarSecond (a:ℝ) (B M Q:ℂ) (u:ℝ):ScalarFields:=
  ⟨metricSecond a B M Q u,0,0⟩

lemma scalar_metric_deriv (a:ℝ) (B M Q E0:ℂ) (u:ℝ):
    HasDerivAt (fun x=>(scalarField a B M Q E0 x).A) (scalarSlope a B M Q u).A u:=by
  have x:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
  apply ((((fp_is_deriv a u).ofReal_comp.const_mul (2*B)).fun_add
      ((x.pow 3).const_mul M)).fun_add ((x.pow 4).const_mul (2*Q))).congr_deriv
  unfold scalarSlope metricSlope
  norm_num
  ring

lemma scalar_metric_second (a:ℝ) (B M Q:ℂ) (u:ℝ):
    HasDerivAt (fun x=>(scalarSlope a B M Q x).A) (scalarSecond a B M Q u).A u:=by
  have x:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
  apply ((((fppRN_deriv a u).ofReal_comp.const_mul (2*B)).fun_add
      ((x.pow 2).const_mul (3*M))).fun_add ((x.pow 3).const_mul (8*Q))).congr_deriv
  unfold scalarSecond metricSecond
  norm_num
  ring

lemma scalar_gauge_deriv (a:ℝ) (B M Q E0:ℂ) (u:ℝ):
    HasDerivAt (fun x=>(scalarField a B M Q E0 x).E) ((a:ℂ)*B+Q) u:=by
  have x:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
  apply ((x.const_mul ((a:ℂ)*B+Q)).const_add E0).congr_deriv
  ring

lemma homogeneous_background_fpp (a u:ℝ):
    (homogeneousBackground a u).fpp=(fppRN a u:ℂ):=by
  unfold homogeneousBackground Background.fpp Background.K fppRN c0
  push_cast
  ring

/-- The actual scalar displacement is constant throughout the
bulk, and its temporal divergence enforces sQ=0. -/
theorem scalar_density (a:ℝ) (s B M Q E0:ℂ) (u:ℝ) (i j:Fin 4):
    efDensityPert (a:ℂ) (f a u:ℂ) s 0 (pack (scalarField a B M Q E0 u))
      (pack (scalarSlope a B M Q u)) i j=efDensityMatrix Q 0 0 i j:=by
  rw [ef_density_components]
  unfold efDensVU efDensVZ efDensUZ pack scalarField scalarSlope
  dsimp only
  have E:(a:ℂ)*B+Q-(a:ℂ)*B=Q:=by ring
  simp only [mul_zero,sub_zero,zero_mul,zero_div,add_zero,zero_sub,neg_zero]
  rw [E]

theorem scalar_maxwell_divergence (a:ℝ) (s B M Q E0:ℂ) (U:s*Q=0) (u:ℝ)
    (j:Fin 4):∃Jd:ℂ,HasDerivAt
      (fun x=>efDensityPert (a:ℂ) (f a x:ℂ) s 0 (pack (scalarField a B M Q E0 x))
        (pack (scalarSlope a B M Q x)) 1 j) Jd u∧
      s*efDensityPert (a:ℂ) (f a u:ℂ) s 0 (pack (scalarField a B M Q E0 u))
        (pack (scalarSlope a B M Q u)) 0 j+Jd=0:=by
  refine ⟨0,?_,?_⟩
  · apply (hasDerivAt_const u (efDensityMatrix Q 0 0 1 j)).congr_of_eventuallyEq
    filter_upwards [] with x
    exact scalar_density a s B M Q E0 x 1 j
  · rw [scalar_density]
    fin_cases j <;> simp [efDensityMatrix,U]

/-- All seven independent direct Einstein rows in this regular
scalar representative. Both static normal directions are kept
as independent constants, and nonstatic source configurations
require their exact Ward constraints sM=sQ=0. -/
theorem scalar_Einstein_independent (a:ℝ) (s B M Q E0:ℂ) (apos:0<a)
    (m0:s*M=0) (q0:s*Q=0) {u:ℝ} (U:u∈Ioo 0 1):
    let b:=homogeneousBackground a u
    let e:=pack (scalarField a B M Q E0 u)
    let d:=pack (scalarSlope a B M Q u)
    let dd:=pack (scalarSecond a B M Q u)
    let r:=efEinsteinResidual b s 0 e d dd
    r 0 0=0∧r 0 1=0∧r 0 2=0∧r 1 1=0∧r 1 2=0∧r 2 2=0∧r 3 3=0:=by
  let b:=homogeneousBackground a u
  let e:=pack (scalarField a B M Q E0 u)
  let d:=pack (scalarSlope a B M Q u)
  let dd:=pack (scalarSecond a B M Q u)
  have a0:b.a≠0:=ofReal_ne_zero.mpr apos.ne'
  have x0:b.x≠0:=ofReal_ne_zero.mpr U.1.ne'
  have D:=homogeneous_background_fp a u
  have D2:=homogeneous_background_fpp a u
  have E:efEinsteinVU b s 0 e d dd=0:=by
    unfold efEinsteinVU e d dd pack scalarField scalarSlope scalarSecond metricValue metricSlope metricSecond
    dsimp only
    rw [D]
    try rw [D2]
    simp [b,homogeneousBackground,fp,f,fppRN]
    push_cast
    field_simp [ofReal_ne_zero.mpr U.1.ne']
    ring
  have Z:efEinsteinZZ b s 0 e d dd=0:=by
    unfold efEinsteinZZ e d pack scalarField scalarSlope metricValue metricSlope
    dsimp only
    rw [D]
    try rw [D2]
    simp [b,homogeneousBackground,fp,f,fppRN]
    push_cast
    field_simp [ofReal_ne_zero.mpr U.1.ne']
    ring
  have T:efEinsteinYY b s 0 e d dd=0:=by
    unfold efEinsteinYY e d pack scalarField scalarSlope metricValue metricSlope
    dsimp only
    rw [D]
    try rw [D2]
    simp [b,homogeneousBackground,fp,f,fppRN]
    push_cast
    field_simp [ofReal_ne_zero.mpr U.1.ne']
    ring
  have W:efEinsteinVV b s 0 e d dd=0:=by
    have W:=efEinsteinVV_diff b s 0 e d dd x0 (homogeneous_background_RN a u)
    rw [E,mul_zero,sub_zero] at W
    rw [W]
    unfold e d pack scalarField scalarSlope metricValue
    simp [b,homogeneousBackground]
    field_simp [ofReal_ne_zero.mpr U.1.ne']
    linear_combination (norm:=ring) (u:ℂ)^3*m0+2*(u:ℂ)^4*q0
  dsimp only
  change efEinsteinResidual b s 0 e d dd 0 0=0∧efEinsteinResidual b s 0 e d dd 0 1=0∧
    efEinsteinResidual b s 0 e d dd 0 2=0∧efEinsteinResidual b s 0 e d dd 1 1=0∧
    efEinsteinResidual b s 0 e d dd 1 2=0∧efEinsteinResidual b s 0 e d dd 2 2=0∧
    efEinsteinResidual b s 0 e d dd 3 3=0
  refine ⟨(efEinstein_vv_direct b s 0 e d dd a0 x0).trans W,
    (efEinstein_vu_direct b s 0 e d dd a0 x0).trans E,?_,?_,?_,
    (efEinstein_zz_direct b s 0 e d dd a0 x0).trans Z,
    (efEinstein_yy_direct b s 0 e d dd a0 x0).trans T⟩
  · rw [efEinstein_vz_direct b s 0 e d dd a0 x0]
    simp [efEinsteinVZ,e,d,dd,pack,scalarField,scalarSlope,scalarSecond]
  · rw [efEinstein_uu_direct b s 0 e d dd a0 x0]
    simp [efEinsteinUU,e,d,pack,scalarField,scalarSlope]
  · rw [efEinstein_uz_direct b s 0 e d dd a0 x0]
    simp [efEinsteinUZ,e,d,dd,pack,scalarField,scalarSlope,scalarSecond]

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous.Scalar
