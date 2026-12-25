import AdS4CFT3.D4VacuumNonabelianAuxiliary
import AdS4CFT3.D4VacuumHiggsScaling
import AdS4CFT3.D4VacuumHiggsCovariantKinetic
import AdS4CFT3.D4VacuumCFTSphereFrequency

/-! # Classical fixed-coupling Higgs scaling of the occupied ABJM stack

Keep c=κ/v nonzero while v grows, and write B=W/v with W fixed.
Here κ=k/(4π); the bare 2Υ-normalized scalar potential is multiplied
by (2π/k)²/6. For fixed scalar and connection jets the scaled
non-Abelian CS cubic is O(v⁻²), the quartic scalar action survives
with coefficient 1/(2c²), the sextic scalar remainder is explicit,
and the auxiliary Gaussian produces c² times the curvature-dual
square. This is a pointwise classical fixed-field limit. Exchanging
path integrals, proving convergence of solutions, flux sectors or
boundary-mode decoupling is not part of the statement. -/
noncomputable section
namespace AdS4CFT3.D4VacuumCoupledHiggsLimit
open Matrix Complex Filter Topology
open D4VacuumCSTransgression (One)
open D4VacuumMatterVariation (Field)
open D4VacuumHiggsGaugeMetric (dot3 len)
open D4VacuumAuxiliaryMaxwell (stationaryB maxwell quadratic cubic)
open D4VacuumNonabelianAuxiliary (bulk)
open D4VacuumHiggsScaling (full quintic)
open D4VacuumSevenYangMills (yangMills seven)
open D4VacuumHiggsCovariantKinetic (tensorNorm leading)
def scalar {n : ℕ} (c v:ℝ) (Z:Field n) := full v Z/(24*(c*v)^2)
def scaledGauge {n : ℕ} (c v:ℝ) (F W:One n) :=bulk (c*v) v F (v⁻¹ • W)
def leadingGauge {n : ℕ} (c:ℝ) (F W:One n) :=quadratic c 1 F W

theorem normalization {κ:ℝ} (h:κ≠0) :
    D4VacuumCFTSphereFrequency.physicalPotential (4*Real.pi*κ)=1/(24*κ^2) := by
  unfold D4VacuumCFTSphereFrequency.physicalPotential;field_simp [Real.pi_ne_zero,h];ring

theorem scalar_exact {n : ℕ} {c v:ℝ} (c0:c≠0) (v0:v≠0) (Z:Field n) :
    scalar c v Z=yangMills (seven Z)/(2*c^2)+
      quintic Z/(24*c^2*v)+ABJM.normalizedPotential Z/(24*c^2*v^2) := by
  rw [scalar,D4VacuumHiggsScaling.exact];field_simp [c0,v0];ring

theorem scalar_limit {n : ℕ} {c:ℝ} (c0:c≠0) (Z:Field n) :
    Tendsto (fun v:ℝ=>scalar c v Z) atTop (𝓝 (yangMills (seven Z)/(2*c^2))) := by
  have e:∀ᶠ v:ℝ in atTop,scalar c v Z=(full v Z/v^2)/(24*c^2):=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
    unfold scalar;field_simp [c0,hv.ne']
  apply Filter.Tendsto.congr' (e.mono fun _ h=>h.symm)
  convert (D4VacuumHiggsScaling.limit Z).div_const (24*c^2) using 1
  congr 1;field_simp [c0];ring

theorem gauge_exact {n : ℕ} (c:ℝ) {v:ℝ} (v0:v≠0) (F W:One n) :
    scaledGauge c v F W=leadingGauge c F W+4*c/v^2*cubic W := by
  simp only [scaledGauge,leadingGauge,bulk,quadratic,D4VacuumAuxiliaryMaxwell.norm_scale,
    D4VacuumHiggsGaugeMetric.dot3_scale_l,D4VacuumNonabelianAuxiliary.cubic_scale,one_pow]
  field_simp [v0]

theorem gauge_limit {n : ℕ} (c:ℝ) (F W:One n) :
    Tendsto (fun v:ℝ=>scaledGauge c v F W) atTop (𝓝 (leadingGauge c F W)) := by
  have e:∀ᶠ v:ℝ in atTop,scaledGauge c v F W=leadingGauge c F W+v⁻¹^2*(4*c*cubic W):=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
    rw [gauge_exact c hv.ne'];ring
  apply Filter.Tendsto.congr' (e.mono fun _ h=>h.symm)
  simpa using (tendsto_const_nhds (x:=leadingGauge c F W)).add
    ((tendsto_inv_atTop_zero.pow 2).mul_const (4*c*cubic W))

/-- Vary W only after taking the displayed pointwise leading action.
This is not an exchange of limiting extrema at finite v. -/
theorem gauge_extremum {n : ℕ} (c:ℝ) (F W:One n) :
    leadingGauge c F W≤c^2*len F ∧
      (leadingGauge c F W=c^2*len F ↔ W=(-c/2) • F) := by
  simpa [leadingGauge,maxwell,stationaryB,neg_div] using
    D4VacuumAuxiliaryMaxwell.strict c (v:=1) (by norm_num) F W

def derivativePerturbation {n : ℕ} (W:One n) (Z:Field n) : D4VacuumCSTransgression.I3→Field n :=
  fun m a=>D4VacuumHiggsCovariantKinetic.antiComm (W m) (Z a)

theorem tensor_cont {n : ℕ} : Continuous (tensorNorm (n:=n)) := by
  change Continuous (fun T:D4VacuumCSTransgression.I3→Field n=>tensorNorm T)
  simp only [tensorNorm,ABJM.hilbertSchmidtSq,Complex.normSq_apply];fun_prop

theorem alongTensor {n : ℕ} (A B:D4VacuumCSTransgression.I3→Field n) :
    Tendsto (fun v:ℝ=>tensorNorm (A+v⁻¹ • B)) atTop (𝓝 (tensorNorm A)) := by
  have C:Continuous (fun t:ℝ=>tensorNorm (A+t • B)):=by
    simp only [tensorNorm,ABJM.hilbertSchmidtSq,Pi.add_apply,Pi.smul_apply,Matrix.add_apply,Matrix.smul_apply,
      Complex.real_smul,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im]
    fun_prop
  have h:=C.tendsto (0:ℝ)
  simpa only [Function.comp_def,zero_smul,add_zero] using h.comp (tendsto_inv_atTop_zero (𝕜:=ℝ))

theorem kinetic_limit {n : ℕ} (C W:One n) (Z:Field n)
    (dZ:D4VacuumCSTransgression.I3→Field n) :
    Tendsto (fun v:ℝ=>tensorNorm (D4VacuumHiggsCovariantKinetic.covariant (C+v⁻¹ • W) (C-v⁻¹ • W)
      (v • D4VacuumEnhancedCommutators.axis n+Z) dZ)) atTop (𝓝 (tensorNorm (leading C W Z dZ))) := by
  have e:∀ᶠ v:ℝ in atTop,D4VacuumHiggsCovariantKinetic.covariant (C+v⁻¹ • W) (C-v⁻¹ • W)
      (v • D4VacuumEnhancedCommutators.axis n+Z) dZ=leading C W Z dZ+v⁻¹ • derivativePerturbation W Z:=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with v hv
    funext m a;exact D4VacuumHiggsCovariantKinetic.exact_D hv.ne' C W Z dZ m a
  exact (alongTensor (leading C W Z dZ) (derivativePerturbation W Z)).congr'
    (e.mono fun v eq=>congrArg tensorNorm eq.symm)

end AdS4CFT3.D4VacuumCoupledHiggsLimit
#print axioms AdS4CFT3.D4VacuumCoupledHiggsLimit.scalar_limit
#print axioms AdS4CFT3.D4VacuumCoupledHiggsLimit.kinetic_limit
