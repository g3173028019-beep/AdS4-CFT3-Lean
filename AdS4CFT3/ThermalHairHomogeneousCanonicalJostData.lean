import AdS4CFT3.ThermalHairHomogeneousActualSpectralResponse

/-!
# A single concrete physical homogeneous Jost family for spectral comparisons

The preceding existence theorems establish true strong BF coefficients
and limiting absorption. Here keep the same original named Jost
construction explicitly, rather than dropping its finite-radius and
uniform tip information in an existential wrapper. The selected
advanced field, actual optical momentum, true BF terminal coefficients,
all physical trace laws and retarded scalar response are bundled once.
This concrete normalization enables comparison against its own
zero-frequency constrained continuation, not an independently chosen
static solution or an assumed nonzero static reference.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex ComplexConjugate
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

structure ActualHomogeneousJostData (P:PhysicalWeylProblem) (τ:ℝ→ℝ) where
  k : ℝ
  u0 : ℝ
  background : Jost.Background P.R k u0 P.s (actualHomogeneousRadialLoad P) τ

namespace ActualHomogeneousJostData
variable {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)

def h : ℂ→ℝ→ℂ:=Jost.selected J.background 1
def scalar (z:ℂ):ℝ→ℂ:=Jost.staticField z τ (J.h z)
def ψ (z:ℂ):ℝ→ℂ:=masterField (J.scalar z)
def η (z:ℂ):ℝ→ℂ:=masterOpticalNormal (realLift P.s) (J.scalar z) (deriv (J.scalar z))
def b (z:ℂ) (r:ℝ):ℂ:=(r:ℂ)*J.h z r
def c (z:ℂ) (r:ℝ):ℂ:=J.h z r+(r:ℂ)*deriv (J.h z) r
def cH (z:ℂ):ℂ:=1+(P.R:ℂ)*Jost.indicial P.R J.k J.u0 z 1
def α : ℂ→ℂ:=actualHomogeneousAlpha P J.ψ J.η
def β : ℂ→ℂ:=actualHomogeneousBeta P J.ψ J.η

theorem physical_rows (B:WeylBackground P)
    {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {z:ℂ} (zp:z∈closedLaplace):
    OpticalMasterRows P.R P.g z (realLift P.d) (realLift P.s) (realLift P.p) (realLift P.M) (J.ψ z) (J.η z)∧
      HomogeneousAdvancedTrace P.R P.s τ z (J.ψ z) (J.η z) (J.b z) (J.c z) P.R (J.cH z):=by
  unfold ActualHomogeneousJostData.b ActualHomogeneousJostData.c
  simpa only [ψ,η,scalar,cH,h,mul_one] using
    actual_homogeneous_Jost_selected_physical P B T J.background 1 (show 0≤z.re from zp)

theorem real_rows (B:WeylBackground P)
    {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {z:ℂ} (zp:z∈closedLaplace):
    RealOpticalMasterRows P.R z P.s (actualHomogeneousPotential P) (J.ψ z) (J.η z):=
  actual_homogeneous_real_optical_rows B (J.physical_rows B T zp).1

theorem finite_continuity {r:ℝ} (hr:P.R<r):
    ContinuousOn (fun z=>J.ψ z r) closedLaplace∧ContinuousOn (fun z=>J.η z r) closedLaplace:=
  actual_selected_homogeneous_master_closed_continuity J.background 1 hr

theorem finite_analytic {r:ℝ} (hr:P.R<r) {z:ℂ} (zp:z∈openLaplace):
    AnalyticAt ℂ (fun z=>J.ψ z r) z∧AnalyticAt ℂ (fun z=>J.η z r) z:=
  actual_selected_homogeneous_master_interior_analytic J.background 1 hr zp

theorem physical_BF (B:WeylBackground P)
    {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {z:ℂ} (zp:z∈closedLaplace):
    HomogeneousBFTrace P.mu P.s (J.ψ z) (J.η z) (J.α z) (J.β z):=
  actual_homogeneous_strong_BF_family B T J.ψ J.η (fun _ hz=>J.real_rows B T hz) z zp

theorem BF_continuity (B:WeylBackground P)
    {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M):
    ContinuousOn J.α closedLaplace∧ContinuousOn J.β closedLaplace:=
  actual_homogeneous_BF_coefficients_closed_continuity B T J.ψ J.η
    (fun _ hz=>J.real_rows B T hz) (fun _ hr=>J.finite_continuity hr)

theorem BF_analytic (B:WeylBackground P)
    {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {z:ℂ} (zp:z∈openLaplace):
    AnalyticAt ℂ J.α z∧AnalyticAt ℂ J.β z:=
  actual_homogeneous_BF_coefficients_analytic B T J.ψ J.η
    (fun _ hz=>J.real_rows B T hz) (fun _ hr _ hz=>J.finite_analytic hr hz) zp

theorem physical_absorption (B:WeylBackground P)
    {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {z:ℂ} (iz:z.re=0):
    (conj (J.β z)*J.α z).im=z.im*P.R^2:=by
  have zp:z∈closedLaplace:=by change 0≤z.re;rw [iz]
  obtain ⟨sl,_⟩:=StaticFrequency.actual_horizon_real_speed_redshift_limits T B.geom
  have S:Tendsto (fun r=>P.s r/r^2) atTop (𝓝 1):=by
    simpa [physicalCoordinates,toCoordinates,physicalPath,physicalData,uvOrigin] using
      (tendsto_pi_nhds.mp B.exterior.uv) 1
  have E:=homogeneous_ingoing_axis_BF_absorption B.mupos T.speed sl S
    (J.real_rows B T zp) (J.physical_BF B T zp) (J.physical_rows B T zp).2 iz
  simpa only [Complex.normSq_ofReal,pow_two] using E

def response (B:WeylBackground P)
    {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M):
    ActualHomogeneousResponseFamily P τ where
  ψ:=J.ψ
  η:=J.η
  b:=J.b
  c:=J.c
  cH:=J.cH
  α:=J.α
  β:=J.β
  physical:=by
    intro z hz
    exact ⟨(J.physical_rows B T hz).1,(J.physical_rows B T hz).2,J.physical_BF B T hz⟩
  continuity:=J.BF_continuity B T
  analytic:=fun _ hz=>J.BF_analytic B T hz
  no_nonreal_growth:=by
    intro z hz zi
    obtain ⟨a,b,_⟩:=actual_homogeneous_true_axis_and_offaxis_determinants B T
      (fun r hr=>by simpa only [one_div] using J.background.clock r hr) hz zi
      (J.physical_rows B T hz).1 (J.physical_rows B T hz).2 (J.physical_BF B T hz)
    exact ⟨a,b⟩
  physical_absorption:=fun _ iz=>J.physical_absorption B T iz

end ActualHomogeneousJostData

theorem actual_homogeneous_concrete_Jost_data {P:PhysicalWeylProblem}
    (B:WeylBackground P) {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    {τ:ℝ→ℝ} (clock:∀r>P.R,HasDerivAt τ (1/P.s r) r):
    ∃J:ActualHomogeneousJostData P τ,J.k=k:=by
  obtain ⟨u₀,G⟩:=actual_radial_load_Jost_background P T B clock
  exact ⟨⟨k,u₀,G⟩,rfl⟩

#print axioms ActualHomogeneousJostData.response
#print axioms actual_homogeneous_concrete_Jost_data
end AdS4CFT3.Scalar.Thermal.Homogeneous
