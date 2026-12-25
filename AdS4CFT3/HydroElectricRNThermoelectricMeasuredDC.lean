import AdS4CFT3.HydroElectricRNThermoelectricCleanLimit
import AdS4CFT3.HydroElectricRNThermoelectricMetricSource
/-!
# Electric open circuit realized by an actual sourced charged brane

At each sufficiently small nonzero frequency a unique electric field
enforces zero measured boundary current. Its accompanying heat flux is
the Schur complement of the *measured* two-source matrix, not a
cancellation of formal dc infinities. The neutral case illustrates
the noncommutativity of the clean low-frequency and neutral limits.
-/
noncomputable section
set_option maxHeartbeats 280000
open Real Complex Matrix Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Thermoelectric

def measuredJ {q:ℝ} (hot:q^2<3) (ω:ℝ) (E Z:ℂ) (r:ℝ):ℂ:=
  current (sq_nonneg q) hot (n q) ω (amplitude (sq_nonneg q) hot (n q) ω E Z) (sourceV ω Z) (1/r)

theorem measured_open_solution {q ω:ℝ} (hot:q^2<3) (hω:|ω|<DC.radius (q^2)) (wn:ω≠0)
    (nz:y hot ω≠0) (Z:ℂ):
    let M:=response hot ω;let E:= -voltageRatio M*Z
    Tendsto (measuredJ hot ω E Z) atTop (𝓝 0) ∧
    Tendsto (transportHeat (sq_nonneg q) hot (n q) (n q) ω E Z) atTop
      (𝓝 (thermalAtJZero M*Z)) ∧
    ∀e:ℂ,Tendsto (measuredJ hot ω e Z) atTop (𝓝 0) → e=E :=by
  let M:=response hot ω; let E:= -voltageRatio M*Z
  have nr:M 0 0≠0:=(finite_open_forms (enthalpy_pos q) wn (n q) (n q) nz).1
  have alg:=open_solution nr Z
  have l (e:ℂ):Tendsto (measuredJ hot ω e Z) atTop (𝓝 (M.mulVec ![e,Z] 0)) ∧
      Tendsto (transportHeat (sq_nonneg q) hot (n q) (n q) ω e Z) atTop (𝓝 (M.mulVec ![e,Z] 1)):=
    thermo_matrix_limits (sq_nonneg q) hot hω wn e Z
  have e:=l E;change M.mulVec ![E,Z] 0=0 ∧ M.mulVec ![E,Z] 1=thermalAtJZero M*Z ∧ _ at alg
  rw [alg.1,alg.2.1] at e
  exact ⟨e.1,e.2,fun e h=>alg.2.2 e (tendsto_nhds_unique (l e).1 h)⟩

theorem guaranteed_open_window {q:ℝ} (hot:q^2<3) (qn:q≠0):
    ∀ᶠ ω in 𝓝[≠](0:ℝ), |ω|<DC.radius (q^2) ∧ ω≠0 ∧ y hot ω≠0 :=by
  have z:Tendsto (fun x:ℝ=>|x|) (𝓝[≠]0) (𝓝 0):=by
    simpa only [abs_zero] using (continuous_abs.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  filter_upwards [z.eventually_lt_const (DC.radius_pos (sq_nonneg q) hot),
    self_mem_nhdsWithin (s:=({0}ᶜ:Set ℝ)),(denominator_nonzero hot qn).2] with ω a w d using ⟨a,w,d⟩

theorem explicit_dc {q:ℝ} (hot:q^2<3) (qn:q≠0):
    Tendsto (fun ω=>thermalAtJZero (response hot ω)/(temp q:ℂ)) (𝓝[≠]0)
      (𝓝 ((Real.pi*(3-q^2)/q^2:ℝ):ℂ)) ∧
    Tendsto (fun ω=>voltageRatio (response hot ω)/(temp q:ℂ)) (𝓝[≠]0)
      (𝓝 ((2*Real.pi/q:ℝ):ℂ)) :=by
  have E:=dc_open_circuit hot qn
  have h:DC.entropy^2*temp q/(n q)^2=Real.pi*(3-q^2)/q^2:=by
    unfold temp DC.temp DC.entropy n;field_simp [Real.pi_ne_zero,qn] <;>ring
  have s:DC.entropy/n q=2*Real.pi/q:=by unfold DC.entropy n;field_simp [qn] <;>ring
  rwa [h,s] at E

theorem neutral_heat_pole (ω:ℝ):
    let M:=response (q:=0) (by norm_num) ω
    M 0 1=0 ∧ M 1 0=0 ∧ M 1 1=3*rate ω ∧ thermalAtJZero M=3*rate ω :=by
  norm_num [response,matrix,n,W,DC.enthalpy,DC.energy,DC.pressure,thermalAtJZero] <;>ring

end AdS4CFT3.Planar.Hydro.FluidGravity.Thermoelectric
