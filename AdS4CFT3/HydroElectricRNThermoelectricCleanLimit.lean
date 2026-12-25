import AdS4CFT3.HydroElectricRNThermoelectricOpenCircuit
/-!
# Clean RN/CFT₃ open-circuit heat conductivity and thermopower

The closed-circuit σ has a translation pole, but for nonzero density
the actual open-circuit κ tends to s²T/ρ² and the Seebeck coefficient
tends to s/ρ. At ρ=0 the heat pole remains; it is not the same limit.
The near-zero boundary data come from the ingoing optical solution.
-/
noncomputable section
set_option maxHeartbeats 345000
open Real Complex Matrix Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Thermoelectric

def W (q:ℝ):ℝ:=DC.enthalpy (q^2)
def n (q:ℝ):ℝ:=2*q
def temp (q:ℝ):ℝ:=DC.temp (q^2)
def opticalR {q:ℝ} (hot:q^2<3) (ω:ℝ):ℂ:=
  regularPart (W q) (n q) ω (DC.optical (sq_nonneg q) hot 1 ω)
def y {q:ℝ} (hot:q^2<3) (ω:ℝ):ℂ:=denominator (W q) (n q) ω (opticalR hot ω)
def response {q:ℝ} (hot:q^2<3) (ω:ℝ):Matrix Pair Pair ℂ:=
  matrix (W q) (n q) (n q) ω (DC.optical (sq_nonneg q) hot 1 ω)

theorem enthalpy_pos (q:ℝ):0<W q:=by unfold W DC.enthalpy DC.energy DC.pressure;positivity
theorem temperature_pos {q:ℝ} (hot:q^2<3):0<temp q:=div_pos (sub_pos.mpr hot) (by positivity)
theorem euler (q:ℝ):W q=DC.entropy*temp q+(n q)^2:=(DC.thermodynamics (sq_nonneg q) (μ:=n q) (by unfold n;ring)).1

theorem reg_dc {q:ℝ} (hot:q^2<3):
    Tendsto (opticalR hot) (𝓝[≠]0) (𝓝 (((DC.entropy*temp q/W q)^2:ℝ):ℂ)) := by
  have z:=DC.pole_subtracted (sq_nonneg q) hot (μ:=n q) (g:=1) (by unfold n;ring)
  simp only [one_pow,div_one,Complex.ofReal_one,one_mul] at z
  apply z.congr';filter_upwards with ω
  unfold opticalR regularPart W;rw [pole_coefficient];ring

theorem denominator_nonzero {q:ℝ} (hot:q^2<3) (qn:q≠0):
    Tendsto (y hot) (𝓝[≠]0) (𝓝 ((n q:ℂ)^2)) ∧ ∀ᶠ ω in 𝓝[≠](0:ℝ),y hot ω≠0 := by
  have X:Tendsto (fun ω:ℝ=>(ω:ℂ)) (𝓝[≠]0) (𝓝 0):=by
    simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have S:Tendsto frequency (𝓝[≠]0) (𝓝 0):=by
    change Tendsto (fun ω:ℝ=> -I*(ω:ℂ)) _ _
    simpa only [mul_zero] using X.const_mul (-I)
  have D:Tendsto (y hot) (𝓝[≠]0) (𝓝 ((n q:ℂ)^2)):=by
    change Tendsto (fun ω:ℝ=>((n q:ℂ)^2)+frequency ω*(W q:ℂ)*opticalR hot ω) _ _
    simpa only [zero_mul,add_zero] using (((S.mul_const (W q:ℂ)).mul (reg_dc hot)).const_add ((n q:ℂ)^2))
  have nz:(n q:ℂ)≠0:=ofReal_ne_zero.mpr (by unfold n;exact mul_ne_zero (by norm_num) qn)
  exact ⟨D,D.eventually_ne (pow_ne_zero 2 nz)⟩

theorem dc_open_circuit {q:ℝ} (hot:q^2<3) (qn:q≠0):
    Tendsto (fun ω=>thermalAtJZero (response hot ω)/(temp q:ℂ)) (𝓝[≠]0)
      (𝓝 (((DC.entropy)^2*temp q/(n q)^2:ℝ):ℂ)) ∧
    Tendsto (fun ω=>voltageRatio (response hot ω)/(temp q:ℂ)) (𝓝[≠]0)
      (𝓝 ((DC.entropy/n q:ℝ):ℂ)) := by
  obtain ⟨Y,near⟩:=denominator_nonzero hot qn
  have R:=reg_dc hot
  have nr:n q≠0:=by unfold n;exact mul_ne_zero (by norm_num) qn
  have nc:(n q:ℂ)≠0:=ofReal_ne_zero.mpr nr
  have wc:(W q:ℂ)≠0:=ofReal_ne_zero.mpr (enthalpy_pos q).ne'
  have tc:(temp q:ℂ)≠0:=ofReal_ne_zero.mpr (temperature_pos hot).ne'
  have X:Tendsto (fun ω:ℝ=>(ω:ℂ)) (𝓝[≠]0) (𝓝 0):=by
    simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have L:Tendsto frequency (𝓝[≠]0) (𝓝 0):=by
    change Tendsto (fun ω:ℝ=> -I*(ω:ℂ)) _ _
    simpa only [mul_zero] using X.const_mul (-I)
  have H:=((R.const_mul ((W q:ℂ)^2)).div Y (pow_ne_zero 2 nc)).div_const (temp q:ℂ)
  have S:=(((((L.const_mul (n q:ℂ)).mul_const (W q:ℂ)).mul R).const_sub
       ((n q:ℂ)*((W q:ℂ)-(n q:ℂ)*n q))).div Y (pow_ne_zero 2 nc)).div_const (temp q:ℂ)
  have chem:(W q:ℂ)=(DC.entropy:ℂ)*temp q+(n q:ℂ)^2:=by exact_mod_cast euler q
  have h:(W q:ℂ)^2*(((DC.entropy*temp q/W q)^2:ℝ):ℂ)/(n q:ℂ)^2/(temp q:ℂ)=
      (((DC.entropy)^2*temp q/(n q)^2:ℝ):ℂ):=by push_cast;field_simp [wc,nc,tc] <;>ring
  have s:(n q:ℂ)*((W q:ℂ)-(n q:ℂ)*n q)/(n q:ℂ)^2/(temp q:ℂ)=(DC.entropy/n q:ℝ):=by
    rw [chem];push_cast;field_simp [nc,tc] <;>ring
  rw [h] at H;simp only [mul_zero,zero_mul,sub_zero] at S;rw [s] at S
  constructor
  · apply H.congr';filter_upwards [near,self_mem_nhdsWithin (s:=({0}ᶜ:Set ℝ))] with ω hz hn
    exact congrArg (fun t:ℂ=>t/(temp q:ℂ)) (finite_open_forms (enthalpy_pos q) (show ω≠0 from hn) (n q) (n q) hz).2.1.symm
  · apply S.congr';filter_upwards [near,self_mem_nhdsWithin (s:=({0}ᶜ:Set ℝ))] with ω hz hn
    exact congrArg (fun t:ℂ=>t/(temp q:ℂ)) (finite_open_forms (enthalpy_pos q) (show ω≠0 from hn) (n q) (n q) hz).2.2.symm

end AdS4CFT3.Planar.Hydro.FluidGravity.Thermoelectric
