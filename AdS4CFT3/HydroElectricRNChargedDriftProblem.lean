import AdS4CFT3.HydroElectricRNConvectiveChargeKernel

/-!
# Global charge perturbation selected by a finite stress front

For positive subluminal drift a reservoir boundary condition must be
imposed downstream. A viscosity-scaled interval or an arbitrary
constant of integration would not produce a global physical solution.
Using the proper drift coordinate we obtain both end limits and prove
uniqueness without specifying the value of the charge at a finite x.
-/
noncomputable section
set_option maxHeartbeats 440000
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge

structure DriftProfile (rate equilibrium : ℝ→ℝ) (l r : ℝ) (a : ℝ→ℝ) : Prop where
  left : Tendsto a atBot (𝓝 l)
  right : Tendsto a atTop (𝓝 r)
  ode : ∀x,HasDerivAt a (rate x*(a x-equilibrium x)) x

theorem drift_exists {rate equilibrium:ℝ→ℝ} {δ C l r : ℝ} (rc : Continuous rate)
    (dp : 0<δ) (floor : ∀x,δ≤rate x) (ec : Continuous equilibrium) (bound : ∀x,‖equilibrium x‖≤C)
    (left : Tendsto equilibrium atBot (𝓝 l)) (right : Tendsto equilibrium atTop (𝓝 r)) :
    ∃a:ℝ→ℝ,DriftProfile rate equilibrium l r a := by
  obtain ⟨Φ,_,D,_⟩:=full_length_chart rc dp floor
  let b:=equilibrium ∘ Φ.symm
  have c:Continuous b := ec.comp Φ.symm.continuous
  have h (z:ℝ):‖b z‖≤C := bound _
  obtain ⟨L,R⟩:=downstream_ends c h (left.comp Φ.symm.tendsto_atBot) (right.comp Φ.symm.tendsto_atTop)
  let a:=downstream b ∘ Φ
  refine ⟨a,L.comp Φ.tendsto_atBot,R.comp Φ.tendsto_atTop,?_⟩
  intro x; apply ((downstream_derivative c h (Φ x)).comp x (D x)).congr_deriv
  change (downstream b (Φ x)-equilibrium (Φ.symm (Φ x)))*rate x=rate x*(downstream b (Φ x)-equilibrium x)
  rw [Φ.symm_apply_apply,mul_comm]

/-- A bounded end state kills the growing homogeneous mode. In
particular a perturbation with an arbitrary upstream integration
constant cannot be added to this profile. -/
theorem drift_unique {rate equilibrium a b :ℝ→ℝ} {δ l r : ℝ} (rc : Continuous rate) (dp : 0<δ)
    (floor : ∀x,δ≤rate x) (A : DriftProfile rate equilibrium l r a) (B : DriftProfile rate equilibrium l r b) : a=b := by
  let z:=lengthOf rate
  let m:=fun x:ℝ=>Real.exp (-(z x))*(a x-b x)
  have der (x:ℝ):HasDerivAt m 0 x := by
    have e:=((length_derivative rc x).neg.exp).fun_mul ((A.ode x).sub (B.ode x))
    apply e.congr_deriv;change Real.exp (-(z x))*(-rate x)*(a x-b x)+Real.exp (-(z x))*(rate x*(a x-equilibrium x)-rate x*(b x-equilibrium x))=0
    ring
  have eq (x:ℝ):m x=m 0 := is_const_of_deriv_eq_zero (fun x=>(der x).differentiableAt) (fun x=>(der x).deriv) x 0
  have up:Tendsto (fun x:ℝ=> -(z x)) atTop atBot := tendsto_neg_atTop_atBot.comp (length_ends rc dp floor).2
  have zero:Tendsto m atTop (𝓝 0) := by simpa only [m,Function.comp_def,mul_zero,sub_self,zero_mul] using (Real.tendsto_exp_atBot.comp up).mul (A.right.sub B.right)
  have now:m 0=0 := tendsto_nhds_unique (tendsto_const_nhds.congr (fun x:ℝ=>(eq x).symm)) zero
  funext x;have xz:= (eq x).trans now;unfold m at xz
  exact sub_eq_zero.mp ((mul_eq_zero.mp xz).resolve_left (Real.exp_pos _).ne')

theorem unique_bounded_profile {rate equilibrium:ℝ→ℝ} {δ C l r : ℝ} (rc : Continuous rate)
    (dp : 0<δ) (floor : ∀x,δ≤rate x) (ec : Continuous equilibrium) (bound : ∀x,‖equilibrium x‖≤C)
    (left : Tendsto equilibrium atBot (𝓝 l)) (right : Tendsto equilibrium atTop (𝓝 r)) :
    ∃! a:ℝ→ℝ,DriftProfile rate equilibrium l r a := by
  obtain ⟨a,A⟩:=drift_exists rc dp floor ec bound left right
  exact ⟨a,A,fun b B=>drift_unique rc dp floor B A⟩

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge
