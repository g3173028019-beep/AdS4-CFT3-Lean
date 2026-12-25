import AdS4CFT3.ThermalHairPolarDynamicActualPolynomialRay

/-!
# Actual local OnShell solution glues uniquely to the true exterior polynomial ray

At a strictly ordinary matching radius a, propagate the
actual local field by the archived entire polynomial
Cauchy solution. Uniqueness on a small overlapping
compact radial slab identifies both actual fields, which
also proves differentiability across the matching radius.
The resulting complete physical field is not stitched
across an unverified jump or unspecified constraint.
Its near-tip and UV traces are precisely those of the
two given pieces.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex FiniteTransfer DynamicChart
open scoped Topology

theorem RealExterior.polynomial_local_ray_agrees {R a t g γ l:ℝ}
    {d s Z φ p:ℝ→ℝ} (H:RealExterior a d s Z φ p g)
    (ra:R<a) (at':a<t) {z:ℂ} {u:ℝ→Cell}
    (J:∀r∈Ioo R t,HasDerivAt u
        (polynomialVelocity r (d r) (s r) (Z r) (p r) (quarticPrime g (φ r))
          (quarticHessian g (φ r)) γ l z (u r)) r):
    ∃b>a,b<t∧∀r∈Icc a b,H.chart.solution γ l z (u a) r=u r:=by
  let b:ℝ:=(a+t)/2
  have ab:a<b:=by dsimp [b];linarith
  have bt:b<t:=by dsimp [b];linarith
  have Uc:ContinuousOn u (Icc a b):=by
    intro r hr
    have h:=J r ⟨ra.trans_le hr.1,hr.2.trans_lt bt⟩
    exact h.continuousAt.continuousWithinAt
  let W:Traj a b:=⟨fun x=>u x,continuousOn_iff_continuous_domRestrict.mp Uc⟩
  have RS:RadialSolution ab.le (actualMatrix (H.chart.box b) γ l z) (u a) W:=by
    refine ⟨rfl,?_⟩
    intro r hr
    have E:=J r ⟨ra.trans hr.1,hr.2.trans bt⟩
    have h:=E.congr_of_eventuallyEq (show (extRad ab.le W)=ᶠ[𝓝 r] u from by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with x hx
      exact extRad_at W (Ioo_subset_Icc_self hx))
    rw [matrix_exterior_actual]
    let x:Ici a:=⟨r,hr.1.le⟩
    obtain ⟨D,S,Z0,P0,B0,M0⟩:=H.realRows x
    change HasDerivAt (extRad ab.le W)
      (polynomialVelocity r (H.chart.lapse x) (H.chart.speed x) (H.chart.redshift x) (H.chart.slope x)
        (H.chart.potential x) (H.chart.mass x) γ l z (u r)) r
    rw [D,S,Z0,P0,B0,M0]
    exact h
  have eq: H.chart.chosen ab.le γ l z (u a)=W:=(H.chart.chosen_row ab.le γ l z (u a)).unique RS
  refine ⟨b,ab,bt,?_⟩
  intro r hr
  have e:=H.chart.box_value ab.le γ l z (u a) ⟨r,hr⟩
  rw [eq] at e
  exact e

theorem RealExterior.glue_actual_original_field {R a t g γ l:ℝ}
    {d s Z φ p:ℝ→ℝ} (H:RealExterior a d s Z φ p g)
    (G:ConstraintGeometry R (realLift d) (realLift s) (realLift Z) (realLift p)
      (realLift (fun r=>quarticPrime g (φ r))) (realLift (fun r=>quarticHessian g (φ r))) γ)
    (ra:R<a) (at':a<t) (Zn:∀r>R,Z r≠0) {z:ℂ} (zn:z≠0) {u:ℝ→Cell}
    (J:∀r∈Ioo R t,HasDerivAt u
        (velocity r (d r) (s r) (Z r) (p r) (quarticPrime g (φ r))
          (quarticHessian g (φ r)) γ l z (u r)) r)
    (D:∀r∈Ioo R t,diagonal r (d r) (s r) (Z r) (p r) (quarticPrime g (φ r)) γ l z (u r)=0):
    let w:=fun r:ℝ=>if r≤a then u r else H.chart.solution γ l z (u a) r
    OnShell R (realLift d) (realLift s) (realLift Z) (realLift p)
      (realLift (fun r=>quarticPrime g (φ r))) (realLift (fun r=>quarticHessian g (φ r))) γ l z w∧
    (∀r≤a,w r=u r)∧(∀r>a,w r=H.chart.solution γ l z (u a) r):=by
  let w:=fun r:ℝ=>if r≤a then u r else H.chart.solution γ l z (u a) r
  have P(r:ℝ)(hr:r∈Ioo R t):HasDerivAt u
      (polynomialVelocity r (d r) (s r) (Z r) (p r) (quarticPrime g (φ r)) (quarticHessian g (φ r)) γ l z (u r)) r:=
    (J r hr).congr_deriv (on_shell_polynomial (Complex.ofReal_ne_zero.mpr (Zn r hr.1)) (D r hr))
  obtain ⟨b,ab,bt,agrees⟩:=H.polynomial_local_ray_agrees ra at' P
  have after:=H.actual_onShell_from_constrained_center G ra Zn zn (u a) (D a ⟨ra,at'⟩)
  have near(r:ℝ)(rlt:r<b):w r=u r:=by
    by_cases h:r≤a
    · simp [w,h]
    · rw [show w r=H.chart.solution γ l z (u a) r by simp [w,h]]
      exact agrees r ⟨(lt_of_not_ge h).le,rlt.le⟩
  have tail(r:ℝ)(ar:a<r):w r=H.chart.solution γ l z (u a) r:=by simp [w,ar.not_ge]
  refine ⟨⟨?_,?_⟩,fun r hr=>by simp [w,hr],tail⟩
  · intro r hr i
    by_cases rl:r<b
    · have A:=hasDerivAt_pi.mp (J r ⟨hr,rl.trans bt⟩) i
      rw [←near r rl] at A
      apply A.congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds rl] with x hx
      exact congrArg (fun v:Cell=>v i) (near x hx)
    · have ar:=ab.trans_le (le_of_not_gt rl)
      have A:=after.wave r ar i
      rw [←tail r ar] at A
      apply A.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds ar] with x hx
      exact congrArg (fun v:Cell=>v i) (tail x hx)
  · intro r hr
    change diagonal r (d r) (s r) (Z r) (p r) (quarticPrime g (φ r)) γ l z (w r)=0
    by_cases rl:r<b
    · rw [near r rl]
      exact D r ⟨hr,rl.trans bt⟩
    · have ar:=ab.trans_le (le_of_not_gt rl)
      rw [tail r ar]
      exact after.hamiltonian r ar

#print axioms RealExterior.glue_actual_original_field
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
