import AdS4CFT3.ThermalHairPolarSpectralStressFromHorizon

/-!
# Match the analytic polar Cauchy family to a supplied actual Einstein mode

Equality is required only for five ordinary fields at one matching radius,
not at all cutoffs and not for any of the five asymptotic observables.
An on-shell mixed/diagonal Einstein wave necessarily satisfies the true
Hamiltonian polynomial evolution. Uniqueness on every finite exterior slab
then identifies the projected UV trajectory and all its terminal readouts,
also when the center mode came from an independent fixed-frequency solve.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer
open Set Filter Complex Flux
open scoped Topology

theorem RayGeometry.unique_on_ray {a : ℝ} (G : RayGeometry a) {γ lam z : ℂ} {w : ℝ→V}
    (C : ContinuousOn w (Ici a))
    (J : ∀r : ℝ,∀h : a<r,HasDerivAt w (G.row γ lam z ⟨r,h.le⟩ (w r)) r)
    (r : ℝ) (ar : a≤r) : G.solution γ lam z (w a) r=w r := by
  let P : Traj a r:=⟨fun x=>w x,(continuousOn_iff_continuous_domRestrict.mp (C.mono Icc_subset_Ici_self))⟩
  have law:RadialSolution ar (actualMatrix (G.box r) γ lam z) (w a) P:=by
    refine ⟨rfl,?_⟩
    intro t e
    have jet:=J t e.1
    have eq:G.row γ lam z ⟨t,e.1.le⟩ (w t)=actualMatrix (G.box r) γ lam z ⟨t,Ioo_subset_Icc_self e⟩ (P ⟨t,Ioo_subset_Icc_self e⟩):=by
      rw [matrix_exterior_actual];rfl
    apply (jet.congr_deriv eq).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds e.1 e.2] with x hx
    exact extRad_at (h:=ar) P (Ioo_subset_Icc_self hx)
  let x : Icc a r:=⟨r,ar,le_rfl⟩
  exact (G.box_value ar γ lam z (w a) x).trans (congrArg (fun T : Traj a r=>T x) ((G.chosen_row ar γ lam z (w a)).unique law))

end AdS4CFT3.Scalar.Thermal.Polar.FiniteTransfer
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex FiniteTransfer
open scoped Topology

theorem RealExterior.same_actual_wave {a R g : ℝ} {d s Z φ p : ℝ→ℝ} (H : RealExterior a d s Z φ p g)
    (ra : R<a) {γ lam : ℝ} {z : ℂ} {w : ℝ→Cell}
    (E : OnShell R (fun r=>(d r:ℂ)) (fun r=>(s r:ℂ)) (fun r=>(Z r:ℂ)) (fun r=>(p r:ℂ))
      (fun r=>(quarticPrime g (φ r):ℂ)) (fun r=>(quarticHessian g (φ r):ℂ)) γ lam z w)
    {v : ℂ→Cell} (matchAt : w a=v z) (r : ℝ) (ar : a≤r) :
      H.propagated γ lam v z r=physicalState r (w r) := by
  have jet (t : ℝ) (h : a≤t) : HasDerivAt w (H.chart.row γ lam z ⟨t,h⟩ (w t)) t :=by
    obtain ⟨d₁,s₁,Z₁,p₁,b₁,u₁⟩:=H.realRows ⟨t,h⟩
    have nz:=H.chart.redshiftNZ ⟨t,h⟩;rw [Z₁] at nz
    have j:=E.quadratic_ODE (ra.trans_le h) nz
    simpa only [RayGeometry.row,d₁,s₁,Z₁,p₁,b₁,u₁] using j
  have c:ContinuousOn w (Ici a):=fun t ht=>(jet t ht).continuousAt.continuousWithinAt
  obtain eq:=H.chart.unique_on_ray c (fun t ht=>jet t ht.le) r ar
  exact congrArg (physicalState r) (by simpa only [matchAt] using eq)

#print axioms RealExterior.same_actual_wave
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
