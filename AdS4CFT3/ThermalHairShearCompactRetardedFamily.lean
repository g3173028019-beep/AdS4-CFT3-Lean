import AdS4CFT3.ThermalHairShearCompactOrderedOrbit
import AdS4CFT3.ThermalHairShearArealEinsteinOrbit
import AdS4CFT3.ThermalHairShearStaticGap
import AdS4CFT3.ThermalHairShearAnalyticReadout

/-!
# One pole-free retarded compact-horizon axial response including z=0

The small nonzero ordered saddle supplies the radial data, and the actual
admissible harmonic supplies its strictly positive angular mass. The
same horizon-normalized family has finite advanced metric components,
solves the projection of the four-dimensional linearized Einstein
equation, and generates the holomorphic retarded UV observable. Curvature
forbids the static source-free exceptional mode, so the relative limit
of the susceptibility also exists at the origin of the frequency plane.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal
open Set Filter
open scoped Topology

structure QCompactAxialFamily {Γ : Type*} (T : Γ→HorizonVector.DeckMap) (f : HorizonVector.Form)
    (R k D0 m q : ℝ) (D S τ : ℝ→ℝ) (χ : ℂ→ℂ) : Prop where
  shear : ∀ z : ℂ,0≤z.re → ∃ h ψ Bt Br : ℝ→ℂ,∃ j π : ℂ,
    h R=1 ∧ ψ=Jost.staticField z τ h ∧
    Shear.AxialOrbit R m z D S Bt Br (fun r=>(m:ℂ)*ψ r) ∧
    QDescendedAxial T f Bt ∧ QDescendedAxial T f Br ∧
    (∀ r,R<r → AxialGeometry.arealPolarization (S r) r m z ((m:ℂ)*ψ r)
      (deriv (fun t=>(m:ℂ)*ψ t) r) (Bt r) (Br r)=(0,0)) ∧
    (∀ r,R<r → HasDerivAt (Shear.densityRadial S Br) (z*Shear.densityTime S Bt r) r) ∧
    Tendsto (Shear.advancedV z τ Bt) (𝓝[>]R) (𝓝 (z/(R:ℂ)^2)) ∧
    Tendsto (Shear.advancedR z S τ Bt Br) (𝓝[>]R) (𝓝 (-Shear.horizonJet R k D0 q 1 z/(R:ℂ)^2)) ∧
    j≠0 ∧ Tendsto Bt atTop (𝓝 j) ∧ Tendsto (fun r=>ψ r-(Shear.height R S r:ℂ)*j) atTop (𝓝 π) ∧
    χ z=π/j ∧ (z.re=0 → z≠0 → -(χ z).im=z.im/(R^2*Complex.normSq j))
  holomorphic : ∀ z : ℂ,0<z.re → AnalyticAt ℂ χ z
  boundary : ContinuousOn χ Jost.retardedDomain

theorem qCompactAxial_retarded {Γ : Type*} {T : Γ→HorizonVector.DeckMap}
    {f : HorizonVector.Form} {lam R k D0 : ℝ} {D S τ : ℝ→ℝ}
    (V : HorizonVector.Admissible T lam f) (G : Shear.ArealData R k D0 D S τ)
    (U : Shear.AdSEnd R D S) (d : ∀ r,R<r → 0<D r) :
    QCompactAxialFamily T f R k D0 (HorizonVector.axialMass lam) (HorizonVector.radialParameter lam)
      D S τ (Shear.incomingSusceptibility G (HorizonVector.radialParameter lam)) := by
  let q:=HorizonVector.radialParameter lam
  let m:=HorizonVector.axialMass lam
  have mpos:0<m:=lt_of_lt_of_le (by norm_num) V.mass_gap.1
  have qp:q≠0:=by
    intro e; have h:q^2=m:=V.mass_gap.2.1
    rw [e,zero_pow (by decide)] at h
    exact mpos.ne' h.symm
  have nonzero (z : ℂ) (p : 0≤z.re) : Shear.sourceCurve G q z≠0:=by
    by_cases h : z=0
    · subst z; exact Shear.static_drive_nonzero G U qp d
    · exact Shear.nonzero_boundary_drive G U q p h (fun r e=>(d r e).le)
  refine ⟨?_,fun z p=>Shear.retarded_shear_analytic G U q (fun r e=>(d r e).le) p,?_⟩
  · intro z p
    let h:=Shear.horizonField G q 1 z; let ψ:=Shear.staticShear G q 1 z
    let Bt:=Shear.flux S ψ; let Br:=Shear.invariantRadial z S ψ
    have H:=Shear.incoming_master G q 1 p
    have s (r : ℝ) (e : R<r) : S r≠0:=(G.optical.positive r e).ne'
    have O:=H.axial_orbit V.mass_gap.2.1 G.optical.radius (fun r e=>(d r e).ne') s
    have I:=Shear.true_ingoing_metric_tip G q 1 p
    refine ⟨h,ψ,Bt,Br,Shear.sourceCurve G q z,Shear.responseCurve G q z,
      Shear.horizon_field_value G q 1 p,rfl,O,qDescended_axial_metric V.descended _,
      qDescended_axial_metric V.descended _,fun _ e=>AxialGeometry.projected_einstein_vanish O G.optical.radius s e,
      fun _ e=>O.constraint mpos.ne' e,by simpa using I.1,I.2,nonzero z p,
      (H.boundary_readout U).1,H.strong_boundary U,rfl,?_⟩
    intro zr nz
    have w:z.im≠0:=fun v=>nz (Complex.ext (by simpa using zr) (by simpa using v))
    exact Shear.dissipative_susceptibility G U q (fun r e=>(d r e).le) zr w
  · obtain ⟨j,π⟩:=Shear.strong_readouts_continuous G U q
    exact π.div j nonzero

theorem actual_ordered_compact_axial_retarded {γ : ℝ} (coupling : γ≠0) (g : ℝ)
    {Γ : Type*} {T : Γ→HorizonVector.DeckMap} {f : HorizonVector.Form} {lam : ℝ}
    (V : HorizonVector.Admissible T lam f) :
    ∀ᶠ a : ℝ in 𝓝[≠]0,
      let R:=qTR g γ a; let D:=qThermalHessianD g γ a; let F:=qThermalHessianF g γ a
      let S:=qArealSpeed D F; let τ:=qArealTortoise R D F
      ∃ χ : ℂ→ℂ,QCompactAxialFamily T f R (4*Real.pi*qMatchedTemperature g γ a)
        (qOrderedHorizonLapse g γ a) (HorizonVector.axialMass lam) (HorizonVector.radialParameter lam) D S τ χ := by
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (actual_ordered_shear_geometry g γ),
    actual_ordered_shear_AdS_end coupling g] with a G U
  exact ⟨_,qCompactAxial_retarded V G U (fun _ _=>Real.exp_pos _)⟩

#print axioms actual_ordered_compact_axial_retarded
end AdS4CFT3.Scalar.Thermal
