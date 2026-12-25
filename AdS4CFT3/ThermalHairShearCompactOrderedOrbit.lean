import AdS4CFT3.ThermalHairShearHyperbolicChart
import AdS4CFT3.ThermalHairShearHyperbolicOrbit
import AdS4CFT3.ThermalHairShearOrderedReadout

/-!
# Compact hyperbolic spectral readout on the original ordered branch

Given a genuine coclosed one-form eigenmode descending to the selected
compact horizon, the argument is q=√(λ+2), not the eigenfrequency of a
planar translation. The zero Hodge eigenvalue is included at m=2.
For that admissible mode we obtain a gauge-invariant axial orbit, a
descended mixed metric tensor h_ai=r² B_a V_i, an incoming solution,
a nonvanishing UV source, a subtracted response and its absorptive sign.
A complete eigenbasis or numerical spectrum of an unspecified compact
quotient is not asserted.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal
open Set Filter
open scoped Topology

def axialMixed (r : ℝ) (b : ℂ) (v : HorizonVector.Pair) : ℂ × ℂ :=
  ((r:ℂ)^2*b*(v.1:ℂ),(r:ℂ)^2*b*(v.2:ℂ))

def axialPull (deck : HorizonVector.DeckMap) (y x : ℝ) (w : ℂ × ℂ) : ℂ × ℂ :=
  ((deck.yy y x:ℂ)*w.1+(deck.xy y x:ℂ)*w.2,(deck.yx y x:ℂ)*w.1+(deck.xx y x:ℂ)*w.2)

lemma axialMixed_pull (r : ℝ) (b : ℂ) (v : HorizonVector.Pair) (T : HorizonVector.DeckMap)
    (y x : ℝ) :
    axialMixed r b (T.pull y x v)=axialPull T y x (axialMixed r b v) := by
  apply Prod.ext <;> simp [axialMixed,axialPull,HorizonVector.DeckMap.pull] <;> ring

def QDescendedAxial {Γ : Type*} (decks : Γ→HorizonVector.DeckMap) (f : HorizonVector.Form)
    (B : ℝ→ℂ) := ∀ γ r y x,
  axialMixed r (B r) (f.jet y x).v =
    axialPull (decks γ) y x (axialMixed r (B r) (f.jet ((decks γ).Y y x) ((decks γ).X y x)).v)

lemma qDescended_axial_metric {Γ : Type*} {T : Γ→HorizonVector.DeckMap} {f : HorizonVector.Form}
    (H : HorizonVector.Descends T f) (B : ℝ→ℂ) : QDescendedAxial T f B := by
  intro γ r y x
  rw [H γ y x,axialMixed_pull]

/-- The common actual-branch readout for all admissible vector harmonics;
the proof never requires a continuous wavenumber spectrum on the quotient. -/
theorem actual_ordered_compact_axial_orbit {γ : ℝ} (coupling : γ≠0) (g : ℝ)
    {Γ : Type*} {T : Γ→HorizonVector.DeckMap} {f : HorizonVector.Form} {lam : ℝ}
    (V : HorizonVector.Admissible T lam f) :
    ∀ᶠ a : ℝ in 𝓝[≠]0,∀ z : ℂ,0≤z.re → z≠0 →
    let R:=qTR g γ a; let D:=qThermalHessianD g γ a; let F:=qThermalHessianF g γ a
    let S:=qArealSpeed D F; let τ:=qArealTortoise R D F; let m:=HorizonVector.axialMass lam
    ∃ h ψ Bt Br : ℝ→ℂ,∃ j π : ℂ,
      h R=1 ∧ ψ=Jost.staticField z τ h ∧
      Shear.AxialOrbit R m z D S Bt Br (fun r=>(m:ℂ)*ψ r) ∧
      QDescendedAxial T f Bt ∧ QDescendedAxial T f Br ∧
      (∀ r,R<r → HasDerivAt (Shear.densityRadial S Br) (z*Shear.densityTime S Bt r) r) ∧
      (∀ y x,HorizonVector.divStrain (Real.exp y) (f.jet y x)=
        HorizonVector.mulPair (-m) (f.jet y x).v) ∧
      j≠0 ∧ Tendsto Bt atTop (𝓝 j) ∧
      Tendsto (fun r=>ψ r-(Shear.height R S r:ℂ)*j) atTop (𝓝 π) ∧
      (z.re=0 → -(π/j).im=z.im/(R^2*Complex.normSq j)) := by
  filter_upwards [actual_ordered_nonuniform_shear coupling g,
    eventually_nhdsWithin_of_eventually_nhds (actual_ordered_shear_geometry g γ)] with a Q G
  intro z Z nz
  let R:=qTR g γ a; let D:=qThermalHessianD g γ a; let F:=qThermalHessianF g γ a
  let S:=qArealSpeed D F; let q:=HorizonVector.radialParameter lam; let m:=HorizonVector.axialMass lam
  obtain ⟨h,ψ,At,Ax,j,π,H,Abs⟩:=Q q z Z nz
  obtain ⟨unit,static,master,_,_,J,src,mom⟩:=H
  let Bt:=Shear.flux S ψ
  let Br:=Shear.invariantRadial z S ψ
  have d (r : ℝ) (_ : R<r) : D r≠0:=Real.exp_ne_zero _
  have s (r : ℝ) (e : R<r) : S r≠0:=(G.optical.positive r e).ne'
  have O:=master.axial_orbit V.mass_gap.2.1 G.optical.radius d s
  have M:m≠0:=by have p:=V.mass_gap.1; dsimp [m]; linarith
  exact ⟨h,ψ,Bt,Br,j,π,unit,static,O,qDescended_axial_metric V.descended _,
    qDescended_axial_metric V.descended _,fun _ e=>O.constraint M e,V.angular_axial,J,src,mom,Abs⟩

#print axioms actual_ordered_compact_axial_orbit
end AdS4CFT3.Scalar.Thermal
