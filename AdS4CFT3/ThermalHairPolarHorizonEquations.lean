import AdS4CFT3.ThermalHairPolarIndicialPacket

/-!
# Derivation, not imposition, of the polar ingoing indicial system

All four limiting equations follow from the actual advanced radial
Einstein–KG equations on the open black-hole exterior. Only the fields,
the two propagating first derivatives, and the regular shift variable
need finite traces. No bounded second derivative of a perturbation
and no zero weighted normal derivative of the shift is postulated.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar
open Set Filter
open scoped Topology

structure AdvancedExterior (g γ R lam : ℝ) (D S φ : ℝ→ℝ) (X Y c v : ℝ→ℂ) (z : ℂ) : Prop where
  scalarFlux : ∀ r,R<r → DifferentiableAt ℝ (polarMomentum S v) r
  angularFlux : ∀ r,R<r → DifferentiableAt ℝ (polarMomentum S c) r
  shiftD : ∀ r,R<r → DifferentiableAt ℝ Y r
  scalar : ∀ r,R<r → advancedScalar D S (deriv φ) X v z γ lam (profileMass g (φ r)) r=0
  angular : ∀ r,R<r → advancedAngular D S (deriv φ) X c v z γ lam (qPotentialD g (φ r)) r=0
  gauge : ∀ r,R<r → advanceYSlope (D r) (S r) (deriv D r) (deriv S r) z (Y r) (deriv Y r)=
    -2*deriv c r-4*(γ:ℂ)*((deriv φ r:ℝ):ℂ)*v r
  momentum : ∀ r,R<r → regularShiftRow (D r) (S r) (deriv D r) (deriv S r) r lam γ (deriv φ r)
    z (X r) (Y r) (c r) (deriv c r) (v r)=0

theorem exterior_packet_rows {g γ R lam : ℝ} {D S φ : ℝ→ℝ} {X Y c v : ℝ→ℂ} {z : ℂ}
    (E : AdvancedExterior g γ R lam D S φ X Y c v z) {r : ℝ} (e : R<r) :
    let a:=fieldPacket g D S φ X Y c v r
    deriv (polarMomentum S v) r=scalarRHS z γ lam a ∧
    deriv (polarMomentum S c) r=angularRHS z γ lam a ∧
    (S r:ℂ)*deriv Y r=gaugeRHS z γ a ∧ shiftRHS z γ lam a=0 := by
  obtain ⟨A,B,C,J⟩:=And.intro (E.scalar r e) (And.intro (E.angular r e) (And.intro (E.gauge r e) (E.momentum r e)))
  dsimp [scalarRHS,angularRHS,gaugeRHS,shiftRHS,fieldPacket,pack]
  simp only [advancedScalar,advancedAngular,advancedWave,regularMix,advanceYSlope,regularShiftRow] at A B C J
  push_cast at A B
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination A
  · linear_combination B
  · linear_combination C
  · exact J

theorem canonical_flux_tip {R k d : ℝ} {D S τ : ℝ→ℝ} (G : Shear.ArealData R k d D S τ)
    {u f : ℝ→ℂ} {pH F : ℂ}
    (m : ∀ r,R<r → HasDerivAt (polarMomentum S u) (f r) r)
    (p : Tendsto (deriv u) (𝓝[>]R) (𝓝 pH)) (t : Tendsto f (𝓝[>]R) (𝓝 F)) :
    (R:ℂ)^2*(k:ℂ)*pH=F := by
  have ir:Tendsto (fun r : ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have A:Tendsto (Jost.principal S) (𝓝[>]R) (𝓝 0):=by
    change Tendsto (fun r=>r^2*S r) _ _;simpa using (ir.pow 2).mul G.tip_zero
  have dA:Tendsto (fun r=>2*r*S r+r^2*deriv S r) (𝓝[>]R) (𝓝 (R^2*k)):=by
    simpa using ((ir.const_mul 2).mul G.tip_zero).add ((ir.pow 2).mul G.radialTip)
  have eq:(fun t=>(Jost.principal S t:ℂ)*deriv u t)=polarMomentum S u:=by
    funext t;simp [Jost.principal,polarMomentum]
  have h:=horizon_flux_trace (b:=pH) (A:=Jost.principal S) (mul_ne_zero (pow_ne_zero _ G.optical.radius.ne') G.optical.nonextreme.ne')
    (fun r e=>mul_ne_zero (pow_ne_zero _ (G.optical.radius.trans e).ne') (G.optical.positive r e).ne')
    (fun r e=>principal_product (G.radial r e)) (fun r e=>eq ▸ m r e) A dA p t
  simpa using h

set_option maxHeartbeats 700000 in
theorem physical_regular_indicial {g γ R lam k d v0 p : ℝ} {D S φ τ : ℝ→ℝ} {z : ℂ}
    (A : QPolarBackData g γ R D S φ) (G : Shear.ArealData R k d D S τ) (dn : d≠0)
    (P : ∀ r,R<r → DifferentiableAt ℝ φ r) (ϕ : Tendsto φ (𝓝[>]R) (𝓝 v0))
    (ϕp : Tendsto (deriv φ) (𝓝[>]R) (𝓝 p))
    {X Y c v : ℝ→ℂ} {xH yH cH cpH vH vpH : ℂ}
    (E : AdvancedExterior g γ R lam D S φ X Y c v z) (H : RegularTraces R X Y c v xH yH cH cpH vH vpH) :
    IndicialSystem R d k lam γ p (secondTip g γ R k d v0 p) (d*(γ*R*p^2))
      (qPotentialD g v0) (profileMass g v0) z cH vH xH yH cpH vpH := by
  let a:=fieldPacket g D S φ X Y c v
  let b:=pack R d 0 (d*(γ*R*p^2)) k p (secondTip g γ R k d v0 p)
    (qPotentialD g v0) (profileMass g v0) xH yH cH cpH vH vpH
  have T:Tendsto a (𝓝[>]R) (𝓝 b):=actual_packet_limit A G P ϕ ϕp H
  obtain ⟨sc,an,ga,sh⟩:=rhs_continuous z γ lam (a:=b) (Complex.ofReal_ne_zero.mpr A.radius.ne') (Complex.ofReal_ne_zero.mpr dn)
  have U: (R:ℂ)^2*(k:ℂ)*vpH=scalarRHS z γ lam b:=canonical_flux_tip G (u:=v)
    (fun r e=>(E.scalarFlux r e).hasDerivAt.congr_deriv (exterior_packet_rows E e).1) H.fieldD (sc.tendsto.comp T)
  have V: (R:ℂ)^2*(k:ℂ)*cpH=angularRHS z γ lam b:=canonical_flux_tip G (u:=c)
    (fun r e=>(E.angularFlux r e).hasDerivAt.congr_deriv (exterior_packet_rows E e).2.1) H.sizeD (an.tendsto.comp T)
  have Y':Tendsto (fun r=>(S r:ℂ)*deriv Y r) (𝓝[>]R) (𝓝 (gaugeRHS z γ b)):=by
    apply (ga.tendsto.comp T).congr';filter_upwards [self_mem_nhdsWithin] with r e using (exterior_packet_rows E e).2.2.1.symm
  have Y0:=finite_weighted_slope_zero G.optical.nonextreme.ne' (fun _ e=>(G.optical.positive _ e).ne')
    (fun r e=>(G.radial r e).hasDerivAt) E.shiftD G.tip_zero G.radialTip H.gauge Y'
  have SQ:shiftRHS z γ lam b=0:=tendsto_nhds_unique (sh.tendsto.comp T) (tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with r e using (exterior_packet_rows E e).2.2.2.symm))
  refine ⟨?_,?_,?_,?_⟩
  · simpa [b,pack,shiftRHS,regularShiftRow] using SQ
  · dsimp [b,pack,angularRHS] at V;unfold indicialDen
    push_cast at V ⊢;linear_combination V
  · dsimp [b,pack,scalarRHS] at U;unfold indicialDen
    push_cast at U ⊢;linear_combination U
  · dsimp [b,pack,gaugeRHS] at Y0
    push_cast at Y0 ⊢;linear_combination -Y0

#print axioms physical_regular_indicial
end AdS4CFT3.Scalar.Thermal.Polar
