import AdS4CFT3.ThermalHairTensorModuliUniqueness

/-!
# Arbitrary boundary metric drive and its unique canonical response

Linearity turns the unit-horizon solution into any prescribed
Dirichlet source, including zero. The solution is unique among
strongly incoming exterior fields, irrespective of how functions
are extended inside the horizon.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.TensorModuli
open Set Filter
open scoped Topology
variable {R k D0 : ℝ} {D S τ : ℝ→ℝ} {z : ℂ}

lemma Wave.scaled_momentum {h : ℝ→ℂ} (W : Wave R S z h) (c : ℂ) {r : ℝ} (p : R<r) :
    momentum S (fun t=>c*h t) r=c*momentum S h r := by
  unfold momentum;rw [((W.smooth r p).hasDerivAt.const_mul c).deriv];ring

lemma Wave.scale {h : ℝ→ℂ} (W : Wave R S z h) (c : ℂ) : Wave R S z (fun r=>c*h r) := by
  refine ⟨fun r e=>(W.smooth r e).const_mul c,?_⟩
  intro r e
  have E:momentum S (fun t=>c*h t)=ᶠ[𝓝 r] (fun t=>c*momentum S h t):=by
    filter_upwards [Ioi_mem_nhds e] with t p using W.scaled_momentum c p
  apply (((W.eom r e).const_mul c).congr_of_eventuallyEq E).congr_deriv;ring

lemma Ingoing.scale {h : ℝ→ℂ} {a : ℂ} (I : Ingoing R S τ z a h) (W : Wave R S z h)
    (c : ℂ) : Ingoing R S τ z (c*a) (fun r=>c*h r) := by
  constructor
  · apply (I.field.const_mul c).congr'
    filter_upwards with r;ring
  · have v:=I.canonical.const_mul c
    rw [show c*((R:ℂ)^2*z*a)=(R:ℂ)^2*z*(c*a) by ring] at v
    apply v.congr'
    filter_upwards [self_mem_nhdsWithin] with r e
    rw [W.scaled_momentum c e];ring

structure Dirichlet (R : ℝ) (S τ : ℝ→ℝ) (z j : ℂ) (h : ℝ→ℂ) : Prop where
  wave : Wave R S z h
  incoming : ∃ a : ℂ,Ingoing R S τ z a h
  drive : Tendsto h atTop (𝓝 j)

theorem driven_metric (G : Shear.ArealData R k D0 D S τ) (U : Shear.AdSEnd R D S)
    (pos : ∀ r,R<r → 0≤D r) (p : 0≤z.re) (n : z≠0) (j : ℂ) :
    ∃ h : ℝ→ℂ,Dirichlet R S τ z j h ∧
      Tendsto (fun r=>momentum S h r-z^2*(Shear.height R S r:ℂ)*j) atTop (𝓝 (susceptibility G z*j)) ∧
      ∀ h' : ℝ→ℂ,Dirichlet R S τ z j h' → EqOn h' h (Ioi R) := by
  obtain ⟨W,j0,src,resp⟩:=tensor_readout G U pos p n
  let c:=j/source G z
  have cj:c*source G z=j:=div_mul_cancel₀ _ j0
  have cd:(susceptibility G z)*j=c*response G z:=by
    unfold susceptibility c;ring
  let h:=fun r=>c*incoming G z r
  refine ⟨h,⟨W.scale c,⟨_,(true_incoming_data G p n).scale W c⟩,cj ▸ src.const_mul c⟩,?_,?_⟩
  · rw [cd]
    apply (resp.const_mul c).congr'
    filter_upwards [eventually_gt_atTop R] with r e
    dsimp only [h];rw [W.scaled_momentum c e,←cj];ring
  · intro v V
    obtain ⟨b,E⟩:=V.incoming
    have H:=incoming_solution_line G pos p n V.wave E
    have ub:Tendsto v atTop (𝓝 (b*source G z)):=by
      apply (src.const_mul b).congr'
      filter_upwards [eventually_gt_atTop R] with r e using (H r e).symm
    have jv:=tendsto_nhds_unique ub V.drive
    have cb:b=c:=(eq_div_iff j0).mpr jv
    intro r e
    change v r=c*incoming G z r
    rw [←cb];exact H r e

#print axioms driven_metric
end AdS4CFT3.Scalar.Thermal.TensorModuli
