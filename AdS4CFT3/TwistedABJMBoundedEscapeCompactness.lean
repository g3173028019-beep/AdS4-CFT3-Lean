import AdS4CFT3.TwistedABJMBoundedEscapeResonance
import AdS4CFT3.TwistedABJMGeneralEscapeCompactness
/-! # Uniform finite-rank bound away from a finite explicit resonance box
Every unbounded genuine regular solution sequence has a nonzero
normalized limiting shape. Its bounded graph labels force a
resonance with integer exponents |e_a|≤4N². This yields local
uniform holonomy bounds under a finite family of nonresonance
conditions, strictly weaker than the all-integer sufficient
condition at earlier checkpoints. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter Star
variable {J:Type*}[Fintype J][DecidableEq J][Nonempty J]

theorem true_unbounded_sequence_normalized_scale_data(k:ℕ)(hk:0<k){τ:ℂ}(nt:τ≠0)
    {Y₀:Flavors}(ny:∀a,Y₀ a≠0)(BY:balanced Y₀)
    (Y:ℕ→Flavors)(HY:Tendsto Y atTop (𝓝 Y₀))(x y:ℕ→J→ℂ)
    (S:∀n,solutions k τ (Y n) (x n) (y n))
    (R:∀n,configurationRegular (Y n) (x n) (y n))
    (escape:Tendsto (fun n=>cartanRadius (x n) (y n)) atTop atTop):
    ∃ξ η:J→ℂ,NormalizedScaleData Y₀ τ k ξ η∧((∃i,ξ i≠0)∨(∃j,η j≠0)):=by
  obtain ⟨φ,w,mono,normw,conv⟩:=compact_unit_shape_subsequence x y (fun n=>(R n).1)
  have nz:∃v:J⊕J,w v≠0:=by
    by_contra! H;have E:w=0:=funext H
    rw [E,norm_zero] at normw;exact zero_ne_one normw
  let x₁(n:ℕ):J→ℂ:=x (φ n)
  let y₁(n:ℕ):J→ℂ:=y (φ n)
  let scaleSeq (n:ℕ):ℂ:=(cartanRadius (x₁ n) (y₁ n):ℂ)
  let X(n:ℕ)(i:J):ℂ:=unitSpectrum (x₁ n) (y₁ n) (.inl i)
  let Z(n:ℕ)(j:J):ℂ:=unitSpectrum (x₁ n) (y₁ n) (.inr j)
  let ξ(i:J):ℂ:=w (.inl i)
  let η(j:J):ℂ:=w (.inr j)
  have scale:∀ᶠn:ℕ in atTop,(∀i,x₁ n i=scaleSeq n*X n i)∧∀j,y₁ n j=scaleSeq n*Z n j:=
    .of_forall (fun n=>⟨fun i=>normalized_cartesian_reconstruction (x₁ n) (y₁ n) (R (φ n)).1 (.inl i),
      fun j=>normalized_cartesian_reconstruction (x₁ n) (y₁ n) (R (φ n)).1 (.inr j)⟩)
  have sn:∀ᶠn:ℕ in atTop,scaleSeq n≠0:=.of_forall (fun n=>Complex.ofReal_ne_zero.mpr (positive_cartan_radius _ _ (R (φ n)).1).ne')
  have radial:Tendsto (fun n=>(scaleSeq n)⁻¹) atTop (𝓝 0):=by
    have E:Tendsto (fun n:ℕ=>(cartanRadius (x₁ n) (y₁ n))⁻¹) atTop (𝓝 (0:ℝ)):=
      tendsto_inv_atTop_zero.comp (escape.comp mono.tendsto_atTop)
    have H:=Complex.continuous_ofReal.continuousAt (x:=(0:ℝ)).tendsto.comp E
    change Tendsto (fun n:ℕ=>Complex.ofReal ((cartanRadius (x₁ n) (y₁ n))⁻¹)) atTop (𝓝 (Complex.ofReal 0)) at H
    simpa only [Complex.ofReal_inv,Complex.ofReal_zero] using H
  have NX(i:J):Tendsto (fun n=>X n i) atTop (𝓝 (ξ i)):=
    ((continuous_apply (Sum.inl i:J⊕J)).continuousAt (x:=w)).tendsto.comp conv
  have NZ(j:J):Tendsto (fun n=>Z n j) atTop (𝓝 (η j)):=
    ((continuous_apply (Sum.inr j:J⊕J)).continuousAt (x:=w)).tendsto.comp conv
  have nonzeroShape:(∃i,ξ i≠0)∨(∃j,η j≠0):=by
    obtain ⟨(i|j),H⟩:=nz
    · exact Or.inl ⟨i,H⟩
    · exact Or.inr ⟨j,H⟩
  refine ⟨ξ,η,?_,nonzeroShape⟩
  exact normalized_general_scale_data k hk nt ny BY (Y∘φ)
    (HY.comp mono.tendsto_atTop) x₁ y₁ X Z ξ η scaleSeq
    (.of_forall (fun n=>S (φ n))) scale sn
    (.of_forall (fun n=>⟨(R (φ n)).1,(R (φ n)).2.1⟩)) (Or.inr radial) NX NZ

theorem true_unbounded_sequence_forces_bounded_resonance(k:ℕ)(hk:0<k){τ:ℂ}(nt:τ≠0)
    {Y₀:Flavors}(ny:∀a,Y₀ a≠0)(BY:balanced Y₀)
    (Y:ℕ→Flavors)(HY:Tendsto Y atTop (𝓝 Y₀))(x y:ℕ→J→ℂ)
    (S:∀n,solutions k τ (Y n) (x n) (y n))
    (R:∀n,configurationRegular (Y n) (x n) (y n))
    (escape:Tendsto (fun n=>cartanRadius (x n) (y n)) atTop atTop):
    boundedDegreeResonance Y₀ τ k (Fintype.card J):=by
  obtain ⟨ξ,η,H,NZ⟩:=true_unbounded_sequence_normalized_scale_data k hk nt ny BY Y HY x y S R escape
  exact normalized_scale_data_forces_bounded_resonance ny ξ η H NZ

theorem all_nearby_original_radii_bounded_finite_resonance(k:ℕ)(hk:0<k){τ:ℂ}(nt:τ≠0)
    {Y₀:Flavors}(ny:∀a,Y₀ a≠0)(BY:balanced Y₀)
    (NR:¬boundedDegreeResonance Y₀ τ k (Fintype.card J)):
    ∃ε M:ℝ,0<ε∧0<M∧∀(Y:Flavors)(x y:J→ℂ),‖Y-Y₀‖<ε→
      solutions k τ Y x y→configurationRegular Y x y→cartanRadius x y≤M:=by
  by_contra! H
  have choose_seq(n:ℕ):∃(Y:Flavors)(x y:J→ℂ),‖Y-Y₀‖<1/((n:ℝ)+1)∧
      solutions k τ Y x y∧configurationRegular Y x y∧(n:ℝ)+1<cartanRadius x y:=
    H (1/((n:ℝ)+1)) ((n:ℝ)+1) (by positivity) (by positivity)
  choose Y x y hY hS hR hrad using choose_seq
  have HY:Tendsto Y atTop (𝓝 Y₀):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _=>norm_nonneg _) (fun n=>(hY n).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have rad:Tendsto (fun n=>cartanRadius (x n) (y n)) atTop atTop:=
    tendsto_atTop_mono (fun n=>(hrad n).le)
      (tendsto_atTop_mono (fun n:ℕ=>le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop)
  exact NR (true_unbounded_sequence_forces_bounded_resonance k hk nt ny BY Y HY x y hS hR rad)

#print axioms true_unbounded_sequence_forces_bounded_resonance
#print axioms all_nearby_original_radii_bounded_finite_resonance
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
