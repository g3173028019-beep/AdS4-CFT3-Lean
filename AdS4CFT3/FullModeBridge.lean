import AdS4CFT3.SpectralBridge
import AdS4CFT3.SphereRotation
import AdS4CFT3.GlobalWave

/-! # Joining boundary descendants, normalizable radial modes and angular eigenfunctions
The sphere functions in this module are actual restrictions of Cartesian
harmonic polynomials. Their Casimir uses a second derivative along
genuine rotations, not an operator defined on mode labels. This is a
separated-mode realization, not Hilbert-space completeness. -/

namespace AdS4CFT3.FullModeBridge
open Dictionary CartesianHarmonics SphereRotation
open scoped Polynomial
noncomputable section

/-- Full magnetic range of every stored bulk mode. -/
theorem mode_weight_bound (b : Mode) : b.weight.natAbs≤b.spin := by
  let i : Fin (2*b.spin+1) := ⟨b.shifted,by have := b.inRange; omega⟩
  exact SphericalHarmonics.magneticIndex_bound b.spin i

def angular (b : Mode) : TwoSphere → ℂ := restrictSphere (cartesianHarmonic b.weight b.spin)

/-- Radial and angular function conditions on the *same* (n,ℓ,m). -/
structure Witness (Δ ω : ℝ) (b : Mode) (p : ℝ[X]) : Prop where
  radial : SpectralBridge.Witness Δ ω b p
  weightBound : b.weight.natAbs≤b.spin
  nonzero : angular b≠0
  rotationCasimir : ∀ x, angularOperator (angular b) x=(b.spin:ℂ)*(b.spin+1)*angular b x

theorem mode_realized {Δ : ℝ} (hΔ : 1/2<Δ) (b : Mode) :
    ∃ p : ℝ[X], Witness Δ (Δ+(b.level:ℝ)) b p := by
  obtain ⟨p,hp⟩ := SpectralBridge.mode_has_witness hΔ b
  have hm := mode_weight_bound b
  have h := sphere_eigenfunction b.spin b.weight hm
  exact ⟨p,hp,hm,h.1,h.2⟩

/-- Every scalar PBW triple has its own angular quantum number realized
by a genuine nonzero sphere eigenfunction at the boundary energy and
a finite-norm solution of the radial KG equation. -/
theorem descendant_realized {Δ : ℝ} (hΔ : 1/2<Δ) (d : Desc) :
    (toBulk d).weight=d.weight ∧
    ∃ p : ℝ[X], Witness Δ (Δ+(d.level:ℝ)) (toBulk d) p := by
  refine ⟨mode_weight_eq d,?_⟩
  rw [←mode_level_eq d]; exact mode_realized hΔ _

def realized (Δ : ℝ) (k : ℕ) (m : ℤ) :=
  { b : BulkSector k m // ∃ p : ℝ[X], Witness Δ (Δ+(k:ℝ)) b.val p }

def sectorEquivalence {Δ : ℝ} (hΔ : 1/2<Δ) (k : ℕ) (m : ℤ) :
    BulkSector k m ≃ realized Δ k m where
  toFun b := ⟨b,by simpa only [b.property.1] using mode_realized hΔ b.val⟩
  invFun b := b.val
  left_inv _ := rfl
  right_inv _ := rfl

theorem sector_count {Δ : ℝ} (hΔ : 1/2<Δ) (k : ℕ) (m : ℤ) :
    Nat.card (realized Δ k m)=sectorMultiplicity k m :=
  (Nat.card_congr (sectorEquivalence hΔ k m).symm).trans (bulk_multiplicity k m)

def indexedMode (n l : ℕ) (i : Fin (2*l+1)) : Mode :=
  ⟨n,l,i.val,by have := i.isLt; omega⟩

/-- At fixed n and l, the different magnetic choices furnish linearly
independent *functions on the sphere*. -/
theorem angular_independent (n l : ℕ) :
    LinearIndependent ℂ (fun i : Fin (2*l+1) => angular (indexedMode n l i)) :=
  sphere_multiplet_independent l

open MvPolynomial

private theorem Euler_coeff (p : CPoly) (i : Fin 3) (d : Fin 3 →₀ ℕ) :
    (X i*pderiv i p).coeff d=(d i:ℂ)*p.coeff d := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [map_add,mul_add,hp,hq]
  | monomial n a =>
    rw [X_mul_pderiv_monomial]
    by_cases h : n=d
    · subst n; simp [smul_monomial,coeff_monomial,nsmul_eq_mul]
    · simp [smul_monomial,coeff_monomial,Ne.symm h]

private theorem uv_weight (m : ℤ) (l : ℕ) (hm : m.natAbs≤l) :
    let p := complexify (SphericalHarmonics.signedHarmonic m l)
    X 0*pderiv 0 p-X 1*pderiv 1 p=C (m:ℂ)*p := by
  let p := complexify (SphericalHarmonics.signedHarmonic m l)
  apply MvPolynomial.ext
  intro d
  change (X 0*pderiv 0 p-X 1*pderiv 1 p).coeff d=(C (m:ℂ)*p).coeff d
  simp only [AddMonoidAlgebra.coeff_sub,sub_apply]
  rw [Euler_coeff,Euler_coeff,coeff_C_mul,←sub_mul]
  by_cases hz : (SphericalHarmonics.signedHarmonic m l).coeff d=0
  · simp [p,complexify_coeff,hz]
  · have hw := (SphericalHarmonics.signed_harmonic_weight m l hm d hz).2
    have h : (d 0:ℂ)-(d 1:ℂ)=(m:ℂ) := by exact_mod_cast hw
    rw [h]

/-- The differential generator x∂ᵧ−y∂ₓ becomes i(u∂ᵤ−v∂ᵥ)
under the *actual* Cartesian substitution u=x+iy, v=x−iy. -/
theorem rotation_intertwines_weight (p : CPoly) :
    AngularCasimir.planeRotation 0 1 (forward p)=C Complex.I*
      forward (X 0*pderiv 0 p-X 1*pderiv 1 p) := by
  have hi : (C Complex.I:CPoly)^2 = -1 := by rw [←map_pow,Complex.I_sq,map_neg,map_one]
  have h0 : forward (X 0)=X 0+C Complex.I*X 1 := by simp [forward,forwardVar]
  have h1 : forward (X 1)=X 0-C Complex.I*X 1 := by simp [forward,forwardVar]
  rw [AngularCasimir.planeRotation,forward_dx,forward_dy]
  simp only [map_sub,map_mul,map_add,h0,h1]
  linear_combination -(X 1*(forward (pderiv 0 p)+forward (pderiv 1 p)))*hi

private theorem cartesian_weight (m : ℤ) (l : ℕ) (hm : m.natAbs≤l) :
    AngularCasimir.planeRotation 0 1 (cartesianHarmonic m l)=
    C (Complex.I*(m:ℂ))*cartesianHarmonic m l := by
  rw [cartesianHarmonic,rotation_intertwines_weight,uv_weight m l hm,map_mul]
  rw [show forward (C (m:ℂ))=C (m:ℂ) by simp [forward]]
  rw [map_mul,mul_assoc]

/-- Actual angular velocity about the 3-axis for every n,l,m and at
every angle. In particular m and −m are distinguished by an operator
on sphere functions, rather than only by their labels. -/
theorem angular_weight_jet (b : Mode) (x : TwoSphere) (t : ℝ) :
    HasDerivAt (fun φ => angular b (rotateSphere 0 1 φ x))
      (Complex.I*(b.weight:ℂ)*angular b (rotateSphere 0 1 t x)) t := by
  have h := rotation_eval_hasDerivAt (cartesianHarmonic b.weight b.spin) 0 1 x t
  rw [cartesian_weight _ _ (mode_weight_bound b)] at h
  simpa [angular,restrictSphere,map_mul] using h

/-- Finite SO(2) character law integrated from the actual generator.
This makes the weight assignment operational for any finite angle. -/
theorem angular_character (b : Mode) (x : TwoSphere) (t : ℝ) :
    angular b (rotateSphere 0 1 t x)=Complex.exp (Complex.I*(b.weight:ℂ)*(t:ℂ))*angular b x := by
  let f := fun q : ℝ => angular b (rotateSphere 0 1 q x)*GlobalWave.phase (b.weight:ℝ) q
  have hf (q : ℝ) : HasDerivAt f 0 q := by
    apply ((angular_weight_jet b x q).mul (GlobalWave.phase_hasDerivAt (b.weight:ℝ) q)).congr_deriv
    push_cast; ring
  have h := is_const_of_deriv_eq_zero (fun q => (hf q).differentiableAt) (fun q => (hf q).deriv) t 0
  have hrot : rotateSphere 0 1 0 x=x := by
    apply Subtype.ext
    exact rotate_zero 0 1 x.val
  have he : GlobalWave.phase (b.weight:ℝ) t =
      (Complex.exp (Complex.I*(b.weight:ℂ)*(t:ℂ)))⁻¹ := by
    rw [GlobalWave.phase,←Complex.exp_neg]; push_cast; congr 1; ring
  change angular b (rotateSphere 0 1 t x)*GlobalWave.phase (b.weight:ℝ) t =
    angular b (rotateSphere 0 1 0 x)*GlobalWave.phase (b.weight:ℝ) 0 at h
  rw [he,hrot,show GlobalWave.phase (b.weight:ℝ) 0=1 by simp [GlobalWave.phase],mul_one] at h
  field_simp [Complex.exp_ne_zero] at h
  exact h.trans (by ring)

/-- Every scalar PBW descendant labels a complex spacetime solution of
the actual normalized global KG operator. The same p carries the radial
regularity and norm in Witness, and all three coordinates are functions.
Its magnetic response under every finite azimuthal rotation is the CFT
weight exp(i m φ). No field-space completeness follows from this map. -/
theorem descendant_global_wave {Δ : ℝ} (hΔ : 1/2<Δ) (d : Desc) :
    let b := toBulk d
    let ω := Δ+(d.level:ℝ)
    ∃ p : ℝ[X], Witness Δ ω b p ∧
      (∀ t ρ : ℝ, Real.sin ρ≠0 → Real.cos ρ≠0 → ∀ x : TwoSphere,
        GlobalWave.normalizedKG (Δ*(Δ-3))
          (GlobalWave.separated ω (GlobalWave.radialMode Δ b.spin p) (angular b)) t ρ x=0) ∧
      (∀ t ρ φ : ℝ, ∀ x : TwoSphere,
        GlobalWave.separated ω (GlobalWave.radialMode Δ b.spin p) (angular b) t ρ
          (rotateSphere 0 1 φ x)=Complex.exp (Complex.I*(d.weight:ℂ)*(φ:ℂ))*
            GlobalWave.separated ω (GlobalWave.radialMode Δ b.spin p) (angular b) t ρ x) := by
  dsimp only
  obtain ⟨hm,p,hp⟩ := descendant_realized hΔ d
  refine ⟨p,hp,?_,?_⟩
  · intro t ρ hs hc x
    obtain ⟨hr,hrr⟩ := GlobalWave.radialMode_regular Δ (toBulk d).spin p ρ hs hc
    exact GlobalWave.separated_klein_gordon Δ (Δ+(d.level:ℝ)) _ _ _ t ρ x hr hrr
      hp.rotationCasimir (hp.radial.equation ρ hs hc)
  · intro t ρ φ x
    unfold GlobalWave.separated
    rw [angular_character,hm]
    ring

#print axioms angular_weight_jet
#print axioms descendant_global_wave
#print axioms sector_count
end
end AdS4CFT3.FullModeBridge
