import AdS4CFT3.BallEquation
import AdS4CFT3.BallRank

/-! # Polynomial uniqueness on shell and harmonic normalization
A highest homogeneous symbol determines the polynomial KG solution at a
positive dimension and fixed grade. In particular, all highest-spin
harmonics have exactly the predicted normalization, not just their
leading component. -/
namespace AdS4CFT3.BallUniqueness
open MvPolynomial CartesianHarmonics BallPBW BallRank BallEquation BallGenerators
open scoped BigOperators
noncomputable section

theorem reduced_sub (Δ k : ℂ) (p q : CPoly) : reduced Δ k (p-q)=reduced Δ k p-reduced Δ k q := by
  simp only [reduced,lap_sub,E_sub];ring
theorem reduced_C (Δ k a : ℂ) (p : CPoly) : reduced Δ k (C a*p)=C a*reduced Δ k p := by
  simp only [reduced,lap_C,E_C_mul];ring

/-- No nonzero solution can be supported purely below the grade k
when Δ>0. The maximum degree coefficient, not only a formal power
series comparison, proves uniqueness. -/
theorem zero_of_lower {Δ : ℝ} (hΔ : 0<Δ) (k : ℕ) (p : CPoly)
    (hKG : reduced (Δ:ℂ) (k:ℂ) p=0) (hlo : ∀ e:Fin 3→₀ℕ,k≤e.degree → p.coeff e=0) : p=0 := by
  classical
  by_contra hn
  obtain ⟨d,hd,hm⟩ := Finset.exists_max_image p.support (fun e=>e.degree) (MvPolynomial.support_nonempty.mpr hn)
  have hcoeff := MvPolynomial.mem_support_iff.mp hd
  have hdk : d.degree<k := by by_contra! H; exact hcoeff (hlo d H)
  have hlap : (lap p).coeff d=0 := by
    unfold lap AngularCasimir.flatLaplacian
    rw [coeff_sum]; apply Finset.sum_eq_zero
    intro i _
    have hbig : p.coeff (d+Finsupp.single i 1+Finsupp.single i 1)=0 := by
      by_contra hnz
      have hh := hm _ (MvPolynomial.mem_support_iff.mpr hnz)
      simp at hh
    simp [coeff_pderiv,hbig]
  have h := congrArg (fun u : CPoly => u.coeff d) hKG
  simp only [reduced,AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_sub,add_apply,sub_apply,
    coeff_C_mul,E_coeff,hlap,AddMonoidAlgebra.coeff_zero,zero_apply] at h
  have hfac : (((k:ℂ)-(d.degree:ℂ))*(2*(Δ:ℂ)+(k:ℂ)+(d.degree:ℂ)))*p.coeff d=0 := by linear_combination h
  have h1 : (k:ℂ)-(d.degree:ℂ)≠0 := sub_ne_zero.mpr (by exact_mod_cast hdk.ne')
  have h2 : 2*(Δ:ℂ)+(k:ℂ)+(d.degree:ℂ)≠0 := by exact_mod_cast (show 2*Δ+(k:ℝ)+(d.degree:ℝ)≠0 by positivity)
  exact (mul_ne_zero (mul_ne_zero h1 h2) hcoeff) hfac

theorem coeff_zero_off_degree {p : CPoly} {k : ℕ} (hp : p.IsHomogeneous k) (e : Fin 3→₀ℕ)
    (he : e.degree≠k) : p.coeff e=0 := by
  by_contra H
  apply he
  have h := hp H
  change Finsupp.weight (fun _ : Fin 3 => (1:ℕ)) e=k at h
  rwa [←Finsupp.degree_eq_weight_one] at h

theorem harmonic_on_shell {Δ : ℂ} {k : ℕ} {p : CPoly} (hp : p.IsHomogeneous k) (hH : lap p=0) :
    reduced Δ (k:ℂ) p=0 := by
  have hE : E p=C (k:ℂ)*p := by rw [map_natCast]; simpa only [E,nsmul_eq_mul] using hp.sum_X_mul_pderiv
  simp only [reduced,hH,hE,E_C_mul,map_mul,map_add];ring

/-- For a harmonic degree-k polynomial there are no corrections at any
lower degree; its entire physical image is 2ᵏ(Δ)ₖ times itself. -/
theorem harmonic_exact {Δ : ℝ} (hΔ : 0<Δ) {k : ℕ} {p : CPoly}
    (hp : p.IsHomogeneous k) (hH : lap p=0) :
    embed (Δ:ℂ) p (k:ℤ)=C (topFactor (Δ:ℂ) k)*p := by
  apply sub_eq_zero.mp
  apply zero_of_lower hΔ k
  · rw [reduced_sub,reduced_C,harmonic_on_shell hp hH,mul_zero,sub_zero]
    simpa only [Int.cast_natCast] using embed_on_shell (Δ:ℂ) p (k:ℤ)
  · intro e he
    rw [AddMonoidAlgebra.coeff_sub,sub_apply,coeff_C_mul,top_symbol _ _ _ _ he]
    by_cases h : e.degree=k
    · simp [h]
    · simp [h,coeff_zero_off_degree hp e h]

#print axioms zero_of_lower
#print axioms harmonic_exact
end
end AdS4CFT3.BallUniqueness

