import AdS4CFT3.ProductCurvature
import AdS4CFT3.ClassicalSolution
import AdS4CFT3.ABJM

/-! # Actual divergence-form scalar wave operator on the (4,7) product
The 11d operator differentiates |g|¹ᐟ² g^{MM} ∂M over all eleven coordinates;
it is not defined as a sum of the 4d and 7d operators. The split is proved
for every field, not just a separable mode. On an internal harmonic it yields
the mass of the minimally coupled probe (not the mixed supergravity modes).
-/
noncomputable section
namespace AdS4CFT3.ProductWave
open FluxForms ProductCurvature

def divN {n : ℕ} (ρ : Coord n → ℝ) (inv : Coord n → Fin n → ℝ)
    (u : Coord n → ℝ) (x : Coord n) : ℝ :=
  (∑ i, directional (fun z => ρ z*inv z i*directional u z i) x i)/ρ x

def dinv {m n} (a : Coord m → Fin m → ℝ) (b : Coord n → Fin n → ℝ) (x : D m n) : I m n → ℝ :=
  Sum.elim (a x.1) (b x.2)

def divP {m n} (ρ : Coord m → ℝ) (σ : Coord n → ℝ) (a : Coord m → Fin m → ℝ)
    (b : Coord n → Fin n → ℝ) (u : D m n → ℝ) (x : D m n) : ℝ :=
  (∑ i, partialP (fun z => (ρ z.1*σ z.2)*dinv a b z i * partialP u z i) x i)/(ρ x.1*σ x.2)

private theorem ext_const (p h j : ℝ → ℝ) (c : ℝ) :
    deriv (fun t => p t*c*h t*j t) 0 = c*deriv (fun t => p t*h t*j t) 0 := by
  have he : (fun t => p t*c*h t*j t) = fun t => c*(p t*h t*j t) := by funext t; ring
  rw [he,deriv_const_mul_field]

private theorem int_const (p h j : ℝ → ℝ) (c : ℝ) :
    deriv (fun t => c*p t*h t*j t) 0 = c*deriv (fun t => p t*h t*j t) 0 := by
  have he : (fun t => c*p t*h t*j t) = fun t => c*(p t*h t*j t) := by funext t; ring
  rw [he,deriv_const_mul_field]

theorem divergence_on_product {m n} (ρ : Coord m → ℝ) (σ : Coord n → ℝ)
    (a : Coord m → Fin m → ℝ) (b : Coord n → Fin n → ℝ)
    (u : D m n → ℝ) (x : D m n) (hρ : ρ x.1≠0) (hσ : σ x.2≠0) :
    divP ρ σ a b u x =
      divN ρ a (fun z => u (z,x.2)) x.1 + divN σ b (fun z => u (x.1,z)) x.2 := by
  let E := fun i : I m n => partialP (fun z => (ρ z.1*σ z.2)*dinv a b z i * partialP u z i) x i
  have hleft (i : Fin m) : E (.inl i) = σ x.2*directional
      (fun z => ρ z*a z i*directional (fun w => u (w,x.2)) z i) x.1 i := by
    exact ext_const (fun t => ρ (shift x.1 i t)) (fun t => a (shift x.1 i t) i)
      (fun t => directional (fun w => u (w,x.2)) (shift x.1 i t) i) (σ x.2)
  have hright (i : Fin n) : E (.inr i) = ρ x.1*directional
      (fun z => σ z*b z i*directional (fun w => u (x.1,w)) z i) x.2 i := by
    exact int_const (fun t => σ (shift x.2 i t)) (fun t => b (shift x.2 i t) i)
      (fun t => directional (fun w => u (x.1,w)) (shift x.2 i t) i) (ρ x.1)
  change (∑ i, E i)/(ρ x.1*σ x.2) = _
  simp only [Fintype.sum_sum_type,hleft,hright,← Finset.mul_sum,divN]
  field_simp

private theorem hom_flux (p h j : ℝ → ℝ) (c d : ℝ) :
    deriv (fun t => c*p t*(d*h t)*j t) 0 = (c*d)*deriv (fun t => p t*h t*j t) 0 := by
  have he : (fun t => c*p t*(d*h t)*j t) = fun t => c*d*(p t*h t*j t) := by funext t; ring
  rw [he,deriv_const_mul_field]

theorem divN_rescale {n} (ρ : Coord n → ℝ) (a : Coord n → Fin n → ℝ)
    (u : Coord n → ℝ) (x : Coord n) (c d : ℝ) (hc : c≠0) :
    divN (fun z => c*ρ z) (fun z i => d*a z i) u x = d*divN ρ a u x := by
  unfold divN
  have hi (i : Fin n) : directional (fun z => c*ρ z*(d*a z i)*directional u z i) x i =
      c*d*directional (fun z => ρ z*a z i*directional u z i) x i :=
    hom_flux _ _ _ c d
  simp only [hi,← Finset.mul_sum]
  by_cases hz : ρ x = 0
  · simp [hz]
  · field_simp

private theorem flux_times_const (p h j : ℝ → ℝ) (c : ℝ) :
    deriv (fun t => p t*h t*(j t*c)) 0 = deriv (fun t => p t*h t*j t) 0*c := by
  have he : (fun t => p t*h t*(j t*c)) = fun t => (p t*h t*j t)*c := by funext t; ring
  rw [he,deriv_mul_const_field]

theorem divN_mul_const {n} (ρ : Coord n → ℝ) (a : Coord n → Fin n → ℝ)
    (u : Coord n → ℝ) (x : Coord n) (c : ℝ) :
    divN ρ a (fun z => u z*c) x = divN ρ a u x*c := by
  have hu (z : Coord n) (i : Fin n) : directional (fun w => u w*c) z i = directional u z i*c :=
    deriv_mul_const_field c
  have hρ (i : Fin n) : directional (fun z => ρ z*a z i*(directional u z i*c)) x i =
      directional (fun z => ρ z*a z i*directional u z i) x i*c :=
    flux_times_const _ _ _ c
  simp only [divN,hu,hρ,← Finset.sum_mul]
  ring

def v4 (L : ℝ) (x : Coord 4) : ℝ := externalScale L x^4
def v7 (R : ℝ) (y : Coord 7) : ℝ := internalScale R y^7
def inv4 (L : ℝ) (x : Coord 4) (i : Fin 4) : ℝ := ClassicalSolution.adsI L x i i
def inv7 (R : ℝ) (y : Coord 7) (i : Fin 7) : ℝ := ClassicalSolution.sphereI R y i i

def wave11 (L R : ℝ) := divP (v4 L) (v7 R) (inv4 L) (inv7 R)
def wave4 (L : ℝ) := divN (v4 L) (inv4 L)
def lap7 (R : ℝ) := divN (v7 R) (inv7 R)

theorem geometric_wave_split (L R : ℝ) (u : X → ℝ) (x : X)
    (hL : L≠0) (hR : R≠0) (hz : x.1 0≠0) :
    wave11 L R u x = wave4 L (fun z => u (z,x.2)) x.1 + lap7 R (fun z => u (x.1,z)) x.2 :=
  divergence_on_product _ _ _ _ _ _ (pow_ne_zero _ (div_ne_zero hL hz))
    (pow_ne_zero _ (ClassicalSolution.internalScale_ne_zero _ hR _))

theorem lap7_radius (R : ℝ) (hR : R≠0) (Y : Coord 7 → ℝ) (y : Coord 7) :
    lap7 R Y y = R⁻¹^2*lap7 1 Y y := by
  have hB (z : Coord 7) : internalScale R z = R*internalScale 1 z := by
    unfold internalScale; ring
  have hv : v7 R = fun z => R^7*v7 1 z := by funext z; simp [v7,hB,mul_pow]
  have hi : inv7 R = fun z i => R⁻¹^2*inv7 1 z i := by
    funext z i; simp [inv7,ClassicalSolution.sphereI,hB,mul_pow,inv_pow,mul_comm]
  unfold lap7
  rw [hv,hi,divN_rescale _ _ _ _ _ _ (pow_ne_zero _ hR)]

/-- The spectral input is precisely the *geometric* unit-sphere LB equation
at y. Everything from the 11d differential operator to the shift in the
4d KG operator is calculated. No mixed-mode identification is made. -/
theorem KK_separated (L R : ℝ) (hL : L≠0) (hR : R≠0) (φ : Coord 4 → ℝ)
    (Y : Coord 7 → ℝ) (μ : ℝ) (x : X) (hz : x.1 0≠0) (hY : lap7 1 Y x.2 = -μ*Y x.2) :
    wave11 L R (fun z => φ z.1*Y z.2) x = (wave4 L φ x.1 - μ/R^2*φ x.1)*Y x.2 := by
  rw [geometric_wave_split L R _ x hL hR hz]
  have hA := divN_mul_const (v4 L) (inv4 L) φ x.1 (Y x.2)
  have hs : lap7 R (fun z => φ x.1*Y z) x.2 = lap7 R Y x.2*φ x.1 := by
    rw [show (fun z => φ x.1*Y z) = fun z => Y z*φ x.1 by funext z; ring]
    exact divN_mul_const (v7 R) (inv7 R) _ _ _
  change wave4 L (fun z => φ z*Y x.2) x.1 + lap7 R (fun z => φ x.1*Y z) x.2 = _
  rw [show wave4 L (fun z => φ z*Y x.2) x.1 = wave4 L φ x.1*Y x.2 from hA,hs,lap7_radius R hR,hY]
  field_simp; ring

theorem KK_probe_dictionary (L : ℝ) (hL : 0<L) (d : ℕ) (φ : Coord 4 → ℝ) (Y : Coord 7 → ℝ)
    (x : X) (hz : x.1 0≠0) (hY : lap7 1 Y x.2 = -ABJM.angularEigenvalue d*Y x.2) :
    wave11 L (2*L) (fun z => φ z.1*Y z.2) x =
      (wave4 L φ x.1 - ABJM.angularEigenvalue d/(2*L)^2*φ x.1)*Y x.2 ∧
    (3+(d:ℝ)/2)*((3+(d:ℝ)/2)-3) = L^2*(ABJM.angularEigenvalue d/(2*L)^2) := by
  obtain ⟨hm,hd⟩ := ABJM.unshifted_probe_mass L (2*L) hL rfl d
  exact ⟨KK_separated L (2*L) hL.ne' (by positivity) φ Y _ x hz hY,hd.trans hm.symm⟩

end AdS4CFT3.ProductWave
