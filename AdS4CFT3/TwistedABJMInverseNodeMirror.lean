import AdS4CFT3.TwistedABJMCyclicOnShellHandle
/-! # Actual reciprocal mirror exchanges the two gauge nodes
Inverting all four fugacities and the oriented edge ratio leaves the
genuine four-chiral scattering factor unchanged when ∏Y=1. A common
scale sc with sc^k=τ then exchanges the lower and upper *on-shell*
Bethe equations at τ⁻¹. This preserves torus and chiral regularity
and the separate Weyl-distinct conditions. It is a true symmetry
between paired deformations t and −t, not an arbitrary row swap. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Complex
variable {J:Type*}[Fintype J]
def invertFlavor (Y:Flavors):Flavors:=fun a=>(Y a)⁻¹

theorem inverse_edge_numerator (Y:Flavors)(nz:∀a,Y a≠0){r:ℂ}(R:r≠0):
    numerator (invertFlavor Y) r⁻¹=numerator Y r/(Y 2*Y 3*r^2):=by
  unfold numerator invertFlavor
  field_simp [nz 2,nz 3,R] <;>ring
theorem inverse_edge_denominator (Y:Flavors)(nz:∀a,Y a≠0){r:ℂ}(R:r≠0):
    denominator (invertFlavor Y) r⁻¹=denominator Y r/(Y 0*Y 1*r^2):=by
  unfold denominator invertFlavor
  field_simp [nz 0,nz 1,R] <;>ring
theorem inverse_edge_regular_iff (Y:Flavors)(nz:∀a,Y a≠0){r:ℂ}(R:r≠0):
    regular (invertFlavor Y) r⁻¹↔regular Y r:=by
  unfold regular
  rw [inverse_edge_numerator Y nz R,inverse_edge_denominator Y nz R]
  exact ⟨fun h=>⟨left_ne_zero_of_mul (by simpa only [div_eq_mul_inv] using h.1),
    left_ne_zero_of_mul (by simpa only [div_eq_mul_inv] using h.2)⟩,
    fun h=>⟨div_ne_zero h.1 (mul_ne_zero (mul_ne_zero (nz 2) (nz 3)) (pow_ne_zero _ R)),
      div_ne_zero h.2 (mul_ne_zero (mul_ne_zero (nz 0) (nz 1)) (pow_ne_zero _ R))⟩⟩

theorem inverse_edge_exact_matter (Y:Flavors)(nz:∀a,Y a≠0)(S:Y 0*Y 1*Y 2*Y 3=1)
    {r:ℂ}(R:r≠0)(rg:regular Y r):
    matter (invertFlavor Y) r⁻¹=matter Y r:=by
  unfold matter
  rw [inverse_edge_numerator Y nz R,inverse_edge_denominator Y nz R]
  unfold invertFlavor
  have E:(Y 2*Y 3)⁻¹=Y 0*Y 1:=by
    apply mul_left_cancel₀ (mul_ne_zero (nz 2) (nz 3))
    rw [mul_inv_cancel₀ (mul_ne_zero (nz 2) (nz 3))]
    linear_combination -S
  calc
    _=(Y 2*Y 3)⁻¹*(numerator Y r/denominator Y r):=by
      field_simp [nz 0,nz 1,nz 2,nz 3,R,rg.2] <;>ring
    _=_:=by rw [E]

def mirrorLow (sc:ℂ)(y:J→ℂ):J→ℂ:=fun i=>sc*y i
def mirrorHigh (sc:ℂ)(x:J→ℂ):J→ℂ:=fun i=>sc*x i
theorem mirror_ratio {sc:ℂ}(L:sc≠0)(x y:J→ℂ)(i j:J):
    mirrorHigh sc x i/mirrorLow sc y j=(y j/x i)⁻¹:=by
  unfold mirrorHigh mirrorLow
  rw [mul_div_mul_left _ _ L,inv_div]

theorem mirror_original_regularity (Y:Flavors)(nz:∀a,Y a≠0){sc:ℂ}(L:sc≠0)
    (x y:J→ℂ)(Rg:configurationRegular Y x y):
    configurationRegular (invertFlavor Y) (mirrorLow sc y) (mirrorHigh sc x):=by
  refine ⟨fun i=>mul_ne_zero L (Rg.2.1 i),fun j=>mul_ne_zero L (Rg.1 j),?_⟩
  intro i j
  rw [mirror_ratio L]
  exact (inverse_edge_regular_iff Y nz (div_ne_zero (Rg.2.1 i) (Rg.1 j))).mpr (Rg.2.2 j i)

theorem mirror_original_rows (Y:Flavors)(nz:∀a,Y a≠0)(F:Y 0*Y 1*Y 2*Y 3=1)
    {τ sc:ℂ}(T:τ≠0)(L:sc≠0)(k:ℕ)(P:sc^k=τ)(x y:J→ℂ)
    (S:solutions k τ Y x y)(Rg:configurationRegular Y x y):
    solutions k τ⁻¹ (invertFlavor Y) (mirrorLow sc y) (mirrorHigh sc x):=by
  have M(i j:J):matter (invertFlavor Y) (mirrorHigh sc x j/mirrorLow sc y i)=matter Y (y i/x j):=by
    rw [mirror_ratio L]
    exact inverse_edge_exact_matter Y nz F (div_ne_zero (Rg.2.1 i) (Rg.1 j)) (Rg.2.2 j i)
  constructor
  · intro i
    unfold lowRow
    simp_rw [M,mirrorLow,mul_pow,P]
    simpa only [highRow,mul_assoc] using S.2 i
  · intro j
    unfold highRow
    simp_rw [M,mirrorHigh,mul_pow,P]
    rw [mul_assoc τ (x j^k) _,←mul_assoc τ⁻¹ τ _,inv_mul_cancel₀ T,one_mul]
    exact S.1 j

theorem mirror_weyl_distinct {sc:ℂ}(L:sc≠0)(x y:J→ℂ)(X:Function.Injective x)(Y:Function.Injective y):
    Function.Injective (mirrorLow sc y)∧Function.Injective (mirrorHigh sc x):=by
  exact ⟨fun i j E=>Y (mul_left_cancel₀ L E),fun i j E=>X (mul_left_cancel₀ L E)⟩

#print axioms inverse_edge_exact_matter
#print axioms mirror_original_rows
end AdS4CFT3.Twisted.CyclicSector

