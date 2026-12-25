import AdS4CFT3.ThermalHairPolarGlobalIncomingPlane
import AdS4CFT3.ThermalHairPolarSeedLinearNormalization

/-!
# Linearity of the canonical incoming boundary data across arbitrary apertures

Restrict separately constructed horizon packets to their common
interval before taking a linear combination. The stationary field,
two Einstein constraints, regular scalar and shift rows, metric
limits and both scalar BF coefficients then superpose on their
own physical definitions. This proves linearity of the *globally*
chosen, aperture-independent observation, not just of a formal
two-column ansatz supplied at one cutoff.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex Frequency FiniteTransfer
open scoped Topology

theorem seed_blend_stationary {R u : ℝ} (ru : R≤u) (a b : ℂ) (P Q : Seed R u)
    (s τ : ℝ→ℝ) (z : ℂ) (r : ℝ) :
    seedWave ru s τ z (P.blend a b Q) r=combo a b (seedWave ru s τ z P r) (seedWave ru s τ z Q r):=by
  have h:smoothAdvanced ru (Seed.blend a b P Q) r=advCombo a b (smoothAdvanced ru P r) (smoothAdvanced ru Q r):=rfl
  unfold seedWave;rw [h]
  exact stationary_combo r (s r) z (exp (z*(τ r:ℂ))) a b (smoothAdvanced ru P r) (smoothAdvanced ru Q r)

theorem exterior_superposition {R b k g γ lam : ℝ} {G : SlabChart R b} {d s Z φ p τ : ℝ→ℝ}
    {c₁ v₁ c₂ v₂ z : ℂ} {w y : ℝ→Cell} (a b' : ℂ)
    (W : ExteriorRegular k G g γ lam d s Z φ p τ c₁ v₁ z w)
    (Y : ExteriorRegular k G g γ lam d s Z φ p τ c₂ v₂ z y) :
    ExteriorRegular k G g γ lam d s Z φ p τ (a*c₁+b'*c₂) (a*v₁+b'*v₂) z (Flux.combine a b' w y) :=by
  obtain ⟨t,rt,tb,w₁,P,p,eq⟩:=W
  obtain ⟨v,rv,vb,w₂,Q,q,eq'⟩:=Y
  let u:=min t v
  have ru:R<u:=lt_min rt rv;have ut:u≤t:=min_le_left ..;have uv:u≤v:=min_le_right ..
  let A:=cutSeed ut P;let B:=cutSeed uv Q
  have j:SeedODE ru (restrictChart (ut.trans tb) G) d s k γ lam z c₁ v₁ A:=p.restrict ru ut
  have l:SeedODE ru (restrictChart (ut.trans tb) G) d s k γ lam z c₂ v₂ B:=q.restrict ru uv
  refine ⟨u,ru,ut.trans tb,w₁.combine w₂ a b',Seed.blend a b' A B,j.blend l a b',?_⟩
  intro r er
  have e:w r=seedWave ru.le s τ z A r:=(eq ⟨er.1,er.2.trans_le ut⟩).trans (restricted_stationary ru ut P s τ z (Ioo_subset_Icc_self er)).symm
  have f:y r=seedWave ru.le s τ z B r:=(eq' ⟨er.1,er.2.trans_le uv⟩).trans (restricted_stationary ru uv Q s τ z (Ioo_subset_Icc_self er)).symm
  change combo _ _ (w r) (y r)=_
  rw [e,f,seed_blend_stationary]

namespace StationaryHair
variable {R k d₀ p₀ p₁ l B₀ U₀ g γ lam : ℝ} {d s Z φ p τ : ℝ→ℝ}
variable (H : StationaryHair R k d₀ p₀ p₁ l B₀ U₀ g γ d s Z φ p τ)
include H

theorem physical_superposition {z C V c v : ℂ} {u w : Cell} (A : H.PhysicalReadings lam z C V u)
    (B : H.PhysicalReadings lam z c v w) (a b : ℂ) :
    H.PhysicalReadings lam z (a*C+b*c) (a*V+b*v) (combo a b u w) :=by
  obtain ⟨t,G,y,Y,M,X⟩:=A
  obtain ⟨s₀,J,y',Y',M',X'⟩:=B
  exact ⟨t,G,Flux.combine a b y y',exterior_superposition a b Y (regular_chart_transfer H.tip J G Y'),
    M.combine M' a b,X.combine X' a b⟩

theorem canonical_two_column_formula (F : GeometricRates d s Z φ p) (gp : 0≤γ) (lp : 0<lam)
    {z : ℂ} (hz : 0<z.re) (C V : ℂ) :
    H.globalReadings lam C V z=combo C V (H.globalReadings lam 1 0 z) (H.globalReadings lam 0 1 z) :=by
  have p:=(H.global_incoming_holomorphic F gp lp 1 0).2 z hz
  have q:=(H.global_incoming_holomorphic F gp lp 0 1).2 z hz
  have j:=H.physical_superposition p q C V
  simp only [mul_one,mul_zero,add_zero,zero_add] at j
  exact H.unique_boundary_readings lp hz.le (H.own_readings ⟨_,j⟩) j

end StationaryHair
#print axioms StationaryHair.canonical_two_column_formula
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
