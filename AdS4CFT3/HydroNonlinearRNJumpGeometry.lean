import AdS4CFT3.HydroNonlinearRNIdealWard

/-!
# Rankine–Hugoniot geometry of a finite conformal plasma compression

In the front rest frame, the strain parameter x is the squared spatial
proper velocity, x=sinh²(y). Across a stationary planar discontinuity
the normal energy, momentum and charge fluxes match. Squaring the
future-oriented energy flux removes a square root; a separate lemma
restores its sign. Nothing in this calculation prescribes a viscous
microscopic shock thickness.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 490000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal

def frontStress (p x : ℝ) := p*(1+3*x)
def energyFluxSq (p x : ℝ) := 9*p^2*x*(1+x)
def carrierFluxSq (n x : ℝ) := n^2*x
def speedSq (x : ℝ) := x/(1+x)

theorem physical_front_flux (p n y : ℝ) :
    stressLab p y=frontStress p (Real.sinh y^2) ∧
    momentumLab p y^2=energyFluxSq p (Real.sinh y^2) ∧
    currentLab n y^2=carrierFluxSq n (Real.sinh y^2) := by
  unfold stressLab frontStress momentumLab energyFluxSq currentLab carrierFluxSq
  refine ⟨by ring,?_,by ring⟩
  rw [mul_pow,mul_pow,Real.cosh_sq]; ring

theorem restore_flux_sign {u v : ℝ} (p : 0≤u) (q : 0≤v) (s : u^2=v^2) : u=v := by
  nlinarith only [s,sq_nonneg (u-v),mul_nonneg p q,p,q]

def leftStrain (z : ℝ) := (2*z+1)/3
def rightStrain (z : ℝ) := (z+2)/(3*z)
def densityRatioSq (z : ℝ) := z*(2*z+1)/(z+2)

theorem stress_jump {z : ℝ} (zp : 0<z) (p : ℝ) :
    frontStress p (leftStrain z)=frontStress (z*p) (rightStrain z) ∧
    energyFluxSq p (leftStrain z)=energyFluxSq (z*p) (rightStrain z) := by
  unfold frontStress energyFluxSq leftStrain rightStrain
  constructor <;> field_simp [zp.ne'] <;> ring

/-- Conversely, the two geometrical jump conditions uniquely determine
both flow speeds as soon as the pressure contrast is nontrivial. -/
theorem strains_forced {z x y : ℝ} (zp : 0<z) (contrast : z≠1)
    (h : 1+3*x=z*(1+3*y)) (e : x*(1+x)=z^2*y*(1+y)) :
    x=leftStrain z ∧ y=rightStrain z := by
  have X:x=z*y+(z-1)/3 := by linarith [h]
  rw [X] at e
  have eq:(z-1)*(3*z*y-(z+2))=0 := by linear_combination (norm:=ring) -9*e
  have g:3*z*y=z+2 := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr contrast))
  have Y:y=rightStrain z := by unfold rightStrain; field_simp [zp.ne']; linarith [g]
  refine ⟨?_,Y⟩; rw [X,Y]; unfold leftStrain rightStrain; field_simp [zp.ne']; ring

theorem causal_speeds {z : ℝ} (p : 1<z) :
    0<speedSq (rightStrain z) ∧ speedSq (rightStrain z)<1/2 ∧
    1/2<speedSq (leftStrain z) ∧ speedSq (leftStrain z)<1 := by
  have zp:0<z := zero_lt_one.trans p
  have l:1<leftStrain z := by unfold leftStrain; linarith
  have r:0<rightStrain z := by unfold rightStrain; positivity
  have t:rightStrain z<1 := by unfold rightStrain; rw [div_lt_one (by positivity)]; linarith
  unfold speedSq
  refine ⟨by positivity,?_,?_,?_⟩
  · apply (div_lt_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<2)).mpr; linarith
  · apply (div_lt_div_iff₀ (by norm_num : (0:ℝ)<2) (by linarith : 0<1+leftStrain z)).mpr; linarith
  · rw [div_lt_one (by linarith : 0<1+leftStrain z)]; linarith

theorem sonic_product {z : ℝ} (zp : 0<z) :
    speedSq (leftStrain z)*speedSq (rightStrain z)=1/4 := by
  unfold speedSq leftStrain rightStrain
  have a:0<3*z := by positivity
  have b:0<1+(z+2)/(3*z) := by positivity
  have c:0<1+(2*z+1)/3 := by positivity
  field_simp [zp.ne',a.ne',b.ne',c.ne']; ring

theorem conserved_carriers {z n N : ℝ} (zp : 0<z) :
    carrierFluxSq n (leftStrain z)=carrierFluxSq N (rightStrain z) ↔
    N^2=densityRatioSq z*n^2 := by
  unfold carrierFluxSq leftStrain rightStrain densityRatioSq
  have p:z+2≠0 := by positivity
  constructor <;> intro e <;> field_simp [zp.ne',p] at e ⊢
  · linear_combination (norm:=ring) -e
  · linear_combination (norm:=ring) -e

/-- A convenient dimensionless composition invariant is n⁶/p⁴.
The following ratio depends only on the pressure jump, not the
upstream horizon radius or charge. -/
def compositionLoss (z : ℝ) := (2*z+1)^3/(z*(z+2)^3)

theorem weak_compression_identity {z : ℝ} (zp : 0<z) :
    1-compositionLoss z=(z-1)^3*(z+1)/(z*(z+2)^3) := by
  unfold compositionLoss; field_simp [zp.ne',show z+2≠0 by positivity]; ring

theorem composition_bounds {z : ℝ} (p : 1<z) : 0<compositionLoss z ∧ compositionLoss z<1 := by
  have zp:0<z := zero_lt_one.trans p
  refine ⟨by unfold compositionLoss; positivity,?_⟩
  have h:=weak_compression_identity zp
  have w:0<(z-1)^3*(z+1)/(z*(z+2)^3) := by have :=sub_pos.mpr p; positivity
  linarith

theorem composition_jump {z p n N : ℝ} (zp : 0<z) (pp : 0<p)
    (h : carrierFluxSq n (leftStrain z)=carrierFluxSq N (rightStrain z)) :
    N^6/(z*p)^4=(n^6/p^4)*compositionLoss z := by
  obtain E:=(conserved_carriers zp).mp h
  rw [show N^6=(N^2)^3 by ring,E]
  unfold densityRatioSq compositionLoss
  field_simp [pp.ne',zp.ne',show z+2≠0 by positivity]

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal
