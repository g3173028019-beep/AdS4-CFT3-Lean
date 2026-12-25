import AdS4CFT3.D4FluxAmbientExplicitNullHelicitySeeds
import AdS4CFT3.D4FluxActualThreeFormFreundRubinMass

/-! # Genuine independent modes at the equal-mass pseudoscalar levels

The two parity-odd towers have equal mass when the light level is
six higher than the heavy level. Previously this collision was
derived numerically from the spectral labels. Here both angular
modes are true nonzero sphere-form constructions; their curl
eigenvalues are opposite and distinct and hence they are independent.
The common eigenvalue of the genuine separated 11d form mass
operator has at least this two-dimensional subspace and neither
component is removed by angular exact-form gauge transformations. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualThreeFormMassCollision
set_option maxRecDepth 2500
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxAmbientFormOscillator (exterior)
open D4FluxAmbientExplicitNullHelicitySeeds (seed seed_four seed_W seed_C seed_star seed_ne)
open D4FluxAmbientNullFourFormWave (wave wave_closed wave_nonzero wave_helicity)
open D4FluxActualSphericalThreeFormCurl (coneThree helicity frequency dimensionlessMass nonzero_three)
open D4FluxActualThreeFormFreundRubinMass (curl massOperator eigen physical_mass physical_not_exact)

def mode (n:ℕ) (heavy:Bool):Form:=coneThree (wave n (seed heavy))
theorem mode_ne (n:ℕ) (heavy:Bool):mode n heavy≠0:=
  nonzero_three (wave_closed n _ (seed_four heavy) (seed_W heavy) (seed_C heavy))
    (wave_nonzero n (seed_ne heavy))
theorem mode_curl (n:ℕ) (heavy:Bool):
    curl (mode n heavy)=frequency n heavy • mode n heavy:=
  eigen (wave_closed n _ (seed_four heavy) (seed_W heavy) (seed_C heavy)) heavy
    (wave_helicity n _ heavy (seed_star heavy))
theorem mode_mass (n:ℕ) (heavy:Bool):
    massOperator (mode n heavy)=(dimensionlessMass n heavy:ℂ) • mode n heavy:=
  physical_mass (wave_closed n _ (seed_four heavy) (seed_W heavy) (seed_C heavy)) heavy
    (wave_helicity n _ heavy (seed_star heavy))
theorem mode_gauge (n:ℕ) (heavy:Bool):
    mode n heavy∉LinearMap.range (exterior actual):=
  physical_not_exact (wave_closed n _ (seed_four heavy) (seed_W heavy) (seed_C heavy))
    (wave_nonzero n (seed_ne heavy)) heavy (wave_helicity n _ heavy (seed_star heavy))
theorem mass_match (q:ℕ):dimensionlessMass (q+6) false=dimensionlessMass q true:=by
  simp [dimensionlessMass];push_cast;ring
theorem curl_gap (q:ℕ):frequency (q+6) false≠frequency q true:=by
  intro H
  have E:=congrArg Complex.re H
  simp [frequency,helicity] at E
  push_cast at E
  linarith [Nat.cast_nonneg (α:=ℝ) q]

def collision (q:ℕ):(ℂ × ℂ) →ₗ[ℂ] Form where
  toFun c:=c.1 • mode (q+6) false+c.2 • mode q true
  map_add' x y:=by simp only [Prod.fst_add,Prod.snd_add,add_smul];abel
  map_smul' r x:=by simp [smul_add,smul_smul]
theorem collision_mass (q:ℕ) (c:ℂ × ℂ):
    massOperator (collision q c)=(dimensionlessMass q true:ℂ) • collision q c:=by
  change massOperator (c.1 • mode (q+6) false+c.2 • mode q true)=_
  rw [map_add,map_smul,map_smul,mode_mass,mode_mass,mass_match]
  simp [collision,smul_add,smul_smul,mul_comm]
theorem collision_inj (q:ℕ):Function.Injective (collision q):=by
  have ker : ∀c:ℂ × ℂ,collision q c=0→c=0:=by
    rintro ⟨a,b⟩ E
    change a • mode (q+6) false+b • mode q true=0 at E
    have H:=congrArg curl E
    rw [map_add,map_smul,map_smul,mode_curl,mode_curl,map_zero] at H
    have D:=congrArg (fun x:Form=>frequency (q+6) false • x) E
    simp only [smul_add,smul_zero] at D
    have W:(b*(frequency q true-frequency (q+6) false)) • mode q true=0:=by
      calc
        _=(a • (frequency (q+6) false • mode (q+6) false)+
              b • (frequency q true • mode q true))-
            (frequency (q+6) false • a • mode (q+6) false+
              frequency (q+6) false • b • mode q true):=by
            simp only [smul_smul,add_sub_add_comm,←sub_smul]
            rw [mul_comm a (frequency (q+6) false),sub_self,zero_smul,zero_add]
            congr 1
            ring
        _=0:=by rw [H,D,sub_self]
    have B:b=0:=(mul_eq_zero.mp ((smul_eq_zero.mp W).resolve_right (mode_ne q true))).resolve_right
      (sub_ne_zero.mpr (Ne.symm (curl_gap q)))
    rw [B,zero_smul,add_zero] at E
    have A0:a=0:=(smul_eq_zero.mp E).resolve_right (mode_ne (q+6) false)
    exact Prod.ext A0 B
  intro x y h
  have E:collision q (x-y)=0:=by rw [map_sub,h,sub_self]
  exact sub_eq_zero.mp (ker _ E)
theorem true_collision_rank (q:ℕ):Module.finrank ℂ (LinearMap.range (collision q))=2:=by
  rw [LinearMap.finrank_range_of_inj (collision_inj q),Module.finrank_prod]
  simp
end AdS4CFT3.D4FluxActualThreeFormMassCollision
#print axioms AdS4CFT3.D4FluxActualThreeFormMassCollision.true_collision_rank
#print axioms AdS4CFT3.D4FluxActualThreeFormMassCollision.collision_mass
