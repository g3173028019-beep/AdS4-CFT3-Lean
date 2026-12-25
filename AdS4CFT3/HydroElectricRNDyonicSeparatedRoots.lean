import AdS4CFT3.HydroElectricRNDyonicLongitudinalTraces
/-!
# Noncoalescing polar eigenchannels at the generic RN chaos point

For a≠3/5 the horizon-active root c=3−a differs from the spectator
root e=4a. The spectator may have a finite response y even when the
active value A and source D vanish. The two-source Einstein/Maxwell
dictionary then reduces without using a square root of a vanishing
discriminant. The active determinant is shown explicitly; it is not
legitimate to drop the spectator simply because the horizon degeneracy
occurs in the other channel.
-/
noncomputable section
open Complex
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal.Separated

def coefficients (K ν c e A D y:ℂ):Readout where
  energyMetric:=K/(6*(c-e))*(c*A-e*y*D)
  energyElectric:=4*K*ν/(3*(c-e))*(A-y*D)
  densityMetric:=c*e/(8*ν*(c-e))*(y*D-A)
  densityElectric:=(c*y*D-e*A)/(c-e)

theorem electric_rows {K ν c e D:ℂ} (k:K≠0) (n:ν≠0) (r:c-e≠0) (d:D≠0) (a A y:ℂ):
    let R:=response a K ν c e (A/D) y
    let N:=coefficients K ν c e A D y
    R.energyMetric=N.energyMetric/D ∧ R.energyElectric=N.energyElectric/D ∧
    R.densityMetric=a/(2*ν*K)+N.densityMetric/D ∧ R.densityElectric=N.densityElectric/D:=by
  dsimp [response,coefficients]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp [k,n,r,d] <;> ring

/-- Here densityMetric is the Ward-calibrated numerator, with the
local a/(2νK) piece canceled by the lapse contact. -/
theorem common_minor {K ν c e:ℂ} (n:ν≠0) (r:c-e≠0) (A D y:ℂ):
    let N:=coefficients K ν c e A D y
    N.energyMetric*N.densityElectric-N.energyElectric*N.densityMetric=D*(K/6*A*y):=by
  dsimp [coefficients];field_simp [n,r];ring

def lab (K c e A D y UX b m:ℂ):ℂ × ℂ:=
  (b*(K/(6*(c-e))*(c*A-e*y*D))+m*UX*(K/6*A*y),
   b*D+m*UX*((c*y*D-e*A)/(c-e)))

def P (K c e y x b m:ℂ):ℂ:=K/6*(b*c/(c-e)+m*x*y)
def Q (K c e y b:ℂ):ℂ:= -K/6*b*e*y/(c-e)
def R (c e x m:ℂ):ℂ:= -m*x*e/(c-e)
def S (c e y x b m:ℂ):ℂ:=b+m*x*c*y/(c-e)

theorem source_matrix {c e:ℂ} (gap:c-e≠0) (K A D y x b m:ℂ):
    lab K c e A D y x b m=
      (P K c e y x b m*A+Q K c e y b*D,R c e x m*A+S c e y x b m*D):=by
  apply Prod.ext <;> dsimp [lab,P,Q,R,S] <;> field_simp [gap] <;> ring

theorem determinant {c e:ℂ} (gap:c-e≠0) (K y x b m:ℂ):
    P K c e y x b m*S c e y x b m-Q K c e y b*R c e x m=
      K*c/(6*(c-e))*(b+m*x*y)^2:=by
  unfold P Q R S;field_simp [gap];ring

theorem no_extra {c e K:ℂ} (gap:c-e≠0) (kn:K≠0) (cn:c≠0) (y x b m:ℂ):
    P K c e y x b m*S c e y x b m-Q K c e y b*R c e x m≠0 ↔ b+m*x*y≠0:=by
  rw [determinant gap]
  have non:K*c/(6*(c-e))≠0:=div_ne_zero (mul_ne_zero kn cn) (mul_ne_zero (by norm_num) gap)
  simp [non]

theorem exceptional {c e K:ℂ} (gap:c-e≠0) (kn:K≠0) (cn:c≠0) {y x b m:ℂ}
    (coef:x*y≠0):
    P K c e y x b m*S c e y x b m-Q K c e y b*R c e x m=0 ↔ m= -b/(x*y):=by
  rw [determinant gap]
  have non:K*c/(6*(c-e))≠0:=div_ne_zero (mul_ne_zero kn cn) (mul_ne_zero (by norm_num) gap)
  constructor
  · intro h;apply (eq_div_iff coef).mpr
    have z: b+m*x*y=0:=sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left non)
    linear_combination (norm:=ring) z
  · intro h;have e0:m*(x*y)= -b:=(eq_div_iff coef).mp h
    rw [show b+m*x*y=0 by linear_combination (norm:=ring) e0];ring

theorem purely_magnetic {c e K x y:ℂ} (gap:c-e≠0) (kn:K≠0) (cn:c≠0):
    P K c e y x 0 1*S c e y x 0 1-Q K c e y 0*R c e x 1≠0 ↔ x≠0 ∧ y≠0:=by
  rw [no_extra gap kn cn];simp

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal.Separated
