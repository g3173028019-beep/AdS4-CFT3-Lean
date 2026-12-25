import AdS4CFT3.MellinProtectedDerivativeUnits
import AdS4CFT3.MellinContactFlatPrincipalSymbols
/-!
# Matching the complete protected cT^(-7/3) action at k=1 and k=2

One measured bulk principal symbol and two measured CFT coefficients
are enough in this three-dimensional protected tensor basis. Neither
the derived vector nor a scalar anomalous dimension is fed into the
comparison. The k dependence is retained throughout the inversion.
-/
namespace AdS4CFT3.MellinProtectedDerivativeMatching
open Real
open MellinKOneFiniteContactFrame (Coeff mass gamma0 gamma2 gamma4)
open MellinProtectedDerivativeTreeFrame (short Dsix solution flatReduced)
open MellinProtectedDerivativeUnits (dUnit fromAmplitude absolute_top)
noncomputable section

inductive Level | one | two deriving DecidableEq
def k : Level→ℝ | .one=>1 | .two=>2
def shortObs : Level→ℝ
  | .one=>MellinProtectedDerivativeUnits.short1
  | .two=>MellinProtectedDerivativeUnits.short2
def massObs : Level→ℝ
  | .one=>MellinProtectedDerivativeUnits.mass1
  | .two=>MellinProtectedDerivativeUnits.mass2

theorem k_positive (r:Level):0<k r:=by cases r <;> norm_num [k]
theorem dpos (r:Level):0<dUnit (k r):=by unfold dUnit;positivity [k_positive r]

theorem sources (r:Level):
    shortObs r=(-131072/9)*dUnit (k r) ∧
    massObs r=(-8/9)*π^4*dUnit (k r):=by
  cases r with
  | one=>exact ⟨MellinProtectedDerivativeUnits.sphere_short_rows.1,
    MellinProtectedDerivativeUnits.sphere_mass_rows.1⟩
  | two=>exact ⟨MellinProtectedDerivativeUnits.sphere_short_rows.2,
    MellinProtectedDerivativeUnits.sphere_mass_rows.2⟩

structure Observations (r:Level) (a:Coeff):Prop where
  degree:a.b8=0
  bulk:(a.b7:ℝ)*dUnit (k r)=fromAmplitude (k r)
  boundaryShort:(short a:ℝ)*dUnit (k r)=shortObs r
  boundarySphere:(mass a:ℝ)*π^4*dUnit (k r)=massObs r

theorem reduced (r:Level) (a:Coeff):Observations r a ↔ Dsix a:=by
  have D:dUnit (k r)≠0:=(dpos r).ne'
  have P:π^4≠0:=pow_ne_zero _ pi_ne_zero
  constructor
  · intro h
    rcases h with ⟨d,b,sh,sph⟩
    rw [absolute_top _ (k_positive r)] at b
    rw [(sources r).1] at sh
    rw [(sources r).2] at sph
    refine ⟨d,?_,?_,?_⟩
    · rw [MellinProtectedDerivativeTreeFrame.flat_value]
      exact_mod_cast mul_right_cancel₀ D b
    · exact_mod_cast mul_right_cancel₀ D sh
    · exact_mod_cast mul_right_cancel₀ P (mul_right_cancel₀ D sph)
  · rintro ⟨d,b,s,m⟩
    refine ⟨d,?_,?_,?_⟩
    · rw [b,MellinProtectedDerivativeTreeFrame.flat_value,absolute_top _ (k_positive r)]
      norm_num
    · rw [s,(sources r).1]
      norm_num
    · rw [m,(sources r).2]
      norm_num

theorem complete (r:Level) (a:Coeff):Observations r a ↔ a=solution:=by
  rw [reduced]
  exact ⟨MellinProtectedDerivativeTreeFrame.unique a,
    fun h=>h.symm ▸ MellinProtectedDerivativeTreeFrame.solved⟩

/-- Once the third direction has been fixed by a flat scattering
measurement, it suffices to test the independent short and mixed-mass
samples. All lower-observable predictions can be carried to either
physical ABJM theory without transferring its Euler/Fermi-gas inputs. -/
theorem finite_radius_spectrum (r:Level) (a:Coeff) (h:Observations r a):
    (gamma0 a:ℝ)*dUnit (k r)=(1433600/3)*dUnit (k r) ∧
    (gamma2 a:ℝ)*dUnit (k r)=43524096*dUnit (k r) ∧ gamma4 a=0:=by
  have V:=MellinProtectedDerivativeTreeFrame.predicted_spins a ((reduced r a).1 h)
  rw [V.1,V.2.1,V.2.2]
  norm_num

theorem same_reduced (a b:Coeff) (ha:Observations .one a) (hb:Observations .two b):a=b:=
  ((complete _ _).1 ha).trans ((complete _ _).1 hb).symm

/-- This comparison fixes the principal symbol for all nonexceptional
complex kinematics, not just one point on a Mellin trajectory. -/
theorem bulk_shape {s t:ℂ} (regular:t*(s+t)≠0):
    MellinContactFlatPrincipalSymbols.leading .seven s t/
        MellinContactFlatPrincipalSymbols.leading .four s t =
      s*t*(-(s+t)):=MellinContactFlatPrincipalSymbols.ratio regular
#print axioms complete
#print axioms finite_radius_spectrum
end
end AdS4CFT3.MellinProtectedDerivativeMatching
