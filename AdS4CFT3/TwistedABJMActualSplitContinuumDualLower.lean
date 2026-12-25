import AdS4CFT3.TwistedABJMActualSplitUncenteredContinuumMinimax
/-! # Actual strict-angle continuum dual lower certificate

The physically trimmed Euler voltage retains the full radial chemical
price up to the exact factor (1-ε). Its only additive penalty is the
untrimmed true profile square density, with known compact-support
integral. This cellwise inequality applies to arbitrary nonnegative
mass divided by interval width; it does not assume that the limiting
empirical measure has an already constructed density.
-/
noncomputable section
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Real MeasureTheory
open AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges
open AdS4CFT3.Twisted.FlavorCertificate

def actualSplitContinuumDualPrice (D:Charges)(k:ℝ):ℝ:=
  Real.sqrt k*price D/(2*Real.pi)

def actualSplitContinuumDualPenalty (D:Charges)(k t:ℝ):ℝ:=
  bethePoly D (actualSplitUncenteredVoltage D k t)/(2*Real.pi)*
    (actualSplitUncenteredRho D k t)^2

theorem actual_split_continuum_vacuum_identity{D:Charges}(H:D.positive)(Bal:D.sum=2*Real.pi)
    {k:ℝ}(K:0<k)(t:ℝ):
    actualSplitContinuumLocal D k t (actualSplitUncenteredRho D k t) (actualSplitUncenteredVoltage D k t)=
      actualSplitContinuumDualPrice D k*actualSplitUncenteredRho D k t-
        actualSplitContinuumDualPenalty D k t:=by
  let κ:=Real.sqrt k
  let u:=-κ*t
  let r:=rho D (price D) u
  let v:=phase D (price D) u
  have Q:=Real.sq_sqrt K.le
  have E: r*(u*v+2*bethePoly D v*r-price D)=0:=by
    rw [physical_poly Bal]
    exact (site_kkt H (price_pos H) u).vacuum
  unfold actualSplitContinuumLocal actualSplitContinuumDualPrice actualSplitContinuumDualPenalty
    actualSplitUncenteredRho actualSplitUncenteredVoltage
  change ((κ*r)^2*bethePoly D v-k*t*(κ*r)*v)/(2*Real.pi)=
    κ*price D/(2*Real.pi)*(κ*r)-bethePoly D v/(2*Real.pi)*(κ*r)^2
  have E':r*((-κ*t)*v+2*bethePoly D v*r-price D)=0:=E
  have Q':κ^2=k:=Q
  rw [←Q']
  field_simp [Real.pi_ne_zero]
  linear_combination κ^2*E'

theorem actual_split_continuum_penalty_integrable{D:Charges}(H:D.positive)(O:D.ordered)(Bal:D.sum=2*Real.pi)
    {k:ℝ}(K:0<k):
    Integrable (actualSplitContinuumDualPenalty D k):=by
  have I:=actual_split_uncentered_profile_integrable H O Bal K
  have M:Integrable (fun t=>actualSplitContinuumDualPrice D k*actualSplitUncenteredRho D k t):=
    (actual_split_uncentered_rho_integrable H O K).const_mul _
  convert M.sub I using 1
  funext t
  change actualSplitContinuumDualPenalty D k t=actualSplitContinuumDualPrice D k*actualSplitUncenteredRho D k t-actualSplitContinuumLocal D k t (actualSplitUncenteredRho D k t) (actualSplitUncenteredVoltage D k t)
  have E:=actual_split_continuum_vacuum_identity H Bal K t
  linarith

theorem actual_split_continuum_penalty_mass{D:Charges}(H:D.positive)(O:D.ordered)(Bal:D.sum=2*Real.pi)
    {k:ℝ}(K:0<k):
    (∫t:ℝ,actualSplitContinuumDualPenalty D k t)=Real.sqrt (2*k*D.prod)/(6*Real.pi):=by
  have I:=actual_split_uncentered_profile_integrable H O Bal K
  have M:Integrable (fun t=>actualSplitContinuumDualPrice D k*actualSplitUncenteredRho D k t):=
    (actual_split_uncentered_rho_integrable H O K).const_mul _
  have E:(actualSplitContinuumDualPenalty D k)=
      (fun t=>actualSplitContinuumDualPrice D k*actualSplitUncenteredRho D k t-
        actualSplitContinuumLocal D k t (actualSplitUncenteredRho D k t) (actualSplitUncenteredVoltage D k t)):=by
    funext t
    have Q:=actual_split_continuum_vacuum_identity H Bal K t
    linarith
  rw [E,integral_sub M I,integral_const_mul,actual_split_uncentered_rho_mass H O K,mul_one]
  change actualSplitContinuumDualPrice D k-
    actualSplitPhysicalContinuumValue D k (actualSplitUncenteredRho D k) (actualSplitUncenteredVoltage D k)=_
  rw [actual_split_uncentered_profile_value H O Bal K]
  have Q:Real.sqrt (2*k*D.prod)=Real.sqrt k*price D:=by
    unfold price
    rw [show 2*k*D.prod=k*(2*D.prod) by ring,Real.sqrt_mul K.le]
  rw [Q]
  unfold actualSplitContinuumDualPrice
  ring

theorem actual_split_continuum_trim_poly_lower{D:Charges}(H:D.positive)(O:D.ordered)
    (Bal:D.sum=2*Real.pi){ε:ℝ}(E:ε∈Icc 0 1)(v:ℝ):
    (1-ε)*bethePoly D v≤bethePoly D ((1-ε)*v):=by
  have P0:0≤bethePoly D 0:=actual_split_bethe_poly_nonneg H O Bal
    ⟨by linarith [H.2.2.1],H.1.le⟩
  have S:0≤D.sum:=by unfold Charges.sum;rcases H with ⟨a,b,c,d⟩;positivity
  have Q:bethePoly D ((1-ε)*v)-(1-ε)*bethePoly D v=
      ε*bethePoly D 0+D.sum/2*ε*(1-ε)*v^2:=by
    simp only [bethe_quadratic D Bal]
    ring
  linarith [mul_nonneg E.1 P0,mul_nonneg (mul_nonneg (mul_nonneg (show 0≤D.sum/2 by positivity) E.1)
    (sub_nonneg.mpr E.2)) (sq_nonneg v)]

theorem actual_split_continuum_trim_dual_lower{D:Charges}(H:D.positive)(O:D.ordered)
    (Bal:D.sum=2*Real.pi){k:ℝ}(K:0<k){ε:ℝ}(E:ε∈Icc 0 1)(t r:ℝ)(R:0≤r):
    (1-ε)*(actualSplitContinuumDualPrice D k*r-actualSplitContinuumDualPenalty D k t)≤
      actualSplitContinuumLocal D k t r ((1-ε)*actualSplitUncenteredVoltage D k t):=by
  let v:=actualSplitUncenteredVoltage D k t
  let s:=actualSplitUncenteredRho D k t
  have F:=actual_split_uncentered_local_radial_floor H O Bal K t r R
  have Q:=actual_split_continuum_vacuum_identity H Bal K t
  change actualSplitContinuumLocal D k t s v+actualSplitContinuumDualPrice D k*(r-s)≤_ at F
  have L:actualSplitContinuumDualPrice D k*r-actualSplitContinuumDualPenalty D k t≤
      actualSplitContinuumLocal D k t r v:=by
    rw [Q] at F
    linarith
  refine (mul_le_mul_of_nonneg_left L (sub_nonneg.mpr E.2)).trans ?_
  have P:=mul_le_mul_of_nonneg_left (actual_split_continuum_trim_poly_lower H O Bal E v) (sq_nonneg r)
  unfold actualSplitContinuumLocal
  have U:0<2*Real.pi:=by positivity
  apply (le_div_iff₀ U).mpr
  rw [show (1-ε)*((r^2*bethePoly D v-k*t*r*v)/(2*Real.pi))*(2*Real.pi)=
    (1-ε)*(r^2*bethePoly D v-k*t*r*v) by field_simp [Real.pi_ne_zero]]
  linarith [P]

#print axioms actual_split_continuum_penalty_mass
#print axioms actual_split_continuum_trim_dual_lower
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
