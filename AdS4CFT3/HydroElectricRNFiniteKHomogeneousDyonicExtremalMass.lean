import AdS4CFT3.HydroElectricRNFiniteKHomogeneousDyonicThermodynamicHorizon
/-!
# Exact planar dyonic extremal mass bound and horizon degeneracy

At fixed nonzero electromagnetic charge magnitude,
the unique extremal inverse radius r satisfies a_eff r⁴=3.
The mass as a function of any genuine horizon position
has an explicit positive quadratic gap relative to the
extremal branch. This proves the sharp extremality mass
bound, characterizes equality, and separates the first-
and second-order normal horizon deformations.
-/
noncomputable section
open Filter Set
open scoped Topology
set_option maxHeartbeats 250000
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousThermodynamic

lemma exact_extremal_mass_gap {A q p r H:ℝ} (rP:0<r) (HP:0<H)
    (E:effCharge A q p*r^4=3):
    massAtHorizon A q p H-massAtHorizon A q p r=
      (H-r)^2*(3*H^2+2*H*r+r^2)/(H^3*r^4):=by
  have er:r≠0:=rP.ne'
  have hr:H≠0:=HP.ne'
  have a:effCharge A q p=3/r^4:=(eq_div_iff (pow_ne_zero 4 er)).mpr E
  unfold massAtHorizon
  rw [a]
  field_simp [er,hr]
  ring

theorem exact_extremality_bound {A q p r H:ℝ} (rP:0<r) (HP:0<H)
    (E:effCharge A q p*r^4=3):
    massAtHorizon A q p r ≤ massAtHorizon A q p H∧
      (massAtHorizon A q p H=massAtHorizon A q p r ↔ H=r):=by
  have D:=exact_extremal_mass_gap rP HP E
  have PP:0<3*H^2+2*H*r+r^2:=by positivity
  have DD:0<H^3*r^4:=by positivity
  have N:0≤(H-r)^2*(3*H^2+2*H*r+r^2)/(H^3*r^4):=by positivity
  refine ⟨sub_nonneg.mp (by rw [D];exact N),?_⟩
  constructor
  · intro M
    rw [M,sub_self] at D
    by_contra h
    have P:0<(H-r)^2*(3*H^2+2*H*r+r^2)/(H^3*r^4):=
      div_pos (mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) PP) DD
    exact P.ne' D.symm
  · intro h;rw [h]

theorem exact_extremal_temperature {A q p r:ℝ} (rP:0<r)
    (E:effCharge A q p*r^4=3) (τ:ℝ):
    horizonTemperature A q p r τ=0:=by
  have er:r≠0:=rP.ne'
  have a:effCharge A q p=3/r^4:=(eq_div_iff (pow_ne_zero 4 er)).mpr E
  unfold horizonTemperature
  rw [a]
  field_simp [er]
  ring

theorem exact_extremal_first_horizon_derivative {A q p r:ℝ} (rP:0<r)
    (E:effCharge A q p*r^4=3):
    HasDerivAt (massAtHorizon A q p) 0 r:=by
  have X:HasDerivAt id 1 r:=hasDerivAt_id r
  have I:=X.inv rP.ne'
  have V:HasDerivAt (massAtHorizon A q p) (3*r⁻¹^2*(-1/r^2)+effCharge A q p) r:=by
    apply ((I.fun_pow 3).fun_add (X.const_mul (effCharge A q p))).congr_deriv
    simp only [id_eq,Pi.inv_apply]
    ring
  apply V.congr_deriv
  rw [(eq_div_iff (pow_ne_zero 4 rP.ne')).mpr E]
  field_simp [rP.ne']
  ring

/-- The coefficient of the quadratic mass gap follows from
the positive exact factorization, and is 6/r⁵. No assumption
of a twice differentiable inverse map at extremality. -/
theorem exact_extremal_quadratic_mass_limit {A q p r:ℝ} (rP:0<r)
    (E:effCharge A q p*r^4=3):
    Filter.Tendsto (fun H:ℝ=>(massAtHorizon A q p H-massAtHorizon A q p r)/(H-r)^2)
      (nhdsWithin r {r}ᶜ) (nhds (6/r^5)):=by
  have C:ContinuousAt (fun H:ℝ=>(3*H^2+2*H*r+r^2)/(H^3*r^4)) r:=by
    fun_prop (disch:= positivity)
  have V:=C.tendsto.mono_left (show nhdsWithin r ({r}ᶜ:Set ℝ)≤nhds r from nhdsWithin_le_nhds)
  have K:(3*r^2+2*r*r+r^2)/(r^3*r^4)=6/r^5:=by field_simp [rP.ne'] <;>ring
  change Filter.Tendsto (fun H:ℝ=>(3*H^2+2*H*r+r^2)/(H^3*r^4)) _ (nhds ((3*r^2+2*r*r+r^2)/(r^3*r^4))) at V
  rw [K] at V
  apply V.congr'
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Ioi_mem_nhds rP)] with H HN HP
  rw [exact_extremal_mass_gap rP HP E]
  have N:H-r≠0:=sub_ne_zero.mpr (by simpa using HN)
  field_simp [N]

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousThermodynamic
