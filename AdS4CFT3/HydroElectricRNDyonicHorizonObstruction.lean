import AdS4CFT3.HydroElectricRNDyonicCompactExterior
import AdS4CFT3.HydroElectricRNDyonicMembraneMatrix
/-!
# The removable horizon resonance is exactly the dyonic momentum constraint

The compact Einstein equation has an apparently singular twice-divided
source. Its first derivative is not generically zero. For the actual
dyonic Maxwell and Komar data, zero derivative is equivalent to the
two-component force balance. Thus arbitrary ingoing slopes cannot be
used to repair an imbalanced stationary drive.
-/
noncomputable section
set_option maxHeartbeats 360000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.CompactDC
open Flow Stationary Membrane

def drive (n b:ℝ) (j E:ℂ):ℂ:=(n:ℂ)*j+(b:ℂ)*rot E
def kinetic (h n b:ℝ) (v:ℂ):ℂ:=(h:ℂ)^2*(κ h n b:ℂ)*v
def komar (h n b:ℝ) (v j E:ℂ) (u:ℝ):ℂ:=kinetic h n b v+(u:ℂ)*drive n b j E
def forcing (h n b:ℝ) (v j E Z:ℂ) (u:ℝ):ℂ:=
  (x h u:ℂ)^2*komar h n b v j E u+(f h n b u:ℂ)*Z
def normalized (h n b:ℝ) (v j E Z:ℂ) (u:ℝ):ℂ:=
  forcing h n b v j E Z u/(ellC h n b u)^2

theorem analytic_source {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b)
    (v j E Z:ℂ) {u:ℝ} (hu:u∈Icc 0 h⁻¹):AnalyticAt ℝ (normalized h n b v j E Z) u:=by
  apply AnalyticAt.div _ ((analytic_ell h n b u).pow 2)
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ell_pos hp hot hu).ne'))
  unfold forcing komar x f ell;unfold x;fun_prop

theorem normalized_tip {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (v j E Z:ℂ):
    normalized h n b v j E Z 0=v/(κ h n b:ℂ):=by
  have hk:=Complex.ofReal_ne_zero.mpr (hot_bound hp hot).2.ne'
  have hh:=Complex.ofReal_ne_zero.mpr hp.ne'
  simp [normalized,forcing,kinetic,komar,x,f,ellC,(endpoint_lapse hp n b).1]
  <;>field_simp [hk,hh] <;>ring

theorem ohm_compatibility (n b τ:ℝ) (E Z v:ℂ):
    let j:=ohm n b E v
    drive n b j E+(τ:ℂ)*Z=(Qn n b:ℂ)*v ↔ (n:ℂ)*E+(τ:ℂ)*Z+(b:ℂ)*rot j=0:=by
  dsimp only
  have key:drive n b (ohm n b E v) E+(τ:ℂ)*Z-(Qn n b:ℂ)*v=
      (n:ℂ)*E+(τ:ℂ)*Z+(b:ℂ)*rot (ohm n b E v):=by
    unfold drive ohm Qn lorentz rot;push_cast
    linear_combination (norm:=ring) (-(b:ℂ)^2*v)*Complex.I_sq
  rw [←key,sub_eq_zero]

theorem forcing_at_tip {h:ℝ} (hp:0<h) (n b:ℝ) (v j E Z:ℂ):
    let k:=κ h n b
    forcing h n b v j E Z 0=(k:ℂ)*v ∧
    HasDerivAt (forcing h n b v j E Z)
      (-2*(h:ℂ)*k*v+drive n b j E/(h:ℂ)^2+(k:ℂ)*Z) 0:=by
  have hh:=Complex.ofReal_ne_zero.mpr hp.ne'
  have C:HasDerivAt (fun u:ℝ=>(u:ℂ)) 1 0:=by simpa using (hasDerivAt_id' (0:ℝ)).ofReal_comp
  have X:HasDerivAt (fun u:ℝ=>(x h u:ℂ)) (-1) 0:=by
    simpa [x] using (C.const_sub (h⁻¹:ℂ))
  have J:HasDerivAt (komar h n b v j E) (drive n b j E) 0:=by
    change HasDerivAt (fun u:ℝ=>kinetic h n b v+(u:ℂ)*drive n b j E) _ _
    simpa only [one_mul] using (C.mul_const (drive n b j E)).const_add (kinetic h n b v)
  have A:=((hasDerivAt_id' (0:ℝ)).fun_mul (derivative_ell h n b 0)).ofReal_comp
  dsimp only;constructor
  · simp [forcing,komar,kinetic,x,f];field_simp [hh] <;>ring
  · apply (((X.fun_pow 2).fun_mul J).fun_add (A.mul_const Z)).congr_deriv
    simp [komar,kinetic,x,(endpoint_lapse hp n b).1];field_simp [hh] <;>ring

theorem obstruction {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (v j E Z:ℂ):
    HasDerivAt (normalized h n b v j E Z) 0 0 ↔
      drive n b j E+(h:ℂ)^2*κ h n b*Z=(Qn n b:ℂ)*v:=by
  have h0:=Complex.ofReal_ne_zero.mpr hp.ne'
  have k0:=Complex.ofReal_ne_zero.mpr (hot_bound hp hot).2.ne'
  have H:=forcing_at_tip hp n b v j E Z
  have ll:=((derivative_ell h n b 0).ofReal_comp.fun_pow 2)
  have nz:(ellC h n b 0)^2≠0:=by rw [ellC,(endpoint_lapse hp n b).1];exact pow_ne_zero _ k0
  have G:=H.2.fun_div ll nz
  have B:2*(h:ℂ)^3*κ h n b+2*(h:ℂ)^2*ell₁ h n b 0=(Qn n b:ℂ):=by exact_mod_cast two_horizon_coefficients hp n b
  let res:=drive n b j E+(h:ℂ)^2*κ h n b*Z-(Qn n b:ℂ)*v
  have D:HasDerivAt (normalized h n b v j E Z) (res/((h:ℂ)^2*(κ h n b:ℂ)^2)) 0:=by
    apply G.congr_deriv
    change ((-2*(h:ℂ)*κ h n b*v+drive n b j E/(h:ℂ)^2+(κ h n b:ℂ)*Z)*(ell h n b 0:ℂ)^2-
      forcing h n b v j E Z 0*(2*(ell h n b 0:ℂ)^1*(ell₁ h n b 0:ℂ)))/((ell h n b 0:ℂ)^2)^2=_
    rw [H.1,(endpoint_lapse hp n b).1]
    dsimp only [res];rw [←B];field_simp [h0,k0] <;>ring
  have nn:(h:ℂ)^2*(κ h n b:ℂ)^2≠0:=mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ k0)
  constructor
  · intro K;have q:=D.unique K;rcases (div_eq_zero_iff.mp q) with hh|hh
    · exact sub_eq_zero.mp hh
    · exact (nn hh).elim
  · intro K;apply D.congr_deriv;rw [show res=0 from sub_eq_zero.mpr K,zero_div]

theorem true_no_log {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (E Z v:ℂ):
    let j:=ohm n b E v
    HasDerivAt (normalized h n b v j E Z) 0 0 ↔ balanced (entropy h) (temperature h n b) n b E Z v:=by
  dsimp only;rw [obstruction hp hot]
  have τ:=((endpoint_lapse hp n b).2.2.2.2)
  have K:(h:ℂ)^2*κ h n b=(temperature h n b:ℂ)*entropy h:=by exact_mod_cast τ
  rw [K,←Complex.ofReal_mul]
  simpa only [balanced,Complex.ofReal_mul] using ohm_compatibility n b (temperature h n b*entropy h) E Z v

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.CompactDC
