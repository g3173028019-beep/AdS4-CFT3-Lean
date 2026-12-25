import AdS4CFT3.MABJMMagneticCriticalIff
import AdS4CFT3.TwistedRomansThroat
/-! Universal mABJM magnetic twist is a special point where
scalar potential and magnetic kinetic energy are separately
stationary, so the constant scalar solution extends through the
entire universal Romans exterior; no near-horizon-only argument
is used for this special case. The exact length and charge
normalization is derived from the physical STU data. -/
noncomputable section
namespace AdS4CFT3.MABJM.Magnetic
open Real Set Filter

theorem universal_simplex:simplex (1/3) (1/3) (1/3):=by norm_num [simplex]
theorem universal_p:ps (1/3) (1/3) (1/3)=1/3:=by norm_num [ps]
theorem universal_xi:xi (1/3) (1/3) (1/3)=sqrt 3:=by
  have e:rootProd (1/3) (1/3) (1/3)=1/(3*sqrt 3):=by
    unfold rootProd
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (by norm_num),div_pow,mul_pow,sq_sqrt (by norm_num)];norm_num
  unfold xi;rw [e]
  field_simp [show sqrt (3:ℝ)≠0 by positivity]

theorem universal_scalar_zero:
    scalarEOMNum (1/3) (1/3) (1/3)=0:=by unfold scalarEOMNum pR;rw [universal_p];norm_num

theorem universal_potential_stationary:
    HasDerivAt (fun s=>magPotential (sqrt 3*(1+s)) (sqrt 3) (sqrt 3) (1/3)) 0 0:=by
  have h:=scaled_potential_at universal_simplex
  rw [universal_xi,universal_p] at h
  norm_num [pR,universal_p] at h
  exact h

theorem universal_flux_stationary {g:ℝ}(hg:0<g):
    HasDerivAt (fun s=>offshellMagneticNorm (sqrt 3*(1+s)) (sqrt 3) (sqrt 3)
      (m0 g) (m1 g (1/3) (1/3) (1/3)) (m1 g (1/3) (1/3) (1/3)) (m1 g (1/3) (1/3) (1/3))) 0 0:=by
  have h:=scaled_flux_at hg universal_simplex
  rw [universal_xi,universal_scalar_zero,mul_zero,zero_div] at h
  exact h

def WarnerL2 (g:ℝ):ℝ:=2/(3*sqrt 3*g^2)
theorem universal_magnetic_norm {g:ℝ}(hg:0<g):
    magneticNorm g (1/3) (1/3) (1/3)=WarnerL2 g/2:=by
  rw [magnetic_norm_exact hg universal_simplex,universal_p]
  have e:rootProd (1/3) (1/3) (1/3)=1/(3*sqrt 3):=by
    unfold rootProd
    apply (sq_eq_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (by norm_num),div_pow,mul_pow,sq_sqrt (by norm_num)];norm_num
  rw [e]
  unfold WarnerL2
  ring

def warnerLapse (g r:ℝ):ℝ:=r^2/WarnerL2 g-1+magneticNorm g (1/3) (1/3) (1/3)/(2*r^2)

theorem warner_lapse_factor {g r:ℝ}(hg:0<g)(hr:r≠0):
    warnerLapse g r=(r/sqrt (WarnerL2 g)-sqrt (WarnerL2 g)/(2*r))^2:=by
  have p:0<WarnerL2 g:=by unfold WarnerL2;positivity
  unfold warnerLapse
  rw [universal_magnetic_norm hg]
  field_simp [p.ne',hr,(sqrt_pos.mpr p).ne']
  rw [sq_sqrt p.le]
  ring

theorem warner_lapse_rescale {g r:ℝ}(hg:0<g)(hr:r≠0):
    warnerLapse g r=Twisted.Romans.lapse (r/sqrt (WarnerL2 g)):=by
  have p:0<WarnerL2 g:=by unfold WarnerL2;positivity
  rw [warner_lapse_factor hg hr]
  unfold Twisted.Romans.lapse
  field_simp [hr,(sqrt_pos.mpr p).ne']
  ring

#print axioms universal_flux_stationary
#print axioms warner_lapse_rescale
end AdS4CFT3.MABJM.Magnetic
