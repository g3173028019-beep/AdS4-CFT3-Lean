import AdS4CFT3.ThermalHairBaldPolarEulerWindow
import AdS4CFT3.ThermalHairBaldPolarFundamentalAmplitude
import AdS4CFT3.ThermalHairBaldPolarBackward

/-!
# The exact, nontruncated Euler master solves the true polar Einstein system

The two Euler-integral jets suffice to transport a regular horizon
amplitude through every exterior radius. The frequency need not be an
overtone or purely imaginary. Compact harmonics below 1/4 are retained.
The constraint-satisfying inverse master map produces the three actual
metric components, rather than just a comparison potential.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Euler
open AdS4CFT3.Scalar.Thermal Complex Set Filter
open scoped Topology

def coord (r : ℝ) :=(r⁻¹)^2
def F (lam : ℝ) (z : ℂ) (r : ℝ) :=shape lam z (coord r)
def D (lam : ℝ) (z : ℂ) (r : ℝ) :=deriv (shape lam z) (coord r)
def normal (r z u v : ℂ):=z/r*u-2*f r/r^3*v
def normalDerivative (r z u v q : ℂ) :=
  -(z/r^2)*u+(z/r)*(-2/r^3*v)-(4/r^2-6*f r/r^4)*v-2*f r/r^3*(-2/r^3*q)
def ψ (lam : ℝ) (z : ℂ) (r : ℝ) :=amplitude z r*F lam z r
def momentum (lam : ℝ) (z : ℂ) (r : ℝ) :=amplitude z r*normal r z (F lam z r) (D lam z r)
def metric (lam : ℝ) (z : ℂ) :=reconstruct lam z (ψ lam z) (momentum lam z)

theorem coord_jet {r : ℝ} (rp : 0<r) : HasDerivAt coord (-2/r^3) r :=by
  apply (((hasDerivAt_id' r).fun_inv rp.ne').fun_pow 2).congr_deriv
  field_simp [rp.ne'] <;> ring_nf <;> simp [rp.ne']

theorem shape_at_radius {r lam : ℝ} {z : ℂ} (lp : 0<lam) (zp : 0≤z.re) (rp : 0<r) :
    HasDerivAt (F lam z) (-2/(r:ℂ)^3*D lam z r) r ∧
    HasDerivAt (D lam z) (-2/(r:ℂ)^3*deriv (deriv (shape lam z)) (coord r)) r :=by
  have u:0<coord r:=sq_pos_of_pos (inv_pos.mpr rp)
  obtain ⟨j,k⟩:=shape_jets lp zp u
  constructor
  · apply (j.hasDerivAt.scomp r (coord_jet rp)).congr_deriv
    rw [Complex.real_smul];push_cast;rfl
  · apply (k.hasDerivAt.scomp r (coord_jet rp)).congr_deriv
    rw [Complex.real_smul];push_cast;rfl

theorem normal_jet {r lam : ℝ} {z : ℂ} (lp : 0<lam) (zp : 0≤z.re) (e : 1<r) :
    HasDerivAt (fun t : ℝ=>normal t z (F lam z t) (D lam z t))
      (normalDerivative r z (F lam z r) (D lam z r) (deriv (deriv (shape lam z)) (coord r))) r :=by
  have rn:=nonzero_radius e;have rp:0<r:=by linarith
  have x:HasDerivAt (fun t : ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  have fj:HasDerivAt speed (2*(r:ℂ)) r:=by apply ((x.fun_pow 2).sub_const 1).congr_deriv;ring
  obtain ⟨m,n⟩:=shape_at_radius lp zp rp
  have A:=((hasDerivAt_const r z).fun_div x rn).fun_mul m
  have B:=((fj.const_mul 2).fun_div (x.fun_pow 3) (pow_ne_zero _ rn)).fun_mul n
  apply (A.fun_sub B).congr_deriv
  dsimp [normalDerivative,speed];field_simp [rn] <;> ring

theorem master_residual {r : ℂ} (rn : r≠0) (fr : f r≠0) (z lam a u v q : ℂ) :
    z*a/(r*f r)*normal r z u v+a*normalDerivative r z u v q-(z^2/f r+lam/r^2)*(a*u)=
      4*a/r^2*((r⁻¹)^2*(1-(r⁻¹)^2)*q+(1/2-(z+3/2)*(r⁻¹)^2)*v-((z*(z+1)+lam)/4)*u) :=by
  dsimp [normal,normalDerivative];field_simp [rn,fr] <;> dsimp [f] <;> ring

theorem actual_propagates {lam : ℝ} {z : ℂ} (lp : 0<lam) (zp : 0≤z.re) :
    Propagates lam z (ψ lam z) (momentum lam z) :=by
  constructor
  · intro r er
    have rp:0<r:=by linarith
    apply ((amplitude_jet z er).fun_mul (shape_at_radius lp zp rp).1).congr_deriv
    dsimp [momentum,normal];field_simp [nonzero_radius er,speed_nonzero er] <;> ring
  · intro r er;have rp:0<r:=by linarith
    apply ((amplitude_jet z er).fun_mul (normal_jet lp zp er)).congr_deriv
    have t:0<coord r:=sq_pos_of_pos (inv_pos.mpr rp)
    have eq:=true_gauss lp zp t
    have h:=master_residual (nonzero_radius er) (speed_nonzero er) z lam (amplitude z r)
      (F lam z r) (D lam z r) (deriv (deriv (shape lam z)) (coord r))
    dsimp only [F,D,ψ,coord];unfold coord at eq;push_cast at eq
    dsimp only [F,D,coord] at h
    linear_combination (norm:=ring) h+4*amplitude z r/(r:ℂ)^2*eq

theorem on_shell {lam : ℝ} {z : ℂ} (lp : 0<lam) (zp : 0≤z.re) (zn : z≠0) (γ : ℂ) (M : ℝ→ℂ) :
    Einstein M γ lam z (metric lam z) :=
  reconstructs_einstein (by exact_mod_cast (show lam+2≠0 by linarith)) zn (actual_propagates lp zp) γ M

#print axioms actual_propagates
#print axioms on_shell
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald.Euler
