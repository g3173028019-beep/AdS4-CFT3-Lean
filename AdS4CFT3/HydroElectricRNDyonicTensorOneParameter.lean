import AdS4CFT3.HydroElectricRNDyonicTensorPhysicalSymmetries
/-!
# A one-parameter electric representative for the full dyonic shear response

The physical named retarded stress at arbitrary horizon scale, electric
density and magnetic field is explicitly the unit-radius *purely
electric* retarded stress, evaluated at dimensionless frequency z/h and
total electric representative √(n²+B²)/h², times h³. This is a statement
about the globally unique, intrinsically renormalized holographic
response, not merely a match of horizon equations or thermodynamics.
-/
noncomputable section
open Set Filter Complex Real
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy

def electricRepresentative (h n b:ℝ):ℝ:=normCharge n b/h^2

theorem representative_thermo {h:ℝ} (hp:0<h) (n b:ℝ):
    temperature h n b=h*temperature 1 (electricRepresentative h n b) 0:=by
  have q0:0≤n^2+b^2:=add_nonneg (sq_nonneg _) (sq_nonneg _)
  have norm:normCharge n b^2=n^2+b^2:=Real.sq_sqrt q0
  have norm1:h^2*electricRepresentative h n b=normCharge n b:=by unfold electricRepresentative;field_simp [hp.ne']
  have Q:temperature h n b=temperature h (normCharge n b) 0:=by simp [temperature,norm]
  have S:=(Scale.thermodynamics (a:=h) hp.ne' (h:=1) one_ne_zero (electricRepresentative h n b) 0).1
  rw [mul_one,norm1,mul_zero] at S;exact Q.trans S

theorem representative_hot {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b):
    0<temperature 1 (electricRepresentative h n b) 0:=by
  rw [representative_thermo hp n b] at hot
  exact pos_of_mul_pos_right hot hp.le

theorem true_electric_representative {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b)
    {z:ℂ} (side:z.re≤0):
    green hp hot z=(h:ℂ)^3*green zero_lt_one (representative_hot hp hot) (z/(h:ℂ)):=by
  let q:=electricRepresentative h n b
  have pos:0<temperature 1 q 0:=representative_hot hp hot
  have nz:(h:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hp.ne'
  have Z:(z/(h:ℂ)).re≤0:=by
    rw [Complex.div_ofReal_re];exact div_nonpos_of_nonpos_of_nonneg side hp.le
  have S:=weight_three hp zero_lt_one pos Z
  have C: h^2*q=normCharge n b:=by dsimp [q,electricRepresentative];field_simp [hp.ne']
  have w:(h:ℂ)*(z/(h:ℂ))=z:=by field_simp [nz]
  have n0:0≤n^2+b^2:=add_nonneg (sq_nonneg _) (sq_nonneg _)
  have eq:n^2+b^2=normCharge n b^2+(0:ℝ)^2:=by rw [show normCharge n b^2=n^2+b^2 from Real.sq_sqrt n0];ring
  have T:0<temperature h (normCharge n b) 0:=by
    have e:temperature h (normCharge n b) 0=temperature h n b:=by unfold temperature;rw [←eq]
    rw [e];exact hot
  have exactRep:green hp T z=(h:ℂ)^3*green zero_lt_one pos (z/(h:ℂ)):=by
    simpa only [mul_one,C,mul_zero,w] using S
  exact (charge_orbit hp hot T eq side).symm.trans exactRep

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
