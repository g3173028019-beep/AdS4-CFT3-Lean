import AdS4CFT3.HydroElectricRNDyonicDarbouxPhysicalTrace
/-!
# The incoming axial wave generates an actual polar solution

The transformed trace used to read the EJL source is not just a pair
of UV numbers. Its radial continuation satisfies the cleared polar
master equation at every exterior point, even if K+c u vanishes.
Reconstruction of the axial wave is separately restricted to the
nonsingular sector; at s=b the map really can lose rank.
-/
noncomputable section
open Complex
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.DarbouxPhysical

def partner (K c b s u Z W A:ℂ):ℂ:=
  shift K c u*(Fc u*A+(Fp u-2*s)*W)-2*c*Fc u*W+2*c*(s-b)*Z

theorem slope_derivative {K c b s:ℂ} {Y P:ℝ→ℂ} {u:ℝ} {a:ℂ}
    (dy:HasDerivAt Y (P u) u) (dp:HasDerivAt P a u):
    HasDerivAt (fun v:ℝ=>slope K c b s v (Y v) (P v)) ((s-b)*shift K c u*a) u:=by
  apply ((((shiftD K c u).fun_mul dp).fun_sub (dy.const_mul c)).const_mul (s-b)).congr_deriv
  ring

theorem inverse_identity (K c b s u Y P:ℂ):
    Fc u*slope K c b s u Y P-(s-b)*raw K c b s u Y P=
      (s^2-b^2)*shift K c u*Y:=by
  unfold slope raw;ring

theorem transformed_equation {K c b s u Y P a:ℂ}
    (e:c^2=(24/5:ℂ)*c+(12/5:ℂ)*K) (k:2*c*b=K^2)
    (ode:Fc u*a+(Fp u-2*s)*P-V K c u*Y=0):
    partner K c b s u (raw K c b s u Y P) (slope K c b s u Y P)
      ((s-b)*shift K c u*a)=0:=by
  have driven:Fc u*((s-b)*shift K c u*a)+(Fp u-2*s)*slope K c b s u Y P=
      2*c*(s^2-b^2)*Y:=by
    unfold slope Fc Fp shift V at *
    linear_combination (norm:=ring) (s-b)*(K+c*u)*ode-(s-b)*u^2*Y*e-(s-b)*Y*k
  unfold partner;rw [driven]
  linear_combination (norm:=ring) -2*c*(inverse_identity K c b s u Y P)

theorem strong_partner {K c b s:ℂ} {Y P:ℝ→ℂ} {u:ℝ} {a:ℂ}
    (e:c^2=(24/5:ℂ)*c+(12/5:ℂ)*K) (k:2*c*b=K^2)
    (y:HasDerivAt Y (P u) u) (p:HasDerivAt P a u)
    (ode:Fc u*a+(Fp u-2*s)*P u-V K c u*Y u=0):
    let Z:=fun v:ℝ=>raw K c b s v (Y v) (P v)
    let W:=fun v:ℝ=>slope K c b s v (Y v) (P v)
    ∃A:ℂ,HasDerivAt Z (W u) u ∧ HasDerivAt W A u ∧ partner K c b s u (Z u) (W u) A=0:=
  ⟨_,derivative e k y p ode,slope_derivative y p,transformed_equation e k ode⟩

/-- Reversibility fails precisely at the algebraic special frequencies
or a zero of K+c u. Away from those factors both derivative and value
recover the original EF field, including its normalization. -/
theorem reconstruct {K c b s u:ℂ} (freq:s^2-b^2≠0) (point:shift K c u≠0) (Y P:ℂ):
    (Fc u*slope K c b s u Y P-(s-b)*raw K c b s u Y P)/((s^2-b^2)*shift K c u)=Y:=by
  rw [inverse_identity];field_simp [freq,point]

theorem horizon_value (K c b s P:ℂ):
    raw K c b s 1 1 P= -(s+b)*(K+c):=by
  unfold raw shift Fc;norm_num;ring

theorem loss_of_rank (K c b u Y P:ℂ):
    slope K c b b u Y P=0 ∧
    Fc u*slope K c b b u Y P-(b-b)*raw K c b b u Y P=0:=by
  simp [slope]

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.DarbouxPhysical
