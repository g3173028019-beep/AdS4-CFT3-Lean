import AdS4CFT3.HydroElectricRNTensorAnalyticGerm
/-!
# The regular Banach solution solves the exterior tensor ODE

The affine integral-kernel coordinates are turned back into true radial
integrals. A differentiated canonical flux and a differentiated boundary
field give the complex ingoing equation for 0<u<1. The horizon-normalized
flux is zero, whereas the boundary source equals one.
-/
noncomputable section
set_option maxHeartbeats 320000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Relax.Radial
open Kernel Germ

def weight (V:X) (u:ℝ):ℂ:=(u:ℂ)^2*DC.lift V u
def primitive (V:X) (u:ℝ):ℂ:=∫t in (0:ℝ)..u,weight V t
def field (V:X) (l:ℂ) (u:ℝ):ℂ:=1+l*(u:ℂ)+primitive V u
def velocity (V:X) (l:ℂ) (u:ℝ):ℂ:=l+weight V u
def tail (V:X) (u:ℝ):ℂ:=∫s in u..1,diff V s

theorem weight_cont (V:X):Continuous (weight V):=(Complex.continuous_ofReal.pow 2).mul (DC.liftC V)

theorem inner_primitive (V:X) (u:ℝ) : (u:ℂ)^3*inner V u=primitive V u := by
  have H:=intervalIntegral.smul_integral_comp_mul_left (f:=weight V) (a:=(0:ℝ)) (b:=1) u
  rw [mul_zero,mul_one,Complex.real_smul] at H;unfold primitive;rw [←H,Kernel.inner,←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr;intro t _;dsimp only [weight];push_cast;ring

theorem outer_tail (V:X) (u:ℝ) : (1-(u:ℂ))*outer V u=tail V u := by
  have H:=intervalIntegral.smul_integral_comp_add_mul (f:=diff V) (a:=(0:ℝ)) (b:=1) (1-u) u
  simp only [mul_zero,add_zero,mul_one,add_sub_cancel,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one] at H
  exact H

theorem field_derivative (V:X) (l:ℂ) (u:ℝ) : HasDerivAt (field V l) (velocity V l u) u := by
  have c:=weight_cont V
  have D:HasDerivAt (primitive V) (weight V u) u:=intervalIntegral.integral_hasDerivAt_right
    (c.intervalIntegrable ..) c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  have X:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 u:=by simpa using (hasDerivAt_id' u).ofReal_comp
  apply (((X.const_mul l).const_add 1).fun_add D).congr_deriv;unfold velocity;ring

theorem tail_derivative (V:X) (u:ℝ) : HasDerivAt (tail V) (-diff V u) u := by
  have c:=diff_cont V
  exact intervalIntegral.integral_hasDerivAt_left (c.intervalIntegrable ..) c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

def flux (a:ℝ) (V:X) (l:ℂ) (u:ℝ):ℂ:= (Tensor.black a u:ℂ)*velocity V l u/(u:ℂ)^2

theorem integral_equation {a:ℝ} (hot:a<3) {l:ℂ} (un:IsUnit (S hot l)) {u:ℝ}
    (h:u∈Icc (0:ℝ) 1) :
    (Tensor.regularizer a u:ℂ)*DC.lift (slope hot l) u=
      l*(-(1-(a:ℂ)*(u:ℂ))+2*outer (slope hot l) u) := by
  let x:DC.Dom:=⟨u,h⟩;let V:=slope hot l
  have E:=congrArg (fun Z:X=>Z x) (fixed_slope hot un)
  have clip:DC.clip u=x:=Subtype.ext (DC.clip_val h)
  have nz:((Tensor.regularizer a u:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Tensor.regularizer_positive hot h).ne'
  change V x=l*(-(1-(a:ℂ)*(u:ℂ))/((Tensor.regularizer a u:ℝ):ℂ))+
    l*(2/((Tensor.regularizer a u:ℝ):ℂ)*outer V u) at E
  unfold DC.lift;rw [clip];change _*V x=l*_
  rw [E];field_simp [nz];ring

theorem integrated_flux {a:ℝ} (hot:a<3) {l:ℂ} (un:IsUnit (S hot l)) {u:ℝ}
    (h:u∈Ioc (0:ℝ) 1) :
    flux a (slope hot l) l u=l*(1/(u:ℂ)^2-1)+2*l*tail (slope hot l) u := by
  let V:=slope hot l;let D:ℂ:=(Tensor.regularizer a u:ℝ);let f:ℂ:=(Tensor.black a u:ℝ)
  have E:D*DC.lift V u=l*(-(1-(a:ℂ)*(u:ℂ))+2*outer V u):=integral_equation hot un ⟨h.1.le,h.2⟩
  have T:=outer_tail V u;have nz:(u:ℂ)≠0:=Complex.ofReal_ne_zero.mpr h.1.ne'
  have fac:f=(1-(u:ℂ))*D:=by unfold f D;rw [Tensor.factor];push_cast;ring
  have key:f-(u:ℂ)^2*(1-(u:ℂ))*(1-(a:ℂ)*(u:ℂ))=1-(u:ℂ)^2:=by unfold f Tensor.black;push_cast;ring
  change f*(l+(u:ℂ)^2*DC.lift V u)/(u:ℂ)^2=l*(1/(u:ℂ)^2-1)+2*l*tail V u
  rw [←T];field_simp [nz];linear_combination (norm:=ring)
    (1-(u:ℂ))*(u:ℂ)^2*E+l*key+(u:ℂ)^2*DC.lift V u*fac

/-- Complex harmonic parameter l is physical Laplace frequency in horizon units. -/
theorem ingoing_radial_equation {a:ℝ} (hot:a<3) {l:ℂ} (un:IsUnit (S hot l)) {u:ℝ}
    (h:u∈Ioo (0:ℝ) 1) :
    let V:=slope hot l;HasDerivAt (flux a V l)
      (2*l*(velocity V l u/(u:ℂ)^2-field V l u/(u:ℂ)^3)) u := by
  let V:=slope hot l;have nz:(u:ℂ)≠0:=Complex.ofReal_ne_zero.mpr h.1.ne'
  have d:HasDerivAt (fun t:ℝ=>1/t^2-1) (-2/u^3) u:=by
    apply (((hasDerivAt_const u (1:ℝ)).fun_div ((hasDerivAt_id' u).fun_pow 2) (pow_ne_zero 2 h.1.ne')).sub_const 1).congr_deriv
    field_simp [h.1.ne'];ring
  have dc:HasDerivAt (fun t:ℝ=>1/(t:ℂ)^2-1) (-2/(u:ℂ)^3) u:=by convert d.ofReal_comp using 1 <;>push_cast <;>rfl
  have F:=((dc.const_mul l).fun_add ((tail_derivative V u).const_mul (2*l)))
  apply (F.congr_of_eventuallyEq ?_).congr_deriv
  · unfold velocity field weight diff;rw [←inner_primitive];field_simp [nz];ring
  · filter_upwards [Ioo_mem_nhds h.1 h.2] with z hz;exact integrated_flux hot un ⟨hz.1,hz.2.le⟩

theorem endpoint_data {a:ℝ} (hot:a<3) (l:ℂ) :
    field (slope hot l) l 0=1 ∧ flux a (slope hot l) l 1=0 := by
  simp [field,primitive,flux,Tensor.black]

end AdS4CFT3.Planar.Hydro.FluidGravity.Relax.Radial
