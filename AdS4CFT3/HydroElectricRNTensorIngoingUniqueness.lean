import AdS4CFT3.HydroElectricRNTensorRadialWave
/-!
# Boundary value uniqueness from the actual exterior tensor differential equation

Start with a continuous UV-subtracted radial slope V. Neither the fixed-point
equation nor its horizon integration constant is assumed. A fundamental
theorem argument fixes the integrated radial momentum by horizon regularity.
Density then restores both compact-interval endpoints in the Banach equation.
-/
noncomputable section
set_option maxHeartbeats 280000
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Relax.Uniqueness
open Kernel Germ Radial

def firstIntegral (a:ℝ) (V:X) (l:ℂ) (u:ℝ) :=
  Radial.flux a V l u-(l*(1/(u:ℂ)^2-1)+2*l*tail V u)

def solves (a:ℝ) (V:X) (l:ℂ) :=
  ∀u∈Ioo (0:ℝ) 1,HasDerivAt (Radial.flux a V l)
    (2*l*(velocity V l u/(u:ℂ)^2-field V l u/(u:ℂ)^3)) u

theorem invariant_one (a:ℝ) (V:X) (l:ℂ):firstIntegral a V l 1=0:=by
  simp [firstIntegral,Radial.flux,Tensor.black,tail]

theorem invariant_derivative {a:ℝ} {V:X} {l:ℂ} (D:solves a V l) {u:ℝ} (h:u∈Ioo (0:ℝ) 1):
    HasDerivAt (firstIntegral a V l) 0 u := by
  have nz:(u:ℂ)≠0:=Complex.ofReal_ne_zero.mpr h.1.ne'
  have X:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 u:=by simpa using (hasDerivAt_id' u).ofReal_comp
  have Y:=((hasDerivAt_const u (1:ℂ)).fun_div (X.fun_pow 2) (pow_ne_zero 2 nz)).sub_const 1
  apply ((D u h).fun_sub ((Y.const_mul l).fun_add ((tail_derivative V u).const_mul (2*l)))).congr_deriv
  unfold velocity field weight diff;rw [←inner_primitive];field_simp [nz];ring

theorem invariant_vanishes {a:ℝ} {V:X} {l:ℂ} (D:solves a V l) {u:ℝ} (h:u∈Ioc (0:ℝ) 1):
    firstIntegral a V l u=0 := by
  have A:Continuous (weight V):=weight_cont V
  have Vc:Continuous (velocity V l):=continuous_const.add A
  have B:Continuous (fun t:ℝ=>(Tensor.black a t:ℂ)):=by unfold Tensor.black;fun_prop
  have H:Continuous (tail V):=continuous_iff_continuousAt.mpr fun x=>(tail_derivative V x).continuousAt
  have c:ContinuousOn (firstIntegral a V l) (Icc u 1):=by
    intro x hx;apply ContinuousAt.continuousWithinAt
    have nz:(x:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (h.1.trans_le hx.1).ne'
    unfold firstIntegral Radial.flux;fun_prop (disch := positivity)
  have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.2 c
    (fun t ht=>invariant_derivative D ⟨h.1.trans ht.1,ht.2⟩) (intervalIntegrable_const (c:=(0:ℂ)))
  rw [invariant_one] at E;simpa using (congrArg Neg.neg E).symm

theorem recover_interior {a:ℝ} (hot:a<3) {V:X} {l:ℂ} (D:solves a V l) {u:ℝ} (h:u∈Ioo (0:ℝ) 1) :
    (Tensor.regularizer a u:ℂ)*DC.lift V u=l*(-(1-(a:ℂ)*(u:ℂ))+2*outer V u) := by
  have E:=invariant_vanishes D ⟨h.1,h.2.le⟩;unfold firstIntegral Radial.flux velocity weight at E
  rw [←outer_tail] at E
  have nz:(u:ℂ)≠0:=Complex.ofReal_ne_zero.mpr h.1.ne'
  have uz:1-(u:ℂ)≠0:=by exact_mod_cast (sub_pos.mpr h.2).ne'
  let R:ℂ:=(Tensor.regularizer a u:ℝ)
  have fac:(Tensor.black a u:ℂ)=(1-(u:ℂ))*R:=by unfold R;rw [Tensor.factor];push_cast;ring
  have key:(Tensor.black a u:ℂ)-(u:ℂ)^2*(1-(u:ℂ))*(1-(a:ℂ)*(u:ℂ))=1-(u:ℂ)^2:=by unfold Tensor.black;push_cast;ring
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 nz) uz)
  change _*(R*DC.lift V u)=_
  field_simp [nz] at E;linear_combination (norm:=ring) E-l*key-(u:ℂ)^2*DC.lift V u*fac

theorem bvp_unique {a:ℝ} (hot:a<3) {l:ℂ} (un:IsUnit (S hot l)) (V:X) (D:solves a V l) :
    V=slope hot l := by
  apply unique_slope hot un V
  let W:X:=l • seed hot+l • op hot V
  have eq:EqOn (DC.lift V) (DC.lift W) (Ioo (0:ℝ) 1):=by
    intro u hu;let x:DC.Dom:=⟨u,hu.1.le,hu.2.le⟩
    have clip:DC.clip u=x:=Subtype.ext (DC.clip_val x.property)
    have H:=recover_interior hot D hu;unfold DC.lift at H ⊢;rw [clip] at H ⊢
    change V x=l*(-(1-(a:ℂ)*(u:ℂ))/((Tensor.regularizer a u:ℝ):ℂ))+
      l*(2/((Tensor.regularizer a u:ℝ):ℂ)*outer V u)
    have dn:((Tensor.regularizer a u:ℝ):ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Tensor.regularizer_positive hot x.property).ne'
    field_simp [dn];linear_combination (norm:=ring) H
  have eqc:=eq.closure (DC.liftC V) (DC.liftC W)
  rw [closure_Ioo (by norm_num : (0:ℝ)≠1)] at eqc
  ext x;have A:=eqc x.property
  have clip:DC.clip x=x:=Subtype.ext (DC.clip_val x.property)
  unfold DC.lift at A;rw [clip] at A;exact A

end AdS4CFT3.Planar.Hydro.FluidGravity.Relax.Uniqueness
