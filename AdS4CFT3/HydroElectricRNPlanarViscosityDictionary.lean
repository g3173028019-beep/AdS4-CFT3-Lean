import AdS4CFT3.HydroElectricRNPlanarShearCurvature
import AdS4CFT3.HydroElectricRNPlanarShearCutoff
import AdS4CFT3.HydroElectricRNTensorIntrinsicCounterterm
/-!
# Full parity-even traceless stress readout in the charged CFT₃

Both independent symmetric trace-free spatial strain components give
the same shear coefficient. Neither the antisymmetric fluid vorticity
nor a weak applied magnetic field induces a parity-odd response in this
Einstein--Maxwell background. This statement concerns a parity-even
unmagnetized background, not a finite-field Hall problem.
-/
noncomputable section
set_option maxHeartbeats 380000
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Shear.Cutoff
open AdS4CFT3.Graviton AdS4CFT3.Renyi.Shape.Tensor Ricci

def affineIntrinsic (r U s t w:ℝ):Off.H:=
  ⟨fun a i j=>if a=0 ∨ i=0 ∨ j=0 then 0 else
    (if i=1 then U-r^2 else 0)*(gradients s t w).vel a j+
    (if j=1 then U-r^2 else 0)*(gradients s t w).vel a i,
   fun _ _ _ _=>0⟩

theorem intrinsic_ricci_derivative (r U s t w:ℝ) (i j:I):
    let g:=Relax.Counterterm.metric r U;let h:=affineIntrinsic r U s t w
    HasDerivAt (fun e=>inv g i*Off.ricci g h e i j) 0 0:=by
  let g:=Relax.Counterterm.metric r U;let h:=affineIntrinsic r U s t w
  apply ((Off.actual_offdiagonal g h i j).const_mul (inv g i)).congr_deriv
  simp [Off.linearRicci,Off.linearDΓ,Off.linearΓ,Γ,Off.pertInvSlope,Off.baseInvSlope,
    di,lo,Off.lowerH,Off.diffLowerH,g,h,affineIntrinsic,Relax.Counterterm.metric,Relax.Counterterm.constantJet]

def curvature (r U s t w:ℝ) (i j:Plane) (e:ℝ):ℝ:=
  let g:=Relax.Counterterm.metric r U;let h:=affineIntrinsic r U s t w
  inv g (coord i)*Off.ricci g h e (coord i) (coord j)-
  (if i=j then (∑k,inv g k*Off.ricci g h e k k)/2 else 0)

theorem no_intrinsic (r U s t w:ℝ) (i j:Plane):
    HasDerivAt (curvature r U s t w i j) 0 0:=by
  have h0:=intrinsic_ricci_derivative r U s t w (coord i) (coord j)
  let g:=Relax.Counterterm.metric r U;let h:=affineIntrinsic r U s t w
  have trace:HasDerivAt (fun e=>∑k,inv g k*Off.ricci g h e k k) 0 0:=by
    have z:=HasDerivAt.fun_sum (u:=Finset.univ) (fun k _=>intrinsic_ricci_derivative r U s t w k k)
    simpa only [Finset.sum_const_zero] using z
  by_cases b:i=j
  · unfold curvature;simp only [if_pos b];simpa only [zero_div,sub_zero] using h0.fun_sub (trace.div_const 2)
  · unfold curvature;simp only [if_neg b,sub_zero];exact h0

def fullStress (r U P D s t w:ℝ) (i j:Plane) (e:ℝ):ℝ:=
  extrinsicStress r U P D s t w i j e+2*r^3*curvature r U s t w i j e

theorem physical_viscosity {a h r:ℝ} (hot:a<3) (hp:0<h) (hr:h<r) (s t w:ℝ) (i j:Plane):
    let U:=Equation.background a h;let F:=Tensor.areal a h
    HasDerivAt (fullStress r (U r) (deriv U r) (deriv F r) s t w i j)
      (-2*h^2*shear s t (coord i) (coord j)/Real.sqrt (Tensor.black a (h/r))) 0:=by
  dsimp only;have rp:=hp.trans hr
  have up:=Equation.exterior_positive hot hp hr
  let u:=h/r;let f:=Tensor.black a u
  have m:u∈Ico (0:ℝ) 1:=⟨(div_pos hp rp).le,(div_lt_one rp).mpr hr⟩
  have fp:0<f:=Tensor.black_positive hot m
  have val:f*Tensor.kernel a u=1-u^2:=by
    have e:=Tensor.regular_flux hot (show u∈Icc (0:ℝ) 1 from ⟨m.1,m.2.le⟩)
    rw [(Tensor.profile_derivative hot ⟨m.1,m.2.le⟩).deriv] at e;exact e
  have sq:=Real.sq_sqrt fp.le
  have su:Real.sqrt (Equation.background a h r)=r*Real.sqrt f:=by
    unfold Equation.background;rw [Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq rp.le]
  have d:=actual_brown_york rp up (deriv (Equation.background a h) r) (deriv (Tensor.areal a h) r) s t w i j
  apply (d.fun_add ((no_intrinsic r (Equation.background a h r) s t w i j).const_mul (2*r^3))).congr_deriv
  rw [su,(Tensor.areal_derivative hot hp hr.le).deriv]
  change -2*r^3*(1/(r*Real.sqrt f)+r*Real.sqrt f*(-Tensor.kernel a u/r^2))*shear s t (coord i) (coord j)+2*r^3*0=
    -2*h^2*shear s t (coord i) (coord j)/Real.sqrt f
  have v:=val;unfold u at v;field_simp [rp.ne'] at v
  have Z:f*r^2*Tensor.kernel a u=r^2-h^2:=v
  field_simp [rp.ne',(Real.sqrt_pos_of_pos fp).ne'];rw [sq]
  linear_combination (norm:=ring) shear s t (coord i) (coord j)*Z

theorem boundary_stress {a h:ℝ} (hot:a<3) (hp:0<h) (s t w:ℝ) (i j:Plane):
    Tendsto (fun r=>deriv (fullStress r (Equation.background a h r)
      (deriv (Equation.background a h) r) (deriv (Tensor.areal a h) r) s t w i j) 0)
      atTop (𝓝 (-2*h^2*shear s t (coord i) (coord j))) := by
  apply (Tensor.brown_york_limit hot hp (shear s t (coord i) (coord j))).congr'
  filter_upwards [eventually_gt_atTop h] with r hr
  rw [Tensor.finite_brown_york hot hp hr,(physical_viscosity hot hp hr s t w i j).deriv]

end AdS4CFT3.Planar.Hydro.FluidGravity.Shear.Cutoff
