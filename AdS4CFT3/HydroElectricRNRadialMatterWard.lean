import AdS4CFT3.HydroElectricRNMassChargeConstraint
/-!
# The full normal Einstein--Maxwell projection, before conservation

The symmetric metric seed alone produces an unwanted finite-radius electric
acceleration and charge gradient in the momentum constraint. From the true
Maxwell contraction these cancel exactly. The remaining source is the
applied boundary electric field. Both spatial components and vorticity
are retained; a magnetic perturbation does not apply a first-order force
to a fluid that is stationary at the center of the patch.
-/
noncomputable section
set_option maxHeartbeats 960000
open Real
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Constraint.Matter
open AdS4CFT3.Graviton AdS4CFT3.Renyi.Shape.Tensor Ricci

def chemicalElectric (r n E:ℝ) (d:Data) (i:I) := (n*d.vel 1 i+d.charge i)/r-E

/-- (F_rt,F_tx,F_ty,F_xy) in ingoing gauge before the frozen time shift;
an electric x or y component also contributes F_ri=F_ti/U in the local chart. -/
def field (r U n X Y b e:ℝ) (i j:I):ℝ :=
  let above (k l:I) : ℝ:= if k=0 ∧ l=1 then n/r^2 else
    if k=0 ∧ l=2 then e*X/U else if k=0 ∧ l=3 then e*Y/U else
    if k=1 ∧ l=2 then e*X else if k=1 ∧ l=3 then e*Y else
    if k=2 ∧ l=3 then e*b else 0
  above i j-above j i

def projected (r U P B n X Y b e:ℝ) (i:I) :=
  let g:=Base.metric r U P B
  ∑k,inv g 0*inv g k*field r U n X Y b e 0 k*field r U n X Y b e i k

theorem projected_time {r U:ℝ} (rn:r≠0) (un:U≠0) (P B n X Y b e:ℝ) :
    projected r U P B n X Y b e 1=e^2*((X^2+Y^2)/r^2) := by
  norm_num [projected,field,inv,Base.metric,radial,Fin.sum_univ_four]
  field_simp [rn,un]

theorem projected_spatial {r U:ℝ} (rn:r≠0) (un:U≠0) (P B n X Y b e:ℝ) :
    projected r U P B n X Y b e 2=e*(n*X/r^2)+e^2*(Y*b/r^2) ∧
    projected r U P B n X Y b e 3=e*(n*Y/r^2)-e^2*(X*b/r^2) := by
  constructor <;> norm_num [projected,field,inv,Base.metric,radial,Fin.sum_univ_four] <;> field_simp [rn,un] <;> ring

theorem polynomial (c b:ℝ) : HasDerivAt (fun e:ℝ=>e*c+e^2*b) c 0 := by
  apply (((hasDerivAt_id' (0:ℝ)).mul_const c).fun_add (((hasDerivAt_id' (0:ℝ)).fun_pow 2).mul_const b)).congr_deriv
  ring

theorem current_projections {r U:ℝ} (rn:r≠0) (un:U≠0) (P B n X Y b:ℝ) :
    HasDerivAt (fun e=>projected r U P B n X Y b e 1) 0 0 ∧
    HasDerivAt (fun e=>projected r U P B n X Y b e 2) (n*X/r^2) 0 ∧
    HasDerivAt (fun e=>projected r U P B n X Y b e 3) (n*Y/r^2) 0 := by
  refine ⟨(polynomial 0 ((X^2+Y^2)/r^2)).congr_of_eventuallyEq ?_,
    (polynomial (n*X/r^2) (Y*b/r^2)).congr_of_eventuallyEq ?_, (polynomial (n*Y/r^2) (-(X*b/r^2))).congr_of_eventuallyEq ?_⟩
  · filter_upwards with e;rw [projected_time rn un];ring
  · filter_upwards with e;exact (projected_spatial rn un P B n X Y b e).1
  · filter_upwards with e;rw [(projected_spatial rn un P B n X Y b e).2];ring

theorem raw_space_y {r U:ℝ} (rn:r≠0) (un:U≠0) (P B n:ℝ) (d:Data) :
    rawConstraint r U P B n d 3 =
      -((P*r-2*U)*r^2*d.vel 1 3+d.mass 3*r-n*d.charge 3)/(2*r^3) := by
  norm_num [rawConstraint,Off.linearRicci,Off.linearDΓ,Off.linearΓ,Γ,Off.pertInvSlope,Off.baseInvSlope,
    di,lo,inv,Off.lowerH,Off.diffLowerH,Base.metric,radial,promoted,pulled,coefficient,slope,
    shift,shiftSlope,dt,dtSlope,velocity,Source.tilt,Source.tiltSlope,Fin.sum_univ_four]
  field_simp [rn,un];ring

def residual (r U P B n X Y b:ℝ) (d:Data) (i:I) (e:ℝ) :=
  let g:=Base.metric r U P B;let h:=promoted r U P n d
  r^2*(U*Off.ricci g h e 0 i-projected r U P B n X Y b e i/2)

theorem derivative {r U P B n X Y b M:ℝ} (d:Data) (i:I)
    (D:HasDerivAt (fun e=>projected r U P B n X Y b e i) M 0) :
    HasDerivAt (residual r U P B n X Y b d i) (r^2*(rawConstraint r U P B n d i-M/2)) 0 := by
  have R:= (Off.actual_offdiagonal (Base.metric r U P B) (promoted r U P n d) 0 i).const_mul U
  exact (R.fun_sub (D.div_const 2)).const_mul (r^2)

def origin (r m n B Ex Ey b:ℝ) (d:Data) (i:I) :=
  residual r (lapse m n r) (lapseSlope m n r) B n
    (chemicalElectric r n Ex d 2) (chemicalElectric r n Ey d 3) b d i

theorem three_constraints {r m n:ℝ} (rn:r≠0) (un:lapse m n r≠0) (B Ex Ey b:ℝ) (d:Data) :
    HasDerivAt (origin r m n B Ex Ey b d 1) (energyLaw m d/2-n/(2*r)*chargeLaw n d) 0 ∧
    HasDerivAt (origin r m n B Ex Ey b d 2) (-momentumLaw m n Ex d/2) 0 ∧
    HasDerivAt (origin r m n B Ex Ey b d 3) (-(3*m*d.vel 1 3+d.mass 3-n*Ey)/2) 0 := by
  let X:=chemicalElectric r n Ex d 2;let Y:=chemicalElectric r n Ey d 3
  have pr:=current_projections rn un (lapseSlope m n r) B n X Y b
  refine ⟨(derivative d 1 pr.1).congr_deriv ?_,(derivative d 2 pr.2.1).congr_deriv ?_,
    (derivative d 3 pr.2.2).congr_deriv ?_⟩
  · rw [zero_div,sub_zero];exact energy_constraint rn un B d
  · rw [←momentum_constraint rn un B Ex d]
    unfold X chemicalElectric maxwellMomentum;ring
  · rw [raw_space_y rn un,mul_comm (lapseSlope m n r) r,radial_thermodynamics rn]
    unfold Y chemicalElectric;field_simp [rn];ring

end AdS4CFT3.Planar.Hydro.FluidGravity.Constraint.Matter
