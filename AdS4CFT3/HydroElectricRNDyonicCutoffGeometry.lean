import AdS4CFT3.HydroElectricRNDyonicMembraneMatrix
/-!
# Induced three-geometry and true mixed Brown--York response at finite cutoff

At fixed r the metric has flat spatial slices and an arbitrary
time-dependent homogeneous shift. Its only Christoffels have the two
lower indices equal to time, so its full intrinsic Riemann tensor
vanishes. The intrinsic Einstein counterterm is therefore absent for
these DC sources before any large-radius limit is taken.
-/
noncomputable section
set_option maxHeartbeats 330000
open Real
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Cutoff

abbrev Ix:=Fin 3
def xy (z:ℂ) (i:Ix):ℝ:=if i=1 then z.re else if i=2 then z.im else 0
def covariant (r U:ℝ) (W:ℂ) (i j:Ix):ℝ:=
  if i=0 then (if j=0 then -U else xy W j)
  else if j=0 then xy W i else if i=j then r^2 else 0

/-- Only ∂₀g₀ᵢ is nonzero. Both spatial directions are allowed. -/
def lowerDerivative (V:ℂ) (a i j:Ix):ℝ:=
  if a=0 then (if i=0 then xy V j else if j=0 then xy V i else 0) else 0
def lowerConnection (V:ℂ) (a i j:Ix):ℝ:=
  (lowerDerivative V i a j+lowerDerivative V j a i-lowerDerivative V a i j)/2
def christoffel (inv:Ix→Ix→ℝ) (V:ℂ) (a i j:Ix):ℝ:=∑k:Ix,inv a k*lowerConnection V k i j

theorem connection_support (V:ℂ) (a i j:Ix):
    lowerConnection V a i j=if i=0 ∧ j=0 then xy V a else 0:=by
  fin_cases a <;>fin_cases i <;>fin_cases j <;>norm_num [lowerConnection,lowerDerivative,xy]
theorem raised_support (inv:Ix→Ix→ℝ) (V:ℂ) (a i j:Ix):
    christoffel inv V a i j=if i=0 ∧ j=0 then (∑k:Ix,inv a k*xy V k) else 0:=by
  unfold christoffel;simp only [connection_support];by_cases H:i=0 ∧ j=0 <;>simp [H]

/-- Cᵃ(t) is the surviving Γᵃ₀₀ and Dᵃ its time derivative. No
field equation, frequency limit or linearization is used here. -/
def Γ (C:Ix→ℝ) (a i j:Ix):ℝ:=if i=0 ∧ j=0 then C a else 0
def dΓ (D:Ix→ℝ) (b a i j:Ix):ℝ:=if b=0 ∧ i=0 ∧ j=0 then D a else 0
def curvature (C D:Ix→ℝ) (a b c d:Ix):ℝ:=
  dΓ D c a d b-dΓ D d a c b+∑k:Ix,(Γ C a c k*Γ C k d b-Γ C a d k*Γ C k c b)

theorem intrinsic_flat (C D:Ix→ℝ) (a b c d:Ix):curvature C D a b c d=0:=by
  by_cases bc:b=0 <;>by_cases cc:c=0 <;>by_cases dc:d=0 <;>simp [curvature,Γ,dΓ,bc,cc,dc,Fin.sum_univ_three]

def schur (r U:ℝ) (W:ℂ) (e:ℝ):ℝ:=U+e^2*Complex.normSq W/r^2
def invTime (r U:ℝ) (W:ℂ) (e:ℝ) (j:Ix):ℝ:=
  if j=0 then -(schur r U W e)⁻¹ else e*xy W j/(r^2*schur r U W e)
def extrinsic (r U Up:ℝ) (W':ℂ) (e:ℝ) (j i:Ix):ℝ:=
  if i=0 then (if j=0 then -Real.sqrt U*Up/2 else e*Real.sqrt U*xy W' j/2)
  else if j=0 then e*Real.sqrt U*xy W' i/2 else if j=i then r*Real.sqrt U else 0
def BY (r U Up:ℝ) (W W':ℂ) (i:Ix) (e:ℝ):ℝ:=
  -2*r^3*(∑k:Ix,invTime r U W e k*extrinsic r U Up W' e k i)

theorem schur_pos {r U:ℝ} (rp:0<r) (up:0<U) (W:ℂ) (e:ℝ):0<schur r U W e:=
  add_pos_of_pos_of_nonneg up (div_nonneg (mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)) (sq_nonneg _))

theorem inverse_row {r U:ℝ} (rp:0<r) (up:0<U) (W:ℂ) (e:ℝ) (i:Ix):
    (∑k:Ix,invTime r U W e k*covariant r U ((e:ℂ)*W) k i)=if i=0 then 1 else 0:=by
  have z:=(schur_pos rp up W e).ne'
  fin_cases i <;>norm_num [Fin.sum_univ_three,invTime,covariant,xy,Complex.mul_re,Complex.mul_im] <;>
    field_simp [rp.ne',z] <;>simp [schur,Complex.normSq_apply] <;>field_simp [rp.ne'] <;>ring

theorem boundary_stress {r U:ℝ} (rp:0<r) (up:0<U) (Up:ℝ) (W W':ℂ) (i:Ix) (hi:i=1 ∨ i=2):
    HasDerivAt (BY r U Up W W' i) (r^3/Real.sqrt U*(xy W' i-2*xy W i/r)) 0:=by
  let A:=r^3*Real.sqrt U*(xy W' i-2*xy W i/r)
  have t (e:ℝ):BY r U Up W W' i e=e*A/schur r U W e:=by
    rcases hi with rfl|rfl <;>norm_num [BY,extrinsic,invTime,xy,Fin.sum_univ_three,A] <;>
      field_simp [rp.ne',(schur_pos rp up W e).ne'] <;>ring
  rw [funext t]
  have d:HasDerivAt (schur r U W) 0 0:=by
    apply (((((hasDerivAt_id' (0:ℝ)).fun_pow 2).mul_const (Complex.normSq W)).div_const (r^2)).const_add U).congr_deriv;ring
  apply (((hasDerivAt_id' (0:ℝ)).mul_const A).fun_div d (schur_pos rp up W 0).ne').congr_deriv
  simp only [schur,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_mul,zero_div,add_zero,
    one_mul,mul_zero,sub_zero];dsimp only [A];field_simp [rp.ne',up.ne',(Real.sqrt_pos.mpr up).ne']
  rw [Real.sq_sqrt up.le];ring

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Cutoff
