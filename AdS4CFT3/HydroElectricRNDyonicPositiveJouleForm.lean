import AdS4CFT3.HydroElectricRNDyonicRealMomentumAbsorption
import AdS4CFT3.HydroElectricRNDyonicFiniteMomentumAdmittance
/-!
# Full dissipative tensor of the source-fixed dyonic response

The Hall admittance at real frequency is complex: testing only the
real parts of the diagonal conductivities is insufficient for an
elliptically polarized boundary electric source. The actual duality
rotation preserves the cycle-averaged electromagnetic work. It
therefore transports the *strictly positive form*, not only its two
eigenvalues in a special real polarization.
-/
noncomputable section
open Complex
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.PolarDuality.FiniteK
open RealAbsorption

def power (Ex Ey Jx Jy:ℂ):ℝ:=
  Ex.re*Jx.re+Ex.im*Jx.im+Ey.re*Jy.re+Ey.im*Jy.im
def transformedEx (c s:ℝ) (x y L U:ℂ):ℂ:=(c:ℂ)*x+(s:ℂ)*U*y
def transformedEy (c s:ℝ) (x y L U:ℂ):ℂ:=(c:ℂ)*y-(s:ℂ)*L*x
def transformedJx (c s:ℝ) (x y L U:ℂ):ℂ:=(c:ℂ)*L*x+(s:ℂ)*y
def transformedJy (c s:ℝ) (x y L U:ℂ):ℂ:=(c:ℂ)*U*y-(s:ℂ)*x

theorem conservation (c s:ℝ) (x y L U:ℂ):
    power (transformedEx c s x y L U) (transformedEy c s x y L U)
      (transformedJx c s x y L U) (transformedJy c s x y L U)=
    (c^2+s^2)*(L.re*normSq x+U.re*normSq y):=by
  simp only [power,transformedEx,transformedEy,transformedJx,transformedJy,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,sub_zero,Complex.normSq_apply]
  ring

def solveX (c s:ℝ) (L U Ex Ey:ℂ):ℂ:=((c:ℂ)*Ex-(s:ℂ)*U*Ey)/den L U c s
def solveY (c s:ℝ) (L U Ex Ey:ℂ):ℂ:=((s:ℂ)*L*Ex+(c:ℂ)*Ey)/den L U c s

theorem actual_currents (c s:ℝ) (unit:c^2+s^2=1) {L U:ℂ} (d:den L U c s≠0) (Ex Ey:ℂ):
    let x:=solveX c s L U Ex Ey
    let y:=solveY c s L U Ex Ey
    transformedEx c s x y L U=Ex ∧ transformedEy c s x y L U=Ey ∧
    transformedJx c s x y L U=L/den L U c s*Ex+hall L U c s*Ey ∧
    transformedJy c s x y L U=U/den L U c s*Ey-hall L U c s*Ex:=by
  have cs:(c:ℂ)^2+(s:ℂ)^2=1:=by exact_mod_cast unit
  dsimp only
  unfold transformedEx transformedEy transformedJx transformedJy solveX solveY hall
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp [d] <;> try unfold den
  · ring
  · ring
  · linear_combination (norm:=ring) L*Ex*cs
  · linear_combination (norm:=ring) U*Ey*cs

theorem dissipative_matrix {L U:ℂ} (lp:0<L.re) (up:0<U.re) {c s:ℝ}
    (unit:c^2+s^2=1) (Ex Ey:ℂ) (source:Ex≠0∨Ey≠0):
    let d:=den L U c s
    0<power Ex Ey (L/d*Ex+hall L U c s*Ey) (U/d*Ey-hall L U c s*Ex):=by
  let x:=solveX c s L U Ex Ey
  let y:=solveY c s L U Ex Ey
  have d:=passive_no_extra lp up unit
  obtain ⟨ex,ey,jx,jy⟩:=actual_currents c s unit d Ex Ey
  have q:=conservation c s x y L U
  change power (transformedEx c s x y L U) (transformedEy c s x y L U)
    (transformedJx c s x y L U) (transformedJy c s x y L U)=_ at q
  rw [ex,ey,jx,jy,unit,one_mul] at q
  dsimp only;rw [q]
  by_cases nz:x=0
  · have non:y≠0:=by
      intro zy;have ex':transformedEx c s x y L U=Ex:=ex;have ey':transformedEy c s x y L U=Ey:=ey
      rw [nz,zy] at ex' ey';simp [transformedEx,transformedEy] at ex' ey'
      rcases source with h|h
      · exact h ex'.symm
      · exact h ey'.symm
    rw [nz,Complex.normSq_zero,mul_zero,zero_add];exact mul_pos up (Complex.normSq_pos.mpr non)
  · exact add_pos_of_pos_of_nonneg (mul_pos lp (Complex.normSq_pos.mpr nz))
      (mul_nonneg up.le (Complex.normSq_nonneg _))

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.PolarDuality.FiniteK
