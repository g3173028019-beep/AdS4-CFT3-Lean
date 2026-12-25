import AdS4CFT3.HydroElectricRNStandardTensorEinstein
import AdS4CFT3.HydroElectricRNPromotedSeed
/-!
# The full two-polarization traceless shear and vorticity jet in two spatial dimensions

At a fixed exterior point a constant linear spatial map removes the
value of the shear perturbation there. Its first and second radial
derivatives survive. This lets us check the actual orbit of the metric
for both diagonal and off-diagonal strain, without assuming a
polarization rotation principle for the linearized Einstein equation.
-/
noncomputable section
set_option maxHeartbeats 300000
open Real Matrix
namespace AdS4CFT3.Planar.Hydro.FluidGravity.Shear
open AdS4CFT3.Graviton Ricci Constraint

abbrev Plane:=Fin 2
def coord (i:Plane):I:=if i=0 then 2 else 3
def shear (s t:ℝ) (i j:I):ℝ:=
  if i=2 ∧ j=2 then s else if i=3 ∧ j=3 then -s else
  if (i=2 ∧ j=3) ∨ (i=3 ∧ j=2) then t else 0
def spin (w:ℝ) (i j:I):ℝ:=if i=2 ∧ j=3 then w else if i=3 ∧ j=2 then -w else 0
def gradients (s t w:ℝ):Data:=⟨fun _=>0,fun _=>0,fun i j=>shear s t i j+spin w i j⟩

theorem strain_kinematics (s t w:ℝ) (i j:I):
    ((gradients s t w).vel i j+(gradients s t w).vel j i)/2=shear s t i j ∧
    ((gradients s t w).vel i j-(gradients s t w).vel j i)/2=spin w i j := by
  constructor <;>fin_cases i <;>fin_cases j <;>norm_num [gradients,shear,spin] <;>ring

def rotation (F₀ s t e:ℝ):Matrix Plane Plane ℝ:=
  fun i j=>(if i=j then 1 else 0)-e*F₀*shear s t (coord i) (coord j)
def spatial (F s t e:ℝ):Matrix Plane Plane ℝ:=
  fun i j=>(if i=j then 1 else 0)+2*e*F*shear s t (coord i) (coord j)

theorem coordinate_subtraction (F F₀ s t:ℝ) (i j:Plane):
    HasDerivAt (fun e=>((rotation F₀ s t e).transpose*spatial F s t e*rotation F₀ s t e) i j)
      (2*(F-F₀)*shear s t (coord i) (coord j)) 0:=by
  let J:=fun x y:Plane=>shear s t (coord x) (coord y)
  have rot (k l:Plane):HasDerivAt (fun e:ℝ=>rotation F₀ s t e k l) (-F₀*J k l) 0:=by
    apply ((((hasDerivAt_id' (0:ℝ)).mul_const F₀).mul_const (J k l)).const_sub _).congr_deriv;ring
  have sp (k l:Plane):HasDerivAt (fun e:ℝ=>spatial F s t e k l) (2*F*J k l) 0:=by
    apply (((((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const F).mul_const (J k l)).const_add _).congr_deriv;ring
  have D:=HasDerivAt.fun_sum (u:=Finset.univ) (fun k _=>
    (HasDerivAt.fun_sum (u:=Finset.univ) (fun l _=>(rot l i).fun_mul (sp l k))).fun_mul (rot k j))
  apply D.congr_deriv
  fin_cases i <;>fin_cases j <;>norm_num [Fin.sum_univ_two,rotation,spatial,J,coord,shear] <;>ring

def localized (r U P D D₂ s t w:ℝ):Off.H:=
  let seed:=promoted r U P 0 (gradients s t w)
  ⟨fun a i j=>seed.d a i j+(if a=0 then 2*r^2*D*shear s t i j else 0),
   fun a c i j=>seed.dd a c i j+(if a=0 ∧ c=0 then 2*(4*r*D+r^2*D₂)*shear s t i j else 0)⟩

theorem radial_jets {r:ℝ} {F D:ℝ→ℝ} {k v:ℝ} (h:HasDerivAt F k r) (d:HasDerivAt D v r)
    (m:D r=k) (s:ℝ):
    let Y:=fun x=>2*x^2*(F x-F r)*s
    Y r=0 ∧ HasDerivAt Y (2*r^2*k*s) r ∧
    HasDerivAt (fun x=>(4*x*(F x-F r)+2*x^2*D x)*s) (2*(4*r*k+r^2*v)*s) r:=by
  dsimp only;have X:=hasDerivAt_id' r
  refine ⟨by ring,?_,?_⟩
  · apply ((((X.fun_pow 2).const_mul 2).fun_mul (h.sub_const (F r))).mul_const s).congr_deriv;ring
  · apply ((((X.const_mul 4).fun_mul (h.sub_const (F r))).fun_add (((X.fun_pow 2).const_mul 2).fun_mul d)).mul_const s).congr_deriv
    rw [m];ring

end AdS4CFT3.Planar.Hydro.FluidGravity.Shear
