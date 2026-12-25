import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# A kernel-free causal energy bound for the charged current discrepancy

The approximation to the master current must remain valid where the
blackening factor vanishes. The dissipative part of the singular
coefficient 2s/f has the *helpful* sign in the backward radial energy.
It can be discarded without dividing by the field or controlling the
horizon phase. This also gives a radial-dependent taper of the error.
-/
noncomputable section
set_option maxHeartbeats 530000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Energy

def product (z w : ℂ) := z.re*w.re+z.im*w.im

theorem length_as_product (z : ℂ) : product z z=‖z‖^2 := by
  rw [← Complex.normSq_eq_norm_sq]; unfold product; exact rfl

theorem length_derivative {E : ℝ → ℂ} {w : ℂ} {x : ℝ} (d : HasDerivAt E w x) :
    HasDerivAt (fun y=>‖E y‖^2) (2*product (E x) w) x := by
  have r:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt x d
  have i:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt x d
  have h:HasDerivAt (fun y=>(E y).re^2+(E y).im^2) (2*product (E x) w) x := by
    apply ((r.pow 2).fun_add (i.pow 2)).congr_deriv
    change 2*(E x).re^1*w.re+2*(E x).im^1*w.im=_; unfold product; ring
  convert h using 1; funext y; rw [←length_as_product]; unfold product; ring

/-- Young's inequality absorbs the entire complex forcing cross term;
there is no oscillatory absolute-value loss in the f⁻¹ term. -/
theorem differential_floor (z s g b : ℂ) {f H : ℝ} (fp : 0<f) (hp : 0≤H)
    (hs : 0≤s.re) (gb : ‖g‖≤1/2) (bb : ‖b‖≤2*H) :
    0≤2*‖z‖^2+4*H^2+2*product z (2*s/(f:ℂ)*z+(b-g*z)) := by
  have le:g.re≤1/2 := (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans gb)
  have a:0≤2*s.re/f := div_nonneg (by positivity) fp.le
  have sq:‖b‖^2≤4*H^2 := by nlinarith [mul_self_le_mul_self (norm_nonneg b) bb]
  have p:2*product z b≥ -(‖z‖^2+‖b‖^2) := by
    rw [←length_as_product,←length_as_product]; unfold product
    nlinarith only [sq_nonneg (z.re+b.re),sq_nonneg (z.im+b.im)]
  have id:product z (2*s/(f:ℂ)*z+(b-g*z))=((2*s.re/f)-g.re)*‖z‖^2+product z b := by
    rw [←length_as_product]; unfold product
    simp [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.div_ofReal_re,Complex.div_ofReal_im]
    ring
  rw [id]; nlinarith only [p,sq,mul_nonneg (show 0≤2*s.re/f+1/2-g.re by linarith) (sq_nonneg ‖z‖)]

/-- Explicit radial taper. The right-hand side vanishes at the horizon;
the same bound works for every Re(s)≥0, including imaginary s. -/
theorem backward_bound {E sCoeff g b : ℝ → ℂ} {f : ℝ → ℝ} {H : ℝ} (hp : 0≤H)
    (ec : ContinuousOn E (Icc (0:ℝ) 1)) (tip : E 1=0)
    (fp : ∀x∈Ioo (0:ℝ) 1,0<f x) (sp : ∀x∈Ioo (0:ℝ) 1,0≤(sCoeff x).re)
    (gb : ∀x∈Ioo (0:ℝ) 1,‖g x‖≤1/2) (bb : ∀x∈Ioo (0:ℝ) 1,‖b x‖≤2*H)
    (de : ∀x∈Ioo (0:ℝ) 1,HasDerivAt E (2*sCoeff x/(f x:ℂ)*E x+(b x-g x*E x)) x)
    {u : ℝ} (hu : u∈Icc (0:ℝ) 1) : ‖E u‖^2≤2*H^2*(Real.exp (2*(1-u))-1) := by
  let G:=fun x:ℝ=>Real.exp (2*x)*(‖E x‖^2+2*H^2)
  let d:=fun x:ℝ=>2*sCoeff x/(f x:ℂ)*E x+(b x-g x*E x)
  have der (x:ℝ) (hx:x∈Ioo (0:ℝ) 1) : HasDerivAt G
      (Real.exp (2*x)*(2*‖E x‖^2+4*H^2+2*product (E x) (d x))) x := by
    apply ((((hasDerivAt_id' x).const_mul 2).exp).fun_mul ((length_derivative (de x hx)).add_const _)).congr_deriv
    ring
  have c:ContinuousOn G (Icc (0:ℝ) 1) := by
    unfold G; exact ((continuous_const.mul continuous_id).rexp.continuousOn).mul ((ec.norm.pow 2).add continuousOn_const)
  have mono:MonotoneOn G (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) c
    · intro x hx; rw [interior_Icc] at hx; exact (der x hx).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx; rw [(der x hx).deriv]
      exact mul_nonneg (Real.exp_pos _).le (differential_floor (E x) (sCoeff x) (g x) (b x) (fp x hx) hp (sp x hx) (gb x hx) (bb x hx))
  have m:=mono hu (by norm_num : (1:ℝ)∈Icc 0 1) hu.2
  unfold G at m; rw [tip,norm_zero,zero_pow (by decide : 2≠0),zero_add,mul_one] at m
  have n:0<Real.exp (2*u) := Real.exp_pos _
  have h:‖E u‖^2+2*H^2≤2*H^2*Real.exp (2*(1-u)) := by
    apply (le_of_mul_le_mul_left _ n)
    rw [show Real.exp (2*u)*(2*H^2*Real.exp (2*(1-u)))=Real.exp 2*(2*H^2) by
      calc _=2*H^2*(Real.exp (2*u)*Real.exp (2*(1-u))) := by ring
           _=_ := by rw [←Real.exp_add,show 2*u+2*(1-u)=2 by ring]; ring]
    exact m
  linarith only [h]

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.ElectricJet.Energy
