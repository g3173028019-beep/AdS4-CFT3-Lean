import AdS4CFT3.ThermalHairPolarRadialFlux
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Exact symplectic conservation on the open four-dimensional exterior

The three background radial jets which enter are respectively the
gravitational enthalpy first integral, the scalar KG flux, and the
definition of the redshift. Together with the two Einstein rows these
annul the derivative of the actual canonical concomitant point by point.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux
open Set Filter
open scoped Topology

def formCoeffs (c w y : Cell) := polarForm (c 0) (c 1) (c 2) (c 3) (c 4) w y

def coeffs (r d s Z p γ lam z : ℂ) := pack (r^2*Z/2-r*s) (γ*r^2*s*p) (-lam*d*s/(4*z)) (z*r^2) (2*γ)
def coeffsPrime (r d Z V γ lam z : ℂ) := pack d (γ*r^2*d*V) (-lam*d*Z/(4*z)) (2*z*r) 0

theorem form_jet {t : ℝ} {a w y : ℝ→Cell} {A W Y : Cell}
    (ja : ∀i,HasDerivAt (fun r=>a r i) (A i) t)
    (jw : ∀i,HasDerivAt (fun r=>w r i) (W i) t)
    (jy : ∀i,HasDerivAt (fun r=>y r i) (Y i) t) :
    HasDerivAt (fun r=>formCoeffs (a r) (w r) (y r))
      (formCoeffs A (w t) (y t)+formCoeffs (a t) W (y t)+formCoeffs (a t) (w t) Y) t := by
  have altJ (i j : Fin 5) :=((jw i).fun_mul (jy j)).fun_sub ((jw j).fun_mul (jy i))
  have symJ (i j : Fin 5) :=((jw i).fun_mul (jy j)).fun_add ((jw j).fun_mul (jy i))
  have q0:=(ja 0).fun_mul (altJ 0 2);have q1:=(ja 1).fun_mul (altJ 0 3)
  have q2:=(ja 2).fun_mul (symJ 0 1);have q3:=(ja 3).fun_mul (symJ 1 2)
  have q4:=(ja 4).fun_mul (altJ 3 4)
  apply ((((q0.fun_add q1).fun_add q2).fun_add q3).fun_add q4).congr_deriv
  dsimp [formCoeffs,polarForm,alt,symm];ring

structure Background (R : ℝ) (d s Z p b : ℝ→ℂ) : Prop where
  radius : 0<R
  positiveSpeed : ∀r,R<r → s r≠0
  enthalpy : ∀r,R<r → HasDerivAt (fun r : ℝ=>(r:ℂ)^2*Z r/2-(r:ℂ)*s r) (d r) r
  scalar : ∀r,R<r → HasDerivAt (fun r : ℝ=>(r:ℂ)^2*s r*p r) ((r:ℂ)^2*d r*b r) r
  redshift : ∀r,R<r → HasDerivAt (fun r=>d r*s r) (d r*Z r) r

structure OnShell (R : ℝ) (d s Z p b mass : ℝ→ℂ) (γ lam z : ℂ) (w : ℝ→Cell) : Prop where
  wave : ∀r,R<r → ∀i,HasDerivAt (fun r=>w r i) (velocity r (d r) (s r) (Z r) (p r) (b r) (mass r) γ lam z (w r) i) r
  hamiltonian : ∀r,R<r → diagonal r (d r) (s r) (Z r) (p r) (b r) γ lam z (w r)=0

variable {R : ℝ} {d s Z p b mass : ℝ→ℂ} {γ lam z : ℂ}

theorem Background.coeff_jet (G : Background R d s Z p b) {t : ℝ} (e : R<t) (γ lam z : ℂ) :
    ∀i,HasDerivAt (fun r : ℝ=>coeffs r (d r) (s r) (Z r) (p r) γ lam z i)
      (coeffsPrime t (d t) (Z t) (b t) γ lam z i) t := by
  have jc:HasDerivAt (fun r : ℝ=>(r:ℂ)) 1 t:=by simpa using (hasDerivAt_id' t).ofReal_comp
  intro i;fin_cases i <;> dsimp [coeffs,coeffsPrime,pack]
  · exact G.enthalpy t e
  · convert (G.scalar t e).const_mul γ using 1 <;> first | (funext r;ring) | ring
  · convert ((G.redshift t e).const_mul (-lam)).div_const (4*z) using 1 <;> first | (funext r;ring) | ring
  · apply ((jc.fun_pow 2).const_mul z).congr_deriv;ring
  · exact hasDerivAt_const _ _

def value (d s Z p : ℝ→ℂ) (γ lam z : ℂ) (w y : ℝ→Cell) (r : ℝ) :=
  redPair r (d r) (s r) (Z r) (p r) γ lam z (w r) (y r)

theorem current_zero_jet (G : Background R d s Z p b) {w y : ℝ→Cell}
    (W : OnShell R d s Z p b mass γ lam z w) (Y : OnShell R d s Z p b mass γ lam (-z) y)
    (nz : z≠0) {t : ℝ} (e : R<t) : HasDerivAt (value d s Z p γ lam z w y) 0 t := by
  have J:=form_jet (G.coeff_jet e γ lam z) (W.wave t e) (Y.wave t e)
  apply J.congr_deriv
  exact on_shell_cancellation (Complex.ofReal_ne_zero.mpr (G.radius.trans e).ne') (G.positiveSpeed t e) nz
    (d t) (Z t) (p t) (b t) (mass t) γ lam (w t) (y t) (W.hamiltonian t e) (Y.hamiltonian t e)

theorem current_const (G : Background R d s Z p b) {w y : ℝ→Cell}
    (W : OnShell R d s Z p b mass γ lam z w) (Y : OnShell R d s Z p b mass γ lam (-z) y) (nz : z≠0)
    {x t : ℝ} (hx : R<x) (ht : R<t) : value d s Z p γ lam z w y x=value d s Z p γ lam z w y t := by
  apply isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi _ _ hx ht
  · exact fun r e=>(current_zero_jet G W Y nz e).differentiableAt.differentiableWithinAt
  · exact fun r e=>(current_zero_jet G W Y nz e).deriv

theorem match_ends (G : Background R d s Z p b) {w y : ℝ→Cell}
    (W : OnShell R d s Z p b mass γ lam z w) (Y : OnShell R d s Z p b mass γ lam (-z) y) (nz : z≠0)
    {a k : ℂ} (H : Tendsto (value d s Z p γ lam z w y) (𝓝[>]R) (𝓝 a))
    (B : Tendsto (value d s Z p γ lam z w y) atTop (𝓝 k)) : a=k := by
  let v:=value d s Z p γ lam z w y
  have e (x : ℝ) (ex : R<x) : v x=v (R+1):=current_const G W Y nz ex (lt_add_one R)
  have he : v=ᶠ[𝓝[>]R] fun _=>v (R+1):=by filter_upwards [self_mem_nhdsWithin] with x ex using e x ex
  have be : v=ᶠ[atTop] fun _=>v (R+1):=by filter_upwards [eventually_gt_atTop R] with x ex using e x ex
  exact (tendsto_nhds_unique H (tendsto_const_nhds.congr' he.symm)).trans
    (tendsto_nhds_unique B (tendsto_const_nhds.congr' be.symm)).symm

#print axioms current_const
#print axioms match_ends
end AdS4CFT3.Scalar.Thermal.Polar.Flux
