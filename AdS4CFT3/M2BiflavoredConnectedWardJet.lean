import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
/-! # Connected mixed Ward susceptibility with two parity-even sources
The two-real-mass deformations have independent reflection symmetries.
One must differentiate log Z itself near the undefeated vacuum, not simply
divide the four-point integral by Z(0). Here the near-origin denominator
is obtained from continuity and Z(0,0) ≠ 0: global positivity at real
FI is unnecessary. In particular this argument does not divide by the
oscillatory partition at generic chemical potential. -/
noncomputable section
open scoped Topology
namespace AdS4CFT3.M2ConnectedMass
open Filter Real

theorem derivative_of_even_at_origin {f:ℝ→ℝ}{p:ℝ}
    (even:∀u,f (-u)=f u)(D:HasDerivAt f p 0):p=0:=by
  have E:(fun u:ℝ=>f (-u))=f:=funext even
  have D0:=congrArg (fun g:ℝ→ℝ=>deriv g 0) E
  change deriv (fun u:ℝ=>f (-u)) 0=deriv f 0 at D0
  rw [deriv_comp_neg,neg_zero,D.deriv] at D0;linarith

theorem log_second_at_stationary {f P:ℝ→ℝ}{q:ℝ}
    (d:∀x,HasDerivAt f (P x) x)(dd:HasDerivAt P q 0)
    (stationary:P 0=0)(nz:f 0≠0):
    deriv (deriv (fun x=>Real.log (f x))) 0=q/f 0:=by
  have near:∀ᶠx in 𝓝 (0:ℝ),f x≠0:=(d 0).continuousAt.eventually_ne nz
  have D:deriv (fun x=>Real.log (f x))=ᶠ[𝓝 0](fun x=>P x/f x):=by
    filter_upwards [near] with x hx;exact ((d x).log hx).deriv
  rw [D.deriv_eq]
  change deriv (P/f) 0=_
  rw [(dd.div (d 0) nz).deriv,stationary]
  field_simp [nz] <;>ring

theorem stationary_quotient_second {f g F G:ℝ→ℝ}{ff gg:ℝ}
    (df:∀x,HasDerivAt f (F x) x)(dg:∀x,HasDerivAt g (G x) x)
    (ddf:HasDerivAt F ff 0)(ddg:HasDerivAt G gg 0)
    (fzero:F 0=0)(gzero:G 0=0)(nz:g 0≠0):
    deriv (deriv (fun x=>f x/g x)) 0=ff/g 0-(f 0)*(gg/(g 0)^2):=by
  have near:∀ᶠx in 𝓝 (0:ℝ),g x≠0:=(dg 0).continuousAt.eventually_ne nz
  have D:deriv (fun x=>f x/g x)=ᶠ[𝓝 0](fun x=>(F x*g x-f x*G x)/(g x)^2):=by
    filter_upwards [near] with x hx;exact ((df x).div (dg x) hx).deriv
  have E:=(((ddf.mul (dg 0)).sub ((df 0).mul ddg)).div ((dg 0).pow 2) (pow_ne_zero 2 nz)).deriv
  rw [D.deriv_eq]
  change deriv ((F*g-f*G)/g^2) 0=_
  rw [E];simp only [Pi.pow_apply,Pi.mul_apply,Pi.sub_apply,fzero,gzero];field_simp [nz] <;>ring

/-- J_rs is the partial with r mB and s mA insertions. Only the orders
appearing in the raw fourth cumulant are needed. G may vanish outside
a neighborhood of the origin. -/
theorem connected_22_of_even (G:ℝ→ℝ→ℝ)(J10 J20 J12 J22:ℝ→ℝ)(J01 J02:ℝ→ℝ→ℝ)
    (Da:∀a b,HasDerivAt (fun u=>G u b) (J01 a b) a)
    (Daa:∀b,HasDerivAt (fun u=>J01 u b) (J02 0 b) 0)
    (Db:∀b,HasDerivAt (G 0) (J10 b) b)(Dbb:HasDerivAt J10 (J20 0) 0)
    (Dbaa:∀b,HasDerivAt (J02 0) (J12 b) b)(Dbbaa:HasDerivAt J12 (J22 0) 0)
    (parA:∀u b,G (-u) b=G u b)(parB:∀b,G 0 (-b)=G 0 b)
    (parBaa:∀b,J02 0 (-b)=J02 0 b)(nz:G 0 0≠0):
    deriv (deriv (fun b=>deriv (deriv (fun a=>Real.log (G a b))) 0)) 0=
      J22 0/G 0 0-(J02 0 0)*(J20 0/(G 0 0)^2):=by
  have near:∀ᶠb in 𝓝 (0:ℝ),G 0 b≠0:=(Db 0).continuousAt.eventually_ne nz
  have ratios:(fun b=>deriv (deriv (fun a=>Real.log (G a b))) 0)=ᶠ[𝓝 0]
      (fun b=>J02 0 b/G 0 b):=by
    filter_upwards [near] with b hb
    exact log_second_at_stationary (fun x=>Da x b) (Daa b)
      (derivative_of_even_at_origin (fun u=>parA u b) (Da 0 b)) hb
  rw [ratios.deriv.deriv_eq]
  exact stationary_quotient_second Dbaa Db Dbbaa Dbb
    (derivative_of_even_at_origin parBaa (Dbaa 0)) (derivative_of_even_at_origin parB (Db 0)) nz

#print axioms connected_22_of_even
end AdS4CFT3.M2ConnectedMass

