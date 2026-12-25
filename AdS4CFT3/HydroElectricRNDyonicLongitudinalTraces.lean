import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# Finite-momentum charged RN: the simultaneous electric and metric UV problem

Use the two physical EJL master-source rows (Edalati, Jottar and Leigh,
arXiv:1005.4075, eqs. 4.9, 4.14, 4.16–4.18). The independent Dirichlet
data in this slice are the invariant metric source h and electric source z;
the only metric component turned on is h^t_t=−h/K. The two outputs below
are π^t_t and π_t, **not** a spatial conductivity. The transverse Maxwell
Ward identity and conversion from z to a laboratory E_x are kept separate.
-/
noncomputable section
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal
open Complex

/-- Leading and Robin rows for an ingoing amplitude R; A is its
unscaled UV value, D its actual physical Robin source (B−sA). -/
def traceRow (a K ν c h z P J A D R:ℂ):Prop :=
  R*A= -(3/4:ℂ)*c*P-ν*K*J+a*h/2 ∧
  R*D=K*(-c*h/8-ν*z)

structure Readout where
  energyMetric : ℂ
  energyElectric : ℂ
  densityMetric : ℂ
  densityElectric : ℂ

def Readout.energy (R:Readout) (h z:ℂ):ℂ:=R.energyMetric*h+R.energyElectric*z
def Readout.charge (R:Readout) (h z:ℂ):ℂ:=R.densityMetric*h+R.densityElectric*z

/-- x₁, x₂ are the genuine source-normalized ingoing master traces A/D. -/
def response (a K ν c e x y:ℂ):Readout where
  energyMetric:=K/(6*(c-e))*(c*x-e*y)
  energyElectric:=4*K*ν/(3*(c-e))*(x-y)
  densityMetric:=a/(2*ν*K)+c*e/(8*ν*(c-e))*(y-x)
  densityElectric:=(c*y-e*x)/(c-e)

theorem amplitudes {a K ν c e A B D F:ℂ}
    (hk:K≠0) (hn:ν≠0) (he:c≠e) (d:D≠0) (f:F≠0) (h z:ℂ):
    let R:=response a K ν c e (A/D) (B/F)
    traceRow a K ν c h z (R.energy h z) (R.charge h z) A D (K*(-c*h/8-ν*z)/D) ∧
    traceRow a K ν e h z (R.energy h z) (R.charge h z) B F (K*(-e*h/8-ν*z)/F):=by
  dsimp [traceRow,Readout.energy,Readout.charge,response]
  have ce:c-e≠0:=sub_ne_zero.mpr he
  constructor <;> constructor <;> field_simp [hk,hn,ce,d,f] <;> ring

/-- The two UV rows constrain every ingoing amplitude and both readouts;
no surjectivity or extra response variable is assumed. -/
theorem unique_readout {a K ν c e A B D F h z P J r u:ℂ}
    (hk:K≠0) (hn:ν≠0) (he:c≠e) (d:D≠0) (f:F≠0)
    (first:traceRow a K ν c h z P J A D r)
    (second:traceRow a K ν e h z P J B F u):
    let R:=response a K ν c e (A/D) (B/F)
    P=R.energy h z ∧ J=R.charge h z:=by
  let R:=response a K ν c e (A/D) (B/F)
  obtain ⟨one,two⟩:=amplitudes (a:=a) (A:=A) (B:=B) hk hn he d f h z
  rw [show r=K*(-c*h/8-ν*z)/D from (eq_div_iff d).mpr first.2] at first
  rw [show u=K*(-e*h/8-ν*z)/F from (eq_div_iff f).mpr second.2] at second
  have L:=first.1.symm.trans one.1
  have H:=second.1.symm.trans two.1
  change _= -(3/4:ℂ)*c*(R.energy h z)-ν*K*(R.charge h z)+a*h/2 at L
  change _= -(3/4:ℂ)*e*(R.energy h z)-ν*K*(R.charge h z)+a*h/2 at H
  have eqP:(c-e)*(P-R.energy h z)=0:=by linear_combination (norm:=ring) (-4/3:ℂ)*L+(4/3:ℂ)*H
  have P0:=sub_eq_zero.mp ((mul_eq_zero.mp eqP).resolve_left (sub_ne_zero.mpr he))
  have eqJ:(ν*K)*(J-R.charge h z)=0:=by rw [P0] at L;linear_combination (norm:=ring) -L
  exact ⟨P0,sub_eq_zero.mp ((mul_eq_zero.mp eqJ).resolve_left (mul_ne_zero hn hk))⟩

/-- The subtraction a/(2νK) is the non-normalizable local contact. -/
theorem subtracted_reciprocity {K ν c e:ℂ} (hk:K≠0) (hn:ν≠0)
    (he:c≠e) (a x y:ℂ):
    let R:=response a K ν c e x y
    R.densityMetric-a/(2*ν*K)= -(3*c*e)/(32*K*ν^2)*R.energyElectric:=by
  dsimp [response];field_simp [hk,hn,sub_ne_zero.mpr he];ring

/-- On the actual RN eigenvalue polynomial the cross-susceptibilities
are proportional without an independent mixed-sector radial solution. -/
theorem rn_cross {a K ν c e:ℂ} (hk:K≠0) (hn:ν≠0) (he:c≠e)
    (roots:c*e= -4*a*K) (x y:ℂ):
    let R:=response a K ν c e x y
    R.densityMetric-a/(2*ν*K)=3*a/(8*ν^2)*R.energyElectric:=by
  dsimp only;rw [subtracted_reciprocity hk hn he]
  congr 1;rw [show -(3*c*e)= -(3*(c*e)) by ring,roots];field_simp [hk,hn];ring

/-- EJL (4.16): for Fourier convention exp(−i μ w t+i μ q x),
the laboratory field is E_x=i μ(q a_t+w a_x), and ν=Q²/μ. -/
theorem electric_source {μ a:ℂ} (hm:μ≠0) (q w at_ ax:ℂ):
    let E:=I*μ*(q*at_+w*ax)
    a*q*(q*at_+w*ax)= -I*(a/μ)*q*E:=by
  dsimp only;rw [show -I*(a/μ)*q*(I*μ*(q*at_+w*ax))= -(I*I)*(a/μ*μ)*q*(q*at_+w*ax) by ring,Complex.I_mul_I,div_mul_cancel₀ _ hm];ring

/-- EJL (4.9) at zero h^x_t,h^x_x,h^y_y; density metric contact is
essential when converting π_t to the longitudinal current momentum π_x. -/
theorem spatial_momentum {K q w h j x:ℂ} (hk:K≠0) (hq:q≠0):
    q*x+w*j= -w/2*(-h/K) ↔ x= -(w/q)*j+w/(2*q*K)*h:=by
  constructor <;> intro e
  · field_simp [hq,hk] at e ⊢;linear_combination (norm:=ring) e
  · rw [e];field_simp [hq,hk];ring

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.Longitudinal
