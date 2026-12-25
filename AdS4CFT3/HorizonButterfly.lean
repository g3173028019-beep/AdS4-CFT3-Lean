import AdS4CFT3.HorizonEquation
import AdS4CFT3.HorizonShell
import AdS4CFT3.HorizonKruskal
/-! # Independent null-shell and Einstein-horizon determinations of the speed
A Kruskal boost amplifies a horizon shift by exp(κt). The screened planar
front travels with κ/m. These are classical gravitational statements,
not a computation of a boundary OTOC or a pole/zero crossing. -/
noncomputable section
open Real
namespace AdS4CFT3.Planar.Hor
def boost(κ t:ℝ)(uv:ℝ×ℝ):ℝ×ℝ:=(Real.exp (-κ*t)*uv.1,Real.exp (κ*t)*uv.2)
def shift(H:ℝ)(uv:ℝ×ℝ):ℝ×ℝ:=(uv.1,uv.2+H)
theorem boosted_shift(κ t H:ℝ)(uv:ℝ×ℝ):
  boost κ t (shift H (boost κ (-t) uv))=shift (Real.exp (κ*t)*H) uv:=by
  ext <;> simp [boost,shift,mul_add,←mul_assoc,←Real.exp_add] <;> ring_nf <;> simp
def greenMode(m p x:ℝ):=Real.exp (-(Real.sqrt (m^2+p^2))*|x|)/(2*Real.sqrt (m^2+p^2))
def rightMode(z x:ℝ):=Real.exp (-z*x)/(2*z)
def leftMode(z x:ℝ):=Real.exp (z*x)/(2*z)
lemma rightD {z:ℝ}(h:z≠0)(x:ℝ):HasDerivAt (rightMode z) (-(Real.exp (-z*x))/2) x:=by
  have p:=((hasDerivAt_id' x).const_mul (-z)).exp
  apply (p.div_const (2*z)).congr_deriv;field_simp[h] <;> ring
lemma leftD {z:ℝ}(h:z≠0)(x:ℝ):HasDerivAt (leftMode z) (Real.exp (z*x)/2) x:=by
  have p:=((hasDerivAt_id' x).const_mul z).exp
  apply (p.div_const (2*z)).congr_deriv;field_simp[h] <;> ring
/-- Unit Fourier-mode source: both branches join continuously, normal
derivative jumps by −1. Thus (−∂x²+z²)G has a unit delta source. -/
theorem mode_jump {z:ℝ}(h:z≠0):rightMode z 0=leftMode z 0 ∧
    deriv (rightMode z) 0-deriv (leftMode z) 0= -1:=by
  rw [(rightD h 0).deriv,(leftD h 0).deriv];norm_num [rightMode,leftMode]
lemma rightODE {z:ℝ}(h:z≠0)(x:ℝ):
    deriv (deriv (rightMode z)) x=z^2*rightMode z x:=by
  have d:(deriv (rightMode z))=(fun x=> -(Real.exp (-z*x))/2):=funext fun t=>(rightD h t).deriv
  rw [d]
  have hh:HasDerivAt (fun t:ℝ=> -(Real.exp (-z*t))/2) (-(Real.exp (-z*x)*(-z))/2) x:=by
    simpa only [Pi.neg_apply,mul_one] using ((((hasDerivAt_id' x).const_mul (-z)).exp.neg).div_const 2)
  rw [hh.deriv];unfold rightMode;field_simp [h] <;> ring
lemma leftODE {z:ℝ}(h:z≠0)(x:ℝ):
    deriv (deriv (leftMode z)) x=z^2*leftMode z x:=by
  have d:(deriv (leftMode z))=(fun x=> Real.exp (z*x)/2):=funext fun t=>(leftD h t).deriv
  rw [d,((((hasDerivAt_id' x).const_mul z).exp).div_const 2).deriv]
  unfold leftMode;field_simp [h] <;> ring
def front(κ m t x:ℝ):=Real.exp (κ*t)*Real.exp (-m*|x|)
def vB(a:ℝ):=kap a/screening a
lemma front_level{κ m t:ℝ}(k:0<κ)(h:0<m)(t0:0≤t):front κ m t ((κ/m)*t)=1:=by
  unfold front;rw [abs_of_nonneg (by positivity),←Real.exp_add]
  convert Real.exp_zero using 2;field_simp [h.ne'];ring
theorem shell_equation{a:ℝ}(ha:a<3)(V H:ℝ)(g:Shell.S2→ℝ)(dh:Shell.S2→Shell.S2→ℝ):
 let A:=Kruskal.nullCoef ha 0
 let B:=Kruskal.warp ha 0
 let Ap:=deriv (Kruskal.nullCoef ha) 0
 let Bp:=deriv (Kruskal.warp ha) 0
 Shell.trace A B Ap Bp (V+H) g dh-Shell.trace A B Ap Bp V (fun _=>0) (fun _ _=>0)=
   dh 0 0+dh 1 1-(screening a)^2*H:=by
  dsimp only
  rw [Shell.expansion_jump,Kruskal.screening_mass ha,(Kruskal.horizon_coeffs ha).2.1]
  unfold screening kap;rw [Real.sq_sqrt (by linarith)];ring
theorem velocity {a:ℝ}(h:a<3):
    0<vB a ∧ (vB a)^2=(3-a)/4 ∧ (vB a)^2=π*DC.temp a ∧
    (∀t:ℝ,0≤t→front (kap a) (screening a) t (vB a*t)=1):=by
  have k:0<kap a:=by unfold kap;linarith
  have m:0<screening a:=Real.sqrt_pos.2 (by linarith)
  have m2:(screening a)^2=3-a:=Real.sq_sqrt (by linarith)
  have v:(vB a)^2=(3-a)/4:=by unfold vB;rw [div_pow,m2];unfold kap;field_simp [show 3-a≠0 by linarith] <;> ring
  refine ⟨div_pos k m,v,?_,fun t ht=>front_level k m ht⟩
  rw [v];unfold DC.temp;field_simp [Real.pi_ne_zero] <;> ring
end AdS4CFT3.Planar.Hor
