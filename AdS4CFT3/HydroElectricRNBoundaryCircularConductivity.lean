import AdS4CFT3.HydroElectricRNBoundaryDualityContactGroup
/-!
# Circular conductivity under the oriented Hodge and local Hall maps

On a rotationally invariant homogeneous response the two
circular Fourier channels diagonalize the actual lab graph.
For label + the Hodge rotation acts by
(g c−i b)/(c−i b g), for label − the sign of i reverses.
Real local Hall contact shifts are ±i times a real number.
Both retain strict positive-real admittance and have no
spurious denominator zero. The pure electric/magnetic
exchange takes either circular conductivity to its inverse.
-/
noncomputable section
open Complex Real
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.BoundaryDuality

def exPlus (P:State):ℂ:=P.ex+I*P.ey
def jxPlus (P:State):ℂ:=P.jx+I*P.jy
def exMinus (P:State):ℂ:=P.ex-I*P.ey
def jxMinus (P:State):ℂ:=P.jx-I*P.jy

theorem rotate_circular (c b:ℝ) (P:State):
    exPlus (rotate c b P)=(c:ℂ)*exPlus P-I*(b:ℂ)*jxPlus P∧
    jxPlus (rotate c b P)=(c:ℂ)*jxPlus P-I*(b:ℂ)*exPlus P∧
    exMinus (rotate c b P)=(c:ℂ)*exMinus P+I*(b:ℂ)*jxMinus P∧
    jxMinus (rotate c b P)=(c:ℂ)*jxMinus P+I*(b:ℂ)*exMinus P:=by
  unfold rotate exPlus jxPlus exMinus jxMinus
  constructor
  · ring_nf;rw [I_sq];ring
  constructor
  · ring_nf;rw [I_sq];ring
  constructor
  · ring_nf;rw [I_sq];ring
  · ring_nf;rw [I_sq];ring

theorem contact_circular (t:ℝ) (P:State):
    exPlus (contact t P)=exPlus P∧exMinus (contact t P)=exMinus P∧
    jxPlus (contact t P)=jxPlus P-I*(t:ℂ)*exPlus P∧
    jxMinus (contact t P)=jxMinus P+I*(t:ℂ)*exMinus P:=by
  unfold contact exPlus exMinus jxPlus jxMinus
  refine ⟨rfl,rfl,?_,?_⟩ <;>ring_nf <;>rw [I_sq] <;>ring

def opticalRotatePlus (c b:ℝ) (g:ℂ):ℂ:=((c:ℂ)*g-I*(b:ℂ))/((c:ℂ)-I*(b:ℂ)*g)
def opticalRotateMinus (c b:ℝ) (g:ℂ):ℂ:=((c:ℂ)*g+I*(b:ℂ))/((c:ℂ)+I*(b:ℂ)*g)

lemma optical_plus_den_nonzero {c b:ℝ} (a:c^2+b^2=1) {g:ℂ} (p:0<g.re):
    (c:ℂ)-I*(b:ℂ)*g≠0:=by
  intro z
  have e:=congrArg Complex.im z
  simp [mul_im,mul_re] at e
  have b0:b=0:=e.resolve_right p.ne'
  rw [b0,ofReal_zero,mul_zero,zero_mul,sub_zero] at z
  have c0: c=0:=ofReal_eq_zero.mp z
  rw [c0,b0] at a
  norm_num at a

lemma optical_plus_real {c b:ℝ} (a:c^2+b^2=1) {g:ℂ} (p:0<g.re):
    (opticalRotatePlus c b g).re=g.re/normSq ((c:ℂ)-I*(b:ℂ)*g):=by
  unfold opticalRotatePlus
  rw [Complex.div_re,←add_div]
  congr 1
  simp [mul_re,mul_im]
  linear_combination (norm:=ring) g.re*a

theorem optical_plus_positive {c b:ℝ} (a:c^2+b^2=1) {g:ℂ} (p:0<g.re):
    0<(opticalRotatePlus c b g).re:=by
  rw [optical_plus_real a p]
  exact div_pos p (lt_of_le_of_ne (normSq_nonneg _) (fun e=>optical_plus_den_nonzero a p (normSq_eq_zero.mp e.symm)))

theorem optical_minus_positive {c b:ℝ} (a:c^2+b^2=1) {g:ℂ} (p:0<g.re):
    0<(opticalRotateMinus c b g).re:=by
  have E:opticalRotateMinus c b g=opticalRotatePlus c (-b) g:=by unfold opticalRotateMinus opticalRotatePlus;push_cast;ring
  rw [E]
  apply optical_plus_positive _ p
  simpa using a

theorem actual_circular_rotated_graph {c b:ℝ} (a:c^2+b^2=1) {g:ℂ} (p:0<g.re)
    {P:State} (H:jxPlus P=g*exPlus P):
    jxPlus (rotate c b P)=opticalRotatePlus c b g*exPlus (rotate c b P):=by
  obtain ⟨X,J,_,_⟩:=rotate_circular c b P
  rw [X,J,H]
  unfold opticalRotatePlus
  rw [show (c:ℂ)*exPlus P-I*(b:ℂ)*(g*exPlus P)=((c:ℂ)-I*(b:ℂ)*g)*exPlus P by ring]
  calc
    _=((c:ℂ)*g-I*(b:ℂ))*exPlus P:=by ring
    _=_:=by rw [←mul_assoc,div_mul_cancel₀ _ (optical_plus_den_nonzero a p)]

theorem actual_circular_contact_graph (t:ℝ) {g:ℂ} {P:State} (H:jxPlus P=g*exPlus P):
    jxPlus (contact t P)=(g-I*(t:ℂ))*exPlus (contact t P)∧
    (g-I*(t:ℂ)).re=g.re:=by
  obtain ⟨X,_,J,_⟩:=contact_circular t P
  rw [J,X,H]
  constructor
  · ring
  · simp [mul_re]

theorem circular_dual_inverse {g:ℂ} (p:0<g.re):
    opticalRotatePlus 0 1 g=g⁻¹∧opticalRotateMinus 0 1 g=g⁻¹:=by
  have g0:g≠0:=by intro e;rw [e,zero_re] at p;exact p.false
  constructor
  · unfold opticalRotatePlus; simp; field_simp [g0,I_ne_zero] <;>ring
  · unfold opticalRotateMinus; simp; field_simp [g0,I_ne_zero] <;>ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.BoundaryDuality
