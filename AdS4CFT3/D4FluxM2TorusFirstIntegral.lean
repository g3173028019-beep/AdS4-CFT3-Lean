import AdS4CFT3.D4FluxM2TorusCalibration
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Integrating the giant-torus calibration through a latitude turn

Use x=log r, not a graph over θ. The first integral of the positive-winding
M2 first-order equation is
  log(sin θ) − [(1/2+1/(4w)) log(1+exp(2x))−x] = const.
The equivalence below holds through points where r²=2w or dθ=0, since it
does not divide by either of these quantities. It only requires w>0 and
that the physical meridian avoids the polar axis. The large-r and small-r
tails and the unique radial minimum control the closed torus branch. -/
noncomputable section
namespace AdS4CFT3.D4FluxM2TorusFirstIntegral
open Real Set
open D4FluxM2TorusCalibration (g defect)
def a (w:ℝ):ℝ:=1/2+1/(4*w)
def shape (w x:ℝ):ℝ:=a w*log (1+exp (2*x))-x
def slope (w x:ℝ):ℝ:=(exp (2*x)-2*w)/(2*w*(1+exp (2*x)))
def pivot (w:ℝ):ℝ:=log (2*w)/2
def amplitude (w C x:ℝ):ℝ:=exp (shape w x-C)
theorem shape_jet {w:ℝ} (h:0<w) (x:ℝ) : HasDerivAt (shape w) (slope w x) x := by
  have d:HasDerivAt (fun y:ℝ=>2*y) 2 x:=by simpa using (hasDerivAt_id' x).const_mul 2
  have e:=((((d.exp.const_add 1).log (by positivity : 1+exp (2*x)≠0)).const_mul (a w)).sub (hasDerivAt_id' x))
  convert e using 1 <;> first | rfl | (unfold a slope;field_simp [h.ne',(by positivity:1+exp (2*x)≠0)];ring)
theorem shape_continuous (w:ℝ):Continuous (shape w) := by
  unfold shape
  apply Continuous.sub _ continuous_id;apply Continuous.mul continuous_const
  exact (continuous_const.add (Real.continuous_exp.comp (continuous_const.mul continuous_id))).log fun x=>by change 1+exp (2*x)≠0;positivity
theorem exp_pivot {w:ℝ} (h:0<w):exp (2*pivot w)=2*w := by
  rw [pivot,show 2*(log (2*w)/2)=log (2*w) by ring,exp_log (by positivity)]
theorem slope_neg {w:ℝ} (h:0<w) {x:ℝ} : slope w x<0 ↔ x<pivot w := by
  unfold slope
  rw [div_lt_iff₀ (by positivity),zero_mul,sub_neg,← exp_pivot h,exp_lt_exp];constructor <;>intro z <;> linarith
theorem slope_pos {w:ℝ} (h:0<w) {x:ℝ} : 0<slope w x ↔ pivot w<x := by
  unfold slope
  rw [lt_div_iff₀ (by positivity),zero_mul,sub_pos,←exp_pivot h,exp_lt_exp];constructor <;>intro z <;> linarith
theorem slope_zero {w:ℝ} (h:0<w) {x:ℝ} : slope w x=0 ↔ x=pivot w := by
  constructor
  · intro z;rcases lt_trichotomy x (pivot w) with v|v|v
    · exact False.elim ((ne_of_lt ((slope_neg h).mpr v)) z)
    · exact v
    · exact False.elim ((ne_of_gt ((slope_pos h).mpr v)) z)
  · rintro rfl;simp [slope,exp_pivot h]
theorem branches {w:ℝ} (h:0<w) :
    StrictAntiOn (shape w) (Iic (pivot w)) ∧ StrictMonoOn (shape w) (Ici (pivot w)) := by
  constructor
  · apply strictAntiOn_of_deriv_neg (convex_Iic _) (shape_continuous w).continuousOn
    intro x hx;rw [(shape_jet h x).deriv];exact (slope_neg h).mpr (by simpa using hx)
  · apply strictMonoOn_of_deriv_pos (convex_Ici _) (shape_continuous w).continuousOn
    intro x hx;rw [(shape_jet h x).deriv];exact (slope_pos h).mpr (by simpa using hx)
theorem lower {w:ℝ} (h:0<w) (x:ℝ) : shape w (pivot w)≤shape w x := by
  obtain ⟨l,r⟩:=branches h
  rcases le_total x (pivot w) with lo|hi
  · exact l.antitoneOn lo self_mem_Iic lo
  · exact r.monotoneOn self_mem_Ici hi hi
theorem tails {w:ℝ} (h:0<w) (x:ℝ) : -x≤shape w x ∧ x/(2*w)≤shape w x := by
  have ap:0≤a w:=by unfold a;positivity
  have log0:0≤log (1+exp (2*x)):=log_nonneg (by linarith [Real.exp_pos (2*x)])
  have logx:2*x≤log (1+exp (2*x)):=by
    calc
      2*x=log (exp (2*x)):=(log_exp _).symm
      _≤_:=log_le_log (exp_pos _) (by linarith)
  have e:a w*(2*x)-x=x/(2*w):=by unfold a;field_simp [h.ne'];ring
  unfold shape;constructor
  · linarith [mul_nonneg ap log0]
  · rw [←e];linarith [mul_le_mul_of_nonneg_left logx ap]

theorem radial_square (x:ℝ):exp (2*x)=(exp x)^2:=by rw [show 2*x=x+x by ring,exp_add,pow_two]
theorem first_jet {w:ℝ} (h:0<w) {x θ:ℝ→ℝ} {dx dθ t:ℝ}
    (rx:HasDerivAt x dx t) (rt:HasDerivAt θ dθ t) (s:0<sin (θ t)) :
    HasDerivAt (fun u=>log (sin (θ u))-shape w (x u))
      (cos (θ t)*dθ/sin (θ t)-slope w (x t)*dx) t := by
  exact (rt.sin.log s.ne').sub ((shape_jet h _).comp t rx)
theorem exact_form {w:ℝ} (h:0<w) (x θ dx dθ:ℝ) (s:0<sin θ) :
    defect (exp x) θ (exp x*dx) dθ w=
      -2*w*exp x*g (exp x)*sin θ*(cos θ*dθ/sin θ-slope w x*dx) := by
  unfold defect slope g;rw [radial_square];field_simp [s.ne',h.ne',(by positivity:1+(exp x)^2≠0)];ring
theorem integrated {w:ℝ} (h:0<w) (x θ dx dθ:ℝ→ℝ)
    (rx:∀t,HasDerivAt x (dx t) t) (rt:∀t,HasDerivAt θ (dθ t) t)
    (s:∀t,0<sin (θ t)) :
    (∀t,defect (exp (x t)) (θ t) (exp (x t)*dx t) (dθ t) w=0) ↔
      ∃ C:ℝ,∀t,sin (θ t)=amplitude w C (x t) := by
  let F:=fun t=>log (sin (θ t))-shape w (x t)
  have fjet t:=first_jet h (rx t) (rt t) (s t)
  have zjet (t:ℝ):defect (exp (x t)) (θ t) (exp (x t)*dx t) (dθ t) w=0 ↔ deriv F t=0:=by
    rw [exact_form h _ _ _ _ (s t)]
    change _ ↔ deriv (fun u=>log (sin (θ u))-shape w (x u)) t=0
    rw [(fjet t).deriv,mul_eq_zero]
    have negative:-2*w*exp (x t)*g (exp (x t))*sin (θ t)≠0:=by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h.ne')
        (exp_pos _).ne') (D4FluxM2TorusCalibration.positive_g _).ne') (s t).ne'
    simp only [negative,false_or]
  constructor
  · intro eq;refine ⟨-F 0,?_⟩;intro t
    have equal:=is_const_of_deriv_eq_zero (fun t=>(fjet t).differentiableAt)
      (fun t=>(zjet t).mp (eq t)) t 0
    change F t=F 0 at equal
    have k:shape w (x t)- -F 0=log (sin (θ t)):=by dsimp [F] at equal ⊢;linarith
    rw [amplitude,k,exp_log (s t)]
  · rintro ⟨C,p⟩ t;apply (zjet t).mpr
    have eq:F=fun _=> -C:=by funext t;unfold F;rw [p t,amplitude,Real.log_exp];ring
    rw [eq,deriv_const]
end AdS4CFT3.D4FluxM2TorusFirstIntegral
#print axioms AdS4CFT3.D4FluxM2TorusFirstIntegral.integrated
#print axioms AdS4CFT3.D4FluxM2TorusFirstIntegral.branches
