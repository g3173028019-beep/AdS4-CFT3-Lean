import AdS4CFT3.BulkBallBoostedEinstein

/-!
# Actual AdS₄ boundary-boosted slicing chart

A boost is implemented on all boundary coordinates with the FG depth
fixed. The nonsingular coefficient γ²/(1+γ) avoids dividing by v²,
so the rest frame and diagonal velocity are covered uniformly. Every
positive-depth event is reached in each of the six boosted frames.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.BulkBallGravity

def boostD (v : ℝ×ℝ) := (gamma v)^2/(1+gamma v)
def negV (v : ℝ×ℝ) := (-v.1,-v.2)
def horizontal (v : ℝ×ℝ) (p : Four) := v.1*p 1+v.2*p 2
def boostEvent (v : ℝ×ℝ) (p : Four) : Four :=
  ![gamma v*(p 0+horizontal v p),
    p 1+v.1*(boostD v*horizontal v p+gamma v*p 0),
    p 2+v.2*(boostD v*horizontal v p+gamma v*p 0),p 3]

theorem lorentz_coeff {v : ℝ×ℝ} (V : timelike v) :
    gamma v^2*(1-v.1^2-v.2^2)=1 ∧ boostD v*(v.1^2+v.2^2)=gamma v-1 := by
  have H : 0<1-v.1^2-v.2^2 := by unfold timelike at V; linarith
  have W : gamma v^2*(1-v.1^2-v.2^2)=1 := by
    unfold gamma; field_simp [(sqrt_pos.mpr H).ne']; nlinarith only [sq_sqrt H.le]
  have N : 0<1+gamma v := by linarith only [gamma_pos V]
  refine ⟨W,?_⟩; unfold boostD; field_simp [N.ne']; linear_combination -W

theorem inverse_coeff (v : ℝ×ℝ) : gamma (negV v)=gamma v ∧ boostD (negV v)=boostD v := by
  have H : gamma (negV v)=gamma v := by simp [gamma,negV]
  exact ⟨H,by simp [boostD,H]⟩

theorem horizontal_after (v : ℝ×ℝ) (V : timelike v) (p : Four) :
    horizontal v (boostEvent v p)=gamma v*horizontal v p+(v.1^2+v.2^2)*gamma v*p 0 := by
  obtain ⟨_,D⟩:=lorentz_coeff V
  simp [boostEvent,horizontal] at *
  linear_combination (v.1*p 1+v.2*p 2)*D

theorem inverse_boost (v : ℝ×ℝ) (V : timelike v) (p : Four) :
    boostEvent (negV v) (boostEvent v p)=p := by
  obtain ⟨G,D⟩:=lorentz_coeff V
  obtain ⟨G',D'⟩:=inverse_coeff v
  have neg (q:Four) : horizontal (negV v) q= -horizontal v q := by simp [negV,horizontal]; ring
  have hv:=horizontal_after v V p
  have T : boostEvent v p 0=gamma v*(p 0+horizontal v p) := rfl
  have net : boostD (negV v)*horizontal (negV v) (boostEvent v p)+gamma (negV v)*boostEvent v p 0=
      boostD v*horizontal v p+gamma v*p 0 := by
    rw [D',G',neg,hv,T]
    have E : (gamma v)^2-boostD v*gamma v=boostD v := by
      unfold boostD; field_simp [(show 0<1+gamma v by linarith only [gamma_pos V]).ne']; ring
    linear_combination (horizontal v p)*E-(gamma v*p 0)*D
  ext i; fin_cases i
  · change gamma (negV v)*(boostEvent v p 0+horizontal (negV v) (boostEvent v p))=p 0
    rw [G',neg,hv,T]; linear_combination (p 0)*G
  · change boostEvent v p 1+(negV v).1*_=p 1
    rw [net]; simp [boostEvent,negV]
  · change boostEvent v p 2+(negV v).2*_=p 2
    rw [net]; simp [boostEvent,negV]
  · rfl

theorem mod_depth (v:ℝ×ℝ) (p:Four) : boostEvent v p 3=p 3 := rfl
theorem opposite_time (v:ℝ×ℝ) (V:timelike v) : timelike (negV v) := by simpa [timelike,negV] using V
theorem apply_inverse_boost (v:ℝ×ℝ) (V:timelike v) (p:Four) : boostEvent v (boostEvent (negV v) p)=p := by
  simpa [negV] using inverse_boost (negV v) (opposite_time v V) p

theorem proper_time_normal {L z : ℝ} (lp : 0<L) (Z : 0<z) (v : ℝ×ℝ) (t x y : ℝ) :
    HasDerivAt (fun s=>boostEvent v ![t+s*z/L,x,y,z]) (boostNormal L z v) 0 := by
  apply hasDerivAt_pi.mpr; intro i; fin_cases i <;> simp [boostEvent,horizontal,boostNormal,Pi.smul_apply,smul_eq_mul]
  all_goals first
    | apply (((((((hasDerivAt_id' (0:ℝ)).mul_const z).div_const L).const_add t).const_mul (gamma v)).const_add (boostD v*(v.1*x+v.2*y))).const_mul v.1).congr_deriv
    | apply (((((((hasDerivAt_id' (0:ℝ)).mul_const z).div_const L).const_add t).const_mul (gamma v)).const_add (boostD v*(v.1*x+v.2*y))).const_mul v.2).congr_deriv
    | apply ((((((hasDerivAt_id' (0:ℝ)).mul_const z).div_const L).const_add t).add_const _).const_mul (gamma v)).congr_deriv
    | apply ((((((hasDerivAt_id' (0:ℝ)).mul_const z).div_const L).const_add t).const_mul (gamma v)).const_mul _).congr_deriv
    | apply (((((hasDerivAt_id' (0:ℝ)).mul_const z).div_const L).const_mul (gamma v)).const_mul _).congr_deriv
    | exact hasDerivAt_const (0:ℝ) z
  all_goals ring

#print axioms apply_inverse_boost
#print axioms proper_time_normal
end AdS4CFT3.BulkBallGravity
