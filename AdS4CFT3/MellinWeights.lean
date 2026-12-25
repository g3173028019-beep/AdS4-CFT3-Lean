import AdS4CFT3.MellinScalarTower
import Mathlib.Algebra.BigOperators.Intervals

/-! # Reconcile the three published Mellin spin numerators and Gamma factors
Chester arXiv:1803.01379, eq.(19), ordinary conventions s+t+u=4. -/
namespace AdS4CFT3.MellinWeights
open Real BallJacobi JacobiNorm MellinScalarTower
noncomputable section

theorem reverse (m:ℕ) : rising (1/2-m) m=(-1:ℝ)^m*rising (1/2) m :=by
  unfold rising
  rw [←Finset.prod_range_reflect (fun j:ℕ=>(1/2:ℝ)+j) m]
  have he j (hj:j∈Finset.range m) : (1/2:ℝ)-m+j=(-1)*((1/2:ℝ)+(m-1-j:ℕ)) :=by
    have hh : m-1-j+j+1=m :=by have:=Finset.mem_range.mp hj;omega
    have hh': ((m-1-j:ℕ):ℝ)+j+1=m:=by exact_mod_cast hh
    linarith
  rw [Finset.prod_congr rfl he,Finset.prod_mul_distrib];simp

def scalarWeight (m:ℕ) := sqrt π*(rising (1/2-m) m)^2/(m.factorial*Gamma (m+1/2))
def vectorWeight (m:ℕ) := sqrt π/2*(rising (1/2-m) m)^2/(m.factorial*Gamma (m+3/2))
def tensorWeight (m:ℕ) := 3*sqrt π/4*(rising (1/2-m) m)^2/(m.factorial*Gamma (m+5/2))

theorem positiveSquare (m:ℕ) : (rising (1/2-m) m)^2=(rising (1/2) m)^2 := by
  rw [reverse,mul_pow,←pow_mul,show m*2=2*m by omega,pow_mul];norm_num

theorem weights (m:ℕ) :
    scalarWeight m=weight m ∧ vectorWeight m=weight m/pole m ∧
    tensorWeight m=3*weight m/(pole m*(pole m+2)) := by
  have hp : 0<rising (1/2) m := rising_pos (by norm_num) m
  have hγ : Gamma (m+1/2)=rising (1/2) m*sqrt π := by
    rw [rising_gamma (by norm_num),Real.Gamma_one_half_eq,add_comm (1/2:ℝ)]
    field_simp [Real.sqrt_pos.mpr pi_pos |>.ne']
  have h3 : Gamma (m+3/2)=(m+1/2)*Gamma (m+1/2) := by
    rw [show (m:ℝ)+3/2=(m+1/2)+1 by ring,Gamma_add_one (by positivity)]
  have h5 : Gamma (m+5/2)=(m+3/2)*Gamma (m+3/2):=by
    rw [show (m:ℝ)+5/2=(m+3/2)+1 by ring,Gamma_add_one (by positivity)]
  simp only [scalarWeight,vectorWeight,tensorWeight,positiveSquare,h5,h3,hγ,weight,pole]
  constructor
  · field_simp [hp.ne',sqrt_pos.mpr pi_pos |>.ne']
  · constructor <;>field_simp [hp.ne',sqrt_pos.mpr pi_pos |>.ne',show (m:ℝ)+1/2≠0 by positivity,
      show (m:ℝ)+3/2≠0 by positivity,show 2*(m:ℝ)+1≠0 by positivity,show 2*(m:ℝ)+1+2≠0 by positivity] <;>ring

def N (p s w:ℂ) :=p*(p+2)-4*s*p+2*s^2+2*w^2
theorem published (m:ℕ) {s t u:ℂ} (h:s+t+u=4) :
    2*t+s-4=t-u ∧
    4*(m:ℂ)^2-8*m*s+8*m+4*s^2+8*s*t-20*s+8*t^2-32*t+35=N (pole m) s (t-u) := by
  have hu:u=4-s-t:=by linear_combination h
  rw [hu];unfold N pole;push_cast;constructor <;>ring

/-- At the m-th exchanged pole the spin-two numerator is the symmetric
quadratic 2(t−u)²+1−4m²; the spin-one numerator changes sign. -/
theorem onShell (m:ℕ) (w:ℂ) : N (pole m) (pole m) w=2*w^2+1-4*(m:ℂ)^2 :=by
  unfold N pole;push_cast;ring

#print axioms weights
end
end AdS4CFT3.MellinWeights
