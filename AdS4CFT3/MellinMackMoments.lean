import AdS4CFT3.MellinExchangeMoment
/-! # Every polynomial Mack moment from the actual crossed Barnes integral
In the rising-factorial basis the two required functionals are elementary:
n!/(n+1), and −π n!/(2n+1). No truncation in exchanged descendants. -/
namespace AdS4CFT3.MellinMackMoments
open Real MeasureTheory BarnesProfile BarnesAsym BarnesFirst MellinExchangeMoment MellinScalarTower
noncomputable section
def rise (z:ℂ):ℕ→ℂ
  | 0=>1
  | n+1=>(z+n)*rise z n
theorem addNatG {a:ℝ}(ha:0<a) (y:ℝ) (n:ℕ):G (a+n) y=rise (z a y) n*G a y:=by
  induction n with
  | zero=>simp [rise]
  | succ n ih=>
    rw [Nat.cast_succ,←add_assoc,plus _ _ (by positivity),ih,rise,show z (a+↑n) y=z a y+n by unfold z;push_cast;ring];ring
def kn (n:ℕ):=P (1/4+(n:ℝ)) (1/4) (3/4) (3/4)
def xn (n:ℕ):=P (1/4+(n:ℝ)) (1/4) (3/4) (1/4)
theorem weights (n:ℕ) (y:ℝ):
    kn n y=rise (z (1/4) y) n*K₀ y ∧ xn n y=rise (z (1/4) y) n*X y:=by
  unfold kn xn K₀ X P;rw [addNatG (by norm_num) y n];constructor <;>ring

theorem factorial_moment (n:ℕ): B (kn n)=(n.factorial:ℂ)/((n:ℂ)+1) ∧
    B (xn n)=(n.factorial:ℂ)*(sqrt π:ℂ)/((n:ℂ)+1/2):=by
  have h₀:0<(1/4:ℝ)+(n:ℝ):=by positivity
  have hN: Gamma ((n:ℝ)+1)=(n.factorial:ℝ):=Real.Gamma_nat_eq_factorial n
  have hS:Gamma ((n:ℝ)+2)=((n:ℝ)+1)*(n.factorial:ℝ):=by
    rw [show (n:ℝ)+2=((n:ℝ)+1)+1 by ring,Gamma_add_one (by positivity),hN]
  have hH:Gamma ((n:ℝ)+3/2)=((n:ℝ)+1/2)*Gamma ((n:ℝ)+1/2):=by
    rw [show (n:ℝ)+3/2=((n:ℝ)+1/2)+1 by ring,Gamma_add_one (by positivity)]
  have hg:Gamma ((n:ℝ)+1/2)≠0:=(Gamma_pos_of_pos (by positivity)).ne'
  constructor
  · rw [kn,barnes h₀ (by norm_num) (by norm_num) (by norm_num)]
    unfold val
    rw [show (1/4:ℝ)+n+3/4=n+1 by ring,show (1/4:ℝ)+3/4=1 by norm_num,
      show (1/4:ℝ)+n+1/4+3/4+3/4=n+2 by ring,hN,hS,Gamma_one]
    push_cast;field_simp [show (n.factorial:ℂ)≠0 by exact_mod_cast n.factorial_ne_zero]
  · rw [xn,barnes h₀ (by norm_num) (by norm_num) (by norm_num)]
    unfold val
    rw [show (1/4:ℝ)+n+3/4=n+1 by ring,show (1/4:ℝ)+1/4=1/2 by norm_num,
      show (1/4:ℝ)+n+1/4=n+1/2 by ring,show (1/4:ℝ)+3/4=1 by norm_num,
      show (n:ℝ)+1/2+3/4+1/4=n+3/2 by ring,hN,hH,Gamma_one,Gamma_one_half_eq]
    push_cast;field_simp [show (Gamma ((n:ℝ)+1/2):ℂ)≠0 by exact_mod_cast hg]

theorem moments (n:ℕ):
    B (fun y=>rise (z (1/4) y) n*K₀ y)=(n.factorial:ℂ)/((n:ℂ)+1) ∧
    B (fun y=>rise (z (1/4) y) n*(K₀ y*F (line y)))= -(π:ℂ)*n.factorial/(2*(n:ℂ)+1):=by
  constructor
  · rw [show (fun y=>rise (z (1/4) y) n*K₀ y)=kn n from funext (fun y=>(weights n y).1.symm)];exact (factorial_moment n).1
  · have e (y:ℝ):rise (z (1/4) y) n*(K₀ y*F (line y))= -(sqrt π:ℂ)/2*xn n y:=by
      rw [master_product,(weights n y).2];ring
    simp_rw [e];unfold B;rw [integral_const_mul]
    change _=_
    have hh:((1/(2*π):ℝ):ℂ)*(∫ y:ℝ,xn n y)=(n.factorial:ℂ)*(sqrt π:ℂ)/((n:ℂ)+1/2):=(factorial_moment n).2
    calc
      _ = -(sqrt π:ℂ)/2*(((1/(2*π):ℝ):ℂ)*(∫ y:ℝ,xn n y)):=by ring
      _ = _:=by rw [hh];have hs:=congrArg Complex.ofReal (Real.sq_sqrt pi_pos.le);push_cast at hs
                have hn:2*(n:ℂ)+1≠0:=by exact_mod_cast (show 2*(n:ℝ)+1≠0 by positivity)
                have hn':(n:ℂ)+1/2≠0:=by intro h;apply hn;linear_combination 2*h
                field_simp [hn,hn'];linear_combination -hs
#print axioms moments
end
end AdS4CFT3.MellinMackMoments
