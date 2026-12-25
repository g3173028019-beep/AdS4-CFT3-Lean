import AdS4CFT3.MellinOddRROddAnalyticInputs
/-!
# Positive Gauss columns of the actual surviving R|R resolvent

Polynomial division of the first odd double-pole numerator
changes its Gamma weight to Gamma(k+3/2)^2/[k!(k+2)!].
A further Barnes-resolvent mode shifts the final factorial
to (k+j+4)! and inserts (k+3). The previously proved
half-parameter Gauss tower evaluates this exact cubic
weighted column via the three neighboring denominator shifts.
-/
namespace AdS4CFT3.MellinOddRROddSevenPositiveColumns
open Real Filter Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKPrimaryFourLegFactor (append)
open MellinOddKKCenteredBetaMoments (one_poch)
open MellinOddRROddAnalyticInputs (GaussInput)
abbrev a (t k:ℕ):ℚ:=poch (1/2) k^2/
  ((k.factorial:ℚ)*((k+t).factorial:ℚ))
private noncomputable abbrev S (t:ℕ):ℝ :=Gamma ((t:ℝ)+1)/Gamma ((t:ℝ)+3/2)^2
noncomputable section

def positiveWeight (k:ℕ):ℝ:=(a 2 k:ℝ)*((k:ℝ)+1/2)^2

theorem weight_pos (k:ℕ):0<positiveWeight k:=by
  have E:0<poch (1/2) k:=positive (by norm_num) _
  unfold positiveWeight
  dsimp only [a,S]
  positivity

theorem lower (k t:ℕ):((k+t+1:ℕ):ℚ)*a (t+1) k=a t k:=by
  dsimp only [a,S]
  rw [show k+(t+1)=(k+t)+1 by omega,Nat.factorial_succ]
  push_cast
  field_simp (disch:=positivity) <;> ring

theorem tower_factor (j k:ℕ):
    poch ((k:ℚ)+4) (j+1)=((k+j+4).factorial:ℚ)/((k+3).factorial:ℚ):=by
  apply (eq_div_iff (by positivity)).2
  rw [←one_poch,show (k:ℚ)+4=1+((k+3:ℕ):ℚ) by push_cast;ring,mul_comm,←append,
    show k+3+(j+1)=k+j+4 by omega,one_poch]

def column (j k:ℕ):ℝ:=positiveWeight k/(poch ((k:ℚ)+4) (j+1):ℝ)

theorem column_term (j k:ℕ):
    column j k=((k:ℝ)+3)*((k:ℝ)+1/2)^2*(a (j+4) k:ℝ):=by
  unfold column positiveWeight
  rw [tower_factor]
  dsimp only [a,S]
  rw [show k+3=k+2+1 by omega,Nat.factorial_succ (k+2)]
  push_cast
  rw [show k+j+4=k+(j+4) by omega]
  field_simp (disch:=positivity) <;> ring

def c0 (T:ℚ):ℚ:= -(T-3)*(2*T-1)^2/4
def c1 (T:ℚ):ℚ:=(12*T^2-44*T+33)/4
def c2 (T:ℚ):ℚ:=7-3*T

theorem compact (j k:ℕ):
    ((k:ℚ)+3)*((k:ℚ)+1/2)^2*a (j+4) k=
      c0 (j+4)*a (j+4) k+c1 (j+4)*a (j+3) k+
        c2 (j+4)*a (j+2) k+a (j+1) k:=by
  have E:=lower k (j+3)
  have F:=lower k (j+2)
  have G:=lower k (j+1)
  unfold c0 c1 c2
  rw [←G,←F,←E]
  push_cast
  ring

theorem growS (t:ℕ):S (t+1)=((t:ℝ)+1)*S t/((t:ℝ)+3/2)^2:=by
  dsimp only [a,S]
  push_cast
  rw [show (t:ℝ)+1+3/2=(t+3/2)+1 by ring,
    Gamma_add_one (by positivity:(t:ℝ)+3/2≠0),
    Gamma_add_one (by positivity:(t:ℝ)+1≠0)]
  simp only [div_eq_mul_inv,mul_pow,mul_inv_rev,inv_pow]
  ring

theorem gamma_value (j:ℕ):
    c0 (j+4)*(S (j+3):ℝ)+c1 (j+4)*(S (j+2):ℝ)+
      c2 (j+4)*(S (j+1):ℝ)+S j=
        (3*(4*(j:ℝ)+7)/16)*Gamma ((j:ℝ)+1)/Gamma ((j:ℝ)+7/2)^2:=by
  -- Reduce all four short Gauss products to the same original S_j.
  rw [growS (j+2),growS (j+1),growS j]
  unfold c0 c1 c2
  dsimp only [a,S]
  push_cast
  have E:Gamma ((j:ℝ)+7/2)=((j:ℝ)+5/2)*(j+3/2)*Gamma ((j:ℝ)+3/2):=by
    rw [show (j:ℝ)+7/2=(j+5/2)+1 by ring,Gamma_add_one (by positivity),
      show (j:ℝ)+5/2=(j+3/2)+1 by ring,Gamma_add_one (by positivity)]
    ring
  rw [E]
  field_simp (disch:=first | positivity | exact (Gamma_pos_of_pos (by positivity)).ne') <;> ring

theorem summed (G:GaussInput) (j:ℕ):HasSum (column j)
    ((3*(4*(j:ℝ)+7)/16)*Gamma ((j:ℝ)+1)/Gamma ((j:ℝ)+7/2)^2):=by
  have E:=(((((G (j+3)).mul_left (c0 (j+4):ℝ)).add
    ((G (j+2)).mul_left (c1 (j+4):ℝ))).add
    ((G (j+1)).mul_left (c2 (j+4):ℝ))).add (G j))
  rw [gamma_value] at E
  apply E.congr_fun
  intro k
  rw [column_term]
  have F:=congrArg (fun x:ℚ=>(x:ℝ)) (compact j k)
  push_cast at F
  simpa only [a, Rat.cast_div, Rat.cast_pow, Rat.cast_mul, Rat.cast_natCast, Nat.add_assoc,
    show 3+1=4 by decide, show 2+1=3 by decide, show 1+1=2 by decide] using F

#print axioms summed
end
end AdS4CFT3.MellinOddRROddSevenPositiveColumns
