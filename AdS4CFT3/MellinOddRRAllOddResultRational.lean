import AdS4CFT3.MellinOddRRAllOddBarnesIntegrated
import AdS4CFT3.MellinOddRROddSevenGammaLadder
/-!
# Exact rational all-odd RR integrated angular rows in pi units

Every outer Gamma-tail argument is an integer. The
three common half-Gamma factors give exactly one pi
times a rational common coefficient. Thus the independent
bulk angular row is a finite all-r,n rational formula,
not a fitted numerical approximation.
-/
namespace AdS4CFT3.MellinOddRRAllOddResultRational
open Real Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddRRAllOddBarnesOuterCore (A Y common tailAnswer)
open MellinOddRRAllOddBarnesModePolynomial (pref C)
open MellinOddRRAllOddBarnesOuterHigher (T)
noncomputable section

def half :ℕ→ℚ
  | 0=> -2
  | r+1=>poch (1/2) r

theorem half_exact (r:ℕ):Gamma ((r:ℝ)-1/2)=(half r:ℝ)*sqrt π:=by
  cases r with
  | zero=>norm_num only [Nat.cast_zero,zero_sub,half,Rat.cast_neg,Rat.cast_ofNat];convert MellinOddRROddSevenGammaLadder.half_negative_one using 1 <;> ring
  | succ r=>
    push_cast
    rw [show (r:ℝ)+1-1/2=r+1/2 by ring,MellinOddRROddSevenGammaLadder.half]
    rfl

def commonQ (r n:ℕ):ℚ:=half r*poch (1/2) (r+n+3)^2/2

theorem common_exact (r n:ℕ):common r n=π*(commonQ r n:ℝ):=by
  unfold common A commonQ
  rw [half_exact,show (3/2:ℝ)=((1:ℕ):ℝ)+1/2 by norm_num,MellinOddRROddSevenGammaLadder.half,
    show (r:ℝ)+7/2+n=((r+n+3:ℕ):ℝ)+1/2 by push_cast;ring,
    MellinOddRROddSevenGammaLadder.half]
  norm_num only [poch,Nat.cast_zero,add_zero,mul_one,Rat.cast_div,Rat.cast_ofNat]
  have P:π≠0:=pi_ne_zero
  push_cast
  field_simp [P]
  ring_nf
  rw [show (sqrt π)^4=((sqrt π)^2)^2 by ring,sq_sqrt pi_pos.le]
  ring

def b (r n:ℕ):ℕ:=2*r+5+n

def tailQ (a b:ℕ):ℚ:=(a.factorial:ℚ)/((b.factorial:ℚ)*((b:ℚ)-a))

theorem tail_exact (a r n:ℕ):
    tailAnswer ((a:ℝ)+1) (Y r n)=(tailQ a (b r n):ℝ):=by
  unfold Y tailAnswer tailQ b
  rw [show 2*(r:ℝ)+7+n-1=((2*r+5+n:ℕ):ℝ)+1 by push_cast;ring,
    Gamma_nat_eq_factorial,Gamma_nat_eq_factorial]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

def value0Q (n:ℕ):ℚ:=commonQ 0 n*(-2835/64)*
  (4*tailQ 1 (b 0 n)+3*tailQ 0 (b 0 n))

def value1Q (n:ℕ):ℚ:=commonQ 1 n*(42525/128)*
  (155*tailQ 0 (b 1 n)+126*tailQ 1 (b 1 n)+16*tailQ 2 (b 1 n))

def higherQ (u n:ℕ):ℚ:=commonQ (u+2) n*pref (u+2)*
  (∑i∈range 4,C (u+2) i*(∑l∈range (u+1),T u i l*tailQ (i+l) (b (u+2) n)))

def Q :ℕ→ℕ→ℚ
  | 0=>value0Q
  | 1=>value1Q
  | u+2=>higherQ u

theorem value0_exact (n:ℕ):MellinOddRRAllOddBarnesOuterLow.value0 n=π*(value0Q n:ℝ):=by
  unfold MellinOddRRAllOddBarnesOuterLow.value0 value0Q
  rw [common_exact,show (2:ℝ)=((1:ℕ):ℝ)+1 by norm_num,tail_exact,
    show (1:ℝ)=((0:ℕ):ℝ)+1 by norm_num,tail_exact]
  push_cast;ring

theorem value1_exact (n:ℕ):MellinOddRRAllOddBarnesOuterLow.value1 n=π*(value1Q n:ℝ):=by
  unfold MellinOddRRAllOddBarnesOuterLow.value1 value1Q
  rw [common_exact,show (1:ℝ)=((0:ℕ):ℝ)+1 by norm_num,tail_exact,
    show (2:ℝ)=((1:ℕ):ℝ)+1 by norm_num,tail_exact,
    show (3:ℝ)=((2:ℕ):ℝ)+1 by norm_num,tail_exact]
  push_cast;ring

theorem higher_exact (u n:ℕ):MellinOddRRAllOddBarnesOuterHigher.answer u n=π*(higherQ u n:ℝ):=by
  unfold MellinOddRRAllOddBarnesOuterHigher.answer higherQ
  rw [common_exact]
  push_cast
  have E (i:ℕ): (∑l∈range (u+1),(T u i l:ℝ)*tailAnswer ((i:ℝ)+l+1) (Y (u+2) n))=
    ∑l∈range (u+1),(T u i l:ℝ)*(tailQ (i+l) (b (u+2) n):ℝ):=by
      apply sum_congr rfl
      intro l hl
      rw [show (i:ℝ)+l+1=((i+l:ℕ):ℝ)+1 by push_cast;ring,tail_exact]
  simp_rw [E]
  ring

theorem actual (r n:ℕ):MellinOddRRAllOddBarnesIntegrated.result r n=π*(Q r n:ℝ):=by
  cases r with
  | zero=>exact value0_exact n
  | succ r=>
    cases r with
    | zero=>exact value1_exact n
    | succ u=>exact higher_exact u n

#print axioms actual
end
end AdS4CFT3.MellinOddRRAllOddResultRational
