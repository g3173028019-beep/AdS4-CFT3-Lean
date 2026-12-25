import AdS4CFT3.MellinOddGravityThresholdU
import AdS4CFT3.MellinOddGravityPfaff
/-! # Exact crossing of the two nonlocal Einstein angular contours

At every radial shell the exchanged denominators are the same after
reflection; the two Taylor insertions are related by a finite Pfaff
transform *before* either Barnes integration or the infinite KK sum.
This verifies crossing without assigning a parity to an inferred OPE. -/
namespace AdS4CFT3.MellinOddGravityJetCrossing
open Real MeasureTheory Finset BarnesProfile BarnesAsym MellinOddGravityJetBarnes
open MellinOddGravityResolvent MellinOddGravityTower MellinOddGravityJetQ
open MellinOddGravityThresholdU (side)
open MellinMackMoments (rise)
noncomputable section
def w (a:ℚ)(n i:ℕ):ℚ:=(-1)^i*R (n-i) (a+i)/MellinEvenKKR4Sum.f (n-i)
def act (a:ℚ)(v:ℕ→ℚ)(n:ℕ):ℚ:=∑i∈range (n+1),w a n i*v i
theorem cr (a:ℚ)(n:ℕ):(R n a:ℂ)=rise (a:ℂ) n:=by induction n with
 | zero=>simp [R,rise]
 | succ n ih=>simp [R,rise,ih]
theorem pw {a:ℚ}(ha:0<a)(y:ℝ)(n:ℕ):
    rise (z ((a:ℝ)/2) (-y)) n/(n.factorial:ℂ)=∑i∈range (n+1),(w a n i:ℂ)*rise (z ((a:ℝ)/2) y) i/(i.factorial:ℂ):=by
  have h:MellinOddGravityPfaff.Good (a:ℂ):=by intro j;exact_mod_cast (show a+(j:ℚ)≠0 by positivity)
  have e:=MellinOddGravityPfaff.binom (z ((a:ℝ)/2) y) h n
  rw [show (a:ℂ)-z ((a:ℝ)/2) y=z ((a:ℝ)/2) (-y) by unfold z;push_cast;ring] at e
  simp only [MellinOddGravityPfaff.rC] at e;rw [e]
  apply sum_congr rfl;intro i hi;unfold w;push_cast;rw [cr];push_cast
  have f (k:ℕ):((MellinEvenKKR4Sum.f k:ℚ):ℂ)=(k.factorial:ℂ):=by unfold MellinEvenKKR4Sum.f;push_cast;rfl
  rw [f];ring
def ker (t:Bool)(b r i m:ℕ)(y:ℝ):ℂ:=U (A0 b r) (beta t b r i) (chi t b r i) (A0 b r) (X b r m) 0 y/(i.factorial:ℂ)
theorem intk (t:Bool)(b r i m:ℕ):Integrable (ker t b r i m):=(intU (ap b r) (bp ..) (cp ..) (ap b r) (gap b r m) 0).div_const _
theorem fixed (b r n m:ℕ):ker true b r n m=fun y=>∑i∈range (n+1),(w (aQ b+r) n i:ℂ)*ker false b r i m y:=by
  have h:0<aQ b+r:=by unfold aQ;positivity
  have e:((aQ b+r:ℚ):ℝ)/2=A0 b r:=by rw [Rat.cast_add,Rat.cast_natCast,castA];rfl
  have row (t:Bool)(i:ℕ)(y:ℝ):ker t b r i m y=
      (BarnesFirst.P (A0 b r) (A0 b r) (A0 b r) (A0 b r) y/den (A0 b r) (X b r m) y)*
        (rise (z (A0 b r) (if t then -y else y)) i/(i.factorial:ℂ)):=by
    cases t <;>unfold ker U beta chi BarnesFirst.P <;>
      simp only [Bool.false_eq_true,ite_true,ite_false,add_zero,Nat.cast_zero,MellinOddKKSource.rising,Complex.ofReal_one,one_mul] <;>
      rw [MellinMackMoments.addNatG (ap b r)] <;>ring
  funext y;simp only [row,Bool.false_eq_true,ite_true,ite_false]
  have p:=pw h y n;rw [e] at p
  rw [p,mul_sum];apply sum_congr rfl;intro i hi;ring
theorem term (t:Bool)(b r i m:ℕ):measured' t b r i m/(i.factorial:ℂ)=
    (MellinOddGravityTower.w b m:ℂ)*BarnesFirst.B (ker t b r i m):=by
  unfold measured' ker BarnesFirst.B;rw [integral_div];ring
theorem transform (b r n:ℕ):(value true b r n:ℂ)/(n.factorial:ℂ)=
    ∑i∈range (n+1),(w (aQ b+r) n i:ℂ)*((value false b r i:ℂ)/(i.factorial:ℂ)):=by
  have L:HasSum (fun m=>measured' true b r n m/(n.factorial:ℂ)) ((value true b r n:ℂ)/(n.factorial:ℂ)):=
    (all true b r n).div_const _
  have R':HasSum (fun m=>∑i∈range (n+1),(w (aQ b+r) n i:ℂ)*(measured' false b r i m/(i.factorial:ℂ))) _ :=
    hasSum_sum (fun i hi=>((all false b r i).div_const _).mul_left (w (aQ b+r) n i:ℂ))
  apply L.unique (R'.congr_fun ?_);intro m
  rw [term,fixed,MellinEvenKKSupport.weighted_integral _ _ _ (fun i _=>intk false b r i m),mul_sum]
  apply sum_congr rfl;intro i hi;rw [term];ring
def C (b:ℕ):ℝ:=(MellinEvenKKR4Sum.f (2*b+6):ℝ)/(2*(MellinEvenKKR4Sum.f (b+2):ℝ)*Gamma (a b)^2)
theorem packed (t:Bool)(b n:ℕ):(side t b n:ℝ)=C b*value t b 0 n/(n.factorial:ℝ):=by
  unfold side C value const;push_cast;rw [castR,castA,castRZ]
  have f:(MellinEvenKKR4Sum.f n:ℝ)=(n.factorial:ℝ):=rfl
  have h:=MellinOddGravityJetNorm.ppA b
  simp only [aR,Nat.cast_zero,add_zero,MellinOddKKThreshold.positive_shift h n,f]
  cases t <;>simp only [Bool.false_eq_true,ite_false,ite_true,Rat.cast_one,castR,castA] <;>
    field_simp [(Gamma_pos_of_pos h).ne'] <;>ring
theorem crossing (b n:ℕ):side true b n=act (aQ b) (side false b) n:=by
  have t:=transform b 0 n;simp only [Nat.cast_zero,add_zero] at t
  apply Rat.cast_injective (α:=ℝ)
  rw [packed];unfold act;push_cast;simp_rw [packed]
  have e:(value true b 0 n)/(n.factorial:ℝ)=
      ∑i∈range (n+1),(w (aQ b) n i:ℝ)*(value false b 0 i/(i.factorial:ℝ)):=by exact_mod_cast t
  rw [mul_div_assoc,e,mul_sum];apply sum_congr rfl;intro i hi;ring
#print axioms crossing
end
end AdS4CFT3.MellinOddGravityJetCrossing
