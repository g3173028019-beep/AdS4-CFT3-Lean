import AdS4CFT3.MellinOddGravityJetPoles
import AdS4CFT3.MellinOddGravityDisplacedPole
import AdS4CFT3.MellinOddGravityLeading
/-! # Positive finite spectral formula before subtracting lower conformal twists

At each radial depth r, the entire projected Einstein source involves
only r+1 displaced simple poles.  Their strictly positive coefficients
yield the complete collinear spin projection. This is a primary OPE
coefficient only at r=0: at r>0 genuine lower-shell descendants remain. -/
namespace AdS4CFT3.MellinOddGravityPositiveJets
open Real Finset MellinOddGravityJetQ MellinOddGravityJetBarnes
open MellinOddGravityTower MellinOddGravityJetPoles
open MellinOddGravityThresholdU (BQ inv anti rp)
open MellinOddGravityJetCrossing (act)
open MellinOddGravityDisplacedPole (source out)
open MellinEvenKKR4Sum (f)
noncomputable section
def A (b r:ℕ):ℚ:=aQ b+r
def X' (b r k:ℕ):ℚ:=BQ b+2*r-k
def amp (b r:ℕ):ℚ:=f (2*b+6)*R r (aQ b)/(2*f (b+2)*f r*f (2*b+2*r+5))
def weight (b r k:ℕ):ℚ:=amp b r*c b r k*f (b+k+2)
def side (t:Bool)(b r n:ℕ):ℚ:=let a:=aQ b
  f (2*b+6)/(2*f (b+2))*R (r+n) a*(if t then R r a else R (r+n) a)*rZ t b r n/(f r*R r a*f n)
theorem both (b r n:ℕ):Q b r n=(side true b r n+side false b r n)/2:=by
  unfold Q side;dsimp only
  simp only [Bool.false_eq_true,ite_true,ite_false];field_simp <;>ring
def CC (b r:ℕ):ℝ:=MellinOddGravityJetCrossing.C b/((f r:ℝ)*(R r (aQ b):ℝ))
theorem measured (t:Bool)(b r n:ℕ):(side t b r n:ℝ)=CC b r*(value t b r n)/(n.factorial:ℝ):=by
  unfold side CC MellinOddGravityJetCrossing.C value const;push_cast
  simp only [castR,castA,castRZ]
  have e:Gamma (aR b r+n)=MellinOddKKSource.rising (r+n) (a b)*Gamma (a b):=by
    unfold aR;rw [show a b+(r:ℝ)+n=a b+((r+n:ℕ):ℝ) by push_cast;ring,MellinOddKKThreshold.positive_shift (MellinOddGravityJetNorm.ppA b)]
  have h:Gamma (aR b r)=MellinOddKKSource.rising r (a b)*Gamma (a b):=MellinOddKKThreshold.positive_shift (MellinOddGravityJetNorm.ppA b) r
  have nf:(f n:ℝ)=(n.factorial:ℝ):=rfl
  cases t <;>simp only [Bool.false_eq_true,ite_false,ite_true,Rat.cast_one,castR,castA,e,h,nf] <;>
    field_simp [(Gamma_pos_of_pos (MellinOddGravityJetNorm.ppA b)).ne'] <;>ring
theorem crossing (b r n:ℕ):side true b r n=act (A b r) (side false b r) n:=by
  have t:=MellinOddGravityJetCrossing.transform b r n
  have e:value true b r n/(n.factorial:ℝ)=∑i∈range (n+1),
      (MellinOddGravityJetCrossing.w (A b r) n i:ℝ)*(value false b r i/(i.factorial:ℝ)):=by
    unfold A;exact_mod_cast t
  apply Rat.cast_injective (α:=ℝ)
  rw [measured];unfold act;push_cast;simp_rw [measured]
  rw [mul_div_assoc,e,mul_sum];apply sum_congr rfl;intro i hi;ring
theorem posA (b r:ℕ):1≤A b r:=by unfold A aQ;linarith [Nat.cast_nonneg (α:=ℚ) b,Nat.cast_nonneg (α:=ℚ) r]
theorem xp (b r k:ℕ)(h:k≤r):0<X' b r k:=by
  unfold X' BQ;have e:(k:ℚ)≤r:=by exact_mod_cast h
  linarith [Nat.cast_nonneg (α:=ℚ) b,Nat.cast_nonneg (α:=ℚ) r]
theorem wpos (b r k:ℕ)(h:k≤r):0<weight b r k:=by
  unfold weight amp;have h0:=positive b r k h;have p:=@MellinEvenKKR4Sum.fp;have r':=rp (show 0<aQ b by unfold aQ;positivity) r
  exact mul_pos (mul_pos (div_pos (mul_pos (p _) r') (mul_pos (mul_pos (mul_pos (by norm_num) (p _)) (p _)) (p _))) h0) (p _)
theorem unreflected (b r n:ℕ):side false b r n=∑k∈range (r+1),weight b r k*source (A b r) (X' b r k) n:=by
  apply Rat.cast_injective (α:=ℝ);rw [measured];unfold value const;simp only [Bool.false_eq_true,ite_false]
  rw [show list false b r n=[] from rfl,MellinOddGravityJetPoles.outer]
  have ab:=MellinOddGravityJetNorm.ppA b
  have ar:0<aR b r:=by unfold aR;positivity
  have e:Gamma (aR b r+n)=MellinOddKKSource.rising n (aR b r)*MellinOddKKSource.rising r (a b)*Gamma (a b):=by
    rw [MellinOddKKThreshold.positive_shift ar n];unfold aR;rw [MellinOddKKThreshold.positive_shift ab r];ring
  have y:Gamma (Y b r n-1)=MellinOddKKSource.rising n (2*aR b r-1)*(f (2*b+2*r+5):ℝ):=by
    rw [show Y b r n-1=2*aR b r-1+n by unfold Y;ring,MellinOddKKThreshold.positive_shift (by unfold aR a B;linarith [Nat.cast_nonneg (α:=ℝ) b,Nat.cast_nonneg (α:=ℝ) r]),
      show 2*aR b r-1=((2*b+2*r+6:ℕ):ℝ) by unfold aR a B;push_cast;ring,gnat _ (by omega),show 2*b+2*r+6-1=2*b+2*r+5 by omega]
  rw [y,e];unfold CC MellinOddGravityJetCrossing.C;push_cast
  simp only [castR,castA,mul_div_assoc',Finset.mul_sum,Finset.sum_mul,Finset.sum_div]
  apply sum_congr rfl;intro k hk
  have g:Gamma (B b+k)=(f (b+k+2):ℝ):=by rw [show B b+k=((b+k+3:ℕ):ℝ) by unfold B;push_cast;ring,gnat _ (by omega),show b+k+3-1=b+k+2 by omega]
  have fq (j:ℕ):0<(f j:ℝ):=by exact_mod_cast MellinEvenKKR4Sum.fp j
  unfold weight amp source X' rate A;push_cast;rw [g]
  simp only [castR,castA,Rat.cast_mul,Rat.cast_add,Rat.cast_sub,Rat.cast_ofNat,Rat.cast_natCast]
  rw [show (BQ b:ℝ)=B b by unfold BQ B;push_cast;rfl,
    show (n.factorial:ℝ)=(f n:ℝ) by rfl,show B b+2*(r:ℝ)+n-k=B b+2*r-k+n by ring]
  change _=_
  unfold aR
  field_simp [(fq _).ne',(Gamma_pos_of_pos ab).ne',(MellinOddGravityResolvent.rp ab r).ne'] <;>ring
def spectrum (b r l:ℕ):ℚ:=∑k∈range (r+1),weight b r k*out (A b r) (X' b r k) l
theorem spin (b r l:ℕ):inv (A b r) (Q b r) l=((1+(-1:ℚ)^l)/2)*((-1)^l*spectrum b r l):=by
  have base:inv (A b r) (side false b r) l=(-1)^l*spectrum b r l:=by
    unfold inv spectrum;rw [mul_sum];simp_rw [unreflected,mul_sum]
    rw [sum_comm];apply sum_congr rfl;intro k hk
    have e:=MellinOddGravityDisplacedPole.inverted (a:=A b r) (x:=X' b r k) (posA b r) (xp b r k (by have :=mem_range.mp hk;omega)) l
    unfold inv at e
    calc _=weight b r k*∑n∈range (l+1),anti (A b r) l n*source (A b r) (X' b r k) n:=by rw [mul_sum];apply sum_congr rfl;intro;intro;ring
         _=_:=by rw [e];ring
  have e:=MellinOddGravityCollinear.parity (posA b r) (side false b r) l
  rw [show act _ _=side true b r by funext n;exact (crossing b r n).symm] at e
  simp_rw [inv,both,mul_div_assoc'];simp only [mul_add];rw [←sum_div,sum_add_distrib]
  unfold inv at e base;linear_combination e/2+((1+(-1:ℚ)^l)/2)*base
theorem strict (b r l:ℕ):0<spectrum b r l:=by
  unfold spectrum
  apply sum_pos (fun k hk=>?_) (nonempty_range_iff.mpr (by omega))
  have h:k≤r:=by have :=mem_range.mp hk;omega
  have p:=posA b r;have x:=xp b r k h
  apply mul_pos (wpos b r k h);unfold out
  have z:0<2*A b r-1-X' b r k:=by unfold A aQ X' BQ;linarith [Nat.cast_nonneg (α:=ℚ) b,Nat.cast_nonneg (α:=ℚ) k]
  exact div_pos (mul_pos (sq_pos_of_pos (rp (by linarith) _) ) (rp z _)) (mul_pos (rp (by linarith) _) (rp x _))
#print axioms spin
#print axioms strict
end
end AdS4CFT3.MellinOddGravityPositiveJets
