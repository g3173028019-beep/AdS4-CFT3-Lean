import AdS4CFT3.MellinOddGravitySecondSource
/-! # Uniform compactification of each finite pole at large external KK charge
Put u=1/B, B=(p+3)/2. Every fixed index Pochhammer becomes a polynomial in u
after taking out its leading B-power. The positive finite angular resolvent is
therefore regular at u=0, without an exchange of a large-charge limit and an
infinite Barnes sum. The latter was proved first at each physical charge. -/
namespace AdS4CFT3.MellinOddGravityLargeChargeCore
open Real Filter
open MellinOddGravityTower (B a)
open MellinOddGravityThresholdU (BQ)
open MellinOddGravityJetQ (R castR castA)
open MellinOddGravityJetPoles (c)
open MellinOddGravityPositiveJets (A X' weight)
open MellinOddKKSource (rising)
open MellinEvenKKR4Sum (f)
open scoped Topology
noncomputable section
def u (b:ℕ):ℝ:=(B b)⁻¹
def P (s t v:ℝ):ℕ→ℝ
  | 0=>1
  | n+1=>(s+(t+n)*v)*P s t v n
def C (v:ℝ):ℕ→ℕ→ℝ
  | 0,k=>if k=0 then 1 else 0
  | r+1,0=>((r:ℝ)+1/2)^2*C v r 0
  | r+1,k+1=>((r:ℝ)-(k+1)+1/2)^2*C v r (k+1)+(1+(2*(r:ℝ)-k)*v)*C v r k
theorem bp (b:ℕ):0<B b:=by unfold B;positivity
theorem bqu (b:ℕ):(BQ b:ℝ)=B b:=by unfold B BQ;push_cast;rfl
theorem prod (b:ℕ):B b*u b=1:=by unfold u;exact mul_inv_cancel₀ (bp b).ne'
theorem rescale (b n:ℕ)(s t:ℝ):rising n (s*B b+t)=B b^n*P s t (u b) n:=by
  induction n with
  | zero=>simp [rising,P]
  | succ n ih=>
    have e:B b*(s+(t+n)*u b)=s*B b+t+n:=by
      linear_combination (t+(n:ℝ))*(prod b)
    rw [rising,P,ih,pow_succ,←e];ring
theorem front (b r k:ℕ):(c b r k:ℝ)=B b^k*C (u b) r k:=by
  induction r generalizing k with
  | zero=>cases k <;>simp [c,C]
  | succ r ih=>
    cases k with
    | zero=>rw [c,C];push_cast;rw [ih 0];unfold MellinOddGravityJetPoles.keep;push_cast;ring
    | succ k=>
      have v:B b*(1+(2*(r:ℝ)-k)*u b)=2*r+B b-k:=by linear_combination (2*(r:ℝ)-k)*prod b
      rw [c,C];push_cast;rw [ih (k+1),ih k];unfold MellinOddGravityJetPoles.keep MellinOddGravityJetPoles.lift;push_cast;rw [bqu,←v,pow_succ];ring
theorem Pzero (s t:ℝ)(n:ℕ):P s t 0 n=s^n:=by
  induction n with
  | zero=>simp [P]
  | succ n ih=>simp [P,ih,pow_succ,mul_comm]
theorem Ccut (u:ℝ){k r:ℕ}(h:r<k):C u r k=0:=by
  induction r generalizing k with
  | zero=>simp [C,show k≠0 by omega]
  | succ r ih=>cases k with
    | zero=>omega
    | succ k=>rw [C,ih (k:=k) (by omega),ih (k:=k+1) (by omega)];ring
theorem Cdiag (r:ℕ):C 0 r r=1:=by induction r with
 | zero=>simp [C]
 | succ r ih=>rw [C,Ccut 0 (by omega:r<r+1),ih];ring
theorem pc (s t:ℝ)(n:ℕ):Continuous (fun u=>P s t u n):=by
  induction n with
  | zero=>simp [P,continuous_const]
  | succ n ih=>simp only [P];fun_prop
theorem cc (r k:ℕ):Continuous (fun u=>C u r k):=by
  induction r generalizing k with
  | zero=>simp only [C];exact continuous_const
  | succ r ih=>cases k <;>simp only [C] <;>fun_prop
def W (r k:ℕ)(v:ℝ):ℝ:=P 1 (1/2) v r*C v r k*P 1 0 v k/((f r:ℝ)*P 2 0 v (2*r))
def O (r k l:ℕ)(v:ℝ):ℝ:=P 1 (1/2+r) v l^2*P 1 k v l/(P 2 (2*r) v (2*l)*P 1 (2*(r:ℝ)-k) v (l+1))
theorem wt (b r k:ℕ):(weight b r k:ℝ)=B b*(B b^k)^2/(B b)^r*W r k (u b):=by
  rw [MellinOddGravitySecondSource.finite];unfold MellinOddGravitySecondSource.wt W;push_cast
  simp only [castR,castA,bqu,Rat.cast_mul,Rat.cast_ofNat];rw [front]
  rw [show a b=1*B b+1/2 by unfold a;ring,rescale b r 1 (1/2),
    show rising k (B b)=B b^k*P 1 0 (u b) k by simpa using rescale b k 1 0,
    show rising (2*r) (2*B b)=B b^(2*r)*P 2 0 (u b) (2*r) by simpa using rescale b (2*r) 2 0]
  rw [show B b^(2*r)=(B b^r)^2 by rw [←pow_mul];congr 1;omega]
  field_simp [(bp b).ne'] <;>ring
theorem op (b r k l:ℕ):(MellinOddGravityDisplacedPole.out (A b r) (X' b r k) l:ℝ)=O r k l (u b)/B b:=by
  unfold MellinOddGravityDisplacedPole.out O A X';push_cast
  simp only [castR,castA,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_one,bqu]
  rw [show 2*(a b+(r:ℝ))-1-(B b+2*r-k)=1*B b+k by unfold a;ring,
    show 2*(a b+(r:ℝ))-1=2*B b+2*r by unfold a;ring,
    show a b+r=1*B b+(1/2+(r:ℝ)) by unfold a;ring,
    show B b+2*(r:ℝ)-k=1*B b+(2*r-k) by ring,
    rescale b l 1 (1/2+r),rescale b l 1 k,rescale b (2*l) 2 (2*r),rescale b (l+1) 1 (2*r-k)]
  rw [pow_succ,show B b^(2*l)=(B b^l)^2 by rw [←pow_mul];congr 1;omega]
  field_simp [(bp b).ne'] <;>ring
#print axioms wt
#print axioms op
end
end AdS4CFT3.MellinOddGravityLargeChargeCore
