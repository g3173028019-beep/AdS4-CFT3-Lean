import AdS4CFT3.MellinOddGravityJetBarnes
import AdS4CFT3.MellinOddGravityThresholdU
/-! # Positive finite pole decomposition of arbitrary radial depth

Despite its signed finite-difference definition, the full Einstein
resolvent column H_r(j) is a positive linear combination of just r+1
shifts Γ(B+j+k). The antisymmetric leading powers in the bulk recurrence
cancel exactly. This is a substantially smaller representation than the
general nested KK recursion and keeps subleading radial shells tractable. -/
namespace AdS4CFT3.MellinOddGravityJetPoles
open Real Finset MellinOddGravityTower MellinOddGravityJetSum MellinOddGravityJetBarnes
open MellinOddGravityThresholdU (BQ)
noncomputable section
def keep (r k:ℕ):ℚ:=((r:ℚ)-k+1/2)^2
def lift (b r k:ℕ):ℚ:=2*(r:ℚ)+BQ b-k
def c (b:ℕ):ℕ→ℕ→ℚ
  | 0,k=>if k=0 then 1 else 0
  | r+1,0=>keep r 0*c b r 0
  | r+1,k+1=>keep r (k+1)*c b r (k+1)+lift b r k*c b r k
theorem cut (b r k:ℕ)(h:r<k):c b r k=0:=by
  induction r generalizing k with
  | zero=>simp [c,show k≠0 by omega]
  | succ r ih=>cases k with
    | zero=>omega
    | succ k=>rw [c,ih k (by omega),ih (k+1) (by omega)];ring
theorem positive (b r k:ℕ)(h:k≤r):0<c b r k:=by
  induction r generalizing k with
  | zero=>have e:k=0:=by omega
          simp [e,c]
  | succ r ih=>
    cases k with
    | zero=>rw [c];apply mul_pos _ (ih 0 (by omega));unfold keep;simp only [Nat.cast_zero,sub_zero];positivity
    | succ k=>
      rw [c]
      have kl:k≤r:=by omega
      have t:0<lift b r k:=by
        unfold lift BQ
        have p:(k:ℚ)≤r:=by exact_mod_cast kl
        linarith [Nat.cast_nonneg (α:=ℚ) b,Nat.cast_nonneg (α:=ℚ) r]
      have a:0≤c b r (k+1):=by
        by_cases z:k+1≤r
        · exact (ih _ z).le
        · rw [cut b r (k+1) (by omega)]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) a) (mul_pos t (ih _ kl))
theorem next (b r:ℕ)(F:ℕ→ℝ):(∑k∈range (r+2),(c b (r+1) k:ℝ)*F k)=
    ∑k∈range (r+1),(c b r k:ℝ)*((keep r k:ℝ)*F k+(lift b r k:ℝ)*F (k+1)):=by
  have de (k:ℕ):(c b (r+1) k:ℝ)*F k=(c b r k:ℝ)*(keep r k:ℝ)*F k+
      (if k=0 then 0 else (c b r (k-1):ℝ)*(lift b r (k-1):ℝ)*F k):=by
    cases k with
    | zero=>rw [c];push_cast;ring_nf <;>simp
    | succ k=>rw [c];push_cast;ring_nf <;>simp <;>ring
  simp only [de,sum_add_distrib,mul_add,←mul_assoc]
  rw [sum_range_succ (fun k=>(c b r k:ℝ)*(keep r k:ℝ)*F k) (r+1),cut b r (r+1) (by omega)]
  rw [sum_range_succ' (fun k=>if k=0 then 0 else (c b r (k-1):ℝ)*(lift b r (k-1):ℝ)*F k) (r+1)]
  simp
theorem column (b r j:ℕ):H b r j=∑k∈range (r+1),(c b r k:ℝ)*Gamma (B b+j+k):=by
  induction r generalizing j with
  | zero=>simp [H,c]
  | succ r ih=>
    rw [H,ih,ih,next];simp only [mul_sum,←sum_sub_distrib]
    apply sum_congr rfl;intro k hk
    have t:0<B b+j+k:=by unfold B;positivity
    rw [show B b+((j+1:ℕ):ℝ)+k=B b+j+k+1 by push_cast;ring,show B b+j+((k+1:ℕ):ℝ)=B b+j+k+1 by push_cast;ring,Gamma_add_one t.ne']
    unfold a keep lift BQ B;push_cast;ring
def rate (b r n k:ℕ):ℝ:=Gamma (B b+k)/(B b+2*r+n-k)
theorem outer {b r n:ℕ}:Z b (Y b r n) r 0 []=
    (∑k∈range (r+1),(c b r k:ℝ)*rate b r n k)/Gamma (Y b r n-1):=by
  have gap (k:ℕ)(hk:k≤r):B b+k+2≤Y b r n:=by
    unfold Y aR a B;have v:(k:ℝ)≤r:=by exact_mod_cast hk
    linarith [Nat.cast_nonneg (α:=ℝ) b,Nat.cast_nonneg (α:=ℝ) r,Nat.cast_nonneg (α:=ℝ) n]
  have h (k:ℕ)(hk:k∈range (r+1)):HasSum (fun j:ℕ=>(c b r k:ℝ)*Gamma (B b+j+k)/Gamma (Y b r n+j))
      ((c b r k:ℝ)*rate b r n k/Gamma (Y b r n-1)):=by
    have p:0<B b+k:=by unfold B;positivity
    have v:=(MellinOddGravityTower.simple p (gap k (by have :=mem_range.mp hk;omega))).mul_left (c b r k:ℝ)
    convert! v using 1
    · funext j;unfold ratio;rw [show B b+j+k=B b+k+j by ring];ring
    · unfold rate tailR;simp only [Nat.cast_zero,add_zero]
      rw [show Y b r n-(B b+k)-1=B b+2*r+n-k by unfold Y aR a;ring];ring
  have sum:=hasSum_sum h
  have a:=outerSum b (Y b r n) r 0 [] (by simp [Y,aR,a,B];linarith [Nat.cast_nonneg (α:=ℝ) b,Nat.cast_nonneg (α:=ℝ) n])
  rw [sum_div]
  apply a.unique (sum.congr_fun ?_);intro j
  simp only [lin,one_mul,Nat.zero_add,column,sum_div]
#print axioms column
#print axioms outer
end
end AdS4CFT3.MellinOddGravityJetPoles
