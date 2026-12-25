import AdS4CFT3.MellinOddGravityLargeChargeCore
/-! # Exact high-KK-charge asymptotic of every physical angular source
After division by p^r and the signed absolute threshold residue, the
[r,J] projected nonlocal Einstein source tends to 1/[r! 8^r 4^J]
for all even J; odd J vanish identically. At r>0 this coefficient
precedes the separately required conformal-primary descendant subtraction. -/
namespace AdS4CFT3.MellinOddGravityLargeChargeSource
open Real Finset Filter
open MellinOddGravityLargeChargeCore
open MellinOddGravityTower (B)
open MellinOddGravityPositiveJets (spectrum A)
open MellinEvenKKR4Sum (f fp)
open MellinOddGravityThresholdU (anti inv)
open MellinOddGravityJetQ (Q)
open scoped Topology
noncomputable section
def compact (r J:ℕ)(v:ℝ):ℝ:=∑k∈range (r+1),v^(2*(r-k))*W r k v*O r k J v
theorem exact_charge (b r J:ℕ):(spectrum b r J:ℝ)/(B b)^r=compact r J (u b):=by
  unfold MellinOddGravityPositiveJets.spectrum compact;push_cast;rw [sum_div];apply sum_congr rfl;intro k hk
  have h:k≤r:=by have :=mem_range.mp hk;omega
  have e:B b^r=B b^k*B b^(r-k):=by rw [←pow_add,Nat.add_sub_of_le h]
  rw [wt,op,e,show 2*(r-k)=(r-k)*2 by omega,pow_mul,show u b^(r-k)=(B b^(r-k))⁻¹ by rw [u,inv_pow]]
  field_simp [(bp b).ne'] <;>ring
theorem cw (r k:ℕ):ContinuousAt (W r k) 0:=by
  unfold W
  apply ContinuousAt.div (((pc 1 (1/2) r).continuousAt.mul (cc r k).continuousAt).mul (pc 1 0 k).continuousAt)
      (continuousAt_const.mul (pc 2 0 (2*r)).continuousAt)
  change (f r:ℝ)*P 2 0 0 (2*r)≠0
  rw [Pzero];have v:0<(f r:ℝ):=by exact_mod_cast fp r
  positivity
theorem co (r k J:ℕ):ContinuousAt (O r k J) 0:=by
  unfold O
  apply ContinuousAt.div (((pc 1 (1/2+r) J).continuousAt.pow 2).mul (pc 1 k J).continuousAt)
      ((pc 2 (2*r) (2*J)).continuousAt.mul (pc 1 (2*(r:ℝ)-k) (J+1)).continuousAt)
  change P 2 (2*r) 0 (2*J)*P 1 (2*(r:ℝ)-k) 0 (J+1)≠0
  rw [Pzero,Pzero];positivity
theorem at0 (r J:ℕ):compact r J 0=1/((f r:ℝ)*4^(r+J)):=by
  unfold compact;rw [sum_eq_single r]
  · simp only [Nat.sub_self,Nat.mul_zero,pow_zero,one_mul,W,O,Pzero,Cdiag,one_pow,mul_one,one_mul]
    rw [pow_add,show (4:ℝ)^r=2^(2*r) by rw [pow_mul];norm_num,show (4:ℝ)^J=2^(2*J) by rw [pow_mul];norm_num]
    ring
  · intro k hk h;have v:0<2*(r-k):=by have :=mem_range.mp hk;omega
    simp [zero_pow v.ne']
  · simp
theorem cc0 (r J:ℕ):ContinuousAt (compact r J) 0:=by
  unfold compact ContinuousAt;apply tendsto_finsetSum;intro k _
  exact ((continuousAt_id.pow _).mul (cw r k)).mul (co r k J)
theorem ub:Tendsto u atTop (𝓝 0):=by
  have v:Tendsto B atTop atTop:=by unfold B;exact tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(3:ℝ)))
  unfold u;simpa only [one_div] using (tendsto_const_nhds (x:=(1:ℝ))).div_atTop v
theorem bulk (r J:ℕ):Tendsto (fun b=>(spectrum b r J:ℝ)/B b^r) atTop (𝓝 (1/((f r:ℝ)*4^(r+J)))):=by
  simp only [exact_charge];rw [←at0];exact (cc0 r J).tendsto.comp ub
theorem jac:Tendsto (fun b=>B b/MellinOddKKR4.o b) atTop (𝓝 (1/2)):=by
  have d (b:ℕ):B b/MellinOddKKR4.o b=(1/2)*MellinOddKKRadial.r 3 (3/2) b:=by
    unfold B MellinOddKKR4.o MellinOddKKRadial.r;field_simp (disch:=positivity) <;>ring
  simp only [d];simpa using (tendsto_const_nhds (x:=(1/2:ℝ))).mul (MellinOddKKRadial.linear_ratio 3 (3/2) (by norm_num))
theorem charge (r J:ℕ):Tendsto (fun b=>(spectrum b r J:ℝ)/MellinOddKKR4.o b^r) atTop (𝓝 (1/((f r:ℝ)*8^r*4^J))):=by
  have e (b:ℕ):(spectrum b r J:ℝ)/MellinOddKKR4.o b^r=(spectrum b r J:ℝ)/B b^r*(B b/MellinOddKKR4.o b)^r:=by
    rw [div_pow];field_simp [(bp b).ne'] <;>ring
  simp only [e]
  convert! (bulk r J).mul (jac.pow r) using 2
  rw [pow_add,div_pow,one_pow,show (8:ℝ)^r=(4:ℝ)^r*2^r by rw [←mul_pow];norm_num];ring
def projector (b r J:ℕ):ℝ:=∑n∈range (J+1),(anti (A b r) J n:ℝ)*(MellinOddGravityJets.src b r n).re
def threshold (b:ℕ):ℝ:=MellinOddKKThreshold.W b*MellinOddGravityThreshold.G b
theorem projection (b r J:ℕ):projector b r J=threshold b*(inv (A b r) (Q b r) J:ℝ):=by
  unfold projector threshold inv;push_cast;rw [mul_sum];apply sum_congr rfl;intro n hn
  rw [MellinOddGravityJetNorm.normalized,Complex.ofReal_re];ring
theorem tn (b:ℕ):threshold b≠0:=by
  unfold threshold;apply mul_ne_zero (MellinOddKKThreshold.wt b).ne'
  rw [MellinOddGravityThreshold.rational]
  unfold MellinOddKKThreshold.sgn MellinOddKKR4.o
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) (by norm_num)) (by positivity)) (by positivity))
    (by exact_mod_cast (MellinEvenKKR4Sum.hp (b+1)).ne')) (by exact_mod_cast (fp (b+1)).ne')
theorem all_even (r j:ℕ):Tendsto (fun b=>projector b r (2*j)/(threshold b*MellinOddKKR4.o b^r)) atTop
    (𝓝 (1/((f r:ℝ)*8^r*4^(2*j)))):=by
  have e (b:ℕ):projector b r (2*j)/(threshold b*MellinOddKKR4.o b^r)=(spectrum b r (2*j):ℝ)/MellinOddKKR4.o b^r:=by
    rw [projection,MellinOddGravityPositiveJets.spin,pow_mul];norm_num;field_simp [tn]
  simp only [e];exact charge r (2*j)
theorem all_odd (b r j:ℕ):projector b r (2*j+1)=0:=by rw [projection,MellinOddGravityPositiveJets.spin,pow_succ,pow_mul];norm_num
#print axioms exact_charge
#print axioms all_even
end
end AdS4CFT3.MellinOddGravityLargeChargeSource
