import AdS4CFT3.MellinOddKKContinuousPrimaryAngular
import AdS4CFT3.MellinOddKKDescendantMarkedShell
/-!
# Actual descendant angular shells before integer-charge specialization

The unreduced rational Mack source has a separate factorial for
every occupied leg, not the integer common denominator used by
the fast verifier. Keeping that distinction gives the same finite
marked-column formula directly at every rational A>1/2 and every
radial depth. No finite-charge interpolation is used.
-/
namespace AdS4CFT3.MellinOddKKContinuousDescendantAngular
open Finset
open MellinChargeGermCertificate (Entry)
open MellinOddKKChargeCircuit (angular angularSum radial node)
open MellinOddKKNodeKinematics (N_phys one_phys half_phys factorial_phys original eta tau abscissa mesh_node)
open MellinOddKKCompositionQuadrature (poch rising_phys poch_neg_nat)
open MellinOddKKDescendantFourLegFactor (raw scale weights relative)
open MellinOddKKDescendantColumnProfile (profile)
open MellinOddKKDescendantMarkedShell (observed contracted cutoff)
open MellinOddKKPrimaryColumnCollapse (choose4)
noncomputable section

def den (a b c e:ℕ):ℚ:=(a.factorial:ℚ)*b.factorial*c.factorial*e.factorial
def factor (A:ℚ) (J r:ℕ):ℚ:=
  scale (A-1/2) A J r/((2:ℚ)^(3*J-2*r)*(J-2*r).factorial)

theorem raw_source (A:ℚ) (J d m r a b c e:ℕ) (hr:2*r≤J) (N:a+b+c+e=J-2*r):
    (angular (Entry.lit A) J d m r a b c e).phys 0=
      raw (A-1/2) A J d m r a b c e/den a b c e:=by
  simp only [angular,Entry.div_val,Entry.mul_val,Entry.add_val,Entry.sub_val,Entry.lit_val,
    rising_phys,one_phys,N_phys,half_phys,factorial_phys]
  unfold raw den
  rw [show J-r-a-b=r+(c+e) by omega,show J-r-c-e=r+(a+b) by omega,
    show J-r-a-c=J-r-(a+c) by omega,show J-r-b-e=J-r-(e+b) by omega];ring

private theorem normalize {D T C F W R S v:ℚ} (D0:D≠0) (T0:T≠0) (F0:F≠0)
    (H:T*R=S*W*v) (P:C*D=F):R/D=S/(T*F)*(C*W*v):=by
  have C':C=F/D:=(eq_div_iff D0).2 P
  rw [C']
  calc
    _=(T*R)/(T*D):=by field_simp [T0]
    _=S/(T*F)*(F/D*W*v):=by rw [H];field_simp [D0,T0,F0] <;> ring

theorem angular_factor {A:ℚ} (ha:1/2<A) (J d m r a b c e:ℕ) (hr:2*r≤J)
    (rd:r≤d) (N:a+b+c+e=J-2*r):
    (angular (Entry.lit A) J d m r a b c e).phys 0=factor A J r*
      ((choose4 (J-2*r) a b c:ℚ)*weights (A-1/2+r) (A+d+m) (-(m:ℚ)) a b c e*
        profile (A+r) (J-2*r) (d-r) (a+c)):=by
  rw [raw_source A J d m r a b c e hr N];unfold factor
  apply normalize (by unfold den;positivity) (by positivity) (by positivity)
  · exact relative (by linarith) (by linarith) J d m r a b c e hr rd N
  · unfold den;exact_mod_cast MellinOddKKIntegerAngular.multinomial_spec N

theorem integral {A:ℚ} (ha:1/2<A) (J d m r:ℕ) (hr:2*r≤J) (rd:r≤d):
    (angularSum (Entry.lit A) J d m r).phys 0=
      factor A J r*contracted (J-2*r) (d-r) (A+r) (A-1/2+r) (A+d+m) (-m):=by
  let M:=J-2*r
  let f (a b c:ℕ):ℚ:=(angular (Entry.lit A) J d m r a b c (M-a-b-c)).phys 0
  have dead (a b c:ℕ) (h:m<b ∨ m<c):f a b c=0:=by
    unfold f angular;simp only [Entry.div_val,Entry.mul_val,rising_phys,Entry.lit_val]
    rcases h with h|h <;> rw [poch_neg_nat h] <;> ring
  have H:0<(A-1/2+r)+(A-1/2+r):=by linarith [Nat.cast_nonneg (α:=ℚ) r]
  have P:0<A+d+m+ -(m:ℚ):=by linarith [Nat.cast_nonneg (α:=ℚ) d]
  unfold angularSum;simp only [Entry.sum_val]
  change (∑a∈range (M+1),∑b∈range (min m (M-a)+1),∑c∈range (min m (M-a-b)+1),f a b c)=_
  rw [MellinOddKKContinuousPrimaryAngular.full f dead,←cutoff H P];unfold observed
  simp only [mul_sum];apply sum_congr rfl;intro a ha';apply sum_congr rfl;intro b hb;apply sum_congr rfl;intro c hc
  simp only [mem_range] at ha' hb hc
  exact angular_factor ha J d m r a b c (M-a-b-c) hr rd (by dsimp [M] at *;omega)

def radialWeight (A:ℚ) (J d r:ℕ):ℚ:=(radial (Entry.lit A) J d r).phys 0*factor A J r

theorem physical_mesh {A:ℚ} (ha:1/2<A) (J d:ℕ):
    (fun m:ℕ=>original (3/2) (eta A J) (tau A d) (abscissa A d m) J)=
      ∑r∈range (min d (J/2)+1),radialWeight A J d r •
        (fun m:ℕ=>contracted (J-2*r) (d-r) (A+r) (A-1/2+r) (A+d+m) (-m)):=by
  funext m
  have H:=mesh_node (Entry.lit A) J d m 0
  simp only [Entry.lit_val] at H
  rw [←H];unfold node;simp only [Entry.sum_val,Entry.mul_val,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply sum_congr rfl;intro r hr;have L:=mem_range.mp hr
  rw [integral ha J d m r (by omega) (by omega),radialWeight];ring

#print axioms integral
#print axioms physical_mesh
end
end AdS4CFT3.MellinOddKKContinuousDescendantAngular
