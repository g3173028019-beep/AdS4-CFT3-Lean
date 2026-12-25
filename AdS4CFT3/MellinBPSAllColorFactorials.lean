import AdS4CFT3.MellinBPSFlatFactorialResidue
import AdS4CFT3.MellinAllBPSChannelKinematics
/-!
# The six polar factorials for every allowed half-BPS exchange

In any channel let L be the maximum pair imbalance and write
p=L+2r. The true angular Gamma weight disappears at i+j>r,
which is stronger than the tensor bound i+j≤E. The surviving
central numerator is (L+r+i+j)!, even for nonidentical and
permuted external charges. Only even total KK charge is used.
-/
namespace AdS4CFT3.MellinBPSAllColorFactorials
open Real
open MellinAllBPSExchangeSupport (Weights low high transmits)
open MellinAllBPSExchangeResidue (total ks kt ku)
open MellinAllBPSChannelKinematics (degree color)
noncomputable section

def level (k:Weights) (p:ℕ):ℕ:=(p-low k)/2

theorem arithmetic {k:Weights} {p:ℕ} (hp:transmits k p) (even:(total k)%2=0):
    total k-ks k=2*high k ∧ ks k≤total k ∧ 2*(kt k/2)=kt k ∧ 2*(ku k/2)=ku k ∧
    high k=low k+2*degree k ∧ p=low k+2*level k p ∧ 1≤level k p ∧ level k p<degree k:=by
  rcases k with ⟨a,b,c,d⟩
  simp only [transmits,low,high,degree,level,total,ks,kt,ku,Nat.min_def,Nat.max_def,Nat.dist] at *
  split_ifs at * <;> omega

def angularFactor (k:Weights) (p i j:ℕ):ℚ:=
  let r:=level k p
  if i+j≤r then (1+(p:ℚ))*(low k+r+i+j).factorial/
    (((ku k/2+i).factorial:ℚ)*(r-i-j).factorial*(kt k/2+j).factorial) else 0

theorem energy {k:Weights} {p:ℕ} (hp:transmits k p) (even:(total k)%2=0) (i j:ℕ):
    let e:ℝ:=degree k;let r:ℝ:=level k p;let L:ℝ:=low k
    (2*((p:ℝ)+2)+total k-ks k-4*(e-i-j))/4=L+r+i+j+1 ∧
    (2*((p:ℝ)+2)-total k+ks k+4*(e-i-j))/4=r-i-j+1:=by
  obtain ⟨H,K,_,_,D,P,_⟩:=arithmetic hp even
  have V:(total k:ℝ)-ks k=2*high k:=by
    have V:=congrArg (fun n:ℕ=>(n:ℝ)) H
    simp only [Nat.cast_sub K,Nat.cast_mul,Nat.cast_ofNat] at V;exact V
  have E:(high k:ℝ)=low k+2*degree k:=by exact_mod_cast D
  have X:(p:ℝ)=low k+2*level k p:=by exact_mod_cast P
  dsimp only;constructor <;> linarith

theorem polar {k:Weights} {p:ℕ} (hp:transmits k p) (even:(total k)%2=0) (i j:ℕ):
    color k (degree k) p i j=(angularFactor k p i j:ℝ):=by
  obtain ⟨_,_,T,U,_,_,_⟩:=arithmetic hp even
  obtain ⟨A,B⟩:=energy hp even i j
  have endpt (s n:ℕ) (P:2*(s/2)=s):Gamma (((s:ℝ)+2+2*n)/2)=((s/2+n).factorial:ℝ):=by
    have C:2*((s/2:ℕ):ℝ)=s:=by exact_mod_cast P
    rw [show ((s:ℝ)+2+2*n)/2=↑(s/2+n:ℕ)+1 by push_cast;linarith,Gamma_nat_eq_factorial]
  unfold color angularFactor;dsimp only
  rw [A,B,endpt _ _ U,endpt _ _ T,
    show (low k:ℝ)+level k p+i+j+1=↑(low k+level k p+i+j:ℕ)+1 by push_cast;rfl,
    Gamma_nat_eq_factorial]
  split_ifs with S
  · rw [show (level k p:ℝ)-i-j+1=↑(level k p-i-j:ℕ)+1 by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)],Gamma_nat_eq_factorial]
    push_cast;rfl
  · have Q:(level k p:ℝ)-i-j+1= -((i+j-level k p-1:ℕ):ℝ):=by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)];push_cast;ring
    rw [Q,Gamma_neg_nat_eq_zero];simp

theorem strict_cutoff {k:Weights} {p i j:ℕ} (hp:transmits k p) (even:(total k)%2=0):
    color k (degree k) p i j=0 ↔ (level k p < i + j) := by
  rw [polar hp even];unfold angularFactor;dsimp only;split_ifs with s
  · have P:0<(1+(p:ℚ))*(low k+level k p+i+j).factorial/
        (((ku k/2+i).factorial:ℚ)*(level k p-i-j).factorial*(kt k/2+j).factorial):=by positivity
    exact iff_of_false (by exact_mod_cast P.ne') (by omega)
  · simp [show level k p < i+j by omega]

#print axioms polar
#print axioms strict_cutoff
end
end AdS4CFT3.MellinBPSAllColorFactorials
