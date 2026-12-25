import AdS4CFT3.MellinBPSAllColorFactorials
/-!
# The two physical cubic vertices in parity-selected level coordinates

The two original external pair sums need not be sorted in a crossed
channel. Their common smaller endpoint and their even difference
rather than a fixed pairing determine the four factorial arguments.
The proof also derives the channel rank (the sum of the two transverse
polar imbalances) from all four original external weights.
-/
namespace AdS4CFT3.MellinBPSFlatChargeVertexLevels
open MellinAllBPSExchangeSupport (Weights low high transmits)
open MellinAllBPSExchangeResidue (total kt ku ks)
open MellinAllBPSChannelKinematics (degree)
open MellinBPSAllColorFactorials (level arithmetic)
open MellinBPSFlatFactorialResidue (vertex)
noncomputable section

theorem paired (k:Weights):
    (k.a+k.b=high k ∧ k.c+k.d=high k+ks k) ∨
    (k.c+k.d=high k ∧ k.a+k.b=high k+ks k):=by
  rcases k with ⟨a,b,c,d⟩
  simp only [high,ks,Nat.dist,Nat.min_def];split_ifs <;> omega

theorem polar_rank {k:Weights} (ev:(total k)%2=0):
    low k=ku k/2+kt k/2 ∧ ks k=2*(ks k/2) ∧
    ku k=2*(ku k/2) ∧ kt k=2*(kt k/2):=by
  rcases k with ⟨a,b,c,d⟩
  simp only [low,ks,kt,ku,Nat.dist,Nat.max_def,total] at *
  split_ifs <;> omega

theorem vertex_at (L E r:ℕ) (h:r<E):
    vertex (L+2*E) (L+2*r)=(E-r-1).factorial*(L+E+r).factorial:=by
  unfold vertex
  rw [show (L+2*E-(L+2*r))/2=E-r by omega,show (L+2*E+(L+2*r))/2=L+E+r by omega]

def product (L E g r:ℕ):ℕ:=
  (E-r-1).factorial*(E+g-r-1).factorial*(L+E+r).factorial*(L+E+g+r).factorial

theorem original {k:Weights} {p:ℕ} (ok:transmits k p) (ev:(total k)%2=0):
    vertex (k.a+k.b) p*vertex (k.c+k.d) p=
      product (low k) (degree k) (ks k/2) (level k p):=by
  obtain ⟨_,_,_,_,D,P,_,R⟩:=arithmetic ok ev
  obtain ⟨_,K,_,_⟩:=polar_rank ev
  have A:vertex (high k) p=(degree k-level k p-1).factorial*
      (low k+degree k+level k p).factorial:=by
    conv_lhs=>rw [D,P]
    exact vertex_at _ _ _ R
  have B:vertex (high k+ks k) p=(degree k+ks k/2-level k p-1).factorial*
      (low k+degree k+ks k/2+level k p).factorial:=by
    conv_lhs=>rw [show high k+ks k=low k+2*(degree k+ks k/2) by omega,P]
    rw [vertex_at _ _ _ (by omega),Nat.add_assoc (low k) (degree k) (ks k/2)]
  rcases paired k with ⟨S,T⟩|⟨T,S⟩ <;> rw [S,T,A,B] <;> unfold product <;> ring

theorem degree_sum {k:Weights} {p:ℕ} (ok:transmits k p) (ev:(total k)%2=0):
    (total k)/2=low k+2*degree k+ks k/2:=by
  have H:=arithmetic ok ev;have K:=polar_rank ev
  omega

#print axioms original
#print axioms degree_sum
end
end AdS4CFT3.MellinBPSFlatChargeVertexLevels
