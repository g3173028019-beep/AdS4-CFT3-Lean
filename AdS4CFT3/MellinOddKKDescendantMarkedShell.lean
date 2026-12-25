import AdS4CFT3.MellinOddKKDescendantColumnReadout
import AdS4CFT3.MellinOddKKDescendantFourLegFactor
import AdS4CFT3.MellinOddKKSingleSumPrimaryNode
/-!
# Restore the clipped source and contract its marked four-leg shell

The signed-beta functional acts on a polynomial of degree at most M
in each row/column coordinate. Terms discarded at b>m or c>m vanish
in the original integer summand before any denominator is divided.
The only surviving marked orders are j≤min(M,2(d−r)).
-/
namespace AdS4CFT3.MellinOddKKDescendantMarkedShell
open Finset
open MellinOddKKPrimaryColumnCollapse (legA legB legC legD castF Function3 choose4 Q separated)
open MellinOddKKDirichletNodeFunctional (node mixed B)
open MellinOddKKDescendantColumnMarker (weighted delta)
open MellinOddKKDescendantColumnProfile (profile vanishes)
open MellinOddKKDescendantColumnReadout (transformed two)
open MellinOddKKDescendantFourLegFactor (scale weights actual)
open MellinOddKKIntegerAngular (core term shell isum_cast multinomial)
open MellinOddKKCompositionQuadrature (prune)
noncomputable section

def observed (M:ℕ) (T a b:ℚ) (f:ℕ→ℚ):ℚ:=
  ∑i∈range (M+1),∑h∈range (M-i+1),∑k∈range (M-i-h+1),
    (choose4 M i h k:ℚ)*weights T a b i h k (M-i-h-k)*f (i+k)

theorem original {T P v:ℚ} (H:0<T+T) (K:0<P+v) (M:ℕ) (f:ℕ→ℚ):
    Q M T P v (weighted (fun k=>castF (f k)) legA legB legC legD M)=observed M T P v f:=by
  unfold weighted observed
  simp only [map_sum]
  apply sum_congr rfl;intro a ha;apply sum_congr rfl;intro b hb;apply sum_congr rfl;intro c hc
  simp only [mem_range] at ha hb hc
  let e:=M-a-b-c
  have V:a+b+c+e=M:=by dsimp [e];omega
  have F:(choose4 M a b c:Function3)*legA^a*legB^b*legC^c*legD^e*castF (f (a+c))=
      (fun w x y=>(choose4 M a b c:ℚ)*f (a+c)*(-1:ℚ)^(b+c)*
        (node w^(a+b)*(1-node w)^(c+e))*(node x^a*(1-node x)^c)*(node y^e*(1-node y)^b)):=by
    funext w x y;change (choose4 M a b c:ℚ)*(node w*node x)^a*(-node w*(1-node y))^b*
      (-(1-node w)*(1-node x))^c*((1-node w)*node y)^e*f (a+c)=_
    simp only [mul_pow,pow_add]
    rw [neg_pow (node w) b,neg_pow (1-node w) c];ring
  rw [F,separated,mixed H _ _ _ (by omega),mixed K _ _ _ (by omega),mixed K _ _ _ (by omega)]
  unfold weights;change _=(choose4 M a b c:ℚ)*((-1:ℚ)^(b+c)*B T T (a+b) (c+e)*
    B P v a c*B P v e b)*f (a+c);ring

def contracted (M n:ℕ) (z T a b:ℚ):ℚ:=
  ∑j∈range (min M (2*n)+1),(M.choose j:ℚ)*delta (profile z M n) j*two M j T a b

theorem cutoff {T P v:ℚ} (H:0<T+T) (K:0<P+v) (M n:ℕ) (z:ℚ):
    observed M T P v (profile z M n)=contracted M n z T P v:=by
  rw [←original H K,transformed H K];unfold contracted
  apply prune _ (Nat.min_le_left _ _)
  intro j hj jM;rw [vanishes _ _ _ _ (by omega)];ring

theorem dead (V:ℤ) (J d m r a b c e:ℕ) (out:m<b ∨ m<c):term V J d m r a b c e=0:=by
  unfold term core;dsimp only
  rcases out with h|h
  · rw [MellinOddKKSingleSumPrimaryNode.dead_leg h];ring
  · rw [MellinOddKKSingleSumPrimaryNode.dead_leg h];ring

theorem unclip (V:ℤ) (J d m r:ℕ):
    let M:=J-2*r
    (shell V J d m r:ℚ)=∑a∈range (M+1),∑b∈range (M-a+1),∑c∈range (M-a-b+1),
      (term V J d m r a b c (M-a-b-c):ℚ):=by
  let M:=J-2*r
  unfold shell;simp only [isum_cast]
  apply sum_congr rfl;intro a ha
  have h (b:ℕ):∑c∈range (min m (M-a-b)+1),(term V J d m r a b c (M-a-b-c):ℚ)=
      ∑c∈range (M-a-b+1),(term V J d m r a b c (M-a-b-c):ℚ):=by
    apply (prune _ (Nat.min_le_right _ _) ?_).symm
    intro c hc hj;rw [dead _ _ _ _ _ _ _ _ _ (Or.inr (by omega)),Int.cast_zero]
  change (∑b∈range (min m (M-a)+1),∑c∈range (min m (M-a-b)+1),
    (term V J d m r a b c (M-a-b-c):ℚ))=_
  simp_rw [h];apply (prune _ (Nat.min_le_right _ _) ?_).symm
  intro b hb hJ;apply sum_eq_zero;intro c hc
  rw [dead _ _ _ _ _ _ _ _ _ (Or.inl (by omega)),Int.cast_zero]

theorem readout {V:ℤ} (hV:1<V) (J d m r:ℕ) (hr:2*r≤J) (rd:r≤d):
    let u:=((V:ℚ)-1)/2;let A:=(V:ℚ)/2
    (shell V J d m r:ℚ)=scale u A J r*
      contracted (J-2*r) (d-r) (A+r) (u+r) (A+d+m) (-(m:ℚ)):=by
  have hv:1<(V:ℚ):=by exact_mod_cast hV
  have U:0<(((V:ℚ)-1)/2+r)+(((V:ℚ)-1)/2+r):=by linarith [Nat.cast_nonneg (α:=ℚ) r]
  have P:0<((V:ℚ)/2+d+m)+ -(m:ℚ):=by linarith
  dsimp only;rw [unclip,←cutoff U P];unfold observed
  simp only [mul_sum]
  apply sum_congr rfl;intro a ha;apply sum_congr rfl;intro b hb;apply sum_congr rfl;intro c hc
  simp only [mem_range] at ha hb hc
  exact actual hV J d m r a b c (J-2*r-a-b-c) hr rd (by omega)

#print axioms readout
end
end AdS4CFT3.MellinOddKKDescendantMarkedShell
