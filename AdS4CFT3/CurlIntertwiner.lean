import AdS4CFT3.GeometricCurlModes
import AdS4CFT3.DiracIntertwiner
import AdS4CFT3.VectorSparse
/-! # Intertwining the actual exterior curl with the diagonalized shell matrix -/
noncomputable section
namespace AdS4CFT3.OneLoop.Frame
open AdS4CFT3.OneLoop.Angular.Vector
def synthesizedRow {l:ℕ} (x y : ℂ) (a b:Fin 3) (r:Fin (l+1)) (q:H) :=
  ∑z : Fin (l+1),curlMatrix l (a,z) (b,r)*orbital x y z q
private theorem synDiag {l:ℕ} (x y:ℂ) (b : Fin 3) (r : Fin (l+1)) (q:H) :
    synthesizedRow x y b b r q =
    (2+2*((r.val:ℂ)-(l:ℂ)/2)*((b.val:ℂ)-1))*orbital x y r q := by
  simp [synthesizedRow,sparse,ite_mul]
private theorem synRise {l:ℕ} (x y:ℂ) (a b:Fin 3) (r:Fin (l+1)) (q:H) (ha : a.val+1=b.val) :
    synthesizedRow x y a b r q =
    (b.val:ℂ)*((l-r.val:ℕ):ℂ)*mode x y (r.val+1) (l-r.val-1) q := by
  have hne : a≠b := fun h => by subst b;omega
  simpa only [synthesizedRow,sparse,if_neg hne,if_pos ha] using raiseSum x y (b.val:ℂ) r q
private theorem synLower {l:ℕ} (x y:ℂ) (a b:Fin 3) (r:Fin (l+1)) (q:H) (ha : a.val=b.val+1) :
    synthesizedRow x y a b r q =
    (2-(b.val:ℂ))*(r.val:ℂ)*mode x y (r.val-1) (l-r.val+1) q := by
  have hne : a≠b := fun h => by subst b;omega
  have hne' : ¬ a.val+1=b.val :=by omega
  simpa only [synthesizedRow,sparse,if_neg hne,if_neg hne',if_pos ha] using lowerSum x y (2-(b.val:ℂ)) r q
private theorem synFar {l:ℕ} (x y:ℂ) (a b: Fin 3) (r : Fin (l+1)) (q:H)
    (h0:a≠b) (h1:a.val+1≠b.val) (h2:a.val≠b.val+1) : synthesizedRow x y a b r q=0 := by
  simp [synthesizedRow,sparse,h0,h1,h2]
/-- The geometric curl on every explicit angular one-form is exactly the
independently-defined curl matrix acting on that column. -/
theorem curl_intertwines {l : ℕ} (x y:ℂ) (b:Fin 3) (r:Fin (l+1)) {q:H} (hq:‖q‖=1) :
    geoCurl (polarForm b (orbital x y r)) q=
    basisMix (synthesizedRow x y 0 b r q) (synthesizedRow x y 1 b r q)
      (synthesizedRow x y 2 b r q) := by
  obtain ⟨h0,h1,h2⟩:=curl_on_modes x y r.val (l-r.val) hq
  have hr : r.val≤l := by have:=r.isLt;omega
  fin_cases b
  · change geoCurl (polarForm 0 (orbital x y r)) q=basisMix (synthesizedRow x y 0 0 r q) (synthesizedRow x y 1 0 r q) (synthesizedRow x y 2 0 r q)
    rw [synDiag x y 0 r q,synLower _ _ _ _ _ _ (by decide),synFar _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    change geoCurl (polarForm 0 (mode x y r.val (l-r.val))) q=_
    rw [h0]
    congr 1 <;> norm_num [orbital,Nat.cast_sub hr] <;> ring_nf <;> simp
  · change geoCurl (polarForm 1 (orbital x y r)) q=basisMix (synthesizedRow x y 0 1 r q) (synthesizedRow x y 1 1 r q) (synthesizedRow x y 2 1 r q)
    rw [synRise _ _ _ _ _ _ (by decide),synDiag x y 1 r q,synLower _ _ _ _ _ _ (by decide)]
    change geoCurl (polarForm 1 (mode x y r.val (l-r.val))) q=_
    rw [h1]
    congr 1 <;> norm_num [orbital,Nat.cast_sub hr] <;> ring_nf <;> simp
  · change geoCurl (polarForm 2 (orbital x y r)) q=basisMix (synthesizedRow x y 0 2 r q) (synthesizedRow x y 1 2 r q) (synthesizedRow x y 2 2 r q)
    rw [synFar _ _ _ _ _ _ (by decide) (by decide) (by decide),synRise _ _ _ _ _ _ (by decide),synDiag x y 2 r q]
    change geoCurl (polarForm 2 (mode x y r.val (l-r.val))) q=_
    rw [h2]
    congr 1 <;> norm_num [orbital,Nat.cast_sub hr] <;> ring_nf <;> simp
#print axioms curl_intertwines
end AdS4CFT3.OneLoop.Frame
