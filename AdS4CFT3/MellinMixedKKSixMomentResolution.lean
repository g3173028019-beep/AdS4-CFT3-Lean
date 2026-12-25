import AdS4CFT3.MellinMixedKKLobattoNodes
/-!
# Exactly what six angular CFT data can distinguish at a resolved charge

The two rational transforms are not merely convenient inequalities.
The Gaussian and Lobatto laws realize both endpoints for every x by
the same fixed laws. Their convex mixtures realize every intermediate
value at each fixed x. Thus even a noiseless six-moment experiment
cannot select a proper subinterval without a further physical input.
The midpoint has an exact worst-case error, half the explicit gap.
-/
namespace AdS4CFT3.MellinMixedKKSixMomentResolution
open Set Finset Real
open MellinMixedKKAtomicSaturation (Rule)
open MellinMixedKKSixMomentAngularEnvelope (signal envelope)
open MellinMixedKKSixMomentHermite (lower upper moments gap exact_gap gden_pos lden_pos)
noncomputable section

def joined {a b:ℕ} (r:Rule a) (s:Rule b) {θ:ℝ} (pos:0<θ) (less:θ<1):Rule (a+b) where
  node:=Fin.addCases r.node s.node
  weight:=Fin.addCases (fun i=>(1-θ)*r.weight i) (fun j=>θ*s.weight j)
  positive:=by
    intro i;refine Fin.addCases (fun j=>?_) (fun k=>?_) i
    · simpa only [Fin.addCases_left] using mul_pos (sub_pos.mpr less) (r.positive j)
    · simpa only [Fin.addCases_right] using mul_pos pos (s.positive k)
  allowed:=by
    intro i;refine Fin.addCases (fun j=>?_) (fun k=>?_) i
    · simpa only [Fin.addCases_left] using r.allowed j
    · simpa only [Fin.addCases_right] using s.allowed k
  reproduce:=by
    intro j h;rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left,Fin.addCases_right,mul_assoc,←mul_sum,r.reproduce j h,s.reproduce j h]
    ring

theorem mixed_signal {a b:ℕ} (r:Rule a) (s:Rule b) {θ:ℝ} (p:0<θ) (l:θ<1) (x:ℝ):
    let t:=joined r s p l
    signal t.node t.law x=(1-θ)*signal r.node r.law x+θ*signal s.node s.law x :=by
  dsimp only
  unfold signal;rw [(joined r s p l).integrate,r.integrate,s.integrate,Fin.sum_univ_add]
  simp only [joined,Fin.addCases_left,Fin.addCases_right,mul_assoc,mul_sum]

def possible (x y:ℝ):Prop:=∃k:ℕ,∃r:Rule k,signal r.node r.law x=y

theorem has_width {x:ℝ} (xp:0<x) (xu:x<1):0<upper x-lower x:=by
  rw [exact_gap xp];unfold gap
  positivity [sub_pos.mpr xu,lden_pos xp.le,gden_pos xp.le]

/-- The exact positive-measure indeterminacy interval. Finite-support
measures already attain all points that any allowed angular law can. -/
theorem exact_interval {x y:ℝ} (xp:0<x) (xu:x<1):
    possible x y ↔ y∈Icc (lower x) (upper x) :=by
  constructor
  · rintro ⟨n,r,rfl⟩
    exact envelope (measurable_of_countable r.node) r.supported r.data xp xu.le
  · intro Y
    let G:=Classical.choice MellinMixedKKGaussianNodes.isolated
    let A:=G.rule
    let B:=MellinMixedKKLobattoNodes.rule
    have L:signal A.node A.law x=lower x:=G.extremal xp xu.le
    have U:signal B.node B.law x=upper x:=MellinMixedKKLobattoNodes.extremal xp xu.le
    rcases Y.1.eq_or_lt with eq|lo
    · exact ⟨3,A,L.trans eq⟩
    rcases Y.2.eq_or_lt with eq|hi
    · exact ⟨4,B,U.trans eq.symm⟩
    let θ:ℝ:=(y-lower x)/(upper x-lower x)
    have W:=has_width xp xu
    have p:0<θ:=div_pos (sub_pos.mpr lo) W
    have l:θ<1:=(div_lt_one W).2 (by linarith)
    refine ⟨7,joined A B p l,?_⟩
    rw [mixed_signal A B p l x,L,U]
    dsimp [θ];field_simp [W.ne'] <;> ring

def midpoint (x:ℝ):ℝ:=(lower x+upper x)/2

theorem best_possible {x:ℝ} (xp:0<x) (xu:x<1) (guess:ℝ):
    gap x/2≤max |lower x-guess| |upper x-guess| := by
  rw [←exact_gap xp]
  have a:=le_max_left |lower x-guess| |upper x-guess|
  have b:=le_max_right |lower x-guess| |upper x-guess|
  linarith only [neg_le_abs (lower x-guess),le_abs_self (upper x-guess),a,b]

theorem attains_minimax {x y:ℝ} (xp:0<x) (xu:x<1) (feasible:possible x y):
    |y-midpoint x|≤gap x/2 :=by
  obtain ⟨lo,hi⟩:=(exact_interval xp xu).1 feasible
  rw [←exact_gap xp];unfold midpoint
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms exact_interval
#print axioms best_possible
end
end AdS4CFT3.MellinMixedKKSixMomentResolution
