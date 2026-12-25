import AdS4CFT3.SuperchargeBasis
import AdS4CFT3.FlavorCartanAction
/-! Which of the entire 24-element Cartan-adapted physical odd basis
kill a nonzero scalar state of highest weight [p,0,q] at Δ=(p+q)/2.
The dimension below is the dimension of the **constructed** annihilator
subspace. A possible additional cancellation between nonzero images
cannot be excluded from the minimal unitary-square interface alone. -/
noncomputable section
namespace AdS4CFT3.ProtectedFractions
open FlavorCartans FlavorCartanAction SuperchargeBasis BPSSquares UnitaryBPS
open Orthosymplectic InternalKillingBracket

def flag (p q : ℕ) (i:Idx) : Bool :=
  if i.1=2 then if i.2.2.1 then decide (q=0) else decide (p=0) else i.2.2.1
def selected (p q : ℕ) : Finset Idx := Finset.univ.filter (fun i=>flag p q i=true)

private theorem weight_flags (p q:ℕ) (hd:0<p+q) (a:A) (b s r:Bool) :
    (((p:ℝ)+q)/2+sig s*measured a p q=0) ↔ flag p q (a,b,s,r)=true := by
  by_cases ha:a=2
  · cases s
    · rw [show ((p:ℝ)+q)/2+sig false*measured a p q=(p:ℝ) by simp [sig,signZ,measured,ha] <;> ring]
      simp [flag,ha]
    · rw [show ((p:ℝ)+q)/2+sig true*measured a p q=(q:ℝ) by simp [sig,signZ,measured,ha] <;> ring]
      simp [flag,ha]
  · cases s
    · rw [show ((p:ℝ)+q)/2+sig false*measured a p q=((p+q:ℕ):ℝ) by simp [sig,signZ,measured,ha] <;> ring]
      simp only [flag,ha,if_false,Bool.false_eq_true,iff_false];exact_mod_cast ne_of_gt hd
    · rw [show ((p:ℝ)+q)/2+sig true*measured a p q=0 by simp [sig,signZ,measured,ha]]
      simp [flag,ha]

variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
def Weights (k p q:ℕ) (π : Core (Label k 0) V) (v:V) (Δ:ℝ) : Prop :=
  ∀ a,Weight π (basis k a) v Δ 0 (measured a p q)

/-- Unlike the dimension count alone, an iff for *each* element of the
explicit physical supercharge basis: the other basis elements have
strictly positive norm after acting on the state. -/
theorem kills_iff (k p q:ℕ) (hd:0<p+q) (π : Core (Label k 0) V) (v:V) (hv:v≠0)
    (hw:Weights k p q π v (((p:ℝ)+q)/2)) (i:Idx) :
    π.odd (member k i) v=0 ↔ i∈selected p q := by
  rcases i with ⟨a,b,s,r⟩
  have h:Weight π (turn (basis k a) r) v (((p:ℝ)+q)/2) 0 (measured a p q) := by
    obtain ⟨hH,hJ,hR⟩:=hw a
    exact ⟨hH,hJ,by rw [turn_plane];exact hR⟩
  rw [realization,shortening_iff π _ (turn_orthogonal _ (orthonormal k a) r) b s v hv _ 0 _ h]
  simpa only [mul_zero,add_zero,selected,Finset.mem_filter,Finset.mem_univ,true_and] using weight_flags p q hd a b s r

theorem count (p q:ℕ) (hd:0<p+q) : (selected p q).card=if p=0 ∨ q=0 then 12 else 8 := by
  have h0:(selected 0 1).card=12:=by decide
  have h1:(selected 1 0).card=12:=by decide
  have h2:(selected 1 1).card=8:=by decide
  by_cases hp:p=0
  · have hq:q≠0:=by omega
    have hh:selected p q=selected 0 1:=by ext i;simp [selected,flag,hp,hq]
    rw [hh,h0];simp [hp]
  · by_cases hq:q=0
    · have hh:selected p q=selected 1 0:=by ext i;simp [selected,flag,hp,hq]
      rw [hh,h1];simp [hq]
    · have hh:selected p q=selected 1 1:=by ext i;simp [selected,flag,hp,hq]
      rw [hh,h2];simp [hp,hq]

def evaluation (k:ℕ) (π : Core (Label k 0) V) (v:V) : Odd (Label k 0)→ₗ[ℝ]V where
  toFun Q:=π.odd Q v
  map_add' Q P:=by simp
  map_smul' t Q:=by simp

def killSpan (k p q:ℕ) : Submodule ℝ (Odd (Label k 0)) :=
  Submodule.span ℝ (Set.range fun i:(selected p q)=>member k i.val)

theorem killSpan_rank (k p q:ℕ) (hd:0<p+q) :
    Module.finrank ℝ (killSpan k p q)=if p=0 ∨ q=0 then 12 else 8 := by
  have hh:LinearIndependent ℝ (fun i:(selected p q)=>member k i.val):=(independent k).comp (fun i:(selected p q)=>i.val) Subtype.val_injective
  rw [killSpan,finrank_span_eq_card hh,Fintype.card_coe,count p q hd]

theorem killSpan_le (k p q:ℕ) (hd:0<p+q) (π : Core (Label k 0) V) (v:V) (hv:v≠0)
    (hw:Weights k p q π v (((p:ℝ)+q)/2)) :
    killSpan k p q≤LinearMap.ker (evaluation k π v) := by
  apply Submodule.span_le.mpr;rintro _ ⟨i,rfl⟩
  exact (kills_iff k p q hd π v hv hw i.val).mpr i.property

/-- Genuine lower bound on the full annihilator (among 24 supercharges
at k>2). Additional annihilating linear combinations are not ruled
out merely by checking each nonsaturating basis vector separately. -/
theorem annihilator_lower_bound (k p q:ℕ) (hd:0<p+q) (π : Core (Label k 0) V) (v:V) (hv:v≠0)
    (hw:Weights k p q π v (((p:ℝ)+q)/2)) :
    (if p=0∨q=0 then 12 else 8)≤Module.finrank ℝ (LinearMap.ker (evaluation k π v)) := by
  rw [←killSpan_rank k p q hd];exact Submodule.finrank_mono (killSpan_le k p q hd π v hv hw)

end AdS4CFT3.ProtectedFractions
#print axioms AdS4CFT3.ProtectedFractions.kills_iff
#print axioms AdS4CFT3.ProtectedFractions.annihilator_lower_bound
