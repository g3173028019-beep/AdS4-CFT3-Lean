import AdS4CFT3.M2AllRankProtectedCrossSewing
import AdS4CFT3.M2AllRankOrderedColorLoops
/-!
# The actual localized opposite-null closed trace network
The original all-rank ordered Wick graph is evaluated on two
opposite null sites. The Hermitian-conjugate right word uses
the reversed trace cycle. In the actual network every same-site
Wick edge is zero; the remaining cross sewings are exactly the
permutations already constructed in the finite inventory.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2AllRankTraceGram
open Finset Complex M2AllRankOrdered M2FIRankTwo.Ordered
variable {n N:ℕ}

def slotsEquiv (n:ℕ):NullSlots n≃Fin (n+n):=finSumFinEquiv

def leftSlot (i:Fin n):Fin (n+n):=slotsEquiv n (Sum.inl i)
def rightSlot (i:Fin n):Fin (n+n):=slotsEquiv n (Sum.inr i)

def nullTraceNetwork (s t:Equiv.Perm (Fin n)):TraceNetwork 2 (n+n):=
  ⟨nullSite ∘ (slotsEquiv n).symm,(slotsEquiv n).permCongr (nullPerm s t),by
    intro i
    obtain ⟨j,rfl⟩:∃j,slotsEquiv n j=i:=⟨(slotsEquiv n).symm i,by simp⟩
    cases j <;>simp [nullSite,nullPerm]⟩

def nullPolarizations:Fin 2→Spinor:=![(1,0),(0,1)]

def networkCross {s t:Equiv.Perm (Fin n)} (m:Sewing (n+n)):Prop:=
  ∀i,(nullTraceNetwork s t).site (m.val i)≠(nullTraceNetwork s t).site i

def liftNullSewing (p:Equiv.Perm (Fin n)):Sewing (n+n):=
  ⟨(slotsEquiv n).permCongr (crossSewing p),by
    constructor
    · intro i
      simp only [Equiv.permCongr_apply,Equiv.symm_apply_apply]
      rw [(crossSewing_cross p).1]
      simp
    · intro i E
      have N:= (crossSewing_cross p).2 ((slotsEquiv n).symm i)
      apply N
      have H:=congrArg ((slotsEquiv n).symm) E
      simpa only [Equiv.permCongr_apply,Equiv.symm_apply_apply] using congrArg nullSite H⟩

lemma lift_null_cross (s t p:Equiv.Perm (Fin n)):
    networkCross (s:=s) (t:=t) (liftNullSewing p):=by
  intro i
  change nullSite ((slotsEquiv n).symm ((slotsEquiv n).permCongr (crossSewing p) i))≠
    nullSite ((slotsEquiv n).symm i)
  simpa only [Equiv.permCongr_apply,Equiv.symm_apply_apply] using (crossSewing_cross p).2 ((slotsEquiv n).symm i)

def unliftNullSewing (m:Sewing (n+n)):Equiv.Perm (NullSlots n):=
  (slotsEquiv n).permCongr.symm m.val

lemma unlift_cross_match (s t:Equiv.Perm (Fin n)) (m:Sewing (n+n))
    (H:networkCross (s:=s) (t:=t) m):CrossMatch (unliftNullSewing m):=by
  let e:=slotsEquiv n
  constructor
  · intro i
    change e.symm (m.val (e (e.symm (m.val (e i)))))=i
    rw [e.apply_symm_apply,m.property.1,e.symm_apply_apply]
  · intro i
    change nullSite (e.symm (m.val (e i)))≠nullSite i
    simpa [nullTraceNetwork,e] using H (e i)

lemma unlift_lift_null (p:Equiv.Perm (Fin n)):
    unliftNullSewing (liftNullSewing p)=crossSewing p:=
  (slotsEquiv n).permCongr.symm_apply_apply _

def actualCrossSewingEquiv (s t:Equiv.Perm (Fin n)):
    Equiv.Perm (Fin n)≃{m:Sewing (n+n)//networkCross (s:=s) (t:=t) m}:=
  ⟨fun p=>⟨liftNullSewing p,lift_null_cross s t p⟩,
    fun m=>crossUnsew (unliftNullSewing m.val) (unlift_cross_match s t m.val m.property),
    fun p=>by
      apply Equiv.ext
      intro i
      change crossLeft (unliftNullSewing (liftNullSewing p)) i=p i
      rw [unlift_lift_null]
      simp [crossLeft],
    fun m=>by
      apply Subtype.ext
      apply Subtype.ext
      have E:=congrArg Subtype.val ((crossSewingEquiv n).apply_symm_apply
        ⟨unliftNullSewing m.val,unlift_cross_match s t m.val m.property⟩)
      change (slotsEquiv n).permCongr
        (crossSewing (crossUnsew (unliftNullSewing m.val) (unlift_cross_match s t m.val m.property)))=m.val.val
      change crossSewing (crossUnsew (unliftNullSewing m.val) (unlift_cross_match s t m.val m.property))=
        unliftNullSewing m.val at E
      rw [E]
      exact (slotsEquiv n).permCongr.apply_symm_apply m.val.val⟩

lemma left_slot_lt_right (i j:Fin n):leftSlot i<rightSlot j:=by
  unfold leftSlot rightSlot slotsEquiv
  rw [finSumFinEquiv_apply_left,finSumFinEquiv_apply_right]
  change (i:ℕ)<n+(j:ℕ)
  omega

def leftEmbed (n:ℕ):Fin n↪Fin (n+n):=
  ⟨leftSlot,fun i j H=>Sum.inl.inj ((slotsEquiv n).injective H)⟩

lemma actual_lift_leaders (p:Equiv.Perm (Fin n)):
    leaders (liftNullSewing p)=univ.map (leftEmbed n):=by
  apply Finset.ext
  intro i
  obtain ⟨j,rfl⟩:∃j,slotsEquiv n j=i:=⟨(slotsEquiv n).symm i,by simp⟩
  cases j with
  | inl j=>
    have H:(liftNullSewing p).val (leftSlot j)=rightSlot (p j):=by
      simp [liftNullSewing,leftSlot,rightSlot]
    have T:leftSlot j∈leaders (liftNullSewing p):=mem_filter.mpr ⟨mem_univ _,by rw [H];exact left_slot_lt_right _ _⟩
    exact iff_of_true T (Finset.mem_map.mpr ⟨j,mem_univ _,rfl⟩)
  | inr j=>
    have H:(liftNullSewing p).val (rightSlot j)=leftSlot (p.symm j):=by
      simp [liftNullSewing,leftSlot,rightSlot]
    have T:rightSlot j∉leaders (liftNullSewing p):=by
      simp only [leaders,mem_filter,mem_univ,true_and,H]
      exact not_lt_of_ge (left_slot_lt_right _ _).le
    exact iff_of_false T (by
      simp only [Finset.mem_map,mem_univ,true_and]
      rintro ⟨i,E⟩
      exact Sum.inl_ne_inr ((slotsEquiv n).injective E))

def actualNullColors (u v:Fin n→Fin N):Coloring N (n+n):=
  nullColoring u v ∘ (slotsEquiv n).symm

def actualNullColoringEquiv (N n:ℕ):(Fin n→Fin N)×(Fin n→Fin N)≃Coloring N (n+n):=
  ⟨fun p=>actualNullColors p.1 p.2,
    fun w=>(fun i=>w (leftSlot i),fun j=>w (rightSlot j)),
    fun p=>by apply Prod.ext <;>funext i <;>simp [actualNullColors,leftSlot,rightSlot,nullColoring],
    fun w=>by
      funext i
      obtain ⟨j,rfl⟩:∃j,slotsEquiv n j=i:=⟨(slotsEquiv n).symm i,by simp⟩
      cases j <;>simp [actualNullColors,leftSlot,rightSlot,nullColoring]⟩

theorem actual_lift_compatible (s t p:Equiv.Perm (Fin n)) (u v:Fin n→Fin N):
    validColors (nullTraceNetwork s t) (liftNullSewing p) (actualNullColors u v)↔
      ∀i:Fin n,(u i,u (s i))=(v (t.symm (p i)),v (p i)):=by
  rw [←cross_sewing_compatible]
  constructor
  · intro H i
    simpa [validColors,nullTraceNetwork,actualNullColors,liftNullSewing] using H (slotsEquiv n i)
  · intro H i
    obtain ⟨j,rfl⟩:∃j,slotsEquiv n j=i:=⟨(slotsEquiv n).symm i,by simp⟩
    simpa [validColors,nullTraceNetwork,actualNullColors,liftNullSewing] using H j

theorem actual_non_cross_zero (x:Fin N→ℝ) (s t:Equiv.Perm (Fin n)) (m:Sewing (n+n))
    (u:Coloring N (n+n)) (H:¬networkCross (s:=s) (t:=t) m):
    topologicalGraph x (nullTraceNetwork s t) nullPolarizations m u=0:=by
  unfold networkCross at H
  push_neg at H
  obtain ⟨i,I⟩:=H
  have E:=exactly_one_end m i
  rcases E.2 with J|J
  · unfold topologicalGraph
    apply Finset.prod_eq_zero J
    simp [kernel,I]
  · unfold topologicalGraph
    apply Finset.prod_eq_zero J
    rw [m.property.1]
    simp [kernel,I]

end AdS4CFT3.M2AllRankTraceGram
