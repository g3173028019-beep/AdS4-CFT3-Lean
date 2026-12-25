import AdS4CFT3.ExchangeAnalytic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Perm

/-! # The labelled six-point tree from two identical quartic vertices
The model is a single identical scalar, local g φ⁴/4!, and no other
interaction at this order. A cut is a 3|3 split of six labelled external
legs. Complementary sides give the same diagram. This is not a claim
about any other bulk fields or the complete correlator of a CFT. -/

namespace AdS4CFT3.SixTree
open MeasureTheory Set Filter
open scoped Topology BigOperators
noncomputable section

abbrev Label := Fin 6
abbrev Cut := Finset Label
abbrev Vec := Fin 3 → ℝ

/-- Each side of each partition, counted separately. -/
def oriented : Finset Cut := (Finset.univ : Cut).powersetCard 3

/-- Unique canonical side, chosen to exclude label zero. No preferential
external insertion survives in the final amplitude. -/
def ten : Finset Cut := ((Finset.univ : Cut).erase 0).powersetCard 3

@[simp] theorem mem_oriented {s : Cut} : s∈oriented ↔ s.card=3 := Finset.mem_powersetCard_univ

@[simp] theorem mem_ten {s : Cut} : s∈ten ↔ s.card=3 ∧ 0∉s := by
  rw [ten,Finset.mem_powersetCard]
  constructor
  · intro ⟨h,hs⟩
    exact ⟨hs,fun hzero => (Finset.mem_erase.mp (h hzero)).1 rfl⟩
  · intro ⟨hs,hzero⟩
    refine ⟨fun i hi => Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩,hs⟩
    rintro rfl; contradiction

theorem cut_counts : oriented.card=20 ∧ ten.card=10 := by
  simp [oriented,ten,Finset.card_powersetCard,Nat.choose]

private theorem compl_three {s : Cut} (hs : s.card=3) : sᶜ.card=3 := by
  simp [Finset.card_compl,hs]

private theorem oriented_partition : oriented = ten ∪ ten.image (fun s : Cut => sᶜ) := by
  ext s; rw [mem_oriented,Finset.mem_union,Finset.mem_image]
  constructor
  · intro hs
    by_cases hz : 0∈s
    · right
      refine ⟨sᶜ,mem_ten.mpr ⟨compl_three hs,?_⟩,compl_compl s⟩
      simpa using hz
    · exact Or.inl (mem_ten.mpr ⟨hs,hz⟩)
  · rintro (h|⟨t,ht,rfl⟩)
    · exact (mem_ten.mp h).1
    · exact compl_three (mem_ten.mp ht).1

private theorem disjoint_halves : Disjoint ten (ten.image (fun s : Cut => sᶜ)) := by
  refine Finset.disjoint_left.mpr ?_
  intro s hs hi
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hi
  exact (mem_ten.mp hs).2 (Finset.mem_compl.mpr (mem_ten.mp ht).2)

/-- Dividing the oriented sum by two is exactly the ten-term quotient,
not an independent postulate on graph weights. -/
theorem sum_oriented {f : Cut → ℂ} (hf : ∀ s∈ten, f sᶜ=f s) :
    ∑ s∈oriented, f s = 2*∑ s∈ten,f s := by
  rw [oriented_partition,Finset.sum_union disjoint_halves,Finset.sum_image]
  · rw [Finset.sum_congr rfl hf]
    ring
  · intro x _ y _ h; exact compl_injective h

/-- The four incident objects at one vertex consist of its three
distinct labelled external legs and the additional internal leg. -/
abbrev SlotAssignment (s : Cut) := Option s ≃ Fin 4

private theorem slots {s : Cut} (hs : s.card=3) :
    Fintype.card (SlotAssignment s)=Nat.factorial 4 := by
  have h : Fintype.card (Option s)=4 := by simp [hs]
  let e : Option s ≃ Fin 4 := Fintype.equivOfCardEq (by simpa using h)
  rw [Fintype.card_equiv e,h]

/-- For a fixed unordered split, the two choices of vertex ordering and
all independent half-edge slot assignments cancel exactly the 1/(2!(4!)²)
from perturbation theory with g φ⁴/4!. Each of the ten terms has g². -/
theorem normalized_wick_weight (s : Cut) (hs : s∈ten) :
    (Fintype.card (Fin 2 × SlotAssignment s × SlotAssignment sᶜ):ℚ) /
      (Nat.factorial 2*(Nat.factorial 4)^2:ℕ) = 1 := by
  have h := (mem_ten.mp hs).1
  simp only [Fintype.card_prod,Fintype.card_fin,slots h,slots (compl_three h)]
  norm_num [Nat.factorial]

/-- Partial energy of a collection of external labels. -/
def esum {K : Type*} [AddCommMonoid K] (k : Label → K) (s : Cut) : K := ∑ i∈s,k i

def channelTerm (k : Label → ℂ) (c : Cut → ℂ) (s : Cut) : ℂ :=
  ExchangeAnalytic.exchange (esum k s) (esum k sᶜ) (c s)

def full (g : ℂ) (k : Label → ℂ) (c : Cut → ℂ) : ℂ :=
  g^2*∑ s∈ten, channelTerm k c s

private theorem term_flips (k : Label → ℂ) (c : Cut → ℂ) (hc : ∀ s, c sᶜ=c s) (s : Cut) :
    channelTerm k c sᶜ=channelTerm k c s := by
  simp only [channelTerm,compl_compl,hc,ExchangeAnalytic.exchange]
  congr 1; ring

private theorem perm_complement (e : Equiv.Perm Label) (s : Cut) :
    e.finsetCongr sᶜ=(e.finsetCongr s)ᶜ := by
  ext j; simp [Equiv.finsetCongr_apply,Finset.mem_map_equiv]

private theorem esum_perm {K : Type*} [AddCommMonoid K] (e : Equiv.Perm Label)
    (k : Label → K) (s : Cut) : esum (fun i => k (e i)) s=esum k (e.finsetCongr s) := by
  simp [esum,Equiv.finsetCongr_apply]

private theorem sum_oriented_perm (e : Equiv.Perm Label) (f : Cut → ℂ) :
    ∑ s∈oriented, f (e.finsetCongr s) = ∑ s∈oriented, f s := by
  apply Finset.sum_bij (fun s _ => e.finsetCongr s)
  · intro s hs; simpa [Equiv.finsetCongr_apply] using hs
  · intro s hs t ht h; exact e.finsetCongr.injective h
  · intro s hs
    refine ⟨e.symm.finsetCongr s,?_,?_⟩
    · simpa [Equiv.finsetCongr_apply] using hs
    · exact e.finsetCongr.apply_symm_apply s
  · intros; rfl

/-- S₆ invariance of the full expression for identical external
operators, with the internal magnitude relabelled along with its set.
Physical momenta implement the required complement relation below. -/
theorem permutation_invariance (g : ℂ) (k : Label → ℂ) (c : Cut → ℂ)
    (hc : ∀ s, c sᶜ=c s) (e : Equiv.Perm Label) :
    full g (fun i => k (e i)) (fun s => c (e.finsetCongr s))=full g k c := by
  let k' := fun i => k (e i)
  let c' := fun s => c (e.finsetCongr s)
  have hc' (s : Cut) : c' sᶜ=c' s := by dsimp only [c']; rw [perm_complement,hc]
  have hterm (s : Cut) : channelTerm k' c' s=channelTerm k c (e.finsetCongr s) := by
    simp only [k',c',channelTerm,esum_perm,perm_complement]
  have h1 := sum_oriented (f:=channelTerm k' c') (fun s _ => term_flips k' c' hc' s)
  have h2 := sum_oriented (f:=channelTerm k c) (fun s _ => term_flips k c hc s)
  have h : (∑ s∈oriented,channelTerm k' c' s)=∑ s∈oriented,channelTerm k c s :=
    (Finset.sum_congr rfl (fun s _ => hterm s)).trans (sum_oriented_perm e (channelTerm k c))
  rw [h1,h2] at h
  exact congrArg (fun t : ℂ => g^2*t) (mul_left_cancel₀ (by norm_num : (2:ℂ)≠0) h)

/-- Independent boundary momentum magnitudes and channel momenta obtained
from actual 3-vectors. -/
def extNorm (p : Label → Vec) (i : Label) : ℝ := Scalar.momentumNorm (p i)

def cutVector (p : Label → Vec) (s : Cut) : Vec := fun j => esum (fun i => p i j) s

def cutNorm (p : Label → Vec) (s : Cut) : ℝ := Scalar.momentumNorm (cutVector p s)

def Conserves (p : Label → Vec) : Prop := ∀ j, ∑ i,p i j=0

def Regular (p : Label → Vec) : Prop :=
  ∀ s∈oriented, 0<esum (extNorm p) s ∧ 0<cutNorm p s

theorem cut_complement (p : Label → Vec) (hp : Conserves p) (s : Cut) :
    cutNorm p sᶜ=cutNorm p s := by
  have hvec : cutVector p sᶜ=fun j => -cutVector p s j := by
    funext j
    have h := (Finset.sum_add_sum_compl s (fun i => p i j)).trans (hp j)
    change (∑ i∈sᶜ,p i j) = -(∑ i∈s,p i j)
    linear_combination h
  unfold cutNorm
  rw [hvec]; simp [Scalar.momentumNorm]

private theorem cut_relabel (e : Equiv.Perm Label) (p : Label → Vec) (s : Cut) :
    cutNorm (fun i => p (e i)) s=cutNorm p (e.finsetCongr s) := by
  unfold cutNorm; congr 1; funext j; exact esum_perm e (fun i => p i j) s

/-- Original complex formula evaluated at the actual positive momentum
magnitudes of the six real Euclidean external vectors. -/
def physical (g : ℝ) (p : Label → Vec) : ℂ :=
  full g (fun i => (extNorm p i:ℂ)) (fun s => (cutNorm p s:ℂ))

/-- Genuine label-permutation invariance at conserved vector momenta;
the complement condition is proved, not a hypothesis on channel data.
The rational expression is physical in the regular region below. -/
theorem physical_permutation (g : ℝ) (p : Label → Vec) (hp : Conserves p)
    (e : Equiv.Perm Label) : physical g (fun i => p (e i))=physical g p := by
  unfold physical
  simp_rw [cut_relabel]
  exact permutation_invariance g (fun i => (extNorm p i:ℂ)) (fun s => (cutNorm p s:ℂ))
    (fun s => congrArg Complex.ofReal (cut_complement p hp s)) e

/-- Real Euclidean bulk tree, by summing the ten radial integrals of
the forced Dirichlet KG responses. Couplings multiply as g². -/
def radial (g : ℝ) (p : Label → Vec) : ℝ :=
  g^2*∑ s∈ten,∫ z in Ioi (0:ℝ), Scalar.profile (esum (extNorm p) s) z*
    Dictionary.channelProfile (cutNorm p s) (esum (extNorm p) sᶜ) z

private theorem esum_cast (k : Label → ℝ) (s : Cut) :
    esum (fun i => (k i:ℂ)) s=((esum k s : ℝ):ℂ) := by simp [esum]

theorem radial_eq_physical (g : ℝ) (p : Label → Vec) (hp : Regular p) :
    (radial g p:ℂ)=physical g p := by
  unfold radial physical full
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  have h := (mem_ten.mp hs).1
  have H := hp s (mem_oriented.mpr h)
  have R := (hp sᶜ (mem_oriented.mpr (compl_three h))).1
  unfold channelTerm
  rw [esum_cast,esum_cast]
  exact ExchangeAnalytic.euclidean_bulk_value H.1 R H.2 (Dictionary.channel_exists H.2 R)

private theorem regular_perm {p : Label → Vec} (hp : Regular p) (e : Equiv.Perm Label) :
    Regular (fun i => p (e i)) := by
  intro s hs
  have h : e.finsetCongr s∈oriented := by simpa [Equiv.finsetCongr_apply] using hs
  have H := hp _ h
  change 0<esum (fun i => extNorm p (e i)) s ∧ 0<cutNorm (fun i => p (e i)) s
  rwa [esum_perm,cut_relabel]

/-- The sum of actual Euclidean bulk radial integrals, not just its
closed rational presentation, is invariant under every permutation. -/
theorem radial_permutation (g : ℝ) (p : Label → Vec) (hp : Conserves p) (hr : Regular p)
    (e : Equiv.Perm Label) : radial g (fun i => p (e i))=radial g p := by
  apply Complex.ofReal_injective
  rw [radial_eq_physical _ _ (regular_perm hr e),radial_eq_physical _ _ hr]
  exact physical_permutation g p hp e

/-- Vary only the anchor external energy so that the independent complex
total energy is T, keeping all other external energies and channel
momenta fixed. This is continuation, not a positive Euclidean limit. -/
def deform (k : Label → ℂ) (T : ℂ) (i : Label) : ℂ :=
  if i=0 then T-esum k ((Finset.univ : Cut).erase 0) else k i

private theorem deform_fixed (k : Label → ℂ) (T : ℂ) (s : Cut) (h : 0∉s) :
    esum (deform k T) s=esum k s := by
  apply Finset.sum_congr rfl
  intro i hi
  have h' : i≠0 := by rintro rfl; contradiction
  simp [deform,h']

private theorem deform_total (k : Label → ℂ) (T : ℂ) : ∑ i,deform k T i=T := by
  rw [← Finset.add_sum_erase (Finset.univ : Cut) (deform k T) (Finset.mem_univ 0)]
  change deform k T 0+esum (deform k T) ((Finset.univ : Cut).erase 0)=T
  rw [deform_fixed _ _ _ (Finset.notMem_erase _ _)]
  simp [deform]

private theorem deformed_full (g : ℂ) (k : Label → ℂ) (c : Cut → ℂ) (T : ℂ) :
    full g (deform k T) c=g^2*∑ s∈ten,
      ExchangeAnalytic.exchange (esum k s) (T-esum k s) (c s) := by
  unfold full
  apply congrArg (fun t : ℂ => g^2*t)
  apply Finset.sum_congr rfl; intro s hs
  have hL := deform_fixed k T s (mem_ten.mp hs).2
  have ht := (Finset.sum_add_sum_compl s (deform k T)).trans (deform_total k T)
  change esum (deform k T) s + esum (deform k T) sᶜ=T at ht
  rw [hL] at ht
  have hR : esum (deform k T) sᶜ=T-esum k s := by linear_combination ht
  simp [channelTerm,hL,hR]

private theorem shifted_pole (A C : ℂ) (h₁ : A+C≠0) (h₂ : C-A≠0) :
    Tendsto (fun T : ℂ => T*ExchangeAnalytic.exchange A (T-A) C)
      (𝓝[≠] (0:ℂ)) (𝓝 (1/(C^2-A^2))) := by
  have hm : Tendsto (fun t : ℂ => t-A) (𝓝[≠] (0:ℂ)) (𝓝[≠] (-A)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h : ContinuousAt (fun t : ℂ => t-A) 0 := by fun_prop
      simpa using h.continuousWithinAt (s:={0}ᶜ) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change t≠0 at ht
      change t-A≠-A
      intro h; apply ht; linear_combination h
  apply ((ExchangeAnalytic.total_energy_pole A C h₁ h₂).comp hm).congr'
  filter_upwards with t
  change (A+(t-A))*_=t*_
  rw [show A+(t-A)=t by ring]

/-- The common total-energy pole of the *whole* ten-channel quantity
gives the sum of ten flat propagators with the Wick weight derived above.
Competing partial-energy poles have explicitly been excluded. -/
theorem flat_tree_residue (g : ℂ) (k : Label → ℂ) (c : Cut → ℂ)
    (h₁ : ∀ s∈ten, esum k s+c s≠0) (h₂ : ∀ s∈ten,c s-esum k s≠0) :
    Tendsto (fun T => T*full g (deform k T) c) (𝓝[≠] (0:ℂ))
      (𝓝 (g^2*∑ s∈ten,1/((c s)^2-(esum k s)^2))) := by
  have h := tendsto_finsetSum ten (fun s hs => shifted_pole (esum k s) (c s) (h₁ s hs) (h₂ s hs))
  apply (h.const_mul (g^2)).congr'
  filter_upwards with T
  rw [deformed_full]
  change g^2*(∑ s∈ten,T*ExchangeAnalytic.exchange (esum k s) (T-esum k s) (c s))=_
  rw [←Finset.mul_sum]
  ring

#print axioms normalized_wick_weight
#print axioms radial_permutation
#print axioms flat_tree_residue
end
end AdS4CFT3.SixTree
