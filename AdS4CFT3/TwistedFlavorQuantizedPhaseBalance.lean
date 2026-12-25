import AdS4CFT3.TwistedFlavorSmallGapPhaseCap
import Mathlib.Order.Interval.Finset.Fin
/-!
# The quantitative phase deficit of a block of distinct Bethe labels

Counting the near sources uniformly would lose two self-interaction
corrections precisely when a close pair is smallest. The two endpoints
each have only one off-diagonal phase, whereas an interior source
contributes two. After these corrections the maximum near-field budget
is 4π/3 times (population minus one), strictly below the 2π per label
required by the original finite-rank equations.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Chamber Chamber.Homotopy Independent Baryonic

def phaseRow {N : ℕ} (p : Region) (w : Point N) (i j : Fin N) : ℝ :=
  phK p (rpart w i-rpart w j) (apart w i+apart w j)

theorem self_phase_zero {N : ℕ} {p : Region} {w : Point N} {t η : ℝ} (S : State p t η w) (i : Fin N) :
    phaseRow p w i i=0 := by
  have e := phase_odd (halfOk S i i) 0
  simp only [neg_zero] at e
  unfold phaseRow
  rw [sub_self]
  linarith only [e]

theorem label_distance_identity {N k : ℕ} {p : Region} {w : Point N} {η : ℝ}
    (hk : 0<k) (S : State p (levelTime k hk) η w) (i j : Fin N) :
    2*Real.pi*((j:ℝ)-(i:ℝ)) =
      (k:ℝ)*(apart w i-apart w j)+∑ l,(phaseRow p w i l-phaseRow p w j l) := by
  have a := angleEq S i
  have b := angleEq S j
  change apart w i-η/2+(k:ℝ)⁻¹*((2*(i:ℝ)+1-N)*Real.pi+∑ l,phaseRow p w i l)=0 at a
  change apart w j-η/2+(k:ℝ)⁻¹*((2*(j:ℝ)+1-N)*Real.pi+∑ l,phaseRow p w j l)=0 at b
  have kn : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
  field_simp [kn] at a b
  rw [sum_sub_distrib]
  linarith only [a,b]

theorem split_endpoint_budget {ι : Type*} [DecidableEq ι] (s : Finset ι) {i j : ι}
    (hi : i∈s) (hj : j∈s) (ij : i≠j) (f : ι→ℝ) (θ : ℝ)
    (first : f i≤θ) (last : f j≤θ) (middle : ∀ l∈s,f l≤2*θ) :
    (∑ l∈s,f l) ≤ 2*θ*((s.card:ℝ)-1) := by
  let rest := (s.erase i).erase j
  have je : j∈s.erase i := mem_erase.mpr ⟨ij.symm,hj⟩
  have n : 1≤s.card := card_pos.mpr ⟨i,hi⟩
  have n' : 1≤(s.erase i).card := card_pos.mpr ⟨j,je⟩
  have cnt : (rest.card:ℝ)=(s.card:ℝ)-2 := by
    dsimp [rest]
    rw [card_erase_of_mem je,Nat.cast_sub n',card_erase_of_mem hi,Nat.cast_sub n]
    push_cast;ring
  have other := sum_le_sum (s:=rest) (fun l hl=>middle l (mem_of_mem_erase (mem_of_mem_erase hl)))
  have main : (∑ l∈rest,f l)≤(s.card-2:ℝ)*(2*θ) := by simpa [nsmul_eq_mul,cnt] using other
  rw [←sum_erase_add _ _ hi,←sum_erase_add _ _ je]
  change (∑ l∈rest,f l)+f j+f i≤_
  linarith only [main,first,last]

theorem full_phase_budget {N k : ℕ} {p : Region} {w : Point N} {η : ℝ}
    (hk : 0<k) (S : State p (levelTime k hk) η w) {i j : Fin N} (ij : i≠j)
    (outer : Finset (Fin N)) (hi : i∈outer) (hj : j∈outer) {θ E : ℝ} (E0 : 0≤E)
    (inside : ∀ l∈outer,|phaseRow p w i l|≤θ ∧ |phaseRow p w j l|≤θ)
    (outside : ∀ l,l∉outer → |phaseRow p w i l-phaseRow p w j l|≤E) :
    2*Real.pi*((j:ℝ)-(i:ℝ)) ≤
      (k:ℝ)*(apart w i-apart w j)+2*θ*((outer.card:ℝ)-1)+(N:ℝ)*E := by
  let f := fun l=>phaseRow p w i l-phaseRow p w j l
  have middle (l) (hl : l∈outer) : f l≤2*θ := by
    have x := abs_le.mp (inside l hl).1
    have y := abs_le.mp (inside l hl).2
    dsimp only [f];linarith only [x.2,y.1]
  have one : f i≤θ := by
    simp only [f,self_phase_zero S i,zero_sub]
    linarith only [(abs_le.mp (inside i hi).2).1]
  have two : f j≤θ := by
    simp only [f,self_phase_zero S j,sub_zero]
    exact (abs_le.mp (inside j hj).1).2
  have small := split_endpoint_budget outer hi hj ij f θ one two middle
  have far := sum_le_sum (s:=univ\outer) (fun l h=>
    (le_abs_self (f l)).trans (outside l (mem_sdiff.mp h).2))
  have cn : ((univ\outer).card:ℝ)≤(N:ℝ) := by exact_mod_cast (by
    simpa using card_le_univ (univ\outer) : (univ\outer).card≤N)
  have big : (∑ l∈univ\outer,f l)≤(N:ℝ)*E :=
    far.trans (by simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right cn E0)
  have id := label_distance_identity hk S i j
  change _= _+∑ l,f l at id
  rw [←sum_sdiff (subset_univ outer)] at id
  linarith only [id,small,big]

theorem population_between_labels {N : ℕ} (s : Finset (Fin N)) (h : s.Nonempty) :
    (s.card:ℝ)-1 ≤ ((s.max' h:Fin N):ℝ)-((s.min' h:Fin N):ℝ) := by
  have subset : s⊆Icc (s.min' h) (s.max' h) := by
    intro i hi;exact mem_Icc.mpr ⟨min'_le _ _ hi,le_max' _ _ hi⟩
  have cnt := card_le_card subset
  rw [Fin.card_Icc] at cnt
  have order := s.min'_le_max' h
  change (s.min' h).val≤(s.max' h).val at order
  have nat : s.card+(s.min' h).val≤(s.max' h).val+1 := by omega
  have e : (s.card:ℝ)+((s.min' h).val:ℝ)≤((s.max' h).val:ℝ)+1 := by exact_mod_cast nat
  change (s.card:ℝ)-1≤((s.max' h).val:ℝ)-((s.min' h).val:ℝ)
  linarith only [e]

#print axioms full_phase_budget
#print axioms population_between_labels
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
