import AdS4CFT3.TwistedBetheGroundedSectors
import AdS4CFT3.TwistedBetheSharpWallLaw
/-!
# Sharp selective and successive wall poles

Turn on the diagonal wall strengths only on a fixed proper set of sites.
The highest coefficient comes from one nonzero principal minor. Thus
there is no phase-coherence condition at all on the nonzero strengths,
unlike the simultaneous all-site wall. This proves the normalized
large-coupling law directly for the original signed Jacobian.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.WallTransfer
open Matrix Finset Polynomial Filter Complex
open scoped Matrix Topology Polynomial

def localizedProfile {N : ℕ} (s : Finset (Fin N)) (d : Fin N→ℂ) (i : Fin N) : ℂ :=
  if i∈s then d i else 0

theorem outside_coefficient {N : ℕ} (s r : Finset (Fin N)) (d : Fin N→ℂ)
    (outside : ¬r⊆s) : (∏ i∈r,localizedProfile s d i)=0 := by
  classical
  obtain ⟨i,hr,hs⟩ := Finset.not_subset.mp outside
  exact Finset.prod_eq_zero hr (by simp [localizedProfile,hs])

theorem own_profile_product {N : ℕ} (s : Finset (Fin N)) (d : Fin N→ℂ) :
    (∏ i∈s,localizedProfile s d i)=∏ i∈s,d i :=
  prod_congr rfl (fun _ hi=>by simp [localizedProfile,hi])

theorem localized_pencil_degree_le {N : ℕ} (T : Matrix (Fin N) (Fin N) ℂ)
    (s : Finset (Fin N)) (d : Fin N→ℂ) :
    (polePolynomial T (localizedProfile s d)).natDegree≤s.card := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro m hm
  rw [pole_coeff]
  apply sum_eq_zero
  intro r hr
  have size := (mem_powersetCard.mp hr).2
  have outside : ¬r⊆s := by
    intro sub
    have mono := card_le_card sub
    omega
  rw [outside_coefficient s r d outside,zero_mul]

theorem top_localized_coefficient {N : ℕ} (T : Matrix (Fin N) (Fin N) ℂ)
    (s : Finset (Fin N)) (d : Fin N→ℂ) :
    (polePolynomial T (localizedProfile s d)).coeff s.card=(∏ i∈s,d i)*sectorMinor T s := by
  rw [pole_coeff,Finset.sum_eq_single s,own_profile_product]
  · intro r hr other
    have size := (mem_powersetCard.mp hr).2
    have outside : ¬r⊆s := fun sub=>other (eq_of_subset_of_card_le sub size.ge)
    rw [outside_coefficient s r d outside,zero_mul]
  · intro h;exact (h (mem_powersetCard.mpr ⟨subset_univ _,rfl⟩)).elim

theorem proper_wall_order {N : ℕ} (hn : 0<N) {k : ℝ} (hk : k≠0)
    (g : Fin N→Fin N→ℂ) (Y : ∀ i j,i≠j → 0 < -(g i j).im)
    {s : Finset (Fin N)} (proper : s≠univ) (d : Fin N→ℂ) (nz : ∀ i∈s,d i≠0) :
    let T := wallTransfer (jMatrix (k:ℂ) (removeSelf g))
    let P := polePolynomial T (localizedProfile s d)
    P.natDegree=s.card ∧ P.leadingCoeff=(∏ i∈s,d i)*sectorMinor T s ∧ P.leadingCoeff≠0 := by
  dsimp only
  have nonzero := mul_ne_zero (Finset.prod_ne_zero_iff.mpr nz) (proper_wall_minor_nonzero hn hk g Y proper)
  have coef := top_localized_coefficient (wallTransfer (jMatrix (k:ℂ) (removeSelf g))) s d
  have deg := natDegree_eq_of_le_of_coeff_ne_zero (localized_pencil_degree_le _ s d) (coef ▸ nonzero)
  rw [Polynomial.leadingCoeff,deg,coef]
  exact ⟨rfl,rfl,nonzero⟩

theorem physical_proper_wall_limit {N : ℕ} (hn : 0<N) {k : ℝ} (hk : k≠0)
    (g : Fin N→Fin N→ℂ) (Y : ∀ i j,i≠j → 0 < -(g i j).im)
    {s : Finset (Fin N)} (proper : s≠univ) (d : Fin N→ℂ) (nz : ∀ i∈s,d i≠0) :
    let J := jMatrix (k:ℂ) (removeSelf g)
    let T := wallTransfer J
    Tendsto (fun t : ℝ=>(jMatrix (k:ℂ) (withSelf (removeSelf g) ((t:ℂ) • localizedProfile s d))).det/
      (t:ℂ)^s.card) atTop (𝓝 (J.det*((∏ i∈s,d i)*sectorMinor T s))) := by
  let J := jMatrix (k:ℂ) (removeSelf g)
  let T := wallTransfer J
  let P := polePolynomial T (localizedProfile s d)
  obtain ⟨deg,lead,_⟩ := proper_wall_order hn hk g Y proper d nz
  have L := polynomial_wall_limit P
  change P.natDegree=s.card at deg
  change P.leadingCoeff=_ at lead
  rw [deg,lead] at L
  dsimp only
  apply (L.const_mul J.det).congr
  intro t
  rw [exact_wall_path hk g Y (localizedProfile s d) (t:ℂ),mul_div_assoc]

#print axioms proper_wall_order
#print axioms physical_proper_wall_limit
end AdS4CFT3.Twisted.AlgebraicBethe.WallTransfer
