import AdS4CFT3.D4FluxFirstMonopoleIndexCharacter

/-! # All ordered GNO sectors at weight one, U(2)×U(2) level one

The absolute-grade-two coefficient is not confined to the
perturbative sector and the primitive ±1 fluxes (the primitive
ones in fact vanish by parity). The independent two-node magnetic
window, the Casimir mismatch gap and the signed degree parity
select exactly six possible *Weyl orbits*: vacuum; one doubly
charged color of either sign; two equal unit charges of either
sign; and two units of opposite sign. This is a support theorem
for the full infinite localization sum, without assuming the
individual surviving coefficients are nonzero. -/
noncomputable section
namespace AdS4CFT3.D4FluxLevelOneWeightOneSupport
open D4FluxNonabelianOrdinaryIndexShell (Flux)
open D4FluxNonabelianHolonomyShell (projected)
open D4FluxNonabelianMagneticWindow (size)
open D4FluxCompleteIndexFiniteSum (full atDegree summand Sector)
open D4FluxIndexPerturbativeWindow (diagonal matched_cost high_cost)
def pair (a b:ℤ):Flux 2:=![a,b]
def six (i:Fin 6):Flux 2:=![pair 0 0,pair 2 0,pair 0 (-2),pair 1 1,pair (-1) (-1),pair 1 (-1)] i
def representative (i:Fin 6):Sector 2:=(six i,six i)
def domain:Finset (Sector 2):=Finset.univ.image representative
theorem arithmetic (a b:ℤ) (B:b≤a) (S:|a|+|b|≤2) (P:(2:ℤ)∣2-(a+b)):
    (a=0 ∧ b=0) ∨ (a=2 ∧ b=0) ∨ (a=0 ∧ b= -2) ∨ (a=1 ∧ b=1) ∨ (a= -1 ∧ b= -1) ∨ (a=1 ∧ b= -1) := by
  obtain ⟨p,h⟩:=P
  rcases le_or_gt 0 a with A|A <;>rcases le_or_gt 0 b with C|C <;>
    simp only [abs_of_nonneg,abs_of_neg,A,C] at S <;>omega
theorem order_pair (a b:ℤ) (H:b≤a):Antitone (pair a b) := by
  intro i j ij;fin_cases i <;>fin_cases j <;>simp_all [pair]
theorem ordered (i:Fin 6):Antitone (six i):=by fin_cases i <;>apply order_pair <;>decide
theorem extra (m:Flux 2):m=pair (m 0) (m 1) := by funext j;fin_cases j <;>rfl
theorem support (r s:ℂ) (z:Sector 2) (H:summand 2 1 r s z≠0):z∈domain := by
  have M:z.1=z.2:=by by_contra ne;exact H (high_cost 2 1 r s z (by decide) ne)
  obtain ⟨m,t⟩:=z;change m=t at M;subst t
  unfold summand at H;split at H
  · rename_i O
    have B:=matched_cost 2 1 m r s H
    have S:|m 0|+|m 1|≤2:=by simpa [size,Fin.sum_univ_two] using B
    have P:(2:ℤ)∣2-(m 0+m 1):=by
      by_contra N;apply H;rw [diagonal];apply D4FluxArbitraryGNOSectorParity.vanishes
      simpa [Fin.sum_univ_two] using N
    have A:=arithmetic (m 0) (m 1) (O.1 (by decide: (0:Fin 2)≤1)) S P
    have E:=extra m
    rcases A with h|h|h|h|h|h
    all_goals rw [h.1,h.2] at E;rw [E];apply Finset.mem_image.mpr
    · exact ⟨0,Finset.mem_univ _,rfl⟩
    · exact ⟨1,Finset.mem_univ _,rfl⟩
    · exact ⟨2,Finset.mem_univ _,rfl⟩
    · exact ⟨3,Finset.mem_univ _,rfl⟩
    · exact ⟨4,Finset.mem_univ _,rfl⟩
    · exact ⟨5,Finset.mem_univ _,rfl⟩
  · contradiction
set_option maxRecDepth 10000 in
theorem distinct:Function.Injective representative := by
  intro i j eq;fin_cases i <;>fin_cases j <;>first |rfl |(have a:=congrArg (fun z:Sector 2=>z.1 0) eq;have b:=congrArg (fun z:Sector 2=>z.1 1) eq;norm_num [representative,six,pair] at a <;>norm_num [representative,six,pair] at b)
theorem full_trace (r s:ℂ):full 2 1 2 r s=∑i:Fin 6,projected 2 1 (six i) (six i) r s := by
  have e:full 2 1 2 r s=∑z∈domain,summand 2 1 r s z:=by
    apply tsum_eq_sum;intro z nz;by_contra H;exact nz (support _ _ _ H)
  rw [e,domain,Finset.sum_image distinct.injOn]
  apply Finset.sum_congr rfl;intro i _;simp [summand,representative,ordered,diagonal]
end AdS4CFT3.D4FluxLevelOneWeightOneSupport
#print axioms AdS4CFT3.D4FluxLevelOneWeightOneSupport.full_trace
