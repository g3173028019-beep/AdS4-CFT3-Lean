import AdS4CFT3.ThermalHairHomogeneousActualFollowingRobinBand
import AdS4CFT3.ThermalHairHomogeneousActualDirichletFreeStability

/-!
# Exact number of genuine homogeneous positive real Robin growth rates

Every real positive Dirichlet root contributes exactly one
Robin root in the following pole-free interval. The initial
interval contributes one iff κ lies below the true finite
selected static χ₀, or always one if the static source
vanishes so χ tends to +∞. These counts cover the empty
Dirichlet spectrum as well, without a dark-root or static
invertibility assumption. They count distinct physical
frequencies; all actual positive source roots have already
been proved simple.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem ActualHomogeneousJostData.actual_finite_real_Robin_spectral_count
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    (D R:Finset ℝ) {κ:ℝ}
    (readD:∀r:ℝ,r∈D↔0<r∧J.α (r:ℂ)=0)
    (readR:∀r:ℝ,r∈R↔0<r∧actualRobinSource κ J.α J.β (r:ℂ)=0)
    (a0:J.α 0≠0):
    R.card=D.card+(if κ<(actualDirichletResponse J.α J.β 0).re then 1 else 0):=by
  classical
  let χ₀:=(actualDirichletResponse J.α J.β 0).re
  change R.card=D.card+(if κ<χ₀ then 1 else 0)
  by_cases hD:D.Nonempty
  · let d₀:=D.min' hD
    have dm:d₀∈D:=Finset.min'_mem D hD
    obtain ⟨dp,D0⟩:=(readD d₀).mp dm
    have free(r:ℝ)(hr:r∈Ioo 0 d₀):J.α (r:ℂ)≠0:=by
      intro eq
      exact hr.2.not_ge (Finset.min'_le D r ((readD r).mpr ⟨hr.1,eq⟩))
    have disj:Disjoint D R:=by
      apply Finset.disjoint_left.mpr
      intro r d w
      obtain ⟨rp,Dr⟩:=(readD r).mp d
      exact J.actual_Dirichlet_Robin_source_disjoint B T rp.le κ ⟨Dr,((readR r).mp w).2⟩
    have count:=disjoint_real_spectrum_card_split D R disj hD
    have H:=J.actual_following_Robin_count B T D R readD readR hD
    let A:=R.filter (fun r=>r<d₀)
    have low(r:ℝ):r∈A↔r∈Ioo 0 d₀∧actualRobinSource κ J.α J.β (r:ℂ)=0:=by
      unfold A
      rw [Finset.mem_filter,readR]
      exact ⟨fun h=>⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h=>⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
    have first:=J.actual_first_band_finite_static_threshold B T dp D0 free a0 (κ:=κ)
    have L:A.card=(if κ<χ₀ then 1 else 0):=by
      by_cases K:κ<χ₀
      · rw [if_pos K]
        exact real_spectral_finset_card_one low (first.mpr K)
      · rw [if_neg K]
        have empty:¬A.Nonempty:=by
          rintro ⟨r,hr⟩
          obtain ⟨rp,W⟩:=(low r).mp hr
          apply K
          exact first.mp ⟨r,⟨rp,W⟩,fun t ht=>J.actual_Weyl_band_Robin_unique B T le_rfl free ht.1 rp ht.2 W⟩
        exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp empty)
    change R.card=A.card+(R.filter (fun r=>D.min' hD<r)).card at count
    rw [count,H,L,add_comm]
  · have empty:D=∅:=Finset.not_nonempty_iff_eq_empty.mp hD
    have free(r:ℝ)(rp:0<r):J.α (r:ℂ)≠0:=fun e=>hD ⟨r,(readD r).mpr ⟨rp,e⟩⟩
    rw [empty,Finset.card_empty,zero_add]
    have Q:=J.actual_dirichlet_free_Robin_growth_threshold B T free a0 κ
    by_cases K:κ<χ₀
    · rw [if_pos K]
      exact real_spectral_finset_card_one readR (Q.mpr K)
    · rw [if_neg K]
      have empty:¬R.Nonempty:=by
        rintro ⟨r,hr⟩
        obtain ⟨rp,W⟩:=(readR r).mp hr
        apply K
        refine Q.mp ⟨r,⟨rp,W⟩,?_⟩
        intro t ht
        have M:=J.actual_unbounded_Weyl_band_strict_antitone B T le_rfl free
        apply M.injOn ht.1 rp
        exact ((J.actual_Robin_source_iff_Weyl B T ht.1 (free t ht.1)).mp ht.2).trans
          ((J.actual_Robin_source_iff_Weyl B T rp (free r rp)).mp W).symm
      exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp empty)

theorem ActualHomogeneousJostData.actual_divergent_static_Robin_spectral_count
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (J:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R J.k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    (D R:Finset ℝ) {κ:ℝ}
    (readD:∀r:ℝ,r∈D↔0<r∧J.α (r:ℂ)=0)
    (readR:∀r:ℝ,r∈R↔0<r∧actualRobinSource κ J.α J.β (r:ℂ)=0)
    (a0:J.α 0=0):
    R.card=D.card+1:=by
  classical
  by_cases hD:D.Nonempty
  · let d₀:=D.min' hD
    have dm:d₀∈D:=Finset.min'_mem D hD
    obtain ⟨dp,D0⟩:=(readD d₀).mp dm
    have free(r:ℝ)(hr:r∈Ioo 0 d₀):J.α (r:ℂ)≠0:=by
      intro eq
      exact hr.2.not_ge (Finset.min'_le D r ((readD r).mpr ⟨hr.1,eq⟩))
    have disj:Disjoint D R:=by
      apply Finset.disjoint_left.mpr
      intro r d w
      obtain ⟨rp,Dr⟩:=(readD r).mp d
      exact J.actual_Dirichlet_Robin_source_disjoint B T rp.le κ ⟨Dr,((readR r).mp w).2⟩
    have count:=disjoint_real_spectrum_card_split D R disj hD
    have H:=J.actual_following_Robin_count B T D R readD readR hD
    let A:=R.filter (fun r=>r<d₀)
    have low(r:ℝ):r∈A↔r∈Ioo 0 d₀∧actualRobinSource κ J.α J.β (r:ℂ)=0:=by
      unfold A
      rw [Finset.mem_filter,readR]
      exact ⟨fun h=>⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h=>⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
    have first:=J.actual_first_band_divergent_static_Robin_unique B T dp D0 free a0 κ
    have L:A.card=1:=real_spectral_finset_card_one low first
    change R.card=A.card+(R.filter (fun r=>D.min' hD<r)).card at count
    rw [count,H,L,add_comm]
  · have empty:D=∅:=Finset.not_nonempty_iff_eq_empty.mp hD
    have free(r:ℝ)(rp:0<r):J.α (r:ℂ)≠0:=fun e=>hD ⟨r,(readD r).mpr ⟨rp,e⟩⟩
    rw [empty,Finset.card_empty,zero_add]
    exact real_spectral_finset_card_one readR (J.actual_dirichlet_free_Robin_divergent_static_unique B T free a0 κ)

#print axioms ActualHomogeneousJostData.actual_finite_real_Robin_spectral_count
#print axioms ActualHomogeneousJostData.actual_divergent_static_Robin_spectral_count
end AdS4CFT3.Scalar.Thermal.Homogeneous
