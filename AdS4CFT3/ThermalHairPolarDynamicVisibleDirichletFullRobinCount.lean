import AdS4CFT3.ThermalHairPolarDynamicVisibleDirichletExactCount

/-!
# Full exact number of physical growing Robin frequencies in the visible-root case

For finite positive real Dirichlet spectrum with no
shared dark roots, all Robin modes above the first
Dirichlet pole are counted one-for-one by the Dirichlet
roots. The initial band contributes exactly one if
κ lies below the true finite static susceptibility,
otherwise zero. This also covers the completely
Dirichlet-free case and counts frequencies, not
algebraic multiplicities.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

theorem real_finset_card_one_of_existsUnique {S:Finset ℝ} {P:ℝ→Prop}
    (read:∀r:ℝ,r∈S↔P r) (H:∃! r:ℝ,P r):S.card=1:=by
  obtain ⟨r,pr,unique⟩:=H
  have eq:S={r}:=by
    apply Finset.ext
    intro t
    rw [Finset.mem_singleton,read]
    exact ⟨fun ht=>unique t ht,fun e=>e.symm ▸ pr⟩
  rw [eq,Finset.card_singleton]

namespace AnalyticIncomingSource
variable {P:PhysicalWeylProblem} (C:AnalyticIncomingSource P)

theorem actual_visible_full_Robin_count (B:WeylBackground P)
    {κ χ₀:ℝ} (D R:Finset ℝ)
    (readD:∀r:ℝ,r∈D↔0<r∧C.dirichletDet (r:ℂ)=0)
    (readR:∀r:ℝ,r∈R↔0<r∧RealRobinMode P κ (r:ℂ))
    (visible:∀r∈D,C.scalarNumerator (r:ℂ)≠0)
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 4)) atTop (𝓝 0))
    (left:Tendsto (fun r:ℝ=>(C.response (r:ℂ)).re) (𝓝[>] (0:ℝ)) (𝓝 χ₀)):
    R.card=D.card+(if κ<χ₀ then 1 else 0):=by
  classical
  by_cases hD:D.Nonempty
  · let d₀:=D.min' hD
    have dm:d₀∈D:=Finset.min'_mem _ _
    obtain ⟨dp,D0⟩:=(readD d₀).mp dm
    have free(r:ℝ)(hr:r∈Ioo 0 d₀):C.dirichletDet (r:ℂ)≠0:=by
      intro eq
      exact hr.2.not_ge (Finset.min'_le D r ((readD r).mpr ⟨hr.1,eq⟩))
    let band:=C.actual_weyl_band B (a:=0) (b:=d₀) le_rfl dp free
    let A:=R.filter (fun r=>r<d₀)
    let Bhi:=R.filter (fun r=>d₀<r)
    have H:=C.actual_visible_following_bands_partition_high B D R readD readR visible bgQ hD
    have disj:=C.actual_visible_dirichlet_robin_disjoint B readD readR visible
    have nd:d₀∉R:=fun h=>Finset.disjoint_left.mp disj dm h
    have eq:A∪Bhi=R:=by
      apply Finset.ext
      intro r
      rw [Finset.mem_union,Finset.mem_filter,Finset.mem_filter]
      constructor
      · rintro (⟨hr,_⟩|⟨hr,_⟩);exact hr;exact hr
      · intro hr
        have ne:r≠d₀:=fun h=>nd (h ▸ hr)
        rcases lt_or_gt_of_ne ne with lt|gt
        · exact Or.inl ⟨hr,lt⟩
        · exact Or.inr ⟨hr,gt⟩
    have sep:Disjoint A Bhi:=by
      apply Finset.disjoint_left.mpr
      intro r a b
      exact ((Finset.mem_filter.mp a).2).not_ge ((Finset.mem_filter.mp b).2).le
    have count:R.card=A.card+Bhi.card:=by
      rw [←eq,Finset.card_union_of_disjoint sep]
    have rightLow(r:ℝ):r∈A↔r∈Ioo 0 d₀∧RealRobinMode P κ (r:ℂ):=by
      unfold A
      rw [Finset.mem_filter,readR]
      exact ⟨fun h=>⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h=>⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
    have first:=C.actual_first_visible_band_robin_threshold B dp D0 (visible d₀ dm) free left
    have lo:A.card=(if κ<χ₀ then 1 else 0):=by
      by_cases k:κ<χ₀
      · rw [if_pos k]
        exact real_finset_card_one_of_existsUnique rightLow (first.mpr k)
      · rw [if_neg k]
        have empty:¬A.Nonempty:=by
          rintro ⟨r,hr⟩
          obtain ⟨rip,W⟩:=(rightLow r).mp hr
          apply k
          exact first.mp ⟨r,⟨rip,W⟩,fun t ht=>band.robin_unique B ht.1 rip ht.2 W⟩
        exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp empty)
    rw [count,H,lo,add_comm]
  · have empty:D=∅:=Finset.not_nonempty_iff_eq_empty.mp hD
    have free(r:ℝ)(rp:0<r):C.dirichletDet (r:ℂ)≠0:=fun h=>hD ⟨r,(readD r).mpr ⟨rp,h⟩⟩
    rw [empty,Finset.card_empty,zero_add]
    by_cases k:κ<χ₀
    · rw [if_pos k]
      obtain ⟨z,⟨zp,W⟩,unique⟩:=(C.actual_finite_hair_robin_threshold_dirichlet_free B free bgQ left).mpr k
      have zi:=B.robin_growth_is_real zp W
      have eq:(z.re:ℂ)=z:=by apply Complex.ext <;> simp [zi]
      refine real_finset_card_one_of_existsUnique readR ⟨z.re,⟨zp,?_⟩,?_⟩
      · rw [eq];exact W
      · intro r hr
        have h: (r:ℂ)=z:=unique (r:ℂ) ⟨hr.1,hr.2⟩
        exact congrArg Complex.re h
    · rw [if_neg k]
      have stable:=C.actual_no_robin_growth_at_or_above_static_threshold B free left (le_of_not_gt k)
      have e:¬R.Nonempty:=by
        rintro ⟨r,hr⟩
        obtain ⟨rp,W⟩:=(readR r).mp hr
        exact stable (r:ℂ) rp W
      exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp e)

end AnalyticIncomingSource
#print axioms AnalyticIncomingSource.actual_visible_full_Robin_count
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
