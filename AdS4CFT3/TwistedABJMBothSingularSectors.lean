import AdS4CFT3.TwistedABJMPositiveVFamily
/-! # Two disjoint, simultaneously positive singular sectors in the actual index
For a reciprocal pair and the inverse fugacity pair, choose the resolved
positive V families. Mirror the latter with the negated deformation
parameter. Both are now genuine vacua of the *same* original theory
and the *same* t. Their limiting pole incidence distinguishes them
under every independent Weyl permutation. The designated union has
2 k² different orbits and a strictly positive finite sector sum.
Other singular components, repeated Weyl limits and regular competitors
are not thereby excluded. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star
open Finset Complex Filter
open CollisionData
variable {k:ℕ}{D E:CollisionData k}{ω:ℂ}

theorem neg_tendsto_punctured_complex:Tendsto (fun t:ℂ=> -t) (𝓝[≠](0:ℂ)) (𝓝[≠](0:ℂ)):=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have H:ContinuousAt (fun t:ℂ=> -t) 0:=continuous_neg.continuousAt
    simpa only [neg_zero] using H.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin (s:={0}ᶜ)] with t ht
    simpa only [Set.mem_compl_iff,Set.mem_singleton_iff,neg_ne_zero] using ht

abbrev BothVLabels (k:ℕ):=VLabels k ⊕ VLabels k

def combinedLow (F:D.PositiveVFamily ω)(G:E.PositiveVFamily ω)(s:ℂ)(p:BothVLabels k)(t:ℂ):Fin 2→ℂ:=
  match p with
  | .inl q=>F.low q t
  | .inr q=>mirrorLow s (G.high q (-t))
def combinedHigh (F:D.PositiveVFamily ω)(G:E.PositiveVFamily ω)(s:ℂ)(p:BothVLabels k)(t:ℂ):Fin 2→ℂ:=
  match p with
  | .inl q=>F.high q t
  | .inr q=>mirrorHigh s (G.low q (-t))
def combinedWeight (F:D.PositiveVFamily ω)(G:E.PositiveVFamily ω)(p:BothVLabels k):ℝ:=
  Sum.elim F.weight G.weight p

theorem combined_v_labels_card:Fintype.card (BothVLabels k)=2*k^2:=by
  simp only [BothVLabels,VLabels,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  ring

theorem genuine_both_V_sectors_legal (F:D.PositiveVFamily ω)(G:E.PositiveVFamily ω)(s:ℂ)
    (ns:s≠0)(P:s^k=E.τ)(a:E.a=D.a⁻¹)(b:E.b=D.b⁻¹)(τ:E.τ=D.τ⁻¹):
    ∀ᶠt:ℂ in 𝓝[≠](0:ℂ),∀p:BothVLabels k,
        solutions k D.τ (pairedMass D.a D.b t) (combinedLow F G s p t) (combinedHigh F G s p t) ∧
        configurationRegular (pairedMass D.a D.b t) (combinedLow F G s p t) (combinedHigh F G s p t) ∧
        Function.Injective (combinedLow F G s p t) ∧ Function.Injective (combinedHigh F G s p t):=by
  have Gleg:∀ᶠt:ℂ in 𝓝[≠](0:ℂ),∀q:VLabels k,
      solutions k E.τ (pairedMass E.a E.b (-t)) (G.low q (-t)) (G.high q (-t)) ∧
      configurationRegular (pairedMass E.a E.b (-t)) (G.low q (-t)) (G.high q (-t)) ∧
      Function.Injective (G.low q (-t)) ∧ Function.Injective (G.high q (-t)):=
    neg_tendsto_punctured_complex.eventually G.legal
  filter_upwards [F.legal,Gleg] with t fLegal gLegal
  intro p;cases p with
  | inl q=>exact fLegal q
  | inr q=>
    have H:=gLegal q
    have V:=mirror_original_rows (pairedMass E.a E.b (-t)) (paired_mass_entries_nonzero E.na E.nb (-t))
      (paired_mass_product_one E.na E.nb (-t)) E.nt ns k P _ _ H.1 H.2.1
    have R:=mirror_original_regularity (pairedMass E.a E.b (-t)) (paired_mass_entries_nonzero E.na E.nb (-t))
      ns _ _ H.2.1
    rw [inverse_paired_mass,a,b,inv_inv,inv_inv,neg_neg,τ,inv_inv] at V
    rw [inverse_paired_mass,a,b,inv_inv,inv_inv,neg_neg] at R
    exact ⟨V,R,mirror_weyl_distinct ns _ _ H.2.2.1 H.2.2.2⟩

theorem genuine_both_V_sectors_distinct (F:D.PositiveVFamily ω)(G:E.PositiveVFamily ω)(s:ℂ)
    (ns:s≠0)(a:E.a=D.a⁻¹)(b:E.b=D.b⁻¹):
    ∀ᶠt:ℂ in 𝓝 0,∀p q:BothVLabels k,p≠q→
      ¬∃σ ρ:Equiv.Perm (Fin 2),combinedLow F G s q t=combinedLow F G s p t∘σ ∧
        combinedHigh F G s q t=combinedHigh F G s p t∘ρ:=by
  let L q t:=mirrorLow s (G.high q (-t))
  let U q t:=mirrorHigh s (G.low q (-t))
  have Lc(q:VLabels k):ContinuousAt (L q) 0:=by
    apply continuousAt_pi.mpr;intro i
    have C:ContinuousAt (fun t:ℂ=>G.high q (-t) i) 0:=by
      exact ((continuous_apply i).continuousAt.comp (G.analyticHigh q).continuousAt).comp_of_eq
        continuous_neg.continuousAt (by simp)
    exact continuousAt_const.mul C
  have Uc(q:VLabels k):ContinuousAt (U q) 0:=by
    apply continuousAt_pi.mpr;intro i
    have C:ContinuousAt (fun t:ℂ=>G.low q (-t) i) 0:=by
      exact ((continuous_apply i).continuousAt.comp (G.analyticLow q).continuousAt).comp_of_eq
        continuous_neg.continuousAt (by simp)
    exact continuousAt_const.mul C
  have Sp(q:VLabels k):lowerPoleSpectator D.a D.b (L q 0) (U q 0):=by
    have Z:=G.inverseSpectator q s ns
    rw [a,b,inv_inv,inv_inv] at Z
    simpa [L,U,neg_zero] using Z
  have cross:=cross_V_inverse_orbits_eventually_distinct D.a D.b F.low F.high L U
    (fun q=>(F.analyticLow q).continuousAt) (fun q=>(F.analyticHigh q).continuousAt) Lc Uc F.lowIncident Sp
  have Gd:∀ᶠt:ℂ in 𝓝 0,Function.Injective (fun q=>WilsonPair (L q t) (U q t)):=by
    have ng:ContinuousAt (fun t:ℂ=> -t) 0:=continuous_neg.continuousAt
    have T:Tendsto (fun t:ℂ=> -t) (𝓝 0) (𝓝 0):=by simpa using ng.tendsto
    filter_upwards [T.eventually G.distinct] with t H
    exact mirror_WilsonPair_injective ns _ _ H
  filter_upwards [F.distinct,Gd,cross] with t Fd Gd Cross
  intro p q hn
  cases p with
  | inl p=>
    cases q with
    | inl q=>
      have nq:p≠q:=fun h=>hn (congrArg Sum.inl h)
      exact distinct_limit_Wilson_pairs_give_actual_distinct_orbits _ _ _ _ (Fd.ne nq)
    | inr q=>exact Cross p q
  | inr p=>
    cases q with
    | inr q=>
      have nq:p≠q:=fun h=>hn (congrArg Sum.inr h)
      exact distinct_limit_Wilson_pairs_give_actual_distinct_orbits _ _ _ _ (Gd.ne nq)
    | inl q=>
      rintro ⟨σ,ρ,e,f⟩
      apply Cross q p
      refine ⟨σ.symm,ρ.symm,?_ ,?_⟩
      · funext i
        have z:=congrFun e (σ.symm i)
        simpa only [combinedLow,L,Function.comp_apply,Equiv.apply_symm_apply] using z.symm
      · funext i
        have z:=congrFun f (ρ.symm i)
        simpa only [combinedHigh,U,Function.comp_apply,Equiv.apply_symm_apply] using z.symm

set_option maxHeartbeats 500000 in
theorem genuine_both_V_sectors_handle_limit (F:D.PositiveVFamily ω)(G:E.PositiveVFamily ω)(s:ℂ)
    (ns:s≠0)(P:s^k=E.τ)(a:E.a=D.a⁻¹)(b:E.b=D.b⁻¹)(τ:E.τ=D.τ⁻¹)
    (p:BothVLabels k):
    Tendsto (fun t=>handleElement k D.τ (pairedMass D.a D.b t) (combinedLow F G s p t) (combinedHigh F G s p t))
      (𝓝[≠](0:ℂ)) (𝓝 (combinedWeight F G p:ℂ)):=by
  cases p with
  | inl q=>exact F.limitingWeight q
  | inr q=>
    have V:Tendsto (fun t:ℂ=>handleElement k E.τ (pairedMass E.a E.b (-t)) (G.low q (-t)) (G.high q (-t)))
      (𝓝[≠](0:ℂ)) (𝓝 (G.weight q:ℂ)):=(G.limitingWeight q).comp neg_tendsto_punctured_complex
    have Gleg:∀ᶠt:ℂ in 𝓝[≠](0:ℂ),∀q:VLabels k,
      solutions k E.τ (pairedMass E.a E.b (-t)) (G.low q (-t)) (G.high q (-t)) ∧
      configurationRegular (pairedMass E.a E.b (-t)) (G.low q (-t)) (G.high q (-t)) ∧
      Function.Injective (G.low q (-t)) ∧ Function.Injective (G.high q (-t)):=
    neg_tendsto_punctured_complex.eventually G.legal
    apply V.congr'
    filter_upwards [Gleg] with t leg
    have H:=leg q
    have E':=complete_original_handle_mirror (pairedMass E.a E.b (-t))
      (paired_mass_entries_nonzero E.na E.nb (-t)) (paired_mass_product_one E.na E.nb (-t))
      E.nt ns k P _ _ H.1 H.2.1
    rw [inverse_paired_mass,a,b,inv_inv,inv_inv,neg_neg,τ,inv_inv] at E'
    change handleElement k E.τ (pairedMass E.a E.b (-t)) (G.low q (-t)) (G.high q (-t))=
      handleElement k D.τ (pairedMass D.a D.b t) (mirrorLow s (G.high q (-t))) (mirrorHigh s (G.low q (-t)))
    rw [E',τ,a,b]

theorem genuine_both_V_sector_sum_positive (F:D.PositiveVFamily ω)(G:E.PositiveVFamily ω)(s:ℂ)
    (ns:s≠0)(P:s^k=E.τ)(a:E.a=D.a⁻¹)(b:E.b=D.b⁻¹)(τ:E.τ=D.τ⁻¹):
    0<(∑p:BothVLabels k,combinedWeight F G p)∧
    (∀ᶠt:ℂ in 𝓝[≠](0:ℂ),
      (∀p:BothVLabels k,solutions k D.τ (pairedMass D.a D.b t) (combinedLow F G s p t) (combinedHigh F G s p t) ∧
      configurationRegular (pairedMass D.a D.b t) (combinedLow F G s p t) (combinedHigh F G s p t) ∧
      Function.Injective (combinedLow F G s p t) ∧ Function.Injective (combinedHigh F G s p t)) ∧
      ∀p q:BothVLabels k,p≠q→¬∃σ ρ:Equiv.Perm (Fin 2),combinedLow F G s q t=combinedLow F G s p t∘σ ∧
        combinedHigh F G s q t=combinedHigh F G s p t∘ρ) ∧
    Tendsto (fun t=>∑p:BothVLabels k,handleElement k D.τ (pairedMass D.a D.b t) (combinedLow F G s p t) (combinedHigh F G s p t))
      (𝓝[≠](0:ℂ)) (𝓝 ((∑p:BothVLabels k,combinedWeight F G p):ℂ)):=by
  refine ⟨?_,?_,?_⟩
  · apply sum_pos
    · intro p _;cases p with
      | inl q=>exact F.positive q
      | inr q=>exact G.positive q
    · exact ⟨.inl (⟨0,D.pos⟩,⟨0,D.pos⟩),mem_univ _⟩
  · exact (genuine_both_V_sectors_legal F G s ns P a b τ).and
      ((genuine_both_V_sectors_distinct F G s ns a b).filter_mono nhdsWithin_le_nhds)
  · exact_mod_cast tendsto_finsetSum univ (fun p _=>genuine_both_V_sectors_handle_limit F G s ns P a b τ p)

#print axioms genuine_both_V_sector_sum_positive
end AdS4CFT3.Twisted.CyclicSector.Star

