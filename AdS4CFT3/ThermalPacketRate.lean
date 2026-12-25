import AdS4CFT3.ThermalRobinBand

/-! A measurable unstable spectral branch, selected from genuine bulk
Robin roots. Its supremum is approached on sets of positive spectral
measure even though the zero transverse momentum itself is not L². -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def rawRate (s κ k:ℝ):ℝ:=open Classical in if H:∃g:ℝ,0<g ∧ robinDen s κ k (imaginaryMode g)=0 then H.choose else 0
def bandRate (s κ k:ℝ):ℝ:=rawRate s κ (max k 0)
lemma raw_nonneg (s κ k:ℝ):0≤rawRate s κ k:=by
  classical
  unfold rawRate;split_ifs with H
  · exact H.choose_spec.1.le
  · rfl
lemma root_criterion {s κ k:ℝ}(S:0<s)(U:s<1):
    (∃g:ℝ,0<g ∧ robinDen s κ k (imaginaryMode g)=0) ↔ κ<euclidRobin s k 0:=by
  refine ⟨?_,imaginary_robin_mode S U⟩;rintro ⟨g,G,H⟩
  have E:=(mode_root_iff S U G).mp H;rw[←E]
  exact mode_euclid_strict S U k (show (0:ℝ)∈Ici 0 from le_refl (0:ℝ)) G.le G
lemma raw_pos_spec {s κ k:ℝ}(S:0<s)(U:s<1)(K:κ<euclidRobin s k 0):
    0<rawRate s κ k ∧ robinDen s κ k (imaginaryMode (rawRate s κ k))=0:=by
  classical
  obtain H:∃g:ℝ,0<g ∧ robinDen s κ k (imaginaryMode g)=0:=(root_criterion S U).mpr K
  unfold rawRate;rw[dif_pos H];exact H.choose_spec
lemma raw_stable {s κ k:ℝ}(S:0<s)(U:s<1)(K:euclidRobin s k 0≤κ):rawRate s κ k=0:=by
  classical
  unfold rawRate;rw[dif_neg (mt (root_criterion S U).mp K.not_gt)]
lemma bandRate_spec {s κ k:ℝ}(S:0<s)(U:s<1)(K:0≤k)(P:κ<euclidRobin s k 0):
    0<bandRate s κ k ∧ robinDen s κ k (imaginaryMode (bandRate s κ k))=0:=by
  rw[bandRate,max_eq_left K];exact raw_pos_spec S U P
lemma raw_anti {s κ x y:ℝ}(S:0<s)(U:s<1)(X:0≤x)(V:x≤y):rawRate s κ y≤rawRate s κ x:=by
  by_cases K:κ<euclidRobin s y 0
  · have A:=raw_pos_spec S U K;have Y:=X.trans V
    have B:=raw_pos_spec S U (K.trans_le ((momentum_strict S U (le_refl 0)).antitoneOn X Y V))
    rcases V.eq_or_lt with E|E
    · rw[E]
    · exact (growth_rate_order S U (by rwa[abs_of_nonneg X,abs_of_nonneg Y]) B.1 A.1 B.2 A.2).le
  · rw[raw_stable S U (not_lt.mp K)];exact raw_nonneg _ _ _
lemma bandRate_anti {s:ℝ}(S:0<s)(U:s<1)(κ:ℝ):Antitone (bandRate s κ):=fun x y h=>raw_anti S U (le_max_right _ _) (max_le_max_right 0 h)
lemma bandRate_meas {s:ℝ}(S:0<s)(U:s<1)(κ:ℝ):Measurable (bandRate s κ):=(bandRate_anti S U κ).measurable
lemma rate_superlevel {s κ k g:ℝ}(S:0<s)(U:s<1)(K:0≤k)(G:0≤g):
    g<bandRate s κ k ↔ κ<euclidRobin s k g:=by
  rw[bandRate,max_eq_left K];by_cases H:κ<euclidRobin s k 0
  · have Q:=raw_pos_spec S U H;have T:=(mode_root_iff S U Q.1).mp Q.2
    exact ((mode_euclid_strict S U k).lt_iff_gt Q.1.le G).symm.trans (by rw[T])
  · rw[raw_stable S U (not_lt.mp H)]
    have V:= (mode_euclid_strict S U k).antitoneOn (show (0:ℝ)∈Ici 0 from le_refl (0:ℝ)) G G
    exact iff_of_false G.not_gt (not_lt.mpr (V.trans (not_lt.mp H)))
lemma edge_positive {s κ:ℝ}(S:0<s)(U:s<1)(K:κ<criticalRobin s):0<bandRate s κ 0:=(bandRate_spec S U (le_refl 0) (by rwa[euclid_edge])).1
lemma edge_rate_germ {s κ:ℝ}(S:0<s)(U:s<1)(K:κ<criticalRobin s):Tendsto (bandRate s κ) (𝓝[>](0:ℝ)) (𝓝 (bandRate s κ 0)):=by
  apply tendsto_order.mpr;constructor
  · intro m H
    by_cases M:0≤m
    · have Q:κ<euclidRobin s 0 m:=(rate_superlevel S U (le_refl 0) M).mp H
      have T:∀ᶠ k in 𝓝 (0:ℝ),κ<euclidRobin s k m:=(euclid_xi_cont S U 0 M).tendsto.eventually_const_lt Q
      filter_upwards [T.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with k V L
      exact (rate_superlevel S U (show 0<k from L).le M).mpr V
    · exact Eventually.of_forall fun k=>(not_le.mp M).trans_le (raw_nonneg s κ (max k 0))
  · intro m H;filter_upwards [self_mem_nhdsWithin] with k V using ((bandRate_anti S U κ) (show 0<k from V).le).trans_lt H

#print axioms edge_rate_germ
end
end AdS4CFT3.Scalar.Thermal
