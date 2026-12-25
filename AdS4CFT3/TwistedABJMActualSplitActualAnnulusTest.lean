import AdS4CFT3.TwistedABJMActualSplitActualDifferenceMarkLimit
/-! # All continuous marked tests transfer on a true fixed microscopic annulus

The actual strict-split angle and Weyl difference-angle limits
control arbitrary continuous observables on a compact radial
annulus with bounded marks. No microscopic density/spacing
assumption enters this transfer. The singular origin is not
included, so the result deliberately does not assert logarithmic
uniform integrability.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter Finset Set
open AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges

def actualSplitMarkedAnnulus (r R:ℝ):Set (ℝ×ℝ×ℝ):=
  (Set.Icc (-R) (-r)∪Set.Icc r R) ×ˢ (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi)

theorem actual_split_marked_annulus_compact(r R:ℝ):IsCompact (actualSplitMarkedAnnulus r R):=
  (isCompact_Icc.union isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)

def actualSplitPairMark{N:ℕ}(x f:ActualPairedRealPoint N)(i j:Fin N):ℝ×ℝ×ℝ:=
  (actualPairedRadialDiff x i j,actualPairedAngleAvg f i j,(f j-f i)/2)

def actualSplitAnnulusError{N:ℕ}(r R:ℝ)(F:ℝ×ℝ×ℝ→ℝ)(x f g:ActualPairedRealPoint N):ℝ:=
  (∑i:Fin N,∑j:Fin N,if r≤|actualPairedRadialDiff x i j|∧|actualPairedRadialDiff x i j|≤R then
    |F (actualSplitPairMark x f i j)-F (actualSplitPairMark x g i j)| else 0)/
    ((N:ℝ)*Real.sqrt (N:ℝ))

theorem actual_split_pair_mark_mem_annulus{N:ℕ}(x f:ActualPairedRealPoint N)
    (fB:∀i,|f i|≤Real.pi){r R:ℝ}(i j:Fin N)
    (h:r≤|actualPairedRadialDiff x i j|∧|actualPairedRadialDiff x i j|≤R):
    actualSplitPairMark x f i j∈actualSplitMarkedAnnulus r R:=by
  let t:=actualPairedRadialDiff x i j
  have T:t∈Set.Icc (-R) (-r)∪Set.Icc r R:=by
    rcases le_total t 0 with H|H
    · left
      rw [abs_of_nonpos H] at h
      exact ⟨by linarith [h.2],by linarith [h.1]⟩
    · right
      rw [abs_of_nonneg H] at h
      exact h
  refine ⟨T,?_⟩
  have I:=abs_le.mp (fB i)
  have J:=abs_le.mp (fB j)
  change ((f i+f j)/2)∈Set.Icc (-Real.pi) Real.pi ∧ ((f j-f i)/2)∈Set.Icc (-Real.pi) Real.pi
  exact ⟨⟨by linarith [I.1,J.1],by linarith [I.2,J.2]⟩,
    ⟨by linarith [J.1,I.2],by linarith [J.2,I.1]⟩⟩

theorem actual_split_annulus_transfer_bound(r R:ℝ)
    (F:ℝ×ℝ×ℝ→ℝ)(FC:ContinuousOn F (actualSplitMarkedAnnulus r R))
    {e:ℝ}(e0:0<e):
    ∃C:ℝ,0<C∧∀(N:ℕ),0<N→∀x f g:ActualPairedRealPoint N,(∀i,|f i|≤Real.pi)→(∀i,|g i|≤Real.pi)→
      actualSplitAnnulusError r R F x f g≤
        Real.exp R*(e*(∑i:Fin N,∑j:Fin N,Real.exp (-|actualPairedRadialDiff x i j|))+
          C*(actualSplitMarkedPairSquare 0 0 x f g+
            actualSplitMarkedDifferenceSquare x f g))/((N:ℝ)*Real.sqrt (N:ℝ)):=by
  let K:=actualSplitMarkedAnnulus r R
  have Cp:IsCompact K:=actual_split_marked_annulus_compact r R
  obtain ⟨B,HB⟩:=Cp.bddAbove_image FC.abs
  let Big:=2*(|B|+1)
  have Big0:0<Big:=by unfold Big;positivity
  obtain ⟨δ,δ0,U⟩:=Metric.uniformContinuousOn_iff.mp (Cp.uniformContinuousOn_of_continuous FC) e e0
  let C:=Big/δ^2
  have C0:0<C:=by unfold C;positivity
  refine ⟨C,C0,fun N hN x f g fB gB=>?_⟩
  let t(i j:Fin N):=actualPairedRadialDiff x i j
  let A(i j:Fin N):=actualPairedAngleAvg f i j-actualPairedAngleAvg g i j
  let H(i j:Fin N):=(f j-f i)/2-(g j-g i)/2
  have Point(i j:Fin N):
      (if r≤|t i j|∧|t i j|≤R then
        |F (actualSplitPairMark x f i j)-F (actualSplitPairMark x g i j)| else 0)≤
        Real.exp R*(Real.exp (-|t i j|)*(e+C*(A i j^2+H i j^2))):=by
    have Non:0≤e+C*(A i j^2+H i j^2):=by positivity
    by_cases h:r≤|t i j|∧|t i j|≤R
    · rw [if_pos h]
      let p:=actualSplitPairMark x f i j
      let q:=actualSplitPairMark x g i j
      have Hp:p∈K:=actual_split_pair_mark_mem_annulus x f fB i j h
      have Hq:q∈K:=actual_split_pair_mark_mem_annulus x g gB i j h
      have Bound:|F p-F q|≤Big:=by
        have T:=HB (mem_image_of_mem _ Hp)
        have V:=HB (mem_image_of_mem _ Hq)
        have W:=abs_sub (F p) (F q)
        dsimp [Big]
        linarith only [T,V,W,le_abs_self B]
      have Dist:dist p q=max |A i j| |H i j|:=by
        unfold p q actualSplitPairMark
        simp only [Prod.dist_eq,Real.dist_eq,sub_self,abs_zero]
        rw [max_eq_right (le_max_of_le_left (abs_nonneg _))]
      have Result:|F p-F q|≤e+C*(A i j^2+H i j^2):=by
        by_cases Near:dist p q<δ
        · have L:=U p Hp q Hq Near
          rw [Real.dist_eq] at L
          exact L.le.trans (le_add_of_nonneg_right (mul_nonneg C0.le (by positivity)))
        · rw [Dist] at Near
          have E2:δ^2≤A i j^2+H i j^2:=by
            rcases le_max_iff.mp (le_of_not_gt Near) with T|T
            · have Z:=mul_le_mul T T δ0.le (abs_nonneg _)
              rw [←pow_two,←pow_two,sq_abs] at Z
              nlinarith only [Z,sq_nonneg (H i j)]
            · have Z:=mul_le_mul T T δ0.le (abs_nonneg _)
              rw [←pow_two,←pow_two,sq_abs] at Z
              nlinarith only [Z,sq_nonneg (A i j)]
          have Q:=mul_le_mul_of_nonneg_left E2 C0.le
          have Eq:C*δ^2=Big:=by unfold C;field_simp [δ0.ne']
          rw [Eq] at Q
          linarith only [Bound,Q,e0]
      change |F p-F q|≤_
      have Exp:1≤Real.exp R*Real.exp (-|t i j|):=by
        rw [←Real.exp_add,←Real.exp_zero]
        exact Real.exp_le_exp.mpr (by linarith [h.2])
      have M:=mul_le_mul_of_nonneg_right Exp Non
      nlinarith only [Result,M]
    · rw [if_neg h]
      positivity
  unfold actualSplitAnnulusError
  apply div_le_div_of_nonneg_right _ (by positivity)
  have S:=Finset.sum_le_sum (s:=univ) fun i _=>Finset.sum_le_sum (s:=univ) fun j _=>Point i j
  refine S.trans_eq ?_
  unfold actualSplitMarkedPairSquare actualSplitMarkedDifferenceSquare
  simp only [mul_add,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold t A H
  ring

#print axioms actual_split_annulus_transfer_bound
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
