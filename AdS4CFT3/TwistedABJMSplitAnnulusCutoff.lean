import AdS4CFT3.TwistedABJMPhysicalSplitDisk
/-! # Physical split sums inherit the same ultraviolet and exterior budget
Both intradoublet differences are controlled by the *actual* four-channel
pressure, not by an artificial sum of absolute unregularized singular
logs. Therefore the same Weyl uniform-integrability proof which served
the universal handle applies jointly to both, and the exact marked
annulus law suffices to transfer their full off-diagonal coefficients. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.IndependentDisk
open Real Finset Set Filter
open AdS4CFT3.Twisted.RadialBethe

def pairScale (n:ℕ):ℝ:=(n:ℝ)*sqrt n
def radialDistance {n:ℕ}(r:Fin n→ℝ)(i j:Fin n):ℝ:=|r j-r i|
def splitKernel (first:Bool)(α β q s:ℝ):ℝ:=
    if first then firstKernel α q s else secondKernel β q s

def splitOff {n:ℕ}(first:Bool)(α β:ℝ)(r x:Fin n→ℝ):ℝ:=
  (∑i,∑j∈univ.erase i,splitKernel first α β (x i+x j) (radialDistance r i j))/pairScale n
def splitBand {n:ℕ}(first:Bool)(α β u v:ℝ)(r x:Fin n→ℝ):ℝ:=
  (∑i,∑j∈univ.erase i,if u<radialDistance r i j ∧ radialDistance r i j≤v
    then splitKernel first α β (x i+x j) (radialDistance r i j) else 0)/pairScale n
def pressurePair {n:ℕ}(α β:ℝ)(r x:Fin n→ℝ)(i j:Fin n):ℝ:=
  fourPressure α β (x i+x j) (x j-x i) (radialDistance r i j)
def pressureNear {n:ℕ}(α β δ:ℝ)(r x:Fin n→ℝ):ℝ:=
  (∑i,∑j∈univ.erase i,if radialDistance r i j≤δ then pressurePair α β r x i j else 0)/pairScale n
def pressureFar {n:ℕ}(α β T:ℝ)(r x:Fin n→ℝ):ℝ:=
  (∑i,∑j∈univ.erase i,if T≤radialDistance r i j then pressurePair α β r x i j else 0)/pairScale n

theorem split_off_pair_pressure {n:ℕ}{α β:ℝ}(A:0≤α)(B:0≤β)(S:α+β≤π)
    (r x:Fin n→ℝ)
    (X:∀i,x i∈Icc ((α-π/2)/2) ((π/2-β)/2))
    (R:∀i j,i≠j→node (x j-x i) (-radialDistance r i j)≠0)
    {i j:Fin n}(ij:i≠j)(b:Bool):
    |splitKernel b α β (x i+x j) (radialDistance r i j)|≤pressurePair α β r x i j:=by
  have H:=two_true_disk_splits_dominated_by_pressure A B S (X i) (X j) (R i j ij)
  unfold splitKernel pressurePair
  cases b <;>simp only [Bool.false_eq_true,if_false,if_true] <;>linarith only [H,
    abs_nonneg (firstKernel α (x i+x j) (radialDistance r i j)),
    abs_nonneg (secondKernel β (x i+x j) (radialDistance r i j))]

theorem split_band_cutoff_bound {n:ℕ}{α β:ℝ}(A:0≤α)(B:0≤β)(S:α+β≤π)
    (r x:Fin n→ℝ)
    (X:∀i,x i∈Icc ((α-π/2)/2) ((π/2-β)/2))
    (R:∀i j,i≠j→node (x j-x i) (-radialDistance r i j)≠0)
    {u v δ T:ℝ}(U:u≤δ)(V:T≤v)(b:Bool):
    |splitOff b α β r x-splitBand b α β u v r x|≤pressureNear α β δ r x+pressureFar α β T r x:=by
  let P i j:=pressurePair α β r x i j
  let d i j:=radialDistance r i j
  let F i j:=splitKernel b α β (x i+x j) (d i j)
  let G i j:=if u<d i j ∧ d i j≤v then F i j else 0
  let I i j:=if d i j≤δ then P i j else 0
  let O i j:=if T≤d i j then P i j else 0
  have bound (i j:Fin n)(ij:i≠j):|F i j-G i j|≤I i j+O i j:=by
    have cap:=split_off_pair_pressure A B S r x X R ij b
    have pp:0≤P i j:=(abs_nonneg _).trans cap
    have ni:0≤I i j:=by dsimp [I];split_ifs <;>first | exact pp | exact le_rfl
    have no:0≤O i j:=by dsimp [O];split_ifs <;>first | exact pp | exact le_rfl
    by_cases win:u<d i j ∧ d i j≤v
    · simp only [G,if_pos win,sub_self,abs_zero]
      exact add_nonneg ni no
    · simp only [G,if_neg win,sub_zero]
      apply cap.trans
      by_cases near:d i j≤δ
      · rw [show I i j=P i j from if_pos near]
        linarith
      · have far:T≤d i j:=by
          by_contra! h
          exact win ⟨U.trans_lt (lt_of_not_ge near),h.le.trans V⟩
        rw [show O i j=P i j from if_pos far]
        linarith
  change |(∑i,∑j∈univ.erase i,F i j)/pairScale n-
      (∑i,∑j∈univ.erase i,G i j)/pairScale n|≤
    (∑i,∑j∈univ.erase i,I i j)/pairScale n+(∑i,∑j∈univ.erase i,O i j)/pairScale n
  have np:0≤pairScale n:=by unfold pairScale;positivity
  rw [←sub_div,←add_div,abs_div,abs_of_nonneg np,←sum_sub_distrib,←sum_add_distrib]
  simp_rw [←sum_sub_distrib,←sum_add_distrib]
  apply div_le_div_of_nonneg_right _ np
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum (fun j hj=>bound i j (ne_of_mem_erase hj).symm)

theorem split_annuli_transfer {α β:ℝ}(A:0≤α)(B:0≤β)(S:α+β≤π)
    (r x:∀n:ℕ,Fin n→ℝ)
    (X:∀n i,x n i∈Icc ((α-π/2)/2) ((π/2-β)/2))
    (R:∀n i j,i≠j→node (x n j-x n i) (-radialDistance (r n) i j)≠0)
    (u v:ℕ→ℝ)
    (near:∀ε>0,∃δ>0,∀ᶠ n in atTop,pressureNear α β δ (r n) (x n)<ε)
    (far:∀ε>0,∃T:ℝ,∀ᶠ n in atTop,pressureFar α β T (r n) (x n)<ε)
    (u0:Tendsto u atTop (𝓝 0))(vInf:Tendsto v atTop atTop)
    (b:Bool)(L:ℕ→ℝ)(I:ℝ)
    (band:∀m,Tendsto (fun n=>splitBand b α β (u m) (v m) (r n) (x n)) atTop (𝓝 (L m)))
    (mass:Tendsto L atTop (𝓝 I)):
    Tendsto (fun n=>splitOff b α β (r n) (x n)) atTop (𝓝 I):=by
  apply Metric.tendsto_nhds.mpr;intro ε E
  have e:0<ε/4:=by linarith
  obtain ⟨δ,D,nr⟩:=near (ε/4) e
  obtain ⟨T,fr⟩:=far (ε/4) e
  have U:=u0.eventually_lt_const D
  have V:=vInf.eventually_ge_atTop T
  obtain ⟨m,hu,hv,hm⟩:=(U.and (V.and (Metric.tendsto_nhds.mp mass _ e))).exists
  filter_upwards [nr,fr,Metric.tendsto_nhds.mp (band m) _ e] with n small big mid
  have Z:=split_band_cutoff_bound A B S (r n) (x n) (X n) (R n) hu.le hv b
  rw [Real.dist_eq] at hm mid ⊢
  exact lt_of_le_of_lt (abs_sub_le (splitOff b α β (r n) (x n)) (splitBand b α β (u m) (v m) (r n) (x n)) I)
    (by linarith only [Z,small,big,mid,hm,
      abs_sub_le (splitBand b α β (u m) (v m) (r n) (x n)) (L m) I])

#print axioms split_band_cutoff_bound
#print axioms split_annuli_transfer
end AdS4CFT3.Twisted.CyclicSector.IndependentDisk

