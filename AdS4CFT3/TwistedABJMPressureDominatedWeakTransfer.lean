import AdS4CFT3.TwistedABJMSplitAnnulusCutoff
/-! # Transfer of pressure-dominated, marked signed row observables
The selector-weighted signed disk is not nonnegative. This finite
comparison transfers its whole sum with the same UV and far pressure
controls, using only absolute error; no sign cancellation enters an
annulus estimate. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.IndependentDisk
open Real Finset Filter

def offObservable {n:ℕ}(F:Fin n→Fin n→ℝ):ℝ:=
  (∑i,∑j∈univ.erase i,F i j)/pairScale n
def annulusObservable {n:ℕ}(r:Fin n→ℝ)(u v:ℝ)(F:Fin n→Fin n→ℝ):ℝ:=
  offObservable (fun i j=>if u<radialDistance r i j ∧ radialDistance r i j≤v then F i j else 0)

theorem dominated_annulus_error {n:ℕ}(α β:ℝ)(r x:Fin n→ℝ)
    (F:Fin n→Fin n→ℝ)(H:∀i j,i≠j→|F i j|≤pressurePair α β r x i j)
    {u v δ T:ℝ}(D:u≤δ)(E:T≤v):
    |offObservable F-annulusObservable r u v F|≤pressureNear α β δ r x+pressureFar α β T r x:=by
  let G i j:=if u<radialDistance r i j ∧ radialDistance r i j≤v then F i j else 0
  let P i j:=pressurePair α β r x i j
  let I i j:=if radialDistance r i j≤δ then P i j else 0
  let O i j:=if T≤radialDistance r i j then P i j else 0
  have bound(i j:Fin n)(ij:i≠j):|F i j-G i j|≤I i j+O i j:=by
    have cap:=H i j ij
    have p:0≤P i j:=(abs_nonneg _).trans cap
    have ip:0≤I i j:=by dsimp [I];split_ifs <;> first | exact p | exact le_rfl
    have op:0≤O i j:=by dsimp [O];split_ifs <;> first | exact p | exact le_rfl
    by_cases win:u<radialDistance r i j ∧ radialDistance r i j≤v
    · simp only [G,if_pos win,sub_self,abs_zero];exact add_nonneg ip op
    · simp only [G,if_neg win,sub_zero]
      apply cap.trans
      by_cases near:radialDistance r i j≤δ
      · rw [show I i j=P i j from if_pos near];linarith
      · have far:T≤radialDistance r i j:=by
          by_contra! bad
          exact win ⟨D.trans_lt (lt_of_not_ge near),bad.le.trans E⟩
        rw [show O i j=P i j from if_pos far];linarith
  change |(∑i,∑j∈univ.erase i,F i j)/pairScale n-
      (∑i,∑j∈univ.erase i,G i j)/pairScale n|≤
      (∑i,∑j∈univ.erase i,I i j)/pairScale n+(∑i,∑j∈univ.erase i,O i j)/pairScale n
  have p:0≤pairScale n:=by unfold pairScale;positivity
  rw [←sub_div,←add_div,abs_div,abs_of_nonneg p,←sum_sub_distrib,←sum_add_distrib]
  simp_rw [←sum_sub_distrib,←sum_add_distrib]
  apply div_le_div_of_nonneg_right _ p
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum;intro i _
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum (fun j hj=>bound i j (ne_of_mem_erase hj).symm)

theorem pressure_dominated_full_transfer (α β:ℝ)(r x:∀n:ℕ,Fin n→ℝ)
    (F:∀n:ℕ,Fin n→Fin n→ℝ)
    (H:∀n i j,i≠j→|F n i j|≤pressurePair α β (r n) (x n) i j)
    (u v:ℕ→ℝ)
    (near:∀ε>0,∃δ>0,∀ᶠ n in atTop,pressureNear α β δ (r n) (x n)<ε)
    (far:∀ε>0,∃T:ℝ,∀ᶠ n in atTop,pressureFar α β T (r n) (x n)<ε)
    (u0:Tendsto u atTop (𝓝 0))(vInf:Tendsto v atTop atTop)
    (L:ℕ→ℝ)(I:ℝ)
    (band:∀m,Tendsto (fun n=>annulusObservable (r n) (u m) (v m) (F n)) atTop (𝓝 (L m)))
    (mass:Tendsto L atTop (𝓝 I)):
    Tendsto (fun n=>offObservable (F n)) atTop (𝓝 I):=by
  apply Metric.tendsto_nhds.mpr;intro ε E
  have e:0<ε/4:=by linarith
  obtain ⟨δ,D,nr⟩:=near _ e
  obtain ⟨T,fr⟩:=far _ e
  obtain ⟨m,hu,hv,hm⟩:=((u0.eventually_lt_const D).and
    ((vInf.eventually_ge_atTop T).and (Metric.tendsto_nhds.mp mass _ e))).exists
  filter_upwards [nr,fr,Metric.tendsto_nhds.mp (band m) _ e] with n small big mid
  have Z:=dominated_annulus_error α β (r n) (x n) (F n) (H n) hu.le hv
  rw [Real.dist_eq] at hm mid ⊢
  exact lt_of_le_of_lt (abs_sub_le (offObservable (F n)) (annulusObservable (r n) (u m) (v m) (F n)) I)
    (by linarith only [Z,small,big,mid,hm,
      abs_sub_le (annulusObservable (r n) (u m) (v m) (F n)) (L m) I])

#print axioms dominated_annulus_error
#print axioms pressure_dominated_full_transfer
end AdS4CFT3.Twisted.CyclicSector.IndependentDisk

