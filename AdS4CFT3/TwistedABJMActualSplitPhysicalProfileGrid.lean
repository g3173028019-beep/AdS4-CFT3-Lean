import AdS4CFT3.TwistedABJMActualSplitPhysicalProfileCellComparison
/-! # Actual uncentered continuum finite interval partition

The known exact uncentered profile has compact radial support.
Choose any regular finite half-open grid covering that support;
the union and disjointness are literal, so actual continuum mass
and loss both equal the sum of cell integrals. The grid spacing
goes to zero with cell count. This gives true target probabilities
for the exact integer trial allocations.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Set Finset MeasureTheory Filter
open AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges
open AdS4CFT3.Twisted.FlavorCertificate

def actualSplitRawGridLeft(D:Charges)(k:ℝ):ℝ:= -tD D (price D)/Real.sqrt k-1
def actualSplitRawGridRight(D:Charges)(k:ℝ):ℝ:= -tA D (price D)/Real.sqrt k+1
def actualSplitRawGridStep(D:Charges)(k:ℝ)(M:ℕ):ℝ:=
  (actualSplitRawGridRight D k-actualSplitRawGridLeft D k)/(M:ℝ)
def actualSplitRawGridBase(D:Charges)(k:ℝ){M:ℕ}(c:Fin M):ℝ:=
  actualSplitRawGridLeft D k+(c.val:ℝ)*actualSplitRawGridStep D k M
def actualSplitRawGridCell(D:Charges)(k:ℝ){M:ℕ}(c:Fin M):Set ℝ:=
  Ico (actualSplitRawGridBase D k c) (actualSplitRawGridBase D k c+actualSplitRawGridStep D k M)
def actualSplitRawGridMass(D:Charges)(k:ℝ){M:ℕ}(c:Fin M):ℝ:=
  ∫t in actualSplitRawGridCell D k c,actualSplitUncenteredRho D k t

theorem actual_split_raw_grid_step_pos{D:Charges}(H:D.positive)(O:D.ordered){k:ℝ}(K:0<k)
    {M:ℕ}(hm:0<M):0<actualSplitRawGridStep D k M:=by
  obtain ⟨L,_,U⟩:=chamber_order H O (price_pos H)
  have A:=chamber_order H O (price_pos H)
  have E:tA D (price D)≤tD D (price D):=(A.1.trans A.2.1.le).trans A.2.2
  have p:0<Real.sqrt k:=Real.sqrt_pos.mpr K
  have Z: -tD D (price D)/Real.sqrt k≤ -tA D (price D)/Real.sqrt k:=
    div_le_div_of_nonneg_right (by linarith) p.le
  unfold actualSplitRawGridStep actualSplitRawGridLeft actualSplitRawGridRight
  exact div_pos (by linarith) (by exact_mod_cast hm)

theorem actual_split_raw_grid_end(D:Charges)(k:ℝ){M:ℕ}(hm:0<M):
    actualSplitRawGridLeft D k+(M:ℝ)*actualSplitRawGridStep D k M=actualSplitRawGridRight D k:=by
  have m0:(M:ℝ)≠0:=by exact_mod_cast hm.ne'
  unfold actualSplitRawGridStep
  field_simp [m0] <;>ring

theorem actual_split_raw_grid_step_zero(D:Charges)(k:ℝ):
    Tendsto (actualSplitRawGridStep D k) atTop (𝓝 0):=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem actual_split_raw_profile_outside{D:Charges}(H:D.positive)(O:D.ordered){k:ℝ}(K:0<k)
    {t:ℝ}(T:t<actualSplitRawGridLeft D k∨actualSplitRawGridRight D k≤t):
    actualSplitUncenteredRho D k t=0:=by
  have p:0<Real.sqrt k:=Real.sqrt_pos.mpr K
  obtain ⟨ab,bc,cd⟩:=chamber_order H O (price_pos H)
  rcases T with L|R
  · unfold actualSplitRawGridLeft at L
    have E:tD D (price D)< -(Real.sqrt k)*t:=by
      have F: t< -tD D (price D)/Real.sqrt k:=by linarith
      have J: t*Real.sqrt k< -tD D (price D):=(lt_div_iff₀ p).mp F
      linarith
    simp only [neg_mul] at E
    unfold actualSplitUncenteredRho rho site
    simp only [neg_mul]
    simp [not_lt_of_ge ((ab.trans bc.le).trans (cd.trans E.le)),
      not_lt_of_ge (bc.le.trans (cd.trans E.le)),not_lt_of_ge (cd.trans E.le),not_lt_of_ge E.le]
  · unfold actualSplitRawGridRight at R
    have E:-(Real.sqrt k)*t<tA D (price D):=by
      have F:-tA D (price D)/Real.sqrt k<t:=by linarith
      have J: -tA D (price D)< t*Real.sqrt k:=(div_lt_iff₀ p).mp F
      linarith
    simp only [neg_mul] at E
    unfold actualSplitUncenteredRho rho site
    simp only [neg_mul]
    simp [E]

theorem actual_split_raw_grid_pairwise{D:Charges}{k:ℝ}{M:ℕ}
    (w0:0<actualSplitRawGridStep D k M):
    Pairwise (fun c j:Fin M=>Disjoint (actualSplitRawGridCell D k c) (actualSplitRawGridCell D k j)):=by
  have E(c j:Fin M)(L:c<j):Disjoint (actualSplitRawGridCell D k c) (actualSplitRawGridCell D k j):=by
    have F:(c.val:ℝ)+1≤(j.val:ℝ):=by exact_mod_cast Nat.succ_le_of_lt L
    have Q:=mul_le_mul_of_nonneg_right F w0.le
    apply Set.disjoint_left.mpr
    intro t ht hj
    have A:=ht.2
    have B:=hj.1
    unfold actualSplitRawGridBase at A B
    nlinarith
  intro c j NE
  rcases lt_or_gt_of_ne NE with L|L
  · exact E c j L
  · exact (E j c L).symm

theorem actual_split_raw_grid_cover{D:Charges}{k:ℝ}{M:ℕ}(hm:0<M)
    (w0:0<actualSplitRawGridStep D k M){t:ℝ}
    (T:t∈Ico (actualSplitRawGridLeft D k) (actualSplitRawGridRight D k)):
    ∃c:Fin M,t∈actualSplitRawGridCell D k c:=by
  let l:=actualSplitRawGridLeft D k
  let w:=actualSplitRawGridStep D k M
  have E:l+(M:ℝ)*w=actualSplitRawGridRight D k:=actual_split_raw_grid_end D k hm
  have t0:0≤(t-l)/w:=div_nonneg (sub_nonneg.mpr T.1) w0.le
  have t1:(t-l)/w<(M:ℝ):=(div_lt_iff₀ w0).mpr (by linarith [T.2])
  let c:Fin M:=⟨⌊(t-l)/w⌋₊,(Nat.floor_lt t0).mpr t1⟩
  have L:((c.val:ℕ):ℝ)*w≤t-l:=(le_div_iff₀ w0).mp (Nat.floor_le t0)
  have U:t-l<(((c.val:ℕ):ℝ)+1)*w:=by
    -- explicit comparison with next endpoint
    exact (div_lt_iff₀ w0).mp (Nat.lt_floor_add_one ((t-l)/w))
  refine ⟨c,⟨?_,?_⟩⟩
  · change l+(c.val:ℝ)*w≤t
    linarith
  · change t<l+(c.val:ℝ)*w+w
    nlinarith

theorem actual_split_raw_grid_integral_partition{D:Charges}(H:D.positive)(O:D.ordered){k:ℝ}(K:0<k)
    {M:ℕ}(hm:0<M)(f:ℝ→ℝ)(I:Integrable f)
    (Z:∀t,actualSplitUncenteredRho D k t=0→f t=0):
    (∑c:Fin M,∫t in actualSplitRawGridCell D k c,f t)=∫t:ℝ,f t:=by
  have w0:=actual_split_raw_grid_step_pos H O K hm
  have V:∀t,t∉⋃c:Fin M,actualSplitRawGridCell D k c→f t=0:=by
    intro t h
    apply Z
    apply actual_split_raw_profile_outside H O K
    by_contra N
    push_neg at N
    obtain ⟨c,ct⟩:=actual_split_raw_grid_cover hm w0 ⟨N.1,N.2⟩
    exact h (mem_iUnion.mpr ⟨c,ct⟩)
  rw [←integral_iUnion_fintype (s:=actualSplitRawGridCell D k) (fun _=>measurableSet_Ico)
    (actual_split_raw_grid_pairwise w0) (fun _=>I.integrableOn),setIntegral_eq_integral_of_forall_compl_eq_zero V]

theorem actual_split_raw_grid_mass_total{D:Charges}(H:D.positive)(O:D.ordered){k:ℝ}(K:0<k)
    {M:ℕ}(hm:0<M):(∑c:Fin M,actualSplitRawGridMass D k c)=1:=by
  unfold actualSplitRawGridMass
  rw [actual_split_raw_grid_integral_partition H O K hm _ (actual_split_uncentered_rho_integrable H O K)
    (fun _ h=>h),actual_split_uncentered_rho_mass H O K]

theorem actual_split_raw_grid_mass_nonneg{D:Charges}(H:D.positive){k:ℝ}(K:0<k)
    {M:ℕ}(c:Fin M):0≤actualSplitRawGridMass D k c:=
  setIntegral_nonneg measurableSet_Ico fun t _=>(actual_split_uncentered_profile_angle H K t).1

#print axioms actual_split_raw_grid_mass_total
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
