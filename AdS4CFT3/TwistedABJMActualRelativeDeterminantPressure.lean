import AdS4CFT3.TwistedABJMActualRelativeDeterminantParseval
import AdS4CFT3.TwistedABJMActualSignedPressureRemainingConditions
/-! # True signed determinant sector pressure detected by determinant moments

At fixed level k, let S be the actual maximal modulus over the k
determinant-sector sums, and M the maximal modulus of the first k
actual determinant moments. Parseval gives S≤M≤k S. If S>0,
0≤log M−log S≤log k, independent of rank and flux. Thus their scaled
log pressures agree at N^{3/2} whenever those pressures are defined
with eventual nonzero maximal sectors. The moments need not have
the same leading pressure as the uninserted moment m=0. The estimate
removes cancellation *between* sector sums when allowed to inspect
the finite determinant Fourier family, but gives no lower bound on
a sector sum from its maximal individual orbital weight. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {N k:ℕ}{τ a:ℂ}{Y H:Flavors}

theorem actual_determinant_maximum_bounds(hk:0<k)(A:a^k=τ)
    (ny:∀b,Y b≠0)(B:balanced Y)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(ρ:rootsOfUnity k ℂ)(m:ℕ)(hm:m<k):
    let M:=actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a
    let Z:=fun σ:rootsOfUnity k ℂ=>actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a σ.val
    (∀σ,‖Z σ‖≤‖Z ρ‖)→(∀j<k,‖M j‖≤‖M m‖)→
      ‖Z ρ‖≤‖M m‖∧‖M m‖≤(k:ℝ)*‖Z ρ‖:=by
  dsimp only
  letI:NeZero k:=⟨hk.ne'⟩
  letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
  let M:=actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a
  let Z:=fun σ:rootsOfUnity k ℂ=>actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a σ.val
  intro SZ SM
  change ‖Z ρ‖≤‖M m‖∧‖M m‖≤(k:ℝ)*‖Z ρ‖
  have E:(∑j∈range k,‖M j‖^2)=(k:ℝ)*(∑σ:rootsOfUnity k ℂ,‖Z σ‖^2):=
    actual_determinant_parseval hk A ny B g n Bn
  have K:0<(k:ℝ):=by exact_mod_cast hk
  have A₁:‖Z ρ‖^2≤∑σ:rootsOfUnity k ℂ,‖Z σ‖^2:=single_le_sum (fun σ _=>sq_nonneg ‖Z σ‖) (mem_univ ρ)
  have A₂:(∑j∈range k,‖M j‖^2)≤(k:ℝ)*‖M m‖^2:=by
    calc
      _≤∑_j∈range k,‖M m‖^2:=sum_le_sum (fun j hj=>pow_le_pow_left₀ (norm_nonneg _) (SM j (mem_range.mp hj)) 2)
      _=_:=by rw [sum_const,card_range,nsmul_eq_mul]
  have A₃:(k:ℝ)*‖Z ρ‖^2≤(k:ℝ)*‖M m‖^2:=by
    rw [E] at A₂
    exact (mul_le_mul_of_nonneg_left A₁ K.le).trans A₂
  have A₄:‖Z ρ‖^2≤‖M m‖^2:=le_of_mul_le_mul_left A₃ K
  have B₁:‖M m‖^2≤∑j∈range k,‖M j‖^2:=single_le_sum (fun j _=>sq_nonneg ‖M j‖) (mem_range.mpr hm)
  have C:Fintype.card (rootsOfUnity k ℂ)=k:=by rw [←Nat.card_eq_fintype_card,Complex.card_rootsOfUnity]
  have B₂:(∑σ:rootsOfUnity k ℂ,‖Z σ‖^2)≤(k:ℝ)*‖Z ρ‖^2:=by
    calc
      _≤∑_σ:rootsOfUnity k ℂ,‖Z ρ‖^2:=sum_le_sum (fun σ _=>pow_le_pow_left₀ (norm_nonneg _) (SZ σ) 2)
      _=_:=by rw [sum_const,card_univ,C,nsmul_eq_mul]
  have B₃:‖M m‖^2≤((k:ℝ)*‖Z ρ‖)^2:=by
    rw [E] at B₁
    have H:=B₁.trans (mul_le_mul_of_nonneg_left B₂ K.le)
    nlinarith only [H]
  exact ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp A₄,
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg K.le (norm_nonneg _))).mp B₃⟩

theorem actual_determinant_maximum_pair_exists(hk:0<k)(A:a^k=τ)
    (ny:∀b,Y b≠0)(B:balanced Y)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    let M:=actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a
    let Z:=fun σ:rootsOfUnity k ℂ=>actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a σ.val
    ∃(ρ:rootsOfUnity k ℂ)(m:ℕ),m<k∧(∀σ,‖Z σ‖≤‖Z ρ‖)∧(∀j<k,‖M j‖≤‖M m‖)∧
      ‖Z ρ‖≤‖M m‖∧‖M m‖≤(k:ℝ)*‖Z ρ‖:=by
  letI:NeZero k:=⟨hk.ne'⟩
  letI:Fintype (rootsOfUnity k ℂ):=Fintype.ofFinite _
  let M:=actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a
  let Z:=fun σ:rootsOfUnity k ℂ=>actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a σ.val
  obtain ⟨ρ,_,R⟩:=exists_max_image (univ:Finset (rootsOfUnity k ℂ)) (fun σ=>‖Z σ‖) univ_nonempty
  obtain ⟨m,hm,T⟩:=exists_max_image (range k) (fun j=>‖M j‖) ⟨0,mem_range.mpr hk⟩
  have SZ(σ:rootsOfUnity k ℂ):‖Z σ‖≤‖Z ρ‖:=R σ (mem_univ _)
  have SM(j:ℕ)(hj:j<k):‖M j‖≤‖M m‖:=T j (mem_range.mpr hj)
  exact ⟨ρ,m,mem_range.mp hm,SZ,SM,actual_determinant_maximum_bounds hk A ny B g n Bn ρ m (mem_range.mp hm) SZ SM⟩

theorem actual_determinant_maximum_log_gap(hk:0<k)(A:a^k=τ)
    (ny:∀b,Y b≠0)(B:balanced Y)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(ρ:rootsOfUnity k ℂ)(m:ℕ)(hm:m<k):
    let M:=actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a
    let Z:=fun σ:rootsOfUnity k ℂ=>actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a σ.val
    (∀σ,‖Z σ‖≤‖Z ρ‖)→(∀j<k,‖M j‖≤‖M m‖)→0<‖Z ρ‖→
    0≤Real.log ‖M m‖-Real.log ‖Z ρ‖∧Real.log ‖M m‖-Real.log ‖Z ρ‖≤Real.log k:=by
  dsimp only
  let M:=actualDeterminantMoment (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a
  let Z:=fun σ:rootsOfUnity k ℂ=>actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ) g n Bn ny B H a σ.val
  intro SZ SM pos
  have K:0<(k:ℝ):=by exact_mod_cast hk
  obtain ⟨L,U⟩:=actual_determinant_maximum_bounds (H:=H) hk A ny B g n Bn ρ m hm SZ SM
  have mp:0<‖M m‖:=lt_of_lt_of_le pos L
  have E:=Real.log_le_log mp U
  rw [Real.log_mul K.ne' pos.ne'] at E
  exact ⟨sub_nonneg.mpr (Real.log_le_log pos L),by linarith⟩

set_option maxHeartbeats 800000 in
/-- Any actual maximal-sector and maximal-moment sequences, for fixed level
but rank-dependent physical data, have the same scaled log pressure
provided at least one sector remains nonzero eventually. -/
theorem actual_determinant_maximum_pressure_equivalent(k:ℕ)(hk:0<k)
    (τ a:ℕ→ℂ)(Y H:ℕ→Flavors)(A:∀N,a N^k=τ N)
    (ny:∀N b,Y N b≠0)(B:∀N,balanced (Y N))
    (g:ℕ→ℕ)(n:ℕ→Fin 4→ℤ)(Bn:∀N,∑a:Fin 4,n N a=2*(1-(g N:ℤ)))
    (ρ:ℕ → rootsOfUnity k ℂ)(m:ℕ→ℕ)(hm:∀N,m N<k)
    (SZ:∀N (σ:rootsOfUnity k ℂ),‖actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ N)
      (g N) (n N) (Bn N) (ny N) (B N) (H N) (a N) σ.val‖≤
      ‖actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ N) (g N) (n N) (Bn N) (ny N) (B N) (H N) (a N) (ρ N).val‖)
    (SM:∀N j,j<k→‖actualDeterminantMoment (N:=N) (k:=k) (τ:=τ N) (g N) (n N) (Bn N) (ny N) (B N) (H N) (a N) j‖≤
      ‖actualDeterminantMoment (N:=N) (k:=k) (τ:=τ N) (g N) (n N) (Bn N) (ny N) (B N) (H N) (a N) (m N)‖)
    (P:∀ᶠN in atTop,0<‖actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ N)
      (g N) (n N) (Bn N) (ny N) (B N) (H N) (a N) (ρ N).val‖):
    Tendsto (fun N:ℕ=>(Real.log ‖actualDeterminantMoment (N:=N) (k:=k) (τ:=τ N)
        (g N) (n N) (Bn N) (ny N) (B N) (H N) (a N) (m N)‖-
      Real.log ‖actualDeterminantSectorIndex (N:=N) (k:=k) (τ:=τ N)
        (g N) (n N) (Bn N) (ny N) (B N) (H N) (a N) (ρ N).val‖)/physicalExtensiveScale N) atTop (𝓝 0):=by
  have hN:Tendsto (fun N:ℕ=>(N:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hS:Tendsto physicalExtensiveScale atTop atTop:=hN.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp hN)
  have hK: Tendsto (fun N:ℕ=>Real.log k/physicalExtensiveScale N) atTop (𝓝 0):=tendsto_const_nhds.div_atTop hS
  apply squeeze_zero' _ _ hK
  · filter_upwards [P] with N e
    exact div_nonneg (actual_determinant_maximum_log_gap (N:=N) (H:=H N) hk (A N) (ny N) (B N)
      (g N) (n N) (Bn N) (ρ N) (m N) (hm N) (SZ N) (SM N) e).1 (by unfold physicalExtensiveScale;positivity)
  · filter_upwards [P] with N e
    exact div_le_div_of_nonneg_right (actual_determinant_maximum_log_gap (N:=N) (H:=H N) hk (A N) (ny N) (B N)
      (g N) (n N) (Bn N) (ρ N) (m N) (hm N) (SZ N) (SM N) e).2 (by unfold physicalExtensiveScale;positivity)

#print axioms actual_determinant_maximum_pair_exists
#print axioms actual_determinant_maximum_pressure_equivalent
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
