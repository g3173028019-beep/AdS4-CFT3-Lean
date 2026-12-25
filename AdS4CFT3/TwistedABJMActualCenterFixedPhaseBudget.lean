import AdS4CFT3.TwistedABJMActualAllGenusCenterWeights
import AdS4CFT3.TwistedABJMActualSignedPressureRemainingConditions
/-! # Actual center-invariant positive sector and cancellation budget

At even genus and independent magnetic exponents,
each anti-center-fixed original orbit has positive real
weight (including all its distinct center copies).
Define B to be the total absolute weight of the genuinely
nonfixed sector, with no restriction on its individual
orbit sizes. The entire original phase deficit obeys
D≤2B, because it vanishes termwise on the positive sector.
Hence Re Z≥A−2B, where A is the full absolute sum.
A uniform B/A≤ρ<1/2 suffices for no leading phase loss
at scale N^{3/2}, *even if the maximum weight lies in
the nonfixed sector*. This is a concrete weighted-sector
criterion, not a demonstrated large-N bound on B/A. -/
noncomputable section
open scoped Classical Topology ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset
variable {N k:ℕ}{τ ell:ℂ}{Y H:Flavors}

def actualNonfixedCenterAbsoluteBudget(T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)
    (U:∀a,‖Y a‖=1)(B:balanced Y)(H:Flavors)(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):ℝ:=
  letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _
    (finite_original_active_Weyl_spectrum N k τ (unit_chemical_ne_zero U) B)
  ∑q:Quotient (activeWeylSetoid N k τ Y),if actualAntiCenterFixed T nell L U B q then 0 else
    ‖physicalWeylOrbitalWeight g n Bn (unit_chemical_ne_zero U) B H q‖

theorem actual_phase_deficit_le_twice_nonfixed_center_budget(T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)
    (U:∀a,‖Y a‖=1)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (t m1 m2 m3:ℤ)(G:(g:ℤ)-1=2*t)(E1:n 1=2*m1)(E2:n 2=2*m2)(E3:n 3=2*m3):
    actualAllGenusPhaseDeficit g n Bn N k τ (unit_chemical_ne_zero U) B H≤
      2*actualNonfixedCenterAbsoluteBudget (N:=N) T nell L U B H g n Bn:=by
  unfold actualAllGenusPhaseDeficit actualNonfixedCenterAbsoluteBudget
  rw [mul_sum]
  apply sum_le_sum
  intro q _
  by_cases F:actualAntiCenterFixed T nell L U B q
  · rw [if_pos F]
    obtain ⟨r,p,R⟩:=actual_anti_center_fixed_even_exponents_positive T nell L U B HL g n Bn t m1 m2 m3 G E1 E2 E3 q F
    rw [R,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
    simp
  · rw [if_neg F]
    have E:=Complex.abs_re_le_norm (physicalWeylOrbitalWeight g n Bn (unit_chemical_ne_zero U) B H q)
    linarith [(abs_le.mp E).1]

theorem actual_coherence_lower_of_center_budget(hk:0<k)(T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)
    (U:∀a,‖Y a‖=1)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (t m1 m2 m3:ℤ)(G:(g:ℤ)-1=2*t)(E1:n 1=2*m1)(E2:n 2=2*m2)(E3:n 3=2*m3)
    (ρ:ℝ)(Apos:0<actualAllGenusAbsoluteSum g n Bn N k τ (unit_chemical_ne_zero U) B H)
    (R:actualNonfixedCenterAbsoluteBudget (N:=N) T nell L U B H g n Bn≤
      ρ*actualAllGenusAbsoluteSum g n Bn N k τ (unit_chemical_ne_zero U) B H):
    1-2*ρ≤actualAllGenusCoherenceRatio g n Bn N k τ (unit_chemical_ne_zero U) B H:=by
  have D:=actual_phase_deficit_le_twice_nonfixed_center_budget (N:=N) T nell L U B HL g n Bn t m1 m2 m3 G E1 E2 E3
  let A:=actualAllGenusAbsoluteSum g n Bn N k τ (unit_chemical_ne_zero U) B H
  let F:=actualAllGenusPhaseDeficit g n Bn N k τ (unit_chemical_ne_zero U) B H
  have E:F/A≤2*ρ:=(div_le_iff₀ Apos).mpr (by change F≤_ at D;linarith)
  change 1-2*ρ≤|1-F/A|
  exact (sub_le_sub_left E 1).trans (le_abs_self _)

theorem actual_signed_pressure_matches_maximum_if_center_budget_fraction_bounded
    (k:ℕ)(hk:0<k)(τ ell:ℕ→ℂ)(Y H:ℕ→Flavors)(T:∀N,‖τ N‖=1)
    (nell:∀N,ell N≠0)(L:∀N,ell N^k=conj (τ N))
    (U:∀N a,‖Y N a‖=1)(B:∀N,balanced (Y N))(HL:∀N,PhysicalHalfLift (Y N) (H N))
    (g:ℕ→ℕ)(n:ℕ→Fin 4→ℤ)(Bn:∀N,∑a:Fin 4,n N a=2*(1-(g N:ℤ)))
    (t m1 m2 m3:ℕ→ℤ)(G:∀N,(g N:ℤ)-1=2*t N)(E1:∀N,n N 1=2*m1 N)
    (E2:∀N,n N 2=2*m2 N)(E3:∀N,n N 3=2*m3 N)
    (o:∀N,Quotient (activeWeylSetoid N k (τ N) (Y N)))
    (M:∀(N:ℕ)(q:Quotient (activeWeylSetoid N k (τ N) (Y N))),‖physicalWeylOrbitalWeight (g N) (n N) (Bn N)
      (unit_chemical_ne_zero (U N)) (B N) (H N) q‖≤
      ‖physicalWeylOrbitalWeight (g N) (n N) (Bn N) (unit_chemical_ne_zero (U N)) (B N) (H N) (o N)‖)
    (ρ:ℝ)(rp:ρ<1/2)
    (Budget:∀ᶠN in atTop,actualNonfixedCenterAbsoluteBudget (N:=N) (T N) (nell N) (L N) (U N) (B N) (H N) (g N) (n N) (Bn N)≤
      ρ*actualAllGenusAbsoluteSum (g N) (n N) (Bn N) N k (τ N) (unit_chemical_ne_zero (U N)) (B N) (H N)):
    Tendsto (fun N:ℕ=>(Real.log ‖originalActiveAllGenusIndex (g N) (n N) (Bn N) N k (τ N)
        (unit_chemical_ne_zero (U N)) (B N) (H N)‖-
      Real.log ‖physicalWeylOrbitalWeight (g N) (n N) (Bn N) (unit_chemical_ne_zero (U N)) (B N) (H N) (o N)‖)/
      physicalExtensiveScale N) atTop (𝓝 0):=by
  let ny(N:ℕ):∀a,Y N a≠0:=unit_chemical_ne_zero (U N)
  let coherence (N:ℕ):ℝ:=actualAllGenusCoherenceRatio (g N) (n N) (Bn N) N k (τ N) (ny N) (B N) (H N)
  have cp:0<1-2*ρ:=by linarith
  have ap(N:ℕ):0<actualAllGenusAbsoluteSum (g N) (n N) (Bn N) N k (τ N) (ny N) (B N) (H N):=by
    obtain ⟨P,Q,_⟩:=actual_all_genus_absolute_sum_bounds (ny N) (B N) (HL N) (g N) (n N) (Bn N) (o N) (M N)
    exact P.trans_le Q
  have lower:∀ᶠN in atTop,1-2*ρ≤coherence N:=by
    filter_upwards [Budget] with N R
    exact actual_coherence_lower_of_center_budget hk (T N) (nell N) (L N) (U N) (B N) (HL N)
      (g N) (n N) (Bn N) (t N) (m1 N) (m2 N) (m3 N) (G N) (E1 N) (E2 N) (E3 N) ρ (ap N) R
  have pos:∀ᶠN in atTop,0<coherence N:=lower.mono (fun _ E=>cp.trans_le E)
  apply actual_signed_index_matches_maximum_if_coherence_subleading k hk τ Y H T U B HL g n Bn o M pos
  have hN:Tendsto (fun N:ℕ=>(N:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hS:Tendsto physicalExtensiveScale atTop atTop:=hN.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp hN)
  have lo:=(tendsto_const_nhds (x:=Real.log (1-2*ρ))).div_atTop hS
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
  · filter_upwards [lower] with N E
    exact div_le_div_of_nonneg_right (Real.log_le_log cp E) (by unfold physicalExtensiveScale;positivity)
  · filter_upwards [pos] with N P
    apply div_nonpos_of_nonpos_of_nonneg _ (by unfold physicalExtensiveScale;positivity)
    exact Real.log_nonpos P.le (actual_coherence_ratio_le_one hk (T N) (U N) (B N) (HL N) (g N) (n N) (Bn N) (ap N))

#print axioms actual_phase_deficit_le_twice_nonfixed_center_budget
#print axioms actual_signed_pressure_matches_maximum_if_center_budget_fraction_bounded
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
