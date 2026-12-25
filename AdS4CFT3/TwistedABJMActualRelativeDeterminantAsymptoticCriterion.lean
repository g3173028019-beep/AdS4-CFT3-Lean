import AdS4CFT3.TwistedABJMActualRelativeDeterminantInternalCriterion
/-! # Single determinant-sector suffices for leading determinant-moment pressure

Assume actual maximal-modulus regular Bethe orbits are supplied.
At fixed level, the first k determinant moments form a finite
family; choose a maximal-modulus member for each rank. In the
sector containing a maximal orbit, the genuine nonfixed
anti-center absolute fraction being uniformly <1/2 (at even
exponents) suffices to make this moment family attain maximal
orbital pressure at N^{3/2}. Other sectors may cancel arbitrarily.
The upper bound is the exact complete physical orbit entropy,
not an unproved count of selected saddles. This does not claim
the one-sector fraction estimate automatically, or that the
uninserted index attains this pressure. -/
noncomputable section
open scoped Classical Topology ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter

set_option maxHeartbeats 800000 in
theorem actual_determinant_max_moment_pressure_matches_max_orbit_if_one_sector_fraction
    (k:ℕ)(hk:0<k)(τ a ell:ℕ→ℂ)(Y H:ℕ→Flavors)(A:∀N,a N^k=τ N)
    (T:∀N,‖τ N‖=1)(nell:∀N,ell N≠0)(L:∀N,ell N^k=conj (τ N))
    (U:∀N b,‖Y N b‖=1)(B:∀N,balanced (Y N))(HL:∀N,PhysicalHalfLift (Y N) (H N))
    (g:ℕ→ℕ)(n:ℕ→Fin 4→ℤ)(Bn:∀N,∑b:Fin 4,n N b=2*(1-(g N:ℤ)))
    (t m1 m2 m3:ℕ→ℤ)(G:∀N,(g N:ℤ)-1=2*t N)(E1:∀N,n N 1=2*m1 N)(E2:∀N,n N 2=2*m2 N)(E3:∀N,n N 3=2*m3 N)
    (o:∀N,Quotient (activeWeylSetoid N k (τ N) (Y N)))(m:ℕ→ℕ)
    (MaxOrbits:∀(N:ℕ)(q:Quotient (activeWeylSetoid N k (τ N) (Y N))),
      ‖physicalWeylOrbitalWeight (g N) (n N) (Bn N) (unit_chemical_ne_zero (U N)) (B N) (H N) q‖≤
      ‖physicalWeylOrbitalWeight (g N) (n N) (Bn N) (unit_chemical_ne_zero (U N)) (B N) (H N) (o N)‖)
    (MaxMoments:∀N j,j<k→‖actualDeterminantMoment (N:=N) (k:=k) (τ:=τ N) (g N) (n N) (Bn N)
      (unit_chemical_ne_zero (U N)) (B N) (H N) (a N) j‖≤
      ‖actualDeterminantMoment (N:=N) (k:=k) (τ:=τ N) (g N) (n N) (Bn N)
      (unit_chemical_ne_zero (U N)) (B N) (H N) (a N) (m N)‖)
    (η:ℝ)(et:η<1/2)
    (R:∀ᶠN in atTop,actualDeterminantSectorNonfixedBudget (N:=N) (T N) (nell N) (L N) (U N) (B N) (H N)
      (g N) (n N) (Bn N) (a N) (actualNormalizedRelativeDet (a N) (o N))≤
      η*actualDeterminantSectorAbsoluteBudget (N:=N) (k:=k) (τ:=τ N) (g N) (n N) (Bn N)
        (unit_chemical_ne_zero (U N)) (B N) (H N) (a N) (actualNormalizedRelativeDet (a N) (o N))):
    Tendsto (fun N:ℕ=>(Real.log ‖actualDeterminantMoment (N:=N) (k:=k) (τ:=τ N) (g N) (n N) (Bn N)
      (unit_chemical_ne_zero (U N)) (B N) (H N) (a N) (m N)‖-
      Real.log ‖physicalWeylOrbitalWeight (g N) (n N) (Bn N) (unit_chemical_ne_zero (U N)) (B N) (H N) (o N)‖)/
      physicalExtensiveScale N) atTop (𝓝 0):=by
  let ny(N:ℕ):∀b,Y N b≠0:=unit_chemical_ne_zero (U N)
  let W(N:ℕ):ℝ:=‖physicalWeylOrbitalWeight (g N) (n N) (Bn N) (ny N) (B N) (H N) (o N)‖
  let M(N:ℕ):ℝ:=‖actualDeterminantMoment (N:=N) (k:=k) (τ:=τ N) (g N) (n N) (Bn N) (ny N) (B N) (H N) (a N) (m N)‖
  let V(N:ℕ):ℝ:=((max 1 (actualActiveOrbitCard N k (τ N) (Y N)) : ℕ):ℝ)
  let AB(N:ℕ):ℝ:=actualAllGenusAbsoluteSum (g N) (n N) (Bn N) N k (τ N) (ny N) (B N) (H N)
  change Tendsto (fun N:ℕ=>(Real.log (M N)-Real.log (W N))/physicalExtensiveScale N) atTop (𝓝 0)
  have ep:0<1-2*η:=by linarith
  have wp(N:ℕ):0<W N:=norm_pos_iff.mpr
    (original_active_all_genus_orbital_weight_nonzero (ny N) (B N) (HL N) (g N) (n N) (Bn N) (o N))
  have vp(N:ℕ):0<V N:=by
    change 0<((max 1 (actualActiveOrbitCard N k (τ N) (Y N)):ℕ):ℝ)
    exact_mod_cast (lt_of_lt_of_le (by decide:0<1) (le_max_left 1 (actualActiveOrbitCard N k (τ N) (Y N))))
  have Upper(N:ℕ):AB N≤V N*W N:=by
    obtain ⟨_,_,E⟩:=actual_all_genus_absolute_sum_bounds (ny N) (B N) (HL N) (g N) (n N) (Bn N) (o N) (MaxOrbits N)
    have D:(actualActiveOrbitCard N k (τ N) (Y N):ℝ)≤V N:=by
      change (actualActiveOrbitCard N k (τ N) (Y N):ℝ)≤((max 1 (actualActiveOrbitCard N k (τ N) (Y N)):ℕ):ℝ)
      exact_mod_cast le_max_right 1 (actualActiveOrbitCard N k (τ N) (Y N))
    exact E.trans (mul_le_mul_of_nonneg_right D (wp N).le)
  have Bounds:∀ᶠN in atTop,(1-2*η)*W N≤M N∧M N≤AB N:=by
    filter_upwards [R] with N E
    exact actual_determinant_one_sector_moment_bounds (N:=N) hk (A N) (T N) (nell N) (L N) (U N) (B N) (HL N)
      (g N) (n N) (Bn N) (t N) (m1 N) (m2 N) (m3 N) (G N) (E1 N) (E2 N) (E3 N) (o N) (m N) (MaxMoments N) η et E
  have hN:Tendsto (fun N:ℕ=>(N:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hS:Tendsto physicalExtensiveScale atTop atTop:=hN.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp hN)
  have lo: Tendsto (fun N:ℕ=>Real.log (1-2*η)/physicalExtensiveScale N) atTop (𝓝 0):=tendsto_const_nhds.div_atTop hS
  have hi: Tendsto (fun N:ℕ=>Real.log (V N)/physicalExtensiveScale N) atTop (𝓝 0):=
    actual_all_genus_active_entropy_subleading k τ Y ny B
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [Bounds] with N E
    have Q:=Real.log_le_log (mul_pos ep (wp N)) E.1
    rw [Real.log_mul ep.ne' (wp N).ne'] at Q
    exact div_le_div_of_nonneg_right (by linarith only [Q]) (by unfold physicalExtensiveScale;positivity)
  · filter_upwards [Bounds] with N E
    have mp:0<M N:=(mul_pos ep (wp N)).trans_le E.1
    have Q:=Real.log_le_log mp (E.2.trans (Upper N))
    rw [Real.log_mul (vp N).ne' (wp N).ne'] at Q
    exact div_le_div_of_nonneg_right (by linarith only [Q]) (by unfold physicalExtensiveScale;positivity)

#print axioms actual_determinant_max_moment_pressure_matches_max_orbit_if_one_sector_fraction
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
