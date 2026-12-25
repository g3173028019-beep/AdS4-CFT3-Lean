import AdS4CFT3.TwistedABJMActualSignedPressureRemainingConditions
import AdS4CFT3.TwistedABJMAllGenusAntiFixedSectorPositivity
/-! # Concrete sufficient phase-control mechanism for the original full signed index

When the true compensated antiunitary fixed sector has
the even genus/flux exponents, every fixed orbit weight
is positive. Let o_* be a maximal-modulus fixed active
orbit. If each genuinely nonfixed orbit is bounded in
modulus by ε times its weight, then the true complete
original real signed index obeys
      Re Z ≥ (1−V ε)|w_*|,
where V is the entire actual active orbit count.
Thus an exponential modulus gap for the nonfixed
sector at the physical N^{3/2} scale would overcome
its rigorously subleading entropy and ensure no leading
phase suppression. No such spectral gap is asserted:
the theorem exposes a concrete microscopic sufficient
condition, rather than inferring it from the selected
saddle or from reality alone. -/
noncomputable section
open scoped Classical Topology ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset
variable {N k:ℕ}{τ ell:ℂ}{Y H:Flavors}

theorem actual_fixed_sector_signed_lower_bound
    (hk:0<k)(T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)
    (U:∀a,‖Y a‖=1)(B:balanced Y)(HL:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (t m1 m2 m3:ℤ)(G:(g:ℤ)-1=2*t)(E1:n 1=2*m1)(E2:n 2=2*m2)(E3:n 3=2*m3)
    (o:Quotient (activeWeylSetoid N k τ Y))(F:compensatedAntiOrbit T nell L U B o=o)
    (ε:ℝ)(ep:0≤ε)
    (Free:∀q:Quotient (activeWeylSetoid N k τ Y),compensatedAntiOrbit T nell L U B q≠q→
      ‖physicalWeylOrbitalWeight g n Bn (unit_chemical_ne_zero U) B H q‖≤
      ε*‖physicalWeylOrbitalWeight g n Bn (unit_chemical_ne_zero U) B H o‖):
    (1-(actualActiveOrbitCard N k τ Y:ℝ)*ε)*
      ‖physicalWeylOrbitalWeight g n Bn (unit_chemical_ne_zero U) B H o‖≤
      (originalActiveAllGenusIndex g n Bn N k τ (unit_chemical_ne_zero U) B H).re:=by
  let ny:=unit_chemical_ne_zero U
  let w:Quotient (activeWeylSetoid N k τ Y)→ℂ:=physicalWeylOrbitalWeight g n Bn ny B H
  let m:=‖w o‖
  letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  have pos(q:Quotient (activeWeylSetoid N k τ Y))(Q:compensatedAntiOrbit T nell L U B q=q):
      0≤(w q).re∧(w q).re=‖w q‖:=by
    obtain ⟨a,pa,A⟩:=compensated_anti_fixed_even_exponents_positive T nell L U B HL g n Bn t m1 m2 m3 G E1 E2 E3 q Q
    change w q=(a:ℂ) at A
    rw [A,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pa]
    exact ⟨pa.le,rfl⟩
  have mpos:0≤m:=norm_nonneg _
  have eps:0≤ε*m:=mul_nonneg ep mpos
  have lower(q:Quotient (activeWeylSetoid N k τ Y)):
      (if q=o then m else 0)-ε*m≤(w q).re:=by
    by_cases Q:q=o
    · subst q
      simp only [if_pos rfl]
      rw [(pos o F).2]
      exact sub_le_self m eps
    · rw [if_neg Q,zero_sub]
      by_cases P:compensatedAntiOrbit T nell L U B q=q
      · exact (neg_nonpos.mpr eps).trans (pos q P).1
      · have C:=Free q P
        have D: -‖w q‖≤(w q).re:=(abs_le.mp (Complex.abs_re_le_norm _)).1
        exact (neg_le_neg C).trans D
  unfold originalActiveAllGenusIndex
  rw [Complex.re_sum]
  calc
    _=∑q:Quotient (activeWeylSetoid N k τ Y),((if q=o then m else 0)-ε*m):=by
      rw [sum_sub_distrib,Finset.sum_ite_eq',if_pos (mem_univ o),sum_const,card_univ,nsmul_eq_mul]
      unfold actualActiveOrbitCard
      rw [Nat.card_eq_fintype_card]
      ring
    _≤_:=sum_le_sum (fun q _=>lower q)

theorem active_orbit_card_exponential_gap_product_tends_zero
    (k:ℕ)(τ:ℕ→ℂ)(Y:ℕ→Flavors)(ny:∀N a,Y N a≠0)(B:∀N,balanced (Y N))
    {δ:ℝ}(dp:0<δ):
    Tendsto (fun N:ℕ=>(actualActiveOrbitCard N k (τ N) (Y N):ℝ)*
      Real.exp (-δ*physicalExtensiveScale N)) atTop (𝓝 0):=by
  have hN:Tendsto (fun N:ℕ=>(N:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have S:Tendsto (fun N:ℕ=>physicalExtensiveScale N) atTop atTop:=
    hN.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp hN)
  have E:=actual_all_genus_active_entropy_subleading k τ Y ny B
  have D0:Tendsto (fun N:ℕ=>Real.exp (-(δ/2)*physicalExtensiveScale N)) atTop (𝓝 0):=
    Real.tendsto_exp_atBot.comp (S.const_mul_atTop_of_neg (show -(δ/2)<0 by linarith))
  apply squeeze_zero' (.of_forall (fun N=>mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)) _ D0
  have bound:=E.eventually (Iio_mem_nhds (show (0:ℝ)<δ/2 by linarith))
  filter_upwards [bound,eventually_gt_atTop (0:ℕ)] with N H hn
  have spos:0<physicalExtensiveScale N:=by unfold physicalExtensiveScale;positivity
  let V:=max 1 (actualActiveOrbitCard N k (τ N) (Y N))
  have Vpos:0<(V:ℝ):=by unfold V;positivity
  have J:Real.log (V:ℝ)<δ/2*physicalExtensiveScale N:=(div_lt_iff₀ spos).mp H
  have expJ:(V:ℝ)≤Real.exp (δ/2*physicalExtensiveScale N):=by
    rw [←Real.exp_log Vpos]
    exact Real.exp_le_exp.mpr J.le
  calc
    _≤(V:ℝ)*Real.exp (-δ*physicalExtensiveScale N):=
      mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right 1 (actualActiveOrbitCard N k (τ N) (Y N))) (Real.exp_pos _).le
    _≤Real.exp (δ/2*physicalExtensiveScale N)*Real.exp (-δ*physicalExtensiveScale N):=
      mul_le_mul_of_nonneg_right expJ (Real.exp_pos _).le
    _=_:=by rw [←Real.exp_add];congr 1;ring

theorem actual_signed_pressure_matches_positive_fixed_maximum_under_free_gap
    (k:ℕ)(hk:0<k)(τ ell:ℕ→ℂ)(Y H:ℕ→Flavors)(T:∀N,‖τ N‖=1)
    (nell:∀N,ell N≠0)(L:∀N,(ell N)^k=conj (τ N))
    (U:∀N a,‖Y N a‖=1)(B:∀N,balanced (Y N))(HL:∀N,PhysicalHalfLift (Y N) (H N))
    (g:ℕ→ℕ)(n:ℕ→Fin 4→ℤ)(Bn:∀N,∑a:Fin 4,n N a=2*(1-(g N:ℤ)))
    (t m1 m2 m3:ℕ→ℤ)(G:∀N,(g N:ℤ)-1=2*t N)
    (E1:∀N,n N 1=2*m1 N)(E2:∀N,n N 2=2*m2 N)(E3:∀N,n N 3=2*m3 N)
    (o:∀N,Quotient (activeWeylSetoid N k (τ N) (Y N)))
    (F:∀N,compensatedAntiOrbit (T N) (nell N) (L N) (U N) (B N) (o N)=o N)
    (M:∀(N:ℕ)(q:Quotient (activeWeylSetoid N k (τ N) (Y N))),‖physicalWeylOrbitalWeight (g N) (n N) (Bn N) (unit_chemical_ne_zero (U N)) (B N) (H N) q‖≤
      ‖physicalWeylOrbitalWeight (g N) (n N) (Bn N) (unit_chemical_ne_zero (U N)) (B N) (H N) (o N)‖)
    {δ:ℝ}(dp:0<δ)
    (Free:∀(N:ℕ)(q:Quotient (activeWeylSetoid N k (τ N) (Y N))),compensatedAntiOrbit (T N) (nell N) (L N) (U N) (B N) q≠q→
      ‖physicalWeylOrbitalWeight (g N) (n N) (Bn N) (unit_chemical_ne_zero (U N)) (B N) (H N) q‖≤
      Real.exp (-δ*physicalExtensiveScale N)*
        ‖physicalWeylOrbitalWeight (g N) (n N) (Bn N) (unit_chemical_ne_zero (U N)) (B N) (H N) (o N)‖):
    Tendsto (fun N:ℕ=>(Real.log ‖originalActiveAllGenusIndex (g N) (n N) (Bn N) N k (τ N)
      (unit_chemical_ne_zero (U N)) (B N) (H N)‖-
      Real.log ‖physicalWeylOrbitalWeight (g N) (n N) (Bn N) (unit_chemical_ne_zero (U N)) (B N) (H N) (o N)‖)/
      physicalExtensiveScale N) atTop (𝓝 0):=by
  let ny(N:ℕ):∀a,Y N a≠0:=unit_chemical_ne_zero (U N)
  let Z(N:ℕ):ℂ:=originalActiveAllGenusIndex (g N) (n N) (Bn N) N k (τ N) (ny N) (B N) (H N)
  let W(N:ℕ):ℝ:=‖physicalWeylOrbitalWeight (g N) (n N) (Bn N) (ny N) (B N) (H N) (o N)‖
  have Wpos(N:ℕ):0<W N:=norm_pos_iff.mpr (original_active_all_genus_orbital_weight_nonzero (ny N) (B N) (HL N) (g N) (n N) (Bn N) (o N))
  have hN:Tendsto (fun N:ℕ=>(N:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have hS:Tendsto physicalExtensiveScale atTop atTop:=hN.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp hN)
  have lo:= (tendsto_const_nhds (x:= -Real.log 2)).div_atTop hS
  have hi:=actual_all_genus_active_entropy_subleading k τ Y ny B
  have ep:∀ᶠN in atTop,(actualActiveOrbitCard N k (τ N) (Y N):ℝ)*Real.exp (-δ*physicalExtensiveScale N)<1/2:=
    (active_orbit_card_exponential_gap_product_tends_zero k τ Y ny B dp).eventually (Iio_mem_nhds (by norm_num))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [ep,eventually_gt_atTop (0:ℕ)] with N P nN
    have E:=actual_fixed_sector_signed_lower_bound hk (T N) (nell N) (L N) (U N) (B N) (HL N) (g N) (n N) (Bn N)
      (t N) (m1 N) (m2 N) (m3 N) (G N) (E1 N) (E2 N) (E3 N) (o N) (F N)
      (Real.exp (-δ*physicalExtensiveScale N)) (Real.exp_pos _).le (Free N)
    change (1-(actualActiveOrbitCard N k (τ N) (Y N):ℝ)*Real.exp (-δ*physicalExtensiveScale N))*W N≤(Z N).re at E
    have H:(1/2:ℝ)*W N≤(Z N).re:=(mul_le_mul_of_nonneg_right (by linarith) (Wpos N).le).trans E
    have H':W N/2≤‖Z N‖:=by linarith [Complex.re_le_norm (Z N)]
    have D:Real.log (W N/2)≤Real.log ‖Z N‖:=Real.log_le_log (by positivity [Wpos N]) H'
    rw [Real.log_div (Wpos N).ne' (by norm_num)] at D
    apply div_le_div_of_nonneg_right _ (by unfold physicalExtensiveScale;positivity)
    change -Real.log 2≤Real.log ‖Z N‖-Real.log (W N)
    linarith
  · filter_upwards [ep,eventually_gt_atTop (0:ℕ)] with N P nN
    have E:=actual_fixed_sector_signed_lower_bound hk (T N) (nell N) (L N) (U N) (B N) (HL N) (g N) (n N) (Bn N)
      (t N) (m1 N) (m2 N) (m3 N) (G N) (E1 N) (E2 N) (E3 N) (o N) (F N)
      (Real.exp (-δ*physicalExtensiveScale N)) (Real.exp_pos _).le (Free N)
    have pos:0<‖Z N‖:=by
      change (1-(actualActiveOrbitCard N k (τ N) (Y N):ℝ)*Real.exp (-δ*physicalExtensiveScale N))*W N≤(Z N).re at E
      have H:0<(Z N).re:=(mul_pos (by linarith) (Wpos N)).trans_le E
      exact H.trans_le (Complex.re_le_norm _)
    obtain ⟨_,_,D⟩:=actual_all_genus_absolute_sum_bounds (ny N) (B N) (HL N) (g N) (n N) (Bn N) (o N) (M N)
    have Q:‖Z N‖≤(actualActiveOrbitCard N k (τ N) (Y N):ℝ)*W N:=
      (actual_all_genus_full_signed_norm_le_absolute (ny N) (B N) (H N) (g N) (n N) (Bn N)).trans D
    have cp:0<(actualActiveOrbitCard N k (τ N) (Y N):ℝ):=by
      by_contra npos
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt npos) (Wpos N).le)) (pos.trans_le Q)
    have A:=Real.log_le_log pos Q
    rw [Real.log_mul cp.ne' (Wpos N).ne'] at A
    have V:Real.log (actualActiveOrbitCard N k (τ N) (Y N):ℝ)≤
        Real.log (↑(max 1 (actualActiveOrbitCard N k (τ N) (Y N))):ℝ):=
      Real.log_le_log cp (by exact_mod_cast le_max_right 1 (actualActiveOrbitCard N k (τ N) (Y N)))
    apply div_le_div_of_nonneg_right _ (by unfold physicalExtensiveScale;positivity)
    change Real.log ‖Z N‖-Real.log (W N)≤_
    linarith

#print axioms actual_fixed_sector_signed_lower_bound
#print axioms active_orbit_card_exponential_gap_product_tends_zero
#print axioms actual_signed_pressure_matches_positive_fixed_maximum_under_free_gap
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape

