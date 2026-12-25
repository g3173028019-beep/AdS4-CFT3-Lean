import AdS4CFT3.TwistedABJMActualAllGenusSupportEntropy
import AdS4CFT3.TwistedABJMFullAllGenusRealPhaseDeficit
/-! # Exact all-genus maximal-modulus absolute pressure equivalence

For the original physical active Bethe weights, each
active orbit has a nonzero signed weight. If its maximal
modulus is M and the sum of all moduli is A, the exact
finite-rank inequality is
       0 ≤ log A − log M ≤ log V_N .
The explicit polynomial-degree count makes this gap
o(N^{3/2}) uniformly at fixed k, even for arbitrary
rank-dependent balanced integral flux and genus.

The complete signed index satisfies only the upper
bound |Z|≤A here. Its antiunitary phase deficit is
an independent exact correction on unit τ, and no
strict dominance or vanishing cancellation loss
is inferred from the entropy estimate. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

theorem original_active_all_genus_orbital_weight_nonzero(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (o:Quotient (activeWeylSetoid N k τ Y)):
    physicalWeylOrbitalWeight g n Bn ny B H o≠0:=by
  refine Quotient.inductionOn o ?_
  intro z
  exact actual_active_integer_flux_weight_nonzero g n L z.property

theorem actual_all_genus_absolute_sum_bounds(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (o:Quotient (activeWeylSetoid N k τ Y))
    (M:∀q:Quotient (activeWeylSetoid N k τ Y),‖physicalWeylOrbitalWeight g n Bn ny B H q‖≤‖physicalWeylOrbitalWeight g n Bn ny B H o‖):
    0<‖physicalWeylOrbitalWeight g n Bn ny B H o‖∧
    ‖physicalWeylOrbitalWeight g n Bn ny B H o‖≤actualAllGenusAbsoluteSum g n Bn N k τ ny B H∧
    actualAllGenusAbsoluteSum g n Bn N k τ ny B H≤
      (actualActiveOrbitCard N k τ Y:ℝ)*‖physicalWeylOrbitalWeight g n Bn ny B H o‖:=by
  have pos:=norm_pos_iff.mpr (original_active_all_genus_orbital_weight_nonzero ny B L g n Bn o)
  refine ⟨pos,?_,?_⟩
  · unfold actualAllGenusAbsoluteSum
    letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
    exact single_le_sum (fun q _=>norm_nonneg _) (mem_univ o)
  · unfold actualAllGenusAbsoluteSum actualActiveOrbitCard
    letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
    calc
      _≤∑_q:Quotient (activeWeylSetoid N k τ Y),‖physicalWeylOrbitalWeight g n Bn ny B H o‖:=
        sum_le_sum (fun q _=>M q)
      _=_:=by rw [sum_const,card_univ,Nat.card_eq_fintype_card,nsmul_eq_mul]

theorem actual_all_genus_absolute_pressure_gap_bound(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (o:Quotient (activeWeylSetoid N k τ Y))
    (M:∀q:Quotient (activeWeylSetoid N k τ Y),‖physicalWeylOrbitalWeight g n Bn ny B H q‖≤‖physicalWeylOrbitalWeight g n Bn ny B H o‖):
    0≤Real.log (actualAllGenusAbsoluteSum g n Bn N k τ ny B H)-
         Real.log ‖physicalWeylOrbitalWeight g n Bn ny B H o‖∧
    Real.log (actualAllGenusAbsoluteSum g n Bn N k τ ny B H)-
         Real.log ‖physicalWeylOrbitalWeight g n Bn ny B H o‖≤Real.log (actualActiveOrbitCard N k τ Y:ℝ):=by
  obtain ⟨mp,A,D⟩:=actual_all_genus_absolute_sum_bounds ny B L g n Bn o M
  have ap:=lt_of_lt_of_le mp A
  have cp:0<(actualActiveOrbitCard N k τ Y:ℝ):=by
    by_contra Hc
    have Hc':(actualActiveOrbitCard N k τ Y:ℝ)≤0:=le_of_not_gt Hc
    nlinarith [mul_nonpos_of_nonpos_of_nonneg Hc' (le_of_lt mp)]
  have E:=Real.log_le_log ap D
  rw [Real.log_mul cp.ne' mp.ne'] at E
  exact ⟨sub_nonneg.mpr (Real.log_le_log mp A),by linarith⟩

theorem actual_all_genus_full_signed_norm_le_absolute(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    ‖originalActiveAllGenusIndex g n Bn N k τ ny B H‖≤actualAllGenusAbsoluteSum g n Bn N k τ ny B H:=by
  unfold originalActiveAllGenusIndex actualAllGenusAbsoluteSum
  letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  exact norm_sum_le _ _

theorem actual_all_genus_absolute_pressure_gap_negligible(k:ℕ)(τ:ℕ→ℂ)(Y H:ℕ→Flavors)
    (ny:∀N a,Y N a≠0)(B:∀N,balanced (Y N))(L:∀N,PhysicalHalfLift (Y N) (H N))
    (g:ℕ→ℕ)(n:ℕ→Fin 4→ℤ)(Bn:∀N,∑a:Fin 4,n N a=2*(1-(g N:ℤ)))
    (o:∀N,Quotient (activeWeylSetoid N k (τ N) (Y N)))
    (M:∀(N:ℕ)(q:Quotient (activeWeylSetoid N k (τ N) (Y N))),‖physicalWeylOrbitalWeight (g N) (n N) (Bn N) (ny N) (B N) (H N) q‖≤
      ‖physicalWeylOrbitalWeight (g N) (n N) (Bn N) (ny N) (B N) (H N) (o N)‖):
    Tendsto (fun N:ℕ=>(Real.log (actualAllGenusAbsoluteSum (g N) (n N) (Bn N) N k (τ N) (ny N) (B N) (H N))-
      Real.log ‖physicalWeylOrbitalWeight (g N) (n N) (Bn N) (ny N) (B N) (H N) (o N)‖)/
      ((N:ℝ)*Real.sqrt N)) atTop (𝓝 0):=by
  apply squeeze_zero' _ _ (actual_all_genus_active_entropy_subleading k τ Y ny B)
  · exact .of_forall (fun N=>div_nonneg
      (actual_all_genus_absolute_pressure_gap_bound (ny N) (B N) (L N) (g N) (n N) (Bn N) (o N) (M N)).1
      (by positivity))
  · apply Filter.Eventually.of_forall
    intro N
    apply div_le_div_of_nonneg_right _ (by positivity)
    have E:Real.log (actualActiveOrbitCard N k (τ N) (Y N):ℝ)≤Real.log (↑(max 1 (actualActiveOrbitCard N k (τ N) (Y N))):ℝ):=by
      have cp:0<(actualActiveOrbitCard N k (τ N) (Y N):ℝ):=by
        unfold actualActiveOrbitCard
        letI:Fintype (Quotient (activeWeylSetoid N k (τ N) (Y N))):=
          @Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k (τ N) (ny N) (B N))
        rw [Nat.card_eq_fintype_card]
        exact_mod_cast (Fintype.card_pos_iff.mpr ⟨o N⟩)
      exact Real.log_le_log cp (by exact_mod_cast le_max_right 1 (actualActiveOrbitCard N k (τ N) (Y N)))
    exact (actual_all_genus_absolute_pressure_gap_bound (ny N) (B N) (L N) (g N) (n N) (Bn N) (o N) (M N)).2.trans E

#print axioms actual_all_genus_absolute_pressure_gap_bound
#print axioms actual_all_genus_absolute_pressure_gap_negligible
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
