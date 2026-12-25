import AdS4CFT3.TwistedABJMActualAllGenusAbsolutePressureGap
/-! # Exact remaining phase and competing-orbit requirements for a signed large-N limit

At unit τ the actual complete active index is real and
equals A−D, where A is its absolute orbital budget and
D is its nonnegative phase deficit. Wherever A>0 and
D/A≠1,
  log |Z| = log A + log |1−D/A|.
The universal support entropy makes log A−log M
subleading, M the maximal orbital modulus.

The exact physical signed pressure therefore differs
from the maximal-modulus pressure at leading N^{3/2}
order only through this explicit coherence ratio.
A separate comparison of the maximal modulus to one
selected genuine microscopic saddle is still required.
Both conditions are retained below, rather than
assuming either is automatic from a formalized
single-orbit coefficient. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Filter Finset

def actualAllGenusCoherenceRatio(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (N k:ℕ)(τ:ℂ){Y:Flavors}(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors):ℝ:=
  |1-actualAllGenusPhaseDeficit g n Bn N k τ ny B H/
    actualAllGenusAbsoluteSum g n Bn N k τ ny B H|

theorem actual_signed_norm_is_absolute_times_coherence
    {N k:ℕ}(hk:0<k){τ:ℂ}(T:‖τ‖=1){Y H:Flavors}
    (U:∀a,‖Y a‖=1)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (Apos:0<actualAllGenusAbsoluteSum g n Bn N k τ (unit_chemical_ne_zero U) B H):
    ‖originalActiveAllGenusIndex g n Bn N k τ (unit_chemical_ne_zero U) B H‖=
      actualAllGenusAbsoluteSum g n Bn N k τ (unit_chemical_ne_zero U) B H*
      actualAllGenusCoherenceRatio g n Bn N k τ (unit_chemical_ne_zero U) B H:=by
  let A:=actualAllGenusAbsoluteSum g n Bn N k τ (unit_chemical_ne_zero U) B H
  let D:=actualAllGenusPhaseDeficit g n Bn N k τ (unit_chemical_ne_zero U) B H
  change ‖originalActiveAllGenusIndex g n Bn N k τ (unit_chemical_ne_zero U) B H‖=A*|1-D/A|
  rw [actual_all_genus_signed_phase_deficit_identity hk T U B L g n Bn]
  simp only [Complex.norm_real,Real.norm_eq_abs]
  change |A-D|=A*|1-D/A|
  have ap:0<A:=Apos
  have E:A-D=A*(1-D/A):=by field_simp [ap.ne'] <;> ring
  rw [E,abs_mul,abs_of_pos Apos]

theorem actual_signed_log_pressure_decomposition
    {N k:ℕ}(hk:0<k){τ:ℂ}(T:‖τ‖=1){Y H:Flavors}
    (U:∀a,‖Y a‖=1)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (Apos:0<actualAllGenusAbsoluteSum g n Bn N k τ (unit_chemical_ne_zero U) B H)
    (Cpos:0<actualAllGenusCoherenceRatio g n Bn N k τ (unit_chemical_ne_zero U) B H):
    Real.log ‖originalActiveAllGenusIndex g n Bn N k τ (unit_chemical_ne_zero U) B H‖=
      Real.log (actualAllGenusAbsoluteSum g n Bn N k τ (unit_chemical_ne_zero U) B H)+
      Real.log (actualAllGenusCoherenceRatio g n Bn N k τ (unit_chemical_ne_zero U) B H):=by
  rw [actual_signed_norm_is_absolute_times_coherence hk T U B L g n Bn Apos,
    Real.log_mul Apos.ne' Cpos.ne']

theorem actual_coherence_ratio_le_one
    {N k:ℕ}(hk:0<k){τ:ℂ}(T:‖τ‖=1){Y H:Flavors}
    (U:∀a,‖Y a‖=1)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (Apos:0<actualAllGenusAbsoluteSum g n Bn N k τ (unit_chemical_ne_zero U) B H):
    actualAllGenusCoherenceRatio g n Bn N k τ (unit_chemical_ne_zero U) B H≤1:=by
  have E:=actual_all_genus_full_signed_norm_le_absolute (unit_chemical_ne_zero U) B H g n Bn (N:=N) (k:=k) (τ:=τ)
  rw [actual_signed_norm_is_absolute_times_coherence hk T U B L g n Bn Apos] at E
  apply le_of_mul_le_mul_left _ Apos
  simpa only [mul_one] using E

def physicalExtensiveScale(N:ℕ):ℝ:=(N:ℝ)*Real.sqrt N

theorem actual_signed_index_matches_maximum_if_coherence_subleading
    (k:ℕ)(hk:0<k)(τ:ℕ→ℂ)(Y H:ℕ→Flavors)(T:∀N,‖τ N‖=1)
    (U:∀N a,‖Y N a‖=1)(B:∀N,balanced (Y N))(L:∀N,PhysicalHalfLift (Y N) (H N))
    (g:ℕ→ℕ)(n:ℕ→Fin 4→ℤ)(Bn:∀N,∑a:Fin 4,n N a=2*(1-(g N:ℤ)))
    (o:∀N,Quotient (activeWeylSetoid N k (τ N) (Y N)))
    (M:∀(N:ℕ)(q:Quotient (activeWeylSetoid N k (τ N) (Y N))),‖physicalWeylOrbitalWeight (g N) (n N) (Bn N) (unit_chemical_ne_zero (U N)) (B N) (H N) q‖≤
      ‖physicalWeylOrbitalWeight (g N) (n N) (Bn N) (unit_chemical_ne_zero (U N)) (B N) (H N) (o N)‖)
    (Cpos:∀ᶠN in atTop,0<actualAllGenusCoherenceRatio (g N) (n N) (Bn N) N k (τ N)
      (unit_chemical_ne_zero (U N)) (B N) (H N))
    (Coherence:Tendsto (fun N:ℕ=>Real.log (actualAllGenusCoherenceRatio (g N) (n N) (Bn N) N k (τ N)
      (unit_chemical_ne_zero (U N)) (B N) (H N))/physicalExtensiveScale N) atTop (𝓝 0)):
    Tendsto (fun N:ℕ=>(Real.log ‖originalActiveAllGenusIndex (g N) (n N) (Bn N) N k (τ N)
        (unit_chemical_ne_zero (U N)) (B N) (H N)‖-
      Real.log ‖physicalWeylOrbitalWeight (g N) (n N) (Bn N) (unit_chemical_ne_zero (U N)) (B N) (H N) (o N)‖)/
      physicalExtensiveScale N) atTop (𝓝 0):=by
  let ny(N:ℕ):∀a,Y N a≠0:=unit_chemical_ne_zero (U N)
  have Gap:=actual_all_genus_absolute_pressure_gap_negligible k τ Y H ny B L g n Bn o M
  have C:=Gap.add Coherence
  rw [add_zero] at C
  apply C.congr'
  filter_upwards [Cpos] with N nc
  have D:=actual_all_genus_absolute_sum_bounds (ny N) (B N) (L N) (g N) (n N) (Bn N) (o N) (M N)
  have ap:=lt_of_lt_of_le D.1 D.2.1
  have E:=actual_signed_log_pressure_decomposition hk (T N) (U N) (B N) (L N) (g N) (n N) (Bn N) ap nc
  simp only [Pi.add_apply,physicalExtensiveScale] at *
  rw [E,←add_div]
  ring

theorem actual_signed_index_matches_selected_if_competition_and_coherence_subleading
    (k:ℕ)(hk:0<k)(τ:ℕ→ℂ)(Y H:ℕ→Flavors)(T:∀N,‖τ N‖=1)
    (U:∀N a,‖Y N a‖=1)(B:∀N,balanced (Y N))(L:∀N,PhysicalHalfLift (Y N) (H N))
    (g:ℕ→ℕ)(n:ℕ→Fin 4→ℤ)(Bn:∀N,∑a:Fin 4,n N a=2*(1-(g N:ℤ)))
    (o s:∀N,Quotient (activeWeylSetoid N k (τ N) (Y N)))
    (M:∀(N:ℕ)(q:Quotient (activeWeylSetoid N k (τ N) (Y N))),‖physicalWeylOrbitalWeight (g N) (n N) (Bn N) (unit_chemical_ne_zero (U N)) (B N) (H N) q‖≤
      ‖physicalWeylOrbitalWeight (g N) (n N) (Bn N) (unit_chemical_ne_zero (U N)) (B N) (H N) (o N)‖)
    (Cpos:∀ᶠN in atTop,0<actualAllGenusCoherenceRatio (g N) (n N) (Bn N) N k (τ N)
      (unit_chemical_ne_zero (U N)) (B N) (H N))
    (Coherence:Tendsto (fun N:ℕ=>Real.log (actualAllGenusCoherenceRatio (g N) (n N) (Bn N) N k (τ N)
      (unit_chemical_ne_zero (U N)) (B N) (H N))/physicalExtensiveScale N) atTop (𝓝 0))
    (Competition:Tendsto (fun N:ℕ=>(Real.log ‖physicalWeylOrbitalWeight (g N) (n N) (Bn N)
        (unit_chemical_ne_zero (U N)) (B N) (H N) (o N)‖-
      Real.log ‖physicalWeylOrbitalWeight (g N) (n N) (Bn N)
        (unit_chemical_ne_zero (U N)) (B N) (H N) (s N)‖)/physicalExtensiveScale N) atTop (𝓝 0))
    (S:ℝ)
    (Selected:Tendsto (fun N:ℕ=>Real.log ‖physicalWeylOrbitalWeight (g N) (n N) (Bn N)
      (unit_chemical_ne_zero (U N)) (B N) (H N) (s N)‖/physicalExtensiveScale N) atTop (𝓝 S)):
    Tendsto (fun N:ℕ=>Real.log ‖originalActiveAllGenusIndex (g N) (n N) (Bn N) N k (τ N)
      (unit_chemical_ne_zero (U N)) (B N) (H N)‖/physicalExtensiveScale N) atTop (𝓝 S):=by
  have G:=actual_signed_index_matches_maximum_if_coherence_subleading k hk τ Y H T U B L g n Bn o M Cpos Coherence
  have E:=(G.add Competition).add Selected
  simp only [zero_add] at E
  apply E.congr'
  exact .of_forall (fun N=>by simp only [Pi.add_apply,←add_div];ring)

#print axioms actual_signed_log_pressure_decomposition
#print axioms actual_signed_index_matches_maximum_if_coherence_subleading
#print axioms actual_signed_index_matches_selected_if_competition_and_coherence_subleading
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
