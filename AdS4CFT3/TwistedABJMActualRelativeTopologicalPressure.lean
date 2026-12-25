import AdS4CFT3.TwistedABJMActualRelativeTopologicalFullIndex
import AdS4CFT3.TwistedABJMActualSignedPressureRemainingConditions
/-! # Exact transport of the true competing spectra and coherence loss

The actual spectrum of complex orbit weights is unchanged (not just its
maximum) by relative topological source absorption. Hence the true
absolute budget, per-orbit real-phase deficit, all-genus coherence factor,
and selected-vs-maximal competition inequality are invariant. In
particular for any rank-dependent nonzero τ_N one can transport the
original finite-rank absolute and signed pressure problems to τ=1,
with transformed physical flavors and matched half lifts. Unit τ and
unit chemical parameters stay unit under an appropriate unit kth-root
choice. This does not claim that competition or coherence loss is small. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {N k:ℕ}{τ c:ℂ}{Y H:Flavors}

theorem relative_topological_weight_statistic {A:Type*}[AddCommMonoid A]
    (nc:c≠0)(ny:∀a,Y a≠0)(B:balanced Y){t:ℂ}(nt:t≠0)(T:t^2=c)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(F:ℂ→A):
    let X:=Quotient (activeWeylSetoid N k τ Y)
    let X':=Quotient (activeWeylSetoid N k (relativeTopologicalHolonomy k c τ) (relativeTopologicalFlavor c Y))
    letI:Fintype X:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
    letI:Fintype X':=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k (relativeTopologicalHolonomy k c τ)
      (relative_topological_flavor_nonzero nc ny) (relative_topological_flavor_balanced nc B))
    (∑o:X',F (physicalWeylOrbitalWeight g n Bn (relative_topological_flavor_nonzero nc ny)
      (relative_topological_flavor_balanced nc B) (relativeTopologicalFlavor t H) o))=
    ∑o:X,F (physicalWeylOrbitalWeight g n Bn ny B H o):=by
  dsimp only
  let X:=Quotient (activeWeylSetoid N k τ Y)
  let X':=Quotient (activeWeylSetoid N k (relativeTopologicalHolonomy k c τ) (relativeTopologicalFlavor c Y))
  let ny':=relative_topological_flavor_nonzero nc ny
  let B':=relative_topological_flavor_balanced nc B
  letI:Fintype X:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  letI:Fintype X':=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k (relativeTopologicalHolonomy k c τ) ny' B')
  let w:X→ℂ:=physicalWeylOrbitalWeight g n Bn ny B H
  let w':X'→ℂ:=physicalWeylOrbitalWeight g n Bn ny' B' (relativeTopologicalFlavor t H)
  let e:X≃X':=relativeTopologicalOrbitEquiv nc ny
  change (∑o:X',F (w' o))=∑o:X,F (w o)
  calc
    _=∑o:X,F (w' (e o)):=(Equiv.sum_comp e (F∘w')).symm
    _=_:=by
      apply sum_congr rfl
      intro o _
      exact congrArg F (relative_topological_orbit_weight nc ny B nt T g n Bn o)

theorem relative_topological_absolute_budget(nc:c≠0)(ny:∀a,Y a≠0)(B:balanced Y){t:ℂ}(nt:t≠0)(T:t^2=c)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    actualAllGenusAbsoluteSum g n Bn N k (relativeTopologicalHolonomy k c τ)
      (relative_topological_flavor_nonzero nc ny) (relative_topological_flavor_balanced nc B)
      (relativeTopologicalFlavor t H)=actualAllGenusAbsoluteSum g n Bn N k τ ny B H:=
  relative_topological_weight_statistic nc ny B nt T g n Bn norm

theorem relative_topological_phase_deficit(nc:c≠0)(ny:∀a,Y a≠0)(B:balanced Y){t:ℂ}(nt:t≠0)(T:t^2=c)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    actualAllGenusPhaseDeficit g n Bn N k (relativeTopologicalHolonomy k c τ)
      (relative_topological_flavor_nonzero nc ny) (relative_topological_flavor_balanced nc B)
      (relativeTopologicalFlavor t H)=actualAllGenusPhaseDeficit g n Bn N k τ ny B H:=
  relative_topological_weight_statistic nc ny B nt T g n Bn (fun w=>‖w‖-w.re)

theorem relative_topological_coherence(nc:c≠0)(ny:∀a,Y a≠0)(B:balanced Y){t:ℂ}(nt:t≠0)(T:t^2=c)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    actualAllGenusCoherenceRatio g n Bn N k (relativeTopologicalHolonomy k c τ)
      (relative_topological_flavor_nonzero nc ny) (relative_topological_flavor_balanced nc B)
      (relativeTopologicalFlavor t H)=actualAllGenusCoherenceRatio g n Bn N k τ ny B H:=by
  unfold actualAllGenusCoherenceRatio
  rw [relative_topological_phase_deficit nc ny B nt T,relative_topological_absolute_budget nc ny B nt T]

theorem relative_topological_physical_maximizer_iff(nc:c≠0)(ny:∀a,Y a≠0)(B:balanced Y){t:ℂ}(nt:t≠0)(T:t^2=c)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (o:Quotient (activeWeylSetoid N k τ Y)):
    let e:=relativeTopologicalOrbitEquiv (N:=N) (k:=k) (τ:=τ) nc ny
    let w:=physicalWeylOrbitalWeight (N:=N) (k:=k) (τ:=τ) g n Bn ny B H
    let w':=physicalWeylOrbitalWeight (N:=N) (k:=k) (τ:=relativeTopologicalHolonomy k c τ) g n Bn
      (relative_topological_flavor_nonzero nc ny) (relative_topological_flavor_balanced nc B) (relativeTopologicalFlavor t H)
    (∀q,‖w' q‖≤‖w' (e o)‖)↔(∀q,‖w q‖≤‖w o‖):=by
  dsimp only
  let e:=relativeTopologicalOrbitEquiv (N:=N) (k:=k) (τ:=τ) nc ny
  constructor
  · intro M q
    simpa only [e,relative_topological_orbit_weight nc ny B nt T] using M (e q)
  · intro M q
    obtain ⟨r,rfl⟩:=e.surjective q
    simpa only [e,relative_topological_orbit_weight nc ny B nt T] using M r

theorem relative_topological_competition_gap(nc:c≠0)(ny:∀a,Y a≠0)(B:balanced Y){t:ℂ}(nt:t≠0)(T:t^2=c)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (o s:Quotient (activeWeylSetoid N k τ Y)):
    let e:=relativeTopologicalOrbitEquiv (N:=N) (k:=k) (τ:=τ) nc ny
    let w:=physicalWeylOrbitalWeight (N:=N) (k:=k) (τ:=τ) g n Bn ny B H
    let w':=physicalWeylOrbitalWeight (N:=N) (k:=k) (τ:=relativeTopologicalHolonomy k c τ) g n Bn
      (relative_topological_flavor_nonzero nc ny) (relative_topological_flavor_balanced nc B) (relativeTopologicalFlavor t H)
    Real.log ‖w' (e o)‖-Real.log ‖w' (e s)‖=Real.log ‖w o‖-Real.log ‖w s‖:=by
  dsimp only
  rw [relative_topological_orbit_weight nc ny B nt T,relative_topological_orbit_weight nc ny B nt T]

theorem relative_topological_compensation(hk:0<k)(ntau:τ≠0){σ:ℂ}(ns:σ≠0):
    ∃c:ℂ,c≠0∧relativeTopologicalHolonomy k c τ=σ:=by
  obtain ⟨c,C⟩:=IsAlgClosed.exists_pow_nat_eq (τ/σ) hk
  have nc:c≠0:=by
    intro E
    rw [E,zero_pow hk.ne'] at C
    exact div_ne_zero ntau ns C.symm
  exact ⟨c,nc,by unfold relativeTopologicalHolonomy;rw [C];field_simp [ntau,ns]⟩

theorem relative_topological_compensation_unit(hk:0<k)(T:‖τ‖=1){σ:ℂ}(S:‖σ‖=1):
    ∃c:ℂ,‖c‖=1∧relativeTopologicalHolonomy k c τ=σ:=by
  have ntau:τ≠0:=norm_ne_zero_iff.mp (by rw [T];exact one_ne_zero)
  have ns:σ≠0:=norm_ne_zero_iff.mp (by rw [S];exact one_ne_zero)
  obtain ⟨c,C⟩:=IsAlgClosed.exists_pow_nat_eq (τ/σ) hk
  have E:‖c‖^k=1:=by rw [←norm_pow,C,norm_div,T,S,div_one]
  have U:‖c‖=1:=by
    have Q:‖c‖^k=(1:ℝ)^k:=by simpa only [one_pow] using E
    exact (pow_left_inj₀ (norm_nonneg c) zero_le_one hk.ne').mp Q
  exact ⟨c,U,by unfold relativeTopologicalHolonomy;rw [C];field_simp [ntau,ns]⟩

theorem relative_topological_unit_flavor(U:∀a,‖Y a‖=1)(C:‖c‖=1):
    ∀a,‖relativeTopologicalFlavor c Y a‖=1:=by
  intro a
  fin_cases a <;>simp [norm_mul,norm_div,U,C]

#print axioms relative_topological_coherence
#print axioms relative_topological_physical_maximizer_iff
#print axioms relative_topological_compensation_unit
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
