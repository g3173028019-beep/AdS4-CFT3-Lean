import AdS4CFT3.TwistedABJMActualFlavorReflectionFullIndex
import AdS4CFT3.TwistedABJMActualSignedPressureRemainingConditions
/-! # Exact pressure and competing-weight statistic transport

Joint flavor/flux/holonomy reflection multiplies each original
physical active orbital weight by a single sign. Thus every
finite modulus statistic (including tail masses, support
counts above a chosen pressure threshold, and total absolute
sum) is preserved. The selected maximal modulus is
transported to a genuine maximal modulus at the target.
The full signed norm is preserved. Phase deficit measured
relative to the positive real axis is not necessarily fixed:
a negative sign sends D to 2A−D, and the coherence ratio is
still unchanged when A>0. These finite statements transfer
any established large-N pressure/phase-loss estimate between
reflected physical families, without assuming such estimates
or nonempty support at every rank. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{Y H:Flavors}{τ c:ℂ}

theorem half_turn_general_flux_phase_norm(N:ℕ)(n:Fin 4→ℤ):
    ‖halfTurnGeneralFluxPhase N n‖=1:=by
  simp [halfTurnGeneralFluxPhase,norm_zpow,norm_pow]

theorem half_turn_general_flux_phase_square(N:ℕ)(n:Fin 4→ℤ):
    (halfTurnGeneralFluxPhase N n)^2=1:=by
  unfold halfTurnGeneralFluxPhase
  rw [←zpow_natCast,←zpow_mul]
  change ((-1:ℂ)^(N*N))^((n 0+n 1)*2)=1
  rw [mul_comm (n 0+n 1) (2:ℤ),zpow_mul]
  have E:((-1:ℂ)^(N*N))^(2:ℤ)=1:=by
    rw [show ((-1:ℂ)^(N*N))^(2:ℤ)=((-1:ℂ)^(N*N))^2 by norm_num,
      ←pow_mul,Nat.mul_comm,pow_mul,neg_one_sq,one_pow]
  rw [E,one_zpow]

theorem half_turn_general_flux_phase_sign(N:ℕ)(n:Fin 4→ℤ):
    halfTurnGeneralFluxPhase N n=1∨halfTurnGeneralFluxPhase N n= -1:=
  sq_eq_one_iff.mp (half_turn_general_flux_phase_square N n)

theorem joint_half_turn_orbit_modulus (ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (o:Quotient (activeWeylSetoid N k τ Y)):
    ‖physicalWeylOrbitalWeight g (halfTurnFluxReflection n) (half_turn_flux_reflection_balanced Bn)
      (half_turn_flavor_reflection_nonzero ny) (half_turn_flavor_reflection_balanced B) (halfTurnHalfLiftReflection H)
      (jointHalfTurnOrbitEquiv ny nc nt C o)‖=
      ‖physicalWeylOrbitalWeight g n Bn ny B H o‖:=by
  rw [joint_half_turn_orbit_weight ny B L nc nt C g n Bn,norm_mul,half_turn_general_flux_phase_norm,one_mul]

def actualAllGenusModulusStatistic(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (N k:ℕ)(τ:ℂ)(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors)(f:ℝ→ℝ):ℝ:=
  letI:Fintype (Quotient (activeWeylSetoid N k τ Y)):=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  ∑o:Quotient (activeWeylSetoid N k τ Y),f ‖physicalWeylOrbitalWeight g n Bn ny B H o‖

theorem joint_half_turn_modulus_statistic (ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)(nt:τ≠0)(hk:0<k)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))(f:ℝ→ℝ):
    actualAllGenusModulusStatistic g (halfTurnFluxReflection n) (half_turn_flux_reflection_balanced Bn) N k
      (halfTurnHolonomy k τ) (half_turn_flavor_reflection_nonzero ny) (half_turn_flavor_reflection_balanced B)
      (halfTurnHalfLiftReflection H) f=actualAllGenusModulusStatistic g n Bn N k τ ny B H f:=by
  obtain ⟨c,nc,C⟩:=half_turn_paired_compensation_exists hk nt
  let Y':=halfTurnFlavorReflection Y
  let τ':=halfTurnHolonomy k τ
  let ny':=half_turn_flavor_reflection_nonzero ny
  let B':=half_turn_flavor_reflection_balanced B
  let H':=halfTurnHalfLiftReflection H
  let n':=halfTurnFluxReflection n
  let Bn':=half_turn_flux_reflection_balanced Bn
  let X:=Quotient (activeWeylSetoid N k τ Y)
  let X':=Quotient (activeWeylSetoid N k τ' Y')
  letI:Fintype X:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  letI:Fintype X':=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ' ny' B')
  let w:X→ℂ:=physicalWeylOrbitalWeight g n Bn ny B H
  let w':X'→ℂ:=physicalWeylOrbitalWeight g n' Bn' ny' B' H'
  let e:X≃X':=jointHalfTurnOrbitEquiv ny nc nt C
  unfold actualAllGenusModulusStatistic
  change (∑o:X',f ‖w' o‖)=∑o:X,f ‖w o‖
  calc
    _=∑o:X,f ‖w' (e o)‖:=(Equiv.sum_comp e (fun q=>f ‖w' q‖)).symm
    _=_:=by
      apply sum_congr rfl
      intro o _
      exact congrArg f (joint_half_turn_orbit_modulus ny B L nc nt C g n Bn o)

theorem joint_half_turn_absolute_budget (ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)(nt:τ≠0)(hk:0<k)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    actualAllGenusAbsoluteSum g (halfTurnFluxReflection n) (half_turn_flux_reflection_balanced Bn) N k
      (halfTurnHolonomy k τ) (half_turn_flavor_reflection_nonzero ny) (half_turn_flavor_reflection_balanced B)
      (halfTurnHalfLiftReflection H)=actualAllGenusAbsoluteSum g n Bn N k τ ny B H:=
  joint_half_turn_modulus_statistic ny B L nt hk g n Bn id

theorem joint_half_turn_signed_modulus (ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)(nt:τ≠0)(hk:0<k)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    ‖originalActiveAllGenusIndex g (halfTurnFluxReflection n) (half_turn_flux_reflection_balanced Bn) N k
      (halfTurnHolonomy k τ) (half_turn_flavor_reflection_nonzero ny) (half_turn_flavor_reflection_balanced B)
      (halfTurnHalfLiftReflection H)‖=‖originalActiveAllGenusIndex g n Bn N k τ ny B H‖:=by
  rw [joint_half_turn_full_index_covariance ny B L nt hk g n Bn,norm_mul,half_turn_general_flux_phase_norm,one_mul]

theorem joint_half_turn_maximal_competitor_transport
    (ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)(nc:c≠0)(nt:τ≠0)(C:c^k=τ⁻¹)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (o:Quotient (activeWeylSetoid N k τ Y))
    (M:∀q:Quotient (activeWeylSetoid N k τ Y),‖physicalWeylOrbitalWeight g n Bn ny B H q‖≤
      ‖physicalWeylOrbitalWeight g n Bn ny B H o‖):
    let e:=jointHalfTurnOrbitEquiv (N:=N) ny nc nt C
    let w':Quotient (activeWeylSetoid N k (halfTurnHolonomy k τ) (halfTurnFlavorReflection Y))→ℂ:=
      physicalWeylOrbitalWeight g (halfTurnFluxReflection n) (half_turn_flux_reflection_balanced Bn)
        (half_turn_flavor_reflection_nonzero ny) (half_turn_flavor_reflection_balanced B) (halfTurnHalfLiftReflection H)
    (∀q,‖w' q‖≤‖w' (e o)‖)∧‖w' (e o)‖=‖physicalWeylOrbitalWeight g n Bn ny B H o‖:=by
  dsimp only
  let e:=jointHalfTurnOrbitEquiv (N:=N) ny nc nt C
  refine ⟨?_,joint_half_turn_orbit_modulus ny B L nc nt C g n Bn o⟩
  intro q
  have E:e (e.symm q)=q:=e.apply_symm_apply q
  rw [←E,joint_half_turn_orbit_modulus ny B L nc nt C g n Bn,joint_half_turn_orbit_modulus ny B L nc nt C g n Bn]
  exact M (e.symm q)

theorem joint_half_turn_phase_deficit (ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)(nt:τ≠0)(hk:0<k)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    let A:=actualAllGenusAbsoluteSum g n Bn N k τ ny B H
    let D:=actualAllGenusPhaseDeficit g n Bn N k τ ny B H
    let D':=actualAllGenusPhaseDeficit g (halfTurnFluxReflection n) (half_turn_flux_reflection_balanced Bn) N k
      (halfTurnHolonomy k τ) (half_turn_flavor_reflection_nonzero ny) (half_turn_flavor_reflection_balanced B)
      (halfTurnHalfLiftReflection H)
    (halfTurnGeneralFluxPhase N n=1∧D'=D)∨(halfTurnGeneralFluxPhase N n= -1∧D'=2*A-D):=by
  dsimp only
  have S:=joint_half_turn_full_index_covariance (N:=N) ny B L nt hk g n Bn
  have A:=joint_half_turn_absolute_budget (N:=N) ny B L nt hk g n Bn
  have E:=actual_all_genus_phase_deficit_identity_re g n Bn N k τ ny B H
  have F:=actual_all_genus_phase_deficit_identity_re g (halfTurnFluxReflection n)
    (half_turn_flux_reflection_balanced Bn) N k (halfTurnHolonomy k τ)
    (half_turn_flavor_reflection_nonzero ny) (half_turn_flavor_reflection_balanced B) (halfTurnHalfLiftReflection H)
  rw [A,S] at F
  obtain P|P:=half_turn_general_flux_phase_sign N n
  · left
    rw [P,one_mul] at F
    exact ⟨P,by linarith⟩
  · right
    rw [P,neg_one_mul,Complex.neg_re] at F
    exact ⟨P,by linarith⟩

theorem joint_half_turn_coherence_ratio (ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)(nt:τ≠0)(hk:0<k)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (Pos:0<actualAllGenusAbsoluteSum g n Bn N k τ ny B H):
    actualAllGenusCoherenceRatio g (halfTurnFluxReflection n) (half_turn_flux_reflection_balanced Bn) N k
      (halfTurnHolonomy k τ) (half_turn_flavor_reflection_nonzero ny) (half_turn_flavor_reflection_balanced B)
      (halfTurnHalfLiftReflection H)=actualAllGenusCoherenceRatio g n Bn N k τ ny B H:=by
  unfold actualAllGenusCoherenceRatio
  rw [joint_half_turn_absolute_budget ny B L nt hk g n Bn]
  obtain ⟨_,D⟩|⟨_,D⟩:=joint_half_turn_phase_deficit (N:=N) ny B L nt hk g n Bn
  · rw [D]
  · rw [D]
    let A:=actualAllGenusAbsoluteSum g n Bn N k τ ny B H
    let D:=actualAllGenusPhaseDeficit g n Bn N k τ ny B H
    change |1-(2*A-D)/A|=|1-D/A|
    have E:1-(2*A-D)/A= -(1-D/A):=by
      have na:A≠0:=Pos.ne'
      rw [sub_div,mul_div_assoc,div_self na,mul_one]
      ring
    rw [E,abs_neg]

#print axioms joint_half_turn_modulus_statistic
#print axioms joint_half_turn_maximal_competitor_transport
#print axioms joint_half_turn_phase_deficit
#print axioms joint_half_turn_coherence_ratio
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
