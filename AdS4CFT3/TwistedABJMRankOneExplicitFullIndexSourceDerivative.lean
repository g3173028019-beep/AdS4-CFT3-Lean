import AdS4CFT3.TwistedABJMRankOneActualJointIndexResponse
import AdS4CFT3.TwistedABJMRankOneExactSourceLogRate
/-! # Explicit complete finite abelian joint-source index derivative

The verified local saturated rank-one enumeration plus
exact ratio-fiber labels gives the full derivative formula
   dZ = k Σ_{r^k=τ⁻¹,regular} W(r) · ℓ(r)
for balanced integral flux at arbitrary genus, actual
physical chemical lift and arbitrary balanced chemical log
source h and topological log source u. The factor k is the
actual center-fiber multiplicity; the physical gauge log
rate is zero, and ℓ(r) is the explicit four-flavor
Ramond ratio response verified in the previous module.
The argument counts every root and retains the signed
complex orbital weight. The generic principal finite-order
τ theorem supplies the saturation condition. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {k:ℕ}{τ:ℂ}{Y H:Flavors}

theorem rank_one_exact_full_physical_joint_source_derivative
    (hk:0<k)(nt:τ≠0)(ny:∀a,Y a≠0)(B:balanced Y)(L:PhysicalHalfLift Y H)
    (C:Nat.card (ActiveOriginalPoint 1 k τ Y)=k^2)
    (h:Flavors)(HB:∑a:Fin 4,h a=0)(u:ℂ)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    HasDerivAt (rankOnePhysicalJointSourceIndex g n Bn k τ ny B H h HB u)
      ((k:ℂ)*∑r:↥(rankOneRegularRatioFinset k τ Y),
        rankOneRatioOrbitalWeight g n k H r.val*rankOnePhysicalOrbitalLogRate g n k Y r.val h u) 0:=by
  let A:=ActiveOriginalPoint 1 k τ Y
  letI:Fintype A:=@Fintype.ofFinite _ (rankOneActiveOriginalFinite ny B)
  let e:=rankOneActualLabelsEquivActiveOriginal hk nt ny
  have E:=rank_one_saturated_full_physical_joint_source_response hk nt ny B L C h HB u g n Bn
  apply E.congr_deriv
  change (∑a:A,rootRepresentativeWeight g n k τ Y H a.val*
        actualAllGenusOrbitalLogRate g n k Y H a.val (actualChemicalHolonomyDrift a.property h u) h)=_
  rw [←Equiv.sum_comp e (fun a:A=>rootRepresentativeWeight g n k τ Y H a.val*
    actualAllGenusOrbitalLogRate g n k Y H a.val (actualChemicalHolonomyDrift a.property h u) h)]
  have T(q:RankOneActualLabel k τ Y):rootRepresentativeWeight g n k τ Y H (e q).val*
      actualAllGenusOrbitalLogRate g n k Y H (e q).val (actualChemicalHolonomyDrift (e q).property h u) h=
      rankOneRatioOrbitalWeight g n k H q.1.val*rankOnePhysicalOrbitalLogRate g n k Y q.1.val h u:=by
    rw [rank_one_actual_orbital_log_rate_closed hk ny B L (e q).property h HB u]
    obtain ⟨_,nx,_,_,_⟩:=rank_one_label_nonzero hk nt ny q
    have R:upperTuple (e q).val 0/lowerTuple (e q).val 0=q.1.val:=by
      change q.2.val*q.1.val/q.2.val=q.1.val
      field_simp [nx]
    rw [R]
    exact congrArg (fun a:ℂ=>a*rankOnePhysicalOrbitalLogRate g n k Y q.1.val h u)
      (rank_one_label_weight_is_ratio hk nt ny g n Bn H q)
  simp_rw [T]
  rw [Fintype.sum_sigma (fun q:RankOneActualLabel k τ Y=>
    rankOneRatioOrbitalWeight g n k H q.1.val*rankOnePhysicalOrbitalLogRate g n k Y q.1.val h u)]
  have F(r:↥(rankOneRegularRatioFinset k τ Y)):
      (∑q:↥(rankOneCenterLiftFinset k Y r.val),
        rankOneRatioOrbitalWeight g n k H r.val*rankOnePhysicalOrbitalLogRate g n k Y r.val h u)=
      (k:ℂ)*(rankOneRatioOrbitalWeight g n k H r.val*rankOnePhysicalOrbitalLogRate g n k Y r.val h u):=by
    rw [sum_const,card_univ,Fintype.card_coe,
      rank_one_center_fibre_cardinality hk ny ((rank_one_regular_ratio_mem_iff hk nt Y r.val).mp r.property).1,
      nsmul_eq_mul]
  simp_rw [F]
  rw [mul_sum]

theorem rank_one_generic_principal_exact_joint_source_derivative
    {θ:Angles}(P:principalAngles θ)(I:integerIndependent θ){d:ℕ}
    (hk:0<k)(hd:0<d)(T:τ^d=1)
    (h:Flavors)(HB:∑a:Fin 4,h a=0)(u:ℂ)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    let Y:=phaseFugacity θ
    let H:=principalHalfFugacity θ
    let ny:=phaseFugacity_nonzero θ
    let B:=phaseFugacity_balanced P
    HasDerivAt (rankOnePhysicalJointSourceIndex g n Bn k τ ny B H h HB u)
      ((k:ℂ)*∑r:↥(rankOneRegularRatioFinset k τ Y),
        rankOneRatioOrbitalWeight g n k H r.val*rankOnePhysicalOrbitalLogRate g n k Y r.val h u) 0:=by
  have nt:τ≠0:=by intro E;rw [E,zero_pow hd.ne'] at T;exact zero_ne_one T
  exact rank_one_exact_full_physical_joint_source_derivative hk nt (phaseFugacity_nonzero θ)
    (phaseFugacity_balanced P) (principal_half_fugacity_valid P)
    (rank_one_generic_principal_original_count P I hk hd T) h HB u g n Bn

#print axioms rank_one_exact_full_physical_joint_source_derivative
#print axioms rank_one_generic_principal_exact_joint_source_derivative
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
