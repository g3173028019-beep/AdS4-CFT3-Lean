import AdS4CFT3.TwistedABJMStarHandleNumeratorLimit
/-! # A singular branch with finite nonzero physical on-shell handle limit
The genus-three Jacobian and chiral measure have compensating pole
degrees. Our rank-two level-one collision has no regular occupation
at t=0, yet its *single genuine* orbital handle approaches 32/3.
This is an explicit obstruction to replacing a nearby full index by
the sum over only the regular occupations of the limiting reciprocal
surface. It does not assert a net full-sum discontinuity. -/
noncomputable section
open scoped Classical Matrix Topology
namespace AdS4CFT3.Twisted.CyclicSector.Star
open Finset Complex Filter Matrix
namespace CollisionData
variable {k:ℕ}(D:CollisionData k)

private theorem vector_nonzero_of_two_distinct (x:Fin 2→ℂ)(nx:∀i,x i≠0)(sep:x 0≠x 1):vectorWeyl x≠0:=by
  rw [physical_pair_weyl_vector]
  apply mul_ne_zero
  · intro e;exact sep.symm ((div_eq_one_iff_eq (nx 0)).mp (sub_eq_zero.mp e).symm)
  · intro e;exact sep ((div_eq_one_iff_eq (nx 1)).mp (sub_eq_zero.mp e).symm)

private theorem vector_continuous_at_pair {E:Type*}[TopologicalSpace E]{q:E}{f:E→Fin 2→ℂ}
    (H:ContinuousAt f q)(nz:∀i,f q i≠0):
    ContinuousAt (fun p=>vectorWeyl (f p)) q:=by
  have L(i:Fin 2):ContinuousAt (fun p=>f p i) q:=(continuous_apply i).continuousAt.comp H
  simp only [physical_pair_weyl_vector]
  exact ((continuousAt_const.sub ((L 1).div (L 0) (nz 0))).mul (continuousAt_const.sub ((L 0).div (L 1) (nz 1))))

theorem initial_weyl_nonzero:
    vectorWeyl (D.physicalLow (0,0))*vectorWeyl (D.physicalHigh (0,0))≠0:=by
  rw [D.actual_roots_at_origin.1,D.actual_roots_at_origin.2]
  apply mul_ne_zero
  · apply vector_nonzero_of_two_distinct
    · intro i;fin_cases i
      · exact div_ne_zero D.ny D.na
      · exact div_ne_zero D.ny D.nb
    · exact D.distinct_initial_roots.1
  · exact vector_nonzero_of_two_distinct _ (fun j=>by fin_cases j;exact D.ny;exact D.nz) D.distinct_initial_roots.2

theorem extended_handle_continuous:ContinuousAt D.extendedHandle (0,0):=by
  obtain ⟨J,C⟩:=D.scaled_handle_numerator_continuous
  have low:∀i:Fin 2,D.physicalLow (0,0) i≠0:=by
    rw [D.actual_roots_at_origin.1];intro i;fin_cases i
    · exact div_ne_zero D.ny D.na
    · exact div_ne_zero D.ny D.nb
  have high:∀j:Fin 2,D.physicalHigh (0,0) j≠0:=by
    rw [D.actual_roots_at_origin.2];intro j;fin_cases j
    · exact D.ny
    · exact D.nz
  have V:=vector_continuous_at_pair (f:=D.physicalLow) (q:=(0,0)) D.physical_coordinates_analytic.1.continuousAt low
  have U:=vector_continuous_at_pair (f:=D.physicalHigh) (q:=(0,0)) D.physical_coordinates_analytic.2.continuousAt high
  unfold extendedHandle
  exact ((J.pow 2).mul C).div ((V.mul U).pow 2) (pow_ne_zero _ D.initial_weyl_nonzero)

set_option maxHeartbeats 600000 in
theorem actual_orbital_handle_limit {G:ℂ→NormalSpace}(H:D.PhysicalResolvedGerm G):
    Tendsto (fun t=>handleElement k D.τ (pairedMass D.a D.b t)
      (D.physicalLow (t,G t)) (D.physicalHigh (t,G t)))
      (𝓝[≠] (0:ℂ)) (𝓝 (D.extendedHandle (0,0))):=by
  let P(t:ℂ):CollisionSpace:=(t,G t)
  have P0:P 0=(0,0):=by simp [P,H.1]
  have PA:AnalyticAt ℂ P 0:=analyticAt_id.prod H.2.1
  obtain ⟨cy,cz,nA,nB,rA,rB,sA,sB⟩:=D.all_coordinates_analytic
  have A:ContinuousAt (fun t=>D.nA (P t).2) 0:=(nA.comp_of_eq (g:=fun p:CollisionSpace=>D.nA p.2) (f:=P) PA P0).continuousAt
  have B:ContinuousAt (fun t=>D.nB (P t).2) 0:=(nB.comp_of_eq (g:=fun p:CollisionSpace=>D.nB p.2) (f:=P) PA P0).continuousAt
  have C:ContinuousAt (fun t=>D.rA (P t)) 0:=(rA.comp_of_eq (g:=D.rA) (f:=P) PA P0).continuousAt
  have E:ContinuousAt (fun t=>D.rB (P t)) 0:=(rB.comp_of_eq (g:=D.rB) (f:=P) PA P0).continuousAt
  have nz:∀ᶠt:ℂ in 𝓝 0,D.nA (P t).2≠0 ∧ D.nB (P t).2≠0 ∧ D.rA (P t)≠0 ∧ D.rB (P t)≠0:=by
    filter_upwards [A.eventually_ne (by simpa only [P0,nA_zero] using D.normalA),
      B.eventually_ne (by simpa only [P0,nB_zero] using D.normalB),
      C.eventually_ne (by simpa only [P0,rA_slice] using D.na),
      E.eventually_ne (by simpa only [P0,rB_slice] using D.nb)] with t a b c e
    exact ⟨a,b,c,e⟩
  have HV:ContinuousAt (fun t=>D.extendedHandle (P t)) 0:=D.extended_handle_continuous.comp_of_eq (g:=D.extendedHandle) (f:=P) PA.continuousAt P0
  have T:=HV.tendsto
  change Tendsto (fun t=>D.extendedHandle (P t)) (𝓝 0) (𝓝 (D.extendedHandle (P 0))) at T
  rw [P0] at T
  apply (T.mono_left nhdsWithin_le_nhds).congr'
  have punct:∀ᶠt:ℂ in 𝓝[≠] (0:ℂ),t≠0:=self_mem_nhdsWithin
  filter_upwards [punct,nz.filter_mono nhdsWithin_le_nhds,H.2.2] with t ht nn sol
  exact (D.exact_original_handle_on_resolved_puncture (P t) ht nn.1 nn.2.1 nn.2.2.1 nn.2.2.2 sol.1 sol.2.1).symm

end CollisionData

theorem exact_fixture_boundary_handle:
    finiteLevelOneCollision.extendedHandle (0,0)=(32:ℂ)/3:=by
  norm_num [CollisionData.extendedHandle,CollisionData.rescaledDet,CollisionData.rescaledChirals,
    normalScoreA,normalScoreB,firstChiralScale,secondChiralScale,actualScore,relativeChiral,resolvedA,resolvedB,
    CollisionData.nA,CollisionData.nB,CollisionData.sA,CollisionData.sB,CollisionData.rA,CollisionData.rB,
    CollisionData.cy,CollisionData.cz,CollisionData.physicalLow,CollisionData.physicalHigh,
    physical_pair_weyl_vector,finiteLevelOneCollision,Complex.exp_zero,expSlope_at_zero]

theorem actual_fixture_orbital_handle_survives:
    ∃G:ℂ→NormalSpace,finiteLevelOneCollision.PhysicalResolvedGerm G ∧
      Tendsto (fun t=>handleElement 1 1 (pairedMass 2 3 t)
        (finiteLevelOneCollision.physicalLow (t,G t)) (finiteLevelOneCollision.physicalHigh (t,G t)))
        (𝓝[≠](0:ℂ)) (𝓝 ((32:ℂ)/3)):=by
  obtain ⟨G,H⟩:=finiteLevelOneCollision.actual_resolved_physical_germ_exists
  have E:=finiteLevelOneCollision.actual_orbital_handle_limit H
  rw [exact_fixture_boundary_handle] at E
  exact ⟨G,H,E⟩

#print axioms actual_fixture_orbital_handle_survives
end AdS4CFT3.Twisted.CyclicSector.Star

