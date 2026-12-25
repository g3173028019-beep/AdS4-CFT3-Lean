import AdS4CFT3.TwistedFlavorPhysicalAntiEdges
import AdS4CFT3.TwistedFlavorFullPressure
import AdS4CFT3.TwistedOrbitConjugation
/-! # Exact antiunitary reality of the complete physical four-flavor handle sum
Standard genus-three universal flux normalization of fourHandle, unit
relative topological fugacity, four real balanced chemical potentials.
The ordinary determinant is used, not its norm. Swapping both sets of
rows and columns introduces no determinant sign. All active Weyl orbits,
including those outside the physical logarithmic chart, are paired. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua
open Complex Finset Filter Set Abelian Physical
open scoped Topology Matrix

theorem anti_original_rows {N k:ℕ}{Y:Four}(h:PhysicalPhase Y){z:Point N}(nz:∀u,z u≠0)(u:Cartan N):
    starRingEnd ℂ (fourRows k 1 Y z u)=fourRows k 1 Y (anti z) (exch N u):=by
  have e(i j:Fin N):starRingEnd ℂ (scattering Y (z (high j)/z (low i)))=
    scattering Y (anti z (high i)/anti z (low j)):=scattering_node_exchange h (nz _) (nz _)
  cases u <;>simp only [fourRows,one_mul,map_mul,map_pow,map_prod,e] <;>rfl

theorem anti_original_log_jac {N k:ℕ}{Y:Four}(h:PhysicalPhase Y){z:Point N}
    (nz:∀u,z u≠0)(rg:regularFour Y z)(u v:Cartan N):
    starRingEnd ℂ (jMatrix k (pairScore Y z) u v)=
      jMatrix k (pairScore Y (anti z)) (exch N u) (exch N v):=by
  have e(i j:Fin N):starRingEnd ℂ (pairScore Y z i j)= -pairScore Y (anti z) j i:=
    score_node_exchange h (nz _) (nz _) (rg i j)
  cases u <;>cases v <;>simp [jMatrix,exch,apply_ite,map_sub,map_add,map_sum,e,Finset.sum_neg_distrib] <;>
    split_ifs <;>simp_all [sub_eq_add_neg]

theorem anti_ordinary_det {N k:ℕ}{Y:Four}(h:PhysicalPhase Y){z:Point N}(nz:∀u,z u≠0)(rg:regularFour Y z):
    starRingEnd ℂ (ordinaryFour k 1 Y z).det=(ordinaryFour k 1 Y (anti z)).det:=by
  have eq:(starRingEnd ℂ).mapMatrix (ordinaryFour k 1 Y z)=
      (ordinaryFour k 1 Y (anti z)).submatrix (exch N) (exch N):=by
    ext i j;change starRingEnd ℂ (ordinaryFour k 1 Y z i j)=ordinaryFour k 1 Y (anti z) (exch N i) (exch N j)
    simp only [ordinaryFour,Matrix.diagonal_mul,map_mul,anti_original_rows h nz,anti_original_log_jac h nz rg]
  rw [RingHom.map_det,eq,Matrix.det_submatrix_equiv_self]

theorem four_anti_handle {N k:ℕ}{Y:Four}(h:PhysicalPhase Y){z:Point N}(nz:∀u,z u≠0)(rg:regularFour Y z):
    starRingEnd ℂ (fourHandle k 1 Y z)=fourHandle k 1 Y (anti z):=by
  have m(i j:Fin N):starRingEnd ℂ (fourMatter Y z i j)=fourMatter Y (anti z) j i:=matter_node_exchange h _ _
  have M:starRingEnd ℂ (∏i,∏j,fourMatter Y z i j)=∏i,∏j,fourMatter Y (anti z) i j:=by
    simp only [map_prod,m];rw [Finset.prod_comm]
  have c:starRingEnd ℂ (cartanAt z)=cartanAt (anti z):=by simp [cartanAt,anti,exch,low,high,map_mul,map_pow,map_prod,mul_comm]
  have v(i j:Fin N):starRingEnd ℂ (vectorAt z i j)=vectorAt (anti z) i j:=by
    by_cases e:i=j <;>simp [vectorAt,e,anti,exch,low,high,map_mul,map_div₀,mul_comm]
  unfold fourHandle denominator
  simp only [map_div₀,map_mul,map_pow,map_neg,map_one,M,anti_ordinary_det h nz rg,c,map_prod,v]

def antiOrbit {N k:ℕ}{Y:Four}(hk:0<k)(h:PhysicalPhase Y)(o:Orbit N k 1 Y):Orbit N k 1 Y:=
  let d:=true_domain hk (phase_nz h) (rep_spec o).1 (rep_spec o).2.1
  mk (anti (rep o)) (by
    intro u;have e:=anti_original_rows (k:=k) h d.1 ((exch N).symm u)
    rw [(rep_spec o).1 _,map_one,Equiv.apply_symm_apply] at e;exact e.symm)
    (by rw [←four_anti_handle h d.1 d.2.1];exact (map_ne_zero _).mpr (rep_spec o).2.1)

theorem anti_orbit_weight {N k:ℕ}{Y:Four}(hk:0<k)(h:PhysicalPhase Y)(q:Orbit N k 1 Y):
    weight (antiOrbit hk h q)=starRingEnd ℂ (weight q):=by
  have d:=true_domain hk (phase_nz h) (rep_spec q).1 (rep_spec q).2.1
  have own:=support_self (rep (antiOrbit hk h q))
  rw [←(rep_spec (antiOrbit hk h q)).2.2] at own
  change rep (antiOrbit hk h q)∈supportOrbit (anti (rep q)) at own
  obtain ⟨g,e⟩:=own
  change fourHandle k 1 Y (rep (antiOrbit hk h q))=starRingEnd ℂ (fourHandle k 1 Y (rep q))
  rw [←e,full_handle_weyl,←four_anti_handle h d.1 d.2.1]

theorem anti_orbit_involutive {N k:ℕ}{Y:Four}(hk:0<k)(h:PhysicalPhase Y):
    Function.Involutive (antiOrbit (N:=N) hk h):=by
  intro q
  have r:=rep_spec (antiOrbit hk h q)
  have o:=support_self (rep (antiOrbit hk h q));rw [←r.2.2] at o
  change rep (antiOrbit hk h q)∈supportOrbit (anti (rep q)) at o
  obtain ⟨g,e⟩:=o
  apply Subtype.ext
  change supportOrbit (anti (rep (antiOrbit hk h q)))=q.val
  rw [←e,anti_perm,anti_twice,support_act,←(rep_spec q).2.2]

theorem uninserted_physical_reality {N k:ℕ}{Y:Four}(hk:0<k)(h:PhysicalPhase Y):
    starRingEnd ℂ (signedTotal N k 1 Y hk (phase_nz h))=signedTotal N k 1 Y hk (phase_nz h):=by
  letI:Fintype (Orbit N k 1 Y):=@Fintype.ofFinite _ (finite_support hk (phase_nz h))
  let p:Equiv.Perm (Orbit N k 1 Y):=Function.Involutive.toPerm _ (anti_orbit_involutive hk h)
  simp only [signedTotal,withInsertion,zpow_one,one_mul,map_sum,←anti_orbit_weight hk h]
  exact Equiv.sum_comp p (fun q=>weight q)

theorem full_simplex_reality {N k:ℕ}(hk:0<k)(D:Fin 4→ℝ)(tot:∑j,D j=2*Real.pi):
    let h:=physical_unit_simplex D tot
    (signedTotal N k 1 (expFour D) hk (phase_nz h)).im=0:=by
  intro h
  have e:=congrArg Complex.im (uninserted_physical_reality (N:=N) hk h)
  simp only [Complex.conj_im] at e;linarith only [e]

def realPhaseLoss {N k:ℕ}{Y:Four}(hk:0<k)(h:PhysicalPhase Y):ℝ:=by
  letI:Fintype (Orbit N k 1 Y):=@Fintype.ofFinite _ (finite_support hk (phase_nz h))
  exact ∑q:Orbit N k 1 Y,(‖weight q‖-(weight q).re)

theorem exact_real_phase_loss {N k:ℕ}{Y:Four}(hk:0<k)(h:PhysicalPhase Y):
    signedTotal N k 1 Y hk (phase_nz h)=((normBudget N k 1 Y hk (phase_nz h):ℝ)-
        realPhaseLoss (N:=N) hk h:ℝ) ∧ 0≤realPhaseLoss (N:=N) hk h:=by
  letI:Fintype (Orbit N k 1 Y):=@Fintype.ofFinite _ (finite_support hk (phase_nz h))
  have e:=congrArg Complex.im (uninserted_physical_reality (N:=N) hk h)
  simp only [Complex.conj_im] at e
  refine ⟨Complex.ext ?_ ?_,?_⟩
  · simp [signedTotal,withInsertion,normBudget,realPhaseLoss,Finset.sum_sub_distrib,Complex.re_sum]
  · simp only [Complex.ofReal_im];linarith only [e]
  · exact sum_nonneg (fun q _=>sub_nonneg.mpr (Complex.re_le_norm _))

#print axioms uninserted_physical_reality
#print axioms exact_real_phase_loss
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua
