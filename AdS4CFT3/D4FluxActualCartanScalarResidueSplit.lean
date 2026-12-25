import AdS4CFT3.D4FluxActualCartanScalarJointNull
import AdS4CFT3.D4FluxActualTensorCartanRankSequence

/-! # Exact direct product of all actual scalar Cartan charges in a joint residue

The genuine coefficient projection onto each four-integer
weight preserves original homogeneous degree and actual null
trace. Its sum over the finite homogeneous residue window
reconstructs the original polynomial coefficientwise. The
inverse sums arbitrary vectors from the true harmonic
fixed-weight kernels. Distinct weight projections annihilate
the other summands, so this is an actual linear equivalence
and yields the true finite angular scalar multiplicity.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanScalarResidueSplit
open D4FluxActualCartanScalarJointNull
open D4FluxActualCartanScalarResidueWindow (weightWindow window_mem actual_degree_weight_in_window)
open D4FluxActualCartanScalarHarmonicRank (nullHarmonicCartan true_scalar_cartan_rank)
open D4FluxActualNullScalarCartanProjection
open D4FluxActualNullScalarCartanLaplacian (traceNull)
open D4FluxActualCartanScalarShellSpace (shellSpace)
open D4FluxActualCartanScalarShellCount (admissible)
open D4FluxActualCartanOrbitalOccupations (absWeight)
open D4FluxActualTensorCartanRankSequence (hs)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxAmbientFormOscillator (Axis)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

abbrev Window (n k:ℕ) (q:Fin 4→ℤ):Type:={r:Fin 4→ℤ//r∈weightWindow n k q}
local instance (n k:ℕ) (q:Fin 4→ℤ):Fintype (Window n k q):=inferInstanceAs (Fintype {r:Fin 4→ℤ//r∈weightWindow n k q})

theorem project_joint_mem (n k:ℕ) (q:Fin 4→ℤ) (f:nullJoint n k q) (r:Fin 4→ℤ):
    projectCartan r f.val∈nullHarmonicCartan n r:=by
  refine ⟨⟨project_hom f.2.1 r,project_weight r f.val⟩,?_⟩
  change traceNull (projectCartan r f.val)=0
  have E:traceNull f.val=0:=f.2.2.2
  rw [trace_project,E,map_zero]

theorem summand_in_joint (n k:ℕ) (q:Fin 4→ℤ) (r:Window n k q)
    (f:nullHarmonicCartan n r.val):f.val∈nullJoint n k q:=by
  refine ⟨f.2.1.1,?_,f.2.2⟩
  intro e N
  rw [f.2.1.2 e N]
  exact ((window_mem _ _ _ _).mp r.2).2

theorem projection_others_zero {q r:Fin 4→ℤ} {f:P} (N:r≠q) (H:ScalarWeightSupport q f):
    projectCartan r f=0:=by
  ext e
  rw [project_coeff,MvPolynomial.coeff_zero]
  by_cases Z:f.coeff e=0
  · simp [Z]
  · rw [H e Z]
    simp [Ne.symm N]

theorem sum_projections (n k:ℕ) (q:Fin 4→ℤ) (f:nullJoint n k q):
    (∑r:Window n k q,projectCartan r.val f.val)=f.val:=by
  ext e
  rw [MvPolynomial.coeff_sum]
  by_cases N:f.val.coeff e=0
  · simp [project_coeff,N]
  · have D:e.degree=n:=by
      have H:f.val.IsHomogeneous n:=f.2.1
      by_contra E;exact N (H.coeff_eq_zero E)
    let j:Window n k q:=⟨orbitWeight e,actual_degree_weight_in_window D (f.2.2.1 e N)⟩
    rw [Finset.sum_eq_single j]
    · simp [project_coeff,j]
    · intro i _ h
      rw [project_coeff]
      refine if_neg ?_
      intro E
      exact h (Subtype.ext E.symm)
    · simp

theorem project_sum_summands (n k:ℕ) (q:Fin 4→ℤ)
    (F:∀r:Window n k q,nullHarmonicCartan n r.val) (j:Window n k q):
    projectCartan j.val (∑r:Window n k q,(F r).val)=(F j).val:=by
  rw [map_sum,Finset.sum_eq_single j]
  · exact project_same (F j).2.1.2
  · intro i _ h
    apply projection_others_zero
    · intro E;exact h (Subtype.ext E.symm)
    · exact (F i).2.1.2
  · simp

def residueSplitEquiv (n k:ℕ) (q:Fin 4→ℤ):
    nullJoint n k q≃ₗ[ℂ](∀r:Window n k q,nullHarmonicCartan n r.val) where
  toFun f r:=⟨projectCartan r.val f.val,project_joint_mem n k q f r.val⟩
  invFun F:=⟨∑r:Window n k q,(F r).val,(nullJoint n k q).sum_mem (fun r _=>summand_in_joint n k q r (F r))⟩
  left_inv f:=Subtype.ext (sum_projections n k q f)
  right_inv F:=by funext r;exact Subtype.ext (project_sum_summands n k q F r)
  map_add' f g:=by funext r;exact Subtype.ext (map_add _ _ _)
  map_smul' a f:=by funext r;exact Subtype.ext (map_smul _ _ _)

def scalarMultiplicity (n:ℕ) (q:Fin 4→ℤ):ℕ:=
  if admissible n q then ((n-absWeight q)/2+2).choose 2 else 0

theorem actual_scalar_joint_finite_sum (n:ℕ) {k:ℕ} (hk:0<k) (q:Fin 4→ℤ):
    hs n k q=∑r:Window n k q,scalarMultiplicity n r.val:=by
  rw [hs,(scalarJointNullEquiv n hk q).finrank_eq,(residueSplitEquiv n k q).finrank_eq,Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro r _
  exact true_scalar_cartan_rank n r.val

end D4FluxActualCartanScalarResidueSplit
#print axioms AdS4CFT3.D4FluxActualCartanScalarResidueSplit.actual_scalar_joint_finite_sum
