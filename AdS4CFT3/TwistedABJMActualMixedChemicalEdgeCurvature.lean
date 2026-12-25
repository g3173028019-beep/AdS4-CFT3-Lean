import AdS4CFT3.TwistedABJMActualDeterminantWeylSourceResponse
/-! # Microscopic mixed logarithmic chemical-source curvature

For a genuine regular edge, the normalized letters have
L_a and log velocities v_a=δ−h_a (lower flavors) or
v_a=δ+h_a (upper flavors). The actual chiral slope derivative
is L_a v_a/(1−L_a)^2. Differentiating the score used in the
original Bethe source equation in one direction and applying
the varying Jacobian to a second probe drift yields precisely
  b'_{probe} − J' w_{probe}
with each pair contributing the symmetric four-letter
curvature −Σ_a σ_a L_a v_a v'_a/(1−L_a)^2,
σ=+1 for the lower flavor doublet and −1 for the upper.
The same pair contribution enters both original gauge rows;
fixed log topological source has zero derivative. This
is an exact microscopic formula, not a selected continuum
saddle Hessian. -/
noncomputable section
open scoped Classical Topology Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Matrix Filter
variable {N k:ℕ}{Y:Flavors}{τ:ℂ}{z w:CoeffPoint N}

def actualChemicalScoreRate(Y:Flavors)(r δ:ℂ)(h probe:Flavors):ℂ:=
  ∑a:Fin 4,probe a*actualChiralSlopeRate (normalizedLetter Y r a) (letterLogVelocity δ h a)

theorem actual_chemical_score_path_derivative {r δ:ℂ}{h:Flavors}{Yt:ℂ→Flavors}{rt:ℂ→ℂ}
    (Y0:Yt 0=Y)(r0:rt 0=r)(ny:∀a,Y a≠0)(R:regular Y r)
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)
    (V:HasDerivAt rt (r*δ) 0)(probe:Flavors):
    HasDerivAt (fun t=>microscopicChemicalScore (Yt t) (rt t) probe)
      (actualChemicalScoreRate Y r δ h probe) 0:=by
  unfold microscopicChemicalScore actualChemicalScoreRate
  apply HasDerivAt.fun_sum
  intro a _
  apply HasDerivAt.const_mul
  exact actual_chiral_slope_path_derivative (by rw [Y0,r0]) (actual_normalized_matter_factor_nonzero Y r ny R a)
    (actual_normalized_letter_path_derivative Y0 r0 ny D V a)

def microscopicChemicalHolonomySourceRate(Y:Flavors)(z w:CoeffPoint N)(h probe:Flavors):CoeffPoint N:=
  joinTuples
    (fun i=>∑j:Fin N,actualChemicalScoreRate Y (z (.inr j)/z (.inl i)) (w (.inr j)-w (.inl i)) h probe)
    (fun j=>∑i:Fin N,actualChemicalScoreRate Y (z (.inr j)/z (.inl i)) (w (.inr j)-w (.inl i)) h probe)

theorem actual_microscopic_source_rate {Yt:ℂ→Flavors}{zt:ℂ→CoeffPoint N}{h:Flavors}
    (Y0:Yt 0=Y)(z0:zt 0=z)(ny:∀a,Y a≠0)
    (D:∀a:Fin 4,HasDerivAt (fun t=>Yt t a) (Y a*h a) 0)
    (V:∀a:CoeffIndex N,HasDerivAt (fun t=>zt t a) (z a*w a) 0)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))
    (probe:Flavors)(u:ℂ)(a:CoeffIndex N):
    HasDerivAt (fun t=>microscopicChemicalHolonomySource (Yt t) (zt t) probe u a)
      (microscopicChemicalHolonomySourceRate Y z w h probe a) 0:=by
  have E(i j:Fin N):HasDerivAt (fun t=>microscopicChemicalScore (Yt t) (zt t (.inr j)/zt t (.inl i)) probe)
      (actualChemicalScoreRate Y (z (.inr j)/z (.inl i)) (w (.inr j)-w (.inl i)) h probe) 0:=
    actual_chemical_score_path_derivative (r:=z (.inr j)/z (.inl i)) Y0 (by rw [z0]) ny (R.2.2 i j) D
      (actual_pair_ratio_path_log_derivative z0 V i j (R.1 i)) probe
  cases a with
  | inl i => simpa only [microscopicChemicalHolonomySource,microscopicChemicalHolonomySourceRate,joinTuples,Sum.elim_inl] using
      (HasDerivAt.fun_sum (u:=univ) (fun j:Fin N=>fun _=>E i j))
  | inr j => simpa only [microscopicChemicalHolonomySource,microscopicChemicalHolonomySourceRate,joinTuples,Sum.elim_inr] using
      ((HasDerivAt.fun_sum (u:=univ) (fun i:Fin N=>fun _=>E i j)).sub_const u)

def actualMixedEdgeCurvature(Y:Flavors)(r δ δ':ℂ)(h probe:Flavors):ℂ:=
  -orientationDifference (fun a=>normalizedLetter Y r a*letterLogVelocity δ h a*
      letterLogVelocity δ' probe a/(1-normalizedLetter Y r a)^2)

theorem actual_mixed_edge_curvature_symm(Y:Flavors)(r δ δ':ℂ)(h probe:Flavors):
    actualMixedEdgeCurvature Y r δ δ' h probe=actualMixedEdgeCurvature Y r δ' δ probe h:=by
  unfold actualMixedEdgeCurvature
  unfold orientationDifference
  ring

theorem actual_mixed_edge_source_minus_tangent(Y:Flavors)(r δ δ':ℂ)(h probe:Flavors):
    actualChemicalScoreRate Y r δ h probe-actualTangentEdgeRate Y r δ h*δ'=
      actualMixedEdgeCurvature Y r δ δ' h probe:=by
  rw [actualChemicalScoreRate,Fin.sum_univ_four]
  unfold actualTangentEdgeRate actualMixedEdgeCurvature orientationDifference actualChiralSlopeRate letterLogVelocity
  norm_num
  ring

def actualMixedChemicalHolonomyRHS(Y:Flavors)(z w v:CoeffPoint N)(h probe:Flavors):CoeffPoint N:=
  joinTuples
    (fun i=>∑j:Fin N,actualMixedEdgeCurvature Y (z (.inr j)/z (.inl i))
      (w (.inr j)-w (.inl i)) (v (.inr j)-v (.inl i)) h probe)
    (fun j=>∑i:Fin N,actualMixedEdgeCurvature Y (z (.inr j)/z (.inl i))
      (w (.inr j)-w (.inl i)) (v (.inr j)-v (.inl i)) h probe)

theorem actual_mixed_chemical_holonomy_rhs_symmetric(Y:Flavors)(z w v:CoeffPoint N)(h probe:Flavors):
    actualMixedChemicalHolonomyRHS Y z w v h probe=actualMixedChemicalHolonomyRHS Y z v w probe h:=by
  funext a
  cases a <;>unfold actualMixedChemicalHolonomyRHS joinTuples <;>apply sum_congr rfl <;>intro b _ <;>
    exact actual_mixed_edge_curvature_symm _ _ _ _ _ _

theorem actual_mixed_chemical_holonomy_rhs_difference(Y:Flavors)(z w v:CoeffPoint N)(h probe:Flavors):
    microscopicChemicalHolonomySourceRate Y z w h probe-(actualLogJacobianRate Y z w h).mulVec v=
      actualMixedChemicalHolonomyRHS Y z w v h probe:=by
  funext a
  cases a with
  | inl i=>
    have E:(actualLogJacobianRate Y z w h).mulVec v (.inl i)=
        ∑j:Fin N,actualTangentEdgeRate Y (z (.inr j)/z (.inl i)) (w (.inr j)-w (.inl i)) h*(v (.inr j)-v (.inl i)):=by
      simp [actualLogJacobianRate,edgeJacobian,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,
        mul_sub,sub_mul,Finset.sum_sub_distrib,←Finset.sum_mul]
      ring
    rw [Pi.sub_apply,E]
    change (∑j:Fin N,actualChemicalScoreRate Y (z (.inr j)/z (.inl i)) (w (.inr j)-w (.inl i)) h probe)-
      (∑j:Fin N,actualTangentEdgeRate Y (z (.inr j)/z (.inl i)) (w (.inr j)-w (.inl i)) h*(v (.inr j)-v (.inl i)))=_
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    exact actual_mixed_edge_source_minus_tangent _ _ _ _ _ _
  | inr j=>
    have E:(actualLogJacobianRate Y z w h).mulVec v (.inr j)=
        ∑i:Fin N,actualTangentEdgeRate Y (z (.inr j)/z (.inl i)) (w (.inr j)-w (.inl i)) h*(v (.inr j)-v (.inl i)):=by
      simp [actualLogJacobianRate,edgeJacobian,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,
        mul_sub,add_mul,Finset.sum_sub_distrib,←Finset.sum_mul,Finset.sum_neg_distrib]
      ring
    rw [Pi.sub_apply,E]
    change (∑i:Fin N,actualChemicalScoreRate Y (z (.inr j)/z (.inl i)) (w (.inr j)-w (.inl i)) h probe)-
      (∑i:Fin N,actualTangentEdgeRate Y (z (.inr j)/z (.inl i)) (w (.inr j)-w (.inl i)) h*(v (.inr j)-v (.inl i)))=_
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    exact actual_mixed_edge_source_minus_tangent _ _ _ _ _ _

#print axioms actual_microscopic_source_rate
#print axioms actual_mixed_chemical_holonomy_rhs_symmetric
#print axioms actual_mixed_chemical_holonomy_rhs_difference
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
