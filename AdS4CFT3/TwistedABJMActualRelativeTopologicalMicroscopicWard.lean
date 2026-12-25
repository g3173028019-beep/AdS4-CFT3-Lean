import AdS4CFT3.TwistedABJMActualAllGenusOrbitalSourceResponse
/-! # Exact microscopic linear Ward relation, arbitrary complex source

The relative scale generator shifts all upper log roots by s and
changes the four chemical log velocities by (s,s,-s,-s), while the
topological log velocity changes by -ks. On every genuine active
root, the microscopic Jw=b system covaries exactly. Consequently
the effective zero-topological-velocity solution has upper drift
shifted by u/k. The physical determinant, vector Weyl and Ramond
response are invariant, since their pair velocity combinations all
cancel the relative shift. This does not assume finite-sum smoothness. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Matrix
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}{z:CoeffPoint N}

def relativeLogTilt(s:ℂ):Flavors:=fun a=>if a.val<2 then s else -s

def relativeUpperDrift(s:ℂ):CoeffPoint N:=joinTuples (fun _=>0) (fun _=>s)

@[simp] theorem relative_upper_drift_lower(s:ℂ)(i:Fin N):relativeUpperDrift s (.inl i)=0:=rfl
@[simp] theorem relative_upper_drift_upper(s:ℂ)(j:Fin N):relativeUpperDrift s (.inr j)=s:=rfl

@[simp] theorem relative_shift_drift_lower(s:ℂ)(w:CoeffPoint N):
    lowerTuple (w+relativeUpperDrift s)=lowerTuple w:=by
  funext i
  change w (.inl i)+0=w (.inl i)
  rw [add_zero]

@[simp] theorem relative_shift_drift_upper(s:ℂ)(w:CoeffPoint N):
    upperTuple (w+relativeUpperDrift s)=fun j=>upperTuple w j+s:=rfl

theorem relative_log_tilt_score(ny:∀a,Y a≠0){r:ℂ}(R:regular Y r)(s:ℂ):
    microscopicChemicalScore Y r (relativeLogTilt s)=s*tangentEdge Y r:=by
  rw [actual_slope_orientations Y r R ny]
  unfold microscopicChemicalScore fourSlope orientationDifference
  rw [Fin.sum_univ_four]
  change s*chiralSlope (normalizedLetter Y r 0)+s*chiralSlope (normalizedLetter Y r 1)+
    (-s)*chiralSlope (normalizedLetter Y r 2)+(-s)*chiralSlope (normalizedLetter Y r 3)=_
  ring

theorem relative_shift_chemical_score(ny:∀a,Y a≠0){r:ℂ}(R:regular Y r)(h:Flavors)(s:ℂ):
    microscopicChemicalScore Y r (h+relativeLogTilt s)=microscopicChemicalScore Y r h+s*tangentEdge Y r:=by
  have E:microscopicChemicalScore Y r (h+relativeLogTilt s)=
      microscopicChemicalScore Y r h+microscopicChemicalScore Y r (relativeLogTilt s):=by
    simp only [microscopicChemicalScore,Pi.add_apply,add_mul,sum_add_distrib]
  rw [E,relative_log_tilt_score ny R]

theorem relative_microscopic_shift_system(ny:∀a,Y a≠0)
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))(w:CoeffPoint N)(h:Flavors)(u s:ℂ)
    (E:(originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)).mulVec w=
      microscopicChemicalHolonomySource Y z h u):
    (originalLogJacobian (k:ℂ) Y (lowerTuple z) (upperTuple z)).mulVec (w+relativeUpperDrift s)=
      microscopicChemicalHolonomySource Y z (h+relativeLogTilt s) (u-(k:ℂ)*s):=by
  funext a
  cases a with
  | inl i=>
    have A:=congrFun E (.inl i)
    rw [original_lower_log_action] at A ⊢
    change (k:ℂ)*w (.inl i)+(∑j:Fin N,tangentEdge Y (z (.inr j)/z (.inl i))*(w (.inr j)-w (.inl i)))=
      ∑j:Fin N,microscopicChemicalScore Y (z (.inr j)/z (.inl i)) h at A
    change (k:ℂ)*(w (.inl i)+0)+(∑j:Fin N,tangentEdge Y (z (.inr j)/z (.inl i))*
      ((w (.inr j)+s)-(w (.inl i)+0)))=
      ∑j:Fin N,microscopicChemicalScore Y (z (.inr j)/z (.inl i)) (h+relativeLogTilt s)
    simp only [add_zero]
    have H(j:Fin N):microscopicChemicalScore Y (z (.inr j)/z (.inl i)) (h+relativeLogTilt s)=
      microscopicChemicalScore Y (z (.inr j)/z (.inl i)) h+
        s*tangentEdge Y (z (.inr j)/z (.inl i)):=relative_shift_chemical_score ny (R.2.2 i j) h s
    simp_rw [H,sum_add_distrib,show ∀j:Fin N,w (.inr j)+s-w (.inl i)=
      w (.inr j)-w (.inl i)+s from fun j=>by ring,mul_add,sum_add_distrib,mul_comm s]
    linear_combination A
  | inr j=>
    have A:=congrFun E (.inr j)
    rw [original_upper_log_action] at A ⊢
    change (k:ℂ)*w (.inr j)+(∑i:Fin N,tangentEdge Y (z (.inr j)/z (.inl i))*(w (.inr j)-w (.inl i)))=
      (∑i:Fin N,microscopicChemicalScore Y (z (.inr j)/z (.inl i)) h)-u at A
    change (k:ℂ)*(w (.inr j)+s)+(∑i:Fin N,tangentEdge Y (z (.inr j)/z (.inl i))*
      ((w (.inr j)+s)-(w (.inl i)+0)))=
      (∑i:Fin N,microscopicChemicalScore Y (z (.inr j)/z (.inl i)) (h+relativeLogTilt s))-(u-(k:ℂ)*s)
    simp only [add_zero]
    have H(i:Fin N):microscopicChemicalScore Y (z (.inr j)/z (.inl i)) (h+relativeLogTilt s)=
      microscopicChemicalScore Y (z (.inr j)/z (.inl i)) h+
        s*tangentEdge Y (z (.inr j)/z (.inl i)):=relative_shift_chemical_score ny (R.2.2 i j) h s
    simp_rw [H,sum_add_distrib,show ∀i:Fin N,w (.inr j)+s-w (.inl i)=
      w (.inr j)-w (.inl i)+s from fun i=>by ring,mul_add,sum_add_distrib,mul_comm s]
    linear_combination A

theorem relative_microscopic_drift_covariance(ny:∀a,Y a≠0)(V:ActiveOriginalVacuum k τ Y z)(h:Flavors)(u s:ℂ):
    actualChemicalHolonomyDrift V (h+relativeLogTilt s) (u-(k:ℂ)*s)=
      actualChemicalHolonomyDrift V h u+relativeUpperDrift s:=by
  obtain ⟨w,W,U⟩:=active_actual_chemical_holonomy_drift_unique V (h+relativeLogTilt s) (u-(k:ℂ)*s)
  exact (U _ (actual_chemical_holonomy_drift_solves V _ _)).trans
    (U _ (relative_microscopic_shift_system ny V.1.2.2.1 (actualChemicalHolonomyDrift V h u) h u s
      (actual_chemical_holonomy_drift_solves V h u))).symm

theorem relative_microscopic_drift_absorption(hk:0<k)(ny:∀a,Y a≠0)(V:ActiveOriginalVacuum k τ Y z)(h:Flavors)(u:ℂ):
    actualChemicalHolonomyDrift V (h+relativeLogTilt (u/(k:ℂ))) 0=
      actualChemicalHolonomyDrift V h u+relativeUpperDrift (u/(k:ℂ)):=by
  have K:(k:ℂ)≠0:=by exact_mod_cast hk.ne'
  have E:=relative_microscopic_drift_covariance ny V h u (u/(k:ℂ))
  rw [show u-(k:ℂ)*(u/(k:ℂ))=0 by field_simp [K] <;>ring] at E
  exact E

theorem relative_shift_letter_log_velocity(δ:ℂ)(h:Flavors)(s:ℂ)(a:Fin 4):
    letterLogVelocity (δ+s) (h+relativeLogTilt s) a=letterLogVelocity δ h a:=by
  unfold letterLogVelocity relativeLogTilt
  simp only [Pi.add_apply]
  split_ifs <;>ring

theorem relative_shift_tangent_edge_rate(Y:Flavors)(r δ:ℂ)(h:Flavors)(s:ℂ):
    actualTangentEdgeRate Y r (δ+s) (h+relativeLogTilt s)=actualTangentEdgeRate Y r δ h:=by
  unfold actualTangentEdgeRate
  simp_rw [relative_shift_letter_log_velocity]

theorem relative_shift_log_jacobian_rate(Y:Flavors)(z w:CoeffPoint N)(h:Flavors)(s:ℂ):
    actualLogJacobianRate Y z (w+relativeUpperDrift s) (h+relativeLogTilt s)=actualLogJacobianRate Y z w h:=by
  unfold actualLogJacobianRate
  apply congrArg (edgeJacobian 0)
  funext i j
  simp only [Pi.add_apply,relative_upper_drift_lower,relative_upper_drift_upper,add_zero]
  rw [show w (.inr j)+s-w (.inl i)=w (.inr j)-w (.inl i)+s by ring,relative_shift_tangent_edge_rate]

theorem relative_shift_vector_weyl_log_rate(x v:Fin N→ℂ)(s:ℂ):
    actualVectorWeylLogRate x (fun j=>v j+s)=actualVectorWeylLogRate x v:=by
  unfold actualVectorWeylLogRate actualVectorEntryLogRate
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split_ifs
  · rfl
  · ring

theorem relative_shift_physical_gauge_log_rate(k:ℕ)(Y:Flavors)(z w:CoeffPoint N)(h:Flavors)(s:ℂ):
    actualPhysicalGaugeLogRate k Y z (w+relativeUpperDrift s) (h+relativeLogTilt s)=
      actualPhysicalGaugeLogRate k Y z w h:=by
  unfold actualPhysicalGaugeLogRate
  simp only [relative_shift_log_jacobian_rate,relative_shift_drift_lower,relative_shift_drift_upper,
    relative_shift_vector_weyl_log_rate]

theorem relative_shift_half_letter_log_rate(h:Flavors)(wx wy s:ℂ)(a:Fin 4):
    physicalHalfLetterLogRate (h+relativeLogTilt s) wx (wy+s) a=physicalHalfLetterLogRate h wx wy a:=by
  unfold physicalHalfLetterLogRate relativeLogTilt
  simp only [Pi.add_apply]
  split_ifs <;>ring

theorem relative_shift_ramond_log_rate(H:Flavors)(p q:Fin N→ℂ)(h:Flavors)(wx wy:Fin N→ℂ)(s:ℂ)(a:Fin 4):
    actualRamondMatterLogRate H p q (h+relativeLogTilt s) wx (fun j=>wy j+s) a=
      actualRamondMatterLogRate H p q h wx wy a:=by
  unfold actualRamondMatterLogRate
  simp_rw [relative_shift_half_letter_log_rate]

theorem relative_shift_all_genus_orbital_rate(g:ℕ)(n:Fin 4→ℤ)(k:ℕ)(Y H:Flavors)(z w:CoeffPoint N)(h:Flavors)(s:ℂ):
    actualAllGenusOrbitalLogRate g n k Y H z (w+relativeUpperDrift s) (h+relativeLogTilt s)=
      actualAllGenusOrbitalLogRate g n k Y H z w h:=by
  unfold actualAllGenusOrbitalLogRate
  simp only [relative_shift_physical_gauge_log_rate,relative_shift_drift_lower,relative_shift_drift_upper,
    relative_shift_ramond_log_rate]

theorem relative_microscopic_all_genus_source_absorption(hk:0<k)(ny:∀a,Y a≠0)(V:ActiveOriginalVacuum k τ Y z)
    (g:ℕ)(n:Fin 4→ℤ)(h:Flavors)(u:ℂ):
    actualAllGenusOrbitalLogRate g n k Y H z (actualChemicalHolonomyDrift V (h+relativeLogTilt (u/(k:ℂ))) 0)
      (h+relativeLogTilt (u/(k:ℂ)))=
    actualAllGenusOrbitalLogRate g n k Y H z (actualChemicalHolonomyDrift V h u) h:=by
  rw [relative_microscopic_drift_absorption hk ny V,relative_shift_all_genus_orbital_rate]

#print axioms relative_microscopic_drift_covariance
#print axioms relative_microscopic_all_genus_source_absorption
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
