import AdS4CFT3.TwistedABJMActualCompleteJointIndexHessian
/-! # Actual complete connected joint-source index susceptibility

At a genuinely locally complete joint Bethe spectrum, the
signed index derivative and mixed derivative have already
been computed. A connected/logarithmic response additionally
requires nonzero complete signed Z, not merely regular
nonzero constituent weights. On that domain differentiating
the actual probe logarithmic response gives
  Z₁₂/Z − Z₁ Z₂/Z²
= ⟨H₁₂⟩ + ⟨ℓ₁ℓ₂⟩ − ⟨ℓ₁⟩⟨ℓ₂⟩,
where expectations are normalized *complex signed* Bethe
weights of the full original finite spectrum. No positivity
or probability interpretation of these weights is assumed.
This is the ordinary connected susceptibility for arbitrary
balanced chemical and topological sources and physical
integer-compatible genus/flux, with all microscopic terms. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

def actualFullJointIndexLogProbe(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (N k:ℕ)(τ:ℂ)(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors)(h:Flavors)(HB:∑a:Fin 4,h a=0)(u:ℂ):ℂ:=
  actualFullJointIndexProbeDerivative g n Bn N k τ ny B H h HB u/
    originalActiveAllGenusIndex g n Bn N k τ ny B H

def actualCompleteJointFirstCoefficient {I:Type*}[Fintype I]
    (z:I→CoeffPoint N)(R:∀i:I,ActiveOriginalVacuum k τ Y (z i))(g:ℕ)(n:Fin 4→ℤ)(H:Flavors)(h:Flavors)(u:ℂ):ℂ:=
    ∑i:I,rootRepresentativeWeight g n k τ Y H (z i)*
      actualAllGenusSquaredOrbitalLogRate g n k Y (z i) (actualChemicalHolonomyDrift (R i) h u) h

def actualCompleteJointMixedCoefficient {I:Type*}[Fintype I]
    (z:I→CoeffPoint N)(R:∀i:I,ActiveOriginalVacuum k τ Y (z i))(g:ℕ)(n:Fin 4→ℤ)(H:Flavors)
    (h:Flavors)(u:ℂ)(probe:Flavors)(u':ℂ):ℂ:=
  ∑i:I,actualPhysicalAllGenusMixedWeightRate g n H (R i) h u probe u'

theorem actual_complete_joint_log_probe_mixed_derivative {I:Type*}[Fintype I]
    (G:I→JointFlavorHolonomyParam→CoeffPoint N)(ny:∀a,Y a≠0)(BY:balanced Y)(L:PhysicalHalfLift Y H)
    (GS:∀i:I,ContDiffAt ℂ 2 (G i) (Y,τ))
    (R:∀i:I,ActiveOriginalVacuum k τ Y (G i (Y,τ)))
    (Enum:∀ᶠp:JointFlavorHolonomyParam in 𝓝 (Y,τ),balanced p.1→ActualJointSpectrumEnumeration (k:=k) G p)
    (h:Flavors)(HB:∑a:Fin 4,h a=0)(u:ℂ)(probe:Flavors)(PB:∑a:Fin 4,probe a=0)(u':ℂ)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (NZ:originalActiveAllGenusIndex g n Bn N k τ ny BY H≠0):
    let z:=fun i=>G i (Y,τ)
    let Z:=originalActiveAllGenusIndex g n Bn N k τ ny BY H
    let F:=actualCompleteJointFirstCoefficient z R g n H h u
    let F':=actualCompleteJointFirstCoefficient z R g n H probe u'
    let C:=actualCompleteJointMixedCoefficient z R g n H h u probe u'
    HasDerivAt (fun t=>actualFullJointIndexLogProbe g n Bn N k (actualExponentialTopologicalSource τ u t)
      (actual_exponential_chemical_source_nonzero ny t) (actual_exponential_chemical_source_balanced BY HB t)
      (localPhysicalChemicalHalfLift H Y (actualExponentialChemicalSource Y h) t) probe PB u')
      (C/Z-F*F'/Z^2) 0:=by
  let z:=fun i=>G i (Y,τ)
  let Z:=originalActiveAllGenusIndex g n Bn N k τ ny BY H
  let F:=actualCompleteJointFirstCoefficient z R g n H h u
  let F':=actualCompleteJointFirstCoefficient z R g n H probe u'
  let C:=actualCompleteJointMixedCoefficient z R g n H h u probe u'
  let f:=actualFullJointExponentialIndex g n Bn N k τ ny BY H h HB u
  let p(t:ℂ):ℂ:=actualFullJointIndexProbeDerivative g n Bn N k (actualExponentialTopologicalSource τ u t)
    (actual_exponential_chemical_source_nonzero ny t) (actual_exponential_chemical_source_balanced BY HB t)
    (localPhysicalChemicalHalfLift H Y (actualExponentialChemicalSource Y h) t) probe PB u'
  let S:={F:Flavors // (∀a,F a≠0)∧balanced F}
  let s₀:S:=⟨actualExponentialChemicalSource Y h 0,actual_exponential_chemical_source_nonzero ny 0,
    actual_exponential_chemical_source_balanced BY HB 0⟩
  let s:S:=⟨Y,ny,BY⟩
  have SE:s₀=s:=Subtype.ext (actual_exponential_chemical_source_at_zero Y h)
  have H0:localPhysicalChemicalHalfLift H Y (actualExponentialChemicalSource Y h) 0=H:=
    local_physical_chemical_lift_at_base (actual_exponential_chemical_source_at_zero Y h) ny
  have F0:f 0=Z:=by
    let e(q:S):ℂ:=originalActiveAllGenusIndex g n Bn N k τ q.property.1 q.property.2 H
    calc
      f 0=e s₀:=by unfold f actualFullJointExponentialIndex e s₀;rw [actual_exponential_topological_source_at_zero,H0]
      _=e s:=congrArg e SE
      _=Z:=rfl
  have fd:=actual_joint_full_index_probe_derivative_at_base G ny BY L (fun i=>(GS i).differentiableAt (by norm_num)) R Enum h HB u g n Bn
  have pp:=actual_joint_full_index_probe_derivative_at_base G ny BY L (fun i=>(GS i).differentiableAt (by norm_num)) R Enum probe PB u' g n Bn
  have FD:HasDerivAt f F 0:=by
    unfold F actualCompleteJointFirstCoefficient f
    simp_rw [←actual_cramer_drift_eq_physical (h:=h)]
    exact fd
  have P0:p 0=F':=by
    let e(q:S):ℂ:=actualFullJointIndexProbeDerivative g n Bn N k τ q.property.1 q.property.2 H probe PB u'
    calc
      p 0=e s₀:=by unfold p e s₀;rw [actual_exponential_topological_source_at_zero,H0]
      _=e s:=congrArg e SE
      _=F':=by
        unfold e s F' actualFullJointIndexProbeDerivative actualCompleteJointFirstCoefficient
        simp_rw [←actual_cramer_drift_eq_physical (h:=probe)]
        exact pp.deriv
  have PD:HasDerivAt p C 0:=actual_complete_joint_full_index_mixed_derivative G ny BY L GS R Enum h HB u probe PB u' g n Bn
  have E:=PD.fun_div FD (by rw [F0];exact NZ)
  rw [P0,F0] at E
  apply E.congr_deriv
  change (C*Z-F'*F)/Z^2=C/Z-F*F'/Z^2
  have nz:Z≠0:=NZ
  field_simp [nz] <;>ring

def actualComplexSignedExpectation {I:Type*}[Fintype I](W f:I→ℂ)(Z:ℂ):ℂ:=(∑i:I,W i*f i)/Z

theorem actual_complex_connected_hessian_formula {I:Type*}[Fintype I]
    (W ℓ ℓ' Hess:I→ℂ){Z:ℂ}(NZ:Z≠0):
    (∑i:I,W i*(ℓ i*ℓ' i+Hess i))/Z-
      (∑i:I,W i*ℓ i)*(∑i:I,W i*ℓ' i)/Z^2=
      actualComplexSignedExpectation W Hess Z+
        actualComplexSignedExpectation W (fun i=>ℓ i*ℓ' i) Z-
        actualComplexSignedExpectation W ℓ Z*actualComplexSignedExpectation W ℓ' Z:=by
  unfold actualComplexSignedExpectation
  simp only [mul_add,sum_add_distrib]
  field_simp [NZ] <;>ring

#print axioms actual_complete_joint_log_probe_mixed_derivative
#print axioms actual_complex_connected_hessian_formula
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
