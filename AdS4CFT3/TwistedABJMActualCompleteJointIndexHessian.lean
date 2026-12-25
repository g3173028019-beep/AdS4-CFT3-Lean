import AdS4CFT3.TwistedABJMActualAllGenusMixedOrbitalWeight
import AdS4CFT3.TwistedABJMActualJointPhysicalMixedLogGerm
/-! # Complete genuine joint chemical/topological index Hessian

Under a complete local enumeration of all actual active
original Weyl roots by smooth joint branches G_i(Y,τ),
(not merely continuation of a selected root), the signed
physical probe index derivative is the finite sum of true
W_i ℓ_i. Differentiating it in a second balanced source
direction gives the full signed sum
   Σ_i W_i (ℓ_{1i} ℓ_{2i} + H_{12i})
with the actual unsquared determinant, both ordered vector
Weyl factors, every Ramond pair, and true microscopic mixed
root-log drift. Exact local physical half lifts through the
base are used, and arbitrary integral genus-compatible flux.
No division by Z or assumption of positive weights. The
complete joint local enumeration hypothesis is explicit;
active individual IFT branches alone do not establish it
at arbitrary rank where distant escaping roots may occur. -/
noncomputable section
open scoped Classical Topology Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

def ActualJointSpectrumEnumeration {I:Type*}(G:I→JointFlavorHolonomyParam→CoeffPoint N)
    (p:JointFlavorHolonomyParam):Prop:=
  ∃A:∀i:I,ActiveOriginalVacuum k p.2 p.1 (G i p),
    Function.Bijective (fun i:I=>(Quotient.mk (activeWeylSetoid N k p.2 p.1)
      (⟨G i p,A i⟩:ActiveOriginalPoint N k p.2 p.1)))

def actualFullJointExponentialIndex(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (N k:ℕ)(τ:ℂ)(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors)(h:Flavors)(HB:∑a:Fin 4,h a=0)(u:ℂ)(s:ℂ):ℂ:=
  originalActiveAllGenusIndex g n Bn N k (actualExponentialTopologicalSource τ u s)
    (actual_exponential_chemical_source_nonzero ny s) (actual_exponential_chemical_source_balanced B HB s)
    (localPhysicalChemicalHalfLift H Y (actualExponentialChemicalSource Y h) s)

def actualFullJointIndexProbeDerivative(g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ)))
    (N k:ℕ)(τ:ℂ)(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors)(h:Flavors)(HB:∑a:Fin 4,h a=0)(u:ℂ):ℂ:=
  deriv (actualFullJointExponentialIndex g n Bn N k τ ny B H h HB u) 0

theorem actual_joint_full_index_probe_derivative_at_base {I:Type*}[Fintype I]
    (G:I→JointFlavorHolonomyParam→CoeffPoint N)(ny:∀a,Y a≠0)(BY:balanced Y)(L:PhysicalHalfLift Y H)
    (GD:∀i:I,DifferentiableAt ℂ (G i) (Y,τ))
    (R:∀i:I,ActiveOriginalVacuum k τ Y (G i (Y,τ)))
    (Enum:∀ᶠp:JointFlavorHolonomyParam in 𝓝 (Y,τ),balanced p.1→ActualJointSpectrumEnumeration (k:=k) G p)
    (h:Flavors)(HB:∑a:Fin 4,h a=0)(u:ℂ)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    HasDerivAt (actualFullJointExponentialIndex g n Bn N k τ ny BY H h HB u)
      (∑i:I,rootRepresentativeWeight g n k τ Y H (G i (Y,τ))*
        actualAllGenusSquaredOrbitalLogRate g n k Y (G i (Y,τ)) (actualCramerChemicalHolonomyDrift k Y (G i (Y,τ)) h u) h) 0:=by
  let p:=actualJointExponentialSource (Y,τ) h u
  let Yt:=actualExponentialChemicalSource Y h
  let τt:=actualExponentialTopologicalSource τ u
  let z(i:I):CoeffPoint N:=G i (Y,τ)
  let zt(i:I)(s:ℂ):CoeffPoint N:=G i (p s)
  let w(i:I):CoeffPoint N:=actualChemicalHolonomyDrift (R i) h u
  have p0:p 0=(Y,τ):=actual_joint_exponential_source_at_zero _ h u
  have Z0(i:I):zt i 0=z i:=by change G i (p 0)=_;rw [p0]
  have pt:Tendsto p (𝓝 0) (𝓝 (Y,τ)):=by
    have T:Tendsto p (𝓝 0) (𝓝 (p 0)):=(actual_joint_exponential_source_derivative (Y,τ) h u).continuousAt.tendsto
    rw [p0] at T;exact T
  have GA(i:I):∀ᶠq:JointFlavorHolonomyParam in 𝓝 (Y,τ),balanced q.1→ActiveOriginalVacuum k q.2 q.1 (G i q):=by
    filter_upwards [Enum] with q E C
    obtain ⟨A,_⟩:=E C
    exact A i
  have V(i:I)(a:CoeffIndex N):HasDerivAt (fun t=>zt i t a) (z i a*w i a) 0:=
    actual_joint_branch_probe_derivative_at_base rfl (GD i) ny BY (R i) (GA i) h HB u a
  have EE:∀ᶠs:ℂ in 𝓝 0,∃A:∀i:I,ActiveOriginalVacuum k (τt s) (Yt s) (zt i s),
      Function.Bijective (fun i:I=>(Quotient.mk (activeWeylSetoid N k (τt s) (Yt s))
        (⟨zt i s,A i⟩:ActiveOriginalPoint N k (τt s) (Yt s)))):=by
    filter_upwards [pt.eventually Enum] with t E
    exact E (actual_exponential_chemical_source_balanced BY HB t)
  have E:=(actual_complete_local_index_source_response (actual_exponential_chemical_source_at_zero Y h)
    (actual_exponential_topological_source_at_zero τ u) L (actual_exponential_chemical_source_nonzero ny)
    (actual_exponential_chemical_source_balanced BY HB) (actual_exponential_chemical_source_derivative Y h)
    (actual_exponential_topological_source_derivative τ u) z w zt Z0 V R EE g n Bn).2
  simp_rw [actual_all_genus_squared_orbital_log_rate_eq g n k L,←actual_cramer_drift_eq_physical (h:=h)] at E
  exact E

theorem actual_complete_joint_full_index_mixed_derivative {I:Type*}[Fintype I]
    (G:I→JointFlavorHolonomyParam→CoeffPoint N)(ny:∀a,Y a≠0)(BY:balanced Y)(L:PhysicalHalfLift Y H)
    (GS:∀i:I,ContDiffAt ℂ 2 (G i) (Y,τ))
    (R:∀i:I,ActiveOriginalVacuum k τ Y (G i (Y,τ)))
    (Enum:∀ᶠp:JointFlavorHolonomyParam in 𝓝 (Y,τ),balanced p.1→ActualJointSpectrumEnumeration (k:=k) G p)
    (h:Flavors)(HB:∑a:Fin 4,h a=0)(u:ℂ)(probe:Flavors)(PB:∑a:Fin 4,probe a=0)(u':ℂ)
    (g:ℕ)(n:Fin 4→ℤ)(Bn:∑a:Fin 4,n a=2*(1-(g:ℤ))):
    HasDerivAt (fun t=>actualFullJointIndexProbeDerivative g n Bn N k (actualExponentialTopologicalSource τ u t)
      (actual_exponential_chemical_source_nonzero ny t) (actual_exponential_chemical_source_balanced BY HB t)
      (localPhysicalChemicalHalfLift H Y (actualExponentialChemicalSource Y h) t) probe PB u')
      (∑i:I,actualPhysicalAllGenusMixedWeightRate g n H (R i) h u probe u') 0:=by
  let p:=actualJointExponentialSource (Y,τ) h u
  let Yt:=actualExponentialChemicalSource Y h
  let τt:=actualExponentialTopologicalSource τ u
  let Ht:=localPhysicalChemicalHalfLift H Y Yt
  let z(i:I):CoeffPoint N:=G i (Y,τ)
  let zt(i:I)(s:ℂ):CoeffPoint N:=G i (p s)
  have p0:p 0=(Y,τ):=actual_joint_exponential_source_at_zero _ h u
  have Z0(i:I):zt i 0=z i:=by change G i (p 0)=_;rw [p0]
  have pt:Tendsto p (𝓝 0) (𝓝 (Y,τ)):=by
    have T:Tendsto p (𝓝 0) (𝓝 (p 0)):=(actual_joint_exponential_source_derivative (Y,τ) h u).continuousAt.tendsto
    rw [p0] at T;exact T
  have GA(i:I):∀ᶠq:JointFlavorHolonomyParam in 𝓝 (Y,τ),balanced q.1→ActiveOriginalVacuum k q.2 q.1 (G i q):=by
    filter_upwards [Enum] with q E C
    obtain ⟨A,_⟩:=E C
    exact A i
  have V(i:I)(a:CoeffIndex N):HasDerivAt (fun t=>zt i t a) (z i a*actualChemicalHolonomyDrift (R i) h u a) 0:=
    actual_joint_branch_probe_derivative_at_base rfl ((GS i).differentiableAt (by norm_num)) ny BY (R i) (GA i) h HB u a
  have B(i:I):∀ᶠt:ℂ in 𝓝 0,ActiveOriginalVacuum k (τt t) (Yt t) (zt i t):=
    (pt.eventually (GA i)).mono (fun t E=>E (actual_exponential_chemical_source_balanced BY HB t))
  have Hvalid:∀ᶠt:ℂ in 𝓝 0,PhysicalHalfLift (Yt t) (Ht t):=
    local_physical_chemical_half_lift_eventual (actual_exponential_chemical_source_at_zero Y h) ny L
      (actual_exponential_chemical_source_derivative Y h) (Eventually.of_forall (actual_exponential_chemical_source_balanced BY HB))
  let F(i:I)(t:ℂ):ℂ:=rootRepresentativeWeight g n k (τt t) (Yt t) (Ht t) (zt i t)*
    actualAllGenusSquaredOrbitalLogRate g n k (Yt t) (zt i t) (actualCramerChemicalHolonomyDrift k (Yt t) (zt i t) probe u') probe
  have D(i:I):HasDerivAt (F i) (actualPhysicalAllGenusMixedWeightRate g n H (R i) h u probe u') 0:=
    actual_active_all_genus_mixed_weight_derivative (actual_exponential_chemical_source_at_zero Y h) (Z0 i)
      (actual_exponential_topological_source_at_zero τ u) ny L (actual_exponential_chemical_source_derivative Y h)
      (R i) (V i) (actual_exponential_topological_source_derivative τ u) (B i) probe u' g n Bn
  have GSnear:∀ᶠq:JointFlavorHolonomyParam in 𝓝 (Y,τ),∀i:I,ContDiffAt ℂ 2 (G i) q:=
    Filter.eventually_all.mpr (fun i=>(GS i).eventually (by norm_num))
  have Bnear:∀ᶠt:ℂ in 𝓝 0,∀i:I,ActiveOriginalVacuum k (τt t) (Yt t) (zt i t):=
    Filter.eventually_all.mpr B
  apply (HasDerivAt.fun_sum (fun i _=>D i)).congr_of_eventuallyEq
  filter_upwards [pt.eventually GSnear,pt.eventually Enum.eventually_nhds,Hvalid,Bnear] with t Gd En Ht' Rt
  have E:=actual_joint_full_index_probe_derivative_at_base G (actual_exponential_chemical_source_nonzero ny t)
    (actual_exponential_chemical_source_balanced BY HB t) Ht' (fun i=>(Gd i).differentiableAt (by norm_num)) Rt En
    probe PB u' g n Bn
  change actualFullJointIndexProbeDerivative g n Bn N k (τt t) _ _ (Ht t) probe PB u'=∑i:I,F i t
  unfold actualFullJointIndexProbeDerivative
  exact E.deriv

#print axioms actual_joint_full_index_probe_derivative_at_base
#print axioms actual_complete_joint_full_index_mixed_derivative
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
