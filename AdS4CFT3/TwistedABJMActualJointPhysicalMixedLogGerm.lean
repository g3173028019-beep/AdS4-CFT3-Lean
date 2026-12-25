import AdS4CFT3.TwistedABJMActualMixedChemicalHolonomyResponse
import AdS4CFT3.TwistedABJMActualJointFlavorHolonomyContinuation
/-! # Genuine joint two-source root-log germs and their mixed derivatives

The previously established true joint flavor/holonomy IFT
produces a C² local original Cartan branch G(Y,τ) through any
active root. At each nearby balanced physical point define
the actual logarithmic probe derivative by differentiating
G(Y e^{h's},τ e^{u's}) at s=0 and dividing by its nonzero
root coordinate. The exact finite source system identifies
this with the Cramer physical probe drift on the *actual*
germ, not a separately assumed differentiable drift path.
Then differentiation in a second exponential source direction
is precisely the symmetric microscopic mixed drift already
computed. This is an actual genuine mixed derivative of
local logarithmic holonomies, including arbitrary topological
source, without choosing a global logarithm branch. -/
noncomputable section
open scoped Classical Topology Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {N k:ℕ}{τ:ℂ}{Y:Flavors}{z:CoeffPoint N}

def actualJointExponentialSource(p:JointFlavorHolonomyParam)(h:Flavors)(u:ℂ)(t:ℂ):JointFlavorHolonomyParam:=
  (actualExponentialChemicalSource p.1 h t,actualExponentialTopologicalSource p.2 u t)

theorem actual_joint_exponential_source_at_zero(p:JointFlavorHolonomyParam)(h:Flavors)(u:ℂ):
    actualJointExponentialSource p h u 0=p:=by
  rcases p with ⟨Y,τ⟩
  simp only [actualJointExponentialSource,actual_exponential_chemical_source_at_zero,actual_exponential_topological_source_at_zero]

theorem actual_joint_exponential_source_derivative(p:JointFlavorHolonomyParam)(h:Flavors)(u:ℂ):
    HasDerivAt (actualJointExponentialSource p h u) ((fun a=>p.1 a*h a),p.2*u) 0:=by
  exact ((hasDerivAt_pi.mpr (actual_exponential_chemical_source_derivative p.1 h))).prodMk
    (actual_exponential_topological_source_derivative p.2 u)

def actualGermLogProbeDerivative(G:JointFlavorHolonomyParam→CoeffPoint N)
    (p:JointFlavorHolonomyParam)(h:Flavors)(u:ℂ)(a:CoeffIndex N):ℂ:=
  deriv (fun s:ℂ=>G (actualJointExponentialSource p h u s) a) 0/G p a

theorem actual_joint_branch_probe_derivative_at_base
    {G:JointFlavorHolonomyParam→CoeffPoint N}
    (G0:G (Y,τ)=z)(GD:DifferentiableAt ℂ G (Y,τ))(ny:∀a,Y a≠0)(BY:balanced Y)
    (R:ActiveOriginalVacuum k τ Y z)
    (GA:∀ᶠp:JointFlavorHolonomyParam in 𝓝 (Y,τ),balanced p.1→ActiveOriginalVacuum k p.2 p.1 (G p))
    (h:Flavors)(HB:∑a:Fin 4,h a=0)(u:ℂ):
    ∀a:CoeffIndex N,HasDerivAt (fun t=>G (actualJointExponentialSource (Y,τ) h u t) a)
      (z a*actualChemicalHolonomyDrift R h u a) 0:=by
  let Yt:=actualExponentialChemicalSource Y h
  let τt:=actualExponentialTopologicalSource τ u
  let p:=actualJointExponentialSource (Y,τ) h u
  let zt:=G∘p
  have Y0:Yt 0=Y:=actual_exponential_chemical_source_at_zero Y h
  have τ0:τt 0=τ:=actual_exponential_topological_source_at_zero τ u
  have p0:p 0=(Y,τ):=actual_joint_exponential_source_at_zero _ h u
  have z0:zt 0=z:=by change G (p 0)=z;rw [p0,G0]
  have pd:=actual_joint_exponential_source_derivative (Y,τ) h u
  have gd:DifferentiableAt ℂ G (p 0):=by rw [p0];exact GD
  have zd:DifferentiableAt ℂ zt 0:=gd.comp 0 pd.differentiableAt
  have pt:Tendsto p (𝓝 0) (𝓝 (Y,τ)):=by
    have T:Tendsto p (𝓝 0) (𝓝 (p 0)):=pd.continuousAt.tendsto
    rw [p0] at T
    exact T
  have A:∀ᶠt:ℂ in 𝓝 0,ActiveOriginalVacuum k (τt t) (Yt t) (zt t):=
    (pt.eventually GA).mono (fun t E=>E (actual_exponential_chemical_source_balanced BY HB t))
  let w(a:CoeffIndex N):ℂ:=deriv (fun t=>zt t a) 0/z a
  have V(a:CoeffIndex N):HasDerivAt (fun t=>zt t a) (z a*w a) 0:=by
    have F:=(hasDerivAt_pi.mp zd.hasDerivAt) a
    have nz:z a≠0:=by cases a with
      | inl i=>exact R.1.2.2.1.1 i
      | inr j=>exact R.1.2.2.1.2.1 j
    have E':DifferentiableAt ℂ (fun t=>zt t a) 0:=F.differentiableAt
    apply E'.hasDerivAt.congr_deriv
    unfold w
    field_simp [nz]
  have E:=actual_branch_chemical_holonomy_drift_identifies Y0 z0 τ0 ny
    (actual_exponential_chemical_source_derivative Y h) V (actual_exponential_topological_source_derivative τ u)
    R (A.mono (fun _ R=>R.1.2.2.2))
  intro a
  exact (V a).congr_deriv (by rw [E])

theorem actual_germ_log_probe_equals_Cramer
    {G:JointFlavorHolonomyParam→CoeffPoint N}
    (GD:DifferentiableAt ℂ G (Y,τ))(ny:∀a,Y a≠0)(BY:balanced Y)
    (R:ActiveOriginalVacuum k τ Y (G (Y,τ)))
    (GA:∀ᶠp:JointFlavorHolonomyParam in 𝓝 (Y,τ),balanced p.1→ActiveOriginalVacuum k p.2 p.1 (G p))
    (h:Flavors)(HB:∑a:Fin 4,h a=0)(u:ℂ)(a:CoeffIndex N):
    actualGermLogProbeDerivative G (Y,τ) h u a=actualCramerChemicalHolonomyDrift k Y (G (Y,τ)) h u a:=by
  have E:=actual_joint_branch_probe_derivative_at_base rfl GD ny BY R GA h HB u a
  unfold actualGermLogProbeDerivative
  rw [E.deriv,actual_cramer_drift_eq_physical R h u]
  have nz:G (Y,τ) a≠0:=by cases a with
    | inl i=>exact R.1.2.2.1.1 i
    | inr j=>exact R.1.2.2.1.2.1 j
  field_simp [nz]

theorem actual_joint_active_mixed_log_germ_derivative
    (ny:∀a,Y a≠0)(BY:balanced Y)(R:ActiveOriginalVacuum k τ Y z)
    (h:Flavors)(HB:∑a:Fin 4,h a=0)(u:ℂ)(probe:Flavors)(PB:∑a:Fin 4,probe a=0)(u':ℂ):
    ∃G:JointFlavorHolonomyParam→CoeffPoint N,
      G (Y,τ)=z∧ContDiffAt ℂ 2 G (Y,τ)∧
      (∀ᶠp:JointFlavorHolonomyParam in 𝓝 (Y,τ),balanced p.1→ActiveOriginalVacuum k p.2 p.1 (G p))∧
      ∀i:CoeffIndex N,HasDerivAt
        (fun t=>actualGermLogProbeDerivative G (actualJointExponentialSource (Y,τ) h u t) probe u' i)
        (actualMixedChemicalHolonomyDrift R h u probe u' i) 0:=by
  obtain ⟨G,G0,Gs,GA,GU⟩:=actual_joint_active_original_continuation ny BY z R
  refine ⟨G,G0,Gs,GA,?_⟩
  let p:=actualJointExponentialSource (Y,τ) h u
  let Yt:=actualExponentialChemicalSource Y h
  let τt:=actualExponentialTopologicalSource τ u
  let zt:=G∘p
  have p0:p 0=(Y,τ):=actual_joint_exponential_source_at_zero _ h u
  have pt:Tendsto p (𝓝 0) (𝓝 (Y,τ)):=by
    have T:Tendsto p (𝓝 0) (𝓝 (p 0)):=(actual_joint_exponential_source_derivative (Y,τ) h u).continuousAt.tendsto
    rw [p0] at T
    exact T
  have z0:zt 0=z:=by change G (p 0)=z;rw [p0,G0]
  have A:∀ᶠt:ℂ in 𝓝 0,ActiveOriginalVacuum k (τt t) (Yt t) (zt t):=
    (pt.eventually GA).mono (fun t E=>E (actual_exponential_chemical_source_balanced BY HB t))
  have V:=actual_joint_branch_probe_derivative_at_base G0 (Gs.differentiableAt (by norm_num)) ny BY R GA h HB u
  have E(i:CoeffIndex N):HasDerivAt (fun t=>actualCramerChemicalHolonomyDrift k (Yt t) (zt t) probe u' i)
      (actualMixedChemicalHolonomyDrift R h u probe u' i) 0:=
    actual_mixed_chemical_holonomy_probe_derivative (actual_exponential_chemical_source_at_zero Y h) z0
      (actual_exponential_topological_source_at_zero τ u) ny (actual_exponential_chemical_source_derivative Y h) R V
      (actual_exponential_topological_source_derivative τ u) A probe u' i
  have Gnear:∀ᶠq:JointFlavorHolonomyParam in 𝓝 (Y,τ),ContDiffAt ℂ 2 G q:=Gs.eventually (by norm_num)
  intro i
  apply (E i).congr_of_eventuallyEq
  filter_upwards [A,pt.eventually Gnear,pt.eventually GA.eventually_nhds] with t R' Gd Ga
  have J:=actual_germ_log_probe_equals_Cramer (G:=G) (Y:=Yt t) (τ:=τt t) (k:=k)
    (Gd.differentiableAt (by norm_num)) (actual_exponential_chemical_source_nonzero ny t)
    (actual_exponential_chemical_source_balanced BY HB t) R' Ga probe PB u' i
  exact J

#print axioms actual_germ_log_probe_equals_Cramer
#print axioms actual_joint_active_mixed_log_germ_derivative
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
