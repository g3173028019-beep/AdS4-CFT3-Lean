import AdS4CFT3.ThermalHairEndpointJets
import AdS4CFT3.ThermalHairVariationalBoundary
/-!
# Differentiating the finite part, without interchanging limits

The co-moving cutoff label u is independent of the parameter s. The
potentially divergent terms can be combined *before* taking a derivative
by the exact mass constraint. They leave a product of a regular continuous
Banach profile with one universal inverse-log coefficient. Its s derivative
has a genuine finite trace of its own. This identifies the derivative
of the renormalized energy, in contrast with merely proving that the
varied cutoff mass converges. The physical fixed-r and fixed-u derivatives
are related separately, through the radial dilation identity.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

/-- Continuous Banach profiles provide actual UV jets. No radial Hölder
rate and no differentiability in the radial direction are required. -/
lemma qUVJet_profile {b : ℝ} {k : ℝ → QProfile} (D : DifferentiableAt ℝ k b) :
    QUVJet (fun u s => qEvaluate (k s) u) (fun s => qEvUV (k s)) b := by
  have V (w : QProfile) : Tendsto (qEvaluate w) (𝓝[>]0) (𝓝 (qEvUV w)) := by
    have H := ((qEvaluate_cont w).continuousAt (x:=0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    rwa [show qEvaluate w 0 = qEvUV w from qEvaluate_apply w qUZero] at H
  have C (u : ℝ) :
      HasDerivAt (fun s => qEvaluate (k s) u) (qEvaluate (deriv k b) u) b :=
    (qClEv u).hasFDerivAt.comp_hasDerivAt b D.hasDerivAt
  have E := qEvUV.hasFDerivAt.comp_hasDerivAt b D.hasDerivAt
  refine ⟨V _,Eventually.of_forall (fun u => (C u).differentiableAt),E.differentiableAt,?_⟩
  change Tendsto _ _ (𝓝 (deriv (⇑qEvUV ∘ k) b))
  rw [E.deriv]
  exact (V _).congr' (Eventually.of_forall fun u => (C u).deriv.symm)

/-- Finite scheme coefficient *after* combining the local counterterm with
the ground-state subtraction. Only the combination has a finite trace. -/
def qUVSchemeKernel (ℓ u : ℝ) : ℝ :=
  ((3/4-(1-u)*qLogSlope u)-1/(2*(qLarge u+ℓ)))*(qRed u)^2

lemma qUVScheme_value (ℓ : ℝ) :
    Tendsto (qUVSchemeKernel ℓ) (𝓝[>]0) (𝓝 ((ℓ-3*Real.log 2)/2)) := by
  have H := (finite_counterterm_conversion (h:=fun _ => (1:ℝ)) continuousOn_const ℓ).neg
  convert H.congr' (show
      (fun u => -(qCounter (fun _ => 1) u-qLogCounter ℓ (qFromRatio (fun _ => 1)) u)) =ᶠ[𝓝[>]0]
      qUVSchemeKernel ℓ from by
    filter_upwards [self_mem_nhdsWithin] with u U
    have P : 0 < u := U
    rw [qCounter,qMass_independent P,qLogCounter,qFromRatio,qStatic,qUVSchemeKernel]
    field_simp [(Real.rpow_pos_of_pos P (3/4:ℝ)).ne'] <;> ring) using 1 <;>
    first | rfl | congr 1 <;> ring

lemma qUVScheme_jet {b : ℝ} {ℓ : ℝ → ℝ} (D : DifferentiableAt ℝ ℓ b) :
    QUVJet (fun u s => qUVSchemeKernel (ℓ s) u) (fun s => (ℓ s-3*Real.log 2)/2) b :=
  qUVInverseLogShift D qLarge_top (qRed_over_offset (ℓ b)) (qUVScheme_value (ℓ b))

def qSchemeScale (μ : ℝ) (R : ℝ → ℝ) (s : ℝ) : ℝ := Real.log (R s/μ)

lemma qSchemeScale_jet {μ b : ℝ} {R : ℝ → ℝ} (U : 0 < μ) (A : 0 < R b)
    (D : DifferentiableAt ℝ R b) :
    HasDerivAt (qSchemeScale μ R) (deriv R b/R b) b := by
  apply ((Real.hasDerivAt_log (div_pos A U).ne').comp b (D.hasDerivAt.div_const μ)).congr_deriv
  field_simp [U.ne',A.ne']

def qComovingCut (μ g γ : ℝ) (R a c : ℝ → ℝ) (y : ℝ → QSY) (u s : ℝ) : ℝ :=
  qPMC g γ R a c y s u/γ+
    (R s)^3*qLogCounter (qSchemeScale μ R s) (qPVC a y s) u

/-- The physical renormalized energy excluding the mixed boundary
potential. The finite logarithmic shift and the mass remainder have
independent origins. -/
def qFamilyRenEnergy (μ γ : ℝ) (R a : ℝ → ℝ) (y : ℝ → QSY) (s : ℝ) : ℝ :=
  qVacMass (R s)/γ+(R s)^3*
    ((a s)^4*qEvUV (y s).2/γ+
      ((qSchemeScale μ R s-3*Real.log 2)/2)*(a s)^2)

lemma qComovingCut_factor {μ g γ s u : ℝ} {R a c : ℝ → ℝ} {y : ℝ → QSY}
    (Y : γ ≠ 0) (E : y s = qFreeStep g γ (c s) ((a s)^2,y s))
    (U : u ∈ Ioo (0:ℝ) 1) :
    qComovingCut μ g γ R a c y u s =
      qVacMass (R s)/γ+(R s)^3*(
        ((1-u)*(a s)^4*qEvaluate (y s).2 u)/γ+
        qUVSchemeKernel (qSchemeScale μ R s) u*(qEvaluate (qRatioP (a s) (y s)) u)^2) := by
  have I := Ioo_subset_Icc_self U
  rw [qComovingCut,qPMC,qPM0,qPVC,qFree_mass_value g γ (a s) (c s) E ⟨U.1,U.2.le⟩,
    qRatioP_eval _ _ I, qEvalP_at _ I]
  let w : QSD := ((a s)^2,y s)
  let e : QInterval := ⟨u,I⟩
  have H : qHairH (a s) (y s).1 u = a s * qHSection w e := by
    unfold qHairH
    exact congrArg (fun t => a s*t) (qHExt_evaluate (a s ^ 2) (y s) e)
  unfold qLogCounter qHairField qFromRatio qStatic qUVSchemeKernel
  rw [H]
  field_simp [Y,(Real.rpow_pos_of_pos U.1 (3/4:ℝ)).ne'] <;> ring

/-- Both independent limits: the finite energy itself, and its *actual*
co-moving cutoff parameter derivative. No informal differentiation of
the UV limit and no additional equation of state are used. -/
theorem comoving_finite_part_first_jet
    {g γ μ b : ℝ} {R a c : ℝ → ℝ} {y : ℝ → QSY}
    (P : QHairPath g γ R a c y b) (U : 0 < μ) (Y : γ ≠ 0) :
    QUVJet (qComovingCut μ g γ R a c y) (qFamilyRenEnergy μ γ R a y) b := by
  have A := QUVJet.param P.ad
  have D := QUVJet.param P.rd
  have VM := QUVJet.param ((qVacMass_jet (R b)).differentiableAt.comp b P.rd)
  have N := qUVJet_profile (differentiableAt_snd.comp b P.yd)
  have h := qUVJet_profile (qRatioP_diff P.ad P.yd)
  have k := qUVScheme_jet (qSchemeScale_jet U P.radius P.rd).differentiableAt
  have Cut : QUVJet (fun u _ : ℝ => 1-u) (fun _ => (1:ℝ)) b := by
    apply QUVJet.radial
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))).const_sub 1)
  have X := (VM.div_const γ).add
    ((D.pow 3).mul (((((Cut.mul (A.pow 4)).mul N).div_const γ)).add (k.mul (h.pow 2))))
  apply X.congr
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u I
    filter_upwards [P.eqn] with s S
    exact qComovingCut_factor Y S.1 I
  · filter_upwards with s
    simp only [one_mul,qRatioP_uv]
    rfl

/-- The value of the physical source-squared term is independent of u,
but its variation must be retained for a running boundary coupling. -/
theorem comoving_mixed_finite_part_first_jet
    {g γ μ b : ℝ} {R a c κ : ℝ → ℝ} {y : ℝ → QSY}
    (P : QHairPath g γ R a c y b) (U : 0 < μ) (Y : γ ≠ 0)
    (Dκ : DifferentiableAt ℝ κ b) :
    QUVJet (fun u s => qComovingCut μ g γ R a c y u s+
          κ s*(qFamilyAlpha R a s)^2/2)
      (fun s => qFamilyRenEnergy μ γ R a y s+
          κ s*(qFamilyAlpha R a s)^2/2) b :=
  (comoving_finite_part_first_jet P U Y).add
    (((QUVJet.param Dκ).mul ((QUVJet.param
      (qFamilyAlpha_jet P.rd P.radius P.ad).differentiableAt).pow 2)).div_const 2)

#print axioms comoving_finite_part_first_jet
#print axioms comoving_mixed_finite_part_first_jet
end
end AdS4CFT3.Scalar.Thermal
