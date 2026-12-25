import AdS4CFT3.ThermalHairModeEnergyFlux

/-!
# Endpoint balance and a no-solution test for the sourced BF problem

The renormalized on-shell energy of a homogeneous radial mode, including
the physical mixed boundary energy κ α², is α times its source j=κα−β.
A finite horizon self flux would subtract off precisely its horizon
reading. We obtain convergence in the product filter: the UV and IR
regulators are independently removable, with no correlated cutoff
and no prior integrability of the separate unrenormalized pieces.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

abbrev qBFPhysicalExhaustion (R : ℝ) : Filter (ℝ×ℝ) := (𝓝[>]R) ×ˢ atTop

variable {μ R κ J : ℝ} {D F U W f u : ℝ→ℝ} {z v : QBFTrace}

lemma qBF_cutoff_exterior (R : ℝ) :
    ∀ᶠ c : ℝ×ℝ in qBFPhysicalExhaustion R, R<c.1 ∧ c.1≤c.2 := by
  have L:Tendsto Prod.fst (qBFPhysicalExhaustion R) (𝓝[>]R):=tendsto_fst
  have H:Tendsto Prod.snd (qBFPhysicalExhaustion R) atTop:=tendsto_snd
  have K:∀ᶠ c : ℝ×ℝ in qBFPhysicalExhaustion R, c.1<R+1:=
    (tendsto_nhdsWithin_iff.mp L).1.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [L.eventually self_mem_nhdsWithin,K,H.eventually (eventually_ge_atTop (R+1))] with c p x y
  exact ⟨p,x.le.trans y⟩

theorem bf_onshell_robin_flux (A : QBFStabilityReference R μ D F U f z)
    (T : QBFQuadraticTrial R μ u v.source v.response) (S : QBFScalarTraceAt μ u v)
    (C : ContinuousOn W (Ioi R)) (E : QBFLoadedMode R D F (fun r=>(U r+W r)*u r) u)
    (B : Tendsto (qBFSelfFlux D F u) (𝓝[>]R) (𝓝 J)) :
    Tendsto (fun c : ℝ×ℝ=>qBFRadialForm μ κ v.source D F (fun r=>U r+W r) u c.1 c.2)
      (qBFPhysicalExhaustion R) (𝓝 (v.source*(κ*v.source-v.response)-J)) := by
  have L:Tendsto Prod.fst (qBFPhysicalExhaustion R) (𝓝[>]R):=tendsto_fst
  have H:Tendsto Prod.snd (qBFPhysicalExhaustion R) atTop:=tendsto_snd
  have h:=(((bf_self_flux_renormalized A.scale S A.metricTrace).comp H).sub (B.comp L)).add_const (κ*v.source^2)
  convert h.congr' ?_ using 1
  · congr 1; ring
  filter_upwards [qBF_cutoff_exterior R] with c p
  have I : [[c.1,c.2]]⊆Ioi R := by rw [uIcc_of_le p.2]; exact fun _ h=>p.1.trans_le h.1
  have M : ContinuousOn (qBFQuadraticDensity D F (fun r=>U r+W r) u) (Ioi R) :=
    (A.principalCont.mul (T.derivativeCont.pow 2)).add ((A.potentialCont.add C).mul (T.continuousOn.pow 2))
  unfold qBFRadialForm
  rw [qBFSelfFlux_slab p.1 p.2 E ((M.mono I).intervalIntegrable)]
  dsimp; ring

/-- Pointwise strictness excludes an on-shell zero source, rather than
assuming an eigenvalue sign rule for a Lorentzian boundary problem. -/
theorem bf_no_mode_of_positive_shift (A : QBFStabilityReference R μ D F U f z)
    (T : QBFQuadraticTrial R μ u v.source v.response) (S : QBFScalarTraceAt μ u v)
    (C : ContinuousOn W (Ioi R)) (P : ∀ r, R<r → 0<W r)
    (E : QBFLoadedMode R D F (fun r=>(U r+W r)*u r) u)
    (B : Tendsto (qBFSelfFlux D F u) (𝓝[>]R) (𝓝 0))
    (K : z.response/z.source≤κ) (V : v.response=κ*v.source) :
    ∀ r, R<r → u r=0 := by
  have h:=bf_onshell_robin_flux (κ:=κ) A T S C E B
  rw [V,sub_self,mul_zero,sub_zero] at h
  have q:=bf_positive_channel_strict A T C (fun r p=>(P r p).le) K
    (lo:=Prod.fst) (hi:=Prod.snd) (l:=qBFPhysicalExhaustion R) tendsto_fst tendsto_snd h
  intro r p
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (q.2 rfl r p)).resolve_left (P r p).ne')

/-- At a nonzero real drive a positive shift implies the passive sign
αj>0 for a nonzero field, with no assumed spectral representation. -/
theorem bf_shifted_drive_positive (A : QBFStabilityReference R μ D F U f z)
    (T : QBFQuadraticTrial R μ u v.source v.response) (S : QBFScalarTraceAt μ u v)
    (C : ContinuousOn W (Ioi R)) (P : ∀ r, R<r → 0<W r)
    (E : QBFLoadedMode R D F (fun r=>(U r+W r)*u r) u)
    (B : Tendsto (qBFSelfFlux D F u) (𝓝[>]R) (𝓝 0))
    (K : z.response/z.source≤κ) (N : ∃ r, R<r ∧ u r≠0) :
    0<v.source*(κ*v.source-v.response) := by
  have h:=bf_onshell_robin_flux (κ:=κ) A T S C E B
  rw [sub_zero] at h
  obtain ⟨n,e⟩:=bf_positive_channel_strict A T C (fun r p=>(P r p).le) K
    (lo:=Prod.fst) (hi:=Prod.snd) (l:=qBFPhysicalExhaustion R) tendsto_fst tendsto_snd h
  apply lt_of_le_of_ne n
  rintro h
  obtain ⟨r,p,u⟩:=N
  exact (mul_pos (P r p) (sq_pos_of_ne_zero u)).ne' (e h.symm r p)

#print axioms bf_onshell_robin_flux
#print axioms bf_no_mode_of_positive_shift
end
end AdS4CFT3.Scalar.Thermal
