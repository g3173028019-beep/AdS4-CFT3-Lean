import AdS4CFT3.ThermalHairCoupledTransferTip

/-!
# Local transfer uniqueness for variable and sign-changing wave potentials

A horizon limit for the reduced potential and continuity on the open
exterior bound it on each finite radial interval, with no need for a
global UV potential bound. This matters on a fully backreacting hairy
branch where U contains a differentiated gravitational stress. The
weighted energy thus propagates vanishing tip data through *every*
finite exterior interval.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

structure QWaveTransferRegular (R : ℝ) (D F U : ℝ→ℝ) : Prop where
  speedJet : ∀ r,R<r → DifferentiableAt ℝ (qArealSpeed D F) r
  potentialCont : ContinuousOn (qWaveRWK D F U) (Ioi R)
  potentialTip : ∃ k : ℝ,Tendsto (qWaveRWK D F U) (𝓝[>]R) (𝓝 k)

lemma qWave_finite_slab_bound {R k : ℝ} {K : ℝ→ℝ}
    (C : ContinuousOn K (Ioi R)) (L : Tendsto K (𝓝[>]R) (𝓝 k)) (b : ℝ) :
    ∃ cap : ℝ, ∀ r∈Ioc R b, |K r|≤cap := by
  obtain ⟨d,p,h⟩:=mem_nhdsGT_iff_exists_Ioc_subset.mp
    (L.abs.eventually (Iio_mem_nhds (by linarith : |k| < |k|+1)))
  obtain ⟨m,M⟩:=(isCompact_Icc (a:=d) (b:=b)).bddAbove_image (C.abs.mono fun x xh=>p.trans_le xh.1)
  refine ⟨max (|k|+1) m,?_⟩
  intro r q
  by_cases g:r≤d
  · exact (le_of_lt (h ⟨q.1,g⟩)).trans (le_max_left _ _)
  · exact (M ⟨r,⟨(not_le.mp g).le,q.2⟩,rfl⟩).trans (le_max_right _ _)

lemma qWave_zero_tip_on_slab {R b C : ℝ} {e : ℝ→ℝ} (p : R<b)
    (D : ∀ r,R<r → DifferentiableAt ℝ e r) (L : Tendsto e (𝓝[>]R) (𝓝 0))
    (B : ∀ r∈Ioc R b,deriv e r≤C*e r) (E : 0≤e b) : e b=0 := by
  let h:=fun x=>Real.exp (-C*(x-R))*e x
  have J (x : ℝ) (q : R<x) : HasDerivAt h (Real.exp (-C*(x-R))*(-C)*e x+Real.exp (-C*(x-R))*deriv e x) x:=
    (qRW_exponential_jet R (-C) x).fun_mul (D x q).hasDerivAt
  have T:AntitoneOn h (Ioc R b):=by
    apply antitoneOn_of_deriv_nonpos (convex_Ioc R b)
    · exact fun x q=>(J x q.1).continuousAt.continuousWithinAt
    · exact fun x q=>(J x (interior_subset q).1).differentiableAt.differentiableWithinAt
    · intro x q; have g:=interior_subset q
      rw [(J x g.1).deriv]
      linarith only [mul_nonneg (Real.exp_pos (-C*(x-R))).le (sub_nonneg.mpr (B x g))]
  have G:=((qRW_exponential_jet R (-C) R).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi R))).mul L
  have H:Tendsto h (𝓝[>]R) (𝓝 0):=by simpa only [mul_zero] using G
  have V:h b≤0:=by
    apply ge_of_tendsto H; filter_upwards [Ioo_mem_nhdsGT p] with x q using T ⟨q.1,q.2.le⟩ ⟨p,le_rfl⟩ q.2.le
  have B : e b≤0:=by
    by_contra! bad
    exact (not_lt_of_ge V) (mul_pos (Real.exp_pos (-C*(b-R))) bad)
  exact le_antisymm B E

theorem qWave_coupled_zero_tip {R ω a b : ℝ} {D F U u v : ℝ→ℝ}
    (A : QArealOpticalEnd R D F) (T : QWaveTransferRegular R D F U) (O : ω≠0)
    (Q : QArealWavePair R 0 ω D F U u v) (I : QArealIngoingPair R 0 ω D F u v a b)
    (N : a=0 ∧ b=0) : ∀ r,R<r → u r=0 ∧ v r=0 := by
  obtain ⟨k,L⟩:=T.potentialTip
  obtain ⟨x,y⟩:=qWave_scattering_axis Q
  have E:=qWave_energy_tip A I; rw [N.1,N.2] at E; simp only [zero_pow (by decide : (2:ℕ)≠0),add_zero,mul_zero] at E
  intro r p
  obtain ⟨cap,C⟩:=qWave_finite_slab_bound T.potentialCont L r
  have d (t : ℝ) (h : R<t) : DifferentiableAt ℝ (qWavePairEnergy ω D F u v) t :=
    ((qWaveEnergy_jet A h (T.speedJet t h) x).fun_add (qWaveEnergy_jet A h (T.speedJet t h) y)).differentiableAt
  have nx:=qWaveEnergy_nonneg ω D F u r
  have ny:=qWaveEnergy_nonneg ω D F v r
  have H:=qWave_zero_tip_on_slab (C:=cap/|ω|) p d E (fun t h=>(le_abs_self _).trans
    (qWavePairEnergy_abs_bound A h.1 O (T.speedJet t h.1) Q (C t h))) (add_nonneg nx ny)
  unfold qWavePairEnergy at H
  exact ⟨qWaveEnergy_null D F u O (A.radius.trans p).ne' (by linarith),
    qWaveEnergy_null D F v O (A.radius.trans p).ne' (by linarith)⟩

#print axioms qWave_coupled_zero_tip
end
end AdS4CFT3.Scalar.Thermal
