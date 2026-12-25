import AdS4CFT3.ThermalHairCoupledFrequencyFlux

/-!
# Real positive Laplace-axis exclusion for the backreacted master operator

No time-dependent test-space hypothesis is inherited from the static
Hessian theorem. Starting from the ingoing scalar and its optical
momentum we prove the horizon self-flux limit and build a legitimate
quadratic-form trial. The positive shift s²r²/(DF) then excludes an
actual homogeneous dynamical solution even when κ equals the static
neutral threshold.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

lemma qOpt_real_ends {R s a b : ℝ} {D F u v : ℝ→ℝ} (A : QArealOpticalEnd R D F)
    (S : 0<s) (I : QArealIngoingPair R s 0 D F u v a b) :
    Tendsto u (𝓝[>]R) (𝓝 0) ∧ Tendsto v (𝓝[>]R) (𝓝 0) ∧
      Tendsto (qBFRadialMomentum D F u) (𝓝[>]R) (𝓝 0) ∧ Tendsto (qBFRadialMomentum D F v) (𝓝[>]R) (𝓝 0) := by
  obtain ⟨h,k,H,K,X,Y,Z⟩:=I
  obtain ⟨_,hd,_,dh⟩:=H.tip
  obtain ⟨_,kd,_,dk⟩:=K.tip
  have E:=qOptEnvelope_tip A S
  have V:Tendsto (fun r : ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have U:=E.mul X; have B:=E.mul Y
  have Xp:=((V.pow 2).mul E).mul ((X.const_mul s).add (A.tip_zero.mul dh))
  have Yp:=((V.pow 2).mul E).mul ((Y.const_mul s).add (A.tip_zero.mul dk))
  simp only [zero_mul,mul_zero,add_zero] at U B Xp Yp
  refine ⟨U.congr' ?_,B.congr' ?_,Xp.congr' ?_,Yp.congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r p
    simpa [qOptX,qEFRotX,qOptPhase] using (Z r p).1.symm
  · filter_upwards [self_mem_nhdsWithin] with r p
    simpa [qOptY,qEFRotY,qOptPhase] using (Z r p).2.symm
  · filter_upwards [self_mem_nhdsWithin] with r p
    simpa [qEFRotX,qOptPhase,qOptPReal] using (qOpt_momenta A p (H.diff r p) (K.diff r p) Z).1.symm
  · filter_upwards [self_mem_nhdsWithin] with r p
    simpa [qEFRotY,qOptPhase,qOptPImag] using (qOpt_momenta A p (H.diff r p) (K.diff r p) Z).2.symm

lemma qAreal_loaded_trial {R μ uh : ℝ} {D F U f g u : ℝ→ℝ} {z x : QBFTrace}
    (A : QArealOpticalEnd R D F) (T : QBFStabilityReference R μ D F U f z)
    (Q : QBFLoadedMode R D F g u) (I : Tendsto u (𝓝[>]R) (𝓝 uh)) (X : QBFScalarTraceAt μ u x) :
    QBFQuadraticTrial R μ u x.source x.response := by
  refine ⟨Q.scalar,?_,⟨uh,I⟩,X.response⟩
  have J:ContinuousOn (qBFRadialMomentum D F u) (Ioi R):=
    fun r p=>(Q.equation r p).continuousAt.continuousWithinAt
  have N (r : ℝ) (p : r∈Ioi R):qBFJacobiPrincipal D F r≠0:=by
    unfold qBFJacobiPrincipal; rw [mul_right_comm]
    exact (mul_pos (A.positive r p) (sq_pos_of_pos (A.radius.trans p))).ne'
  apply (J.div T.principalCont N).congr
  intro r p
  change deriv u r=(qBFJacobiPrincipal D F r*deriv u r)/(qBFJacobiPrincipal D F r)
  rw [mul_div_cancel_left₀ _ (N r p)]

def qArealLaplaceShift (D F : ℝ→ℝ) (s r : ℝ) := s^2*qArealTimeWeight D F r

lemma qAreal_real_axes {R s : ℝ} {D F U u v : ℝ→ℝ} (Q : QArealWavePair R s 0 D F U u v) :
    QBFLoadedMode R D F (fun r=>(U r+qArealLaplaceShift D F s r)*u r) u ∧
    QBFLoadedMode R D F (fun r=>(U r+qArealLaplaceShift D F s r)*v r) v := by
  have X:qArealLoadX D F U s 0 u v=(fun r=>(U r+qArealLaplaceShift D F s r)*u r) := by
    funext r; unfold qArealLoadX qKGSecondX qArealLaplaceShift; ring
  have Y:qArealLoadY D F U s 0 u v=(fun r=>(U r+qArealLaplaceShift D F s r)*v r) := by
    funext r; unfold qArealLoadY qKGSecondY qArealLaplaceShift; ring
  rw [←X,←Y]; exact ⟨Q.x,Q.y⟩

theorem qAreal_homogeneous_growth_excluded {R μ κ s ω a b : ℝ} {D F U f u v : ℝ→ℝ} {z x y : QBFTrace}
    (A : QArealOpticalEnd R D F) (T : QBFStabilityReference R μ D F U f z) (K : z.response/z.source≤κ)
    (S : 0<s) (Q : QArealWavePair R s ω D F U u v) (I : QArealIngoingPair R s ω D F u v a b)
    (X : QBFScalarTraceAt μ u x) (Y : QBFScalarTraceAt μ v y)
    (BX : x.response=κ*x.source) (BY : y.response=κ*y.source) : ∀ r,R<r → u r=0 ∧ v r=0 := by
  by_cases O:ω=0
  · subst ω
    obtain ⟨xu,yv⟩:=qAreal_real_axes Q
    obtain ⟨i,j,m,n⟩:=qOpt_real_ends A S I
    have e (w : ℝ→ℝ) (v : QBFTrace) (p : QBFLoadedMode R D F (fun r=>(U r+qArealLaplaceShift D F s r)*w r) w)
        (W : Tendsto w (𝓝[>]R) (𝓝 0)) (P : Tendsto (qBFRadialMomentum D F w) (𝓝[>]R) (𝓝 0))
        (UV : QBFScalarTraceAt μ w v) (B : v.response=κ*v.source) : ∀ r,R<r → w r=0 := by
      have J:Tendsto (qBFSelfFlux D F w) (𝓝[>]R) (𝓝 0):=by
        change Tendsto (fun r=>w r*qBFRadialMomentum D F w r) _ _; simpa using W.mul P
      exact bf_no_mode_of_positive_shift T (qAreal_loaded_trial A T p W UV) UV
        (continuousOn_const.mul (qArealTimeWeight_cont A)) (fun _ h=>mul_pos (sq_pos_of_pos S) (qArealTimeWeight_pos A h))
        p J K B
    exact fun r p=>⟨e u x xu i m X BX r p,e v y yv j n Y BY r p⟩
  · exact (qAreal_off_axis_exterior A T S O Q I X Y).2 (qBFTrace_mixed_pair BX BY)

#print axioms qAreal_homogeneous_growth_excluded
end
end AdS4CFT3.Scalar.Thermal
