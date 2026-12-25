import AdS4CFT3.ThermalHairPassiveResolvent

/-!
# Nonnegative angular potentials in the passive response identity

A positive additional potential in the separated scalar channel does
not require constructing a *different* nodeless reference at each
angular eigenvalue. Keep the original reference and compute its
additional contribution to the actual power derivative: precisely
s L(r)|u+iv|². In the Schwarzschild scalar problem L is the angular
eigenvalue; this single-channel fact is not a statement about
nonspherical metric perturbations of finite hair.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

variable {R μ κ s ω a b : ℝ} {D F U L f u v : ℝ→ℝ} {z x y : QBFTrace}

theorem qResolved_extra_work_jet (A : QBFStabilityReference R μ D F U f z)
    (Q : QArealWavePair R s ω D F (fun r=>U r+L r) u v) {r : ℝ} (p : R<r) :
    HasDerivAt (qResolvedPower s ω D F f u v)
      (s*(qResolvedDissipation s ω D F f u v r+L r*((u r)^2+(v r)^2))) r := by
  have g:=((qOpt_ground_excess_jet A Q.x p).fun_add (qOpt_ground_excess_jet A Q.y p)).const_mul s
  apply (g.fun_add ((qAreal_current_jet Q p).const_mul ω)).congr_deriv
  unfold qResolvedDissipation qArealLoadX qArealLoadY qKGSecondX qKGSecondY; ring

theorem qResolved_positive_angular_work (N : QArealOpticalEnd R D F) (A : QBFStabilityReference R μ D F U f z)
    (S : 0<s) (Q : QArealWavePair R s ω D F (fun r=>U r+L r) u v) (P : ∀ r,R<r → 0≤L r)
    (I : QArealIngoingPair R s ω D F u v a b) (X : QBFScalarTraceAt μ u x) (Y : QBFScalarTraceAt μ v y) :
    s*(κ-z.response/z.source)*qBFSourceSquare x y≤qResolvedDrivePower κ s ω x y := by
  have J:=fun r (p:R<r)=>qResolved_extra_work_jet A Q p
  have M:MonotoneOn (qResolvedPower s ω D F f u v) (Ioi R):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi R)
    · exact fun r p=>(J r p).continuousAt.continuousWithinAt
    · exact fun r p=>(J r (interior_subset p)).differentiableAt.differentiableWithinAt
    · intro r p; have h:R<r:=interior_subset p
      rw [(J r h).deriv]
      have l:=qResolved_dissipation_lower (s:=s) (ω:=ω) (u:=u) (v:=v) N A h
      have w:=mul_nonneg (mul_nonneg (add_nonneg (sq_nonneg s) (sq_nonneg ω)) (qArealTimeWeight_pos N h).le)
        (add_nonneg (sq_nonneg (u r)) (sq_nonneg (v r)))
      exact mul_nonneg S.le (add_nonneg (w.trans l) (mul_nonneg (P r h) (add_nonneg (sq_nonneg _) (sq_nonneg _))))
  obtain ⟨ir,uv⟩:=qResolved_power_limits (κ:=κ) N A S I X Y
  have b:=qAreal_monotone_between_ends M ir uv (r:=R+1) (by linarith)
  linarith only [b.1,b.2]

#print axioms qResolved_positive_angular_work
end
end AdS4CFT3.Scalar.Thermal
