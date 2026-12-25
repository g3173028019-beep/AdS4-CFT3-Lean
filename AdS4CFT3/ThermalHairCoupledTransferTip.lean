import AdS4CFT3.ThermalHairCoupledTransferOperator

/-!
# Finite-frequency transfer energy of ingoing coupled perturbations

The optical area factors in both metric and scalar equations combine
to give the same 2R²ω²|H|² horizon energy as in vacuum, despite
nontrivial D,F and U. In particular the transfer-energy initial datum
used for uniqueness is actually evaluated in the regular advanced
chart and does not require convergence of the oscillatory individual
Schwarzschild-time quadratures.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qWaveHorizonX (ω : ℝ) (D F h k : ℝ→ℝ) (r : ℝ) :=
  qArealSpeed D F r*h r+r*qOptPReal 0 ω D F h k r
def qWaveHorizonY (ω : ℝ) (D F h k : ℝ→ℝ) (r : ℝ) :=
  qArealSpeed D F r*k r+r*qOptPImag 0 ω D F h k r

theorem qWave_energy_exterior {R ω r : ℝ} {D F u v h k : ℝ→ℝ} (A : QArealOpticalEnd R D F) (p : R<r)
    (H : DifferentiableAt ℝ h r) (K : DifferentiableAt ℝ k r)
    (E : ∀ x,R<x → u x=qOptX R 0 ω D F h k x ∧ v x=qOptY R 0 ω D F h k x) :
    qWavePairEnergy ω D F u v r=(qWaveHorizonX ω D F h k r)^2+(qWaveHorizonY ω D F h k r)^2+
      ω^2*r^2*((h r)^2+(k r)^2) := by
  obtain ⟨x,y⟩:=qOpt_momenta A p H K E
  let θ:=qOptPhase R ω D F r
  have j:qOptEnvelope R 0 D F r=1:=by simp [qOptEnvelope]
  rw [j,mul_one] at x y
  have X:u r=qEFRotX θ (h r) (k r):=by simpa only [qOptX,j,one_mul] using (E r p).1
  have Y:v r=qEFRotY θ (h r) (k r):=by simpa only [qOptY,j,one_mul] using (E r p).2
  have tx:qWaveMomentum D F u r=qEFRotX θ (qWaveHorizonX ω D F h k r) (qWaveHorizonY ω D F h k r):=by
    unfold qWaveMomentum; rw [x,X]
    unfold qWaveHorizonX qWaveHorizonY qEFRotX; dsimp [θ]; field_simp [(A.radius.trans p).ne']; ring
  have ty:qWaveMomentum D F v r=qEFRotY θ (qWaveHorizonX ω D F h k r) (qWaveHorizonY ω D F h k r):=by
    unfold qWaveMomentum; rw [y,Y]
    unfold qWaveHorizonX qWaveHorizonY qEFRotY; dsimp [θ]; field_simp [(A.radius.trans p).ne']; ring
  unfold qWavePairEnergy qWaveEnergy qRWField
  rw [tx,ty,X,Y]
  linear_combination (norm:=ring_nf)
    qEFRot_norm θ (qWaveHorizonX ω D F h k r) (qWaveHorizonY ω D F h k r)+
      (ω^2*r^2)*qEFRot_norm θ (h r) (k r)

theorem qWave_energy_tip {R ω a b : ℝ} {D F u v : ℝ→ℝ} (A : QArealOpticalEnd R D F)
    (I : QArealIngoingPair R 0 ω D F u v a b) :
    Tendsto (qWavePairEnergy ω D F u v) (𝓝[>]R) (𝓝 (2*R^2*ω^2*(a^2+b^2))) := by
  obtain ⟨h,k,H,K,X,Y,Z⟩:=I
  obtain ⟨_,hd,_,dh⟩:=H.tip
  obtain ⟨_,kd,_,dk⟩:=K.tip
  have t:Tendsto (fun r : ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have B:=A.tip_zero
  have xp:Tendsto (qOptPReal 0 ω D F h k) (𝓝[>]R) (𝓝 (0*a-ω*b+0*hd)) :=
    ((X.const_mul 0).sub (Y.const_mul ω)).add (B.mul dh)
  have yp:Tendsto (qOptPImag 0 ω D F h k) (𝓝[>]R) (𝓝 (0*b+ω*a+0*kd)) :=
    ((Y.const_mul 0).add (X.const_mul ω)).add (B.mul dk)
  have mx:=(B.mul X).add (t.mul xp)
  have my:=(B.mul Y).add (t.mul yp)
  have S:=((mx.pow 2).add (my.pow 2)).add (((t.pow 2).const_mul (ω^2)).mul ((X.pow 2).add (Y.pow 2)))
  convert S.congr' ?_ using 1
  · congr 1; ring
  filter_upwards [self_mem_nhdsWithin] with r p using (qWave_energy_exterior A p (H.diff r p) (K.diff r p) Z).symm

#print axioms qWave_energy_tip
end
end AdS4CFT3.Scalar.Thermal
