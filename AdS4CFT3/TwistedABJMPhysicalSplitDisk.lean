import AdS4CFT3.TwistedForceLog
import AdS4CFT3.TwistedABJMMicroscopicSplitChordTransfer
/-! # Two true intradoublet disk kernels and their Weyl-pressure bound
The charged chiral phases interlace the angle of the off-diagonal
same-node vector multiplet. Therefore the two separate magnetic
logarithms are differences of nonnegative relative pressure terms.
Each is bounded by the actual sum of the four relative pressures,
not merely by the signed baryonic combination. This is precisely
the short-distance estimate needed for independent magnetic fluxes. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.IndependentDisk
open Real Set
open AdS4CFT3.Twisted.RadialBethe
open AdS4CFT3.Twisted.CyclicSector.SplitDiagonal

def diskLog (θ s:ℝ):ℝ:=Real.log ‖node θ (-s)‖
def firstKernel (α q s:ℝ):ℝ:=diskLog (lowLeft α q) s-diskLog (lowRight α q) s
def secondKernel (β q s:ℝ):ℝ:=diskLog (highRight β q) s-diskLog (highLeft β q) s
def fourPressure (α β q d s:ℝ):ℝ:=
    diskLog (lowLeft α q) s+diskLog (lowRight α q) s+
    diskLog (highLeft β q) s+diskLog (highRight β q) s-4*diskLog d s

theorem two_mark_interlacing {α β x y:ℝ}(ap:0≤α)(bp:0≤β)(S:α+β≤π)
    (X:x∈Icc ((α-π/2)/2) ((π/2-β)/2))
    (Y:y∈Icc ((α-π/2)/2) ((π/2-β)/2)):
    let q:=x+y
    let I:=Icc |y-x| (2*π-|y-x|)
    lowLeft α q∈I ∧ lowRight α q∈I ∧ highLeft β q∈I ∧ highRight β q∈I:=by
  have L:|y-x|≤x+y-(α-π/2):=abs_le.mpr ⟨by linarith [X.1,Y.1],by linarith [X.1,Y.1]⟩
  have R:|y-x|≤π/2-β-(x+y):=abs_le.mpr ⟨by linarith [X.2,Y.2],by linarith [X.2,Y.2]⟩
  unfold lowLeft lowRight highLeft highRight
  dsimp
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem interlaced_disk_norm {d θ:ℝ}(H:θ∈Icc |d| (2*π-|d|))(s:ℝ):
    ‖node d (-s)‖≤‖node θ (-s)‖:=by
  have C:cos θ≤cos |d|:=by
    by_cases L:θ≤π
    · exact strictAntiOn_cos.antitoneOn ⟨abs_nonneg d,H.1.trans L⟩
        ⟨(abs_nonneg d).trans H.1,L⟩ H.1
    · have M:2*π-θ∈Icc 0 π:=⟨by linarith [H.2,abs_nonneg d],by linarith⟩
      have B:|d|≤2*π-θ:=by linarith [H.2]
      simpa only [cos_two_pi_sub] using
        strictAntiOn_cos.antitoneOn ⟨abs_nonneg d,B.trans M.2⟩ M B
  rw [cos_abs] at C
  have square (θ:ℝ):‖node θ (-s)‖^2=1+exp (-s)^2-2*exp (-s)*cos θ:=by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,node_re,node_im]
    nlinarith only [congrArg (fun u:ℝ=>exp (-s)^2*u) (sin_sq_add_cos_sq θ)]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [square,square]
  nlinarith only [mul_le_mul_of_nonneg_left C (exp_pos (-s)).le]

theorem split_bound_from_relative_chord_logs {v a b c d:ℝ}
    (A:v≤a)(B:v≤b)(C:v≤c)(D:v≤d):
    |a-b|≤a+b+c+d-4*v ∧ |d-c|≤a+b+c+d-4*v ∧
      |a-b|+|d-c|≤a+b+c+d-4*v:=by
  have α:|a-b|≤a+b-2*v:=abs_le.mpr ⟨by linarith,by linarith⟩
  have β:|d-c|≤c+d-2*v:=abs_le.mpr ⟨by linarith,by linarith⟩
  exact ⟨by linarith,by linarith,by linarith⟩

theorem two_true_disk_splits_dominated_by_pressure {α β x y s:ℝ}
    (ap:0≤α)(bp:0≤β)(S:α+β≤π)
    (X:x∈Icc ((α-π/2)/2) ((π/2-β)/2))
    (Y:y∈Icc ((α-π/2)/2) ((π/2-β)/2))
    (NZ:node (y-x) (-s)≠0):
    |firstKernel α (x+y) s|+|secondKernel β (x+y) s|≤fourPressure α β (x+y) (y-x) s:=by
  have ⟨A,B,C,D⟩:=two_mark_interlacing ap bp S X Y
  have logOrder(θ:ℝ)(H:θ∈Icc |y-x| (2*π-|y-x|)):
      diskLog (y-x) s≤diskLog θ s:=
    Real.log_le_log (norm_pos_iff.mpr NZ) (interlaced_disk_norm H s)
  exact (split_bound_from_relative_chord_logs
    (logOrder _ A) (logOrder _ B) (logOrder _ C) (logOrder _ D)).2.2

theorem disk_split_zero_distance {α β q:ℝ}:
    firstKernel α q 0=diagonalFirstSplit α q ∧
    secondKernel β q 0=diagonalSecondSplit β q:=by
  have E(θ:ℝ):diskLog θ 0=Real.log (chord θ):=by
    unfold diskLog chord node
    rw [neg_zero,Real.exp_zero,Complex.ofReal_one,one_mul,show Complex.I*(θ:ℂ)=(θ:ℂ)*Complex.I by ring]
    unfold phase
    rw [Complex.ofReal_cos,Complex.ofReal_sin,Complex.exp_mul_I]
  unfold firstKernel secondKernel diagonalFirstSplit diagonalSecondSplit
  simp only [E,and_self]

#print axioms two_true_disk_splits_dominated_by_pressure
#print axioms disk_split_zero_distance
end AdS4CFT3.Twisted.CyclicSector.IndependentDisk

