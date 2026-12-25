import AdS4CFT3.RenyiShapeDirichlet
import AdS4CFT3.RenyiShapeResponse
import AdS4CFT3.RenyiTwistDefect
/-! # All-replica supersymmetric twist displacement response
The holographic shape master equation and its FG-to-CFT map are separated
from the all-q analytic bulk solution. In the single-copy convention,
arXiv:2203.15028 (72) specializes to C_D=18q[(L²/(8πG))(β−β_vac)
+h/(2πq)]. Eq. (83) and the paper's numerical agreement with the proposed
universal ratio are checks, not assumptions in the β computation. -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape
open Real Filter Set
open scoped Topology
def UVcoefficient(y:ℝ→ℝ)(β:ℝ):Prop:=Tendsto (fun r:ℝ=>r^3*(y r-1+1/(2*r^2))) atTop (𝓝 β)
def FG(q L G β:ℝ):=18*q*(L^2/(8*π*G)*β+Twist.bps q L G/(2*π*q))
lemma rigidity {r M Q:ℝ}(hr:0<r):f M Q r/r^2+W M r^2-1=(M^2-Q^2)/r^4:=by
  unfold f W;field_simp [hr.ne'] <;> ring
lemma only_BPS {r M Q:ℝ}(hr:0<r):f M Q r/r^2+W M r^2=1 ↔ Q^2=M^2:=by
  have h:=rigidity (M:=M) (Q:=Q) hr
  constructor
  · intro e;rw [e,sub_self] at h
    have z:=(div_eq_zero_iff).mp h.symm
    exact (sub_eq_zero.mp (z.resolve_right (pow_ne_zero _ hr.ne'))).symm
  · intro e;rw [e,sub_self,zero_div] at h;linarith
lemma vacuum:UVcoefficient (radial 1) 0:=by simpa [UVcoefficient,m] using (boundary (H:=1) (by norm_num))
theorem selected_beta {H:ℝ}(hH:1/2<H){y:ℝ→ℝ}(hy:RegularMode H y){β:ℝ}(hb:UVcoefficient y β):β= -m H/3:=by
  apply tendsto_nhds_unique hb
  apply (boundary hH).congr'
  filter_upwards [eventually_gt_atTop H] with r hr;rw [selected hH hy hr]
theorem exact_coefficient {q:ℝ}(hq:0<q):UVcoefficient (radial (h q)) ((q^2-1)/(12*q^2)):=by
  have e: -m (h q)/3=(q^2-1)/(12*q^2):=by unfold m h;field_simp [hq.ne'] <;> ring
  rw [←e];exact boundary (horizon_half hq)
theorem all_replica {q G:ℝ}(hq:0<q)(hG:0<G)(L:ℝ){y:ℝ→ℝ}(hy:RegularMode (h q) y){β:ℝ}(hb:UVcoefficient y β):
    FG q L G β=12*Twist.bps q L G/π ∧
    FG q L G β=CFT.Stress.central L G*(π^2*(q^2-1)/(4*q)):=by
  rw [selected_beta (horizon_half hq) hy hb,FG,(Twist.weights hq L G).2]
  unfold m h CFT.Stress.central;constructor <;> field_simp [hq.ne',hG.ne',pi_ne_zero] <;> ring
/-- The comparison is to a defect Ward/FG map, not a claim of a microscopic
finite-N displacement calculation. -/
theorem displacement_from_response {q G:ℝ}(hq:0<q)(hG:0<G)(L:ℝ){y:ℝ→ℝ}(hy:RegularMode (h q) y)
    {β CD:ℝ}(hb:UVcoefficient y β)(hFG:CD=FG q L G β):CD=12*Twist.bps q L G/π:=
  hFG.trans (all_replica hq hG L hy hb).1
/-- No regularity bound on the unknown mode's derivative or horizon flux is required. -/
theorem dirichlet_displacement {q G₄:ℝ}(hq:0<q)(hG:0<G₄)(L:ℝ){y:ℝ→ℝ}
    (dy:∀r,h q<r→DifferentiableAt ℝ y r)
    (eqn:∀r,h q<r→HasDerivAt (Flux (h q) y) (r^2/G (h q) r*y r) r)
    (ir:Tendsto y (𝓝[>] (h q)) (𝓝 0))(uv:Tendsto y atTop (𝓝 1))
    {β CD:ℝ}(hb:UVcoefficient y β)(hFG:CD=FG q L G₄ β):
    β=(q^2-1)/(12*q^2) ∧ CD=12*Twist.bps q L G₄/π ∧
      CD=CFT.Stress.central L G₄*(π^2*(q^2-1)/(4*q)):=by
  have id:=fun r (hr:h q<r)=>selected_dirichlet (horizon_half hq) dy eqn ir uv hr
  have b:β=(q^2-1)/(12*q^2):=by
    apply tendsto_nhds_unique hb
    apply (exact_coefficient hq).congr'
    filter_upwards [eventually_gt_atTop (h q)] with r hr;rw [id r hr]
  refine ⟨b,?_⟩
  rw [hFG,b,FG,(Twist.weights hq L G₄).2];unfold CFT.Stress.central
  constructor <;> field_simp [hq.ne',hG.ne',pi_ne_zero] <;> ring
end AdS4CFT3.Renyi.Shape
