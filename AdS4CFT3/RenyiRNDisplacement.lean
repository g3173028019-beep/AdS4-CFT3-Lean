import AdS4CFT3.RenyiRNRegular
import AdS4CFT3.RenyiChargedShapeSign
import AdS4CFT3.RenyiNeutralSelection
/-! # Exact charged displacement crossing, with a constructed regular solution
Chemical η=Q/H is a real Euclidean connection; it is not a real Lorentzian
chemical potential. On the certified smooth outer branch H>1/2 with H+M≥0,
the equal-displacement line is precisely η²=((q−1)/(2q))²; both signs occur.
No extrapolation through a multiple or an inner root is made. -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape.RN
open General Real Filter Set
open scoped Topology
def Comparison(q L G M β x:ℝ):Prop:=
    (FGgeneral q L G M β=12*Twist.weight q L G M/π ↔ x=0) ∧
    (FGgeneral q L G M β>12*Twist.weight q L G M/π ↔ 0<x) ∧
    (FGgeneral q L G M β<12*Twist.weight q L G M/π ↔ x<0)
theorem selected {H M Q q L G:ℝ}(b:Bolt H M Q)(hq:0<q)(hL:L≠0)(hG:0<G):
    ∃!β:ℝ,UVcoefficient (mode b) β ∧ Comparison q L G M β (M^2-Q^2):=by
  obtain ⟨β,uv,eq,high,low⟩:=classification b.toExterior (physical b) hq hL hG
  refine ⟨β,⟨uv,eq.trans sub_eq_zero.symm,high.trans sub_pos.symm,low.trans sub_neg.symm⟩,?_⟩
  intro v hv;exact tendsto_nhds_unique hv.1 uv
theorem any_selected {H M Q r:ℝ}(b:Bolt H M Q){y:ℝ→ℝ}(m:Dirichlet H M Q y)(hr:H<r):y r=mode b r:=
  General.unique b.positive b.outside m (physical b) hr
def chemBolt {q η:ℝ}(hq:0<q)(d:0≤Chemical.disc q η)(hH:1/2<Chemical.R q η)(shift:0≤1+(Chemical.R q η)^2-η^2):
    Bolt (Chemical.R q η) (Chemical.M q η) (Chemical.Q q η) where
  positive:=Chemical.R_pos hq η
  bolt:=(Chemical.smooth hq d).1
  outside:=fun _ hr=>Chemical.exterior hq d hH hr
  shift:=by
    let H:=Chemical.R q η;have hp:0<H:=Chemical.R_pos hq η
    change 0≤H+(H^3-(1+η^2)*H)/2
    nlinarith [mul_nonneg hp.le shift]
  simple:=by rw [(Chemical.smooth hq d).2.1];positivity
def threshold(q η:ℝ):=(Chemical.branch q)^2-η^2
lemma mass_factor {q η:ℝ}(hq:0<q)(d:0≤Chemical.disc q η)(shift:0≤1+(Chemical.R q η)^2-η^2):
    ∃B:ℝ,0<B ∧ (Chemical.M q η)^2-(Chemical.Q q η)^2=B*threshold q η:=by
  let H:=Chemical.R q η;have hp:0<H:=Chemical.R_pos hq η
  have D:q*(3*H^2-1+η^2)=2*H:=Chemical.regularity hq d
  have E:η^2=1+2*H/q-3*H^2:=by field_simp [hq.ne'];linarith
  have high:0<(H+1)^2-η^2:=by change 0≤1+H^2-η^2 at shift;nlinarith
  have width:1≤3*q*H:=by dsimp [H,Chemical.R];field_simp [hq.ne'] <;> linarith [sqrt_nonneg (Chemical.disc q η)]
  let x:=3*(H+h q)-2/q
  have x0:0<x:=by
    apply pos_of_mul_pos_right (a:=q) _ hq.le
    have ex:q*x=3*q*H+(3*q-1)/2:=by unfold x h;field_simp [hq.ne'];ring
    rw [ex];linarith
  refine ⟨H^3*((H+1)^2-η^2)/x,div_pos (mul_pos (pow_pos hp 3) high) x0,?_⟩
  change ((H^3-(1+η^2)*H)/2)^2-(η*H)^2=H^3*((H+1)^2-η^2)/x*threshold q η
  unfold threshold Chemical.branch
  rw [div_mul_eq_mul_div];apply (eq_div_iff x0.ne').2
  unfold x h;rw [mul_pow η H 2,E];field_simp [hq.ne'] <;> ring
theorem physical_crossing {q η L G:ℝ}(hq:0<q)(d:0≤Chemical.disc q η)(hH:1/2<Chemical.R q η)
    (shift:0≤1+(Chemical.R q η)^2-η^2)(hL:L≠0)(hG:0<G):
    ∃!β:ℝ,UVcoefficient (mode (chemBolt hq d hH shift)) β ∧ Comparison q L G (Chemical.M q η) β (threshold q η):=by
  let b:=chemBolt hq d hH shift
  obtain ⟨β,⟨u,c⟩,_⟩:=selected b hq hL hG
  obtain ⟨B,p,k⟩:=mass_factor hq d shift
  change Comparison q L G (Chemical.M q η) β ((Chemical.M q η)^2-(Chemical.Q q η)^2) at c
  unfold Comparison at c;rw [k] at c
  refine ⟨β,⟨u,?_,?_,?_⟩,?_⟩
  · exact c.1.trans (by simp [p.ne'])
  · exact c.2.1.trans (mul_pos_iff_of_pos_left p)
  · apply c.2.2.trans
    constructor
    · intro l;by_contra! h;exact (not_lt_of_ge (mul_nonneg p.le h)) l
    · intro l;exact mul_neg_of_pos_of_neg p l
  · intro v hv;exact tendsto_nhds_unique hv.1 u
end AdS4CFT3.Renyi.Shape.RN
