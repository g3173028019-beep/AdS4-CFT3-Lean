import AdS4CFT3.RenyiShapeFGResponse
import AdS4CFT3.RenyiShapeEinsteinBoundary
/-! # Extraction from the actual stress response, not an assumed displacement formula
In the d=3 curvature convention, a unit metric shear corresponds to ∂K=1/2.
Consequently k is twice the mixed component per unit mode under the standard
stress normalization. Only the normalized defect Ward identity relates this
independently extracted k and the background weight to the physical C_D. -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape.FGC
open Real Filter General
open scoped Topology
def P(L G:ℝ):=L^2/(8*π*G)
def k(L G M β:ℝ):=P L G*(2*M+3*β)
def Ward(q h k D:ℝ):Prop:=k=D/(6*q)-5*h/(2*π*q)
def fgStress(L G M Q:ℝ)(y:ℝ→ℝ)(u:ℝ):=3*P L G*(A M Q u*y (1/u)-1)/(z M Q u)^3
theorem k_measured(M Q L G:ℝ){y:ℝ→ℝ}{β:ℝ}(uv:UVcoefficient y β):
    Tendsto (fgStress L G M Q y) (𝓝[>] 0) (𝓝 (k L G M β)):=by
  have h:=(shear M Q uv).const_mul (3*P L G)
  rw [show 3*P L G*(β+2*M/3)=k L G M β by unfold k;ring] at h
  apply h.congr;intro t;unfold fgStress;ring
theorem temporal_energy(M Q L G:ℝ):
    Tendsto (fun u:ℝ=>3/2*P L G*(A M Q u*F M Q u-1+(z M Q u)^2/2)/(z M Q u)^3) (𝓝[>] 0) (𝓝 (-BY.epsilon L G M)):=by
  have h:=(temporal M Q).const_mul (3/2*P L G)
  rw [show 3/2*P L G*(-4*M/3)= -BY.epsilon L G M by unfold BY.epsilon P;ring] at h
  apply h.congr;intro t;ring
theorem spatial_pressure(M Q L G:ℝ):
    Tendsto (fun u:ℝ=>3/2*P L G*(A M Q u-1-(z M Q u)^2/2)/(z M Q u)^3) (𝓝[>] 0) (𝓝 (BY.pressure L G M)):=by
  have h:=(spatial M Q).const_mul (3/2*P L G)
  rw [show 3/2*P L G*(2*M/3)=BY.pressure L G M by unfold BY.pressure P;ring] at h
  apply h.congr;intro t;ring
theorem normalized_ward {q G:ℝ}(hq:0<q)(hG:0<G)(L M β D:ℝ):
    Ward q (Twist.weight q L G M) (k L G M β) D ↔ D=FGgeneral q L G M β:=by
  unfold Ward Twist.weight BY.epsilon k P FGgeneral Twist.weight BY.epsilon
  constructor <;> intro e <;> field_simp [hq.ne',hG.ne',pi_ne_zero] at e ⊢ <;> linarith
/-- β and k are selected by bulk regularity and actual metric asymptotics; the only CFT
input in the final inference is Ward, not a prescribed C_D(β) formula. -/
theorem charged_dictionary {q η L G:ℝ}(hq:0<q)(a:η^2≤1/4)(hL:L≠0)(hG:0<G):
    ∃y:ℝ→ℝ,Tensor.BoundaryProblem (Chemical.R q η) (Chemical.M q η) (Chemical.Q q η) y ∧ ∃β:ℝ,
      UVcoefficient y β ∧ Tendsto (fgStress L G (Chemical.M q η) (Chemical.Q q η) y) (𝓝[>] 0) (𝓝 (k L G (Chemical.M q η) β)) ∧
      (∀D:ℝ,Ward q (Twist.weight q L G (Chemical.M q η)) (k L G (Chemical.M q η) β) D→
        D=FGgeneral q L G (Chemical.M q η) β) ∧ RN.Comparison q L G (Chemical.M q η) β (RN.threshold q η):=by
  obtain ⟨y,s,β,⟨u,h⟩,_⟩:=Tensor.charged hq a hL hG
  exact ⟨y,s,β,u,k_measured _ _ _ _ u,fun D dd=>(normalized_ward hq hG _ _ _ D).mp dd,h⟩
end AdS4CFT3.Renyi.Shape.FGC
