import AdS4CFT3.MABJMUVData
import AdS4CFT3.MABJMFlowGravity
import AdS4CFT3.MABJMFMatch
/-! The holographic running F-function of the actual mABJM BPS
solution has no pole in its physical chamber. For a complete
interior orbit the derivative is strictly positive towards the UV,
and both asymptotic values reproduce the independent localization
ratio without arbitrary intermediate normalizations. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Set Filter
open scoped Topology

theorem chamber_warp_positive {t X:ℝ}(h:chamber t X):0<warpSlope t X:=by
  have a:0<K t:=chamber_Kpos h.1
  have b:0<1-X:=by linarith [h.2.2,(nullcline_bounds h.1).2]
  have c:0<1-t:=by linarith [h.1.2]
  have d:0<1+t:=by linarith [h.1.1,warner_range.1]
  have e:0<(1-t)^2:=sq_pos_of_pos c
  have p:=h.2.2
  unfold nullcline at p
  have q:= (le_div_iff₀ e).mp p
  have r:=mul_le_mul_of_nonneg_right q c.le
  have s:2*(t^3-1)+X*(1-t)^3<0:=by
    nlinarith [mul_neg_of_pos_of_neg (sq_pos_of_pos d) (show t-1<0 by linarith)]
  unfold warpSlope W
  exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg (div_pos a b) s)) (by norm_num)

theorem uv_warp:warpSlope 0 0=1:=by norm_num [warpSlope,W,K]

theorem ir_warp_square:warpSlope warner (1/3)^2=3*sqrt 3/4:=by
  unfold warpSlope
  rw [div_pow,neg_sq,warner_W_squared]
  ring

theorem runningF_match {G:ℝ}(hG:0<G):
    DomainWall.Ffunction G (warpSlope warner (1/3)) /
      DomainWall.Ffunction G (warpSlope 0 0)=boundaryRatio 1 (1/3) (1/3) (1/3):=by
  rw [uv_warp,IR_boundary_value,DomainWall.Ffunction,DomainWall.Ffunction,ir_warp_square]
  field_simp [hG.ne',pi_ne_zero,(sqrt_pos.mpr (by norm_num : (0:ℝ)<3)).ne']

theorem warp_limit {α:Type*}{L:Filter α}{T X:α→ℝ}{t x:ℝ}
    (h:chamber t x)(ht:Tendsto T L (𝓝 t))(hx:Tendsto X L (𝓝 x)):
    Tendsto (fun r=>warpSlope (T r) (X r)) L (𝓝 (warpSlope t x)):=by
  have lo: -1<t:=warner_range.1.trans_le h.1.1
  have hi:=h.1.2
  have q:1-x≠0:=by linarith [h.2.2,(nullcline_bounds h.1).2]
  have k:ContinuousAt K t:=(K_deriv (abs_lt.mpr ⟨lo,by linarith⟩)).continuousAt
  have kt:=k.tendsto.comp ht
  have one: Tendsto (fun r:α=> (1:ℝ)) L (𝓝 1):=tendsto_const_nhds
  have two: Tendsto (fun r:α=> (2:ℝ)) L (𝓝 2):=tendsto_const_nhds
  unfold warpSlope W
  exact (((kt.div (one.sub hx) q).mul
    ((two.mul ((ht.pow 3).sub one)).add (hx.mul ((one.sub ht).pow 3)))).neg).div_const 2

theorem runningF_limit {α:Type*}{L:Filter α}{T X:α→ℝ}{t x G:ℝ}
    (h:chamber t x)(hG:0<G)(ht:Tendsto T L (𝓝 t))(hx:Tendsto X L (𝓝 x)):
    Tendsto (fun r=>DomainWall.Ffunction G (warpSlope (T r) (X r))) L
      (𝓝 (DomainWall.Ffunction G (warpSlope t x))) :=by
  have hw:=warp_limit h ht hx
  unfold DomainWall.Ffunction
  exact tendsto_const_nhds.div ((hw.pow 2).const_mul (2*G)) (by positivity [chamber_warp_positive h])

theorem complete_flow_F {T X:ℝ→ℝ}{G:ℝ}
    (hG:0<G)(h:∀r,T r∈Ioo warner 0 ∧ X r∈Ioo 0 (nullcline (T r)))
    (dt:∀r,HasDerivAt T (flowT (T r) (X r)) r)
    (dx:∀r,HasDerivAt X (flowX (T r) (X r)) r):
    StrictMono (fun r=>DomainWall.Ffunction G (warpSlope (T r) (X r))) ∧
    Tendsto (fun r=>DomainWall.Ffunction G (warpSlope (T r) (X r))) atTop
      (𝓝 (DomainWall.Ffunction G (warpSlope 0 0))) ∧
    Tendsto (fun r=>DomainWall.Ffunction G (warpSlope (T r) (X r))) atBot
      (𝓝 (DomainWall.Ffunction G (warpSlope warner (1/3)))):=by
  have hc:∀r,chamber (T r) (X r):=fun r=>
    ⟨Ioo_subset_Icc_self (h r).1,Ioo_subset_Icc_self (h r).2⟩
  have ha:∀r,|T r|<1:=fun r=>abs_lt.mpr
    ⟨warner_range.1.trans (h r).1.1,by linarith [(h r).1.2]⟩
  have hx:∀r,X r∈Ioo 0 1:=fun r=>⟨(h r).2.1,(h r).2.2.trans (nullcline_bounds (hc r).1).2⟩
  have hd:=fun r=>BPS_F_variation hG (ha r) (hx r) (chamber_warp_positive (hc r)) (dt r) (dx r)
  have ms:StrictMono (fun r=>DomainWall.Ffunction G (warpSlope (T r) (X r))):=by
    apply strictMono_of_deriv_pos
    intro r
    rw [(hd r).deriv]
    positivity [speed_positive_chamber (h r).1 (h r).2,chamber_warp_positive (hc r)]
  obtain ⟨tu,xu,ti,xi⟩:=complete_orbit_endpoints hc dt dx ⟨(h 0).1.1,(h 0).2.1⟩
  have hu:chamber 0 0:=limit_chamber hc tu xu
  have hi:chamber warner (1/3):=limit_chamber hc ti xi
  exact ⟨ms,runningF_limit hu hG tu xu,runningF_limit hi hG ti xi⟩

#print axioms chamber_warp_positive
#print axioms runningF_match
#print axioms complete_flow_F
end AdS4CFT3.MABJM
