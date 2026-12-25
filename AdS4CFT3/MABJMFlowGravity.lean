import AdS4CFT3.MABJMFlowRegion
/-! For a real symmetric BPS trajectory satisfying the derived gradient
flow, the actual four-dimensional warp Ricci contractions satisfy
both independent Einstein equations. The classical F-function is
strictly monotone in the interior nonzero-flow chamber. -/
noncomputable section
namespace AdS4CFT3.MABJM
open Real Set

theorem speed_nonneg {t X:ℝ}(ht:|t|<1)(hx:X∈Ioo 0 1):0≤speed2 t X:=by
  unfold speed2 gt gx
  have p:0<1-t^2:=by
    have h:=abs_lt.mp ht
    nlinarith [mul_pos (show 0<1+t by linarith [h.1]) (show 0<1-t by linarith [h.2])]
  exact add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
    (mul_nonneg (div_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) hx.1.le) (sq_nonneg _))) (sq_nonneg _))

theorem speed_positive_chamber {t X:ℝ}(ht:t∈Ioo warner 0)(hx:X∈Ioo 0 (nullcline t)):
    0<speed2 t X:=by
  have t1:=warner_range.1.trans ht.1
  have p:0<1-t^2:=by nlinarith [mul_pos (show 0<1+t by linarith) (show 0<1-t by linarith [ht.2])]
  have flow:=chamber_flow ht hx
  unfold speed2 gt gx
  exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) (sq_pos_of_pos flow.1))
    (mul_nonneg (div_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) hx.1.le) (sq_nonneg _))) (sq_nonneg _))

theorem warp_along {T X:ℝ→ℝ}{r:ℝ}(ht:|T r|<1)(hx:X r∈Ioo 0 1)
    (a:HasDerivAt T (flowT (T r) (X r)) r)(b:HasDerivAt X (flowX (T r) (X r)) r):
    HasDerivAt (fun r=>warpSlope (T r) (X r)) (-speed2 (T r) (X r)/2) r:=by
  unfold warpSlope
  exact ((physical_flow_increases_W ht hx a b).neg).div_const 2

theorem BPS_Einstein {t X w:ℝ}(ht:|t|<1)(hx:X∈Ioo 0 1)(hw:0<w):
    DomainWall.mixedRic (DomainWall.grid w (warpSlope t X) (-speed2 t X/2)) 0=
      speed2 t X+potential t X/2 ∧
    DomainWall.mixedRic (DomainWall.grid w (warpSlope t X) (-speed2 t X/2)) 1=potential t X/2:=by
  have c:=BPS_constraint ht hx
  obtain ⟨r,a,_,_⟩:=DomainWall.domain_ricci w (warpSlope t X) (-speed2 t X/2) hw.ne'
  rw [r,a]
  constructor <;>linarith

theorem BPS_F_variation {T X:ℝ→ℝ}{G r:ℝ}(hG:0<G)(ht:|T r|<1)(hx:X r∈Ioo 0 1)
    (hp:0<warpSlope (T r) (X r))
    (a:HasDerivAt T (flowT (T r) (X r)) r)(b:HasDerivAt X (flowX (T r) (X r)) r):
    HasDerivAt (fun r=>DomainWall.Ffunction G (warpSlope (T r) (X r)))
      (π*speed2 (T r) (X r)/(2*G*(warpSlope (T r) (X r))^3)) r:=by
  have H:=@warp_along T X r ht hx a b
  convert (@DomainWall.F_deriv G hG (fun r=>warpSlope (T r) (X r)) r (-speed2 (T r) (X r)/2) hp H) using 1
  ring

theorem IR_BF_stable: -9/4<3-sqrt 17 ∧ -9/4<3+sqrt 17:=by
  have s:=sq_sqrt (by norm_num : (0:ℝ)≤17)
  have n:=sqrt_nonneg (17:ℝ)
  constructor <;>nlinarith

#print axioms BPS_Einstein
#print axioms BPS_F_variation
#print axioms IR_BF_stable
end AdS4CFT3.MABJM
