import AdS4CFT3.ThermalHairBaldRealGeneralUVBounded
import AdS4CFT3.ThermalHairBaldRealGeneralTerminal
import AdS4CFT3.ThermalHairBaldRealGeneralPositiveMode
import AdS4CFT3.ThermalHairBaldBFPhysicalSchemeEquivalence

/-!
# Strong physical BF trace from the constructed positive arbitrary-radius wave

The momentum P converges with the proved O(1/r) error. The
renormalized running value H=Y−(log r) P has derivative
(k−1/r)P−(log r)VY whose absolute value is O(r^-3/2).
This gives finite H and the true logarithmic slope condition,
hence the physical BF source and finite response. In particular the
regular actual wave necessarily has a strictly positive BF source
in the pointwise-positive warm sector, at every real z≥0.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.RealGeneral
open Set Filter Real
open scoped Topology

variable {R lam z a K : ℝ} {Y P : ℝ→ℝ}

def runningFinite (Y P : ℝ→ℝ) (r : ℝ):=Y r-log r*P r

theorem running_finite_jet (rp : 0<R) (M : RealWeyl.Mode R lam z Y P) {r : ℝ} (h : R<r):
    HasDerivAt (runningFinite Y P)
      ((RealWeyl.kinetic R r-1/r)*P r-log r*(RealWeyl.potential R lam z r*Y r)) r:=by
  have p:=rp.trans h
  apply ((M.y r h).fun_sub ((Real.hasDerivAt_log p.ne').fun_mul (M.p r h))).congr_deriv
  ring

theorem log_bound_sqrt {r : ℝ} (h : 1≤r):log r≤2*sqrt r:=by
  have rp:=zero_lt_one.trans_le h
  have s:=sqrt_pos.mpr rp
  have E:log r=2*log (sqrt r):=by
    have q:=Real.log_pow (sqrt r) 2
    rw [sq_sqrt rp.le] at q
    simpa using q
  rw [E]
  linarith [Real.log_le_sub_one_of_pos s]

theorem inverse_power_three_halves {r : ℝ} (rp : 0<r):
    r^(-1-(1/2:ℝ))=1/(r*sqrt r):=by
  rw [show (-1-(1/2:ℝ))= -(1+1/2) by ring,Real.rpow_neg rp.le,
    Real.rpow_add rp,Real.rpow_one,←Real.sqrt_eq_rpow]
  ring

theorem running_finite_cap (rp : 0<R) (E : UVEnvelope R lam z a K)
    (M : RealWeyl.Mode R lam z Y P) (positive : ∀r>R,0<Y r ∧ 0<P r):
    ∃ C>0,∀r≥a,|((RealWeyl.kinetic R r-1/r)*P r-log r*(RealWeyl.potential R lam z r*Y r))|
      ≤C*r^(-1-(1/2:ℝ)):=by
  obtain ⟨B,D,Bp,Dp,H⟩:=positive_normal_derivative_cap E M positive
  refine ⟨K*B+2*D,add_pos (mul_pos E.bound_pos Bp) (mul_pos (by norm_num) Dp),?_⟩
  intro r h
  have er:=E.cut.trans_le h
  have rr:=rp.trans er
  have ru:=E.unit.trans h
  have sr:=sqrt_pos.mpr rr
  have sq:=sq_sqrt rr.le
  have pp:0<P r:=(positive r er).2
  have Pl:0<RealWeyl.potential R lam z r*Y r:=(H r h).2.1
  have s1:sqrt r≤r:=by nlinarith [sq_sqrt rr.le,sq_nonneg (sqrt r-1)]
  have pow: r*sqrt r≤r^3:=by
    have a:=mul_le_mul_of_nonneg_left s1 rr.le
    have b:r^2≤r^3:=by nlinarith [sq_nonneg r]
    exact a.trans (by simpa [pow_two] using b)
  have U:|(RealWeyl.kinetic R r-1/r)*P r|≤K*B/(r*sqrt r):=by
    rw [abs_mul,abs_of_pos pp]
    have e:=mul_le_mul (E.defect r h) (H r h).1 pp.le (div_nonneg E.bound_pos.le (pow_nonneg rr.le 3))
    calc _≤K/r^3*B:=e
         _=K*B/r^3:=by ring
         _≤K*B/(r*sqrt r):=div_le_div_of_nonneg_left (mul_nonneg E.bound_pos.le Bp.le) (mul_pos rr sr) pow
  have V:|log r*(RealWeyl.potential R lam z r*Y r)|≤2*D/(r*sqrt r):=by
    rw [abs_mul,abs_of_nonneg (log_nonneg ru),abs_of_pos Pl]
    calc _≤(2*sqrt r)*(D/r^2):=mul_le_mul (log_bound_sqrt ru) (H r h).2.2 Pl.le (by positivity)
         _=2*D/(r*sqrt r):=by field_simp [rr.ne',sr.ne'];ring_nf;rw [sq]
  rw [inverse_power_three_halves rr]
  calc _≤|(RealWeyl.kinetic R r-1/r)*P r|+|log r*(RealWeyl.potential R lam z r*Y r)|:=abs_sub _ _
       _≤K*B/(r*sqrt r)+2*D/(r*sqrt r):=add_le_add U V
       _=_:=by ring

theorem positive_master_strong_BF {μ : ℝ} (rp : 0<R) (hot : 1<3*R^2) (lp : 0<lam)
    (warm : 6≤4*lam+9*R^2) (mp : 0<μ) (M : RealWeyl.Mode R lam z Y P)
    (positive : ∀r>R,0<Y r ∧ 0<P r):
    ∃ α β,0<α ∧ RealWeyl.StrongBF (fun r=>log (r/μ)) Y P α β:=by
  obtain ⟨a,K,E⟩:=actual_UV_envelope (z:=z) rp hot lp warm
  have ap:0<a:=zero_lt_one.trans_le E.unit
  obtain ⟨B,D,Bp,Dp,H⟩:=positive_normal_derivative_cap E M positive
  have Pcap: ∀r≥a,|RealWeyl.potential R lam z r*Y r|≤D*r^(-1-(1:ℝ)):=by
    intro r h
    have rr:=ap.trans_le h
    rw [abs_of_pos (H r h).2.1,show (-1-(1:ℝ))= -2 by ring,Real.rpow_neg rr.le,Real.rpow_two,←div_eq_mul_inv]
    exact (H r h).2.2
  obtain ⟨α,Pa,_,PN⟩:=real_terminal_power ap Dp.le zero_lt_one
    (fun r h=>M.p r (E.cut.trans_le h)) Pcap
  obtain ⟨C,Cp,J⟩:=running_finite_cap rp E M positive
  obtain ⟨β,Hb,_,_⟩:=real_terminal_power ap Cp.le (by norm_num : (0:ℝ)<1/2)
    (fun r h=>running_finite_jet rp M (E.cut.trans_le h)) J
  have pos:0<α:=RealWeyl.positive_source rp hot lp warm M
    ((show ∀ᶠ r in 𝓝[>]R,r∈Ioi R from self_mem_nhdsWithin).mono (fun r h=>positive r h)) Pa
  have F:RealWeyl.StrongBF (fun r=>log (r/1)) Y P α β:=by
    refine ⟨?_,?_⟩
    · have T:=Hb.add PN
      apply (show Tendsto (fun r=>runningFinite Y P r+log r*(P r-α)) atTop (𝓝 β) by simpa using T).congr'
      filter_upwards with r
      unfold runningFinite;rw [div_one];ring
    · simpa only [div_one] using PN
  exact ⟨α,β+α*log (μ/1),pos,ZeroBalanced.physical_BF_scale_change zero_lt_one mp F⟩

theorem Incoming.strong_physical_BF {μ : ℝ} (M : Incoming R lam z)
    (rp : 0<R) (hot : 1<3*R^2) (lp : 0<lam) (warm : 6≤4*lam+9*R^2) (zp : 0≤z) (mp : 0<μ):
    ∃ α β,0<α ∧ RealWeyl.StrongBF (fun r=>log (r/μ)) (canonicalY M.phi) (originalN R M.phi M.mom) α β:=by
  obtain ⟨α,β,ap,B⟩:=positive_master_strong_BF rp hot lp warm mp (M.mode rp hot)
    (M.globally_positive rp hot lp warm zp)
  exact ⟨α,β,ap,canonical_BF_to_physical rp hot mp B⟩

#print axioms positive_master_strong_BF
#print axioms Incoming.strong_physical_BF
end AdS4CFT3.Scalar.Thermal.BF.RealGeneral
