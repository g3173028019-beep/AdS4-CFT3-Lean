import AdS4CFT3.ThermalHairPolarUVScalarTail
import AdS4CFT3.ThermalHairPolarUVPowerTerminal

/-!
# Both strong scalar BF traces from the actual coupled polar equations

The logarithmic coefficient is the limit of the scaled generalized
momentum. Subtracting log(r) times that momentum cancels the resonant
source in the value equation. Both remaining derivatives are integrable
with a positive power margin. The physical normal includes the velocity
correction e; the proof controls its logarithmic weight rather than
silently substituting the undressed Jordan momentum for it.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Filter Real Hamilton
open scoped Topology

def weighted (v : ℝ→ℂ) (r : ℝ) := (r^(3/2:ℝ):ℝ)*v r
def finitePart (v l : ℝ→ℂ) (r : ℝ) := weighted v r-(log r:ℂ)*weighted l r
def physicalNormal (v : ℝ→ℂ) (r : ℝ) := (r^(3/2:ℝ):ℝ)*((3/2)*v r+(r:ℂ)*deriv v r)

structure StrongBF (μ : ℝ) (v : ℝ→ℂ) (A B : ℂ) : Prop where
  response : Tendsto (fun r : ℝ=>weighted v r-(qCutScaleLog μ r:ℂ)*A) atTop (𝓝 B)
  slope : Tendsto (fun r : ℝ=>(qCutScaleLog μ r:ℂ)*(physicalNormal v r-A)) atTop (𝓝 0)

theorem scaled_rows {R : ℝ} {S : ℝ→ℝ} {v l : ℝ→ℂ} (T : ScalarTail R S v l) :
    ∃ c : ℝ,1<c ∧ ∃ K : ℝ,0≤K ∧ ∃ e h : ℝ→ℂ,
    (∀ r,c≤r → HasDerivAt (weighted l) ((r^(1/2:ℝ):ℝ)*h r) r ∧
      HasDerivAt (finitePart v l) ((r^(1/2:ℝ):ℝ)*(e r-(log r:ℂ)*h r)) r) ∧
    (∀r,c≤r → ‖e r‖≤K/r^(7/4:ℝ) ∧ ‖h r‖≤K/r^(7/4:ℝ) ∧ physicalNormal v r=weighted l r+weighted e r) := by
  obtain ⟨c,c1,rc,K,k,e,h,J,B⟩:=T.controlled
  refine ⟨c,c1,K,k,e,h,?_,?_⟩
  · intro r p
    have rp:0<r:=zero_lt_one.trans (c1.trans_le p)
    obtain ⟨jv,jl⟩:=J r p
    have lv:HasDerivAt (weighted v) ((r^(1/2:ℝ):ℝ)*(l r+e r)) r:=by
      apply (power_ode_weight (a:=3/2) (f:=fun t=>l t+e t) rp (jv.congr_deriv (by push_cast;ring))).congr_deriv
      norm_num
    have ll:HasDerivAt (weighted l) ((r^(1/2:ℝ):ℝ)*h r) r:=by
      apply (power_ode_weight (a:=3/2) (f:=h) rp (jl.congr_deriv (by push_cast;ring))).congr_deriv
      norm_num
    have x:HasDerivAt (fun t=>(log t:ℂ)) ((r:ℂ)⁻¹) r:=by simpa using (Real.hasDerivAt_log rp.ne').ofReal_comp
    refine ⟨ll,(lv.fun_sub (x.fun_mul ll)).congr_deriv ?_⟩
    unfold weighted;rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add rp,Real.rpow_one]
    push_cast;field_simp [Complex.ofReal_ne_zero.mpr rp.ne'] <;> ring
  · intro r p
    refine ⟨(B r p).1,(B r p).2,?_⟩
    unfold physicalNormal weighted;rw [(J r p).1.deriv]
    field_simp [Complex.ofReal_ne_zero.mpr (zero_lt_one.trans (c1.trans_le p)).ne'] <;> ring

lemma log_le_eighth : ∀ᶠ r : ℝ in atTop,log r≤r^(1/8:ℝ) := by
  have h:=(isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/8)).tendsto_div_nhds_zero
  filter_upwards [h.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1)),eventually_gt_atTop (0:ℝ)] with r j p
  exact ((div_lt_one (Real.rpow_pos_of_pos p _)).mp j).le

theorem strong_BF_at_one {R : ℝ} {S : ℝ→ℝ} {v l : ℝ→ℂ} (T : ScalarTail R S v l) :
    StrongBF 1 v (limUnder atTop (weighted l)) (limUnder atTop (finitePart v l)) := by
  obtain ⟨c,c1,K,k,e,h,J,B⟩:=scaled_rows T
  obtain ⟨a,logBound⟩:=eventually_atTop.mp log_le_eighth
  let b:=max a c
  have c0:=zero_lt_one.trans c1
  have cp:c≤b:=le_max_right ..
  have bp:=c0.trans_le cp
  let hg:=fun t : ℝ=>(t^(1/2:ℝ):ℝ)*h t
  let eg:=fun t : ℝ=>(t^(1/2:ℝ):ℝ)*(e t-(log t:ℂ)*h t)
  have eqp (r : ℝ) (p : 0<r) (a b : ℝ) : r^a/r^b=r^(a-b):=(Real.rpow_sub p a b).symm
  have bound1 (r : ℝ) (p : b≤r) : ‖hg r‖≤K*r^(-1-1/4:ℝ):=by
    have rp:=bp.trans_le p
    dsimp [hg];rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos rp _)]
    calc
      _ ≤ r^(1/2:ℝ)*(K/r^(7/4:ℝ)):=mul_le_mul_of_nonneg_left (B r (cp.trans p)).2.1 (Real.rpow_nonneg rp.le _)
      _ = K*(r^(1/2:ℝ)/r^(7/4:ℝ)):=by ring
      _ = _:=by rw [eqp r rp];norm_num
  have bound2 (r : ℝ) (p : b≤r) : ‖eg r‖≤(2*K)*r^(-1-1/8:ℝ):=by
    have rp:=bp.trans_le p;have r1:=c1.le.trans (cp.trans p)
    have z:=logBound r ((le_max_left ..).trans p)
    have up:1≤r^(1/8:ℝ):=Real.one_le_rpow r1 (by norm_num)
    have uv:=B r (cp.trans p)
    have l:0≤log r:=Real.log_nonneg r1
    dsimp [eg];rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos rp _)]
    calc
      _ ≤ r^(1/2:ℝ)*(‖e r‖+‖(log r:ℂ)*h r‖):=mul_le_mul_of_nonneg_left (norm_sub_le ..) (Real.rpow_nonneg rp.le _)
      _ ≤ r^(1/2:ℝ)*(r^(1/8:ℝ)*(K/r^(7/4:ℝ))+r^(1/8:ℝ)*(K/r^(7/4:ℝ))):=by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg l]
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg rp.le _);apply add_le_add
        · exact uv.1.trans (le_mul_of_one_le_left (div_nonneg k (Real.rpow_nonneg rp.le _)) up)
        · exact mul_le_mul z uv.2.1 (norm_nonneg _) (Real.rpow_nonneg rp.le _)
      _ = (2*K)*((r^(1/2:ℝ)*r^(1/8:ℝ))/r^(7/4:ℝ)):=by ring
      _ = _ := by rw [←Real.rpow_add rp,eqp r rp];norm_num
  obtain ⟨A,_,rate⟩:=terminal_power bp k (δ:=1/4) (by norm_num) (fun r p=>(J r (cp.trans p)).1) bound1
  obtain ⟨bet,_,_⟩:=terminal_power bp (show 0≤2*K by positivity) (δ:=1/8) (by norm_num) (fun r p=>(J r (cp.trans p)).2) bound2
  have normalError:Tendsto (fun r : ℝ=>(log r:ℂ)*weighted e r) atTop (𝓝 0):=by
    have low:=(isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/4)).tendsto_div_nhds_zero
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _
      (show Tendsto (fun r : ℝ=>K*(log r/r^(1/4:ℝ))) atTop (𝓝 0) by simpa only [Pi.div_def,mul_zero] using low.const_mul K)
    filter_upwards [eventually_ge_atTop b] with r p
    have rp:=bp.trans_le p;have l:=Real.log_nonneg (c1.le.trans (cp.trans p))
    simp only [weighted,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg l,abs_of_pos (Real.rpow_pos_of_pos rp _)]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (B r (cp.trans p)).1 (Real.rpow_nonneg rp.le _)) l).trans_eq
    rw [show (7/4:ℝ)=3/2+1/4 by norm_num,Real.rpow_add rp];field_simp [(Real.rpow_pos_of_pos rp (3/2:ℝ)).ne'] <;> ring
  constructor
  · apply (show Tendsto (fun r : ℝ=>finitePart v l r+(log r:ℂ)*(weighted l r-limUnder atTop (weighted l))) atTop
      (𝓝 (limUnder atTop (finitePart v l))) by simpa only [add_zero] using bet.add rate).congr'
    filter_upwards with r;simp [finitePart,qCutScaleLog];ring
  · apply (show Tendsto (fun r : ℝ=>(log r:ℂ)*(weighted l r-limUnder atTop (weighted l))+(log r:ℂ)*weighted e r) atTop (𝓝 0) by
      simpa only [zero_add] using rate.add normalError).congr'
    filter_upwards [eventually_ge_atTop b] with r p;rw [(B r (cp.trans p)).2.2];simp [qCutScaleLog];ring

#print axioms strong_BF_at_one
end AdS4CFT3.Scalar.Thermal.Polar.UV
