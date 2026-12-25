import AdS4CFT3.RenyiNeutralMode
/-! # Existence of the normalized neutral replica Dirichlet mode at every q>0
The IR value follows from a positive power barrier obtained from the actual
logarithmic slope lower bound v≥H². In particular it is not imposed after
solving an initial value problem at a numerical shooting radius. -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape.Neutral
open General Real Filter Set
open scoped Topology
def exponent(H:ℝ):=H^2/((H+1)*poly H (H+1))
def ratio(q:ℝ)(hq:0<q)(r:ℝ):=mode q hq r/(r-Ordinary.root q)^(exponent (Ordinary.root q))
lemma poly_factor(H:ℝ){r:ℝ}(h:0<r):f (Ordinary.mass H) 0 r=(r-H)*poly H r/r:=by unfold f Ordinary.mass poly;field_simp [h.ne'];ring
lemma exponent_pos {q:ℝ}(hq:0<q):0<exponent (Ordinary.root q):=by
  let H:=Ordinary.root q;have h:0<H:=Ordinary.root_pos hq
  have P:0<poly H (H+1):=poly_pos hq (by linarith)
  change 0<exponent H;unfold exponent;positivity
lemma lower_log {q r:ℝ}(hq:0<q)(hr:Ordinary.root q<r)(upper:r≤Ordinary.root q+1):
    exponent (Ordinary.root q)/(r-Ordinary.root q)≤slope q hq r/(r^2*f (Ordinary.mass (Ordinary.root q)) 0 r):=by
  let H:=Ordinary.root q;let R:=H+1;have h:0<H:=Ordinary.root_pos hq;have rp:=h.trans hr
  have k:0<exponent H:=exponent_pos hq;have d:0<r-H:=sub_pos.mpr hr
  have P:=poly_pos hq hr.le;have P':0<poly H R:=poly_pos hq (by dsimp [R];linarith)
  have rR:r≤R:=upper
  have comp:poly H r≤poly H R:=by unfold poly;nlinarith [mul_nonneg (sub_nonneg.mpr rR) (show 0≤R+r+H by linarith)]
  have β:exponent H*(r*poly H r)≤H^2:=by
    calc exponent H*(r*poly H r)≤exponent H*(R*poly H R):=mul_le_mul_of_nonneg_left (mul_le_mul rR comp P.le (rp.le.trans rR)) k.le
         _=H^2:=by unfold exponent;change H^2/(R*poly H R)*(R*poly H R)=_;field_simp [(rp.trans_le rR).ne',P'.ne']
  have den:0<r^2*f (Ordinary.mass H) 0 r:=mul_pos (sq_pos_of_pos rp) ((neutral_exterior hq).outside _ hr)
  calc exponent H/(r-H)=(exponent H*(r*poly H r))/(r^2*f (Ordinary.mass H) 0 r):=by apply (div_eq_div_iff d.ne' den.ne').2;rw [poly_factor H rp];field_simp [rp.ne'] <;> ring
       _≤_:=div_le_div_of_nonneg_right (β.trans (range hq hr).1) den.le
lemma ratioD {q r:ℝ}(hq:0<q)(hr:Ordinary.root q<r):
    HasDerivAt (ratio q hq)
       (ratio q hq r*(slope q hq r/(r^2*f (Ordinary.mass (Ordinary.root q)) 0 r)-exponent (Ordinary.root q)/(r-Ordinary.root q))) r:=by
  let H:=Ordinary.root q;let k:=exponent H
  have a:0<r-H:=sub_pos.mpr hr
  have p:=((hasDerivAt_id' r).sub_const H).rpow_const (p:=k) (Or.inl a.ne')
  apply ((modeD hq hr).fun_div p (rpow_pos_of_pos a k).ne').congr_deriv
  change (_*(r-H)^k-mode q hq r*(1*k*(r-H)^(k-1)))/((r-H)^k)^2=mode q hq r/(r-H)^k*(_-k/(r-H))
  rw [rpow_sub a _ _,rpow_one];field_simp [a.ne',(rpow_pos_of_pos a k).ne'] <;> ring
theorem ir {q:ℝ}(hq:0<q):Tendsto (mode q hq) (𝓝[>] (Ordinary.root q)) (𝓝 0):=by
  let H:=Ordinary.root q;let k:=exponent H;have hk:0<k:=exponent_pos hq
  have mono:MonotoneOn (ratio q hq) (Ioo H (H+1)):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo H (H+1))
    · intro r hr;exact (ratioD hq hr.1).continuousAt.continuousWithinAt
    · intro r hr;rw [interior_Ioo] at hr;exact (ratioD hq hr.1).differentiableAt.differentiableWithinAt
    · intro r hr;rw [interior_Ioo] at hr;rw [(ratioD hq hr.1).deriv]
      exact mul_nonneg (div_nonneg (positive hq r).le (rpow_nonneg (sub_nonneg.mpr hr.1.le) _)) (sub_nonneg.mpr (lower_log hq hr.1 hr.2.le))
  let R:=H+1/2
  have ri:R∈Ioo H (H+1):=by dsimp [R];constructor <;> linarith
  have pc:ContinuousAt (fun r:ℝ=>(r-H)^k) H:=(continuousAt_id.sub_const H).rpow_const (Or.inr hk.le)
  have pow0:Tendsto (fun r:ℝ=>(r-H)^k) (𝓝[>] H) (𝓝 0):=by simpa only [sub_self,zero_rpow hk.ne'] using pc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi H))
  have lim:=pow0.const_mul (ratio q hq R);rw [mul_zero] at lim
  apply squeeze_zero' (Eventually.of_forall (fun r=>(positive hq r).le)) _ lim
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ri.1)] with r hr low
  have a:0<r-H:=sub_pos.mpr hr
  exact (div_le_iff₀ (rpow_pos_of_pos a k)).mp (mono ⟨hr,(show r<R from low).trans ri.2⟩ ri (le_of_lt low))
theorem physical {q:ℝ}(hq:0<q):Dirichlet (Ordinary.root q) (Ordinary.mass (Ordinary.root q)) 0 (mode q hq):=
  ⟨fun _ hr=>(modeD hq hr).differentiableAt,fun _ hr=>field_equation hq hr,ir hq,uv hq⟩
theorem all_replica {q L G:ℝ}(hq:0<q)(h1:q≠1)(hL:L≠0)(hG:0<G):
    ∃β:ℝ,UVcoefficient (mode q hq) β ∧
      12*Twist.neutral q L G/π<FGgeneral q L G (Ordinary.mass (Ordinary.root q)) β:=by
  obtain ⟨β,u,c⟩:=any_neutral hq h1 hL hG (physical hq)
  exact ⟨β,u,c _ rfl⟩
end AdS4CFT3.Renyi.Shape.Neutral
