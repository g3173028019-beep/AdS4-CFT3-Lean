import AdS4CFT3.TwistedRegularTrial
/-! # Moving interior quantiles along arbitrary diverging rank subsequences
A monotone bracket by two fixed quantiles controls the removed endpoint even
at the first subleading order. This is the compactness input for uniform
bulk asymptotics, which is stronger than pointwise convergence at fixed q. -/
noncomputable section
namespace AdS4CFT3.Twisted.RadialBethe
open Filter Set Complex
open scoped Topology
structure BulkTrack (r i:ℕ→ℕ)(t:ℝ):Prop where
  grows:Tendsto r atTop atTop
  interior:t∈Ioo 0 1
  phase:Tendsto (fun n=>origin (r n) (i n)) atTop (𝓝 t)
theorem BulkTrack.valid {r i:ℕ→ℕ}{t:ℝ}(T:BulkTrack r i t):∀ᶠ n in atTop,0 < i n ∧ i n<r n:=by
  filter_upwards [T.grows.eventually (eventually_gt_atTop 0),T.phase.eventually (Ioo_mem_nhds T.interior.1 T.interior.2)] with n hN h
  have hn:0<(r n:ℝ):=by exact_mod_cast hN
  refine ⟨Nat.pos_of_ne_zero (fun e=>by have hh:=h.1;simpa [origin,e] using hh),?_⟩
  have hu:= (div_lt_iff₀ hn).1 h.2;simpa using (show (i n:ℝ)<r n by simpa using hu)
private theorem origin_lt {N a b:ℕ}(hN:0<N)(H:origin N a<origin N b):a<b:=by
  have hn:0<(N:ℝ):=by exact_mod_cast hN
  exact_mod_cast (div_lt_div_iff_of_pos_right hn).mp H
private theorem bracket {r i:ℕ→ℕ}{t:ℝ}(T:BulkTrack r i t)(b:Bool):
    ∃a∈Ioo (0:ℝ) 1,∀ᶠ n in atTop,armCount b (r n) (bin (r n) a)≤armCount b (r n) (i n):=by
  have gt:=T.grows.eventually (eventually_gt_atTop (0:ℕ))
  cases b
  · let a:ℝ:=(1+t)/2
    have ha:a∈Ioo 0 1:=⟨by dsimp [a];linarith [T.interior.1],by dsimp [a];linarith [T.interior.2]⟩
    have hq:=(origin_limit (show a∈Ico 0 1 from ⟨ha.1.le,ha.2⟩)).comp T.grows
    refine ⟨a,ha,?_⟩
    filter_upwards [T.phase.eventually_lt hq (show t<a by dsimp [a];linarith [T.interior.2]),gt] with n H hN
    have e:=origin_lt hN H
    change r n-(bin (r n) a+1)≤r n-(i n+1);omega
  · let a:ℝ:=t/2
    have ha:a∈Ioo 0 1:=⟨by dsimp [a];linarith [T.interior.1],by dsimp [a];linarith [T.interior.2]⟩
    have hq:=(origin_limit (show a∈Ico 0 1 from ⟨ha.1.le,ha.2⟩)).comp T.grows
    refine ⟨a,ha,?_⟩
    filter_upwards [hq.eventually_lt T.phase (show a<t by dsimp [a];linarith [T.interior.1]),gt] with n H hN
    exact (origin_lt hN H).le
theorem track_window {r i:ℕ→ℕ}{t D:ℝ}(T:BulkTrack r i t)(hD:0<D)(b:Bool):
    Tendsto (fun n=>(armCount b (r n) (i n):ℝ)*scaleN (r n)) atTop atTop ∧
    Tendsto (fun n=>Real.exp (-D*((armCount b (r n) (i n):ℝ)*scaleN (r n)))/scaleN (r n)) atTop (𝓝 0):=by
  obtain ⟨a,ha,hc⟩:=bracket T b
  have scale (n:ℕ):0≤scaleN (r n):=by unfold scaleN;positivity
  have CMP:∀ᶠ n in atTop,(armCount b (r n) (bin (r n) a):ℝ)*scaleN (r n)≤(armCount b (r n) (i n):ℝ)*scaleN (r n):=by
    filter_upwards [hc] with n H;exact mul_le_mul_of_nonneg_right (by exact_mod_cast H) (scale n)
  constructor
  · apply tendsto_atTop_mono' atTop CMP
    simpa only [Function.comp_def,mul_comm (scaleN _),armCount] using (arm_width ha b).comp T.grows
  · apply squeeze_zero' (Eventually.of_forall fun n=>div_nonneg (Real.exp_pos _).le (scale n)) _ ((arm_tail ha hD b).comp T.grows)
    filter_upwards [CMP] with n H;exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left H (neg_nonpos.mpr hD.le))) (scale n)
private theorem cos_good {θ:ℝ}(H:θ∈Ioo 0 (2*Real.pi)):Real.cos θ<1:=by
  have hs:=Real.sin_pos_of_pos_of_lt_pi (x:=θ/2) (by linarith [H.1]) (by linarith [H.2])
  have he:=Real.cos_two_mul (θ/2);rw [show 2*(θ/2)=θ by ring] at he
  nlinarith [Real.sin_sq_add_cos_sq (θ/2),sq_pos_of_pos hs]
theorem track_arm {r i:ℕ→ℕ}{t:ℝ}(T:BulkTrack r i t)(p b:Bool):
    Tendsto (fun n=>armCorr p b (r n) (i n)) atTop (𝓝 0):=by
  have hD:0<symSpacing:=by unfold symSpacing;positivity
  let Ψ:=fun n=>center (r n) (i n)
  have hψ:Tendsto Ψ atTop (𝓝 (Real.pi*t)):=T.phase.const_mul _
  obtain ⟨hm,hs⟩:=track_window T hD b
  have B (a:ℝ)(ha:Real.cos (Real.pi*t+a)<1):Tendsto (fun n=>(shiftedArm (pickLog p) b a (r n) (i n)+
      scaleN (r n)/2*pickLog p (Ψ n+a) 0+pickPart p (unitLi (Ψ n+a)/slope symSpacing (armK b*scaleN (r n))))/scaleN (r n)) atTop (𝓝 0):=
    first_row p hD ha (hψ.add_const a) (scaleN_limit.comp T.grows) hm hs
  have h1:=mul_pos Real.pi_pos T.interior.1
  have h2:Real.pi*t<Real.pi:=by simpa using mul_lt_mul_of_pos_left T.interior.2 Real.pi_pos
  have e:=((B 0 (cos_good ⟨by linarith,by linarith [Real.pi_pos]⟩)).sub (B Real.pi (cos_good ⟨by linarith [Real.pi_pos],by linarith⟩))).const_mul 2
  simp only [sub_zero,mul_zero,add_zero] at e
  apply e.congr;intro n
  have EQ (s:ℝ)(v:ℂ):pickPart p (residue s/v)=2*(pickPart p (unitLi s/v)-pickPart p (unitLi (s+Real.pi)/v)):=by
    rw [show residue s/v=(2:ℝ) • (unitLi s/v-unitLi (s+Real.pi)/v) by unfold residue;rw [Complex.real_smul];push_cast;ring,map_smul,map_sub,smul_eq_mul]
  unfold armCorr;rw [arm_two,EQ];unfold twoSpecies;dsimp only [Ψ];ring
#print axioms track_arm
end AdS4CFT3.Twisted.RadialBethe
