import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalActualWave
/-!
# Exact extremal polar optical endpoints and Robin source

The actual extremal incoming amplitude supplies both the UV
Robin source and the physical horizon flux. At positive real
Laplace part the double-zero optical attenuation kills the
shifted energy flux. On the real-frequency axis the true
phase has unit modulus and the conserved physical Wronskian
sees precisely the horizon amplitude.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal

def extPreMomentum (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (u:ℝ):ℂ:=
  -extLightMomentum K c s Y (1-u)-s*Y (1-u)
def extPreShift (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (u:ℝ):ℂ:=
  extPreMomentum K c s Y u+(Polar.S 3 K c u:ℂ)*Y (1-u)
def extRobin (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ):ℂ:=
  -extLightMomentum K c s Y 1+((c/K:ℝ)-s)*Y 1

lemma ext_shift_phase (K c:ℝ) (s:ℂ) (Y:ℝ→ℂ) (u:ℝ):
    Polar.shiftMomentum 3 K c u (extSchY s Y u) (extSchP K c s Y u)=
      phase 3 s u*extPreShift K c s Y u:=by
  unfold Polar.shiftMomentum extSchY extSchP extPreShift extPreMomentum
  ring

lemma ext_shift_continuous {K c:ℝ} (K0:0<K) (rt:rootEq 3 K c):
    ContinuousOn (fun u:ℝ=>(Polar.S 3 K c u:ℂ)) (Icc 0 1):=by
  intro u U
  have P:=denom_positive (by norm_num:0≤(3:ℝ)) le_rfl K0 rt U
  exact (SD (a:=3) (P.1.trans_le P.2).ne').ofReal_comp.continuousAt.continuousWithinAt

lemma ext_uv_momentum {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    Tendsto (fun u=>extLightMomentum K c s Y (1-u)) (𝓝[>](0:ℝ))
      (𝓝 (extLightMomentum K c s Y 1)):=by
  obtain ⟨M,P⟩:=ext_weight_patch K0 rt S
  have G:ContinuousOn (extLightMomentum K c s Y) (Ioc 0 1):=
    (P.inner_continuous A.continuous).continuousOn.div P.phase P.nonzero
  have T:Tendsto (extLightMomentum K c s Y) (𝓝[<](1:ℝ))
      (𝓝 (extLightMomentum K c s Y 1)):=
    (G 1 (by norm_num)).tendsto.mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
        (Filter.mem_of_superset (Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)) Ioo_subset_Ioc_self)))
  have rev:Tendsto (fun u:ℝ=>1-u) (𝓝[>](0:ℝ)) (𝓝[<](1:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have h:Tendsto (fun u:ℝ=>u) (𝓝[>](0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [sub_zero] using h.const_sub (1:ℝ)
    · filter_upwards [self_mem_nhdsWithin] with x X
      exact sub_lt_self _ (show 0<x from X)
  exact T.comp rev

lemma ext_uv_Y {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    Tendsto (fun u=>Y (1-u)) (𝓝[>](0:ℝ)) (𝓝 (Y 1)):=by
  have h:Tendsto (fun u:ℝ=>u) (𝓝[>](0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  apply A.continuous.continuousAt.tendsto.comp
  simpa only [sub_zero] using h.const_sub (1:ℝ)

lemma ext_ir_Y {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    Tendsto (fun u=>Y (1-u)) (𝓝[<](1:ℝ)) (𝓝 H):=by
  have h:Tendsto Y (𝓝[>](0:ℝ)) (𝓝 (Y 0)):=
    A.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [A.horizon] at h
  exact h.comp distance_tip

lemma ext_preShift_uv_limit {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    Tendsto (extPreShift K c s Y) (𝓝[>](0:ℝ)) (𝓝 (extRobin K c s Y)):=by
  have Sh:=end_left (ext_shift_continuous K0 rt)
  rw [uv_shift 3 K c K0.ne'] at Sh
  have W:=ext_uv_momentum K0 rt S A
  have P:=ext_uv_Y A
  have D:=(W.neg.sub (P.const_mul s)).add (Sh.mul P)
  change Tendsto (fun u=>-extLightMomentum K c s Y (1-u)-s*Y (1-u)+(Polar.S 3 K c u:ℂ)*Y (1-u)) _ _
  rw [show extRobin K c s Y=-extLightMomentum K c s Y 1-s*Y 1+(c/K:ℝ)*Y 1 by unfold extRobin;ring]
  exact D

lemma ext_preShift_ir_limit {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    Tendsto (extPreShift K c s Y) (𝓝[<](1:ℝ)) (𝓝 (-s*H)):=by
  have Sh:=end_right (ext_shift_continuous K0 rt)
  have n:=denom_positive (by norm_num:0≤(3:ℝ)) le_rfl K0 rt (show (1:ℝ)∈Icc 0 1 by norm_num)
  rw [tip_shift (n.1.trans_le n.2).ne',Complex.ofReal_zero] at Sh
  have W:=(ext_light_momentum_tip K0 rt S A).comp distance_tip
  have P:=ext_ir_Y A
  have D:=(W.neg.sub (P.const_mul s)).add (Sh.mul P)
  change Tendsto (fun u=>-extLightMomentum K c s Y (1-u)-s*Y (1-u)+(Polar.S 3 K c u:ℂ)*Y (1-u)) _ _
  simpa only [Function.comp_apply,neg_zero,zero_sub,zero_mul,add_zero,neg_mul] using D

lemma ext_boundary_field {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    Tendsto (extSchY s Y) (𝓝[>](0:ℝ)) (𝓝 (Y 1)):=by
  change Tendsto (fun u=>phase 3 s u*Y (1-u)) _ _
  simpa only [one_mul] using (ext_phase_boundary s).mul (ext_uv_Y A)

lemma ext_boundary_shift {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0≤s.re)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    Tendsto (fun u=>Polar.shiftMomentum 3 K c u (extSchY s Y u) (extSchP K c s Y u))
      (𝓝[>](0:ℝ)) (𝓝 (extRobin K c s Y)):=by
  simpa only [←ext_shift_phase,one_mul] using
    (ext_phase_boundary s).mul (ext_preShift_uv_limit K0 rt S A)

theorem ext_growing_tip {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:0<s.re)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    Tendsto (Polar.flux 3 K c s (extSchY s Y) (extSchP K c s Y))
      (𝓝[<](1:ℝ)) (𝓝 0):=by
  have E:=ext_phase_decay S
  have y:Tendsto (extSchY s Y) (𝓝[<](1:ℝ)) (𝓝 0):=by
    change Tendsto (fun u=>phase 3 s u*Y (1-u)) _ _
    simpa only [zero_mul] using E.mul (ext_ir_Y A)
  have p:Tendsto (fun u=>Polar.shiftMomentum 3 K c u (extSchY s Y u) (extSchP K c s Y u))
      (𝓝[<](1:ℝ)) (𝓝 0):=by
    simpa only [←ext_shift_phase,zero_mul] using E.mul (ext_preShift_ir_limit K0 rt S.le A)
  change Tendsto (fun u=>dot (s*extSchY s Y u)
    (Polar.shiftMomentum 3 K c u (extSchY s Y u) (extSchP K c s Y u))) _ _
  simpa [dot] using dot_limit (y.const_mul s) p

theorem ext_real_axis_tip {K c:ℝ} {s H:ℂ} {Y:ℝ→ℂ}
    (K0:0<K) (rt:rootEq 3 K c) (S:s.re=0)
    (A:SingleSolves s (w 3 s) (loadP 3 K c) H Y):
    Tendsto (fun u=>cross (extSchY s Y u) (extSchP K c s Y u))
      (𝓝[<](1:ℝ)) (𝓝 (-s.im*normSq H)):=by
  have E:∀u:ℝ,cross (extSchY s Y u) (extSchP K c s Y u)=cross (Y (1-u)) (extPreMomentum K c s Y u):=by
    intro u
    have C:cross (extSchY s Y u) (extSchP K c s Y u)=
      normSq (phase 3 s u)*cross (Y (1-u)) (extPreMomentum K c s Y u):=by
      simp [extSchY,extSchP,extPreMomentum,cross,normSq_apply,Complex.mul_re,Complex.mul_im]
      ring
    rw [C,phase_real_axis 3 S,one_mul]
  have W:=(ext_light_momentum_tip K0 rt (le_of_eq S.symm) A).comp distance_tip
  have P:=ext_ir_Y A
  have M:Tendsto (extPreMomentum K c s Y) (𝓝[<](1:ℝ)) (𝓝 (-s*H)):=by
    change Tendsto (fun u=>-extLightMomentum K c s Y (1-u)-s*Y (1-u)) _ _
    simpa only [Function.comp_apply,neg_zero,zero_sub,neg_mul] using W.neg.sub (P.const_mul s)
  rw [show (fun u=>cross (extSchY s Y u) (extSchP K c s Y u))=
    fun u=>cross (Y (1-u)) (extPreMomentum K c s Y u) from funext E]
  convert cross_limit P M using 1
  simp [cross,normSq_apply,Complex.mul_re,Complex.mul_im,S]
  ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
