import AdS4CFT3.ThermalHairPolarReciprocalCut
import AdS4CFT3.ThermalHairPolarFluxBalance

/-!
# Equal-frequency reciprocity on the real axis and the retarded side

Both fields are the actual incoming waves at the same frequency. No
second incoming boundary problem at −z is needed. Time reversal is
used only inside the canonical concomitant. The common ingoing phase
is bounded (it need not have a limit on the oscillatory axis).
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux
open Set Filter Complex
open scoped Topology

theorem regularEqualCut_limit {R : ℝ} {d s Z p b phase : ℝ→ℂ} {d₀ k p₀ b₀ γ lam z : ℂ} {w y : ℝ→Cell}
    {a e : ℝ→Advanced} {t u : Advanced} (G : Background R d s Z p b) (O : HorizonGeometry R d s Z p b d₀ k p₀ b₀)
    (A : Ingoing R d s Z p γ lam z w phase a t) (B : Ingoing R d s Z p γ lam z y phase e u)
    (ng : gap R d₀ lam z≠0) :
    Tendsto (fun r : ℝ=>regularEqualCut r (d r) (s r) (p r) γ lam z (a r) (e r)) (𝓝[>]R)
      (𝓝 (regularEqualCut R d₀ 0 p₀ γ lam z t u)) := by
  let f:=fun q : Six × (Six × Six)=>regularEqualCut (q.1 0) (q.1 1) (q.1 2) (q.1 4) γ lam z (advFields q.2.1) (advFields q.2.2)
  let q:= (geometryTip R d₀ k p₀ b₀,asFields t,asFields u)
  have rn:(R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr G.radius.ne'
  have r0:q.1 0≠0:=rn
  have gg:gap (q.1 0) (q.1 1) lam z≠0:=ng
  have cf:ContinuousAt f q:=by
    dsimp only [f,regularEqualCut,radialOdd,advFields,gap];fun_prop (disch := first | exact gg | exact r0 | positivity)
  have H:=cf.tendsto.comp (O.regular.prodMk_nhds (A.regular.prodMk_nhds B.regular))
  simpa [f,q,Function.comp_def,geometry,geometryTip] using H

theorem laplace_gap_tendsto {R : ℝ} {d s Z p b : ℝ→ℂ} {d₀ k p₀ b₀ lam z : ℂ} (rp : 0<R)
    (O : HorizonGeometry R d s Z p b d₀ k p₀ b₀) :
    Tendsto (fun r : ℝ=>gap r (d r) lam z) (𝓝[>]R) (𝓝 (gap R d₀ lam z)) := by
  have rn:(R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr rp.ne'
  have f:=tendsto_pi_nhds.mp O.regular
  have R0:Tendsto (fun r : ℝ=>(r:ℂ)) (𝓝[>]R) (𝓝 (R:ℂ)):=f 0
  have D:Tendsto d (𝓝[>]R) (𝓝 d₀):=f 1
  exact (((D.const_mul lam).div ((R0.pow 2).const_mul 2) (mul_ne_zero (by norm_num) (pow_ne_zero _ rn))).add
    (tendsto_const_nhds.div R0 rn))

theorem Ingoing.exterior_mixed {R : ℝ} {d s Z p b h : ℝ→ℂ} {γ lam z : ℂ} {w : ℝ→Cell}
    {a : ℝ→Advanced} {t : Advanced} (G : Background R d s Z p b) (I : Ingoing R d s Z p γ lam z w h a t) (nz : z≠0) :
    ∀ᶠ r : ℝ in 𝓝[>]R,shiftPoly r (d r) (s r) (Z r) (p r) γ lam z (a r)=0 := by
  filter_upwards [self_mem_nhdsWithin,I.nonzero,I.state,I.slope] with r e hn wr sr
  have rn:=Complex.ofReal_ne_zero.mpr (G.radius.trans e).ne'
  rw [exact_mixed_transfer rn (G.positiveSpeed r e) nz hn,←wr,sr,sub_self,mul_zero]

theorem equal_incoming_boundary_vanish {R : ℝ} {d s Z p b mass h : ℝ→ℂ} {γ lam z d₀ k p₀ b₀ : ℂ}
    (G : Background R d s Z p b) (O : HorizonGeometry R d s Z p b d₀ k p₀ b₀) (nz : z≠0) (ng : gap R d₀ lam z≠0)
    {w y : ℝ→Cell} {a e : ℝ→Advanced} {t u : Advanced}
    (U : OnShell R d s Z p b mass γ lam z w) (V : OnShell R d s Z p b mass γ lam z y)
    (A : Ingoing R d s Z p γ lam z w h a t) (B : Ingoing R d s Z p γ lam z y h e u)
    (bounded : ∃K : ℝ,∀ᶠ r : ℝ in 𝓝[>]R,‖h r‖≤K) :
    Tendsto (value d s Z p γ lam z w (reverseWave y)) (𝓝[>]R) (𝓝 0) := by
  have M:=regularEqualCut_limit G O A B ng
  rw [regularEqualCut_tip_zero ng (A.limit_rows G O U nz) (B.limit_rows G O V nz)] at M
  obtain ⟨K,bounded⟩:=bounded
  have H:IsBoundedUnder (·≤·) (𝓝[>]R) (norm ∘ fun r=>(h r)^2):=by
    apply isBoundedUnder_of_eventually_le (a:=K^2)
    filter_upwards [bounded] with r cr
    change ‖h r^2‖≤K^2
    rw [norm_pow];exact pow_le_pow_left₀ (norm_nonneg _) cr 2
  apply (isBoundedUnder_le_mul_tendsto_zero H M).congr'
  filter_upwards [self_mem_nhdsWithin,A.state,B.state,A.slope,B.slope,A.exterior_mixed G nz,B.exterior_mixed G nz,
    (laplace_gap_tendsto G.radius O).eventually_ne ng] with r er wa ye as' es' rowA rowB gn
  have rn:=Complex.ofReal_ne_zero.mpr (G.radius.trans er).ne';have sn:=G.positiveSpeed r er
  dsimp only [value,reverseWave]
  rw [←reduction_of_canonical_cut rn sn nz,reverse_off,as',es',wa,ye,same_ingoing_cut rn sn gn _ rowA rowB]

theorem MetricTrace.reversed {z m h j : ℂ} {w : ℝ→Cell} (W : MetricTrace z w m h j) :
    MetricTrace (-z) (reverseWave w) m h (-j) := by
  refine ⟨W.angular,W.lapse,?_,W.size,?_⟩
  · convert W.shift.neg using 1 <;> first | (funext r;dsimp [reverseWave,reverseState,pack];ring) | ring
  · convert W.current.neg using 1 <;> first | (funext r;dsimp [reverseWave,reverseState,pack];ring) | ring

theorem BFPacket.reversed {log weight s : ℝ→ℂ} {w : ℝ→Cell} {α β : ℂ} (B : BFPacket log weight s w α β) :
    BFPacket log weight s (reverseWave w) α β := ⟨B.response,B.normal⟩

theorem bulk_reciprocity {R : ℝ} {d s Z p b mass log weight phase : ℝ→ℂ} {γ lam z d₀ k p₀ b₀ : ℂ}
    (G : Background R d s Z p b) (T : HorizonGeometry R d s Z p b d₀ k p₀ b₀) (gu : MetricInfinity d s Z p) (L : Scale log weight)
    (nz : z≠0) (ng : gap R d₀ lam z≠0) {w y : ℝ→Cell} {a e : ℝ→Advanced} {t u : Advanced}
    (U : OnShell R d s Z p b mass γ lam z w) (V : OnShell R d s Z p b mass γ lam z y)
    (A : Ingoing R d s Z p γ lam z w phase a t) (B : Ingoing R d s Z p γ lam z y phase e u)
    (bounded : ∃K : ℝ,∀ᶠ r : ℝ in 𝓝[>]R,‖phase r‖≤K)
    {m h j α β n k' l α' β' : ℂ} (M : MetricTrace z w m h j) (N : MetricTrace z y n k' l)
    (C : BFPacket log weight s w α β) (D : BFPacket log weight s y α' β')
    (wc : Tendsto (fun r : ℝ=>(r:ℂ)*w r 3) atTop (𝓝 0)) (yc : Tendsto (fun r : ℝ=>(r:ℂ)*y r 3) atTop (𝓝 0)) :
    boundaryValue γ lam z m h j α β n k' (-l) α' β'=0 := by
  have H:=equal_incoming_boundary_vanish G T nz ng U V A B bounded
  have sn:∀ᶠ r in atTop,s r≠0:=by filter_upwards [eventually_gt_atTop R] with r er using G.positiveSpeed r er
  have Q:=entire_UV_value (γ:=γ) (lam:=lam) gu L sn nz M N.reversed C D.reversed wc (show Tendsto
    (fun r : ℝ=>(r:ℂ)*reverseWave y r 3) atTop (𝓝 0) from yc)
  exact (match_ends G U V.reversed nz H Q).symm

#print axioms equal_incoming_boundary_vanish
#print axioms bulk_reciprocity
end AdS4CFT3.Scalar.Thermal.Polar.Flux
