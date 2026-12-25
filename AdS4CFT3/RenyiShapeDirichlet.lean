import AdS4CFT3.RenyiShapeUnique
/-! # Value boundary conditions alone select the BPS mode
Even a bound on the derivative at the bolt need not be presumed. A
mean-value sample forces the conserved Wronskian to vanish, after which
regularity of the flux follows from the equation. -/
noncomputable section
namespace AdS4CFT3.Renyi.Shape
open Real Filter Set
open scoped Topology
lemma sampling {H:ℝ}{y:ℝ→ℝ}(dy:∀r,H<r→DifferentiableAt ℝ y r)(ir:Tendsto y (𝓝[>] H) (𝓝 0)):
    ∃u:ℕ→ℝ,(∀n,H<u n) ∧ Tendsto u atTop (𝓝[>] H) ∧ Tendsto (fun n=>(u n-H)*deriv y (u n)) atTop (𝓝 0):=by
  let e:=fun n:ℕ=>1/((n:ℝ)+1)
  have ep(n:ℕ):0<e n:=by dsimp [e];positivity
  have ez:Tendsto e atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  let A:=fun n:ℕ=>H+e n
  let B:=fun n:ℕ=>H+2*e n
  have ha(n:ℕ):H<A n:=by dsimp [A];linarith [ep n]
  have hab(n:ℕ):A n<B n:=by dsimp [A,B];linarith [ep n]
  have mp(n:ℕ):∃s∈Ioo (A n) (B n),deriv y s=(y (B n)-y (A n))/(B n-A n):=by
    apply exists_deriv_eq_slope y (hab n)
    · intro s hs;exact (dy s ((ha n).trans_le hs.1)).continuousAt.continuousWithinAt
    · intro s hs;exact (dy s ((ha n).trans hs.1)).differentiableWithinAt
  choose u hu hd using mp
  have hp(n:ℕ):H<u n:=(ha n).trans (hu n).1
  have az:Tendsto A atTop (𝓝 H):=by simpa only [add_zero] using ez.const_add H
  have bz:Tendsto B atTop (𝓝 H):=by simpa only [mul_zero,add_zero] using (ez.const_mul 2).const_add H
  have uz:Tendsto u atTop (𝓝 H):=tendsto_of_tendsto_of_tendsto_of_le_of_le az bz (fun n=>(hu n).1.le) (fun n=>(hu n).2.le)
  have ya:=ir.comp (tendsto_nhdsWithin_iff.mpr ⟨az,Eventually.of_forall ha⟩)
  have yb:=ir.comp (tendsto_nhdsWithin_iff.mpr ⟨bz,Eventually.of_forall (fun n=>(ha n).trans (hab n))⟩)
  have δ:Tendsto (fun n=>y (B n)-y (A n)) atTop (𝓝 0):=by simpa only [Function.comp_apply,sub_zero] using yb.sub ya
  refine ⟨u,hp,tendsto_nhdsWithin_iff.mpr ⟨uz,Eventually.of_forall hp⟩,?_⟩
  apply squeeze_zero_norm' _ (show Tendsto (fun n=>2*‖y (B n)-y (A n)‖) atTop (𝓝 0) by simpa only [norm_zero,mul_zero] using δ.norm.const_mul 2)
  apply Eventually.of_forall;intro n
  have hB:B n-A n=e n:=by unfold A B;ring
  have bounds:0<(u n-H)/e n ∧ (u n-H)/e n≤2:=by
    refine ⟨div_pos (sub_pos.mpr (hp n)) (ep n),(div_le_iff₀ (ep n)).2 ?_⟩
    have h:=(hu n).2;change u n<H+2*e n at h;linarith
  rw [hd n,hB,show (u n-H)*((y (B n)-y (A n))/e n)=((u n-H)/e n)*(y (B n)-y (A n)) by ring,norm_mul,Real.norm_of_nonneg bounds.1.le]
  exact mul_le_mul_of_nonneg_right bounds.2 (norm_nonneg _)
lemma G_bolt(H:ℝ)(hH:1/2<H):G H H=0:=by unfold G f m;field_simp [show H≠0 by linarith] <;> ring
lemma G_slope {H:ℝ}(hH:1/2<H):Tendsto (fun r=>G H r/(r-H)) (𝓝[>] H) (𝓝 (fp (m H) (m H) H)):=by
  have h:= (hasDerivAt_iff_tendsto_slope_left_right.mp (f_deriv (m H) (m H) (show H≠0 by linarith))).2
  change Tendsto (_root_.slope (G H) H) _ _ at h
  have e:_root_.slope (G H) H=(fun r=>G H r/(r-H)):=by funext r;rw [_root_.slope_def_field,G_bolt H hH,sub_zero]
  rwa [e] at h
theorem selected_dirichlet {H:ℝ}(hH:1/2<H){y:ℝ→ℝ}(dy:∀r,H<r→DifferentiableAt ℝ y r)
    (eqn:∀r,H<r→HasDerivAt (Flux H y) (r^2/G H r*y r) r)
    (ir:Tendsto y (𝓝[>] H) (𝓝 0))(uv:Tendsto y atTop (𝓝 1)){r:ℝ}(hr:H<r):y r=radial H r:=by
  obtain ⟨u,hu,uz,small⟩:=sampling dy ir
  have z:=uz.mono_right nhdsWithin_le_nhds
  have F:Tendsto (fun n=>Flux H y (u n)) atTop (𝓝 0):=by
    have d:=(G_slope hH).comp uz
    have h:=((z.pow 2).mul d).mul small;rw [mul_zero] at h
    apply h.congr;intro n;dsimp [Function.comp_def,Flux];field_simp [(sub_pos.mpr (hu n)).ne'] <;> ring
  have B:Tendsto (fun n=>diffFlux H y (u n)) atTop (𝓝 0):=by
    have h:= F.sub ((z.add_const (m H)).mul (ir.comp uz))
    simpa only [Function.comp_apply,diffFlux,mul_zero,sub_zero] using h
  obtain ⟨c,ec⟩:=const_on (fun t ht=>wronskian hH dy eqn ht)
  have c0:c=0:=by
    have h:=B.mul ((vanishes hH).comp uz);rw [mul_zero] at h
    exact tendsto_nhds_unique (tendsto_const_nhds.congr (fun n=>(ec (u n) (hu n)).symm)) h
  have id:Flux H y=ᶠ[𝓝[>] H] (fun t=>(t+m H)*y t):=by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((ec t ht).trans c0)).resolve_right (positive hH ht).ne')
  have endF:Tendsto (Flux H y) (𝓝[>] H) (𝓝 0):=by
    have a:Tendsto (fun t:ℝ=>t+m H) (𝓝[>] H) (𝓝 (H+m H)):=(continuousAt_id.add continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
    have h:=a.mul ir;rw [mul_zero] at h;exact h.congr' id.symm
  exact selected hH ⟨dy,eqn,ir,endF,uv⟩ hr
end AdS4CFT3.Renyi.Shape
