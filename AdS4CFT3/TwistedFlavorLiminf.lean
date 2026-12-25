import AdS4CFT3.TwistedFlavorBinnedLower
import AdS4CFT3.TwistedFlavorSampledDual
/-! # Sharp lower large-rank bound for the actual unequal-flavor Bethe vacuum
No spacing, density law, angular concentration, limit saddle, or isolation
hypothesis on a competitor is used. The finite original Li₂/CS potential
is tested against the physical three-chamber dual voltage, including
saturated walls and arbitrary radial mass in the exterior. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set MeasureTheory Filter Chamber Chamber.Homotopy Independent FlavorCertificate
open scoped Topology
theorem genuine_finite_lower {N M k:ℕ}{p:Region}{η:ℝ}(hk:0<k)(hm:0<M)(hn:0<N)(h:Independent.allowed p η){w:Point N}(S:Baryonic.State p (levelTime k hk) η w){T:ℝ}(ht:1≤T):
    let D:=sortedD p η;let δ:=step D k M
    2*μk D k/3≤vacuumValue k p η w+(k:ℝ)*δ*max D.c D.a+(T/Real.sqrt N)/δ*(μk D k/3)+(M:ℝ)*(err T/δ):=by
  intro D δ
  have H:D.positive:=sorted_pos h;have ho:D.ordered:=sorted_order p η;have kp:0<(k:ℝ):=by exact_mod_cast hk
  have dp:0<δ:=step_pos H ho kp hm;have n:0<(N:ℝ):=by exact_mod_cast hn
  let x:=position w;let a:=start D k;let u:=base (M:=M) a δ;let q:=fun i:Fin N=>index (M:=M) a dp (x i)
  obtain ⟨c,C,G⟩:=dual_tags H ho kp dp u (FlavorCertificate.separated a dp)
  let v:=frozen D k x q c;let z:=fun j=>phaseLevel D k (c j)
  have cell(j:Fin M)(i:Fin N)(hi:i∈binFiber q (some j)):x i∈Ico (u j) (u j+δ):=idx_inside dp ((mem_filter.mp hi).2)
  have near(j:Fin M)(i:Fin N)(hi:i∈binFiber q (some j)):|c j-x i|≤δ:=by apply abs_le.mpr;constructor <;>linarith [(cell j i hi).1,(cell j i hi).2,(C j).1,(C j).2]
  have out(i:Fin N)(hi:i∈binFiber q none):rhoLevel D k (x i)=0:=by
    apply outside_zero H ho kp
    have e:=idx_outside (M:=M) (a:=a) (t:=x i) dp ((mem_filter.mp hi).2)
    change x i<start D k ∨ start D k+(M:ℝ)*step D k M≤x i at e
    simpa only [step_end hm] using e
  have t0:0≤T:=by linarith
  have er:0≤err T:=by unfold err;positivity [Vbound_nonneg]
  have de:δ≤δ+T/Real.sqrt N:=le_add_of_nonneg_right (div_nonneg t0 (Real.sqrt_nonneg _))
  have A:=sampled_lower H ho kp hn dp de er x q c near out G
  have B:=binned_test hk hn S q u z v dp ht (frozen_volt H kp x q c) (fun j=>(level_point H kp _).angle)
    (fun j i hi=>⟨(cell j i hi).1,(cell j i hi).2.le⟩) (fun j _ hi=>frozen_in D k x q c hi)
  have E:=A.trans B
  have id:(δ+T/Real.sqrt N)/δ*(μk D k/3)=μk D k/3+(T/Real.sqrt N)/δ*(μk D k/3):=by rw [add_div,div_self dp.ne'];ring
  rw [id] at E;linarith
theorem genuine_liminf {k:ℕ}(hk:0<k){p:Region}{η:ℝ}(h:Independent.allowed p η){ε:ℝ}(he:0<ε):
    ∀ᶠ N:ℕ in atTop,∀w:Point N,Baryonic.State p (levelTime k hk) η w→
      2*μk (sortedD p η) k/3-ε≤vacuumValue k p η w:=by
  let D:=sortedD p η;have kp:0<(k:ℝ):=by exact_mod_cast hk
  have e:0<ε/3:=by linarith
  have mlim:Tendsto (fun M:ℕ=>(k:ℝ)*step D k M*max D.c D.a) atTop (𝓝 0):=by simpa using ((step_zero D k).const_mul (k:ℝ)).mul_const (max D.c D.a)
  obtain ⟨M,mp,ma⟩:=((eventually_gt_atTop (0:ℕ)).and (mlim.eventually_lt_const e)).exists
  let δ:=step D k M
  have tlim:Tendsto (fun T:ℝ=>(M:ℝ)*(err T/δ)) atTop (𝓝 0):=by simpa using (err_tends.div_const δ).const_mul (M:ℝ)
  obtain ⟨T,tp,ta⟩:=((eventually_ge_atTop (1:ℝ)).and (tlim.eventually_lt_const e)).exists
  have ns:Tendsto (fun N:ℕ=>Real.sqrt N) atTop atTop:=Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have nlim:Tendsto (fun N:ℕ=>(T/Real.sqrt N)/δ*(μk D k/3)) atTop (𝓝 0):=by
    simpa using (((tendsto_const_nhds (x:=T)).div_atTop ns).div_const δ).mul_const (μk D k/3)
  filter_upwards [eventually_gt_atTop (0:ℕ),nlim.eventually_lt_const e] with N hn nb
  intro w S
  have B:=genuine_finite_lower hk mp hn h S tp
  change 2*μk D k/3≤vacuumValue k p η w+k*δ*max D.c D.a+(T/Real.sqrt N)/δ*(μk D k/3)+M*(err T/δ) at B
  change 2*μk D k/3-ε≤_;change (k:ℝ)*δ*max D.c D.a<ε/3 at ma;linarith
#print axioms genuine_finite_lower
#print axioms genuine_liminf
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
