import AdS4CFT3.ThermalHairPolarHorizonMatrixControl
import AdS4CFT3.ThermalHairPolarNormalUniqueness

/-!
# Shrinking an actual Schur chart forces the center to be a contraction

Restriction commutes with the actual metric/scalar Schur inverse, not
just its formal polynomial part. The three pairs of fast columns vanish
at S_H=0. Their uniform cap can therefore be made arbitrarily small even
without a differentiable extension of any of the coefficients to the tip.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Set Filter Complex
open scoped Topology

variable {R b t : ℝ}
def restrictPoint (tb : t≤b) (x : Icc R t) : Icc R b := ⟨x,⟨x.2.1,x.2.2.trans tb⟩⟩
def restrictPath (tb : t≤b) (f : SlabPath R b) : SlabPath R t :=
  ⟨fun x=>f (restrictPoint tb x),f.continuous.comp (continuous_subtype_val.subtype_mk _)⟩

def restrictChart (tb : t≤b) (H : MatterChart (Icc R b)) : MatterChart (Icc R t) where
  radius:=restrictPath tb H.radius
  mass:=restrictPath tb H.mass
  metricMix:=restrictPath tb H.metricMix
  invRadius:=restrictPath tb H.invRadius
  lapse:=restrictPath tb H.lapse
  speed:=restrictPath tb H.speed
  redshift:=restrictPath tb H.redshift
  profile:=restrictPath tb H.profile
  potentialSlope:=restrictPath tb H.potentialSlope

theorem restrict_schur (tb : t≤b) (H : MatterChart (Icc R b)) (γ lam z : ℂ) (x : Icc R t) :
    schur (restrictChart tb H).toChart γ lam z x=schur H.toChart γ lam z (restrictPoint tb x) := rfl

theorem pointwise_ring_inverse {X : Type*} [TopologicalSpace X] [CompactSpace X] (f : Path X) (p : ∀x,f x≠0) (x : X) :
    Ring.inverse f x=(f x)⁻¹ := by
  have k:=congrArg (fun g : Path X=>g x) (Ring.mul_inverse_cancel f (nonvanishing_gives_unit f p))
  change f x*Ring.inverse f x=1 at k
  apply mul_left_cancel₀ (p x);rw [k,mul_inv_cancel₀ (p x)]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 32000 in
theorem restrict_column (tb : t≤b) {H : MatterChart (Icc R b)} {γ lam z : ℂ}
    (n : ∀x,schur H.toChart γ lam z x≠0) (i : Fin 3) (j : Fin 4) :
    geometricColumn (restrictChart tb H) γ lam z i j=restrictPath tb (geometricColumn H γ lam z i j) := by
  have nt (x : Icc R t) : schur (restrictChart tb H).toChart γ lam z x≠0:=n (restrictPoint tb x)
  have eq (x : Icc R t) :
      Ring.inverse (schur (restrictChart tb H).toChart γ lam z) x=Ring.inverse (schur H.toChart γ lam z) (restrictPoint tb x):=by
    rw [pointwise_ring_inverse _ nt,pointwise_ring_inverse _ n];rfl
  have iv:Ring.inverse (schur (restrictChart tb H).toChart γ lam z)=restrictPath tb (Ring.inverse (schur H.toChart γ lam z)):=ContinuousMap.ext eq
  ext x
  simp only [geometricColumn,physicalLoads,metricSlot,areaSlot,iv]
  fin_cases i <;> fin_cases j <;> rfl

theorem restrict_bound (tb : t≤b) (f : SlabPath R b) : ‖restrictPath tb f‖≤‖f‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).mpr (fun x=>f.norm_coe_le_norm (restrictPoint tb x))

theorem common_small_tip {ι : Type*} [Finite ι] (rb : R<b) (a : ι→SlabPath R b)
    (tip : ∀i,a i ⟨R,⟨le_rfl,rb.le⟩⟩=0) {ε δ : ℝ} (ep : 0<ε) (dp : 0<δ) :
    ∃ t,∃ rt : R<t,∃ tb : t≤b,t-R≤δ ∧ ∀ i,‖restrictPath tb (a i)‖≤ε := by
  have small (i : ι) : ∀ᶠ x in 𝓝 R,‖extendPath rb.le (a i) x‖<ε:=by
    have h:=((extend_continuous (rb:=rb.le) (a i)).norm.continuousAt (x:=R)).tendsto
    have zero:‖extendPath rb.le (a i) R‖=0:=by
      rw [extend_at _ (show R∈Icc R b from ⟨le_rfl,rb.le⟩),tip,norm_zero]
    rw [zero] at h;exact h.eventually (Iio_mem_nhds ep)
  have both:=Filter.eventually_all.mpr small
  obtain ⟨e,ep',q⟩:=Metric.mem_nhds_iff.mp both
  let w:=min (b-R) (min δ (e/2))
  have wp:0<w:=lt_min (sub_pos.mpr rb) (lt_min dp (half_pos ep'))
  have wb:w≤b-R:=min_le_left ..
  have wd:w≤δ:=(min_le_right ..).trans (min_le_left ..)
  have we:w≤e/2:=(min_le_right ..).trans (min_le_right ..)
  have tb:R+w≤b:=by linarith
  refine ⟨R+w,by linarith,tb,by linarith,?_⟩
  intro i;apply (ContinuousMap.norm_le _ ep.le).mpr;intro x
  have dist:dist (x:ℝ) R<e:=by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr x.property.1)];linarith [x.property.2]
  have v:=q (Metric.mem_ball.mpr dist) i
  have xx : (x:ℝ)∈Icc R b:=⟨x.2.1,x.2.2.trans tb⟩
  rw [extend_at (rb:=rb.le) (a i) xx] at v
  exact v.le

theorem true_center_contraction {H : MatterChart (Icc R b)} (rb : R<b) {γ lam z : ℂ}
    (n : ∀x,schur H.toChart γ lam z x≠0) (tip : H.speed ⟨R,⟨le_rfl,rb.le⟩⟩=0) {M : ℝ} (mp : 1≤M) :
    ∃ t,∃ rt : R<t,∃ tb : t≤b,∀ A B : Op (SlabPath R t),‖A‖≤M → ‖B‖≤M →
      ‖horizonOperator (restrictChart tb H) (integralOp rt.le) (fun _=>A) (fun _=>B) γ lam z‖<1 := by
  let L : Fin 3→Fin 4→SlabPath R b:=geometricColumn H γ lam z
  let K:=‖L‖
  have kp:0≤K:=norm_nonneg _
  have lp:0<M:=lt_of_lt_of_le zero_lt_one mp
  let a : Fin 3 × Bool→SlabPath R b:=fun u=>if u.2 then L u.1 2 else L u.1 3
  have eh:0<1/(8*M):=by positivity
  have dh:0<1/(8*M*(K+1)):=by positivity
  obtain ⟨t,rt,tb,wd,v⟩:=common_small_tip rb a (fun ⟨i,c⟩=>by
    have q:=normal_tip_suppression H γ lam z _ tip i
    cases c <;> simp_all [a,L]) eh dh
  have row (i : Fin 3) (j : Fin 4) : ‖geometricColumn (restrictChart tb H) γ lam z i j‖≤K:=by
    rw [restrict_column tb n]
    exact (restrict_bound tb (L i j)).trans ((norm_le_pi_norm (L i) j).trans (norm_le_pi_norm L i))
  have fast (i : Fin 3) :
    ‖geometricColumn (restrictChart tb H) γ lam z i 2‖≤1/(8*M) ∧
    ‖geometricColumn (restrictChart tb H) γ lam z i 3‖≤1/(8*M):=by
    rw [restrict_column tb n,restrict_column tb n]
    exact ⟨by simpa only [a,ite_true,Bool.true_eq] using v (i,true),by simpa [a] using v (i,false)⟩
  refine ⟨t,rt,tb,?_⟩;intro A B na nb
  have cap (i : Fin 3) : ‖normalOp (fun _=>A) (fun _=>B) z i‖≤M:=by
    fin_cases i
    · exact ContinuousLinearMap.norm_id_le.trans mp
    · exact na
    · exact nb
  apply (horizon_operator_bound (norm_integralOp rt.le) kp eh.le lp.le
    (fun i=>⟨row i 0,row i 1⟩) fast cap).trans_lt
  have d:0<8*M*(K+1):=by positivity
  have ws: (t-R)*(8*M*(K+1))≤1:=(le_div_iff₀ d).mp wd
  have e:(8*M)*(1/(8*M))=1:=by field_simp [lp.ne']
  nlinarith [mul_nonneg (sub_nonneg.mpr rt.le) lp.le]

#print axioms common_small_tip
#print axioms true_center_contraction
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
