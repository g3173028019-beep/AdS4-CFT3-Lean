import AdS4CFT3.DiskQESAngularPhysicalRadialHardyCore
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# A finite L¹ function cannot carry nonzero linearly degenerate endpoint flux

Suppose an honest scalar F is integrable on a radial interval
near zero and p(t) is positive but bounded above by C t there.
If the actual product p F has a finite real endpoint limit,
that limit must be zero. A nonzero limit would force
|F(t)|≥c/t on an actual interval; the literal logarithmic
integral then contradicts finite L¹. This endpoint lemma
will apply at the physical disk axis after reflection of
t↦1−t to real source work and weighted Jacobi currents.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular

theorem integrable_linearly_degenerate_flux_zero {f p : ℝ→ℝ} {b C ℓ : ℝ}
    (B : 0<b) (C0 : 0<C)
    (I : IntegrableOn f (Ioo (0:ℝ) b) volume)
    (P : ∀t∈Ioo (0:ℝ) b,0<p t ∧ p t≤C*t)
    (L : Tendsto (fun t=>p t*f t) (𝓝[>] (0:ℝ)) (𝓝 ℓ)):
    ℓ=0 := by
  by_contra N
  have N0:0<abs ℓ:=abs_pos.mpr N
  have L0:abs ℓ/2<abs ℓ:=by linarith only [N0]
  have E:∀ᶠt:ℝ in 𝓝[>] (0:ℝ),|ℓ|/2<abs (p t*f t):=
    L.abs.eventually (lt_mem_nhds L0)
  obtain ⟨d,D,W⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp E
  have D0:0<d:=D
  let s:=min (d/2) (b/2)
  have S:0<s:=lt_min (by linarith only [D0]) (by linarith only [B])
  have SD:s<d:=(min_le_left _ _).trans_lt (by linarith only [D0])
  have SB:s<b:=(min_le_right _ _).trans_lt (by linarith only [B])
  let c:=|ℓ|/(2*C)
  have c0:0<c:=div_pos N0 (by positivity)
  let V:=∫t in Ioo (0:ℝ) b,|f t|
  have J:IntegrableOn (fun t=>|f t|) (Ioo (0:ℝ) b) volume:=I.abs
  have A:∀t∈Ioo (0:ℝ) d,t<b→c/t≤|f t|:=by
    intro t T TB
    obtain ⟨P0,P1⟩:=P t ⟨T.1,TB⟩
    have K:=W T
    change abs ℓ/2<abs (p t*f t) at K
    rw [abs_mul,abs_of_pos P0] at K
    have K0:=mul_le_mul_of_nonneg_right P1 (abs_nonneg (f t))
    unfold c
    apply (div_le_iff₀ T.1).mpr
    apply (div_le_iff₀ (by positivity : 0<2*C)).mpr
    have X:=K.le.trans K0
    nlinarith only [X]
  have B0:∀r∈Ioo (0:ℝ) s,c*(log s-log r)≤V:=by
    intro r R
    have M:Ioc r s⊆Ioo (0:ℝ) b:=fun t T=>⟨R.1.trans T.1,T.2.trans_lt SB⟩
    have G:IntegrableOn (fun t=>c/t) (Ioc r s) volume:=by
      have C:ContinuousOn (fun x:ℝ=>c/x) (Icc r s):=continuousOn_const.div continuous_id.continuousOn
        (fun x X=>(R.1.trans_le X.1).ne')
      exact (C.intervalIntegrable_of_Icc R.2.le).1
    have L1:(∫t in Ioc r s,c/t)≤∫t in Ioc r s,|f t|:=by
      apply setIntegral_mono_on G (J.mono_set M) measurableSet_Ioc
      exact fun t T=>A t ⟨(M T).1,T.2.trans_lt SD⟩ (M T).2
    have L2:(∫t in Ioc r s,|f t|)≤V:=by
      apply setIntegral_mono_set J
      · exact ae_of_all _ fun _=>abs_nonneg _
      · exact ae_of_all _ M
    have E:(∫t in Ioc r s,c/t)=c*(log s-log r):=by
      rw [←intervalIntegral.integral_of_le R.2.le]
      simp_rw [div_eq_mul_inv]
      rw [intervalIntegral.integral_const_mul,integral_inv_of_pos R.1 S,log_div S.ne' R.1.ne']
    exact E ▸ L1.trans L2
  have Z:∀ᶠr:ℝ in 𝓝[>] (0:ℝ),log r<log s-V/c:=
    tendsto_log_nhdsGT_zero.eventually_lt_atBot _
  have M0:∀ᶠr:ℝ in 𝓝[>] (0:ℝ),r∈Ioo (0:ℝ) s:=Ioo_mem_nhdsGT S
  obtain ⟨r,R,Zr⟩:=(M0.and Z).exists
  have EB:c*(V/c)=V:=by field_simp [c0.ne']
  have K:=mul_lt_mul_of_pos_left (by linarith only [Zr] : V/c<log s-log r) c0
  rw [EB] at K
  exact (not_lt_of_ge (B0 r R)) K

#print axioms integrable_linearly_degenerate_flux_zero
end AdS4CFT3.DiskQES.Angular
