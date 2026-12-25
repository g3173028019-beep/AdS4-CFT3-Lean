import AdS4CFT3.ThermalHairBaldRealGeneralUVEnvelope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Bounded normal momentum on the positive general-radius BF branch

Cooperativity yields monotone positive field and momentum. On each
finite UV interval the pointwise bound k≤2/r gives a linear bound
for Y in terms of the terminal P; hence (log P)′≤C/r². Integrating
the last inequality via the derivative of C/r bounds P uniformly
on the entire half-line. No assumption of finite BF data is used.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.RealGeneral
open Set Filter Real
open scoped Topology

variable {R lam z a K : ℝ} {Y P : ℝ→ℝ}

theorem positive_momentum_mono (E : UVEnvelope R lam z a K)
    (M : RealWeyl.Mode R lam z Y P) (positive : ∀r>R,0<Y r ∧ 0<P r):
    StrictMonoOn P (Ioi a):=by
  apply strictMonoOn_of_deriv_pos (convex_Ioi a)
    (fun r h=>(M.p r (E.cut.trans h)).continuousAt.continuousWithinAt)
  intro r hr
  rw [interior_Ioi] at hr
  have h:a<r:=hr
  rw [(M.p r (E.cut.trans h)).deriv]
  exact mul_pos (E.potential r h.le).1 (positive r (E.cut.trans h)).1

theorem positive_momentum_monotone_closed (E : UVEnvelope R lam z a K)
    (M : RealWeyl.Mode R lam z Y P) (positive : ∀r>R,0<Y r ∧ 0<P r):
    MonotoneOn P (Ici a):=by
  apply monotoneOn_of_deriv_nonneg (convex_Ici a)
    (fun r h=>(M.p r (E.cut.trans_le h)).continuousAt.continuousWithinAt)
  · intro r h;rw [interior_Ici] at h
    exact (M.p r (E.cut.trans h)).differentiableAt.differentiableWithinAt
  · intro r h;rw [interior_Ici] at h
    rw [(M.p r (E.cut.trans h)).deriv]
    exact mul_nonneg (E.potential r h.le).1.le (positive r (E.cut.trans h)).1.le

theorem positive_field_linear_comparison (E : UVEnvelope R lam z a K)
    (M : RealWeyl.Mode R lam z Y P) (positive : ∀r>R,0<Y r ∧ 0<P r):
    ∃ C>0,∀r≥a,Y r≤C*r*P r:=by
  let c:=Y a/P a
  have cpos:0<c:=div_pos (positive a E.cut).1 (positive a E.cut).2
  have pm:=positive_momentum_monotone_closed E M positive
  refine ⟨c+2,by linarith,?_⟩
  intro b hb
  have bp:1≤b:=E.unit.trans hb
  have Pb:0<P b:=(positive b (E.cut.trans_le hb)).2
  have cmp:AntitoneOn (fun r=>Y r-2*P b*r) (Icc a b):=by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
      (fun r hr=>((M.y r (E.cut.trans_le hr.1)).sub ((hasDerivAt_id' r).const_mul (2*P b))).continuousAt.continuousWithinAt)
    · intro r hr;rw [interior_Icc] at hr
      exact ((M.y r (E.cut.trans hr.1)).sub ((hasDerivAt_id' r).const_mul (2*P b))).differentiableAt.differentiableWithinAt
    · intro r hr;rw [interior_Icc] at hr
      rw [((M.y r (E.cut.trans hr.1)).sub ((hasDerivAt_id' r).const_mul (2*P b))).deriv]
      have rr:1≤r:=E.unit.trans hr.1.le
      have H:(RealWeyl.kinetic R r)≤2:= (E.kinetic r hr.1.le).2.trans
        ((div_le_iff₀ (zero_lt_one.trans_le rr)).mpr (by linarith))
      have Q:=mul_le_mul H (pm hr.1.le hb hr.2.le)
        (positive r (E.cut.trans hr.1)).2.le (by norm_num : (0:ℝ)≤2)
      linarith
  have j:=cmp ⟨le_rfl,hb⟩ ⟨hb,le_rfl⟩ hb
  have ya:Y a=c*P a:=by dsimp [c];field_simp [(positive a E.cut).2.ne']
  have pa:P a≤P b:=pm (show a∈Ici a by simp) hb hb
  have ca:Y a≤c*b*P b:=by
    rw [ya]
    have q:=mul_le_mul_of_nonneg_left pa cpos.le
    have p:=mul_le_mul_of_nonneg_right (show c≤c*b by nlinarith) Pb.le
    exact q.trans p
  have t:0≤2*P b*a:=mul_nonneg (mul_nonneg (by norm_num) Pb.le) (zero_lt_one.trans_le E.unit).le
  nlinarith

theorem positive_log_derivative_cap (E : UVEnvelope R lam z a K)
    (M : RealWeyl.Mode R lam z Y P) (positive : ∀r>R,0<Y r ∧ 0<P r):
    ∃ C>0,∀r≥a,RealWeyl.potential R lam z r*Y r/P r≤C/r^2:=by
  obtain ⟨C,Cp,H⟩:=positive_field_linear_comparison E M positive
  refine ⟨K*C,mul_pos E.bound_pos Cp,?_⟩
  intro r h
  have pp:0<P r:=(positive r (E.cut.trans_le h)).2
  have rr:0<r:=zero_lt_one.trans_le (E.unit.trans h)
  have J:=mul_le_mul (E.potential r h).2 (H r h)
    (positive r (E.cut.trans_le h)).1.le (div_nonneg E.bound_pos.le (pow_nonneg rr.le 3))
  apply (div_le_iff₀ pp).mpr
  have e:K/r^3*(C*r*P r)=K*C/r^2*P r:=by field_simp [rr.ne'] <;> ring
  exact J.trans_eq e

theorem positive_momentum_bounded (E : UVEnvelope R lam z a K)
    (M : RealWeyl.Mode R lam z Y P) (positive : ∀r>R,0<Y r ∧ 0<P r):
    ∃ B>0,∀r≥a,P r≤B:=by
  obtain ⟨C,Cp,H⟩:=positive_log_derivative_cap E M positive
  let F:=fun r=>log (P r)+C/r
  have J(r : ℝ)(hr : a≤r):HasDerivAt F
      (RealWeyl.potential R lam z r*Y r/P r-C/r^2) r:=by
    have pp:0<P r:=(positive r (E.cut.trans_le hr)).2
    have rr:0<r:=zero_lt_one.trans_le (E.unit.trans hr)
    have A:HasDerivAt (fun t : ℝ=>C/t) (-C/r^2) r:=by
      convert (hasDerivAt_const r C).fun_div (hasDerivAt_id' r) rr.ne' using 1 <;> ring
    apply (((M.p r (E.cut.trans_le hr)).log pp.ne').fun_add A).congr_deriv
    ring
  have mono:AntitoneOn F (Ici a):=by
    apply antitoneOn_of_deriv_nonpos (convex_Ici a) (fun r h=>(J r h).continuousAt.continuousWithinAt)
    · intro r h;rw [interior_Ici] at h
      exact (J r h.le).differentiableAt.differentiableWithinAt
    · intro r h;rw [interior_Ici] at h
      rw [(J r h.le).deriv];exact sub_nonpos.mpr (H r h.le)
  refine ⟨exp (F a),exp_pos _,?_⟩
  intro r h
  have pp:0<P r:=(positive r (E.cut.trans_le h)).2
  have rr:0<r:=zero_lt_one.trans_le (E.unit.trans h)
  have j:=mono (show a∈Ici a by simp) h h
  have e:log (P r)≤F a:=(le_add_of_nonneg_right (div_nonneg Cp.le rr.le)).trans j
  have p:=Real.exp_le_exp.mpr e
  simpa [exp_log pp] using p

theorem positive_normal_derivative_cap (E : UVEnvelope R lam z a K)
    (M : RealWeyl.Mode R lam z Y P) (positive : ∀r>R,0<Y r ∧ 0<P r):
    ∃ B D,0<B ∧ 0<D ∧ (∀r≥a,P r≤B ∧ 0<RealWeyl.potential R lam z r*Y r ∧
      RealWeyl.potential R lam z r*Y r≤D/r^2):=by
  obtain ⟨B,Bp,H⟩:=positive_momentum_bounded E M positive
  obtain ⟨C,Cp,t⟩:=positive_log_derivative_cap E M positive
  refine ⟨B,C*B,Bp,mul_pos Cp Bp,?_⟩
  intro r h
  have pp:0<P r:=(positive r (E.cut.trans_le h)).2
  have rr:0<r:=zero_lt_one.trans_le (E.unit.trans h)
  have j:RealWeyl.potential R lam z r*Y r≤C/r^2*P r:=(div_le_iff₀ pp).mp (t r h)
  exact ⟨H r h,mul_pos (E.potential r h).1 (positive r (E.cut.trans_le h)).1,
    j.trans ((mul_le_mul_of_nonneg_left (H r h) (div_nonneg Cp.le (sq_nonneg _))).trans_eq (by ring))⟩

#print axioms positive_field_linear_comparison
#print axioms positive_normal_derivative_cap
end AdS4CFT3.Scalar.Thermal.BF.RealGeneral
