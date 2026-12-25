import AdS4CFT3.BulkScalarPacketBFDataProcessing
import AdS4CFT3.BulkScalarAlternateFaithful

/-!
# Integrable fractional boundary weights on the moving reference cap

For −1<s<0 the factor y_z^s is singular at the boundary, but independent
of log radius. One may differentiate the moving cap against this fixed
integrable weight. Uniform control is only required of the remaining
smooth factor and time derivative. Replacing the weighted derivative
by an assumption of continuity on the closed cap would be incorrect.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.ScalarPacket.Shape
open BulkBallGravity

theorem cap_power_integrable {s : ℝ} (sp : -1<s) :
    IntegrableOn (fun p:Three=>(p 2)^s) (capRegion 0 0 1) := by
  have I : IntegrableOn (fun p:Point=>p.2^s) (openWedge 0 0 1) :=
    (power_integrable_on_rectangle (a:=0) (b:=0) sp (by norm_num : 0<(1:ℝ))).mono_set
      (wedge_in_cap (by norm_num) 0 0)
  have W : chartEquiv ⁻¹' openWedge 0 0 1=capRegion 0 0 1 := by
    ext p; exact (equivalent_domains 0 0 1 p).symm
  have J:=(chart_measure.integrableOn_comp_preimage chartEquiv.measurableEmbedding).mpr I
  rwa [W] at J

theorem integrable_weight_times (w f : Three→ℝ) (W : IntegrableOn w (capRegion 0 0 1)) (C : Continuous f) :
    IntegrableOn (fun p=>w p*f p) (capRegion 0 0 1) := by
  have K : IsCompact enclosing := isCompact_Icc
  obtain ⟨A,hA⟩:=K.exists_bound_of_continuousOn C.continuousOn
  apply (W.norm.const_mul A).mono' (W.aestronglyMeasurable.mul C.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (capRegion_meas 0 0 1)] with p hp
  change ‖w p*f p‖≤A*‖w p‖
  rw [norm_mul,mul_comm A]
  exact mul_le_mul_of_nonneg_left (hA p (unit_enclosed hp)) (norm_nonneg _)

theorem weighted_unit_derivative (w : Three→ℝ) (W : IntegrableOn w (capRegion 0 0 1))
    (f g : ℝ→Three→ℝ) (t : ℝ) (C : Continuous f.uncurry) (V : Continuous g.uncurry)
    (D : ∀s p,HasDerivAt (fun r=>w p*f r p) (w p*g s p) s) :
    HasDerivAt (fun s=>∫p in capRegion 0 0 1,w p*f s p) (∫p in capRegion 0 0 1,w p*g t p) t := by
  let J:=Icc (t-1) (t+1)
  have hJ : J∈𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have K : IsCompact (J ×ˢ enclosing) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨A,hA⟩:=K.exists_bound_of_continuousOn V.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume.restrict (capRegion 0 0 1))
    (F:=fun s p=>w p*f s p) (F':=fun s p=>w p*g s p) (bound:=fun p=>A*‖w p‖) hJ
    (Eventually.of_forall (fun s=>W.aestronglyMeasurable.mul (C.uncurry_left s).aestronglyMeasurable))
    (integrable_weight_times w _ W (C.uncurry_left t))
    (W.aestronglyMeasurable.mul (V.uncurry_left t).aestronglyMeasurable)
    (by filter_upwards [ae_restrict_mem (capRegion_meas 0 0 1)] with p hp s hs
        rw [norm_mul,mul_comm A]; exact mul_le_mul_of_nonneg_left (hA (s,p) ⟨hs,unit_enclosed hp⟩) (norm_nonneg _))
    (W.norm.const_mul A) (ae_of_all _ (fun p s _=>D s p))).2

def flowCore (q f : Three→ℝ) (s d a b vx vy t : ℝ) (p : Three) :=
  pref (s+4) t*(1-originSq 0 0 p)*q (orbit a b vx vy t p)+2*d*pref (s+2) t*(f (orbit a b vx vy t p))^2

def rateCore (q f : Three→ℝ) (s d a b vx vy t : ℝ) (p : Three) :=
  pref (s+4) t*(1-originSq 0 0 p)*((s+4)*q (orbit a b vx vy t p)+along q a b vx vy t p)+
    2*d*pref (s+2) t*((s+2)*(f (orbit a b vx vy t p))^2+2*f (orbit a b vx vy t p)*along f a b vx vy t p)

theorem cores_continuous {q f : Three→ℝ} (Q : ContDiff ℝ 1 q) (F : ContDiff ℝ 1 f)
    (s d a b vx vy : ℝ) :
    Continuous (flowCore q f s d a b vx vy).uncurry ∧ Continuous (rateCore q f s d a b vx vy).uncurry := by
  have cq:=Q.continuous.comp (orbit_joint a b vx vy); have cf:=F.continuous.comp (orbit_joint a b vx vy)
  have dq:=along_joint Q a b vx vy; have df:=along_joint F a b vx vy
  have nu : Continuous (fun z:ℝ×Three=>originSq 0 0 z.2) := by unfold originSq; fun_prop
  have k (c:ℝ) : Continuous (fun z:ℝ×Three=>pref c z.1) := (continuous_fst.const_mul c).rexp
  have rad:=(continuous_const (y:=(1:ℝ))).sub nu
  exact ⟨(((k (s+4)).mul rad).mul cq).add (((k (s+2)).const_mul (2*d)).mul (cf.pow 2)),
    (((k (s+4)).mul rad).mul ((cq.const_mul (s+4)).add dq)).add
      (((k (s+2)).const_mul (2*d)).mul (((cf.pow 2).const_mul (s+2)).add ((cf.const_mul 2).mul df)))⟩

theorem fractional_shape_derivative {q f : Three→ℝ} (Q : ContDiff ℝ 1 q) (F : ContDiff ℝ 1 f)
    {s : ℝ} (sp : -1<s) (d a b vx vy t : ℝ) :
    HasDerivAt (flowEnergy q f s d a b vx vy)
      (∫p in capRegion 0 0 1,flowRate q f s d a b vx vy t p) t := by
  obtain ⟨A,B⟩:=cores_continuous Q F s d a b vx vy
  exact weighted_unit_derivative _ (cap_power_integrable sp) (flowCore q f s d a b vx vy)
    (rateCore q f s d a b vx vy) t A B (local_flow_derivative Q F s d a b vx vy)

#print axioms cap_power_integrable
#print axioms fractional_shape_derivative
end AdS4CFT3.ScalarPacket.Shape
