import AdS4CFT3.TwistedFlavorShellQuadrature
/-! # Uniform scalar integration on the physical diagonal voltage profile
The continuum annulus uses rho² outside the *radial* integral. Thus the
eventual full kernel can be compared to the exact physical Fourier mass
without exchanging either the singular cutoff or the microscopic limit.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set MeasureTheory Filter Chamber Chamber.Homotopy Independent FlavorCertificate
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

def diagSlice (D:Charges) (k:ℝ) (F:(ℝ×ℝ)×ℝ→ℝ) (t s:ℝ) :=
  F ((phaseLevel D k t,phaseLevel D k t),s)

def diagPrimitive (D:Charges) (k u v:ℝ) (F:(ℝ×ℝ)×ℝ→ℝ) (t:ℝ) :=
  ∫s in u..v,diagSlice D k F t s

theorem diagonal_mem {D:Charges} {k u v:ℝ} (H:D.positive) (kp:0<k)
    (t:ℝ) {s:ℝ} (hs:s∈Set.Icc u v) :
    ((phaseLevel D k t,phaseLevel D k t),s)∈windowBox D u v :=
  ⟨⟨(level_point H kp t).angle,(level_point H kp t).angle⟩,hs⟩

theorem slice_continuous_label {D:Charges} (H:D.positive) (ord:D.ordered) {k u v s:ℝ}
    (kp:0<k) (hs:s∈Set.Icc u v) {F:(ℝ×ℝ)×ℝ→ℝ} (c:ContinuousOn F (windowBox D u v)) :
    Continuous (fun t=>diagSlice D k F t s) := by
  let z:=phaseLevel D k;have hv:=voltage_cont H ord (k:=k)
  have cc:Continuous (fun t:ℝ=>((z t,z t),s)):=(hv.prodMk hv).prodMk continuous_const
  exact continuousOn_univ.mp (c.comp cc.continuousOn (fun t _=>diagonal_mem H kp t hs))

theorem slice_continuous_radial {D:Charges} (H:D.positive) {k u v:ℝ} (kp:0<k)
    {F:(ℝ×ℝ)×ℝ→ℝ} (c:ContinuousOn F (windowBox D u v)) (t:ℝ) :
    ContinuousOn (diagSlice D k F t) (Set.Icc u v) := by
  have cc:Continuous (fun s:ℝ=>((phaseLevel D k t,phaseLevel D k t),s)):=continuous_const.prodMk continuous_id
  exact c.comp cc.continuousOn (fun _ hs=>diagonal_mem H kp t hs)

theorem slice_uniform_radial {D:Charges} (H:D.positive) {k u v:ℝ} (kp:0<k)
    {F:(ℝ×ℝ)×ℝ→ℝ} (c:ContinuousOn F (windowBox D u v)) {e:ℝ} (ep:0<e) :
    ∃γ>0,∀x:ℝ,∀s∈Set.Icc u v,∀t∈Set.Icc u v,|s-t|<γ →
      |diagSlice D k F x s-diagSlice D k F x t|≤e := by
  obtain ⟨γ,gp,U⟩:=Metric.uniformContinuousOn_iff.mp ((window_compact D u v).uniformContinuousOn_of_continuous c) e ep
  refine ⟨γ,gp,fun x s hs t ht close=>?_⟩
  apply (show dist _ _<e from U _ (diagonal_mem H kp x hs) _ (diagonal_mem H kp x ht) ?_).le
  simpa [Prod.dist_eq,Real.dist_eq,max_lt_iff,gp] using close

theorem primitive_abs_bound {D:Charges} (H:D.positive) {k u v B:ℝ} (kp:0<k) (uv:u≤v)
    {F:(ℝ×ℝ)×ℝ→ℝ} (bd:∀z∈windowBox D u v,|F z|≤B) (t:ℝ) :
    |diagPrimitive D k u v F t|≤B*(v-u) := by
  have row(s:ℝ)(hs:s∈Set.uIoc u v):‖diagSlice D k F t s‖≤B:=by
    rw [uIoc_of_le uv] at hs;exact bd _ (diagonal_mem H kp t ⟨hs.1.le,hs.2⟩)
  simpa [diagPrimitive,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr uv)] using
    intervalIntegral.norm_integral_le_of_norm_le_const row

theorem primitive_continuous {D:Charges} (H:D.positive) (ord:D.ordered) {k u v:ℝ}
    (kp:0<k) (uv:u≤v) {F:(ℝ×ℝ)×ℝ→ℝ} (c:ContinuousOn F (windowBox D u v)) :
    Continuous (diagPrimitive D k u v F) := by
  let z:=phaseLevel D k
  have int(t:ℝ):IntervalIntegrable (diagSlice D k F t) volume u v:=by
    apply ContinuousOn.intervalIntegrable;rw [uIcc_of_le uv];exact slice_continuous_radial H kp c t
  apply continuous_iff_continuousAt.mpr;intro x
  apply Metric.continuousAt_iff.mpr;intro ε ep
  let e:=ε/(v-u+1)
  have pos:0<v-u+1:=by linarith
  have em:0<e:=div_pos ep pos
  have small:e*(v-u)<ε:=by have eq:=div_mul_cancel₀ ε pos.ne';change e*(v-u+1)=ε at eq;linarith
  obtain ⟨γ,gp,U⟩:=Metric.uniformContinuousOn_iff.mp ((window_compact D u v).uniformContinuousOn_of_continuous c) e em
  obtain ⟨b,bp,near⟩:=Metric.continuousAt_iff.mp ((voltage_cont H ord (k:=k)).continuousAt (x:=x)) γ gp
  refine ⟨b,bp,fun {y} hy=>?_⟩
  have zy:dist (z y) (z x)<γ:=near hy
  have pt(s:ℝ)(hs:s∈Set.uIoc u v):‖diagSlice D k F y s-diagSlice D k F x s‖≤e:=by
    rw [uIoc_of_le uv] at hs
    have w:s∈Set.Icc u v:=⟨hs.1.le,hs.2⟩
    have ze:dist ((z y,z y),s) ((z x,z x),s)<γ:=by simpa [Prod.dist_eq,max_lt_iff,gp] using zy
    exact (U _ (diagonal_mem H kp y w) _ (diagonal_mem H kp x w) ze).le
  rw [Real.dist_eq,diagPrimitive,diagPrimitive,←intervalIntegral.integral_sub (int y) (int x)]
  have cap:=intervalIntegral.norm_integral_le_of_norm_le_const pt
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr uv)] at cap
  exact cap.trans_lt small

theorem squared_profile_lipschitz {D:Charges} (H:D.positive) (ord:D.ordered) {k e:ℝ} (kp:0<k)
    {f g:ℝ→ℝ} (fi:Integrable (fun t=>f t*rhoLevel D k t^2))
    (gi:Integrable (fun t=>g t*rhoLevel D k t^2)) (close:∀x,|f x-g x|≤e) :
    |weightedSquareProfile D k f-weightedSquareProfile D k g|≤e*squaredProfile D k := by
  unfold weightedSquareProfile squaredProfile;rw [←integral_sub fi gi,←integral_const_mul]
  rw [←Real.norm_eq_abs]
  apply MeasureTheory.norm_integral_le_of_norm_le ((sq_integrable H ord kp).const_mul _) (ae_of_all _ ?_)
  intro x;rw [Real.norm_eq_abs,←sub_mul,abs_mul,abs_of_nonneg (sq_nonneg (rhoLevel D k x))]
  exact mul_le_mul_of_nonneg_right (close x) (sq_nonneg _)

#print axioms primitive_continuous
#print axioms squared_profile_lipschitz
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
