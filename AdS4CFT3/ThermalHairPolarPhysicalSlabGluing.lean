import AdS4CFT3.ThermalHairPolarConstraintTangency
import AdS4CFT3.ThermalHairPolarSpectralTwoEinsteinColumns

/-!
# Gluing the true near-horizon solution to the polynomial exterior ray

The holomorphic Cauchy propagation is initialized strictly inside the
ordinary part of the seed slab. Its canonical state agrees on the
whole overlap by the same finite Volterra uniqueness used to construct
the ray. Gluing inside that overlap avoids an assumed differentiable
matching corner. The ADM constraint propagates from this one radius;
no independent global on-shell family or future/UV connection matrix
is assumed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex FiniteTransfer ConstraintLift
open scoped Topology

abbrev PhysicalDirection (d s Z φ p : ℝ→ℝ) (g γ lam : ℝ) (z : ℂ) (r : ℝ) (w : Cell) :=
  polynomialVelocity r (d r) (s r) (Z r) (p r) (quarticPrime g (φ r)) (quarticHessian g (φ r)) γ lam z w

theorem matching_direction {a g : ℝ} {d s Z φ p : ℝ→ℝ} (G : RealExterior a d s Z φ p g) (γ lam : ℝ) (z : ℂ)
    {r : ℝ} (ar : a≤r) (v : Cell) :
    G.chart.row γ lam z ⟨r,ar⟩ v=PhysicalDirection d s Z φ p g γ lam z r v :=by
  obtain ⟨d₀,s₀,Z₀,p₀,b₀,M₀⟩:=G.realRows ⟨r,ar⟩
  simp only [RayGeometry.row,d₀,s₀,Z₀,p₀,b₀,M₀,PhysicalDirection]

theorem local_overlap {R a t g γ lam : ℝ} {d s Z φ p : ℝ→ℝ} (G : RealExterior a d s Z φ p g)
    (ra : R<a) {z : ℂ} {w : ℝ→Cell}
    (J : ∀r∈Ioo R t,HasDerivAt w (PhysicalDirection d s Z φ p g γ lam z r (w r)) r) {r : ℝ} (ar : a≤r) (rt : r<t) :
    G.chart.solution γ lam z (w a) r=w r :=by
  have c:ContinuousOn w (Icc a r):=fun u h=>(J u ⟨ra.trans_le h.1,h.2.trans_lt rt⟩).continuousAt.continuousWithinAt
  let P:Traj a r:=⟨fun x=>w x,continuousOn_iff_continuous_domRestrict.mp c⟩
  have law:RadialSolution ar (actualMatrix (G.chart.box r) γ lam z) (w a) P:=by
    refine ⟨rfl,?_⟩
    intro x h
    have xjet:=J x ⟨ra.trans h.1,h.2.trans rt⟩
    have q:PhysicalDirection d s Z φ p g γ lam z x (w x)=
        actualMatrix (G.chart.box r) γ lam z ⟨x,Ioo_subset_Icc_self h⟩ (P ⟨x,Ioo_subset_Icc_self h⟩):=by
      rw [←matching_direction G γ lam z h.1.le, matrix_exterior_actual];rfl
    apply (xjet.congr_deriv q).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds h.1 h.2] with u v using extRad_at P (Ioo_subset_Icc_self v)
  let u:Icc a r:=⟨r,ar,le_rfl⟩
  exact (G.chart.box_value ar γ lam z (w a) u).trans (congrArg (fun Q : Traj a r=>Q u) ((G.chart.chosen_row ar γ lam z (w a)).unique law))

theorem extends_locally_physical {R a t g γ lam : ℝ} {d s Z φ p : ℝ→ℝ} (G : RealExterior a d s Z φ p g)
    (ra : R<a) (at' : a<t) {z : ℂ} {w : ℝ→Cell}
    (J : ∀r∈Ioo R t,HasDerivAt w (PhysicalDirection d s Z φ p g γ lam z r (w r)) r) :
    ∃v : ℝ→Cell,v a=w a ∧ EqOn v w (Ioo R t) ∧ (∀r∈Ici a,v r=G.chart.solution γ lam z (w a) r) ∧
      ∀r,R<r → HasDerivAt v (PhysicalDirection d s Z φ p g γ lam z r (v r)) r :=by
  let m:=(a+t)/2
  have am:a<m:=by dsimp [m];linarith
  have mt:m<t:=by dsimp [m];linarith
  let q:=G.chart.solution γ lam z (w a)
  let v:=fun r=>if r<m then w r else q r
  have small:EqOn v w (Ioo R t):=by
    intro r h;by_cases x:r<m
    · simp [v,x]
    · exact (if_neg x).trans (local_overlap G ra J (am.le.trans (le_of_not_gt x)) h.2)
  have large (r : ℝ) (h : a≤r):v r=q r:=by
    by_cases x:r<m
    · exact (if_pos x).trans (local_overlap G ra J h (x.trans mt)).symm
    · exact if_neg x
  refine ⟨v,small ⟨ra,at'⟩,small,large,?_⟩
  intro r er;by_cases rt:r<t
  · have h:=J r ⟨er,rt⟩;rw [←small ⟨er,rt⟩] at h
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds er rt] with u hu using small hu
  · have mr:m<r:=mt.trans_le (le_of_not_gt rt)
    have ar:a<r:=am.trans mr
    have d:=(G.chart.cauchy γ lam z (w a)).2 r ar
    change HasDerivAt q (G.chart.row γ lam z ⟨r,ar.le⟩ (q r)) r at d
    rw [matching_direction G γ lam z ar.le,←large r ar.le] at d
    apply d.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ar] with u hu using large u hu.le

theorem graft_adm {R a t g γ lam : ℝ} {d s Z φ p : ℝ→ℝ} (G : RealExterior a d s Z φ p g)
    (ra : R<a) (at' : a<t) {z : ℂ} (zn : z≠0) {w : ℝ→Cell}
    (J : ∀r∈Ioo R t,HasDerivAt w (PhysicalDirection d s Z φ p g γ lam z r (w r)) r)
    (geom : ∀r,R<r → GeometricJet r (reField d) (reField s) (reField Z) (reField p)
      (reField (fun x=>quarticPrime g (φ x))) (reField (fun x=>quarticHessian g (φ x))) γ)
    (reg : ∀r,R<r → (r:ℂ)≠0 ∧ (s r:ℂ)≠0 ∧ (Z r:ℂ)≠0)
    (init : diagonal a (d a) (s a) (Z a) (p a) (quarticPrime g (φ a)) γ lam z (w a)=0) :
    ∃v : ℝ→Cell,v a=w a ∧ EqOn v w (Ioo R t) ∧
      OnShell R (reField d) (reField s) (reField Z) (reField p) (reField (fun r=>quarticPrime g (φ r)))
        (reField (fun r=>quarticHessian g (φ r))) γ lam z v :=by
  obtain ⟨v,h,co,_,jet⟩:=extends_locally_physical G ra at' J
  have i:ConstraintLift.residual a (d a) (s a) (Z a) (p a) (quarticPrime g (φ a)) γ lam z (v a)=0:=by
    obtain ⟨n,s,_⟩:=reg a ra
    rw [original_residual n s zn,h,init,mul_zero]
  have out:=preserves_exterior_kernel (lam:=(lam:ℂ)) ra geom reg jet i
  have E (r : ℝ) (er : R<r):diagonal r (d r) (s r) (Z r) (p r) (quarticPrime g (φ r)) γ lam z (v r)=0:=by
    obtain ⟨rn,sn,_⟩:=reg r er
    have d:=out r er;dsimp only [reField] at d;rw [original_residual rn sn zn] at d
    exact (mul_eq_zero.mp d).resolve_left (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 rn)) sn) zn)
  refine ⟨v,h,co,⟨?_,E⟩⟩
  intro r er i;have b:=hasDerivAt_pi.mp (jet r er) i
  dsimp only [reField]
  rw [on_shell_polynomial (reg r er).2.2 (E r er)];exact b

#print axioms local_overlap
#print axioms graft_adm
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
