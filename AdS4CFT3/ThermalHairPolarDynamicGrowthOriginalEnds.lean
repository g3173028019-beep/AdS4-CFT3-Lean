import AdS4CFT3.ThermalHairPolarDynamicFiniteHairGrowthBound
import AdS4CFT3.ThermalHairPolarDynamicUVCorrectedBoundaryEnergy

/-!
# Real growth exclusion using original Dirichlet BF energy and ingoing traces

The nonlinear corrected shift has the same renormalized energy
at the AdS end as the original diagonal BF shift. At the
nonextremal tip it is regular and the four genuine ingoing
canonical components tend to zero. Thus the uniform potential
bound rules out high real growth using the original physical
boundary data rather than postulating new independent shifted
energy limits.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex ComplexConjugate
open scoped Topology

def originalDiagonalShift (q:ℝ→Data) (r:ℝ):SymShift:=
  ⟨-((q r).lam)^2*((q r).lam+2)/(r*((q r).L)^2),0,r^3*bHat (q r)⟩

def aDeltaHat (q:Data):ℝ:=(1-q.d^3)*q.lam^2*(q.lam+2)/q.L^2

theorem corrected_pair_difference (q:ℝ→Data) (r:ℝ) (rn:r≠0) (u:Canonical):
    pairEnergy (fullShift (correctedShift q r) u)=
      pairEnergy (fullShift (originalDiagonalShift q r) u)+
        twoPotential (aDeltaHat (q r)/r) (r*cHat (q r)) (r^3*extraBhat (q r)) u.x u.y:=by
  rw [full_shift_energy,full_shift_energy]
  unfold correctedShift originalDiagonalShift aDeltaHat correctedBhat aHat quadratic twoPotential
  dsimp only
  ring

theorem shift_coefficients_limit {α:Type*} {μ:Filter α} {y:α → Coordinates} {y0:Coordinates}
    {g l:ℝ} (Y:Tendsto y μ (𝓝 y0))
    (ln:(fromCoordinates g l y0).L≠0) (tn:T (fromCoordinates g l y0)≠0):
    let q:=fun t=>fromCoordinates g l (y t)
    let q0:=fromCoordinates g l y0
    Tendsto (fun t=>aHat (q t)) μ (𝓝 (aHat q0)) ∧
    Tendsto (fun t=>aDeltaHat (q t)) μ (𝓝 (aDeltaHat q0)) ∧
    Tendsto (fun t=>cHat (q t)) μ (𝓝 (cHat q0)) ∧
    Tendsto (fun t=>bHat (q t)) μ (𝓝 (bHat q0)) ∧
    Tendsto (fun t=>extraBhat (q t)) μ (𝓝 (extraBhat q0)):=by
  let q:=fun t=>fromCoordinates g l (y t)
  let q0:=fromCoordinates g l y0
  have J:=tendsto_pi_nhds.mp Y
  have d:Tendsto (fun t=>(q t).d) μ (𝓝 q0.d):=J 0
  have f:Tendsto (fun t=>(q t).F) μ (𝓝 q0.F):=J 1
  have e:Tendsto (fun t=>(q t).L) μ (𝓝 q0.L):=J 2
  have p:Tendsto (fun t=>(q t).P) μ (𝓝 q0.P):=J 3
  have b:Tendsto (fun t=>(q t).Q) μ (𝓝 q0.Q):=J 4
  have t:Tendsto (fun t=>T (q t)) μ (𝓝 (T q0)):=
    e.add ((f.const_mul (2*g)).mul (p.pow 2))
  have A:Tendsto (fun t=>aHat (q t)) μ (𝓝 (aHat q0)):=by
    convert (((d.pow 3).const_mul (-1)).mul_const (l^2*(l+2))).div
      (e.pow 2) (pow_ne_zero 2 ln) using 1 <;>
      first | rfl | (funext t;dsimp [aHat,q,fromCoordinates];ring) | (dsimp [aHat,q0,fromCoordinates];ring)
  have Ad:Tendsto (fun t=>aDeltaHat (q t)) μ (𝓝 (aDeltaHat q0)):=by
    have one:Tendsto (fun _ : α=>(1:ℝ)) μ (𝓝 1):=tendsto_const_nhds
    convert (((one.sub (d.pow 3)).mul_const (l^2*(l+2)))).div
      (e.pow 2) (pow_ne_zero 2 ln) using 1 <;>
      first | rfl | (funext t;dsimp [aDeltaHat,q,fromCoordinates];ring) | (dsimp [aDeltaHat,q0,fromCoordinates];ring)
  have C:Tendsto (fun t=>cHat (q t)) μ (𝓝 (cHat q0)):=by
    convert (((d.const_mul (-2*g*l)).mul p).mul f).div e ln using 1 <;>
      first | rfl | (funext t;dsimp [cHat,q,fromCoordinates];ring) | (dsimp [cHat,q0,fromCoordinates];ring)
  have B:Tendsto (fun t=>bHat (q t)) μ (𝓝 (bHat q0)):=f.const_mul (3*g)
  have EB:Tendsto (fun t=>extraBhat (q t)) μ (𝓝 (extraBhat q0)):=
    ((((d.const_mul (4*g^2)).mul f).mul p).mul (b.sub (p.const_mul 3))).div t tn
  exact ⟨A,Ad,C,B,EB⟩

theorem original_to_corrected_energy_uv {g l:ℝ} {x:ℝ → Coordinates}
    (gn:g≠0) (ln:l≠0) (l2:l+2≠0) (X:Tendsto x atTop (𝓝 (uvOrigin l)))
    {u:ℝ→Canonical} {x0 β:ℂ}
    (U:Tendsto (fun r=>(u r).x) atTop (𝓝 x0))
    (W:Tendsto (bfResponseWeight (fun r=>(u r).y)) atTop (𝓝 β))
    (old:Tendsto (fun r=>pairEnergy
      (fullShift (originalDiagonalShift (fun t=>fromCoordinates g l (x t)) r) (u r))) atTop (𝓝 0)):
    Tendsto (fun r=>pairEnergy
      (fullShift (correctedShift (fun t=>fromCoordinates g l (x t)) r) (u r))) atTop (𝓝 0):=by
  let q:ℝ→Data:=fun t=>fromCoordinates g l (x t)
  let q0:=fromCoordinates g l (uvOrigin l)
  have ND:=uv_origin_nondegenerate g l gn ln l2
  obtain ⟨A,Ad,C,B,EB⟩:=shift_coefficients_limit X ND.ell ND.total
  have e0:extraBhat q0=0:=by simp [q0,fromCoordinates,uvOrigin,extraBhat,extraBload]
  rw [e0] at EB
  have j:=corrected_shift_delta_uv_zero Ad C EB U W
  apply (show Tendsto (fun r=>pairEnergy (fullShift (originalDiagonalShift q r) (u r))+
      twoPotential (aDeltaHat (q r)/r) (r*cHat (q r)) (r^3*extraBhat (q r)) (u r).x (u r).y)
      atTop (𝓝 0) by simpa only [zero_add] using old.add j).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  exact (corrected_pair_difference q r rp.ne' (u r)).symm

theorem corrected_ingoing_energy_zero {R g l:ℝ} {x:ℝ → Coordinates}
    (H:FiniteHairExterior R g l x) {u:ℝ→Canonical}
    (X:Tendsto (fun r=>(u r).x) (𝓝[>]R) (𝓝 0))
    (W:Tendsto (fun r=>(u r).y) (𝓝[>]R) (𝓝 0))
    (P:Tendsto (fun r=>(u r).p) (𝓝[>]R) (𝓝 0))
    (Q:Tendsto (fun r=>(u r).q) (𝓝[>]R) (𝓝 0)):
    Tendsto (fun r=>pairEnergy
      (fullShift (correctedShift (fun t=>fromCoordinates g l (x t)) r) (u r)))
      (𝓝[>]R) (𝓝 0):=by
  let q:ℝ→Data:=fun t=>fromCoordinates g l (x t)
  obtain ⟨x0,T0,ND,h,reg⟩:=H.tip
  let q0:=fromCoordinates g l x0
  obtain ⟨A,Ad,C,B,EB⟩:=shift_coefficients_limit T0 ND.ell ND.total
  have rt:Tendsto (fun r:ℝ=>r) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have A':Tendsto (fun r=>aHat (q r)/r) (𝓝[>]R) (𝓝 (aHat q0/R)):=A.div rt H.radius.ne'
  have C':Tendsto (fun r=>r*cHat (q r)) (𝓝[>]R) (𝓝 (R*cHat q0)):=rt.mul C
  have B':Tendsto (fun r=>r^3*correctedBhat (q r)) (𝓝[>]R) (𝓝 (R^3*correctedBhat q0)):=
    (rt.pow 3).mul (B.add EB)
  have j:=corrected_shift_horizon_zero A' C' B' X W
  have u0:Tendsto (fun r=>pairEnergy (u r)) (𝓝[>]R) (𝓝 0):=by
    have a:=(Complex.continuous_conj.continuousAt.tendsto.comp X).mul P
    have b:=(Complex.continuous_conj.continuousAt.tendsto.comp W).mul Q
    have ab:Tendsto (fun r=>conj (u r).x*(u r).p+conj (u r).y*(u r).q)
        (𝓝[>]R) (𝓝 (0:ℂ)):=by
      convert a.add b using 1 <;> first | rfl | simp | (funext r; rfl)
    change Tendsto (fun r=>(conj (u r).x*(u r).p+conj (u r).y*(u r).q).re) (𝓝[>]R) (𝓝 0)
    exact Complex.continuous_re.continuousAt.tendsto.comp ab
  apply (show Tendsto (fun r=>pairEnergy (u r)+twoPotential
    (aHat (q r)/r) (r*cHat (q r)) (r^3*correctedBhat (q r)) (u r).x (u r).y)
      (𝓝[>]R) (𝓝 0) by simpa only [zero_add] using u0.add j).congr'
  filter_upwards with r
  rw [full_shift_energy]
  rfl

theorem finite_hair_real_growth_from_original_ends {R g l:ℝ} {x:ℝ → Coordinates}
    (gp:0<g) (lp:0<l) (H:FiniteHairExterior R g l x)
    (J:∀r>R,CompactJets (fun t=>fromCoordinates g l (x t)) r):
    ∃ C:ℝ,0≤C ∧ ∀z:ℝ,C<z^2 → ∀u:ℝ→Canonical,
      PencilPath R (fun r=>compactReference (fromCoordinates g l (x r)) r)
        (fun r=>compactWeight (fromCoordinates g l (x r)) r) ((z^2:ℝ):ℂ) u →
      Tendsto (fun r=>(u r).x) (𝓝[>]R) (𝓝 0) →
      Tendsto (fun r=>(u r).y) (𝓝[>]R) (𝓝 0) →
      Tendsto (fun r=>(u r).p) (𝓝[>]R) (𝓝 0) →
      Tendsto (fun r=>(u r).q) (𝓝[>]R) (𝓝 0) →
      (∃ x0:ℂ,Tendsto (fun r=>(u r).x) atTop (𝓝 x0)) →
      (∃ β:ℂ,Tendsto (bfResponseWeight (fun r=>(u r).y)) atTop (𝓝 β)) →
      Tendsto (fun r=>pairEnergy
      (fullShift (originalDiagonalShift (fun t=>fromCoordinates g l (x t)) r) (u r))) atTop (𝓝 0) →
      ∀r>R,(u r).x=0 ∧ (u r).y=0 ∧ (u r).p=0 ∧ (u r).q=0:=by
  obtain ⟨C,hc,B⟩:=finite_hair_pure_real_growth_bound gp lp H J
  refine ⟨C,hc,?_⟩
  intro z hz u P xh yh ph qh xu yu old
  obtain ⟨x0,UX⟩:=xu
  obtain ⟨β,UY⟩:=yu
  exact B z hz u P (corrected_ingoing_energy_zero H xh yh ph qh)
    (original_to_corrected_energy_uv gp.ne' lp.ne' (show l+2≠0 by linarith) H.uv UX UY old)

#print axioms corrected_pair_difference
#print axioms finite_hair_real_growth_from_original_ends
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
