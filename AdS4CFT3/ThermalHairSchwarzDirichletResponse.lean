import AdS4CFT3.ThermalHairSchwarzFullDirichlet
import AdS4CFT3.ThermalHairPolarSpectralDrivenResponse

/-!
# The actually normalized compact vacuum Dirichlet response has no growing poles

Distinguish nonzero bulk modes from the source pencil: absence of a
source-free wave implies nonzero determinant only if the chosen
horizon amplitudes really label independent waves. Recover both
amplitudes by dividing out the nonzero phase at finite radius *before*
taking the regular horizon limit. The argument remains valid although
the phase itself tends to zero. All four stress outputs and the BF vev
are then analytic near each Re z>0 in the proven vacuum Dirichlet
stability sector. No analogous assertion is imposed for general Robin.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz
open Set Filter Complex Window
open scoped Topology

theorem tip_of_zero_physical_state {R : ℝ} {d s Z p phase : ℝ→ℂ} {γ lam z : ℂ}
    {w : ℝ→Cell} {a : ℝ→Advanced} {t : Advanced}
    (I : Ingoing R d s Z p γ lam z w phase a t) (zero : ∀r,R<r → w r=0) :
    t.size=0 ∧ t.matter=0 :=by
  have c:(fun r=>(a r).size)=ᶠ[𝓝[>]R] fun _=>0:=by
    filter_upwards [I.state,I.nonzero,self_mem_nhdsWithin] with r state nz er
    have eq:=congrFun ((zero r er).symm.trans state) 2
    exact (mul_eq_zero.mp eq.symm).resolve_left nz
  have v:(fun r=>(a r).matter)=ᶠ[𝓝[>]R] fun _=>0:=by
    filter_upwards [I.state,I.nonzero,self_mem_nhdsWithin] with r state nz er
    have eq:=congrFun ((zero r er).symm.trans state) 3
    exact (mul_eq_zero.mp eq.symm).resolve_left nz
  exact ⟨tendsto_nhds_unique (tendsto_pi_nhds.mp I.regular 0) (tendsto_const_nhds.congr' c.symm),
    tendsto_nhds_unique (tendsto_pi_nhds.mp I.regular 1) (tendsto_const_nhds.congr' v.symm)⟩

def VacuumPlane (R γ lam μ : ℝ) (z : ℂ) (P : Sources) :=
  Realized R γ lam (fun _=>1) (f R) (drift R) (fun _=>0) (fun _=>0) (fun _=> -(9/4))
    (fun r=>Real.log (r/μ)) (fun r=>r^(3/2:ℝ)) (optical R) z P

theorem no_Dirichlet_source_zero {R lam γ μ : ℝ} {z : ℂ} {P : Sources} (rp : 0<R)
    (hot : 1<3*R^2) (lp : 0<lam) (sector : 0≤4*lam+9*R^2-6) (mp : 0<μ) (zp : 0<z.re)
    (H : VacuumPlane R γ lam μ z P) : P.dirichletDet≠0 :=by
  apply det_of_trivial_kernel
  intro c v m b
  obtain ⟨h,j,w,a,t,tc,tv,W⟩:=H.wave c v
  have me:P.m c v=0:=m;have be:P.α c v=0:=b
  rw [me,be] at W
  have o:reField (fun _ : ℝ=>1)=(fun _ : ℝ=>(1:ℂ)):=by funext r;simp [reField]
  have x:reField (fun _ : ℝ=>0)=(fun _ : ℝ=>(0:ℂ)):=by funext r;simp [reField]
  have m₀:reField (fun _ : ℝ=> -(9/4))=(fun _ : ℝ=> -(9/4:ℂ)):=by funext r;simp [reField]
  have E:=W.physical;rw [o,x,m₀] at E
  have I:=W.horizon;rw [o,x] at I
  have Z:=full_Dirichlet_exclusion rp hot lp sector mp zp (w:=w) E I W.geometry W.scalar
  exact ⟨tc.symm.trans (tip_of_zero_physical_state W.horizon Z).1,tv.symm.trans (tip_of_zero_physical_state W.horizon Z).2⟩

theorem fixed_response_analytic_at_growth {R lam γ μ : ℝ} {z : ℂ} {U V : BoundaryChannels}
    (rp : 0<R) (hot : 1<3*R^2) (lp : 0<lam) (sector : 0≤4*lam+9*R^2-6) (mp : 0<μ) (zp : 0<z.re)
    (A : U.IsAnalyticAt z) (B : V.IsAnalyticAt z) (H : VacuumPlane R γ lam μ z (realizedSources U V μ z))
    (bgSource bgVev : ℂ) :
    let P:=fixedMatrix U V
    ∃ε : ℝ,0<ε ∧ ∀y∈Metric.ball z ε,P.det y≠0 ∧ ∀m j : ℂ,
      AnalyticAt ℂ (P.tensor (U.dirFields γ lam bgSource bgVev μ) (V.dirFields γ lam bgSource bgVev μ) m j) y ∧
      ∃! b : ℂ × ℂ,P.m₀ y*b.1+P.m₁ y*b.2=m ∧ P.j₀ y*b.1+P.j₁ y*b.2=j :=by
  let P:=fixedMatrix U V
  have a:P.IsAnalyticAt z:=⟨A.m,B.m,A.alpha,B.alpha⟩
  have n:P.det z≠0:=by
    change (realizedSources U V μ z).dirichletDet≠0
    exact no_Dirichlet_source_zero (P:=realizedSources U V μ z) rp hot lp sector mp zp H
  exact SpectralMatrix.open_inverse a n (BoundaryChannels.all_stress_analytic A γ lam bgSource bgVev 0 μ).1
    (BoundaryChannels.all_stress_analytic B γ lam bgSource bgVev 0 μ).1

#print axioms no_Dirichlet_source_zero
#print axioms fixed_response_analytic_at_growth
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz
