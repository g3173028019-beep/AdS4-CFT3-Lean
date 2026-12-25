import AdS4CFT3.ThermalHairSchwarzBFPositive
import AdS4CFT3.ThermalHairSchwarzPolarOpticalBoundary

/-!
# All five source-free longitudinal Einstein–BF scalar components

The vacuum saddle decouples the two physical channels, but neither
boundary problem is obtained by setting its master coordinate to zero.
The physical gravitational metric gives a deformed Neumann condition;
the vanishing BF logarithmic source gives a finite scalar coordinate
and zero scalar momentum. With the true future-horizon fields this
excludes every nonzero joint scalar-type perturbation for Re z>0 in
the stated explicit angular–mass sector. This leaves the general
finite-hair coupled problem, Robin scalar choices, and extremality open.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz
open Set Filter Complex
open scoped Topology

theorem full_Dirichlet_exclusion {R lam μ : ℝ} (rp : 0<R) (hot : 1<3*R^2) (lp : 0<lam)
    (sector : 0≤4*lam+9*R^2-6) (mp : 0<μ)
    {γ z h j β : ℂ} {w : ℝ→Cell} {a : ℝ→Advanced} {tip : Advanced} (zp : 0<z.re)
    (E : Einstein R (f R) (drift R) (fun _=> -(9/4:ℂ)) γ lam z w)
    (I : Ingoing R (fun _=>1) (fun r=>(f R r:ℂ)) (fun r=>(drift R r:ℂ)) (fun _=>0) γ lam z w
      (clockFactor (optical R) z) a tip) (M : MetricTrace z w 0 h j)
    (V : BFPacket (fun r : ℝ=>(Real.log (r/μ):ℂ)) (fun r : ℝ=>((r^(3/2:ℝ):ℝ):ℂ))
      (fun r=>(f R r:ℂ)) w 0 β) : ∀r : ℝ,R<r → w r=0 := by
  have grav:=physical_mode_exclusion rp hot lp zp E I M
  have G:=physical_profile rp hot lp.le
  have massRow (r : ℝ) (e : R<r) : (f R r:ℂ)=BF.bg (mass R) r:=by dsimp [f,BF.bg];push_cast;rfl
  have slope (r : ℝ) (e : R<r) : HasDerivAt (fun t=>(f R t:ℂ)) (BF.bgD (mass R) r) r:=by
    apply (G.metricJet r e).ofReal_comp.congr_deriv
    dsimp [drift,BF.bgD];push_cast;rfl
  have eq:=BF.actual_BF_master rp G.speed massRow slope (BF.true_scalar_rows E)
  obtain ⟨u,p⟩:=BF.ingoing_decay rp I (clock_vanishes rp hot (optical_jet rp hot) zp)
  obtain ⟨v,q⟩:=BF.source_free_BF rp hot mp V
  have matter:=BF.scalar_no_growth rp hot lp.le sector zp eq u p v q
  intro r e
  obtain ⟨H,J,C⟩:=grav r e
  obtain ⟨F,P⟩:=matter r e
  obtain ⟨f₀,p₀⟩:=BF.invert_zero (rp.trans e) (f R) w F P
  funext i;fin_cases i <;> assumption

theorem temperature_sector {R lam : ℝ} (lp : 0≤lam) (warm : 2≤3*R^2) :
    0≤4*lam+9*R^2-6 :=by linarith

theorem angular_sector {R lam : ℝ} (hot : 1<3*R^2) (fine : 3/4≤lam) :
    0≤4*lam+9*R^2-6 :=by linarith

#print axioms full_Dirichlet_exclusion
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz
