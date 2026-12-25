import AdS4CFT3.ThermalHairPolarDynamicDrivenRobinPhysicalEnergy
import AdS4CFT3.ThermalHairPolarDynamicDrivenHighGrowthSign
import AdS4CFT3.ThermalHairPolarDynamicPhysicalWeylPackets

/-!
# Actual driven finite-hair scalar response is bounded above by arbitrary Robin κ at high growth

Use the true S-deformed Einstein–KG potential bound for
the same real Robin parameter κ. At sufficiently
large real positive growth the shifted energy is
monotone, and its actual driven BF endpoint is
2γ(κ−Re β) for unit scalar source and zero metric
source. Since the incoming tip energy is zero, the
physical response β must have real part at most κ.
This is stronger than simply excluding a Robin root
at large growth and will prove χ→−∞ without WKB.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex
open scoped Topology

theorem actual_driven_high_real_BF_bound {P:PhysicalWeylProblem} (B:WeylBackground P) (κ:ℝ)
    (bgQ:Tendsto (fun r=>r^(3/8:ℝ)*(physicalCoordinates P.d P.s P.Z P.p P.b P.M P.g P.lam r 4)) atTop (𝓝 0)):
    ∃C:ℝ,0≤C∧∀z:ℝ,0<z→C<z^2→∀β:ℂ,UnitWeylSolved P (z:ℂ) β→β.re≤κ:=by
  let R:=P.R
  let g:=P.g
  let l:=P.lam
  let x:=physicalCoordinates P.d P.s P.Z P.p P.b P.M g l
  let q:=physicalPath P.d P.s P.Z P.p P.b P.M g l
  let n:=fun r=>fromCoordinates g l (x r)
  have xeq:n=q:=by
    funext r;exact physical_normalized_data P.d P.s P.Z P.p P.b P.M g l r
  have J(r:ℝ)(hr:R<r):CompactJets n r:=by
    rw [xeq]
    exact actual_compact_jets B.geom hr (B.exterior.radius.trans hr).ne'
      (Complex.ofReal_ne_zero.mp (B.jets.background.positiveSpeed r hr))
  obtain ⟨a,ra,ap,cut⟩:=robin_choose_cut (R:=R) (κ:=κ) B.mupos
  obtain ⟨C,C0,V⟩:=finite_hair_robin_uniform_potential_bound B.gpos B.lampos B.exterior B.mupos ra cut
  let θ:=robinTheta P.mu κ a
  let τ:=robinTau P.mu κ a
  let S:=runningRobinShift n θ
  have fixed(r:ℝ):FixedCouplings n r:=by constructor <;> intro t <;> rfl
  have sm:ShiftSmooth R S:=running_robin_shift_smooth B.exterior B.mupos cut J
  have lower(r:ℝ)(hr:R<r)(X Y:ℂ):
      potentialEnergy (fullShiftBlocks (compactReference (n r) r) (S r) (shiftDerivative S r)) X Y≥
        -C*weightEnergy (compactWeight (n r) r) X Y:=by
    have T:=actual_cutoff_theta_derivative B.exterior.radius B.mupos cut hr
    have j:=running_robin_shift_jet (J r hr) (fixed r) T
      (B.exterior.radius.trans hr).ne' (B.exterior.chart r hr).ell (B.exterior.chart r hr).total
    change potentialEnergy (fullShiftBlocks (compactReference (n r) r) (S r)
      (shiftDerivative (runningRobinShift n θ) r)) X Y≥_
    rw [j]
    exact V r hr X Y
  obtain ⟨Wp,Kp⟩:=actual_positive_spectral_blocks B.gpos B.lampos B.exterior
  have Wn(r:ℝ)(hr:R<r):0<(compactWeight (n r) r).a∧
      0<(compactWeight (n r) r).b-(compactWeight (n r) r).c^2/(compactWeight (n r) r).a:=by
    rw [xeq];exact Wp r hr
  have Kn(r:ℝ)(hr:R<r):0<(compactReference (n r) r).k11∧
      0<(compactReference (n r) r).k22-(compactReference (n r) r).k12^2/(compactReference (n r) r).k11:=by
    rw [xeq];exact Kp r hr
  refine ⟨C,C0,?_⟩
  intro z zp hz β U
  obtain ⟨w,W⟩:=U
  obtain ⟨h,j,MT⟩:=W.metric
  let u:=actualReducedPhase P.d P.s P.Z P.p P.b g l (z:ℂ) w
  have zn:(z:ℂ)≠0:=Complex.ofReal_ne_zero.mpr zp.ne'
  have l2:l+2≠0:=by dsimp [l];linarith [B.lampos]
  have path:=actual_compact_pencil_path B.jets B.geom B.smooth W.onShell B.gpos.ne'
    B.lampos.ne' l2 zn B.lapse B.ell
  have pathn:PencilPath R (fun r=>compactReference (n r) r) (fun r=>compactWeight (n r) r)
      ((z^2:ℝ):ℂ) u:=by
    rw [xeq]
    simpa only [Complex.ofReal_pow,u,q] using path
  have ir:Tendsto (fun r=>pairEnergy (fullShift (S r) (u r))) (𝓝[>]R) (𝓝 0):=
    real_robin_ingoing_energy_zero (μ:=P.mu) (κ:=κ) B.exterior ra
      (W.incoming 0) (W.incoming 1) (W.incoming 2) (W.incoming 3)
  have uv0:=actual_driven_robin_UV_original_phase B.jets B.gpos B.lampos B.exterior B.metricInfinity
    B.gradientRate bgQ zn (κ:=κ) (a:=a) B.mupos MT W.BF
  have uv:Tendsto (fun r=>pairEnergy (fullShift (S r) (u r))) atTop (𝓝 (2*g*(κ-β.re))):=by
    dsimp [S]
    rw [xeq]
    simpa only [u,θ,q,map_one,one_mul,mul_one,Complex.sub_re,Complex.ofReal_re] using uv0
  have E:=driven_high_growth_boundary_nonnegative pathn hz sm Wn Kn lower ir uv
  by_contra! h
  have H:2*g*(κ-β.re)<0:=mul_neg_of_pos_of_neg (mul_pos (by norm_num) B.gpos) (sub_neg.mpr h)
  exact H.not_ge E

#print axioms actual_driven_high_real_BF_bound
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
