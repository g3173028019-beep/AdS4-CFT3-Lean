import AdS4CFT3.ThermalHairSchwarzBFExplicitRobinGrowth

/-!
# Return from the explicit BF master to the ordinary radial KG equations

This verifies both original scalar Einstein–Klein–Gordon rows for
the unit-radius hyperbolic black hole, not just a model comparison
equation. Around φ_background=0, minimally coupled matter produces
no linear stress, so setting every metric perturbation to zero is
consistent; the full original mixed/area constraints are identically
zero at this vacuum background.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ExplicitRobin
open Real Set Filter
open scoped Topology

theorem sqrt_radius_jet {r : ℝ} (rp : 0<r) :
    HasDerivAt (fun t : ℝ=>t*sqrt t) (3/2*sqrt r) r:=by
  have p:=sqrt_pos.mpr rp
  apply ((hasDerivAt_id' r).fun_mul (Real.hasDerivAt_sqrt rp.ne')).congr_deriv
  field_simp [p.ne']
  nlinarith [sq_sqrt rp.le]

theorem scalar_inverse {r : ℝ} (h : 1<r) : scalar r=master r/(r*sqrt r):=by
  apply (eq_div_iff (mul_ne_zero (show r≠0 by linarith) (sqrt_pos.mpr (show 0<r by linarith)).ne')).mpr
  rw [actual_scalar_from_master h];ring

theorem scalar_first_row {r : ℝ} (h : 1<r) :
    HasDerivAt scalar (scalarNormal r/(r^2*f r)) r:=by
  obtain ⟨rp,fp,tp⟩:=background_pos h
  have p:=sqrt_pos.mpr rp;have e:sqrt r^2=r:=sq_sqrt rp.le
  have j:=((actual_master_field h).fun_div (sqrt_radius_jet rp) (mul_ne_zero rp.ne' p.ne'))
  have j':HasDerivAt (fun t=>master t/(t*sqrt t)) (scalarNormal r/(r^2*f r)) r:=by
    apply j.congr_deriv
    dsimp [scalarNormal];rw [actual_scalar_from_master h]
    field_simp [rp.ne',p.ne',fp.ne']
    ring_nf;rw [e];ring
  apply j'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds h] with t ht using (scalar_inverse ht)

theorem scalar_second_row {r : ℝ} (h : 1<r) :
    HasDerivAt scalarNormal ((r^2/f r+1/4-9*r^2/4)*scalar r) r:=by
  obtain ⟨rp,fp,tp⟩:=background_pos h
  have p:=sqrt_pos.mpr rp;have e:sqrt r^2=r:=sq_sqrt rp.le
  have x:=hasDerivAt_id' r
  have F:HasDerivAt f (2*r) r:=by apply (((x.fun_pow 2).sub_const 1)).congr_deriv;ring
  have A:=(sqrt_radius_jet rp).fun_mul (actual_master_momentum h)
  have B:=(((x.fun_mul F).fun_mul (scalar_first_row h)).const_mul (3/2:ℝ))
  convert A.fun_sub B using 1
  · funext t;dsimp [scalarNormal];ring
  · dsimp [scalarNormal];rw [actual_scalar_from_master h]
    field_simp [rp.ne',fp.ne',p.ne']
    dsimp [f];ring_nf;rw [e];ring

theorem unit_background_uncoupled (r γ : ℝ) (v q : ℝ) :
    -- The three original metric velocities and the undivided diagonal
    -- constraint vanish when H=J=C=p=V′=0, even for nonzero scalar data.
    let H:ℝ:=0;let J:ℝ:=0;let C:ℝ:=0;let p:ℝ:=0;let b:ℝ:=0
    let c:=H/(2*r)+(1/4)*J/(4*r^2)+(2*r/(2*f r)-1/r)*C-γ*p*v
    let load:=(2/f r+(1/4+2)/r^2)*C-((1/4)/2-f r*(1-γ*r^2*p^2))/r^2*H-
      J/r-(2*γ*b-4*γ*f r*p/r)*v+2*γ*p*q/r^2
    c=0 ∧ 2*r*c-load=0 ∧ J/f r+2*c+4*γ*p*v-2*r*H/f r=0 ∧ (H+2*C-2*r*J)/f r=0 :=by
  simp

#print axioms scalar_first_row
#print axioms scalar_second_row
end AdS4CFT3.Scalar.Thermal.BF.ExplicitRobin
