import AdS4CFT3.MABJMMagneticTheorem
import AdS4CFT3.RenyiShapeTensorMetric
/-! Coordinate-level curvature of the actual Poincare AdS2 ×
hyperbolic near-horizon geometry, including all off-diagonal
Ricci components. Radial/horospherical first and second metric
jets are justified by derivatives instead of declaring a curvature
block by hand. -/
noncomputable section
namespace AdS4CFT3.MABJM.Magnetic
open Real Graviton Renyi.Shape.Tensor

def nearJet (F H r ρ:ℝ)(i:I):J:=
  if i=0 then radial (F/r^2) (-2*F/r^3) (6*F/r^4)
  else if i=1 then radial (-F/r^2) (2*F/r^3) (-6*F/r^4)
  else spread (2*H/ρ^2) (-4*H/ρ^3) (12*H/ρ^4)

def nearField (F H:ℝ)(i:I)(x:Point):J:=nearJet F H x.r x.ρ i

theorem scaled_inv_sq_deriv (s:ℝ){x:ℝ}(hx:x≠0):
    HasDerivAt (fun t=>s/t^2) (-2*s/x^3) x:=by
  apply ((hasDerivAt_const x s).fun_div ((hasDerivAt_id' x).pow 2) (pow_ne_zero _ hx)).congr_deriv
  simp only [Pi.pow_apply]
  field_simp [hx]
  ring

theorem scaled_inv_sq_second (s:ℝ){x:ℝ}(hx:x≠0):
    HasDerivAt (fun t=> -2*s/t^3) (6*s/x^4) x:=by
  apply ((hasDerivAt_const x (-2*s)).fun_div ((hasDerivAt_id' x).pow 3) (pow_ne_zero _ hx)).congr_deriv
  simp only [Pi.pow_apply]
  field_simp [hx]
  ring

theorem near_coordinates (F H:ℝ){x:Point}(hr:x.r≠0)(hz:x.ρ≠0)(i:I):
    Coords (nearField F H i) x:=by
  unfold nearField nearJet
  by_cases hi:i=0
  · simp only [hi,if_true]
    exact Crad (fun t=>F/t^2) (fun t=>-2*F/t^3) (fun t=>6*F/t^4) x
      (scaled_inv_sq_deriv F hr) (scaled_inv_sq_second F hr)
  · by_cases hj:i=1
    · simp only [hi,hj,if_false,if_true]
      apply Crad (fun t=> -F/t^2) (fun t=>2*F/t^3) (fun t=> -6*F/t^4) x
      · convert scaled_inv_sq_deriv (-F) hr using 1 <;>ring
      · convert scaled_inv_sq_second (-F) hr using 1 <;>ring
    · simp only [hi,hj,if_false,if_true]
      apply Cspace (fun t=>2*H/t^2) (fun t=>-4*H/t^3) (fun t=>12*H/t^4) x
      · convert scaled_inv_sq_deriv (2*H) hz using 1 <;>ring
      · convert scaled_inv_sq_second (2*H) hz using 1 <;>ring

set_option maxHeartbeats 1000000 in
theorem near_riccij {F H r ρ:ℝ}(hf:F≠0)(hh:H≠0)(hr:r≠0)(hz:ρ≠0)(i j:I):
    Ric (nearJet F H r ρ) i j=if i=j then (nearJet F H r ρ i).x*
      (if i=0 ∨ i=1 then -1/F else -1/H) else 0:=by
  fin_cases i <;>fin_cases j <;>
    norm_num [Ric,Fin.sum_univ_four,DΓ,Γ,lo,dlo,di,inv,nearJet,radial,spread] <;>
    field_simp [hf,hh,hr,hz] <;>ring

theorem near_geometry {F H:ℝ}(hf:0<F)(hh:0<H){x:Point}(hr:x.r≠0)(hz:x.ρ≠0)(i j:I):
    coordinateRic (nearField F H) x i j=
      if i=j then (nearField F H i x).x*(if i=0 ∨ i=1 then -1/F else -1/H) else 0:=by
  have nz(k:I):(nearField F H k x).x≠0:=by
    fin_cases k <;>simp [nearField,nearJet,radial,spread,hf.ne',hh.ne',hr,hz]
  rw [realization (near_coordinates F H hr hz) nz]
  exact near_riccij hf.ne' hh.ne' hr hz i j

theorem coordinate_einstein {g a b c:ℝ}(hg:0<g)(h:simplex a b c)
    {x:Point}(hr:x.r≠0)(hz:x.ρ≠0)(i j:I):
    coordinateRic (nearField (horizonF2 g a b c) (horizonH2 g a b c)) x i j=
      if i=j then (nearField (horizonF2 g a b c) (horizonH2 g a b c) i x).x*
        (g^2*horizonPotential a b c+(if i=0 ∨ i=1 then -magneticStress g a b c/2 else magneticStress g a b c/2)) else 0:=by
  obtain ⟨f,hp,_,_⟩:=regular_data hg.ne' h
  rw [near_geometry f hp hr hz]
  have e:=einstein_blocks hg h
  by_cases he:i=j
  · subst j
    simp only [if_true]
    by_cases hq:i=0 ∨ i=1
    · rw [if_pos hq,if_pos hq,e.1]
      ring
    · rw [if_neg hq,if_neg hq,e.2]
  · simp [he]

#print axioms near_geometry
#print axioms coordinate_einstein
end AdS4CFT3.MABJM.Magnetic
