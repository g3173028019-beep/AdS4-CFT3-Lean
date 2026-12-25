import AdS4CFT3.ThermalHairPolarUVFirstJet
import AdS4CFT3.ThermalHairPolarUVOrderedRates

/-!
# The first subleading operator in the physical compact-horizon polar equations

All O(1/r) terms in the H Euler velocity cancel between the momentum and
Hamiltonian constraints. The sole surviving entries couple the off-diagonal
shift J to the angular source and back. Neither the BF scalar mass block
nor its response mixes at this order. This sharp result is stronger than a
bare indicial matrix and retains the original physical radial gauge.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Hamilton Filter Set
open scoped Topology

def firstCorrection (z : ℂ) (w : Vec) : Vec := ![0,z*(w 0+2*w 2),-z*w 1/2,0,0]

theorem packet_slope_jet {x d s n b V : ℝ→ℂ} (X : FirstJet x 0 1) (D : FirstJet d 1 0)
    (S : FirstJet s 1 0) (N : FirstJet n 2 0) (B : FirstJet b 0 0) (P : FirstJet V 0 0)
    (γ lam z : ℂ) (w : Vec) :
    FirstJet (fun r=>slope (x r) (d r) (s r) (n r) (b r) (V r) γ lam z w) (w 0/2) (-z*w 1/2) := by
  have wave:=((X.square.scale (2*z^2)).div S one_ne_zero).add ((D.scaleRight (lam+2)).mul X.square)
  have grav:=(S.mul ((FirstJet.constant 1).sub (B.square.scale γ))).sub
    (((D.scale lam).mul X.square).div (FirstJet.constant 2) (by norm_num))
  have matter:=((D.scale (2*γ)).mul P).sub ((S.scale (4*γ)).mul B)
  have load:=(((((wave.scaleRight (w 2)).add (grav.scaleRight (w 0))).sub ((X.scale z).scaleRight (w 1))).sub
    (matter.scaleRight (w 3))).add ((B.scale (2*γ)).scaleRight (w 4))).div N (by norm_num)
  convert load using 1 <;> first | rfl | (funext r; dsimp [slope] <;> ring) | (norm_num <;> ring)

theorem packet_euler_jet {x d s n b V U : ℝ→ℂ} (X : FirstJet x 0 1) (D : FirstJet d 1 0)
    (S : FirstJet s 1 0) (N : FirstJet n 2 0) (B : FirstJet b 0 0) (P : FirstJet V 0 0)
    (M : FirstJet U (-(9/4)) 0) (γ lam z : ℂ) (w : Vec) (i : Fin 5) :
    FirstJet (fun r=>euler (x r) (d r) (s r) (n r) (b r) (V r) (U r) γ lam z w i) (lead w i) (firstCorrection z w i) := by
  have C:=packet_slope_jet X D S N B P γ lam z w
  have a:=(X.scale z).div S one_ne_zero
  have ns:=N.div S one_ne_zero
  fin_cases i
  · have L:=(((a.scaleRight (w 1)).add (C.scale 2)).add ((B.scale (4*γ)).scaleRight (w 3))).sub (ns.scaleRight (w 0))
    convert L using 1 <;> first | rfl | (funext r; dsimp [euler] <;> ring) | (norm_num [lead,firstCorrection] <;> ring)
  · have L:=(a.scaleRight (w 0+2*w 2)).sub (ns.scaleRight (w 1))
    convert L using 1 <;> first | rfl | (funext r; dsimp [euler] <;> ring) | (norm_num [lead,firstCorrection] <;> ring)
  · exact C
  · have L:=(FirstJet.constant (w 4)).div S one_ne_zero
    convert L using 1 <;> first | rfl | (funext r; dsimp [euler] <;> ring) | (norm_num [lead,firstCorrection] <;> ring)
  · have m:=(((X.square.scale (z^2)).div S one_ne_zero).add (D.mul ((X.square.scale lam).add M))).add ((S.scale (4*γ)).mul B.square)
    have kg:=((m.scaleRight (w 3)).sub (((B.mul N).sub (D.mul P)).scaleRight (w 0))).sub (FirstJet.constant (3*w 4))
    convert kg using 1 <;> first | rfl | (funext r; dsimp [euler] <;> ring) | (norm_num [lead,firstCorrection] <;> ring)

theorem physical_first_correction {g γ R : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ) (F : Rates D S φ)
    (lam : ℝ) (z : ℂ) (w : Vec) (i : Fin 5) :
    FirstJet (fun r=>radiusEuler g γ lam D S φ z r w i) (lead w i) (firstCorrection z w i) := by
  have d:=FirstJet.ofReal F.lapse F.lapseFast
  have s:=FirstJet.ofReal F.speed F.speedFast
  have n:=FirstJet.ofReal F.redshift F.redshiftFast
  have p:=FirstJet.ofReal F.scalar (by simpa only [sub_zero] using F.scalarFast)
  have b:=FirstJet.ofReal F.normal (by simpa only [sub_zero] using F.normalFast)
  have jv:=((p.scale (-(9/4))).add (((p.square.mul p).scale (g:ℂ))))
  have jm:=(FirstJet.constant (-(9/4))).add (p.square.scale (3*(g:ℂ)))
  have V:FirstJet (fun r=>(qPotentialD g (φ r):ℂ)) 0 0:=by
    simpa [qPotentialD,pow_succ] using jv
  have U:FirstJet (fun r=>(profileMass g (φ r):ℂ)) (-(9/4)) 0:=by
    simpa [profileMass] using jm
  have S0:FirstJet (fun r : ℝ=>(S r:ℂ)/(r:ℂ)^2) 1 0:=by simpa using s
  have N0:FirstJet (fun r : ℝ=>(qOrbitSlope D S r:ℂ)/(r:ℂ)) 2 0:=by simpa using n
  have B0:FirstJet (fun r : ℝ=>(r:ℂ)*(deriv φ r:ℝ)) 0 0:=by simpa using b
  exact packet_euler_jet FirstJet.inverseRadius (by simpa using d) S0 N0 B0 V U γ lam z w i

end AdS4CFT3.Scalar.Thermal.Polar.UV
namespace AdS4CFT3.Scalar.Thermal
open Polar Polar.Hamilton Polar.UV Filter Set
open scoped Topology

theorem actual_ordered_polar_first_UV_operator (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0,
    let D:=qThermalHessianD g γ a;let S:=qArealSpeed D (qThermalHessianF g γ a);let φ:=qThermalHessianPhi g γ a
    ∀ (lam : ℝ) (z : ℂ) (v : Vec),
      Tendsto (fun r : ℝ=>(r:ℂ) • (radiusEuler g γ lam D S φ z r v-lead v)) atTop (𝓝 (firstCorrection z v)) := by
  filter_upwards [actual_ordered_polar_background g γ,actual_ordered_polar_UV_rates g γ] with a A B
  dsimp only;intro lam z v;apply tendsto_pi_nhds.mpr;intro i
  exact (physical_first_correction A B.2 lam z v i).rate

#print axioms actual_ordered_polar_first_UV_operator
end AdS4CFT3.Scalar.Thermal
