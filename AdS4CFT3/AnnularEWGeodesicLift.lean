import AdS4CFT3.AnnularEWChartStokes

/-!
# Inverse area coordinates for a fixed hemispherical cut

In the totally geodesic hemisphere |P|=b the global flux projection
has an explicit inverse all the way through its central axis:
z=b/(1+p), (x,y)=b√(2+p)(X,Y)/(1+p), p=X²+Y².
Consequently every oriented plane tangent in this lifted disk saturates
the AdS spatial area inequality; this is not an assumed calibration
identity on the minimizer.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT.Wedge
open AdS4CFT3.AnnularRT

def planeSq (X Y : ℝ) := X^2+Y^2
def hemLift (b X Y : ℝ) : UpperCoord :=
  let p:=planeSq X Y
  ⟨b*sqrt (2+p)/(1+p)*X,b*sqrt (2+p)/(1+p)*Y,b/(1+p)⟩

theorem planeSq_nonnegative (X Y : ℝ) : 0≤planeSq X Y := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem lift_upper {b : ℝ} (bp : 0<b) (X Y : ℝ) : 0<(hemLift b X Y).z :=
  div_pos bp (add_pos_of_pos_of_nonneg zero_lt_one (planeSq_nonnegative X Y))

theorem lift_sphere {b : ℝ} (bp : 0<b) (X Y : ℝ) : euclidR (hemLift b X Y)=b := by
  let p:=planeSq X Y
  have Q : 0≤p := planeSq_nonnegative X Y
  have D : 0<1+p := by linarith
  have K : 0<2+p := by linarith
  apply (sq_eq_sq₀ (show 0≤euclidR (hemLift b X Y) from sqrt_nonneg _) bp.le).mp
  rw [euclidR_sq]
  change b*sqrt (2+p)/(1+p)*X*(b*sqrt (2+p)/(1+p)*X)+
    b*sqrt (2+p)/(1+p)*Y*(b*sqrt (2+p)/(1+p)*Y)+(b/(1+p))*(b/(1+p))=b^2
  calc _ = b^2*((sqrt (2+p))^2*(X^2+Y^2)+1)/(1+p)^2 := by field_simp [D.ne'] <;> ring
       _ = b^2 := by
         rw [sq_sqrt K.le,show X^2+Y^2=p from rfl]; field_simp [D.ne']; ring

theorem projection_inverts_lift {b : ℝ} (bp : 0<b) (X Y : ℝ) :
    planeX (hemLift b X Y)=X ∧ planeY (hemLift b X Y)=Y := by
  let p:=planeSq X Y
  have Q : 0≤p := planeSq_nonnegative X Y
  have D : 0<1+p := by linarith
  have K : 0<2+p := by linarith
  have J : sqrt (planDen (hemLift b X Y))=b*sqrt (2+p)/(1+p) := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (div_nonneg (mul_nonneg bp.le (sqrt_nonneg _)) D.le)).mp
    rw [sq_sqrt (planDen_positive (lift_upper bp X Y)).le,planDen,lift_sphere bp]
    change b/(1+p)*(b+b/(1+p))=(b*sqrt (2+p)/(1+p))^2
    rw [div_pow,mul_pow,sq_sqrt K.le]; field_simp [D.ne']; ring
  have nz := (div_pos (mul_pos bp (sqrt_pos.mpr K)) D).ne'
  unfold planeX planeY; rw [J]
  change b*sqrt (2+p)/(1+p)*X/(b*sqrt (2+p)/(1+p))=X ∧ b*sqrt (2+p)/(1+p)*Y/(b*sqrt (2+p)/(1+p))=Y
  exact ⟨mul_div_cancel_left₀ X nz,mul_div_cancel_left₀ Y nz⟩

theorem triple_cross (p v w : UpperCoord) :
    cross3 p (cross3 v w)=⟨v.x*dot3 p w-w.x*dot3 p v,v.y*dot3 p w-w.y*dot3 p v,
      v.z*dot3 p w-w.z*dot3 p v⟩ := by
  unfold cross3 dot3; congr 1 <;> ring

theorem hemispherical_saturation {p : UpperCoord} (Z : 0<p.z) {v w : UpperCoord}
    (V : dot3 p v=0) (W : dot3 p w=0) : areaGram p v w=|coreFlux p v w| := by
  let k:=cross3 v w
  have zero : norm3 (cross3 p k)=0 := by
    unfold k; rw [triple_cross,V,W]; simp [norm3,dot3]
  have eq : dot3 p k^2=norm3 p*norm3 k := by linarith only [gram_cross p k,zero]
  have S : |dot3 p k|=euclidR p*euclidR k := by
    apply (sq_eq_sq₀ (abs_nonneg _) (show 0≤euclidR p*euclidR k from mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).mp
    rwa [sq_abs,mul_pow,euclidR_sq,euclidR_sq]
  rw [real_spatial_area Z,coreFlux,abs_div,abs_of_pos (mul_pos (sq_pos_of_pos Z) (Z.trans_le (hadamard_radial Z)))]
  change euclidR k/p.z^2=|dot3 p k| /(p.z^2*euclidR p)
  rw [S]; field_simp [Z.ne',(Z.trans_le (hadamard_radial Z)).ne'] <;> ring

theorem lift_tangent_orthogonal {f : ℝ→UpperCoord} {v : UpperCoord} {s b : ℝ}
    (D : VelocityAt f v s) (Z : 0<(f s).z) (S : ∀r,euclidR (f r)=b) : dot3 (f s) v=0 := by
  have K := radius_d D Z
  have e : (fun r=>euclidR (f r))=fun _:ℝ=>b := funext S
  rw [e] at K
  have zero := K.unique (hasDerivAt_const s b)
  exact (div_eq_zero_iff.mp zero).resolve_right (Z.trans_le (hadamard_radial Z)).ne'

#print axioms projection_inverts_lift
#print axioms hemispherical_saturation
end AdS4CFT3.AnnularRT.Wedge
