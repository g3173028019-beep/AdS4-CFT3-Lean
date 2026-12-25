import AdS4CFT3.AnnularRTGlobalIsometry

/-!
# A global area projection for the two-disk wedge in the AdS₄ vacuum

Use Cartesian Poincaré coordinates P=(x,y,z), z>0, r=|P|, and
X=x/√[z(r+z)], Y=y/√[z(r+z)]. They are smooth even on the polar
axis. X²+Y²=r/z−1; twice the Euclidean plane area form therefore
agrees with d(1/t)∧dφ. Its comass is exactly one in the unit AdS
metric, with no coordinate exceptions at the axis or at angular
critical points. Restoring the curvature radius multiplies areas by L².
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.AnnularRT.Wedge
open AdS4CFT3.AnnularRT

def euclidR (p : UpperCoord) := sqrt (norm3 p)
def planDen (p : UpperCoord) := p.z*(euclidR p+p.z)
def planeX (p : UpperCoord) := p.x/sqrt (planDen p)
def planeY (p : UpperCoord) := p.y/sqrt (planDen p)
def shellP (p : UpperCoord) := euclidR p/p.z-1

theorem norm3_nonnegative (p : UpperCoord) : 0≤norm3 p := by
  unfold norm3 dot3; nlinarith only [sq_nonneg p.x,sq_nonneg p.y,sq_nonneg p.z]

theorem euclidR_sq (p : UpperCoord) : euclidR p^2=norm3 p := sq_sqrt (norm3_nonnegative p)

theorem hadamard_radial {p : UpperCoord} (Z : 0<p.z) : p.z≤euclidR p := by
  have K := euclidR_sq p
  apply (sq_le_sq₀ Z.le (show 0≤euclidR p from sqrt_nonneg _)).mp
  unfold norm3 dot3 at K; nlinarith only [K,sq_nonneg p.x,sq_nonneg p.y]

theorem planDen_positive {p : UpperCoord} (Z : 0<p.z) : 0<planDen p :=
  mul_pos Z (add_pos (Z.trans_le (hadamard_radial Z)) Z)

theorem global_plane_radius {p : UpperCoord} (Z : 0<p.z) :
    planeX p^2+planeY p^2=shellP p := by
  have K := euclidR_sq p
  have D := planDen_positive Z
  unfold planeX planeY shellP
  rw [div_pow,div_pow,sq_sqrt D.le]
  have H := (add_pos (Z.trans_le (hadamard_radial Z)) Z).ne'
  unfold planDen
  field_simp [Z.ne',H]
  unfold norm3 dot3 at K
  nlinarith only [K]

def denRate (p v : UpperCoord) :=
  (p.z*p.x*v.x+p.z*p.y*v.y+(euclidR p+p.z)^2*v.z)/euclidR p

theorem radius_d {f : ℝ→UpperCoord} {v : UpperCoord} {s : ℝ} (V : VelocityAt f v s) (Z : 0<(f s).z) :
    HasDerivAt (fun k=>euclidR (f k)) (dot3 (f s) v/euclidR (f s)) s := by
  have K : 0<norm3 (f s) := by unfold norm3 dot3; nlinarith only [sq_nonneg (f s).x,sq_nonneg (f s).y,sq_pos_of_pos Z]
  have R : HasDerivAt (fun k=>norm3 (f k)) (2*dot3 (f s) v) s := by
    apply (((V.x.fun_mul V.x).fun_add (V.y.fun_mul V.y)).fun_add (V.z.fun_mul V.z)).congr_deriv
    unfold dot3; ring
  apply (R.sqrt K.ne').congr_deriv
  unfold euclidR; ring

theorem denominator_d {f : ℝ→UpperCoord} {v : UpperCoord} {s : ℝ} (V : VelocityAt f v s) (Z : 0<(f s).z) :
    HasDerivAt (fun k=>planDen (f k)) (denRate (f s) v) s := by
  have R := radius_d V Z
  have nz := (Z.trans_le (hadamard_radial Z)).ne'
  apply (V.z.fun_mul (R.fun_add V.z)).congr_deriv
  unfold denRate dot3
  field_simp [nz]; ring

def planeRate (q v d e : ℝ) := (v-q*e/(2*d))/sqrt d

theorem coordinate_rate {f g : ℝ→ℝ} {v e s : ℝ} (F : HasDerivAt f v s) (G : HasDerivAt g e s) (D : 0<g s) :
    HasDerivAt (fun k=>f k/sqrt (g k)) (planeRate (f s) v (g s) e) s := by
  apply (F.fun_div (G.sqrt D.ne') (sqrt_pos.mpr D).ne').congr_deriv
  unfold planeRate
  generalize he : sqrt (g s)=r
  have H : r^2=g s := he ▸ sq_sqrt D.le
  have nz : r≠0 := he ▸ (sqrt_pos.mpr D).ne'
  rw [←H]; field_simp [nz] <;> ring

def rateX (p v : UpperCoord) := planeRate p.x v.x (planDen p) (denRate p v)
def rateY (p v : UpperCoord) := planeRate p.y v.y (planDen p) (denRate p v)

theorem global_plane_d {f : ℝ→UpperCoord} {v : UpperCoord} {s : ℝ} (V : VelocityAt f v s) (Z : 0<(f s).z) :
    HasDerivAt (fun k=>planeX (f k)) (rateX (f s) v) s ∧
    HasDerivAt (fun k=>planeY (f k)) (rateY (f s) v) s :=
  ⟨coordinate_rate V.x (denominator_d V Z) (planDen_positive Z),
   coordinate_rate V.y (denominator_d V Z) (planDen_positive Z)⟩

def cross3 (v w : UpperCoord) : UpperCoord :=
  ⟨v.y*w.z-v.z*w.y,v.z*w.x-v.x*w.z,v.x*w.y-v.y*w.x⟩
def coreFlux (p v w : UpperCoord) := dot3 p (cross3 v w)/(p.z^2*euclidR p)

theorem gram_cross (v w : UpperCoord) :
    norm3 (cross3 v w)=norm3 v*norm3 w-dot3 v w^2 := by unfold norm3 dot3 cross3; ring

theorem real_spatial_area {p : UpperCoord} (Z : 0<p.z) (v w : UpperCoord) :
    areaGram p v w=euclidR (cross3 v w)/p.z^2 := by
  unfold areaGram hyperMetric euclidR
  rw [show dot3 v v/p.z^2*(dot3 w w/p.z^2)-(dot3 v w/p.z^2)^2=norm3 (cross3 v w)/(p.z^2)^2 by
    rw [gram_cross]; unfold norm3; ring,sqrt_div (norm3_nonnegative _),sqrt_sq (sq_nonneg _)]

theorem core_comass {p : UpperCoord} (Z : 0<p.z) (v w : UpperCoord) : |coreFlux p v w|≤areaGram p v w := by
  let k:=cross3 v w
  have CS : dot3 p k^2≤norm3 p*norm3 k := by linarith only [gram_cross p k,norm3_nonnegative (cross3 p k)]
  have S : |dot3 p k|≤euclidR p*euclidR k := by
    apply (sq_le_sq₀ (abs_nonneg _) (show 0≤euclidR p*euclidR k from mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).mp
    rwa [sq_abs,mul_pow,euclidR_sq,euclidR_sq]
  rw [real_spatial_area Z]; unfold coreFlux
  rw [abs_div,abs_of_pos (mul_pos (sq_pos_of_pos Z) (Z.trans_le (hadamard_radial Z)))]
  apply (div_le_div_iff₀ (mul_pos (sq_pos_of_pos Z) (Z.trans_le (hadamard_radial Z))) (sq_pos_of_pos Z)).mpr
  calc |dot3 p (cross3 v w)| *p.z^2≤(euclidR p*euclidR k)*p.z^2 := mul_le_mul_of_nonneg_right S (sq_nonneg _)
       _ = _ := by dsimp [k]; ring

#print axioms global_plane_radius
#print axioms global_plane_d
#print axioms core_comass
end AdS4CFT3.AnnularRT.Wedge
