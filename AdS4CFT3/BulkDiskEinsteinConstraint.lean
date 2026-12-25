import AdS4CFT3.BulkDiskScalarStress

/-!
# Hamiltonian constraint of a time-symmetric homogeneous AdS₄ slice

For proper radial distance u and metric du²+e^(2W)(dx²+dy²),
the scalar curvature is computed from the Levi-Civita connection
and its full Ricci contraction. The linearized, static-slice
Einstein constraint can then be tested against the coherent-scalar
stress without assuming a bulk/boundary relative-entropy equality.
There is no condition of Lorentz invariance on an arbitrary state;
the homogeneous, time-symmetric slice is the stated sector.
-/
noncomputable section
open Real Set
namespace AdS4CFT3.BulkDiskModular

abbrev Coord := Fin 3
def spatialG (a : ℝ) (i j : Coord) := if i=j then (if i=0 then 1 else a) else 0
def spatialInv (a : ℝ) (i : Coord) := if i=0 then 1 else 1/a
def dg (a b : ℝ) (k i j : Coord) := if k=0 ∧ i=j ∧ i≠0 then 2*a*b else 0
def levi (a b : ℝ) (k i j : Coord) := spatialInv a k/2*(dg a b i j k+dg a b j i k-dg a b k i j)
def gamma (a b : ℝ) (k i j : Coord) :=
  if k=0 ∧ i=j ∧ i≠0 then -a*b else if k≠0 ∧ ((i=0 ∧ j=k) ∨ (j=0 ∧ i=k)) then b else 0
def gammaD (a b c : ℝ) (k i j : Coord) :=
  if k=0 ∧ i=j ∧ i≠0 then -a*(2*b^2+c) else if k≠0 ∧ ((i=0 ∧ j=k) ∨ (j=0 ∧ i=k)) then c else 0
def ric (a b c : ℝ) (i j : Coord) := ∑k:Coord,
  ((if k=0 then gammaD a b c k i j else 0)-(if j=0 then gammaD a b c k i k else 0)+
    ∑l:Coord,(gamma a b k k l*gamma a b l i j-gamma a b k j l*gamma a b l i k))
def scalarCurv (a b c : ℝ) := ∑i:Coord,spatialInv a i*ric a b c i i

theorem metric_spatial_d {w : ℝ→ℝ} {u b : ℝ} (W : HasDerivAt w b u) (i j : Coord) :
    HasDerivAt (fun x=>spatialG (exp (2*w x)) i j) (dg (exp (2*w u)) b 0 i j) u := by
  by_cases E : i=j
  · subst j; by_cases H : i=0
    · subst i; simpa [spatialG,dg] using hasDerivAt_const u (1:ℝ)
    · simp [spatialG,dg,H]; apply ((W.const_mul 2).exp).congr_deriv; ring
  · simpa [spatialG,dg,E] using hasDerivAt_const u (0:ℝ)

theorem connection_formula {a : ℝ} (a0 : 0<a) (b : ℝ) (k i j : Coord) : levi a b k i j=gamma a b k i j := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;> norm_num [levi,spatialInv,dg,gamma] <;> field_simp [a0.ne'] <;> ring

theorem connection_radial_d {w b : ℝ→ℝ} {u c : ℝ} (W : HasDerivAt w (b u) u) (B : HasDerivAt b c u)
    (k i j : Coord) :
    HasDerivAt (fun x=>gamma (exp (2*w x)) (b x) k i j) (gammaD (exp (2*w u)) (b u) c k i j) u := by
  unfold gamma gammaD; split
  · apply (((W.const_mul 2).exp.neg).fun_mul B).congr_deriv; simp; ring
  · split <;> first | exact B | exact hasDerivAt_const u 0

theorem ricci_radial (a b c : ℝ) : ric a b c 0 0= -2*(c+b^2) := by
  norm_num [ric,gamma,gammaD,Fin.sum_univ_succ]; ring

theorem ricci_tangent (a b c : ℝ) : ric a b c 1 1= -a*(c+2*b^2) ∧ ric a b c 2 2= -a*(c+2*b^2) := by
  constructor <;> norm_num [ric,gamma,gammaD,Fin.sum_univ_succ] <;> ring

theorem actual_spatial_R {a : ℝ} (a0 : 0<a) (b c : ℝ) : scalarCurv a b c= -4*c-6*b^2 := by
  unfold scalarCurv
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change spatialInv a 0*ric a b c 0 0+(spatialInv a 1*ric a b c 1 1+spatialInv a 2*ric a b c 2 2)=_
  rw [ricci_radial,(ricci_tangent a b c).1,(ricci_tangent a b c).2]
  norm_num [spatialInv]; field_simp [a0.ne']; ring

def radialScale (L u : ℝ) := exp (-u/L)
def properMode (L d u : ℝ) := exp (-d*u/L)
def warpHeight (L G b d A u : ℝ) := b/2*properMode L 3 u-π*G*A^2*properMode L (2*d) u
def warpRate (L G b d A u : ℝ) := b/2*(-3/L)*properMode L 3 u-π*G*A^2*(-2*d/L)*properMode L (2*d) u
def warpAccel (L G b d A u : ℝ) := b/2*(3/L)^2*properMode L 3 u-π*G*A^2*(2*d/L)^2*properMode L (2*d) u
def perturbMetric (b G d A z : ℝ) := b*z^3-2*π*G*A^2*z^(2*d)
def sourceEnergy (L d A z : ℝ) := A^2*d*(2*d-3)*z^(2*d)/(2*L^2)

theorem power_vs_proper (L u d : ℝ) : (radialScale L u)^d=properMode L d u := by
  unfold radialScale properMode; rw [←Real.exp_mul]; congr 1; ring

theorem proper_d (L d u : ℝ) : HasDerivAt (properMode L d) ((-d/L)*properMode L d u) u := by
  apply ((((hasDerivAt_id' u).const_mul (-d)).div_const L).exp).congr_deriv
  unfold properMode; ring

theorem warp_derivatives (L G b d A u : ℝ) :
    HasDerivAt (warpHeight L G b d A) (warpRate L G b d A u) u ∧
    HasDerivAt (warpRate L G b d A) (warpAccel L G b d A u) u := by
  constructor
  · apply (((proper_d L 3 u).const_mul (b/2)).fun_sub ((proper_d L (2*d) u).const_mul (π*G*A^2))).congr_deriv
    unfold warpRate; ring
  · apply (((proper_d L 3 u).const_mul (b/2*(-3/L))).fun_sub ((proper_d L (2*d) u).const_mul (π*G*A^2*(-2*d/L)))).congr_deriv
    unfold warpAccel; ring

theorem FG_metric_perturbation (L G b d A u : ℝ) :
    2*warpHeight L G b d A u=perturbMetric b G d A (radialScale L u) := by
  unfold warpHeight perturbMetric; rw [←power_vs_proper,←power_vs_proper]
  norm_num; ring

theorem actual_density {L z : ℝ} (lp : 0<L) (Z : 0<z) (d A : ℝ) :
    scalarStress L (massSquared L d) (mode d A z) (v4 0 0 0 z)
      (v4 0 0 0 (modeSlope d A z)) (futureNormal L z) (futureNormal L z)=sourceEnergy L d A z := by
  have T : z^(2*d)=(z^d)^2 := by rw [show 2*d=d*2 by ring,rpow_mul Z.le,rpow_two]
  unfold scalarStress massSquared mode modeSlope metric dualNorm futureNormal mink pairing sourceEnergy v4; dsimp
  rw [T,rpow_sub Z d 1,rpow_one]; field_simp [lp.ne',Z.ne']; ring

theorem linearized_constraint {L : ℝ} (lp : 0<L) (G b d A u : ℝ) :
    HasDerivAt (fun η:ℝ=>scalarCurv (exp (2*(u/L+η*warpHeight L G b d A u)))
      (1/L+η*warpRate L G b d A u) (η*warpAccel L G b d A u)+6/L^2)
      (16*π*G*sourceEnergy L d A (radialScale L u)) 0 := by
  let H:=warpRate L G b d A u
  let C:=warpAccel L G b d A u
  have curve : (fun η:ℝ=>scalarCurv (exp (2*(u/L+η*warpHeight L G b d A u))) (1/L+η*H) (η*C)+6/L^2)=
      fun η=> -4*(η*C)-6*(1/L+η*H)^2+6/L^2 := by funext η; rw [actual_spatial_R (exp_pos _)]
  rw [curve]
  have D:=hasDerivAt_id' (0:ℝ)
  apply (((((D.mul_const C).const_mul (-4)).fun_sub (((D.mul_const H).const_add (1/L) |>.fun_pow 2).const_mul 6))).add_const (6/L^2)).congr_deriv
  simp only [mul_one,one_mul,zero_mul,add_zero,Nat.cast_ofNat]
  unfold H C warpRate warpAccel sourceEnergy
  rw [power_vs_proper]; field_simp [lp.ne'] <;> ring_nf <;> field_simp [lp.ne'] <;> ring

#print axioms actual_spatial_R
#print axioms linearized_constraint
end AdS4CFT3.BulkDiskModular
