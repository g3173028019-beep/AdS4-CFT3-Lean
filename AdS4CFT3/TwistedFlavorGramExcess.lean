import AdS4CFT3.TwistedFlavorRadialLowerBudget
import AdS4CFT3.TwistedFlavorGramStencil
import AdS4CFT3.TwistedVacuumGramProbe
/-!
# A positive quadratic pair probe in the four-flavor variational energy

The constant is uniform in both split-doublet angles, including frozen
voltages on either chamber wall. The full quadratic pair probe can thus be
subtracted *before* discarding off-cell interactions. The second inequality
retains the sharp continuum mass while charging for the excess overlap.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set MeasureTheory Filter Chamber Chamber.Homotopy Independent
open scoped Topology

def gramRate (p : Region) (R : ℝ) := physicalEdgeFloor p * exp (-R)

theorem gramRate_pos {p : Region} (ha : 0<p.α) (hb : 0<p.β) (R : ℝ) :
    0<gramRate p R := mul_pos (edge_floor_pos p ha hb) (exp_pos _)

theorem true_gram_rate {p : Region} (ha : 0<p.α) (hb : 0<p.β)
    {q R s : ℝ} (hq : allowed p q) (hs : s∈Icc 0 R) :
    gramRate p R ≤ Vcurv p q s := by
  have w : sin p.α^2/2 ≤ 1+a p*b p := by
    unfold a b
    nlinarith only [sq_nonneg (cos p.α+cos p.β),sin_sq_add_cos_sq p.α,
      sin_sq_add_cos_sq p.β,sq_nonneg (sin p.β)]
  have w1 : sin p.α^2/2≤1 := by nlinarith only [sin_sq_add_cos_sq p.α,sq_nonneg (cos p.α)]
  have cf := floor_bound p ha hb ⟨hq.1.le,hq.2.le⟩
  have cmp : physicalEdgeFloor p ≤ cos q*(a p+b p)*(sin p.α^2/2)/70 := by
    unfold physicalEdgeFloor
    gcongr
    exact (sumpos p).le
  exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hs.2))
    (edge_floor_pos p ha hb).le).trans ((mul_le_mul_of_nonneg_right cmp (exp_pos _).le).trans
      (genuine_curv_floor hq (by positivity) w1 w hs.1))

theorem closed_probe_dominated {p : Region} (ha : 0<p.α) (hb : 0<p.β)
    {q R s : ℝ} (hq : q∈Icc (lower p) (upper p)) (R0 : 0≤R) (s0 : 0≤s) :
    gramRate p R * probe R s ≤ V p s q := by
  apply closed_angle (A:={q | gramRate p R * probe R s ≤ V p s q}) hq
      (isClosed_le continuous_const (V_angle_cont p s0))
  intro z hz
  have cv : Continuous (fun t => overlap t s) := by unfold overlap; fun_prop
  have h := intervalIntegral.integral_mono_on_of_le_Ioo (μ:=volume) R0
    ((cv.mul_const (gramRate p R)).intervalIntegrable ..)
    ((cv.mul (curv_cont hz)).intervalIntegrable ..)
    (fun t ht => mul_le_mul_of_nonneg_left (true_gram_rate ha hb hz ⟨ht.1.le,ht.2.le⟩)
      (le_max_right _ _))
  rw [intervalIntegral.integral_mul_const] at h
  change gramRate p R * (∫t in (0:ℝ)..R,overlap t s) ≤ V p s z
  rw [mul_comm]
  exact h.trans (stencil s0 R0 hz)

private theorem open_residual_cell {p : Region} (ha : 0<p.α) (hb : 0<p.β)
    {ι : Type*} (J : Finset ι) (x : ι→ℝ) {u W T R q : ℝ}
    (w0 : 0≤W) (rp : 0<R) (rt : R≤T) (ht : 1≤T) (hq : allowed p q)
    (cell : ∀i∈J,x i∈Icc u (u+W)) :
    cellRef J W T*(mass p q-err T)+gramRate p R*(probeSum J x R-cellRef J W T*probeMoment R)
      ≤ ∑i∈J,∑j∈J,V p |x i-x j| q := by
  let C := cellRef J W T
  let f := fun t : ℝ => overlapSum J x t-C*t^2
  let c := gramRate p R
  have cc : 0≤C := div_nonneg (sq_nonneg _) (by linarith)
  have cv : Continuous f := (overlap_cont J x).sub (continuous_const.mul (continuous_id.pow 2))
  have sk := curv_cont hq
  have dcv : Continuous (fun t => f t*Vcurv p q t) := cv.mul sk
  have h : c*(∫t in (0:ℝ)..R,f t)≤∫t in (0:ℝ)..T,f t*Vcurv p q t := by
    have lo := intervalIntegral.integral_mono_on_of_le_Ioo (μ:=volume) rp.le
      ((cv.mul_const c).intervalIntegrable 0 R) (dcv.intervalIntegrable 0 R)
      (fun t ht => mul_le_mul_of_nonneg_left (true_gram_rate ha hb hq ⟨ht.1.le,ht.2.le⟩)
        (sub_nonneg.mpr (window_ref J x w0 ht.1 (ht.2.le.trans rt) cell)))
    rw [intervalIntegral.integral_mul_const] at lo
    have right : 0≤∫t in R..T,f t*Vcurv p q t := intervalIntegral.integral_nonneg rt
      (fun t ht => mul_nonneg (sub_nonneg.mpr (window_ref J x w0 (rp.trans_le ht.1) ht.2 cell))
        (curv_pos hq t).le)
    rw [←intervalIntegral.integral_add_adjacent_intervals (dcv.intervalIntegrable 0 R)
      (dcv.intervalIntegrable R T)]
    linarith
  have cp : Continuous (fun t:ℝ=>t^2*Vcurv p q t) := (continuous_id.pow 2).mul sk
  have rp' : Continuous (fun t=>overlapSum J x t*Vcurv p q t) := (overlap_cont J x).mul sk
  have ei : (∫t in (0:ℝ)..T,f t*Vcurv p q t)=
      (∫t in (0:ℝ)..T,overlapSum J x t*Vcurv p q t)-C*massCut p q T := by
    have e (t:ℝ) : f t*Vcurv p q t=overlapSum J x t*Vcurv p q t-C*(t^2*Vcurv p q t) := by
      unfold f; ring
    simp_rw [e]
    rw [intervalIntegral.integral_sub (f:=fun t=>overlapSum J x t*Vcurv p q t)
      (g:=fun t=>C*(t^2*Vcurv p q t)) (rp'.intervalIntegrable ..)
      ((continuous_const.mul cp).intervalIntegrable ..),intervalIntegral.integral_const_mul]
    rfl
  have fi : (∫t in (0:ℝ)..R,f t)=probeSum J x R-C*probeMoment R := by
    unfold f
    rw [intervalIntegral.integral_sub (f:=overlapSum J x) (g:=fun t:ℝ=>C*t^2)
      ((overlap_cont J x).intervalIntegrable ..)
      ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable ..),
      intervalIntegral.integral_const_mul,probe_moment,overlap_integral]
  rw [ei,fi] at h
  have pair : (∫t in (0:ℝ)..T,overlapSum J x t*Vcurv p q t)≤∑i∈J,∑j∈J,V p |x i-x j| q := by
    have cm (i j:ι) : Continuous (fun t=>overlap t |x i-x j| *Vcurv p q t) := by
      apply Continuous.mul _ sk; unfold overlap; fun_prop
    have cr (i:ι) : Continuous (fun t=>∑j∈J,overlap t |x i-x j| *Vcurv p q t) :=
      continuous_finsetSum _ (fun j _=>cm i j)
    unfold overlapSum
    simp_rw [Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum (fun i _=>(cr i).intervalIntegrable ..)]
    simp_rw [intervalIntegral.integral_finsetSum (fun j _=>(cm _ j).intervalIntegrable ..)]
    exact sum_le_sum (fun i _=>sum_le_sum (fun j _=>stencil (abs_nonneg _) (rp.le.trans rt) hq))
  have m := mul_le_mul_of_nonneg_left (cut_mass ht hq) cc
  change C*(mass p q-err T)+c*(probeSum J x R-C*probeMoment R)≤_
  linarith

theorem closed_residual_cell {p : Region} (ha : 0<p.α) (hb : 0<p.β)
    {ι : Type*} (J : Finset ι) (x : ι→ℝ) {u W T R q : ℝ} (w0 : 0≤W) (rp : 0<R)
    (rt : R≤T) (ht : 1≤T) (hq : q∈Icc (lower p) (upper p))
    (cell : ∀i∈J,x i∈Icc u (u+W)) :
    cellRef J W T*(mass p q-err T)+gramRate p R*(probeSum J x R-cellRef J W T*probeMoment R)
      ≤ ∑i∈J,∑j∈J,V p |x i-x j| q := by
  apply closed_angle (A:={z | cellRef J W T*(mass p z-err T)+
    gramRate p R*(probeSum J x R-cellRef J W T*probeMoment R) ≤ ∑i∈J,∑j∈J,V p |x i-x j| z})
    hq _ (fun z hz=>open_residual_cell ha hb J x w0 rp rt ht hz cell)
  apply isClosed_le
  · unfold mass; fun_prop
  · exact continuous_finsetSum _ (fun i _=>continuous_finsetSum _ (fun j _=>V_angle_cont p (abs_nonneg _)))
#print axioms closed_probe_dominated
#print axioms closed_residual_cell
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
