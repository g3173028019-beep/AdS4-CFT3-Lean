import AdS4CFT3.GravitonResponse

/-! # Renormalized Brown–York stress in the transverse graviton channel

The outward unit normal is −z∂z/L. We use the mixed-index combination
−Kⁱⱼ+Kδⁱⱼ−2δⁱⱼ/L+L(Rⁱⱼ−Rδⁱⱼ/2) with prefactor 1/(8πG). In the
polarization (11−22)/2 the trace parts cancel exactly, but the intrinsic
Ricci counterterm does not. The boundary rescaling and powers of L are
explicit. This is classical Dirichlet Einstein gravity in the chosen scheme.
-/
noncomputable section
namespace AdS4CFT3.Graviton.BY
open Real Set Filter
open scoped Topology

/-- Take the induced metric on a constant-z slice: normal derivatives are
    removed, while boundary r-curvature and its derivatives are retained. -/
def freeze (a : Grid) : Grid := ⟨a.v,0,a.r,0,0,0,a.rr⟩
def surface (g : I→Grid) := fun i => freeze (g i)

lemma freeze_aff (a b : Grid) (e : ℝ) : freeze (a.aff b e)=(freeze a).aff (freeze b) e := by
  simp [Grid.aff,freeze]

lemma surface_rows (a u v : Grid) : surface (rows a u v)=rows (freeze a) (freeze u) (freeze v) := by
  funext i; unfold surface rows; split_ifs <;> rfl

/-- Three-dimensional intrinsic Ricci contraction, with no dummy normal
    index in either sum. -/
def intrinsic (g : I→Grid) (j k : Fin 3) : ℝ :=
  (∑ i : Fin 3, (dGamma (surface g) i.succ i.succ j.succ k.succ -
    dGamma (surface g) k.succ i.succ j.succ i.succ)) +
  ∑ i : Fin 3, ∑ m : Fin 3, (gamma (surface g) i.succ i.succ m.succ*gamma (surface g) m.succ j.succ k.succ-
    gamma (surface g) i.succ k.succ m.succ*gamma (surface g) m.succ j.succ i.succ)

set_option maxHeartbeats 1200000 in
/-- Adding the flat dummy normal direction is harmless for the induced
    metric. This is checked against the actual intrinsic three-index sums. -/
theorem intrinsic_eq (a u v : Grid) (h : a.r=0) (h' : a.rr=0) (i j : Fin 3) :
    intrinsic (rows a u v) i j = ricci (rows (freeze a) (freeze u) (freeze v)) i.succ j.succ := by
  fin_cases i <;> fin_cases j <;>
    norm_num [intrinsic,surface_rows,ricci,Fin.sum_univ_four,Fin.sum_univ_three,gamma,dGamma,num,dnum,rows,d,dd,freeze,h,h']

/-- Unit-radius mixed extrinsic curvature Kⁱᵢ computed from n=-z∂z. -/
def extrinsic (z : ℝ) (g : I→Grid) (i : Fin 3) := -z/2*(g i.succ).z/(g i.succ).v
def curvature (g : I→Grid) (i : Fin 3) := intrinsic g i i/(g i.succ).v

/-- Renormalized mixed Brown–York component on a cutoff surface. Under
    g→L²g, the mixed extrinsic and intrinsic curvatures scale as L⁻¹ and
    L⁻², respectively; the final mixed stress rescales by (L/z)³. -/
def stress (L G z : ℝ) (g : I→Grid) (i : Fin 3) :=
  (L/z)^3/(8*π*G)*(-extrinsic z g i/L + (∑ j,extrinsic z g j)/L-2/L+
      L*(curvature g i/L^2-(∑ j,curvature g j)/(2*L^2)))

def polarization (L G z : ℝ) (g : I→Grid) := (stress L G z g 0-stress L G z g 1)/2

def kFamily (z : ℝ) (h : Grid) (e : ℝ) :=
  let a := warp z; let b := a.prod h
  (-z/2)*(a.z+e*b.z)/(a.v+e*b.v)

def rFamily (z : ℝ) (h : Grid) (e : ℝ) :=
  let a := warp z; let b := a.prod h
  ricci (rows (freeze a) ((freeze a).aff (freeze b) e) ((freeze a).aff (freeze b) (-e))) 1 1 / (a.v+e*b.v)

lemma linear_has (a b : ℝ) : HasDerivAt (fun e : ℝ => a+e*b) b 0 := by
  simpa using (hasDerivAt_const (0:ℝ) a).fun_add ((hasDerivAt_id' 0).mul_const b)

lemma kFamily_has {z : ℝ} (hz : 0<z) (h : Grid) :
    HasDerivAt (kFamily z h) (-z/2*h.z) 0 := by
  let a:=warp z; let b:=a.prod h
  have h0 : a.v≠0 := by dsimp [a,warp]; positivity
  apply (((linear_has a.z b.z).const_mul (-z/2)).fun_div (linear_has a.v b.v)
    (by simpa using h0)).congr_deriv
  dsimp [a,b,warp,Grid.prod]; field_simp [hz.ne']; ring

lemma rFamily_has {z : ℝ} (hz : 0<z) (h : Grid) :
    HasDerivAt (rFamily z h) (-z^2*h.rr/2) 0 := by
  let a:=warp z; let b:=a.prod h
  have h0 : (freeze a).v≠0 := by dsimp [freeze,a,warp]; positivity
  have hr0 : ricci (rows (freeze a) ((freeze a).aff (freeze b) 0) ((freeze a).aff (freeze b) (-0))) 1 1 = 0 := by
    rw [ricci11 _ _ _ h0 (by simpa [Grid.aff] using h0) (by simpa [Grid.aff] using h0)]
    simp [a,b,freeze,warp,Grid.aff]
  have hd := (ricci_variation (freeze a) (freeze b) h0).fun_div (linear_has a.v b.v) (by simpa [freeze] using h0)
  apply hd.congr_deriv
  rw [hr0]; dsimp [a,b,warp,Grid.prod,freeze]; field_simp [hz.ne']; ring

lemma polarization_formula {L G z : ℝ} (hL : 0<L) (hz : 0<z) (h : Grid) (e : ℝ) :
    let a := warp z; let b := a.prod h
    polarization L G z (rows a (a.aff b e) (a.aff b (-e))) =
      (L^2/(16*π*G*z^3))*
        ((-kFamily z h e+rFamily z h e)-(-kFamily z h (-e)+rFamily z h (-e))) := by
  dsimp only
  let a := warp z; let b:=a.prod h; let gp := rows a (a.aff b e) (a.aff b (-e))
  have R1 : curvature gp 0=rFamily z h e := by
    unfold curvature gp; rw [intrinsic_eq _ _ _ rfl rfl]; simp only [freeze_aff]; rfl
  have R2 : curvature gp 1=rFamily z h (-e) := by
    unfold curvature gp; rw [intrinsic_eq _ _ _ rfl rfl]
    change ricci (rows (freeze a) (freeze (a.aff b e)) (freeze (a.aff b (-e)))) 2 2 / (a.v + -e*b.v) = _
    simp only [freeze_aff,ricci22_swap,rFamily,neg_neg]
    rfl
  have K1 : extrinsic z gp 0=kFamily z h e := rfl
  have K2 : extrinsic z gp 1=kFamily z h (-e) := rfl
  change polarization L G z gp = _
  unfold polarization stress
  rw [K1,K2,R1,R2]
  by_cases hG : G=0
  · simp [hG]
  · field_simp [hL.ne',hz.ne',Real.pi_pos.ne',hG]
    ring

/-- Linearized, subtracted stress at finite cutoff, calculated from the
    outward normal and the intrinsic-curvature counterterm. -/
theorem stress_linearized {L G z : ℝ} (hL : 0<L) (hz : 0<z) (h : Field) (r : ℝ) :
    HasDerivAt (fun e => polarization L G z (eval (perturbed h e) z r))
      (L^2/(16*π*G)*((h.jet z r).z/z^2-(h.jet z r).rr/z)) 0 := by
  let S := fun e => -kFamily z (h.jet z r) e+rFamily z (h.jet z r) e
  have hs := (kFamily_has hz (h.jet z r)).neg.fun_add (rFamily_has hz (h.jet z r))
  have hm := hs.comp_of_eq (0:ℝ) (hasDerivAt_id' (0:ℝ)).neg (by simp)
  simp_rw [perturbed_eval,polarization_formula hL hz]
  apply ((hs.fun_sub hm).const_mul _).congr_deriv
  field_simp [hz.ne']; ring

/-- For the regular plane wave the subtracted expression is simply q³e⁻ᑫᶻ,
    so its boundary limit has the standard Einstein normalization. -/
theorem stress_regular_cutoff {L G z : ℝ} (hL : 0<L) (hz : 0<z) (q r : ℝ) :
    HasDerivAt (fun e => polarization L G z (eval (perturbed (waveField q) e) z r))
      (L^2/(16*π*G)*q^3*Scalar.profile q z*Real.cos (q*r)) 0 := by
  apply (stress_linearized hL hz (waveField q) r).congr_deriv
  dsimp only [waveField,plane]
  rw [(solution_has q z).deriv,solution]
  field_simp [hz.ne']; ring

theorem boundary_stress {L G : ℝ} (hL : 0<L) (q r : ℝ) :
    Tendsto (fun z : ℝ => deriv (fun e => polarization L G z (eval (perturbed (waveField q) e) z r)) 0)
      (𝓝[>] 0) (𝓝 (L^2/(16*π*G)*q^3*Real.cos (q*r))) := by
  have he : Tendsto (Scalar.profile q) (𝓝[>] 0) (𝓝 1) := by
    simpa [Scalar.profile] using ((Scalar.profile_hasDerivAt q 0).continuousAt.continuousWithinAt (s:=Ioi 0)).tendsto
  have H := ((he.const_mul (L^2/(16*π*G)*q^3)).mul_const (Real.cos (q*r)))
  simp only [mul_one] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (stress_regular_cutoff hL (show 0<z from hz) q r).deriv.symm

end AdS4CFT3.Graviton.BY
