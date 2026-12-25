import AdS4CFT3.TwistedSaddle
/-! # Independent continuum alpha and beta magnetic response integrals
Using the original three affine continuum cells in TwistedSaddle,
compute each split response separately. The two disk masses are
α(π/2−q) and β(π/2+q); the signed diagonal-wall correction resides
only on the corresponding outer cell. The right and left tails
are included explicitly, including the endpoint Jacobians.
The resulting exact coefficients are μ/3(1/a−1/b) and
μ/3(1/c−1/d) when the density is normalized. No large-N empirical
argument is inserted in this continuum computation. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.ContinuumSplits
open Real Finset MeasureTheory AdS4CFT3.Twisted
open AdS4CFT3.Twisted.Charges

def bilinearMoment (r s x y:ℝ):ℝ:=(2*r*x+r*y+s*x+2*s*y)/6
theorem affineBilinearIntegral (r s x y:ℝ):
    (∫u in (0:ℝ)..1,mix r s u*mix x y u)=bilinearMoment r s x y:=by
  let F(u:ℝ):ℝ:=r*x*u+((s-r)*x+(y-x)*r)*u^2/2+(s-r)*(y-x)*u^3/3
  have d(u:ℝ):HasDerivAt F (mix r s u*mix x y u) u:=by
    have h:=(((hasDerivAt_id' u).const_mul (r*x)).add
      ((((hasDerivAt_id' u).pow 2).const_mul ((s-r)*x+(y-x)*r)).div_const 2)).add
      ((((hasDerivAt_id' u).pow 3).const_mul ((s-r)*(y-x))).div_const 3)
    convert h using 1 <;>simp [F,mix] <;>ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _=>d u)
    ((show Continuous (fun u:ℝ=>mix r s u*mix x y u) by unfold mix;fun_prop).intervalIntegrable _ _)]
  unfold F bilinearMoment;ring

def cellMoment (A B r s x y f g:ℝ):ℝ:=
  A*bilinearMoment r s r s+B*bilinearMoment r s x y+bilinearMoment r s f g
theorem integral_cell_split (A B r s x y f g:ℝ):
    (∫u in (0:ℝ)..1,A*(mix r s u*mix r s u)+B*(mix r s u*mix x y u)+mix r s u*mix f g u)=
      cellMoment A B r s x y f g:=by
  have I:IntervalIntegrable (fun u:ℝ=>A*(mix r s u*mix r s u)) volume 0 1:=
    (show Continuous (fun u:ℝ=>A*(mix r s u*mix r s u)) by unfold mix;fun_prop).intervalIntegrable _ _
  have J:IntervalIntegrable (fun u:ℝ=>B*(mix r s u*mix x y u)) volume 0 1:=
    (show Continuous (fun u:ℝ=>B*(mix r s u*mix x y u)) by unfold mix;fun_prop).intervalIntegrable _ _
  have K:IntervalIntegrable (fun u:ℝ=>mix r s u*mix f g u) volume 0 1:=
    (show Continuous (fun u:ℝ=>mix r s u*mix f g u) by unfold mix;fun_prop).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (I.add J) K,intervalIntegral.integral_add I J,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      affineBilinearIntegral,affineBilinearIntegral,affineBilinearIntegral,cellMoment]

def αSplit (D:Charges):ℝ:=(D.b-D.a)/2
def βSplit (D:Charges):ℝ:=(D.d-D.c)/2

def firstCellDensity (D:Charges)(r w z:ℝ):ℝ:=
  αSplit D*(D.c+D.d)*(r*r)+(D.b-D.a)*(r*w)+r*z
def secondCellDensity (D:Charges)(r w z:ℝ):ℝ:=
  βSplit D*(D.a+D.b)*(r*r)+(D.c-D.d)*(r*w)+r*z

def firstSplitIntegral (D:Charges)(μ:ℝ):ℝ:=
    (tB D μ-tA D μ)*(∫u in (0:ℝ)..1,let c:=leftCell D μ u;firstCellDensity D c.2.1 c.2.2.1 (mix 0 0 u))+
    (tC D μ-tB D μ)*(∫u in (0:ℝ)..1,let c:=midCell D μ u;firstCellDensity D c.2.1 c.2.2 (mix 0 0 u))+
    (tD D μ-tC D μ)*(∫u in (0:ℝ)..1,let c:=rightCell D μ u;firstCellDensity D c.2.1 c.2.2.1 c.2.2.2)
def secondSplitIntegral (D:Charges)(μ:ℝ):ℝ:=
    (tB D μ-tA D μ)*(∫u in (0:ℝ)..1,let c:=leftCell D μ u;secondCellDensity D c.2.1 c.2.2.1 c.2.2.2)+
    (tC D μ-tB D μ)*(∫u in (0:ℝ)..1,let c:=midCell D μ u;secondCellDensity D c.2.1 c.2.2 (mix 0 0 u))+
    (tD D μ-tC D μ)*(∫u in (0:ℝ)..1,let c:=rightCell D μ u;secondCellDensity D c.2.1 c.2.2.1 (mix 0 0 u))

theorem exact_first_split_continuum_integral {D:Charges}(H:D.positive)(μ:ℝ):
    firstSplitIntegral D μ=μ^3/(6*D.prod)*(1/D.a-1/D.b):=by
  rcases H with ⟨ha,hb,hc,hd⟩
  simp only [firstSplitIntegral,leftCell,midCell,rightCell,firstCellDensity]
  rw [integral_cell_split,integral_cell_split,integral_cell_split]
  simp only [cellMoment,bilinearMoment,αSplit,tA,tB,tC,tD,L,R,prod]
  field_simp [ha.ne',hb.ne',hc.ne',hd.ne',(add_pos ha hc).ne',(add_pos hb hc).ne',(add_pos ha hd).ne'] <;>ring

theorem exact_second_split_continuum_integral {D:Charges}(H:D.positive)(μ:ℝ):
    secondSplitIntegral D μ=μ^3/(6*D.prod)*(1/D.c-1/D.d):=by
  rcases H with ⟨ha,hb,hc,hd⟩
  simp only [secondSplitIntegral,leftCell,midCell,rightCell,secondCellDensity]
  rw [integral_cell_split,integral_cell_split,integral_cell_split]
  simp only [cellMoment,bilinearMoment,βSplit,tA,tB,tC,tD,L,R,prod]
  field_simp [ha.ne',hb.ne',hc.ne',hd.ne',(add_pos ha hc).ne',(add_pos hb hc).ne',(add_pos ha hd).ne'] <;>ring

theorem normalized_split_level_coefficients {D:Charges}(H:D.positive){μ k:ℝ}(K:0<k)
    (M:μ^2=2*k*D.prod):
    firstSplitIntegral D μ/k=μ/3*(1/D.a-1/D.b) ∧
      secondSplitIntegral D μ/k=μ/3*(1/D.c-1/D.d):=by
  have ⟨ha,hb,hc,hd⟩:=H
  have Dp:D.prod≠0:=mul_ne_zero (mul_ne_zero (mul_ne_zero ha.ne' hb.ne') hc.ne') hd.ne'
  rw [exact_first_split_continuum_integral H,exact_second_split_continuum_integral H]
  have E:μ^3/(6*D.prod)/k=μ/3:=by
    rw [pow_succ,M];field_simp [Dp,K.ne'] <;>ring
  constructor <;>rw [mul_div_right_comm,E]

/-- Each physical channel's Fourier-L¹ mass is the standard quadratic
Bernoulli polynomial on the principal angle interval. Here we use
that independently formalized Fourier theorem at the continuum
endpoint, rather than a new assumption about any late Bethe root. -/
def chordDiskMass (θ:ℝ):ℝ:= -π^2/6+π*θ/2-θ^2/4

theorem first_disk_mass_difference (α q:ℝ):
    chordDiskMass (3*π/2-q-α)-chordDiskMass (3*π/2-q+α)=α*(π/2-q):=by
  unfold chordDiskMass;ring
theorem second_disk_mass_difference (β q:ℝ):
    chordDiskMass (π/2-q+β)-chordDiskMass (π/2-q-β)=β*(π/2+q):=by
  unfold chordDiskMass;ring

theorem actual_split_continuum_density_algebra {D:Charges}(H:D.sum=2*π)(η q r v:ℝ)
    (E:η=(D.a+D.b-D.c-D.d)/4)(Q:q=η-v):
    2*r^2*(chordDiskMass (3*π/2-q-αSplit D)-chordDiskMass (3*π/2-q+αSplit D))=
        firstCellDensity D r (r*v) 0 ∧
    2*r^2*(chordDiskMass (π/2-q+βSplit D)-chordDiskMass (π/2-q-βSplit D))=
        secondCellDensity D r (r*v) 0:=by
  rw [first_disk_mass_difference,second_disk_mass_difference,Q,E]
  have P:π=(D.a+D.b+D.c+D.d)/2:=by unfold sum at H;linarith
  rw [P]
  unfold firstCellDensity secondCellDensity αSplit βSplit
  constructor <;>ring

#print axioms exact_first_split_continuum_integral
#print axioms exact_second_split_continuum_integral
#print axioms normalized_split_level_coefficients
end AdS4CFT3.Twisted.CyclicSector.ContinuumSplits

