import AdS4CFT3.TwistedFlavorRecoveryCells
/-! # Variation of the exact physical density, including collapsed flavor tails
A collapsed affine ramp is a jump. The same variation bound therefore
covers equal charges without dividing by a zero tail length. -/
noncomputable section
namespace AdS4CFT3.Twisted.FlavorCertificate
open Real Set MeasureTheory
def ramp (a b t:ℝ):ℝ:=if t<a then 0 else if t<b then pull a b t else 1
theorem ramp_mem (a b t:ℝ):ramp a b t∈Icc 0 1:=by
  unfold ramp;split_ifs with l r <;>first | exact ⟨le_rfl,zero_le_one⟩ | exact ⟨zero_le_one,le_rfl⟩ | exact pull_mem (le_of_not_gt l) r
theorem ramp_mono (a b:ℝ):Monotone (ramp a b):=by
  intro x y xy
  by_cases h:x<a
  · rw [show ramp a b x=0 by simp [ramp,h]];exact (ramp_mem a b y).1
  by_cases r:y<b
  · have x':x<b:=xy.trans_lt r;have y':¬y<a:=not_lt.mpr ((le_of_not_gt h).trans xy)
    simp only [ramp,if_neg h,if_neg y',if_pos x',if_pos r,pull]
    exact div_le_div_of_nonneg_right (sub_le_sub_right xy _) (sub_nonneg.mpr ((le_of_not_gt h).trans x'.le))
  · have y':¬y<a:=not_lt.mpr ((le_of_not_gt h).trans xy)
    rw [show ramp a b y=1 by simp [ramp,y',r]];exact (ramp_mem a b x).2
theorem rho_ramps {D:Charges}(H:D.positive)(ho:D.ordered){μ:ℝ}(hm:0<μ)(t:ℝ):
    rho D μ t=L D μ*ramp (tA D μ) (tB D μ) t+(R D μ-L D μ)*ramp (tB D μ) (tC D μ) t-R D μ*ramp (tC D μ) (tD D μ) t:=by
  obtain ⟨ab,bc,cd⟩:=chamber_order H ho hm
  by_cases A:t<tA D μ
  · have B:=A.trans_le ab;have C:=B.trans bc;simp [rho,site,ramp,A,B,C]
  by_cases B:t<tB D μ
  · have C:=B.trans bc;simp [rho,site,siteL,leftCell,mix,ramp,A,B,C];ring
  by_cases C:t<tC D μ
  · simp [rho,site,siteM,midCell,mix,ramp,A,B,C];ring
  by_cases Z:t<tD D μ
  · simp [rho,site,siteR,rightCell,mix,ramp,A,B,C,Z];ring
  · simp [rho,site,ramp,A,B,C,Z]
def varfun (D:Charges)(k x:ℝ):ℝ:=let μ:=price D;let t:=Real.sqrt k*x
  Real.sqrt k*(L D μ*ramp (tA D μ) (tB D μ) t+|R D μ-L D μ| * ramp (tB D μ) (tC D μ) t+R D μ*ramp (tC D μ) (tD D μ) t)
def varCap (D:Charges)(k:ℝ):ℝ:=Real.sqrt k*(L D (price D)+|R D (price D)-L D (price D)|+R D (price D))
theorem var_cap {D:Charges}(H:D.positive){k:ℝ}(x:ℝ):varfun D k x∈Icc 0 (varCap D k):=by
  let μ:=price D;let d:=Real.sqrt k;let r:=d*x
  have l:0≤L D μ:=by have p:=price_pos H;rcases H with ⟨a,b,c,e⟩;unfold L;dsimp [μ];positivity
  have s:0≤R D μ:=by have p:=price_pos H;rcases H with ⟨a,b,c,e⟩;unfold R;dsimp [μ];positivity
  let f:=ramp (tA D μ) (tB D μ) r;let g:=ramp (tB D μ) (tC D μ) r;let h:=ramp (tC D μ) (tD D μ) r
  have F:f∈Icc 0 1:=ramp_mem ..;have G:g∈Icc 0 1:=ramp_mem ..;have Z:h∈Icc 0 1:=ramp_mem ..
  change 0≤d*(L D μ*f+|R D μ-L D μ| *g+R D μ*h) ∧ _≤d*(L D μ+|R D μ-L D μ|+R D μ)
  exact ⟨mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (add_nonneg (mul_nonneg l F.1) (mul_nonneg (abs_nonneg _) G.1)) (mul_nonneg s Z.1)),
    mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_of_le_one_right l F.2) (mul_le_of_le_one_right (abs_nonneg _) G.2)) (mul_le_of_le_one_right s Z.2)) (Real.sqrt_nonneg _)⟩
theorem rho_variation {D:Charges}(H:D.positive)(ho:D.ordered){k x y:ℝ}(xy:x≤y):
    |rhoLevel D k y-rhoLevel D k x|≤varfun D k y-varfun D k x:=by
  let μ:=price D;let d:=Real.sqrt k;have dp:0≤d:=Real.sqrt_nonneg k
  have p:0<μ:=price_pos H
  have l:0≤L D μ:=by rcases H with ⟨a,b,c,e⟩;unfold L;positivity
  have r:0≤R D μ:=by rcases H with ⟨a,b,c,e⟩;unfold R;positivity
  let f:=fun t=>ramp (tA D μ) (tB D μ) (d*t);let g:=fun t=>ramp (tB D μ) (tC D μ) (d*t);let h:=fun t=>ramp (tC D μ) (tD D μ) (d*t)
  have a:f x≤f y:=ramp_mono _ _ (mul_le_mul_of_nonneg_left xy dp)
  have b:g x≤g y:=ramp_mono _ _ (mul_le_mul_of_nonneg_left xy dp)
  have c:h x≤h y:=ramp_mono _ _ (mul_le_mul_of_nonneg_left xy dp)
  unfold rhoLevel;simp_rw [rho_ramps H ho (price_pos H)]
  change |d*(L D μ*f y+(R D μ-L D μ)*g y-R D μ*h y)-d*(L D μ*f x+(R D μ-L D μ)*g x-R D μ*h x)|≤
    d*(L D μ*f y+|R D μ-L D μ| *g y+R D μ*h y)-d*(L D μ*f x+|R D μ-L D μ| *g x+R D μ*h x)
  have z:R D μ-L D μ≤|R D μ-L D μ|:=le_abs_self _;have zz:=neg_abs_le (R D μ-L D μ)
  rw [abs_le];constructor
  · nlinarith only [mul_nonneg dp (mul_nonneg l (sub_nonneg.mpr a)),mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right zz (sub_nonneg.mpr b)) dp]
  · nlinarith only [mul_nonneg dp (mul_nonneg r (sub_nonneg.mpr c)),mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right z (sub_nonneg.mpr b)) dp]
#print axioms rho_ramps
#print axioms rho_variation
end AdS4CFT3.Twisted.FlavorCertificate
