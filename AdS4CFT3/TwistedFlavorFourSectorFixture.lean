import AdS4CFT3.TwistedFlavorPhysicalAntiEdges
/-! # Four genuinely inequivalent ratio sectors at rank one and level four
On the physical equal-doublet split line the complete uncharged
genus-three index is known. Here we keep every individual weight with
its sign, its center multiplicity, and its absolute value. The resulting
absolute measure and phase retention are *not* the uncharged signed
index already computed in the archive. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.FourSector
open Complex Finset Real Abelian
open AdS4CFT3.RankOneBF

def u (a:ℝ):ℂ:= -(Real.sin a:ℝ)+I*(Real.cos a:ℝ)
def v (a:ℝ):ℂ:= (Real.sin a:ℝ)+I*(Real.cos a:ℝ)
def ys (a:ℝ):Four:=![u a,v a,u a,v a]
def ds (a:ℝ):Fin 4→ℝ:=![Real.pi/2+a,Real.pi/2-a,Real.pi/2+a,Real.pi/2-a]

theorem physical_slice (a:ℝ):expFour (ds a)=ys a ∧ (∑j,ds a j)=2*Real.pi:=by
  have E (q:ℝ):Complex.exp ((q:ℂ)*I)=(Real.cos q:ℂ)+(Real.sin q:ℂ)*I:=by
    rw [Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
  constructor
  · funext j;fin_cases j <;>rw [expFour,E] <;>
      simp [ds,ys,u,v,Real.cos_add,Real.sin_add,Real.cos_sub,Real.sin_sub] <;>ring
  · simp [Fin.sum_univ_four,ds];ring

theorem chemical_unit (a:ℝ):u a*v a= -1 ∧ u a+v a=2*I*(Real.cos a:ℝ):=by
  have h:((Real.sin a:ℝ):ℂ)^2+((Real.cos a:ℝ):ℂ)^2=1:=by exact_mod_cast Real.sin_sq_add_cos_sq a
  unfold u v;constructor
  · linear_combination (norm:=(ring_nf <;>simp [Complex.I_sq] <;>ring)) -h
  · ring

theorem phase (a:ℝ):PhysicalPhase (ys a):=(physical_slice a).1 ▸ physical_unit_simplex (ds a) (physical_slice a).2
theorem y_ne (a:ℝ)(j:Fin 4):ys a j≠0:=phase_nz (phase a) j
theorem positive_simplex {a:ℝ}(lo:0<a)(hi:a<Real.pi/2):∀j,0<ds a j:=by
  intro j;fin_cases j <;>simp [ds] <;>linarith only [lo,hi,Real.pi_pos]

theorem quartic (a:ℝ)(r:ℂ):
    (flavourPoly (ys a)).eval r= -(r^2-1)^2-4*((Real.cos a:ℝ):ℂ)^2*r^2:=by
  obtain ⟨uv,s⟩:=chemical_unit a
  have den:denom (ys a) r=r^2-(u a+v a)*r+u a*v a:=by simp [denom,ys];ring
  have num:numer (ys a) r=1-(u a+v a)*r+u a*v a*r^2:=by simp [numer,ys];ring
  rw [eval_poly,den,num,uv,s];ring_nf;rw [I_sq];ring

def sectorWeight (a:ℝ)(r:ℂ):ℂ:= -(4:ℂ)^4*((flavourPoly (ys a)).eval r/r^2)
theorem genuine_sector {a:ℝ}{r x:ℂ}(xn:x≠0)(rn:r≠0):
    residue 4 (ys a) x (x*r)=sectorWeight a r:=residue_ratio xn rn 4 _

theorem individual_weight (a:ℝ){r:ℂ}(four:r^4=1):
    sectorWeight a r=256*(4*((Real.cos a:ℝ):ℂ)^2+2*r^2-2):=by
  have n:r≠0:=by intro e;rw [e] at four;norm_num at four
  unfold sectorWeight;rw [quartic];field_simp [n];linear_combination -256*four

theorem plus_or_minus {r:ℂ}(q:r^4=1):r^2=1 ∨ r^2= -1:=by
  have e:(r^2-1)*(r^2+1)=0:=by linear_combination q
  exact (mul_eq_zero.mp e).imp sub_eq_zero.mp (fun t=>by linear_combination t)

theorem sector_sign_table {a:ℝ}{r:ℂ}(q:r^4=1):
    (r^2=1 → sectorWeight a r=1024*((Real.cos a:ℝ):ℂ)^2) ∧
    (r^2= -1 → sectorWeight a r= -1024*((Real.sin a:ℝ):ℂ)^2):=by
  rw [individual_weight a q];constructor
  · intro e;rw [e];ring
  · intro e;rw [e];have h:((Real.sin a:ℝ):ℂ)^2+((Real.cos a:ℝ):ℂ)^2=1:=by exact_mod_cast Real.sin_sq_add_cos_sq a
    linear_combination 1024*h

theorem regular_four_roots {a:ℝ}(lo:0<a)(hi:a<Real.pi/2){r:ℂ}(four:r^4=1):
    reg (ys a) r ∧ sectorWeight a r≠0:=by
  have c:Real.cos a≠0:=(Real.cos_pos_of_mem_Ioo ⟨by linarith only [lo,Real.pi_pos],hi⟩).ne'
  have s:Real.sin a≠0:=(Real.sin_pos_of_pos_of_lt_pi lo (by linarith only [hi,Real.pi_pos])).ne'
  have w:sectorWeight a r≠0:=by
    rcases plus_or_minus four with e|e
    · rw [(sector_sign_table four).1 e];exact mul_ne_zero (by norm_num) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr c))
    · rw [(sector_sign_table four).2 e];exact mul_ne_zero (by norm_num) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr s))
  refine ⟨?_,w⟩
  have poly:(flavourPoly (ys a)).eval r≠0:=by intro z;apply w;simp [sectorWeight,z]
  rw [eval_poly] at poly
  exact ⟨right_ne_zero_of_mul poly,left_ne_zero_of_mul poly⟩

theorem unit_four:unitRoot 4=I:=by
  unfold unitRoot;norm_num only [Nat.cast_ofNat]
  rw [show 2*(Real.pi:ℂ)*I/4=((Real.pi:ℂ)/2)*I by ring,Complex.exp_pi_div_two_mul_I]

theorem complete_blocks {a:ℝ}(lo:0<a)(hi:a<Real.pi/2){r:ℂ}(four:r^4=1):
    (lifts 4 (ys a) r).card=4 ∧ fibre 4 1 (ys a) r=4*sectorWeight a r ∧
    (∑x∈lifts 4 (ys a) r,‖residue 4 (ys a) x (x*r)‖)=4*‖sectorWeight a r‖:=by
  obtain ⟨R,_⟩:=regular_four_roots lo hi four
  have rn:r≠0:=by intro e;rw [e] at four;norm_num at four
  have C: (lifts 4 (ys a) r).card=4:=lifts_number (by decide) (y_ne a) R
  have h(x:ℂ)(hx:x∈lifts 4 (ys a) r):residue 4 (ys a) x (x*r)=sectorWeight a r:=
    genuine_sector ((lift_equation (by decide) (y_ne a) R four).mp hx).1 rn
  refine ⟨C,?_,?_⟩
  · unfold fibre;rw [if_pos R];simp only [pow_one]
    calc _=∑_x∈lifts 4 (ys a) r,sectorWeight a r:=sum_congr rfl (fun x hx=>h x hx)
         _=_:=by simp [C,nsmul_eq_mul]
  · calc _=∑_x∈lifts 4 (ys a) r,‖sectorWeight a r‖:=sum_congr rfl (fun x hx=>congrArg norm (h x hx))
         _=_:=by simp [C,nsmul_eq_mul]

#print axioms physical_slice
#print axioms sector_sign_table
#print axioms complete_blocks
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.FourSector
