import AdS4CFT3.TwistedFlavorFourSectorFixture
/-! # Continuous, exact uncharged phase loss, including a regular zero
For N=1,k=4 on the strictly split equal-doublet physical line, all 16
vacua remain regular. From 8 positive and 8 negative weights the genuine
normalized modulus of the signed index is |cos(2a)|. This disproves a
uniform finite-N phase margin or positivity of each summand. It is not
a counterexample at fixed potentials as N tends to infinity. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.FourSector
open Complex Real Finset Abelian
open AdS4CFT3.RankOneBF

def absoluteFibre (Y:Four)(r:ℂ):ℝ:=∑x∈lifts 4 Y r,‖residue 4 Y x (x*r)‖
def allAbsolute (Y:Four):ℝ:=∑j∈range 4,absoluteFibre Y (unitRoot 4^j)
def activeCount (Y:Four):ℕ:=∑j∈range 4,if reg Y (unitRoot 4^j) then (lifts 4 Y (unitRoot 4^j)).card else 0

private theorem roots_four (j:ℕ):(unitRoot 4^j)^4=1:=by
  rw [←pow_mul,Nat.mul_comm j 4,pow_mul,unit_four];norm_num [Complex.I_sq]

theorem sixteen_active {a:ℝ}(lo:0<a)(hi:a<Real.pi/2):activeCount (ys a)=16:=by
  unfold activeCount
  calc _=∑_j∈range 4,4:=by
         apply sum_congr rfl;intro j _;rw [if_pos (regular_four_roots lo hi (roots_four j)).1]
         exact (complete_blocks lo hi (roots_four j)).1
       _=_:=by decide

theorem individual_pairs (a:ℝ):
    sectorWeight a 1=1024*((Real.cos a:ℝ):ℂ)^2 ∧
    sectorWeight a I= -1024*((Real.sin a:ℝ):ℂ)^2 ∧
    sectorWeight a (-1)=1024*((Real.cos a:ℝ):ℂ)^2 ∧
    sectorWeight a (-I)= -1024*((Real.sin a:ℝ):ℂ)^2:=by
  have c {z:ℂ}(h:z^2=1):sectorWeight a z=1024*((Real.cos a:ℝ):ℂ)^2:=
    (sector_sign_table (a:=a) (by rw [show 4=2*2 by decide,pow_mul,h,one_pow])).1 h
  have s {z:ℂ}(h:z^2= -1):sectorWeight a z= -1024*((Real.sin a:ℝ):ℂ)^2:=
    (sector_sign_table (a:=a) (by rw [show 4=2*2 by decide,pow_mul,h];norm_num)).2 h
  exact ⟨c (by norm_num),s Complex.I_sq,c (by norm_num),s (by rw [neg_sq,I_sq])⟩

private theorem modes {R:Type*}[AddCommMonoid R](f:ℂ→R):
    (∑j∈range 4,f (unitRoot 4^j))=f 1+f I+f (-1)+f (-I):=by
  rw [unit_four];norm_num [sum_range_succ,Complex.I_sq,show (I:ℂ)^3= -I by rw [pow_succ,I_sq];ring]

theorem uncharged_signed_and_absolute {a:ℝ}(lo:0<a)(hi:a<Real.pi/2):
    fullOdd 4 1 (ys a)=(8192:ℂ)*(Real.cos (2*a):ℝ) ∧ allAbsolute (ys a)=8192:=by
  obtain ⟨p,s,m,t⟩:=individual_pairs a
  have row(j:ℕ):fibre 4 1 (ys a) (unitRoot 4^j)=4*sectorWeight a (unitRoot 4^j):=(complete_blocks lo hi (roots_four j)).2.1
  have absrow(j:ℕ):absoluteFibre (ys a) (unitRoot 4^j)=4*‖sectorWeight a (unitRoot 4^j)‖:=(complete_blocks lo hi (roots_four j)).2.2
  constructor
  · unfold fullOdd;simp_rw [row];rw [modes (fun r=>4*sectorWeight a r),p,s,m,t,Real.cos_two_mul']
    push_cast;ring
  · unfold allAbsolute;simp_rw [absrow];rw [modes (fun r=>4*‖sectorWeight a r‖),p,s,m,t]
    have P:‖(1024:ℂ)*((Real.cos a:ℝ):ℂ)^2‖=1024*(Real.cos a)^2:=by
      rw [←Complex.ofReal_pow,show (1024:ℂ)=((1024:ℝ):ℂ) by norm_num,←Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have S:‖(-1024:ℂ)*((Real.sin a:ℝ):ℂ)^2‖=1024*(Real.sin a)^2:=by
      rw [neg_mul,norm_neg,←Complex.ofReal_pow,show (1024:ℂ)=((1024:ℝ):ℂ) by norm_num,←Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    rw [P,S];linear_combination 8192*Real.cos_sq_add_sin_sq a

theorem exact_uncharged_retention {a:ℝ}(lo:0<a)(hi:a<Real.pi/2):
    ‖fullOdd 4 1 (ys a)‖/allAbsolute (ys a)=|Real.cos (2*a)|:=by
  rw [(uncharged_signed_and_absolute lo hi).1,(uncharged_signed_and_absolute lo hi).2,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  norm_num

theorem complete_regular_zero :
    activeCount (ys (Real.pi/4))=16 ∧ fullOdd 4 1 (ys (Real.pi/4))=0 ∧ allAbsolute (ys (Real.pi/4))=8192:=by
  have lo:0<Real.pi/4:=by positivity
  have hi:Real.pi/4<Real.pi/2:=by linarith only [Real.pi_pos]
  obtain ⟨s,a⟩:=uncharged_signed_and_absolute lo hi
  rw [show 2*(Real.pi/4)=Real.pi/2 by ring,Real.cos_pi_div_two] at s
  exact ⟨sixteen_active lo hi,by simpa using s,a⟩

theorem positive_sector_not_largest {a:ℝ}(lo:Real.pi/4<a)(hi:a<Real.pi/2):
    ‖sectorWeight a 1‖<‖sectorWeight a I‖:=by
  obtain ⟨p,s,_,_⟩:=individual_pairs a
  have cosine:=Real.cos_neg_of_pi_div_two_lt_of_lt (show Real.pi/2<2*a by linarith only [lo])
    (show 2*a<Real.pi+Real.pi/2 by linarith only [hi,Real.pi_pos])
  rw [Real.cos_two_mul'] at cosine
  rw [p,s,neg_mul,norm_neg,norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  exact mul_lt_mul_of_pos_left (by linarith only [cosine]) (by norm_num)

#print axioms uncharged_signed_and_absolute
#print axioms complete_regular_zero
#print axioms positive_sector_not_largest
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.FourSector
