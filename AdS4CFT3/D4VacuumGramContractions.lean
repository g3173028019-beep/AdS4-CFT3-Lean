import AdS4CFT3.D4VacuumFlavorMetric

/-! # Bilinear contractions of the exact two-color matter variation

The scalar Hessian can be computed before choosing conjugate fields.
Each summand of the linearized bracket is a covector times a
decomposable two-form. Their contractions reduce to two-by-two Gram
minors. The first and second slots below are independent vectors,
not presumed real; Hermitian specialization is a later theorem. -/
noncomputable section
namespace AdS4CFT3.D4VacuumGramContractions
open D4CollectiveSupercurrentColor (F)
open D4CollectiveCSDiagonalVacua (V)
open D4VacuumPairKernel (wedge Out)
open D4VacuumFlavorMetric (dot tri trF Alt dot_sym tri_sym dot_add dot_sub dot_scale tri_add tri_sub tri_scale)
abbrev Two := F→F→ℂ
def rect (r x y : V) : Out := fun k i j=>r k*wedge x y i j
def pack (A B a b u w : V) : Out := rect B u b + rect A a u + rect w a b
def two (p q : Two) := ∑ i,∑ j,p i j*q i j

theorem dot_add_left (a b c : V) : dot (a+b) c=dot a c+dot b c := by
  rw [dot_sym _ c,dot_add,dot_sym c a,dot_sym c b]
theorem dot_sub_left (a b c : V) : dot (a-b) c=dot a c-dot b c := by
  rw [dot_sym _ c,dot_sub,dot_sym c a,dot_sym c b]
theorem dot_scale_left (r : ℂ) (a b : V) : dot (r • a) b=r*dot a b := by
  rw [dot_sym _ b,dot_scale,dot_sym b a]
theorem tri_add_left (a b c : Out) : tri (a+b) c=tri a c+tri b c := by
  rw [tri_sym _ c,tri_add,tri_sym c a,tri_sym c b]
theorem tri_sub_left (a b c : Out) : tri (a-b) c=tri a c-tri b c := by
  rw [tri_sym _ c,tri_sub,tri_sym c a,tri_sym c b]
theorem tri_scale_left (r : ℂ) (a b : Out) : tri (r • a) b=r*tri a b := by
  rw [tri_sym _ b,tri_scale,tri_sym b a]

def dyad (x y : V) : Two := fun i j=>x i*y j

theorem separate (x y p q : V) : two (dyad x y) (dyad p q)=dot x p*dot y q := by
  simp only [two,dyad,dot]
  rw [Finset.sum_mul];simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _;ring

theorem two_sub_left (x y z : Two) : two (x-y) z=two x z-two y z := by
  simp [two,sub_mul,Finset.sum_sub_distrib]
theorem two_sub_right (x y z : Two) : two x (y-z)=two x y-two x z := by
  simp [two,mul_sub,Finset.sum_sub_distrib]
theorem wedge_dyads (x y : V) : wedge x y=dyad x y-dyad y x := by
  funext i j;change x i*y j-x j*y i=x i*y j-y i*x j;ring

theorem two_wedges (x y p q : V) :
    two (wedge x y) (wedge p q)=2*(dot x p*dot y q-dot x q*dot y p) := by
  simp only [wedge_dyads,two_sub_left,two_sub_right,separate];ring

theorem rect_metric (r x y s p q : V) :
    tri (rect r x y) (rect s p q)=
      2*dot r s*(dot x p*dot y q-dot x q*dot y p) := by
  calc
    _ = dot r s*two (wedge x y) (wedge p q):=by
      simp only [tri,rect,two,dot]
      rw [Finset.sum_mul];simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl;intro k _
      apply Finset.sum_congr rfl;intro i _
      apply Finset.sum_congr rfl;intro j _;ring
    _ = _:=by rw [two_wedges];ring

theorem tr_rect (r x y : V) : trF (rect r x y)=(dot r x) • y-(dot r y) • x := by
  funext j
  simp only [trF,rect,wedge,dot,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro i _;ring

theorem tr_add (A B : Out) : trF (A+B)=trF A+trF B := by
  funext i;simp [trF,Finset.sum_add_distrib]

theorem tr_pack (A B a b u w : V) :
    trF (pack A B a b u w)=
      (dot A a-dot B b) • u+(dot B u+dot w a) • b-(dot A u+dot w b) • a := by
  simp only [pack,tr_add,tr_rect]
  funext i;simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul];ring

theorem rect_alt (r x y : V) : Alt (rect r x y) := by intro k i j;simp only [rect,wedge];ring
theorem pack_alt (A B a b u w : V) : Alt (pack A B a b u w) := by
  intro k i j
  simp only [pack,Pi.add_apply,rect_alt B u b k i j,rect_alt A a u k i j,rect_alt w a b k i j];ring

theorem star_rect (r x y : V) : star (rect r x y)=rect (star r) (star x) (star y) := by
  funext k i j;simp [rect,wedge]
theorem star_pack (A B a b u w : V) :
    star (pack A B a b u w)=pack (star A) (star B) (star a) (star b) (star u) (star w) := by
  simp only [pack,star_add,star_rect]

end AdS4CFT3.D4VacuumGramContractions
#print axioms AdS4CFT3.D4VacuumGramContractions.rect_metric
