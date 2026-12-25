import AdS4CFT3.D4GoldstinoFrame
/-! Matching all four spatial gravitino matrices to the independent jets
of the bottom-mode fields. The bundle uses conjugate polynomial profiles;
the oriented top exterior coefficient has one additional fixed minus sign. -/
noncomputable section
namespace AdS4CFT3.D4GoldstinoCliffordMatch
open D4FermionClifford D4GoldstinoFrame D4GoldstinoConnection
abbrev Triple:=ℂ × ℂ × ℂ
def low (k:ℂ) (e:Bool) (t:Triple):Spin:=
 star t.1 • basis k true e 0+(k*star t.2.1) • basis k true e 1+(k*star t.2.2) • basis k true e 2
def high (k:ℂ) (e:Bool) (t:Triple):Spin:=
 (k*star t.1) • basis k false e 1+(k*star t.2.1) • basis k false e 2-star t.2.2 • basis k false e 3
def lowJet (t:Triple):Fin 4→Triple:=![(-t.2.1,t.1,0),(-Complex.I*t.2.1,-Complex.I*t.1,0),
                                          (-t.2.2,0,t.1),(-Complex.I*t.2.2,0,-Complex.I*t.1)]
def highJet (t:Triple):Fin 4→Triple:=![(0,-t.2.2,t.2.1),(0,-Complex.I*t.2.2,-Complex.I*t.2.1),
                                          (t.2.2,0,-t.1),(Complex.I*t.2.2,0,Complex.I*t.1)]
theorem low_matrix (k:ℂ) (hk:k^2=1) (e:Bool) (t:Triple) (i:Fin 4):
 transport i (low k e t)=low k e (lowJet t i):=by
 rcases t with ⟨c,x,y⟩
 unfold low;simp only [map_add,map_smul,equation k hk true e i 0 (by decide),equation k hk true e i 1 (by decide),equation k hk true e i 2 (by decide)]
 rcases (sq_eq_one_iff).mp hk with rfl | rfl <;> fin_cases i <;>
   norm_num [lowJet,colM,unitPhase,Complex.star_def,Complex.conj_I,smul_smul,neg_smul,smul_neg]
 all_goals module
theorem high_matrix (k:ℂ) (hk:k^2=1) (e:Bool) (t:Triple) (i:Fin 4):
 transport i (high k e t)=high k e (highJet t i):=by
 rcases t with ⟨x,y,g⟩
 unfold high;simp only [map_add,map_sub,map_smul,equation k hk false e i 1 (by decide),equation k hk false e i 2 (by decide),equation k hk false e i 3 (by decide)]
 rcases (sq_eq_one_iff).mp hk with rfl | rfl <;> fin_cases i <;>
   norm_num [highJet,colM,unitPhase,Complex.star_def,Complex.conj_I,smul_smul,neg_smul,smul_neg]
 all_goals module
end AdS4CFT3.D4GoldstinoCliffordMatch
#print axioms AdS4CFT3.D4GoldstinoCliffordMatch.low_matrix
#print axioms AdS4CFT3.D4GoldstinoCliffordMatch.high_matrix
