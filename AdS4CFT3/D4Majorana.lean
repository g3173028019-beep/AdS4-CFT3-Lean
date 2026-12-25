import AdS4CFT3.D4FermionSymbol
/-! Actual anti-linear Majorana involution on the 32-component complex
IIA spinor, its descent through kappa gauge, and particle/hole conjugacy
of both the RR and differential parts. Counting positive complex modes
of the real fermion does not mean doubling them. -/
noncomputable section
namespace AdS4CFT3.D4Majorana
open D4FermionClifford D4FermionSymbol D4FermionRR
def barRow (m:Row):Row:={m with p:= -m.p}
theorem phasebar (p:Fin 4):star (unitPhase p)=unitPhase (-p):=by
 fin_cases p <;> norm_num [unitPhase,Complex.star_def,Complex.conj_I]
theorem neg_sig (s t:BitVec 5): -sig s t=sig s t:=by
 unfold sig;rw [←Finset.sum_neg_distrib];apply Finset.sum_congr rfl;intro i _;split <;> decide
def conjugate:Spin→ₛₗ[starRingEnd ℂ]Spin where
 toFun v:=fun s=>star (v s)
 map_add' v w:=by funext s;simp
 map_smul' c v:=by funext s;simp [smul_eq_mul,mul_comm]
theorem conjugate_row (m:Row) (v:Spin):conjugate (act m v)=act (barRow m) (conjugate v):=by
 funext s;change star (unitPhase (phaseAt m s)*v (atState m s))=unitPhase (-m.p+sig m.z (bits s))*star (v (atState m s))
 rw [star_mul,phasebar,phaseAt,neg_add,neg_sig,mul_comm]
/-- Product of exactly the imaginary gamma axes. Its barred Clifford action
commutes with all ten gammas, and the induced conjugation squares to +1. -/
def B:=word [0,1,3,5,7,9]
def J:Spin→ₛₗ[starRingEnd ℂ]Spin:=(act B).comp conjugate
theorem tables:
 (∀ a,comp B (barRow (gam a))=comp (gam a) B) ∧
 (comp B (barRow B)=one) ∧ (comp B (barRow kap)=comp kap B) ∧
 (∀ j, comp B (barRow (col j))=comp (col j) B) ∧
 (∀ j,comp B (barRow (X j))=comp (X j) B ∧ comp B (barRow (Y j))=comp (Y j) B) := by decide
theorem commute (m:Row) (h:comp B (barRow m)=comp m B) (v:Spin):J (act m v)=act m (J v):=by
 change act B (conjugate (act m v))=act m (act B (conjugate v))
 rw [conjugate_row,←Module.End.mul_apply,←act_comp,h,act_comp,Module.End.mul_apply]
theorem involutive (v:Spin):J (J v)=v:=by
 change act B (conjugate (act B (conjugate v)))=v
 rw [conjugate_row,←Module.End.mul_apply,←act_comp,tables.2.1,act_one,Module.End.one_apply]
 funext s;change star (star (v s))=_;simp
theorem kappa_real (v:Spin) (h:act kap v=v):act kap (J v)=J v:=by rw [←commute kap tables.2.2.1,h]
theorem occ_complement : ∀ s,∀ j:Fin 3, ((bits (atState B s)).getLsbD (j.val+2))= !((bits s).getLsbD (j.val+2)) := by decide
private theorem two:(starRingEnd ℂ) (2:ℂ)=2:=map_ofNat _ _
private theorem three:(starRingEnd ℂ) (3:ℂ)=3:=map_ofNat _ _
theorem mass_real (v:Spin):J (mass v)=mass (J v):=by
 rw [rr_contract];simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.add_apply,map_sub,map_smulₛₗ,map_add]
 simp only [commute _ (tables.2.2.2.1 _)];norm_num [Complex.star_def,two,three,one_div]
theorem rr_reversal (v:Spin):J (ham v)= -ham (J v):=by
 simp only [ham,LinearMap.smul_apply,Module.End.mul_apply,map_smulₛₗ,commute _ (tables.1 0),mass_real]
 norm_num [Complex.star_def,Complex.conj_I,←neg_smul,two,neg_div]
theorem exchanges (j:Fin 2) (v:Spin):
  J (E true j v)=E false j (J v) ∧ J (E false j v)=E true j (J v):=by
 rw [matrix_C,matrix_A]
 simp only [LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,map_add,map_sub,map_smulₛₗ,
   commute _ (tables.2.2.2.2 j).1,commute _ (tables.2.2.2.2 j).2]
 norm_num [Complex.star_def,Complex.conj_I,neg_smul,sub_neg_eq_add,sub_eq_add_neg,two]
theorem kinetic_reversal (j:Fin 2) (dz db:Spin):
 J (E true j db-E false j dz)= -(E true j (J dz)-E false j (J db)):=by
 rw [map_sub,(exchanges j db).1,(exchanges j dz).2,neg_sub]
end AdS4CFT3.D4Majorana
#print axioms AdS4CFT3.D4Majorana.involutive
#print axioms AdS4CFT3.D4Majorana.rr_reversal
#print axioms AdS4CFT3.D4Majorana.kinetic_reversal
