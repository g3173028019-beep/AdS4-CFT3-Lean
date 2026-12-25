import AdS4CFT3.TwistedABJMActiveQuotientOrbits
/-! Concrete exact original-row attachment for the separately certified
N=2, k=4, τ=1, relative determinant i physical negative nonfixed orbit.
The two ratio equations plus a genuine fourth-root choice imply all
four original regular Bethe equations, not merely a resultant root.
The existence and strict weight sign of the separately supplied
rational interval certificate are NOT claimed as Lean theorems here. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset

def quarterSectorLower (a r s:ℂ):Fin 2→ℂ:=![a,a*(r*s/I)]
def quarterSectorUpper (a r s:ℂ):Fin 2→ℂ:=![a*r,a*s]
def quarterSectorPoint (a r s:ℂ):CoeffPoint 2:=joinTuples (quarterSectorLower a r s) (quarterSectorUpper a r s)

theorem actual_quarter_sector_rank_two_realization (Y:Flavors)(a r s:ℂ)
    (na:a≠0)(nr:r≠0)(ns:s≠0)(W:r≠s∧r*s≠I)
    (R:regular Y r∧regular Y s∧regular Y (I/s)∧regular Y (I/r))
    (A:a^4*(matter Y r*matter Y s)=1)
    (P:r^4*matter Y (I/s)=matter Y s)(Q:s^4*matter Y (I/r)=matter Y r):
    OriginalRegularVacuum 4 1 Y (quarterSectorPoint a r s):=by
  let x:=quarterSectorLower a r s
  let y:=quarterSectorUpper a r s
  have I4:I^4=1:=by rw [show I^4=(I*I)*(I*I) by ring,Complex.I_mul_I];norm_num
  have C:r*s/I≠0:=div_ne_zero (mul_ne_zero nr ns) Complex.I_ne_zero
  have nx0:x 0≠0:=na
  have nx1:x 1≠0:=mul_ne_zero na C
  have ny0:y 0≠0:=mul_ne_zero na nr
  have ny1:y 1≠0:=mul_ne_zero na ns
  have X:x 0≠x 1:=by
    intro h
    change a=a*(r*s/I) at h
    have e:1=r*s/I:=mul_left_cancel₀ na (by rw [mul_one];exact h)
    have f:r*s=I:=(div_eq_iff Complex.I_ne_zero).mp e.symm |>.trans (one_mul I)
    exact W.2 f
  have Z:y 0≠y 1:=by intro h;exact W.1 (mul_left_cancel₀ na h)
  have ix:Function.Injective x:=by
    intro i j h;fin_cases i <;>fin_cases j <;>first|rfl|exact (X h).elim|exact (X h.symm).elim
  have iy:Function.Injective y:=by
    intro i j h;fin_cases i <;>fin_cases j <;>first|rfl|exact (Z h).elim|exact (Z h.symm).elim
  have E00:y 0/x 0=r:=by change a*r/a=r;field_simp [na]
  have E01:y 1/x 0=s:=by change a*s/a=s;field_simp [na]
  have E10:y 0/x 1=I/s:=by change a*r/(a*(r*s/I))=I/s;field_simp [na,nr,ns,Complex.I_ne_zero]
  have E11:y 1/x 1=I/r:=by change a*s/(a*(r*s/I))=I/r;field_simp [na,nr,ns,Complex.I_ne_zero]
  have Reg:configurationRegular Y x y:=by
    refine ⟨?_,?_,?_⟩
    · intro i;fin_cases i <;>assumption
    · intro j;fin_cases j <;>assumption
    · intro i j;fin_cases i <;>fin_cases j
      · change regular Y (y 0/x 0);rw [E00];exact R.1
      · change regular Y (y 1/x 0);rw [E01];exact R.2.1
      · change regular Y (y 0/x 1);rw [E10];exact R.2.2.1
      · change regular Y (y 1/x 1);rw [E11];exact R.2.2.2
  have Sol:solutions 4 1 Y x y:=by
    constructor
    · intro i;fin_cases i
      · change lowRow 4 Y x y 0=1;unfold lowRow;rw [Fin.prod_univ_two,E00,E01];exact A
      · change lowRow 4 Y x y 1=1;unfold lowRow;rw [Fin.prod_univ_two,E10,E11]
        change (a*(r*s/I))^4*(matter Y (I/s)*matter Y (I/r))=1
        rw [mul_pow,div_pow,mul_pow,I4,div_one]
        calc _=a^4*((r^4*matter Y (I/s))*(s^4*matter Y (I/r))):=by ring
             _=_:=by rw [P,Q,mul_comm (matter Y s) (matter Y r)];exact A
    · intro j;fin_cases j
      · change highRow 4 1 Y x y 0=1;unfold highRow;rw [one_mul,Fin.prod_univ_two,E00,E10]
        change (a*r)^4*(matter Y r*matter Y (I/s))=1
        calc _=a^4*(matter Y r*(r^4*matter Y (I/s))):=by ring
             _=_:=by rw [P];exact A
      · change highRow 4 1 Y x y 1=1;unfold highRow;rw [one_mul,Fin.prod_univ_two,E01,E11]
        change (a*s)^4*(matter Y s*matter Y (I/r))=1
        calc _=a^4*(matter Y s*(s^4*matter Y (I/r))):=by ring
             _=_:=by rw [Q,mul_comm (matter Y s) (matter Y r)];exact A
  exact ⟨ix,iy,Reg,Sol⟩

#print axioms actual_quarter_sector_rank_two_realization
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
