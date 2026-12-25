import AdS4CFT3.MellinProtectedTower
/-! # Distinct mixed one-loop cuts for odd semishort and unprotected data
Input: the explicit resummed crossed discontinuities of k=2 ABJM, ACR
(arXiv:2107.10274), auxiliary data DDRR40120, DDRR40200 and DDRR40040Anom.
The last is the z³ log z slice, not the z slice used for semishorts.
We keep the rational shape positive; physical prefactors and signs are
reinstated in each channel's inversion theorem. -/
namespace AdS4CFT3.MellinCrossedChannels
open Real MeasureTheory Set Finset MellinInversionZeta MellinInversionTower
open MellinInversionCrossed (zz)
noncomputable section
def shape (k:ℕ)(p q:ℝ→ℝ)(z:ℝ):=(p (1-z)*sqrt z+9*q (1-z)*sqrt (1-z)*arcsin (sqrt (1-z)))/(z^k*sqrt z)
theorem coordinates (k:ℕ)(p q:ℝ→ℝ){x:ℝ}(hx:0<x):
    shape k p q (zz x)=(p (x/(1+x))*(1+x)^k)+9*(q (x/(1+x))*(1+x)^k)*x*MellinInversionFubini.theta x:=by
  have b:0<1+x:=by positivity
  have hs:=sqrt_pos.mpr hx;have hb:=sqrt_pos.mpr b
  have c:1-zz x=x/(1+x):=by unfold zz;field_simp;ring
  have yh:sqrt (zz x)=1/sqrt (1+x):=by rw [zz,sqrt_div (by norm_num:0≤(1:ℝ)),sqrt_one]
  have wh:sqrt (1-zz x)=sqrt x/sqrt (1+x):=by rw [c,sqrt_div hx.le]
  have da:arcsin (sqrt (1-zz x))=arctan (sqrt x):=by rw [arctan_eq_arcsin,wh,sq_sqrt hx.le]
  unfold shape;rw [da,wh,yh,c,zz,div_pow,one_pow]
  unfold MellinInversionFubini.theta
  generalize p (x/(1+x))=r;generalize q (x/(1+x))=s
  have sq:=sq_sqrt hx.le;generalize ey:sqrt x=y at sq hs ⊢
  field_simp [hs.ne',hb.ne'];rw [←sq];ring
def p₁ (w:ℝ):=770+w*(127365+w*(1551949+w*(3675415+4*w*(491877+43442*w))))
def q₁ (w:ℝ):=1155+w*(45325+w*(269899+4*w*(95199+2*w*(16127+848*w))))
def p₂ (w:ℝ):=700+w*(122115+w*(1576638+w*(4690090+w*(4981317+16*w*(123354+10561*w)))))
def q₂ (w:ℝ):=5*(217+w*(8848+w*(58198+w*(115463+2*w*(45431+4*w*(3173+166*w))))))
def p₃ (w:ℝ):=4480+w*(1849575+w*(46479615+w*(231386981+6*w*(50899091+4*w*(4404625+273622*w)))))
def q₃ (w:ℝ):=11025+w*(915075+w*(10760841+32*w*(993816+w*(856607+4*w*(49559+1907*w)))))
def a₁ (i:Fin 6):ℚ:=![770,131215,2069109,9103152,14487495,7496775] i
def b₁ (i:Fin 6):ℚ:=![1155,51100,462749,1473993,1887380,832975] i
def a₂ (i:Fin 7):ℚ:=![700,126315,2197713,12231792,29743065,32927895,13513500] i
def b₂ (i:Fin 7):ℚ:=![1085,50750,528465,2205375,4390870,4159155,1501500] i
def a₃ (i:Fin 7):ℚ:=![4480,1876455,55794690,435890791,1296996129,1605854250,697393125] i
def b₃ (i:Fin 7):ℚ:=![11025,981225,15501591,84216726,196698931,204257625,77488125] i
def oddCut:=shape 5 p₁ q₁
def evenCut:=shape 6 p₂ q₂
def logCut:=shape 6 p₃ q₃
theorem odd {x:ℝ}(hx:0<x):oddCut (zz x)=cut a₁ b₁ x:=by
  unfold oddCut;rw [coordinates _ _ _ hx];unfold cut;congr 1
  · norm_num [p₁,a₁,Fin.sum_univ_succ];field_simp;ring
  · congr 2;congr 1;norm_num [q₁,b₁,Fin.sum_univ_succ];field_simp;ring
theorem even {x:ℝ}(hx:0<x):evenCut (zz x)=cut a₂ b₂ x:=by
  unfold evenCut;rw [coordinates _ _ _ hx];unfold cut;congr 1
  · norm_num [p₂,a₂,Fin.sum_univ_succ];field_simp;ring
  · congr 2;congr 1;norm_num [q₂,b₂,Fin.sum_univ_succ];field_simp;ring
theorem anomalous {x:ℝ}(hx:0<x):logCut (zz x)=cut a₃ b₃ x:=by
  unfold logCut;rw [coordinates _ _ _ hx];unfold cut;congr 1
  · norm_num [p₃,a₃,Fin.sum_univ_succ];field_simp;ring
  · congr 2;congr 1;norm_num [q₃,b₃,Fin.sum_univ_succ];field_simp;ring
#print axioms anomalous
end
end AdS4CFT3.MellinCrossedChannels
