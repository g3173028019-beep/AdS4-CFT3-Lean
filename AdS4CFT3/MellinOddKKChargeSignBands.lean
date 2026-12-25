import AdS4CFT3.MellinOddKKThreeChannelDeterminant
/-!
# The three-channel mixing invariant changes sign twice on the KK tower

For physical odd p=2b+3, the normalized determinant is positive for
3≤p≤31, negative for 33≤p≤647, and positive again from p=649.
Consequently the weighted 3×3 block is nonsingular at *every* allowed
charge, but it is not totally positive throughout that tower.
Three change-of-coordinate certificates prove the whole result. They
do not enumerate the infinitely many charges, nor the 308 internal ones.
-/
namespace AdS4CFT3.MellinOddKKChargeSignBands
open MellinOddKKFourthTriangle (table)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKThreeChannelDeterminant (det diag discriminant horner coeff num den den_pos resolved)
set_option maxHeartbeats 4000000

/-- Homogeneous Horner basis; all terms have the same total degree. -/
def hom:List ℤ→ℚ→ℚ→ℚ
  | [],_,_=>0
  | a::s,u,v=>(a:ℚ)*v^s.length+u*hom s u v

def low:List ℤ:=[134944191542160,9916779916812240,326853650917793760,6385585750610953696,82280483573291775280,735629622945963415408,4669616984566190224704,21142670058450409282368,67479094439920587697392,147131491827710545435056,206060053089283915783392,163909203340875672027360,54622146165658987608144,283275704264317324560]
def mid:List ℤ:=[1830584731212539292375,1686988646885282922625500,271340671198711751643974625,21304579563281053174850988750,1022696026184037144800679958125,32967269953148079950108652131625,746316067640188386560285679358500,12085474039149145300440815529214875,139863160010314946011177075663749375,1133012535124587458985607721239417500,6116780959492935791561964021548658000,19802582720770771895137728034631114250,29124831279945855608808141995688946500,31060256377884340102618710696570000]
def high:List ℤ:=[16513273376036687033139504046883985,48453559297964736375898494321726825,887458136127183780517556922366965,7466553822149643953168141329409,38092622751681078671445716987,131204893142414330753367784,321389870130109685581186,574057835679313642561,753337485577181170,720856120042843,490501029079,225282650,62708,8]

theorem low_cert (p:ℚ):32^13*num p=hom low p (32-p):=by
  norm_num [low,num,coeff,horner,hom];ring

theorem middle_cert (p:ℚ): -(615^13)*num p=hom mid (p-33) (648-p):=by
  norm_num [mid,num,coeff,horner,hom];ring

theorem high_cert (p:ℚ):num p=horner high (p-649):=by
  norm_num [high,num,coeff,horner];ring

theorem low_sign {p:ℚ} (pp:1<p) (lo:p≤31):0<num p:=by
  have pos:0<p:=zero_lt_one.trans pp
  have p32:0<32-p:=by linarith
  have h:0<hom low p (32-p):=by norm_num [hom,low];positivity
  rw [←low_cert] at h;linarith

theorem middle_sign {p:ℚ} (lo:33≤p) (hi:p≤647):num p<0:=by
  have p33:0≤p-33:=sub_nonneg.mpr lo
  have p648:0<648-p:=by linarith
  have h:0<hom mid (p-33) (648-p):=by norm_num [hom,mid];positivity
  rw [←middle_cert] at h;linarith

theorem high_sign {p:ℚ} (lo:649≤p):0<num p:=by
  have z:0≤p-649:=sub_nonneg.mpr lo
  rw [high_cert];norm_num [horner,high];positivity

theorem physical_regions (b:ℕ):
    (b≤14→0<discriminant (table (oddCharge b))) ∧
    (15≤b→b≤322→discriminant (table (oddCharge b))<0) ∧
    (323≤b→0<discriminant (table (oddCharge b))) := by
  have reg:1<oddCharge b:=by unfold oddCharge;linarith [Nat.cast_nonneg (α:=ℚ) b]
  have d:=den_pos (zero_lt_one.trans reg)
  rw [resolved reg]
  refine ⟨fun h=>?_,fun l u=>?_,fun h=>?_⟩
  · have s:=low_sign reg (by unfold oddCharge;exact_mod_cast (show 2*b+3≤31 by omega))
    positivity
  · have s:=middle_sign (p:=oddCharge b) (by unfold oddCharge;exact_mod_cast (show 33≤2*b+3 by omega))
      (by unfold oddCharge;exact_mod_cast (show 2*b+3≤647 by omega))
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) s) d
  · have s:=high_sign (p:=oddCharge b) (by unfold oddCharge;exact_mod_cast (show 649≤2*b+3 by omega))
    positivity

theorem nonsingular (b:ℕ):det (table (oddCharge b))≠0 := by
  obtain ⟨l,m,h⟩:=physical_regions b
  have nz:discriminant (table (oddCharge b))≠0:=by
    rcases le_or_gt b 14 with a|a
    · exact (l a).ne'
    rcases le_or_gt b 322 with c|c
    · exact (m (by omega) c).ne
    · exact (h (by omega)).ne'
  intro hz;apply nz;unfold discriminant;rw [hz,zero_div]

#print axioms physical_regions
#print axioms nonsingular
end AdS4CFT3.MellinOddKKChargeSignBands
