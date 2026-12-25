import AdS4CFT3.MellinOddKKIndividualTraceStrips
/-!
# Sharing angular leg contractions within a deep Ward/Mack node

Only new, as-yet-unverified descendant shells need this evaluator.
Instead of rebuilding the eight original rising-factor ladders inside
every multinomial summand, make four small arrays: paired u and w
ladders indexed by a row/column sum and the two individual legs.
Their entries are ordinary kernel-computable integers. The unchanged
factorials give the same integer multinomial, and every level of the
evaluator is proved equal to the original, before it is used on data.
No new model, native evaluation axiom or approximate arithmetic.
-/
namespace AdS4CFT3.MellinOddKKCachedLegContraction
open MellinOddKKIntegerAngular (ladder multinomial term shell isum)
open MellinOddKKIntegerReplay (radial node block)
open MellinOddKKIndividualTraceStrips (strip product)
open MellinOddKKTriangularReplay (addTerms)
open MellinOddKKChargeReadout (head₀ mag₀ moment₀)

def tab {α:Type} (J:ℕ) (f:ℕ→α):Array α:=((List.range (J+1)).map f).toArray

def atTab {α:Type} [Inhabited α] (J:ℕ) (f:ℕ→α) (A:Array α) (x:ℕ):α:=
  if x≤J then A[x]?.getD default else f x

theorem exactRead {α:Type} [Inhabited α] (J:ℕ) (f:ℕ→α) (x:ℕ):
    atTab J f (tab J f) x=f x:=by
  unfold atTab tab
  by_cases h:x≤J
  · simp only [if_pos h,List.getElem?_toArray,List.getElem?_map,List.getElem?_range (by omega:x<J+1),
      Option.map_some,Option.getD_some]
  · rw [if_neg h]

def paired (z:ℤ) (J r x:ℕ):ℤ:=
  ladder z (J-r-x)*ladder z (J-r-((J-2*r)-x))


theorem multi {M a b c e:ℕ} (H:a+b+c+e=M):
    M.factorial/(a.factorial*b.factorial*c.factorial*e.factorial)=multinomial M a b c:=by
  have A:=MellinOddKKIntegerAngular.multinomial_spec H
  have D:0<a.factorial*b.factorial*c.factorial*e.factorial:=by positivity
  rw [←A,Nat.mul_div_cancel _ D]

def shellFast (V:ℤ) (J d m r:ℕ):ℤ:=
  let M:=J-2*r
  let fu:=paired (V-1) J r
  let fw:=paired (2-V-2*(J:ℤ)) J r
  let fv:=ladder (V+2*(d:ℤ)+2*(m:ℤ))
  let fb:=ladder (-2*(m:ℤ))
  let U:=atTab J fu (tab J fu)
  let W:=atTab J fw (tab J fw)
  let Z:=atTab J fv (tab J fv)
  let B:=atTab J fb (tab J fb)
  let F:=atTab J Nat.factorial (tab J Nat.factorial)
  let total:=F M
  isum (fun a=>isum (fun b=>isum (fun c=>
    let e:=M-a-b-c
    ((total/(F a*F b*F c*F e):ℕ):ℤ)*((-1:ℤ)^(a+e)*U (a+b)*W (a+c)*Z a*B b*B c*Z e))
    (min m (M-a-b)+1)) (min m (M-a)+1)) (M+1)

theorem isum_ext (f g:ℕ→ℤ) (n:ℕ) (H:∀x,x<n→f x=g x):isum f n=isum g n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [isum,isum,ih (fun x h=>H x (by omega)),H n (by omega)]

theorem shell_exact (V:ℤ) (J d m r:ℕ):shellFast V J d m r=shell V J d m r:=by
  unfold shellFast shell
  dsimp only
  simp only [exactRead]
  apply isum_ext;intro a ha
  apply isum_ext;intro b hb
  apply isum_ext;intro c hc
  have H:a+b+c+(J-2*r-a-b-c)=J-2*r:=by omega
  rw [multi H]
  unfold term MellinOddKKIntegerAngular.core paired
  rw [show J-r-(a+b)=J-r-a-b by omega,
    show J-r-(J-2*r-(a+b))=J-r-c-(J-2*r-a-b-c) by omega,
    show J-r-(a+c)=J-r-a-c by omega,
    show J-r-(J-2*r-(a+c))=J-r-b-(J-2*r-a-b-c) by omega]
  ring

def nodeFast (V:ℤ) (J d m:ℕ):ℚ:=
  addTerms (fun r=>radial V J d r*((shellFast V J d m r:ℚ)/MellinOddKKIntegerAngular.denom J r))
    (min d (J/2)+1)
theorem node_exact (V:ℤ) (J d m:ℕ):nodeFast V J d m=node V J d m:=by
  simp only [nodeFast,node,shell_exact]

def blockFast (p i J d n:ℕ):ℚ:=
  let V:ℤ:=(p:ℤ)+4+2*i
  let A:ℚ:=(V:ℚ)/2
  let nodes:=((List.range (J+1)).map (nodeFast V J d)).toArray
  let diff (k:ℕ):ℚ:=addTerms (fun m=>(-1:ℚ)^m*(k.choose m:ℚ)*nodes[m]?.getD 0) (k+1)/k.factorial
  head₀ p i J*mag₀ A J d*addTerms (fun k=>diff k*moment₀ (A+d) n k) (J+1)

theorem block_exact (p i J d n:ℕ):blockFast p i J d n=block p i J d n:=by
  have E:nodeFast=node:=funext (fun V=>funext (fun J=>funext (fun d=>funext (node_exact V J d))))
  simp only [blockFast,block,E]

def stripFast (g:ℕ→ℕ→ℚ) (p q l i k n:ℕ):ℚ:=
  addTerms (fun a=>g i (k+a)*blockFast p i (2*(k+a)) (q-i) (2*l)) n

theorem strip_exact (g:ℕ→ℕ→ℚ) (p q l i k n:ℕ):
    stripFast g p q l i k n=strip g p q l i k n:=by
  simp only [stripFast,strip,product,block_exact]

#print axioms shell_exact
#print axioms strip_exact
end AdS4CFT3.MellinOddKKCachedLegContraction
