(*         (Part D, FG (C),           ): the gzhead transfer of DeflInst6x's SAFE predicates, part 3: FB6 itself
   (fb_safe, BINV, cty, tfb_keeps, FBS). NEW. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel ScanModel SendModel CompressModel BuildTreeModel GenBitlenModel
  RefSendTree3 RefSendTree4 RefFlushBlk9 RefFlushBlk11 DeflateInvKeep OverlayFBS RefDeflFastOk FB6
  DeflateGzSw0 DeflateGzSw1 DeflateGzSw2 DeflateGzSw3 DeflateGzSw4.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Zd Require Import ZdGzkTac ZdGzkBtU ZdGzkFbU ZdGzkFbsU.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdGzkFb2U () := KReplay.lz_vm "##=ZI:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C!sD+4Init5Logic8eq_ind_r!tkt5cstrm00C!t#s7ds_strm!uF83iffI!s?8and!v@/!sA-2eq!tui6ZIface3arr!ult9ds_window!t%t:set_gzhead!wsxprev!t#x!u$x!w/$_size!t%t<ds_hash!t+y>cset_data_typ!u4vcs!t+-!#3q+Classes?Relation!s6&;reflexivity!sTE=iff_R!sX&!u2pGzSw0>gzsw_!xHx!t-2!}Yt!t-$<!t-'!|Zs!t+1!|_s!t+$A!t++!{aw!u71strm!t+g=RefDeflFastOk9tfb_keeps".
Local Open Scope Z_scope.

Lemma cty_gz : forall s g, cty (set_gzhead s g) <-> cty s.
Proof. intros s g. split; intros H; destruct H; constructor; assumption. Qed.

Lemma FBS_gz : forall syms s g buf len last, FBS syms (set_gzhead s g) buf len last <-> FBS syms s buf len last.
Proof.
  intros syms s g buf len last. split; intros H; destruct H; constructor;
    first [ assumption | apply (proj1 (cty_gz s g)); assumption | apply (proj2 (cty_gz s g)); assumption ].
Qed.

Lemma tfb_keeps_gz : forall s t g, tfb_keeps (set_gzhead s g) (set_gzhead t g) <-> tfb_keeps s t.
Proof. ltac2:(KReplay.run1z (kr_t_ZdGzkFb2U ()) [] "##<fp%1p'2g0000S10Q10g001QS11g001oS12g002MS13g003fS14f1O1Q!s5$5?S15g005XS16g0063S17g006MS18g007\S19g0097S1:f2f1O2S1;O1Q19Q1:f3!s7%<O1S1=O3S1>Q16Q17Q!sc$:SS1?Q!sU%?Q!sL%@O3S1A!sL/;lS1B!sL&B!sL&CO3S1D!sL'1g00=ES1E!sL&E!sL&FO3S1G!sL/>`S1H!sL&H!sL&IO3S1J!sI$3f0g00@>S1KQ14!sF$g00A^S1Lf0O1O2O3O2!s$'!tr+Q19f2!ui$f3O1O3S1M!sB-?!sB%?!sB'N!sB-B!sB%B!sB'O!tz+Q1E!sB%E!sB%!s?-H!s?%H!s?'7Q13Q14!s<%KQ14f3O1Q1L!s:&O1S1PO2O3S1QO2S1R!u6'S1SO2i201cpB0120Q12!sp/3Q15!tD$!wy%!wY%!w9%!vq%J!tI3f0Q!t8%!vB/SO2!t,-!u-$!ys$1!t,C7Q11f0Q1IO3Q1Q!sy2i211z!s~$1!s~,2!s~L!sT&f0!t&7!s}-!wi$!t}$8!s}77Q18f0Q1C!wf&GQ1RO2S1T!tx021a!sy$2!sy,2!sy@!sH&!tl%T!th3!sm+?!th8!tb'@!tb&O!si$S1U!sl<2!sl:!sB&!tU%!se;9!tS2!tM'=!tM&N!sa$S1V!sd:2!sd4!s<&!tE%!s]6!{z$!yY1M!t9'!uf%!yS-FO3Q!{X,!xM3!|t,!sqB!sN&!tb%!su7g00C<p-0Q15g00Cj!uD0!t{$!uK$!}~,!x-,?!s?4!z1&B!s?1!un,E!s?4!|b&H!s?'!}N'!s<$K!}X+L!s:&!#4x2O4Q1EQ1:f2f0O2S1WO1g00DZS1X!s9%O6!sG&1!sG%YO1Q1X!s4%O6Q19Q!sZ&F:S1Z!sZ,9Q!sQ%Z!sQ,?!sQ'GZS1[!sQ,?!sQ&[!sQ,B!sQ'I8S1\!sQ,B!sQ&\!sQ,H!sQ'JVS1]!sQ,H!sQ&]!sQ,4!sQ'L9S1^!sQ,4!sQ&^!sQ,5g00MWS1_Q1WQ1YO2Q1_!#;&$O2ei231g!xl$3i241t!s1$4i251s!s1$5o").
Qed.

#[export] Hint Rewrite fb_safe_gz cty_gz FBS_gz tfb_keeps_gz : gzk.

Lemma FB6_gz : forall s g buf len last, FB6 (set_gzhead s g) buf len last <-> FB6 s buf len last.
Proof. intros. cbv beta delta [FB6]. gzkf g. Qed.
#[export] Hint Rewrite FB6_gz : gzk.
