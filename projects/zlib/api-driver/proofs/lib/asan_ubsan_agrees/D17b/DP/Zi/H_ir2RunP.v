(*         (Part D, ZI_RESET2_P,           ); ZLIB 1.4 RE-CUT (                 ): the whole machine runs of
   inflateReset2 AND of inflateReset on the 1.4 PLAIN build, from H_reset2P's pieces: DU/Zi/H_ir2RunU's text (same
   statements, same names, over DPImg / AddrP), but for [ir_run_from_free], whose proof follows the plain build's
   own after-free path (H_reset2P.ir_after_free, then the body's tail H_reset2P.ir_tail).
   inflateReset (OP_INF_RESET's call, and inflateReset2's tail call): [ir_run_keep] (no window to free: wbits :=
   reqbits, the body, Z_OK), and the free path in two halves around the zfree hook: [ir_run_to_free] (the entry to the
   hook's entry) and [ir_run_from_free] (the hook's return to the ret).
   inflateReset2: [ir2_run_bad] (windowBits refused: -2, only the frame written), [ir2_run_keep] (accepted, no window
   or the window kept: the four stores, then inflateReset whole, where wbits = reqbits, so it frees nothing),
   [ir2_run_to_free] and [ir2_run_from_free] around its own zfree hook call.
   The memory facts the reset's body needs are bundled: [ir_old] (the cells it overwrites, any values; the wrap cell
   at S + 16 goes beside it, inflateReset2 writes it first) and [ir_new] (what they hold after). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require U2Kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require H_reset2U.   (* image-free helpers, through H_reset2P's abbreviations *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require Import H_reset2P.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_H_ir2RunP () := KReplay.lz_vm "##>bI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list00I99OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees3Lib5Cells4cell00C!sp_4Step8rw_cellsC:!sqZ4D17b2DP5DPImg5psegs!ux25Logic2or!v:4!s@%3and00C56Stdlib6ZArith6BinInt1Z2le!sB<3add!sC<6of_natC!w6e:!vB$_size!zD>Z!ywI1C<!w2b2Zi9H_ir2RunP6I!s-$6ir_old!wA9ex!|M/!zU82K!zUk1!t8B1!t8l2K!ye<1K!v#;!s@:or!u/>3nat!t<4!sE21I4!zF&9micromega:ZM!s1';!z[%!ue$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKind!#4|<uni!t\?4ki!wN%!t|D4K!t|L!su77EnvRing5PExpr02!stD3Op203!spE!sIF!{R>!v=$1!v|<8B!uJ&C!yM@CZ!sT$Checker_sound!{A:q01!ws=bool!~b?!sF$1!#3D9q!y<8!tt-=!tt0C!z}<4fi!u5/!#6@5!}T=2".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*           G10 speed:      step 1 *)

#[local] Abbreviation mem := (word -> option byte).

(** an accepted windowBits gives a small wrap (0, or 5 .. 7) *)
Lemma ir2_wb_wrap : forall wb wr w, -2^31 <= wb < 2^31 -> ir2_wb wb = (false, wr, w) -> (w = 0 \/ 8 <= w <= 15) ->
  0 <= wr <= 7.
Proof.
  intros wb wr w WR OK WOK. unfold ir2_wb in OK.
  destruct (Z_lt_le_dec wb 0) as [WN|WP].
  - rewrite (proj2 (Z.ltb_lt _ _) WN) in OK. assert (E : wr = 0) by congruence. lia.
  - rewrite (proj2 (Z.ltb_ge _ _) WP) in OK.
    assert (Ew : wr = Z.shiftr wb 4 + 5 /\ w = (if wb <? 48 then Z.land wb 15 else wb)) by (split; congruence).
    destruct Ew as (-> & ->).
    destruct (Z_lt_le_dec wb 48) as [W48|W48].
    + rewrite Z.shiftr_div_pow2 by lia. change (2^4) with 16.
      pose proof (Z.div_pos wb 16 ltac:(lia) ltac:(lia)). assert (wb / 16 < 3) by (apply Z.div_lt_upper_bound; lia). lia.
    + rewrite (proj2 (Z.ltb_ge _ _) W48) in WOK. lia.
Qed.

Lemma munch_cons1 : forall a W (m1 m2 m3 : mem), munch [a] m1 m2 -> munch W m2 m3 -> munch (a :: W) m1 m3.
Proof.
  intros [lo hi] W m1 m2 m3 M1 M2 x Hx. cbn [outside] in Hx. destruct Hx as [Ha Hw].
  rewrite (M2 x Hw). apply M1. cbn [outside]. split; [exact Ha| exact I].
Qed.

(** a munch over a smaller write set is one over a bigger *)
Lemma munch_sub : forall W W' (m m' : mem), (forall x, outside W' x -> outside W x) -> munch W m m' -> munch W' m m'.
Proof. intros W W' m m' H M x Hx. apply M. apply H. exact Hx. Qed.

Section Ir2Run.
  Variables (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z).
  Hypothesis LO : lo + 48 <= sp.
  Hypothesis SPH : sp <= 2^47.
  Hypothesis PV : 0 < pv /\ pv mod 8 = 0 /\ pv + 256 <= 2^64.
  Hypothesis SS : 0 < S /\ S mod 8 = 0 /\ S + 7176 <= 2^47.
  Hypothesis PVA : pv + 112 <= lo \/ sp <= pv.
  Hypothesis SA : S + 7176 <= lo.
  Hypothesis IMG : AddrP.img_hi <= lo.
  Hypothesis SIMG : S + 7176 <= AddrP.img_lo \/ AddrP.img_hi <= S.
  Hypothesis PIMG : pv + 112 <= AddrP.img_lo \/ AddrP.img_hi <= pv.
  Hypothesis PVS : pv + 112 <= S \/ S + 7176 <= pv.

  (** the cells inflateReset's body overwrites (but the wrap cell at S + 16), any old values; [p96] the adler cell
      (kept when the requested wrap is 0). zlib 1.4 cells: mode + last (8), havedict + flags (24), dmax (32), total
      (48), head (56), wsize + whave (72), wnext (80), hold (96), bits (104), lencode (120), distcode (128), next (160),
      sane + back (7160); the z_stream's total_in (16), total_out (40), msg (48), data_type (88), adler (96) *)
  Definition ir_old (m : mem) (p96 : word) : Prop :=
    (exists v, rw_cells psegs m (S + 8) [C8 v])
    /\ (exists v, rw_cells psegs m (S + 24) [C8 v]) /\ (exists v, rw_cells psegs m (S + 32) [C4 v])
    /\ (exists v, rw_cells psegs m (S + 48) [C8 v]) /\ (exists v, rw_cells psegs m (S + 56) [C8 v])
    /\ (exists v, rw_cells psegs m (S + 72) [C8 v]) /\ (exists v, rw_cells psegs m (S + 80) [C4 v])
    /\ (exists v, rw_cells psegs m (S + 96) [C8 v]) /\ (exists v, rw_cells psegs m (S + 104) [C4 v])
    /\ (exists v, rw_cells psegs m (S + 120) [C8 v]) /\ (exists v, rw_cells psegs m (S + 128) [C8 v])
    /\ (exists v, rw_cells psegs m (S + 160) [C8 v]) /\ (exists v, rw_cells psegs m (S + 7160) [C8 v])
    /\ (exists v, rw_cells psegs m (pv + 16) [C8 v]) /\ (exists v, rw_cells psegs m (pv + 40) [C8 v])
    /\ (exists v, rw_cells psegs m (pv + 48) [C8 v]) /\ (exists v, rw_cells psegs m (pv + 88) [C4 v])
    /\ rw_cells psegs m (pv + 96) [C8 p96].

  (** the same cells, and the wrap cell, after the body; [rqw] the requested wrap *)
  Definition ir_new (m' : mem) (rqw : Z) (p96 : word) : Prop :=
    rw_cells psegs m' (S + 8) [C8 (Z_to_bv 64 16180)] /\ rw_cells psegs m' (S + 16) [C4 (Z_to_bv 64 rqw)]
    /\ rw_cells psegs m' (S + 24) [C8 (Z_to_bv 64 18446744069414584320)]
    /\ rw_cells psegs m' (S + 32) [C4 (Z_to_bv 64 32768)]
    /\ rw_cells psegs m' (S + 48) [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m' (S + 56) [C8 (Z_to_bv 64 0)]
    /\ rw_cells psegs m' (S + 72) [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m' (S + 80) [C4 (Z_to_bv 64 0)]
    /\ rw_cells psegs m' (S + 96) [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m' (S + 104) [C4 (Z_to_bv 64 0)]
    /\ rw_cells psegs m' (S + 120) [C8 (Z_to_bv 64 (S + 1384))] /\ rw_cells psegs m' (S + 128) [C8 (Z_to_bv 64 (S + 1384))]
    /\ rw_cells psegs m' (S + 160) [C8 (Z_to_bv 64 (S + 1384))]
    /\ rw_cells psegs m' (S + 7160) [C8 (Z_to_bv 64 18446744069414584321)]
    /\ rw_cells psegs m' (pv + 16) [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m' (pv + 40) [C8 (Z_to_bv 64 0)]
    /\ rw_cells psegs m' (pv + 48) [C8 (Z_to_bv 64 0)] /\ rw_cells psegs m' (pv + 88) [C4 (Z_to_bv 64 0)]
    /\ rw_cells psegs m' (pv + 96) [C8 (if rqw =? 0 then p96 else Z_to_bv 64 (Z.land rqw 1))].

  (** ir_old across any step that keeps the struct's cells outside [S + 16, S + 24), [S + 64, S + 72) and
      [S + 88, S + 96) (wrap / reqwrap, reqbits / wbits, the window pointer) and the z_stream's *)
  Lemma ir_old_transport : forall (m m' : mem) p96,
    (forall A cs, rw_cells psegs m A cs ->
       (S <= A /\ A + Z.of_nat (cells_size cs) <= S + 16) \/ (S + 24 <= A /\ A + Z.of_nat (cells_size cs) <= S + 64)
       \/ (S + 72 <= A /\ A + Z.of_nat (cells_size cs) <= S + 88)
       \/ (S + 96 <= A /\ A + Z.of_nat (cells_size cs) <= S + 7176)
       \/ (pv <= A /\ A + Z.of_nat (cells_size cs) <= pv + 112) ->
       rw_cells psegs m' A cs) ->
    ir_old m p96 -> ir_old m' p96.
  Proof using.
    ltac2:(KReplay.run1z (kr_t_H_ir2RunP ()) [] "#'hvp%1p%2p%3p%4p%5p%6p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18!sA%9g002;Q10Q11Q15O1O1O1pB1!t4$:Q1:Q!sI%]S1;g003;S1<g003[S1=O1g004eS1>g0060S1?f4f1f0O4g007=S1@g007WS1Ag0082S1Bp,1Sf2O2Q1Bg008NS1Cf2g008kS1Dg009KS1Ef!tR$O2S1FQ1Cp,1Sg00:YS1GQ!u6%HO2S1IO!sn$@Q1AQ1B!sO&Q1G!uy/;7S1JQ!u|'K!s,%LO1S1MO2S1N!tY&Q!t7+!sf$8O1S1OO2S1P!t2CQ1JQ14!vS%!t+%QO2S1R!t#9!s[/J!s/$!th&S!sh/TO2S1U!tHB!u;$V!sW%WO2S1X!tAE!y:3!tV'!tS&Y!tO'ZO1S1[!ta,!s<%\O2S1]!te%AQ1Bp,2pv!tC22pv!tD$[O1S1^O2S1_O2!s$,Q1>Q1?f5f3f2O4!y{%!s+%i202cspB1120i211A!s1$1g00;\S1`f3f1!tF$g00=8S1aQ19!s%$!sv%!ug/!{L$bO2S1cg00=RS1dQ1=g00>2S1ef0!zr$?<S1fQ1=O1O3S1gO4i221vpB012!uV'!t14NQ1gO4!sJA!tU,!|q$hO2S1iQ!tP'?\S1jf0O1Q!tK-k!szMVO1S1lO2S1m!tZP!x>$nO2S1o!s^FR!t&P!yd/!{+&S1pO1S1qO1S1rO2S1sQ!u\EX!tDYJQ1KO1S1t!zf,uO2S1vQ!vwO!su/Y!{Z/wO2S1x!tiS!#6X%yO2S1z!scSq!sc%{O2S1|!v3\!s%2t!~%/!uU,}O2S1~!t3I!~9$HO2S20!sWNGQ!x{$21O2S22!s_NlO2S23!sWNTO2S24!xe2!sK$4!sK,WO2S25!}G%Q1ef2!}B/O4!#4Z-!s$7Q1`f4f3O2f0!tX37Q1c!t|2!sG18!sG1!uC69!#3jE9Q1i!{AC9Q!~~E9Q!~jE9!~jF9Q!~<E9!~<F9Q!}iE9Q!}AE9Q!}$E9Q!|gE9Q!{~E9Q!{qE9Q!{\E9Q!{OE9Q!{B98Q!{5/6!{5U8f7O2!#<r$f0!t>,:!zl'!tZ6<!zfF<!zfF<!zfF<!zfF<!zfF<!zfF<!zfF<!zfF<!zfF<!zfF<!zfF<!zfF<!zfF<!zfF<!zfF<!zf:;!zf09!zfS!t64=!zBF=!zBF=!zBF=!zBF=!zBF=!zBF=!zBF=!zBF=!zBF=!zBF=!zBF=!zBF=!zBF=!zBF=!zBF=!zB:<!zB0:!#HU/26!zECQ1`f<f;!#>:6?!zK5!sG1@!sG1!u&6A!zjFA!zjFA!zjFA!zjFA!zjFA!zjFA!zjFA!zjFA!zjFA!zjFA!zjFA!zjFA!zjFA!zjFA!zj:@!zj0>!#6-NQ1`f@f?!#=l6B!zF'!tX6D!z@FD!z@FD!z@FD!z@FD!z@FD!z@FD!z@FD!z@FD!z@FD!z@FD!z@FD!z@FD!z@FD!z@FD!z@:C!z@0A!z@Q!t44E!ytFE!ytFE!ytFE!ytFE!ytFE!ytFE!ytFE!ytFE!ytFE!ytFE!ytFE!ytFE!ytFE!ytFE!yt:D!yt0B!#<z07!ywAQ1`fDfC!#<x6G!y}5!sG1H!sG1!u$6I!zDFI!zDFI!zDFI!zDFI!zDFI!zDFI!zDFI!zDFI!zDFI!zDFI!zDFI!zDFI!zDFI!zD:H!zD0F!#5:LQ1`fHfG!#<R6J!yx'!tV6L!yrFL!yrFL!yrFL!yrFL!yrFL!yrFL!yrFL!yrFL!yrFL!yrFL!yrFL!yrFL!yrFL!yr:K!yr0I!yrO!t24M!yNFM!yNFM!yNFM!yNFM!yNFM!yNFM!yNFM!yNFM!yNFM!yNFM!yNFM!yNFM!yNFM!yN:L!yN0J!#;`08!yQ?Q1`fLfK!#;^6O!yW5!sG1P!sG1!t~6Q!yvFQ!yvFQ!yvFQ!yvFQ!yvFQ!yvFQ!yvFQ!yvFQ!yvFQ!yvFQ!yvFQ!yvFQ!yv:P!yv0N!#4FJQ1`fPfO!#;86R!yR'!tT6T!yLFT!yLFT!yLFT!yLFT!yLFT!yLFT!yLFT!yLFT!yLFT!yLFT!yLFT!yLFT!yL:S!yL0Q!yLM!t04U!y$FU!y$FU!y$FU!y$FU!y$FU!y$FU!y$FU!y$FU!y$FU!y$FU!y$FU!y$FU!y$:T!y$0R!#:F09!y'=Q1`fTfS!#:D6W!y15!sG1X!sG1!t|6Y!yPFY!yPFY!yPFY!yPFY!yPFY!yPFY!yPFY!yPFY!yPFY!yPFY!yPFY!yP:X!yP0V!#3RHQ1`fXfW!#9v6Z!y+'!tR6\!x~F\!x~F\!x~F\!x~F\!x~F\!x~F\!x~F\!x~F\!x~F\!x~F\!x~F\!x~:[!x~0Y!x~K!t-4]!xZF]!xZF]!xZF]!xZF]!xZF]!xZF]!xZF]!xZF]!xZF]!xZF]!xZF]!xZ:\!xZ0Z!#9+0:!x];Q1`f\f[!#9&6_!xc5!sG1`!sG1!tz6a!y&Fa!y&Fa!y&Fa!y&Fa!y&Fa!y&Fa!y&Fa!y&Fa!y&Fa!y&Fa!y&:`!y&0^!~^GQ1`f`f_!#8\6b!x^'!tP6d!xXFd!xXFd!xXFd!xXFd!xXFd!xXFd!xXFd!xXFd!xXFd!xXFd!xX:c!xX0a!xXI!t+4e!x4Fe!x4Fe!x4Fe!x4Fe!x4Fe!x4Fe!x4Fe!x4Fe!x4Fe!x4Fe!x4:d!x40b!#7j0;!x79Q1`fdfc!#7h6g!x=5!sG1h!sG1!tx6i!x\Fi!x\Fi!x\Fi!x\Fi!x\Fi!x\Fi!x\Fi!x\Fi!x\Fi!x\:h!x\0f!}jEQ1`fhfg!#7B6j!x8'!tN6l!x2Fl!x2Fl!x2Fl!x2Fl!x2Fl!x2Fl!x2Fl!x2Fl!x2Fl!x2:k!x20i!x2G!t&4m!wfFm!wfFm!wfFm!wfFm!wfFm!wfFm!wfFm!wfFm!wfFm!wf:l!wf0j!#6P0<!wi7Q1`flfk!#6N6o!wo5!sG1p!sG1!tv6q!x6Fq!x6Fq!x6Fq!x6Fq!x6Fq!x6Fq!x6Fq!x6Fq!x6:p!x60n!|vCQ1`fpfo!#6$6r!wj'!tL6t!wdFt!wdFt!wdFt!wdFt!wdFt!wdFt!wdFt!wdFt!wd:s!wd0q!wdE!t$4u!w@Fu!w@Fu!w@Fu!w@Fu!w@Fu!w@Fu!w@Fu!w@Fu!w@:t!w@0r!w@AQ1`ftfs!#516w!wF5!sG1x!sG1!tq6y!weFy!weFy!weFy!weFy!weFy!weFy!weFy!we:x!we0v!weExfw!#4c6z!wD'!tJ6|!w>F|!w>F|!w>F|!w>F|!w>F|!w>F|!w>F|!w>:{!w>0y!w>C!s~4}!vrF}!vrF}!vrF}!vrF}!vrF}!vrF}!vrF}!vr:|!vr0z!#B%0=!vu3Q1`f|f{!#3r5p+01@!v~5!sJ4!$V{1!tx5p+01B!wKE!sM&|!sMI~!sMH!wTD!sM&2!sMI3!sMI!w]7!vH%!w`/~!{T?Q1`!sX$!wK$!#3p5p+01C!w?'!tW9E!w9IE!w9IE!w9IE!w9IE!w9IE!w9IE!w9=!$M</!we$!w<A!t,7F!vgIF!vgIF!vgIF!vgIF!vgIF!vgIF!vg=E!vg3C!vg=!z{&E!wG$!#3`9H!vs5!sJ4!$Mc1!u&9J!w=IJ!w=IJ!w=IJ!w=IJ!w=IJ!w==I!w=3G!w=DI!v}$!#3:9K!vq'!tX9M!vkIM!vkIM!vkIM!vkIM!vkIM!vk=L!vk3J!vk?!t'7N!v>IN!v>IN!v>IN!v>IN!v>IN!v>=M!v>3K!#>{0>!vA/!z+&M!vw$!~C:P!vM5!sJ4!$DH1!u'9R!voIR!voIR!voIR!voIR!vo=Q!vo3O!z/;!vl&Q!vT$!}r:S!vH'!tV9U!vBIU!vBIU!vBIU!vBIU!vB=T!vB3R!vB=!t%7V!umIV!umIV!umIV!umIV!um=U!um3S!|z1?!up,!y2&U!vL$!|x:X!u|5!sJ4!$:|1!u%9Z!vFIZ!vFIZ!vFIZ!vF=Y!vF3W!y59!vC&Y!v'$!|O:[!uw'!tT9]!uqI]!uqI]!uqI]!uq=\!uq3Z!uq;!t#7^!uDI^!uDI^!uDI^!uD=]!uD3[!{W1@!uG'!x8&]!uy$!{U:`!uS5!sJ4!$1O1!u#9b!uuIb!uuIb!uu=a!uu3_!x;7!ur&a!uZ$!{+:c!uN'!tR9e!uHIe!uHIe!uH=d!uH3b!uH9!s}7f!tsIf!tsIf!ts=e!ts3c!ts5!w;&!sE$d!z/:h!u#5!sJ4!$#n1!tz9j!uIIj!uI=i!uI3g!uI<i!u1$!y^:k!t}'!tP9m!twIm!tw=l!tw3j!tw7!s{7n!tJIn!tJ=m!tJ3k!#3t0AO4!vD+m!t{$!xg920!tY5!sJ41!sJ1!t{822!t{<21!t{3o!vG3!tx%21!t`$!x>923!tT'!tN95!tN=4!tN22!%TC3!sy96!sy=5!sy33!wF1BO4!uJ&5!tP$!wD:8!t05!sJ4!%NW1!s?0!tR17!uM1!tO&9!t7$!vs:;!t''!s9,<!s}3!%@V/O4g00@fS2C!ty6=!%W$0S2D!vy;!%H+1S2EO2S2F!sS<!%&q-S2GO2S2H!sS<!$nf-S2IO2S2J!sS<!$[u-S2KO2S2L!sS<!$JF-S2MO2S2N!sS<!$:1-S2OO2S2P!sS<!$'6-S2QO2S2R!sS<!#uX-S2SO2S2T!sS<!#i3-S2UO2S2V!sS<!#\~-S2WO2S2X!sS<!#R6-S2YO2S2Z!sS<!#Hi-S2[O2S2\!sS;!#@g/S2]O2S2^!sS<!#:3-S2_O2S2`!sS<!#4w-S2aO2S2b!sS<!}-/S2cO2S2d!sG,!|74;!~b1eO4S2fO2S2gO2S2hO2S2iO2S2jO2S2kO2S2lO2S2mO2S2nO2S2oO2S2pO2S2qO2S2rO2S2sO2S2tO2S2uO2g00AAS2vQ19Q2Dp+023p+02:Q1cQ2Bp+02!sI$[S2w!uK$B!%f9$!u0$x!%rD$!}Y$Dg00B5S2yQ!s%7g00BT!%fB'2z!%fO,2{O2S2|Q!%ur3N!t4&}Q1BQ2|Q!%u/3R!sG&~!sG'!%t-2X!sG%30!sG'!%rh2!sF&1!sF'!%rW,Q1;Q1fg00C3S32O1Q1<Q32O1g00C_Q1;f1O2S33g00D=S34Q1;!sB$D[S35g00E?S36!s;'EjS37g00FIS38Q38g00FiS39g00GIS3:Q!sQ&Q37Q!sG$Q!sB%mS3;Q1;g00HX!t^$3O2S3<g00I;S3=g00IbS3>Q1;Q!s<$JES3?!sO$bO2S3@O3S3AO4g00JhS3BO7Q!t:9Q!t5$Q!sp&AQ3@O3Q3=!s7'<Q!s|&HO2O3S3CO4Q3BO7O7g00KH!sx,9O2S3Dg00Kjf0f2g00L\g00M6S3Eg00MVS3F!z0$N6Q!s8$NPf0f2O2Q3FO3dg00O<!uf%O[f1O3O4S3Gi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!|q$6!u,$AQ1Bf0Q1Cf0!v8&HO!%xO$CQ3H!s9$!sC&HO2S3!zF$pB1126f0p,1SO1i277__arith!t4$7O3!y}&!{j1Q1EQ2B!{?$2S3J!{:1!{/%3J!{/1!z|%3J!z|1!zq%3J!zq-!zd%3J!zd0O2eO4O4Q2CQ2FQ2uQ!~#&Ep+01k!~#&NQ2Ap+01jg00P9S3K!~#/NO2S3L!u;'NQ!}E$3M!}E8!sR$N!tU$M!u<&S3O!}H1!sJ$P!sJ'!}H6!sG$Q!sG'!}H5!sF$R!sF'!ub+S3SO2Q2wQ3OQ3S!}T%Q!}O/Q33Q!}>&Q35!{M9!{dF!{S+M!{S%T!{o$T!{Y&!siHT!|O<O!sz%U!|O+Q3DQ3G!{A%!{5%!{+%!z|2!z]&MO2S3VQ3V!z},V!z}/OO2S3WO!z}4!zr'!zt+!x_/!zt&A!zt'X!xi1!x^&X!zt1!xP&X!zt2Q!s<'!zt,R!s9'!zt:HQ2t!zt'Gp+01c!zt&!&#i%Q1jp!#Q;2S3Yp+01bQ!{11iO2S3Z!uP'iQ1DQ2zO1S3[O2S3\!{98!sZ$]!tr$\!{9+^!{91!sJ$_!sJ'!{96!sG$`!sG'!{95!sF$a!sF'!{9-b!{9&^Q3b!{9wT!zC7h!zC%c!{9Oc!sc'GQ14O1S3dO2S3e!{L&!{6U3V!zq&hO2S3f!{6,fQ3dO2Q!{+I!xZ11EQ3Y!{+'g!{+2!xQ%g!{+2_!s<'!{+0`!s<'!{+,a!s9'!{+:JQ2s!{+'Ip+01[!{+&mQ2@p+01Z!zj2mO2S3h!u6'm!#6u%i!zb8!sR$j!tP$i!zb+k!zb1!sJ$l!sJ'!zb6!sG$m!sG'!zb5!sF$n!sF'!zb-o!zb&kQ3o!zb~!zb1l!zb%p!zbOpQ!#A$$q!zRclO2S3r!zR,r!#>t%s!zUJ!xE-!#6[%@!zU't!zU2!xD%t!zU2l!s<'!zU0m!s<'!zU,n!s9'!zU:LQ2r!zU'Kp+01S!zU&oQ2?p+01R!zU2oO2S3u!u6'o!zU&v!zU8!sR$w!tP$v!zU+x!zU1!sJ$y!sJ'!zU6!sG$z!sG'!zU5!sF${!sF'!zU-|!zU&xQ3|!zU~!zU1n!zU%}!zUO}!#>L+!zR^nO2S3~!zR,~!#>6$!zOI!x?-!zO&?!zO&40!zO2!x>$40!zO2y!s<'!zO0z!s<'!zO,{!s9'!zO:NQ2q!zO'Mp+01K!zO&RQ2>p+01J!zO2RO2S41!u6'R!zO%42!zO8!sR$3!tP$2!zO'44!zO1!sJ$5!sJ'!uE$S46!zR1!sJ$7!sJ'!zR5!sF$8!sF'!u`&S49O2S4:O2Q3KQ44Q4:Q2wQ46Q49Q!#F+~!#F+$Q!zX$4;Q3=Q4;!z^N4;!#F+;T!sz%<!#F+YQO2S4=Q4=!zt+4=!#F+-TO2S4>!z~?!{$+!xp/!{$&>!{$'?!xz1!xo&?!{$1!xa&?!{$1!xS&?!xS-!xF&?!{$<PQ2p!{$'Op+01C!{$&s!#F-/!$=B/S4@p+01B!{B2sO2S4!vO&Q1sQ3[O2S4B!{B8!sR$C!tj$B!{B+D!{B1!sJ$E!sJ'!{B&F!{B1!sJ$G!sJ'!{B5!sF$H!sF'!{B+IO2S4J!{B&DQ4J!{B$FQ4I!{Bv!{+%!zL3r!zL%K!{BOKQ!#Ez&!{+V4=!zg&rO2S4L!{+,L!#Ez$!zzK!xP-!zz%4!#>M&4!#Sm1!xO&M!zz2E!s<'!zz0G!s<'!zz,H!s9'!zz:RQ2o!zz'Qfz!zw&XQ2=fy!zZ2XO2S4N!u0'X!#6v%O!zZ8!sR$P!tJ$O!zZ+Q!zZ1!sJ$R!sJ'!zZ&S!zZ1!sJ$T!sJ'!uM$S4U!z]0!sI$V!sI'!u]$S4WO2S4!s@$Y!z`&QQ4Y!s/$SQ4X!zi$UQ4W!#7,~!#7,%W!zc%Z!z1$Z!ziOZ!#F<$4[!{b7\!s}%\!#70Y!v?$]Q4]!{&,]!#FR$4^!sI&\O2S4_!{7A!{9,!y/-!#75%=!{9'`!{92!y-%`!{92R!s<'!{90T!s<'!{9,V!s9'!{9:TQ2n!{9'Sfr!{9&v!#72'!$fw0S4afq!{P2vO2S4b!uG'v!#7+%c!{P8!sR$d!ta$c!{P+e!{P1!sJ$f!sJ'!{P&g!{P1!sJ$h!sJ'!{P&i!{P0!sI$j!sI'!{P&kO2S4lO2S4m!{P&eQ4m!s/$gQ4l!{P$iQ4k!#7;vZ!zW7u!zW%n!{POn!#7;+!{7U4]!zo&uO2S4o!{7,o!#7;%!{&L!xa-!#7=%a!{&'p!{&2!x`%p!{&2f!s<'!{&0h!s<'!{&,j!s9'!{&:VQ2m!{&'Ufj!{&&xQ2<fi!zk2xO2S4q!u0'x!#7=%r!zk8!sR$s!tJ$r!zk+t!zk1!sJ$u!sJ'!zk&v!zk1!sJ$w!sJ'!zk&x!zk0!sI$y!sI'!zk&zO2S4!tn$|!zk&tQ4|!s/$vQ4{!zk$xQ4z!zk~!zk1w!zk%!#N|N4!#N|+!zk_wO2S4!#N|+4!#N|%!zkM!xa-!#6o%<!zk&5!#O$1!x`%5!#O$1!xR%5!#O$1!xD%5!#O$-!x4%5!#O$<XQ2l!zk'Wfb!zk&zQ2;fa!zk2zO2S5!#I0'z!zk%5!#Nz8!sR$3!tJ$!#Nz'5!#Nz1!sJ$5!sJ'!zk%5!#Nz1!sJ$7!sJ'!zk%58!zk0!sI$9!sI'!zk%5:O2S5;O2S5<!zk%54Q5<!s/$6Q5;Q2wQ58Q5:!zk~!zk1y!zk$5=!zkN5=!zkhyO2S5>!zk+5>!zkR!xa/!zk&;!zk'!#Nk1!x`&!#Nk1!xR&!#Nk1!xD&!#Nk-!x4&!#Nk<ZQ2k!zk'YfZ!zk&|Q2:fY!zk2|O2S5@!u0'|!zk&A!zk8!sR$B!tJ$A!zk+C!zk1!sJ$D!sJ'!zk&E!zk1!sJ$F!sJ'!zk&G!zk0!sI$H!sI'!zk&IO2S5JO2S5K!zk&CQ5K!s/$EQ5J!zk$GQ5I!zk~!zk1{!zk%L!zkOL!zkh!wl$M!zk,M!zkS!xa-!zk&:!zk'N!zk2!x`%N!zk2D!s<'!zk0F!s<'!zk,H!s9'!zk:\Q2j!zk'[fR!zk&~Q29fQ!zk2~O2S5O!u0'~!zk&P!zk8!sR$Q!tJ$P!zk+R!zk1!sJ$S!sJ'!zk&T!zk1!sJ$U!sJ'!zk&V!zk0!sI$W!sI'!zk&XO2S5YO2S5Z!zk&RQ5Z!s/$TQ5Y!zk$VQ5X!zk~!zk1}!zk%[!zkO[!zkh}O2S5\!zk,\!zkS!xa-!zk&9!zk']!zk2!x`%]!zk2S!s<'!zk0U!s<'!zk,W!s9'!zk:^Q2i!zk']fJ!zk%20Q28fI!zk120O2S5^!u0&20!zk&_!zk7!sR%`!tJ$_!zk+a!zk0!sJ%b!sJ'!zk&c!zk0!sJ%d!sJ'!zk&e!zk/!sI%f!sI'!zk&gO2S5hO2S5i!zk&aQ5i!s/$cQ5h!s/$eQ5g!zkv3<!zk$C!zUN3C!#f:;^!{K%j!zkSf0Q3I!z`+3I!#f/-^O2S5k!zj12pv!zk;!xa-!zk&8!zk'l!zk2!x`%l!zk2b!s<'!zk0d!s<'!zk,f!s9'!zk:`Q2h!zk'_fB!zk&2Q27fA!zk2!xt$m!u0'2!zk&n!zk8!sR$o!tJ$n!zk+p!zk1!s:$q!sJ'!zk&r!zk1!s:$s!sJ'!zk&t!zk0!s9$u!sI'!zk&vO2S5wO2S5x!zk&pQ5x!s/$rQ5w!s/$tQ5v!zk}!z3121!z3%y!#6XNy!{%+!zkX!zX$2!yk$z!#6W+z!zu%!zkN!xa-!zk&7!zk'{!zk2!x`%{!zk2q!s<'!zk0s!s<'!zk,u!s9'!zk:bQ2g!zk'af:!zk&3Q26f9!zk23O2S5|!u0'3!zk&}!zk8!sR$~!tJ$}!zk'60!zk13O2S61!sJ'!zk%62!zk1!sJ$3!sJ'!zk%64!zk0!sI$5!sI'!zk%66O2S67O2S68!zk%60Q68!s/$2Q67!s/$4Q66!zk}!$+{Iq!zJ\!$+b&3s!z8O!x--!z8&6!z8&69!z82!x,$69!z81!ww%69!z81!wi%69!z8-!wY%69!z8<dQ2f!z8'cf2!z8&4!#dz+2!#dz/6:f1!zO24O2S6;!uG'4!#dz$6<!zO8!sR$=!ta$<!zO+>!zO1!sJ$?!sJ'!zO&@!zO1!sJ$A!sJ'!zO&B!zO0!sI$C!sI'!zO&DO2S6EO2S6F!zO&>Q6F!s/$@Q6E!s/$BQ6D!zO|!#tA'!#\wG<!#dd'!zZX4!#U#+4>!#dY$!zbM!xA/!zb%6!#M;&6G!xK1!x@&G!zb2?!s<'!zb0A!s<'!zb,C!s9'!zb5!zN&5Q2ef0!z725O2S6H!tt'5!#5`$6I!z78!sR$J!t6$I!z7+K!z71!sJ$L!sJ'!z7&M!z71!sJ$N!sJ'!z7&O!z70!sI$P!sI'!z7&QO2S6RO2S6S!z7&KQ6S!s/$MQ6R!s/$OQ6Q!z7}!#tGH!#t9$!z+Y!#sp%4^!y|O!x--!#5`%e!y|'T!y|2!x,%T!y|2L!s<'!y|0N!s<'!y|,P!s9'!y|5!s$C!$i9%<p+02;O2ei283C18!uz$8i293C17!s3$9i2:3v!s3&:f1f0O2i2;1xn20010!s#$12112;000i2<1H!sP$<!sP%n21!sK-!s/%!sF%i2=3C16!s3$=i2>3v!s3&>!s`'!t,&1!t,,!t$21!t$;?3C1!x=%?i2@3v!s3&@!t$eA3C1!$c=$Ai2B3v!s3&B!t$eC3C13!s3$Ci2D3v!s3&D!t$eE3C12!s3$Ei2F3v!s3&F!t$eG3C1!$\P$Gi2H3v!s3&H!t$eI3C1!s3%Ii2J3v!s3&J!t$eK2C9!s2$Ki2L2v!s2%L!s~eM2O!|L%Mi2N2v!s2%N!s~eO2C!}2%Oi2P2v!s2%P!s~eQ2C!|~%Qi2R2v!s2%R!s~eS2C!||%Si2T2v!s2%T!s~eU2C!|z%Ui2V2v!s2%V!s~eW2C!|x%Wi2X2v!s2%X!s~eY2C!|v%Yi2Z2v!s2%Z!s~e[2C!|t%[i2\2v!s2%\!s~K0!s~4i2]3OLD!sM$]i2^2TR!s2$^i2_3p9!y-%_i2`2m'!s2$`i2a1m!s1$ao").
Qed.

  Local Ltac msub M :=
    eapply munch_sub; [| exact M];
    let x := fresh "x" in let H := fresh "H" in
    intros x H; unfold ir_body_W in H |- *; cbn [outside] in H |- *; lia.

  (** inflateReset's body with its cells bundled *)
  Lemma ir_body_run : forall (Q : machine_state -> Prop) (m : mem) (rqw za zf mode : Z) (p96 : word)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y1 : word),
    stk psegs m lo (sp + -32) -> mem_inv psegs m -> ir_frame sp m x1 x8 x9 x18 ->
    rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S)] -> rw_cells psegs m (pv + 64) [C8 (Z_to_bv 64 za)] ->
    rw_cells psegs m (pv + 72) [C8 (Z_to_bv 64 zf)] -> rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)] ->
    rw_cells psegs m (S + 20) [C4 (Z_to_bv 64 rqw)] -> (exists v, rw_cells psegs m (S + 16) [C4 v]) -> ir_old m p96 ->
    0 < za < 2^64 -> 0 < zf < 2^64 -> 16180 <= mode <= 16211 -> 0 <= rqw < 2^31 ->
    (forall (m' : mem) (z11 z12 z13 z14 z15 : word),
       munch ((sp - 32, sp) :: ir_body_W pv S) m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       ir_new m' rqw p96 ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) z11 z12 z13 z14 z15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -32)) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 (-16180)) x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR_BODY) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA PVS.
    intros until y1. intros ST MI FR ZS ZA ZF HC C20 (v16 & O16) OLD ZAR ZFR MR RQR K.
    destruct OLD as ((v8 & O8) & (v24 & O24) & (v32 & O32) & (v48 & O48) & (v56 & O56) & (v72 & O72) & (v80 & O80)
                     & (v96 & O96) & (v104 & O104) & (v120 & O120) & (v128 & O128) & (v160 & O160) & (v7160 & O7160)
                     & (p16 & P16) & (p40 & P40) & (p48 & P48) & (p88 & P88) & P96).
    eapply (ir_body F fc sp lo pv S LO SPH PV SS PVA SA);
      [exact ST| exact MI| exact FR| exact ZS| exact ZA| exact ZF| exact HC| exact C20
      | exact O8| exact O16| exact O24| exact O32| exact O48| exact O56| exact O72| exact O80| exact O96| exact O104
      | exact O120| exact O128| exact O160| exact O7160| exact P16| exact P40| exact P48| exact P88| exact P96
      | exact ZAR| exact ZFR| exact MR| exact RQR| exact PVS|].
    intros m' z11 z12 z13 z14 z15 MU WM MI' ST' N8 N16 N24 N32 N48 N56 N72 N80 N96 N104 N120 N128 N160 N7160 Q16 Q40 Q48 Q88 Q96.
    apply K; [exact MU| exact WM| exact MI'| exact ST'|].
    unfold ir_new. repeat match goal with |- _ /\ _ => split end; assumption.
  Qed.

  (** inflateReset, no window to free (wbits = reqbits, or they differ and there is no window): Z_OK *)
  Lemma ir_run_keep : forall (Q : machine_state -> Prop) (m : mem) (W rb wbits rqw za zf mode : Z) (p96 : word)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    ir2_pre sp lo pv S m za zf mode ->
    rw_cells psegs m (S + 20) [C4 (Z_to_bv 64 rqw)] -> rw_cells psegs m (S + 64) [C4 (Z_to_bv 64 rb)] ->
    rw_cells psegs m (S + 68) [C4 (Z_to_bv 64 wbits)] -> rw_cells psegs m (S + 88) [C8 (Z_to_bv 64 W)] ->
    0 <= W < 2^64 -> 0 <= wbits < 2^31 -> 0 <= rb < 2^31 -> 0 <= rqw < 2^31 ->
    ~ ir_frees W rb wbits -> (exists v, rw_cells psegs m (S + 16) [C4 v]) -> ir_old m p96 ->
    (forall (m' : mem) (z11 z12 z13 z14 z15 : word),
       munch ((sp - 32, sp) :: (S + 68, S + 72) :: ir_body_W pv S) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       stk psegs m' lo sp -> rw_cells psegs m' (S + 68) [C4 (Z_to_bv 64 rb)] -> ir_new m' rqw p96 ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) z11 z12 z13 z14 z15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA IMG SIMG PIMG PVS.
    intros until x31. intros PRE C20 C64 C68 C88 WRG WBR RBR RQR NF (v16 & O16) OLD K.
    pose proof PRE as (ST0 & MI0 & ZS & ZA & ZF & HC & ZAR & ZFR & MR).
    pose proof SS as (S0 & S8 & SH). pose proof PV as (PV0 & PV8 & PVH).
    assert (LO0 : 0 <= lo) by (destruct ST0 as [? _]; assumption).
    eapply (ir_enter F fc sp lo pv S LO SPH PV SS PVA SA); [exact PRE|].
    intros m1 z11 z13 (MU1 & WM1 & MI1 & ST1 & FR1 & ZS1 & ZA1 & ZF1 & HC1).
    assert (TR1 : forall A cs, rw_cells psegs m A cs ->
       (S <= A /\ A + Z.of_nat (cells_size cs) <= S + 7176) \/ (pv <= A /\ A + Z.of_nat (cells_size cs) <= pv + 112) ->
       rw_cells psegs m1 A cs).
    { intros A cs C HA. eapply rw_cells_transport; [exact C| exact MU1| exact WM1|]. cbn [disjoint_from]. lia. }
    assert (OLD1 : ir_old m1 p96) by (eapply ir_old_transport; [intros A cs C HA; apply TR1; [exact C| lia]| exact OLD]).
    assert (C20' : rw_cells psegs m1 (S + 20) [C4 (Z_to_bv 64 rqw)]) by (apply TR1; [exact C20| cbn; left; lia]).
    assert (O16' : rw_cells psegs m1 (S + 16) [C4 v16]) by (apply TR1; [exact O16| cbn; left; lia]).
    assert (C64' : rw_cells psegs m1 (S + 64) [C4 (Z_to_bv 64 rb)]) by (apply TR1; [exact C64| cbn; left; lia]).
    assert (C68' : rw_cells psegs m1 (S + 68) [C4 (Z_to_bv 64 wbits)]) by (apply TR1; [exact C68| cbn; left; lia]).
    assert (C88' : rw_cells psegs m1 (S + 88) [C8 (Z_to_bv 64 W)]) by (apply TR1; [exact C88| cbn; left; lia]).
    eapply (ir_win F fc sp lo pv S LO SPH PV SS PVA SA) with (W := W) (rb := rb) (wbits := wbits);
      [exact C64'| exact C68'| exact C88'| exact WRG| exact WBR| exact RBR| exact MI1| |].
    2: { intros FR'. exfalso. exact (NF FR'). }
    intros m2 z11' _ MU2 WM2 MI2 C68n.
    assert (TR2 : forall A cs, rw_cells psegs m1 A cs ->
       (A + Z.of_nat (cells_size cs) <= S + 68 \/ S + 72 <= A) -> rw_cells psegs m2 A cs).
    { intros A cs C HA. eapply rw_cells_transport; [exact C| exact MU2| exact WM2|]. cbn [disjoint_from]. lia. }
    assert (OLD2 : ir_old m2 p96) by (eapply ir_old_transport; [intros A cs C HA; apply TR2; [exact C| lia]| exact OLD1]).
    assert (ZS2 : rw_cells psegs m2 (pv + 56) [C8 (Z_to_bv 64 S)]) by (apply TR2; [exact ZS1| cbn; lia]).
    assert (ZA2 : rw_cells psegs m2 (pv + 64) [C8 (Z_to_bv 64 za)]) by (apply TR2; [exact ZA1| cbn; lia]).
    assert (ZF2 : rw_cells psegs m2 (pv + 72) [C8 (Z_to_bv 64 zf)]) by (apply TR2; [exact ZF1| cbn; lia]).
    assert (HC2 : rw_cells psegs m2 S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)]) by (apply TR2; [exact HC1| cbn; lia]).
    assert (C20n : rw_cells psegs m2 (S + 20) [C4 (Z_to_bv 64 rqw)]) by (apply TR2; [exact C20'| cbn; lia]).
    assert (O16n : rw_cells psegs m2 (S + 16) [C4 v16]) by (apply TR2; [exact O16'| cbn; lia]).
    unfold ir_frame in FR1.
    assert (FR2 : ir_frame sp m2 x1 x8 x9 x18).
    { unfold ir_frame. eapply rw_cells_transport; [exact FR1| exact MU2| exact WM2|].
      cbn [disjoint_from cells_size csize Nat.add]. lia. }
    assert (ST2 : stk psegs m2 lo (sp + -32)) by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| cbn; lia]).
    eapply (ir_body_run Q m2 rqw za zf mode p96);
      [exact ST2| exact MI2| exact FR2| exact ZS2| exact ZA2| exact ZF2| exact HC2| exact C20n| exists v16; exact O16n
      | exact OLD2| exact ZAR| exact ZFR| exact MR| exact RQR|].
    intros m3 a1 a2 a3 a4 a5 MU3 WM3 MI3 ST3 NEW.
    apply K; [| eapply wmono_trans; [exact WM1| eapply wmono_trans; [exact WM2| exact WM3]]| exact MI3| exact ST3| | exact NEW].
    - eapply munch_trans; [msub MU1| eapply munch_trans; [msub MU2| msub MU3]].
    - eapply rw_cells_transport; [exact C68n| exact MU3| exact WM3|].
      unfold ir_body_W. cbn [disjoint_from cells_size csize Nat.add]. lia.
  Qed.

  (** inflateReset, a window to free, first half: the entry to the zfree hook's entry (a0 = opaque, a1 = the window,
      ra = + 0x9c) *)
  Lemma ir_run_to_free : forall (Q : machine_state -> Prop) (m : mem) (W rb wbits za mode opq : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    ir2_pre sp lo pv S m za P_ZFREE_HOOK mode ->
    rw_cells psegs m (S + 64) [C4 (Z_to_bv 64 rb)] -> rw_cells psegs m (S + 68) [C4 (Z_to_bv 64 wbits)] ->
    rw_cells psegs m (S + 88) [C8 (Z_to_bv 64 W)] ->
    0 <= W < 2^64 -> 0 <= wbits < 2^31 -> 0 <= rb < 2^31 -> ir_frees W rb wbits ->
    rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    (forall (m1 : mem) (z13 : word),
       munch [(sp - 32, sp)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 -> stk psegs m1 lo (sp + -32) ->
       ir_frame sp m1 x1 x8 x9 x18 ->
       evt psegs Q
         (MS (mkR (Z_to_bv 64 P_IR_RA_ZF) (Z_to_bv 64 (sp + -32)) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 (-16180))
                  (Z_to_bv 64 opq) (Z_to_bv 64 W) (Z_to_bv 64 P_ZFREE_HOOK) z13 x14 x15 x16 x17
                  (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_ZFREE_HOOK) fc None m1 (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA IMG SIMG PIMG PVS.
    intros until x31. intros PRE C64 C68 C88 WRG WBR RBR FRE COP K.
    pose proof PRE as (ST0 & MI0 & ZS & ZA & ZF & HC & ZAR & ZFR & MR).
    pose proof SS as (S0 & S8 & SH). pose proof PV as (PV0 & PV8 & PVH).
    assert (LO0 : 0 <= lo) by (destruct ST0 as [? _]; assumption).
    eapply (ir_enter F fc sp lo pv S LO SPH PV SS PVA SA); [exact PRE|].
    intros m1 z11 z13 (MU1 & WM1 & MI1 & ST1 & FR1 & ZS1 & ZA1 & ZF1 & HC1).
    assert (TR1 : forall A cs, rw_cells psegs m A cs ->
       (S <= A /\ A + Z.of_nat (cells_size cs) <= S + 7176) \/ (pv <= A /\ A + Z.of_nat (cells_size cs) <= pv + 112) ->
       rw_cells psegs m1 A cs).
    { intros A cs C HA. eapply rw_cells_transport; [exact C| exact MU1| exact WM1|]. cbn [disjoint_from]. lia. }
    assert (C64' : rw_cells psegs m1 (S + 64) [C4 (Z_to_bv 64 rb)]) by (apply TR1; [exact C64| cbn; left; lia]).
    assert (C68' : rw_cells psegs m1 (S + 68) [C4 (Z_to_bv 64 wbits)]) by (apply TR1; [exact C68| cbn; left; lia]).
    assert (C88' : rw_cells psegs m1 (S + 88) [C8 (Z_to_bv 64 W)]) by (apply TR1; [exact C88| cbn; left; lia]).
    assert (COP' : rw_cells psegs m1 (pv + 80) [C8 (Z_to_bv 64 opq)]) by (apply TR1; [exact COP| cbn; right; lia]).
    eapply (ir_win F fc sp lo pv S LO SPH PV SS PVA SA) with (W := W) (rb := rb) (wbits := wbits);
      [exact C64'| exact C68'| exact C88'| exact WRG| exact WBR| exact RBR| exact MI1| |].
    { intros m2 z11' NF. exfalso. exact (NF FRE). }
    intros _.
    eapply (ir_free_call F fc sp lo pv S LO SPH PV SS PVA SA); [exact COP'|].
    apply K; assumption.
  Qed.

  (** inflateReset, a window to free, second half: from the hook's return (+ 0x8c) to the ret: state->window = 0,
      wbits := reqbits, wrap := reqwrap, wsize / whave / wnext := 0 (the plain build does them right here), the
      body's tail, Z_OK. H_ir2RunU.ir_run_from_free's statement *)
  Lemma ir_run_from_free : forall (Q : machine_state -> Prop) (m : mem) (rb rqw za zf mode : Z) (W0 v68 p96 : word)
      (x1 x8 x9 x18 : word)
      (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    stk psegs m lo (sp + -32) -> mem_inv psegs m -> ir_frame sp m x1 x8 x9 x18 ->
    rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S)] -> rw_cells psegs m (pv + 64) [C8 (Z_to_bv 64 za)] ->
    rw_cells psegs m (pv + 72) [C8 (Z_to_bv 64 zf)] -> rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)] ->
    rw_cells psegs m (S + 20) [C4 (Z_to_bv 64 rqw)] -> rw_cells psegs m (S + 64) [C4 (Z_to_bv 64 rb)] ->
    rw_cells psegs m (S + 68) [C4 v68] -> rw_cells psegs m (S + 88) [C8 W0] ->
    (exists v, rw_cells psegs m (S + 16) [C4 v]) -> ir_old m p96 ->
    0 < za < 2^64 -> 0 < zf < 2^64 -> 16180 <= mode <= 16211 -> 0 <= rb < 2^31 -> 0 <= rqw < 2^31 ->
    (forall (m' : mem) (z11 z12 z13 z14 z15 : word),
       munch ((sp - 32, sp) :: (S + 68, S + 72) :: (S + 88, S + 96) :: ir_body_W pv S) m m' -> wmono psegs m m' ->
       mem_inv psegs m' -> stk psegs m' lo sp ->
       rw_cells psegs m' (S + 68) [C4 (Z_to_bv 64 rb)] -> rw_cells psegs m' (S + 88) [C8 (Z_to_bv 64 0)] ->
       ir_new m' rqw p96 ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) z11 z12 z13 z14 z15 y16 y17
                  x18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -32)) y3 y4 y5 y6 y7 (Z_to_bv 64 pv) (Z_to_bv 64 (-16180)) y10 y11 y12 y13 y14 y15
               y16 y17 (Z_to_bv 64 S) y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (ret_pc (Z_to_bv 64 P_IR_RA_ZF)) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA IMG SIMG PIMG PVS.
    intros until y31. intros ST MI FR ZS ZA ZF HC C20 C64 C68 C88 (v16 & O16) OLD ZAR ZFR MR RBR RQR K.
    pose proof SS as (S0 & S8 & SH). pose proof PV as (PV0 & PV8 & PVH).
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    unfold ir_frame in FR.
    destruct OLD as ((v8 & O8) & (v24 & O24) & (v32 & O32) & (v48 & O48) & (v56 & O56) & (v72 & O72) & (v80 & O80)
                     & (v96 & O96) & (v104 & O104) & (v120 & O120) & (v128 & O128) & (v160 & O160) & (v7160 & O7160)
                     & (p16 & P16) & (p40 & P40) & (p48 & P48) & (p88 & P88) & P96).
    (* the plain build's own path after the hook: wrap := reqwrap, wbits := reqbits, window := 0, wsize / whave /
       wnext := 0, to the body's tail *)
    eapply (ir_after_free F fc sp lo pv S LO SPH PV SS PVA SA) with (rb := rb) (rqw := rqw) (za := za);
      [exact C20| exact C64| exact O16| exact C68| exact O72| exact O80| exact C88| exact ZA| exact RBR| exact RQR
      | exact ZAR| exact PVS| exact MI|].
    intros m1 z11 z12 z13 MU1 WM1 MI1 N16 C68' N72 N80 C88'.
    assert (TR1 : forall A cs, rw_cells psegs m A cs ->
       (A + Z.of_nat (cells_size cs) <= S + 16 \/ (S + 20 <= A /\ A + Z.of_nat (cells_size cs) <= S + 68) \/ S + 96 <= A) ->
       rw_cells psegs m1 A cs).
    { intros A cs C HA. eapply rw_cells_transport; [exact C| exact MU1| exact WM1|]. cbn [disjoint_from]. lia. }
    assert (ZS1 : rw_cells psegs m1 (pv + 56) [C8 (Z_to_bv 64 S)]) by (apply TR1; [exact ZS| cbn; lia]).
    assert (ZF1 : rw_cells psegs m1 (pv + 72) [C8 (Z_to_bv 64 zf)]) by (apply TR1; [exact ZF| cbn; lia]).
    assert (HC1 : rw_cells psegs m1 S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)]) by (apply TR1; [exact HC| cbn; lia]).
    assert (O8' : rw_cells psegs m1 (S + 8) [C8 v8]) by (apply TR1; [exact O8| cbn; lia]).
    assert (O24' : rw_cells psegs m1 (S + 24) [C8 v24]) by (apply TR1; [exact O24| cbn; lia]).
    assert (O32' : rw_cells psegs m1 (S + 32) [C4 v32]) by (apply TR1; [exact O32| cbn; lia]).
    assert (O48' : rw_cells psegs m1 (S + 48) [C8 v48]) by (apply TR1; [exact O48| cbn; lia]).
    assert (O56' : rw_cells psegs m1 (S + 56) [C8 v56]) by (apply TR1; [exact O56| cbn; lia]).
    assert (O96' : rw_cells psegs m1 (S + 96) [C8 v96]) by (apply TR1; [exact O96| cbn; lia]).
    assert (O104' : rw_cells psegs m1 (S + 104) [C4 v104]) by (apply TR1; [exact O104| cbn; lia]).
    assert (O120' : rw_cells psegs m1 (S + 120) [C8 v120]) by (apply TR1; [exact O120| cbn; lia]).
    assert (O128' : rw_cells psegs m1 (S + 128) [C8 v128]) by (apply TR1; [exact O128| cbn; lia]).
    assert (O160' : rw_cells psegs m1 (S + 160) [C8 v160]) by (apply TR1; [exact O160| cbn; lia]).
    assert (O7160' : rw_cells psegs m1 (S + 7160) [C8 v7160]) by (apply TR1; [exact O7160| cbn; lia]).
    assert (P16' : rw_cells psegs m1 (pv + 16) [C8 p16]) by (apply TR1; [exact P16| cbn; lia]).
    assert (P40' : rw_cells psegs m1 (pv + 40) [C8 p40]) by (apply TR1; [exact P40| cbn; lia]).
    assert (P48' : rw_cells psegs m1 (pv + 48) [C8 p48]) by (apply TR1; [exact P48| cbn; lia]).
    assert (P88' : rw_cells psegs m1 (pv + 88) [C4 p88]) by (apply TR1; [exact P88| cbn; lia]).
    assert (P96' : rw_cells psegs m1 (pv + 96) [C8 p96]) by (apply TR1; [exact P96| cbn; lia]).
    assert (FR1 : ir_frame sp m1 x1 x8 x9 x18).
    { unfold ir_frame. eapply rw_cells_transport; [exact FR| exact MU1| exact WM1|].
      cbn [disjoint_from cells_size csize Nat.add]. lia. }
    assert (ST1 : stk psegs m1 lo (sp + -32)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    eapply (ir_tail F fc sp lo pv S LO SPH PV SS PVA SA Q m1 rqw zf mode)
      with (x1 := x1) (x8 := x8) (x9 := x9) (x18 := x18) (v72 := Z_to_bv 64 0) (v80 := Z_to_bv 64 0) (p96 := p96);
      [exact ST1| exact MI1| exact FR1| exact ZS1| exact ZF1| exact HC1| exact N16
      | exact O8'| exact O24'| exact O32'| exact O48'| exact O56'| exact N72| exact N80| exact O96'| exact O104'
      | exact O120'| exact O128'| exact O160'| exact O7160'| exact P16'| exact P40'| exact P48'| exact P88'| exact P96'
      | exact ZFR| exact MR| exact RQR| exact PVS|].
    intros m2 a1 a2 a3 a4 a5 MU2 WM2 MI2 ST2 N8 N16' N24 N32 N48 N56 N72' N80' N96 N104 N120 N128 N160 N7160 Q16 Q40 Q48 Q88 Q96.
    apply K; [| eapply wmono_trans; [exact WM1| exact WM2]| exact MI2| exact ST2| | |].
    - eapply munch_trans; [msub MU1| msub MU2].
    - eapply rw_cells_transport; [exact C68'| exact MU2| exact WM2|].
      unfold ir_body_W. cbn [disjoint_from cells_size csize Nat.add]. lia.
    - eapply rw_cells_transport; [exact C88'| exact MU2| exact WM2|].
      unfold ir_body_W. cbn [disjoint_from cells_size csize Nat.add]. lia.
    - unfold ir_new. repeat match goal with |- _ /\ _ => split end; assumption.
  Qed.

  (* ------------------------------------------------------------------------------------------------------------- *)
  (** ** inflateReset2 *)

  (** windowBits refused: -2; only the frame was written *)
  Lemma ir2_run_bad : forall (Q : machine_state -> Prop) (m : mem) (wb za zf mode : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    ir2_pre sp lo pv S m za zf mode -> -2^31 <= wb < 2^31 -> ~ ir2_ok wb ->
    (forall (m' : mem) (z11 z12 z13 z14 : word),
       munch [(sp - 48, sp)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (-2)) z11 z12 z13 z14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 wb) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR2) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA IMG SIMG PIMG PVS.
    intros until x31. intros PRE WR NOK K.
    eapply (ir2_enter_bad F fc sp lo pv S LO SPH PV SS PVA SA); [exact PRE| exact WR| exact NOK|].
    intros m' j0 z9 z11 z12 z13 (MU & WM & MI & ST & FR & _).
    eapply (ir2_err_exit F fc sp lo pv S LO SPH PV SS PVA SA); [exact ST| exact MI| exact FR|].
    intros ST'. apply K; assumption.
  Qed.

  (** the tail of inflateReset2 from its four stores (+ 0xd0) on: wrap, reqwrap := wr and reqbits, wbits := w, its
      epilogue, the tail call, and inflateReset whole (there wbits = reqbits, so nothing is freed): Z_OK.
      [Wc] is what the window pointer cell holds (never read on this path; the piece asks for the cell) *)
  Lemma ir2_tail : forall (Q : machine_state -> Prop) (m : mem) (w wr Wc za zf mode : Z) (j0 : list byte) (p96 : word)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y1 y18 y19 : word),
    stk psegs m lo (sp + -48) -> mem_inv psegs m -> ir2_frame sp m j0 x1 x8 x9 x18 x19 ->
    rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S)] -> rw_cells psegs m (pv + 64) [C8 (Z_to_bv 64 za)] ->
    rw_cells psegs m (pv + 72) [C8 (Z_to_bv 64 zf)] -> rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)] ->
    (exists v, rw_cells psegs m (S + 16) [C4 v]) -> (exists v, rw_cells psegs m (S + 20) [C4 v]) ->
    (exists v, rw_cells psegs m (S + 64) [C4 v]) -> (exists v, rw_cells psegs m (S + 68) [C4 v]) ->
    rw_cells psegs m (S + 88) [C8 (Z_to_bv 64 Wc)] -> 0 <= Wc < 2^64 -> ir_old m p96 ->
    0 < za < 2^64 -> 0 < zf < 2^64 -> 16180 <= mode <= 16211 -> 0 <= wr < 2^31 -> 0 <= w <= 15 ->
    (forall (m' : mem) (z11 z12 z13 z14 z15 : word),
       munch ((sp - 48, sp) :: (S + 16, S + 24) :: (S + 64, S + 72) :: ir_body_W pv S) m m' -> wmono psegs m m' ->
       mem_inv psegs m' -> stk psegs m' lo sp ->
       rw_cells psegs m' (S + 20) [C4 (Z_to_bv 64 wr)] -> rw_cells psegs m' (S + 64) [C4 (Z_to_bv 64 w)] ->
       rw_cells psegs m' (S + 68) [C4 (Z_to_bv 64 w)] -> ir_new m' wr p96 ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) z11 z12 z13 z14 z15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 S) (Z_to_bv 64 wr) (Z_to_bv 64 pv) (Z_to_bv 64 w)
               x12 x13 x14 x15 x16 x17 y18 y19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR2_SET) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA IMG SIMG PIMG PVS.
    intros until y19.
    intros ST MI FR ZS ZA ZF HC (v16 & O16) (v20 & O20) (v64 & O64) (v68 & O68) C88 WCR OLD ZAR ZFR MR WRR WR K.
    pose proof SS as (S0 & S8 & SH). pose proof PV as (PV0 & PV8 & PVH).
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    eapply (ir2_set F fc sp lo pv S LO SPH PV SS PVA SA) with (w := w) (wr := wr);
      [exact ST| exact MI| exact FR| exact O16| exact O20| exact O64| exact O68|].
    intros m1 MU1 WM1 MI1 ST1 N16 N20 N64 N68.
    assert (TR1 : forall A cs, rw_cells psegs m A cs ->
       (A + Z.of_nat (cells_size cs) <= S + 16 \/ (S + 24 <= A /\ A + Z.of_nat (cells_size cs) <= S + 64) \/ S + 72 <= A) ->
       rw_cells psegs m1 A cs).
    { intros A cs C HA. eapply rw_cells_transport; [exact C| exact MU1| exact WM1|]. cbn [disjoint_from]. lia. }
    assert (OLD1 : ir_old m1 p96) by (eapply ir_old_transport; [intros A cs C HA; apply TR1; [exact C| lia]| exact OLD]).
    assert (ZS1 : rw_cells psegs m1 (pv + 56) [C8 (Z_to_bv 64 S)]) by (apply TR1; [exact ZS| cbn; lia]).
    assert (ZA1 : rw_cells psegs m1 (pv + 64) [C8 (Z_to_bv 64 za)]) by (apply TR1; [exact ZA| cbn; lia]).
    assert (ZF1 : rw_cells psegs m1 (pv + 72) [C8 (Z_to_bv 64 zf)]) by (apply TR1; [exact ZF| cbn; lia]).
    assert (HC1 : rw_cells psegs m1 S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)]) by (apply TR1; [exact HC| cbn; lia]).
    assert (C88' : rw_cells psegs m1 (S + 88) [C8 (Z_to_bv 64 Wc)]) by (apply TR1; [exact C88| cbn; lia]).
    (* inflateReset from its entry: the requested bits are the window bits now *)
    eapply (ir_run_keep Q m1 Wc w w wr za zf mode p96);
      [unfold ir2_pre; repeat match goal with |- _ /\ _ => split end; first [assumption| lia]
      | exact N20| exact N64| exact N68| exact C88'| exact WCR| lia| lia| exact WRR
      | intros (NE & _); apply NE; reflexivity| exists (Z_to_bv 64 wr); exact N16| exact OLD1|].
    intros m2 a1 a2 a3 a4 a5 MU2 WM2 MI2 ST2 C68n NEW.
    apply K; [| eapply wmono_trans; [exact WM1| exact WM2]| exact MI2| exact ST2| | | exact C68n| exact NEW].
    - eapply munch_trans; [msub MU1| msub MU2].
    - eapply rw_cells_transport; [exact N20| exact MU2| exact WM2|].
      unfold ir_body_W. cbn [disjoint_from cells_size csize Nat.add]. lia.
    - eapply rw_cells_transport; [exact N64| exact MU2| exact WM2|].
      unfold ir_body_W. cbn [disjoint_from cells_size csize Nat.add]. lia.
  Qed.

  (** windowBits accepted, no window or the window kept: Z_OK after the stores and the reset *)
  Lemma ir2_run_keep : forall (Q : machine_state -> Prop) (m : mem) (wb wr w W za zf mode wbits : Z) (p96 : word)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    ir2_pre sp lo pv S m za zf mode -> -2^31 <= wb < 2^31 -> ir2_wb wb = (false, wr, w) -> (w = 0 \/ 8 <= w <= 15) ->
    rw_cells psegs m (S + 68) [C4 (Z_to_bv 64 wbits)] -> rw_cells psegs m (S + 88) [C8 (Z_to_bv 64 W)] ->
    0 <= W < 2^64 -> 0 <= wbits < 2^31 -> ~ ir2_frees W w wbits ->
    (exists v, rw_cells psegs m (S + 16) [C4 v]) -> (exists v, rw_cells psegs m (S + 20) [C4 v]) ->
    (exists v, rw_cells psegs m (S + 64) [C4 v]) -> ir_old m p96 ->
    (forall (m' : mem) (z11 z12 z13 z14 z15 : word),
       munch ((sp - 48, sp) :: (S + 16, S + 24) :: (S + 64, S + 72) :: ir_body_W pv S) m m' -> wmono psegs m m' ->
       mem_inv psegs m' -> stk psegs m' lo sp ->
       rw_cells psegs m' (S + 20) [C4 (Z_to_bv 64 wr)] -> rw_cells psegs m' (S + 64) [C4 (Z_to_bv 64 w)] ->
       rw_cells psegs m' (S + 68) [C4 (Z_to_bv 64 w)] -> ir_new m' wr p96 ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) z11 z12 z13 z14 z15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 wb) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR2) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA IMG SIMG PIMG PVS.
    intros until x31. intros PRE WR OK WOK C68 C88 WRG WBR NF (v16 & O16) (v20 & O20) (v64 & O64) OLD K.
    pose proof (ir2_wb_wrap wb wr w WR OK WOK) as WRR.
    pose proof PRE as (ST0 & MI0 & ZS & ZA & ZF & HC & ZAR & ZFR & MR).
    pose proof SS as (S0 & S8 & SH). pose proof PV as (PV0 & PV8 & PVH).
    assert (LO0 : 0 <= lo) by (destruct ST0 as [? _]; assumption).
    eapply (ir2_enter_ok F fc sp lo pv S LO SPH PV SS PVA SA); [exact PRE| exact WR| exact OK| exact WOK|].
    intros m1 j0 z12 z13 (MU1 & WM1 & MI1 & ST1 & FR1 & ZS1 & ZA1 & ZF1 & HC1).
    assert (TR1 : forall A cs, rw_cells psegs m A cs ->
       (S <= A /\ A + Z.of_nat (cells_size cs) <= S + 7176) \/ (pv <= A /\ A + Z.of_nat (cells_size cs) <= pv + 112) ->
       rw_cells psegs m1 A cs).
    { intros A cs C HA. eapply rw_cells_transport; [exact C| exact MU1| exact WM1|]. cbn [disjoint_from]. lia. }
    assert (OLD1 : ir_old m1 p96) by (eapply ir_old_transport; [intros A cs C HA; apply TR1; [exact C| lia]| exact OLD]).
    assert (C68' : rw_cells psegs m1 (S + 68) [C4 (Z_to_bv 64 wbits)]) by (apply TR1; [exact C68| cbn; left; lia]).
    assert (C88' : rw_cells psegs m1 (S + 88) [C8 (Z_to_bv 64 W)]) by (apply TR1; [exact C88| cbn; left; lia]).
    assert (O16' : rw_cells psegs m1 (S + 16) [C4 v16]) by (apply TR1; [exact O16| cbn; left; lia]).
    assert (O20' : rw_cells psegs m1 (S + 20) [C4 v20]) by (apply TR1; [exact O20| cbn; left; lia]).
    assert (O64' : rw_cells psegs m1 (S + 64) [C4 v64]) by (apply TR1; [exact O64| cbn; left; lia]).
    eapply (ir2_win F fc sp lo pv S LO SPH PV SS PVA SA); [exact C68'| exact C88'| exact WRG| exact WBR| lia| |].
    2: { intros z13' FR'. exfalso. exact (NF FR'). }
    intros z13' _.
    eapply (ir2_tail Q m1 w wr W za zf mode j0 p96);
      [exact ST1| exact MI1| exact FR1| exact ZS1| exact ZA1| exact ZF1| exact HC1
      | exists v16; exact O16'| exists v20; exact O20'| exists v64; exact O64'| eexists; exact C68'| exact C88'| exact WRG
      | exact OLD1| exact ZAR| exact ZFR| exact MR| lia| lia|].
    intros m2 a1 a2 a3 a4 a5 MU2 WM2 MI2 ST2 N20 N64 N68 NEW.
    apply K; [| eapply wmono_trans; [exact WM1| exact WM2]| exact MI2| exact ST2| exact N20| exact N64| exact N68| exact NEW].
    eapply munch_trans; [msub MU1| exact MU2].
  Qed.

  (** the window freed, first half: the entry to the zfree hook's entry (a0 = opaque, a1 = the window, ra = + 0xc4) *)
  Lemma ir2_run_to_free : forall (Q : machine_state -> Prop) (m : mem) (wb wr w W za mode wbits opq : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    ir2_pre sp lo pv S m za P_ZFREE_HOOK mode -> -2^31 <= wb < 2^31 -> ir2_wb wb = (false, wr, w) ->
    (w = 0 \/ 8 <= w <= 15) ->
    rw_cells psegs m (S + 68) [C4 (Z_to_bv 64 wbits)] -> rw_cells psegs m (S + 88) [C8 (Z_to_bv 64 W)] ->
    0 <= W < 2^64 -> 0 <= wbits < 2^31 -> ir2_frees W w wbits -> rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    (forall (m1 : mem) (j0 : list byte),
       munch [(sp - 48, sp)] m m1 -> wmono psegs m m1 -> mem_inv psegs m1 -> stk psegs m1 lo (sp + -48) ->
       ir2_frame sp m1 j0 x1 x8 x9 x18 x19 ->
       evt psegs Q
         (MS (mkR (Z_to_bv 64 P_IR2_RA_ZF) (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 S) (Z_to_bv 64 wr)
                  (Z_to_bv 64 opq) (Z_to_bv 64 W) (Z_to_bv 64 W) (Z_to_bv 64 opq) (Z_to_bv 64 P_ZFREE_HOOK) x15 x16 x17
                  (Z_to_bv 64 pv) (Z_to_bv 64 w) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_ZFREE_HOOK) fc None m1 (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 wb) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR2) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA IMG SIMG PIMG PVS.
    intros until x31. intros PRE WR OK WOK C68 C88 WRG WBR FRE COP K.
    pose proof PRE as (ST0 & MI0 & ZS & ZA & ZF & HC & ZAR & ZFR & MR).
    pose proof SS as (S0 & S8 & SH). pose proof PV as (PV0 & PV8 & PVH).
    assert (LO0 : 0 <= lo) by (destruct ST0 as [? _]; assumption).
    eapply (ir2_enter_ok F fc sp lo pv S LO SPH PV SS PVA SA); [exact PRE| exact WR| exact OK| exact WOK|].
    intros m1 j0 z12 z13 (MU1 & WM1 & MI1 & ST1 & FR1 & ZS1 & ZA1 & ZF1 & HC1).
    assert (TR1 : forall A cs, rw_cells psegs m A cs ->
       (S <= A /\ A + Z.of_nat (cells_size cs) <= S + 7176) \/ (pv <= A /\ A + Z.of_nat (cells_size cs) <= pv + 112) ->
       rw_cells psegs m1 A cs).
    { intros A cs C HA. eapply rw_cells_transport; [exact C| exact MU1| exact WM1|]. cbn [disjoint_from]. lia. }
    assert (C68' : rw_cells psegs m1 (S + 68) [C4 (Z_to_bv 64 wbits)]) by (apply TR1; [exact C68| cbn; left; lia]).
    assert (C88' : rw_cells psegs m1 (S + 88) [C8 (Z_to_bv 64 W)]) by (apply TR1; [exact C88| cbn; left; lia]).
    assert (COP' : rw_cells psegs m1 (pv + 80) [C8 (Z_to_bv 64 opq)]) by (apply TR1; [exact COP| cbn; right; lia]).
    eapply (ir2_win F fc sp lo pv S LO SPH PV SS PVA SA); [exact C68'| exact C88'| exact WRG| exact WBR| lia| |].
    { intros z13' NF. exfalso. exact (NF FRE). }
    intros z13' _.
    eapply (ir2_free_call F fc sp lo pv S LO SPH PV SS PVA SA); [exact COP'|].
    apply (K m1 j0); assumption.
  Qed.

  (** the window freed, second half: from the hook's return (+ 0xc4) to the ret: state->window = 0, the stores, the
      reset, Z_OK *)
  Lemma ir2_run_from_free : forall (Q : machine_state -> Prop) (m : mem) (w wr za zf mode : Z) (W0 p96 : word)
      (j0 : list byte) (x1 x8 x9 x18 x19 : word)
      (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    stk psegs m lo (sp + -48) -> mem_inv psegs m -> ir2_frame sp m j0 x1 x8 x9 x18 x19 ->
    rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 S)] -> rw_cells psegs m (pv + 64) [C8 (Z_to_bv 64 za)] ->
    rw_cells psegs m (pv + 72) [C8 (Z_to_bv 64 zf)] -> rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)] ->
    rw_cells psegs m (S + 88) [C8 W0] ->
    (exists v, rw_cells psegs m (S + 16) [C4 v]) -> (exists v, rw_cells psegs m (S + 20) [C4 v]) ->
    (exists v, rw_cells psegs m (S + 64) [C4 v]) -> (exists v, rw_cells psegs m (S + 68) [C4 v]) -> ir_old m p96 ->
    0 < za < 2^64 -> 0 < zf < 2^64 -> 16180 <= mode <= 16211 -> 0 <= wr < 2^31 -> 0 <= w <= 15 ->
    (forall (m' : mem) (z11 z12 z13 z14 z15 : word),
       munch ((S + 88, S + 96) :: (sp - 48, sp) :: (S + 16, S + 24) :: (S + 64, S + 72) :: ir_body_W pv S) m m' ->
       wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp ->
       rw_cells psegs m' (S + 88) [C8 (Z_to_bv 64 0)] ->
       rw_cells psegs m' (S + 20) [C4 (Z_to_bv 64 wr)] -> rw_cells psegs m' (S + 64) [C4 (Z_to_bv 64 w)] ->
       rw_cells psegs m' (S + 68) [C4 (Z_to_bv 64 w)] -> ir_new m' wr p96 ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) z11 z12 z13 z14 z15 y16 y17
                  x18 x19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegs))) ->
    evt psegs Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 (Z_to_bv 64 S) (Z_to_bv 64 wr) y10 y11 y12 y13 y14 y15
               y16 y17 (Z_to_bv 64 pv) (Z_to_bv 64 w) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (ret_pc (Z_to_bv 64 P_IR2_RA_ZF)) fc None m (seg_rom psegs)).
  Proof using LO SPH PV SS PVA SA IMG SIMG PIMG PVS.
    intros until y31.
    intros ST MI FR ZS ZA ZF HC C88 (v16 & O16) (v20 & O20) (v64 & O64) (v68 & O68) OLD ZAR ZFR MR WRR WR K.
    pose proof SS as (S0 & S8 & SH). pose proof PV as (PV0 & PV8 & PVH).
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    unfold ir2_frame in FR.
    eapply (ir2_after_free F fc sp lo pv S LO SPH PV SS PVA SA); [exact C88| exact MI|].
    intros m1 MU1 WM1 MI1 C88'.
    assert (TR1 : forall A cs, rw_cells psegs m A cs ->
       (A + Z.of_nat (cells_size cs) <= S + 88 \/ S + 96 <= A) -> rw_cells psegs m1 A cs).
    { intros A cs C HA. eapply rw_cells_transport; [exact C| exact MU1| exact WM1|]. cbn [disjoint_from]. lia. }
    assert (OLD1 : ir_old m1 p96) by (eapply ir_old_transport; [intros A cs C HA; apply TR1; [exact C| lia]| exact OLD]).
    assert (ZS1 : rw_cells psegs m1 (pv + 56) [C8 (Z_to_bv 64 S)]) by (apply TR1; [exact ZS| cbn; lia]).
    assert (ZA1 : rw_cells psegs m1 (pv + 64) [C8 (Z_to_bv 64 za)]) by (apply TR1; [exact ZA| cbn; lia]).
    assert (ZF1 : rw_cells psegs m1 (pv + 72) [C8 (Z_to_bv 64 zf)]) by (apply TR1; [exact ZF| cbn; lia]).
    assert (HC1 : rw_cells psegs m1 S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)]) by (apply TR1; [exact HC| cbn; lia]).
    assert (O16' : rw_cells psegs m1 (S + 16) [C4 v16]) by (apply TR1; [exact O16| cbn; lia]).
    assert (O20' : rw_cells psegs m1 (S + 20) [C4 v20]) by (apply TR1; [exact O20| cbn; lia]).
    assert (O64' : rw_cells psegs m1 (S + 64) [C4 v64]) by (apply TR1; [exact O64| cbn; lia]).
    assert (O68' : rw_cells psegs m1 (S + 68) [C4 v68]) by (apply TR1; [exact O68| cbn; lia]).
    assert (FR1 : ir2_frame sp m1 j0 x1 x8 x9 x18 x19).
    { unfold ir2_frame. eapply rw_cells_transport; [exact FR| exact MU1| exact WM1|].
      cbn [disjoint_from cells_size csize Nat.add]. lia. }
    assert (ST1 : stk psegs m1 lo (sp + -48)) by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn; lia]).
    eapply (ir2_tail Q m1 w wr 0 za zf mode j0 p96);
      [exact ST1| exact MI1| exact FR1| exact ZS1| exact ZA1| exact ZF1| exact HC1
      | exists v16; exact O16'| exists v20; exact O20'| exists v64; exact O64'| exists v68; exact O68'| exact C88'| lia
      | exact OLD1| exact ZAR| exact ZFR| exact MR| exact WRR| exact WR|].
    intros m2 a1 a2 a3 a4 a5 MU2 WM2 MI2 ST2 N20 N64 N68 NEW.
    apply K; [eapply munch_cons1; [exact MU1| exact MU2]| eapply wmono_trans; [exact WM1| exact WM2]| exact MI2| exact ST2
             | | exact N20| exact N64| exact N68| exact NEW].
    eapply rw_cells_transport; [exact C88'| exact MU2| exact WM2|].
    unfold ir_body_W. cbn [disjoint_from cells_size csize Nat.add]. lia.
  Qed.
End Ir2Run.
