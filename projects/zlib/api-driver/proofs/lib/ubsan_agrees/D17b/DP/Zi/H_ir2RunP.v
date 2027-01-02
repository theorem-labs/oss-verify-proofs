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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require Import DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require U2Kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require H_reset2U.   (* image-free helpers, through H_reset2P's abbreviations *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zi Require Import H_reset2P.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_H_ir2RunP () := KReplay.lz_vm "##nMI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list00I99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees3Lib5Cells4cell00C!skZ4Step8rw_cellsC:!slU4D17b2DP5DPImg5psegs!ui25Logic2or!v'4!s@%3and00C56Stdlib6ZArith6BinInt1Z2le!sB<3add!sC<6of_natC!w#`:!v8$_size!z0>Z!ycI1C<!w$]2Zi9H_ir2RunP6I!s-$6ir_old!w79ex!|4/!z<82K!z<f1!t3B1!t3g2K!yQ<1K!uu;!s@:or!u&>3nat!t<4!sE21I4!z2&9micromega:ZM!s1';!zG%!u`$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKind!#4Y<uni!t\?4ki!wN%!t|D4K!t|L!su77EnvRing5PExpr02!stD3Op203!spE!sIF!{M>!v=$1!v|<8B!uJ&C!yM@CZ!sT$Checker_sound!{A:q01!ws=bool!~X?!sF$1!#3:9q!y<8!tt-=!tt0C!z}<4fi!u5/!#615!}T=2I4ELinuxProcessSemantics?!s<2>Riscv!sE+=machine_state00C;!#6mbreset2P7ir2_preC!#?~?7Z_to_bv!#:i=t!#:i<powC!#5:7not!u?^U!u?/U8ir_frees!#;\[Frame5munch!zA=prod!zA?!sF$1!v&=sub!uil9ir_body_W!ujbwmono!sj[3Mem7mem_inv!tVa3stk!#?-vnew!tg[6MState2MS!uQbmkR!tRb6ret_pc!z9<!#I+&2!t6[8PropExec7seg_rom!#HJ[Exec3evt!#4Tk4P_IR!#G5<moduloC!#6YX5wvi!y7]3Mem2wa!se_3mrd!xDD1!vjl8ir_enter!sxl6ir_mi!#;Y@3!u6pframe!sxmP_IR_WIN!~BaB!#P|&_transpor!#;Z34Znat5Nat2Z9is_nonneg!#?P59SatDivModCZ_mod!sP&!sW'!{o;>pow_po!t#'!#A?74True!#QK=:pow!t6C7div_mo!#QW<3mul!sC=di!#?/<=mod!u9$bound!sMAneg!sM25!v\$8PreOmega1Z;div_0_r_ext!sL>mod!sL'K!vS=1!y6[9LiaTuning9zify_doneK!#Eb?!#N#/!#J'D5Psatz06!sOK2!tLN1!#OM?3!sD@!#MOF8!sJF6!sJF3!#MIH5!#L~D4!t<F1!#32`=disjoint_from!#A'r@!#Y3$!#46,!#89nwin!usaFstk!tj,_!v%'!u|s;!#GE&ru!u#b;munch!u%%!vie!tt&9!s{%sub!tka7outside!zsF7!#8`75False!#eA\!vB&wmono!vB&!t579!t5$_ind!zLl9P_IR_FREE!syl:!sy$RA_ZF!szl=ir_afte!#QW$!#Tin_tai!#<W=eqb!sC<4land".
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
    ltac2:(KReplay.run1z (kr_t_H_ir2RunP ()) [] "#'hvp%1p%2p%3p%4p%5p%6p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18!sA%9g002;Q10Q11Q15O1O1O1pB1!t4$:Q1:Q!sI%]S1;g003;S1<g003[S1=O1g004`S1>g005fS1?f4f1f0O4g006nS1@g007HS1Ag007cS1Bp,1Sf2O2Q1Bg008?S1Cf2g008\S1Dg009<S1Ef!tR$O2S1FQ1Cp,1Sg00:ES1GQ!u6%HO2S1IO!sn$@Q1AQ1B!sO&Q1G!uy/:cS1JQ!u|'K!s,%LO1S1MO2S1N!tY&Q!t7+!sf$8O1S1OO2S1P!t2CQ1JQ14!vS%!t+%QO2S1R!t#9!s[/J!s/$!th&S!sh/TO2S1U!tHB!u;$V!sW%WO2S1X!tAE!y:3!tV'!tS&Y!tO'ZO1S1[!ta,!s<%\O2S1]!te%AQ1Bp,2pv!tC22pv!tD$[O1S1^O2S1_O2!s$,Q1>Q1?f5f3f2O4!y{%!s+%i202cspB1120i211A!s1$1g00;HS1`f3f1!tF$g00<_S1aQ19!s%$!sv%!ug/!{L$bO2S1cg00=9S1dQ1=g00=YS1ef0!zr$>^S1fQ1=O1O3S1gO4i221vpB012!uV'!t14NQ1gO4!sJA!tU,!|q$hO2S1iQ!tP'?>S1jf0O1Q!tK-k!szMVO1S1lO2S1m!tZP!x>$nO2S1o!s^FR!t&P!yd/!{+&S1pO1S1qO1S1rO2S1sQ!u\EX!tDYJQ1KO1S1t!zf,uO2S1vQ!vwO!su/Y!{Z/wO2S1x!tiS!#6X%yO2S1z!scSq!sc%{O2S1|!v3\!s%2t!~%/!uU,}O2S1~!t3I!~9$HO2S20!sWNGQ!x{$21O2S22!s_NlO2S23!sWNTO2S24!xe2!sK$4!sK,WO2S25!}G%Q1ef2!}B/O4!#4Z-!s$7Q1`f4f3O2f0!tX37Q1c!t|2!sG18!sG1!uC69!#3jE9Q1i!{AC9Q!~~E9Q!~jE9!~jF9Q!~<E9!~<F9Q!}iE9Q!}AE9Q!}$E9Q!|gE9Q!{~E9Q!{qE9Q!{\E9Q!{OE9Q!{B98Q!{5/6!{5U8f7O2!#<r$f0!t>,:!zl'!tZ6<!zfF<!zfF<!zfF<!zfF<!zfF<!zfF<!zfF<!zfF<!zfF<!zfF<!zfF<!zfF<!zfF<!zfF<!zfF<!zf:;!zf09!zfS!t64=!zBF=!zBF=!zBF=!zBF=!zBF=!zBF=!zBF=!zBF=!zBF=!zBF=!zBF=!zBF=!zBF=!zBF=!zBF=!zB:<!zB0:!#HU/26!zECQ1`f<f;!#>:6?!zK5!sG1@!sG1!u&6A!zjFA!zjFA!zjFA!zjFA!zjFA!zjFA!zjFA!zjFA!zjFA!zjFA!zjFA!zjFA!zjFA!zjFA!zj:@!zj0>!#6-NQ1`f@f?!#=l6B!zF'!tX6D!z@FD!z@FD!z@FD!z@FD!z@FD!z@FD!z@FD!z@FD!z@FD!z@FD!z@FD!z@FD!z@FD!z@FD!z@:C!z@0A!z@Q!t44E!ytFE!ytFE!ytFE!ytFE!ytFE!ytFE!ytFE!ytFE!ytFE!ytFE!ytFE!ytFE!ytFE!ytFE!yt:D!yt0B!#<z07!ywAQ1`fDfC!#<x6G!y}5!sG1H!sG1!u$6I!zDFI!zDFI!zDFI!zDFI!zDFI!zDFI!zDFI!zDFI!zDFI!zDFI!zDFI!zDFI!zDFI!zD:H!zD0F!#5:LQ1`fHfG!#<R6J!yx'!tV6L!yrFL!yrFL!yrFL!yrFL!yrFL!yrFL!yrFL!yrFL!yrFL!yrFL!yrFL!yrFL!yrFL!yr:K!yr0I!yrO!t24M!yNFM!yNFM!yNFM!yNFM!yNFM!yNFM!yNFM!yNFM!yNFM!yNFM!yNFM!yNFM!yNFM!yN:L!yN0J!#;`08!yQ?Q1`fLfK!#;^6O!yW5!sG1P!sG1!t~6Q!yvFQ!yvFQ!yvFQ!yvFQ!yvFQ!yvFQ!yvFQ!yvFQ!yvFQ!yvFQ!yvFQ!yvFQ!yv:P!yv0N!#4FJQ1`fPfO!#;86R!yR'!tT6T!yLFT!yLFT!yLFT!yLFT!yLFT!yLFT!yLFT!yLFT!yLFT!yLFT!yLFT!yLFT!yL:S!yL0Q!yLM!t04U!y$FU!y$FU!y$FU!y$FU!y$FU!y$FU!y$FU!y$FU!y$FU!y$FU!y$FU!y$FU!y$:T!y$0R!#:F09!y'=Q1`fTfS!#:D6W!y15!sG1X!sG1!t|6Y!yPFY!yPFY!yPFY!yPFY!yPFY!yPFY!yPFY!yPFY!yPFY!yPFY!yPFY!yP:X!yP0V!#3RHQ1`fXfW!#9v6Z!y+'!tR6\!x~F\!x~F\!x~F\!x~F\!x~F\!x~F\!x~F\!x~F\!x~F\!x~F\!x~F\!x~:[!x~0Y!x~K!t-4]!xZF]!xZF]!xZF]!xZF]!xZF]!xZF]!xZF]!xZF]!xZF]!xZF]!xZF]!xZ:\!xZ0Z!#9+0:!x];Q1`f\f[!#9&6_!xc5!sG1`!sG1!tz6a!y&Fa!y&Fa!y&Fa!y&Fa!y&Fa!y&Fa!y&Fa!y&Fa!y&Fa!y&Fa!y&:`!y&0^!~^GQ1`f`f_!#8\6b!x^'!tP6d!xXFd!xXFd!xXFd!xXFd!xXFd!xXFd!xXFd!xXFd!xXFd!xXFd!xX:c!xX0a!xXI!t+4e!x4Fe!x4Fe!x4Fe!x4Fe!x4Fe!x4Fe!x4Fe!x4Fe!x4Fe!x4Fe!x4:d!x40b!#7j0;!x79Q1`fdfc!#7h6g!x=5!sG1h!sG1!tx6i!x\Fi!x\Fi!x\Fi!x\Fi!x\Fi!x\Fi!x\Fi!x\Fi!x\Fi!x\:h!x\0f!}jEQ1`fhfg!#7B6j!x8'!tN6l!x2Fl!x2Fl!x2Fl!x2Fl!x2Fl!x2Fl!x2Fl!x2Fl!x2Fl!x2:k!x20i!x2G!t&4m!wfFm!wfFm!wfFm!wfFm!wfFm!wfFm!wfFm!wfFm!wfFm!wf:l!wf0j!#6P0<!wi7Q1`flfk!#6N6o!wo5!sG1p!sG1!tv6q!x6Fq!x6Fq!x6Fq!x6Fq!x6Fq!x6Fq!x6Fq!x6Fq!x6:p!x60n!|vCQ1`fpfo!#6$6r!wj'!tL6t!wdFt!wdFt!wdFt!wdFt!wdFt!wdFt!wdFt!wdFt!wd:s!wd0q!wdE!t$4u!w@Fu!w@Fu!w@Fu!w@Fu!w@Fu!w@Fu!w@Fu!w@Fu!w@:t!w@0r!w@AQ1`ftfs!#516w!wF5!sG1x!sG1!tq6y!weFy!weFy!weFy!weFy!weFy!weFy!weFy!we:x!we0v!weExfw!#4c6z!wD'!tJ6|!w>F|!w>F|!w>F|!w>F|!w>F|!w>F|!w>F|!w>:{!w>0y!w>C!s~4}!vrF}!vrF}!vrF}!vrF}!vrF}!vrF}!vrF}!vr:|!vr0z!#B%0=!vu3Q1`f|f{!#3r5p+01@!v~5!sJ4!$V{1!tx5p+01B!wKE!sM&|!sMI~!sMH!wTD!sM&2!sMI3!sMI!w]7!vH%!w`/~!{T?Q1`!sX$!wK$!#3p5p+01C!w?'!tW9E!w9IE!w9IE!w9IE!w9IE!w9IE!w9IE!w9=!$M</!we$!w<A!t,7F!vgIF!vgIF!vgIF!vgIF!vgIF!vgIF!vg=E!vg3C!vg=!z{&E!wG$!#3`9H!vs5!sJ4!$Mc1!u&9J!w=IJ!w=IJ!w=IJ!w=IJ!w=IJ!w==I!w=3G!w=DI!v}$!#3:9K!vq'!tX9M!vkIM!vkIM!vkIM!vkIM!vkIM!vk=L!vk3J!vk?!t'7N!v>IN!v>IN!v>IN!v>IN!v>IN!v>=M!v>3K!#>{0>!vA/!z+&M!vw$!~C:P!vM5!sJ4!$DH1!u'9R!voIR!voIR!voIR!voIR!vo=Q!vo3O!z/;!vl&Q!vT$!}r:S!vH'!tV9U!vBIU!vBIU!vBIU!vBIU!vB=T!vB3R!vB=!t%7V!umIV!umIV!umIV!umIV!um=U!um3S!|z1?!up,!y2&U!vL$!|x:X!u|5!sJ4!$:|1!u%9Z!vFIZ!vFIZ!vFIZ!vF=Y!vF3W!y59!vC&Y!v'$!|O:[!uw'!tT9]!uqI]!uqI]!uqI]!uq=\!uq3Z!uq;!t#7^!uDI^!uDI^!uDI^!uD=]!uD3[!{W1@!uG'!x8&]!uy$!{U:`!uS5!sJ4!$1O1!u#9b!uuIb!uuIb!uu=a!uu3_!x;7!ur&a!uZ$!{+:c!uN'!tR9e!uHIe!uHIe!uH=d!uH3b!uH9!s}7f!tsIf!tsIf!ts=e!ts3c!ts5!w;&!sE$d!z/:h!u#5!sJ4!$#n1!tz9j!uIIj!uI=i!uI3g!uI<i!u1$!y^:k!t}'!tP9m!twIm!tw=l!tw3j!tw7!s{7n!tJIn!tJ=m!tJ3k!#3t0AO4!vD+m!t{$!xg920!tY5!sJ41!sJ1!t{822!t{<21!t{3o!vG3!tx%21!t`$!x>923!tT'!tN95!tN=4!tN22!%TC3!sy96!sy=5!sy33!wF1BO4!uJ&5!tP$!wD:8!t05!sJ4!%NW1!s?0!tR17!uM1!tO&9!t7$!vs:;!t''!s9,<!s}3!%@V/O4g00@CS2C!ty6=!%W$0S2D!vy;!%H+1S2EO2S2F!sS<!%&q-S2GO2S2H!sS<!$nf-S2IO2S2J!sS<!$[u-S2KO2S2L!sS<!$JF-S2MO2S2N!sS<!$:1-S2OO2S2P!sS<!$'6-S2QO2S2R!sS<!#uX-S2SO2S2T!sS<!#i3-S2UO2S2V!sS<!#\~-S2WO2S2X!sS<!#R6-S2YO2S2Z!sS<!#Hi-S2[O2S2\!sS;!#@g/S2]O2S2^!sS<!#:3-S2_O2S2`!sS<!#4w-S2aO2S2b!sS<!}-/S2cO2S2d!sG,!|74;!~b1eO4S2fO2S2gO2S2hO2S2iO2S2jO2S2kO2S2lO2S2mO2S2nO2S2oO2S2pO2S2qO2S2rO2S2sO2S2tO2S2uO2g00@^S2vQ19Q2Dp+023p+02:Q1cQ2Bp+022g00A8S2w!uK$B!%f9$!u0$x!%rD$!}Y$Dg00ARS2yQ!s%7g00B!%fB+2z!%fO,2{O2S2|Q!%ur3N!t4&}Q1BQ2|Q!%u/3R!sG&~!sG'!%t-2X!sG%30!sG'!%rh2!sF&1!sF'!%rW,Q1;Q1fg00BPS32O1Q1<Q32O1g00C<Q1;f1O2S33g00CZS34Q1;!sB$D8S35g00D\S36!s;'EGS37g00EfS38Q38g00FFS39g00FfS3:Q!sQ&Q37Q!sG$Q!sB$GJS3;Q1;g00H5!t^$3O2S3<g00HXS3=g00I?S3>Q1;Q!s<$IbS3?!sO$bO2S3@O3S3AO4g00JES3BO7Q!t:9Q!t5$Q!sp&AQ3@O3Q3=!s7'<Q!s|&HO2O3S3CO4Q3BO7O7g00Je!sx,9O2S3Dg00KGf0f2g00L9g00LSS3Eg00M3S3F!z0$MSQ!s8%mf0f2O2Q3FO3dg00NY!uf%O8f1O3O4S3Gi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!|q$6!u,$AQ1Bf0Q1Cf0!v8&HO!%xO$CQ3H!s9$!sC&HO2S3!zF$pB1126f0p,1SO1i277__arith!t4$7O3!y}&!{j1Q1EQ2B!{?$2S3J!{:1!{/%3J!{/1!z|%3J!z|1!zq%3J!zq-!zd%3J!zd0O2eO4O4Q2CQ2FQ2uQ!~#&Ep+01k!~#&NQ2Ap+01jg00OVS3K!~#/NO2S3L!u;'NQ!}E$3M!}E8!sR$N!tU$M!u<&S3O!}H1!sJ$P!sJ'!}H6!sG$Q!sG'!}H5!sF$R!sF'!ub+S3SO2Q2wQ3OQ3S!}T%Q!}O/Q33Q!}>&Q35!{M9!{dF!{S+M!{S%T!{o$T!{Y&!siHT!|O<O!sz%U!|O+Q3DQ3G!{A%!{5%!{+%!z|2!z]&MO2S3VQ3V!z},V!z}/OO2S3WO!z}4!zr'!zt+!x_/!zt&A!zt'X!xi1!x^&X!zt1!xP&X!zt2Q!s<'!zt,R!s9'!zt:HQ2t!zt'Gp+01c!zt&!&#i%Q1jp!#Q;2S3Yp+01bQ!{11iO2S3Z!uP'iQ1DQ2zO1S3[O2S3\!{98!sZ$]!tr$\!{9+^!{91!sJ$_!sJ'!{96!sG$`!sG'!{95!sF$a!sF'!{9-b!{9&^Q3b!{9wT!zC7h!zC%c!{9Oc!sc'GQ14O1S3dO2S3e!{L&!{6U3V!zq&hO2S3f!{6,fQ3dO2Q!{+I!xZ11EQ3Y!{+'g!{+2!xQ%g!{+2_!s<'!{+0`!s<'!{+,a!s9'!{+:JQ2s!{+'Ip+01[!{+&mQ2@p+01Z!zj2mO2S3h!u6'm!#6u%i!zb8!sR$j!tP$i!zb+k!zb1!sJ$l!sJ'!zb6!sG$m!sG'!zb5!sF$n!sF'!zb-o!zb&kQ3o!zb~!zb1l!zb%p!zbOpQ!#A$$q!zRclO2S3r!zR,r!#>t%s!zUJ!xE-!#6[%@!zU't!zU2!xD%t!zU2l!s<'!zU0m!s<'!zU,n!s9'!zU:LQ2r!zU'Kp+01S!zU&oQ2?p+01R!zU2oO2S3u!u6'o!zU&v!zU8!sR$w!tP$v!zU+x!zU1!sJ$y!sJ'!zU6!sG$z!sG'!zU5!sF${!sF'!zU-|!zU&xQ3|!zU~!zU1n!zU%}!zUO}!#>L+!zR^nO2S3~!zR,~!#>6$!zOI!x?-!zO&?!zO&40!zO2!x>$40!zO2y!s<'!zO0z!s<'!zO,{!s9'!zO:NQ2q!zO'Mp+01K!zO&RQ2>p+01J!zO2RO2S41!u6'R!zO%42!zO8!sR$3!tP$2!zO'44!zO1!sJ$5!sJ'!uE$S46!zR1!sJ$7!sJ'!zR5!sF$8!sF'!u`&S49O2S4:O2Q3KQ44Q4:Q2wQ46Q49Q!#F+~!#F+$Q!zX$4;Q3=Q4;!z^N4;!#F+;T!sz%<!#F+YQO2S4=Q4=!zt+4=!#F+-TO2S4>!z~?!{$+!xp/!{$&>!{$'?!xz1!xo&?!{$1!xa&?!{$1!xS&?!xS-!xF&?!{$<PQ2p!{$'Op+01C!{$&s!#F-/!$=B/S4@p+01B!{B2sO2S4!vO&Q1sQ3[O2S4B!{B8!sR$C!tj$B!{B+D!{B1!sJ$E!sJ'!{B&F!{B1!sJ$G!sJ'!{B5!sF$H!sF'!{B+IO2S4J!{B&DQ4J!{B$FQ4I!{Bv!{+%!zL3r!zL%K!{BOKQ!#Ez&!{+V4=!zg&rO2S4L!{+,L!#Ez$!zzK!xP-!zz%4!#>M&4!#Sm1!xO&M!zz2E!s<'!zz0G!s<'!zz,H!s9'!zz:RQ2o!zz'Qfz!zw&XQ2=fy!zZ2XO2S4N!u0'X!#6v%O!zZ8!sR$P!tJ$O!zZ+Q!zZ1!sJ$R!sJ'!zZ&S!zZ1!sJ$T!sJ'!uM$S4U!z]0!sI$V!sI'!u]$S4WO2S4!s@$Y!z`&QQ4Y!s/$SQ4X!zi$UQ4W!#7,~!#7,%W!zc%Z!z1$Z!ziOZ!#F<$4[!{b7\!s}%\!#70Y!v?$]Q4]!{&,]!#FR$4^!sI&\O2S4_!{7A!{9,!y/-!#75%=!{9'`!{92!y-%`!{92R!s<'!{90T!s<'!{9,V!s9'!{9:TQ2n!{9'Sfr!{9&v!#72'!$fw0S4afq!{P2vO2S4b!uG'v!#7+%c!{P8!sR$d!ta$c!{P+e!{P1!sJ$f!sJ'!{P&g!{P1!sJ$h!sJ'!{P&i!{P0!sI$j!sI'!{P&kO2S4lO2S4m!{P&eQ4m!s/$gQ4l!{P$iQ4k!#7;vZ!zW7u!zW%n!{POn!#7;+!{7U4]!zo&uO2S4o!{7,o!#7;%!{&L!xa-!#7=%a!{&'p!{&2!x`%p!{&2f!s<'!{&0h!s<'!{&,j!s9'!{&:VQ2m!{&'Ufj!{&&xQ2<fi!zk2xO2S4q!u0'x!#7=%r!zk8!sR$s!tJ$r!zk+t!zk1!sJ$u!sJ'!zk&v!zk1!sJ$w!sJ'!zk&x!zk0!sI$y!sI'!zk&zO2S4!tn$|!zk&tQ4|!s/$vQ4{!zk$xQ4z!zk~!zk1w!zk%!#N|N4!#N|+!zk_wO2S4!#N|+4!#N|%!zkM!xa-!#6o%<!zk&5!#O$1!x`%5!#O$1!xR%5!#O$1!xD%5!#O$-!x4%5!#O$<XQ2l!zk'Wfb!zk&zQ2;fa!zk2zO2S5!#I0'z!zk%5!#Nz8!sR$3!tJ$!#Nz'5!#Nz1!sJ$5!sJ'!zk%5!#Nz1!sJ$7!sJ'!zk%58!zk0!sI$9!sI'!zk%5:O2S5;O2S5<!zk%54Q5<!s/$6Q5;Q2wQ58Q5:!zk~!zk1y!zk$5=!zkN5=!zkhyO2S5>!zk+5>!zkR!xa/!zk&;!zk'!#Nk1!x`&!#Nk1!xR&!#Nk1!xD&!#Nk-!x4&!#Nk<ZQ2k!zk'YfZ!zk&|Q2:fY!zk2|O2S5@!u0'|!zk&A!zk8!sR$B!tJ$A!zk+C!zk1!sJ$D!sJ'!zk&E!zk1!sJ$F!sJ'!zk&G!zk0!sI$H!sI'!zk&IO2S5JO2S5K!zk&CQ5K!s/$EQ5J!zk$GQ5I!zk~!zk1{!zk%L!zkOL!zkh!wl$M!zk,M!zkS!xa-!zk&:!zk'N!zk2!x`%N!zk2D!s<'!zk0F!s<'!zk,H!s9'!zk:\Q2j!zk'[fR!zk&~Q29fQ!zk2~O2S5O!u0'~!zk&P!zk8!sR$Q!tJ$P!zk+R!zk1!sJ$S!sJ'!zk&T!zk1!sJ$U!sJ'!zk&V!zk0!sI$W!sI'!zk&XO2S5YO2S5Z!zk&RQ5Z!s/$TQ5Y!zk$VQ5X!zk~!zk1}!zk%[!zkO[!zkh}O2S5\!zk,\!zkS!xa-!zk&9!zk']!zk2!x`%]!zk2S!s<'!zk0U!s<'!zk,W!s9'!zk:^Q2i!zk']fJ!zk%20Q28fI!zk120O2S5^!u0&20!zk&_!zk7!sR%`!tJ$_!zk+a!zk0!sJ%b!sJ'!zk&c!zk0!sJ%d!sJ'!zk&e!zk/!sI%f!sI'!zk&gO2S5hO2S5i!zk&aQ5i!s/$cQ5h!s/$eQ5g!zkv3<!zk$C!zUN3C!#f:;^!{K%j!zkSf0Q3I!z`+3I!#f/-^O2S5k!zj12pv!zk;!xa-!zk&8!zk'l!zk2!x`%l!zk2b!s<'!zk0d!s<'!zk,f!s9'!zk:`Q2h!zk'_fB!zk&2Q27fA!zk2!xt$m!u0'2!zk&n!zk8!sR$o!tJ$n!zk+p!zk1!s:$q!sJ'!zk&r!zk1!s:$s!sJ'!zk&t!zk0!s9$u!sI'!zk&vO2S5wO2S5x!zk&pQ5x!s/$rQ5w!s/$tQ5v!zk}!z3121!z3%y!#6XNy!{%+!zkX!zX$2!yk$z!#6W+z!zu%!zkN!xa-!zk&7!zk'{!zk2!x`%{!zk2q!s<'!zk0s!s<'!zk,u!s9'!zk:bQ2g!zk'af:!zk&3Q26f9!zk23O2S5|!u0'3!zk&}!zk8!sR$~!tJ$}!zk'60!zk13O2S61!sJ'!zk%62!zk1!sJ$3!sJ'!zk%64!zk0!sI$5!sI'!zk%66O2S67O2S68!zk%60Q68!s/$2Q67!s/$4Q66!zk}!$+{Iq!zJ\!$+b&3s!z8O!x--!z8&6!z8&69!z82!x,$69!z81!ww%69!z81!wi%69!z8-!wY%69!z8<dQ2f!z8'cf2!z8&4!#dz+2!#dz/6:f1!zO24O2S6;!uG'4!#dz$6<!zO8!sR$=!ta$<!zO+>!zO1!sJ$?!sJ'!zO&@!zO1!sJ$A!sJ'!zO&B!zO0!sI$C!sI'!zO&DO2S6EO2S6F!zO&>Q6F!s/$@Q6E!s/$BQ6D!zO|!#tA'!#\wG<!#dd'!zZX4!#U#+4>!#dY$!zbM!xA/!zb%6!#M;&6G!xK1!x@&G!zb2?!s<'!zb0A!s<'!zb,C!s9'!zb5!zN&5Q2ef0!z725O2S6H!tt'5!#5`$6I!z78!sR$J!t6$I!z7+K!z71!sJ$L!sJ'!z7&M!z71!sJ$N!sJ'!z7&O!z70!sI$P!sI'!z7&QO2S6RO2S6S!z7&KQ6S!s/$MQ6R!s/$OQ6Q!z7}!#tGH!#t9$!z+Y!#sp%4^!y|O!x--!#5`%e!y|'T!y|2!x,%T!y|2L!s<'!y|0N!s<'!y|,P!s9'!y|5!s$C!$i9%<p+02;O2ei283C18!uz$8i293C17!s3$9i2:3v!s3&:f1f0O2i2;1xn20010!s#$12112;000i2<1H!sP$<!sP%n21!sK-!s/%!sF%i2=3C16!s3$=i2>3v!s3&>!s`'!t,&1!t,,!t$21!t$;?3C1!x=%?i2@3v!s3&@!t$eA3C1!$c=$Ai2B3v!s3&B!t$eC3C13!s3$Ci2D3v!s3&D!t$eE3C12!s3$Ei2F3v!s3&F!t$eG3C1!$\P$Gi2H3v!s3&H!t$eI3C1!s3%Ii2J3v!s3&J!t$eK2C9!s2$Ki2L2v!s2%L!s~eM2O!|L%Mi2N2v!s2%N!s~eO2C!}2%Oi2P2v!s2%P!s~eQ2C!|~%Qi2R2v!s2%R!s~eS2C!||%Si2T2v!s2%T!s~eU2C!|z%Ui2V2v!s2%V!s~eW2C!|x%Wi2X2v!s2%X!s~eY2C!|v%Yi2Z2v!s2%Z!s~e[2C!|t%[i2\2v!s2%\!s~K0!s~4i2]3OLD!sM$]i2^2TR!s2$^i2_3p9!y-%_i2`2m'!s2$`i2a1m!s1$ao").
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
    ltac2:(KReplay.run1z (kr_t_H_ir2RunP ()) [] "#-,_p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3p'4g00P0p-0pB1000g0000S1!s-$SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;Q10Q11Q15!sY%;O1S1<!tB%S1=g002]S1>Q!s%6:!s%zg00Q7S1?p,2spp,2lop,2pvp,1SfUfPfOfNO8g004`S1@g005fS1AfVg008?S1Bp,1Sg00:ES1C!v3+:cS1D!s4$!v9&EO1S1FO1S1GO1S1HO2S1Ig00=9S1Jg003[S1Kg00?>S1Lg00RHS1MQ19fRO2O1g00>^S1NQ1KO1O3O4Q1@Q1AfWQ!tN%Q1CQ!w0%OO2S1PQ1JQ1KQ1LQ!sk%UO2O1Q!sf+S1Q!si+X!si/!xD%D!wd&O1S1RO1S1SO2S1TQ!s\-Y!s\5!s_%!u^$U!sd%O1S1VO2S1W!t^%g00=YS1X!tc&X!tc1O4g007HS1Yg007cS1Zg00O8S1[fYO2S1\g00RnS1]fYg00SJS1^!tL'!w&&_Q!uu%`O2O2Q1YQ1ZQ1[fXO2Q1]fXQ1^Q1_!sZ$D!s%-!sc&aO1S1bO1S1cO1S1dO2S1e!so1Z!so%ZQ!s?-\Q1]fY!s8&g00SgS1fg00T@S1gf]f\f[O3!x/$<_S1h!z3'!vc$`!vc/!|@$iO2S1j!x++f0!w|1kO4i201vpB0120O2Q!sw2aQ1jQ1kO4!sG%g00;HS1lfafYO2Q1=!{_5URS1mQ!z@$VV!|w%O2S1ng00W6S1o!s9%g00WVS1p!|0$!t|$!~9$qO2S1r!s;$O4S1s!u-$nQ!s\'Q1T!y<;4!y5't!s,%uO2S1vO4S1wg00X3!}7+O2S1xO3O3S1yfhf5O3g00YFS1zQ1Afif6!s7$ZJS1{Q1Af7O2S1|g00[NS1}Q1Af8!~/'!tr%~!vH&9!tk$!|31jO2S20!zQ4\PS21f:fifeO3fog00]gS22g00^iS23fe!se%!t1%2S24fdfcfbfaf`f_f^!sD%Q1[O2S25f:f9f8f7f6fXfWfVfUfTfSfRfQ!#3o$fMfLfKfJfIOOp,1Fg00_kS26feO1p,2fcg00a1S27Q1:O1S28f;g00aSS29Q1AO1O7O1!#6K$!s+Ai213z15pB1121i223z14!s3$2i233z13!s3$3i243z12!s3$4i253z11!s3$5i262m'!s2$6g00b\S2:Q1AfdQ22Q23fZQ24fY!u[/!vE+pvO2S2;!uk7fHfGfFfEfDfCfBfAf@f?f>!v%%!sf%g00c]O2S2<!v,$Q28fcQ!us,3!u[/f0!|%,c!|%'Q1lfdf\!{v7Q1mQ1yfkf5O3Q!yx%lf6O3Q1|Q!yP@mO2S2=!yP1Q!yK$lfhO3fr!v3&hQ24fgfffe!y:'Q!y%0[fZ!vR1!vB1!u~&26fh!x|&Q28f;Q!xjR!xc%!x\%!xU%!xN%!xG%!xA%f@Q!#;W8f!{>%O8Q1YQ!|q%g!|q/!s=$!}B$g!#5x%!vT$g!~h$2pv!~i1a!~f&2>O1S2?O2S2@!v{'!#8u%!~d&2A!#5a/2B!t9&!t+3OO2S2C!sj2fb!#9a2!sb8uO2S2D!sb3a!sb>!#53$!sV'2;O1S2E!y43`!sg2!si'YQ1]Q1[fb!#9M$bQ!#:W,!sB'a!sB%aQ!#:s0!#=A-2!#:g&!s8+c!vr%F!#<t&!w''GO1S2Hf`O2Q1Zf`!#;P,!ss1!s`3O1S2IO2!s$3Q!~P%i!{C&_Q24f^!#;9$!{-%Q2;!#5:@!~M/!{C'!~6,h!~6/f0!z+&i!z+9j!z+/jQ2@Q!y91jQ!y+5e!#AL12J!sX2!xz4dO2S2K!x};j!x}-!xu5c!xuBe!xY%e!xY&S2L!sE0d!sE%d!xx12Hfc!x=%cQ!wj8!v?+k!v?/k!v?5k!v?6f!{a=kQ2DQ!vO1k!uu:!vO2!un3f!uO%f!uO-!uq&!uU$!un$Zfd!uU6!z?&m!z?&cQ24!#<f+f]f\Q2;!#6RB!zG,!z?5l!z?3!vg$m!vg/n!vg5n!vg6i!z$3M!sX2!z$4hO2S2N!wD;n!z$@g!z$Bi!w8%i!z$+O!sE0h!sE%h!z$4g!wQ%g!wQ7!ti+o!v05o!v00!#BA2!sN0DQ!v91o!yj;N!uX@!~l$]fj!yj/O!u?,!uX$Zfh!u?4!yh&q!yh&gQ24!#=D-f`Q2;!ys'!ypE!yh5p!yh3@!t=&!vQ3r!vQ1!#?B/S2P!sQ2!yT4lO2S2Q!w-;r!yT@k!yTB!{f$]fm!yT+R!sE0l!sE%l!yT4k!w;%k!w;5!tg+s!|I6n!#42<s!yF$!v'0s!yF;Q!uJ@n!u'%n!yF/R!u1,!uJ$Zfl!u12!yD&u!yD&kQ24fjfifh!#Cj&Q2;!#J%-!yLA!yD5t!yD8u!vC6pO2S2S!y;1T!v6/v!vI$!s91!xt@o!xtBq!vP%q!xt+U!sE0p!sE%p!xt4o!vi%o!vi3!te+w!{56q!xr=w!x_;S!u5@r!tn%r!x_/U!tt,!u5$Zfp!tt0!x]&y!x]&oQ24fnfmflfk!xe%Q2;!#IT0!xe?!x]5x!x]8y!v-6sO2S2V!v1;z!v1;V!v1@u!v1%u!x@+W!sE0t!sE%t!x@4s!vJ%s!vJ1!t\+{!y}@t!y}Bv!tD%v!wn/W!tJ,!tc$Zft!tJ-!wl&}!wl&sQ24frfqfpfo!wt%Q2;!ww'!wtE!wl5|!wl8}!u\@v!u\By!u\%y!wA+X!sE0x!sE%x!wA4w!uu%w!uu/!s_/z!s_%z!v\/X!se,!s~$Zfx!se+!vZ%p+01B!v]&wQ24fvfuftfs!ve%Q2;!vh'!veE!v]4p+01A!v`3!t}'|!t}%|!u}+!uA$!s+%!u$%{!u$%{!u$,!ue/}!sf%}!vF4!t#$Zf|!s]&!u],F!u]&{Q24fzfyfxfw!ue%Q2;!uh'!ueE!u]8E!u]:p+01@!tx$!s0$!t{3!sE+Z!sE%!u%%p,2SS!si,!#Rr%ZQ1Yg00MSS2[!#`5$dkS2\p!#_Y&5O1S2]O2S2^Q1[O3S2_Q1Z!#_{:!s2'!#T;$`!#O^$a!#Ok-bO2S2c!#dv3UO1S2d!sI%eO2S2fO2S2gO2S2h!z4&ZQ2h!w=,K!w=%!x{&4!u_$f~f}f|f{fzfyQ2;!wP,!wMC!wC8J!wC2!tO%1YQ2_Q2g!tX,O!tX,E!tX&Dp+01C!{k$!to$!tl+Q2;!to'!tlE!td8N!td3_Q2gp,2PV!xI-!#^^%i!t|$[Q1>Q2\!#WG$!x9%j!x9&k!x9'!#YL08!wN%lO1O2!yr$S2mO2S2n!wP&iQ2n!uv,T!uv,J!uv&Ip+01!zE$Gp+01F!v:$!v7,Q2;!v:6!v7C!v,8S!v,3!tj$1YQ2kQ2m!ts,X!ts,N!ts&Mp+01Lp+01Kp+01Jp!u/1!ts&!u23p!u/M!u#8W!u#3!tv$!}p%!x%$loO2S2o!s9%!#jL%!wI$pQ1>!s<+lof0!#4Y$0!#g\%O2S2q!sF$f!xb$<g00eKS2r!ux&\g00fHS2sf1O1O3Q27Q1;O1S2tO3O1Q1hQ1;Q1;!sb+gGS2u!sb&]Q2sf2O1O3g00hGQ1;f0O2S2vO3i271bpB0127O2O2!#gA&81apB1128O2Q2of_Q!uH%!u;%!tv1Q!tq+_Q!tl,!td7Q!t_+`!t_+Q2vO3!tN3!tI'f1i292_H!sF$9i2:1!s1%:f1f0O2n20110!s#$12!s/&Q2og00hip,1F!w~$!#cH5p,2LOp,3SPH!}0$p,2SSp,3PVAp,2S!w5%p+0!#7O$Vp+01Up+01Tp+01Rp+01Qp+01Pp+01Op+01Np!zNEp!zK[!#hs'g00j;!uE7+01^f2p!tu'!ta,!t>$Yp+01Xp+01WO=!x#$mQ1!#q\$sQ1NQ1nO1S2wO3S2xp+01_f3O3!sN$z!xF'!s8+{Q1Af3!#:I%}!s3$!tZ$!#43$spg00kKS2y!#r|$2zO2S2{O4!#:B$kiS2|!sM$f!~#$!vw$!vc,GO6!s}$@!s}$!#Rn43!#Lc4p+01ZO2S2}!#G/:3!#Ga4!v2$!#Jl4!sU%!#CJ>!vf$!#CM4O!#L2,!#??-a!#4a+W!sg%Q2{O2S2~p!yl5!x3$RQ2;!sP'yQ2GO1O2S30!s9,1!#{/&O2S31f3Q2}!xf%!z53Q2!tQ$!z3Q!#pr1m;O2S32!#Ft'4!#@[2mQ!yG%a!#p;$!yG-b!#pA$!yG'6!yG/6!yG%!y,&Q!y$'6p!zi'!v%%!uB$!y$/6!y$56!y$9]!#_P133!s[2!y$7\O2S34!y'86!y'C[!y'D!v;/cf7!v;&|!v4,7!v497p+0!#D4$!y<,K!v4/7!v457!v49^O2S35!|6;7Q2DQ3!uj,7!uj:!vA2!u`2!{c,e!{c,[Q!{X%Zp!#4;0p+01VQ2;Q30Q31f7Q35!xt%!#6V2!{3&!#6T\!{?&!{2-8!{23!wc'ef9!zx/:!zx/:!wj9:p+0!#I?$!uI%p+01N!wj/:!wj5:!wj9!#sn1S36!s[2!zx7`O2S37!zx8:!zxC_!zxA!v#,;!v#/;!v#9;p+01^p!xO0O!v#/;!v#5;!v#9bO2S38!zk;;!zk$6!u]+;!zk;7!uS=!zi,i!zi,_!zi&^!xA+!#>E+Z!zi,;Q38!xe%!#7b,p+01Q!zi&!#>S_!zl5<!#nC7=!wY/>!wY9>p+01ap!u:+p+01R!wY/>!wY5>!wY9!#v$239!s[2!zZ7dO2S3:!zZ8>!zZCc!zZ?!up,?!up,S3;!us/?p+01bp!x40S!us/?!us5?!us9fO2S3<!zN;?!zN$9!uQ+?!zN;:!uG;!zL,m!zL,c!zL&b!x3+`p+01_p+01^!zL,?Q3<!xW%!#6V,p+01U!zL&!z^-p!#F5S!zL5@!#}&7A!z?9Bp+01ep!u,+p+01V!wJ/B!wJ5B!wJ9!#v?23=!s[2!z?7hO2S3>!z?8B!z?Cg!z?=!uY/Cp+01fp!we0W!uY/C!uY5C!uY9jO2S3?!y};C!y}$=!u7+C!y};>!u,9!y{+21!y{,g!y{&f!wo+dp+01cp+01b!y{,CQ3?!x;%!#5h,p+01Y!y{&!z5-p!#5o5p!z7@!y{5D!#Sm2!w3&Ep+01hp!{|0Y!w3/F!w35F!w39m!yf3@!s[2!yf7lO2S3A!yf8F!yfCk!yf;!tD,G!u45G!u49nO2S3B!yA;G!yA$@!tj+G!yA;A!t`7!y?,5!y?,k!y?&jp+01i!wM+gp+01f!y?,GQ3BfFp!#4[0p!#W&$!y?$!yQ-p!#4b5p!yS@!y?5H!#kR7I!vf5J!vf821!xt3C!s[2!xt620O2S3D!xt8J!xtCo!xt9!tB,K!tw92O2S3E!x_;K!x_$C!tU+K!x_;D!tK5!x],9!x],o!x]&np+01mp+01lp+01kp+01j!x],KQ3EfJp!#3=0p!#R\$!x]$!xo-p!#3D5p!xq@!x]5L!x]8M!vQ94O2S3F!xM1G!vT/N!vT$G!vT+N!x'B23!x'7!sv,O!yE95!#Vl9O!wk;F!t33!wi,=!wi+23!wi%22!{-$!zV$p+01op+01n!wi,O!tW,6O2fNp!}q1p!#Nl$!#QQ$p!#?U:p!x/E!ws5P!ws8Q!vC97O2S3H!vF8R!vF;H!vF41>g003;S3I!s<$!sg%p+02Af1f0O4S3Jg006nS3K!w}$Zp,1Sf!|j$L!#jk$f2g008\S3Mg009<S3Nf1!#Yi&OQ2cO2S3P!xc&Zp,2pvf!}u$ZQ3O!#kR-2`O1S3QO2S3RO!t/$SO2S3Tg00nMS3UQ1A!#Y6$2CfWf3f2f1fQfMg00o^Q3Nf2O1O1S3V!#h#$Q3M!s;-WO2S3Xg010CS3Y!v<$2]O2S3Z!#hU&1S!tb%1[!s@&[!s4'^O2S3\!$IC-S3]g0114S3^Q1_Q2eO2S3_!#nJ$Q1_O2S3`!sd'!$?H$!s1$f!#f+,!sl$a!sK&!sY%bg011\S3cg0128S3d!t&%f1O3pB0000i2;2HapB012;S3eQ3bQ3c!t6'!t'/!sF$fQ!tl%1OO2S3gQ!ta+1O!ta+1`!ta3h!s|&!tL%1O!tL,!tF'i!tF0!sh0!sF$j!tF'dO2S3k!tF-d!tF,e!tF3l!tF1d!tF5m!tF1e!tF3nQ3Y!#rQ,3o!#mw'pvO2Q!x>,jO2S3p!tM1qg012\S3r!sh/s!#kx&>Q2]!#sG$3tO1S3u!s<%!zx&Bg013=S3vQ2]g013ZS3w!sm/xO2!tC$!$S-&S3yg0147S3z!sM/{!y='!s4$|Q1YQ3pQ1]Q2j!s:$!uf'S3}g014^S3~!se-40!sQ$!tu$2S41!||$!s7$2j!{?%!#uZ$!sm,42g015ES43!sm/4Q3t!uj&3x!uj$!sU'5g015kS46!sU/7!sU,2j!w1%!sW+8g016QS49g016mS4:!s_/;eS4<Q4;Q3r!}D,4=Q!vz,1SQ1BQ!vt$Q3w!sK->O2!}K$!t8,?Q3z!sG-@Q!v]&\!uy$^!v]14AQ3~!sT-BQ!vL0^!vL&^!vL2CQ43!s\-D!uo,4>!vF0EQ46!sO-F!v@-^p,1S!sP,GQ49Q4:!sS-HeS4IQ4Hp-0!s%%Q!$kY5Jg00BPS4Jg0189S4Kg018eS4LQ1>g019NS4M!#7}$ARS4NQ!s%Cg00B1S4OO1O1S4P!s,%QO1S4RO1S4SO1S4TO1S4UO1S4VO1S4WO1S4XO1O2Q!tE$Q!t@$Q4RO2S4Y!s4'OO2S4ZO3O3g01:7S4!zY$\Q1JQ4JQ4K!sb1XO2S4]!s:'Y!sC1PO2S4^!s4'NQ!t|$2S4_O3S4`O3O3Q!t+%a!t+'!s/+!t>;VO2S4b!s:1TO2S4c!tR-^O3S4dO3S4e!t1+f!sw4!u++!su+cQ!td%!s[&!tQ:WO2S4g!sc-!s=%UO2S4h!uK-i!sf'f!s/4!tR5g!t21SO2S4j!t]$S4k!s{-l!si'l!s{=!sr+hQ4e!uD4i!sh4!s_5jQ4d!u}=]Q4k!t_+m!sE'!s/~!s/INQ4J!#AW%!s$^Q3I!sn$g01:cS4n!uh$n!}P%C<S4oQ1>f4O2S4pf2g01;AS4qQ1>O1O4S4rf1!sT%Q!sO%5O2S4sf3!s5&6O2S4tO4O4g00CZS4u!s`$g01;_S4vg00D\S4w!s;&0EGS4xg00EfS4yQ4yg00FFS4zg01<CS4{Q!sQ&Q4xQ!sG$Q4zg00D8S4|!sB91<gS4}!sB7f8O6S4~g00FfS50!t%:GJS51!v'%I?S52!s1%H5S53Q1>Q13O2S54Q!s4&!#wm%2S55O3S56g00HXS57Q!s_$!sL'aO2S58g00IbS59Q1>Q2bO2S5:O3S5;!vI$JES5<O7O7Q!uO9Q!u#9Q!tz$!t6'EO2S5=Q57Q54O4Q5<O7!s^B6Q!tz,=Q!tj%3QO2S5>O3S5?!sl&!tg$27Q4yO1Q4v!sx8!ws9!tNB?!tN$8!t{I;!sS$=!tb+!t`~!v#$!$;Z/!s%12lO!$dD1O1S5@O2S5A!uCI!t0C!s%0!$fX1!$zG'5BO1S5CO1S5DO1S5E!td5!tn/FO2S5G!vd~!vd+!wq%!v%JG!xs0!t`E!stG!{w%4O2S5H!t#&S5I!t$a!uK%!su'!z<~H!vVI!uZ%D!#41'J!xHS!#3pV!zv%[O2S5Kg01=KS5L!}x-!#6y99O6S5M!tazKQ5L!un,!tQ;:O6S5N!ytc!#6%$H!}v6!}B%OO1S5PO1S5QO1S5RO2S5SO3S5T!wc$J!yS4|!ySm6Q57g01>2S5U!s7$J!tu'qO2S5VO3!ynIJ!#98/O!sz$U!sW7O5S5WO7O8!s$5g00Je!sZ,zO2S5Xg00KGf0f2g00L9g00LSS5Yg00M3S5ZO2Q2[Q!s6%mf0f2O2Q5ZO3dg00NY!z5%f1O3O4S5[i2<4__ffpB212<i2=8__varmap!s8$=i2>5__wit!s5$>i2?4__x1pB012?i2@4__x2!s4$@i2A4__x!$?b$Ai2B4__x!%/\$Bi2C4__x5!s4$Ci2D4__x6!s4$Di2E4__p!sz%Ei2F4__p!sz%Fi2G4__p!sz%G!#MM>3KQ1Yf6Q!#]I$0f!~$$\Q1Bf5!#>d%]!#g|'Zf4!$D[$ZQ!sI%4!#=C%^!#n=%3K!sn&5!s?&_!$6q$!s:$6!sv$f5!sP16!sP&`Q5!$Px$Q5Ff6O2S5a!sM/8!sc$!sJ/8!te%!s2$7O2S5b!sQ&:!t6%8!se/:!t4$f9!sX$f8f:!uJ+]Q1[f<O2S5cf>!s:%5cf@!u++<Q5RO2!$-5&!sw,!s8%pf<!{D$!s~%<!s~&3c!#Ze0!s+V12?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$Gf0Q2nQ2h!#bj&IO2S5dp!$E=$pv!$zI+!#a9%H!#='$efIfFp,3PVSp,4PIMGp,4S!s,$3!s+$2SA!$Ei+S!$E~&LOOCi2H7__arith!{M$H!vA0H!t6&GO1!#8n$fQ1r!vG$!#w$$H!vJ+ei2I3H10!sk$Ii2J2H9!s2$Ji2K2H8!s2$Ki2L2H7!s2$Li2M2H6!s2$Mi2N2H5!s2$Ni2O2H4!s2$Oi2P2H3!s2$Pi2Q2H2!s2$Qi2R2H1!s2$Ri2S2H!tF%S!s+$:i2T7__sat9!t9%Ti2U!s7&!tV%Ui2V!s7&!ts%Vi2W8!s7$10!sq%Wi2X!s8'!t7%Xi2Y!s8'!tU%Yi2Z!s8'!ts%Zi2[!s8'!u9%[i2\4cstr!s4$\g01?9S5gQ2xf3Q3WO3eO:i2]2HA!~F$]i2^1C!s1$^i2_2cs!s2$_i2`1!sH%`!~P$!#iH%3JQ3T!#j7%Wf3f2O4!zC4_!s+$`g01@ES5hp+02@fTp+028!sq/!#j;'B!#j;$!#3\$Q!#j$$3OQ1j!~S+!$QV$!$[;'!#:J$iO2S5j!#iu-P!sW2vf2O2S5k!sF'W!sw;12Q5Q!{@%lO2S5m!s|$3PO2Q3S!#4U$O2S5nf4!#jI$Q3VQ3XQ3ZQ3]Q3_Q3aQ3eQ3fQ3gQ3hQ3iQ3jQ3kQ3lQ3mQ3nQ3oQ3qQ3sQ3yQ3{Q3}Q40Q42Q44Q45Q47Q48Q!#`Q$4=Q4?Q4@Q4AQ4BQ4CQ4DQ4EQ4FQ4GQ4IQ4H!#740!#Sf$!#R~&!#RE&rf1!#R;%3O2S5oO4S5pQ!#R7%!#D+Q!#@nW4Q57Q55!#FE'q!#@2G5Q5JO3S5r!#OI,4!#>O&!x_$sO3S5t!#D]+!u&o!t>1!yw%uO3S5v!uC2w!soB!u58OO2S5xO3S5y!u5~!u5+1uO2S5zO3S5{!u52|!u5WVO2S5}O3S5~!wD~!wD,lO2S60O3S61!u5162!u5Q:O3S6!#Dt&S64!#WUZH!tU0!tRNHQ5>O3S6!sa'O7S66!#WF$!#G{-!viQqQ!u@$!so$8Q5XQ5[pB212<!s+$=!s+$>!#Dh$!#D`$!#DX$!#DP$Q!#CS3Q1Z!#CN$!#<v%1f2O2S67Q1Bf0!}1%68!#6=2f0!|3$f1O2S69Q1ZQ!sW+OO2S6:!sW6!zU$6;!sZ%<!sZ0VO2S6=!t37l!t3'>!sW/2bO2S6?!#Bt'Zf3!u8'!sI%3!#DU$6@!#7i&!t&0!uZ%!t3&2f3O2S6A!ur$!t$&B!t$-4!sR'6AQ!#F8&!#BV@f0!#qY$5efIp,1SfFO!#?V$H!tP+!s=$H!#Eg%fQ2c!t?,!#}q$!sB,!#}\$O2e!si$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$!#@A%!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$!ys%\!%S_%]!#>n$!#>h$!#>c$p+01KO5Q1l!#>%%O2f1Q1IQ!$-E4=!$4c16Cp+01Zg00A8S6D!v:,Q1IO2S6E!wj%Q1IQ3MQ4QO1S6FO2S6G!vQ5!sY&H!wq$G!vU&!#=?~!#=?C!#=62oQ1>!{3%I!#<~+!#<P\!#7L1HO2S6JO3S6K!#4WH!sf$6K!#Ur,4O1S6LO2S6MO3S6NQ57Q!#6>'O7!#3r@!sk$!#3T$!~4&!t`$O!|w'Q6OQ!t'%PQ!}q%!|N%f0p,1SO!#Fw$HQ1YQ!xe/!sX%Q!x]&!{j~!{jAO3!}q&!zQ23NQ6C!#Kw%6R!zS-!zF&R!}u,!$2t'U!uN$CO4f2Q!%^/,p+01O!|+1Sp+01NQ!|#1jO2S6T!tT'jQ!{w%U!{w7!sQ$V!tW$U!{w~!{w[!{mit!{TN5tQ!{A%W!{A\68!{7,8!z]&X!{7C!wu/!sX$Y!{7~!{7R!tj-!{7&S!{7'Z!{7/!y^%Z!{76V!uN$SO4f3Q!%kF3p+02AO2S6[!{B1!$<~$!{B2PO2S6]!t_'P!{B&^!{B7!sQ$_!tb$^!{B~!{B~!{BFy!{BOy!{B$!{?]:!{?,:!ze$!{<C!wo/LO2!{9~!{9R!tg-!{9&\O1O1S6`O2S6a!{</!yX%a!{<6W!uN$\O4f4Q1TQ!zo9TO2S6!#b$%!sL$!zo$c!zo7!sQ$d!t=$c!zo~!zo~!zoF!#?z1SO2S6eO3S6f!#?zNf!#7L%g!#?ga!tM$h!{=,h!{=H!x=/LO2S6i!{@~!{@R!tj/!{3$j!{3/!yt%j!{36X!{%%O4f5Q!%z1&!$L4/D!#Hh2k!{U7WO2S6l!tR'WQ3MQ4U!#8z$m!{Z7!sV$n!td$m!{Z~!{Z~!{ZF~!#7KN~!|%&2]O2S6o!#7V^=!{?,=!sv$!{?C!x#-!sU$!{<~!{<Q!yh13NQ6k!#?i&p!{F/!y`%p!{F6YQ1WQ6kO4g01Af!%5Za2GfZp+02E!|#$p+02Cp!$Wh$~p+02<p+02;p+02:p+02!|M$8!$W]+Y!|c,@O2fXp!$X89!$]22p!$b}5p!$iR5p+01af2f1f!sr$!$Wy,fL!%61&fQ!sg$2Gp+02F!uB$!%:5$!%5X'wQ2wO3S6qf]f2!%xA'^!%5G${Q1Af4O2!v{&5!%xE4p+02J!$[d4!#lQ1fc!$Wc%6r!#rF%3OQ1TO2Q5kO2S6sQ!$VM$6qfef:!$VJ%7f6!#k'~!#k'O!#k$8oQ1>!#^c$tf1Q5oO4!#j}Y!#37@!$:K-JQ!#<5$u!#3rNJQ5zO3S6!#i:$!$%W&S6wO7S6x!$'ZB6xQ!$%d$!#bAL!vX,!x\%!#~4$2!#<w%y!#4^&f2!#aB%zf0O2S6{O!#{s,!#`N&!sZ%|!sZ+3!sZ&}!#Y8$~!#{~2!#_p1!#5U$Q!#zM$O!#uv$!#yf,5f!zF%1ZQ1v!#yQ$S70!#yT$!sR$!#_N~!#_N?Q5gQ6q!#wW+!#_\:!|{/6rQ6s!}%&:!#wA@Q5hfbf7!~v$!}f5d!#w6%!#uF~!#uFN!$,`'!$T8@!$L<0!$O0-_O!$N$'71!sP4]!$Mn,!$P?'Z!$JU%!$M@,!sa6g!sa7_!sa5!$QT8Z!te-!t3+!s/8!$Lr8!#4@2!s+%pf2Q4tO4!$Ky+sf3Q!$L;'!#4U[!$7[:~!#4oO5sO3S7!#@x,!#o]QM!t<QxO3S74!t<[6wQ5N!#u<wJQ60O3S75!#7;/!$=\:;O6!$M:_5BO2S76!t:1!vfL76!#tn$77!vf+!#tk4!#;8l77!tI$J!#;&Q:O3S78Q57Q76!x^,!tn}!$I]N!t`~!t`$8!t`T!v}+S79!$DLE!$Jb`!tn&!$JbK!{NW!$G5$!uL,:!|Z;<!|Z$!tQ|!xY+!tN;=!tNG!t7A!$G|$=!vm36x!$Eh4!#~WR!s+$!$7t$D!s+$E!s+$F!s+$Gi2a4__p!#xR$ai2b4__p!$DU$bi2c4__p!$DU$c!#=IG3!$D4+!#DR'iO!#};,f7!sB0OO2S7;!sE,Q6{!$BO'Y!#E''5lO2S7<f0!$BY&YQ1Zf5!$Dr,5_O!#~N2ZQ5`!%Zx$!#E=%2bO2S7=f6!sI-1Bf7!$#8$7>!$DC$5b!sf,]!$DV-5O2S7?!sH$!s`+!$DO'1!$D0&8O2!$C{$YQ5cfB!tM+;Q5RO2S7@f<!tK/9!%NO$Bf;Q1S!#Rm$!sU&1u!uc%!$D0]!$D&U!s+$!%dW$b!s+$c!$D<,Q1BfIQ5eO2S7AQ2!&<R$Q7AQ1W!vD&jfIO2Q5d!$DW&!#TR'!#I$'!$DOC!$DI0E!{B$HQ70!$%\~!$%\_f=!$%Y$!#HI$O2f1!%7Q$fI!#RF~!#RFF!#RC76tf1!#Di+S7B!#RAw!#gU'>!#^G$!$5zJ!s^%5!#>:%C!#@m/O7S7D!$5rB!t,G!#iB02?O2S7EO3S7FQ!#`G&!tW+6eO3S7G!u4RzO3S7HQ57Q7F!#B@+!#7aG!#6G,!}#$0!$Q$$!$4s&Bf0O2S7IO2S7J!sL+Q!$4Q$!u@$K!#ai%!#TD%6zQ7KO!$4I7!#SQ$!}b&3PVSO3S7!|^%H!t%,2@!sw%!#S]+Q2@O2S7M!#SY~!#SYA!tm0!#b9$2B!#b9$!tw%!tl$!#a|'8!%At&f2!%<G8KO2S7!&Au/S7OfF!}x~!}xW!}cE!|/iy!{n+!{`J!{R%!$FC,!{RP!{/4!#>U$P!{/5P!{/9Q!zt6C!zt5CO2S7Q!zt~!ztNC!zt&7!%+E$7R!zw+Q!zw/9Q2CQ7OO4!%rV$7OfC!zR~!zR~!zRd{!zRZ{!zRkuO2S7S!zR5S!zRMD!zR5DO2S7T!zR~!zRNDQ!zE-T!zE/:!z;%O4f4!#x~$!%F83!#6;0O3S7U!zi~!ziG!#xa=!#@`_!$AK&5OO1S7VO2!#x9%!$%?I{!#@b1!#xfD!#>I,7VO2Q!$%/&6;f0O!#xe:!s['!wu$!s]$!z4,!sO$2S7W!z5~!z5L!to$!#5b%U!#=X/W!z@/!%ox$7U!$$w$!$Ja6O!$$w17XfA!z?~!z?~!z?8!$HC%!y|O!$If'!y|M6P!yu-Q6O!yvB6Q!#4{-1IO2S7Y!#4{~!#4{K!$HT'7X!yk0Y!yk/<Q1IQ7XO4f6!$H?2a!yb1Z!yb~!yb~!yb;W!#4`Tt!ybUX!yb08!ybCY!yb0jO2S7[!yb~!ybN!$G#&7Z!yb0[!yb/=Q1jQ7ZO4!$%1+if>Q2{!#K4'p+0!&c:$!s6-E!s62F!s62L!#<D0!#<H$\fSf;f:!#wb~!#wbGQ1!#wS=!%J?'_!#ul0]!#uZ&!s/~!s/I!%DtHS7^!},+!$p=[!}DA5!#XpM!#Xb%H!}D,!#n<u!t`&!#n<+I!#oLyCQ!#oLS5!upL79!#oI`!tk%!%4X4!w-t!#unI4!xhS!#q'\!zJ+!#oX96O6S7_!tQ~!#sa,!tQ:7O6S7`!#q-b!#yb'SO3S7a!#Hj/!t$,|!x`O!$%tB!#QN%!#bc1zO2O!$Cs-!%9E7!#rYW!#rM/!#7b8!#<o%@!#bD,3!#pV-^!#on-4!s@-7=!s@/3O2S7bO2Q7?!s8$]f6!#oR-8!#cP$7!sV$f5!%67&!#pH&7O2!&?D'!s7$:O2f<!#>O%Bf:!%5V$!#p{%3Kf?!s?+1uO2Q1Bf9!ve%2O!%5Pa!#pF<!%5>2!#S?%{Q1q!#>T%S7c!#p>$!%5B-1S!#or%!%53U@!xQ$!$:@&7!%j~$vQ2{!u^+!#AX~!#AX@5gQ6qQ2{!#AU&\O1O1O3eO:!&<^/2L!$ED+!#A;$6S7deQ7dg01C6!#Ad%j!&:W+fXf<f;!#@n~!#@nAQ1!#pP=!#pK%f1Q6t!$69D!~jA8!#3xg!#5x84O6Q6w!#3S'!#3CKE!uw,7I!|{&3!~u$zf1O2S7e!$BA@E!|#'!&XW%pQ2{!s1$O2S7f!|6+g!{~&lo!{d$!$Bi17g!{O%!s_&!{Q~!{QN!uG%7f!{I%3;g01DKp+02Xf@p+02Sp+02Rp+02Qp+02Pp+02Op+02Np+02M!{q+!sZ$Jp+02Ip+02Hp+02G!&@H$!#Wu'QO2!s3,UO2p!$P|&Bp+02Ap+02!tB$?p+02!|t$=p!$Q::p+027p+026p+025p+024p+0!&&S$!t$$Nf0f;!$Mz$f5f4f3g00@^!'Rf/A!'Rf0p+01df2O4f!&r7$p!&Pm'p+01i!'J#9!&_L'xO3S7hfF!'J5,G!'J5,21f!u1$]p+02YO3p+01l!'IK,5g01EgS7iQ1yp+02bfvf:g01G1S7jQ2x!s=,!%q'$HDS7kQ1y!#v<$l!$F5~!$F5J!#<p/!#3p9!s+$5of2Q4p!$CE$!#}O&!#KOC!#3H7g01IJS7m!#C3l!%Sg$4Q5V!#~#P5Q5L!#d5-O6S7n!tQ;!u#o!$@N&6e!u#W!$A4'zO3S7o!u5-!u2<_!uL~!uL45u!uL`!%'w'tO1S7pO2S7q!#Em,!u\>!uBwS!uB`x!u/~!u/87o!w@g!%i_'!'P>%S7rO1S7sO2S7t!wR~!wRA60!yni2Q!%kb$S7uO2S7v!ys~!ysB!w722Q1bO!%m7&7wO2S7x!uik1R!s|%yO2S7z!ui~!uiTGO1S7{!ul'|O2S7}!ulk7r!s|%~O2S80!ulI`!s@;4~!vH~!vH1!%iK-7{O1S81O2S82!v6\5HQ7E!uv0S83!uE~!uE5}!u2_!yM2!'4B$O1S84O2S85!uO26Q5MO7!s$;!#LOB7n!$h%S!#X8;B012a!#BO<!';G&1pf0Q1q!$;i&]!'&#$O2g01InS87!#LS$S88!sY,6|!sR+Q6}O2O2Q!sN'Q1Yf4!t'-Bf3!%UK$89!sZ,!s<$7pO2S8:!sd3!s_0RO2S8;!s_21OO2S8<!s_76~!t//sO2S8=!t/@lO2S8!%Di$8?!sb/uO2S8@!sb?7wO2S8A!uL3yO2S8B!s_@|O2S8C!s_3~O2S8D!vk45!$Ov%!si-2Q81!wu-!s9%2?!#[@%!tD82Q1V!sY484!sY2f7!s7%O2S8EO2!s$3!sx-pf1!yJ%!s=$]f!t%$!sp-S8F!$nC?!#\A:!s+$af!u3%f!u6+!%O\%!wt$GfF!tB%F!'ll75C!#:d'8HO2S8!'CZ$1!t]$S8J!s}51!z]$K!s}5!zv%L!sf%S8M!sa11!'@z4!s%-5D!tU'!s$,S8NO2S8O!t81!sn32Q!'AU/8PO2S8Q!tS'R!tS42]O2S8S!s{-!uh&S8T!$Eu'fF!&d[%O!%jI$H!w#1rfE!sd%E!sM$!sf'U!%m'&d3H1!#zK$d!s+$!#W#d!#VyN7kQ2x!}Z%VeQ8VepB012:i2e1x!s1$efpO6Q7iQ1yfvfKf:Q7jQ6q!s5&Q1>Q!#RP~!#RPL!#7&0!$Pl=!#RU&!$nbP!#>x9!#^[85!#BZ~!#BZ'6f!#<fT{!#<>/W!tt<!#Pfjw!#>LM4Q7qO3S8X!#FA~!#FA:54!#q]$8Y!vsUy!u#u|!vVQtO3S8Z!tUt!%i0C!tU2vO3S8[!x,~!x,?7xO3S8\!#EbZ4Q7zO3S8]!u5~!u5@}O3S8^!u5]80O3S8_!#Lx~!#Lxo=Q!#Le^=!#Le2!u/~!u/4!#Lb^=Q!#LE1!#LB_8W!#LBX!#L<6B012b!#<A<Yf3!#E{+6h!#Kl,;O!#Kl:69!#G9'0Q7!#A2$!#Gl90!#|q$!s|,!#L+76<!sw/s!sw96>!sK/u!tDA7w!#I210Q7y!sYB|!sY5~!sY3!#I[ABf1Q1S!#I[,!$TZ%!sg,!#IYC!$p&;f0Q8JQ8MQ8RQ8T!#Ea/!#FG&!#Ea,!#FB'1S!#FA:T!#FA'Q1v!s\%!#v0,!#F5~!#F5=6q!#F5$`eQ8`!#F5%!#F0%HO6Q7jQ7hQ1yfKf:Q!#E|~!#E|FQ1!#qE=!$=OE!#519!#o:~!#o:&6u!#5@S6v!#7>~!#7>;J!$p/+!#7>UJQ6J!#\]1a!u2~!u245uO3S8b!u5]!#p[1S8c!u5~!u5'!$:4%!u#O7!#w>/8d!{&~!{&+v!vu^!#o~0S8e!vu~!vu+5!u#^!#o^0S8f!{,~!{,4!#o?]5JQ!#o#1S8g!u2~!u25!#C]]JQ!#nE1S8h!#3E~!#3E39Q1>Q!#^C$i!u=_!so&PO2S8j!uH2k!uH~!uH2HQ5s!#mo_u!u22l!t\;!#p=<8!#:[~!#:[1H!#{L^!#pW'!#el$m!uq2nQ7_!#Js-!s$3!#pGE!v@;!#;i;!#9t<!#8@<!#6Y<!#4r<!#3$<!}6=!{-=!y<q8!#sw%!s$;!#t7Z!#st4!#sG/y!#M[,z!#L6<2Q2]!#nu31H!#Li>2!&A5'!sY-!#O=@2!#O=17;!sR77e!sw/s!sw<7<!tK3!#OD?2!#OD42!#ODA2!#OD42!#OD5!sY18N!#r^4P!sY?3Q1!vg089!sR?!#t@33!#t@A3!#t@43!#t@4!sY&!#wB/8!xn3f!'p&1!s$1!sf$F!tJ2!ym$!#R5'!t]%!ym=89!sR,!#zP;8;!sK-<!sK:6}!sK-!#z9:8>!sK-!#yz:8A!sK-!#yf:8C!sK-D!sK:!vs%N!v/4!y5A4!y5%!sY/4!}1$!sY?!y<$!sY1!y<A4!y<%!sY1!y<;!sY'5l!sY5!xK43cO!yG:!#zTHf0Q3c!%uR'!#v^+!&cR$HQ1YQ8!+I2$!#WI&8S!#WI,!#z4&!sG/5j!sG-!%#_%pO2S8o!sS6!sG&!$%Y$p!s_-P!sS7v!t$5sO2S8q!tU7m!sS5uO2S8r!tU=!$%C$s!s_5yO2S8t!s_>|O2S8u!s_5~O2S8v!s_68O!sS,!#{^&!sG1K!sG-L!tI:2pv!zL$S8w!sT,2@!sT>1VO2S8x!tx1!sm$4O2S8y!tX7G!tX-!$#n-!s$;!#]C~!#]CC!$Pj+!+{w08SQ1IO4!s=35jQ8o!s=58pQ1P!s=51vQ8q!sk6mQ8r!sk6sQ8t!s=6uQ8v!s=6OQ8Q!s=6KQ8L!s=6wQ2@!s=6xQ8y!s=6GQ8IO4Q2w!$u8=8zf1O2eQ7kQ7h!s1$!#`y/4O6O6O6g01JKS8{!&k$%bfvf:flQ!s7$!$$E$fGf3O6O6!%r}$UQ1AQ7h!#aS$!%~e6`O!%1#08|fEf4f3!$zv~!$zvT!$xM~!#Pn1>O3S8}Q5!%kYK6!#L<$!$sF&!$tSx!t`&!$wK'!%gDF!$ucW3!t61!vSAG!vE0!$reE!%h~`!tk&!'4b~!w-&H!#QQK!xhQ!#S>V!$w0$!zJ+!$x@]7:Q!$wSdT!#Tj0!$jKX!xUAg!t1$U!w%'!'2I,4~!%vn<!t9^!~[%4Q6o!t9,!s^AKQ!%6z-!tcxv!tXH8X!tX~!tX%8Y!{tIy!v2~!v2&{!v2IZ!tX~!tX%61!tXI[!wd~!wd&\!tXI]!tX~!tX&^!tXI_!y>~!y>&!~/'8i!~/J!sX,j!#b|$!tn~7Q7!tcI!#u|$!vH~!vH+JQ82!vHQJQ7E!vH~!vH'!#Bv+}!tnS85!x8~!x8+5!tcRm!tc5!#dj@!%3E~!%3E41Bf2!%2@$!%},%6?f2O2!%2`'6@!%32$7b!%2s-2!'B-3!sZ%5!'vz$Bf4!%|S$7!%3z+>!%2c$Zf6!$UG$Q1!%38&6!%3I29!%3I+7@!%~y&!%IN+Bf9!&D}$8~!&Zp$90Q1pf:!'B%%f?!sW/90!sW%2!'E^%Z!sf&HO2Q8~!tW'!sR1!#]#$!sR+7p!sR?R!s~1O!sR>1u!s~1s!s~?l!sR1u!sR>7w!sR1y!sR?|!sR1~!sR>8N!sR08P!sR<;!&+^%!sR&;!va$!sR<81!sR02?!s~?V!sR084!sR>!vR0;Q8!xR-!#`GG!%9h~!'Ga$1TO2S91!%9b'!&Wo'2sp!$Y,$!%9bc1ZQ6i!'GQ$91!vD/6iQ8!+&l&I!tX$!sD25!'zq%8o!sD78!,+w$Q1P!sD71v!sb&q!t$8m!sD&r!t$8!,&U$Q8t!sD8u!sD&v!sD8!'#v%8Q!sD8K!sD&L!sD8!,#Z$Q2@!sD8!,#9$Q8y!sD8G!sD&!vh+!#`0D!%5W~!%5W=8zQ1T!%>&%8|O1O1S92O3eQ5gQ7hQ1TQ!s5$O:f0O<i2f3NEWpB012fi2g3ST!'U\$gi2h3MI!s3%hi2i3WM!s3%ii2j3MU!s3%ji2k2a!&9@$ki2l2a!%4#$li2m2a!sJ%mi2n2a!'Vi$ni2o2a!'W'$oi2p2m!sJ%pOei2q3ST!'L]$qi2r3FR!s3%ri2s4O16n!s4$si2t4C20!s4%ti2u3HC!sO%ui2v3ZF!s3%vi2w3ZA!s3%wi2x3ZS!s3%xi2y4OLD!s4%yi2z3T!t9&zi2{4C68n!tc${i2|3MI!u0%|i2}3WM!s3%}i2~3MU!s3%~!s+$9i304z11'pB0130i312m!sF$31!&`\%!&bn,O3g01KU!+;e+H!+;e+>!&c-%!%8w7!&c-'!#`o+FO2Q6[!s6,E!%9|$!%9++!&c?$!+;q%!+AN7p!&cBI!+k001L4O!+;{+[!+;{-p+01Xf0O1O2i323FR!v4%2Ohi334C88'pB2133i344C6!s4&4i354C64!s4%5i364O16!s4%6i374C20!s4%7i384OLD1!s4$8i393TR!s3%9i3:3HC!yx$3:i3;3ZF!s3%;!+v{'0100001!+v{+!x/$:i3<3ZA!sS%<!+wP1!sS6=3ZS!sS%=!sSE>3FR!sS%>!sSE?3ST!sS%?!sSE@3MI!sS%@!sSEA3WM!sS%A!sSEB3MU!sS%B!sSC!s+$!~$%5i3C2m!s^%CO`i3D3LO0!wb$Di3E3PVH!sB$Ei3F3PV8!s3$F!wbEG3PV!s3$3G!t\?2!sS$H2S!t4%Hi3I2S!t3%I!t3EJ2S!t2%J!t2EK2MR!sR$Ki3L3ZF!s3%L!vvEM3ZA!sS%M!sSEN2HC!sR$N!sREO2ZF!sR$O!sREP2ZA!sR$P!sREQ2ZS!sR$Q!sRER3MI!va%R!sSES3ST!sS%S!w6ET1K!sQ$Ti3U3OLD!s3$Ui3V3O16!s3$Vi3W3v!s3&W!x\712e!tM-X2N!vN%Xi3Y3RQ!w[%Yi3Z3RB!s3%Zi3[3W!s3&[i3\3WRG!s3$\i3]3C8!yq%]i3^3C6!s3%^i3_3C64!s3$_i3`3C2!u\%`i3a3PRE!s3$ai3b3x3!|8%bi3c3x3!sM%ci3d3x29!s3$di3e3x2!t%%ei3f3x27!s3$fi3g3x2!ue%gi3h3x25!s3$hi3i3x2!tP%ii3j3x!}T%3ji3k3x2!#:7$ki3l3x2!tP%li3m3x!tw&mi3n3x1!tP%ni3o3x1!tP%oi3p3x1!tP%pi3q3x!w7&qi3r3x1!tP%ri3s3x1!tP%si3t3x1!tP%ti3u3x1!tP%ui3v3x1!tP%vi3w2x!tB%wi3x2x!tA%xi3y2x!t@%yi3z2!'o9$3zi3{2!'oS$3{i3|2!'om$3|i3}2!'p/$3}i3~2!'pW$3~i403p9!sc$40i414mode!s4$1i422zf!s2$2i432za!s2$3i443rqw!s3$4i455wbits!s5$5i462rb!s2$6i471W!s1$7i481m!s1$8i491Q!s1$9o").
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
    ltac2:(KReplay.run1z (kr_t_H_ir2RunP ()) [] "#1k=p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3p'4g00P0p-0pB1000g0000S1!s-$SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;Q10Q11Q15!sY%;O1S1<!tB%S1=g002]S1>Q!s%0:!s%~!s%'g00[NS1?g005fS1@fWp,2log008?S1Ap,2spg00kKS1BQ!uQ%CO2S1DO4g00ZJS1EQ1@fXO2g00kiS1F!sY$fYfPfOfNfMO6g004`S1GQ1@fZQ!sz$pvg00:ES1H!vq/:cS1IQ1IQ!vw'JO1!s/%KO1S1LO2S1Mg00=9S1Ng003[S1Og00=YS1Pg00RHS1QQ19p,1SO2S1RO1g00>^S1SQ1OO1O3S1TO4Q!tY%[!tY'Q1HQ!wv%UO2Q1NQ1OQ1PQ!sq$fXO2S1VO1Q!sj-W!sj+\!sj0!y6+IQ14!u1'X!s,%YO2S1ZQ!sb-]p,1S!t=2!sr$O2S1[O1S1\!sD%g00?>S1]Q!tV1O3!sq+^!tU$1S!tT-I!s+$!vf&^O1S1_O1S1`O1S1aO2S1b!tI']!u`&\O2!t,0!t''_!t'+UO2S1c!s^3^!s^:`!tc85!v6'dO1S1eO2S1f!sx+fY!sp8a!sp5!ss%!uN$g!sx%O1S1hO2S1i!vr+f[!su1g00<_S1j!{c'!t'$c!t'/!}v$kO2S1l!tc,0!xl1mO4i201vpB0120O2Q!sw2dQ1lQ1mO4!sG%g00;HS1nfdf\!|3$7HS1og00RnS1pg00O8S1qfbO2Q1pfbg00SJS1r!ub'!x0&s!wD&tO2O2S1uQ1uQ!sl$7cS1v!xf4I!s/'!s2+IQ1JO1S1wO1S1xO1S1yO1S1z!v['!va'{O1S1|!t]%vfb!t$$!st2!s+%!s`2O1S1}O2O2Q1oQ1vQ1qfg!uI%gQ1rQ1s!sp$!tG$~O2S20!u?$21Q21Q1=!#4C4URS22Q!~E$VV!#5g$O2S23g00W6S24!s9%g00WVS25p,2sp!t0$7O1S26O2S27!s;$O4S28Q1NQ23Q!s\'Q1f!xc+YO2S29O4S2:!sL4i!z68!u~+!wa%2;O1S2<O1S2=O1S2>!s<%?O2S2@O4S2Ag00X3!~8$!#4G%2B!}t$3S2Cfpf5O3g00YFS2DQ1@fqf6O3Q!#6T$7O2S2EQ1?Q1@f8p,2lo!uK+F!z,&9Q!|O-!}I&s!}I::Q!|+-!sR%Q1qO2S2G!{J02HO4S2Ig00\PS2Jf;ftfnO3fxg00]gS2Kg00^iS2Lfn!#4f'spO2S2MfifhfgfffefmflQ2Gf;f:f9f8f7f^f]fkf\f[fZfYfXfWfVfUfTfSfRfQfPOOp,1Fg00_kS2NfnO1p,2fcg00a1S2OQ1:O1S2Pf<g00aSS2QQ1@O1O7O1!#<6$!s+Gi213z15pB1121i223z14!s3$2i233z13!s3$3i243z12!s3$4i253z11!s3$5i262m'!s2$6g00b\S2RQ1@flQ2KQ2Lf^!vu'DO2S2Sf]!uf'Q1[!sA'BQ1{O1O2S2T!u|3Q1R!#<#&fLfKfJfIfHfGfFfEfD!v?%Q2N!so%g01MGO2O1S2U!vH$Q2PfkQ!v6,3!v6Mf0!#4o+f!#4o&Q1nfgf_!~2&pQ1qfe!~2%eQ!#48%2VQ2V!~Q'|!sE%vfeQ!~j3j!s^%jQ!~W'WQ2W!~W5Q22Q2Cfsf5O3Q!{v%t!{v$2EQ!{X@v!{X42IQ!zx$wfqO3f{!we&qQ2Mflfkfj!zg$pfo!za1af`fnf_!zi$!zg6!wH+fq!z\&Q2Pf<Q!zJX!zC%!z<%!z5%!z-%!z#%!yy%p,2SS!wE+!#3F&X!#8J$MSS2Y!#5\$dkS2Z!#4Z'5O1S2[O2S2\Q1qO3S2]!wN$!#<48!s2+KO1S2^!#4n$_!#8#,2`O2!#7k,!#8]$gO1S2a!sF%bO2S2cO2S2dO2S2!xt$oQ2XQ2eQ!|,%q!wF&cQ2Sfb!w,$_f^Q1[Q2T!w13Q1R!~u/!{t1!wH'!{X,p!{X/f0!tE&1oQ2]Q2d!tN&u!tN&gQ2Sfffefdfcfb!tN&!t\&!tV'Q1R!#4M6!#FM%!tN4t!tN3]Q2dp,2PV!w~-!#C]$2f!tf$YQ1>Q2Z!#Dg$!wn%g!wn&h!wn'!#E&08O1S2iO1S2jO1O2!}4$S2kO2S2l!w3&fQ2l!uc&z!uc&lQ2S!{Q+g!uc&!us+!um%Q1R!{S;fR!uc5y!uc3!tE$1oQ2hQ2k!tN&~!tN&pQ2Sfofnfmflfk!tN&j!#8p,dfcQ1R!x~,!tV3!tN5}!tN3!tE$!#3m&p,2loO2S2m!s9'D!vI&nQ1>!s:%!sJ$f0!#4>$0Q1D!#4>$o!|a%SgS2p!wh$<g00eKS2qQ1@p+01Cg00fHS2rf1O1O3Q2OQ1;O1S2sO3O1Q1jQ1;Q1;!sb+gGS2t!sb&DQ2rf2O1O3g00hGQ1;f0O2S2uO3i271bpB0127O2O2!#:D&81a!~_$8O2Q2mfXQ!uI%!u>%!t{$Q!tv'Q!tq+FQ!tl,!td7Q!t_+G!t_+Q2uO3!tN3!tI'f1i292_H!sF$9i2:1!s1%:f1f0O2n20110!s#$12!s/&!tw&!#G:0!v^$!#4,&!{W%v!#Ht+!#H-02w!#G`&!#96%!sp=1HQ!#BR$xO2S2yQ!saN!#DQ$z!#Hv,!t<H>O1S2{O2S2|!t<O1LO2S2}!sYH29!t$P!#3%'`O1S2~O1S30O1S31O2S32!uVH2@!t@Y2Q1IQ2;O1S33!#8z'34O2S35!vwR!sx,w!sp,6O2S37!tjR2iO1S38O2S3!vgV30!tI%:O2S3;!v5^!s%233O1S3<O!#MI1O1S3=O2S3>!t9L2pvQ1kO2S3?!sZQHQ!y4%@O2S3A!sbP!{X$3B!t>QhO2S3C!xv2!sN'B!t&,?O2S3D!~l,y!#CN0O2!s$A!#9i$p!#6c$KQ2LfuQ2Sftfsfrfqfp!#9l%!#9|'!#9v$Q1R!#9y+!#9v2!#9l3!|5&!#9o,I!ur6EQ2v!vA2!sJ4F!sJ1!vc9GQ!#4zGGQ!#4nGGQ!#4ZGGQ!#4NGG!#4NHGQ!#4&GG!#4&HGQ!#3WGGQ!#34GGQ3!u9J;!sMI>!sMI?!sMIA!sMIB!sMI!}7;FQ!}&/}!}&[H!}&&yQ2Sfxfwfvfuft!}&&!}8&!}2'Q1R!#Ec+!}23!}&8G!#R&4!#Q^,!tN&!|^%!uw9J!|XIJ!|XIJ!|XIJ!|XIJ!|XIJ!|XIJ!|XIJ!|XIJ!|XIJ!|XIJ!|XIJ!|XIJ!|XIJ!|XIJ!|XIJ!|X=I!|X/p+01A!|[R!t?8K!zxIK!zxIK!zxIK!zxIK!zxIK!zxIK!zxIK!zxIK!zxIK!zxIK!zxIK!zxIK!zxIK!zxIK!zxIK!zx=J!zx3B!#NG/3E!z{C!#8V+L!#8V%}Q2Sf|f{fzfyfx!#8V%!#8d%!#Bp+R!#Bm2!#8^+!#8V7K!#UK1!u\5M!|=5!sJ4N!sJ1!vM9O!|_IO!|_IO!|_IO!|_IO!|_IO!|_IO!|_IO!|_IO!|_IO!|_IO!|_IO!|_IO!|_IO!|_IO!|_=N!|_3F!#8YN!|\,P!|\%p+01BQ2Sp+01Ap+01@f~f}f|!|e&!|s&!#BS+R!#BP2!|m,!|e8O!#B=CP!|A'!v%9R!|;IR!|;IR!|;IR!|;IR!|;IR!|;IR!|;IR!|;IR!|;IR!|;IR!|;IR!|;IR!|;IR!|;IR!|;=Q!|;3I!|;P!t=8S!zOIS!zOIS!zOIS!zOIS!zOIS!zOIS!zOIS!zOIS!zOIS!zOIS!zOIS!zOIS!zOIS!zOIS!zO=R!zO3J!zOM!#7b+T!#7b+F!#7b%Ep+01Dp+01Cp+01Bp+01A!#7k$p!#7|+!#Ak+R!#Ah2!#7v+!#7n7S!#AUCU!{~5!sJ4V!sJ1!v]9W!|HIW!|HIW!|HIW!|HIW!|HIW!|HIW!|HIW!|HIW!|HIW!|HIW!|HIW!|HIW!|HIW!|H=V!|H3N!|HWX!|H,J!|H&Ip+01Hp+01Gp+01Fp+01E!|H,!|b3p!#AZ-R!#AW2!|\,!|T8W!#ADCX!|0'!v?9Z!|&IZ!|&IZ!|&IZ!|&IZ!|&IZ!|&IZ!|&IZ!|&IZ!|&IZ!|&IZ!|&IZ!|&IZ!|&IZ!|&=Y!|&3Q!|&N!t;8[!y~I[!y~I[!y~I[!y~I[!y~I[!y~I[!y~I[!y~I[!y~I[!y~I[!y~I[!y~I[!y~I[!y~=Z!y~3R!y~K!#7$+\!#7$+N!#7$%Mp+01!s8$Kp+01Jp+01I!#7$+!#7B2p!#@x7Rp!#@u4!#7<+!#747[!#@bC]!{m5!sJ4^!sJ1!vs9_!|7I_!|7I_!|7I_!|7I_!|7I_!|7I_!|7I_!|7I_!|7I_!|7I_!|7I_!|7I_!|7=^!|73V!|7U`!|7,R!|7&Qp+0!sv%Op+01Np+01M!|7,!|Q3p!#@g7!|7$!#@d=!|K,!|C8_!#@QC`!{w'!vU9b!{qIb!{qIb!{qIb!{qIb!{qIb!{qIb!{qIb!{qIb!{qIb!{qIb!{qIb!{qIb!{q=a!{q3Y!{qL!t98c!yUIc!yUIc!yUIc!yUIc!yUIc!yUIc!yUIc!yUIc!yUIc!yUIc!yUIc!yUIc!yU=b!yU3Z!yUI!#6F+d!#6F+V!#6F%Up+01Tp+01!s5$Rp+01Q!#6F+!#6`2p!#@,7!s\$!#@&Fp!#6Z-!#6R7c!#?oCe!{\5!sJ4f!sJ1!w19g!{~Ig!{~Ig!{~Ig!{~Ig!{~Ig!{~Ig!{~Ig!{~Ig!{~Ig!{~Ig!{~Ig!{~=f!{~3^!{~Sh!{~,Z!{~&Yp+01Xp+01Wp+01Vp+01U!{~,!|@3p!#?t7!sB$!#?qFp!|:;!|28g!#?^Ch!{f'!vk9j!{`Ij!{`Ij!{`Ij!{`Ij!{`Ij!{`Ij!{`Ij!{`Ij!{`Ij!{`Ij!{`Ij!{`=i!{`3a!{`J!t78k!y+Ik!y+Ik!y+Ik!y+Ik!y+Ik!y+Ik!y+Ik!y+Ik!y+Ik!y+Ik!y+Ik!y+=j!y+3b!y+G!#5d+l!#5d+^!#5d%]p+01\p+01[p+01Zp+01Y!#5d+!#5~2p!#?:7!s-$!#?7Fp!#5x:!#5d7k!#>pCm!{?5!sJ4n!sJ1!w;9o!{aIo!{aIo!{aIo!{aIo!{aIo!{aIo!{aIo!{aIo!{aIo!{aIo!{a=n!{a3f!{aP20!{a,b!{a&ap+01`p+01_p+01^p+01]!{a,!{{3p!#>u7!{a$!#>rFp!{u;!{a8o!#>GB20!{='!vi822!{7H22!{7H22!{7H22!{7H22!{7H22!{7H22!{7H22!{7H22!{7H22!{7H22!{7<21!{73i!{7H!t583!x[I3!x[I3!x[I3!x[I3!x[I3!x[I3!x[I3!x[I3!x[I3!x[I3!x[=2!x[3j!x[E!#4j+4!#4j+f!#4j%ep+01dp+01cp+01bp+01a!#4j+!#5+2p!#={7Rp!#=xIp!#4~:!#4j623!#=MB25!zn5!sJ46!sJ1!w997!{8I7!{8I7!{8I7!{8I7!{8I7!{8I7!{8I7!{8I7!{8I7!{8=6!{83n!$Qi0F!{;C8!{;,j!{;&ip+01hp+01gp+01fp+01e!{;,!{U3p!#=U7!zp$!#=RFp!{O;!{;87!#=#C8!zo'!vj9:!ziI:!ziI:!ziI:!ziI:!ziI:!ziI:!ziI:!ziI:!ziI:!zi=9!zi221!#6{E!t38;!x2I;!x2I;!x2I;!x2I;!x2I;!x2I;!x2I;!x2I;!x2I;!x2=:!x232!x2C!#3p+<!#3p+n!#3p%mp+01lp+01kp+01jp+01i!#3p+!#422p!#<[7Rp!#<XIp!#4+:!#3p7;!#<,C=!zE5!sJ4>!sJ1!w79?!zgI?!zgI?!zgI?!zgI?!zgI?!zgI?!zgI?!zgI?!zg=>!zg36!zgM@!zg+22!zg%21p+020p+01op+01np+01m!zg,!{%3p!#</7!zg$!#<+Fp!z{;!zg8?!#;YC@!zC'!ve9B!z=IB!z=IB!z=IB!z=IB!z=IB!z=IB!z=IB!z=IB!z==A!z=39!z=D!t18C!waIC!waIC!waIC!waIC!waIC!waIC!waIC!waIC!wa=B!wa3:!waA!~v,D!~v,6!~v&5p+024p+023p+022p+021!~v+!#383p!#;57!~v$!#;2Fp!#32:!~v8C!#:_CE!yt5!sJ4F!sJ1!w59!%3/H2!%3/H2!%3/H2!%3/H2!%3/H2!%3/H2!%3/H2!%3/<2F!z>3>!z>KH!z>,:!z>&9p+028p+027p+026p+025!z>,!zX3p!#:d7!z>$!#:aFp!zR;!z>8!%3sC2H!yr'!vc9!%0CH2!%0CH2!%0CH2!%0CH2!%0CH2!%0CH2!%0CH2!%0C<2!%0C22!%0CA!t/9!%+[H2!%+[H2!%+[H2!%+[H2!%+[H2!%+[H2!%+[H2!%+[<2!%+[22B!w8?!}|,L!}|,>!}|&=p+02<p+02;p+02:p+029!}|,!~>3p!#9j7Rp!#9gI!~8<!}|8!%,AC2M!yK5!sJ4N!sJ1!w39!%%iH2!%%iH2!%%iH2!%%iH2!%%iH2!%%iH2!%%i<2!%%i22F!ymI!%%Y+2!%%Y%2Ap+02!sC$?p+02>p+02=!ym,!z/3p!#9A7!ym$!#9>F!z%<!ym8!%&IC2P!yI'!va9!$~qH2!$~qH2!$~qH2!$~qH2!$~qH2!$~qH2!$~q<2!$~q22!$~q?!t,9!${1H2!${1H2!${1H2!${1H2!${1H2!${1H2!${1<2!${122!${1=!}&,!$zy+2!$zy%2Ep+02Dp+02Cp+02Bp+02!$zy+!}D4p!#8G7!}&$!#8DFp!}>;!}&8!${]C2U!xz5!sJ4V!sJ1!w19!$x,H2!$x,H2!$x,H2!$x,H2!$x,H2!$x,<2!$x,22N!yDG!$wu+2!$wu%2Ip+02Hp+02Gp+02Fp+02!$wu+!y^4p!#7v7!yD$!#7sFp!yX;!yD8!$xMC2X!xx'!v_9!$tuH2!$tuH2!$tuH2!$tuH2!$tuH2!$tu<2!$tu22!$tu=!t'9!$q5H2!$q5H2!$q5H2!$q5H2!$q5H2!$q5<2!$q522!$q5;!|0,!$p}+2!$p}%2Mp+0!s8%Kp+02Jp+02!$p}+!|J4p!#6|7!|0$!t0$!#6yAp!|D;!|08!$qIC2]!xQ5!sJ4^!sJ1!w/9!$mqH2!$mqH2!$mqH2!$mqH2!$mq<2!$mq22V!xsE!$ma+2!$ma%2Qp+0!#De%p+02Np+02!$ma+!y54p!#6S7!xs$!#6PFp!y/;!xs8!$myC2`!xO'!v]9!$jIH2!$jIH2!$jIH2!$jIH2!$jI<2!$jI22!$jI;!t%9!$faH2!$faH2!$faH2!$faH2!$fa<2!$fa22!$fa9!{6,!$fQ+2!$fQ%2Up+0!zy%!s5$!zX$!$fQ+!{P4p!#5Y7!s\$!#5VFp!{J;!{68!$f]C2e!x$5!sJ4f!sJ1!w,9!$c,H2!$c,H2!$c,H2!$c,<2!$c,22^!xJC!$bu+2!$bu%2Yp+02Xp+02Wp+02Vp+02!$bu+!xd4p!#507!sB$!#5,Fp!x^;!xJ8!$buC2h!w~'!v[9!$_EH2!$_EH2!$_EH2!$_E<2!$_E22!$_E9!t#9!$[]H2!$[]H2!$[]H2!$[]<2!$[]22!$[]7!z<,!$[M+2!$[M%2]p+02\p+02[p+02Zp+02!$[M+!zV4p!#467!s-$!#43Fp!zP;!z<8!$[MC2m!wW5!sJ4n!sJ1!w'9!$WuH2!$WuH2!$Wu<2!$Wu22f!wy@3!$We+2!$We%2ap+02`p+02_p+02^p+02!$We+!x;4p!#3e7!wy$!#3bFp!x5;!wy8!$WeC30!wU'!vY83!$T5H3!$T5H3!$T5<3!$T522!$T57!s}9!$PMH3!$PMH3!$PM<3!$PM22!$PM5!yB,!$P=+2!$P=%2ep+02dp+02cp+02bp+02!$P=+!y\4p!~k8!y3$!~hGp!yV;!yB73!$P=C35!w-5!sJ46!sJ1!w%9!$LeH3!$Le<3!$Le22n!wP?!$LR+2!$LR%2ip+02hp+02gp+02fp+02!$LR+!wj4p!~B8!w,$!~?Gp!wd;!wP8!$LRC38!w+'!vW9!$HzH3!$Hz<3!$Hz23!$Hz5!s{9!$E:H3!$E:<3!$E:23!$E:3!xH,!$E&+2!$E&%2mp+02lp+02kp+02jp+02!$E&+!xb4p!}H8!wi$!}EGp!x\;!xH8!$E&C3=!v]5!sJ4>!sJ1!w#9!$AR<3!$AR236!w#=!$AB+3!$AB%31p+030p+02op+02np+02!$AB+!wA4p!|w8!w#$!|tGp!w;;!w#8!$ABC3@!v['!vU9!$=j<3!$=j23!$=j3!sy9!$:&<3!$:&23!$:&1!wN,!$9r+3!$9r%35p+034p+033!we$!wb$!wN+!wh4p!{}8!wN$!{zGp!wb;!wN8!$9rC3E!v45!sJ4F!sJ1!s?0!vV1>!vV;!$62+3!$62%39p+038p+037p+036p+03!$62+!vp4p!{T8!vV$!{QGp!vj;!vV8!$62C3H!v2'!s9,!$2Z23!$2Z1g01N[p,1F!t8$p,2sp!&uP&!&v@$p,2LOp,3SPHp,2PVp,2SSp,3PVAp,2SAp+03Kp+03J!t=$!tU$!t|$p+03Dp!#:{%3Cp!$vU&Cp+03=!w6&<p+03;p+03:p!wE+!w3&!wH-p!wBJp!w?X!#3D+!#U<'!$xK$Bp!#7h&!{:$!#A\+Q!uw$!#IY$!&pf/22Q!&zv%AQ!&{#2lQ1bO4!s='!&{G329Q32!sF,!s='32!&XC4IQ1_O1S3G!&W{$HO1S3IO2S3JO4Q1SQ23O1S3K!&{>$O3O3S3!{L$Nf3!&rH&p+03Of4!&{C'5!#4%&f6Q!'&m,!&yg%+03O!&{+97!&r~4p+03Q!sU:8Q29Q2H!s6+9!uW$!se'!&{`13M!&sa$1>g003;S3N!s@$!{D,Xf1f0O4S3Og006nS3P!&l@$f2g008\S3Qg009<S3Rf!&[I$2S3SQ1lO2Q3PQ1!&i+$bf2O2Q1vQ3SQ1f!#@L$vQ2@f!#V_%S3Tg00nMS3UQ1@Q!vi%Zf?f3f2f1f;f:g00o^Q3Rf2O1O1!&j<$Q3Q!s8+S3VO2g010CS3W!&em+3X!&jg&1S!tC%1q!s@&Y!s4'\O2S3Z!~L%!s+%S3[g0114S3\Q1sQ2bO2S3]!&oa$Q1sO2S3^!sd'!'-f$!s1$c!&h=,!sl$_!sK&!sY%`g011\S3ag0128S3b!t&%f1O3pB0000i2;2HapB012;S3cQ3`Q3a!t6'!t'/!sF$dQ!tl%1UO2S3eQ!ta+!'7\$!tz%t!ta3f!s|&!tL%1U!tL,!tF'g!tF0!sh0!sF$h!tF'~O2S3i!tF-~!v%,0!tF3j!tF1~!tF5k!uf10!tF3lQ3W!&sh,3m!xH'2pvO2Q!x>,gO2S3n!tM1og012\S3p!sh/q!&n1&>Q2[!&t^$3rO1S3s!s<%!&a/%Ag013=S3tQ2[g013ZS3u!sm/vO2!tC$!#9$&S3wg0147S3x!sM/y!v:'!s4$zQ1oQ3nQ1pQ2g!s:$!uf'S3{g014^S3|!se/}!sQ$!tu$2S3~!|h$!s7$2g!|\&g!sB$!sm+40g015ES41!sm-42Q3r!uj&3v!uj$!sU'3g015kS44!sU/5!sU,2g!w1%!sW+6g016QS47g016mS48!s_/9eS4:Q49Q3p!}D,4;Q!vz,1SQ1AQ!vt$Q3u!sK-<O2!}K$!t8,=Q3x!sG->Q!v]&Z!uy$\!v]14?Q3|!sT-@Q!vL0\!vL&\!vL2AQ41!s\-B!uo,4<!vF0CQ44!sO-D!v@-\p,1S!sP,EQ47Q48!sS-FeS4GQ4FQ!'FR+Sg00BPS4HO1Q3NQ4HO1g01:cS4!#7;%C<S4JQ1>f2O2S4Kf1Q!s5%3O2S4LO4g00CZS4MQ1>!sa$;_S4Ng00D\S4O!s;&0EGS4Pg00EfS4QQ4Qg00FFS4Rg01<CS4SQ!sQ&Q4PQ!sG$Q4Rg00FfS4T!sB:GJS4U!tq%I?S4V!s1%H5S4W!uO$!tn$XQ!s4&!'=P%2S4YO3S4Zg00HXS4[Q!s_$!sL'I!sL+\g00IbS4]!s>$kO2S4^O3S4_!ug$JES4`O7S4aQ!u2<D8S4b!sB7Q!uI9Q!uD$!t^'\Q!tI&aO2S4cO3S4dQ4[Q4XO4Q!tJ%e!soBZQ!uU,!su+eO2S4fO3S4g!so+hO7!tbP2?O2S4iO3S4j!tb2kO7O7Q2OQ4QO1Q!uv;S!v5V!uD8hO2S4lO3S4m!tQ&Q4kO7!tGSaQ4e!s\Uh!x7QYO2S4nO3S4o!vS2p!tJU!vIFo!v0+!ttN3!{c$qO3S4r!tt2s!ttxr!ttXIO2S4tO3S4u!tt2vO7g01>U!ss7O5S4wO7!s$+8g00Je!sP,RO2S4xg00KGf0f2g00L9g00LSS4yg00M3S4zO2Q2YQ!s6%mf0f2O2Q4zO3dg00NY!xW$qf1O3O4S4{i2<4__ffpB212<i2=8__varmap!s8$=i2>5__wit!s5$>i2?4__x1pB012?i2@4__x2!s4$@i2A4__x!',0$AQ!#7f'!#G5'0f!x%$|Q1Af2!#4`%}!#G'/!s>$aO2S4~!'0}$vQ!sU+eO2S50!#G?&!s:$!~D$51f0!#kB+!t;+1f2O2S52Q1Af3!}=%53!sb+3!sb&4!ta$55!sc/!sZ+kO2S56!sZ-!ti$57f1!t<1!sW+e!tl-3!|]%58!sT658!sM-!{6$59!sM79!sM/IO2S5:!sM&3aO!$-|'!#D2,?!s+$@!s+$Af0p,1S!#Ix%HO1O1fIfFO4i2B7__arith!xC$B!vV0H!sW&G!#Kp%5;Q1i!#>O%@fH!ts2;!#L5$1vQ1b!sC7f!s`&9!sC62!uU&32!sC63!#L|&J!sC&!uh/ei2C3H10!u5$Ci2D2H9!s2$Di2E2H8!s2$Ei2F2H7!s2$Fi2G2H6!s2$Gi2H2H5!s2$Hi2I2H4!s2$Ii2J2H3!s2$Ji2K2H2!s2$Ki2L2H1!s2$Li2M2H!tF%M!s+$:i2N9__sat716!sK%Ni2O!s9+!sj%Oi2P!s9+!t1%Pi2Q!s9+!tP%Qi2R!s9+!to%Ri2S!s9+!u6%Si2T!s9+!uU%Ti2U!s9+!ut%Ui2V4cstr!s4$Vg01?9S5<Q3Lf3Q3VO3eO:i2W2HA!}e$Wi2X1C!s1$Xi2Y2cs!s2$Yi2Z1!sH%Z!~%$!#RY%3OQ3T!#SB%?f3f2O4!#Jk-!z>$Y!s+$Zf0Q1MQ1!#eO$Q3XQ3[Q3]Q3_Q3cQ3dQ3eQ3fQ3gQ3hQ3iQ3jQ3kQ3lQ3mQ3oQ3qQ3wQ3yQ3{Q3}Q40Q42Q43Q45Q46Q!#Ge$4;Q4=Q4>Q4?Q4@Q4AQ4BQ4CQ4DQ4EQ4GQ4Fp-0!#4>&SQ!#Dv-Q4IQ1>Q4Kf1g01;AS5=Q1>O1O4S5>Q!#D`%Q4N!#9Jl!#8u$X!#<a&HQ2^O1S5?O2S5@O3Q4[Q4Y!#9hNY!#A%&`O2S5AO3S5B!#9h/O7S5C!#A#+!u']!u12LO2S5DO3S5E!tQ'[O2S5FO3S5G!#AB,YQ4^O3S5H!uM+!#Eg91<gS5I!sB7f4O6S5J!v/KiO3S5KQ4[Q5E!u|+O7O8Q4xQ4{!{z$<!s+$=!s+$>!#:n$!#:f&[4__p!#;&$[!yQ,!#:f+Q5?O2f1!#7D'1!wC&Lf0O2S5MO2S5N!sV+!sH%!vM%O!vB$Q!#;=%f3Q1vQ51Q5O!#7q?[f0!#[m'Q1!t,$!t&+M!w<&Q!#[|%S5R!#d_%pv!#aV$O!#3d$B!#6[&Q!#\i'5R!#7}$!sz&SO2O2e!sS$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$!#5o%!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!vN-M!#9z$Q1T!#9{&T!#^m-!us%5T!#^f&!u/&!#`\'<!#3x$O4f1Q1Z!#hF'!#aM+TO2S5U!#`s/5Vp!$5Q$!#4O~!#4OV!#45D!~;rnO3S5WQ5F!#4;$!}lCQ!}LC!}>&W!}>T!}63!|a5YO2S5X!|a:X!|aNZO2S5Y!t&'Z!|a&Z!|a+[!|aBZ!|a,[!|a'!sz$\!|a~!|aPZ!|a&5V!|a']!|a0!us$5]!|a+\!|a1=Q1ZQ5VO4f2!#],$!|b%\!#jS+!|^1O3S5^!|`~!|`E!|Z7!#[\$!ut$_!|d,!#=\h<O1S5`O2O3S5a!#;C,X!#;C%b!|UB!#Z#]XQ4cO3S5c!#>5/!}LB!tr2fO3S5d!}Z+!tFKiO3S5e!#?U1O7!~=AQ!#<;1`O2S5f!s3%!#N3$g!#O|10!#N9%h!#O|&!sU+eO2S5iO!#N6+0!#O@%j!#O|&!~Y%!#L{$O!#Hp$!}n'!#u%%!tO%k!#qH3!#ox$S5l!t@$k!#qM/!sB'm!~?~!~?N!#OP+Q5^!~@'n!~@0!u<%n!~@+m!~@1!#h=$5^O4f3Q!'Ya,p+02C!#;q0op!%?K$!~7~!~7R!~,i!{<'!#F@$p!s-&qQ4[Q!}ux!}g%5p!}gI!tV%!}YK!}K%!t&+!}KQ!|V&[O2S5r!s-&sQ!}L15hQ5r!}C&sQ!}9,5j!s>$!}0DQ2!#on%5t!}/4Q2vO2S5u!sv$t!}-0!sA&v!#<F~!#<FM2v!}+'o!}+'w!}+0!u:%w!}++v!}+1?Q2vQ5oO4f4Q2y!}'0<!}'1xp!%]N$!}'~!}'~!}'E!#PP%xO2S5yO3S5z!}6&{!}6~!}6$z!}6I{!}6Wz!}6_!v&$|!|4&}!}66|!}%&}!}62|!}6Hy!t$&~!}66yO2S60!sv$~!}62!sA$1!}6~!}6Py!}6'x!}6&62!uE/!u:%62!u:'!u/&!}6+@Q2yQ5xO4f5Q2z!#FL'p+025!}6063p+024!}6~!}6~!}6N6O2S64O3S65!#F[+14O1S6!sA$7O3S68!}I~Q4[Q65!}IH!tV&!}IQ!t&+!}IX!uz$9Q!v&%:!}I56!#iJ%6:!}I169!}IHz!t$&;!}I6zO2S6<!t'$;!}I2!sA$=!}I~!}IPz!}I&63!}I'>!}I0!u:%>!}I+=!}I1!u}%3O4f6Q2|Q3Fp+01m!}/~!}/~!}/N{O2S6?O3S6@!#;?$6A!|t~!|t$@!|tIA!|tW@!|t_!v&$B!#:=$6C!|t6B!|t&C!|t2B!|tH!#<A%6D!|t6|O2S6E!t'$D!|t2!sA$F!|t~!|tP|!|t&3F!|t'G!|t0!u:%G!|t+F!|t1B!|j%O4f7Q2}!#EO-1g!#;?0Hp!&]v$!}6~!}6~!}66!#nZ$!#E$~E!#E$HG!#E$VE!|g^1LO2S6I!{e&J!|g6I!|g&J!|g2I!|gH}!t$&K!|g6}O2S6L!t'$K!|g2!sA$M!|g~!|gP}!#:]&H!|g'N!|g0!u:%N!|g+M!|g1CQ2}Q6HO4f8Q2@!|g0P!|g1Op!'[a$!#:w~!#:w~!#:w95e!#:^%P!|u~!|u$e!#:^HP!|uWe!|uY5j!{i&Q!#Nm5j!|k&Q!#Nm1j!|kH@!t$&R!|k6@O2S6S!t'$R!|k2!sA$T!|k~!|kP@!|k'O!|k'U!|k0!u:%U!|k+T!|k1DQ2@Q6OO4f9Q35!#Nm-!'[Q0S6Vp+01H!#Dd~!#Dd~!#DdJ34O2S6WO3S6XQ!#NZ$Y!#Dd~4[Q6!#mvH!tV&!#DdQX!#:{]!v&%Z!#MX%[!#:{5Z!}6&[!#:{1Z!}6G35!t$&\!}6535O2S6]!t'$\!}61!sA%^!}6~!}6O35!}6'!#xU&6_!}60!u:%_!}6+^!}61E!u}$VO4f:Q37Q3Ep+01A!|t~!|t~!|tN!xf$`O3S6a!#:z%b!|t~!|t$a!|tIb!|tWa!|t_!v&$c!#:&%d!|t6c!|t&d!|t2c!|tH7!t$&e!|t67O2S6f!t'$e!|t2!sA$g!|t~!|tP7!#NZ&E!|t'h!|t0!u:%h!|t+g!|t1F!|j%O4f;Q39!#Dq'fz!#;%0ify!}0~!}0~!}0N8O2O3S6j!},&k!},~!},$j!},Ik!},Wj!},_8O2S6l!|'&m!},6l!},&m!},2l!},H9!t$&n!},69O2S6!s4$6n!},2!sA$p!},~!},P9!#:{&i!},'q!},0!u:%q!},+p!},1GQ39Q6iO4f<Q3;!},,s!},1rfr!},~!},~!},N:O2S6sO3S6t!}0&u!}0~!}0$t!}0Iu!}0Wt!}0_!v&$!$$:%6w!}06v!}0&w!}02v!}0H;!t$&x!}06;O2S6y!t'$x!}02!sA$z!}0~!}0P;!}0'r!}0'{!}00!u:%{!}0+z!}01HQ3;Q6rO4f=Q3>!}0,l!}01|fk!}0~!}0~!}0N=O2S6}O3S6~!}0%70!}0~!}0$~!}0H!tV&!}0R~!}0_=O2S71!|-%72!}057!$SH%72!}0171!}0H!$Vn%73!}06>O2S74!t'$3!}02!sA$5!}0~!}0P>!}0'|!}0&76!uE/!u:&6!u:'!u/&!}0+IQ3>Q6|O4f>Q3?!}0,e!}0077fd!$R8~!$R8~!$R8c5b!$R&sb!{|-!$R&jkO2S78!{9$!$R&378O!$R&K3?O2S79!yv'?!|3&:!yX&S7;p!$R&?7:!z>+7;!|B'!sz$<!|B~!|BP?!|B&77!|B'=!|B0!us$7=!|B+<!|B1JQ3?Q77O4f?Q3A!|B,!%pZ/S7>f]!$[T~!$[T~!$[Tm!#:t$@O2S7?O3S7@!|[s7@!|[u!t~%A!|[:A!|[NAO2S7B!z7'!sx%S7C!|[+D!|[BC!|[,D!|['!sz$E!|[~!|[PA!|['>!|['F!|[0!us$7F!|[+E!|[1KQ3AQ7>O4f@Q3B!|[,W!|[1GfV!|[~!|[~!|[`!$0I%!|7i6!|7v2{O2S7H!|7:H!|7NBO2S7I!yk'!$1r%7J!|7+K!|7BJ!|7,K!|7'!sz$L!|7~!|7PB!|7'!%%P&7M!|70!us$7M!|7+L!|71LQ3BQ7GO4fAQ3C!#uQ'f!$#;07NfO!#9l~!#9l~!#9lmlO3S7OQ67!#9apO!#C>uhO2S7PQ66!|P7P!|PNCO2S7Q!z+'C!#t\$7!#~M&S7S!|PB!$#>+7S!|P'!sz$!#~{~!#~{N3C!|P'N!|P'!#~{/!us%7!#~{'7!#~{1MQ3CQ7NO4f!%g{3!&/{/S7V!|S~!|S~!|Sb!$/O%!#LRie!#9du?O2S7W!#9d9W!|:NDO2S7X!yn'D!#9d%Y!|:+Z!|:BY!|:,Z!|:'!sz$[!|:~!|:PD!|:'!#~#&7!$$F/!us%7!$$;'!u/&!|:+NQ3DQ7VO4Q!%`}-jfOQ1!|H1^O1!s60_!s62`O1Q7V!%eV%7]p+03@fKfJ!|n~!|nC!s%5!}$'!s%%NQ4Hg0189g018eS7^Q1>g019NS7_!%SH$ARS7`Q!s%-g00B1S7a!w2$!s$%2Q!s_$Q!sZ$!sL$a!s<%!s6%aO2O3O3g01:7O2S7b!tF%Q!s/~!s/~!s/~!s/~!s/~!s/~!s/~!s/h!#:U$!%q++!s$9S7c!sIC!s$~!s$$!#<H'!%Bb%!s+%JQ1>f4O2f2Q!%Bj'f1Q4LO4S7d!#<qB!#F;]!%_E$4O2S7eQ5@O3S7fQ!%BlL!%BS$7!#<e+!#>J+!tym!t`&!$fV'2!s%92j!#5_,1O1S7g!s,%hO2S7i!uFH!t3D!s%0IQ12Q3<O1S7!tJ2!tX3kO2S7l!vJ0S7m!vMy!wZ&!ugI!tc%!x\+!t`F!stF\!uY+n!su`!%II%!su'!yr~\!y4IX!{TS!%55V!zA%qO2S7og01=KS7p!}F-!%JI96O6S7q!tay7oQ7p!un,!tQ;7O6S7r!yYb!#4F%\Q6?O3S7sQ!%8+/!%i7X!t~:8O6S7t!#JvF!#h$11CO2O3S7u!xw,!t_h9O6!v;HYQ4c!#Vb$!tQt:!tQMn!tQz;!tQMq!tQz<!tQMt!tQ6!%iB/!s$3!#QKKAi2\4__x!&;l$\!#Q_$i2]4__p!%hK$]i2^4__p!%hK$^i2_4__p!sV%_i2`4__p5!s4$`i2a4__p6!s4$ai2b4__p7!s4$b!#KdD!#OH&f3Q5?O2S7v!%U^&5Lf3O2!#OH%!sI$4!sI$Q7h!$%]%kf4!sG13Q2`!sG13O2S7w!s5+5!s0%1Af5!sQ$f6!se/8!%W-$7!sK$f5f8!t+$1!-&V&7O2f:!s7/:O2f<!sx+:Q2{O2f8!sH%3Pf?!s?,?O2Q1Af9!~>$S7x!t#'3Pf@!sL+1aO2Q!sB0A!sB,Y!sB3B!sB+31!sB3C!sB,I!sB,!%iZ7!s+S!%j21!s+$\!#W8$!s+$]!s+$^!s+$_!s+$`!s+$!,vI$bf0!ti%Q1D!$~{$7yQ32O2S7z!wi$yQ29O2S7{!s4&1fO2S7|!s4'lO2S7}!s4'iO2S7~Q2lQ2e!#X'%2lo!#X9%sp!&<|%,4PIMGp,4S!s,$3!s+$2SA!&@<+S!&@Q&LOO!#X-$!%l1&7~Q!#X\$!,zA$!s<'!tP$1b!s<2!tt$29!s<2!u@$32!s<2!ud$3J!s<'!%kS/!tP$!#Yd~!#Yd:5<Q3LQ1!#Ya']O1O1O3eO:Q!-J1&Op+03ap+03`p+03_!#Y%$6S80eQ80g01C6!#YU+kfP!wX$Q1Dp+03CfLfK!#Xv~!#XvMQ!#br8!#MJ$!#M>%f1Q4KO4!#M9C!#?ZG5A!%hZ%!#?WbJ!&$}V!#:'95O6S81!&%@V7qQ!&$RU7rQ!&#:U7tQ4v!#;C3!#eXMB012]!#:g$!#:_$!#:W$!y%95M!#6C%!#e_%f1O2S8!#6Z+4Q1vQ4~!%yU-f5!#6n%2!%_%$83!s[%4!sG+6!sG+31!%i`$!sA+7!sA,IO2S85!%z0L!#6p;!#6d&!}4%25Q1D!-0e&86O2S87!#6s$88Q1vQ87!#6s$89!s4&1fO2S8:!s4'lO2S8;!s4'iO2S8<!#6c%lop,2SAO!%uz$!#64&8<!#64$!tB&!#5L'!sk%1b!s>4!t9$29!s>4!t_$32!s>4!u,$3J!s>,!#6>~!#6>Q!w:%86!#66%?Q1@!#5]+O4g01P2!&S`bmfQp+03jp+03hp+03gp!&a|&Mp!&w9&=p+025Q2GQ2Gp!'lf&Up!+=X&Ef|ftflfdf\fTp+03dp+03cp+03^p+03]p+03\p+03[p+03Zp+03bp+03a!-G%,!-R;&O2!-<J$p+03Up+03!sx$Sp+03Rp!#8{&!u&$Pp+03Op+03!sS$Mp+0!#8{$!&V+;Fp+03Ep+03_f0fKf1fDfCfBfJfAf@f?f>f=fHfGf<!-D1,6f5f4f3f2p!&Uo-2o!#>Q$!-F28!&Sh%8Q2BO3S8=fW!-F@,X!-F@5!%Zs,!v1'|!&R>0S8>!#n@':!&SG745!&Rp9;!%Qu-!t,'!#\'I!s%_I!s%py!#]R>!s$yS8?!s/$!wO2@!vx+<!%K_-!vx,7g!s[5A!s[+=Q2|!&WG->Q2}!s6/?!&Wg1@Q32Q3M!s6+!%$>$!sF,BQ35!sF/CQ37!x]4!-Ia;IQ!&['$!s$-2!u23B!t&+DQ39Q!s6-EQ3;!s6/F!$Vb-!z%-IQ!vi9C!s`+!'v#$!uL,HQ3A!s6/IQ3B!s6/JQ3C!ul/K!$$F-Q4yQ1:g01QCS8Dp+04FQ1qO2p+04@!-S4'Q`S8E!sC&H!&HI%O2n01!-@I$2000!-?r/O4p+03K!-T7-g01EgQ2Cp+04IfnfLg01G1S8FQ3L!s=,!#u{$HDS8GQ2Cf0O2S8H!#F<~!#F<J!#SE,!#F<7!&N-$!s1%Lf3!#ld+!#FIE!#Bv88!#E{:g01IJS8I!ssO!#^R@dQ!&0~MYQ7p!%{O/6S8J!u;<!ttm7O!ttUe!tt0K!tt~!tt'5p!ttUc!sS&S8LO7O6!tt~!tt+z!ttT!#da2HQ1XO1S8MO2S8NO3S8!$:6,!u:~!u:+6@!u:dUO2S8PO3S8Q!u2~!u265W!u20S8R!u5QtO3S8S!sd+T!u,~!u,0e!yMg2Q!#v\$S8!wF$VO3S8W!yR~!yR7a!u?i1d!u?%XO2S8YO3S8Z!u?~!u?7t!u?i3H!u?%[O2S8\O3S8]!u?F7q!s@<r!us~!us'!$%%/^O2S8^Q7?!&DlP!v1-8^Q5DO3!x/~!x/6!tI+4l!u/_!$$v1!-h,$O1S8_O2S8`!uL17t!#Zq,!s$4!#^aB!#<5~!#<5+b!v&1!#;`A!#?fi!#7,RqO3S8a!yG~!yG68!#4i1!#8K&!#`5XA!#`;;!#Fz8of3Q1oQ!$uS%i!#s<$pf1Q!%Z8$YO2S8bO2O2g01InS8c!#_'$!sZ,!sN%h!&JW&pf1!%PH%Q!sR55r!sK-h!sK;|!tS28M!#]$$!sR66B!u#3U!sR<8b!sR23I!sR<5j!tR3!s~=6c!sR3X!sR=v!sR3[!sR5f4Q1of5!w%02Q3@!w%/!#dT$L!t7<!sF%!w\&S8d!s\-8_!s\2f6O2!s$=!sz,7P!''R$pf2!$M,%!tG678!sK,!$W0$aO!ts>1Q1eO2!sY,!&F]$!wX7X!s~23!uO$e!sU:8e!sU3!x[4!&bJF!#gF:!$O\$2p!t<&3DfF!t<%F!-`\'34O2S8f!t-$1!t;$!sV-?!sV52xO2S8g!sV&!sQ,>!sQ1!#Wp22Q!-z>/8hO2S8i!sl327!sl+!/,v%O2O!&~\$fFp,1SfE!#hK-!s^+1ifE!s^%EQ2@!s|&!sG0l!sG,1bO2S8j!sJ5f!sk-9!sk629fEO2S8k!sJ%32!sJ632!sk,3JO2S8l!vw+!s$'ei2c3H1!%&q$c!s+$!#i6d!#i0N8GQ3L!}$%meQ8mepB012:i2d1x!s1$dfjO6Q8FQ8=Q2CfnfLQ1>Q!#X_~!#X_C!#8Z,!#XY4!$EpE!#;f~U!#\+$>2S8n!#=9%64!#B4V!%Z_,6S8o!#D5~!#D5&g!ttUo!#F$~!#F$5m!tqUj!#Gs~!#Gs:4\!$}t'!t|Qd!xe0p!u#~!u#5yO3S8q!#O3Z\Q8N!#IZ/S8!#N?~!#N?&!$Bl%!u#YP!u#2s!w6~!w6+o!u#Uu!tt0t!tt~!tt+j!vu^V!vu2u!{,~!{,46`!#Q{[4\Q8Y!u22v!u2~!u25s!u2`\!u22w!u2~!u25}!u2_!#V;$!#D:$x!u=2y!u=~!u=17eQ4^!u=\7eQ5y!u22z!u2~!u24!#\g]7e!#\g2S8{!w>~!w>5l!u2_!#\M1S8|!u2~!u25i!u2_6W!u22}Q7q!s2$!s$<!#^^C!#D^<!#?9<!#=D<!#;]<!#:%<!#8B<!#6P<!#4^<!~a=!|o=!z}=!y3=}!#][0!s$3!#]kR!$S#%!#Kz3!#UJ&25!&L9%!#Xu'!&jJ$!#VL60!#YA+83!sK7!#Y%&51O!#YX=2[!#Z3-4~!sR@x!#Z_3!#]p=!sY%{!#[:4!#\w984!uD&5!sD8!tD0U!tDA36!tw5X!sYB:!sY5[!sYB=!sY5h!sY<56!sR03!#X}%!w7>3!#^p43!#^p>53!sR2!#^f3!sR&55!sK-34!sK2f!+V>/!s$5!t?,25f1!zm%!s=$pf!$Eg&!uE:!z&$!sQ'Q57!sR:8~!#^8/3!y{B3!y{%!sY1!#dt=5!#`n,5:!sK;4!tR3!z1@3!z1%!sY2X!sYB:!sY5[!sYB=!sY5h!sY?4Q1k!sY24!z8$!sY?!z5$!sY1!#f#@4!#f#$!sY1!z<;!sY'2?!sY4!zJ4!#^[/!s$3!sI%!#cy9!$\9%f0Q3a!$G9'!#ar%fEO!'BP$!#aa027!#`/'!#bA,!sI1v!sI$!#aY52y!#a},!#cl$8MO2S90!sm7|!sS-c!sG38kQ!#aQ%!sZ0@!t/5UO2S91!t/637!sS5XO2S92!sS7;!sS5[O2S93!sS7>!sS,!#e|'!sG0?!sG-g!sG7A!t=-M!sG7C!t^12pv!yc$S94!sT7D!t>-!#h{-!s$;!$O=$!#e3~!#e3=!$J:'!'wD2v!'wd/!s=+yQ90!s=6|Q1c!s=69Q!'wI$!s=2@Q91!s=537Q9!'x_6;Q93!s=6>Q8i!s=6?Q8g!s=6AQ1M!s=6CQ94!s=6DQ8fO4Q!'yI-!s$3S95f1O2eQ8GQ8=!s1$!#hi$!#hd%FO6O6g01JK!'wb$!$Bo$fifEO6fDfC!%<]%8=!#i%$!'yJ54H!yr%!$Ev'96fffFfE!$C2~!$C2GQ!#D[-7c!#iRN!%0D\\!%09$97Q4!'4&K!sa&XQ5AO3S98!sa$!%$F&O7S99!%%Vv!tq%!%+{+7nO7S9:!t9x8Q!%-6S!'Nl,9;!tcC7m!%$$_!tn&!%16'9<!w7~e!#R<J!xt3=!%+/|!zg,7qO7S9>!t9~!%0_'7rO7S9?!%,&e7eQ6!#ZS2S9@!$lQY!t?F5d!&QT$9AQ4[Q!#tR%YQ64O3S9B!uW+tO!'kFo!t<%!'5vJ!&\B$!&%V-!tXt!',@H8O!tX~!tX%!&rYI8Q!v2~!v2&W!tXIS!tX~!tX&!#3oH8W!wd~!wd&!&OcH8Z!tX~!tX&!&=+H8]!tX~!tX&!&4TH!#>Y'8xO3S9C!tf~!tf%4_!v@Iq!tX~!tX&!#B/&7?O3S9D!vNO\Q5DO3S9E!tt~!tt&m!tfQ8`O3S9F!tf~!tf&j!tfQ6WO3S9!&wh4!#fF?!%:_\!#fV/B!$EI,!#I37!%80'2!%80$!'RS%!'&;$`!#X^$O2S9H!sP&7v!%9:$7wO2S9I!sf/!%9W2!s`&J!s5&6O2S9KQ!#Yc'`!%9F$S9L!sk,7!tS%!'zR$f6f7!si%MQ1!%9O&6!%9`$S9N!s:,9!%9c$S9O!sm&;!#_g$9O2S9PQ!$|H$!s@$Q!%9`$eO2S9Q!%pE$9RQ25f:!%6q$9SO2f?O2!sZ,9R!sZ%2[O2S9T!v<+9!'U}$9UQ9QO2!sX8xO2S9V!sX-!#Yu$W!sX={O2S9X!t2/UO2S9Y!sX<1YO2S9Z!sX-3IO2S9[!t2=?O2S9\!td/!t2$]!sX<3!v7$^!sX/XO2S9_!sX=!wg$`!sX/!v\$a!sX==O2S9b!sX/hO2S9c!sX:;!&:c$9d!sX+;!w6&e!sX<3@O2S9f!sX-1LO2S9g!t2=!tR$h!sX-!#[;$i!sX<!v|%j!sX-34O2S9k!sX'!#atG!%?_yf0!08n$sp!%/,$9l!%>^'!%'''2sp!%'0$!%>^U@pB!%/P,!|~&f!|t&mQ27O2Q9l!vU0mQ2!&Rq%1b!&Gb'!sD/y!sD%90!sD8!'K[%1c!sD8!+'z&J!sD8@!t$&1!sD73!%Fg$Q92!sD8;!sD&3!sD8>!sD%8i!sD8?!sD&g!sD8A!uH&M!sD8C!tF&4!sD8D!t$&f!sD'!#bRD!%2i~!%2i=95Q1f!%B%%96O1O1S9nO3eQ5<Q8=Q1fQ!s5$O:!#^b1iQ2Hfc!#^@~!#^@~!#^@%!#\aD!#[pD!#ZUf!#Z$D!#XeD!#WtD!#W'D!#VK~7O!&Xh$9oQ4[Q!#V=}!t-$!#V=O!&3$,!tXv!#V=N!tX~!#V=Q!v2~!#V=Q!tX~!#V=Q!wd~!#V=Q!tX~!#V=Q!tX~!#V=K!#V/$!tX~!#V/Q!tX~[Q!#UyI!#Uk$!v2~!#UkK!#U]$!tX~!#U]K!#UO$!tX0!#UO~!#UOK9HQ9IQ9JQ9KQ9LQ9MQ9NQ9OQ!#S77hO2S9p!#Rc%qQ!#S,5qQ!#R{&9UQ9p!#Et1qQ!#Rg&9W!sD8!#RS%9Y!sD8!#R?%9[!sD8!#R'%9]!sD8!#Qo%9_!sD8!#Q[%9a!sD8!#QG%9c!sD8!#Q3%9e!sD8!#Pw%9g!sD8!#Pc%9i!sD8!#PO%9k!sD'!#PE~!#PENiO2S9r!#PE~!#PE%i!z&&s!#PE%r!vA0s!#PE/i!v_2s!#PE/!sD6!#PE,!sD6!#PE,!sD6!#PE,!sD5!#PE-!sD6!#PE,!sD6!#PE,!sD6!#PE,!sD6!#PE,!sD6!#PE,!sD6!#PE,!sD%!#PE~!#PEci!#PE%2!%5b$9t!#PE,iQ!s5$O:g00@CS9u!%Mb%LQ2vQ!%Vn$o!s9+!%Vq7G!$0?0O4S9v!s[/2yQ8@O4S9w!s<0zQ8AO4S9x!s<0!%Rt$S9y!s<0!%Rz$S9z!s<0!%S$$S9{!s</!%S-%S9|!sR0!%S4$S9}!sR0!%S:$S9~!s<07Q8BO4S:0!s<0!%RR$S:1!s<0!%RX$S:2!s<0>Q8CO4S:3!s<0!%R:$S:!vq0!%R@%S:5!s<0!%RF$S:6!s<0!%RL$S:7!s9,!%RO2Q!%RJ$G!%RJ'A!%T1%!%RE$G!%REJS:8O2S:9O2S::O2S:;O2S:<O2S:=O2S:>O2S:?O2S:@O2S:AO2S:BO2S:CO2S:DO2S:EO2S:FO2S:GO2S:HO2fBQ9uQ9vQ:HfA!s1$wQ:Gf@!s1$xQ:Ff?!s1$yQ:Ef>!s1$zQ:Df=!s1${Q:Cf<!s1$|Q:Bf;!s1$}Q:Af:!s1$~Q:@f9Q9uQ:0Q:?f8!s1$1Q:>f7!s1$2Q:=f6!s1$3Q:<f5!s1$4Q:;f4!s1$5Q::f3!s1$6Q:9f2!s1$7Q:8!,1z$!s$EQ2JfL!w0$!wC$O3eO=i2e3Q9!&$`$ei2f3Q88!s3$fi2g3Q4!s3%gi2h3Q4!,+<$hi2i3Q1!sZ%ii2j5N716!sB%ji2k4N!s4'ki2l4N12!sk%li2m4N12!sB%mi2n4N10!&&G$ni2o3N!tV&oi2p4N80'!s4$pi2q4N72!s4%qi2r3N5!sO%ri2s3N!tr&si2t3N3!&'[$ti2u3N2!t'%ui2v4N16!sh%vi2w2N!sZ%wi2x3ST!sZ%xi2y3MI!s3%yi2z3WM!s3%zi2{3MU!s3%{i2|2a!&+@$|i2}2a!t4%}i2~2a!&+t$~i302a!sV$30i312a1!s2$1i322m!s>%2p$1Pi333ST1pB2133i343FR!s3%4i354P96'!s4$5i364P88!s4%6i374P4!s4&7i384P40!s4%8i394P1!s^&9i3:6O716!sD&:i3;5O!s5+;i3<5O12!sp&<i3=5O12!sD&=i3>5O104!s5%>i3?4O!t`'?i3@4O5!s4&@i3A4O!t`'Ai3B4O32!s4%Bi3C4O2!sl&Ci3D3O!sO&Di3E3HC!uh%Ei3F3ZF!s3%Fi3G3ZS!s3%Gi3H3T!v7&Hi3I4C!v%$013Ii3J3N8!yi$3Ji3K3N7!v}%Ki3L4C6!sN&Li3M3N!zr%3Mi3N3MI!wY%Ni3O3WM!s3%Oi3P3MU!s3%P!x9$!x?%!xQ%5i3Q2m!sD%QOqi3R3P!zr%3Ri3S3P!|J%3Si3T3p!s3&T!0yt'!#5%$1012112d00!{o%!0z<'1!sF-!#5R$!sF%i3U3P!{K%3Ui3V3p!s3&V!t$L1!t$;W3P!~4%3Wi3X3p!s3&X!t$eY3P!w5&Yi3Z3p!s3&Z!t$e[5O!#3v&3[i3\5v!s5+\!t+e]4O!st']i3^4v!s4'^!t&e_4O!#5c%3_i3`4v!s4'`!t&ea4O!#6Y%3ai3b4v!s4'b!t&ec4O!#7O%3ci3d4v!s4'd!t&ee3O!|Q&ei3f3v!s3&f!t$eg3O!~w&gi3h3v!s3&h!t$ei3O!#3l%ii3j3v!s3&j!t$ek3O!#:z$3ki3l3v!s3&l!t$em3O!#3=%mi3n3v!s3&n!t$eo3O!#<d$3oi3p3v!s3&p!t$eq3O!#6x$3qi3r3v!s3&r!t$es2O!uv%si3t2v!s2%t!s~K0!s~4i3u3LO0pB213ui3v3PVH!sz$vi3w3PV!t/%w!t/7!tg1x3PV!zf%x!t<=pB2!sS$y2S!t4%yi3z2S!t3%z!t3E{2S!t2%{!t2E|1K!sQ$|i3}3RQR!s3$}i3~3RB!s3%~i402M!s2$40i413ZF!s3%1i423ZA!s3%2i433OLD!s3$3i443O!#8a$44i453v!s3&5!wJCi463C!#<I$46i473C6!s3%7i483C6!y9$48i493C!#5X$49i4:2HC!s2$:i4;2ZF!s2$;i4<2ZA!s2$<i4=2ZS!s2$=i4>2!u:&>i4?2MI!s2$?i4@2ST!s2$@i4A3y31!s3$Ai4B3y3!t<%Bi4C3y29!s3$Ci4D3y!#84$4Di4E3y27!s3$Ei4F3y2!ul%Fi4G3y25!s3$Gi4H3y!{R%4Hi4I3y!#?l$4Ii4J3y2!|n$4Ji4K3y2!tP%Ki4L3y!uf&Li4M3y1!tP%Mi4N3y1!tC%Ni4O3y!w1&Oi4P3y1!tC%Pi4Q3y1!tC%Qi4R3y1!tC%Ri4S3y1!tC%Si4T3y1!tC%Ti4U3y1!tC%Ui4V2y!t5%Vi4W2y!t4%Wi4X2y!t3%Xi4Y2y!t2%Yi4Z2y!t1%Zi4[2y!s{%[i4\3x1!vP%\i4]2x!u?%]i4^2x!s>%^i4_2!,7q$4_i4`3p!#9,$4`i4a3v!y$&ai4b2W!tm%bi4c4mode!s4$ci4d2zf!s2$di4e2za!s2$ei4f3rqw!s3$fi4g2rb!s2$gi4h1m!s1$hi4i1Q!s1$io").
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
