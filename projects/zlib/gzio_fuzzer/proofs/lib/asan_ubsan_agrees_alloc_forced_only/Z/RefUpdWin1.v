(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefUpdWin1.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed. *)
(* reloc-zl14g5 24d84acbb005f7556031c0afed9eafed *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZPropExecP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZSeqExecP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import MemRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ItableMem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ItableMem2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ISLayout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InffastModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InffastCtx.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InffastMem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import BvAux.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RefUpdWin1 () := KReplay.lz_vm "##@4C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z6ZIface3arrI47Corelib7Numbers7BinNums1Z00I!tEp<InflateState=i!s3%_state00C56Stdlib6ZArith6BinInt1Z3eqbC!tV}8is_wsizeK!v$?1!vF,4Init9Datatypes4bool00!sF25Logic2eq00!x%x2SM!t`<6option!vq?le!vq~e:iset_whave!t4~!t4&next!t4~!t4&size!x7x5shl32!z:@!sD>8positive03!|1~!|1$bits!uxx4sretK!{3C1!uV~;!xR%indow!uYx8arr_bli!zg~e9is!u9'!~U<subC!#4v;negb!utx6wrap32!#4<=t!#8/~!z|$!#3+~!t2'have!u[=addK!#8r:!{Cr:RefUpdWin19updw_body!t1~pdw_core".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition sA (s1 : inflate_state) : inflate_state :=
  if is_wsize s1 =? 0 then iset_whave (iset_wnext (iset_wsize s1 (shl32 1 (is_wbits s1))) 0) 0 else s1.

Definition updw_core (s : inflate_state) (src : arr) (end_ copy : Z) : inflate_state :=
  let s := sA s in
  if is_wsize s <=? copy then
    let s := iset_window s (arr_blit (is_window s) 0 src (end_ - is_wsize s) (is_wsize s)) in
    iset_whave (iset_wnext s 0) (is_wsize s)
  else
    let dist := wrap32 (is_wsize s - is_wnext s) in
    let dist := if copy <? dist then copy else dist in
    let s := iset_window s (arr_blit (is_window s) (is_wnext s) src (end_ - copy) dist) in
    let copy := wrap32 (copy - dist) in
    if negb (copy =? 0) then
      let s := iset_window s (arr_blit (is_window s) 0 src (end_ - copy) copy) in
      iset_whave (iset_wnext s copy) (is_wsize s)
    else
      let s := iset_wnext s (wrap32 (is_wnext s + dist)) in
      let s := if is_wnext s =? is_wsize s then iset_wnext s 0 else s in
      if is_whave s <? is_wsize s then iset_whave s (wrap32 (is_whave s + dist)) else s.

Definition updw_body {St} (src : arr) (end_ copy : Z) (s : inflate_state) : SM St (option inflate_state) :=
  let s := if is_wsize s =? 0
           then iset_whave (iset_wnext (iset_wsize s (shl32 1 (is_wbits s))) 0) 0
           else s in
  if is_wsize s <=? copy then
    let s := iset_window s (arr_blit (is_window s) 0 src (end_ - is_wsize s) (is_wsize s)) in
    sret (Some (iset_whave (iset_wnext s 0) (is_wsize s)))
  else
    let dist := wrap32 (is_wsize s - is_wnext s) in
    let dist := if copy <? dist then copy else dist in
    let s := iset_window s (arr_blit (is_window s) (is_wnext s) src (end_ - copy) dist) in
    let copy := wrap32 (copy - dist) in
    if negb (copy =? 0) then
      let s := iset_window s (arr_blit (is_window s) 0 src (end_ - copy) copy) in
      sret (Some (iset_whave (iset_wnext s copy) (is_wsize s)))
    else
      let s := iset_wnext s (wrap32 (is_wnext s + dist)) in
      let s := if is_wnext s =? is_wsize s then iset_wnext s 0 else s in
      let s := if is_whave s <? is_wsize s then iset_whave s (wrap32 (is_whave s + dist)) else s in
      sret (Some s).

Lemma updw_body_eq : forall {St} src end_ copy s,
  @updw_body St src end_ copy s = sret (Some (updw_core s src end_ copy)).
Proof.
  ltac2:(KReplay.run1z (kr_t_RefUpdWin1 ()) [] "##]>p%1p%2p'2p200g00!s'$1IS10Q1!s1$gS11g003RS12g003oS13f0O1g005SS14O2S15g0061S16Q16g006QS17g006kS18f6g008CS19Q11O1O2S1:Q16Q18f7Q!s;-;g008eS1<Q13!sF$1f0g009BS1=g00:hS1>g00<NS1?f2g00>4S1@g00?OS1Ag00?mS1B!tf$@RS1Cf2O1O2O2Q14!s'&S1Df2n010!s#$20000S1EO1S1Ff3O2S1Gg00B6S1Hf6!th'g00CPS1IQ11Q1=Q!tQ$D2S1JQ1Eg00EYS1K!vG%G7S1LQ!sv%MQ14f5g00H\S1Nf4Q1FO2Q1FO6O2S1O!ta&3Q1O!ur%PO2O!uk%;g00I9S1QQ!w4$IWS1RQ1Nf!sD%0g00K3S1Sf3Q!s>$Q1Fg00KPS1T!tI&UO2O1S1VO2f3Q1V!ue3W!sE%X!tQ$O1S1YQ!ue/Q!u`-Q1J!s%$EQ!uY$Q1MQ1Uf5Q1Nf4f3O2Q1W!uF%Z!sG'LQ1ZO1!ur$!sL$Q1XO2Q1X!sM%[!s5&3Q1[!um%\!um%!tN66!s+$Sg00M4S1]!s7'2Q1T!th$ZQ1Rg00NXS1^!s:$!tF$!uS$O2S1_O1!t6$_O1O2!sW$_!w:&_!v/-101S1`O1S1a!sT$`!sT%=Q1`!v|$^Q1a!s{+Q1`!sa3bO2O3!s;1!s41!uQ>GQ1P!s2'YQ1\Q1b!sp?O2O3O3f0Q!|,&!wf%?f1Q1@Q1AQ1BO1Q1Cf1!{Z3O1f!s6$6!s%$7Q1;!}2&8!}2/cf0Q1H!}F,!xu4!t>'3!t>23!|r5d!x|-dO1S1eQ14f6Q1Nf5!u2$!s;$fO2Q1f!y/%g!{v,g!t^%h!{v+cQ!{q$!{T%f4!{l%Q1Sf4!{g'f!xn$!s{$i!{9%jO2f4Q1j!{b3k!sE%l!{b+m!ukAJQ!uC,eQ1i!u;&f!u]$nQ1k!u5%o!ug-o!{e%!ud'lO2Q1l!sM%p!s5&3Q1p!u\%qO2O3S1r!tT8!{h&Q!{c6o!z\'T!t?&k!{^'s!{^&s!{^+s!vz&s!z{3tO1S1u!sT$t!{^+t!t$'u!s{+Q1t!sa3v!u-%w!{aC!uJ8f0Q1h!uI'mQ1qQ1v!{`Gg00O5S1xQ1:!#4`@D!wU-D!#4<03!s8$S1yO2Q1y!w]%z!z;,z!{3%O3O2!z403!z4,!#6u'y!wD$D!sX$1S1{!#6m${!z11O2!tN$!s,%!}8+c!}8&9!}8/|!}8%8!zK?!};'4!};24!};5}!u{-}O1!t{$}O1S1~f7Q1Nf6f5O2S20!uP,5!uP'3!sX&~!uP$21O2f5Q21!|[222!v]$23!t7,23!w4%!t/%!vZ&5Q22!so%4O2Q24!s\%5Q2!w;&25!uv$26!#8Y&8!{oM23!{o,!tK$!t9%O2S27!{o%27!{o'27!v=%27!{4228O1S29!sT$8!{o'28!t$&29!s{+Q28!sa3:!#8O4!u9<f0Q26Q2:!#7~:xQ1;Q1rO2!s1'wO2i201bn0112001!sW%pB2120!s:7!#8i$f1!#8@9!#81Af!x7,f!x6&!#7Y'!#84$!s/'!x/$;!|D+2;!w8%<!#7YM!so$Q1T!#95%1S2=O2f4Q2=!y|3>!sE%?!#7Y&2@!#7YA!u>4!t3$f6Q1nQ2>!u3%A!zr-A!ub02?O2Q2?!sM%B!s5%13Q2B!uZ%CO2O3S2D!#7WQ2A!zf-AO1Q!uM%O2S2E!zf&E!zf+E!zf&E!z'3FO1S2G!sT$F!zf+F!zf'G!s{+Q2F!sa3H!u-%I!#6f;0!#7W@2<!uI&2@Q2CQ2H!so?!{90!#7R?f2!wr,!#6$$!#7P+!#I4$!s/'!wV$J!z2,JO!#7PL!sh$Q1T!#J-%1S2KO2f3Q2K!#7SL!#7DDf4!uB,4!t>%4O1f7Q!#6b8!sJ-!tb%L!#6e$L!{g3M!ur%N!zq-NO!#6e7M!so%OO2Q2O!s\%PQ!s5$13Q2P!z-%Q!#6eVN!z}-NO1!t9&O2S2R!z}&R!z}+R!z}&R!zB3SO1S2T!sT$S!z}+S!z}'T!s{+Q2S!sa3U!#6eQQQ2U!#6e?2D!#6e'2IO2!#6`J!#6t87Q18f4!#=b,2V!tY$8f5!s;/WQ!#R8,Q15!#=e+0!#=e10O!#=e1f0!y+3XO1S2Yf!t#$ZQ1H!tN,!zX32X!yP-!s]$[Q14f3Q1Nf2Q2YO!s'$!yD$\!|n,\!u&%]!#7z&2W!|u01!{9,1!{9&2Y!y5$!t0$^!zH%_O2f1Q2_!u33`!sE%a!#7z'b!u8@!u;/2[Q2^!u3&f!yC$`!u2%c!u\-c!|-%!uY'aO!s'$!sM$d!s5%13Q2d!uY%e!{w'4!{wNc!{w-cO1Q!uI%O2S2f!{w&f!{w+f!{w&f!{<3gO1S2h!sT$g!{w+g!{w'h!s{+Q2g!sa3iO!#Q/E!uG92ZQ2!uG'2bQ2eQ2i!sp?!|H%eQ17Q2Vg00OOf4f3f2f1f0O5!t66g00Q2f0!sJ%O4!sf&i211spB0121i224copy!s4$2i234end_!s4$3i243src!s3$4i252St!s2$5o").
Qed.

Lemma updatewindow_unfold : forall {St} (hooks : zhooks St) s src end_ copy,
  updatewindow hooks s src end_ copy =
  sbind (match is_window_blk s with
         | Some _ => sret (Some s)
         | None =>
             sbind (zalloc hooks (shl32 1 (is_wbits s)) 1)
                   (fun r => sret (match r with
                                   | None => None
                                   | Some (b, g) => Some (iset_window (iset_window_blk s (Some b)) (iarr_u8_of g 0 (shl32 1 (is_wbits s))))
                                   end))
         end)
        (fun so => match so with None => sret None | Some s1 => updw_body src end_ copy s1 end).
Proof. intros. reflexivity. Qed.

Lemma updatewindow_some : forall {St} (hooks : zhooks St) s src end_ copy b,
  is_window_blk s = Some b -> updatewindow hooks s src end_ copy = sret (Some (updw_core s src end_ copy)).
Proof.
  intros St hooks s src end_ copy b Hb. rewrite updatewindow_unfold, Hb.
  unfold sbind at 1. unfold sret at 2. cbn [mbind fst snd].
  etransitivity; [| apply updw_body_eq]. reflexivity.
Qed.

Set Implicit Arguments.
Unset Implicit Arguments.

Section Walk.
Local Notation LFX := 0x2eb40. Local Notation DFX := 0x2ea98.

Local Ltac sepc := cbn; sep_solve.
Local Ltac srcs H := let Hc := fresh in let Hs := fresh in intros Hc; pose proof (H Hc) as Hs; unfold sep in Hs |- *; cbn; lia.

End Walk.

Section Entry.
End Entry.

Section AllocCall.
End AllocCall.

Section AllocRet.

Context {s : inflate_state} {src : arr} {pend ZP WB : Z} {sf : Z -> Z}.
End AllocRet.
