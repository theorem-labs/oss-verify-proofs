(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefInflateEqB.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InflateArms.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ModelRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefZApi.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefUpdWin1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflate_runA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateCalleeSpec2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeD.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeT.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeH.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeK.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeS1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeS2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeS3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeFR.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeTY.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateEqD.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateEqF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefInflateEqS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RefInflateEqB () := KReplay.lz_vm "#$>YI99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z<InflateState2iw00C:!t%j=Ref!t+&EqB5Frame2FPI47Corelib4Init5Logic3and00!sA82eq!s@/7Numbers7BinNums1Z00C!v+k6ZIface7arr_lenC!w+x9ic_outbuf!t-y3w_c!t$y<ic_total_out!t1y6ir!t'}3w_rC!z=8no!tAz7is_mode!uG|s!t$zMEM!t$y4SYNC!#3k~e3FPr!#3Q19Datatypes4bool!#39m;!tL&Arms=codelens_body!uZ~me<FPr_bind_run!#8\x=i!s3%_state!vQn!#9j0g!{$z5abind!xVx7DECODE1!u/y:is_lenc!#3<{!t/&bit!wAz2AMC56Stdlib6ZArith6BinInt1Z3ltb!tDy8code_valK!#>k>2!sD=8positive!sKI3!#3j<unit!#3jy8DROPBITS!vcy9!vc$!y1p!u40set_lens!#<\|hav!|Fz2u!u,z9iset!u/q!#FH%6wrap32!}D=add!#=}yaretK!#<t@1!|P<6option!#J13!sh-prod00!uP=eqb!{%yNEEDBITS!#3m?1!tJx6go_bad!y<sMMSG_invalid_bi!}X$gth_repea!x3=!wk'2!ubx4!w&1!tJ:1K!y7A1!vJs7arr_ge!#JM}lens!{==sub!#:;F1!tn}n!#Rx{8is_ndis!#3>B!z/y;lens!{Z9!#W0+1I!#6+{s00K!t'~1!#KV~e8!#KV&!t4~me:!#HG%_fp!wh83and!{a{:irset_!#G\|!t/&hold!~]<6shiftr!~;{r!tL%!t+|!v[}6wset_rK!#Ha@!y1z!#CF$!#FUo!#9d-s!#9dm!#DF-16!wR~_s!~h~me;!#Bd&_fp!u<~!#dxz9icset_msg!zP~!#bW~BAD!#dx76eq_ind!#l875False!#l;>!#@N+!#lz84True00K!sB=1!td89!tH$_!#[Vz5BITSv!{V~me>!#@',_fp!#?lx8ivarian!#Wb{arm_HEAD!#9Xzs_wrap!u2y!|_~ate6TYPEDO!u1x4HOL!}d3!#;`,andb!sD=negb!#?u;4lan!#>my8is_w!#BK~set!t/~!t/&check!t/y;icrc32_init!yMyCRC!#N$x8INIT!#cJ|5FLAGS!{9<3or!{8=6modulo!tgl!#BN-64!s}s5shl32!s|sJ!#[U$correct_header!{1r!t9&:Z_DEFLATED!t%sNMSG_unknown_compression_metho!#_&sG!#_&-window_size!|Ox3aux!|Jy!#Dg$dmax!#5m~flag!#mwx?set_adl!zot!u<0=i!t1$!#6|r!#>P0DICTI!#Aay4TYPE!xP{!#:6$up!#>X}!xJ$!#UC<list0!#5ns5wrap8!tDB!#Vay6iv_!~S|;!#QD$!{:$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma match_copy_len : forall win ob put from copy,
  arr_len (fst (fst (fst (match_copy win (ob, put, from, copy))))) = arr_len ob.
Proof.
  intros. unfold match_copy. cbn [snd].
  apply (loopZ_ind (fun st : arr * Z * fromptr * Z => arr_len (fst (fst (fst st))) = arr_len ob)); [|reflexivity].
  intros [[[o p] f] c] H. cbn [fst snd] in *. rewrite arr_len_set. exact H.
Qed.

Section Frame.
  Variable NO : Z.
Variable T0 : Z.
Variable O0 : Z.

  Definition FP (w : iw) : Prop :=
    arr_len (ic_outbuf (w_c w)) = NO /\ ic_total_out (w_c w) = T0 /\ ir_out (w_r w) = O0
    /\ is_mode (w_s w) <> MEM /\ is_mode (w_s w) <> SYNC.

  Definition RETOK (rc : Z) (w : iw) : Prop := rc = Z_NEED_DICT /\ ic_next_out (w_c w) = ir_put (w_r w).
  Definition FPr {A} (res : ares A) : Prop :=
    match res with ARun _ w => FP w | ALeave w => FP w | ARet rc w => FP w /\ RETOK rc w end.

  Section Rules.
    Context {A B : Type}.
    Lemma FPr_bind : forall (m : AM A) (f : A -> AM B) w,
      FPr (m w) -> (forall a w', FP w' -> FPr (f a w')) -> FPr (abind m f w).
    Proof. intros m f w Hm Hf. unfold abind. destruct (m w) as [a w'|w'|rc w']; [exact (Hf a w' Hm) | exact Hm | exact Hm]. Qed.
    Lemma FPr_bind_run : forall (m : AM A) (f : A -> AM B) w a w',
      m w = ARun a w' -> FPr (f a w') -> FPr (abind m f w).
    Proof. intros m f w a w' E H. unfold abind. rewrite E. exact H. Qed.
  End Rules.

  Lemma restore_fp : forall w, FP w -> FPr (amodify RESTORE w).
  Proof. intros [s c r] (F1 & F2 & F3 & F4 & F5). unfold FPr, amodify, RESTORE, FP. cbn [w_s w_c w_r] in *. sacc. repeat split; assumption. Qed.

  Lemma fast_fp : forall w, is_mode (w_s w) = LEN -> FP w -> FPr (amodify (fun w0 => LOAD (inflate_fast (RESTORE w0))) w).
  Proof.
    intros [s c r] E (F1 & F2 & F3 & F4 & F5). cbn [w_s w_c w_r] in *. unfold FPr, amodify, RESTORE. cbn [w_s w_c w_r].
    match goal with |- context [inflate_fast (mkW ?a ?b ?d)] =>
      pose proof (inflate_fast_frame_proof a b d) as FR; cbv zeta in FR; destruct FR as (_ & FRL & _); revert FRL;
      rewrite (inflate_fast_eqo a b d); pose proof (ff_loopo_mode a b d) as HM; destruct (ff_loopo a b d) as [f mm] end.
    cbn [snd] in HM. unfold ff_posto, LOAD. cbv zeta.
    destruct mm as [[md [mg|]]|]; cbn [w_s w_c w_r]; unfold wset_r, FP; cbn [w_s w_c w_r]; sacc; rewrite F1; intros FRL.
    - destruct HM as [-> | ->]; (repeat split; [exact FRL | exact F2 | exact F3 | discriminate | discriminate]).
    - destruct HM as [-> | ->]; (repeat split; [exact FRL | exact F2 | exact F3 | discriminate | discriminate]).
    - repeat split; [exact FRL | exact F2 | exact F3 | exact F4 | exact F5].
  Qed.

  Ltac fp_state :=
    first [ assumption
          | unfold FP; cbn [w_s w_c w_r wset_s wset_c wset_r RESTORE]; unfold fixedtables; sacc; rewrite ?arr_len_set, ?arr_len_blit;
            repeat match goal with |- _ /\ _ => split end;
            first [ assumption | reflexivity | (intros XX; cbv in XX; discriminate XX)
                  | match goal with H : is_mode ?s = _ |- is_mode ?s <> _ => rewrite H; intros XX; cbv in XX; discriminate XX end
                  | match goal with |- (if ?b then _ else _) <> _ => destruct b; intros XX; cbv in XX; discriminate XX end ] ].

  Create HintDb fp discriminated.

  Ltac fp_step :=
    cbv beta zeta;
    lazymatch goal with
    | |- forall a w, FP w -> _ => intros ? ? (?&?&?&?&?)
    | |- FPr (ARun _ _) => unfold FPr; fp_state
    | |- FPr (ALeave _) => unfold FPr; fp_state
    | |- FPr (ARet _ _) => unfold FPr; split; [fp_state | split; [reflexivity | cbn [w_c w_r wset_s wset_c wset_r RESTORE]; sacc; reflexivity]]
    | |- FPr (abind (gs _) _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FPr (abind (gr _) _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FPr (abind (gc _) _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FPr (abind aget _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FPr (abind (BITS _) _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FPr (abind HOLD _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FPr (abind (us _) _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FPr (abind (uc _) _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FPr (abind (ur _) _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FPr (abind (amodify RESTORE) _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FPr (abind _ _ _) => apply FPr_bind; [|]
    | |- FPr ((if ?b then _ else _) _) => destruct b
    | |- FPr (if ?b then _ else _) => destruct b
    | |- FPr (match match_copy ?wn ?st with _ => _ end) =>
        let ML := fresh "ML" in let ob := fresh "ob" in
        pose proof (match_copy_len wn (fst (fst (fst st))) (snd (fst (fst st))) (snd (fst st)) (snd st)) as ML;
        cbn [fst snd] in ML; destruct (match_copy wn st) as [[[ob ?] ?] ?];
        cbn [fst w_s w_c w_r wset_s wset_c wset_r] in ML; sacc_in ML; rewrite ?arr_len_set, ?arr_len_blit in ML;
        let LL := fresh "LL" in assert (LL : arr_len ob = NO) by (rewrite ML; assumption); clear ML
    | |- FPr ((match ?x with _ => _ end) _) => destruct x
    | |- FPr (match ?x with _ => _ end) => destruct x
    | |- FPr (amodify RESTORE _) => apply restore_fp; fp_state
    | |- FPr (amodify _ _) => apply fast_fp; [cbn [w_s wset_s wset_c wset_r]; sacc; first [assumption | reflexivity] | fp_state]
    | |- FPr _ =>
        first [ solve [eauto 3 with fp nocore]
              | progress (cbv beta zeta delta [aret aleave areturn aget agets gs gc gr us uc ur BITS HOLD DROPBITS INITBITS BYTEBITS
                                              set_mode set_msg go_bad set_adler_check CRC2 CRC4 aux set_back add_back set_lens
                                              PULLBYTE crc_input NEEDBITS DECODE1 DECODE2]) ]
    end.
  Ltac fp := repeat fp_step.

  Hint Extern 1 (FP _) => fp_state : fp.

  Lemma NEEDBITS_k_fp : forall k n w, FP w -> FPr (NEEDBITS_k k n w).
  Proof. induction k as [|k IH]; intros n w (F1 & F2 & F3 & F4 & F5); cbn [NEEDBITS_k]; fp. Qed.
  Lemma NEEDBITS_fp : forall n w, FP w -> FPr (NEEDBITS n w).
  Proof. intros n w HF. unfold NEEDBITS. apply NEEDBITS_k_fp. exact HF. Qed.
  Hint Resolve NEEDBITS_fp : fp.

  Lemma DECODE_k_fp : forall k p index need w, FP w -> FPr (DECODE_k k p index need w).
  Proof. induction k as [|k IH]; intros p index need w (F1 & F2 & F3 & F4 & F5); cbn [DECODE_k]; fp. Qed.
  Lemma DECODE1_fp : forall p n w, FP w -> FPr (DECODE1 p n w).
  Proof. intros p n w HF. unfold DECODE1. apply DECODE_k_fp. exact HF. Qed.
  Lemma DECODE2_fp : forall p l w, FP w -> FPr (DECODE2 p l w).
  Proof. intros p l w HF. unfold DECODE2. apply DECODE_k_fp. exact HF. Qed.
  Hint Resolve DECODE1_fp DECODE2_fp : fp.

  Lemma lens_repeat_fp : forall copy len w, FP w -> FPr (lens_repeat copy len w).
  Proof.
    intros copy len [s c r] (F1 & F2 & F3 & F4 & F5). unfold lens_repeat, us, FPr. cbn [w_s w_c w_r wset_s].
    lazymatch goal with |- context [loopZ ?n ?st ?a] => destruct (loopZ n st a) as [[l h] cp] end.
    unfold FP. cbn [w_s w_c w_r]. sacc. repeat split; assumption.
  Qed.
  Hint Resolve lens_repeat_fp : fp.

  Lemma arm_DONE_fp : forall w, FP w -> FPr (arm_DONE w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_DONE. fp. Qed.
  Hint Resolve arm_DONE_fp : fp.
  Lemma arm_LENGTH_fp : forall w, FP w -> FPr (arm_LENGTH w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_LENGTH. fp. Qed.
  Hint Resolve arm_LENGTH_fp : fp.
  Lemma arm_BAD_fp : forall w, FP w -> FPr (arm_BAD w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_BAD. fp. Qed.
  Hint Resolve arm_BAD_fp : fp.
  Lemma arm_LIT_fp : forall w, FP w -> FPr (arm_LIT w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_LIT. fp. Qed.
  Hint Resolve arm_LIT_fp : fp.
  Lemma arm_MATCH_fp : forall iv w, FP w -> FPr (arm_MATCH iv w).
  Proof. intros iv w (F1 & F2 & F3 & F4 & F5). unfold arm_MATCH. fp. Qed.
  Hint Resolve arm_MATCH_fp : fp.
  Lemma arm_DISTEXT_fp : forall iv w, FP w -> FPr (arm_DISTEXT iv w).
  Proof. intros iv w (F1 & F2 & F3 & F4 & F5). unfold arm_DISTEXT. fp. Qed.
  Hint Resolve arm_DISTEXT_fp : fp.
  Lemma arm_DIST_fp : forall iv w, FP w -> FPr (arm_DIST iv w).
  Proof. intros iv w (F1 & F2 & F3 & F4 & F5). unfold arm_DIST. fp. Qed.
  Hint Resolve arm_DIST_fp : fp.
  Lemma arm_LENEXT_fp : forall iv w, FP w -> FPr (arm_LENEXT iv w).
  Proof. intros iv w (F1 & F2 & F3 & F4 & F5). unfold arm_LENEXT. fp. Qed.
  Hint Resolve arm_LENEXT_fp : fp.
  Lemma arm_LEN_fp : forall iv w, is_mode (w_s w) = LEN -> FP w -> FPr (arm_LEN iv w).
  Proof. intros iv w E (F1 & F2 & F3 & F4 & F5). unfold arm_LEN. fp. Qed.
  Hint Resolve arm_LEN_fp : fp.
  Lemma arm_LEN__fp : forall iv w, FP w -> FPr (arm_LEN_ iv w).
  Proof. intros iv w (F1 & F2 & F3 & F4 & F5). unfold arm_LEN_, set_mode. eapply FPr_bind_run; [reflexivity|]. apply arm_LEN_fp; [reflexivity|fp_state]. Qed.
  Hint Resolve arm_LEN__fp : fp.
  Lemma codelens_body_fp : forall w, FP w -> FPr (codelens_body w).
  Proof. ltac2:(KReplay.run1z (kr_t_RefInflateEqB ()) [] "#&6-p%1p%2p%3p%4p%5p'2g0000S10g001KS11f0O1g002kS12g003FS13g003`S14g004>S15Q!s1$5VS16g0076S17f1O1O1O2p,2NOO3S18Q12Q13!sQ%8PS19Q!sL'p,2T0O3!sG/:3S1:g00;PS1;!sL+O!sL%g00<jS1<!sT+=CS1=g00>aS1>!sT%S1?g00@;S1@O3O1Q!sT'Q!s>$AUS1AO3O1O2O2O2S1Bg00C0S1Cg00DQS1Dg00E1S1Ef2O1O2f0!sd'5!s+$6Q17f3!uX2F!u7+Q!uS%4!uS7Q1:Q1;!sB+!uI&!tn-=Q1>!sE%S1GQ!u54GQ!u01H!tD35!tD-S1I!tG35!tGA!sE$S1J!tG5J!tG-S1KQ1CQ1DQ1Ef6!v@1!tS$7!tS0L!tS38!tSA!sE$S1M!tS5M!tS0N!s~39!s~-S1O!t%6!sH$S1P!t%5P!t%+S1Q!uT,:!uT1!t5$;!t50R!t56<!t5%S!t55S!t5-T!s`6=!s`%U!s`&S1V!sH-U!sc&S1W!tp,>!tp'!so1?O1O1!sl+X!sE3@!sE%!su&Yg00FTS1Zg00H>S1[Q!{i$IdQ1[Q1[f0i201spB0120O2S1\Q1[g00K=S1]!sz$Dg00LYS1^g00N6S1_!#3>%OWS1`f0O1O2!sN+Q8S1aQ1D!sG$RQS1bg00RnS1c!s[&TMS1dg00TkS1eQ!s%'g00UPS1fO!~?&g!s,%hO2Q1]g00V5S1i!t0%VUS1jg00X3S1k!tL$1Q1iQ1]!uE$DQ!u6$!s5$!sW&YSS1lg00[1S1mf0O1Q1c!~Y%!s^'!sO&\O!up%]hS1nf0g00_HS1og00`_S1pQ!sd'dQ!tw$!si$!vU%S1qO1S1rQ1ig00a<S1s!sy%bWS1t!sL$000S1uO4!s1'v!s1$120!s9'O4!ua%c7S1wg00cYS1x!vv$4O2S1yO1S1z!uW$DQ1aQ1zO1S1{g00d9S1|Q!w#%Q!vQ&!uJ$zg00dVS1}Q1pQ!vJ%!u3$e!u6%1S1~O2!v\,iQ1zQ1jQ1k!#6e%20!vw-z!vw'DQ1{Q1|!v+&g00f4S21!tD1fRS22g00gnS23!t0&s!sA%i\Q!uB$24!v5+25O4S26Q!z,&zg00j>S27Q1~O1S28!s<$!to/!s=$9!s|/kXS2:Q1yg00l:S2;!vV%g00lZS2<!s1%n2S2=f2!u&$oPS2>Q1mf2!x?03!vH$dg00omS2?!vF'2@f1O2S2AO4O2!u,'O4i211b!x3$1O4n010!s#$20001!y,&2B!x_+2C!xW/!vc+!w|&dQ2?Q!{\&2D!vk-Q!x+02@!ww4!wk,4!s5$7Q2@O1S2E!vT3!s=%F!vT+Q!vO$Q!vJ'Q21Q!uW3!uR%S2G!u<,H!zm0!tr7!uB%!v[-IO1S2J!u/GJO1S2K!u/4!s=$L!u/?!w|$!tE'!{E'!tL%Mf1O2!uM9N!uM,O!uM,!x7-101!s41!t`$wQ1yQ!#5;%f0Q!}['!s9/!#4:1D!sB'Q1bQ1pg010RS2P!|N%!y>$Q!#6E&!#3l&!u+$!xu+DQ22Q!|X/Dg013OS2RO2S2S!u<'TO4S2U!s[+g013oS2Vf1f2O2S2WQ1u!zg20!zg'XO4i221pi233leni244copyn200112!{:$20123124S2YQ2Si252lcn10112500021!sN%S2Z!sz$5S2[!vk3i264here!sG$6S2\!#5Z&S2]fAQ1>fAO1fAg015PS2^g015jS2_Q1[!vG$7GS2`!vo$!sO&O3O2S2ag018dS2b!#9{$Q1^Q1_!sJ&O1S2cQ1`!s5-dO2S2eQ2\!t7$:JQ2cQ2d!s3$<2S2f!#<8&!#D<,!s`$!#D<+2g!#Bv2!sG$!#AI&2h!#@I2!sE'O!sE$i!#>X5!tj&j!#=j&2k!sH,2j!#=a&2lO2S2mO2S2nO2S2of=Q2fQ2hQ2nf9!s1$iQ2mf5!s1$kQ2lf1f0O4!s$%S2pQ12Q2gQ2oO2S2qeQ!s&'11fAO1eS2rO4Q1C!tf$^!v7'O3O2e!s9$0Q!#JR$!u7$8Q1B!#@7&!{G1cf3!#:$1D!#9N%3!u]%s!~X'!#=G5Q1l!#<W'cf5!{|%!#;s8Q!#;V+!#6K&!tG3!#4J,!sA$!#;7:!#Hb$2tQ!#7M;3O1Q!#7@93!#7@9tQ!#6,A!s_$J!s_8!#4?J!|s5!#LD+FQ!#J`%IQ!#IJ+!wq37!wq:7O!#B7@!wn19!wnR7!wn=7!wn?!#J\$2u!wn=7!wn=7!wn:u!wnC7!wn:u!wn`!#Mr'LQ!#L\%OQ!#Kd+!wn3;!wn:;!wnP=!wnR;!wn=;!wn?!#M:$2v!wn=;!wn=;!wn:v!wnC;!wn:v!wn`!#P4'RQ!#O<%VQ!#Nb+!wn3?!wn:?!wnPA!wnR?!wn=?!wn?@!wn%w!wn=?!wn=?!wn:w!wnC?!wn:w!wn`!#S2'XQ1Y!wT&B!v6&S2x!vQ'!w}2!#C5%!wp-D!v2%y!wsLF!wsRD!ws=D!ws&S2zO1S2{!wy6E!tm%|!wy-S2}!w|2D!w|&S2~!t4:!x#7|!x#CD!x#:|!x#>S30!x&EC!x&&2b!wQ0C!ub$3!|FME!wQ:S32fBQ!#Cc7B!#Cc033!#Cc2B!#Cc-34!#Cc2B!#Cc-35!#Cc5!sH$S36!#Cc&37!sH,36!#Cc&38O2S39O2S3:O2f>Q2fQ34Q3:f:!s1$5Q39f6!s1$7Q38f2f1!#C`'3;Q12Q!u1%!tp1g01<MS3<g01=nS3=!u$&g01?OS3>g01?oS3?!u?+S3@!w?'2O2Q1oQ2>g01AMS3A!sK-B!sK,1O2S3C!#a%+39!#cE%3DeQ3De!t\-!w<,g01BkS3EfBQ3CO2S3FO1S3G!wO-!wL03G!#eC:Q3FO!#bN>!sF&S3H!#`=33H!#eE/O2eQ11!sV$eQ1CQ1iQ2`Q1ig01DHS3IQ3FO3O2S3JeQ3J!sI'!zf+fB!uk%KeQ3Ke!sA$!#GU;!{0GH!{02f2O5!#C]=!syGL!sy36!sy'!#?h7!syGP!sy3:!sy'!#;s7!syGT!sy3>!sy'!#7~$Z!sjFW!sj2S3L!#Pn,Q2a!#3o,lQ1m!#NA+3MQ1cfV!{<%NQ1vfAQ!#MN'12Q!#OC$!#O&3g01Dh!sl&g01FHQ14Q2!#OA+Q3Mg01G`!t''1O4O2S3OO1S3!#h~43P!zX2S3QeQ3Q!|Z<I7S3RfAQ3OO2S3SO1S3T!|Z<T!|Z=S!|ZB!sF$S3U!u$5U!|Z8S!|Z2Q3IQ3S!|U%VeQ3V!|U+lQ!w@+!#U-%3WeQ3W!|XE!x4%rQ1u!|1E!sR-!{bD!sR-!{;D!sR-!zl5!sC-A!uw$RfAQ1q!y2+O2S3XQ2^Q2_Q1iO1!vI-!sP$n!sP&Q1oQ1p!vF$!#hP-S3YO2S3ZO3O2!ziGQ3YO1S3[!x25[!z44\eQ3\!z49Q3ZO1S3]!y}<]!y}=Z!y}B!sF$S3^!tq5^!y}8Z!y}'D!vZ$DQ1tQ!v/%S3_eQ3_!sD'1s!sD0!s=5X!s=$O9!xJ9AO5O2ei273H13pB0127i283H1!#lu$8f1f0O2n20!#@k&12!s/&!sF%i293H1!#gC$9!sSB9i2:3H1!s3%:!sSB:i2;2H9!s2$;!sRB;i2<3w'!tT%<i2=2a!s2%=!|y2!ux71O5O2pB1000i2>2w'pB112>i2?1a!s1$?eO7!sa3!#6F%!v[$!vy0!#7n&3L!vy+@2H8!t\$@i2A2H7!s2$A!uIBAi2B2H6!s2$B!sRBBi2C2H5!s2$C!sRBCi2D2H!#9:$D!sRBDi2E3w'!s3%Ei2F2a!s2%F!vu;!#:dCG!#;P2!wD-!w>%!w9=1Q32fB!vs$Q2b!#KK5CO!#M0%3`!s]'!#I_,!sD$!#PC42y!#P7<C!#P7<C!#K69y!#K6BC!#K69y!#P7KS3aQ2[fBQ3`!ux'C!v+'{!#Ob+!tB-EO!#S6=!#D{%b!u}=E!u}=E!u}&S3cO1S3d!t-03b!v'-S3e!v-8E!v-&S3fO1S3g!sh4!v4+S3h!v7AfDO!#N1/zQ2{Q2}fCg01JTS3iQ2zfC!#MI8CO!#MI0j!#8H/!sG'!#MI'k!#8O1!sE+!#MI$l!#8Q4!#O_&m!#MI'n!#8S,m!#MI'oO2S3pO2S3qO2S3rf?Q2fQ3kQ3qf;!s1$lQ3pf7!s1$nQ3of3f2!#ML&Q12Q3jQ3rO2S3seQ!s&'11fCO1eO3!#@&&}!v%$!#9e%!#?t;z!yB3H!u:%tQ2C!#@$>!s^4LO1O1Q2C!#@1>!s[4P!s['!#@:=!s[4T!s['!#@C0!y$+!sL%W!u>%uQ2C!#G37!xH+3<Q!#Po$AO1Q3>Q!#Pe$!#G~%v!sq'!#Pe'Q!#P`$!sF&w!sF,1O2S3x!#>`+2m!#?v&yeQ3y!#?v:EfAQ3xO2S3zO1S3{!#@$;{!#@$<z!#@$A!sF$S3|!#@$4|!#@$7z!#G#6z!#@$$}eQ3}!#PV0WO1fA!ua%~eQ3~!z-E!$&x&2B!yzE!sR-!yqD!sR-!yhD!sR-!#Nj7!sC'!#N@01|Q3MQ21O2S40!#7B7!$+A,Q!$+41!$++,!#~M3<Q!#N:'E!{G%>!#OI%!s5%!$'u,S4!$%':!$'W2!#]82z!#}$'25fB!s<'!ws$!xW'g01L=S42f0g01MZS43Q17!x6$23!y:$3i2G1w!t>$GS44!se2Q3R!s`$O:S45Q1>f!#~l$PZS46!se%!s`%!#8>%47fBQ!#[N$!|&2!tF%B!tF&S48!|#;48!|#,3:!zE$49eQ49!}$:42fBQ48O2S4:O1S4;!t#<;!}$<4:!}$A!sF%S4<!}$44<!}$74:!}$64:!}$$4=eQ4=!|b?!}\/Rf2Q!w?%2O1Q!w:'O2S4>!|s9!sc16!sc&6!sc2?!}+9!sc1:!sc&:!sc2@!}=9!sc1>!sc&>!sc2A!#8/+f!#P1>4!#c/$S4BO1S4C!s?1AO3S4DO1S4EO2S4FO2S4GO2S4H!$#r'4G!$#r'4F!$#r$4CQ4EQ4Bg01R4S4I!xN$d!$0|&!s%$!s2%!s++!s%&IO1!s$3S4J!s/'!$2I$4p-0!|8$RPS4Lg01RmS4M!s;'SRS4NQ4LQ4Ln!$-I&3!~8$!~=&Q4Li2H1z!sD$H00030010122!s'$i2I1!$--$Ig01SnS4O!$;J%2?Q4JO1S4PO1O1f0O6S4QQ!tO$TJQ4Lf0O2S4Ri2J3H19pB212Ji2K2XX!su$KQ4CeQ4DQ!v+%!uB0!t}$!u8%!s-,LQ!u>$!u;<!sB2!u7'!sB$!uR9!uM%Q!uH%2?Q!u@/S!sx$R!u,%!u#'Ee!#Ar-!#Vd@!zB%A!zB&S4TO1S4!#\#44!#\#2S4VeQ4V!#={:RfAQ4TO2S4WO1S4X!#3y;X!#3y<W!#3yA!#A#$4Y!t{5Y!t{4Z!#3|$!t[$[!#4#4W!}1%\eQ4\ei2L3H1!#R=$Li2M3H1!#R>$M!#PjAMi2N3H1!#R?$N!sSBNi2O3H1!#R@$O!sSBOi2P3H1!#;;$P!sSBPi2Q3w'!yN%Qi2R2a!s2%R!#6Q1!#4A31!x}&1!#4A/!#R$4S4]!#R'&!#LG'iQ44Q47!#R'&!t'&2Q23!#k9%4^eQ4^!#AaA!#>h$4f!tG$!#A[;!sL'6!sL'!#AU7!sL':!sL'!#AO7!sL'>!sL'!#6y$r!sF&2`!sF&!#ct$4_eQ4!#]>%!sc-!sC&`eQ4`!#45$L!yHI!yAI!y:I!y3I!y+%!x~;!uJ-1!xj9!xg'!#Kl,!#BA-!xl&Z!}^$!#D>ZDO!#D>/!s5%!$I5-!$F@94afBg01TiS4bQ3@!#}9$4cfB!#f5&4!#f5%4Q4cfBO3O2!#DW,!tjIC!tj1C!tj3S4dQ1pQ2@Q4b!#Mq%!sJ&~!|_$!u--S4e!#D;'!#xc6!#Nh+B!#Nh%!uI%!#NX+B!#XQ%O2S4f!#6'+!#x&'4geQ4g!#NH<BQ4fO2S4hO1S4i!#7K;i!#7K<h!#7KA!sF$S4j!#7K4j!#DF7h!#DF6h!|m%keQ4k!#NH-~!#3a&leQ4l!#3aG!xG=F!xG1F!z34!xD2F!xD2!#4bG!tM=J!tM1J!tMCJ!tM3!#5cF!tM=N!tM1N!tMCN!tM3!#6dF!tM=R!tM1R!tMCR!tM3!#7e@!tG=U!tG1U!tGCU!tG2S4m!#8L&neQ4n!#8i0!sC,oeQ4o!#8i>1!#8iG1!#8iG1!#8iG1!#8iY!vk141!vA3!$4h$4p!we/!#9CM9Q4e!#9>%!#nD%z!#V^/4a!sD&n0112101!#dW$pB212!tx+DQ1{Q4!#WBZ4d!#VmJAO1!tv3!#Y@-!tv$!sa$!#Dp$8!wIB!#EK$9!sLB!#sG$:!sLB:!s+$;!sLB;!s+$<!s+$=!xc8!uI1!#oBA!x7-!#bh%!uy,@!s+$A!t_BA!s+$B!sLBB!s+$C!sLBC!s+$D!sLBD!s+$E!s+$F!uy;!#e?,G!{F%qQ2C!v,N!#k}%!#AV$2~!#oLIFO!#qI74q!#qIB!s_$J!s_8!#qI;!$<E$!#^{-3dQ3efDQ3iQ3cfD!#m}8DO!#m}/4r!#>{/!sG'!#m}&4s!#?&1!sE+O!sE$t!#?+4!$C1%4u!#m}&4v!#?-,u!#m}&4wO2S4xO2S4yO2S4zf@Q2fQ4sQ4yf<!s1$tQ4xf8!s1$vQ4wf4f3!#S1-4rQ4zO2S4{eQ!s&'11fDO1eS4|O!#n$,3cfDO!#n$RI!u=%}Q2H!#n$OM!s^%~Q2H!#n'OQ!s^$50Q2H!#n-OU!s^%1Q2H!#n1@X!sO%2Q2H!#n1Qv!se'!#FK,w!s:,1O2S53!#mq554eQ54!#mq>53O2S55O1S56!#FO:56!#FO;5!$|K@!sF&S57!#FO357!#FO655!#FO555O!tt$8eQ58!#mq0X!#mq'59eQ59eS5:!yzD!#:}$EQ2G!ynE!sR-!ybD!sR-!yVD!sR-!#mt4!sC-AQ4bQ3v!#|P$5;fA!#NZ45;!#Al$!#NZ,!$o6?!#?f+@!#6'$!#M|05<!z[T!sl%!zW,!#7%$O2S5=!zS7>eQ5>!zS@=O2S5?O1S5@!zS<@!zS=?!zSB!sF$S5A!zS5A!zS8?!zS7?!zS%BeQ5B!zS-2@!zO'CeQ5C!#M|V!wi-4p!wi-!#MIV!#EE3!#6T$5D!s~/!#LzU!s~4!#6t$5E!s~/!#LSU!s~4!#7<%F!s~/!#L+O!sx4T!sx%G!sx-S5H!#K@%5IeQ5I!#K]0!sC,JeQ5J!#]H~!#]H~!#]H0!vDC!#?'$5K!w>/!#K]MFQ5<!$:{0!#5N3!#Ie~!#Ie~!#Ie2!uI-!#F^L!#>D%!#Ie~!#Ie~!#Ie63tQ2H!#L`N!#GT$O!$<|'!s<%gQ3h!#Gj%ffDQ!#Dw1f!#DwO4}Q2O!#DkI4~Q2O!#D_I50Q2O!#DSI51Q2O!#DG:52Q2OfAQ!#@DKKQ2N!#@DJ!sR$!#@DI!sR$!#@DI!sR$!#@D:!sC$!#@D'JO2S5L!#@D7L!#@D3!%-KB2M!#@D&J!#@D4M!#@DTJ!#@D1J!#@D&N!#@D6OeQ5O!#@D?NO2S5PO1S5Q!#@D;Q!#@D<P!#@DA!sF$S5R!#@D4R!#@D7P!#@D6P!#:g$SeQ5S!#@D-J!#@D&TeQ5T!#@D\M!#@D&J!#@Dd!sr$5D!sr/!#@8[!sr%E!sr/!#@+[!sr%F!sr/!#?xU!sl%G!sl-S5U!#?O&VeQ5V!#?l1!sC+WeQ5W!#?l~!#?l~!#?lE!v8%K!v~/!#?`MLQ5M!#?`<!#4M$!#?`~!#?`~!#?`7!uI$!#?`PO!#?`~!#?`~!#?`<O!#?`N!#?J$O!#j5A30!$@n$!sJ@afB!sJ$!t/$!#608D!%@l13Q2YQ2S!%=|4!%3kA!sk07!sk<!%/h@!sk0;!sk<!%'e@!sk0?!sk<!%#b1!s\%!$bo$Z!vU%fB!s:$!%Cs'!sC%Y!$T5'!s=&!$oD,2XfGQ1>fGO1fG!#?=&[!#?=%[!s@+O3O2!%DF$Q2P!s<&O1Q2Q!s2+O!%DF%!s7+f0!#;H$X!#h;,!%%J1!%D5,Q2Vf2f!t4$!%D,3fIO!$}O1!$'z'TfH!$G=+!$1y$H!#gN8HO!#gN/5Y!#?//!sG'!#gN&5Z!#?61!sE+O!sE$[!#?84!$T9%5\!#gN&5]!#?:,\!#gN&5^O2S5_O2S5`O2S5a!#iO$5ZQ5`!#gY$5[Q5_!#gY$5]Q5^f8f7!$|s'5b!#Ai5!$HK$HO!$HK%5c!#Af;c!#Af+5`!wf%deQ5d!$HK<HQ5cO2S5eO1S5f!t#<f!#Bg<e!#BgA!sF$S5g!#Bg4g!#Bg7e!#Bg6e!#=b$heQ5h!#BM:!$Gz6!$GQ6!$G$6!$FW3!$EbHQ4Q!$@r,!#=]$!$Bs+S!sB7!$A6,!$@4&4ZeQ4[eQ!$=y%!sP$!#<X80!#<XG0!#<XG0!#<XG0!#<X=FQ!$<Y=HO!$<Y3H!zP%ieQ5i!$w:As!~e$R!#G4>!sL-!#Ff=!sL-!#F@=!sL-!#Er7!$rr&2R!#E+&jeQ5je!sc3!sC&keQ5keS5l!x9~!x9s!#>p3!uM-!#D~A!$mJ,!#7`-!#WQ/DQ2WQ1ufHg01VDf1f2fHQ!#5D$5YQ5aO2S5meQ!s&'11fHO1eO4!yW'V!sY%O3!#Wt@!$w-+!yQG1t!yQG1t!yQG1t!yQA1t!y4'neQ5ne!sc3!sC&oeQ5oe!yN~!yN~!yN11t!yNO!y3%!#E:-0!#Dn3!%Fh/5X!#?F20f1!#?F8GO1!$y+:2XfG!tC$i2S2z!uV%S!s+$H!u|-12!tY$2112H12H!xF'Y!#Fo%!sV$2!uw$5li2T1o!#Cd$T01!#Cd&!u7+!#D:/B!#D:;A!t#,!#K7~!#K7mz!xu5!ub02!ub<!#C?$!y<BzQ1DQ!$w-%!#KP@!y<02x!y9,!#{J$BO1O!%CRLDO!%G}P!%Ib&!#MT+!$/['!sA$!$xb431!$xV<BO!$xV;B!$12831!$12BB!$12831!%Lf_!zn%i2U2H!$gy$Ui2V2H!$U1$V!y`BVi2W2H!%+o$W!sRBWi2X2H!s2%X!sRBXi2Y1H!s1$Y!sQBY!s+$>!s+$?Q14!{35!%Sj22O!%Sj82!yvP4!yvR2!yv=2!yv92s!yv=2!yv=2!yv92s!yvC2!yv92s!yv`!#3&G!uS$!%ju%!#]h-!#8A1]!sD&!sB'E!z|+Z2F!$^1$Zi2[2F!wZ%[!#;UAYi2\2F!{\%\!sRE]2F!{|%]!sRE^2F!{|%^!sRC!s+$Go").
Qed.
  Hint Resolve codelens_body_fp : fp.
  Lemma codelens_while_fp : forall k w, FP w -> FPr (codelens_while k w).
  Proof. induction k as [|k IH]; intros w (F1 & F2 & F3 & F4 & F5); cbn [codelens_while]; fp. Qed.
  Hint Resolve codelens_while_fp : fp.
  Lemma arm_CODELENS_fp : forall iv flush w, FP w -> FPr (arm_CODELENS iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4 & F5). unfold arm_CODELENS. fp. Qed.
  Hint Resolve arm_CODELENS_fp : fp.
  Lemma lenlens_while1_fp : forall k w, FP w -> FPr (lenlens_while1 k w).
  Proof. induction k as [|k IH]; intros w (F1 & F2 & F3 & F4 & F5); cbn [lenlens_while1]; fp. Qed.
  Hint Resolve lenlens_while1_fp : fp.
  Lemma lenlens_while2_fp : forall k w, FP w -> FPr (lenlens_while2 k w).
  Proof. induction k as [|k IH]; intros w (F1 & F2 & F3 & F4 & F5); cbn [lenlens_while2]; fp. Qed.
  Hint Resolve lenlens_while2_fp : fp.
  Lemma arm_LENLENS_fp : forall iv flush w, FP w -> FPr (arm_LENLENS iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4 & F5). unfold arm_LENLENS. fp. Qed.
  Hint Resolve arm_LENLENS_fp : fp.
  Lemma arm_TABLE_fp : forall iv flush w, FP w -> FPr (arm_TABLE iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4 & F5). unfold arm_TABLE. fp. Qed.
  Hint Resolve arm_TABLE_fp : fp.
  Lemma arm_COPY_fp : forall w, FP w -> FPr (arm_COPY w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_COPY. fp. Qed.
  Hint Resolve arm_COPY_fp : fp.
  Lemma arm_COPY__fp : forall w, FP w -> FPr (arm_COPY_ w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_COPY_. fp. Qed.
  Hint Resolve arm_COPY__fp : fp.
  Lemma arm_STORED_fp : forall iv flush w, FP w -> FPr (arm_STORED iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4 & F5). unfold arm_STORED. fp. Qed.
  Hint Resolve arm_STORED_fp : fp.
  Lemma arm_TYPEDO_fp : forall iv flush w, FP w -> FPr (arm_TYPEDO iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4 & F5). unfold arm_TYPEDO. fp. Qed.
  Hint Resolve arm_TYPEDO_fp : fp.
  Lemma arm_TYPE_fp : forall iv flush w, FP w -> FPr (arm_TYPE iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4 & F5). unfold arm_TYPE. fp. Qed.
  Hint Resolve arm_TYPE_fp : fp.
  Lemma arm_DICT_fp : forall iv flush w, FP w -> FPr (arm_DICT iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4 & F5). unfold arm_DICT. fp. Qed.
  Hint Resolve arm_DICT_fp : fp.
  Lemma arm_DICTID_fp : forall iv flush w, FP w -> FPr (arm_DICTID iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4 & F5). unfold arm_DICTID. fp. Qed.
  Hint Resolve arm_DICTID_fp : fp.
  Lemma arm_HCRC_fp : forall w, FP w -> FPr (arm_HCRC w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_HCRC. fp. Qed.
  Hint Resolve arm_HCRC_fp : fp.
  Lemma name_like_fp : forall fl w, FP w -> FPr (name_like fl w).
  Proof. intros fl w (F1 & F2 & F3 & F4 & F5). unfold name_like. fp. Qed.
  Hint Resolve name_like_fp : fp.
  Lemma arm_COMMENT_fp : forall w, FP w -> FPr (arm_COMMENT w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_COMMENT. fp. Qed.
  Hint Resolve arm_COMMENT_fp : fp.
  Lemma arm_NAME_fp : forall w, FP w -> FPr (arm_NAME w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_NAME. fp. Qed.
  Hint Resolve arm_NAME_fp : fp.
  Lemma arm_EXTRA_fp : forall w, FP w -> FPr (arm_EXTRA w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_EXTRA. fp. Qed.
  Hint Resolve arm_EXTRA_fp : fp.
  Lemma arm_EXLEN_fp : forall w, FP w -> FPr (arm_EXLEN w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_EXLEN. fp. Qed.
  Hint Resolve arm_EXLEN_fp : fp.
  Lemma arm_OS_fp : forall w, FP w -> FPr (arm_OS w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_OS. fp. Qed.
  Hint Resolve arm_OS_fp : fp.
  Lemma arm_TIME_fp : forall w, FP w -> FPr (arm_TIME w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_TIME. fp. Qed.
  Hint Resolve arm_TIME_fp : fp.
  Lemma arm_FLAGS_fp : forall w, FP w -> FPr (arm_FLAGS w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5). unfold arm_FLAGS. fp. Qed.
  Hint Resolve arm_FLAGS_fp : fp.
  Lemma arm_HEAD_fp : forall iv w, FP w -> FPr (arm_HEAD iv w).
  Proof. ltac2:(KReplay.run1z (kr_t_RefInflateEqB ()) [] "#&Ygp%1p%2p%3p%4p%5p%6p'2g01X0g0000S10g001KS11f0O1g002kS12g003FS13g003`S14g004>S15Q!s1$5VS16g0076S17f1O1O1O2p,2NOO3S18Q12Q13!sQ%8PS19Q!sL'p,2T0O3!sG/:3S1:g00;PS1;!sL+O!sL%g00<jS1<!sT+=CS1=g00>aS1>!sT%S1?g00@;S1@O3O1Q!sT'Q!s>$AUS1AO3O1O2O2O2S1Bg00C0S1Cg00V5S1Dg01YQS1Ef3f!sI$f0!sf'5!s+$6Q17f3!uZ2F!u9+Q!uU%4!uU7Q1:Q1;!sB+!uK&!tp-=Q1>!sE%S1GQ!u74GQ!u21H!tD35!tD-S1I!tG35!tGA!sE$S1J!tG5J!tG-S1KQ1CQ1DQ1Ef7f6!vB1!tU$7!tU0L!tU38!tUA!sE$S1M!tU5M!tU0N!s~39!s~-S1O!t%6!sH$S1P!t%5P!t%+S1Q!uV,;f:!uV1!t7$;!t70R!t76<!t7%S!t75S!t7-T!s`6=!s`%U!s`&S1V!sH-U!sc&S1W!tr,?f>!tr'!sq1?O1O1!sn+X!sE3@!sE%!sw&Yg00FTS1Zg00H>S1[Q1Dg00IdQ1[Q1[f0i201spB0120O2S1\Q1[g00DQS1]g00Q8S1^Q1DO1g00d9S1_g01ZoS1`!#3M%f4S1aO2g01\MS1bg01]kS1c!sB$K=S1d!uD$Dg00dVS1eg00TMS1fg00TkS1gQ!s%'g00UPS1h!vE%iO1S1jO1S1kO1S1lO1S1m!sp$d!u_$Dg01_HS1n!s4$]Q!tr+1`bS1og01a@S1pQ!t}$a^S1qQ1`f2O1Q1f!t>$!t6&rO2Q1aO!s?$_f0Q!tg$omS1sQ!s%0!tv+!s5+sQ1jO1!s$;S1tO2S1uO2Q!ux'!tu-!te%b<S1v!tb%!v_$0\OS1w!wE$1c[S1x!t^$!tS-h!t&'yO1S1zO2!w|%S1{O1S1|g00a<S1}!v<%DHS1~O2S20n010!s#$20000!vc'!ta%!t=&e<S21f0g01f]S22!t$+23O1S24!sZ/g01h?S25!u/%!s>0iYS26!s4$bg01k7S27O1pB0000S28O4!s1'9!s1'!s9,:O4!xI-0j>S2;!us$jO1S2<O1S2=!xY4lSS2>Q1_Q!xL%3!xL&hO1!xD&Q!xp'm0S2?g01mPS2@g00`_S2Ag01ngS2Bf0Q2<O2S2Cg01?OS2Df1!s8$O!yF'sQ!w9$2EO1S2F!yI+S2G!w~$fRS2Hg020=S2IO1!u?+Q!u:&iO1S2JO1S2K!u:1!tn%f0g021hS2L!s{%MQ!st$3CS2N!st&!|P&VUS2OQ!sq%P!{t/Q!t$&!z%8Q1vf6!y|&!x`%Q!yr$2A!u^+!~]&1S2QQ!yG;[!s/$\!s/$!t,,2>g00RQS2RQ1zQ2Af2!vk&SO2Q2RQ1vf0O1Q2SO2O2S2T!uR%52S2U!uR026ZS2VfK!zN$283S2Wf0Q2B!x@'Q2Af3!w\'!z]+XO2Q!{6629SS2Yf0!ui$!sR'ZO1S2[!zq12;4S2\g02<YS2]!{7,!{X%n!vr1b!un$4!w{%Q1q!}U&g!s%1k!~e02^!yD+g02>=S2_g02?ZS2`!w+1!tJ%26!|#'i214hold!u4$1S2a!|:,b!s1,c!s1,dO4!sx01!xB&!sG+eO4i222b4!s?$2!}:,!s]62!s<3i232b8!sB$3!sB01!sX&1!sv@0S2ffAQ1>fAO1fAg015PS2gg015jS2hQ1[!~/$7GS2i!yw$!sO&O3O2S2j!w6$`!s<&!{0&S2k!wV$]!#;w&!zR+f0!wr$c!yv-Q!#930Q!#9-2Q1o!xE+!t8&E!x-%lQ!#8r/!#7w<Q1v!s]+!|y&|!|Z5!#5?/Q!#5&2Q!#4},Q1>fF!tR%m!#5,22GO2Q2HQ!#3t1!#3d22M!sK$!#3K-Q!#3>PQ1>fI!uH,!~|UT!tP$!~I/Q2VfLQ!}p$!zrCO!ziX!zcWfCO1O2f0g01<2S2n!#B-&!#J8,B!~0$!#J8'2o!#Hr2!sG$!#GC&2p!#FC2!sE'O!sE$q!#DP0cQ1@O3S2rO1S2s!s?1AO3S2tO1S2uO2S2vO2S2wO2f>Q2nQ2pQ2wf:!s1$qQ2vf6!s1$sQ2uQ2rg01R4S2x!sq$!#4Y4g!#@Z+2!{U&y!s,%z!#4s0{!sg$4p-0!vA$RPS2|g01RmS2}!s;$Q2|Q!s1,g01SRS2~Q2|i241pn011240003!w:$!w?&S30Q2|!sB/124!s'$00!s`$51z!sD$5000300!sF,i261e!x?$6g01SnS3!#C]'!#C1'sQ!u;'S32O1S33!s2%4f0O6!tr%TJQ2|f0O2S35i271HpB2127i282XX!t,$8Q2seQ2tQ!va%!u~0Q2|Q!u8,!tr4!tm%Q!th&sQ!tN'6!tN&Q35!t=%!t7'ueO4!s$%Q12Q!yu%!y\%!yC3=g01O:S37Q1>fBO1Q1cO2S38O1S39!#K_339!#Pk/O2S3:eQ3:e!z_-!{M,g01I7S3;fBQ38O2S3<O1S3=!{`-!{]03=!#Rk:Q3<O!#Ot>!sF&S3>!u$5>!u$2eQ11!sV$e!#8:%2iQ1DQ1~Q3<O3O2S3?eQ3?!sD'1bQ1cfB!ub%@eQ3@eg018dS3AQ!#8\ZD!t{%B!#8\Q!s]$!#8\d2l!#8P~!#8PCHO!#8P?2e!#7O|S3CfBg01JTQ1lfBQ2n!|%A!{y&O1S3D!#S$&3E!yr-D!#Rw&3FO2S3GO2S3HO2S3I!#6O'3H!#6O'3G!#6O$3EQ3Ff2f1!}Z'S3J!}]&3IO2S3KeQ!s&'11fBO1eS3LO3!zP'e!u4$!{2&DQ10Q!#_m$!u4$8Q1B!sO'!zQNG!u]%M!zQRG!x;+S3N!#@2e!y3&!z]~!z]CK!uH-O!#@2kN!#@2~!#@2>f2O5!#[<$FQ!#a@%IQ!#`&+!y8N!v7&!y5G3O!xyfL!xy~!xyIO!xy-P!xylR!xy~!xyA6!xy'LQ!#dE%OQ!#cM+!xyNO!xyNP!xyfP!xy~!xyIS!xy-Q!xylV!xy~!xyA:!xy'RQ!#h-%VQ!#gT+!xyNS!xyNQ!xyfT!xy~!xyIW!xy-R!xylZ!xy~!xyA>!xy'XQ1YQ1Z!xjMV!#>r$S!#>rQV!v_-T!y%7S3U!y+RW!y+6S3V!y/~!y/6ZO!#FW?!y+W]!y+YS3W!y/9S3XO4S3Y!y5MS3ZfAg01?oS3[Q1;!#^r$S3\fAQ2gQ2hQ14O1Q2iQ14Q3\!#_K%3]!yE6U!#314_Q3\Q1t!#Ms$^!v/$!#_h8!#3U6R!#3U7!w,&!v`%4!s515Q!u:%!#WE$3_O1Q!#mU4!z6OX!#4<6!um%2?Q2@Q2AQ2CQ2D!tG&!#O_%`!#m#+!#lo,!zi~!zi3[!ziu^!#4oZS3a!#4r8S3b!zfG!#_T&Q!#T?'3UQ!xtB`!xh8S3cfBQ3T!zF>!z/5!xB$2f0Q!#`v7CO!#`v/3dQ!#`v1!sG$!#`v&3e!#XF1!sE+O!sE$f!#QV5!sH$S3g!#QV'h!#QV,g!#QV'iO2S3jO2S3kO2S3lf?Q2nQ3eQ3kf;!s1$fQ3jf7!s1$hQ3if3f2!#QV+mQ12Q!u4%!ts%!tZ6x!t]&Q1zO2S3nO1S3o!#Z-4o!#\03peQ3p!#\08Q3;fCQ3nO2S3qO1S3r!#\';r!#\'<qO!#\'@!sF$S3s!t{5s!#\'7q!#\'6q!#5P$teQ3t!#\''wQ1{fC!u]%ueQ!s&$!vj'3lO2S3veQ!s&'1!{2$!t$3fC!t#%weQ3weS3x!t&'}!sF1yeQ3yei291bn01129!#7o+2129!s\&3UfBO1!#V8F!#6@?!#V,%z!|V0!#PzD!sz@K!sz%{!sz1!#K{C!sz@O!sz%|!sz1!#F|C!sz@S!sz%}!sz1!#A}4!sk@!#Ar%~!sk0S40fA!yc$;fAQ23Q!#tR&O2S41!#<^&D!#<^%D!sP,1!sP&Q22O2S4!s'$3O3O2!#5k+!tH+U!tH$44O1S45Q29Q43!#4j8A!#4j046!#4j2A!#4j-47!#4j2A!#4j-48!#4j5!#?2$4!#h5&S4:!sH,4!#h8&S4;O2S4<O2S4=O2f=Q2nQ47Q4=f9!s1$8Q4<f5!s1$:Q4;f1f0!#4g'4>Q12Q!u1%!tp%!tW521Q42g02A5S4?g02BVS4@Q4!#|S$D5S4AQ14g02DUS4BQ44O1Q!s9$Q4BQ2DQ44!#=d$1g02EkQ14O1O3O3S4!~U$O1S4D!#3^34D!#5[24EeQ4E!#5[;!wk$1Q1>Q4!v1$FQ4?Q4@Q4FO1Q!t8&2S4GO1S4H!#5y:4H!#5y;4G!#5y@!sF%S4I!uA5I!#5y64G!#5y54GO3O2S4JeQ4J!sD+5Q44Q43!u7%KeQ4K!#4JJ6Q28!#3zJ!sR$!#3RI!sR$!#3&I!sR$!~Z1!}%,!sC$AQ!zC5!wA'g01<MS4Lg01=nS4M!|E&!#Dv%aO2S4N!w],4!$--%S4OeQ4O!#q&;BkS4PfAQ4NO2S4QO1S4R!y&<R!y&=Q!y&B!sF$S4!$?e44S!y&8Q!y&7Q!y&%TeQ4T!sD+6!~y$2S4UeQ4UeS4VQ!y%@bQ27!$Gn+!xx8!sI$!$Du'!xo8!sI$!$Bh'!xf8!sI$!$A?'!x]$2n!#3f>27!#|{$4WO1S4X!s?1AO3S4YO1S4ZO2S4[O2S4\!#59-\!#59+[!#59%XQ4ZQ4WQ!#|v+s!#|j/!s/%!#|i$O1S4]O!#|i+4^!sZ$4!#|T4~!s4$|!#|J94_!#z8AS4`Q31Q!#{V'Q35i2:3H19pB212:!sL$8Q4XeQ4Y!u1&!t[<30!t[5!#}c/!tXAa!tX$!#{`2!tQ+Z!#{`/!#8h@!#{[$AO1Q27O2S4bO1S4c!{U5c!#7t3deQ4d!#FQ<AQ4bO2S4eO1S4f!}R<f!}R=e!}RB!sF$S4g!t{5g!}R8e!}R7e!}R%heQ4he!{i0A!u]%ieQ4iei2;3H1!$76$;i2<3H1!$#o$<f1f0O2n2!ya+12!s/&!sF%i2=3H16!s3$=!sSB=i2>3H15!s3$>!sSB>i2?3H1!y'%?!sSB?i2@3w'!$=2$@i2A2a!s2%A!#3|1!uw-!v]$pB1000i2B2w'pB112Bi2C1a!s1$CeO7!#8|8AO5O2ei2D3H13!t6$Di2E3H1!tC%E!t|BEi2F3H1!#Rl$F!sSBFi2G3H1!s3%G!sSBGi2H2H9!s2$H!sRBHi2I3w'!tT%Ii2J2a!s2%J!vR8!ux11O5!v['!vU%!vP<!#Ex%!sW$eO9!su44Q40!vo+K2H!zC%Ki2L2H!zB%L!u?BLi2M2H!zA%M!sRBMi2N2H!z@%N!sRBNi2O2H!z?%O!sRBOi2P3w'!s3%Pi2Q2a!s2%Q!vkA!#Jz9!$=?$4j!#Kg0!w;M3UQ3cfB!vt$!#g7+!#^J63V!#^+>!#WA$4k!#^+B!#bn8S4lfBg01TiS4m!sx&!$&k$4n!$IL$4ofB!#bc44ofBO3O2!#`:+3S!#gA24p!u-4BQ4o!s}$Q2DQ!t0+q!u,5S4r!#[g<!uI+!#]Q1!#[l'!$2T+0!#6g'g01L=S4sf0g01MZS4tQ17!$Ko$I!vW$3i2R1w!v5$RS4u!se2Q3;f0!#:J%0O1g01PZS4v!s`%!s[%!#Pm&wfC!#V~%!#:51!tA%C!tA&S4x!#:2;x!#:2+3k!#8T$yeQ4y!#;394sfCQ4xO2S4zO1S4{!t#<{!#;3<z!#;3A!sF$S4|!#;34|!#;37z!#;36z!#;3$}eQ4}!#KH@!w?/2!w?&2O1Q!w:'O2S4~!#E_:!sc/6!sc&6!sc150!#Ey:!sc/:!sc&:!sc21!#F;:!sc/>!sc&>!sc2!#FUJ4v!#FU$53O1S54!s?1AO3S55O1S56O2S57O2S58O2S59!#FX'58!#FX'57!#FX$54Q56Q53!#FX232!#F<%5:Q!#E=-S5;!#Cf,H!{O$8Q54eQ55!sj&5:Q!#D=-S5<!sX76!#D@W4vO2S5=O1S5!$>s45!$>s2S5?eQ5?!#D@>5=O2S5@O1S5A!|3;5A!|3<5@!|3A!sF%S5B!t{5B!t{4C!|6$!t[%D!|945@!yC%EeQ5E!$Fy$K!#<ZH!#<TH!#<NH!#<HH!#<A$!#<;<!{{/1!xM&1!{{0!#;y4S5FeS5G!#@<5uQ4wfC!#<#%!t-%HQ2I!#g$%5HeQ5H!#<A-KQ3XfCQ4mQ4kQ2JO2S5IfC!#:r45I!#fd$!#:T%5IQ!$`,%5J!#:&@NO1Q!#pn2fE!#:&=Q4sf0Q!#9x,NO!#9>,S5KQ4wfD!#ag8DO!#ag/5!$qI-9!sG+!#ag&5M!{%2!sE+O!sE$N!{'5!#v>%5O!#ag&5P!{,-O!#ag&5QO2S5RO2S5SO2f@Q2nQ5MQ5Sf<!s1$NQ5Rf8!s1$PQ5Qf4f3!#ag'5T!}Y6!v,%D!v,&S5U!}V<U!}V,5!$bC$5VeQ5V!#;d<DQ5UO2S5WO1S5X!t#<X!~W=W!~WB!sF$S5Y!~W5Y!#;d65W!#;d55W!~Q%ZeQ!s&$!{c6!y1&!{c3NfD!u~%[eQ5[e!#^\,PQ3WfDQ!w8%!yC%!y&24LQ!#^R$!wA$DQ3`!|3$O2g00_Hg00oPg01A!sI'O1!sE%1O2S5\!v2,5R!#5-&]eQ5]!wR;PfDQ5\O2S5^O1S5_!wR<_!wR=^!wRB!sF$S5`!wR5`!wR8^!wR7^!wR%aeQ5a!sD+OQ2J!w1'beQ5b!$IRI!#~lE]O!#~ls`!#~lP!$E\I!uBFa!uBud!uBR!$A}H!uBFe!uBuh!uBR!$>FH!uBFi!uBul!uBR!$:g9!u3Fl!u3uo!u3QS5cfAQ4mQ3\!#?-%d!$6_65d!$6_$!#>9,!uE6k!uE+S5e!$wJ0Q4mQ4n!t1$!#S$$5f!$wV+!$<w45g!usB>Q!$wQ&Q5I!sx&hO!$wR-5hO2!#V&%!vB3nQ1[Q!$w@4!u}$`!tr/iO!$yL+!vrES5jfAQ5e!#B8<!v1-5i!uv>!$3a+!$Z>&!$[r>xQ!$dp%5fO2S5kO1S5l!#8w4l!#H|3meQ5m!#Jy<BQ5kO2S5nO1S5o!#:t;o!#:t<n!#:tA!sF$S5p!t{5p!#:t7n!#:t6n!#:t$qeQ5q!$/f-!w/'h!w/'!$d{%5reQ5reQ3L!sq2!#[E$S5seQ5s!sp+}!sC1teQ5te!$/O=5g!#t2$!#<5D!{AE4mQ4j!zO/u!{I1u!{I<q!{I>z!sx,!{FH!#<3D!u@H!#_p$J!#BM'!uI&v!uI1v!uI<u!uI>{!uIS!#<:C!uINN!uI3w!uI1w!uI<y!uI>|!uIS!#<AC!uINR!uI3x!uI1x!uI<}!uI>}!uIS!#<H4!|BI4!u1/y!u11y!u1;p+01A!u4>~!u4/S5!%9o+5{O2S5|!u=<S5}!%+d,Q2j!w:9T!w:3~!u/'Q!%+a'5~!tK$60!#9Z<!uP:B!uP>!tM$W!tM1!wgB!$F{4!#Ub>UO!#Ub-61Q4wfB!#:{%!#9q1!s\%B!s\&S62!#9n:62!#gw,H!v5%3eQ63!#S9<BQ6!sM$4O1S65!t#<5!#:o;6!%LJ@!sF&S66!#:o366!#:o664!#:o564O3O2S67eQ67!#9<:!#gN6!#f}6!#fT6!#f'3!#e6I!#df/!$%N&!#df%!#dP/!sB+!#dP,!#cN&5CeQ5DeQ!#a;-;!s+$!#~3C!s+$!#~+C!s+$!#}}C!s+$!#}vC!s+$@!s+$AQ5F!#uI5!{2&!#Wc2U!#?R%68eQ68!#Wc,5|Q2dfBg02FKS69p+01AO1!#D`=!#qe22WQ!#qe$!}~;X!}~5!}2,!sv/f0!}H,:!#EV1!#s|'!$N>E!t`%CO1Q5zO2S6;O1S6<!{h5<!#EV26=eQ6=!$N>>6;O2S6>O1S6?!}e<?!}e=>!}eB!sF$S6@!t{5@!}e8>!}e7>!}e%AeQ6AeQ3x!#DJ=!#:Q,!xj-!xQ=5z!x'0!wm4!$Mh&!t`%!#:`%5{!#F&%6BeQ6B!$@cJ[Q2c!$@cJ!sR$!$@cI!sR$!$@cI!sR$!$L?:!sC$!$Kl,ZQ!$Kl,6C!$Kl=Y!#q2&1aO2S6DO2S6E!#R,02\Q2]O1Q2bQ6E!#:s8!wb%1!}5+]!#:s0F!sV3!#}-$2GhS6G!#;P'!s[0!#PE%6HQ6EQ!$JPI6D!sk%1S6!$G:46!$G:2S6JeQ6J!$IU<6E!$IU%6E!tm+S6KO1S6L!}$<L!}$=K!}$B!$Sr$6!%^<46M!}$8K!}$7K!{E%NeQ6N!#|`I4sf2Q!wN%2!wN-!{S=!s`/6!s`&6!s`4!#|Z?4sf:!s`&:!s`4!#|W?4sf>!s`&>!s`4!{}$!yD%!xA2!sX%A!sX&S6O!x0<O!x0,4=!xb%PeQ6P!#Ar<AQ6OO2S6QO1S6!$IL;6!$IL<6!$ILA!sF%S6!$IL46!$IL76!$IL66!$IL$6TeQ6Tei2S3H2!|{%Si2T3H2!#FR$T!#>7ATi2U3H2!#I6$U!sSBUi2V3H2!s3%V!sSBV!s+$:!sLB:i2W3w'!u0%Wi2X2a!s2%X!{T2!yM41!xs&1!yM0!$6|G6FQ6HQ6E!#@Z/\Q2]Q6E!y9%UeQ6U!%7aL2a!%1{L2a!%+TL2a!%#,L2a!$y^=2afAQ3\fAQ3]!#8B,!%X02Q3\Q!%Wh,S6VQ2_Q!%Wa2S6WO1S6!wh$!%Wg&fA!$/5A6W!#z0&6Y!s<1!#z0$6ZO2S6[O2S6!$N^-6!$N^+6!$N^%6YQ6ZQ6V!#Dy&!|k+]Q14f0!u$9]!tL&f!%lo&2_!$0m$6^!$ON6sQ!$O<$S6_O!$0%$6`Q!$N@6Y3H24pB212Y!zu$8Q1<Q6!#tB$!t6%!#tw$S6a!t61sQ!t%,b!t%6!sz4aO1!#_s8!v$56]!vt&!ud0AO3S6c!tT&6`Q!$O,9!tB/c!u>1!sh$d!sh'b!uD$!$RH5!s-&4_!$PsA!$Q7Z!u,Dd!vI:!$43V6WO2S6eO1S6f!#7V4f!#?l3geQ6g!$43>6eO2S6hO1S6i!#9S;i!#9S<h!#9SA!%oO$6j!t{5j!#9S7h!#9S6h!#9S$keQ6k!#gF'bQ6W!$QM%6leQ6l!#?xA6f2!#Ms%!#?^86f6!sF'!#?D76f:!sF'!#?&76f>!sF'!#>h$Vi2Z3H2!$Kh$Zi2[3H!%Sv%[!#9}A[i2\3H2!$Kj$\!sSB\i2]3H2!$Kk$]!sSB]!s+$Y!sLBYi2^3w'!{G%^i2_2a!s2%_!w%2!up'!$2e$!#;3G!#7N1O!$ON3!#8s-!sD$!tH$S!s+$!#>~C!s+$!#>wC!s+$!#>pi!s+$W!s+$!#>c7!uI2!$NSL!#M0-CO!$Rm9!#NZ$!vE,!#Zp81!#ZpG1!#ZpG1!#ZpG1!#Zp?!vE:!uI-!vEM!#Zw%!uy$!#6d%1!#UXA!#f&;@!#f&6!#i/$!u0$!#ei9!#s}$!wd0!#jM&5}!wd/D!s+$E!vJBE!s+$F!sLBF!s+$G!sLBG!s+$H!sLB!$G@$I!s+$!$Zm;!#o+H_!#jg,6m!#lp/6mO!#n{:p!w?8uO!#nkG!yBNgQ5j!#3z;2KQ5!|[0!$Fb8!v[3!$Fb8!sL3!$Fb8!sL3!$Fb8!sL3!$FbC1!$1>M\O!$/1s_!$1>Q!#5jM!$?%$!~KN5J!tq$!%;EaY!vCu\!%;E[6n!#rq6!{793X!$Kd%!vLI4r!tz$!%?8K!tY3!tz'S6o!tr2B!tr;=Q4l!#7eO3^!wrAU!wr,!%CuT4kO!%CiV!$b=5CQ!$b&6!v}+!v?3!vX$!%@94A!vU:1nQ3Z!$i~'`2H!#WM$`i2a2H!#62$a!#3LAai2b2H!tG%b!sRBbi2c2H!s2%c!sRBc!s+$7!sLB!#G/$B!s+$!uQ%!#An=1!%Pf;2m!%PZQF!y4A!%PTJ3M!%I;2!%PH~!%PH3J!#4>tM!%VN~!%VN?!#8ML1mQ3C!#33O2k!&0[fC!w5%!z#PC!z#jB!z#~!z#<3N!ynlJ!&0;~!&0;W!#H}=2f!#6R%!sB'EfB!#Vb$ei2d2F!#Sk$di2e2F!u#%e!#5>1!#P-27i2f2F!#7D$f!sREg2F!#7d$g!sREh2F!ua%h!sRC!s+$Ri2i2iv!s2$io").
Qed.
  Hint Resolve arm_HEAD_fp : fp.
End Frame.

Section FrameB.
  Variable NO : Z.
Variable TOT0 : Z.

  Definition cmodes (m : Z) : Prop := m = CHECK \/ m = LENGTH \/ m = DONE \/ m = BAD.
  Definition FPB (w : iw) : Prop :=
    arr_len (ic_outbuf (w_c w)) = NO /\ ic_total_out (w_c w) = wrap64 (TOT0 + ir_put (w_r w)) /\ ir_out (w_r w) = ir_left (w_r w)
    /\ is_mode (w_s w) <> MEM /\ is_mode (w_s w) <> SYNC /\ cmodes (is_mode (w_s w)).
  Definition FPBr {A} (res : ares A) : Prop :=
    match res with ARun _ w => FPB w | ALeave w => FPB w | ARet rc w => FPB w /\ RETOK rc w end.

  Section Rules.
    Context {A B : Type}.
    Lemma FPBr_bind : forall (m : AM A) (f : A -> AM B) w,
      FPBr (m w) -> (forall a w', FPB w' -> FPBr (f a w')) -> FPBr (abind m f w).
    Proof. intros m f w Hm Hf. unfold abind. destruct (m w) as [a w'|w'|rc w']; [exact (Hf a w' Hm) | exact Hm | exact Hm]. Qed.
    Lemma FPBr_bind_run : forall (m : AM A) (f : A -> AM B) w a w',
      m w = ARun a w' -> FPBr (f a w') -> FPBr (abind m f w).
    Proof. intros m f w a w' E H. unfold abind. rewrite E. exact H. Qed.
  End Rules.

  Ltac fpb_state :=
    first [ assumption
          | unfold FPB; cbn [w_s w_c w_r wset_s wset_c wset_r RESTORE]; unfold fixedtables; sacc; rewrite ?arr_len_set, ?arr_len_blit;
            repeat match goal with |- _ /\ _ => split end;
            first [ assumption | reflexivity | (intros XX; cbv in XX; discriminate XX)
                  | match goal with H : is_mode ?s = _ |- is_mode ?s <> _ => rewrite H; intros XX; cbv in XX; discriminate XX end
                  | match goal with |- (if ?b then _ else _) <> _ => destruct b; intros XX; cbv in XX; discriminate XX end
                  | (unfold cmodes; first [left; reflexivity | right; left; reflexivity | right; right; left; reflexivity | right; right; right; reflexivity]) ] ].
  Create HintDb fpb discriminated.
  Ltac fpb_step :=
    cbv beta zeta;
    lazymatch goal with
    | |- forall a w, FPB w -> _ => intros ? ? (?&?&?&?&?&?)
    | |- FPBr (ARun _ _) => unfold FPBr; fpb_state
    | |- FPBr (ALeave _) => unfold FPBr; fpb_state
    | |- FPBr (abind (gs _) _ _) => eapply FPBr_bind_run; [reflexivity|]
    | |- FPBr (abind (gr _) _ _) => eapply FPBr_bind_run; [reflexivity|]
    | |- FPBr (abind (gc _) _ _) => eapply FPBr_bind_run; [reflexivity|]
    | |- FPBr (abind aget _ _) => eapply FPBr_bind_run; [reflexivity|]
    | |- FPBr (abind (BITS _) _ _) => eapply FPBr_bind_run; [reflexivity|]
    | |- FPBr (abind HOLD _ _) => eapply FPBr_bind_run; [reflexivity|]
    | |- FPBr (abind (us _) _ _) => eapply FPBr_bind_run; [reflexivity|]
    | |- FPBr (abind (uc _) _ _) => eapply FPBr_bind_run; [reflexivity|]
    | |- FPBr (abind (ur _) _ _) => eapply FPBr_bind_run; [reflexivity|]
    | |- FPBr (abind _ _ _) => apply FPBr_bind; [|]
    | |- FPBr ((if ?b then _ else _) _) => destruct b
    | |- FPBr (if ?b then _ else _) => destruct b
    | |- FPBr ((match ?x with _ => _ end) _) => destruct x
    | |- FPBr (match ?x with _ => _ end) => destruct x
    | |- FPBr _ =>
        first [ solve [eauto 3 with fpb nocore]
              | progress (cbv beta zeta delta [aret aleave areturn aget agets gs gc gr us uc ur BITS HOLD DROPBITS INITBITS BYTEBITS
                                              set_mode set_msg go_bad set_adler_check CRC2 CRC4 aux set_back add_back set_lens
                                              PULLBYTE crc_input NEEDBITS DECODE1 DECODE2]) ]
    end.
  Ltac fpb := repeat fpb_step.
  Hint Extern 1 (FPB _) => fpb_state : fpb.

  Lemma NEEDBITS_k_fpb : forall k n w, FPB w -> FPBr (NEEDBITS_k k n w).
  Proof. induction k as [|k IH]; intros n w (F1 & F2 & F3 & F4 & F5 & F6); cbn [NEEDBITS_k]; fpb. Qed.
  Lemma NEEDBITS_fpb : forall n w, FPB w -> FPBr (NEEDBITS n w).
  Proof. intros n w HF. unfold NEEDBITS. apply NEEDBITS_k_fpb. exact HF. Qed.
  Hint Resolve NEEDBITS_fpb : fpb.
  Lemma arm_DONE_fpb : forall w, FPB w -> FPBr (arm_DONE w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5 & F6). unfold arm_DONE. fpb. Qed.
  Hint Resolve arm_DONE_fpb : fpb.
  Lemma arm_LENGTH_fpb : forall w, FPB w -> FPBr (arm_LENGTH w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5 & F6). unfold arm_LENGTH. fpb. Qed.
  Hint Resolve arm_LENGTH_fpb : fpb.
  Lemma arm_BAD_fpb : forall w, FPB w -> FPBr (arm_BAD w).
  Proof. intros w (F1 & F2 & F3 & F4 & F5 & F6). unfold arm_BAD. fpb. Qed.
  Hint Resolve arm_BAD_fpb : fpb.
End FrameB.

Ltac fpb_state :=
  first [ assumption
        | unfold FPB; cbn [w_s w_c w_r wset_s wset_c wset_r RESTORE]; unfold fixedtables; sacc; rewrite ?arr_len_set, ?arr_len_blit;
          repeat match goal with |- _ /\ _ => split end;
          first [ assumption | reflexivity | (intros XX; cbv in XX; discriminate XX)
                | match goal with H : is_mode ?s = _ |- is_mode ?s <> _ => rewrite H; intros XX; cbv in XX; discriminate XX end
                | match goal with |- (if ?b then _ else _) <> _ => destruct b; intros XX; cbv in XX; discriminate XX end
                | (unfold cmodes; first [left; reflexivity | right; left; reflexivity | right; right; left; reflexivity | right; right; right; reflexivity]) ] ].
Local Hint Extern 1 (FPB _ _ _) => fpb_state : fpb.
Local Hint Resolve NEEDBITS_fpb arm_DONE_fpb arm_LENGTH_fpb arm_BAD_fpb : fpb.
Ltac fpb_step :=
  cbv beta zeta;
  lazymatch goal with
  | |- forall a w, FPB _ _ w -> _ => intros ? ? (?&?&?&?&?&?)
  | |- FPBr _ _ (ARun _ _) => unfold FPBr; fpb_state
  | |- FPBr _ _ (ALeave _) => unfold FPBr; fpb_state
  | |- FPBr _ _ (abind (gs _) _ _) => eapply FPBr_bind_run; [reflexivity|]
  | |- FPBr _ _ (abind (gr _) _ _) => eapply FPBr_bind_run; [reflexivity|]
  | |- FPBr _ _ (abind (gc _) _ _) => eapply FPBr_bind_run; [reflexivity|]
  | |- FPBr _ _ (abind aget _ _) => eapply FPBr_bind_run; [reflexivity|]
  | |- FPBr _ _ (abind (BITS _) _ _) => eapply FPBr_bind_run; [reflexivity|]
  | |- FPBr _ _ (abind HOLD _ _) => eapply FPBr_bind_run; [reflexivity|]
  | |- FPBr _ _ (abind (us _) _ _) => eapply FPBr_bind_run; [reflexivity|]
  | |- FPBr _ _ (abind (uc _) _ _) => eapply FPBr_bind_run; [reflexivity|]
  | |- FPBr _ _ (abind (ur _) _ _) => eapply FPBr_bind_run; [reflexivity|]
  | |- FPBr _ _ (abind _ _ _) => apply FPBr_bind; [|]
  | |- FPBr _ _ ((if ?b then _ else _) _) => destruct b
  | |- FPBr _ _ (if ?b then _ else _) => destruct b
  | |- FPBr _ _ ((match ?x with _ => _ end) _) => destruct x
  | |- FPBr _ _ (match ?x with _ => _ end) => destruct x
  | |- FPBr _ _ _ =>
      first [ solve [eauto 3 with fpb nocore]
            | progress (cbv beta zeta delta [aret aleave areturn aget agets gs gc gr us uc ur BITS HOLD DROPBITS INITBITS BYTEBITS
                                            set_mode set_msg go_bad set_adler_check CRC2 CRC4 aux set_back add_back set_lens
                                            PULLBYTE crc_input NEEDBITS DECODE1 DECODE2]) ]
  end.
Ltac fpb := repeat fpb_step.

Section BK.
  Variable NO : Z.
Variable TOT0 : Z.

  Definition caseA (w : iw) : Prop := ic_total_out (w_c w) = TOT0 /\ ir_out (w_r w) = NO.
  Definition caseB (w : iw) : Prop :=
    ic_total_out (w_c w) = wrap64 (TOT0 + ir_put (w_r w)) /\ ir_out (w_r w) = ir_left (w_r w) /\ cmodes (is_mode (w_s w)).
  Definition BK (w : iw) : Prop :=
    arr_len (ic_outbuf (w_c w)) = NO /\ is_mode (w_s w) <> MEM /\ is_mode (w_s w) <> SYNC /\ (caseA w \/ caseB w).
  Definition BKr {A} (res : ares A) : Prop :=
    match res with ARun _ w => BK w | ALeave w => BK w | ARet rc w => BK w /\ RETOK rc w end.

  Lemma FP_BK : forall w, FP NO TOT0 NO w -> BK w.
  Proof. intros w (F1 & F2 & F3 & F4 & F5). split; [exact F1|]. split; [exact F4|]. split; [exact F5|]. left. exact (conj F2 F3). Qed.
  Lemma FPr_BKr : forall {A} (res : ares A), FPr NO TOT0 NO res -> BKr res.
  Proof. intros A [a w|w|rc w]; cbn [FPr BKr]; [apply FP_BK | apply FP_BK | intros [H1 H2]; split; [apply FP_BK; exact H1 | exact H2]]. Qed.

  Lemma FPB_BK : forall w, FPB NO TOT0 w -> BK w.
  Proof. intros w (F1 & F2 & F3 & F4 & F5 & F6). split; [exact F1|]. split; [exact F4|]. split; [exact F5|]. right. exact (conj F2 (conj F3 F6)). Qed.
  Lemma FPBr_BKr : forall {A} (res : ares A), FPBr NO TOT0 res -> BKr res.
  Proof. intros A [a w|w|rc w]; cbn [FPBr BKr]; [apply FPB_BK | apply FPB_BK | intros [H1 H2]; split; [apply FPB_BK; exact H1 | exact H2]]. Qed.
  Lemma BK_FPA : forall w, BK w -> caseA w -> FP NO TOT0 NO w.
  Proof. intros w (B1 & B2 & B3 & _) [A1 A2]. exact (conj B1 (conj A1 (conj A2 (conj B2 B3)))). Qed.
  Lemma BK_FPB : forall w, BK w -> caseB w -> FPB NO TOT0 w.
  Proof. intros w (B1 & B2 & B3 & _) (C1 & C2 & C3). exact (conj B1 (conj C1 (conj C2 (conj B2 (conj B3 C3))))). Qed.

  Ltac brun := aflat; unfold abind at 1; first [rewrite aret_eq | rewrite gs_eq | rewrite gr_eq | rewrite us_eq | rewrite uc_eq | rewrite ur_eq | idtac];
               cbv beta iota.

  Section Dispatch.
    Variable flush : Z.

    Lemma arm_CHECK_bk : forall s c r, WINV (mkW s c r) -> is_mode s = CHECK -> BK (mkW s c r) -> BKr (arm_CHECK (mkW s c r)).
    Proof.
      intros s c r HW E HB. pose proof HB as (B1 & B2 & B3 & HAB). cbn [w_s w_c w_r] in *.
      unfold WINV in HW. cbn [w_s w_c w_r] in HW. destruct HW as (HC & HR & _). regs_open HR.
      unfold arm_CHECK. brun.
      destruct (negb (is_wrap s =? 0)) eqn:EW.
      2:{
          brun. destruct HAB as [[A1 A2]|HCB].
          - apply FPr_BKr. unfold set_mode. aflat. eapply FPr_bind_run; [reflexivity|]. apply arm_LENGTH_fp.
            unfold FP. cbn [w_s w_c w_r wset_s]. sacc. repeat split; first [exact B1 | exact A1 | exact A2 | discriminate].
          - apply FPBr_BKr. unfold set_mode. aflat. eapply FPBr_bind_run; [reflexivity|]. apply arm_LENGTH_fpb.
            destruct HCB as (C1 & C2 & C3). unfold FPB. cbn [w_s w_c w_r wset_s]. sacc. repeat split; first [exact B1 | exact C1 | exact C2 | discriminate | right; left; reflexivity]. }
      aflat. unfold abind at 1.
      destruct (NEEDBITS_spec c 32 s r HR ltac:(lia)) as [(r1 & EQ & HR1 & HP1 & _)|(r1 & EQ & HR1 & HP1 & _)]; rewrite EQ;
        pose proof (pulled_out r r1 HP1) as (Eo1 & Ep1 & El1 & _).
      2:{ cbn [BKr]. split; [exact B1|]. split; [exact B2|]. split; [exact B3|].
          destruct HAB as [[A1 A2]|(C1 & C2 & C3)]; [left | right]; unfold caseA, caseB; cbn [w_s w_c w_r]; rewrite ?Eo1, ?Ep1, ?El1.
          - exact (conj A1 A2).
          - exact (conj C1 (conj C2 C3)). }
      cbv beta iota. pose proof HR1 as (_ & _ & _ & RP1 & RL1 & RPL1 & _).
      assert (Etot : wrap64 (ic_total_out c + wrap32 (ir_out r1 - ir_left r1)) = wrap64 (TOT0 + ir_put r1)).
      { destruct HAB as [[A1 A2]|(C1 & C2 & C3)]; cbn [w_s w_c w_r] in *.
        - rewrite Eo1, El1, A2, A1, <- B1, <- RPL, Ep1. replace (ir_put r + ir_left r - ir_left r) with (ir_put r) by lia. rewrite wrap32_id by lia. reflexivity.
        - rewrite Eo1, El1, C2, C1, Ep1. replace (ir_left r - ir_left r) with 0 by lia. change (wrap32 0) with 0. rewrite Z.add_0_r.
          rewrite wrap64_mod, wrap64_mod, Z.mod_mod by lia. reflexivity. }
      brun. brun. brun. brun. brun. sacc.
      set (OUT := wrap32 (ir_out r1 - ir_left r1)) in *.

      destruct (negb (Z.land (is_wrap s) 4 =? 0) && negb (OUT =? 0)).
      1: brun; unfold set_adler_check; brun; brun.
      2: brun.
      all: brun; sacc.
      all: match goal with |- BKr (?p ?w9) =>
             assert (HB9 : FPB NO TOT0 w9)
               by (unfold FPB; cbn [w_s w_c w_r]; sacc; rewrite Etot; repeat split; first [exact B1 | reflexivity | rewrite E; discriminate | left; exact E]);
             apply FPBr_BKr; destruct HB9 as (?&?&?&?&?&?); fpb end.
    Qed.

    Theorem dispatch_bk : forall s c r, WINV (mkW s c r) -> BK (mkW s c r) -> BKr (dispatch ivar_ref flush (mkW s c r)).
    Proof.
      intros s c r HW HB. pose proof HB as (B1 & B2 & B3 & HAB). cbn [w_s w_c w_r] in B1, B2, B3.
      unfold dispatch. unfold abind. rewrite gs_eq. cbv zeta.

      Ltac tryA HAB lem := lazymatch goal with |- BKr ((if is_mode ?s =? ?M then _ else _) _) =>
        destruct (Z.eqb_spec (is_mode s) M) as [E|?NE];
        [ destruct HAB as [HA|(_ & _ & HM)];
          [ apply FPr_BKr; apply lem; try exact E; apply BK_FPA; assumption
          | exfalso; unfold cmodes in HM; cbn [w_s w_c w_r] in HM; rewrite E in HM; destruct HM as [X|[X|[X|X]]]; discriminate X ]
        | ] end.

      Ltac tryAB HAB lemA lemB := lazymatch goal with |- BKr ((if is_mode ?s =? ?M then _ else _) _) =>
        destruct (Z.eqb_spec (is_mode s) M) as [E|?NE];
        [ destruct HAB as [HA|HCB];
          [ apply FPr_BKr; apply lemA; apply BK_FPA; assumption
          | apply FPBr_BKr; apply lemB; apply BK_FPB; assumption ]
        | ] end.
      tryA HAB (arm_HEAD_fp NO TOT0 NO ivar_ref). tryA HAB (arm_FLAGS_fp NO TOT0 NO). tryA HAB (arm_TIME_fp NO TOT0 NO). tryA HAB (arm_OS_fp NO TOT0 NO).
      tryA HAB (arm_EXLEN_fp NO TOT0 NO). tryA HAB (arm_EXTRA_fp NO TOT0 NO). tryA HAB (arm_NAME_fp NO TOT0 NO). tryA HAB (arm_COMMENT_fp NO TOT0 NO).
      tryA HAB (arm_HCRC_fp NO TOT0 NO). tryA HAB (arm_DICTID_fp NO TOT0 NO ivar_ref flush). tryA HAB (arm_DICT_fp NO TOT0 NO ivar_ref flush).
      tryA HAB (arm_TYPE_fp NO TOT0 NO ivar_ref flush). tryA HAB (arm_TYPEDO_fp NO TOT0 NO ivar_ref flush). tryA HAB (arm_STORED_fp NO TOT0 NO ivar_ref flush).
      tryA HAB (arm_COPY__fp NO TOT0 NO). tryA HAB (arm_COPY_fp NO TOT0 NO). tryA HAB (arm_TABLE_fp NO TOT0 NO ivar_ref flush).
      tryA HAB (arm_LENLENS_fp NO TOT0 NO ivar_ref flush). tryA HAB (arm_CODELENS_fp NO TOT0 NO ivar_ref flush).
      tryA HAB (arm_LEN__fp NO TOT0 NO ivar_ref). tryA HAB (arm_LEN_fp NO TOT0 NO ivar_ref). tryA HAB (arm_LENEXT_fp NO TOT0 NO ivar_ref).
      tryA HAB (arm_DIST_fp NO TOT0 NO ivar_ref). tryA HAB (arm_DISTEXT_fp NO TOT0 NO ivar_ref). tryA HAB (arm_MATCH_fp NO TOT0 NO ivar_ref).
      tryA HAB (arm_LIT_fp NO TOT0 NO).

      destruct (Z.eqb_spec (is_mode s) CHECK) as [E|NEck]; [exact (arm_CHECK_bk s c r HW E HB)|].
      tryAB HAB (arm_LENGTH_fp NO TOT0 NO) (arm_LENGTH_fpb NO TOT0).
      tryAB HAB (arm_DONE_fp NO TOT0 NO) (arm_DONE_fpb NO TOT0).
      tryAB HAB (arm_BAD_fp NO TOT0 NO) (arm_BAD_fpb NO TOT0).

      destruct (Z.eqb_spec (is_mode s) MEM) as [E|NE']; [exfalso; exact (B2 E)|].
      exfalso. unfold WINV in HW. cbn [w_s w_c w_r] in HW. destruct HW as (_ & _ & HMF & _). unfold MF in HMF.
      repeat match goal with N : is_mode s <> ?K |- _ => rewrite (proj2 (Z.eqb_neq _ _) N) in HMF; clear N end.
      destruct (Z.eqb_spec (is_mode s) SYNC) as [E|NE'']; [exact (B3 E)|].
      rewrite ?(proj2 (Z.eqb_neq _ _) NE'') in HMF. cbn [orb] in HMF. exact HMF.
    Qed.
  End Dispatch.
End BK.

Definition IPOST (zc : ZCall) (p : inflate_state * ZRet) : Prop :=
  let zr := snd p in
  0 <= zlength (zr_output zr) <= zc_avail_out zc
  /\ (zr_rc zr = Z_OK \/ zr_rc zr = Z_STREAM_END ->
      zs_total_out (zr_strm zr) = wrap64 (zs_total_out (zc_strm zc) + zlength (zr_output zr))).

Section Call.
  Variable flush : Z.

  Lemma inf_loop_bk_nat : forall NO TOT0 m w, WINV w -> BK NO TOT0 w -> PHI w < Z.of_nat m ->
    let '(stop, w') := iterZ (Z.of_nat m) (lstep flush) (fun w0 => (SLeave, w0)) w in
    WINV w' /\ BK NO TOT0 w' /\ match stop with SLeave => True | SRet rc => RETOK rc w' end.
  Proof.
    intros NO TOT0. induction m as [|m IH]; intros w HW HB HP.
    { exfalso. pose proof (PHI_nonneg w HW). cbn in HP. lia. }
    rewrite iterZ_step by lia. replace (Z.of_nat (S m) - 1) with (Z.of_nat m) by lia.
    unfold lstep at 1. destruct w as [s c r].
    pose proof (dispatch_safe flush (mkW s c r) s c r HW ltac:(lia)) as D.
    pose proof (dispatch_bk NO TOT0 flush s c r HW HB) as B.
    destruct (dispatch ivar_ref flush (mkW s c r)) as [u w'|w'|rc w']; cbn [BKr] in B.
    - destruct D as [HW' HP']. apply IH; [exact HW'|exact B|lia].
    - split; [exact D|]. split; [exact B|exact I].
    - split; [exact (proj1 D)|]. exact B.
  Qed.

  Lemma inf_loop_bk : forall NO TOT0 w, WINV w -> BK NO TOT0 w ->
    PHI w < 64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64) ->
    let '(stop, w') := inf_loop ivar_ref flush w in
    WINV w' /\ BK NO TOT0 w' /\ match stop with SLeave => True | SRet rc => RETOK rc w' end.
  Proof.
    intros NO TOT0 w HW HB HP. unfold inf_loop. change (fun w0 : iw => _) with (lstep flush) at 1.
    pose proof (PHI_nonneg w HW).
    rewrite <- (Z2Nat.id (64 * (ic_avail_in (w_c w) + ic_avail_out (w_c w) + 64))) by lia.
    apply inf_loop_bk_nat; [exact HW|exact HB|]. rewrite Z2Nat.id by lia. exact HP.
  Qed.

  Theorem inflate_m_post : forall s zc ch p,
    INV s -> ZC zc -> ipure (inflate_m ivar_ref hooks_pure s zc flush) ch = Some p -> IPOST zc p.
  Proof.
    intros s zc ch p HI Hz E. pose proof Hz as (Hao & Hlen & Hby). pose proof (zlength_nonneg (zc_input zc)) as LN.
    unfold ipure in E. rewrite (inflate_m_W0 hooks_pure) in E by (apply INV_check; exact HI).
    destruct (Z.eq_dec (is_mode s) MEM) as [EM|NM].
    - rewrite (inf_loop_MEM flush (W0 s zc)) in E; cycle 1.
      { unfold W0, s_entry. cbn [w_s]. rewrite EM. change (MEM =? TYPE) with false. cbv iota. exact EM. }
      { cbn [W0 w_c icall_of_zcall ic_avail_in]. lia. }
      { cbn [W0 w_c icall_of_zcall ic_avail_out]. lia. }
      unfold sret in E. cbn [fst] in E. injection E; intros <-. unfold IPOST. cbn [snd W0 w_c zret_of_icall zr_output zr_rc icall_of_zcall ic_outbuf ic_next_out].
      rewrite arr_slice_length. split; [lia|]. intros [X|X]; discriminate X.
    - destruct (WINV_entry' s zc HI Hz) as [HW HP].
      assert (HB : BK (zc_avail_out zc) (zs_total_out (zc_strm zc)) (W0 s zc)).
      { unfold BK, caseA. cbn [W0 w_s w_c w_r icall_of_zcall ic_outbuf ic_total_out ir_out]. unfold arr_make. rewrite arr_len_init.
        split; [reflexivity|]. unfold s_entry.
        assert (NS : is_mode s <> SYNC) by (intros ES; destruct HI as (_ & _ & HM); rewrite ES in HM; exact HM).
        destruct (Z.eqb_spec (is_mode s) TYPE) as [ET|ET]; sacc; [split; [discriminate|]; split; [discriminate|] | split; [exact NM|]; split; [exact NS|]]; left; split; reflexivity. }
      pose proof (inf_loop_bk (zc_avail_out zc) (zs_total_out (zc_strm zc)) (W0 s zc) HW HB HP) as L.
      destruct (inf_loop ivar_ref flush (W0 s zc)) as [stop [s' c' r']]. destruct L as (HW' & HB' & HR').
      pose proof HW' as HW0. unfold WINV in HW'. cbn [w_s w_c w_r] in HW'. destruct HW' as (_ & HREG & _).
      pose proof HREG as (RN & RH & RNH & RP & RL & RPL & _ & _ & _ & RNO).
      destruct HB' as (B1 & B2 & B3 & HAB). unfold caseA, caseB in HAB. cbn [w_s w_c w_r] in B1, B2, B3, HAB.
      destruct stop as [|rc].
      +
        rewrite (inf_leave_eq hooks_pure) in E. unfold sbind in E.
        assert (TAIL : forall s2 ch',
                  match @sret CH _ (lv_fin flush s2 (c_rest c' r') r') ch' with MRet q => Some (fst q) | _ => None end = Some p -> IPOST zc p).
        { intros s2 ch' X. unfold sret in X. cbn [fst] in X. injection X; intros <-. unfold IPOST, lv_fin. cbv zeta.
          match goal with |- context [if ?cnd then _ else _] => destruct cnd end; cbn [fst snd zret_of_icall zr_output zr_rc zr_strm zstrm_of_icall zs_total_out];
            unfold c_rest; sacc; rewrite arr_slice_length.
          all: split; [clear - B1 RPL RP RL; lia|]; intros _.
          all: destruct HAB as [[A1 A2]|(C1 & C2 & C3)]; rewrite ?A1, ?A2, ?C1, ?C2.
          1,3: replace (zc_avail_out zc - ir_left r') with (ir_put r') by (clear - B1 RPL; lia); rewrite wrap32_id by (clear - B1 RPL RP RL RNO; lia);
               rewrite Z.max_r by exact RP; reflexivity.
          all: replace (ir_left r' - ir_left r') with 0 by lia; change (wrap32 0) with 0; rewrite Z.add_0_r; rewrite Z.max_r by exact RP;
               rewrite !wrap64_mod, Z.mod_mod by lia; reflexivity. }
        destruct (lv_cond flush (s_rest s' r') (c_rest c' r') r').
        * rewrite updatewindow_pure in E. cbn [mbind fst snd] in E.
          destruct (uw_pure (s_rest s' r') _ _ _ ch) as [s2|].
          -- exact (TAIL s2 ch E).
          -- unfold sret in E. injection E; intros <-. unfold IPOST, lv_mem. cbn [fst snd zret_of_icall zr_output zr_rc].
             destruct (lv_pre_fields (s_rest s' r') (c_rest c' r') r') as (_ & _ & _ & _ & F5 & F6). rewrite F5, F6. unfold c_rest. sacc.
             rewrite arr_slice_length. split; [clear - B1 RPL RP RL; lia|]. intros [X|X]; discriminate X.
        * unfold sret at 1 in E. cbn [mbind fst snd] in E. exact (TAIL (s_rest s' r') ch E).
      +
        unfold sret in E. cbn [fst] in E. injection E; intros <-. destruct HR' as [-> Hno].
        cbn [w_c w_r] in Hno. unfold IPOST. cbn [fst snd zret_of_icall zr_output zr_rc]. rewrite Hno, arr_slice_length.
        split; [clear - B1 RPL RP RL; lia|]. intros [X|X]; discriminate X.
  Qed.
End Call.
