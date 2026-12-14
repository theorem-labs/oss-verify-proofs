(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/InflateFrameIn.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 9 of its 280 lines of code are new or changed and 16 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/Z/InflateFrameIn.v of this fuzz target, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InflateArms.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ModelRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefZApi.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefUpdWin1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflate_runA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateCalleeSpec2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeD.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeT.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeH.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeK.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeS1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeS2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeS3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeFR.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateSafeTY.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateEqD.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateEqF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateEqS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateA_LENLENS1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_InflateFrameIn () := KReplay.lz_vm "##}~I99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<InflateState2iw00C:!t-o>!t-&FrameIn6!s-%2FII47Corelib4Init5Logic3and00!sA82eq!s@/7Numbers7BinNums1Z00C!v8};ic_total_in!t5~3w_c!t,~5ir!u6~!u6%r!t,q6ZIface7arr_le!u2~e8ic_inputC56Stdlib6ZArith6BinInt1Z2le!sB<3opp!sC=powK!zy?2!sD=8positive!sKI3!sKG1!ve~6ir_re!vc?t!#3h~!#3h&3FIr!#3N19Datatypes4bool!#36r;!tV&Arms=codelens_body!uf~!uf+<FPr_bind_run!#8q}=i!s3%_state!#6r~e2gs!#5b~abind!xq}7DECODE!|y~e:is_lencode!t4~!t4&bit!wU~e2AM!#6=<ltb!#8G~code_val!#36<unit!#36~8DROPBITS!u]~9!u]$!x5u!u>0set_len!y@~e7is_hav!{Y~e2u!u7~e9iset!u9v!#Aa%6wrap32!|\=add!uT~4aretK!#<h@1!|x<6option!#Iz3!sh-prod00!uU=eqb!{G~NEEDBITS!#CU?1!tO}6go_bad!yPxMMSG_invalid_bi!~$$gth_repea!xB=!wz'2!ul}4!w91!tO:1K!yKA1!vTx7arr_get!#5I~!#<q$s!{[=sub!tN~7is_n!#N<~te8is_ndis!#3AB!y{~;lens!{S&!u`~3w_sK!#X0:1I!#7@~res00K!t0~!t0$1!#L^~!#L^&8!#L^&!t;~!t;+:!#IB%_fi!x$83and01!}T<>pow_pos_nonneg!#]u74True!#:u=:pow!sf&!|0=list01I4!sj&9micromega:ZM!s1';!t#%!vH$!#<U>!sr$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!t<<4kind01!t\F5!sJF4K!u$L!tA77EnvRing5PExpr06!sIE7!sIE1!#?s=N02!u$D3Op203!t6E2K!#M7@!w&G3!x5<8B!sJ&!sH6!z~-CZ!sT$Checker_sound!sXA=!sX0!sR6!zr&4f!y]9!vK65!#8n}:irset_!#Sv~!t4,hold!#3z;6shiftr!#??~ir!tQ%!t1~ir!vj~!vj$6wset_r!t0~!t0%!#QK~!#QK$!#Tit!#GK-s!#GKr!#RP-16!#>H~!#>H&;!#Of&_fi!x^~!x^%!#ri~9icset_msg!yk~!yk%m!#b~~te3BAD!#J3|5BITSv!yq~!yq+>!#KE,_fi".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section FrameI.
  Variable TI0 : Z.
  Variable I0 : Z.
  Variable NI : Z.

  Definition FI (w : iw) : Prop :=
    ic_total_in (w_c w) = TI0 /\ ir_in (w_r w) = I0 /\ arr_len (ic_input (w_c w)) = NI
    /\ - 2 ^ 31 <= ir_ret (w_r w) < 2 ^ 31.
  Definition FIr {A} (res : ares A) : Prop :=
    match res with ARun _ w => FI w | ALeave w => FI w | ARet rc w => FI w /\ - 2 ^ 31 <= rc < 2 ^ 31 end.

  Section Rules.
    Context {A B : Type}.
    Lemma FPr_bind : forall (m : AM A) (f : A -> AM B) w,
      FIr (m w) -> (forall a w', FI w' -> FIr (f a w')) -> FIr (abind m f w).
    Proof. intros m f w Hm Hf. unfold abind. destruct (m w) as [a w'|w'|rc w']; [exact (Hf a w' Hm) | exact Hm | exact Hm]. Qed.
    Lemma FPr_bind_run : forall (m : AM A) (f : A -> AM B) w a w',
      m w = ARun a w' -> FIr (f a w') -> FIr (abind m f w).
    Proof. intros m f w a w' E H. unfold abind. rewrite E. exact H. Qed.
  End Rules.

  Lemma restore_fi : forall w, FI w -> FIr (amodify RESTORE w).
  Proof. intros [s c r] (F1 & F2 & F3 & F4). unfold FIr, amodify, RESTORE, FI. cbn [w_s w_c w_r] in *. sacc. repeat split; first [assumption | lia]. Qed.

  Lemma fast_fi : forall w, is_mode (w_s w) = LEN -> FI w -> FIr (amodify (fun w0 => LOAD (inflate_fast (RESTORE w0))) w).
  Proof.
    intros [s c r] E (F1 & F2 & F3 & F4). cbn [w_s w_c w_r] in *. unfold FIr, amodify, RESTORE. cbn [w_s w_c w_r].
    match goal with |- context [inflate_fast (mkW ?a ?b ?d)] =>
      rewrite (inflate_fast_eqo a b d); destruct (ff_loopo a b d) as [f mm] end.
    unfold ff_posto, LOAD. cbv zeta.
    destruct mm as [[md [mg|]]|]; cbn [w_s w_c w_r]; unfold wset_r, FI; cbn [w_s w_c w_r]; sacc; repeat split; first [assumption | lia].
  Qed.

  Ltac fi_state :=
    first [ assumption
          | unfold FI; cbn [w_s w_c w_r wset_s wset_c wset_r RESTORE]; unfold fixedtables; sacc; rewrite ?arr_len_set, ?arr_len_blit;
            repeat match goal with |- _ /\ _ => split end;
            first [ assumption | reflexivity | (intros XX; cbv in XX; discriminate XX)
                  | (unfold Z_OK, Z_STREAM_END, Z_DATA_ERROR, Z_MEM_ERROR, Z_NEED_DICT, Z_BUF_ERROR, Z_STREAM_ERROR; lia)
                  | lia
                  | match goal with IT : inflate_table _ _ _ _ _ _ _ _ = (?ret, _, _, _, _) |- _ =>
                      destruct (inflate_table_ret _ _ _ _ _ _ _ _ _ _ _ _ _ IT) as [E0 | [E0 | E0]]; rewrite E0; lia end
                  | match goal with H : is_mode ?s = _ |- is_mode ?s <> _ => rewrite H; intros XX; cbv in XX; discriminate XX end
                  | match goal with |- (if ?b then _ else _) <> _ => destruct b; intros XX; cbv in XX; discriminate XX end ] ].

  Create HintDb fi discriminated.

  Ltac fi_step :=
    cbv beta zeta;
    lazymatch goal with
    | |- forall a w, FI w -> _ => intros ? ? (?&?&?&?)
    | |- FIr (ARun _ _) => unfold FIr; fi_state
    | |- FIr (ALeave _) => unfold FIr; fi_state
    | |- FIr (ARet _ _) => unfold FIr; split; [fi_state | unfold Z_OK, Z_STREAM_END, Z_DATA_ERROR, Z_MEM_ERROR, Z_NEED_DICT, Z_BUF_ERROR, Z_STREAM_ERROR; lia]
    | |- FIr (abind (gs _) _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FIr (abind (gr _) _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FIr (abind (gc _) _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FIr (abind aget _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FIr (abind (BITS _) _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FIr (abind HOLD _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FIr (abind (us _) _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FIr (abind (uc _) _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FIr (abind (ur _) _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FIr (abind (amodify RESTORE) _ _) => eapply FPr_bind_run; [reflexivity|]
    | |- FIr (abind _ _ _) => apply FPr_bind; [|]
    | |- FIr ((if ?b then _ else _) _) => destruct b
    | |- FIr (if ?b then _ else _) => destruct b
    | |- FIr (match match_copy ?wn ?st with _ => _ end) => destruct (match_copy wn st) as [[[? ?] ?] ?]
    | |- FIr ((match inflate_table ?a ?b ?c ?d ?e ?f ?g ?h with _ => _ end) _) => destruct (inflate_table a b c d e f g h) eqn:?IT
    | |- FIr (match inflate_table ?a ?b ?c ?d ?e ?f ?g ?h with _ => _ end) => destruct (inflate_table a b c d e f g h) eqn:?IT
    | |- FIr ((match ?x with _ => _ end) _) => destruct x
    | |- FIr (match ?x with _ => _ end) => destruct x
    | |- FIr (amodify RESTORE _) => apply restore_fi; fi_state
    | |- FIr (amodify _ _) => apply fast_fi; [cbn [w_s wset_s wset_c wset_r]; sacc; first [assumption | reflexivity] | fi_state]
    | |- FIr _ =>
        first [ solve [eauto 3 with fi nocore]
              | progress (cbv beta zeta delta [aret aleave areturn aget agets gs gc gr us uc ur BITS HOLD DROPBITS INITBITS BYTEBITS
                                              set_mode set_msg go_bad set_adler_check CRC2 CRC4 aux set_back add_back set_lens
                                              PULLBYTE crc_input NEEDBITS DECODE1 DECODE2]) ]
    end.
  Ltac fi := repeat fi_step.

  Hint Extern 1 (FI _) => fi_state : fi.

  Lemma NEEDBITS_k_fi : forall k n w, FI w -> FIr (NEEDBITS_k k n w).
  Proof. induction k as [|k IH]; intros n w (F1 & F2 & F3 & F4); cbn [NEEDBITS_k]; fi. Qed.
  Lemma NEEDBITS_fi : forall n w, FI w -> FIr (NEEDBITS n w).
  Proof. intros n w HF. unfold NEEDBITS. apply NEEDBITS_k_fi. exact HF. Qed.
  Hint Resolve NEEDBITS_fi : fi.

  Lemma DECODE_k_fi : forall k p index need w, FI w -> FIr (DECODE_k k p index need w).
  Proof. induction k as [|k IH]; intros p index need w (F1 & F2 & F3 & F4); cbn [DECODE_k]; fi. Qed.
  Lemma DECODE1_fi : forall p n w, FI w -> FIr (DECODE1 p n w).
  Proof. intros p n w HF. unfold DECODE1. apply DECODE_k_fi. exact HF. Qed.
  Lemma DECODE2_fi : forall p l w, FI w -> FIr (DECODE2 p l w).
  Proof. intros p l w HF. unfold DECODE2. apply DECODE_k_fi. exact HF. Qed.
  Hint Resolve DECODE1_fi DECODE2_fi : fi.

  Lemma lens_repeat_fi : forall copy len w, FI w -> FIr (lens_repeat copy len w).
  Proof.
    intros copy len [s c r] (F1 & F2 & F3 & F4). unfold lens_repeat, us, FIr. cbn [w_s w_c w_r wset_s].
    lazymatch goal with |- context [loopZ ?n ?st ?a] => destruct (loopZ n st a) as [[l h] cp] end.
    unfold FI. cbn [w_s w_c w_r] in *. sacc. repeat split; first [assumption | lia].
  Qed.
  Hint Resolve lens_repeat_fi : fi.

  Lemma arm_DONE_fi : forall w, FI w -> FIr (arm_DONE w).
  Proof. intros w (F1 & F2 & F3 & F4). unfold arm_DONE. fi. Qed.
  Hint Resolve arm_DONE_fi : fi.
  Lemma arm_LENGTH_fi : forall w, FI w -> FIr (arm_LENGTH w).
  Proof. intros w (F1 & F2 & F3 & F4). unfold arm_LENGTH. fi. Qed.
  Hint Resolve arm_LENGTH_fi : fi.
  Lemma arm_BAD_fi : forall w, FI w -> FIr (arm_BAD w).
  Proof. intros w (F1 & F2 & F3 & F4). unfold arm_BAD. fi. Qed.
  Hint Resolve arm_BAD_fi : fi.
  Lemma arm_LIT_fi : forall w, FI w -> FIr (arm_LIT w).
  Proof. intros w (F1 & F2 & F3 & F4). unfold arm_LIT. fi. Qed.
  Hint Resolve arm_LIT_fi : fi.
  Lemma arm_MATCH_fi : forall iv w, FI w -> FIr (arm_MATCH iv w).
  Proof. intros iv w (F1 & F2 & F3 & F4). unfold arm_MATCH. fi. Qed.
  Hint Resolve arm_MATCH_fi : fi.
  Lemma arm_DISTEXT_fi : forall iv w, FI w -> FIr (arm_DISTEXT iv w).
  Proof. intros iv w (F1 & F2 & F3 & F4). unfold arm_DISTEXT. fi. Qed.
  Hint Resolve arm_DISTEXT_fi : fi.
  Lemma arm_DIST_fi : forall iv w, FI w -> FIr (arm_DIST iv w).
  Proof. intros iv w (F1 & F2 & F3 & F4). unfold arm_DIST. fi. Qed.
  Hint Resolve arm_DIST_fi : fi.
  Lemma arm_LENEXT_fi : forall iv w, FI w -> FIr (arm_LENEXT iv w).
  Proof. intros iv w (F1 & F2 & F3 & F4). unfold arm_LENEXT. fi. Qed.
  Hint Resolve arm_LENEXT_fi : fi.
  Lemma arm_LEN_fi : forall iv w, is_mode (w_s w) = LEN -> FI w -> FIr (arm_LEN iv w).
  Proof. intros iv w E (F1 & F2 & F3 & F4). unfold arm_LEN. fi. Qed.
  Hint Resolve arm_LEN_fi : fi.
  Lemma arm_LEN__fi : forall iv w, FI w -> FIr (arm_LEN_ iv w).
  Proof. intros iv w (F1 & F2 & F3 & F4). unfold arm_LEN_, set_mode. eapply FPr_bind_run; [reflexivity|]. apply arm_LEN_fi; [reflexivity|fi_state]. Qed.
  Hint Resolve arm_LEN__fi : fi.
  Lemma codelens_body_fi : forall w, FI w -> FIr (codelens_body w).
  Proof. ltac2:(KReplay.run1z (kr_t_InflateFrameIn ()) [] "#&$sp%1p%2p%3p%4p%5p%6p'2g0000S10g001PS11f0O1g0037S12g003RS13g003lS14g004JS15g0061S16f1O1O1p,3TI0O3S17Q12Q13Q!sP$7PS18g0091S19!sP'2I0O3!sL/:PS1:!s1%;mS1;Q!s|'O2p,2NI!sT$g00=QS1<g00=mg00>Jg00>gS1=g00?ES1>g00?jS1?O1O1S1@Q!s@$@OS1AQ!s%,!sD&B!s,%CO1S1DO2S1EO1S1Fg00A4S1GQ!t|'S1HO2g00BVS1IQ1HQ1EO2!s$%S1Jg00C2S1Kg00DZS1Lg00E:S1Mf2O1O2f0!uX%Q15Q16f3!vF1N!ux+Q18Q19f4!v<7Q!v7$Q!v2%4!v23Q1<Q1FQ!t~%!sD$S1OO2Q1IQ1O!ty0P!t<35!t<-S1Q!t?95!t?@!sD$S1R!t?&R!t?+S1SQ1KQ1LQ1Mf6!v%1!tK$7!tK0T!tK98!tK@!sD$S1U!tK&U!tK-V!sv99!sv0S1W!sy3!sG$S1X!sy&X!sy&S1Y!uD,:!uD1!t,-;!t,2Z!t,3<!t,%[!t,&[!t,+\g00FbS1]g00HSS1^Q!y`$J>Q1^Q1^f0i201spB0120O2S1_Q1^g00K\S1`!tN$Lg00M=S1ag00N_S1b!}v&PES1cf0O1O2!sN+QkS1dQ1L!sG$SIS1eg00SfS1ff0O1Q1=Q1>!s%-!|=$O1S1g!s,%hO2Q1`g00UJS1i!sy%UjS1jg00WMS1k!t=$1Q1iQ1`!u6$LQ!u#$!s5$!sW&Y2S1lg00ZUS1m!tE%f!|A%!s^'!sO&\8!ua%]VS1nf0g00_;S1og00`WS1pQ!sd'=!tw%!si$!vF%S1qO1S1rQ1ig00a4S1s!sy%bTS1t!sL$000S1uO4!s1'v!s1$120!s9'O4!ua%c4S1wg00cVS1x!vg$4O2S1yO1S1z!uW$LQ1dQ1zO1S1{g00d6S1|Q!vp'!vQ%!uJ$zg00dSS1}Q1pQ!vJ%Q1@O2!vO,iQ1zQ1jQ1k!#4-&~!vj-z!vj'LQ1{Q1|!uw&g00f6S20!t71fTS21g00h5S2!t0's!sA%ihS23Q!u8$24!v'+25O4S26Q!yl&zg00jJS27Q1@O1S28!s<$!tr/!s=$9!t#/kiS2:Q1yg00lKS2;!vL%g00lkS2<!s1%nHS2=f2!u,$okS2>Q1mf2!x503!v>$=!#7W,2?f1O2S2@O4O2!u$'O4i211b!w|$1O4n010!s#$20001!xv&2A!xP+2B!xH/!va+!{_,AQ!{M&2C!vi-Q!wu02?!wu5!wi+4Q1zQ27Q2?O1S2D!vO3!s=%E!vO+Q!vJ$Q!vE'Q20Q!uW3!uR%S2F!u<,G!z^0!tr71=Q1BO1S2H!tzGHO1S2I!tz4!s=$J!tz?!wj,A!#32-O1S2Kf1O2!u@9L!u@,M!u@,!x&-101!s41!t`$wQ1yQ!#4h%f0Q!}?'!s9/!#3v1L!sB'Q1eQ1pg010HS2N!|?%11kS2O!#5r&!#3P&!u+$!xh+LQ21Q!|I/Lg013OS2PO2S2Q!u<'RO4S2S!s[+g013oS2Tf1f2O2S2UQ1u!zZ20!zZ'VO4i221pi233leni244copyn200112!{,$20123124S2WQ2Qi252lcn10112500021!sN%S2X!sz$5S2Y!vk3i264here!sG$6S2Z!#5>&S2[f=g015US2\f=O1!s4$74S2]g017NS2^Q1^!vL$90S2!vt$!sO'O3O2S2`g01:RS2a!#9U$Q1aQ1b!sJ&O1S2bQ1c!s5-cO2S2dQ2Z!t7$<?Q2bQ2c!s3$=nS2e!#Ae/!sZ$!#Ae'2f!#@O2!sF&!#?&$2g!#>28=!#='02h!#='2!th&iO2S2jQ1IQ2iQ1EO2S2kO2S2lO2S2mO2S2nf9Q2eQ2gQ2mf5!s1$hQ2lf1!s1$jQ2kg01>IQ1@Q1DO2S2o!st$0Q1@O!tA$20!s?$!s<'EO2pB1!xz$1!y]$p!sK'@O2S2qg01?1S2rg01?M!s|%f1O3!z3%i272Ha!x4$7S2sQ2qQ2r!sf'!t$/!sF$tp-0Q14g01@1S2ug01@QS2v!xG$A=S2wQ!s3']Q14!#6f$xg01B;S2yQ14!sB$BYS2zg01C=S2{!s;'ChS2|!{]$ig01DGS2}g01DgS2~Q!sL&Q!sG'Q!sB$EKS30!sB;oS31!tw%FZ!s-%G=!s-&!#4_$@O2g01HCQ1CO1O3S32!s7%ag01IH!sI$?O2S33O4g01IkS34O7S35g01JK!tD7f3O6S36O7Q23Q1iO1Q35O8g01Jo!sU,}O2S37g01KQf0f2Q2]!{R$tO!z0%Lg01LCf0f2O2Q1tO3dg01Lo!#5{$f1O3O4S38i284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x!#:d$;i2<4__p!s4%<S39!x@%!{3+f0O2f1O!s4'1!xp0;!s+$<S3:f0Q1I!{_&@!{_$3;!{T%3<Q3;f3O3i2=7__arith!tW$=S3=i2>6__sat5!s9$>i2?!s6%6!s6$?Q2jeQ2oQ2pQ2sQ!z,'Q2u!yn$Q!yv&Q2xQ!ye&Q2z!wS7Q!yL9Q36Q!yJ9Q!yE$Q33g01MNQ32O4Q!x`%>!x@/>O8Q37Q38!wB%!w6%!w,%!v}%!vu'?!vu+f1Q1If!|[%!}j$f1!|g3!vu+@f0!#3Y%3;O2S3A!vi&!v^'B!vT%!vJ'keO4!s$%Q12Q2fQ2nO2S3CeQ!s&'11f=O1eO4Q1K!t]$a!#6#&O3O2e!s9$0Q!#TT$!xq$7Q1J!#Ki&!#;<0ff3!#EY1L!#E4%3!xn%DQ1!#Hx;Q1l!#H0'ff5!#;q$!#GL8Q!#G/+!#B3&!tG3!#@2,3!#Fu>!#Q}$3EQ!#C5;3O1Q!#C$93!#C$83EQ!#AmA!s_$H!s_8!#@4J!#<h4!#U]+NQ!#T0%QQ!#Rz+!wq37!wq:7!#MhA!wn19!wnR7!wn=7!wn?!#T/$3F!wn=7!wn=7!wn:F!wnC7!wn:F!wn`!#WJ'TQ!#V<%WQ!#UL+!wn3;!wn:;!wnP=!wnR;!wn=;!wn?!#Vu$3G!wn=;!wn=;!wn:G!wnC;!wn:G!wn`!#Yt'ZQ1\!wT&>!v6&S3H!vQ'!w}2!#J:%!wp-!#;C%I!wsLB!wsR@!ws=@!ws&S3JO1S3K!wy6A!tm%L!wy-S3M!w|2@!w|&S3N!t4:!x#7L!x#C@!x#:L!x#>S3O!x&E?!x&&2a!wQ0!#U5$3P!wQLA!wQ:S3Qf>Q!#Jc1>!#Jc/3R!#Jc2>!#Jc-3S!#Jc8>!#Jc03T!#Jc2!sG$S3UO2S3VQ1IQ3!#bm$S3WO2S3XO2S3YO2S3Zf:Q2eQ3SQ3Yf6!s1$TQ3Xf2!s1$VQ3W!#A~-Q39Q!#C;0!y/&!#aq$Q3[f4!#?M+\!#?M/3V!#Bq/Q3?Q!#@7-[!se4]!se1W!#@4/!vW1g01N5S3^g01O[S3_!uy&g01QAS3`g01QaS3a!v8-b!xX'2O2Q1oQ2>g01SDS3c!sK-d!sK,1O2S3e!#j+/!w<23eO1S3fO2!w5$f!#ib,O2S3geQ3ge!u&-5Q16g01TgS3hf>Q3eO2S3iO1S3j!y6,!y32Q!sG%k!#k[>3jO!#hq93kO1S3l!to&l!to0eQ11!t+$eQ1!~^$2_Q1iQ34Q3iO3O2S3meQ3m!sD'!|7+f>!uU%neQ3ne!sA$!#D6;!|YGD!|Y2f2O5!#@>=!syGH!sy36!sy'!#<I7!syGL!sy3:!sy'!#8T$]!sjFO!sj2S3of=!#Ws'Q2`!#4E,lQ1m!#W[+3pQ1ffN!zQ%qQ1vf=Q2e!#I-$!#UiC!}91=i2@!#MO$7!|u$@i2A!s6%!#KZ$A!#M_2Q!#JZ%@!sE'!#JZ+S3r!#JN&S3s!{P5VIS3tf=g01Wk!uC&g01YPQ14Q2!up'O1Q3pg01Zm!uZ'1!#`B$S3uO1S3v!|&>!sG$w!|&@v!|&<wO1S3x!|&&x!|&6u!|&7u!|&%yeQ3y!|&+lQ!wh+!#]+%3zeQ3z!|,E!x\%rQ1u!{^E!sR-!{7D!sR-!zh5!sC-=!uK$tf=Q1q!wW+O2S3{Q2]Q2^!#Qt$!uu,!sP$n!sP&Q1oQ1p!ur$!#oc-O2S3|O3O2!zb^B7!zR$11!z4$Bi2C!s7&2!s7$C!zd;B!sE'!zd/}!zd,~!zd2Q3|O1S40!y{>!sG$!#{\?40!y{;41O1S4!#Tl$Q42!y{6|!y{'L!w+$LQ1tQ!v\%S43eQ43!sD'1s!sD0!s=5{!s=$O9!xt9=O5O2ei2D3H1!#fy$Di2E2H9!s2$Ef1f0O2n20!#Af&12!s/&!sF%i2F2H8!s2$F!sR+1!sR8Fi2G2H7!s2$G!sRBGi2H3w'!#\B$Hi2I2a!s2%I!|H2!uI71O5!#X[&i2J2w'pB112Ji2K1a!s1$KeO7!sa3!#6=%!v+$!vJ0!#7e&3o!vJ+L2H6!t\$Li2M2H5!s2$M!vIBMi2N2H!#81$N!uuBNi2O2H3!s2$O!sRBOi2P3w'!s3%Pi2Q2a!s2%Q!vI;!#:/CC!#:s2!vp-!vj%!ve=PQ3Qf>!vG$Q2a!#KD5?!#KD%S4!#IX6?O!#P<73I!#P0<?!#P0<?!#K/9I!#K/B?!#K/9I!#P0KS45Q2Yf>Q44!ux'K!v+'{!#O[+!tB-AO!#S/=!$21$46!u}=A!u}=A!u}&S47O1S48!t-046!v'-S49!v-8A!v-&S4:O1S4;!sh4!v4+S4<!v7Af@O!#N&/zQ3KQ3Mf?g01\IS4=Q3Jf?!#MB2?!#MB/4>!#741!sF'!#MB$4?!#735!sk'!#MB+4@!#7:/!sl'S4AO2S4BQ1IQ4A!#MB$4CO2S4DO2S4!s5$Ff;Q2eQ4?Q4Ef7!s1$@Q4Df3!s1$BQ4C!#MB@!x=&G!#MB$4Gf5!#L[&!#LX/4B!#M?>4G!sb@C!#M</4>Q4FO2S4HeQ!s&'11f?O1eO3!#@>&}!wB$!#9{%!#@0;z!z[3D!uD%IQ2B!#@<>!s^4HO1O1Q2B!#@E>!s[4L!s['!#@N0!yd+!sL%O!ta%JQ2Bf=Q3rQ!#iE$!yL/3^Q!#P,$=O1Q3`Q!#O{$!#H#$4K!sk'!#O{'Q!#Ov$!sF&L!sF,1O2S4M!#>F/!#wq14MO1S4N!#>+%N!#Ov04OeQ4O!#Ov2Q3hf=Q4MO2S4PO1S4Q!#?p<!sG%R!#?p?Q!#?p;RO1S4S!tj&S!#?p44P!#Fm54P!#?p$TeQ4T!#Oq0OO1f=!uP%UeQ4U!y`E!$2Z&2A!yTE!sR-!yKD!sR-!#NT7!sC'!#N&01|Q3pQ20O2S4V!#7a7!$3L,Q!$3?1!$37,!$,j3<Q!#LM'A!{&%>!#O3%!s5%!$3$,S4W!$0;9!$2g2!#]P2z!$+E'25f>!s<'!wG$!x''g01^9S4Xf0g01_[S4YQ16!wb$2!xf%3i2R1w!t>$RS4Z!se2Q3t!s`$a@S4[Q2\f!$-1$beS4\!se%!s`%!#8]&]!#^7$3RQ!#\PS\!#I1/!#[|3]!sE1!#[\+S4^!|]0!uX%>!uX&S4_!|Z1!#_A74_!|@/3X!}d'`eQ4`!}d44Xf>Q4_O2S4aO1S4b!}d>!sG$c!}d@b!}d<cO1S4d!}d&d!}d6a!}d7a!}d%eeQ4e!}F?!#R/-tf2Q!xO%2O1Q!xJ'O2S4f!}W9!sc16!sc&6!sc2g!}h9!sc1:!sc&:!sc2h!#8=+!#PP[S!#P?%!#~n$Si2T!s7&!#~o$T!#PP:S!sE'!#{j,!#PM&4i!y#33tf=!u;&=!u;+S4jO1S4k!y3>!sG$l!y3@k!y3<lO1S4m!y3&m!#9]1n!y6%!t/$o!y95j!w$%peQ4pei2U3H1!#3y$Ui2V3H1!~4%V!#LSAVi2W3H1!$E~$W!#L$AWi2X3H1!#O?$X!sSBXi2Y3w'!t$%Yi2Z2a!s2%Z!{62!yc41!wN&1!yc0!#L<4S4q!#L?&!#F['iQ4ZQ4]!#L?&!t'&1Q22!#cu%4reQ4r!#;&A!#8]$4f!tG$!#:|;!sL'6!sL'!#:v7!sL':!sL'!{u$4i!$&{-S4s!sU&2_!sU&!#\l$4teQ4te!sr3!sC&ueQ4u!$<8$U!x\I!xUI!xNI!xG%!xA;!t|-1!x,9!x&'!#D_,!#;Q-!x/&]!#=N_@!#=N0@!#=N2!$F`:4vf>g01dDS4wQ3b!#va$4xf>!#_3&4!#_3%4Q4xf>O3O2!#=g,!tjI?!tj1?!#?:4yQ1pQ2?Q4w!#Fj%!sJ&@!{z$!u--S4zf>Q!#<3$!#tE1!#G['>!#G[%!uC%!#GK+d!#Qz%O2S4{O!#p3=4{O1S4|!#4\%|!#4\1}eQ4}!#G;6>Q4{O2S4~O1S5!#`,=!sG%!#`,?5!#`,;51O1S5!#`,%5!#`,54~!#<U6~!|V$53eQ53!#G;-@!#33%54eQ54!#33G!xV=B!xV1B!zB4!xS2B!xS2!#44G!tM=F!tM1F!tMCF!tM3!#55F!tM=J!tM1J!tMCJ!tM3!#661!#6#1!tG=M!tG1M!tGCM!tG2S55!#6f%56eQ56!#7'0!sC,7eQ57!#7'>1!#7'G1!#7'G1!#7'Y!vE14W!us3!#~I$58!w?/!#7]M9Q4z!#7X%!#ea%z!#N0/4v!sD&n0112101!#\H$pB212!tx+LQ1{Q4V!#NlY4y!#N?J=O1!tv3!#Pj-!tv$!sa$D!s+$E!x=BE!s+$F!woBF!s+$G!sLBG!s+$H!s+$I!x=8!t{1!#feA!wi-!#YO%!uS,L!s+$M!uSBM!s+$N!u,BN!s+$O!sLBO!s+$P!s+$Q!uS;!#[X,C!zR%9Q2B!u_N!#bz%!#>|$3N!#fIIBO!#hF759!#hFBBO!#hF759!#hF=!$3;$!#UY-48Q49f@Q4=Q47f@!#dz2@O!#dz-5:!#<%1!sF'!#dz$5;!#<$5!sk'!#dz+5<Q12Q3AQ3<O2S5=O2S5>O2S5?f<Q2eQ5;Q5>f8!s1$<Q5=f4Q2e!sV%!#dX@!w}&@!#dX$5@f6!#ct73A!#dX>5@!sb@<!#dX/5:Q5?O2S5AeQ!s&'11f@O1eS5BO!#d[,47f@O!#d[RE!uG%CQ2G!#d[OI!s^%DQ2G!#d^OM!s^%EQ2G!#da@P!sO%FQ2G!#daJ!#dU$PO!#dU-!#dI$!s:%1O2S5G!#dI>5GO1S5H!#BH%H!#D405IeQ5I!#dI85GO2S5JO1S5K!#D4<!sG%L!#D4?K!#D4;LO1S5M!tj&M!#D445J!#D455J!#=_$NeQ5N!#dI0P!#dI'5OeQ5OeS5P!yQD!#:W$DQ2F!yEE!sR-!y9D!sR-!#dL4!sC-=Q4wQ4K!#sG$5Qf=!#Kz45Q!#@L$!#Kz,!$lv?!#>l+b!#5}$!#KD05Rf=Q3}!z>I!sf%!z:,!#6u$O2S5S!z6@SO1S5T!xJ&T!z62UeQ5U!z6:SO2S5VO1S5W!z6>!sG$X!z6@W!z6<XO1S5Y!tj&Y!z66V!z67V!z6%ZeQ5Z!z6-2?!z2'[eQ5[!#KDV!wx-58!wx-!#JiV0!#DZ2!#5f%\!s~/!#JBU!s~4!#6-%]!s~/!#IsO!sx4L!sx%^!sx-S5_!#I/&`eQ5`!#IL1!sC+aeQ5a!#YQ~!#YQf!uvC!$Pg$5!}j/!#ILNEQ5R!$0/0!#473!#GT~!#GTh!t{-!#DsL!#<B%!#GT~!#GTl4IQ2G!#J%N!#EC$O!$1h'!s<%;Q4<!#EY%:f@Q!#Ao1:!#AoO5CQ2M!#AcI5DQ2M!#AWI5EQ2M!#AK:5FQ2Mf=Q!#=9KIQ2L!#=9J!sR$!#=9I!sR$!#=9:!sC$!#=9'HO2S5c!#=97c!#=93!%%5B2K!#=9&HO!#=93d!#=9N!sf$!#=9,H!#=9&e!#=9?eO1S5!$Rd%5!$Rd15geQ5g!#=99eO2S5hO1S5i!#=9=!sG$j!#=9?i!#=9;jO1S5k!tj&k!#=95h!#=96h!#8\$leQ5l!#=9-H!#=9&meQ5m!#=9\K!#=9&!wx+!#=9\!sr%\!sr/!#=,[!sr%]!sr/!#<yU!sl%^!sl-S5n!#<P&oeQ5o!#<m1!sC+peQ5p!#<m~!#<m{!uj%!}:/!#<aNJQ5d!#<a<!#3B$!#<a~!#<am!t{$!#<aPM!#<a~!#<arM!#<aN!#<K$O!#d1A3O!$2<$!sJ?45f>!sJ$!t/$!#3z8L!%9W13Q2WQ2Q!%6g4!$xaA!sk07!sk<!$t^@!sk0;!sk<!$p[1!s\%!$Rl$X!uh%f>!s:$!%;q'!sC%W!$E5'!s=&!$_g,2VfCQ2\fCO1fC!#<Q&^!#<Q%^!s@+O3O2!%<D$Q2N!s<&O1Q2O!s2+O!%<D%!s7+f0!#8M$q!#b>,!$rC1!%<3,Q2Tf2f!t4$!%<'3fEO!$nH1!#{K'RfD!$7v+!$$e$D!#aQ2D!#aQ0r!#;{1!sF'!#aQ%s!#;z5!sk'!#aQ,t!#<%/!sl'S5uO2S5vQ1IQ5u!$GM$5wO2S5xO2S5yO2S5z!#cC$5sQ5y!#a~%tQ5x!#a~%vQ5w!#as@G!t7%{!#as%{f:!#a7/!$bY&5v!#as?{!sb@w!$9,+5|!#?v/!$9,$D!$9,&5}!#?s0!v]85}!#?Y-5x!#@}&~eQ5~!$9,6DQ5}O2S60O1S61!#@}<!sG%2!#@}>6!%VQ;62O1S6!z0$IQ63!#@}460!#@}560O3O2S64eQ6!#{<;!$8\6!$836!$7b,3~Q4neQ4oeQ!$3v%pB!#:];0!#:]G0!#:]G0!#:]=QQ!$2]=DO!$2]3D!xF$65eQ65!$fMAs!}}$P!#CQ>!sL-!#C'=!sL-!#B]03~!$2]/66!#5e&_!sU&!#A~$67eQ67e!sr3!sC&8eQ68!wQ~!wQN!#<[3!t|-!#AuA!$\z,!#68-!#R=/LQ2UQ1ufDg01edf1f2fDQ!~[%5rQ5zO2S69eQ!s&'11fD!%:Q+iQ!%Lm$fDO3!#R`@!$e[+!xiG1t!xiG1t!xi2!xZ21t!x=':eQ6:e!sc3!sC&;eQ6;!xZ~!xZg1t!xZO!x?%!#B1-0!#Ae3!%5E/5q!#=&20!%E<$!#=&4CO1!$g<:2VfC!tC$i2[2z!uV%[i2\1z!s1$\!vu-12!t^$2112\12\!w}'W!#Ck%!sV$2!u|$3s!~,/Q!}m'!}X&i2]1o!#Ai$]01!#Ai&!uX+!#B?/>!#B?;=!tC,!#H%~!#H%Gz!xp5!u<02!u<<!#;8$!y7BzQ1LQ!$ee%!#HB@!y703H!y4,!#r^$>O1O!%;JL@O!%6UP!%8:&!#JF+!$#='!sA$!$j45P!$g5<>O!$g5;>!$$l83P!$$lB>!$$l83P!%;>_!zH%i2^2H!$IH$^i2_2H!$J5$_!zTB_i2`2H!s2%`!z4B`i2a1!#3}$a!sQB!%V}$J!s+$!%Km$!z_3!%An22O!%An82!yJP4!yJR2!yJ=2!yJ:D!yJ=2!yJ=2!yJ:D!yJC2!yJ:D!yJ`!~VH!uS$!%_y%!#Y:-!#7h1[!sD&!sB'M!zP+b2F!wN%bi2c2F!$Ra$c!#;pAai2d2F!{0%d!#;PAai2e2F!{P%e!sRC!s+$Ro").
Qed.
  Hint Resolve codelens_body_fi : fi.
  Lemma codelens_while_fi : forall k w, FI w -> FIr (codelens_while k w).
  Proof. induction k as [|k IH]; intros w (F1 & F2 & F3 & F4); cbn [codelens_while]; fi. Qed.
  Hint Resolve codelens_while_fi : fi.
  Lemma arm_CODELENS_fi : forall iv flush w, FI w -> FIr (arm_CODELENS iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4). unfold arm_CODELENS. fi. Qed.
  Hint Resolve arm_CODELENS_fi : fi.
  Lemma lenlens_while1_fi : forall k w, FI w -> FIr (lenlens_while1 k w).
  Proof. induction k as [|k IH]; intros w (F1 & F2 & F3 & F4); cbn [lenlens_while1]; fi. Qed.
  Hint Resolve lenlens_while1_fi : fi.
  Lemma lenlens_while2_fi : forall k w, FI w -> FIr (lenlens_while2 k w).
  Proof. induction k as [|k IH]; intros w (F1 & F2 & F3 & F4); cbn [lenlens_while2]; fi. Qed.
  Hint Resolve lenlens_while2_fi : fi.
  Lemma arm_LENLENS_fi : forall iv flush w, FI w -> FIr (arm_LENLENS iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4). unfold arm_LENLENS. fi. Qed.
  Hint Resolve arm_LENLENS_fi : fi.
  Lemma arm_TABLE_fi : forall iv flush w, FI w -> FIr (arm_TABLE iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4). unfold arm_TABLE. fi. Qed.
  Hint Resolve arm_TABLE_fi : fi.
  Lemma arm_COPY_fi : forall w, FI w -> FIr (arm_COPY w).
  Proof. intros w (F1 & F2 & F3 & F4). unfold arm_COPY. fi. Qed.
  Hint Resolve arm_COPY_fi : fi.
  Lemma arm_COPY__fi : forall w, FI w -> FIr (arm_COPY_ w).
  Proof. intros w (F1 & F2 & F3 & F4). unfold arm_COPY_. fi. Qed.
  Hint Resolve arm_COPY__fi : fi.
  Lemma arm_STORED_fi : forall iv flush w, FI w -> FIr (arm_STORED iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4). unfold arm_STORED. fi. Qed.
  Hint Resolve arm_STORED_fi : fi.
  Lemma arm_TYPEDO_fi : forall iv flush w, FI w -> FIr (arm_TYPEDO iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4). unfold arm_TYPEDO. fi. Qed.
  Hint Resolve arm_TYPEDO_fi : fi.
  Lemma arm_TYPE_fi : forall iv flush w, FI w -> FIr (arm_TYPE iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4). unfold arm_TYPE. fi. Qed.
  Hint Resolve arm_TYPE_fi : fi.
  Lemma arm_DICT_fi : forall iv flush w, FI w -> FIr (arm_DICT iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4). unfold arm_DICT. fi. Qed.
  Hint Resolve arm_DICT_fi : fi.
  Lemma arm_DICTID_fi : forall iv flush w, FI w -> FIr (arm_DICTID iv flush w).
  Proof. intros iv flush w (F1 & F2 & F3 & F4). unfold arm_DICTID. fi. Qed.
  Hint Resolve arm_DICTID_fi : fi.
  Lemma arm_HCRC_fi : forall w, FI w -> FIr (arm_HCRC w).
  Proof. intros w (F1 & F2 & F3 & F4). unfold arm_HCRC. fi. Qed.
  Hint Resolve arm_HCRC_fi : fi.
  Lemma name_like_fi : forall fl w, FI w -> FIr (name_like fl w).
  Proof. intros fl w (F1 & F2 & F3 & F4). unfold name_like. fi. Qed.
  Hint Resolve name_like_fi : fi.
  Lemma arm_COMMENT_fi : forall w, FI w -> FIr (arm_COMMENT w).
  Proof. intros w (F1 & F2 & F3 & F4). unfold arm_COMMENT. fi. Qed.
  Hint Resolve arm_COMMENT_fi : fi.
  Lemma arm_NAME_fi : forall w, FI w -> FIr (arm_NAME w).
  Proof. intros w (F1 & F2 & F3 & F4). unfold arm_NAME. fi. Qed.
  Hint Resolve arm_NAME_fi : fi.
  Lemma arm_EXTRA_fi : forall w, FI w -> FIr (arm_EXTRA w).
  Proof. intros w (F1 & F2 & F3 & F4). unfold arm_EXTRA. fi. Qed.
  Hint Resolve arm_EXTRA_fi : fi.
  Lemma arm_EXLEN_fi : forall w, FI w -> FIr (arm_EXLEN w).
  Proof. intros w (F1 & F2 & F3 & F4). unfold arm_EXLEN. fi. Qed.
  Hint Resolve arm_EXLEN_fi : fi.
  Lemma arm_OS_fi : forall w, FI w -> FIr (arm_OS w).
  Proof. intros w (F1 & F2 & F3 & F4). unfold arm_OS. fi. Qed.
  Hint Resolve arm_OS_fi : fi.
  Lemma arm_TIME_fi : forall w, FI w -> FIr (arm_TIME w).
  Proof. intros w (F1 & F2 & F3 & F4). unfold arm_TIME. fi. Qed.
  Hint Resolve arm_TIME_fi : fi.
  Lemma arm_FLAGS_fi : forall w, FI w -> FIr (arm_FLAGS w).
  Proof. intros w (F1 & F2 & F3 & F4). unfold arm_FLAGS. fi. Qed.
  Hint Resolve arm_FLAGS_fi : fi.
  Lemma arm_HEAD_fi : forall iv w, FI w -> FIr (arm_HEAD iv w).
  Proof. intros iv w (F1 & F2 & F3 & F4). unfold arm_HEAD. fi. Qed.
  Hint Resolve arm_HEAD_fi : fi.
  Lemma arm_CHECK_fi : forall w, FI w -> FIr (arm_CHECK w).
  Proof. intros w (F1 & F2 & F3 & F4). unfold arm_CHECK. fi. Qed.
  Hint Resolve arm_CHECK_fi : fi.
End FrameI.

Section LoopI.
  Variable TI0 : Z.
  Variable I0 : Z.
  Variable NI : Z.
  Variable flush : Z.
  Local Abbreviation FI := (FI TI0 I0 NI).
  Local Abbreviation FIr := (@FIr TI0 I0 NI).

  Lemma arm_MEM_fi : forall w, FI w -> FIr (arm_MEM w).
  Proof. intros w H. split; [exact H | unfold Z_MEM_ERROR; lia]. Qed.
  Lemma arm_SYNC_fi : forall w, FI w -> FIr (arm_SYNC w).
  Proof. intros w H. split; [exact H | unfold Z_STREAM_ERROR; lia]. Qed.

  Theorem dispatch_fi : forall w, FI w -> FIr (dispatch ivar_ref flush w).
  Proof.
    intros [s c r] HF. unfold dispatch. unfold abind. rewrite gs_eq. cbv zeta.
    Ltac tryI HF lem := lazymatch goal with |- InflateFrameIn.FIr _ _ _ ((if is_mode ?s =? ?M then _ else _) _) =>
      destruct (Z.eqb_spec (is_mode s) M) as [E|?NE]; [apply lem; first [exact E | exact HF] |] end.
    tryI HF (arm_HEAD_fi TI0 I0 NI ivar_ref). tryI HF (arm_FLAGS_fi TI0 I0 NI). tryI HF (arm_TIME_fi TI0 I0 NI). tryI HF (arm_OS_fi TI0 I0 NI).
    tryI HF (arm_EXLEN_fi TI0 I0 NI). tryI HF (arm_EXTRA_fi TI0 I0 NI). tryI HF (arm_NAME_fi TI0 I0 NI). tryI HF (arm_COMMENT_fi TI0 I0 NI).
    tryI HF (arm_HCRC_fi TI0 I0 NI). tryI HF (arm_DICTID_fi TI0 I0 NI ivar_ref flush). tryI HF (arm_DICT_fi TI0 I0 NI ivar_ref flush).
    tryI HF (arm_TYPE_fi TI0 I0 NI ivar_ref flush). tryI HF (arm_TYPEDO_fi TI0 I0 NI ivar_ref flush). tryI HF (arm_STORED_fi TI0 I0 NI ivar_ref flush).
    tryI HF (arm_COPY__fi TI0 I0 NI). tryI HF (arm_COPY_fi TI0 I0 NI). tryI HF (arm_TABLE_fi TI0 I0 NI ivar_ref flush).
    tryI HF (arm_LENLENS_fi TI0 I0 NI ivar_ref flush). tryI HF (arm_CODELENS_fi TI0 I0 NI ivar_ref flush).
    tryI HF (arm_LEN__fi TI0 I0 NI ivar_ref). tryI HF (arm_LEN_fi TI0 I0 NI ivar_ref). tryI HF (arm_LENEXT_fi TI0 I0 NI ivar_ref).
    tryI HF (arm_DIST_fi TI0 I0 NI ivar_ref). tryI HF (arm_DISTEXT_fi TI0 I0 NI ivar_ref). tryI HF (arm_MATCH_fi TI0 I0 NI ivar_ref).
    tryI HF (arm_LIT_fi TI0 I0 NI). tryI HF (arm_CHECK_fi TI0 I0 NI). tryI HF (arm_LENGTH_fi TI0 I0 NI). tryI HF (arm_DONE_fi TI0 I0 NI).
    tryI HF (arm_BAD_fi TI0 I0 NI). tryI HF arm_MEM_fi.
    exact (arm_SYNC_fi _ HF).
  Qed.

  Theorem inf_loop_fi : forall w, FI w ->
    FI (snd (inf_loop ivar_ref flush w))
    /\ match fst (inf_loop ivar_ref flush w) with SRet rc => - 2 ^ 31 <= rc < 2 ^ 31 | SLeave => True end.
  Proof.
    intros w HF. unfold inf_loop.
    apply (RefInflateSafeFR.iterZ_ind2 (fun a => FI a)
             (fun b : istop * iw => FI (snd b) /\ match fst b with SRet rc => - 2 ^ 31 <= rc < 2 ^ 31 | SLeave => True end));
      [| intros a Ha; split; [exact Ha | exact I] | exact HF].
    intros a Ha. pose proof (dispatch_fi a Ha) as D. destruct (dispatch ivar_ref flush a) as [u w'|w'|rc w']; cbn [fst snd].
    - exact D.
    - split; [exact D | exact I].
    - exact D.
  Qed.
End LoopI.
