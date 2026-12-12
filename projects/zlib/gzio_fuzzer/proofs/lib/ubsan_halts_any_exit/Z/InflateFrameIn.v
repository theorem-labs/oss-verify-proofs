(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/InflateFrameIn.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed; 9 of its 280 lines of code are new or changed and 16 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-12: 4 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import InflateArms.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import Inflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ModelRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefZApi.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflateRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefUpdWin1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflate_runA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflateCalleeSpec2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflateSafeD.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflateSafeT.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflateSafeH.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflateSafeK.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflateSafeS1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflateSafeS2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflateSafeS3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflateSafeFR.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflateSafeTY.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflateEqD.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflateEqF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflateEqS.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefInflateA_LENLENS1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_InflateFrameIn () := KReplay.lz_vm "#$k_I99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit1Z<InflateState8ivariant00!s}o2iw00I47Corelib4Init5Logic2eq!s@/7Numbers7BinNums1Z00C!tWn7is_mode!szo3w_s!svpLENC:!sv`>!sv&FrameIn6!s-%2FI!wJ83and!w,q;ic_total_in!w1rc!svo5ir!tpur!svb6ZIface7arr_le!tlp8ic_inputC56Stdlib6ZArith6BinInt1Z2le!sB<3opp!sC=powK!}~?2!sD=8positive!sKI3!sKG1!vVo6ir_re!vT?t!}hx3FIr!}i29Datatypes4unit!}nd;!tG&Arms7arm_!#4+z<FPr_bind_runI!}{qegs!#4op2g!w>>bool!t=rAMC!t=<andb!#;Jpv_fas!{4=3le!t?rr_have!szsleft!#8\oabind!ttpamodify!szo4LOAD!~SjFast<i!s2%!y&%!usoRESTORE!~Jo=!t{'state!~Rss!{y=eq!{yp4TYPE!#7`m8set_back!#<q?3!u9paretK!#:;@1!t]@1!#:YnDECODE!#>4o:is_lenc!#JNq!s}&bits!#8C<neg!#7&pcode_o!#CF<4la!#5Rc!wW62!{KoDROPBITS!v7o9!v7$!wS$!txnadd!}E$!#4Nou!#Puo;iset_length!s~o8!vo$val!#55r!#TfsLIT!trn6go_ba!|Qc!#Oc%OMSG_invalid_literal!wr&_!#4>uet_extra!s}o6LENEX!w$o:!#Ke%EXTK!#\::1!#?Tn4ares00K!syt1!#Mxw8!#Mx&!t+x7fast_fiK!#\1;1!#9S;>pow_pos_nonneg!#\t74True00!sj<:pow!sf&!#?\<list01I4!sj&9micromega:ZM!s1';!t#%!v6$!#bt3!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!t<<4kind01!t\F5!sJF4K!u$L!tA77EnvRing5PExpr06!sIE7!sIE!#E>>N02!u$D3Op203!t6E2!v>F3!z\<6option02!x7<8B!sl&!sH6!{$-CZ!sT$Checker_soundK!#WU@1!sxA=!sx0!sR6!{<&4f!z#9!vm65!#9Coiv_aux!sypwset!#l$p9i!#NE&!#7$w:!#LR%_fi!t-~E2_fi!#?Fpr!v5$!#H1d!s}7hold!#9&;6shiftr!tEo7ir!tB%!#Cng6wrap32!#Vv<su!#_qs!wOs!|W%!#o\js!v0Cad!#`1pis!#Nhs!~f%!#Kvr!w-%!#uVo9ic!tx$sg!s|o3BAD!#4Ow=!#Iw+!#4Rd!#Jx-=codelens_body!#j7=tb!tDn8!#T/%s!{6s!#k3r!{6%haveI!#@jB!#Gv=prod!#t]o8NEED!#[Ve!#4%%M!#Sz-bi!#Xj&_repeat!u-n4BITS!#DTC1K!vhA1!#6oiarr_get!zBs!{>wn!$%Ess_ndist!#GcA!#cKn;lens!yji!}Z6!w<f!y-/s!y-d!#@v-16!#8dw;!~e'!#8bp5BITSv!u$x>!xr-!u'q8arm_HE!#xoc!}14wrap!szo6TYPEDO!#6TnHOLD!~|sw!#K|tset!s}{che!#FGp;icrc32_ini!#;GoCRC!#rwoINIT!#rwr5FLAGS!#wH;3orb!#Q-<modulo!#6:m64!ssi5shl32!sriJ!#Ag$correct_header!zCh!t/&:Z_DEFLATED!swiNMSG_unknown_compression_metho!#U&iG!#Dv-window_size!{Wn3!#^Jq!#>{$dmax!#4Ctflag!#|Jn?set_adl!z%j!u$0=i!t#$!#5Hh!#;60DICTI!#:>o:!#7C%up!#X_o8is!vw%!#ptA!#3Ki5wrap8!u7o;!#W{$!x8$!z6n9arm_CHECK!t{o2u!#b|o9!#dC$ou!z{qir!sys2uc!$I:pcal!$G{q?!y^%!$W-$!uur<!$X/'!t#r!#6r$!t%$!~ss!s{g!~S&9arr_slic!#]=qc_outbuf!{cspu!#F}nBUPDATE!#3S$_bytes!wrs!#<cf!s{07ZSWAP!#DhjH!#Dh0data!#=ct6LENGTH!x#n!$3G&GTH!#iV~NGTH_fi".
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
  Proof. ltac2:(KReplay.run1z (kr_t_InflateFrameIn ()) [] "#&yHp%1p%2p%3p%4p%5p'2g0000g001GS10g002XS11g0032S12g003PS13g004dS14f0O1O1g0064S15O3g007DS16f!s<%8\S17Q11Q!s`$97S18g00:OS19f2O1O1p,3TI0O3Q!sM-;_S1:g00=1S1;!sM'2!sL3>AS1<!s1%?OS1=Q!sy'O2p,2NI!sT$g00@dS1>g00A@g00A]g00B:S1?g00BXS1@g00C=S1AO1O1S1BQ!s@$CbS1CQ!s%,!sD$O1S1DO1S1EO1S1FO2S1GO1S1Hg00DGS1IQ!t|'S1JO2g00EZS1KQ1JQ1GO2!s$%g00F6S1Lg00GOS1Mg00GoS1Nf4f3O2O2f0!uW%Q18Q19f4!vB8Q1:Q1;f5!v8-S1O!sE-<!s+$!v1$5!v13Q1>Q1HQ!t}%!sD$S1PO2Q1KQ1P!tx+S1QO2!t?36!wQ7!t<06!t<@!sD$S1R!t<&R!t<+Q1LQ1MQ1Nf8f7!u}1!tG$8!tGD9!tG0S1S!tJ3!sG$S1T!tJ&T!tJ&S1U!u^0!sy-:!uB@!sD$S1V!sv&V!sv&!u@,<f;!u@1!t%-<!t%@=!t%%WO2S1X!t+$W!t+$S1YO2S1Zg00IBS1[g00JdS1\Q!y]$L8Q1\Q1\f0i201rpB0120O2S1]Q1\g00MGS1^g00MgS1_Q1M!}V$O6S1`Q1`g00OTS1af@!s=$PhS1bQ1?Q1@!{f1cg00QES1d!~V$!uf$!sN/@!s%4!s`&!sd%eO1S1f!s4'gg00RYS1h!sr'g00SmS1i!v_$Mg00U?S1jQ10g00VSg00Wdg00Y<!#3z$O1i211w!u^$1S1kO1S1l!sa$ig00ZPS1m!sl%[lQ1mQ1mf0i221s!sW$!xh$n!s>$^Q!v,,];S1oQ13f0!s5%XS1pO2S1qg00^iS1rfBg00`=S1s!uQ%2g00`[S1t!t9%alS1uO2S1vn010!s#$20000!tB&4pB0000S1wO4Q!u^'Q1rf@g00bLS1xO2S1y!u;%!tk$MQ!tt&i!yS$Mg00bjS1zg00d=S1{!tw&eTS1|!ve%S1}!sQ$!sW&!uV'2O1!xU%fkS1~Q1og00gIS20f0O1Q1xO!sG$og00h]S21Q!s?'?!x=1D!x=-2!xm$x!|T$23!t@'2g00i;S24Q1{f1O1f0O2S25!tb'M!sH%jNS26g00kbS27f!sv&8!uo'!sK&m8S29fEQ27f2O1O!uE%tQ12f!tA$:!vl&2;!vw'O4i234here!w7$3O4!sV&!tR$<!wZ1!t`-MQ26Q27!yn%S2=!tV-MQ!tQ'1!tQ+!z_,nLS2>Q1mg00o[S2?f0g0113S2@f3!~?$!xf%1S2A!wR-M!w1$Q20f3!wB&S2Bg012HS2Cg013\S2DO1!sU0~!sX$1!s[+?Q!|\$2E!wJ'1S2F!yj0GQ!zc+!u=$CQ1pO1!vR'GO4!t-CfO1S2H!t--Ig014lS2Jg016>S2KO1!vE-!u~%17dS2Lf0!sr&4!sr&DO1S2MO2!v1/N!w,1Cg019;S2OO1!v{$1:NS2PfI!u&'!xS,!x61!s401!s41!s`3!s--!y5$!s-0!}V,2Q!t321!#6L$S2Rf>Q1;f>O1f>g01;dS2Sg01<>S2TQ1\O1g01=QS2UQ1\!sO+O3O2Q1`!s%$af?O1Q1bQ1cQ1d!sI&!#6I,gQ1h!s<0S2V!wo$^!#9P&!w{+f0!x^-!#5P%!#3;0!xN-qQ1rfC!y%/!#4Q?!#4N1A!xr$!t17!#3m'!#3|;!~y-Q!~f1Q!~P1Q29fF!~K,!~5/!~,+!}{A!}o4F!}o8Q!}D42BQ2CQ!}'3!|_2H!v\-!|N32IQ2JQ!{x2!{G3Q!{B&Q2PfJ!{=~!{=:!{:3f@O1O2f0g01>dS2W!u`'lQ1wf?g01@Bf?f>!#@M&3Q14f?O1O1Q15O3S2XeQ2Xeg01A_S2Y!#F5/!sM$!#F5&S2Z!#Dw2!sF&!#F8$2[!#B^8!sK$!#CY+2\!#A^2!sG$S2]O2S2^Q1KQ2]!#A^$2_O2S2`O2S2aO2S2bf:Q2YQ2[Q2af6!s1$\Q2`f2!s1$^Q2_g01B:Q1BQ1FO2S2cQ1KQ1xQ1BO2!tA$x!s?$!s<'GO2pB1!|C$1000S2d!sK'BO2S2eg01BbS2fg01C>!s|%f1O3!wM%i242Ha!wa$4S2gQ2eQ2f!sf'!t$/!sF$hp-0Q12g01CbS2ig01DBS2jO1g01DnS2kQ!s3&ENQ12f1O2S2lg01ElS2m!}7$g01FJS2ng01FnS2o!s;'GYS2p!xb%g01H8S2qg01HXS2rQ!sL&Q!sG'Q!sB$I<S2s!sB;`S2t!tw%JK!s-&n!s-%KQ!xB$BO2g01L4Q1EO1O3S2u!s7%Rg01M9!sI$AO2S2vO4Q1uO7S2wg01M\!t?7f3O6S2xO7g01N@S2y!}<&wO8g01Nb!sZ,qO2S2zg01ODf0f2Q2SQ1^g01P6S2{O2!z5$!s6$Vf0f2O2Q2{O3dg01QB!ta$xf1O3O4S2|i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x!#90$8i294__p!s4%9S2}!xE%!{8+f0O!x'$!s4&1!xu08!s+$9S2~f0!zA$!{d$B!{d$30!{Y%31Q30f4O3i2:7__arith!tW$:i2;6__sat5!s6$;i2<!s6%6!s6$<Q2^eQ2cQ2dQ2gQ!z/'Q2i!yp$Q!yx&Q2lQ!yg&Q2n!wZ7Q!yN9Q2xQ!yL9Q!yG$Q2vg01QaQ2u!xg'32O7Q!xB'32O8Q2zQ2|!w?%!w3%!w&%!vz%!vr&33!vr+f1Q1Kf0!#NQ'Kf1!|i3!vr'34f0!#3[%30O2S35!vf&!v[%!vQ%!vG'_eO4!s$%Q17Q2ZQ2bO2S36eQ!s&'16f?O1eO3!#=D&jQ1kf?O2O2e!s6$0Q16!#H$$7!#60/1!#60/37!#6021O!#R`B1!#6,/!#6&2!#H1$38!#4s$38!#W9,S39!t|'!#>~AE!#>~Cf2O5!#Wk33!uR1:!uR34!uRD4!uR@!sD$S3;!uR&;!uR0<!sT$OQ1Q!u[JI!u[,S3=!u^;6!u^1!u>$7!#:t-3>!uA98!uA@!sD$S3?!uA&?!#Z-+3@!sR$SQ1U!u?JM!wtE:!u<1!tu-;!#<k03A!tx3<!tx%B!tx&B!#YF&3CQ1[!tgAP!tgDS3Df=Q14f=O1f=Q2SQ2TQ1mO1Q2U!sy$!s@&O3O2S3EQ1o!#@-%=O1O1Q1pO2S3F!#G^=rfQ!tS>f?!#AP'RHS3GfP!#DG%!ss90!td$MQ1ug01S[S3H!sa$TnS3IQ!#dQ$!t;,O2O3!u[$1S3J!sb/f0!s?,K!t^1S3L!#C3&Q2Y!#4#$f;!#@a+7!#@a+3!#@a'!#7z-Q2}Q2~f0Q!#8u$5!#558!#8V0Q33Q34f0Q!#5i$5!#5iC!#5Z%S3M!#531Q3Hf?Q!v&%?!v&1S3NO1S3O!#ck;Q!sG%P!#3#>3O!|`;3PO1S3Q!zb&Q!~w-O2eQ16!t+$e!xC&!wO'Q3N!yn%ReQ!s&$M!#8%-!sS2f?!sR%SeQ3Sei2=1bn0112=!x&$101!vG$=!yN4Q!yl&3JQ!x\3f>O1!tm$!sY%!|>-!#PY$S3TeQ3TeQ!#HC1>!#6e0U!#6e2>!#4M/V!#4M8>!~V2W!~V3!sG$S3XO2S3Y!vu$X!#?h%ZO2S3[O2S3\O2S3]!#HC$3VQ3\!#HC$3WQ3[!#HC$3YQ3Z!z`8!#@n'!#kX$3^!t+$Q3^!#='+S3_!zC03Y!zw9!#=m%^!se4`!se1Z!#=m/3UQ3]O2S3aeQ!s&'16f>!xj6!wU&beQ3b!wv+t!sC1ceQ3ce!y&JFQ1rfO!#4H>=!y2$O!#=H63Df=O5O2ei2>2H!#Y_$>i2?2H!#EM$?f1f0O2n20!sy'12!s/&!sF%i2@2H!s2%@!sR+1!sR8@i2A1H!s1$A!sQBAi2B2w'!s2$Bi2C1!#Lj$C!u+$!#AE+!#:qGD!#:qD1O5!#Co/B!s+$CeO7!t2-!#RG-!vQ$Q!#R]+yQ2Qf?Q3Gf@!#8DIQ3Hf0Q!#8:,x!#850d!~A5A!#7t+!}y/@!}y1e!}y3@!}y0f!}y9@!}y2g!}y3!sG$S3hO2S3i!}y$h!}y&jO2S3kO2S3lO2S3m!#9[$3fQ3l!#9[$3gQ3k!#9[$3iQ3j!}yAC!t7%n!t+&oQ3n!#9>93i!}y@nO2S3p!se>j!}y1eQ3mO2S3qeQ3qeS3r!#:05@!wx&@!wx+S3sO1S3t!#:'=!sG$u!#:'?t!#:';uO1S3v!#:'%v!#:'5s!#:'6s!#3N$weQ!s&$rQ3qeQ16f@!#4?5@!sR%xeQ3x!#3zJ!{N%!zc7?!#9~1@Q1x!#;6&yeQ3y!#LA437Q!#Jl;!#aaqH!#aapH!#aanJ!#aanL!#aa~!#aa0!#N}'3:Q!#MPD!x?rL!x?qL!x?oN!x?oP!x?~!x?3!#Q^&3>Q!#PPD!x?rP!x?qP!x?oR!x?oT!x?~!x?3!#Ta&3AQ!#Sq5!x0rS!x0qS!x0oU!x0oW!x0~!x02S3z!#X&-3EQ2W!wm'zQ1{!#Wm'S3{Q1|!s5-|O2S3!xGI4!so&>O!$&a%!xWBR!xWqR!xWoT!xWoV!xW~!xW&S3~f=g01VDQ3{Q3|f=!#I]2=!#I]/40!#I]2=!#I]-41!#I]8=!#I]042Q1ZO2S43O2S44f9Q2YQ41Q43f5!s1$2Q1Zf1!tY$XQ1Y!#[e8jQ3hf3!#S0'45!#H5/1X!#[h9i!s]26!s]1Y!#Hl/40Q44O2S47eQ!s&'16f=O1eO4Q1L!uY$z!vZ'O3O2e!s9$!#E>>!{s31`Q1~Q2BO1!$-V0!$3z,!|<6A!|<$3!|<36Q27!#h3$Q!|E2UQ27f5!|E=!$3D$3O2!|LPU!|LoW!|LoY!|L}!#EQD!xR9!$5_$7O!$9{,!x^&7!x^DE!x^$7!x^88!x^7YQ27f9!x^C7!x^RY!x^o[!x^o]!x^~!#EpC!x^?;!x^6;!x^DI!x^$;!x^8<!x^7]Q27!#_Y$!x^?;!x^R]!x^o_!x^oa!x^~!#F70!#A&+!xO9>!xO&S48!xR/>!xR1S49!xU6L!xU$>!xU8?!xU7`Q27!#po$!xU?>!xU3S4:!xXB`!xXob!xXod!xX}S4;f=Q49!tn$^!#=g&!xU+!$?]%!wy1N!wy$@!wy8A!wy7bQ27fB!wyC@O2S4!#F91!#x'&!zA'!tT-MO1O1S4=f?O2S4>!tZ6@!tZ7a!tt'!tZ7S4?f>g01WdQ4=f?f>Q2Y!#mz$!#p-P3_i2D!$1/$7pB212Di2E!s6%8!s6$E!#on4!#oN$D!sE'!#oN,!#oC5S4@!#B]'24!t{&!#B\B!v?4C!v?7dQ27fD!{m+!wa$5O2!yU1!#>?>!t54G!t57hQ27fH!t519!t54!#9n=!t54K!t57lQ27fL!t51=!t54!#5E4!s~-!{U$S4A!t%3oQ27fO!t%'4<!sz1S4B!#Jj$40Q!#IXR45i2F7!yE$1!#g2$Fi2G!s7&2!s7$G!#IV3!#I>%F!sE'!#I>+S4C!#IA%!#L%,g01YDS4Dg01Z[S4E!#L9%g01\2S4Fg01\R!#LM'S4G!v$'2O2g01]fS4Hg01_3S4Ig01_P!sR-J!sR,1O2S4K!#kI/42!#k//4KO1S4LO2Q1KQ4L!#k//S4MeQ4M!#ph-8Q19g01`dS4Nf=Q4KO2S4OO1S4P!#lx<!sG%Q!#lx>4PO!#lx94QO1S4!$cM%4R!#lx44O!#lx54OO3O2S4SeQ4S!sD+!yf'f=!uU%TeQ4T!#k_>!{K/9frQ27fR!{31C!{3'!}IK9fvQ27fV!sm1G!sm+!}%J9fzQ27fZ!sm1K!sm+!|a;9f}Q27f]!y1%U!sa,N!sa'S4Vf=Q3Gf}O!#wyWg01b7S4Wg01cES4Xg01cbS4Y!sE&O1S4ZQ27f`!z`'!#xM+!#pe9!#xJ$!#8VYH!}n&!#TL$Hi2I!s7&!}f%I!#8X:H!sE'!#8X4S4[!{y2Q3Hf>!uy&>O1Q4WQ4XQ!uj%!$+3$4\Q27f^!uj,S4]O1S4^!|E>!sG$_!|E@^!|E<_O1S4`!|E&`!|E6]!|E7]!|E%aeQ!s&$[!$'X/!$'C%S4!$1,L!yZ$!#~<<!vF&Z!v:2!x~=!$'Y$!u,'!{3,!$:=%4ceQ4c!~0B!{U$Qf2O3!}f>!sK$Uf6!sK'!}D8!sK$Yf:!sK'!|z%!#9j[J!zX&9!vo$Ji2K!s7%20!s7$K!#9j:J!sE'!#\&,!#[w5!#@>&UQ12f\!vP'deQ4de!uH0!sB+eeQ4eei2L3H1!$Iq$Li2M3H1!$J+$M!$/KAMi2N3H16!s3$N!$-yANi2O3H15!s3$O!sSBOi2P3w'!y=%Pi2Q2a!s2%Q!xi2!uL-Pf1O3!$-m>!#6],4UQ4V!$2@'R3H1!#Ex$Ri2S3H1!t:%S!uuBSi2T3H1!$2{$T!uHBTi2U3H11!s3$U!sSBUi2V3w'!t$%Vi2W2a!s2%W!uu8!#9',qQ27fQ!#9'0B!#9''!$2-A!v?/AQ4B!v?+X3H1!th%Xi2Y2H9!s2$Y!v>BYi2Z2H!yn%Z!uhBZi2[2H!z5%[!sRB[i2\3w'!vi%\i2]2a!s2%]!u9$!v<<6Q!#M=%!#FD3cQ!#H|%!vT-4!#FD3!v\H2!v\$>Q4?f>!v\$Q4@!}O0!#Jg%S4feQ4f!}O1!sB+geQ4g!$-3<2Q4:!#6%'!#g4A!#RN$!ur$3!#:H$h!sA1!uu&4O!#TH3>Q1mQ2?f0Q2@f6O!$q:,!sH$!#8W+!#WM$6O!#WM$!#Tm6!$oz-6O1Q!$pz,!t?,1rfe!#U-=!sj4!$p^+!#UG5!u3%!$pL+7O1Q!$pD0!uc1!#Uh/g!#Uht!#fRD!wp-7!zd2!wm$gQ!#ea%!wm?:!wmD:!wmJ:!wm>i!wmJ:!wmT;!wmOk!wmv!#eaC!wm-;!wm7kQ!#dp%!wm?>!wm>48!waC>!wa>m!waJ>!waT?!waOo!wav!#Lb7!wR'!#HU%i!tb19fnQ!#cp%!wU?A!|DDAO!|DIA!wa>p!waJA!waTB!waOr!wauS4jf=Q!#XV6Q4DQ!#XL'Q4FQ!#X9$!{f$O2Q4HQ4IQ!#Wy$!s:%1O2S4k!#Wy?kO1S4l!#Li%l!#Wy1meQ4m!#Wy2Q!#Wt$kO2S4nO1S4o!#NU=!sG$p!#NU?oO!#NU:pO1S4q!tj&q!#NU5n!#NU6n!#>5$reQ4r!#Wt0>!#Wt+seQ4s!$DUD!{_'q!#@}&!{_?D!{_DD!{_JD!{_>s!{_JD!{_TE!{_Ou!{_m!#=dJ9fuQ27fF!wMBH!wMDH!wMJH!wM>w!wMJH!wMTI!wMOy!wMn!#=DI9fyQ27fJ!wMBL!wMDL!wMJL!wM>{!wMJL!wMTM!wMO}!wMn!#=0:9f|Q27fM!#7|$t!wA>O!wADO!wAJO!wA>~!wAJO!wATP!wANp+01A!wDmS4u!#fO$|O!#fOW!#`4/PO!#f4M!#dVJ\Q!#np-O2S4vO1S4w!#<s=!sG$x!#<s?wO!#<s:xO1S4y!#<s%y!#<s5v!#<s6v!#<s$zeQ!s&$!#d3L!w>$!v}INO!#d3U!|R'!#`E&{eQ4{!#>GJ!|t0R!|tDR!|tJR!|t=p+01B!|wJR!|wTS!|wRD!|we!#>'J!w10V!w1DV!w1JV!w1AF!w1JV!w1TW!w1RH!w1f!#=gI!w10Z!w1DZ!w1JZ!w1AJ!w1JZ!w1T[!w1R!$cNe!$XL5!vz6]!vz,S4|O1S4}!w$8]!w$J]!w$1S4~!w'3M!w'J]!w'T^!w'RO!w'QS50!w-7S51f=!#8e%=Q4!$W'+O2S52!%0^&MO1!#97/=Q2?!sP&Q2@f\!#9&&O2!w7&\!w7&S53!#>3<!wSB^!{UA!$f#,S54!wS@^!wS1S55!wVF_!wV&S56!wYK!$fm'S57!w\;S58!{d?!%/h$!v|%?!v|%!#z9$2S59O!$#u`!#wU/!$#_9!sE+!$995!#B+3!#B/$!t{%>!t{%]!t{':g01e6S5;Q14Q5:O1Q2D!s@%<O1S5=!#B<<!sG%>!#B<>5=O!#B<95>O1S5!%;\%5?!#B<45<!#B<55<O3O2S5@eQ5@!sD+CQ2DQ5:!u+%AeQ5AeQ4~!{6=!z_2O!#31I_!#31S`!#311S5BO1S5C!z\AQ!#372S5D!#3:@!$|'$!xN%@!xN%_!xN'EO!$B:+!t>$!}:$Q59Q3G!}U$O!#Ie03LQ3HfA!st&A!st%`!st'F!{A-eQ3mf<Q!%#u'8Q!%#u'4Q!%#u?!%#^$6!$~w/!{7+!%#^9!%#S$!sZ:!%#S+S5GQ!%#K&5H!{q65E!#G{$Q5EO1S5!%DJ,O2S5JO1S5K!{Z>!sG$L!{Z@K!{Z<LO1S5M!{Z&M!{Z6J!{Z7J!{Z%NeQ!s&$!uK4!u?%!%<_=!sG%!%<_?5!%<_;5PO1S5!%<_%5!%<_55E!u'7E!u'%ReQ5R!%%-K!zN'!%<15Q!#6T$!%%2+!#9Q/Q59!t>%SeQ5S!#LC@2CQ1pf!u6$!#H[:!sI%6!sI'!#Ds6!sI%:!sI'!$1Ja^!$19%!{C%^i2_!s7&4!s7$_!$1J:^!sE'!$1J4S5T!{d5f=Q5;!#>O&1p!{Z%UO1S5V!yU>!sG$W!yU@V!yU<WO1S5X!yU&X!yU6U!yU7U!x=%YeQ5Ye!w90!#i=$5ZeQ5Zei2`3H2!#6\$`i2a3H21!s3$a!$,+Aai2b3H2!s3%b!$+YAbi2c3H1!$--$c!sSBci2d3w'4!s3$di2e2a!s2%!zT3!uJ-1O2O!%;$H!#7c&!$+C$55!#C;=!#:<Ca!#FGQR!#FGBQ!#8m+!%<j'!%M`/fLS5[f0g01g_S5\Q19!v%$2KO!#Wp,S5]!s`2!#XY$!zw%!$D%$i5S5^!s[/!#;o&_Q5EQ5G!{`0!t7%@!t7&S5`!{Q1!%<c75`!{7/3k!zo%S5aeQ5!#B@45[!tE$\Q5O!uC&S5bO1S5c!|d>!sG$d!|d@c!|d<dO1S5e!|d&e!|d6b!|d7b!|d%feQ5f!#5{A!wA-2!wA&2O1Q!w<'!#6:=!s`-6!s`&6!s`4!#6Q7!s`-:!s`&:!s`4AQ3CQ!#52C!sZ%S5gO1S5h!wL>!sG$i!wL@h!wL<iO1S5j!wL&j!wL6g!wL7g!wL%keQ5k!&$e$`!#4bH!#4[H!#4TH!#4M$!#4G=!wS-1!vw&1!wS0!#4^H]Q!}J$!#4^$!t%&JQ2KQ5E!wh%leQ5le!#V7+5CQ5DQ5E!tJ%!|f$BQ5IO1O2S5m!#RG9Q5EQ2LQ5IQ56!s}%nO3O2!#mZ,!#4{%57Q5nQ!#DG8n!u]%Q5nO1Q2O!sn%oO1S5p!yW>!sG$q!yW@p!yW<qO1S5r!yW&r!yW6o!yW7o!yW%seQ5s!#Ls-OQ5n!u+%teQ5t!~@BPp+01S!#A?A!sK$W!#AAA!sK$[!#AC0g01jEp+01^f=Q5T!%#9/3!s_0^!#=i$!{p~!{pb!#;C$!#=;M!z'/m!{`$O!#jp3!{M'!sE$!#GF=58!#Fx&!sK&1!sK70Q5:!sKC!#H8,53!#ZrB\!#Zr@L!#S9I\!#S9S]!#?{QN!#cI^Q52O1!we84}Q51!$K@%!tW$L!s+$!$QB21!yc2M!s+$!$Q;2!sL3N!s+$O!sLBO!s+$P!s+$!$Q#5!#i>;QO!#i>BQO!#e<HQ!xsAA!xsJQ!xsTR!xsRC!#i>e!%\TL4tQ4u!y2/R!s+$S!y2BS!s+$T!xdBT!s+$U!sLBU!s+$V!s+$W!y2A9fpQ!$uc'!yL=C!yLDC!yLJC!yL=fr!yIJC!yITD!yINft!$-3m!yNNiQ4j!yN/X!s+$Y!yNBY!s+$Z!y$BZ!s+$[!sLB[!s+$\!s+$!$WN5!vO/6Q!%Dn%!vg2!$~#%3!yfB5!yfD5!yfJ5!yf>d!yfJ5!yfT6!yfOf!$K,u!ynH!$z3$:Q4;!$^d'f2H!$d9$fi2g2H!$cp$g!yzBgi2h2H!#WN$h!yZBhi2i2H!#S~$i!sRBii2j3w'!s3%ji2k2a!s2%k!z;;2!yB-!w;$!%3H,2!yH&O!%3E,!x<$!%8q?@O1O1f!sB$!$b9-!$\n-2Q29fTQ!$\n'!%MG8:!#X<11!%3/?!su$!%3/jV!{N>!%3/SX!zlu!vE'!ztN3}Q3~!zt&!%uS8z!#6&->!s+$?!{-B?!s+$@!zTB@!s+$A!sLBA!s+$B!s+$!%u1G!z|+!%ZHhGQ!%TooG!zNl3=!zBeK!zB}!s-2!%y6O!%xx$!#NR-!#M`A2V!sd-!&SxG!#G\-!&SxO?!#;t$1!z7~!z7%D!z7qD!#5_nF!#5_nH!zC~!zC2!t0:1!$\]$!#5W0\!s/$]Q2R!$qs&!sB&Nf?f>O2O2ei2l2F!t%%li2m2F!#<}$m!#5u1!#X:2Ai2n2F!#@`$n!#5U1!sR6o2F!#p\$o!sREp1E!s1$p!s+$1i2q2iv!s2$qo").
Qed.
  Hint Resolve arm_LEN_fi : fi.
  Lemma arm_LEN__fi : forall iv w, FI w -> FIr (arm_LEN_ iv w).
  Proof. intros iv w (F1 & F2 & F3 & F4). unfold arm_LEN_, set_mode. eapply FPr_bind_run; [reflexivity|]. apply arm_LEN_fi; [reflexivity|fi_state]. Qed.
  Hint Resolve arm_LEN__fi : fi.
  Lemma codelens_body_fi : forall w, FI w -> FIr (codelens_body w).
  Proof. ltac2:(KReplay.run1z (kr_t_InflateFrameIn ()) [] "#&$sp%1p%2p%3p%4p%5p%6p'2g001GS10g007DS11f0O1g008\S12g002XS13g0032S14g0097S15g00:OS16f1O1O1p,3TI0O3S17Q12Q13Q!sP$;_S18g00=1S19!sP'2I0O3!sL/>AS1:!s1%?OS1;Q!s|'O2p,2NI!sT$g00@dS1<g00A@g00A]g00B:S1=g00BXS1>g00C=S1?O1O1S1@Q!s@$CbS1AQ!s%,!sD&B!s,%CO1S1DO2S1EO1S1Fg00DGS1GQ!t|'S1HO2g00EZS1IQ1HQ1EO2!s$%S1Jg00F6S1Kg00MGS1Lg01khS1Mf2O1O2f0!uX%Q15Q16f3!vF1N!ux+Q18Q19f4!v<7Q!v7$Q!v2%4!v23Q1<Q1FQ!t~%!sD$S1OO2Q1IQ1O!ty0P!t<35!t<-S1Q!t?95!t?@!sD$S1R!t?&R!t?+S1SQ1KQ1LQ1Mf6!v%1!tK$7!tK0T!tK98!tK@!sD$S1U!tK&U!tK-V!sv99!sv0S1W!sy3!sG$S1X!sy&X!sy&S1Y!uD,:!uD1!t,-;!t,2Z!t,3<!t,%[!t,&[!t,+\g00IBS1]g00ZPS1^Q1Lg00[lQ1^Q1^f0i201spB0120O2S1_Q1^g00SmS1`!tN$Lg00bjS1ag00d=S1b!}v&eTS1cf0O1O2!sN+MgS1dQ1LO1g01mAS1eg0113S1ff0O1Q1=Q1>!s%-!|=$O1S1g!s,%hO2Q1`g00GOS1i!sy%jNS1jg00kbS1k!t=$1Q1iQ1`!u6$LQ!u#$!s5$!sW%1m^S1lg01o2S1m!tE%f!|A%!s^'!t$&nL!ua$20FS1nf0g01]fS1og01cES1pQ!sd'=!tw%!si$!vF%S1qO1S1rQ1ig00`[S1s!tJ%P6S1t!sL$000S1uO4!s1'v!s1$120!s9'O4!ua$21\S1wg022>S1x!vg$4O2S1yO1S1z!uW$LQ1dQ1zO1S1{g00];S1|Q!vp'!vQ%!uJ$zg022^S1}Q1pQ!vJ%Q1@O2!vO,iQ1zQ1jQ1k!#4-&~!vj-z!vj'LQ1{Q1|!uw&g00bLS20!t7014lS21g0242S2!t0's!sA%N@S23Q!u8$24!v'+25O4S26Q!yl&zg025VS27Q1@O1S28!s<$!tr/!s=$9!t#-26fS2:Q1yg027HS2;!vL%g027hS2<!s1%96S2=f2!z?$_3S2>Q1mf2!x503!v>$=!#7W,2?f1O2S2@O4O2!u$'O4i211b!w|$1O4n010!s#$20001!xv&2A!xP+2B!xH/!va+!{_,AQ!{M&2C!vi-Q!wu02?!wu5!wi+4Q1zQ27Q2?O1S2D!vO3!s=%E!vO+Q!vJ$Q!vE'Q20Q!uW3!uR%S2F!u<,G!z^0!tr71=Q1BO1S2H!tzGHO1S2I!tz4!s=$J!tz?!wj,A!#32-O1S2Kf1O2!u@9L!u@,M!u@,!x&-101!s41!t`$wQ1yQ!#4h%f0Q!}?'!s9/!#3v1L!sB'Q1eQ1pg02:JS2N!|?%2;^S2O!#5r&!#3P&!u+$!xh+LQ21Q!|I/Lg02=3S2PO2S2Q!u<'RO4S2S!s[+g02=SS2Tf1f2O2S2UQ1u!zZ20!zZ'VO4i221pi233leni244copyn200112!{,$20123124S2WQ2Qi252lcn10112500021!sN%S2X!sz$5S2Y!vk3i264here!sG$6S2Z!#5>&S2[f=g004dS2\f=O1f=g01;dS2]g01<>S2^Q1^!}^$=QS2!vt$!sO'O3O2S2`g01>dS2a!#9U$Q1aQ1b!sJ&O1S2bQ1c!s5-cO2S2dQ2Z!t7$VDQ2bQ2c!s3$A_S2e!#Ae/!sZ$!#Ae'2f!#@O2!sF&!#?&$2g!#>28=!#='02h!#='2!th&iO2S2jQ1IQ2iQ1EO2S2kO2S2lO2S2mO2S2nf9Q2eQ2gQ2mf5!s1$hQ2lf1!s1$jQ2kg01B:Q1@Q1DO2S2o!st$0Q1@O!tA$20!s?$!s<'EO2pB1!xz$1!y]$p!sK'@O2S2qg01BbS2rg01C>!s|%f1O3!z3%i272Ha!x4$7S2sQ2qQ2r!sf'!t$/!sF$tp-0Q14g01CbS2ug01DBS2v!xG$DnS2wQ!s3&ENQ14!#6f$xg01ElS2yQ14!sB$FJS2zg01FnS2{!s;'GYS2|!{]$ig01H8S2}g01HXS2~Q!sL&Q!sG'Q!sB$I<S30!sB;`S31!tw%JK!s-&n!s-%KQ!xB$@O2g01L4Q1CO1O3S32!s7%Rg01M9!sI$?O2S33O4g00alS34O7S35g01M\!tD7f3O6S36O7Q23Q1iO1Q35O8g01Nb!sU,}O2S37g01ODf0f2Q2]!{R$tO!z0%Lg01PVf0f2O2Q1tO3dg01QB!#5{$f1O3O4S38i284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x!#:d$;i2<4__p!s4%<S39!x@%!{3+f0O2f1O!s4'1!xp0;!s+$<S3:f0Q1I!{_&@!{_$3;!{T%3<Q3;f3O3i2=7__arith!tW$=S3=i2>6__sat5!s9$>i2?!s6%6!s6$?Q2jeQ2oQ2pQ2sQ!z,'Q2u!yn$Q!yv&Q2xQ!ye&Q2z!wS7Q!yL9Q36Q!yJ9Q!yE$Q33g01QaQ32O4Q!x`%>!x@/>O8Q37Q38!wB%!w6%!w,%!v}%!vu'?!vu+f1Q1If!|[%!}j$f1!|g3!vu+@f0!#3Y%3;O2S3A!vi&!v^'B!vT%!vJ'keO4!s$%Q12Q2fQ2nO2S3CeQ!s&'11f=O1eO4Q1K!t]$a!#6#&O3O2e!s9$0Q!#TT$!xq$7Q1J!#Ki&!#;<0ff3!#EY1L!#E4%3!xn%DQ1!#Hx;Q1l!#H0'ff5!#;q$!#GL8Q!#G/+!#B3&!tG3!#@2,3!#Fu>!#Q}$3EQ!#C5;3O1Q!#C$93!#C$83EQ!#AmA!s_$H!s_8!#@4J!#<h4!#U]+NQ!#T0%QQ!#Rz+!wq37!wq:7!#MhA!wn19!wnR7!wn=7!wn?!#T/$3F!wn=7!wn=7!wn:F!wnC7!wn:F!wn`!#WJ'TQ!#V<%WQ!#UL+!wn3;!wn:;!wnP=!wnR;!wn=;!wn?!#Vu$3G!wn=;!wn=;!wn:G!wnC;!wn:G!wn`!#Yt'ZQ1\!wT&>!v6&S3H!vQ'!w}2!#J:%!wp-!#;C%I!wsLB!wsR@!ws=@!ws&S3JO1S3K!wy6A!tm%L!wy-S3M!w|2@!w|&S3N!t4:!x#7L!x#C@!x#:L!x#>S3O!x&E?!x&&2a!wQ0!#U5$3P!wQLA!wQ:S3Qf>Q!#Jc1>!#Jc/3R!#Jc2>!#Jc-3S!#Jc8>!#Jc03T!#Jc2!sG$S3UO2S3VQ1IQ3!#bm$S3WO2S3XO2S3YO2S3Zf:Q2eQ3SQ3Yf6!s1$TQ3Xf2!s1$VQ3W!#A~-Q39Q!#C;0!y/&!#aq$Q3[f4!#?M+\!#?M/3V!#Bq/Q3?Q!#@7-[!se4]!se1W!#@4/!vW1g01YDS3^g01Z[S3_!uy&g01\2S3`g01\RS3a!v8-b!xX'2O2Q1oQ2>g01_PS3c!sK-d!sK,1O2S3e!#j+/!w<23eO1S3fO2!w5$f!#ib,O2S3geQ3ge!u&-5Q16g01`dS3hf>Q3eO2S3iO1S3j!y6,!y32Q!sG%k!#k[>3jO!#hq93kO1S3l!to&l!to0eQ11!t+$eQ1!~^$2_Q1iQ34Q3iO3O2S3meQ3m!sD'!|7+f>!uU%neQ3ne!sA$!#D6;!|YGD!|Y2f2O5!#@>=!syGH!sy36!sy'!#<I7!syGL!sy3:!sy'!#8T$]!sjFO!sj2S3of=!#Ws'Q2`!#4E,lQ1m!#W[+3pQ1ffN!zQ%qQ1vf=Q2e!#I-$!#UiC!}91=i2@!#MO$7!|u$@i2A!s6%!#KZ$A!#M_2Q!#JZ%@!sE'!#JZ+S3r!#JN&S3s!{P5S[S3tf=g02>j!uC&g02@@Q14Q2!up'O1Q3pg02AN!uZ'1!#`B$S3uO1S3v!|&>!sG$w!|&@v!|&<wO1S3x!|&&x!|&6u!|&7u!|&%yeQ3y!|&+lQ!wh+!#]+%3zeQ3z!|,E!x\%rQ1u!{^E!sR-!{7D!sR-!zh5!sC-=!uK$tf=Q1q!wW+O2S3{Q2]Q2^!#Qt$!uu,!sP$n!sP&Q1oQ1p!ur$!#oc-O2S3|O3O2!zb^B7!zR$11!z4$Bi2C!s7&2!s7$C!zd;B!sE'!zd/}!zd,~!zd2Q3|O1S40!y{>!sG$!#{\?40!y{;41O1S4!#Tl$Q42!y{6|!y{'L!w+$LQ1tQ!v\%S43eQ43!sD'1s!sD0!s=5{!s=$O9!xt9=O5O2ei2D3H1!#fy$Di2E2H9!s2$Ef1f0O2n20!#Af&12!s/&!sF%i2F2H8!s2$F!sR+1!sR8Fi2G2H7!s2$G!sRBGi2H3w'!#\B$Hi2I2a!s2%I!|H2!uI71O5!#X[&i2J2w'pB112Ji2K1a!s1$KeO7!sa3!#6=%!v+$!vJ0!#7e&3o!vJ+L2H6!t\$Li2M2H5!s2$M!vIBMi2N2H!#81$N!uuBNi2O2H3!s2$O!sRBOi2P3w'!s3%Pi2Q2a!s2%Q!vI;!#:/CC!#:s2!vp-!vj%!ve=PQ3Qf>!vG$Q2a!#KD5?!#KD%S4!#IX6?O!#P<73I!#P0<?!#P0<?!#K/9I!#K/B?!#K/9I!#P0KS45Q2Yf>Q44!ux'K!v+'{!#O[+!tB-AO!#S/=!$21$46!u}=A!u}=A!u}&S47O1S48!t-046!v'-S49!v-8A!v-&S4:O1S4;!sh4!v4+S4<!v7Af@O!#N&/zQ3KQ3Mf?g02B[S4=Q3Jf?!#MB2?!#MB/4>!#741!sF'!#MB$4?!#735!sk'!#MB+4@!#7:/!sl'S4AO2S4BQ1IQ4A!#MB$4CO2S4DO2S4!s5$Ff;Q2eQ4?Q4Ef7!s1$@Q4Df3!s1$BQ4C!#MB@!x=&G!#MB$4Gf5!#L[&!#LX/4B!#M?>4G!sb@C!#M</4>Q4FO2S4HeQ!s&'11f?O1eO3!#@>&}!wB$!#9{%!#@0;z!z[3D!uD%IQ2B!#@<>!s^4HO1O1Q2B!#@E>!s[4L!s['!#@N0!yd+!sL%O!ta%JQ2Bf=Q3rQ!#iE$!yL/3^Q!#P,$=O1Q3`Q!#O{$!#H#$4K!sk'!#O{'Q!#Ov$!sF&L!sF,1O2S4M!#>F/!#wq14MO1S4N!#>+%N!#Ov04OeQ4O!#Ov2Q3hf=Q4MO2S4PO1S4Q!#?p<!sG%R!#?p?Q!#?p;RO1S4S!tj&S!#?p44P!#Fm54P!#?p$TeQ4T!#Oq0OO1f=!uP%UeQ4U!y`E!$2Z&2A!yTE!sR-!yKD!sR-!#NT7!sC'!#N&01|Q3pQ20O2S4V!#7a7!$3L,Q!$3?1!$37,!$,j3<Q!#LM'A!{&%>!#O3%!s5%!$3$,S4W!$0;9!$2g2!#]P2z!$+E'25f>!s<'!wG$!x''g01fLS4Xf0g01g_S4YQ16!wb$2!xf%3i2R1w!t>$RS4Z!se2Q3t!s`$e6S4[Q2\f0O1g01i5S4\!se%!s`%!#8]&]!#^7$3RQ!#\PS\!#I1/!#[|3]!sE1!#[\+S4^!|]0!uX%>!uX&S4_!|Z1!#_A74_!|@/3X!}d'`eQ4`!}d44Xf>Q4_O2S4aO1S4b!}d>!sG$c!}d@b!}d<cO1S4d!}d&d!}d6a!}d7a!}d%eeQ4e!}F?!#R/-tf2Q!xO%2O1Q!xJ'O2S4f!}W9!sc16!sc&6!sc2g!}h9!sc1:!sc&:!sc2h!#8=+!#PP[S!#P?%!#~n$Si2T!s7&!#~o$T!#PP:S!sE'!#{j,!#PM&4i!y#33tf=!u;&=!u;+S4jO1S4k!y3>!sG$l!y3@k!y3<lO1S4m!y3&m!#9]1n!y6%!t/$o!y95j!w$%peQ4pei2U3H1!#3y$Ui2V3H1!~4%V!#LSAVi2W3H1!$E~$W!#L$AWi2X3H1!#O?$X!sSBXi2Y3w'!t$%Yi2Z2a!s2%Z!{62!yc41!wN&1!yc0!#L<4S4q!#L?&!#F['iQ4ZQ4]!#L?&!t'&1Q22!#cu%4reQ4r!#;&A!#8]$4f!tG$!#:|;!sL'6!sL'!#:v7!sL':!sL'!{u$4i!$&{-S4s!sU&2_!sU&!#\l$4teQ4te!sr3!sC&ueQ4u!$<8$U!x\I!xUI!xNI!xG%!xA;!t|-1!x,9!x&'!#D_,!#;Q-!x/&]!#=N_@!#=N0@!#=N2!$F`:4vf>g02D<S4wQ3b!#va$4xf>!#_3&4!#_3%4Q4xf>O3O2!#=g,!tjI?!tj1?!#?:4yQ1pQ2?Q4w!#Fj%!sJ&@!{z$!u--S4zf>Q!#<3$!#tE1!#G['>!#G[%!uC%!#GK+d!#Qz%O2S4{O!#p3=4{O1S4|!#4\%|!#4\1}eQ4}!#G;6>Q4{O2S4~O1S5!#`,=!sG%!#`,?5!#`,;51O1S5!#`,%5!#`,54~!#<U6~!|V$53eQ53!#G;-@!#33%54eQ54!#33G!xV=B!xV1B!zB4!xS2B!xS2!#44G!tM=F!tM1F!tMCF!tM3!#55F!tM=J!tM1J!tMCJ!tM3!#661!#6#1!tG=M!tG1M!tGCM!tG2S55!#6f%56eQ56!#7'0!sC,7eQ57!#7'>1!#7'G1!#7'G1!#7'Y!vE14W!us3!#~I$58!w?/!#7]M9Q4z!#7X%!#ea%z!#N0/4v!sD&n0112101!#\H$pB212!tx+LQ1{Q4V!#NlY4y!#N?J=O1!tv3!#Pj-!tv$!sa$D!s+$E!x=BE!s+$F!woBF!s+$G!sLBG!s+$H!s+$I!x=8!t{1!#feA!wi-!#YO%!uS,L!s+$M!uSBM!s+$N!u,BN!s+$O!sLBO!s+$P!s+$Q!uS;!#[X,C!zR%9Q2B!u_N!#bz%!#>|$3N!#fIIBO!#hF759!#hFBBO!#hF759!#hF=!$3;$!#UY-48Q49f@Q4=Q47f@!#dz2@O!#dz-5:!#<%1!sF'!#dz$5;!#<$5!sk'!#dz+5<Q12Q3AQ3<O2S5=O2S5>O2S5?f<Q2eQ5;Q5>f8!s1$<Q5=f4Q2e!sV%!#dX@!w}&@!#dX$5@f6!#ct73A!#dX>5@!sb@<!#dX/5:Q5?O2S5AeQ!s&'11f@O1eS5BO!#d[,47f@O!#d[RE!uG%CQ2G!#d[OI!s^%DQ2G!#d^OM!s^%EQ2G!#da@P!sO%FQ2G!#daJ!#dU$PO!#dU-!#dI$!s:%1O2S5G!#dI>5GO1S5H!#BH%H!#D405IeQ5I!#dI85GO2S5JO1S5K!#D4<!sG%L!#D4?K!#D4;LO1S5M!tj&M!#D445J!#D455J!#=_$NeQ5N!#dI0P!#dI'5OeQ5OeS5P!yQD!#:W$DQ2F!yEE!sR-!y9D!sR-!#dL4!sC-=Q4wQ4K!#sG$5Qf=!#Kz45Q!#@L$!#Kz,!$lv?!#>l+b!#5}$!#KD05Rf=Q3}!z>I!sf%!z:,!#6u$O2S5S!z6@SO1S5T!xJ&T!z62UeQ5U!z6:SO2S5VO1S5W!z6>!sG$X!z6@W!z6<XO1S5Y!tj&Y!z66V!z67V!z6%ZeQ5Z!z6-2?!z2'[eQ5[!#KDV!wx-58!wx-!#JiV0!#DZ2!#5f%\!s~/!#JBU!s~4!#6-%]!s~/!#IsO!sx4L!sx%^!sx-S5_!#I/&`eQ5`!#IL1!sC+aeQ5a!#YQ~!#YQf!uvC!$Pg$5!}j/!#ILNEQ5R!$0/0!#473!#GT~!#GTh!t{-!#DsL!#<B%!#GT~!#GTl4IQ2G!#J%N!#EC$O!$1h'!s<%;Q4<!#EY%:f@Q!#Ao1:!#AoO5CQ2M!#AcI5DQ2M!#AWI5EQ2M!#AK:5FQ2Mf=Q!#=9KIQ2L!#=9J!sR$!#=9I!sR$!#=9:!sC$!#=9'HO2S5c!#=97c!#=93!%%5B2K!#=9&HO!#=93d!#=9N!sf$!#=9,H!#=9&e!#=9?eO1S5!$Rd%5!$Rd15geQ5g!#=99eO2S5hO1S5i!#=9=!sG$j!#=9?i!#=9;jO1S5k!tj&k!#=95h!#=96h!#8\$leQ5l!#=9-H!#=9&meQ5m!#=9\K!#=9&!wx+!#=9\!sr%\!sr/!#=,[!sr%]!sr/!#<yU!sl%^!sl-S5n!#<P&oeQ5o!#<m1!sC+peQ5p!#<m~!#<m{!uj%!}:/!#<aNJQ5d!#<a<!#3B$!#<a~!#<am!t{$!#<aPM!#<a~!#<arM!#<aN!#<K$O!#d1A3O!$2<$!sJ?45f>!sJ$!t/$!#3z8L!%9W13Q2WQ2Q!%6g4!$xaA!sk07!sk<!$t^@!sk0;!sk<!$p[1!s\%!$Rl$X!uh%f>!s:$!%;q'!sC%W!$E5'!s=&!$_g,2VfCQ2\fCO1fC!#<Q&^!#<Q%^!s@+O3O2!%<D$Q2N!s<&O1Q2O!s2+O!%<D%!s7+f0!#8M$q!#b>,!$rC1!%<3,Q2Tf2f!t4$!%<'3fEO!$nH1!#{K'RfD!$7v+!$$e$D!#aQ2D!#aQ0r!#;{1!sF'!#aQ%s!#;z5!sk'!#aQ,t!#<%/!sl'S5uO2S5vQ1IQ5u!$GM$5wO2S5xO2S5yO2S5z!#cC$5sQ5y!#a~%tQ5x!#a~%vQ5w!#as@G!t7%{!#as%{f:!#a7/!$bY&5v!#as?{!sb@w!$9,+5|!#?v/!$9,$D!$9,&5}!#?s0!v]85}!#?Y-5x!#@}&~eQ5~!$9,6DQ5}O2S60O1S61!#@}<!sG%2!#@}>6!%VQ;62O1S6!z0$IQ63!#@}460!#@}560O3O2S64eQ6!#{<;!$8\6!$836!$7b,3~Q4neQ4oeQ!$3v%pB!#:];0!#:]G0!#:]G0!#:]=QQ!$2]=DO!$2]3D!xF$65eQ65!$fMAs!}}$P!#CQ>!sL-!#C'=!sL-!#B]03~!$2]/66!#5e&_!sU&!#A~$67eQ67e!sr3!sC&8eQ68!wQ~!wQN!#<[3!t|-!#AuA!$\z,!#68-!#R=/LQ2UQ1ufDg02EMf1f2fDQ!~[%5rQ5zO2S69eQ!s&'11fD!%:Q+iQ!%Lm$fDO3!#R`@!$e[+!xiG1t!xiG1t!xi2!xZ21t!x=':eQ6:e!sc3!sC&;eQ6;!xZ~!xZg1t!xZO!x?%!#B1-0!#Ae3!%5E/5q!#=&20!%E<$!#=&4CO1!$g<:2VfC!tC$i2[2z!uV%[i2\1z!s1$\!vu-12!t^$2112\12\!w}'W!#Ck%!sV$2!u|$3s!~,/Q!}m'!}X&i2]1o!#Ai$]01!#Ai&!uX+!#B?/>!#B?;=!tC,!#H%~!#H%Gz!xp5!u<02!u<<!#;8$!y7BzQ1LQ!$ee%!#HB@!y703H!y4,!#r^$>O1O!%;JL@O!%6UP!%8:&!#JF+!$#='!sA$!$j45P!$g5<>O!$g5;>!$$l83P!$$lB>!$$l83P!%;>_!zH%i2^2H!$IH$^i2_2H!$J5$_!zTB_i2`2H!s2%`!z4B`i2a1!#3}$a!sQB!%V}$J!s+$!%Km$!z_3!%An22O!%An82!yJP4!yJR2!yJ=2!yJ:D!yJ=2!yJ=2!yJ:D!yJC2!yJ:D!yJ`!~VH!uS$!%_y%!#Y:-!#7h1[!sD&!sB'M!zP+b2F!wN%bi2c2F!$Ra$c!#;pAai2d2F!{0%d!#;PAai2e2F!{P%e!sRC!s+$Ro").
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
  Proof. ltac2:(KReplay.run1z (kr_t_InflateFrameIn ()) [] "#&:up%1p%2p%3p%4p%5p%6p'2g0000g001GS10g007DS11f0O1g008\S12g002XS13g0032S14g0097S15g00:OS16f1O1O1p,3TI0O3S17Q12Q13Q!sP$;_S18g00=1S19!sP'2I0O3!sL/>AS1:!s1%?OS1;Q!s|'O2p,2NI!sT$g00@dS1<g00A@g00A]g00B:S1=g00BXS1>g00C=S1?O1O1S1@Q!s@$CbS1AQ!s%,!sD$O1S1BO1S1CO1S1DO2S1EO1S1Fg00DGS1GQ!t|'S1HO2g00EZS1IQ1HQ1EO2!s$%S1Jg00F6S1Kg00GOS1Lg02G1S1Mf3f!sI$f0!uZ%Q15Q16f3!vH1N!uz+Q18Q19f4!v>7Q!v9$Q!v4%4!v43Q1<Q1FQ!u$%!sD$S1OO2Q1IQ1O!t{0P!t<35!t<-S1Q!t?95!t?@!sD$S1R!t?&R!t?+S1SQ1KQ1LQ1Mf7f6!v'1!tM$7!tM0T!tM98!tM@!sD$S1U!tM&U!tM-V!sv99!sv0S1W!sy3!sG$S1X!sy&X!sy&S1Y!uF,;f:!uF1!t/-;!t/2Z!t/3<!t/%[!t/&[!t/+\g00IBS1]g00ZPS1^Q1Lg00[lQ1^Q1^f0i201spB0120O2S1_Q1^g00MGS1`g00MgS1aQ1L!}o$];S1bg02HES1c!~'&bLS1dO2g012HS1eg02IYS1f!sB$SmS1g!uT$Lg022^S1hQ1=Q1>!s%-!|e&iO1S1jO1S1kO1S1lO1S1m!sa$g!u|$Lg02JlS1n!s4$`Q!tc,O6S1og00fkS1pQ1bg00h]S1qQ1cf2O1Q1@O2Q1dO!s2$bf0!tP$A!s%1!t\+!s5+AQ1j!w:$!s$8S1rO2S1sO2Q!uW'!tc-!tS$2L<S1t!tP%!v>$0nLS1u!v|$2MQS1v!tY&BO1S1wO2!wI%S1xO1S1yg00`[S1z!wt%alS1{O2S1|n010!s#$20000!v?'!tO%!t'&NhS1}f0g02P?S1~!t$+20O1S21!sZ/g02QWS22!tu%!s>0RgS23!s4$eg02T;S24O1pB0000S25O4!s1'6!s1'!s9,7O4!w}/5VS28!ua$jO1S29O1S2:!x532UMS2;Q1bQ!x$%3O1!sY$?O1!x,&Q!xL&2UjS2<g02VJS2=g01cES2>g02WWS2?f0Q29O2S2@g01\2S2Af1!s8$!xn%D!xz+S2B!zt$4lS2Cg02XcS2DO1!u/+Q!u&&iO1S2EO1S2F!u&1!t^%!w-$ZDS2G!s{%HQ!st$[US2I!st&!vo%0jNS2JQ!sq%K!{@/Q!t$&!y_8Q1tf6!yZ&!xP%Q!yP$2>!uN+!}r&1S2LQ!y7;^!s/$_!s/$!t,,2;g01mAS2MQ1wQ2>f2!v[&NO2Q2MQ1tf0O1Q2NO2O2S2O!uR%]:S2P!uR02^XS2QfG!z>%_gS2Rf0Q2?!x0'Q2>f3!wL'!zM+SO2Q!z~7a=S2Tf0!ui$!sR'UO1S2V!za2bTS2Wg02coS2X!{#,!vr$!#3/%!t&+e!un$4!w{%Q1q!}3&>!s%1k!~C02Y!yD+g02eIS2Zg00]XS2[!w+1!tJ%23!{o'i214hold!u4$1S2\!|&,]!s1,^!s1,_O4!sx01!xB&!sG+`O4i222b4!s?$2!}&,!s]62!s<3i232b8!sB$3!sB01!sX&1!sv@0S2af=g004dS2bf=O1f=g01;dS2cg01<>S2dQ1^O1g01=QS2eQ1^Q!sO'O3O2S2f!w;$c!s<&!{5&S2g!w[$`!#;I&!zW+f0!ww$f!y{-Q!#8\0Q!#8W2Q1o!xJ+!t8&A!x3%h!#8P0!#7Z<Q1t!s]+!|~&y!|_5!#54/Q!#4w2Q!#4r,Q2bfB!tR%i!#4z22BO2Q2CQ!#3y1!#3i22H!sK$!#3P-Q!#3CPQ2bfE!uH,!#3%TO!tP$!~N/Q2QfHQ!}u$!zwCO!znX!zhWf!v{$f0g01A_S2j!#GG/>O!#GG-2k!#F12!sF&!#Db$2l!#Cj8!sK$!#Ba+2m!#Ba2!sG$S2nO2S2oQ1IQ2nQ1EO2S2pO2S2qO2S2rO2S2sf:Q2jQ2lQ2rf6!s1$mQ2qf2!s1$oQ2pg01B:Q1@Q1DO2S2tQ1IQ1d!{/&<!s1$D!#Cp%d!t2$pB1000!s+%S2u!sK'@O2S2vg01BbS2wg01C>!s|%f1O!#4\%i242Ha!v{$4S2xQ2vQ2w!sf'!t$/!sF$yp-0Q14g01CbS2zg01DBS2{!~Z$DnS2|Q!s3&ENQ14f1O2S2}g01ElS2~Q14!sB$FJS30g01FnS31!s;'GYS3!#8^$Lg01H8S33g01HXS34Q!sL&Q!sG'Q!sB$I<S35!sB;`S36!tw%JK!s-&n!s-%KQ!xB$@O2g01L4Q1CO1O3S37!s7%Rg01M9!sI$?O2S38O4Q1{O7S39g01M\!t?7f3O6S3:O7g01N@S3;!|J%39O8g01Nb!sZ,3O2S3<g01ODf0f2Q2cQ1`g01P6S3=O!z5%!s6$Vf0f2O2Q3=O3dg01QB!ta$df1O3O4S3>i254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x!|T%8i294__p!s4%9S3?!xE%!{8+f0O2f1!z'&Ff1!xu08!s+$9S3@f0!zA$!{d$!#6l$3A!yK$Q3Af4O3i2:7__arith!tT$:S3Bi2;6__sat5!s9$;i2<!s6%6!s6$<Q2oeQ2tQ2uQ2xQ!z/'Q2z!yp$Q!yx&Q2}Q!yg&Q30!wZ7Q!yN9Q3:Q!yL9Q!yG$Q38g01QaQ37!xg+CO7Q!xB+CO8Q3<Q3>!w?%!w3%!w&%!vz%!vr'D!vr+f1Q1If0!#NQ%Q1If1!|i3!vr+Ef0!#3[%3A!vf+!v['F!vQ%!vG'peO4!s$%Q12Q2kQ2sO2S3GeQ3GeS3H!#4v,5Q16g01S[S3If>g01e6S3JQ2bf>O1Q1fO2O2S3KO1S3L!#6%+!#5~1Q!sG%M!#VK>3L!#S_:3MO1S3N!#4e$3N!#VC,O2eQ11!t+$e!#>J%2e!w^${Q3KO!|B$OeQ3O!sD'1eQ1ff>!u'%PeQ3Peg01>dS3Q!x=&!#>lT@!z~%R!#>lQ@!#>lh2h!#>`~!#>`CD!#>`@2`!#=_|S3Sf>g02B[Q1lf>Q3HQ3GeQ11f>O1eO3!xa'h!sE$!yC&LQ10Q!#b-$!yz$7Q1J!sO'!xbNC!xb%T!xbRC!#FA+3U!#DSe!wD&!xn~!xnCG!uH-V!#DSkJ!#DS~!#DS>f2O5!#_/$NQ!#c#%QQ!#aq+!y8N!v7&!y5G3V!xyfH!xy~!xyIK!xy-W!xylN!xy~!xyA6!xy'TQ!#f<%WQ!#eL+!xyNK!xyNW!xyfL!xy~!xyIO!xy-X!xylR!xy~!xyA:!xy'ZQ1\Q1]!xjMN!#8w$Y!#8wQN!v_-Z!y%7S3[!y+RO!y+6S3\!y/~!y/6RO!#VOsU!y+YS3]!y/9S3^O4S3_!y5MS3`f=g01\RS3aQ19!#]@$S3bf=Q2cQ2d!#JP$2eQ14Q3b!#]q%3c!yE6M!#314bQ3bQ1r!#F1$d!v/$!#^68!#3U6X!#3U7!w,&!v`%!#l,/Q22Q!u:%!#NT%eO1Q!#kp4!z6OP!#4<6!um%2<Q2=Q2>Q2@Q2A!tG&!#Gu%f!#kB7!zi~!zi3S!ziuV!#4oZS3g!#4r8S3h!zfG!#]z&Q!#LU'3[Q!xtBf!xh8S3if>Q3Z!zF>!z/5!xB$2f0Q!#_D1?O!#_D-3j!#_D2!sF&!#_D$3k!#_D8!$%v$!#_D'3l!#_D2!#xv$3mO2S3nQ1IQ3m!#_D$3oO2S3pO2S3qO2S3rf;Q2jQ3kQ3qf7!s1$lQ3pf3!s1$nQ3o!#V]-Q3?Q!#Wo0!#f1$3s!#Wo%sf5!#T/+t!#T//3n!#WP/Q3DQ!#Tn-s!se4u!se1o!#Tn'S3vQ12Q3jQ3rO2S3weQ3weS3x!#Tq1Q3If?Q1vQ2bf?O1Q1w!#3W$yO1S3z!#Tg=!sG${!#Tg?z!#Tg;{O1S3|O!#Tg$|!#Tg5y!#Tg6y!#5v$}eQ3}!#Tg'uQ1xf?!u'%~eQ!s&$xQ3weQ1!{E$!sm3f?!sl$40eQ40!sl+z!sC11eQ41ei2=1bn0112=!#8#+212=!s\&3[f>O1!#PMF!#6P?!#PB$42!|f0!#K7D!sz@G!sz%3!sz1!#F8C!sz@K!sz%4!sz1!#A94!sk@!#A-$45!sk0S46f=!xQ$If=Q20Q!#r4&O2S47!#;r&L!#;r%L!sP+1}!sP&Q1~!xp$48O3O2!#4|+!tE+M!tE%9O1S4:Q26Q48!#3{2=!#3{/4;!#3{2=!#3{-4<!#3{8=!#3{04=!#3{2!#>A$4>O2S4?Q1IQ4>!#3{$4@O2S4AO2S4BO2S4Cf9Q2jQ4<Q4Bf5!s1$=Q4Af1!s1$?Q4@!#3{@!#;u$4D!t+&EQ4Df3!#3?'4Fi2>!#dT$7!s9$>i2?!s6%8!s6$?Q4?!#4:>4DO2S4G!s|2H!sr%!sh'@!#b,/4;Q4CO2S4IeQ4IeS4J!#4:4Q48!xD%Q48O1S4Kg02f\g02h3Q4KO1g02iHS4LQ14g02ihS4MQ49O1Q!s9$Q4MQ2AQ49!#>b$1Q2zQ14O1O3O3!#3d$S4NO1S4O!#5/<!sG%P!#5/>4O!#5/:4PO1S4Q!#5/$4Q!#5/44N!#5/54N!#3|$ReQ4R!sD+2Q49Q48!u+%SeQ4S!#3nJ3Q25!#3FJ!sR$!~vJ!sR$!~N1!|x,!sC$=!z[$;Q!z|S4Fi2@7!z=$1!#6b$@i2A!s7&2!s7$A!zO4!z+&@!sE'!z+4!xH-g01YDS4Tg01Z[S4U!}A&!#EK%dO2S4V!xa0!}p24VO1S4W!xG&W!xG0S4XeQ4Xe!{42g01`dS4Yf=Q4VO2S4ZO1S4[!z8>!sG$\!z8@[!z8<\O1S4]!to&]!to2^!z;%!t/$_!z>5Z!z>%`eQ4`!sD+3f=!#7#$aeQ4a!z:BeQ24!$D8+!z18!sI$!$AV'!z$8!sI$!$?Y'!yw$!yf]B!yU&!#p_$Bi2C!s7&!#pj$C!yf;B!sE'!yf-!#4a'bQ!#4a3f=Q!#o^$=O1Q24!w7%cO1S4d!xZ>!sG$e!xZ@d!xZ<eO1S4f!xZ&f!#3l5c!#3l6c!xT%geQ4ge!w90=!u'%heQ4hei2D3H1!#K1$Di2E3H13!s3$Ef1f0O2n20!#I;&12!s/&!sF%i2F3H1!$5x$F!sS+1!sS8Fi2G3H1!#K^$G!sSBGi2H3w'!t$%Hi2I2a!s2%I!zT2!uJ-1O2!#uf&i2J2w'pB112Ji2K1a!s1$KeO7!#598=O5O2ei2L3H1!tO%Li2M2H9!s2$M!u}BMi2N2H!#w[$N!uOBNi2O2H!#x5$O!sRBOi2P3w'!vP%Pi2Q2a!s2%Q!u{8!uI11O5!#xl/J!uy<!#AU%7!uz$O9!su41Q46!v@+R2H6!tR$Ri2S2H5!s2$S!v?BSi2T2H!yw%T!ukBTi2U2H!z>%U!sRBUi2V3w'!s3%Vi2W2a!s2%W!v?A!#F$9!#Nt$4i!#Fm0!vgM3[Q3if>!vH$!#aQ+!#Xd63\!#XF>!#Q]$4j!#XFB!#]08S4kf>g02D<S4l!sx&!$2u$4m!$B9$4nf>!#\}44nf>O3O2!#ZT+3Y!#a[24o!u-4?Q4n!s}$Q2AQ!t0+p!u,5S4q!#V%<!uI+!#Wk1!#V-'!#}++0!#57'g01fLS4rf0g01g_S4sQ16!$D\$D!vW$3i2X1w!v5$XS4t!se2Q3If0!#7p%0O1g01i5S4u!s`%!s[%!#Ks&vf?Q!#Se$!#8X'!t;%?!t;&S4w!#8I0!#WJ74w!#8/-3p!#=C&xeQ4x!#?42Q4rf?Q4wO2S4yO1S4!#TJ=!sG%!#TJ?4!#TJ;4{O1S4!#TJ%4!#TJ54!#TJ64!#TJ$4}eQ4}!#>j@!w7/2!w7&2O1Q!w2'O2S4~!#?+:!sc/6!sc&6!sc150!#?F:!sc/:!sc&:!sc21!#?`'!#Ke6!#>&/!s]%S52O1S53!wU=!sG%4!wU?53!wU;54O1S55!wU%55!#C^056!wX$!t/%7!w[45!uJ&8eQ58e!#7N$!#7HH!#7BH!#7<H!#75$!#7/<!w\/1!v}&1!w\0!#6m4S59eS5:!#:\5tQ4vf?!#6s%!t-%CQ2D!#[h%5;eQ5;!#75-FQ3^f?Q4lQ4jQ2EO2S5<f?!#5f45<!#[b$!#5H%5<Q!$Sf%5=!#4v@IO1Q!#e|2fA!#4v=Q4rf0Q!#4l,IO!#42,S5>Q4vf@!#Wd2@!#Wd/5?!zC2!sF'!#Wd$5@!zB6!sk'!#Wd+5AQ12Q4GQ4!v6$BO2S5CO2f<Q2jQ5@Q5Cf8!s1$AQ5Bf4Q2j!sS%!#W?@!#^,$5!#W?$Q5Df6!#V>&!s+$!#cR&4G!#V}>5D!sb@E!#d6+5EQ!#7O4@!vv&S5F!}n1!v885F!}T/5B!}4'GeQ5G!#7O6@Q5FO2S5HO1S5I!~x>!sG$J!~x@I!~x<JO1S5K!~x&K!#7O45H!#7O55H!~r%LeQ!s&$!|R6!yx&!|R3If@!um%MeQ5Me!#UQ,KQ3]f@Q!w0%!z924TQ!#St$!w9$AQ3f!|t$O2g01]fg01_3g01_P!zb+!sE%1O2S5N!v70!zL%!uu,NO1S5!$lp%5O!#5o1PeQ5P!wa5Yf@Q5NO2S5QO1S5R!wa>!sG$S!wa@R!wa<SO1S5T!tj&T!wa6Q!wa7Q!wa%UeQ5U!sD+JQ2E!w@'VeQ5V!#[LD!#txJUO!#txsX!#txP!$5mI!uBFY!uBu\!uBR!$26H!uBF]!uBu`!uBR!$-W9!u3F`!u3uc!u3QS5Wf=Q4lQ3b!#=h%X!$&O65X!$&O$!#<s,!uE6_!uE+S5Y!$ie0Q4lQ4m!t1$!#LV$5Z!$iq+!$0g45[!usB;Q!$il&Q5<!sx&\O!$im-5\O2!#OX%!vB3bQ1^Q!$i[4!u}$f!tr/]O!$kg+!vrES5^f=Q5Y!#@r<!v1-5]!uv>!$#Q'2j!$P#$!$\aC!#>=0B!#mq/!$TA1Q!$Q?%!sE+!$Q?,!$Q4&5_!#8]23If>!#{A%>O1Q5Z!#6d$`O1S5a!#8i=!sG$b!#8i?a!#8i;bO1S5c!#8i%c!#8i5`!#8i6`!#8i$deQ5d!#`J'!w@-\!w@'!$Q:%5eeQ!s&$_!$L&-!s}2!#U8$S5feQ5f!s|+z!sC1geQ5ge!#{L=5[!#gO$!#:6D!{^E4lQ4i!zl/h!{f1h!{f<e!{f=42!sx,!{cH!#:4D!u@H!#Yc$F!#@c'!uI&i!uI1i!uI<i!uI>3!uIS!#:;C!uINJ!uI3j!uI1j!uI<m!uI>4!uIS!#:B4!ywI9!u1/k!u11k!u1<p!u1>5!u1/S5l!$xt'5mO2S5n!u:<S5of=!#VN%f=Q2f!w79L!w73p!u+'!$%`'Q5p!tK%!#_=A!uM3q!#9-=!tJ$O!tJ1!waB!$8_4!#R8>P!sv$!#R8'rQ4vf>!#8o`!#x\&!#8o9!sE+!$c00!#P,1>!tk&S5s!#8U0!$q@75s!#8;-2q!vC%S5teQ5t!#P,6>Q5sO2S5uO1S5v!#9_=!sG$w!#9_?v!#9_;wO1S5x!#9_%x!#9_5u!#9_6u!#8D$yeQ5y!#7x:!#`,6!#_\6!#_3-bQ56eQ57eQ!#\}-D!s+$!#s_C!s+$!#sXC!s+$!#sQC!s+$H!s+$IQ59!#l#5!zF&!#R^2P!#<I&zeQ5z!#R^,!~>$f>g01RHS5{fpO1!#Ae=!#h@22R!#h@%!}7;P!}75!|C,!sv/f0!|Y,!$A_=3jQ!$?xSt!|K0!$?L3u!sE1!$?++Q!$>v&5}Q!#B[4?!us&?O1Q5l!v{%~O1S60!{z>!sG$!%D+?60!{z;61O1S6!$oX$Q62!{z6~!{z7~!{z$63eQ63eQ5}!$>\/!$>G%!#AW=!#:%,!y4'!xs=!u~%!xM+!x74!$>o&!tq%QfpQ5m!#C1%64eQ64!#BeD!#8I$VQ2^!$2CJ!sR$!$2CI!sR$!$=k:!sC$!$=@,UQ!$=@,65!$=@<2T!#k<&1d!y?$66!#Nz02WQ2XO1Q2]Q66!#9t8!w0$!$>1$!|}$X!w0/S67!sV3!#sQ$2k4S68!#:Q'!s[0!#M:%69Q66Q!$+J6Q66!$:,%66!sd+S6:O1S6;!{K=!sG%<!{K@;!{K<<O1S6=!{K&=!{K56:!{K66:!yZ%>eQ6>!yZA!v?/2Q!v:%2!v:-!yh=!s`/6!s`&6!s`4!#qq?4rf:!s`&:!s`4!$2PaY!$2?%9!}u$Yi2Z!s7%20!s7$Z!$2P:Y!sE'!$2P+S6!#d5-5!u$&=!u$&S6@!xk1!$D=76@!xQ/4A!x1%S6AeQ6A!#?>6=Q6@O2S6BO1S6C!yu>!sG$D!yu@C!yu<DO1S6E!yu&E!yu6B!yu7B!yu%FeQ6Fei2[3H1!$/I$[i2\3H1!$/&$\!#>HA\i2]3H1!$,J$]!#>%A]i2^3H1!$,k$^!sSB^i2_3w'!~7%_i2`2a!s2%`!{r2!zM41!xK&1!zM0!$+QG67Q69Q66!#?Q/WQ2XQ66!xZ%GeQ6G!#7yD!$g\&2\!$soL2\!$nHL2\!$hy=2\f=Q3bf=Q3c!#6x,!%Ev2Q3bQ!%EV,Q2ZQ!%EL2S6HO1S6I!u~$!%7t%f=Q6?!$</&!{[3!#}$16H!vT%JO1S6K!{g>!sG$L!{g@K!{g<LO1S6M!{g&M!{g6J!{g7J!{g%NeQ6N!#Yb'eQ6H!$<+%6OeQ6O!#6xA3f2!#CO%!#6^83f6!sF'!#6D73f:!sF'!#6&aa!#5q%!#v}$ai2b!s7&4!s7$b!#6&:a!sE'!$AT-!$F~%4^eQ4_!$Ds$!s&$!$Dh$i2c3H2!#Q+$ci2d3H2!#SE$d!#34Adi2e3H2!s3%e!~_Bei2f3H1!$=:$f!sSBfi2g3w'!#h?$gi2h2a!s2%h!x-2!w='!#|F$!~rH!{d2O!$<63!}-/!sD$!tH$[!s+$!#6?C!s+$!#68C!s+$!#61C!s+$_!s+$!#5|7!t{2!$;AL!#CS-5O!$?/9!#Dz$!uw,!#PZ81!#PZG1!#PZG1!#PZ?!uw:!t{-!uwM!#Pa%!uS$!#Jx%1!#JxAq!#Z}7o!#Z}6!#]|$!u,$!#Zd9!#fO$!w;0!#_B&5o!w;/L!s+$M!w;BM!s+$N!vmBN!s+$O!sLBO!s+$P!s+$!$F8;!#cSHe!#_9,6P!#a?/6PO!#a?:d!vq8hO!#c:G!xqN[Q5^!~]<2FQ5W!wO/!$7?8!v[3!$7?8!sL3!$7?8!sL3!$7?C1!#{9MT!#y+tW!#{9Q!#4MM!$-o$!}TO=!$7r'!sl/!vCRQ!vCuT!$y0[6Q!#fx6!zi93^!$<A%!vLI4!#4z$!$|{K!tY3!tz'S6R!tr2>!tr;:Q4k!#6nO3d!wrAM!wr,!%%`T4jO!%%TV!$Mf5@Q!$MS6!v}+!v?3!vX$!$}|4=!vU:1nQ3`!$T{'i2H!#5X$ii2j2H!ss%j!#4@Aji2k2H!s2%k!#3xAki2l1!#<]$l!sQBl!s+$J!s+$!u&%!#@&=1!%6&;2i!%5vQB!xeA!%5pJ3T!%;m~!%;mCF!#3otI!%;j~!%;j?!#7~L1mQ3S!~dP2g!%lEf?!w5%!z#P?!z#jR!z#~!z#<3U!ynlF!%k}~!%k}W!#Gb=2a!#6'%!sB'Mf>!#UU$ei2m2F!ts%mi2n2F!#\l$n!#O6Ali2o2F!#6u$o!#NnAli2p2F!u5%p!sRC!s+$Xi2q2iv!s2$qo").
Qed.
  Hint Resolve arm_HEAD_fi : fi.
  Lemma arm_CHECK_fi : forall w, FI w -> FIr (arm_CHECK w).
  Proof. ltac2:(KReplay.run1z (kr_t_InflateFrameIn ()) [] "#%1[p%1p%2p%3p%4p%5p%6p'2g001GS10g007DS11f0O1g008\S12g002XS13g0032S14g0097S15g00:OS16f1O1O1p,3TI0O3S17Q12Q13Q!sP$;_S18g00=1S19!sP'2I0O3!sL/>AS1:!s1%?OS1;Q!s|'O2p,2NI!sT$g00@dS1<g00A@g00A]g00B:S1=g00BXS1>g00C=S1?O1O1S1@Q!s@$CbS1AQ!s%,!sD$!sH%BO1S1CO2S1DO1S1Eg00DGS1FQ!ty'S1GO2g00EZS1HQ1GQ1DO2!s$%S1Ig00F6S1Jg00GOS1Kg02lLS1Lf2O1O2f0!uU%Q15Q16f3!vC1M!uu+Q18Q19f4!v97Q!v4$Q!v/%4!v/3Q1<Q1EQ!t~%!sD$S1NO2Q1HQ1N!ty0O!t<35!t<-S1P!t?95!t?@!sD$S1Q!t?&Q!t?+S1RQ1JQ1KQ1Lf6!v%1!tK$7!tK0S!tK98!tK@!sD$S1T!tK&T!tK-U!sv99!sv0S1V!sy3!sG$S1W!sy&W!sy&S1X!uD,:!uD1!t,-;!t,2Y!t,3<!t,%Z!t,&Z!t,+[g00IBS1\g00ZPS1]Q1Kg00[lQ1]Q1]f0i201spB0120O2S1^Q1]g00SmS1_g00MGS1`!tm$`g00MgS1aQ1`!}t$fkS1bg00];S1cg02HES1d!~8&bLS1eO2O1Q1_!sd'22^S1fQ1=Q1>!s%1!|`&gO!|I+hO1S1i!s`$_g00JdS1j!tQ%L8Q1jQ1jf0i211r!u/$1O2S1k!s>$!t<,maS1lQ1jg02o0S1mf0g01]fS1ng01_3S1og030FS1pf1!u&$RYS1q!}O$!|o$!t$&1!tS%!s}'31YS1rg032hS1sg034<S1tf0g02VJS1ug01cES1vg035XS1wf0O1Q1nQ1oQ1pf!v/$q!}w%!s&'i221c!t;$2!t;30nLS1x!wW$371S1yf0Q1uQ!t+$8HS1z!t+13!t+%3!t+/!xG&!t#+]Q1`Q!xS$!t6+!s%$aQ1K!u|$O6S1{Q1bQ1cg00h]S1|Q!xE%!x$$gO1S1}O2Q!xM%S1~!sR%!tT,4!tT%4!tP%!sN&O2!x7$1DnS20Q14!t_&0g01=QS21Q!s<&g039]S22Q14g03:mS23Q16f0!y+$24Q!w{$<CS25Q19!s='6!tK,5!tK%5!tK%S27O2Q27O4f0O3i231w!v-$3!t=,2bTS28g03=VS29f1g02h3S2:f1O1f0O3O1i245byte!|2%4S2;O4g00`[S2<!|Z%alS2=O2S2>n010!s#$20000!x;/Q!zJ$Q1mf0Q1q!u0$!yx&S2?O1S2@!sT'4!z}%JlS2A!s4$!w|2!ws%`O1Q1{Q!wE,`!sR$!w}%3?4S2B!wz%!wm%2Cf1g03@IS2Df1O1!tw22:!t`%!wo&!z>'14lS2Eg03A]S2F!wz%2<!tn%=3S2G!u:$000S2HO4S2I!}6/RgS2J!sX-1P6S2KO2S2L!s['MO4S2N!tZ1!zo&4i254hold!s6$5S2OO4!s]'P!s1,Q!s1$!sW$!s9%!s-8!w+$R!s\,SO4S2TQ2L!tI-100!{r1f0!uD'Kg012HS2Ug03C<S2V!v$$g03DOS2W!t6'S2XQ2>i262okn01126!uI'S2Y!tS$6S2Z!t~'S2[f=g004dS2\f=O1f=g01;dS2]g01<>S2^Q1]O1Q21Q1]Q!sJ'O3O2g01>dS2_Q!#7?&!y#,!xy%d!sU&!xm-`Q!uf6S2aQ2Zf=Q2`!uq'J!uz-`!uz$!s^6f?!#:F%2!{C+iQ2Sf>g02B[Q1hf>g01A_S2b!#@2/>O!#@2-2c!#>t2>!#=O-2d!#<W8>!#;P02e!#;P2!sG$S2fO2S2gQ1HQ2fQ1DO2S2hO2S2iO2S2jO2S2kf:Q2bQ2dQ2jf6!s1$eQ2if2!s1$gQ2hg01B:Q1@Q1CO2S2lQ1HQ1eQ1@O!tA%e!s?$!s<'DO2pB1!{%$1!xd$m!sK'@O2S2ng01BbS2og01C>!s|%f1O3!yV%i272Ha!y2$7S2pQ2nQ2o!sf'!t$/!sF$qp-0Q14g01CbS2rg01DBS2sO1Q20Q2sO1g01ENQ14f1O2S2tg01ElS2u!#5K%1FJS2vg01FnS2w!s;'GYS2x!{W+H8S2yg01HXS2zQ!sL&Q!sG'Q!sB$I<S2{!sB;`S2|!tr%JK!s-&n!s-%KQ!x=$@!{1$L4Q1BO1O3S2}!s7%Rg01M9!sI$?O2S2~O4Q2=O7S30g01M\!t?7f3O6S31O7g01N@S32!}y$Q30O8g01Nb!sZ,yO2S33g01ODf0f2Q2]Q1`Q2KO!z'%`g01PVf0f2O2Q2KO3dg01QB!t\$ef1O3O4S34i284__ffpB2128i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!xM$;i2<4__p!s4%<S35!x;%!{-+f0O2f1!yy&Ef1!xk0;!s+$<S36f0!z7$!{Z$A!{Z$37!yA$Q37f4O3i2=7__arith!tT$=S38i2>6__sat5!s9$>i2?!s6%6!s6$?Q2geQ2lQ2mQ2pQ!y}'Q2rQ!ys/Q2tQ!yb&Q2v!wU7Q!yI9Q31Q!yG9Q!yB$Q2~g01QaQ2}!xb+9O7Q!x=+9O8Q33Q34!w?%!w3%!w&%!vz%!vr':!vr+f1Q1Hf0!#G6%Q1Hf1!|_3!vr+;f0!#3Q%37!vf+!v['<!vQ%!vG'heO4!s$%S3=Q12Q2cQ2kO2S3>eQ!s&'11f>O1eS3?O3!#I]&fQ1hf>O2O2e!s6$0Q!#Rn$!xn$7Q1I!#7+&_Q1j!s/$kQ2Rf2O5!#J:$MQ!#N-%PQ!#Lx%!sR46!sR'SQ!#Kv%VQ!#K-%!sR4:!sR'YQ1[Q1\!sC0=Q19!#9o$Q2]Q2^Q1j!#:1%j!s@+O3O2!s^$!#@u3!#Bs%!#7;'Q1q!#7G+3@O2O1S3A!#A>'3BO1S3CQ1!#Al-rQ1sQ1t!#Fw&Q!#Gx1Q19f?!t&-!#Jh$3D!t&%E!#G&,!#H'1Q1xQ1]Q!#Gy+Q!#Gt1Q19f@!t$-!s2$!s}%F!#H%V!#C40!t3-A!t3-A!t3,G!#G`-Q!#G[/Q!#GV+Q22!|F$4Q1oQ!#G/,Q19fB!t#-B!t#,HO2Q3H!#G9$!u9$3Q2;O4Q!#F</100Q!#B;DS3If=Q2=g01`dS3Jf=Q3B!y/&O1O2S3K!yN'K!yN&KQ2=Q!sP$1m!sP&!u'0=!u'-!s2$S3L!u-%MO2O2S3N!z-2!y7:3A!xj/S3OO1S3P!xpH!yM0!xNY3F!x+X3GO2Q3G!wb`S3QQ3N!w[%fLS3RQ3NQ3OQ16Q3NO1S3S!w`%T!w`9!sU$1tQ3S!vn+Q3SO1Q!wF$1!wJ%U!wJ2!vg;!wJ/0S3VO1S3W!vmWE!vmYFO2Q3F!vm/S3X!vpLS3YQ3U!vh%S[S3ZQ3UQ3VQ2\Q3UO1S3[!vh%\!vh9!sU$1yQ3[!v4+Q3[!vh2]!vh+!v,OA!v,YEO2Q3E!v,1^!v,DS3_Q3]!ul$]O1S3`!s4$!uh%!#Kg+!s=$!uC$2!u4:!#5O$|Q1dQ3`O1Q!#VD,!uN'M!uN+S3a!uQPAO2Q3A!|G1!sQ'8Q29!u5$Z!{E$Jf>!#4&%>!zb&S3bO2S3cQ1t!|5$cO1S3d!{f-d!{3-O2S3eQ1y!sx$eO1S3f!xN-f!sP2gO1S3hQ2:Q3h!#VO&!tn$4!w;6S3iQ2QQ3]Q3a!v_'J!vk'!#QK-!v5-3X!u_>@!u_&@O1!{s$O2S3j!u\'jO1S3k!u\-k!sL'!u2&l!u\'lO1S3m!u\-m!sP0O1S3n!uY$n!uYD!tj,?!tj&?!#6p&2S3o!tj'oO1S3p!tj-p!#7>,O2S3q!tj'qO1S3r!tj-r!sP2sO!#Qb'!vU/^!vU6sO1S3t!u@$t!u@1S3uQ3gQ!#Co$!#R1+t!#QG%!tw,!#QW&!xs+S3v!#RR+!#RO/3b!#kW>3vO!#hm93bO1S3w!#Q-$3w!#kO,O2S3xeQ3xe!tu16Q!zF%y!tX:19!sG&z!t`@y!t`<zO1S3{!t`&{!t`0eQ11!t+$eS3|Q1J!w=,!~'43!t1$!~0$5!sz$!~5,Q3gO3O2S3}eQ3}e!x8,!#Gc8K!{r6B!z-&BO1Q3H!vK%~!z-'~O1S4!#?$+Q40!sL'!y\%41!z-&41O1S42!z-,42!sP0O1S43Q2:Q43O1f3O3f!u|$!#I-8!tu7F!tu&FO!#AN0F!#AN,F!#CS'44!tm%!zJ&Q45O1S46!u?-6O1Q!sL$!u?&7!u?'7O1S48!u?-8!sP0O1S49!u?$9O1f7O3f6!u?'!#Js4!u?7J!u?&J!u?2J!u?-J!u?,:!tm%;!u?';O1S4<!u?-<O1Q!sL$!u?&=!u?'=O1S4>!u?->!sP0O1S4?!u?$?O1f;O3f:!u?'YQ1[!#:M&!#9W&!#=S&f0g02NhS4@Q2\!yx$!uV2N!uV&N!uV2N!uV-N!uV,A!u+%B!uV'BO1S4C!uV-CO1Q4!#90+4D!uV'DO1S4E!uV-E!sP0O1S4F!uV$FO1f?O3!s;$!#=v&4G!uQ4R!uQ$k4S4H!#jy%!uQ3O!uQ&O!uQ2O!uQ-O!uQ,I!u#%J!uQ'JO1S4K!uQ-KO1Q!sL$!uQ&L!uQ'LO1S4M!uQ-M!sP0O1S4N!uQ$NO1f@!uQ1!#C&%4Of=Q!#bF1=O!#bF-4P!#5C1!sF'!#bF$4Q!#5B5!sk'!#bF+4R!#5I/!#Kd'4SO2S4TQ1HQ4S!#bF$4UO2S4VO2S4WO2S4Xf9Q2bQ4QQ4Wf5!s1$RQ4Vf1!s1$TQ4U!#Yi-Q35Q!#Z{0@!t7%Y!#Z{$4Yf3!#W;'4Zi2@!#Z`$7!s9$@i2A!s6%!#Xk$AQ4T!#Zp/Q3:Q!#X6,4Y!sy4[!so%!se'U!#X6'Q12Q4PQ4XO2S4\eQ4\eS4]!#9a3Zf=Q!|D%=!yq5M!yq&M!yq2M!yq-M!yq,^!yG%_!yq'_O1S4`!yq-`O1Q!sL$!yq&a!yq'aO1S4b!yq-b!sP0O1S4c!yq$cO1f>O3S4d!sh%eO1S4f!#;p<!sG%g!#;p>4fO!#;p94gO1S4h!#;p$4h!#;p44eO1e!#6R&!}i'4eO3O2S4ieQ4i!#[{>K!~E02Q!~@%2!wM5Q!wM&Q!wM2Q!wM-Q!wM,j!v9%k!wM'kO1S4l!wM-lO1Q!sL$!wM&m!wM'mO1S4n!wM-n!sP0O1S4o!wM$oO1fB!~@'!#;w=!uV-6!uV&6!uV5U!uV&U!uV2U!uV-U!uV,p!u+%q!uV'qO1S4r!uV-rO1Q!sL$!uV&s!uV'sO1S4t!uV-t!sP0O1S4u!uV$uO1fF!uV1!#<67!uV-:!uV&:!uV5Y!uV&Y!uV2Y!uV-Y!uV,v!u+%w!uV'wO1S4x!uV-xO1Q!sL$!uV&y!uV'yO1S4z!uV-z!sP0O1S4{!uV${O1fJ!uV1!#<M$b!#3:$!#5ZP4Zi2B7__sat11pB212Bi2C!s7&2!s7$C!#503!#4h%B!sE'!#4h+S4|!#4U/!vv%!#4M%!u`$f\O!#I<'z!s6&!vz2\!vz-\!vz,}!v&%S4~!u~$~O1fM!}e$50!#3K0!#9_750!#31-4V!~i%S51eQ51!#I=4Rf=!u31!y'/\!y'&\O1Q!te$2S52!xa&52O1S53!xa,53!sL'!xa%54!xa&54O1S55!v',55!sP0O1S56Q2:Q56!ua'O2S57O1S58!#65<!sG%9!#65>58!#65:59O1S5:!#65$5:!#65457!#65557!wN%;eQ5;ei2D3H1!$#E$Di2E2H9!s2$Ef1f0O2n20!#Q_$1012!#Qh%!sF%i2F2H8!s2$F!sR+1!sR8Fi2G2H7!s2$G!sRBGi2H3w'!#Po$Hi2I2a!s2%I!#8/1!~v41!xq&1!xq5P!xq&P!zz2P!zz-P!zz+5<!x&%=!y;'=O1S5>!y;->O1Q!sL$!y;&?!y;'?O1S5@!y;-@!sP0O1S5A!y;$AO1fA!~v,!#q+$i2J2w'pB112Ji2K1a!s1$KeO7!#X?&!#Hc&4GQ4Of=O5!xW$!#K1&4df=!t_%BeQ5Bei2L2H6!v\$Li2M2H5!s2$M!xIBMi2N2H!#]}$N!wuBNi2O2H!#ER$O!sRBOi2P3w'!s3%Pi2Q2a!s2%Q!#Qo6!#MV9A!x9&AO1Q3G!ud%C!wo'CO1S5D!wo-D!sL'!wo&E!wo'EO1S5F!wo-F!sP0O1S5G!wo$GO1f2O3f!s=$!#us,J!wb6!#Y?03uQ3g!wh%!#U9$!zn0!#Tg$5HeQ5H!x1+<!sD2IeQ5Iei2R1bn0112R0102010!#8J$!#>;&3iQ3]O1!#v7FKQ1`Q2@Q2P!#v7D!sR-!#v7C!sR-!#v74!sC-=!#oM'2?Q!#ow,5J!#owF3L!x4%KO!#gD&4!t%$AQ2OQ5Kg01\RS5LQ19Q5KO1O1S5MQ5!#pz'!#YU%14Q!s=$O!#h16!$8T>2CQ!t'%!#dZ2@O2S5NO2S5OO1S5PO1S5QQ2DQ5Q!$8a@2IQ!$7N8S5R!u/$\!u?$S5S!u=-!#h'+!s=$!u=%!#go05SO!#go61!$:k+Q2B!sL&!sG%5M!t~$M!t~6!sN$!#=d%5T!#eW,!$5$2!uC5!#cW3!#:?$!$5<12EQ2FO1Q2HQ5O!#Vw9Rf0g01g_S5U!#TL'F!#6<$!vP$3S5VQ!#WT71e6S5W!#WT%g01i5S5X!s`/!#S8%5Y!tL$b!$$?$!$4rC!#PK08!#P'/!$+\1Q!$%Z%!sE+!$%Z,5Z!#@[/!uT%>!uT&S5[!#>x95N!#>p?[!#>p;NO1S5\!#>p%\!#dS05]eQ5]!#B<5Q5O!th%Q5O!w?+S5^O1S5_!#@j=!sG$`!tx@_!tx<`O1S5a!tx&a!#@j5^!#@j6^!#67$beQ5b!#OyJZf2Q!y8%!{p$!y3&!#N'FZf6!s`&6!s`4!#L5@Zf:!s`&:!s`4YQ1[Q4|Q!#VK&5c!wY4Zf=!se&=!se+S5dO1S5e!wW>!sG$f!wW@e!wW<fO1S5g!wW&g!wW6d!wW7d!wW%heQ5he!}#$D!s+$!#E620!#E62!s+$!#E02!sL3F!s+$G!sLBG!s+$H!s+$!#DuAZf1!vw&1!w^0!#>8A!#4`$5VQ5YQ5O!#Bu/EQ2FQ5O!wh%ieQ5!#WQ?`!$IM$Q2Gf!zB>!sL-6!z-=!sL-:!yr05c!yr$11f=O1eS5j!sU'1!sU&=!w{%keQ5ke!sr3!sC&leQ5l!x@~!x@_!t|-1!x+A!#@M-!#9}-!x1%!#:A+JQ2MQ5OQ!#7V$!$H20g01YDS5mg01Z[S5nQ5NQ1e!#<k%S5o!|~0!$H#15oO1S5p!|d&p!#771qeQ5q!#774J!tX$mQ5nQ5P!t9,O2S5rO1S5s!~a>!sG$t!~a@s!~a<tO1S5u!t{&u!~a6r!~a7r!yG%veQ5v!sD+JQ5O!#?9$weQ5w!{zHK!{zHK!{zHK!{z3!{k2K!{N'xeQ5x!{k2!sC+yeQ5y!{k~!{khK!{kO!{O&!{f$!#K:%0!#K:3!#D$-Q5T!#D%75KO1O2eO9!t1-!#H8&5RQ5K!t1$!sE0!#ID-J!sE5!#Jf-!sD$!up$L!s+$!#R2C!s+$!#R+C!s+$!#Q~C!s+$P!s+$Q!w>7!t{21O5!wDJ!$-g&!ur5!vX'3_Q3\!v9:3WQ3YQ3T!sE;PQ3QQ3K!sE;CQ3I!vw&!sD0!$F6-!sD$i2S2H!$9t$Si2T2H!#Z?$T!wIBTi2U2H!s2%U!w%BUi2V1!{@%V!sQBV!s+$J!s+$K!wT;!u:-!wTM!$Yt%!#8Y$3?!|c'!~~'>!~a%zeQ5z!~~4!sC&{eQ5{e!#Tj;`Q2af=!#Ti%`!#F&<1!$4W+3Q2X!$2]$!$^H,!$ti+!#F-6!sd-7!sd8!$rL'!#F26!sd-;!sd8!$pl'!#UG$!$6[&2Yf>!s@$>!#O9+2UQ!$`t%Q!$`o&!#zE$!#j&W!vg$!$PG&!#il9!sE+!#wV,!#G~'|!#<H3!#G~02V!#<C$}O1S5~!#<C=}O1S60!#<C?~!#<C:60O1S61!#<C$61!#<C5}!#<C6}!yw$62eQ6!#EB+UQ2V!#a9%63eQ63!#LqAW!yOA2W!y1A2W!xk1g03Eef=Q4]!#E6-O2!sU,!{R%!}b$!#7^80!#7^G0!#7^G0!#7^=!#305!to$!$$k$!#IcF!{28!#32$5|!uv/!x%2!#>y%64eQ64!#a02!sC'5eQ65!#<n1!}F5>!}F8!w&-S!s+$T!w&BT!s+$U!v\BU!s+$V!sLB!#741`!w&4!u5-2!u58!wHH`!vM$!$k,$!#:P-!$Lq'KQ1^Q2[!#jA01L!v;&i2W2F!#iW$Wi2X2F!#[Q$X!vGBVi2Y2F!#;@$Y!v#Ci2Z2F!#;`$Z!vSH3o").
Qed.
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
