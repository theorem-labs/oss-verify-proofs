(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.Z2BTCallS — IH3 (d), form (C) at one inflate call (       ,           , DRAFT r0):
    [bt_stop_decr_s : Z2BTStmtS.BT_STOP_DECR_S], for every variant whose flush exits are on. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inftrees
  ubsan_halts.ZlibSpec.zmodel.InflateFast ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.Inflate
  ubsan_halts.ZlibSpec.zmodel.InflateInv ubsan_halts.ZlibSpec.zmodel.InflateInvW Core.ZlibSpec.zmodel.InflateInvKit
  Core.ZlibSpec.zmodel.InflateInvLoop Core.ZlibSpec.zmodel.InflateInvApi Core.ZlibSpec.zmodel.InflateInvCall
  ubsan_halts.ZlibSpec.zmodel.HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.Z2Leave Core.ZL2.Z2LeaveL
  Core.ZL2.Z2LeaveC Core.ZL2.Z2BTStmt Core.ZL2.Z2BTStmtS Core.ZL2.Z2BTSite Core.ZL2.Z2BTCall Core.ZL2.Z2BTSiteS
  Core.ZL2.Z2Stall Core.ZL2.Z2StallA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.NumLia.
Import ListNotations.
Local Open Scope Z_scope.

(** A leave that is not Z_MEM_ERROR keeps SCN: the window update and the totals touch no field SCN reads. *)
(** What no setter of the window update and of the totals touches, holds after the leave. *)
Section Keeps.
Variable Q : inflate_state -> Prop.
Hypothesis Qtotal : forall s v, Q s -> Q (iset_total s v).
Hypothesis Qcheck : forall s v, Q s -> Q (iset_check s v).
Hypothesis Qwsize : forall s v, Q s -> Q (iset_wsize s v).
Hypothesis Qwnext : forall s v, Q s -> Q (iset_wnext s v).
Hypothesis Qwhave : forall s v, Q s -> Q (iset_whave s v).
Hypothesis Qwindow : forall s v, Q s -> Q (iset_window s v).
Hypothesis Qblk : forall s v, Q s -> Q (iset_window_blk s v).

Local Lemma leave_tail_keeps : forall fl s c r, Q s -> Q (fst (leave_tail fl s c r)).
Proof.
  intros fl s c r H. unfold leave_tail. cbv zeta.
  match goal with |- context [if ?x then _ else _] => destruct x end; cbn [fst]; auto.
Qed.

Local Lemma uw_core_keeps : forall s src e n, Q s -> Q (uw_core s src e n).
Proof.
  intros s src e n H. unfold uw_core.
  assert (H1 : Q (if is_wsize s =? 0
                  then iset_whave (iset_wnext (iset_wsize s (shl32 1 (is_wbits s))) 0) 0 else s))
    by (destruct (is_wsize s =? 0); auto).
  revert H1. generalize (if is_wsize s =? 0
                         then iset_whave (iset_wnext (iset_wsize s (shl32 1 (is_wbits s))) 0) 0 else s).
  intros s1 H1. cbv zeta.
  repeat match goal with |- Q (if ?x then _ else _) => destruct x end; auto 6.
  all: repeat match goal with |- context [if ?x then _ else _] => destruct x end; auto 6.
Qed.

Local Lemma inf_leave_p_keeps : forall ans fl w s1 zr asked, inf_leave_p ans fl w = ((s1, zr), asked) ->
  zr_rc zr <> Z_MEM_ERROR -> Q (w_s (RESTORE w)) -> Q s1.
Proof.
  intros ans fl w s1 zr asked E HM. unfold inf_leave_p in E. cbv zeta in E. revert E.
  generalize (w_s (RESTORE w)) (w_c (RESTORE w)) (w_r (RESTORE w)). intros s c r E H.
  assert (T : forall s' a, (leave_tail fl s' c r, a) = ((s1, zr), asked) -> Q s' -> Q s1).
  { intros s' a X H'. apply (f_equal fst) in X. cbn [fst] in X.
    pose proof (leave_tail_keeps fl s' c r H') as L. rewrite X in L. exact L. }
  destruct (leave_need _ _ _ _); [destruct (is_window_blk _); [| destruct ans as [[bb g]|]] |];
    cbv iota beta in E; try (refine (T _ _ E _); try apply uw_core_keeps; unfold uw_fresh; auto; fail).
  exfalso. apply HM. apply (f_equal (fun p => zr_rc (snd (fst p)))) in E. cbn [fst snd] in E. rewrite <- E.
  reflexivity.
Qed.
End Keeps.

Lemma inf_leave_p_scn : forall ans fl w s1 zr asked h b, inf_leave_p ans fl w = ((s1, zr), asked) ->
  zr_rc zr <> Z_MEM_ERROR -> SCN (w_s w) h b -> SCN s1 h b.
Proof.
  intros ans fl w s1 zr asked h b E HM H.
  refine (inf_leave_p_keeps (fun s => SCN s h b) _ _ _ _ _ _ _ ans fl w s1 zr asked E HM _); [.. |].
  8: destruct w as [s c r]; cbn [w_s RESTORE] in *.
  all: destruct s; exact H || (intros v K; exact K).
Qed.

Theorem bt_stop_decr_s : BT_STOP_DECR_S.
Proof.
  intros iv ans st zc fl s1 zr asked HX HU HZ HW HC HF E Hrc Hu Ho Hao HS.
  rewrite inflate_p_W1M in E by exact HC.
  pose proof (ui_entry st zc HU HZ HW) as P.
  pose proof (inf_loop_res iv fl _ _ _ _ (zcall_NI zc HZ) (zcall_NO zc HZ) _ P) as RES.
  pose proof (inf_loop_exit iv fl _ _ _ _ (zcall_NI zc HZ) (zcall_NO zc HZ) _ P) as EX.
  destruct (inf_loop iv fl (W1M st (icall_of_zcall zc))) as [stop w'] eqn:EL.
  destruct stop as [|rc]; cbn [lres fst snd] in RES, EX.
  2:{ exfalso. injection E as E1 E2. rewrite <- E2 in Hrc. cbn in Hrc. destruct RES as [R1 R2].
      destruct Hrc as [X|X]; contradiction. }
  destruct RES as [LR _]. destruct EX as (_ & SI & _).
  destruct (inf_leave_p_facts ans fl w' s1 zr asked E) as [M|(Fc & Fo & Fr)].
  { exfalso. rewrite M in Hrc. destruct Hrc as [X|X]; discriminate X. }
  assert (HM : zr_rc zr <> Z_MEM_ERROR) by (destruct Hrc as [X|X]; rewrite X; discriminate).
  destruct (inf_leave_p_state ans fl w' s1 zr asked E HM) as [Em Eb].
  pose proof (fun h b => inf_leave_p_scn ans fl w' s1 zr asked h b E HM) as SCt.
  assert (Hh1 : is_hold s1 = ir_hold (w_r w')).
  { refine (inf_leave_p_keeps (fun s => is_hold s = ir_hold (w_r w')) _ _ _ _ _ _ _ ans fl w' s1 zr asked E HM _).
    1-7: intros s v K; destruct s; exact K.
    destruct w' as [[] c r]. reflexivity. }
  pose proof (inf_loop_bts iv fl _ _ _ _ (zcall_NI zc HZ) (zcall_NO zc HZ) HX HF _ w' P
                (mode_entry_not_TYPE st) EL) as R.
  destruct w' as [s c r]. unfold LRNGq in LR. cbn [w_s w_c w_r] in LR, Fc, Fo, Fr, R, Em, Eb, SI, SCt, Hh1.
  destruct LR as (_ & _ & HoL & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hn & Hh & Hs & Hp & Hl & Hpl & _).
  rewrite Fo, arr_slice_length in Ho.
  assert (Hput : ir_put r = 0) by NumLia.num_lia.
  assert (Hnext : ir_next r = 0) by NumLia.num_lia.
  assert (NRC : ir_ret r = Z_OK \/ ir_ret r = Z_BUF_ERROR).
  { destruct (Z.eq_dec (ir_ret r) Z_OK) as [K|K]; [left; exact K|].
    destruct (Z.eq_dec (ir_ret r) Z_BUF_ERROR) as [B|B]; [right; exact B|].
    exfalso. rewrite (Fr (conj K B)) in Hrc. destruct Hrc as [X|X]; contradiction. }
  destruct R as [R|[R|[R|[R1 R2]]]].
  - exfalso. cbn in R. lia.
  - exfalso. destruct R as [R3 R4]. destruct NRC as [X|X]; contradiction.
  - exfalso. destruct R as [_ R]. apply HS. rewrite Hh1, Eb. apply SCt. apply R; [exact SI|].
    unfold RLIVE. cbn [w_r w_s]. destruct NRC as [X|X]; rewrite X; split; discriminate.
  - split; [rewrite Em; exact R1|].
    unfold bphi. rewrite Em, Eb. unfold PHI in R2. cbn [w_r w_s] in R2.
    unfold W1M, icall_of_zcall in R2. cbn [w_r w_s ir_have ir_bits ir_left ic_avail_in ic_avail_out] in R2.
    rewrite mrank_entry, (proj1 (proj2 (s_entryM_fields st))) in R2. lia.
Qed.
