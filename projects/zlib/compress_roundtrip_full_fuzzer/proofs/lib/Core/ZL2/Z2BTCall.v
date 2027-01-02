(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.Z2BTCall — IH3 (d) at one inflate call (       ,           , DRAFT r0).

    (d0) [bt_range]: Z2BTStmt.BT_RANGE.
    (d2) [bt_input_stop]: Z2BTStmt.BT_INPUT_STOP.
    (d1) at context (i) [bt_call_i]: a call at Z_BLOCK / Z_TREES with input and room that takes and gives no byte
         and answers Z_OK / Z_BUF_ERROR leaves at a stop and lowers bphi.  (The context-free Z2BTStmt.BT_STOP_DECR,
         for contexts (ii) / (iii), is not proved here.) *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inftrees
  ubsan_halts.ZlibSpec.zmodel.InflateFast ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.Inflate
  ubsan_halts.ZlibSpec.zmodel.InflateInv ubsan_halts.ZlibSpec.zmodel.InflateInvW Core.ZlibSpec.zmodel.InflateInvKit
  Core.ZlibSpec.zmodel.InflateInvLoop Core.ZlibSpec.zmodel.InflateInvApi Core.ZlibSpec.zmodel.InflateInvCall
  ubsan_halts.ZlibSpec.zmodel.HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.Z2Leave Core.ZL2.Z2LeaveL
  Core.ZL2.Z2LeaveC Core.ZL2.Z2BTStmt Core.ZL2.Z2BTSite.
Import ListNotations.
Local Open Scope Z_scope.

Theorem bt_range : BT_RANGE.
Proof.
  intros st (R & _ & _ & _). destruct R as (_ & (Hb & _) & _). unfold bphi.
  pose proof (mrank_range (is_mode st)). lia.
Qed.

Lemma uw_core_mode_bits : forall s src e c,
  is_mode (uw_core s src e c) = is_mode s /\ is_bits (uw_core s src e c) = is_bits s.
Proof.
  intros s src e c. destruct s. unfold uw_core. cbn.
  repeat (match goal with |- context [if ?b then _ else _] => destruct b end; cbn); split; reflexivity.
Qed.

Lemma uw_fresh_mode_bits : forall s b g, is_mode (uw_fresh s b g) = is_mode s /\ is_bits (uw_fresh s b g) = is_bits s.
Proof. intros s b g. destruct s. split; reflexivity. Qed.

Lemma leave_tail_mode_bits : forall fl s c r,
  is_mode (fst (leave_tail fl s c r)) = is_mode s /\ is_bits (fst (leave_tail fl s c r)) = is_bits s.
Proof.
  intros fl s c r. destruct s. unfold leave_tail. cbn.
  repeat (match goal with |- context [if ?b then _ else _] => destruct b end; cbn); split; reflexivity.
Qed.

(** A leave that is not Z_MEM_ERROR keeps the loop's mode and saves its bit count. *)
Lemma inf_leave_p_state : forall ans fl w s1 zr asked, inf_leave_p ans fl w = ((s1, zr), asked) ->
  zr_rc zr <> Z_MEM_ERROR -> is_mode s1 = is_mode (w_s w) /\ is_bits s1 = ir_bits (w_r w).
Proof.
  intros ans fl [s c r] s1 zr asked E HM. unfold inf_leave_p, RESTORE in E. cbn [w_s w_c w_r] in E |- *.
  destruct (leave_need _ _ _ _); [destruct (is_window_blk _); [| destruct ans as [[b g]|]] |];
    cbv zeta iota beta in E.
  all: first
    [ (injection E as E1 E2 E3; exfalso; apply HM; rewrite <- E2; reflexivity)
    | (injection E as E1 E2;
       match type of E1 with leave_tail _ ?s' ?c' _ = _ =>
         pose proof (leave_tail_mode_bits fl s' c' r) as [M B]; rewrite E1 in M, B; cbn [fst] in M, B;
         rewrite M, B
       end;
       rewrite ?(proj1 (uw_core_mode_bits _ _ _ _)), ?(proj2 (uw_core_mode_bits _ _ _ _)),
               ?(proj1 (uw_fresh_mode_bits _ _ _)), ?(proj2 (uw_fresh_mode_bits _ _ _));
       destruct s; split; reflexivity) ].
Qed.

Lemma mrank_entry : forall st, mrank (is_mode (s_entryM st)) = mrank (is_mode st).
Proof.
  intros st. unfold s_entryM. destruct (Z.eqb_spec (is_mode st) TYPE) as [X|X]; [| reflexivity].
  destruct st; cbn in *. rewrite X. reflexivity.
Qed.

Lemma mode_entry_not_TYPE : forall st, is_mode (s_entryM st) <> TYPE.
Proof.
  intros st. unfold s_entryM. destruct (Z.eqb_spec (is_mode st) TYPE) as [X|X]; [| exact X].
  destruct st; cbn. unfold TYPEDO, TYPE. lia.
Qed.

(** (d1) at context (i), with (d2): the stop, and bphi strictly lower. *)
Theorem bt_call_i : forall iv ans st zc fl s1 zr asked,
  iv_flush_exits iv = true ->
  UI st -> zcall_ok zc -> WCL st -> inflateStateCheck st = false ->
  (fl = Z_BLOCK \/ fl = Z_TREES) ->
  inflate_p iv ans st zc fl = ((s1, zr), asked) ->
  (zr_rc zr = Z_OK \/ zr_rc zr = Z_BUF_ERROR) ->
  zr_consumed zr = 0 -> zlength (zr_output zr) = 0 ->
  1 <= zlength (zc_input zc) -> 1 <= zc_avail_out zc ->
  bt_stop (is_mode s1) /\ bphi s1 < bphi st.
Proof.
  intros iv ans st zc fl s1 zr asked HX HU HZ HW HC HF E Hrc Hu Ho Hin Hao.
  rewrite inflate_p_W1M in E by exact HC.
  pose proof (ui_entry st zc HU HZ HW) as P.
  pose proof (inf_loop_res iv fl _ _ _ _ (zcall_NI zc HZ) (zcall_NO zc HZ) _ P) as RES.
  destruct (inf_loop iv fl (W1M st (icall_of_zcall zc))) as [stop w'] eqn:EL.
  destruct stop as [|rc]; cbn [lres fst snd] in RES.
  2:{ exfalso. injection E as E1 E2. rewrite <- E2 in Hrc. cbn in Hrc. destruct RES as [R1 R2].
      destruct Hrc as [X|X]; contradiction. }
  destruct RES as [LR _].
  destruct (inf_leave_p_facts ans fl w' s1 zr asked E) as [M|(Fc & Fo & Fr)].
  { exfalso. rewrite M in Hrc. destruct Hrc as [X|X]; discriminate X. }
  assert (HM : zr_rc zr <> Z_MEM_ERROR) by (destruct Hrc as [X|X]; rewrite X; discriminate).
  destruct (inf_leave_p_state ans fl w' s1 zr asked E HM) as [Em Eb].
  pose proof (inf_loop_bt iv fl _ _ _ _ (zcall_NI zc HZ) (zcall_NO zc HZ) HX HF _ w' P
                (mode_entry_not_TYPE st) EL) as R.
  destruct w' as [s c r]. unfold LRNGq in LR. cbn [w_s w_c w_r] in LR, Fc, Fo, Fr, R, Em, Eb.
  destruct LR as (_ & _ & HoL & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hn & Hh & Hs & Hp & Hl & Hpl & _).
  rewrite Fo, arr_slice_length in Ho.
  assert (Hput : ir_put r = 0) by lia.
  assert (Hnext : ir_next r = 0) by lia.
  destruct R as [R|[R|[R|[R1 R2]]]].
  - exfalso. lia.
  - exfalso. lia.
  - exfalso. rewrite (Fr R) in Hrc. destruct R as [R3 R4]. destruct Hrc as [X|X]; contradiction.
  - split; [rewrite Em; exact R1|].
    unfold bphi. rewrite Em, Eb. unfold PHI in R2. cbn [w_r w_s] in R2.
    unfold W1M, icall_of_zcall in R2. cbn [w_r w_s ir_have ir_bits ir_left ic_avail_in ic_avail_out] in R2.
    rewrite mrank_entry, (proj1 (proj2 (s_entryM_fields st))) in R2. lia.
Qed.

Theorem bt_input_stop : BT_INPUT_STOP.
Proof.
  intros iv ans st zc fl s1 zr asked HX HU HZ HW HC HF E Hrc Hu Ho Hin Hao.
  exact (proj1 (bt_call_i iv ans st zc fl s1 zr asked HX HU HZ HW HC HF E Hrc Hu Ho Hin Hao)).
Qed.
