(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/compress_fuzzer. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.P Require Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_ikit Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateSafeH.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
(* kr_t_Zg_infl_defs: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U Require Zg_infl_defs6.
Module GP := OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.P.Zg_infl_defs.

Definition PATG (X : ictx) (w : iw) : Prop :=
  let s := w_s w in let r := w_r w in
  is_wrap s = 5 /\ is_wbits s = 15 /\ is_head s = 0
  /\ (is_flags s = 0 \/ (is_flags s = -1 /\ (is_mode s = HEAD \/ is_mode s = BAD) /\ ir_put r = 0 /\ ir_out r = ir_left r))
  /\ ~ (FLAGS <= is_mode s <= HCRC)
  /\ (is_window_blk s <> None -> ix_hasw X = true)
  /\ ic_input (w_c w) = ix_input X /\ arr_len (ix_input X) < 2^31
  /\ arr_len (ic_outbuf (w_c w)) = Z.of_nat (length (ix_rest0 X)) /\ Z.of_nat (length (ix_rest0 X)) < 2^31
  /\ ISR s
  /\ OBYT X w
  /\ bk_ok s.

(* Helper: the output-range fact carried by PATG. *)
Lemma ZgP_rng : forall X s c r, PATG X (mkW s c r) -> 0 <= ir_out r - ir_left r <= ir_put r.
Proof.
  intros X s c r HP.
  unfold PATG in HP. cbn in HP.
  destruct HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HO & _).
  unfold OBYT in HO. cbn [w_s w_r w_c] in HO.
  destruct HO as (_ & _ & HR & _ & _).
  exact HR.
Qed.

(* Helper: OBYT transfers to a state/call/regs triple that agrees on the relevant fields. *)
Lemma ZgP_obyt : forall X s c r s' c' r', OBYT X (mkW s c r) -> ic_outbuf c' = ic_outbuf c ->
  ir_put r' = ir_put r -> is_window s' = is_window s -> 0 <= ir_out r' - ir_left r' <= ir_put r' ->
  NOPUTb (is_mode s') (ir_put r') = false -> (ix_hasw X = true -> is_window_blk s' <> None) ->
  OBYT X (mkW s' c' r').
Proof.
  intros X s c r s' c' r' HO Hob Hp Hwi Hrg Hnp Hwb.
  unfold OBYT in HO |- *. cbn [w_s w_r w_c] in HO |- *.
  destruct HO as (O1 & O2 & O3 & O4 & O5).
  refine (conj _ (conj _ (conj Hrg (conj Hnp Hwb)))).
  - intros i Hi. rewrite Hob. apply O1. rewrite <- Hp. exact Hi.
  - intros i Hi. rewrite Hwi. apply O2. rewrite Hwi in Hi. exact Hi.
Qed.

(* Helper: the general transfer lemma for PATG (used by the step lemmas). *)
Lemma ZgP_core : forall X s c r s' c' r', PATG X (mkW s c r) ->
  is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_head s' = is_head s -> is_flags s' = 0 ->
  ~ (FLAGS <= is_mode s' <= HCRC) -> is_window_blk s' = is_window_blk s ->
  ic_input c' = ic_input c -> ic_outbuf c' = ic_outbuf c -> ir_put r' = ir_put r -> is_window s' = is_window s ->
  0 <= ir_out r' - ir_left r' <= ir_put r' -> NOPUTb (is_mode s') (ir_put r') = false ->
  ISR s' -> (bk_ok s -> bk_ok s') -> PATG X (mkW s' c' r').
Proof.
  intros X s c r s' c' r' HP Hw Hb Hh Hf Hm Hwb Hic Hob Hp Hwi Hrg Hnp Hi Hbk.
  unfold PATG in HP. cbn in HP.
  destruct HP as (A & B & C & D & E & F & G1 & G2 & H1 & H2 & I & J & K).
  pose proof J as J'. unfold OBYT in J'. cbn [w_s w_r w_c] in J'.
  destruct J' as (_ & _ & _ & _ & J5).
  unfold PATG. cbn.
  split; [exact (eq_trans Hw A) | idtac].
  split; [exact (eq_trans Hb B) | idtac].
  split; [exact (eq_trans Hh C) | idtac].
  split; [exact (or_introl Hf) | idtac].
  split; [exact Hm | idtac].
  split; [exact (fun H => F (fun E' => H (eq_trans Hwb E'))) | idtac].
  split; [exact (eq_trans Hic G1) | idtac].
  split; [exact G2 | idtac].
  split; [exact (eq_trans (f_equal arr_len Hob) H1) | idtac].
  split; [exact H2 | idtac].
  split; [exact Hi | idtac].
  split; [exact (ZgP_obyt X s c r s' c' r' J Hob Hp Hwi Hrg Hnp
      (fun Hx E' => J5 Hx (eq_trans (eq_sym Hwb) E'))) | idtac].
  exact (Hbk K).
Qed.

Lemma PATG_regs : forall X s c r r1, PATG X (mkW s c r) ->
  ir_put r1 = ir_put r -> ir_out r1 = ir_out r -> ir_left r1 = ir_left r -> PATG X (mkW s c r1).
Proof.
  intros X s c r r1 HP Hp Ho Hl.
  unfold PATG, OBYT in HP |- *. cbn in HP |- *.
  rewrite Hp, Ho, Hl. exact HP.
Qed.

Lemma PATG_noput : forall X s c r, PATG X (mkW s c r) -> NOPUTb (is_mode s) (ir_put r) = false.
Proof.
  intros X s c r HP.
  unfold PATG in HP. cbn in HP.
  destruct HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HO & _).
  unfold OBYT in HO. cbn [w_s w_r w_c] in HO.
  destruct HO as (_ & _ & _ & HN & _).
  exact HN.
Qed.

Lemma PATG_bk : forall X s c r, PATG X (mkW s c r) -> bk_ok s.
Proof.
  intros X s c r HP.
  unfold PATG in HP. cbn in HP.
  destruct HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hb).
  exact Hb.
Qed.

Lemma PATG_step_out : forall X s c r s' c' r', PATG X (mkW s c r) ->
  is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_head s' = is_head s -> is_flags s' = 0 ->
  ~ (FLAGS <= is_mode s' <= HCRC) -> is_window_blk s' = is_window_blk s ->
  ic_input c' = ic_input c -> ic_outbuf c' = ic_outbuf c -> ir_put r' = ir_put r -> is_window s' = is_window s ->
  0 <= ir_out r' - ir_left r' <= ir_put r' -> NOPUTb (is_mode s') (ir_put r') = false ->
  ISR s' -> (bk_ok s -> bk_ok s') -> PATG X (mkW s' c' r').
Proof.
  intros X s c r s' c' r' HP Hw Hb Hh Hf Hm Hwb Hic Hob Hp Hwi Hrg Hnp Hi Hbk.
  exact (ZgP_core X s c r s' c' r' HP Hw Hb Hh Hf Hm Hwb Hic Hob Hp Hwi Hrg Hnp Hi Hbk).
Qed.

Lemma PATG_step : forall X s c r s' c' r', PATG X (mkW s c r) ->
  is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_head s' = is_head s -> is_flags s' = 0 ->
  ~ (FLAGS <= is_mode s' <= HCRC) -> is_window_blk s' = is_window_blk s ->
  ic_input c' = ic_input c -> ic_outbuf c' = ic_outbuf c -> ir_put r' = ir_put r -> is_window s' = is_window s ->
  ir_out r' = ir_out r -> ir_left r' = ir_left r -> NOPUTb (is_mode s') (ir_put r') = false ->
  ISR s' -> (bk_ok s -> bk_ok s') -> PATG X (mkW s' c' r').
Proof.
  intros X s c r s' c' r' HP Hw Hb Hh Hf Hm Hwb Hic Hob Hp Hwi Hout Hleft Hnp Hi Hbk.
  assert (Hrg : 0 <= ir_out r' - ir_left r' <= ir_put r').
  { rewrite Hout, Hleft, Hp. exact (ZgP_rng X s c r HP). }
  exact (ZgP_core X s c r s' c' r' HP Hw Hb Hh Hf Hm Hwb Hic Hob Hp Hwi Hrg Hnp Hi Hbk).
Qed.

Lemma PATG_step_bad : forall X s c r s' c' r', PATG X (mkW s c r) -> is_mode s = HEAD ->
  is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_head s' = is_head s -> is_flags s' = is_flags s ->
  is_mode s' = BAD -> is_window_blk s' = is_window_blk s ->
  ic_input c' = ic_input c -> ic_outbuf c' = ic_outbuf c -> ir_put r' = ir_put r -> is_window s' = is_window s ->
  ir_out r' = ir_out r -> ir_left r' = ir_left r -> ISR s' -> (bk_ok s -> bk_ok s') -> PATG X (mkW s' c' r').
Proof.
  intros X s c r s' c' r' HP Hmode Hw Hb Hh Hf Hm' Hwb Hic Hob Hp Hwi Hout Hleft Hi Hbk.
  unfold PATG in HP. cbn in HP.
  destruct HP as (A & B & C & D & E & F & G1 & G2 & H1 & H2 & I & J & K).
  pose proof J as J'. unfold OBYT in J'. cbn [w_s w_r w_c] in J'.
  destruct J' as (J1 & J2 & J3 & J4 & J5).
  assert (Hflag : is_flags s' = 0 \/ (is_flags s' = -1 /\ (is_mode s' = HEAD \/ is_mode s' = BAD)
                   /\ ir_put r' = 0 /\ ir_out r' = ir_left r')).
  { destruct D as [D0 | [Dm1 [_ [Dp Dout]]]].
    - left. rewrite Hf. exact D0.
    - right. split.
      + rewrite Hf. exact Dm1.
      + split.
        * right. exact Hm'.
        * split.
          -- rewrite Hp. exact Dp.
          -- rewrite Hout, Hleft. exact Dout. }
  assert (Hnf : ~ (FLAGS <= is_mode s' <= HCRC)).
  { intros [_ Hle]. rewrite Hm' in Hle. unfold HCRC, BAD in Hle. lia. }
  assert (Hrg : 0 <= ir_out r' - ir_left r' <= ir_put r').
  { rewrite Hout, Hleft, Hp. exact J3. }
  assert (Hnp : NOPUTb (is_mode s') (ir_put r') = false).
  { rewrite Hm', Hp. unfold NOPUTb, BAD, DICTID, DICT, MEM. reflexivity. }
  unfold PATG. cbn.
  split; [exact (eq_trans Hw A) | idtac].
  split; [exact (eq_trans Hb B) | idtac].
  split; [exact (eq_trans Hh C) | idtac].
  split; [exact Hflag | idtac].
  split; [exact Hnf | idtac].
  split; [exact (fun H => F (fun E' => H (eq_trans Hwb E'))) | idtac].
  split; [exact (eq_trans Hic G1) | idtac].
  split; [exact G2 | idtac].
  split; [exact (eq_trans (f_equal arr_len Hob) H1) | idtac].
  split; [exact H2 | idtac].
  split; [exact Hi | idtac].
  split; [exact (ZgP_obyt X s c r s' c' r' J Hob Hp Hwi Hrg Hnp
      (fun Hx E' => J5 Hx (eq_trans (eq_sym Hwb) E'))) | idtac].
  exact (Hbk K).
Qed.

Definition arm_stmtg (flush M PC : Z) (arm : AM unit) : Prop := forall X w x12 ms,
  ix_flush X = flush -> ILOOP X w PC (wz (-3)) x12 ms -> ix_ok X -> WINV w -> ATY (w_s w) -> PATG X w -> is_mode (w_s w) = M ->
  evt usegs (fun ms' => IPOST X (arm w) ms' /\ PATG X (wof (arm w))) ms.

Definition NBGq (X : ictx) (s : inflate_state) (c : icall) (RES : ares unit) (pcj : Z) (Q : iregs -> iscrh -> Prop) : machine_state -> Prop :=
  fun ms' =>
    (exists r1 q, RES = ARun tt (mkW s c r1) /\ ILOOPh X (mkW s c r1) pcj q ms' /\ Q r1 q)
    \/ (exists r1, RES = ALeave (mkW s c r1) /\ ILEAVE X (mkW s c r1) ms').

Definition NBGh (X : ictx) (s : inflate_state) (c : icall) (r0 : iregs) (RES : ares unit) (pcj : Z) (Q : iregs -> iscrh -> Prop) : machine_state -> Prop :=
  fun ms' =>
    (exists r1 q, RES = ARun tt (mkW s c r1) /\ ILOOPh X (mkW s c r0) pcj q ms' /\ Q r1 q)
    \/ (exists r1, RES = ALeave (mkW s c r1) /\ ILEAVE X (mkW s c r1) ms').

Definition NBGo (X : ictx) (s : inflate_state) (c : icall) (RES : ares unit) (pcj : Z) (x26 : word) : machine_state -> Prop :=
  fun ms' =>
    (exists r1 x12, RES = ARun tt (mkW s c r1) /\ ILOOP X (mkW s c r1) pcj x26 x12 ms')
    \/ (exists r1, RES = ALeave (mkW s c r1) /\ ILEAVE X (mkW s c r1) ms').

Definition NBG_run_facts := GP.NBG_run_facts.
Definition NBG_leave_facts := GP.NBG_leave_facts.
Definition pulled_eqs := GP.pulled_eqs.
Definition pulled_cursor := GP.pulled_cursor.
Definition nbG_r1_facts := GP.nbG_r1_facts.
Definition pullr_SafeH := GP.pullr_SafeH.
Definition pull_step := GP.pull_step.
Definition NB_dry := GP.NB_dry.
Definition NB_pull := GP.NB_pull.
Definition NB_done := GP.NB_done.
Definition NB_top := GP.NB_top.
Definition nbG_pull_ok := GP.nbG_pull_ok.
Definition zx32_small := GP.zx32_small.
Definition REGS_byte := OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.U.Zg_infl_defs6.REGS_byte.
Definition REGS_hold64 := GP.REGS_hold64.

Lemma land_ones32 : forall x, 0 <= x < 4294967296 -> Z.land x 4294967295 = x.
Proof.
  intros x [H0 H1].
  change 4294967295 with (Z.ones 32).
  rewrite Z.land_ones by lia.
  apply Z.mod_small. cbn. lia.
Qed.
Lemma shl3 : forall x, Z.shiftl x 3 = 8 * x.
Proof.
  intros x.
  rewrite Z.shiftl_mul_pow2 by lia.
  ring.
Qed.

Lemma PATG_pulled : forall X s c r r1, PATG X (mkW s c r) -> pulled r r1 -> PATG X (mkW s c r1).
Proof.
  intros X s c r r1 HP Hpul.
  unfold pulled in Hpul.
  destruct Hpul as (k & _ & _ & _ & _ & _ & _ & _ & P & L & _ & O & _).
  exact (PATG_regs X s c r r1 HP P O L).
Qed.
