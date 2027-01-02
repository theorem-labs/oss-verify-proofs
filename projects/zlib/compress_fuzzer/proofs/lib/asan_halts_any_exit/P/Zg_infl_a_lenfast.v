(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths and numbers changed for zlib/compress_fuzzer. *)

(* Modified by Theorem Labs, 2026-12. Use the shared inflate_fast caller proof. *)
(* Modified by Theorem Labs, 2027-01: the lemma len_fast, which no proof uses, is taken out, and so is what is left of
   the section LenFast; files that nothing here uses are no longer loaded; comments are brought up to date. *)
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.Contracts.Stream Require FastEvent.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.P Require Import Z_ikit Z_infl_defs Z_infl_defs2 Zg_infl_defs Z_infl_pure Z_infl_pure2 Zh_kit Z_infl_iface Z_infl_c_defs Z_infl_c_pure Z_infl_c_tab Z_infl_a_dist1 Z_infl_a_dist Zg_infl_iface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg ZIface InflateState InflateArms Inflate InflateFast InffastSafe RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateOkb RefInflateA_LEN1 RefInflateA_LEN2 RefInflateA_LENF RefInflateSafeF3 RefInflateSafeOK RefInflateSafeOK2 InffastMem RefInflateSafeH.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma ff_typed_LEN : forall X s c r, WINV (mkW s c r) -> PATG X (mkW s c r) -> is_mode s = LEN -> 6 <= ir_have r -> 258 <= ir_left r ->
  ir_bits r < 8 ->
  ff_typed X (w_s (RESTORE (mkW s c r))) (w_c (RESTORE (mkW s c r))) r.
Proof.
  intros X s c r HW HP HM GH GL GB.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & (POB & POW & POL & PNP & PHW)). cbn [w_s w_c w_r] in *.
  rewrite HM in HMF. unfold MF in HMF. cbn in HMF. destruct HMF as (_ & _ & [HTL HTD]).
  rewrite HM in HWF. unfold WF in HWF. cbn in HWF.
  pose proof (WINV_len_okb _ HW HM) as OKB.
  destruct HCORE as (C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14).
  assert (RWS : is_wsize s = 0 \/ is_wsize s = 32768).
  { destruct (Z.eq_dec (is_wsize s) 0) as [E|NE]; [left; exact E| right]. rewrite (C3 NE), Pwb. reflexivity. }
  assert (RWH : is_whave s <= 32768 /\ is_wnext s <= 32768).
  { destruct RWS as [E|E]; [destruct (C6 E); lia| pose proof (C7 ltac:(rewrite E; lia)); lia]. }
  destruct (len_okb_fast s c r OKB GH GL GB) as (RN1 & RN2 & _).
  unfold ff_typed, RESTORE. cbv zeta. ired.
  repeat match goal with |- _ /\ _ => split end; try assumption.
  all: clear HW HP HWB PL PHD POB POW PNP PHW Pwin C1 C2 C3 C6 C7 C8 C9.
  all: first [ clear RH; lia | exact (proj1 RH) | exact (proj2 RH) | rewrite Pin; exact Pin1 | rewrite Pout; exact Pout1
             | rewrite wrap32_id by (clear RH; lia); clear RH; lia | exact (cpok_ofs_ok _ _ _ _ HTL) | exact (cpok_ofs_ok _ _ _ _ HTD) | rewrite C13; lia ].
Qed.

Lemma PATG_call_out : forall X s c r s' c' hd bt,
  PATG X (mkW s c r) -> is_mode s = LEN -> ir_out r = arr_len (ic_outbuf c) ->
  is_wrap s' = is_wrap s -> is_wbits s' = is_wbits s -> is_head s' = is_head s -> is_flags s' = is_flags s ->
  is_window_blk s' = is_window_blk s -> is_window s' = is_window s -> is_last s' = is_last s -> is_havedict s' = is_havedict s ->
  (is_mode s' = LEN \/ is_mode s' = TYPE \/ is_mode s' = BAD) ->
  ic_input c' = ic_input c -> arr_len (ic_outbuf c') = arr_len (ic_outbuf c) ->
  (forall i, 0 <= i < ic_next_out c' -> 0 <= arr_get (ic_outbuf c') i < 256) ->
  0 <= ic_next_out c' -> ic_next_out c' + ic_avail_out c' = arr_len (ic_outbuf c) ->
  PATG X (mkW s' c' (mkIR (ic_next_in c') (ic_avail_in c') (ic_next_out c') (ic_avail_out c') hd bt (ir_in r) (ir_out r) (ir_ret r))).
Proof.
  intros X s c r s' c' hd bt HP HM HOUT Ew Ewb Ehd Efl Ewk Ewn Ela Ehv Hmd Ein Eob OB Hp Hpl.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & [PL PHD] & (POB & POW & POL & PNP & PHW)). cbn [w_s w_c w_r] in *.
  assert (Pf0 : is_flags s = 0) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  unfold PATG, OBYT, ISR. ired. rewrite Ew, Ewb, Ehd, Efl, Ewk, Ewn, Ela, Ehv, Ein, Eob.
  split; [exact Pw|]. split; [exact Pwb|]. split; [exact Phd|]. split; [left; exact Pf0|].
  split; [unfold LEN, TYPE, BAD, FLAGS, HCRC in *; lia|].
  split; [exact Pwin|]. split; [exact Pin|]. split; [exact Pin1|]. split; [exact Pout|]. split; [exact Pout1|].
  split; [split; assumption|].
  split; [exact OB|]. split; [exact POW|]. split; [lia|].
  split; [| exact PHW].
  unfold NOPUTb. destruct Hmd as [E|[E|E]]; rewrite E; reflexivity.
Qed.
