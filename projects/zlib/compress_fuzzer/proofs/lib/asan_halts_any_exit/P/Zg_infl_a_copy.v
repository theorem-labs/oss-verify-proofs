(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths and numbers changed for zlib/compress_fuzzer. *)
(* Modified by Theorem Labs, 2027-01: 10 lemmas that no proof uses are taken out; files that nothing here uses are no
   longer loaded; comments are brought up to date. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.P Require Import Z_dview Z_dkit Z_ikit Z_infl_defs Z_infl_defs2 Zg_infl_defs Z_infl_pure Z_infl_pure2 Z_infl_pure3 Z_updwin_pure Zh_kit Zg_infl_pure.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib RefInflateA_STORED RefInflateA_COPY DeflateLz RefInflateSafeH.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac close_mem jf FRM STK ZS GA GT Gl Gw Gc Gwin ARRS LAY IN OUT MU WM :=
  apply IMEM_intro; inorm;
  [ exists jf; exact FRM | exact STK
  | eexists _, _, _, _, _; unfold izs_call_cells, izs_priv_cells, Z_ZCALLOC, Z_ZCFREE; cbn [app]; inorm; close_cells ZS
  | constructor; inorm; [unfold isA, isA_cells; inorm; close_cells GA| exact GT| exact Gl| exact Gw| exact Gc| exact Gwin| exact ARRS| exact LAY]
  | exact IN | unfold iout; exact OUT | eassumption | exact MU | exact WM ].

Lemma blit_bytes : forall (dst src : arr) put so n,
  0 <= put -> 0 <= n -> put + n <= arr_len dst -> 0 <= so ->
  (forall i, 0 <= i < put -> 0 <= arr_get dst i < 256) -> (forall j, 0 <= arr_get src j < 256) ->
  forall i, 0 <= i < put + n -> 0 <= arr_get (arr_blit dst put src so n) i < 256.
Proof.
  intros dst src put so n Hp Hn Hle Hso Hd Hs i Hi. rewrite arr_get_blit. unfold arr_inb.
  destruct ((put <=? i) && (i <? put + Z.max 0 n) && ((0 <=? i) && (i <? arr_len dst))) eqn:E; [apply Hs|].
  apply Hd. apply Bool.andb_false_iff in E. destruct E as [E|E].
  - apply Bool.andb_false_iff in E. destruct E as [E|E]; [apply Z.leb_gt in E; lia| apply Z.ltb_ge in E; lia].
  - apply Bool.andb_false_iff in E. destruct E as [E|E]; [apply Z.leb_gt in E; lia| apply Z.ltb_ge in E; lia].
Qed.

Definition PC_COPY_T : Z := 0x1d794.  (* 1.4: a run of instructions the same as 1.3.1's, at new addresses *)
Definition ICT (X : ictx) (s : inflate_state) (c : icall) (r : iregs) (n : Z) (x8 x12 : word) : machine_state -> Prop :=
  fun ms => exists x5 x6 x7 x13 x14 x15 x16 x17 x27 x28 x30 m,
    ms = MS (mkR (wz (ir_left r)) (wz (bv_unsigned (ix_sp X) + -224)) (ix_gp X) (ix_tp X) x5 x6 x7 (wz (il_As (ix_L X)))
                 x8 (wz (il_S (ix_L X))) (wz (ix_flush X)) x12 x13 x14 x15 x16 x17
                 (wz (ir_have r)) (wz (il_NO (ix_L X) + ir_put r)) (wz n) (wz (-2))
                 (wz (il_As (ix_L X) + 168)) (wz (ir_hold r)) (wz (ir_bits r)) (wz 75040)
                 x27 (wz (il_NI (ix_L X) + ir_next r)) x28 (wz 30) x30 (wz (-16180)))
            (ix_F X) (wz PC_COPY_T) (ix_fc X) None m (seg_rom psegs)
    /\ IMEM X (mkW s c r) m.
