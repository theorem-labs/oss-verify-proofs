(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5R.P.Z_tr_emitG — the trees family's emit kit at every deflateInit2 geometry (mmap-port,           ; geometry pin,
      the trees kit; beside Z_tr_emit, whose names keep the old sizes)

    Z_tr_emit pins the pending buffer at 65536 bytes in [EM], in the [Wem] footprint and in the [sbf_b0] / [sbf_b1]
    stores.  Here the size is [4 * LB] (pending_buf_size = 4 * lit_bufsize): [EMG LB], [WemG L LB], [sbf_b0G] /
    [sbf_b1G]; [EMG_of_groups] / [EMG_to_groups] go to and from the G groups ([dpendG]); [close_EMG].  Z_tr_emit's
    [open_EM] opens an [EMG] too (its length side goal [0 <= 4 * LB] needs the geometry's range in context).  Every
    other name of Z_tr_emit carries no geometry.  NEW. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                   md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Z_tr_emit.v, source md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_tr_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_tr_rod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_tr_emit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.FillWinModel ubsan_halts.Z.SendModel
  ubsan_halts.Z.BitsModel ubsan_halts.Z.BitsModel2 ubsan_halts.Z.TrSmallModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition EMG (LB : Z) (m : mem) (L : dlay) (s : deflate_state) (PB : arr) (PD : Z) (wbb wbv : word) : Prop :=
  (exists h1 h2 h3 h4 h5, rw_cells psegs m (dl_As L) (eA_cells L s PD h1 h2 h3 h4 h5))
  /\ (exists h0 h1 h2 h3 h4, rw_cells psegs m (dl_As L + 5881) (eD_cells L s wbb wbv h0 h1 h2 h3 h4))
  /\ u8arr psegs m (dl_Ab L) (av8 PB (4 * LB)) /\ arr_len PB = 4 * LB.

Lemma EMG_old : forall m L s PB PD wbb wbv, EMG 16384 m L s PB PD wbb wbv <-> EM m L s PB PD wbb wbv.
Proof. intros. unfold EMG, EM. change (4 * 16384) with 65536. tauto. Qed.

Lemma EMG_of_groups : forall LB m L s, dsA m L s -> dsD m L s -> dpendG m L s -> arr_len (ds_pending_buf s) = 4 * ds_lit_bufsize s ->
  ds_lit_bufsize s = LB -> EMG LB m L s (ds_pending_buf s) (ds_pending s) (wz (ds_bi_buf s)) (wz (ds_bi_valid s)).
Proof.
  intros LB m L s (h1 & h2 & h3 & h4 & h5 & HA) (h0 & g1 & g2 & g3 & g4 & HD) HP LN EL. unfold EMG, dpendG in *. rewrite EL in HP, LN.
  split; [exists h1, h2, h3, h4, h5; exact HA|]. split; [exists h0, g1, g2, g3, g4; exact HD|]. split; [exact HP| exact LN].
Qed.

Lemma EMG_to_groups : forall LB m L s PB PD (wbb wbv : word) BB BV,
  EMG LB m L s PB PD wbb wbv -> le2 wbb = le2 (wz BB) -> le4 wbv = le4 (wz BV) -> ds_lit_bufsize s = LB ->
  dsA m L (upd4 s PB PD BB BV) /\ dsD m L (upd4 s PB PD BB BV) /\ dpendG m L (upd4 s PB PD BB BV).
Proof.
  intros LB m L s PB PD wbb wbv BB BV ((h1 & h2 & h3 & h4 & h5 & HA) & (h0 & g1 & g2 & g3 & g4 & HD) & HP & LN) E2 E4 EL.
  split; [|split].
  - exists h1, h2, h3, h4, h5. exact HA.
  - exists h0, g1, g2, g3, g4. unfold dsD_cells, upd4. dsred. eapply rw_cells_sim; [exact HD|].
    unfold eD_cells. cbn [cells_sim cell_sim]. repeat split; try reflexivity; assumption.
  - unfold dpendG, upd4. dsred. rewrite EL. exact HP.
Qed.

Ltac close_EMG GA GD Gp :=
  unfold EMG; split; [eexists _, _, _, _, _; unfold eA_cells; close_cells GA|];
  split; [eexists _, _, _, _, _; unfold eD_cells; close_cells GD|];
  split; [exact Gp| rewrite ?arr_len_blit, ?arr_len_set, ?arr_len_fill; first [assumption | lia]].

Notation WemG L LB := [(dl_As L, dl_As L + 212); (dl_As L + 5881, dl_As L + 5968); (dl_Ab L, dl_Ab L + 4 * LB)] (only parsing).

Ltac sbf_b0G L LB Gp PB PD nb LO :=
  repeat zs;
  pb_store Gp PB (4 * LB) (dl_Ab L) PD (wrap8 (Z.land nb 255)) ltac:(apply lo8_wrap8_land; exact LO).
Ltac sbf_b1G L LB Gp GD PB PD nb LO :=
  repeat zs; rd_c2 GD 55%nat 1; zs; repeat zs;
  pb_store Gp (arr_set PB PD (wrap8 (Z.land nb 255))) (4 * LB) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 nb) 8)) ltac:(apply hi8_lo16; exact LO).
