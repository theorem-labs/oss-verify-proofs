(** * MgU.GzInst.GzZrdU — the minigzip instance's deflate stream relation at MU (              , 2026-11-04; TL
(* sizeof_args: 5952 -> 5968 (zl14-ubsan) *)
      04:57Z item 1: "an MU zrd ... zrdU with its keep / frame laws ... U6's write fields state at it"; r2 05:3xZ)

    [gr_zrdU] is GzModelsRS's [gr_zrd] (DInstance.zrdf gaddr Br_qzd.dinvq) read at MU: U2's GzUW/UW_DInstance [zrdf]
    (U/Z_drep's private cells with MU's zcalloc / zcfree 0x1c400 / 0x1c410, U/Z_drep's [DST], [usegs]).  r2 bases it on
    UW_DInstance (U2's cone) instead of r1's MgU/GzW/DInstanceU, because the UBSan deflate callee contracts
    (GzUW/UW_DSpecsI, UW_DInit2Spec) are stated at UW_DInstance's [zrdf]: at r1's relation they would need a bridge
    between two kits' [DST] records.  [gr_zrdEU] is GzErrMgE's "some flag" [gr_zrdE] over it.  The laws are stated word
    for word as U6's [up_zrd_keep] / [up_zrd_frame] / [up_zrdE_keep] fields, at GzModelsRS's [gr_dblocks]
    (DInstance.dblocks, which names no image).  No Axiom, no Admitted.  NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Cells Step Frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Z_kit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.U Require Import Z_dview Z_drep Z_dkit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzModelsRS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Br_qzd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require DInstance.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzUW Require UW_DInstance.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** The deflate stream relation at MU. *)
Definition gr_zrdU : bool -> mem -> Z -> GDS -> Prop := UW_DInstance.zrdf gaddr Br_qzd.dinvq.

(** "Some flag" over it (GzErrMgE's [gr_zrdE] at MU). *)
Definition gr_zrdEU : bool -> mem -> Z -> GDS -> Prop := fun _ m0 S d => exists b, gr_zrdU b m0 S d.

Lemma grU_zrd_keep : zrd_keep_law ImageU.usegs gaddr gr_zrdU gr_dblocks.
Proof. exact (UW_DInstance.zrdf_keep gaddr Br_qzd.dinvq). Qed.

Lemma grU_zrd_weak : zrd_weak_law gr_zrdU.
Proof. exact (UW_DInstance.zrdf_weak gaddr Br_qzd.dinvq). Qed.

(** The stream relation survives writes that miss its private cells and its five blocks (GzModelsRSW's
    [grW_zrd_frame] at MU). *)
Lemma grU_zrd_frame : forall b W (m m' : mem) S d, gr_zrdU b m S d -> munch W m m' -> wmono ImageU.usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of gaddr (gr_dblocks d)) -> gr_zrdU b m' S d.
Proof.
  intros b W m m' S d [(PR & DS & INV) LV] MU WM D1 D2.
  unfold gr_dblocks, DInstance.dblocks, fp_of in D2. cbn [map fst snd] in D2.
  apply Forall_cons_iff in D2 as [Ds D2]. apply Forall_cons_iff in D2 as [Dw D2].
  apply Forall_cons_iff in D2 as [Dp D2]. apply Forall_cons_iff in D2 as [Dh D2].
  apply Forall_cons_iff in D2 as [Db _].
  cbn [fst snd] in Ds, Dw, Dp, Dh, Db.
  replace (gaddr (DInstance.dd_s d) + 5968 - gaddr (DInstance.dd_s d)) with 5968 in Ds by lia.
  replace (gaddr (DInstance.dd_w d) + 65536 - gaddr (DInstance.dd_w d)) with 65536 in Dw by lia.
  replace (gaddr (DInstance.dd_p d) + 65536 - gaddr (DInstance.dd_p d)) with 65536 in Dp by lia.
  replace (gaddr (DInstance.dd_h d) + 65536 - gaddr (DInstance.dd_h d)) with 65536 in Dh by lia.
  replace (gaddr (DInstance.dd_b d) + 65536 - gaddr (DInstance.dd_b d)) with 65536 in Db by lia.
  split; [split; [| split; [| exact INV]] | exact LV].
  - destruct PR as (p3 & resv & PR). exists p3, resv.
    eapply rw_cells_transport; [exact PR | exact MU | exact WM |].
    unfold zs_priv_cells. cbn [cells_size csize Nat.add]. change (Z.of_nat 64) with 64.
    unfold ZSTREAM_PUB, ZSTREAM_SIZE in D1. exact D1.
  - eapply DST_agree; [exact DS |].
    eapply ag_blocks_munch; [exact (st_lay _ _ _ _ DS) | exact MU | exact WM | exact Ds | exact Dw | exact Dp
                            | exact Dh | exact Db].
Qed.

Lemma grU_zrdE_keep : zrd_keep_law ImageU.usegs gaddr gr_zrdEU gr_dblocks.
Proof. intros b m m' S d [b0 H] K. exists b0. exact (grU_zrd_keep b0 m m' S d H K). Qed.

Lemma grU_zrdE_frame : forall b W (m m' : mem) S d, gr_zrdEU b m S d -> munch W m m' -> wmono ImageU.usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of gaddr (gr_dblocks d)) -> gr_zrdEU b m' S d.
Proof. intros b W m m' S d [b0 H] MU WM D1 D2. exists b0. exact (grU_zrd_frame b0 W m m' S d H MU WM D1 D2). Qed.
