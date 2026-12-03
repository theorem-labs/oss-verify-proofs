(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Ceiling Frame Cells Mem Image.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require Import Zlib_iface Z_dview Z_drep Z_dkit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzC3 Require Import GzPrintf GzVsOf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzI Require IInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzW Require DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.U Require F_fpglue.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require UGzLeaf.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUInst Require Import UEnv UMem UStackTable UBudgets UZri.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUInst Require UObl UOblAll UOblC11 UOblPfs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUC3 Require UFmtFC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzDA Require Br_qzd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUW Require UW_DInstance UW_Br_qz UW_DInit2Spec UW_DSpecsI UW_DPSpecsI.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUD Require Import UTop UModels.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation VS := (gvs_of F_fpglue.FPP_gz).
Local Notation ZRD := (UW_DInstance.zrdf gaddr Br_qzd.dinvq).

(** A budget fact at [ucs] / [uxs], by computation (UObl's). *)
Local Ltac ub_num := first [ apply Z.leb_le; vm_compute; reflexivity
                           | intros cf; destruct cf; apply Z.leb_le; vm_compute; reflexivity ].

(** The deflate stream relation survives writes that miss its private cells and its five blocks (GzInst/GzObl's
    gm_zrd_frame, over U's kit). *)
Lemma u_zrd_frame : forall b W m m' S d, ZRD b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of gaddr (DInstance.dblocks d)) ->
  ZRD b m' S d.
Proof.
  intros b W m m' S d [(PR & DS & INV) LV] MU WM D1 D2.
  unfold DInstance.dblocks, fp_of in D2. cbn [map fst snd] in D2.
  apply Forall_cons_iff in D2 as [Ds D2]. apply Forall_cons_iff in D2 as [Dw D2].
  apply Forall_cons_iff in D2 as [Dp D2]. apply Forall_cons_iff in D2 as [Dh D2].
  apply Forall_cons_iff in D2 as [Db _].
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

Section Um.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable gfuel : nat.

(** UEnv's frame-local law, out of its env_laws record. *)
Lemma u_frame_local : law_frame_local usegs genv gframe.
Proof. destruct g_env_laws as (_ & _ & _ & _ & _ & _ & _ & L & _). exact L. Qed.

Local Notation GOPS := (gzops um_strerror VS um_d_init2 um_d_deflate um_d_reset um_d_params um_d_end um_i_init2
                                um_i_inflate um_i_reset um_i_end).

(* dispatched on the goal's head *)
Local Ltac ud :=
  lazymatch goal with
  | |- law_mem_inv _ _ => exact g_mem_inv
  | |- law_stk _ _ => exact g_stk
  | |- law_stack_sep _ _ => exact g_stack_sep
  | |- law_perm _ => exact g_perm
  | |- law_own_write _ _ _ _ => exact g_own_write
  | |- law_push _ _ _ => exact g_push
  | |- law_pop _ _ => exact g_pop
  | |- law_frame_local _ _ _ => exact u_frame_local
  | |- law_frame_refl _ => exact g_frame_refl
  | |- law_frame_trans _ => exact g_frame_trans
  | |- law_frame_mono _ => exact g_frame_mono
  | |- law_frame_above _ => exact g_frame_above
  | |- law_heap_below _ _ => exact g_heap_below
  | |- law_heap_img _ _ _ _ => exact g_heap_img
  | |- law_lo_img _ _ => exact g_lo_img
  | |- law_sp_bound _ => exact g_sp_bound
  | |- law_relro _ _ _ => exact g_relro
  | |- law_owned_align _ _ => exact g_owned_align
  | |- gfresh_spec _ _ _ => eapply g_fresh_spec
  | |- malloc_spec _ _ _ _ _ _ _ => eapply g_malloc_spec; ub_num
  | |- free_spec _ _ _ _ _ _ _ => eapply g_free_spec; ub_num
  | |- _ <= _ => ub_num
  | |- _ = _ => reflexivity
  | |- _ => first [ exact g_owned_pos | exact UW_Br_qz.dinvq_init | (intros; reflexivity) ]
  end.

Lemma u_dinit : dinit2_spec usegs GOPS gzio_callee_pc_u ucs gaddr ZRD um_d_tin um_d_tout um_dblocks genv gframe.
Proof. (eapply UW_DInit2Spec.dinit2_spec_ok; ud). Qed.

Lemma u_defl : deflate_spec usegs GOPS gzio_callee_pc_u ucs gaddr ZRD um_d_tin um_d_tout um_dblocks genv gframe.
Proof. (eapply UW_DSpecsI.deflate_spec_i; ud). Qed.

Lemma u_dreset : dreset_spec usegs GOPS gzio_callee_pc_u ucs gaddr ZRD um_d_tin um_d_tout um_dblocks genv gframe.
Proof. (eapply UW_DSpecsI.dreset_spec_i; ud). Qed.

Lemma u_dend : dend_spec usegs GOPS gzio_callee_pc_u ucs gaddr ZRD um_dblocks genv gframe.
Proof. (eapply UW_DSpecsI.dend_spec_i; ud). Qed.

Lemma u_dparams : dparams_spec usegs GOPS gzio_callee_pc_u ucs gaddr ZRD um_d_tin um_d_tout um_dblocks genv gframe.
Proof. (eapply UW_DPSpecsI.dparams_spec_i; ud). Qed.

(** A premise of a U9 obligation lemma at UModels' instance. *)
Local Ltac uo :=
  lazymatch goal with
  | |- zrd_keep_law _ _ _ _ => exact (UW_DInstance.zrdf_keep gaddr Br_qzd.dinvq)
  | |- zrd_weak_law _ => exact (UW_DInstance.zrdf_weak gaddr Br_qzd.dinvq)
  | |- dinit2_spec _ _ _ _ _ _ _ _ _ _ _ => exact u_dinit
  | |- deflate_spec _ _ _ _ _ _ _ _ _ _ _ => exact u_defl
  | |- dreset_spec _ _ _ _ _ _ _ _ _ _ _ => exact u_dreset
  | |- dend_spec _ _ _ _ _ _ _ _ _ => exact u_dend
  | |- dparams_spec _ _ _ _ _ _ _ _ _ _ _ => exact u_dparams
  | |- _ = _ => reflexivity
  | |- _ => first [ exact u_zrd_frame | (intros; reflexivity) ]
  end.

Theorem um_obl : um_obligations VS gfuel ZRD.
Proof.
  unfold um_obligations. constructor.
  - (eapply UOblAll.ua_gzopen; uo).
  - (eapply UOblAll.ua_gzclose; uo).
  - exact (UW_DInstance.zrdf_keep gaddr Br_qzd.dinvq).
  - exact UOblAll.ua_zri_keep.
  - (eapply UOblAll.ua_gztell; uo).
  - (eapply UOblAll.ua_gzeof; uo).
  - (eapply UOblAll.ua_gzoffset; uo).
  - (eapply UOblAll.ua_gzclearerr; uo).
  - (eapply UOblAll.ua_gzrewind; uo).
  - (eapply UOblAll.ua_gzflush; uo).
  - (eapply UOblAll.ua_gzputc; uo).
  - (eapply UOblAll.ua_gzsetparams; uo).
  - (eapply UOblAll.ua_gzputs; uo).
  - (eapply UOblAll.ua_gzfwrite; uo).
  - (eapply UOblAll.ua_gzbuffer; uo).
  - (eapply UOblAll.ua_gzseek; uo).
  - (eapply UOblAll.ua_gzerror; uo).
  - (eapply UOblAll.ua_gzgetc; uo).
  - (eapply UOblAll.ua_gzgetc_; uo).
  - (eapply UOblAll.ua_gzdirect; uo).
  - (eapply UOblAll.ua_gzungetc; uo).
  - (eapply UOblAll.ua_gzread; uo).
  - (eapply UOblAll.ua_gzgets; uo).
  - (eapply UOblAll.ua_gzfread; uo).
  - (eapply UOblC11.uob_gzprintf; uo).
  - (eapply UOblPfs.ua_pfs; uo).
  - exact UFmtFC.fmt_f_at_u.
  - exact UFmtFC.fmt_c_at_u.
Qed.

End Um.
