(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import Tac Ceiling Frame Cells Mem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzI Require IInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require Import UImage GzPcU.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzU Require UCallees UGzKeep UGzLeaf UGzClear UGzOffset UGzRewind UGzSeek.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUInst Require Import UEnv UMem UStackTable UBudgets UZri.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzUInst Require UBridgesO.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** A budget fact at [ucs] / [uxs], by computation. *)
Ltac ub_num := first [ apply Z.leb_le; vm_compute; reflexivity
                     | intros cf; destruct cf; apply Z.leb_le; vm_compute; reflexivity ].

Section Obl.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Context {DS : Type}.
(** The zlib model functions (image-free; GzInst/GzModels' at the U top). *)
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> M GSt Z.
Variable i_init2 : M GSt (gptr + Z).
Variable i_inflate : gptr -> list Z -> Z -> M GSt (gptr * Z * list Z * Z * option (list Z)).
Variable i_reset : gptr -> gptr.
Variable i_end : gptr -> M GSt Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variables (d_tin d_tout : DS -> Z).
Variable dblocks : DS -> list (gptr * Z).
Hypothesis ZRD_KEEP : zrd_keep_law usegs gaddr zrd dblocks.
Hypothesis ZRD_FRAME : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of gaddr (dblocks d)) ->
  zrd b m' S d.

Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
                                i_end).
Local Notation stack_of := (gzio_stack_of_u ucs uxs).
Local Notation iblocks := IInstance.iblocks.
Local Notation i_tin := IInstance.i_tin.
Local Notation i_tout := IInstance.i_tout.

(** lseek at usegs: UBridgesO.br_lseek (U7's musl lseek on U). *)
Lemma uo_lseek : UCallees.lseek_cspec gops ucs gaddr genv gframe.
Proof. apply UBridgesO.br_lseek. ub_num. Qed.

(** A write inside the owned blocks keeps [genv] and frames the caller (UEnv's [g_own_write] without the free
    stack). *)
Lemma uo_own_write : forall c s m m' O sp tp lo, genv c s m O sp tp lo ->
  munch (fp_of gaddr O) m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  genv c s m' O sp tp lo /\ gframe c s s m m' sp [].
Proof.
  intros c s m m' O sp tp lo E MU WM MI. apply (g_own_write c s m m' O sp tp lo E); [| exact WM | exact MI].
  eapply munch_weaken; [| exact MU]. intros x [_ H]. exact H.
Qed.

(** A write of the caller's own memory keeps [genv] and the handle, and is the call's whole client footprint. *)
Lemma uo_client_write : forall c s m m' (f : option (gzst gptr DS gptr)) file sp tp lo E n,
  genv c s m (owned dblocks iblocks f) sp tp lo -> api_ok f ->
  gzf usegs gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks iblocks s m file f ->
  gclient c s sp E n -> munch [(E, E + n)] m m' -> wmono usegs m m' -> mem_inv usegs m' ->
  genv c s m' (owned dblocks iblocks f) sp tp lo
  /\ gzf usegs gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks iblocks s m' file f
  /\ gframe c s s m m' sp [(E, E + n)].
Proof.
  intros c s m m' f file sp tp lo E n Henv API GZF CL MU WM MI'.
  destruct (g_client_write c s m m' _ sp tp lo E n Henv CL MU WM MI') as [Henv' Hfr].
  split; [exact Henv'|]. split; [|exact Hfr].
  destruct f as [g|].
  - eapply UGzKeep.gzf_keeps; [exact ZRD_KEEP | exact zriU_keep | exact GZF | exact (proj1 (API g eq_refl)) |].
    apply (munch_keeps usegs [(E, E + n)] _ m m' MU WM).
    apply outside_one_of. eapply Forall_impl; [| exact (g_client_sep c s m _ sp tp lo E n Henv CL)].
    intros iv Hiv. cbv beta in Hiv. lia.
  - destruct GZF as [REL OK]. split; [exact REL | exact OK].
Qed.

(** A section hypothesis of a U walk, at the instance. *)
Ltac uo_hyp :=
  first [ solve [intros; reflexivity]
        | exact g_frame_refl | exact g_mem_inv | exact ZRD_FRAME | exact zriU_frame
        | exact g_client_sep | exact uo_own_write | exact uo_client_write | exact g_env_laws | exact g_owned_slack
        | exact g_owned_align | exact ZRD_KEEP | exact zriU_keep | exact uo_lseek
        | solve [eapply g_free_spec; ub_num] | solve [eapply g_malloc_spec; ub_num]
        | solve [ub_num] ].

Lemma uob_gztell : gztell_stmt usegs gops gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks iblocks
  genv gframe.
Proof. eapply UGzLeaf.gztell_ok_u. all: uo_hyp. Qed.

Lemma uob_gzeof : gzeof_stmt usegs gops gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks iblocks
  genv gframe.
Proof. eapply UGzLeaf.gzeof_ok_u. all: uo_hyp. Qed.

Lemma uob_gzbuffer : gzbuffer_stmt usegs gops gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe.
Proof. eapply UGzLeaf.gzbuffer_ok_u. all: uo_hyp. Qed.

(** gzerror at [aclient gclient] (UGzLeaf: UBSan checks [errnum]'s 4-alignment; the harness's [errnum] is an [int]
    on its stack). *)
Lemma uob_gzerror : gzerror_stmt usegs gops gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe (UGzLeaf.aclient gclient).
Proof. eapply UGzLeaf.gzerror_ok_u. all: uo_hyp. Qed.

Lemma uob_gzclearerr : gzclearerr_stmt usegs gops gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe.
Proof. eapply UGzClear.gzclearerr_ok with (cstack_of := ucs). all: uo_hyp. Qed.

Lemma uob_gzoffset : gzoffset_stmt usegs gops gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe.
Proof. eapply UGzOffset.gzoffset_ok with (cstack_of := ucs). all: uo_hyp. Qed.

Lemma uob_gzrewind : gzrewind_stmt usegs gops gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks
  iblocks genv gframe.
Proof. eapply UGzRewind.gzrewind_ok with (cstack_of := ucs). all: uo_hyp. Qed.

(** gzseek: one jump to gzseek64, which calls gzrewind ([UGzRewind.gzrewind_x_ok] at the instance). *)
Lemma uob_gzseek : gzseek_stmt usegs gops gzio_pc_u stack_of gaddr zrd zriU d_tin d_tout i_tin i_tout dblocks iblocks
  genv gframe.
Proof.
  eapply UGzSeek.gzseek_ok.
  all: first [ uo_hyp | solve [eapply UGzRewind.gzrewind_x_ok with (cstack_of := ucs); uo_hyp] ].
Qed.

(** The inflate stream's keep law (UZri). *)
Lemma uob_zri_keep : zri_keep_law usegs gaddr zriU iblocks.
Proof. exact zriU_keep. Qed.

End Obl.
