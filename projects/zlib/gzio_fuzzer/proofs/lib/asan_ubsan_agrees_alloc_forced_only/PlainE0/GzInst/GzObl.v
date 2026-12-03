(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Ceiling Frame Cells.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd Z_drep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzStackTable.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require GzKeep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzEnv GzMem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzBridgesO.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzD Require Import DrvGzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzW Require DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzI Require IInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzP Require GzLeaf GzClearP GzRewindP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzP Require GzOffsetP GzSeekP.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** The deflate stream relation survives writes that miss its private cells and its five blocks. *)
Lemma gm_zrd_frame : forall b W m m' S d, gm_zrd b m S d -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of gaddr (gm_dblocks d)) ->
  gm_zrd b m' S d.
Proof.
  intros b W m m' S d [(PR & DS & INV) LV] MU WM D1 D2.
  unfold gm_dblocks, DInstance.dblocks, fp_of in D2. cbn [map fst snd] in D2.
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

(** ... and so does the inflate one (IInstance: the light instance). *)
Lemma gm_zri_frame : forall W m m' S i, gm_zri m S i -> munch W m m' -> wmono psegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of gaddr (gm_iblocks i)) ->
  gm_zri m' S i.
Proof. exact gm_zriL_frame. Qed.

Section Own.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** A write inside the owned blocks keeps [genv] and frames the caller (GzEnv's [law_own_write] without the free
    stack). *)
Lemma gm_own_write : forall c s m m' O sp tp lo, genv c s m O sp tp lo ->
  munch (fp_of gaddr O) m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  genv c s m' O sp tp lo /\ gframe c s s m m' sp [].
Proof.
  intros c s m m' O sp tp lo E MU WM MI. apply (g_own_write c s m m' O sp tp lo E); [| exact WM | exact MI].
  eapply munch_weaken; [| exact MU]. intros x [_ H]. exact H.
Qed.

(** A write of the caller's own memory keeps [genv] and the handle, and is the call's whole client footprint
    (GzLeaf's [client_write], batch F7's form: the handle's own blocks, and no caller buffer pending). *)
Lemma gm_client_write : forall c s m m' (f : option (gzst gptr GDS GIS)) file sp tp lo E n,
  genv c s m (owned gm_dblocks gm_iblocks f) sp tp lo -> api_ok f ->
  gzf psegs gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin gm_i_tout gm_dblocks gm_iblocks s m file f ->
  gclient c s sp E n -> munch [(E, E + n)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  genv c s m' (owned gm_dblocks gm_iblocks f) sp tp lo
  /\ gzf psegs gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin gm_i_tout gm_dblocks gm_iblocks s m' file f
  /\ gframe c s s m m' sp [(E, E + n)].
Proof.
  intros c s m m' f file sp tp lo E n Henv API GZF CL MU WM MI'.
  destruct (g_client_write c s m m' _ sp tp lo E n Henv CL MU WM MI') as [Henv' Hfr].
  split; [exact Henv'|]. split; [|exact Hfr].
  destruct f as [g|].
  - eapply GzKeep.gzf_keeps; [exact (DInstance.zrdf_keep _ _) | exact gm_zriL_keep | exact GZF
                             | exact (proj1 (API g eq_refl)) |].
    apply (munch_keeps psegs [(E, E + n)] _ m m' MU WM).
    apply outside_one_of. eapply Forall_impl; [| exact (g_client_sep c s m _ sp tp lo E n Henv CL)].
    intros iv Hiv. cbv beta in Hiv. lia.
  - destruct GZF as [REL OK]. split; [exact REL | exact OK].
Qed.

End Own.

(** A budget fact at [gm_cs] / [gm_xs], by computation. *)
Ltac gm_num := first [ apply Z.leb_le; vm_compute; reflexivity
                     | intros cf; destruct cf; apply Z.leb_le; vm_compute; reflexivity ].

(** A section hypothesis of an API proof, at the instance: an env or frame law, a stream relation's keep or frame
    law, a callee's bridge, the record's monad, or a stack fact. *)
Ltac gm_hyp :=
  first [ solve [intros; reflexivity]
        | exact g_frame_refl | exact g_mem_inv | exact gm_zrd_frame | exact gm_zri_frame
        | exact g_client_sep | exact gm_own_write | exact gm_client_write | exact g_env_laws | exact g_owned_slack
        | exact (DInstance.zrdf_keep _ _) | exact gm_zriL_keep
        | solve [eapply br_lseek; gm_num] | solve [eapply g_free_spec; gm_num] | solve [eapply g_malloc_spec; gm_num]
        | solve [gm_num] ].

Section Obl.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.

Local Notation gops := (ggops gm_strerror vsnprintf gm_d_init2 gm_d_deflate gm_d_reset gm_d_params gm_d_end
                                gm_i_init2 gm_i_inflate gm_i_reset gm_i_end).
Local Notation stack_of := (gzio_stack_of gm_cs gm_xs).

Lemma gm_ob_gztell : gztell_stmt psegs gops gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                       gm_i_tout gm_dblocks gm_iblocks genv gframe.
Proof. eapply GzLeaf.gztell_ok. all: gm_hyp. Qed.

Lemma gm_ob_gzeof : gzeof_stmt psegs gops gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                      gm_i_tout gm_dblocks gm_iblocks genv gframe.
Proof. eapply GzLeaf.gzeof_ok. all: gm_hyp. Qed.

Lemma gm_ob_gzbuffer : gzbuffer_stmt psegs gops gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                         gm_i_tout gm_dblocks gm_iblocks genv gframe.
Proof. eapply GzLeaf.gzbuffer_ok. all: gm_hyp. Qed.

Lemma gm_ob_gzerror : gzerror_stmt psegs gops gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                        gm_i_tout gm_dblocks gm_iblocks genv gframe gclient.
Proof. eapply GzLeaf.gzerror_ok. all: gm_hyp. Qed.

Lemma gm_ob_gzoffset : gzoffset_stmt psegs gops gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                         gm_i_tout gm_dblocks gm_iblocks genv gframe.
Proof. eapply GzOffsetP.gzoffset_ok with (cstack_of := gm_cs). all: gm_hyp. Qed.

Lemma gm_ob_gzclearerr : gzclearerr_stmt psegs gops gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                           gm_i_tout gm_dblocks gm_iblocks genv gframe.
Proof. eapply GzClearP.gzclearerr_ok with (cstack_of := gm_cs). all: gm_hyp. Qed.

Lemma gm_ob_gzrewind : gzrewind_stmt psegs gops gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                         gm_i_tout gm_dblocks gm_iblocks genv gframe.
Proof. eapply GzRewindP.gzrewind_ok with (cstack_of := gm_cs). all: gm_hyp. Qed.

(** The stream relations' keep laws (DInstance / IInstance). *)
Lemma gm_ob_zrd_keep : zrd_keep_law psegs gaddr gm_zrd gm_dblocks.
Proof. exact (DInstance.zrdf_keep _ _). Qed.

Lemma gm_ob_zri_keep : zri_keep_law psegs gaddr gm_zri gm_iblocks.
Proof. exact gm_zriL_keep. Qed.

(** gzseek: one jump to gzseek64, which calls gzrewind ([GzRewindP.gzrewind_x_ok] at the instance). *)
Lemma gm_ob_gzseek : gzseek_stmt psegs gops gzio_pc stack_of gaddr gm_zrd gm_zri gm_d_tin gm_d_tout gm_i_tin
                       gm_i_tout gm_dblocks gm_iblocks genv gframe.
Proof.
  eapply GzSeekP.gzseek_ok.
  all: first [ gm_hyp | solve [eapply GzRewindP.gzrewind_x_ok with (cstack_of := gm_cs); gm_hyp] ].
Qed.

End Obl.
