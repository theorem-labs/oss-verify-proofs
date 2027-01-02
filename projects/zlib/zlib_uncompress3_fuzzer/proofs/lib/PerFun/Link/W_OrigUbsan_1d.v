(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_ntf_F.v (lines 116-180: the statement
   of rntf_top) at theorem-labs/oss-verify-proofs@07c9dc0b0c67: its lemma rntf_top with its statement in a module of the
   file's name, proved from the walk of nontrivial_free (zshared/P10.v's fw_ntf_top) with the plain build's values,
   nontrivial_free's code checked by computation (zshared/CodeAt.v) and the walk's hypotheses closed by today's kit
   theorems and facts of the plain build; its Requires at the top of this file and its imports inside its module; the
   source's other lemmas, rntf_seq and zeros32_cells, are in zshared/P10.v (rntf_seq as fw_ntf_seq). *)
(* Modified by Theorem Labs, 2026-12: the text of
   projects/zlib/checksum_fuzzer/proofs/lib/Link/W_Plain_1d.v, sha256
   7f747de41d7ebcc9cd4772d16c6c893887949999b00b1f90d765274db37c8bfc,
   moved to the UBSan build (each address is this build's, as a name of Symbols.Ubsan or as a number; the module paths
   Plain are PlainUT, and PlainU0 for the image, but Plain/RunDraw.v stays); its first comment is new, and the comments
   that say reloc14 are left out, and 2 others name this build; it takes the place of the removed file
   PlainUT/RF_ntf_F.v. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it
   loads. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/Link/W_Ubsan_1d.v, SHA-256
   45c1aa6d681defc4118ac62d85f1b4b321aa8542484ea76d7a4c04d80d360e39; Link/W_Ubsan_1d.v for the UBSan program without the
   zlib patch: its image, the names and addresses of its functions and data; names of files that are joined now;
   comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/Link/W_OrigUbsan_1d.v,
   SHA-256 8cec0a29e2c518d13ab0166eb2564aef52262945489bc08376bcf6d490838b49; with the module paths and addresses of this
   target. *)
(* The text of Link/W_Ubsan_1d.v
   for the UBSan program without the zlib patch: that program's image, names and addresses. *)
(** The UBSan build's nontrivial_free: the walk of zshared/P10.v at this build's addresses.
    Link/W_Plain_1d.v holds the same for the plain build. *)
From Stdlib Require ZArith.
From Stdlib Require NArith.
From Stdlib Require List.
From Stdlib Require Lia.
From Stdlib Require Bool.
From stdpp Require gmap.
From LinuxProcessSemantics.LinuxProcessSem Require BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem Require MemImageType.
From LinuxProcessSemantics.LinuxProcessSem Require State.
From LinuxProcessSemantics.LinuxProcessSem Require Run.
From LinuxProcessSemantics.Riscv Require Prelude.
From LinuxProcessSemantics.Riscv Require Instr.
From LinuxProcessSemantics.Riscv Require Decode.
From LinuxProcessSemantics.Riscv Require DecodeC.
From LinuxProcessSemantics.Riscv Require Sem.
From LinuxProcessSemantics.Riscv Require Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc Require
  MallocFacts_BpresAnd13More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc Require
  MallocKit_A3AndF_malloc_entry.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigUbsan Require
  RF_ntf_EAnd4More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require P10.

Module RF_ntf_F.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac
  RegsEquivAnd2More.Image
  MachineStepsAndNumberGoals.ZBridge
  SysStepAndMonadX.SysStep
  WalkAndLiaTier0U.Walk
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Arr.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.SFModel.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigUbsan.PImg.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc.F_malloc_free
  MallocFacts_BpresAnd13More.F_malloc_fast
  MallocKit_B3And4More.MallocModel_B
  MallocKit_B3And4More.F_ntf_B
  MallocFacts_BpresAnd13More.F_ntf_F
  MallocKit_A3AndF_malloc_entry.MallocKit_A3.
Import RMallocRepAnd2More.RMallocRep
  RMallocRepAnd2More.RMallocTree
  RMallocRepAnd2More.RMallocKit_B
  RF_am_KAnd2More.RMallocKit_B3
  RF_ntf_EAnd4More.RF_ntf_A.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.STree
  MallocAnd3More.Malloc
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.MallocCtrl.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain.RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
Section CANSEC1. Context {rc : runConstT}.
Lemma rntf_top : forall (ra sp gp tp t0 t1 t2 s0 s1 a1 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
  F fc
    (m0 m : word -> option byte) (junk : list byte) (raw s0o s1o s2o s3o : word) st0 st (g p : aptr) (sc lo : Z),
  let mr := get_meta_rec st g in
  rmrep st m -> mem_inv psegs m -> meta_slot st g -> mw_ok mr ->
  sc = m_sizeclass mr -> m_mem mr = Some p -> m_maplen mr <> 0 ->
  0 <= c_seq (ctx st) < 256 ->
  fm_facts st g ->
  s1 = Z_to_bv 64 RSSP_GUARD ->
  s_regions st = s_regions st0 -> s_shadow st = s_shadow st0 -> s_groups st = s_groups st0 ->
  munch [(bv_unsigned sp - 96, bv_unsigned sp); (RCTX, RCTX + 928)] m0 m -> wmono psegs m0 m ->
  rw_cells psegs m (bv_unsigned sp + -96) (rntf_frame junk s3o s2o s1o s0o raw) ->
  stk psegs m lo (bv_unsigned sp + -96) -> ATOP <= lo -> lo <= bv_unsigned sp - 96 ->
  evt psegs (rntf_ret_post raw sp gp tp s0o s1o s2o s3o s4 s5 s6 s7 s8 s9 s10 s11 F fc lo st0 m0
               (fm_st (record_seq sc (step_seq st)) g) (Z_to_bv 64 (conc st p)) (Z_to_bv 64 (m_maplen mr * 4096)))
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -96)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (conc st g)) (Z_to_bv 64 sc)
        (wz (meta_word mr)) a3 a4 a5 a6 a7 (Z_to_bv 64 RCTX) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x1ace0) fc None m (seg_rom psegs)).
Proof using rc.
  (* nontrivial_free's code at the UBSan image: a ground boolean computation *)
  assert (NC : OffsetPairAnd3More.CodeAt.code_ok psegs Symbols.OrigUbsan.s_nontrivial_free
                 (P9CodeAnd13More.P10Code.nontrivial_free_items RGOT_SSP RCTX Symbols.OrigUbsan.s___malloc_size_classes
                   Symbols.OrigUbsan.s_get_meta
                    Symbols.OrigUbsan.s___stack_chk_fail_local))
    by (apply OffsetPairAnd3More.CodeAt.code_okb_sound; vm_compute; reflexivity).
  destruct NC as [ZCN ZOKN].
  (* the walk, with the UBSan build's values; each kit Hypothesis closes by one exact (comment: the Hypothesis) *)
  eapply (@P10.fw_ntf_top psegs)
    with (s_nontrivial_free := Symbols.OrigUbsan.s_nontrivial_free) (s___malloc_context := RCTX)
         (IMG_LO := Symbols.OrigUbsan.Sec.s_rodata - 0x298) (SEG_TOP := Symbols.OrigUbsan.Seg.top) (RSSP := RSSP_GUARD)
         (RATP := RATP) (s___malloc_lock := RMLOCK) (RRETP := rntf_ret_post);
    first
    [ exact ZCN | exact ZOKN
    | exact rmeta_slot_bounds (* H_meta_bounds *)
    | exact rmrep_meta_chunk (* H_meta_chunk *)
    | exact rpres_except_of_munch_cov (* H_munch_cov *)
    | exact rfree_fp_stack (* H_fp_stack *)
    | exact rmrep_transport_high (* H_transport_high *)
    | exact rpres_except_trans (* H_pres_trans *)
    | exact rmrep_put_meta_frame (* H_put_meta_frame *)
    | exact rfree_fp_meta (* H_fp_meta *)
    | exact rfree_fp_ctx (* H_fp_ctx *)
    | exact rmrep_ctx_frameW (* H_ctx_frameW *)
    | exact rmrep_set_seq (* H_set_seq *)
    | exact rmrep_set_unmap_seq (* H_set_unmap_seq *)
    | exact rmrep_seq_read (* H_seq_read *)
    | exact rpres_except_mono (* H_pres_mono *)
    | exact rfree_fp_mono (* H_fp_mono *)
    | exact MallocFacts_BpresAnd13More.F_ntf_F.fm_facts_ctx (* H_fm_facts_ctx *)
    | exact MallocFacts_BpresAnd13More.F_ntf_F.seq_range_test (* H_seq_range_test *)
    | exact MallocFacts_BpresAnd13More.F_ntf_F.unmap_seqs_empty (* H_unmap_seqs_empty *)
    | intros st m MR; exact (proj2 (proj2 (proj2 (proj2 (proj1 (proj2 (proj2 MR))))))) (* H_guard *)
    | intros st m MR; exact (proj1 (proj1 (proj2 MR))) (* H_ctx_head *)
    | intros st m MR; exact (proj1 (proj2 (proj2 (proj2 (proj1 (proj2 MR)))))) (* H_unmap_seqs *)
    | intros st m MR; exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj1 (proj2 MR))))))) (* H_ctx_tail *)
    | lazymatch goal with |- _ && _ = true => vm_compute; reflexivity end (* H_ord *)
    | reflexivity (* H_rretp *) ].
Qed.
End CANSEC1.
End RF_ntf_F.
