(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: its Require sentence loads asan_agrees_alloc_forced_only/Lib/PropExec.v,
   asan_agrees_alloc_forced_only/Lib/MState.v, asan_agrees_alloc_forced_only/Lib/Mem.v and
   asan_agrees_alloc_forced_only/Lib/Image.v in place of deleted copies of the same code; lia's entry points first run
   ZArithSel's hypothesis selection (Local redefinitions after its Requires). Addresses of this build written as names
   of its symbol module, Symbols.Classifier. *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: its Require sentences load asan_agrees_alloc_forced_only/Lib/Arr.v,
   asan_agrees_alloc_forced_only/Lib/Bytes.v and asan_agrees_alloc_forced_only/Common/StrFun.v in place of
   deleted copies of the same code (the sentence is split, its names in the same order); lia's entry points first run
   ZArithSel's hypothesis selection (Local redefinitions after its Requires). Addresses of this build written as names
   of its symbol module, Symbols.Classifier, with offsets. *)
(* Modified by Theorem Labs, 2026-12: 12 Local redefinitions of tactics from Stdlib's Zify and PreOmega and
   from asan_agrees_alloc_forced_only's Lib/Step.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: its Require sentences load asan_agrees_alloc_forced_only/Lib/Arr.v and
   asan_agrees_alloc_forced_only/Common/StrFun.v in place of deleted copies of the same code (the sentence is
   split, its names in the same order); lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires). Addresses of this build written as names of its symbol module, Symbols.Classifier,
   with offsets. *)
(* Modified by Theorem Labs, 2026-12: its Require sentences load asan_agrees_alloc_forced_only/Lib/Arr.v,
   asan_agrees_alloc_forced_only/Lib/Bytes.v, asan_agrees_alloc_forced_only/Lib/ITree.v,
   asan_agrees_alloc_forced_only/Lib/Nodes.v, asan_agrees_alloc_forced_only/Lib/Decode.v,
   asan_agrees_alloc_forced_only/Lib/RegsEquiv.v and asan_agrees_alloc_forced_only/Common/StrFun.v in place of
   deleted copies of the same code (the sentence is split, its names in the same order); lia's entry points first run
   ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise. Addresses of this build
   written as names of its symbol module, Symbols.Classifier, with offsets. *)
(* Modified by Theorem Labs, 2026-12: 10 Local redefinitions of tactics from Stdlib's Zify and PreOmega and
   from asan_agrees_alloc_forced_only's Lib/Step.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: its Require sentences load asan_agrees_alloc_forced_only/Lib/Arr.v,
   asan_agrees_alloc_forced_only/Lib/Bytes.v, asan_agrees_alloc_forced_only/Lib/ITree.v,
   asan_agrees_alloc_forced_only/Lib/Nodes.v, asan_agrees_alloc_forced_only/Lib/Decode.v,
   asan_agrees_alloc_forced_only/Lib/RegsEquiv.v, asan_agrees_alloc_forced_only/Lib/InitMem.v and
   asan_agrees_alloc_forced_only/Common/StrFun.v in place of deleted copies of the same code (the sentence is
   split, its names in the same order); lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 10 section
   lemmas. Addresses of this build written as names of its symbol module, Symbols.Classifier, with offsets. *)
(* Modified by Theorem Labs, 2026-12: the walk of __init_libc (rinit_libc_spec) is made once for kernels with and
   without CONFIG_RSEQ up to the auxiliary-vector pair that only a CONFIG_RSEQ kernel has, and the case split comes
   there; before, this whole walk was made twice; 1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: its Require sentences load asan_agrees_alloc_forced_only/Lib/Arr.v,
   asan_agrees_alloc_forced_only/Lib/Bytes.v, asan_agrees_alloc_forced_only/Lib/ITree.v,
   asan_agrees_alloc_forced_only/Lib/Nodes.v, asan_agrees_alloc_forced_only/Lib/Decode.v,
   asan_agrees_alloc_forced_only/Lib/RegsEquiv.v, asan_agrees_alloc_forced_only/Lib/InitMem.v,
   asan_agrees_alloc_forced_only/Lib/RunConst.v and asan_agrees_alloc_forced_only/Common/StrFun.v in place of
   deleted copies of the same code (the sentence is split, its names in the same order); lia's entry points first run
   ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof using lines that
   clear unused section variables on 5 section lemmas. Addresses of this build written as names of its symbol module,
   Symbols.Classifier, with offsets. *)
(* Modified by Theorem Labs, 2026-12: its Require line loads asan_agrees_alloc_forced_only/FO/FOCore.v, word for word
   the text of this library's ClsW/FO/FOCore.v, which is deleted; its Require sentences load
   asan_agrees_alloc_forced_only/Lib/PropExec.v, asan_agrees_alloc_forced_only/Lib/MState.v,
   asan_agrees_alloc_forced_only/Lib/Frame.v, asan_agrees_alloc_forced_only/Lib/Exec.v,
   asan_agrees_alloc_forced_only/Lib/ITree.v, asan_agrees_alloc_forced_only/Lib/Nodes.v,
   asan_agrees_alloc_forced_only/Lib/RegsEquiv.v, asan_agrees_alloc_forced_only/Lib/FP.v,
   asan_agrees_alloc_forced_only/Lib/InitMem.v, asan_agrees_alloc_forced_only/Lib/ITreeFO.v,
   asan_agrees_alloc_forced_only/Lib/RegsEquivFO.v and asan_agrees_alloc_forced_only/Lib/Decode.v in place of deleted
   copies of the same code; lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its
   Requires); tlia likewise; the Require of Images removed, as another of its Requires already loads it (the Import of
   Images kept). *)
(* Modified by Theorem Labs, 2026-12: the four Print Assumptions commands at the end are removed. *)
(* Modified by Theorem Labs, 2026-12: 7 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; comments that gave a merged file's path give its new place; lines that got too long are broken; 5
   comments are reworded in the modules CImg (1), Startup_B (1), ClsStartup (1), ClsAccept (2); 5 comments are removed
   in the modules F_memcpy (1), F_memset (1), Startup_A (1), Startup_B (2); a new comment says what the modules hold;
   the proofs are the sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/ClsW/Cls/CImg.v,
   sha256 09442f7fd974ff6e4f8d7a5122bf1eb5749425109e5c2c8a949b4e424be442d3;
   projects/zlib/checksum_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/ClsW/Cls/F_memcpy.v,
   sha256 5e7dce243feff1fb3ca88d7f52c56564d9697fdf56f21b6ece02a91e9f222e85;
   projects/zlib/checksum_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/ClsW/Cls/F_memset.v,
   sha256 79a025752e3a3c764486edccf48af96aec49431ff73ae3417793f9ee2bffaa85;
   projects/zlib/checksum_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/ClsW/Cls/Startup_A.v,
   sha256 b18c7cf6ed4f951b12a55ec097e6a7130acef9495e52fafd7931f73a53b920a9;
   projects/zlib/checksum_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/ClsW/Cls/Startup_B.v,
   sha256 fa4d3bb871cd0a91eb44e863276ab343ee2b44094b69b37f7a9183d2055169d1;
   projects/zlib/checksum_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/ClsW/Cls/ClsStartup.v,
   sha256 5e9aab046d06eba194d04a1a1a767a5ce4b0021a789bf6125e8f621d48644c83;
   projects/zlib/checksum_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/ClsW/Cls/ClsAccept.v,
   sha256 deeab34885dcbda12ab0eab2e4eb2a892a5f071d12226c690bf979503b8c8c44. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/ClsW/Cls/ClassifierWalks.v, SHA-256
   e9accdc6766c13105e80992339b138c3bd75bb53a22f4e77a21e1cda06b40c8d; the items that hold data of
   ubsan_agrees_alloc_forced_only/ClsW/Cls/ClassifierWalks.v; names of files that are joined now; comments added or
   reworded. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; items that other files
   hold now left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ubsan_agrees_alloc_forced_only/ClsW/Cls/ClassifierWalks_data.v,
   SHA-256 b32ee01c2b42c11e37af5d8c93f193514858fdb1106d0543edbe550e31bf9b58; with the module paths of this target. *)
(* 3 modules: data of the program that stood in ClassifierWalks (CImg, Startup_A, Startup_B). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool QArith.QArith.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu
  LinuxProcessSem.StackLayout LinuxProcessSem.Specs LinuxProcessSem.Monad LinuxProcessSem.Vdso
  EquivalenceDefinition.Equivalence EquivalenceDefinition.MustExit EquivalenceDefinition.FinInput
  EquivalenceDefinition.Classifier.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec MemAnd3More ITree Nodes Decode RegsEquivAnd2More Cells LiaTuning
  MachineStepsAndNumberGoals MachineSteps_FastStepsAndStepDiet ZifyLit.
From OSSVerify.zlib.zlib_uncompress3_fuzzer.images Require ClassifierAUbsan.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.ClsW.Lib Require
  TacAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ubsan_agrees_alloc_forced_only.ClsW.Common Require
  Startup_kitAndSTRW_memset.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require PropExec.

Module CImg.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Definition psegs : list Segment := ClassifierAUbsan.M.loaded_segments.
End CImg.

Module Startup_A.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu TacAnd2More.Tac ITree Lib.Nodes Lib.Decode TacAnd2More.SysStep TacAnd2More.StoreFast
  Startup_kitAndSTRW_memset.Startup_kit.
Local Ltac is_concrete_map R ::= is_concrete_map_of_tac_2 R.
Local Ltac map_cbv_get ::= map_cbv_get_of_tac_2.
Local Ltac map_cbv_set ::= map_cbv_set_of_tac_2.
Local Ltac mem_after_store_opt ::= mem_after_store_opt_of_tac_2.
Local Ltac solve_load ::= solve_load_of_tac_2.
Local Ltac step_core segs R F pc fc rv m ro ::= step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac zstep ::= zstep_of_stepfast.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac TacAnd2More.StoreFast.tlia ::= gdisp_t_core ltac:(idtac; TacAnd2More.StoreFast.sf_unhide) ltac:(tlia_body).
Notation rsegs := CImg.psegs.
Notation RLIBC := Symbols.Classifier.s___libc (only parsing).
Notation RTLL := Symbols.Classifier.Sec.s_bss_p20128 (only parsing).
Notation RTD := Symbols.Classifier.Sec.s_bss_p58 (only parsing).
Notation RTP := Symbols.Classifier.Sec.s_bss_p120 (only parsing).
Notation RSYSINFO := Symbols.Classifier.s___sysinfo (only parsing).
Notation RDEFSTACK := Symbols.Classifier.Sec.s_data_p8 (only parsing).
Notation RGOT_DYNAMIC := 0x130e0%Z (only parsing).
Definition rinit_tls_post (ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (sysinfo auxvp page_size : word) (m : word -> option byte) (t : Z) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp (Z_to_bv 64 RTP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom rsegs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (Symbols.Classifier.Sec.s_bss_p58,
      Symbols.Classifier.Sec.s_bss_p20128); (Symbols.Classifier.Sec.s_bss_p20130, Symbols.Classifier.s_exit_exit_lock);
      (RLIBC, Symbols.Classifier.s___hwcap)]%Z m m'
    /\ wmono rsegs m m' /\ mem_inv rsegs m'
    /\ stk rsegs m' lo (bv_unsigned sp)
    /\ rw_cells rsegs m' RTD (td_cells (Z_to_bv 64 RTD) (Z_to_bv 64 RTD) (Z_to_bv 64 RTD) sysinfo (Z_to_bv 64 t) z64 (Z_to_bv 64 2)
                                (Z_to_bv 64 Symbols.Classifier.Sec.s_bss_pd0) (Z_to_bv 64
                                  Symbols.Classifier.s___libc_p38) (Z_to_bv 64 Symbols.Classifier.Sec.s_bss_p130) z64)
    /\ rw_cells rsegs m' RLIBC (libc_cells (Z_to_bv 8 1) auxvp (Z_to_bv 64 224) (Z_to_bv 64 8) page_size)
    /\ rw_cells rsegs m' RTLL [C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 (Z_to_bv 64 8); C8 z64]
    /\ rw_cells rsegs m' RSYSINFO [C8 sysinfo]
    /\ rw_cells rsegs m' RDEFSTACK [C4 (Z_to_bv 64 Symbols.Classifier.Sec.s_bss_pbea0)]
    /\ rw_cells rsegs m' RGOT_DYNAMIC [C8 z64]
    /\ (0 < t < 4194304)%Z.
Lemma rinit_tls_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (sysinfo page_size auxvp : word),
  stk rsegs m lo (bv_unsigned sp) ->
  rw_cells rsegs m (bv_unsigned a0 + 24) [C8 (Z_to_bv 64 0x10040); C8 (Z_to_bv 64 56); C8 (Z_to_bv 64 10)] ->
  rw_cells rsegs m RTD (td_cells z64 z64 z64 z64 z64 z64 z64 z64 z64 z64 z64) ->
  rw_cells rsegs m RLIBC (libc_cells (Z_to_bv 8 0) auxvp z64 z64 page_size) ->
  rw_cells rsegs m RTLL [C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 z64] ->
  rw_cells rsegs m RSYSINFO [C8 sysinfo] ->
  rw_cells rsegs m RDEFSTACK [C4 (Z_to_bv 64 Symbols.Classifier.Sec.s_bss_pbea0)] ->
  rw_cells rsegs m RGOT_DYNAMIC [C8 z64] ->
  mem_inv rsegs m ->
  (lo <= bv_unsigned sp - 64)%Z -> (Symbols.Classifier.Seg.top <= lo)%Z ->
  (bv_unsigned sp <= bv_unsigned a0)%Z -> (bv_unsigned a0 + 48 <= 2^64)%Z ->
  impl rsegs (at_node rsegs) (enode NSetTid dec_set_tid)
       (epost (rinit_tls_post ra sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo sysinfo auxvp page_size m))
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 Symbols.Classifier.s___init_tls) fc None m (seg_rom rsegs)).
Proof.
  intros until auxvp. intros ST AUX TDC LC MT SI DS GD MI LO LOLO A0LO A0HI.
  unfold td_cells, libc_cells in *.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (Symbols.Classifier.Sec.s_bss_p58,
    Symbols.Classifier.Sec.s_bss_p20128); (Symbols.Classifier.Sec.s_bss_p20130, Symbols.Classifier.s_exit_exit_lock);
    (RLIBC, Symbols.Classifier.s___hwcap)]%Z m) as MU.
  pose proof (wmono_refl rsegs m) as WM.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  apply impl_enode.
  carve_frame 64%nat ST.
  steps_to constr:(Symbols.Classifier.s___init_tls_pd8).
  steps_to constr:(Symbols.Classifier.s___init_tls_p25c).
  step_ecall.
  split. { at_node_solve. }
  intros rsp t Hdec. apply dec_set_tid_Some in Hdec. destruct Hdec as [ci [-> Ht]].
  sys_nret.
  steps_to constr:(Symbols.Classifier.s___init_tls_p2ac).
  release_frame FR ST (bv_unsigned sp). astep.
  unfold rinit_tls_post, td_cells, libc_cells. cbv delta [Fork.PID_MAX_ENVELOPE] in Ht. sys_finish; lia.
Qed.
End Startup_A.

Module Startup_B.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu Startup_kitAndSTRW_memset.Startup_kit.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
(* The auxv [StackLayout.auxv_entries] lays for this image: ARCH_DLINFO's ten
   entries, [create_elf_tables]' sixteen, the CONFIG_RSEQ pair when the
   launch's kernel has it, and AT_NULL.  Keys and the image's own PhdrInfo are
   literal; every other value is the launch's. *)
Definition pauxv (la : LaunchAuxv) (hw ent uid gid rnd efn : word) : list word :=
  [Z_to_bv 64 33; la_sysinfo_ehdr la;
   Z_to_bv 64 40; cw_l1i_size (la_cache la); Z_to_bv 64 41; cw_l1i_geom (la_cache la);
   Z_to_bv 64 42; cw_l1d_size (la_cache la); Z_to_bv 64 43; cw_l1d_geom (la_cache la);
   Z_to_bv 64 44; cw_l2_size (la_cache la); Z_to_bv 64 45; cw_l2_geom (la_cache la);
   Z_to_bv 64 46; cw_l3_size (la_cache la); Z_to_bv 64 47; cw_l3_geom (la_cache la);
   Z_to_bv 64 51; la_minsigstksz la;
   Z_to_bv 64 16; hw; Z_to_bv 64 6; Z_to_bv 64 4096; Z_to_bv 64 17; Z_to_bv 64 100;
   Z_to_bv 64 3; Z_to_bv 64 0x10040; Z_to_bv 64 4; Z_to_bv 64 56; Z_to_bv 64 5; Z_to_bv 64 10;
   Z_to_bv 64 7; z64; Z_to_bv 64 8; z64; Z_to_bv 64 9; ent;
   Z_to_bv 64 11; uid; Z_to_bv 64 12; uid; Z_to_bv 64 13; gid; Z_to_bv 64 14; gid;
   Z_to_bv 64 23; z64; Z_to_bv 64 25; rnd; Z_to_bv 64 31; efn]
  ++ (if la_rseq la then [Z_to_bv 64 27; Z_to_bv 64 28; Z_to_bv 64 28; Z_to_bv 64 32] else [])
  ++ [z64; z64].
Notation RGOT3 := 0x13118%Z (only parsing).
End Startup_B.
