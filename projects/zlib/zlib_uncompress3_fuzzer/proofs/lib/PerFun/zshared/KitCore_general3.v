(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: the names that the walks for any image use and that load no image, moved whole,
   with their sections, into one module per source file named after it, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ABase.v (amem, AREQMAX, AIMG_LO,
   AIMG_HI, KLS, sclr, iclr, ablk, ablk_sub, AINSTANCE, al_t, al_ctx, al_space_beg);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AKit.v (sx32_lit, zx32_lit, sx16_lit,
   zx16_lit, zxb_lit, sxb_lit, zx32_small, lits, lstep, if_lit, nth_error_upd_other, nth_error_upd_here, skipn_upd_here,
   skipn_S_nth, callp, Box, boxed, box, unbox, amo_alignedD_intro, amo_alignedW_intro, amo_align, amo_stepA,
   word_range); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AKit2.v (with_box,
   unboxed); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AKitQ.v (le4_two_bytes);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AProto.v (fp_bw, MAP_NORESERVE, fstepS,
   implS); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ARep.v (ARI_STRIDE, aregion,
   afreearr, aregion_info); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ARefill_iface.v
   (put_cls_put_cls); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ARepFrame.v
   (get_cls_put_cls_eq, shlen_div, shad_div, length_removelast);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ASecFacts.v (not_primary_big,
   rz_log_big, sec_facts); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_acache3.v
   (cb_sm, cb_clz, m64, m64_eq, cb_clzF, cb_clzF_eq, smtbl);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/ASecSlog.v (slogT, slogT_all, slclzT,
   slclzT_all, log2_slog, slog_range, slog_facts);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_ammap.v (RMAP_STACK, land_align4096,
   land_align2p18); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_aensure.v
   (ENSURE_STACK, rup18_facts); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_ammapz.v
   (MMAPZ_STACK); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_syscalls.v (read_ret);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/I_printf_lib.v (unsigned_lit8,
   bytes_eq_of_unsigned, rw_cells_recell_mid, recell);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/MonadF.v (postF);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/StdioFiles.v (z64, GLOBALS_TOP); and
   copied from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AImg.v (rng_aimg, which that
   file keeps), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; the 2026-12 lines of those files, by file: ABase.v:
   alayout, abkind and ablock moved to lib/A/Prog/ATypes.v; uchain named from its one definition in lib/A/Prog/AGen.v;
   F_acache3.v: classblock_spec proved from the shared walk zshared/Acache4PShared.v; the lemmas no other file uses
   removed; F_syscalls.v: close_spec, open_spec, read_spec, sysret_spec proved from the shared walk
   zshared/SysPShared.v; the lemmas no other file uses removed; the walk's image range given as arguments (SysPShared);
   lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia
   likewise; Proof using lines that clear unused section variables on 36 section lemmas. Addresses of this build written
   as names of its symbol module, Symbols.Asan; 3 references to a deleted copy re-pointed (sx16 to v_lh).
   *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   comments that gave a merged file's path give its new place; lines that got too long are broken; 1 comment is
   reworded; 10 comments are removed. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/KitCore.v, SHA-256
   d024baee4b13484e91baefc92e197655dbc9ad42f2a6348338e45ad0164737d6; items without data of
   asan_agrees_alloc_forced_only/AsanW/KitCore.v. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/KitCore_general3.v, SHA-256
   9cdf41651965c4506e444677fceac015111fdccf3164f8faf375e8cc6f51f4a2; with the module paths of this target. *)
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from AsanW.KitCore (I_printf_lib). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Specs LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC
  Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require P5t_general.

Module I_printf_lib.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool stdpp.gmap
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Specs LinuxProcessSemantics.LinuxProcessSem.Run
  LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu
  MachineStepsAndNumberGoals.Step.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Open Scope bv_scope.
Import P5t_general.P5pc_2.
Ltac recell_general H k len mid' :=
  lazymatch type of H with rw_cells ?segs ?m ?A ?cs =>
    let pre := eval cbn [firstn] in (firstn k cs) in
    let mid := eval cbn [firstn skipn] in (firstn len (skipn k cs)) in
    let post := eval cbn [skipn Nat.add] in (skipn (k + len) cs) in
    change (rw_cells segs m A cs) with (rw_cells segs m A (pre ++ mid ++ post)) in H;
    apply (rw_cells_recell_mid segs m A pre mid post mid') in H;
    [ cbn [app] in H | cbv; repeat split; reflexivity | vm_compute; reflexivity ]
  end.
End I_printf_lib.
