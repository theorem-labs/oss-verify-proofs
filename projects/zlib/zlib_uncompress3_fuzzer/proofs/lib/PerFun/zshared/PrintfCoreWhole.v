(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: the symbolic walk of printf_core's conversion block, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_printf_core_conv.v (release lines
   41-48, 52-54, 61-93, 100-101, 104-107, 109, 111, 113-127, 139, 142, 156-157, 160-162, 170-172, 192, 194-226, 231,
   233-252, 306-310, 312-404, with new proofs at 312-404), F_printf_core_common.v (release lines 55-59, 69-70, 570,
   632-633, 648-652, 661-666, 672-676, 714-721, 723-730, 733-747, 771-772, 1087-1093); the declarations at these lines
   keep their statements (names with the suffix _g, notations with the prefix p2_) and, except at the lines of new
   proofs, their proofs (but for zbl, below); the new proofs work over symbolic addresses (a walk for each block of
   code); the facts on addresses and code, the callee hypotheses and the step tactics are new; in the walk of the
   conversion block (section P_conv), in the lemma jt_okb_le4 and in the step tactic mseq, a goal of numerals alone is
   closed by a boolean computation (zbl, new; a goal that keeps a variable or an evar goes to lia), not lia. *)
(* Modified by Theorem Labs, 2026-12: 19 Local redefinitions of tactics from Stdlib's Zify, PreOmega
   and Lia and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so
   its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: symbolic walks of printf_core's blocks, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_printf_core_cvd.v (release lines
   37-44, 48-50, 57-89, 91-92, 95-98, 100-109, 113-119, 121, 128, 131-133, 141-142, 146-148, 150-155, 161-163,
   174-175, 183, 185-202, 206-215, 217, 222, 224-243, 297, 299-306, 308-354, with new proofs at 308-354),
   F_printf_core_common.v (release lines 55-59, 69-70, 570, 632-633, 648-652, 661-676, 733-747, 771-772, 1005-1011,
   1087-1093), F_printf_core_cvfp.v (release lines 298-344, with new proofs at 298-344), F_printf_core_cvs.v (release
   lines 297, 299-305, 307-384, with new proofs at 307-384), F_printf_core_cvu.v (release lines 299-310, with new
   proofs at 299-310), F_printf_core_cvx.v (release lines 297-298, 300-359, with new proofs at 300-359),
   F_printf_core_end.v (release lines 297, 299-306, with new proofs at 299-306), F_printf_core_exit.v (release lines
   298-315, with new proofs at 298-315), F_printf_core_exit1.v (release lines 298-315, with new proofs at 298-315),
   F_printf_core_intc.v (release lines 297, 299-325, with new proofs at 299-325), F_printf_core_flags.v (release lines
   298-346, with new proofs at 298-346); the declarations at these lines keep their statements (names with the suffix
   _g, notations with the prefix p2_) and, except at the lines of new proofs, their proofs (but for zbl, below); the
   new proofs work over symbolic addresses (a walk for each block of code); the facts on addresses and code, the
   callee hypotheses and the step tactics are new; in the walks of the blocks above (sections P_cvd, P_cvfp, P_cvs,
   P_cvu, P_cvx, P_end, P_exit, P_exit1, P_intc and P_flags) and in the step tactic mseq, a goal of numerals alone is
   closed by a boolean computation (zbl, new; a goal that keeps a variable or an evar goes to lia), not lia. *)
(* Modified by Theorem Labs, 2026-12: 15 Local redefinitions of tactics from Stdlib's Zify and Lia
   and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so its
   proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: symbolic walks of printf_core's blocks, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_printf_core_head.v (release lines
   37-44, 48-50, 57-89, 91-92, 95-97, 102-109, 113-118, 120-121, 123, 125-134, 139-141, 159, 161-163, 166-183,
   185-202, 206-215, 217, 222, 224-243, 263-269, 271-295, 297-300, 302-395, with new proofs at 302-395),
   F_printf_core_common.v (release lines 55-59, 69-70, 570, 632-633, 648-652, 661-666, 672-676, 771-772),
   F_printf_core_dir.v (release lines 297-300, 302-407, with new proofs at 302-407), F_printf_core_intc2.v (release
   lines 297, 299-335, with new proofs at 299-335), F_printf_core_t1.v (release lines 297, 299-350, with new proofs at
   299-350); the declarations at these lines keep their statements (names with the suffix _g, notations with the
   prefix p2_) and, except at the lines of new proofs, their proofs (but for zbl, below); the new proofs work over
   symbolic addresses (a walk for each block of code); the facts on addresses and code, the callee hypotheses and the
   step tactics are new; in the walks of the blocks above (sections P_head, P_dir, P_intc2 and P_t1) and in the step
   tactics mseq and p2_mk_tinv, a goal of numerals alone is closed by a boolean computation (zbl, new; a goal that
   keeps a variable or an evar goes to lia), not lia. *)
(* Modified by Theorem Labs, 2026-12: symbolic walks of printf_core's blocks, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_printf_core_t3.v (release lines
   37-44, 48-50, 57-89, 91-92, 95-97, 102-109, 113-118, 122-126, 131-140, 161-163, 166-172, 174-183, 185-215, 217,
   222, 224-243, 263-269, 271-295, 297, 299-355, with new proofs at 299-355), F_printf_core_common.v (release lines
   55-59, 69-70, 570, 632-633, 648-659, 661-666, 672-676, 749-756, 758-765, 771-772), F_printf_core_t4.v (release
   lines 297, 299-351, with new proofs at 299-351), F_printf_core_t6.v (release lines 298-361, with new proofs at
   298-361), F_printf_core_tail.v (release lines 297-298, 300-308, 310-322, 324-361, with new proofs at 300-308,
   324-361), F_printf_core_prec.v (release lines 298-333, 335-364, with new proofs at 298-333, 335-364),
   F_printf_core_width.v (release lines 298-334, 336-353, with new proofs at 298-334, 336-353), F_printf_core_state.v
   (release lines 298-312, with new proofs at 298-312); the declarations at these lines keep their statements (names
   with the suffix _g, notations with the prefix p2_) and, except at the lines of new proofs, their proofs (but for
   zbl, below); the new proofs work over symbolic addresses (a walk for each block of code); the facts on addresses
   and code, the callee hypotheses and the step tactics are new; in the walks of the blocks above (sections P_t3,
   P_t4, P_t6, P_tail, P_prec, P_width and P_state) and in the step tactics mseq and p2_mk_tinv, a goal of numerals
   alone is closed by a boolean computation (zbl, new; a goal that keeps a variable or an evar goes to lia), not lia.
   *)
(* Modified by Theorem Labs, 2026-12: symbolic walks of printf_core's blocks, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_printf_core_pro.v (release lines
   37-44, 48-50, 57-89, 91-92, 95-97, 102-109, 113-118, 120, 127, 131, 133-136, 138-139, 142-146, 149-150, 155-157,
   159, 161-163, 166-172, 174-175, 183, 185-202, 206-215, 217, 222, 224-243, 263-269, 271-295, 298-337, with new
   proofs at 298-337), F_printf_core_common.v (release lines 55-59, 69-70, 570, 632-633, 648-652, 661-666, 672-681,
   771-772), F_printf_core_dloop.v (release lines 298-359, with new proofs at 298-359), F_printf_core_fmtu.v (release
   lines 297-298, 300-329, with new proofs at 300-329), F_printf_core_fmtu2.v (release lines 297, 299-339, with new
   proofs at 299-339), F_printf_core_t2.v (release lines 297, 299-317, with new proofs at 299-317), F_printf_core_t5.v
   (release lines 297, 299-317, with new proofs at 299-317), F_printf_core_xloop.v (release lines 298-359, with new
   proofs at 298-359), F_printf_core_p1.v (release lines 297-299, 301-362, with new proofs at 301-362),
   F_printf_core_scan.v (release lines 298-335, 337-358, with new proofs at 298-335, 337-358); the declarations at
   these lines keep their statements (names with the suffix _g, notations with the prefix p2_) and, except at the
   lines of new proofs, their proofs (but for zbl, below); the new proofs work over symbolic addresses (a walk for
   each block of code); the facts on addresses and code, the callee hypotheses and the step tactics are new; in the
   walks of the blocks above (sections P_pro, P_dloop, P_fmtu, P_fmtu2, P_t2, P_t5, P_xloop, P_p1 and P_scan) and in
   the step tactics mseq and p2_mk_tinv, a goal of numerals alone is closed by a boolean computation (zbl, new; a goal
   that keeps a variable or an evar goes to lia), not lia. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); tlia likewise; its Require lines now load Link/W_Plain_P11b.v (module W_Plain_P11b.F_memchr) in
   the place of the file that held that text before; addresses written as names of Symbols.Plain. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the section variables and hypotheses (but for the 5 on the blocks that the
   conversion block jumps to, which are lemmas here), and those notations and tactics that it uses, of
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/P2pc5.v, sha256
   17ab24dfa6b5da8b5a5078f429d3e41f5f09e095b85071cfd3b6a2ed41ab64fb,
   over the class p2env of zshared/PrintfCoreKit.v in the place of the ASan contracts' monadic goal, facts on shadow
   memory, lowest stack bound and address between the constant strings and the writable data, and with the memset
   hypothesis at one footprint, and the statements and the tactic jump of
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/P2pc1.v, sha256
   e6632278f180973c3382e0f231f0c9e979dcaafcb1a1474693eb628a797717c4,
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/P2pc2.v, sha256
   154ab8ce7243de3de144140502644536fb7d633e259f66ca9ab1f7f1ffea8314,
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/P2pc3.v, sha256
   3490ccbac3891bf8e6aa049b3f9f5738e735702148563619b296e5e74c4986dd
   and
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/P2pc4.v, sha256
   ed009445b40f78b71bb3762f6e90bc199f03e090609e0f394848e2c85b585cfc;
   new are one lemma for each block, which applies its walk to the lemmas of the blocks it jumps to, the first comment,
   and the 2 whole passes L_CORE2_g and L_CORE1_g, whose statements and proofs follow L_CORE2 and L_CORE1 of
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_printf_core.v, sha256
   b0d127adb052286b71eac018441ef95338b06d014d3709cefb2f21ef98d89e34. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; comments that gave a merged file's
   path give its new place; lines that got too long are broken; 1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/zshared/PrintfCoreWhole.v,
   SHA-256 3292aed499a208d55d73cf090e70c850862012a8451a74bdb203a4c7a0de5e05; the end of the image is a variable or a
   field, not a number; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/PrintfCoreWhole.v, SHA-256
   e0a2c320396b9be396fb820dd1d7e5400a3f7e84c94ec0b3691bdff46939b677; with the module paths of this target. *)
(** The whole of printf_core for the plain and the UBSan build: the walks of its blocks (modules PrintfCoreWalk1..5)
    put together under the variables and hypotheses that they share, each block after the blocks whose lemmas it uses.
    L_CORE2_g is the pass that writes the output, L_CORE1_g the first pass, which gets no FILE and returns 0.
    Plain/PlainPrintfEntryAndCore.v (module F_printf_core) and PlainUT/UbsanPrintfEntryAndCore.v (module F_printf_core)
    take both at the addresses of their build.  The two builds with ASan put the same walks together in ck/C7_9.v and
    ck/BothWalks.v (module C8_9). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ImgTop.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ITree Nodes
  Decode
  SysStepAndMonadX.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode
    SysStepAndMonadX.SysStep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  StdioAnd5More.
Import Prelim StdioAnd5More.Monad StdioAnd5More.Stdio.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require F_fmt_fp_lib
  Stdio_pureAndMM_syscalls.
Import F_fmt_fp_lib Stdio_pureAndMM_syscalls.Stdio_pure.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require KitCore.
Import AsanW.KitCore.StdioFiles AsanW.KitCore.AProto AsanW.KitCore.MonadF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require Import ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF
  NodesAAndSysStepF.
Import StepFAndExecF.StepF NodesAAndSysStepF.SysStepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More SymStepAndSymAcc
  SharedWalkSteps SymAmoAddAnd5More SymAmo SymZh.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt SymStepAndSymAcc.SymStep
  SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymAmoAddAnd5More.SymPort SymAmo SymAmoAddAnd5More.SymAmoAdd SymAmoAddAnd5More.SymStep1 SymZh.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require KitCore.
Import zshared.KitCore.ZAKitQ zshared.KitCore.ZAKit zshared.KitCore.SymMonadF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require SymPlainAnd3More SymRet.
Import SymPlainAnd3More.SymTab SymPlainAnd3More.SymCall SymRet SymStepAndSymAcc.SymAcc SymAmoAddAnd5More.SymStore.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require printf_core_c.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require AsanMemset_code_generalAndC8_2_general2
  StwPShared_generalAndF_printf_iface_general PrintfCoreKit_general Printf_zfacts_data
  BothRuntimeState_general2And3More.
Notation mem := (word -> option byte).
Set Suggest Proof Using.


From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr
  RegsEquivAnd2More
  MemAnd3More.
Import Arr RegsEquivAnd2More.Image MemAnd3More.FP.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  FmtFpAnd2More.
Import FmtFpAnd2More.SoftFloat FmtFpAnd2More.FmtFp.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require StrFun
  SFW1_lemmasAnd2More.
Import StrFun SFW1_lemmasAnd2More.SFW1_lemmas.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Printf_model
  Printf_piecesAnd4More.
Import Printf_model Printf_piecesAnd4More.Printf_mlib.
Import Printf_zfacts_data.Printf_zfacts.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import
  Printf_zfacts.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require pop_arg_c.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require Import PrintfCoreCode.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require PrintfCoreKit
  SharedPrintfWalks_PrintfCoreWalk1AndPrintfCoreWalk5 SharedPrintfWalks_PrintfCoreWalk4AndPrintfCoreWalk2
  PrintfCoreWalk3.
Import PrintfCoreKit_general.PCore_3 PrintfCoreKit.PCore.
Local Ltac Lia.lia ::= lia_tuned.

Module PCoreWhole.
Local Notation PC_DEPTH := printf_core_c.S_PRO.PC_DEPTH.
Local Notation strnlen_rl := printf_core_c.S_PRO.strnlen_rl.
Section CANSEC3. Context {ZT : imgTopT}. Context {rc : runConstT}. Context {segs : list Segment}.
Section PrintfCore.
  Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
  Context {St : Type}.
  Context {PE0 : p2env segs St}.
  Variables (img_lo img_hi : Z).
  Variables (s_printf_core g___stack_chk_guard s___fwritex s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512
    s____errno_location d_1528 s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen d_1704 s_xdigits
    s___interceptor_trampoline_wctomb s_pad s___interceptor_trampoline_memset s___stack_chk_fail_local : Z).
  Variables (s___stack_chk_guard s__ZN6__asanL17kSuppressionTypesE s___asan_shadow_memory_dynamic_address : Z).
  Hypothesis ZCP : code_at segs s_printf_core (fill s_printf_core (printf_core_items g___stack_chk_guard s___fwritex
    s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
    s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
    s___interceptor_trampoline_memset s___stack_chk_fail_local)).
  Hypothesis ZOKP : items_okb s_printf_core 0 (printf_core_items g___stack_chk_guard s___fwritex s_states s_pop_arg
    d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
    s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
    s___interceptor_trampoline_memset s___stack_chk_fail_local) = true.
  Hypothesis ZRG_g___stack_chk_guard : (img_lo <= g___stack_chk_guard /\ g___stack_chk_guard + 0x800 <= img_hi)%Z.
  Hypothesis ZRG_s___stack_chk_guard : (img_lo <= s___stack_chk_guard /\ s___stack_chk_guard + 0x800 <= img_hi)%Z.
  Hypothesis ZRG_s__ZN6__asanL17kSuppressionTypesE :
    (img_lo <= s__ZN6__asanL17kSuppressionTypesE /\ s__ZN6__asanL17kSuppressionTypesE + 0x800 <= img_hi)%Z.
  Hypothesis ZRG_s___asan_shadow_memory_dynamic_address :
    (img_lo <= s___asan_shadow_memory_dynamic_address /\ s___asan_shadow_memory_dynamic_address + 0x800 <= img_hi)%Z.
  Hypothesis ZRG_s_states : (img_lo <= s_states /\ s_states + 0x800 <= img_hi)%Z.
  Hypothesis ZRG_s_xdigits : (img_lo <= s_xdigits /\ s_xdigits + 0x800 <= img_hi)%Z.
  Hypothesis ZORD :((p2_split (segs:=segs) (St:=St) <=? img_hi) && (img_lo <=? d_1440) &&
    (d_1440 + 0x9 <=? p2_split (segs:=segs) (St:=St)) &&
    (p2_split (segs:=segs) (St:=St) <=? g___stack_chk_guard) &&
    (g___stack_chk_guard + 8 <=? s__ZN6__asanL17kSuppressionTypesE) &&
    (s__ZN6__asanL17kSuppressionTypesE <=? s___asan_shadow_memory_dynamic_address) &&
    (s___asan_shadow_memory_dynamic_address <=? s___stack_chk_guard))%Z = true.
  Hypothesis ZIMG : (0 <= img_lo /\ img_lo + (img_hi - img_lo) <= 0x7fff8000)%Z.
  Local Arguments code_at : simpl never.
  Local Arguments fill : simpl never.
  Local Arguments items_okb : simpl never.
  Local Arguments printf_core_items : simpl never.
  Local Notation rng_aimg RNG := (rng RNG img_lo (img_hi - img_lo)).
  Local Notation rclean := (p2_rclean (segs:=segs) (St:=St)).
  Local Notation inreg := BothRuntimeState_general2And3More.Stdio_kit_general.Stdio_kit.inreg.
  Local Notation rrng := BothRuntimeState_general2And3More.Stdio_kit_general.Stdio_kit.rrng.
  Local Notation va_area := (printf_core_c.S_PRO.va_area segs).
  Variable ssp_cells : mem -> word -> Prop.
  Hypothesis ssp_cells_eq : ssp_cells = fun (m : mem) (canary : word) =>
    rw_cells segs m g___stack_chk_guard [C8 (Z_to_bv 64 s___stack_chk_guard)] /\ rw_cells segs m s___stack_chk_guard [C8
      canary].
  Local Notation implAM := (p2_implAM (segs:=segs) (St:=St)).
  Local Notation sink_frame_stmt := (SymAmoAddAnd5More.printf_core_c_general.S_PRO.sink_frame_stmt segs).
  Local Notation sink_flags_stmt := (printf_core_c.S_PRO.sink_flags_stmt segs).
  Local Notation topok_stmt :=
    StwPShared_generalAndF_printf_iface_general.F_printf_iface_general.F_printf_iface.topok_stmt.
  Local Notation pop_arg_lo := pop_arg_c.pop_arg.pop_arg_lo.
  Local Notation pop_arg_hi := pop_arg_c.pop_arg.pop_arg_hi.
  Local Notation T_PTR := AsanMemset_code_generalAndC8_2_general2.C8_2_general2.F_pop_arg.T_PTR.
  Local Notation T_INT := AsanMemset_code_generalAndC8_2_general2.C8_2_general2.F_pop_arg.T_INT.
  Local Notation T_UINT := AsanMemset_code_generalAndC8_2_general2.C8_2_general2.F_pop_arg.T_UINT.
  Local Notation T_DBL := AsanMemset_code_generalAndC8_2_general2.C8_2_general2.F_pop_arg.T_DBL.
  Variable ashenv : mem -> Prop.
  Variable arg_ok : Z -> Z -> Z -> footprint -> mem -> Z -> Z -> Z -> word -> parg -> Prop.
  Variable args_ok : Z -> Z -> Z -> footprint -> mem -> Z -> Z -> Z -> list word -> list parg -> Prop.
  Variable fpcall_stmt : Z -> Z -> Z -> region -> (mem -> St -> Prop) -> (Z -> Prop) ->
    (Z -> Z -> Z -> Z -> Z -> M St Z) -> Z * Z * Z * Z * Z -> Prop.
  Variable ctx_all : unit.
  Hypothesis implAM_bind : forall {A B} RNG (m : StdioAnd5More.Monad.M St A) (f : A -> StdioAnd5More.Monad.M St B) s Q1
    Q ms,
    implAM RNG m s Q1 ms ->
    (forall a s' ms', Q1 a s' ms' -> implAM RNG (f a) s' Q ms') ->
    implAM RNG (mbind m f) s Q ms.
  Hypothesis implAM_mono : forall {A} RNG (m : StdioAnd5More.Monad.M St A) s (Q Q' : A -> St -> machine_state -> Prop)
    ms,
    implAM RNG m s Q ms -> (forall a s' ms', Q a s' ms' -> Q' a s' ms') -> implAM RNG m s Q' ms.
  Hypothesis implAM_unr_l : forall {A B} RNG (k : A -> StdioAnd5More.Monad.M St B) s Q ms, implAM RNG (mbind munr k) s Q
    ms.
  Hypothesis implAM_assoc : forall {A B C} RNG (a : StdioAnd5More.Monad.M St A) (b : A -> StdioAnd5More.Monad.M St B) (k
    : B -> StdioAnd5More.Monad.M St C) s Q
    ms,
    implAM RNG (mbind a (fun x => mbind (b x) k)) s Q ms -> implAM RNG (mbind (mbind a b) k) s Q ms.
  Hypothesis implAM_ret_l : forall {A B} RNG (v : A) (k : A -> StdioAnd5More.Monad.M St B) s Q ms,
    implAM RNG (k v) s Q ms -> implAM RNG (mbind (mret v) k) s Q ms.
  Hypothesis implAM_from_evt : forall {A} RNG (c : StdioAnd5More.Monad.M St A) s Q ms,
    evtF segs RNG (fun ms' => implAM RNG c s Q ms') ms -> implAM RNG c s Q ms.
  Hypothesis inreg_sub : forall r a n a' n', inreg r a n -> a <= a' -> a' + n' <= a + n -> inreg r a' n'.
  Hypothesis strnlen_rl_cstr : forall n (str slack : list byte), ~ In (Z_to_bv 8 0) str -> 0 <= n ->
    strnlen_rl n (str ++ Z_to_bv 8 0 :: slack) = Z.min (Z.of_nat (length str) + 1) n.
  Hypothesis rclean_shclean : forall m r,
    rclean m r -> p2_shclean (segs:=segs) (St:=St) m (r_lo r) (r_hi r) (r_rlo r) (r_rhi r).
  Hypothesis implAM_teq : forall {A} RNG (c c' : StdioAnd5More.Monad.M St A) s Q ms,
    (forall s0, teq (c s0) (c' s0)) -> implAM RNG c s Q ms -> implAM RNG c' s Q ms.
  Hypothesis mteq_sym : forall {A} (c c' : StdioAnd5More.Monad.M St A), (forall s, teq (c s) (c' s)) -> forall s, teq
    (c' s) (c s).
  Hypothesis mteq_trans : forall {A} (c1 c2 c3 : StdioAnd5More.Monad.M St A),
    (forall s, teq (c1 s) (c2 s)) -> (forall s, teq (c2 s) (c3 s)) -> forall s, teq (c1 s) (c3 s).
  Hypothesis mteq_assoc : forall {A B C} (a : StdioAnd5More.Monad.M St A) (b : A -> StdioAnd5More.Monad.M St B) (k : B
    -> StdioAnd5More.Monad.M St C),
    forall s, teq (mbind (mbind a b) k s) (mbind a (fun x => mbind (b x) k) s).
  Hypothesis mteq_cong : forall {A B} (a : StdioAnd5More.Monad.M St A) (f g : A -> StdioAnd5More.Monad.M St B),
    (forall x s, teq (f x s) (g x s)) -> forall s, teq (mbind a f s) (mbind a g s).
  Hypothesis mteq_ret_l : forall {A B} (v : A) (k : A -> StdioAnd5More.Monad.M St B), forall s, teq (mbind (mret v) k s)
    (k v s).
  Local Ltac p2_ienter := p2_ienter_of implAM_from_evt.
  Local Ltac p2_ord := p2_ord_of ZORD.
  Variables (Fp B BS : Z) (RB : region) (SINK : (word -> option byte) -> St -> Prop) (TOPOK : Z -> Prop)
            (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z).
  Hypothesis SFR : sink_frame_stmt Fp B BS SINK.
  Hypothesis SFL : sink_flags_stmt Fp SINK.
  Hypothesis TOK : topok_stmt TOPOK.
  Variables (RNG : footprint) (rstk rfmt : region).
  Variables (ra : word) (q : Z) (gp tp : word) (s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e : word)
            (F : bvmap 5 word) (fc0 : bv 32) (m0 : word -> option byte)
            (lo : Z) (canary : word) (A : Z) (fmt : list Z) (AP VA : Z) (slots : list word) (nla nlt : word).
  Hypothesis HF : Forall (fun c => 0 <= c < 256)%Z fmt.
  Hypothesis LO : (lo <= q - PC_DEPTH)%Z.
  Hypothesis GLO : (img_hi <= lo)%Z.
  Hypothesis QHI : (q < 2^47)%Z.
  Hypothesis TQ : TOPOK q.
  Hypothesis FRM0 : frm0 fc0.
  Hypothesis HA : (A + zlength fmt <= p2_split (segs:=segs) (St:=St))%Z.
  Hypothesis SEP_F : ((s__ZN6__asanL17kSuppressionTypesE <= Fp /\ Fp + 232 <= s___asan_shadow_memory_dynamic_address) \/
    (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : (((s___stack_chk_guard + 0x8) <= B /\ B + BS <= lo) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
  Hypothesis HAP : (q <= AP)%Z.
  Hypothesis HVA : (AP + 8 <= VA)%Z.
  Hypothesis A0 : (0 <= A)%Z.
  Hypothesis VAHI : (VA + 8 * zlength slots <= 2^64)%Z.
  Hypothesis BS0 : (0 <= BS)%Z.
  Hypothesis KH : (p2_khi (segs:=segs) (St:=St) <= lo)%Z.
  Hypothesis RSK : (r_lo rstk <= lo /\ q <= r_hi rstk)%Z.
  Hypothesis RFM : inreg rfmt A (zlength fmt).
  Hypothesis RPF : inreg rfmt d_1440 9.
  Hypothesis RBI : inreg RB B BS.
  Hypothesis RG_stk : rng RNG lo (q - lo).
  Hypothesis RG_img : rng_aimg RNG.
  Hypothesis RG_ap : rng RNG AP 8.
  Hypothesis RG_va : rng RNG VA (8 * zlength slots).
  Hypothesis RG_F : rng RNG Fp 232.
  Hypothesis RG_B : rng RNG B BS.
  Hypothesis RG_fmt : rng RNG A (zlength fmt).
  Hypothesis RR_stk : rrng RNG rstk.
  Hypothesis RR_fmt : rrng RNG rfmt.
  Hypothesis RR_B : rrng RNG RB.
  Hypothesis ENV0 : ashenv m0.
  Hypothesis RC_stk : rclean m0 rstk.
  Hypothesis RC_fmt : rclean m0 rfmt.
  Hypothesis RC_B : rclean m0 RB.
  Local Notation p2_memset_postZ := (PrintfCoreKit.PCore.p2_memset_postZ (segs:=segs)).
  Hypothesis memset_callZ : forall (SLO SHI RLO RHI : Z) ra gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
      s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) fc (m : word -> option byte) (q D C N : Z) (junk : list byte) (lo : Z),
    rw_cells segs m D [CB (Z.to_nat N) junk] ->
    mem_inv segs m ->
    (0 <= q < 2^64)%Z -> (0 <= D < 2^64)%Z -> (0 <= C < 2^64)%Z -> (0 <= N < 2^64)%Z ->
    stk segs m lo q -> (lo <= q - 2240)%Z -> (p2_khi (segs:=segs) (St:=St) <= lo)%Z ->
    ashenv m -> p2_shclean (segs:=segs) (St:=St) m SLO SHI RLO RHI -> (SLO <= D)%Z -> (D + N <= SHI)%Z ->
    (D + N <= lo \/ q <= D)%Z -> (N <= 2^40)%Z ->
    rng_aimg RNG -> rng RNG lo (q - lo) -> rng RNG D N -> rng RNG (shad RLO) (shad RHI - shad RLO) ->
    evtF segs RNG (p2_memset_postZ ra q gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc D C N lo m)
      (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 C) (Z_to_bv 64 N) a3 a4 a5 a6 a7 s2 s3
             s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 s___interceptor_trampoline_memset) fc None m (seg_rom segs)).
  Local Notation p2_W := (PrintfCoreKit.PCore.p2_W Fp B BS q lo AP).
  Notation SPv := (Z_to_bv 64 (q + -544)).
  Hypothesis env_now : forall m, munch p2_W m0 m -> wmono segs m0 m -> ashenv m.
  Hypothesis rc_now : forall r m, rclean m0 r -> munch p2_W m0 m -> wmono segs m0 m -> rclean m r.
  Notation FPv := (Z_to_bv 64 Fp).
  Local Notation p2_Fokd := (PrintfCoreKit.PCore.p2_Fokd).
  Hypothesis states0_bytes : forall m, mem_inv segs m -> bytes_at segs m s_states (zb STATES0).
  Local Notation p2_PFXSTR := (PrintfCoreKit.PCore.p2_PFXSTR).
  Hypothesis pfx_bytes : forall m, mem_inv segs m -> bytes_at segs m d_1440 (zb p2_PFXSTR).
  Hypothesis xdigits_bytes : forall m, mem_inv segs m -> bytes_at segs m s_xdigits (zb XDIGITS).
  Local Notation implAM_eq_ms_g := (PrintfCoreKit_general.PCore_3.implAM_eq_ms_g (segs:=segs) (St:=St) RNG).
  Local Tactic Notation "jumpM" tactic3(tac) :=
    try (p2_ienter; ret_norm); (lazymatch goal with |- evtF _ _ _ _ => apply evtF_done | _ => idtac end);
    eapply implAM_eq_ms_g; [ | tac ]; [ mseq | .. ].
  Local Tactic Notation "stmt" constr(H) "as" ident(NX) := pose proof H as NX; let T := type of NX in let T' := eval red
    in T in change T' in NX.
  Hypothesis arg_ok_W : forall m m' w a, arg_ok Fp B BS RNG m lo q AP w a -> munch p2_W m m' -> wmono segs m m' ->
    arg_ok Fp B BS RNG m' lo q AP w a.
  Hypothesis args_ok_W : forall m m' ws args, args_ok Fp B BS RNG m lo q AP ws args -> munch p2_W m m' -> wmono segs m
    m' -> args_ok Fp B BS RNG m' lo q AP ws args.
  Hypothesis arg_ok_s_W : forall m m' w s, arg_ok Fp B BS RNG m lo q AP w (PA_s s) -> munch p2_W m m' ->
    exists slack : list byte,
        bytes_at segs m' (bv_unsigned w) (zb s ++ Z_to_bv 8 0 :: slack)
        /\ Forall (fun c => 0 < c < 256)%Z s
        /\ ((- (bv_unsigned w + zlength s + 1)) mod 8 <= zlength slack)%Z
        /\ (0 < bv_unsigned w)%Z
        /\ (bv_unsigned w + zlength s + 1 + zlength slack <= lo \/ q <= bv_unsigned w)%Z
        /\ (bv_unsigned w + zlength s + 1 + zlength slack <= Fp \/ Fp + 232 <= bv_unsigned w)%Z
        /\ (bv_unsigned w + zlength s + 1 + zlength slack <= B \/ B + BS <= bv_unsigned w)%Z
        /\ (bv_unsigned w + zlength s + 1 + zlength slack <= AP \/ AP + 8 <= bv_unsigned w)%Z
        /\ (bv_unsigned w + zlength s + 1 <= 2^47)%Z
        /\ rng RNG (bv_unsigned w) (zlength s + 1 + zlength slack)
        /\ exists r : region, rclean m r /\ inreg r (bv_unsigned w) (zlength s + 1 + zlength slack) /\ rrng RNG r.
  Hypothesis pop_arg_callq : forall ra' t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (Ft : bvmap 5 word) fc (m : word -> option byte) (a0v k ty : Z) (slot x y : word),
    a0v = (q + -544 + 112)%Z ->
    rw_cells segs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] ->
    va_area m VA slots -> nth_error slots (Z.to_nat k) = Some slot -> (0 <= k)%Z ->
    rw_cells segs m (q + -544 + 112) [C8 x; C8 y] ->
    stk segs m lo (q + -544) ->
    mem_inv segs m ->
    (ty = T_PTR \/ ty = T_INT \/ ty = T_UINT \/ ty = T_DBL)%Z ->
    evtF segs RNG (fun ms' => exists t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' Ft' m',
                 ms' = MS (mkR ra' SPv gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9
                   s10 s11 t3' t4' t5' t6')
                          Ft' (ret_pc ra') fc None m' (seg_rom segs)
                 /\ munch [(q + -544 - 16, q + -544); (AP, AP + 8); (q + -544 + 112, q + -544 + 112 + 16)]%Z m m'
                 /\ wmono segs m m' /\ mem_inv segs m'
                 /\ stk segs m' lo (q + -544)
                 /\ rw_cells segs m' AP [C8 (Z_to_bv 64 (VA + 8 * (k + 1)))]
                 /\ rw_cells segs m' (q + -544 + 112) [C8 (pop_arg_lo ty slot); C8 (pop_arg_hi ty slot y)]
                 /\ p2_Fokd Ft Ft')
      (MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 a0v) (Z_to_bv 64 ty) (Z_to_bv 64 AP) a3 a4 a5 a6 a7 s2 s3 s4 s5
        s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Ft (Z_to_bv 64 s_pop_arg) fc None m (seg_rom segs)).
  Hypothesis strnlen_callq : forall ra' t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (Ft : bvmap 5 word) fc (m : word -> option byte) (P n : Z) (buf : list byte) (r : region),
    stk segs m lo (q + -544) ->
    bytes_at segs m P buf ->
    memchr_ok P 0 n buf ->
    mem_inv segs m ->
    (P + Z.of_nat (length buf) <= lo \/ q <= P)%Z -> (0 < P < 2^64)%Z -> (0 <= n < 2^64)%Z ->
    munch p2_W m0 m -> wmono segs m0 m ->
    rclean m0 r -> inreg r P (strnlen_rl n buf) -> (strnlen_rl n buf <= 2^40)%Z ->
    rng RNG P (Z.of_nat (length buf)) -> rrng RNG r ->
    evtF segs RNG (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m',
                 ms' = MS (mkR ra' SPv gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (strnlen_res n buf)) a1' a2' a3' a4' a5' a6'
                   a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          Ft (ret_pc ra') fc None m' (seg_rom segs)
                 /\ munch [(lo, q + -544)]%Z m m'
                 /\ wmono segs m m' /\ mem_inv segs m'
                 /\ stk segs m' lo (q + -544)
                 /\ bytes_at segs m' P buf)
      (MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 P) (Z_to_bv 64 n) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
        s11 t3 t4 t5 t6)
          Ft (Z_to_bv 64 s___interceptor_trampoline_strnlen) fc None m (seg_rom segs)).
  Local Notation p2_out_postq := (PrintfCoreKit.PCore.p2_out_postq (segs:=segs) (St:=St) ssp_cells Fp B BS SINK q gp tp
    lo
    canary).
  Hypothesis out_callq : forall (rs : region) ra' t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
    t6
      (Ft : bvmap 5 word) fc (m : word -> option byte) (st : St) (S L : Z) (bs : list Z),
    SINK m st -> bytes_at segs m S (zb bs) -> Forall (fun c => 0 <= c < 256)%Z bs -> L = zlength bs ->
    stk segs m lo (q + -544) -> ssp_cells m canary -> mem_inv segs m ->
    (0 <= S)%Z -> (S < 2^64)%Z ->
    (S + zlength bs <= lo \/ q + -544 <= S)%Z -> (S + zlength bs <= Fp \/ Fp + 232 <= S)%Z -> (S + zlength bs <= B \/ B
      + BS <= S)%Z ->
    (zlength bs < 2^31)%Z ->
    (S + zlength bs <= 2^47)%Z ->
    munch p2_W m0 m -> wmono segs m0 m -> rclean m0 rs -> inreg rs S (zlength bs) -> rng RNG S (zlength bs) -> rrng RNG
      rs ->
    implAM RNG (OUT bs) st (p2_out_postq ra' Ft fc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 S bs m)
      (MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 S) (Z_to_bv 64 L) FPv a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
        s11 t3 t4 t5 t6)
          Ft (Z_to_bv 64 s___fwritex) fc None m (seg_rom segs)).
  Local Notation p2_fp_postq := (PrintfCoreKit.PCore.p2_fp_postq (segs:=segs) (St:=St) ssp_cells Fp B BS SINK q gp tp lo
    canary).
  Hypothesis fp_callq : forall ra' t0 t1 t2 s0 s1 (a1 a2 a7 : word) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (Ft : bvmap 5 word) fc (m : word -> option byte) (st : St) (y w p fl t : Z),
    fpcall_stmt Fp B BS RB SINK TOPOK OUTFP (y, w, p, fl, t) ->
    SINK m st -> y = (bv_unsigned a1 + 2^64 * bv_unsigned a2)%Z -> bv_unsigned a7 <> 5%Z ->
    (-2^31 <= w <= 1)%Z -> (-2^31 <= p < 2^20)%Z -> (0 <= fl < 2^32)%Z -> (0 <= t < 256)%Z -> Z.lor t 32 <> 97%Z ->
    stk segs m lo (q + -544) -> ssp_cells m canary -> mem_inv segs m -> frm0 fc ->
    munch p2_W m0 m -> wmono segs m0 m ->
    implAM RNG (OUTFP y w p fl t) st (p2_fp_postq ra' Ft s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m)
      (MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 FPv a1 a2 (Z_to_bv 64 w) (Z_to_bv 64 p) (Z_to_bv 64 fl) (Z_to_bv 64 t) a7 s2
        s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Ft (Z_to_bv 64 s_fmt_fp) fc None m (seg_rom segs)).
  Local Notation p2_S_CONV := (PrintfCoreKit.PCore.p2_S_CONV (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_CV_D := (PrintfCoreKit.PCore.p2_S_CV_D (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_CV_U := (PrintfCoreKit.PCore.p2_S_CV_U (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_CV_X := (PrintfCoreKit.PCore.p2_S_CV_X (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_CV_S := (PrintfCoreKit.PCore.p2_S_CV_S (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_CV_FP := (PrintfCoreKit.PCore.p2_S_CV_FP (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_POST := (PrintfCoreKit.PCore.p2_POST (segs:=segs) (St:=St) ssp_cells Fp B BS SINK ra q gp tp s0e s1e
    s2e s3e
    s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary AP).
  Local Notation p2_S_EXIT := (PrintfCoreKit.PCore.p2_S_EXIT (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ssp_cells ctx_all Fp B BS SINK RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e
    F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_FLAGS := (PrintfCoreKit.PCore.p2_S_FLAGS (segs:=segs) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A
    fmt AP VA slots).
  Local Notation p2_S_END := (PrintfCoreKit.PCore.p2_S_END (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ssp_cells ctx_all Fp B BS SINK RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e
    F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_TAIL := (PrintfCoreKit.PCore.p2_S_TAIL (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    d_1440
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_INTC2 := (PrintfCoreKit.PCore.p2_S_INTC2 (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    d_1440
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_INTC := (PrintfCoreKit.PCore.p2_S_INTC (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    d_1440
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_FMTU := (PrintfCoreKit.PCore.p2_S_FMTU (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    d_1440
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_XLOOP := (PrintfCoreKit.PCore.p2_S_XLOOP (segs:=segs) s_printf_core ctx_all RNG q gp tp).
  Local Notation p2_POST1 := (PrintfCoreKit.PCore.p2_POST1 (segs:=segs) ssp_cells ra q gp tp s0e s1e s2e s3e s4e s5e s6e
    s7e s8e
    s9e s10e s11e F fc0 m0 lo canary).
  Local Notation p2_S_EXIT1 := (PrintfCoreKit.PCore.p2_S_EXIT1 (segs:=segs) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ssp_cells ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0
    m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_SCAN := (PrintfCoreKit.PCore.p2_S_SCAN (segs:=segs) s_printf_core g___stack_chk_guard
    s___stack_chk_guard
    ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots).
  Local Notation p2_S_WIDTH := (PrintfCoreKit.PCore.p2_S_WIDTH (segs:=segs) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A
    fmt AP VA slots nla nlt).
  Local Notation p2_S_PREC := (PrintfCoreKit.PCore.p2_S_PREC (segs:=segs) s_printf_core g___stack_chk_guard
    s___stack_chk_guard
    ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots nla
    nlt).
  Local Notation p2_S_STATE := (PrintfCoreKit.PCore.p2_S_STATE (segs:=segs) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A
    fmt AP VA slots).
  Local Notation p2_S_DIR := (PrintfCoreKit.PCore.p2_S_DIR (segs:=segs) s_printf_core g___stack_chk_guard
    s___stack_chk_guard
    ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots nla
    nlt).
  Local Notation p2_S_HEAD := (PrintfCoreKit.PCore.p2_S_HEAD (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_T2 := (PrintfCoreKit.PCore.p2_S_T2 (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard d_1440
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_T1 := (PrintfCoreKit.PCore.p2_S_T1 (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard d_1440
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_WLOOP := (PrintfCoreKit.PCore.p2_S_WLOOP (segs:=segs) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A
    fmt AP VA slots nla nlt).
  Local Notation p2_S_PLOOP := (PrintfCoreKit.PCore.p2_S_PLOOP (segs:=segs) s_printf_core g___stack_chk_guard
    s___stack_chk_guard ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A
    fmt AP VA slots nla nlt).
  Local Notation p2_S_T6 := (PrintfCoreKit.PCore.p2_S_T6 (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard d_1440
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_T5 := (PrintfCoreKit.PCore.p2_S_T5 (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard d_1440
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_T4 := (PrintfCoreKit.PCore.p2_S_T4 (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard d_1440
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_T3 := (PrintfCoreKit.PCore.p2_S_T3 (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard d_1440
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_DLOOP := (PrintfCoreKit.PCore.p2_S_DLOOP (segs:=segs) s_printf_core ctx_all RNG q gp tp).
  Local Notation p2_S_FMTU2 := (PrintfCoreKit.PCore.p2_S_FMTU2 (segs:=segs) (St:=St) s_printf_core g___stack_chk_guard
    d_1440
    s___stack_chk_guard ssp_cells args_ok fpcall_stmt ctx_all Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation p2_S_P1 := (PrintfCoreKit.PCore.p2_S_P1 (segs:=segs) s_printf_core g___stack_chk_guard
    s___stack_chk_guard
    ssp_cells ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt
    AP VA slots nla nlt).
  Local Notation p2_S_PRO := (PrintfCoreKit.PCore.p2_S_PRO (segs:=segs) s_printf_core g___stack_chk_guard
    s___stack_chk_guard
    ssp_cells ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt
    AP VA slots nla nlt).
  Hypothesis ZRG_d_1328 : (img_lo <= d_1328 /\ d_1328 + 0x800 <= img_hi)%Z.
  Variables (jS0 jS1 jS2 jS3 jD0 jD1 jD2 jD3 jU0 jU1 jU2 jU3 jX0 jX1 jX2 jX3 jF0 jF1 jF2 jF3 : Z).
  Hypothesis JT_S : forall m t, mem_inv segs m -> t = 115%Z ->
    ov_read_bytes segs m (wa (d_1328 + 4 * (t - 65))) 4 = Some [Z_to_bv 8 jS0; Z_to_bv 8 jS1; Z_to_bv 8 jS2; Z_to_bv 8
      jS3].
  Hypothesis JT_D : forall m t, mem_inv segs m -> (t = 100 \/ t = 105)%Z ->
    ov_read_bytes segs m (wa (d_1328 + 4 * (t - 65))) 4 = Some [Z_to_bv 8 jD0; Z_to_bv 8 jD1; Z_to_bv 8 jD2; Z_to_bv 8
      jD3].
  Hypothesis JT_U : forall m t, mem_inv segs m -> t = 117%Z ->
    ov_read_bytes segs m (wa (d_1328 + 4 * (t - 65))) 4 = Some [Z_to_bv 8 jU0; Z_to_bv 8 jU1; Z_to_bv 8 jU2; Z_to_bv 8
      jU3].
  Hypothesis JT_X : forall m t, mem_inv segs m -> (t = 120 \/ t = 88)%Z ->
    ov_read_bytes segs m (wa (d_1328 + 4 * (t - 65))) 4 = Some [Z_to_bv 8 jX0; Z_to_bv 8 jX1; Z_to_bv 8 jX2; Z_to_bv 8
      jX3].
  Hypothesis JT_FP : forall m t, mem_inv segs m -> conv_type t = Some Printf_model.T_DBL ->
    ov_read_bytes segs m (wa (d_1328 + 4 * (t - 65))) 4 = Some [Z_to_bv 8 jF0; Z_to_bv 8 jF1; Z_to_bv 8 jF2; Z_to_bv 8
      jF3].
  (** The argument facts that the conversion takes apart (the iface's [args_ok] and [arg_ok]). *)
  Hypothesis args_ok_nil : forall m a args, args_ok Fp B BS RNG m lo q AP [] (a :: args) -> False.
  Hypothesis args_ok_cons : forall m w ws a args, args_ok Fp B BS RNG m lo q AP (w :: ws) (a :: args) ->
    arg_ok Fp B BS RNG m lo q AP w a /\ args_ok Fp B BS RNG m lo q AP ws args.
  Hypothesis arg_ok_i : forall m w i, arg_ok Fp B BS RNG m lo q AP w (PA_i i) ->
    (-2^31 <= i < 2^31 /\ bv_unsigned w mod 2^32 = i mod 2^32)%Z.
  Hypothesis arg_ok_u : forall m w u, arg_ok Fp B BS RNG m lo q AP w (PA_u u) ->
    (0 <= u < 2^32 /\ bv_unsigned w mod 2^32 = u)%Z.
  Hypothesis arg_ok_g : forall m w y, arg_ok Fp B BS RNG m lo q AP w (PA_g y) -> bv_unsigned w = y.
  Hypothesis JTOK : (SharedPrintfWalks_PrintfCoreWalk1AndPrintfCoreWalk5.PrintfCoreWalk5.PCore5.jt_okb jS0 jS1 jS2 jS3
    (s_printf_core + 0x5e0 - d_1328) &&
    SharedPrintfWalks_PrintfCoreWalk1AndPrintfCoreWalk5.PrintfCoreWalk5.PCore5.jt_okb jD0 jD1 jD2 jD3 (s_printf_core +
      0x598 - d_1328) && SharedPrintfWalks_PrintfCoreWalk1AndPrintfCoreWalk5.PrintfCoreWalk5.PCore5.jt_okb jU0
      jU1 jU2 jU3 (s_printf_core + 0x6d0 - d_1328)
      &&
    SharedPrintfWalks_PrintfCoreWalk1AndPrintfCoreWalk5.PrintfCoreWalk5.PCore5.jt_okb jX0 jX1 jX2 jX3 (s_printf_core +
      0x748 - d_1328) && SharedPrintfWalks_PrintfCoreWalk1AndPrintfCoreWalk5.PrintfCoreWalk5.PCore5.jt_okb jF0
      jF1 jF2 jF3 (s_printf_core + 0x548 -
      d_1328))%Z
    = true.

  Lemma A_EXIT : p2_S_EXIT.
  Proof using A AP B BS F Fp LO RG_img RG_stk RNG SINK VA ZCP ZOKP ZORD ZRG_s___stack_chk_guard canary ctx_all d_1328
    d_1440 d_1512 d_1528 d_1704 fmt g___stack_chk_guard gp img_hi img_lo lo m0 nla nlt q ra s0e s10e s11e s1e s2e s3e
    s4e s5e s6e s7e s8e s9e s__ZN6__asanL17kSuppressionTypesE s____errno_location s___asan_shadow_memory_dynamic_address
    s___fwritex s___interceptor_trampoline_memset s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen
    s___interceptor_trampoline_wctomb s___stack_chk_fail_local s___stack_chk_guard s_fmt_fp s_pad s_pop_arg
    s_printf_core s_states s_xdigits slots ssp_cells ssp_cells_eq tp.
    exact (@SharedPrintfWalks_PrintfCoreWalk1AndPrintfCoreWalk5.PrintfCoreWalk1.PCore1.L_EXIT_g segs St PE0 img_lo
      img_hi s_printf_core g___stack_chk_guard s___fwritex
      s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
      s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
      s___interceptor_trampoline_memset s___stack_chk_fail_local s___stack_chk_guard s__ZN6__asanL17kSuppressionTypesE
      s___asan_shadow_memory_dynamic_address ZCP ZOKP ZRG_s___stack_chk_guard ZORD ssp_cells ssp_cells_eq ctx_all Fp B
      BS SINK RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt
      LO RG_stk RG_img).
  Qed.
  Lemma A_END : p2_S_END.
  Proof using A AP B BS F Fp GLO HAP LO RG_img RG_stk RNG SEP_F SINK VA VAHI ZCP ZIMG ZOKP ZORD
    ZRG_s___asan_shadow_memory_dynamic_address ZRG_s___stack_chk_guard canary ctx_all d_1328 d_1440 d_1512 d_1528 d_1704
    fmt g___stack_chk_guard gp img_hi img_lo lo m0 nla nlt q ra s0e s10e s11e s1e s2e s3e s4e s5e s6e s7e s8e s9e
    s__ZN6__asanL17kSuppressionTypesE s____errno_location s___asan_shadow_memory_dynamic_address s___fwritex
    s___interceptor_trampoline_memset s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen
    s___interceptor_trampoline_wctomb s___stack_chk_fail_local s___stack_chk_guard s_fmt_fp s_pad s_pop_arg
    s_printf_core s_states s_xdigits slots ssp_cells ssp_cells_eq tp.
    exact (@SharedPrintfWalks_PrintfCoreWalk1AndPrintfCoreWalk5.PrintfCoreWalk1.PCore1.L_END_g segs St PE0 img_lo img_hi
      s_printf_core g___stack_chk_guard s___fwritex
      s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
      s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
      s___interceptor_trampoline_memset s___stack_chk_fail_local s___stack_chk_guard s__ZN6__asanL17kSuppressionTypesE
      s___asan_shadow_memory_dynamic_address ZCP ZOKP ZRG_s___asan_shadow_memory_dynamic_address ZORD ZIMG ssp_cells
      ctx_all Fp B BS SINK RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA
      slots nla nlt LO GLO SEP_F HAP VAHI A_EXIT).
  Qed.
  Lemma A_EXIT1 : p2_S_EXIT1.
  Proof using A AP B BS F Fp LO RG_img RG_stk RNG VA ZCP ZOKP ZORD ZRG_s___stack_chk_guard canary ctx_all d_1328 d_1440
    d_1512 d_1528 d_1704 fc0 fmt g___stack_chk_guard gp img_hi img_lo lo m0 nla nlt q ra s0e s10e s11e s1e s2e s3e s4e
    s5e s6e s7e s8e s9e s__ZN6__asanL17kSuppressionTypesE s____errno_location s___asan_shadow_memory_dynamic_address
    s___fwritex s___interceptor_trampoline_memset s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen
    s___interceptor_trampoline_wctomb s___stack_chk_fail_local s___stack_chk_guard s_fmt_fp s_pad s_pop_arg
    s_printf_core s_states s_xdigits slots ssp_cells ssp_cells_eq tp.
    exact (@SharedPrintfWalks_PrintfCoreWalk1AndPrintfCoreWalk5.PrintfCoreWalk1.PCore1.L_EXIT1_g segs St PE0 img_lo
      img_hi s_printf_core g___stack_chk_guard s___fwritex
      s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
      s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
      s___interceptor_trampoline_memset s___stack_chk_fail_local s___stack_chk_guard s__ZN6__asanL17kSuppressionTypesE
      s___asan_shadow_memory_dynamic_address ZCP ZOKP ZRG_s___stack_chk_guard ZORD ssp_cells ssp_cells_eq ctx_all Fp B
      BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt
      LO RG_stk RG_img).
  Qed.
  Lemma A_SCAN : p2_S_SCAN.
  Proof using A A0 AP B BS Fp HA HF RG_fmt RNG VA ZCP ZIMG ZOKP ZORD ZRG_g___stack_chk_guard canary ctx_all d_1328
    d_1440 d_1512 d_1528 d_1704 fmt g___stack_chk_guard gp img_hi img_lo lo m0 q ra s0e s10e s11e s1e s2e s3e s4e s5e
    s6e s7e s8e s9e s__ZN6__asanL17kSuppressionTypesE s____errno_location s___asan_shadow_memory_dynamic_address
    s___fwritex s___interceptor_trampoline_memset s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen
    s___interceptor_trampoline_wctomb s___stack_chk_fail_local s___stack_chk_guard s_fmt_fp s_pad s_pop_arg
    s_printf_core s_states s_xdigits slots tp.
    exact (@SharedPrintfWalks_PrintfCoreWalk4AndPrintfCoreWalk2.PrintfCoreWalk4.PCore4.L_SCAN_g segs St PE0 img_lo
      img_hi s_printf_core g___stack_chk_guard s___fwritex
      s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
      s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
      s___interceptor_trampoline_memset s___stack_chk_fail_local s___stack_chk_guard s__ZN6__asanL17kSuppressionTypesE
      s___asan_shadow_memory_dynamic_address ZCP ZOKP ZRG_g___stack_chk_guard ZORD ZIMG ctx_all Fp B BS RNG ra q gp tp
      s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots HF HA A0 RG_fmt).
  Qed.
  Lemma A_FLAGS : p2_S_FLAGS.
  Proof using A AP B BS Fp HF RG_fmt RNG VA ZCP ZOKP ZORD canary ctx_all d_1328 d_1440 d_1512 d_1528 d_1704 fmt
    g___stack_chk_guard gp img_hi img_lo lo m0 q ra s0e s10e s11e s1e s2e s3e s4e s5e s6e s7e s8e s9e
    s__ZN6__asanL17kSuppressionTypesE s____errno_location s___asan_shadow_memory_dynamic_address s___fwritex
    s___interceptor_trampoline_memset s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen
    s___interceptor_trampoline_wctomb s___stack_chk_fail_local s___stack_chk_guard s_fmt_fp s_pad s_pop_arg
    s_printf_core s_states s_xdigits slots tp.
    exact (@SharedPrintfWalks_PrintfCoreWalk1AndPrintfCoreWalk5.PrintfCoreWalk1.PCore1.L_FLAGS_g segs St PE0 img_lo
      img_hi s_printf_core g___stack_chk_guard s___fwritex
      s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
      s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
      s___interceptor_trampoline_memset s___stack_chk_fail_local s___stack_chk_guard s__ZN6__asanL17kSuppressionTypesE
      s___asan_shadow_memory_dynamic_address ZCP ZOKP ZORD ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e
      s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots HF RG_fmt).
  Qed.
  Lemma A_WLOOP : p2_S_WLOOP.
  Proof using A AP B BS Fp HF LO RG_fmt RG_stk RNG VA ZCP ZOKP ZORD canary ctx_all d_1328 d_1440 d_1512 d_1528 d_1704
    fmt g___stack_chk_guard gp img_hi img_lo lo m0 nla nlt q ra s0e s10e s11e s1e s2e s3e s4e s5e s6e s7e s8e s9e
    s__ZN6__asanL17kSuppressionTypesE s____errno_location s___asan_shadow_memory_dynamic_address s___fwritex
    s___interceptor_trampoline_memset s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen
    s___interceptor_trampoline_wctomb s___stack_chk_fail_local s___stack_chk_guard s_fmt_fp s_pad s_pop_arg
    s_printf_core s_states s_xdigits slots tp.
    exact (@PrintfCoreWalk3.PCore3.L_WLOOP_g segs St PE0 img_lo img_hi s_printf_core g___stack_chk_guard s___fwritex
      s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
      s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
      s___interceptor_trampoline_memset s___stack_chk_fail_local s___stack_chk_guard s__ZN6__asanL17kSuppressionTypesE
      s___asan_shadow_memory_dynamic_address ZCP ZOKP ZORD ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e
      s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots nla nlt HF LO RG_stk RG_fmt).
  Qed.
  Lemma A_WIDTH : p2_S_WIDTH.
  Proof using A AP B BS Fp HF LO RG_fmt RG_stk RNG VA ZCP ZOKP ZORD canary ctx_all d_1328 d_1440 d_1512 d_1528 d_1704
    fmt g___stack_chk_guard gp img_hi img_lo lo m0 nla nlt q ra s0e s10e s11e s1e s2e s3e s4e s5e s6e s7e s8e s9e
    s__ZN6__asanL17kSuppressionTypesE s____errno_location s___asan_shadow_memory_dynamic_address s___fwritex
    s___interceptor_trampoline_memset s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen
    s___interceptor_trampoline_wctomb s___stack_chk_fail_local s___stack_chk_guard s_fmt_fp s_pad s_pop_arg
    s_printf_core s_states s_xdigits slots tp.
    exact (@PrintfCoreWalk3.PCore3.L_WIDTH_g segs St PE0 img_lo img_hi s_printf_core g___stack_chk_guard s___fwritex
      s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
      s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
      s___interceptor_trampoline_memset s___stack_chk_fail_local s___stack_chk_guard s__ZN6__asanL17kSuppressionTypesE
      s___asan_shadow_memory_dynamic_address ZCP ZOKP ZORD ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e
      s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots nla nlt HF A_WLOOP).
  Qed.
  Lemma A_PLOOP : p2_S_PLOOP.
  Proof using A AP B BS Fp HF LO RG_fmt RG_stk RNG VA ZCP ZOKP ZORD canary ctx_all d_1328 d_1440 d_1512 d_1528 d_1704
    fmt g___stack_chk_guard gp img_hi img_lo lo m0 nla nlt q ra s0e s10e s11e s1e s2e s3e s4e s5e s6e s7e s8e s9e
    s__ZN6__asanL17kSuppressionTypesE s____errno_location s___asan_shadow_memory_dynamic_address s___fwritex
    s___interceptor_trampoline_memset s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen
    s___interceptor_trampoline_wctomb s___stack_chk_fail_local s___stack_chk_guard s_fmt_fp s_pad s_pop_arg
    s_printf_core s_states s_xdigits slots tp.
    exact (@PrintfCoreWalk3.PCore3.L_PLOOP_g segs St PE0 img_lo img_hi s_printf_core g___stack_chk_guard s___fwritex
      s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
      s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
      s___interceptor_trampoline_memset s___stack_chk_fail_local s___stack_chk_guard s__ZN6__asanL17kSuppressionTypesE
      s___asan_shadow_memory_dynamic_address ZCP ZOKP ZORD ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e
      s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots nla nlt HF LO RG_stk RG_fmt).
  Qed.
  Lemma A_PREC : p2_S_PREC.
  Proof using A AP B BS Fp HF LO RG_fmt RG_stk RNG VA ZCP ZOKP ZORD canary ctx_all d_1328 d_1440 d_1512 d_1528 d_1704
    fmt g___stack_chk_guard gp img_hi img_lo lo m0 nla nlt q ra s0e s10e s11e s1e s2e s3e s4e s5e s6e s7e s8e s9e
    s__ZN6__asanL17kSuppressionTypesE s____errno_location s___asan_shadow_memory_dynamic_address s___fwritex
    s___interceptor_trampoline_memset s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen
    s___interceptor_trampoline_wctomb s___stack_chk_fail_local s___stack_chk_guard s_fmt_fp s_pad s_pop_arg
    s_printf_core s_states s_xdigits slots tp.
    exact (@PrintfCoreWalk3.PCore3.L_PREC_g segs St PE0 img_lo img_hi s_printf_core g___stack_chk_guard s___fwritex
      s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
      s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
      s___interceptor_trampoline_memset s___stack_chk_fail_local s___stack_chk_guard s__ZN6__asanL17kSuppressionTypesE
      s___asan_shadow_memory_dynamic_address ZCP ZOKP ZORD ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e
      s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots nla nlt HF RG_fmt A_PLOOP).
  Qed.
  Lemma A_STATE : p2_S_STATE.
  Proof using A AP B BS Fp HF RG_fmt RG_img RNG VA ZCP ZOKP ZORD ZRG_s_states canary ctx_all d_1328 d_1440 d_1512 d_1528
    d_1704 fmt g___stack_chk_guard gp img_hi img_lo lo m0 q ra s0e s10e s11e s1e s2e s3e s4e s5e s6e s7e s8e s9e
    s__ZN6__asanL17kSuppressionTypesE s____errno_location s___asan_shadow_memory_dynamic_address s___fwritex
    s___interceptor_trampoline_memset s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen
    s___interceptor_trampoline_wctomb s___stack_chk_fail_local s___stack_chk_guard s_fmt_fp s_pad s_pop_arg
    s_printf_core s_states s_xdigits slots states0_bytes tp.
    exact (@PrintfCoreWalk3.PCore3.L_STATE_g segs St PE0 img_lo img_hi s_printf_core g___stack_chk_guard s___fwritex
      s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
      s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
      s___interceptor_trampoline_memset s___stack_chk_fail_local s___stack_chk_guard s__ZN6__asanL17kSuppressionTypesE
      s___asan_shadow_memory_dynamic_address ZCP ZOKP ZRG_s_states ZORD ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e
      s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots HF RG_img RG_fmt states0_bytes).
  Qed.
  Lemma A_DIR : p2_S_DIR.
  Proof using A AP B BS Fp HF LO RG_fmt RG_img RG_stk RNG VA ZCP ZOKP ZORD ZRG_s_states canary ctx_all d_1328 d_1440
    d_1512 d_1528 d_1704 fmt g___stack_chk_guard gp img_hi img_lo lo m0 nla nlt q ra s0e s10e s11e s1e s2e s3e s4e s5e
    s6e s7e s8e s9e s__ZN6__asanL17kSuppressionTypesE s____errno_location s___asan_shadow_memory_dynamic_address
    s___fwritex s___interceptor_trampoline_memset s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen
    s___interceptor_trampoline_wctomb s___stack_chk_fail_local s___stack_chk_guard s_fmt_fp s_pad s_pop_arg
    s_printf_core s_states s_xdigits slots states0_bytes tp.
    exact (@SharedPrintfWalks_PrintfCoreWalk4AndPrintfCoreWalk2.PrintfCoreWalk2.PCore2.L_DIR_g segs St PE0 img_lo img_hi
      s_printf_core g___stack_chk_guard s___fwritex
      s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
      s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
      s___interceptor_trampoline_memset s___stack_chk_fail_local s___stack_chk_guard s__ZN6__asanL17kSuppressionTypesE
      s___asan_shadow_memory_dynamic_address ZCP ZOKP ZORD ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e
      s7e s8e s9e s10e s11e m0 lo canary A fmt AP VA slots nla nlt HF LO RG_stk RG_fmt A_FLAGS A_WIDTH A_PREC A_STATE).
  Qed.
  Lemma A_T6 : p2_S_T6.
  Proof using A AP B BS BS0 F Fp GLO HA HAP HVA KH LO OUT OUTFP QHI RB RC_stk RG_F RG_img RG_stk RNG RR_stk RSK SEP_B
    SEP_F SFL SFR SINK TOPOK VA ZCP ZIMG ZOKP ZORD ZRG_g___stack_chk_guard ZRG_s___asan_shadow_memory_dynamic_address
    ZRG_s___stack_chk_guard args_ok ashenv canary ctx_all d_1328 d_1440 d_1512 d_1528 d_1704 env_now fmt fpcall_stmt
    g___stack_chk_guard gp img_hi img_lo implAM_bind implAM_from_evt implAM_unr_l lo m0 memset_callZ nla nlt out_callq q
    ra rc_now rclean_shclean rstk s0e s10e s11e s1e s2e s3e s4e s5e s6e s7e s8e s9e s__ZN6__asanL17kSuppressionTypesE
    s____errno_location s___asan_shadow_memory_dynamic_address s___fwritex s___interceptor_trampoline_memset
    s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen s___interceptor_trampoline_wctomb
    s___stack_chk_fail_local s___stack_chk_guard s_fmt_fp s_pad s_pop_arg s_printf_core s_states s_xdigits slots
    ssp_cells ssp_cells_eq tp.
    exact (@PrintfCoreWalk3.PCore3.L_T6_g segs St PE0 img_lo img_hi s_printf_core g___stack_chk_guard s___fwritex
      s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
      s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
      s___interceptor_trampoline_memset s___stack_chk_fail_local s___stack_chk_guard s__ZN6__asanL17kSuppressionTypesE
      s___asan_shadow_memory_dynamic_address ZCP ZOKP ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard
      ZRG_s___asan_shadow_memory_dynamic_address ZORD ZIMG ssp_cells ssp_cells_eq ashenv args_ok fpcall_stmt ctx_all
      (@implAM_bind) (@implAM_unr_l) (@implAM_from_evt) rclean_shclean Fp B BS RB SINK TOPOK OUT OUTFP SFR SFL RNG rstk
      ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI
      HA SEP_F SEP_B HAP HVA BS0 KH RSK RG_stk RG_img RG_F RR_stk RC_stk memset_callZ env_now rc_now out_callq).
  Qed.
  Lemma A_T5 : p2_S_T5.
  Proof using A AP B BS BS0 F Fp GLO HA HAP HVA KH LO OUT OUTFP QHI RB RC_stk RG_F RG_img RG_stk RNG RR_stk RSK SEP_B
    SEP_F SFL SFR SINK TOPOK VA ZCP ZIMG ZOKP ZORD ZRG_g___stack_chk_guard ZRG_s___asan_shadow_memory_dynamic_address
    ZRG_s___stack_chk_guard args_ok ashenv canary ctx_all d_1328 d_1440 d_1512 d_1528 d_1704 env_now fmt fpcall_stmt
    g___stack_chk_guard gp img_hi img_lo implAM_bind implAM_from_evt implAM_unr_l lo m0 memset_callZ nla nlt out_callq q
    ra rc_now rclean_shclean rstk s0e s10e s11e s1e s2e s3e s4e s5e s6e s7e s8e s9e s__ZN6__asanL17kSuppressionTypesE
    s____errno_location s___asan_shadow_memory_dynamic_address s___fwritex s___interceptor_trampoline_memset
    s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen s___interceptor_trampoline_wctomb
    s___stack_chk_fail_local s___stack_chk_guard s_fmt_fp s_pad s_pop_arg s_printf_core s_states s_xdigits slots
    ssp_cells ssp_cells_eq tp.
    exact (@SharedPrintfWalks_PrintfCoreWalk4AndPrintfCoreWalk2.PrintfCoreWalk4.PCore4.L_T5_g segs St PE0 img_lo img_hi
      s_printf_core g___stack_chk_guard s___fwritex
      s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
      s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
      s___interceptor_trampoline_memset s___stack_chk_fail_local s___stack_chk_guard s__ZN6__asanL17kSuppressionTypesE
      s___asan_shadow_memory_dynamic_address ZCP ZOKP ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard
      ZRG_s___asan_shadow_memory_dynamic_address ZORD ssp_cells ssp_cells_eq args_ok fpcall_stmt ctx_all (@implAM_bind)
      (@implAM_from_evt) Fp B BS RB SINK TOPOK OUT OUTFP SFL RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e
      s11e F m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI HA SEP_F SEP_B HAP HVA BS0 RG_stk RG_F out_callq A_T6).
  Qed.
  Lemma A_T4 : p2_S_T4.
  Proof using A AP B BS BS0 F Fp GLO HA HAP HVA KH LO OUT OUTFP QHI RB RC_stk RG_F RG_img RG_stk RNG RR_stk RSK SEP_B
    SEP_F SFL SFR SINK TOPOK VA ZCP ZIMG ZOKP ZORD ZRG_g___stack_chk_guard ZRG_s___asan_shadow_memory_dynamic_address
    ZRG_s___stack_chk_guard args_ok ashenv canary ctx_all d_1328 d_1440 d_1512 d_1528 d_1704 env_now fmt fpcall_stmt
    g___stack_chk_guard gp img_hi img_lo implAM_bind implAM_from_evt implAM_unr_l lo m0 memset_callZ nla nlt out_callq q
    ra rc_now rclean_shclean rstk s0e s10e s11e s1e s2e s3e s4e s5e s6e s7e s8e s9e s__ZN6__asanL17kSuppressionTypesE
    s____errno_location s___asan_shadow_memory_dynamic_address s___fwritex s___interceptor_trampoline_memset
    s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen s___interceptor_trampoline_wctomb
    s___stack_chk_fail_local s___stack_chk_guard s_fmt_fp s_pad s_pop_arg s_printf_core s_states s_xdigits slots
    ssp_cells ssp_cells_eq tp.
    exact (@PrintfCoreWalk3.PCore3.L_T4_g segs St PE0 img_lo img_hi s_printf_core g___stack_chk_guard s___fwritex
      s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
      s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
      s___interceptor_trampoline_memset s___stack_chk_fail_local s___stack_chk_guard s__ZN6__asanL17kSuppressionTypesE
      s___asan_shadow_memory_dynamic_address ZCP ZOKP ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard
      ZRG_s___asan_shadow_memory_dynamic_address ZORD ZIMG ssp_cells ssp_cells_eq ashenv args_ok fpcall_stmt ctx_all
      (@implAM_bind) (@implAM_unr_l) (@implAM_from_evt) rclean_shclean Fp B BS RB SINK TOPOK OUT OUTFP SFR SFL RNG rstk
      ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI
      HA SEP_F SEP_B HAP HVA BS0 KH RSK RG_stk RG_img RG_F RR_stk RC_stk memset_callZ env_now rc_now out_callq A_T5).
  Qed.
  Lemma A_T3 : p2_S_T3.
  Proof using A AP B BS BS0 F Fp GLO HA HAP HVA KH LO OUT OUTFP QHI RB RC_stk RG_F RG_img RG_stk RNG RR_stk RSK SEP_B
    SEP_F SFL SFR SINK TOPOK VA ZCP ZIMG ZOKP ZORD ZRG_g___stack_chk_guard ZRG_s___asan_shadow_memory_dynamic_address
    ZRG_s___stack_chk_guard args_ok ashenv canary ctx_all d_1328 d_1440 d_1512 d_1528 d_1704 env_now fmt fpcall_stmt
    g___stack_chk_guard gp img_hi img_lo implAM_bind implAM_from_evt implAM_unr_l lo m0 memset_callZ nla nlt out_callq q
    ra rc_now rclean_shclean rstk s0e s10e s11e s1e s2e s3e s4e s5e s6e s7e s8e s9e s__ZN6__asanL17kSuppressionTypesE
    s____errno_location s___asan_shadow_memory_dynamic_address s___fwritex s___interceptor_trampoline_memset
    s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen s___interceptor_trampoline_wctomb
    s___stack_chk_fail_local s___stack_chk_guard s_fmt_fp s_pad s_pop_arg s_printf_core s_states s_xdigits slots
    ssp_cells ssp_cells_eq tp.
    exact (@PrintfCoreWalk3.PCore3.L_T3_g segs St PE0 img_lo img_hi s_printf_core g___stack_chk_guard s___fwritex
      s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
      s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
      s___interceptor_trampoline_memset s___stack_chk_fail_local s___stack_chk_guard s__ZN6__asanL17kSuppressionTypesE
      s___asan_shadow_memory_dynamic_address ZCP ZOKP ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard
      ZRG_s___asan_shadow_memory_dynamic_address ZORD ZIMG ssp_cells ssp_cells_eq ashenv args_ok fpcall_stmt ctx_all
      (@implAM_bind) (@implAM_unr_l) (@implAM_from_evt) rclean_shclean Fp B BS RB SINK TOPOK OUT OUTFP SFR SFL RNG rstk
      ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI
      HA SEP_F SEP_B HAP HVA BS0 KH RSK RG_stk RG_img RG_F RR_stk RC_stk memset_callZ env_now rc_now out_callq A_T4).
  Qed.
  Lemma A_T2 : p2_S_T2.
  Proof using A AP B BS BS0 F Fp GLO HA HAP HVA KH LO OUT OUTFP QHI RB RC_fmt RC_stk RG_F RG_img RG_stk RNG RPF RR_fmt
    RR_stk RSK SEP_B SEP_F SFL SFR SINK TOPOK VA ZCP ZIMG ZOKP ZORD ZRG_g___stack_chk_guard
    ZRG_s___asan_shadow_memory_dynamic_address ZRG_s___stack_chk_guard args_ok ashenv canary ctx_all d_1328 d_1440
    d_1512 d_1528 d_1704 env_now fmt fpcall_stmt g___stack_chk_guard gp img_hi img_lo implAM_bind implAM_from_evt
    implAM_unr_l lo m0 memset_callZ nla nlt out_callq q ra rc_now rclean_shclean rfmt rstk s0e s10e s11e s1e s2e s3e s4e
    s5e s6e s7e s8e s9e s__ZN6__asanL17kSuppressionTypesE s____errno_location s___asan_shadow_memory_dynamic_address
    s___fwritex s___interceptor_trampoline_memset s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen
    s___interceptor_trampoline_wctomb s___stack_chk_fail_local s___stack_chk_guard s_fmt_fp s_pad s_pop_arg
    s_printf_core s_states s_xdigits slots ssp_cells ssp_cells_eq tp.
    exact (@SharedPrintfWalks_PrintfCoreWalk4AndPrintfCoreWalk2.PrintfCoreWalk4.PCore4.L_T2_g segs St PE0 img_lo img_hi
      s_printf_core g___stack_chk_guard s___fwritex
      s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
      s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
      s___interceptor_trampoline_memset s___stack_chk_fail_local s___stack_chk_guard s__ZN6__asanL17kSuppressionTypesE
      s___asan_shadow_memory_dynamic_address ZCP ZOKP ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard
      ZRG_s___asan_shadow_memory_dynamic_address ZORD ZIMG ssp_cells ssp_cells_eq args_ok fpcall_stmt ctx_all
      (@implAM_bind) (@implAM_from_evt) Fp B BS RB SINK TOPOK OUT OUTFP SFL RNG rfmt ra q gp tp s0e s1e s2e s3e s4e s5e
      s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt LO GLO HA SEP_F SEP_B HAP HVA BS0 RPF RG_stk
      RG_img RG_F RR_fmt RC_fmt out_callq A_T3).
  Qed.
  Lemma A_T1 : p2_S_T1.
  Proof using A AP B BS BS0 F Fp GLO HA HAP HVA KH LO OUT OUTFP QHI RB RC_fmt RC_stk RG_F RG_img RG_stk RNG RPF RR_fmt
    RR_stk RSK SEP_B SEP_F SFL SFR SINK TOPOK VA ZCP ZIMG ZOKP ZORD ZRG_g___stack_chk_guard
    ZRG_s___asan_shadow_memory_dynamic_address ZRG_s___stack_chk_guard args_ok ashenv canary ctx_all d_1328 d_1440
    d_1512 d_1528 d_1704 env_now fmt fpcall_stmt g___stack_chk_guard gp img_hi img_lo implAM_bind implAM_from_evt
    implAM_unr_l lo m0 memset_callZ nla nlt out_callq q ra rc_now rclean_shclean rfmt rstk s0e s10e s11e s1e s2e s3e s4e
    s5e s6e s7e s8e s9e s__ZN6__asanL17kSuppressionTypesE s____errno_location s___asan_shadow_memory_dynamic_address
    s___fwritex s___interceptor_trampoline_memset s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen
    s___interceptor_trampoline_wctomb s___stack_chk_fail_local s___stack_chk_guard s_fmt_fp s_pad s_pop_arg
    s_printf_core s_states s_xdigits slots ssp_cells ssp_cells_eq tp.
    exact (@SharedPrintfWalks_PrintfCoreWalk4AndPrintfCoreWalk2.PrintfCoreWalk2.PCore2.L_T1_g segs St PE0 img_lo img_hi
      s_printf_core g___stack_chk_guard s___fwritex
      s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
      s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
      s___interceptor_trampoline_memset s___stack_chk_fail_local s___stack_chk_guard s__ZN6__asanL17kSuppressionTypesE
      s___asan_shadow_memory_dynamic_address ZCP ZOKP ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard
      ZRG_s___asan_shadow_memory_dynamic_address ZORD ZIMG ssp_cells ssp_cells_eq ashenv args_ok fpcall_stmt ctx_all
      (@implAM_bind) (@implAM_unr_l) (@implAM_from_evt) rclean_shclean Fp B BS RB SINK TOPOK OUT OUTFP SFR SFL RNG rstk
      ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI
      HA SEP_F SEP_B HAP HVA BS0 KH RSK RG_stk RG_img RG_F RR_stk RC_stk memset_callZ env_now rc_now out_callq A_T2).
  Qed.
  Lemma A_TAIL : p2_S_TAIL.
  Proof using A AP B BS BS0 F Fp GLO HA HAP HVA KH LO OUT OUTFP QHI RB RC_fmt RC_stk RG_F RG_img RG_stk RNG RPF RR_fmt
    RR_stk RSK SEP_B SEP_F SFL SFR SINK TOPOK VA ZCP ZIMG ZOKP ZORD ZRG_g___stack_chk_guard
    ZRG_s___asan_shadow_memory_dynamic_address ZRG_s___stack_chk_guard args_ok ashenv canary ctx_all d_1328 d_1440
    d_1512 d_1528 d_1704 env_now fmt fpcall_stmt g___stack_chk_guard gp img_hi img_lo implAM_bind implAM_from_evt
    implAM_ret_l implAM_teq implAM_unr_l lo m0 memset_callZ mteq_assoc mteq_cong mteq_ret_l mteq_sym mteq_trans nla nlt
    out_callq q ra rc_now rclean_shclean rfmt rstk s0e s10e s11e s1e s2e s3e s4e s5e s6e s7e s8e s9e
    s__ZN6__asanL17kSuppressionTypesE s____errno_location s___asan_shadow_memory_dynamic_address s___fwritex
    s___interceptor_trampoline_memset s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen
    s___interceptor_trampoline_wctomb s___stack_chk_fail_local s___stack_chk_guard s_fmt_fp s_pad s_pop_arg
    s_printf_core s_states s_xdigits slots ssp_cells ssp_cells_eq tp.
    exact (@PrintfCoreWalk3.PCore3.L_TAIL_g segs St PE0 img_lo img_hi s_printf_core g___stack_chk_guard s___fwritex
      s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
      s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
      s___interceptor_trampoline_memset s___stack_chk_fail_local s___stack_chk_guard s__ZN6__asanL17kSuppressionTypesE
      s___asan_shadow_memory_dynamic_address ZCP ZOKP ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard
      ZRG_s___asan_shadow_memory_dynamic_address ZORD ssp_cells args_ok fpcall_stmt ctx_all (@implAM_unr_l)
      (@implAM_ret_l) (@implAM_from_evt) (@implAM_teq) (@mteq_sym) (@mteq_trans) (@mteq_assoc) (@mteq_cong)
      (@mteq_ret_l) Fp B BS RB SINK TOPOK OUT OUTFP SFR RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e
      F m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI HA SEP_F SEP_B HAP HVA BS0 RG_stk A_T1 A_T2).
  Qed.
  Lemma A_INTC2 : p2_S_INTC2.
  Proof using A AP B BS BS0 F Fp GLO HA HAP HVA KH LO OUT OUTFP QHI RB RC_fmt RC_stk RG_F RG_img RG_stk RNG RPF RR_fmt
    RR_stk RSK SEP_B SEP_F SFL SFR SINK TOPOK VA ZCP ZIMG ZOKP ZORD ZRG_g___stack_chk_guard
    ZRG_s___asan_shadow_memory_dynamic_address ZRG_s___stack_chk_guard args_ok ashenv canary ctx_all d_1328 d_1440
    d_1512 d_1528 d_1704 env_now fmt fpcall_stmt g___stack_chk_guard gp img_hi img_lo implAM_bind implAM_from_evt
    implAM_ret_l implAM_teq implAM_unr_l lo m0 memset_callZ mteq_assoc mteq_cong mteq_ret_l mteq_sym mteq_trans nla nlt
    out_callq q ra rc_now rclean_shclean rfmt rstk s0e s10e s11e s1e s2e s3e s4e s5e s6e s7e s8e s9e
    s__ZN6__asanL17kSuppressionTypesE s____errno_location s___asan_shadow_memory_dynamic_address s___fwritex
    s___interceptor_trampoline_memset s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen
    s___interceptor_trampoline_wctomb s___stack_chk_fail_local s___stack_chk_guard s_fmt_fp s_pad s_pop_arg
    s_printf_core s_states s_xdigits slots ssp_cells ssp_cells_eq tp.
    exact (@SharedPrintfWalks_PrintfCoreWalk4AndPrintfCoreWalk2.PrintfCoreWalk2.PCore2.L_INTC2_g segs St PE0 img_lo
      img_hi s_printf_core g___stack_chk_guard s___fwritex
      s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
      s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
      s___interceptor_trampoline_memset s___stack_chk_fail_local s___stack_chk_guard s__ZN6__asanL17kSuppressionTypesE
      s___asan_shadow_memory_dynamic_address ZCP ZOKP ZRG_s___asan_shadow_memory_dynamic_address ZORD ZIMG ssp_cells
      args_ok fpcall_stmt ctx_all (@implAM_from_evt) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk ra q gp tp s0e s1e s2e s3e
      s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI RSK RG_stk RR_stk RC_stk
      A_TAIL).
  Qed.
  Lemma A_INTC : p2_S_INTC.
  Proof using A AP B BS BS0 F Fp GLO HA HAP HVA KH LO OUT OUTFP QHI RB RC_fmt RC_stk RG_F RG_img RG_stk RNG RPF RR_fmt
    RR_stk RSK SEP_B SEP_F SFL SFR SINK TOPOK VA ZCP ZIMG ZOKP ZORD ZRG_g___stack_chk_guard
    ZRG_s___asan_shadow_memory_dynamic_address ZRG_s___stack_chk_guard args_ok ashenv canary ctx_all d_1328 d_1440
    d_1512 d_1528 d_1704 env_now fmt fpcall_stmt g___stack_chk_guard gp img_hi img_lo implAM_bind implAM_from_evt
    implAM_ret_l implAM_teq implAM_unr_l lo m0 memset_callZ mteq_assoc mteq_cong mteq_ret_l mteq_sym mteq_trans nla nlt
    out_callq q ra rc_now rclean_shclean rfmt rstk s0e s10e s11e s1e s2e s3e s4e s5e s6e s7e s8e s9e
    s__ZN6__asanL17kSuppressionTypesE s____errno_location s___asan_shadow_memory_dynamic_address s___fwritex
    s___interceptor_trampoline_memset s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen
    s___interceptor_trampoline_wctomb s___stack_chk_fail_local s___stack_chk_guard s_fmt_fp s_pad s_pop_arg
    s_printf_core s_states s_xdigits slots ssp_cells ssp_cells_eq tp.
    exact (@SharedPrintfWalks_PrintfCoreWalk1AndPrintfCoreWalk5.PrintfCoreWalk1.PCore1.L_INTC_g segs St PE0 img_lo
      img_hi s_printf_core g___stack_chk_guard s___fwritex
      s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
      s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
      s___interceptor_trampoline_memset s___stack_chk_fail_local s___stack_chk_guard s__ZN6__asanL17kSuppressionTypesE
      s___asan_shadow_memory_dynamic_address ZCP ZOKP ZORD ssp_cells args_ok fpcall_stmt ctx_all (@implAM_from_evt) Fp B
      BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt
      AP VA slots nla nlt LO RG_stk A_INTC2).
  Qed.
  Lemma A_DLOOP : p2_S_DLOOP.
  Proof using GLO LO QHI RG_stk RNG ZCP ZIMG ZOKP ZORD ZRG_s___asan_shadow_memory_dynamic_address ctx_all d_1328 d_1440
    d_1512 d_1528 d_1704 g___stack_chk_guard gp img_hi img_lo lo q s__ZN6__asanL17kSuppressionTypesE s____errno_location
    s___asan_shadow_memory_dynamic_address s___fwritex s___interceptor_trampoline_memset
    s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen s___interceptor_trampoline_wctomb
    s___stack_chk_fail_local s___stack_chk_guard s_fmt_fp s_pad s_pop_arg s_printf_core s_states s_xdigits tp.
    exact (@SharedPrintfWalks_PrintfCoreWalk4AndPrintfCoreWalk2.PrintfCoreWalk4.PCore4.L_DLOOP_g segs St PE0 img_lo
      img_hi s_printf_core g___stack_chk_guard s___fwritex
      s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
      s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
      s___interceptor_trampoline_memset s___stack_chk_fail_local s___stack_chk_guard s__ZN6__asanL17kSuppressionTypesE
      s___asan_shadow_memory_dynamic_address ZCP ZOKP ZRG_s___asan_shadow_memory_dynamic_address ZORD ZIMG ctx_all RNG q
      gp tp lo LO GLO QHI RG_stk).
  Qed.
  Lemma A_FMTU2 : p2_S_FMTU2.
  Proof using A AP B BS BS0 F Fp GLO HA HAP HVA KH LO OUT OUTFP QHI RB RC_fmt RC_stk RG_F RG_img RG_stk RNG RPF RR_fmt
    RR_stk RSK SEP_B SEP_F SFL SFR SINK TOPOK VA ZCP ZIMG ZOKP ZORD ZRG_g___stack_chk_guard
    ZRG_s__ZN6__asanL17kSuppressionTypesE ZRG_s___asan_shadow_memory_dynamic_address ZRG_s___stack_chk_guard args_ok
    ashenv canary ctx_all d_1328 d_1440 d_1512 d_1528 d_1704 env_now fmt fpcall_stmt g___stack_chk_guard gp img_hi
    img_lo implAM_bind implAM_from_evt implAM_ret_l implAM_teq implAM_unr_l lo m0 memset_callZ mteq_assoc mteq_cong
    mteq_ret_l mteq_sym mteq_trans nla nlt out_callq q ra rc_now rclean_shclean rfmt rstk s0e s10e s11e s1e s2e s3e s4e
    s5e s6e s7e s8e s9e s__ZN6__asanL17kSuppressionTypesE s____errno_location s___asan_shadow_memory_dynamic_address
    s___fwritex s___interceptor_trampoline_memset s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen
    s___interceptor_trampoline_wctomb s___stack_chk_fail_local s___stack_chk_guard s_fmt_fp s_pad s_pop_arg
    s_printf_core s_states s_xdigits slots ssp_cells ssp_cells_eq tp.
    exact (@SharedPrintfWalks_PrintfCoreWalk4AndPrintfCoreWalk2.PrintfCoreWalk4.PCore4.L_FMTU2_g segs St PE0 img_lo
      img_hi s_printf_core g___stack_chk_guard s___fwritex
      s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
      s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
      s___interceptor_trampoline_memset s___stack_chk_fail_local s___stack_chk_guard s__ZN6__asanL17kSuppressionTypesE
      s___asan_shadow_memory_dynamic_address ZCP ZOKP ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard
      ZRG_s__ZN6__asanL17kSuppressionTypesE ZRG_s___asan_shadow_memory_dynamic_address ZORD ZIMG ssp_cells args_ok
      fpcall_stmt ctx_all (@implAM_from_evt) Fp B BS RB SINK TOPOK OUT OUTFP SFR RNG ra q gp tp s0e s1e s2e s3e s4e s5e
      s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI HA SEP_F SEP_B HAP HVA RG_stk
      A_INTC).
  Qed.
  Lemma A_FMTU : p2_S_FMTU.
  Proof using A AP B BS BS0 F Fp GLO HA HAP HVA KH LO OUT OUTFP QHI RB RC_fmt RC_stk RG_F RG_img RG_stk RNG RPF RR_fmt
    RR_stk RSK SEP_B SEP_F SFL SFR SINK TOPOK VA ZCP ZIMG ZOKP ZORD ZRG_g___stack_chk_guard
    ZRG_s__ZN6__asanL17kSuppressionTypesE ZRG_s___asan_shadow_memory_dynamic_address ZRG_s___stack_chk_guard args_ok
    ashenv canary ctx_all d_1328 d_1440 d_1512 d_1528 d_1704 env_now fmt fpcall_stmt g___stack_chk_guard gp img_hi
    img_lo implAM_bind implAM_from_evt implAM_ret_l implAM_teq implAM_unr_l lo m0 memset_callZ mteq_assoc mteq_cong
    mteq_ret_l mteq_sym mteq_trans nla nlt out_callq q ra rc_now rclean_shclean rfmt rstk s0e s10e s11e s1e s2e s3e s4e
    s5e s6e s7e s8e s9e s__ZN6__asanL17kSuppressionTypesE s____errno_location s___asan_shadow_memory_dynamic_address
    s___fwritex s___interceptor_trampoline_memset s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen
    s___interceptor_trampoline_wctomb s___stack_chk_fail_local s___stack_chk_guard s_fmt_fp s_pad s_pop_arg
    s_printf_core s_states s_xdigits slots ssp_cells ssp_cells_eq tp.
    exact (@SharedPrintfWalks_PrintfCoreWalk4AndPrintfCoreWalk2.PrintfCoreWalk4.PCore4.L_FMTU_g segs St PE0 img_lo
      img_hi s_printf_core g___stack_chk_guard s___fwritex
      s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
      s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
      s___interceptor_trampoline_memset s___stack_chk_fail_local s___stack_chk_guard s__ZN6__asanL17kSuppressionTypesE
      s___asan_shadow_memory_dynamic_address ZCP ZOKP ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard
      ZRG_s___asan_shadow_memory_dynamic_address ZORD ssp_cells args_ok fpcall_stmt ctx_all (@implAM_from_evt) Fp B BS
      RB SINK TOPOK OUT OUTFP SFR RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt
      AP VA slots nla nlt LO GLO HA SEP_F SEP_B HAP HVA RG_stk A_FMTU2 A_DLOOP).
  Qed.
  Lemma A_CV_D : p2_S_CV_D.
  Proof using A AP B BS BS0 F Fp GLO HA HAP HVA KH LO OUT OUTFP QHI RB RC_fmt RC_stk RG_F RG_img RG_stk RNG RPF RR_fmt
    RR_stk RSK SEP_B SEP_F SFL SFR SINK TOPOK VA ZCP ZIMG ZOKP ZORD ZRG_g___stack_chk_guard
    ZRG_s__ZN6__asanL17kSuppressionTypesE ZRG_s___asan_shadow_memory_dynamic_address ZRG_s___stack_chk_guard args_ok
    ashenv canary ctx_all d_1328 d_1440 d_1512 d_1528 d_1704 env_now fmt fpcall_stmt g___stack_chk_guard gp img_hi
    img_lo implAM_bind implAM_from_evt implAM_ret_l implAM_teq implAM_unr_l lo m0 memset_callZ mteq_assoc mteq_cong
    mteq_ret_l mteq_sym mteq_trans nla nlt out_callq pfx_bytes q ra rc_now rclean_shclean rfmt rstk s0e s10e s11e s1e
    s2e s3e s4e s5e s6e s7e s8e s9e s__ZN6__asanL17kSuppressionTypesE s____errno_location
    s___asan_shadow_memory_dynamic_address s___fwritex s___interceptor_trampoline_memset
    s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen s___interceptor_trampoline_wctomb
    s___stack_chk_fail_local s___stack_chk_guard s_fmt_fp s_pad s_pop_arg s_printf_core s_states s_xdigits slots
    ssp_cells ssp_cells_eq tp.
    exact (@SharedPrintfWalks_PrintfCoreWalk1AndPrintfCoreWalk5.PrintfCoreWalk1.PCore1.L_CV_D_g segs St PE0 img_lo
      img_hi s_printf_core g___stack_chk_guard s___fwritex
      s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
      s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
      s___interceptor_trampoline_memset s___stack_chk_fail_local s___stack_chk_guard s__ZN6__asanL17kSuppressionTypesE
      s___asan_shadow_memory_dynamic_address ZCP ZOKP ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard
      ZRG_s___asan_shadow_memory_dynamic_address ZORD ZIMG ssp_cells args_ok fpcall_stmt ctx_all (@implAM_from_evt) Fp B
      BS RB SINK TOPOK OUT OUTFP SFR RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A
      fmt AP VA slots nla nlt LO GLO QHI HA SEP_F SEP_B HAP HVA RG_stk pfx_bytes A_FMTU).
  Qed.
  Lemma A_CV_U : p2_S_CV_U.
  Proof using A AP B BS BS0 F Fp GLO HA HAP HVA KH LO OUT OUTFP QHI RB RC_fmt RC_stk RG_F RG_img RG_stk RNG RPF RR_fmt
    RR_stk RSK SEP_B SEP_F SFL SFR SINK TOPOK VA ZCP ZIMG ZOKP ZORD ZRG_g___stack_chk_guard
    ZRG_s__ZN6__asanL17kSuppressionTypesE ZRG_s___asan_shadow_memory_dynamic_address ZRG_s___stack_chk_guard args_ok
    ashenv canary ctx_all d_1328 d_1440 d_1512 d_1528 d_1704 env_now fmt fpcall_stmt g___stack_chk_guard gp img_hi
    img_lo implAM_bind implAM_from_evt implAM_ret_l implAM_teq implAM_unr_l lo m0 memset_callZ mteq_assoc mteq_cong
    mteq_ret_l mteq_sym mteq_trans nla nlt out_callq pfx_bytes q ra rc_now rclean_shclean rfmt rstk s0e s10e s11e s1e
    s2e s3e s4e s5e s6e s7e s8e s9e s__ZN6__asanL17kSuppressionTypesE s____errno_location
    s___asan_shadow_memory_dynamic_address s___fwritex s___interceptor_trampoline_memset
    s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen s___interceptor_trampoline_wctomb
    s___stack_chk_fail_local s___stack_chk_guard s_fmt_fp s_pad s_pop_arg s_printf_core s_states s_xdigits slots
    ssp_cells ssp_cells_eq tp.
    exact (@SharedPrintfWalks_PrintfCoreWalk1AndPrintfCoreWalk5.PrintfCoreWalk1.PCore1.L_CV_U_g segs St PE0 img_lo
      img_hi s_printf_core g___stack_chk_guard s___fwritex
      s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
      s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
      s___interceptor_trampoline_memset s___stack_chk_fail_local s___stack_chk_guard s__ZN6__asanL17kSuppressionTypesE
      s___asan_shadow_memory_dynamic_address ZCP ZOKP ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard
      ZRG_s___asan_shadow_memory_dynamic_address ZORD ZIMG ssp_cells args_ok fpcall_stmt ctx_all (@implAM_from_evt) Fp B
      BS RB SINK TOPOK OUT OUTFP SFR RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A
      fmt AP VA slots nla nlt LO GLO QHI HA SEP_F SEP_B HAP HVA RG_stk pfx_bytes A_FMTU).
  Qed.
  Lemma A_XLOOP : p2_S_XLOOP.
  Proof using GLO LO QHI RG_img RG_stk RNG ZCP ZIMG ZOKP ZORD ZRG_s_xdigits ctx_all d_1328 d_1440 d_1512 d_1528 d_1704
    g___stack_chk_guard gp img_hi img_lo lo q s__ZN6__asanL17kSuppressionTypesE s____errno_location
    s___asan_shadow_memory_dynamic_address s___fwritex s___interceptor_trampoline_memset
    s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen s___interceptor_trampoline_wctomb
    s___stack_chk_fail_local s___stack_chk_guard s_fmt_fp s_pad s_pop_arg s_printf_core s_states s_xdigits tp
    xdigits_bytes.
    exact (@SharedPrintfWalks_PrintfCoreWalk4AndPrintfCoreWalk2.PrintfCoreWalk4.PCore4.L_XLOOP_g segs St PE0 img_lo
      img_hi s_printf_core g___stack_chk_guard s___fwritex
      s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
      s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
      s___interceptor_trampoline_memset s___stack_chk_fail_local s___stack_chk_guard s__ZN6__asanL17kSuppressionTypesE
      s___asan_shadow_memory_dynamic_address ZCP ZOKP ZRG_s_xdigits ZORD ZIMG ctx_all RNG q gp tp lo LO GLO QHI RG_stk
      RG_img xdigits_bytes).
  Qed.
  Lemma A_CV_X : p2_S_CV_X.
  Proof using A AP B BS BS0 F Fp GLO HA HAP HVA KH LO OUT OUTFP QHI RB RC_fmt RC_stk RG_F RG_img RG_stk RNG RPF RR_fmt
    RR_stk RSK SEP_B SEP_F SFL SFR SINK TOPOK VA ZCP ZIMG ZOKP ZORD ZRG_g___stack_chk_guard
    ZRG_s___asan_shadow_memory_dynamic_address ZRG_s___stack_chk_guard ZRG_s_xdigits args_ok ashenv canary ctx_all
    d_1328 d_1440 d_1512 d_1528 d_1704 env_now fmt fpcall_stmt g___stack_chk_guard gp img_hi img_lo implAM_bind
    implAM_from_evt implAM_ret_l implAM_teq implAM_unr_l lo m0 memset_callZ mteq_assoc mteq_cong mteq_ret_l mteq_sym
    mteq_trans nla nlt out_callq pfx_bytes q ra rc_now rclean_shclean rfmt rstk s0e s10e s11e s1e s2e s3e s4e s5e s6e
    s7e s8e s9e s__ZN6__asanL17kSuppressionTypesE s____errno_location s___asan_shadow_memory_dynamic_address s___fwritex
    s___interceptor_trampoline_memset s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen
    s___interceptor_trampoline_wctomb s___stack_chk_fail_local s___stack_chk_guard s_fmt_fp s_pad s_pop_arg
    s_printf_core s_states s_xdigits slots ssp_cells ssp_cells_eq tp xdigits_bytes.
    exact (@SharedPrintfWalks_PrintfCoreWalk1AndPrintfCoreWalk5.PrintfCoreWalk1.PCore1.L_CV_X_g segs St PE0 img_lo
      img_hi s_printf_core g___stack_chk_guard s___fwritex
      s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
      s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
      s___interceptor_trampoline_memset s___stack_chk_fail_local s___stack_chk_guard s__ZN6__asanL17kSuppressionTypesE
      s___asan_shadow_memory_dynamic_address ZCP ZOKP ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard
      ZRG_s___asan_shadow_memory_dynamic_address ZORD ZIMG ssp_cells args_ok fpcall_stmt ctx_all (@implAM_from_evt) Fp B
      BS RB SINK TOPOK OUT OUTFP SFR RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A
      fmt AP VA slots nla nlt LO GLO QHI HA SEP_F SEP_B HAP HVA RG_stk pfx_bytes A_INTC A_XLOOP).
  Qed.
  Lemma A_CV_S : p2_S_CV_S.
  Proof using A AP B BS BS0 F Fp GLO HA HAP HVA KH LO OUT OUTFP QHI RB RC_fmt RC_stk RG_F RG_img RG_stk RNG RPF RR_fmt
    RR_stk RSK SEP_B SEP_F SFL SFR SINK TOPOK VA ZCP ZIMG ZOKP ZORD ZRG_g___stack_chk_guard
    ZRG_s___asan_shadow_memory_dynamic_address ZRG_s___stack_chk_guard args_ok ashenv canary ctx_all d_1328 d_1440
    d_1512 d_1528 d_1704 env_now fmt fpcall_stmt g___stack_chk_guard gp img_hi img_lo implAM_bind implAM_from_evt
    implAM_ret_l implAM_teq implAM_unr_l inreg_sub lo m0 memset_callZ mteq_assoc mteq_cong mteq_ret_l mteq_sym
    mteq_trans nla nlt out_callq pfx_bytes q ra rc_now rclean_shclean rfmt rstk s0e s10e s11e s1e s2e s3e s4e s5e s6e
    s7e s8e s9e s__ZN6__asanL17kSuppressionTypesE s____errno_location s___asan_shadow_memory_dynamic_address s___fwritex
    s___interceptor_trampoline_memset s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen
    s___interceptor_trampoline_wctomb s___stack_chk_fail_local s___stack_chk_guard s_fmt_fp s_pad s_pop_arg
    s_printf_core s_states s_xdigits slots ssp_cells ssp_cells_eq strnlen_callq strnlen_rl_cstr tp.
    exact (@SharedPrintfWalks_PrintfCoreWalk1AndPrintfCoreWalk5.PrintfCoreWalk1.PCore1.L_CV_S_g segs St PE0 img_lo
      img_hi s_printf_core g___stack_chk_guard s___fwritex
      s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
      s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
      s___interceptor_trampoline_memset s___stack_chk_fail_local s___stack_chk_guard s__ZN6__asanL17kSuppressionTypesE
      s___asan_shadow_memory_dynamic_address ZCP ZOKP ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard
      ZRG_s___asan_shadow_memory_dynamic_address ZORD ZIMG ssp_cells args_ok fpcall_stmt ctx_all (@implAM_unr_l)
      (@implAM_from_evt) inreg_sub strnlen_rl_cstr Fp B BS RB SINK TOPOK OUT OUTFP SFR RNG ra q gp tp s0e s1e s2e s3e
      s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI HA SEP_F SEP_B HAP HVA BS0
      RG_stk pfx_bytes strnlen_callq A_TAIL).
  Qed.
  Lemma A_CV_FP : p2_S_CV_FP.
  Proof using A AP B BS F Fp GLO HA HAP HVA LO OUT OUTFP RB RG_stk RNG SEP_B SEP_F SINK TOPOK VA ZCP ZOKP ZORD
    ZRG_g___stack_chk_guard ZRG_s___asan_shadow_memory_dynamic_address ZRG_s___stack_chk_guard args_ok canary ctx_all
    d_1328 d_1440 d_1512 d_1528 d_1704 fmt fp_callq fpcall_stmt g___stack_chk_guard gp img_hi img_lo implAM_assoc
    implAM_bind implAM_from_evt implAM_ret_l implAM_unr_l lo m0 nla nlt q ra s0e s10e s11e s1e s2e s3e s4e s5e s6e s7e
    s8e s9e s__ZN6__asanL17kSuppressionTypesE s____errno_location s___asan_shadow_memory_dynamic_address s___fwritex
    s___interceptor_trampoline_memset s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen
    s___interceptor_trampoline_wctomb s___stack_chk_fail_local s___stack_chk_guard s_fmt_fp s_pad s_pop_arg
    s_printf_core s_states s_xdigits slots ssp_cells ssp_cells_eq tp.
    exact (@SharedPrintfWalks_PrintfCoreWalk1AndPrintfCoreWalk5.PrintfCoreWalk1.PCore1.L_CV_FP_g segs St PE0 img_lo
      img_hi s_printf_core g___stack_chk_guard s___fwritex
      s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
      s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
      s___interceptor_trampoline_memset s___stack_chk_fail_local s___stack_chk_guard s__ZN6__asanL17kSuppressionTypesE
      s___asan_shadow_memory_dynamic_address ZCP ZOKP ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard
      ZRG_s___asan_shadow_memory_dynamic_address ZORD ssp_cells ssp_cells_eq args_ok fpcall_stmt ctx_all (@implAM_bind)
      (@implAM_unr_l) (@implAM_assoc) (@implAM_ret_l) (@implAM_from_evt) Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp
      s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt LO GLO HA SEP_F SEP_B
      HAP HVA RG_stk fp_callq).
  Qed.
  Lemma A_CONV : p2_S_CONV.
  Proof using A AP B BS BS0 F Fp GLO HA HAP HF HVA JTOK JT_D JT_FP JT_S JT_U JT_X KH LO OUT OUTFP QHI RB RC_fmt RC_stk
    RG_F RG_fmt RG_img RG_stk RNG RPF RR_fmt RR_stk RSK SEP_B SEP_F SFL SFR SINK TOPOK VA VAHI ZCP ZIMG ZOKP ZORD
    ZRG_d_1328 ZRG_g___stack_chk_guard ZRG_s__ZN6__asanL17kSuppressionTypesE ZRG_s___asan_shadow_memory_dynamic_address
    ZRG_s___stack_chk_guard ZRG_s_xdigits arg_ok arg_ok_g arg_ok_i arg_ok_s_W arg_ok_u args_ok args_ok_cons args_ok_nil
    ashenv canary ctx_all d_1328 d_1440 d_1512 d_1528 d_1704 env_now fmt fp_callq fpcall_stmt g___stack_chk_guard gp
    img_hi img_lo implAM_assoc implAM_bind implAM_from_evt implAM_ret_l implAM_teq implAM_unr_l inreg_sub jD0 jD1 jD2
    jD3 jF0 jF1 jF2 jF3 jS0 jS1 jS2 jS3 jU0 jU1 jU2 jU3 jX0 jX1 jX2 jX3 lo m0 memset_callZ mteq_assoc mteq_cong
    mteq_ret_l mteq_sym mteq_trans nla nlt out_callq pfx_bytes pop_arg_callq q ra rc_now rclean_shclean rfmt rstk s0e
    s10e s11e s1e s2e s3e s4e s5e s6e s7e s8e s9e s__ZN6__asanL17kSuppressionTypesE s____errno_location
    s___asan_shadow_memory_dynamic_address s___fwritex s___interceptor_trampoline_memset
    s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen s___interceptor_trampoline_wctomb
    s___stack_chk_fail_local s___stack_chk_guard s_fmt_fp s_pad s_pop_arg s_printf_core s_states s_xdigits slots
    ssp_cells ssp_cells_eq strnlen_callq strnlen_rl_cstr tp xdigits_bytes.
    exact (@SharedPrintfWalks_PrintfCoreWalk1AndPrintfCoreWalk5.PrintfCoreWalk5.PCore5.L_CONV_g segs St PE0 img_lo
      img_hi s_printf_core g___stack_chk_guard s___fwritex
      s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
      s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
      s___interceptor_trampoline_memset s___stack_chk_fail_local s___stack_chk_guard s__ZN6__asanL17kSuppressionTypesE
      s___asan_shadow_memory_dynamic_address ZCP ZOKP ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard
      ZRG_s__ZN6__asanL17kSuppressionTypesE ZRG_s___asan_shadow_memory_dynamic_address ZORD ZIMG ssp_cells arg_ok
      args_ok fpcall_stmt ctx_all (@implAM_unr_l) (@implAM_from_evt) Fp B BS RB SINK TOPOK OUT OUTFP SFR SFL RNG ra q gp
      tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt HF LO GLO HA SEP_F
      SEP_B HAP HVA VAHI RG_stk RG_img RG_F RG_fmt arg_ok_s_W pop_arg_callq ZRG_d_1328 A_CV_D A_CV_U A_CV_X A_CV_S
      A_CV_FP jS0 jS1 jS2 jS3 jD0 jD1 jD2 jD3 jU0 jU1 jU2 jU3 jX0 jX1 jX2 jX3 jF0 jF1 jF2 jF3 JT_S JT_D JT_U JT_X JT_FP
      args_ok_nil args_ok_cons arg_ok_i arg_ok_u arg_ok_g JTOK).
  Qed.
  Lemma A_HEAD : forall fuel, p2_S_HEAD fuel.
  Proof using A A0 AP B BS BS0 F Fp GLO HA HAP HF HVA JTOK JT_D JT_FP JT_S JT_U JT_X KH LO OUT OUTFP QHI RB RC_fmt
    RC_stk RFM RG_F RG_fmt RG_img RG_stk RNG RPF RR_fmt RR_stk RSK SEP_B SEP_F SFL SFR SINK TOPOK VA VAHI ZCP ZIMG ZOKP
    ZORD ZRG_d_1328 ZRG_g___stack_chk_guard ZRG_s__ZN6__asanL17kSuppressionTypesE
    ZRG_s___asan_shadow_memory_dynamic_address ZRG_s___stack_chk_guard ZRG_s_states ZRG_s_xdigits arg_ok arg_ok_g
    arg_ok_i arg_ok_s_W arg_ok_u args_ok args_ok_cons args_ok_nil ashenv canary ctx_all d_1328 d_1440 d_1512 d_1528
    d_1704 env_now fmt fp_callq fpcall_stmt g___stack_chk_guard gp img_hi img_lo implAM_assoc implAM_bind
    implAM_from_evt implAM_ret_l implAM_teq implAM_unr_l inreg_sub jD0 jD1 jD2 jD3 jF0 jF1 jF2 jF3 jS0 jS1 jS2 jS3 jU0
    jU1 jU2 jU3 jX0 jX1 jX2 jX3 lo m0 memset_callZ mteq_assoc mteq_cong mteq_ret_l mteq_sym mteq_trans nla nlt out_callq
    pfx_bytes pop_arg_callq q ra rc_now rclean_shclean rfmt rstk s0e s10e s11e s1e s2e s3e s4e s5e s6e s7e s8e s9e
    s__ZN6__asanL17kSuppressionTypesE s____errno_location s___asan_shadow_memory_dynamic_address s___fwritex
    s___interceptor_trampoline_memset s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen
    s___interceptor_trampoline_wctomb s___stack_chk_fail_local s___stack_chk_guard s_fmt_fp s_pad s_pop_arg
    s_printf_core s_states s_xdigits slots ssp_cells ssp_cells_eq states0_bytes strnlen_callq strnlen_rl_cstr tp
    xdigits_bytes.
    exact (@SharedPrintfWalks_PrintfCoreWalk4AndPrintfCoreWalk2.PrintfCoreWalk2.PCore2.L_HEAD_g segs St PE0 img_lo
      img_hi s_printf_core g___stack_chk_guard s___fwritex
      s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
      s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
      s___interceptor_trampoline_memset s___stack_chk_fail_local s___stack_chk_guard s__ZN6__asanL17kSuppressionTypesE
      s___asan_shadow_memory_dynamic_address ZCP ZOKP ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard
      ZRG_s__ZN6__asanL17kSuppressionTypesE ZRG_s___asan_shadow_memory_dynamic_address ZORD ZIMG ssp_cells ssp_cells_eq
      args_ok fpcall_stmt ctx_all (@implAM_bind) (@implAM_from_evt) Fp B BS RB SINK TOPOK OUT OUTFP SFL RNG rfmt ra q gp
      tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt HF LO GLO HA SEP_F
      SEP_B HAP HVA A0 VAHI BS0 RFM RG_F RG_fmt RR_fmt RC_fmt out_callq A_SCAN A_DIR A_CONV A_END).
  Qed.
  Lemma A_P1 : p2_S_P1.
  Proof using A A0 AP B BS F Fp HA HF LO RG_fmt RG_img RG_stk RNG VA ZCP ZIMG ZOKP ZORD ZRG_g___stack_chk_guard
    ZRG_s___stack_chk_guard ZRG_s_states canary ctx_all d_1328 d_1440 d_1512 d_1528 d_1704 fc0 fmt g___stack_chk_guard
    gp img_hi img_lo lo m0 nla nlt q ra s0e s10e s11e s1e s2e s3e s4e s5e s6e s7e s8e s9e
    s__ZN6__asanL17kSuppressionTypesE s____errno_location s___asan_shadow_memory_dynamic_address s___fwritex
    s___interceptor_trampoline_memset s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen
    s___interceptor_trampoline_wctomb s___stack_chk_fail_local s___stack_chk_guard s_fmt_fp s_pad s_pop_arg
    s_printf_core s_states s_xdigits slots ssp_cells ssp_cells_eq states0_bytes tp.
    exact (@SharedPrintfWalks_PrintfCoreWalk4AndPrintfCoreWalk2.PrintfCoreWalk4.PCore4.L_P1_g segs St PE0 img_lo img_hi
      s_printf_core g___stack_chk_guard s___fwritex
      s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
      s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
      s___interceptor_trampoline_memset s___stack_chk_fail_local s___stack_chk_guard s__ZN6__asanL17kSuppressionTypesE
      s___asan_shadow_memory_dynamic_address ZCP ZOKP ZORD ssp_cells ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e
      s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt HF LO RG_stk RG_fmt A_SCAN A_DIR
      A_EXIT1).
  Qed.
  Lemma A_PRO : p2_S_PRO.
  Proof using A AP B BS F Fp GLO HA HAP HVA LO QHI RG_img RG_stk RNG VA ZCP ZOKP ZORD ZRG_g___stack_chk_guard
    ZRG_s___stack_chk_guard canary ctx_all d_1328 d_1440 d_1512 d_1528 d_1704 fc0 fmt g___stack_chk_guard gp img_hi
    img_lo lo m0 nla nlt q ra s0e s10e s11e s1e s2e s3e s4e s5e s6e s7e s8e s9e s__ZN6__asanL17kSuppressionTypesE
    s____errno_location s___asan_shadow_memory_dynamic_address s___fwritex s___interceptor_trampoline_memset
    s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen s___interceptor_trampoline_wctomb
    s___stack_chk_fail_local s___stack_chk_guard s_fmt_fp s_pad s_pop_arg s_printf_core s_states s_xdigits slots
    ssp_cells ssp_cells_eq tp.
    exact (@SharedPrintfWalks_PrintfCoreWalk4AndPrintfCoreWalk2.PrintfCoreWalk4.PCore4.L_PRO_g segs St PE0 img_lo img_hi
      s_printf_core g___stack_chk_guard s___fwritex
      s_states s_pop_arg d_1328 s_fmt_fp d_1440 d_1512 s____errno_location d_1528 s___interceptor_trampoline_strerror
      s___interceptor_trampoline_strnlen d_1704 s_xdigits s___interceptor_trampoline_wctomb s_pad
      s___interceptor_trampoline_memset s___stack_chk_fail_local s___stack_chk_guard s__ZN6__asanL17kSuppressionTypesE
      s___asan_shadow_memory_dynamic_address ZCP ZOKP ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard ZORD ssp_cells
      ssp_cells_eq ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A
      fmt AP VA slots nla nlt LO GLO QHI HA HAP HVA RG_stk RG_img).
  Qed.

  Lemma L_CORE2_g : forall (x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 : word) (st : St) (i : Z) (args : list parg),
      SINK m0 st -> stk segs m0 lo q -> mem_inv segs m0 -> bytes_at segs m0 A (zb fmt) -> va_area m0 VA slots ->
      ssp_cells m0 canary ->
      rw_cells segs m0 AP [C8 (Z_to_bv 64 (VA + 8 * i))] -> (0 <= i)%Z ->
      args_ok Fp B BS RNG m0 lo q AP (skipn (Z.to_nat i) slots) args ->
      Forall (fpcall_stmt Fp B BS RB SINK TOPOK OUTFP) (fp_calls (length fmt) fmt args) ->
      (0 < Fp)%Z -> (Fp + 232 <= 2^64)%Z ->
      implAM RNG (printf_model OUT OUTFP fmt args) st p2_POST
        (MS (mkR ra (Z_to_bv 64 q) gp tp x5 x6 x7 s0e s1e FPv (Z_to_bv 64 A) (Z_to_bv 64 AP) nla nlt x15 x16 x17
                 s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e x28 x29 x30 x31)
            F (Z_to_bv 64 s_printf_core) fc0 None m0 (seg_rom segs)).
  Proof using A A0 AP B BS BS0 ENV0 F FRM0 Fp GLO HA HAP HF HVA JTOK JT_D JT_FP JT_S JT_U JT_X KH LO OUT OUTFP QHI RB
    RBI RC_B RC_fmt RC_stk RFM RG_B RG_F RG_ap RG_fmt RG_img RG_stk RG_va RNG RPF RR_B RR_fmt RR_stk RSK SEP_B SEP_F SFL
    SFR SINK TOK TOPOK TQ VA VAHI ZCP ZIMG ZOKP ZORD ZRG_d_1328 ZRG_g___stack_chk_guard
    ZRG_s__ZN6__asanL17kSuppressionTypesE ZRG_s___asan_shadow_memory_dynamic_address ZRG_s___stack_chk_guard
    ZRG_s_states ZRG_s_xdigits arg_ok arg_ok_W arg_ok_g arg_ok_i arg_ok_s_W arg_ok_u args_ok args_ok_W args_ok_cons
    args_ok_nil ashenv canary ctx_all d_1328 d_1440 d_1512 d_1528 d_1704 env_now fc0 fmt fp_callq fpcall_stmt
    g___stack_chk_guard gp img_hi img_lo implAM_assoc implAM_bind implAM_from_evt implAM_mono implAM_ret_l implAM_teq
    implAM_unr_l inreg_sub jD0 jD1 jD2 jD3 jF0 jF1 jF2 jF3 jS0 jS1 jS2 jS3 jU0 jU1 jU2 jU3 jX0 jX1 jX2 jX3 lo m0
    memset_callZ mteq_assoc mteq_cong mteq_ret_l mteq_sym mteq_trans nla nlt out_callq pfx_bytes pop_arg_callq q ra
    rc_now rclean_shclean rfmt rstk s0e s10e s11e s1e s2e s3e s4e s5e s6e s7e s8e s9e s__ZN6__asanL17kSuppressionTypesE
    s____errno_location s___asan_shadow_memory_dynamic_address s___fwritex s___interceptor_trampoline_memset
    s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen s___interceptor_trampoline_wctomb
    s___stack_chk_fail_local s___stack_chk_guard s_fmt_fp s_pad s_pop_arg s_printf_core s_states s_xdigits slots
    ssp_cells ssp_cells_eq states0_bytes strnlen_callq strnlen_rl_cstr tp xdigits_bytes.
    p2_ord.
    intros x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 st i args HS0 ST0 MI0 BY0 VAA0 SSP0 APC0 Hi AOK FPC HF0 HF1.
    unfold PC_DEPTH in LO.
    unfold printf_model. p2_ienter.
    replace (Z_to_bv 64 s_printf_core) with (Z_to_bv 64 (s_printf_core + 0)) by (rewrite Z.add_0_r; reflexivity).
    stmt A_PRO as NXP.
    eapply (NXP x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 Fp); [exact ST0 | exact MI0 | exact BY0 | exact VAA0 | exact SSP0 |
      lia | ].
    intros m pfx s2s za pl plp alo ahi j128 digs pad a0' a1' a2' a3' FI MUq LOW DIG PAD.
    pose proof FI as FI'. destruct FI' as (MI & MU & WM & _).
    assert (HS : SINK m st).
    { eapply (SFR [(q + -544, q)]%Z m0 m st HS0 MUq WM); (apply Forall_cons; [cbn [fst snd]; lia | apply Forall_nil]). }
    assert (APC : rw_cells segs m AP [C8 (Z_to_bv 64 (VA + 8 * i))]).
    { eapply rw_cells_transport; [ | exact MUq | exact WM | cbn [disjoint_from]; simpl_sizes; lia]. exact APC0. }
    stmt (A_HEAD (length fmt)) as NXH.
    jumpM (eapply NXH with (i := 0%Z) (cnt := 0%Z) (l := 0%Z) (k := i) (args := args));
      [ exact FI | exact LOW | exact DIG | exact PAD | exact HS | exact APC | lia | exact AOK | exact FPC
      | exact FRM0 | apply PrintfCoreKit.PCore.Fok_refl_g | lia | lia | lia | unfold INT_MAX; lia ].
  Qed.
  Local Tactic Notation "jump" tactic3(tac) := eapply evtF_eq; [ | tac ]; [ mseq | .. ].
  Lemma L_CORE1_g : forall (x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 : word),
      stk segs m0 lo q -> mem_inv segs m0 -> bytes_at segs m0 A (zb fmt) -> va_area m0 VA slots -> ssp_cells m0 canary
        ->
      pass1_ok fmt = true ->
      evtF segs RNG (p2_POST1 0)
        (MS (mkR ra (Z_to_bv 64 q) gp tp x5 x6 x7 s0e s1e (Z_to_bv 64 0) (Z_to_bv 64 A) (Z_to_bv 64 AP) nla nlt x15 x16
          x17
                 s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e x28 x29 x30 x31)
            F (Z_to_bv 64 s_printf_core) fc0 None m0 (seg_rom segs)).
  Proof using A A0 AP B BS F Fp GLO HA HAP HF HVA LO QHI RG_fmt RG_img RG_stk RNG VA ZCP ZIMG ZOKP ZORD
    ZRG_g___stack_chk_guard ZRG_s___stack_chk_guard ZRG_s_states canary ctx_all d_1328 d_1440 d_1512 d_1528 d_1704 fc0
    fmt g___stack_chk_guard gp img_hi img_lo lo m0 nla nlt q ra s0e s10e s11e s1e s2e s3e s4e s5e s6e s7e s8e s9e
    s__ZN6__asanL17kSuppressionTypesE s____errno_location s___asan_shadow_memory_dynamic_address s___fwritex
    s___interceptor_trampoline_memset s___interceptor_trampoline_strerror s___interceptor_trampoline_strnlen
    s___interceptor_trampoline_wctomb s___stack_chk_fail_local s___stack_chk_guard s_fmt_fp s_pad s_pop_arg
    s_printf_core s_states s_xdigits slots ssp_cells ssp_cells_eq states0_bytes tp.
    p2_ord.
    intros x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 ST0 MI0 BY0 VAA0 SSP0 P1.
    unfold PC_DEPTH in LO.
    replace (Z_to_bv 64 s_printf_core) with (Z_to_bv 64 (s_printf_core + 0)) by (rewrite Z.add_0_r; reflexivity).
    stmt A_PRO as NXP.
    eapply (NXP x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 0%Z); [exact ST0 | exact MI0 | exact BY0 | exact VAA0 | exact SSP0
      | lia | ].
    intros m pfx s2s za pl plp alo ahi j128 digs pad a0' a1' a2' a3' FI MUq LOW DIG PAD.
    stmt A_P1 as NX1.
    jump (eapply NX1; [ exact FI | eapply munch_weaken; [|exact MUq]; unfold sub_fp; cbn [outside]; intros; lia | exact
      LOW | exact DIG | exact PAD | exact P1 ]).
  Qed.
End PrintfCore.
End CANSEC3.
End PCoreWhole.
