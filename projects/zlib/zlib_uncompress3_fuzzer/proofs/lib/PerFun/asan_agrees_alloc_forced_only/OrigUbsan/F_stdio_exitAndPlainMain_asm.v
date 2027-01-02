(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: moved to the UBSan build's addresses (numbers by the address map between the plain
   and UBSan builds, then by symbol; module paths Plain -> PlainUT, the image binding PlainU0/PImg), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_stdio_exit.v (lines 1-20 and 35-180),
   at theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 1 section lemma;
   stdio_exit_proof proved by zshared/P5se2.v's stdio_exit_walk (the code of __stdio_exit, __ofl_lock and __lock read by
   code_okb checks) in place of its own walk; the unused lemma bv_eqb_refl and Ltacs if_refl and if_lit removed; the
   Require of F_stdout_write removed, as another of its Requires already loads it (the Import of F_stdout_write kept).
   *)
(* Modified by Theorem Labs, 2026-12: 2 Local redefinitions of tactics from Stdlib's Zify, so its
   proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: its Require and Import lines load Link/W_Ubsan_1a.v in the place of the removed
   PlainUT files that it replaces. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: moved to the UBSan build's addresses (numbers by the address map between the plain
   and UBSan builds, then by symbol; module paths Plain -> PlainUT, the image binding PlainU0/PImg), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/PlainMain_asm.v (lines 1-47), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; removed the Require of Exit, Startup and StdioFiles, which it does not
   use; lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia
   likewise; Proof using lines that clear unused section variables on 2 section lemmas; the Require of
   F_fwritex_stdout removed, as another of its Requires already loads it (the Import of F_fwritex_stdout kept). *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/F_stdio_exit.v, SHA-256
   5820e86ffa43179e555fc0f1e7233adcec0a8d6de2b52a0341bb820fa0c7b7c3 and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/PlainMain_asm.v, SHA-256
   caa506aeb0df82332c3dccb2ceec53d7dfdcf9f9c3fbd8b89a9e362917dcd6b4; 2 files joined in one, each a module with its old
   name; asan_agrees_alloc_forced_only/PlainUT/F_stdio_exit.v for the UBSan program without the zlib patch: its image,
   the names and addresses of its functions and data; asan_agrees_alloc_forced_only/PlainUT/PlainMain_asm.v for the
   UBSan program without the zlib patch: its image, the names and addresses of its functions and data; comments added or
   reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/OrigUbsan/F_stdio_exitAndPlainMain_asm_2.v,
   SHA-256 86c0ae3497815fb763142962bd5d60c9b01ad9f026fa11cb8d161c94e361320d; 2 modules of that file joined in this one;
   lemmas, definitions and tactics that nothing uses left out; loads and names of other files brought up to date;
   comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/OrigUbsan/F_stdio_exitAndPlainMain_asm.v,
   SHA-256 9ad3ef1b039e64d0d7c0c425de9a13599de5cddf25cd6a936a8862ffb0844f3b; with the module paths of this target. *)
(* 2 modules, each named after the file that it was; other files name them F_stdio_exitAndPlainMain_asm.<module>:
   F_stdio_exit, PlainMain_asm. *)
From Stdlib Require ZArith.ZArith Lists.List micromega.Lia Bool.Bool NArith.NArith.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu
  EquivalenceDefinition.Equivalence LinuxProcessSem.StackLayout LinuxProcessSem.Fs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac ITree Nodes
  Decode SysStepAndMonadX MachineStepsAndNumberGoals MemAnd3More MachineSteps_MStateAndPropExec Cells
  RegsEquivAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require SFModel
  F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  StdioAnd5More
  Prog KStepAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigUbsan Require
  F_syscallsAndStdioFiles F_printf_ifaceAnd5More PImg UbsanPrintfEntryAndCore F_fwritex_stderr F_stdio_flush
  RF_ntf_EAnd4More UbsanAllocSlotAndMeta Harness_iface RDriver_iface UbsanDriver.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Link Require W_OrigUbsan_1a.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require C8_2_general3 OffsetPairAnd3More
  SymPlainAnd3More P5lock P5se2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require ITreeA
  StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only Require TopLevel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain Require RunDraw.

Module F_stdio_exit.
(* The text of asan_agrees_alloc_forced_only/PlainUT/F_stdio_exitAndPlainMain_asm.v (module F_stdio_exit)
   for the UBSan program without the zlib patch: that program's image, names and addresses. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode
    SysStepAndMonadX.SysStep.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.SFModel.
Import SysStepAndMonadX.MonadX.
Import Prelim StdioAnd5More.Monad StdioAnd5More.Stdio
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Prog.
Import F_syscallsAndStdioFiles.F_syscalls F_syscallsAndStdioFiles.StdioFiles F_printf_ifaceAnd5More.Stdio_kit.
Import F_fmt_fp_lib.
Import F_printf_ifaceAnd5More.F_stdio_write
  C8_2_general3.F_stdout_write
  F_printf_ifaceAnd5More.F_stdout_write
  W_OrigUbsan_1a.F_fwritex_stdout.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigUbsan.PImg.
Import MachineStepsAndNumberGoals.Step MemAnd3More.Mem.
Import ITreeA StepFAndExecF.StepF StepFAndExecF.ExecF.
Import OffsetPairAnd3More.CodeAt SymPlainAnd3More.SymPlain P5lock P5se2.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).

Section StdioExit.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Hypothesis get_set : forall s so, get_so (set_so so s) = so.
  Hypothesis set_set : forall s so so', set_so so' (set_so so s) = set_so so' s.
  Hypothesis set_get : forall s, set_so (get_so s) s = s.

  Theorem stdio_exit_proof : stdio_exit_spec_stmt get_so set_so.
  Proof using St get_so set_so get_set set_set set_get. ltac2:(PinC.pin_clear [@St; @get_so; @set_so; @get_set;
    @set_set; @set_get]).
    assert (C0 : code_ok psegs Symbols.OrigUbsan.s___stdio_exit (__stdio_exit_items Symbols.OrigUbsan.s___ofl_lock
      Symbols.OrigUbsan.s___stdin_used Symbols.OrigUbsan.s___lockfile Symbols.OrigUbsan.s___stdout_used
      Symbols.OrigUbsan.s___stderr_used))
      by (apply code_okb_sound; vm_compute; reflexivity).
    assert (C1 : code_ok psegs Symbols.OrigUbsan.s___ofl_lock (__ofl_lock_items Symbols.OrigUbsan.s_ofl_lock
      Symbols.OrigUbsan.s___lock))
      by (apply code_okb_sound; vm_compute; reflexivity).
    assert (C2 : code_ok psegs Symbols.OrigUbsan.s___lock (__lock_items Symbols.OrigUbsan.s___libc_p3))
      by (apply code_okb_sound; vm_compute; reflexivity).
    assert (C3 : code_ok psegs (Symbols.OrigUbsan.s___lock + 504) __lock_ret_items)
      by (apply code_okb_sound; vm_compute; reflexivity).
  unfold stdio_exit_spec_stmt. intros until tm1. intros ST LIBC OFL SIN SOU SEU SOF SEF GOT GUARD MI -> LO GLO SP47.
  destruct SOF as (flags & mode & tail & bufbytes & FC & FL72 & BUF & BUFP & BUFL & INACT).
  destruct SEF as (eflags & emode & ee & ewend & etail & EFC).
  pose proof (stdio_exit_walk get_so set_so psegs (atnP (at_node psegs)) fstP allF 0x10000 Symbols.OrigUbsan.Seg.top
    Symbols.OrigUbsan.s___stdio_exit Symbols.OrigUbsan.s___ofl_lock Symbols.OrigUbsan.s___lock
      Symbols.OrigUbsan.s___lockfile
    Symbols.OrigUbsan.s___stdin_used Symbols.OrigUbsan.s___stdout_used Symbols.OrigUbsan.s___stderr_used
      Symbols.OrigUbsan.s_ofl_lock
    Symbols.OrigUbsan.s___libc_p3 wfn_of lbf_of so_after RSTDOUT RSTDOUT_BUF RSTDERR Symbols.OrigUbsan.s___stdio_close
    Symbols.OrigUbsan.s___stdio_seek got_ssp ssp_guard GLOBALS_TOP Symbols.OrigUbsan.Sec.e_bss
    (proj1 C0) (proj2 C0) (proj1 C1) (proj2 C1) (proj1 C2) (proj2 C2)
    (proj1 C3) (proj2 C3) ltac:(vm_compute; reflexivity)) as W.
  match type of W with ?H -> _ => assert (ZHW : H) end.
  { clear W. intros ra' sp' gp' tp' t0' t1' t2' s0' s1' a0' a1' a2' a3' a4' a5' a6' a7' s2' s3' s4' s5' s6' s7' s8' s9'
      s10' s11' t3' t4' t5' t6' F' fc' m' st flags' mode' tail' lo' canary Kw ACT FC' FL64 BUFB' BUFL' E0 E1 E2 ST' LO'
      GLO' GOT' GRD' MI' RS R0 SP' KW.
    rewrite (ret_pc_even (wfn_of (get_so st))) by (unfold wfn_of; destruct (so_first (get_so st)); cbn; lia).
    eapply implF_epost_mono.
    { apply (impl_implF_eq_e psegs (at_node psegs) _
               (fun p => stdout_writefn_post get_so set_so ra' sp' gp' tp' s0' s1' s2' s3' s4' s5' s6' s7' s8' s9'
                           s10' s11' F' fc' flags' mode' tail' (zlength (@nil Z)) lo' canary m' st (fst p) (snd p))).
      exact (stdout_writefn_spec get_so set_so get_set set_set ra' sp' gp' tp' t0' t1' t2' s0' s1' a0' a1' a2' a3' a4'
               a5' a6' a7' s2' s3' s4' s5' s6' s7' s8' s9' s10' s11' t3' t4' t5' t6' F' fc' m' st flags' mode' tail' []
               0 lo' canary ACT FC' FL64 BUFB' BUFL' (bytes_at_nil psegs m' 0 ltac:(lia)) E0 E1 E2 ST' LO' GLO'
               (conj GOT' GRD') MI' ltac:(lia) ltac:(unfold zlength; simpl; lia) SP' ltac:(unfold zlength; simpl; lia)
               (or_introl eq_refl)). }
    intros [u st'] R' ms' [ER PO]. split; [exact ER|]. cbn [fst snd] in PO |- *.
    destruct PO as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6''
                    & m'' & -> & MU & WM & MI'' & ST'' & FC'' & [GOT'' GRD''] & ->).
    destruct u. apply KW; assumption. }
  specialize (W ZHW). clear ZHW.
  unfold implM. apply (implF_impl_e psegs (at_node psegs) _
    (fun p ms' => stdio_exit_post set_so ra sp gp (Z_to_bv 64 RTP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo
                    guard m s (fst p) (snd p) ms')).
  eapply (@implF_epost_mono _ _ _ _ _ _ _ (fun p R' ms' => R' = allF /\ stdio_exit_post set_so ra sp gp
                                  (Z_to_bv 64 RTP) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo guard m s (fst p)
                                  (snd p) ms') _ _).
  2:{ intros a R' ms' [_ H]. exact H. }
  apply (W ra sp gp (Z_to_bv 64 RTP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m lo s guard 0 flags mode tail bufbytes _ _ _ _ _ _ ST
           LIBC OFL SIN (or_introl eq_refl) SOU SEU FC FL72 BUF BUFP BUFL INACT EFC).
  - exists eflags, emode, (Z_to_bv 64 0xffffffff), 0, Symbols.OrigUbsan.s___stdio_close, ewend, ee, 0,
      Symbols.OrigUbsan.s___stdio_write, Symbols.OrigUbsan.s___stdio_seek, RSTDERR_BUF, 0, 2, etail.
    reflexivity.
  - exact GOT.
  - exact GUARD.
  - exact MI.
  - exact LO.
  - exact GLO.
  - apply rng_allF; unfold GLOBALS_TOP in GLO; lia.
  - apply rng_allF; lia.
  - apply rng_allF; lia.
  - exact SP47.
  - intros E0 t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MU WM MI' ST' FC' BUF' EFC' GOT' GUARD'.
    unfold stdio_exit_post.
    exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', (get_so s), m'.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI'|]. split; [exact ST'|].
    split; [rewrite set_get; reflexivity|].
    split; [exists flags, mode, tail, bufbytes; split; [exact FC'|]; split; [exact FL72|]; split; [exact BUF'|];
            split; [exact BUFP|]; split; [exact BUFL|exact INACT]|].
    split; [exact E0|].
    split; [exists eflags, emode, ee, ewend, etail; exact EFC'|].
    split; [exact GOT' | exact GUARD'].
  - intros NE t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MU WM MI' ST' FC' BUF' EFC' GOT' GUARD'.
    unfold stdio_exit_post.
    exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', (so_after (get_so s)), m'.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI'|]. split; [exact ST'|].
    split; [reflexivity|].
    split.
    { exists flags, mode, tail, bufbytes. split; [exact FC'|]. split; [exact FL72|]. split; [exact BUF'|].
      split; [reflexivity|]. split; [unfold zlength; cbn; lia|]. intros X; discriminate X. }
    split; [reflexivity|].
    split; [exists eflags, emode, ee, ewend, etail; exact EFC'|].
    split; [exact GOT' | exact GUARD'].
  Qed.
End StdioExit.

Theorem stdio_exit_proof_ps : stdio_exit_spec_stmt ps_so set_so_ps.
Proof.
  apply stdio_exit_proof.
  - intros s so. reflexivity.
  - intros s so so'. reflexivity.
  - intros [mm b f so]. reflexivity.
Qed.
End F_stdio_exit.

Module PlainMain_asm.
(* The text of asan_agrees_alloc_forced_only/PlainUT/F_stdio_exitAndPlainMain_asm.v (module PlainMain_asm)
   for the UBSan program without the zlib patch: that program's image, names and addresses. *)

Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.Fs LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Sem.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Cells
  MemAnd3More.Exec
  MachineStepsAndNumberGoals.Step
    RegsEquivAnd2More.Frame
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode
    RegsEquivAnd2More.RegsEquiv
    RegsEquivAnd2More.Image.
Import F_printf_ifaceAnd5More.F_printf_iface F_printf_ifaceAnd5More.Stdio_iface.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigUbsan.PImg.
Import UbsanPrintfEntryAndCore.F_fprintf
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigUbsan.F_fwritex_stderr
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigUbsan.F_stdio_flush
  W_OrigUbsan_1a.F_fwrite
  UbsanPrintfEntryAndCore.F_vfprintf
  UbsanPrintfEntryAndCore.F_vfprintf_stdout
  W_OrigUbsan_1a.F_fwritex_stdout
  F_stdio_exitAndPlainMain_asm.F_stdio_exit.
Import RF_ntf_EAnd4More.RMalloc_iface
  UbsanAllocSlotAndMeta.RF_malloc_spec.
Import W_OrigUbsan_1a.RF_free_spec.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigUbsan.Harness_iface
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigUbsan.RDriver_iface
  UbsanDriver.RF_target_run.
Import W_OrigUbsan_1a.RF_main.
Import KStepAnd2More.PState StdioAnd5More.Monad StdioAnd5More.Stdio StdioAnd5More.Driver
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Prog.
Import TopLevel.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain.RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Section CANSEC1. Context {rc : runConstT} {rl : runLaunchT}.
Lemma plain_target_run_closed : fuzz_one_stmt -> ptarget_run_stmt.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros FUZZ.
  exact (ptarget_run_proof rmalloc_spec rfree_spec_proof FUZZ
           (emit_printf_proof PState ps_so set_so_ps) fwritex_stdout_proof).
Qed.

Lemma plain_main_closed : fuzz_one_stmt -> pmain_stmt.
Proof using rc rl. ltac2:(PinC.pin_clear [@rc; @rl]).
  intros FUZZ.
  exact (plain_main_proof rmalloc_spec rfree_spec_proof (fprintf_diag_proof PState) fwritex_stderr_proof
           stdio_write_flush_proof fwrite_diag_proof towrite_proof (plain_target_run_closed FUZZ)).
Qed.
End CANSEC1.
End PlainMain_asm.
