(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a Require sentence that named both kinds is split in two. *)
(* Modified by Theorem Labs, 2026-12: copied from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AD_handoff0.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67 (with the change that the line above names), with these modules of its
   Require lines re-pointed: asan_ubsan_agrees_alloc_forced_only/BothMain -> ck/AMainBoth; Spec/MallocCtrl required (not
   imported) after the first ck Require line, as the modules it replaces loaded it: it sets Keyed Unification for every
   file that loads it (Global Set); the rest word for word. Addresses of this build written as names of its symbol
   module, Symbols.AsanUbsan, with offsets; 2 duplicate definitions and 2 duplicate tactics deleted (one copy of each is
   kept in asan_agrees_alloc_forced_only/Common/Stdio_pure.v, the module ARepInit_kit of ck/C8_6.v and ck/AsanFree.v); a
   duplicate definition deleted (one copy is moved to asan_agrees_alloc_forced_only/AS/MainEntry.v); it now imports
   asan_agrees_alloc_forced_only/AS/MainEntry.v (for zlit_of), the module ARepInit_kit of ck/C8_6.v (for mf) and
   ck/AsanFree.v (for round_dn64 and round_up64), which hold the kept copies; the Require of F_module_dtor removed, as
   another of its Requires already loads it (the Import of F_module_dtor kept); its tactics aimg and pf are Local; 2
   Local redefinitions that set the tactic hooks addr_diff and transport_after_call back to their release bodies, copied
   (renamed with _default) in the Defaults_ modules of ck/C8_1.v; 1 other Local redefinition, of transport_chunks, with
   the body that a release file gives it, but with names in it written with a longer module path in front (for example
   store_ctx as OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); a Require of
   ck/C8.v; 7 Import sentences of modules of the merged ck/ files (for example Import C8_6.ARepInit_kit), 5 of them
   between the parts of 1 Require sentence of the release text, which is split around them; 1 Import sentence by full
   module path, of F_module_dtor. *)
(* Modified by Theorem Labs, 2026-12: 5 Local redefinitions of tactics from Stdlib's Zify and Lia and from
   asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the lemmas astat_shg0 to astat_shg10 split off their first cell, of zero bytes,
   with the new local tactic zeros_first, which calls zeros_first_of of asan_agrees_alloc_forced_only/Lib/Image.v with
   three lemmas of this file; it proves the cover test on its own, so that Qed keeps its VM cast; astg_init scans the
   image once and uses img_run_rw_cells of asan_agrees_alloc_forced_only/Lib/Image.v; run_rw_cells is proved by
   img_run_rw_cells of that file. *)
(* Modified by Theorem Labs, 2026-12: copied from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AD_main.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67 (with the change that the line above names), with these modules of its
   Require lines re-pointed: asan_ubsan_agrees_alloc_forced_only/BothW/AMain_asm -> ck/PBMain_asm;
   asan_ubsan_agrees_alloc_forced_only/BothMain -> ck/AMainBoth;
   asan_ubsan_agrees_alloc_forced_only/Spec/AsanHandoffBoth -> ck/PAAsanStart and ck/PAAsanStartU (a Require sentence
   that then names two folders is split by folder); the Require of ck/AMainBoth put before the BothW Require lines
   (ck/AMainBoth also states BothW/ADriver_iface's ASTAGE, so ASTAGE keeps naming BothW/ADriver_iface's);
   Spec/MallocCtrl required (not imported) after the first ck Require line, as the modules it replaces loaded it: it
   sets Keyed Unification for every file that loads it (Global Set); the rest word for word; lia's entry points first
   run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof using lines that
   clear unused section variables on 4 section lemmas. Addresses of this build written as names of its symbol module,
   Symbols.AsanUbsan, with offsets. This change also deletes three notations that no proof uses; its tactics fix_ret and
   rpc are Local; 1 Local redefinition that sets the tactic hook addr_diff back to its release body, copied (renamed
   with _default) in the Defaults_ modules of ck/C8_1.v; a Require of ck/C8.v, in place of the release text's Requires
   of AD_ctx, AD_diag, AD_kit, AD_main_A, AD_main_B1, AD_main_B2, AD_main_B3, AD_main_B4, AD_main_C, AD_main_D,
   AD_target_run, I_memcpy, I_printf_formats, I_read and Stdio_kit2, which are modules of the merged ck/ files; 9 Import
   sentences of modules of the merged ck/ files (for example Import C8_1.ABase), with 1 Require sentence of the release
   text split into parts around them. *)
(* Modified by Theorem Labs, 2026-12: copied from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AD_handoff.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67 (with the change that the line above names), with these modules of its
   Require lines re-pointed: asan_ubsan_agrees_alloc_forced_only/Spec/AsanHandoffBoth -> ck/PAAsanStart and
   ck/PAAsanStartU; asan_ubsan_agrees_alloc_forced_only/BothMain -> ck/AMainBoth;
   asan_ubsan_agrees_alloc_forced_only/BothW/AD_main -> ck/PBD_main; asan_ubsan_agrees_alloc_forced_only/BothW/AMain_asm
   -> ck/PBMain_asm; asan_ubsan_agrees_alloc_forced_only/BothW/AD_handoff0 -> ck/PBD_handoff0 (a Require sentence that
   then names two folders is split by folder); Spec/MallocCtrl required (not imported) after the first ck Require line,
   as the modules it replaces loaded it: it sets Keyed Unification for every file that loads it (Global Set); the rest
   word for word; lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its
   Requires); tlia likewise; Proof using lines that clear unused section variables on 4 section lemmas. Addresses of
   this build written as names of its symbol module, Symbols.AsanUbsan, with offsets; the Require of F_module_dtor
   removed, as another of its Requires already loads it (the Import of F_module_dtor kept); 1 Local redefinition that
   sets the tactic hook addr_diff back to its release body, copied (renamed with _default) in the Defaults_ modules of
   ck/C8_1.v; 1 other Local redefinition, of acc_facts, with the body that a release file gives it, but with names in it
   written with a longer module path in front (for example BND_ok as C8_2.I_read.BND_ok); a Require of ck/C8.v, in place
   of the release text's Requires of AD_ctx, AD_kit, AD_main_A, AD_main_B4, AD_main_C and ARepInit_kit, which are
   modules of the merged ck/ files; 11 Import sentences of modules of the merged ck/ files (for example Import
   C8_1.ABase), with 1 Require sentence of the release text split into parts around them; 1 Import sentence by full
   module path, of F_module_dtor. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: three div/mod goals are proved with only the hypotheses that they need. *)
(* Modified by Theorem Labs, 2026-12: 3 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; a qualified name of a module of another merged file starts with that file's name; lines that got too
   long are broken; 3 comments are reworded in the module PBD_handoff0; 4 comments are removed in the modules
   PBD_handoff0 (1), PBD_main (1), PBD_handoff (2); a new comment says what the modules hold; the proofs are the
   sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PBD_handoff0.v,
   sha256 20eb1ae2fe20479f2b48ce6fee3790122a6ca9c69ef54e597a4c4ca6462f81c9;
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PBD_main.v,
   sha256 32776318fef14f5408a36df32606901569ff9550383d28dd1e5671eeef6298f6;
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PBD_handoff.v,
   sha256 0d1464e6c5658eff8ea3559606699e189f32c71be3798b7d990d48d2b5509b80. *)
(* 3 modules, each named after the file that it was; other files name them BothHandoff_PBDHandoff0.<module>. What
   they hold:
   - the hand-over from the start-up to main in the ASan+UBSan build, and the run from there: PBD_handoff0, PBD_main,
     PBD_handoff. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation Strings.String.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.StackLayout LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode
  Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require MainEntry AsanMainEntry.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require C8 ModelSafety_Progress AMainBoth PBMain_asm PAAsanStart
  PAAsanStartU.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Tac Image
  MachineStepsAndNumberGoals SysStep ITree Nodes Decode Arr FP MonadX Bytes InitMem Mem Cells Frame.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require DrvAgree RunDraw Keeps
  FmtFp F_fmt_fp_lib Printf_fmts Printf_pieces.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require ExecF Shadow ITreeA SysStepF
  StepF AsanMachineSteps_MmapAnswers.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require MainFactsBoth
  MainEntryBoth.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require MallocCtrl Prelim Stdio
  STree Monad Driver ProgramModel Prog AsanCtrl AsanEmbed ProgA AsanProgDeps.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg ABytes
  StdioFiles Stdio_kit Stdio_iface F_syscalls BothExit BothStatementsAndWalkKit BothOutputAndExit ABase RtCells AProto
  BothStatementsAndOutput MonadF Strnlen_iface BothRuntimeState.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only Require TopLevel.

Module PBD_handoff0.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation Stdlib.Strings.String.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import MainEntry.
Import C8_6.ARepInit_kit.
Import ModelSafety_Progress.AsanFree.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac Image
  MachineStepsAndNumberGoals.ZBridge
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode Arr FP MonadX Bytes InitMem Mem
  Cells OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame.
Import DrvAgree.
Import ExecF Shadow.
Import AsanMainEntry.MainExport. Import MainFactsBoth MainEntryBoth.
Import AMainBoth.
Import Prelim Stdio.
Import BImg OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ABytes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.StdioFiles.
Import C8_2.StdioFiles.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.Stdio_kit.
Import C8_2.Stdio_kit.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.Stdio_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.F_syscalls.
Import C8_2.F_syscalls.
Import BothExit.AExit.
Import C8_2.AExit.
Import BothOutputAndExit.F_module_dtor.
Import C8_3.F_module_dtor.
Import BothStatementsAndWalkKit.AHarness_iface BothOutputAndExit.ADriver_iface.
Import C8_3.ADriver_iface C8_2.AF_atexit.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Lia.lia ::= lia_tuned.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(Corelib.Init.Datatypes.false).
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_1.Defaults_Step.addr_diff_default E A.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call segs m
  m' MU WM ::= C8_1.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |- _ =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X b
  | _ => OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose true a bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc segs m a bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig segs m
  a bs) end.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section CANSEC1. Context {rc : runConstT}.
Definition ho_pfact_eqb (f g : pfact) : bool :=
  match f, g with
  | PVar n lo hi, PVar n' lo' hi' => Nat.eqb n n' && Z.eqb lo lo' && Z.eqb hi hi'
  | PRange e lo hi, PRange e' lo' hi' => zexp_eqb e e' && Z.eqb lo lo' && Z.eqb hi hi'
  | PDisj a1 n1 a2 n2, PDisj a1' n1' a2' n2' => zexp_eqb a1 a1' && Z.eqb n1 n1' && zexp_eqb a2 a2' && Z.eqb n2 n2'
  | _, _ => false
  end.
Lemma ho_pfact_eqb_eq : forall f g, ho_pfact_eqb f g = true -> f = g.
Proof.
  intros f g H. destruct f, g; cbn in H; try discriminate;
    repeat (apply andb_prop in H as [H ?X]);
    repeat match goal with
    | K : zexp_eqb _ _ = true |- _ => apply zexp_eqb_eq in K
    | K : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in K
    | K : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in K
    end; subst; reflexivity.
Qed.
Lemma ho_pfact_find : forall V (l : list pfact) f,
  Forall (pfact_ok V) l -> existsb (ho_pfact_eqb f) l = true -> pfact_ok V f.
Proof.
  intros V l f HF HE. apply existsb_exists in HE as (g & Hin & Hg). apply ho_pfact_eqb_eq in Hg. subst g.
  exact (proj1 (Forall_forall _ _) HF f Hin).
Qed.

End CANSEC1.
Local Ltac pf V HP f H :=
  pose proof (ho_pfact_find V _ f HP ltac:(vm_compute; reflexivity)) as H; cbn [pfact_ok zv] in H.

Section CANSEC2. Context {rc : runConstT}.
Lemma aimg_chunk : forall V m (l : list mfact) A cs,
  Forall (mfact_ok bsegs V m) l ->
  existsb (fun f => match f with MImg lo' hi' => (lo' <=? A) && (A + Z.of_nat (cells_size cs) <=? hi') | _ => false end) l = true ->
  cells_wf cs -> rw_bytes_b bsegs A (cells_bytes cs) = true -> 0 <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
  rw_cells bsegs m A cs.
Proof.
  intros V m l A cs HM HE WF HB HA HHI.
  pose proof (cells_bytes_length cs WF) as LEN.
  assert (R : forall i, A <= i < A + Z.of_nat (cells_size cs) -> m (wa i) = None).
  { eapply mimg_cover; [exact HM| exact HE]. }
  eapply rw_cells_recast; [apply (rw_cells_image0 bsegs m A (cells_bytes cs))| exact WF| cbn [cells_bytes cbytes]; rewrite app_nil_r; reflexivity| cbn; rewrite LEN, Nat.add_0_r; reflexivity].
  - intros a Ha. rewrite <- (Z_to_bv_bv_unsigned a). apply R. rewrite LEN in Ha. lia.
  - exact HB.
  - exact HA.
  - rewrite LEN. exact HHI.
Qed.

End CANSEC2.
Local Ltac aimg V m HM A cs H :=
  pose proof (aimg_chunk V m _ A cs HM ltac:(vm_compute; reflexivity) ltac:(cbn; repeat split; exact I)
                ltac:(vm_compute; reflexivity) ltac:(lia) ltac:(cbn; lia)) as H.

Notation z64 := (Z_to_bv 64 0).

Section CANSEC3. Context {rc : runConstT}.
Lemma stderr_wfile0_init : forall V m, Forall (mfact_ok bsegs V m) both_mem_facts -> stderr_wfile0 m.
Proof.
  intros V m HM. exists (Z_to_bv 64 5), z64, 0, 0, (repeat (Z_to_bv 8 0) 80).
  split; [| split; [vm_compute; reflexivity| split; [left; reflexivity| lia]]].
  aimg V m HM constr:(Symbols.AsanUbsan.s___stderr_FILE) (file_cells (Z_to_bv 64 5) 0 0 0 F_STDIO_WRITE 0x5f5198 0 2 z64
    0xffffffff (repeat (Z_to_bv 8 0) 80)) H. exact H.
Qed.

Lemma stdout_file_init : forall V m, Forall (mfact_ok bsegs V m) both_mem_facts -> stdout_file m stdout_init.
Proof.
  intros V m HM. exists (Z_to_bv 64 5), z64, (repeat (Z_to_bv 8 0) 80), (repeat (Z_to_bv 8 0) 1024).
  cbn [so_active so_buf so_lbf_nl so_first stdout_init Prelim.zlength length Z.of_nat Z.add].
  split. { aimg V m HM constr:(Symbols.AsanUbsan.s___stdout_FILE) (file_cells (Z_to_bv 64 5) 0 0 0 F_STDOUT_WRITE
    0x5f51a0 1024 1 z64 10 (repeat (Z_to_bv 8 0) 80)) H. exact H. }
  split; [vm_compute; reflexivity|].
  split. { aimg V m HM 0x5f51a0 [CB 1024 (repeat (Z_to_bv 8 0) 1024)] H. exact H. }
  split; [reflexivity|]. split; [unfold zlength; cbn; lia| intros _; reflexivity].
Qed.

Lemma canary_seg_bytes : forall k, (k < 8)%nat ->
  segment_byte_at (seg_bytes Tgt_checksum_fuzzer_both_segment_003) ((Z.to_N Symbols.AsanUbsan.s___stack_chk_guard) -
    0x9b000 + N.of_nat k)%N = Some (Z_to_bv 8 0).
Proof. intros k Hk. do 8 (destruct k as [|k]; [vm_compute; reflexivity|]). lia. Qed.
Lemma canary_wr_at : forall m, wr_at bsegs m Symbols.AsanUbsan.s___stack_chk_guard 8.
Proof.
  intros m. split; [lia|]. split; [lia|]. intros i Hi. unfold wview.
  destruct (m (wa (Symbols.AsanUbsan.s___stack_chk_guard + i))) as [b|] eqn:E; [discriminate|].
  rewrite wa_unsigned by lia. rewrite a_find_segment_1 by lia.
  destruct (Z.leb_spec0 0x10000 (Symbols.AsanUbsan.s___stack_chk_guard + i)); destruct (Z.leb_spec0
    (Symbols.AsanUbsan.s___stack_chk_guard + i + 1) 0x31000); cbn [andb]; try lia.
  destruct (Z.leb_spec0 0x31000 (Symbols.AsanUbsan.s___stack_chk_guard + i)); destruct (Z.leb_spec0
    (Symbols.AsanUbsan.s___stack_chk_guard + i + 1) 0x99000); cbn [andb]; try lia.
  destruct (Z.leb_spec0 0x99000 (Symbols.AsanUbsan.s___stack_chk_guard + i)); destruct (Z.leb_spec0
    (Symbols.AsanUbsan.s___stack_chk_guard + i + 1) 0x9b000); cbn [andb]; try lia.
  destruct (Z.leb_spec0 0x9b000 (Symbols.AsanUbsan.s___stack_chk_guard + i)); destruct (Z.leb_spec0
    (Symbols.AsanUbsan.s___stack_chk_guard + i + 1) 0x5f7000); cbn [andb]; try lia.
  replace (seg_writable Tgt_checksum_fuzzer_both_segment_003) with true by (vm_compute; reflexivity).
  replace (Z.of_N (seg_base Tgt_checksum_fuzzer_both_segment_003)) with 0x9b000 by (vm_compute; reflexivity).
  replace (Z.to_N (Symbols.AsanUbsan.s___stack_chk_guard + i - 0x9b000)) with ((Z.to_N
    Symbols.AsanUbsan.s___stack_chk_guard) - 0x9b000 + N.of_nat (Z.to_nat i))%N by lia.
  rewrite canary_seg_bytes by lia. discriminate.
Qed.
Lemma ssp_guard_init : forall V m, Forall (mfact_ok bsegs V m) both_mem_facts -> rw_cells bsegs m ssp_guard [C8 (Z_to_bv 64 (V 45%nat))].
Proof.
  intros V m HM. mf V m HM (MRo (ZLit Symbols.AsanUbsan.s___stack_chk_guard) 8 (ZV 45)) H. unfold ssp_guard.
  pose proof (cellw_bytes 8 (V 45%nat) eq_refl) as (Cb & Cs & Cwf). change (cellw 8 (V 45%nat)) with (C8 (Z_to_bv 64 (V 45%nat))) in Cb, Cs, Cwf.
  split.
  - split; [cbn; split; [exact Cwf| exact I]|]. cbn [cells_bytes]. rewrite app_nil_r, Cb. exact H.
  - cbn [cells_size]. rewrite Cs. apply canary_wr_at.
Qed.

Lemma errno_init : forall V m, Forall (mfact_ok bsegs V m) both_mem_facts -> rw_cells bsegs m 0x5d49ec [C4 z64].
Proof. intros V m HM. aimg V m HM 0x5d49ec [C4 z64] H. exact H. Qed.
Lemma run_rw_cells : forall m A n (b : byte),
  0 <= n -> (forall i, 0 <= i < n -> m (wa (A + i)) = Some b) -> wr_at bsegs m A n ->
  rw_cells bsegs m A [CB (Z.to_nat n) (repeat b (Z.to_nat n))].
Proof.
  intros m A n b Hn Hz W. apply img_run_rw_cells; [exact Hn| | exact W].
  intros i Hi. unfold mrd. rewrite (Hz i Hi). reflexivity.
Qed.

Lemma rw_cells_join : forall m A n1 n2 (j1 j2 : list byte),
  rw_cells bsegs m A [CB n1 j1] -> rw_cells bsegs m (A + Z.of_nat n1) [CB n2 j2] ->
  rw_cells bsegs m A [CB (n1 + n2)%nat (j1 ++ j2)].
Proof.
  intros m A n1 n2 j1 j2 H1 H2.
  pose proof H1 as [[[L1 _] _] _]. pose proof H2 as [[[L2 _] _] _]. cbn in L1, L2.
  assert (H : rw_cells bsegs m A ([CB n1 j1] ++ [CB n2 j2])).
  { apply (proj2 (rw_cells_app bsegs m A [CB n1 j1] [CB n2 j2])). split; [exact H1|]. cbn [cells_size csize]. rewrite Nat.add_0_r. exact H2. }
  eapply rw_cells_recast; [exact H| cbn; split; [rewrite app_length; lia| exact I]| cbn [cells_bytes cbytes app]; rewrite !app_nil_r; reflexivity| cbn; lia].
Qed.

Lemma rw_C1_CB : forall m A (b : byte), rw_cells bsegs m A [C1 b] -> rw_cells bsegs m A [CB 1 [b]].
Proof. intros m A b H. eapply rw_cells_recast; [exact H| cbn; split; [reflexivity| exact I]| reflexivity| reflexivity]. Qed.

Lemma bytes_eq_of_unsigned : forall (bs bs' : list byte), map bv_unsigned bs = map bv_unsigned bs' -> bs = bs'.
Proof.
  induction bs as [|b bs IH]; intros [|b' bs'] H; cbn in H; try discriminate; [reflexivity|].
  injection H as Hb Hbs. f_equal; [apply bv_eq; exact Hb| apply IH; exact Hbs].
Qed.

Lemma rw_C8_C4 : forall m A (v lo hi : word),
  rw_cells bsegs m A [C8 v] -> cells_bytes [C4 lo; C4 hi] = cells_bytes [C8 v] -> rw_cells bsegs m A [C4 lo].
Proof.
  intros m A v lo hi H E.
  assert (H' : rw_cells bsegs m A ([C4 lo] ++ [C4 hi])).
  { eapply rw_cells_recast; [exact H| cbn; tauto| exact E| reflexivity]. }
  apply (proj1 (rw_cells_app bsegs m A _ _)) in H'. exact (proj1 H').
Qed.

Lemma wr_at_sub' : forall m a n a' n', wr_at bsegs m a n -> 0 <= a' -> a <= a' -> a' + n' <= a + n -> wr_at bsegs m a' n'.
Proof.
  intros m a n a' n' (W1 & W2 & W3) H0 H1 H2. split; [lia|]. split; [lia|]. intros i Hi.
  replace (a' + i) with (a + (a' - a + i)) by lia. apply W3. lia.
Qed.

End CANSEC3.

Section CANSEC4. Context {rc : runConstT}.
Lemma zchunk_pointwise : forall m A n, rw_cells bsegs m A [CB (Z.to_nat n) (zeros n)] -> 0x5f7000 <= A ->
  forall i, 0 <= i < n -> m (wa (A + i)) = Some (Z_to_bv 8 0).
Proof.
  intros m A n [[_ B] _] HA i Hi. cbn [cells_bytes cbytes app] in B. rewrite app_nil_r in B. destruct B as (B0 & B1 & B).
  unfold zeros in B1, B. rewrite repeat_length in B1, B.
  specialize (B (Z.to_nat i) ltac:(lia)).
  rewrite (nth_error_repeat (Z_to_bv 8 0)) in B by lia. rewrite Z2Nat.id in B by lia.
  rewrite ref_mrd_overlay in B; [exact B|]. right. rewrite wa_unsigned; lia.
Qed.

Lemma zlit_of_zv : forall V e z, zlit_of e = Some z -> zv V e = z.
Proof. intros V e z H. destruct e; cbn in H; try discriminate. injection H as ->. reflexivity. Qed.
Definition mzero_covb (lo n : Z) (f : mfact) : bool :=
  match f with
  | MZero a n' => match zlit_of a with Some a' => (a' <=? lo) && (lo + n <=? a' + n') | None => false end
  | MZeroC a n' => match zlit_of a with Some a' => (0x5f7000 <=? a') && ((a' <=? lo) && (lo + n <=? a' + n')) | None => false end
  | _ => false
  end.
Lemma mzero_cover : forall V m (l : list mfact) lo n,
  Forall (mfact_ok bsegs V m) l -> existsb (mzero_covb lo n) l = true ->
  forall i, 0 <= i < n -> m (wa (lo + i)) = Some (Z_to_bv 8 0).
Proof.
  intros V m l lo n HM HE i Hi. apply existsb_exists in HE as (f & Hin & Hf).
  pose proof (proj1 (Forall_forall _ _) HM f Hin) as K.
  destruct f as [? ? ?|a k|? ? ?|a k|? ? ?|? ?|? ?|? ?|? ?]; try discriminate; cbn [mzero_covb] in Hf;
    destruct (zlit_of a) as [a'|] eqn:E; try discriminate; apply (zlit_of_zv V) in E; cbn [mfact_ok] in K; rewrite E in K.
  - apply andb_prop in Hf as [H0 Hf]. apply andb_prop in Hf as [H1 H2]. apply Z.leb_le in H0. apply Z.leb_le in H1. apply Z.leb_le in H2.
    replace (lo + i) with (a' + (lo + i - a')) by lia. apply (zchunk_pointwise m a' k K); lia.
  - apply andb_prop in Hf as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2.
    replace (lo + i) with (a' + (lo + i - a')) by lia. apply K. lia.
Qed.

Section HandoffFacts.
  Variables (V : nat -> Z) (m : word -> option byte).
  Hypothesis HM : Forall (mfact_ok bsegs V m) both_mem_facts.
  Hypothesis HP : Forall (pfact_ok V) both_pure_facts.

  Let WSH : wr_at bsegs m 0x7fffa000 0xbce00.
  Proof. mf V m HM (MWr (ZLit 2147459072) 773632) H. exact H. Qed.
  Lemma sh_zero1 : forall i, 0 <= i < 8613 -> m (wa (2147459072 + i)) = Some (Z_to_bv 8 0).
  Proof. mf V m HM (MZero (ZLit 2147459072) 8613) H. exact H. Qed.
  Lemma sh_tab1 : forall i, 0 <= i < 128 -> m (wa (2147467772 + i)) = Some (Z_to_bv 8 0).
  Proof. exact (mzero_cover V m _ 2147467772 128 HM ltac:(vm_compute; reflexivity)). Qed.
  Lemma sh_tab2 : forall i, 0 <= i < 512 -> m (wa (2147467932 + i)) = Some (Z_to_bv 8 0).
  Proof. exact (mzero_cover V m _ 2147467932 512 HM ltac:(vm_compute; reflexivity)). Qed.
  Lemma sh_tab3 : forall i, 0 <= i < 16 -> m (wa (2147468572 + i)) = Some (Z_to_bv 8 0).
  Proof. exact (mzero_cover V m _ 2147468572 16 HM ltac:(vm_compute; reflexivity)). Qed.
  Lemma sh_zero4 : forall i, 0 <= i < 2148231864 - 2148206632 -> m (wa (2148206632 + i)) = Some (Z_to_bv 8 0).
  Proof. exact (mzero_cover V m _ 2148206632 (2148231864 - 2148206632) HM ltac:(vm_compute; reflexivity)). Qed.

  Lemma zrun_chunk : forall base len A n,
    (forall i, 0 <= i < len -> m (wa (base + i)) = Some (Z_to_bv 8 0)) ->
    base <= A -> 0 <= n -> A + n <= base + len -> 0x7fffa000 <= A -> A + n <= 0x7fffa000 + 0xbce00 ->
    rw_cells bsegs m A [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))].
  Proof.
    intros base len A n Hz H1 H2 H3 H4 H5. apply run_rw_cells; [lia| | eapply wr_at_sub'; [exact WSH| lia| lia| lia]].
    intros i Hi. replace (A + i) with (base + (A - base + i)) by lia. apply Hz. lia.
  Qed.
  Lemma fill_chunk : forall A n c,
    (forall i, 0 <= i < n -> m (wa (A + i)) = Some (Z_to_bv 8 c)) -> 0 <= n -> 0x7fffa000 <= A -> A + n <= 0x7fffa000 + 0xbce00 ->
    rw_cells bsegs m A [CB (Z.to_nat n) (repeat (Z_to_bv 8 c) (Z.to_nat n))].
  Proof. intros A n c Hf H2 H4 H5. apply run_rw_cells; [lia| exact Hf| eapply wr_at_sub'; [exact WSH| lia| lia| lia]]. Qed.

  Local Ltac zeros_first a n := zeros_first_of rw_cells_join mzero_cover zrun_chunk V m HM a n.
  Lemma astat_shg0 : exists j, rw_cells bsegs m 0x7fffc1a4 [CB 4 j].
  Proof.
    mf V m HM (MCell (ZLit 2147467685) 1 (ZLit 5)) K1.
    mf V m HM (MFill (ZLit 2147467686) 2 249) F1.
    eexists. change 4%nat with (1 + (1 + 2))%nat.
    zeros_first 2147467684 1. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr.
    apply (fill_chunk _ 2 249 F1); lia.
  Qed.
  Lemma astat_shg1 : exists j, rw_cells bsegs m 0x7fffc1a8 [CB 8 j].
  Proof.
    mf V m HM (MCell (ZLit 2147467690) 1 (ZLit 7)) K1.
    mf V m HM (MFill (ZLit 2147467691) 5 249) F1.
    eexists. change 8%nat with (2 + (1 + 5))%nat.
    zeros_first 2147467688 2. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr.
    apply (fill_chunk _ 5 249 F1); lia.
  Qed.
  Lemma astat_shg2 : exists j, rw_cells bsegs m 0x7fffc1b0 [CB 4 j].
  Proof.
    mf V m HM (MCell (ZLit 2147467697) 1 (ZLit 5)) K1.
    mf V m HM (MFill (ZLit 2147467698) 2 249) F1.
    eexists. change 4%nat with (1 + (1 + 2))%nat.
    zeros_first 2147467696 1. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr.
    apply (fill_chunk _ 2 249 F1); lia.
  Qed.
  Lemma astat_shg3 : exists j, rw_cells bsegs m 0x7fffc1b4 [CB 16 j].
  Proof.
    mf V m HM (MCell (ZLit 2147467709) 1 (ZLit 1)) K1.
    mf V m HM (MFill (ZLit 2147467710) 6 249) F1.
    eexists. change 16%nat with (9 + (1 + 6))%nat.
    zeros_first 2147467700 9. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr.
    apply (fill_chunk _ 6 249 F1); lia.
  Qed.
  Lemma astat_shg4 : exists j, rw_cells bsegs m 0x7fffc1c4 [CB 16 j].
  Proof.
    mf V m HM (MCell (ZLit 2147467724) 1 (ZLit 5)) K1.
    mf V m HM (MFill (ZLit 2147467725) 7 249) F1.
    eexists. change 16%nat with (8 + (1 + 7))%nat.
    zeros_first 2147467716 8. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr.
    apply (fill_chunk _ 7 249 F1); lia.
  Qed.
  Lemma astat_shg5 : exists j, rw_cells bsegs m 0x7fffc1d4 [CB 16 j].
  Proof.
    mf V m HM (MCell (ZLit 2147467740) 1 (ZLit 7)) K1.
    mf V m HM (MFill (ZLit 2147467741) 7 249) F1.
    eexists. change 16%nat with (8 + (1 + 7))%nat.
    zeros_first 2147467732 8. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr.
    apply (fill_chunk _ 7 249 F1); lia.
  Qed.
  Lemma astat_shg6 : exists j, rw_cells bsegs m 0x7fffc1e4 [CB 8 j].
  Proof.
    mf V m HM (MCell (ZLit 2147467750) 1 (ZLit 1)) K1.
    mf V m HM (MFill (ZLit 2147467751) 5 249) F1.
    eexists. change 8%nat with (2 + (1 + 5))%nat.
    zeros_first 2147467748 2. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr.
    apply (fill_chunk _ 5 249 F1); lia.
  Qed.
  Lemma astat_shg7 : exists j, rw_cells bsegs m 0x7fffc1ec [CB 16 j].
  Proof.
    mf V m HM (MCell (ZLit 2147467766) 1 (ZLit 5)) K1.
    mf V m HM (MFill (ZLit 2147467767) 5 249) F1.
    eexists. change 16%nat with (10 + (1 + 5))%nat.
    zeros_first 2147467756 10. norm_addr. eapply rw_cells_join; [norm_addr; apply rw_C1_CB; exact K1|]. norm_addr.
    apply (fill_chunk _ 5 249 F1); lia.
  Qed.
  Lemma astat_shg8 : exists j, rw_cells bsegs m 0x7fffc1fc [CB 160 j].
  Proof.
    mf V m HM (MFill (ZLit 2147467900) 32 249) F1.
    eexists. change 160%nat with (128 + 32)%nat.
    zeros_first 2147467772 128. norm_addr. apply (fill_chunk _ 32 249 F1); lia.
  Qed.
  Lemma astat_shg9 : exists j, rw_cells bsegs m 0x7fffc29c [CB 640 j].
  Proof.
    mf V m HM (MFill (ZLit 2147468444) 128 249) F1.
    eexists. change 640%nat with (512 + 128)%nat.
    zeros_first 2147467932 512. norm_addr. apply (fill_chunk _ 128 249 F1); lia.
  Qed.
  Lemma astat_shg10 : exists j, rw_cells bsegs m 0x7fffc51c [CB 20 j].
  Proof.
    mf V m HM (MFill (ZLit 2147468588) 4 249) F1.
    eexists. change 20%nat with (16 + 4)%nat.
    zeros_first 2147468572 16. norm_addr. apply (fill_chunk _ 4 249 F1); lia.
  Qed.
  Lemma astat_shd : exists j, rw_cells bsegs m 0x8000bc30 [CB 88 j].
  Proof. mf V m HM (MFill (ZLit 2147531824) 88 249) F1. eexists. apply (fill_chunk _ 88 249 F1); lia. Qed.

  Lemma gdesc_init :
       gdesc m Symbols.AsanUbsan.Sec.s_asan_globals Symbols.AsanUbsan.Sec.s_rodata_p10a40 0xd 0x20
         Symbols.AsanUbsan.Sec.s_rodata_pbccf Symbols.AsanUbsan.Sec.s_rodata_p109fb (2^64 - 1)
    /\ gdesc m 0x9e1c0 Symbols.AsanUbsan.Sec.s_rodata_p10a60 0x17 0x40 0x1f793 Symbols.AsanUbsan.Sec.s_rodata_p109fb
      (2^64 - 1)
    /\ gdesc m 0x9e200 Symbols.AsanUbsan.Sec.s_rodata_p10aa0 0xd 0x20 Symbols.AsanUbsan.Sec.s_rodata_pe41a
      Symbols.AsanUbsan.Sec.s_rodata_p109fb (2^64 - 1)
    /\ gdesc m 0x9e240 Symbols.AsanUbsan.Sec.s_rodata_p10ac0 0x49 0x80 Symbols.AsanUbsan.Sec.s_rodata_p1018f
      Symbols.AsanUbsan.Sec.s_rodata_p109fb (2^64 - 1)
    /\ gdesc m 0x9e280 Symbols.AsanUbsan.Sec.s_rodata_p10b40 0x45 0x80 Symbols.AsanUbsan.Sec.s_rodata_p448e
      Symbols.AsanUbsan.Sec.s_rodata_p109fb (2^64 - 1)
    /\ gdesc m 0x9e2c0 Symbols.AsanUbsan.Sec.s_rodata_p10bc0 0x47 0x80 0x136f4 Symbols.AsanUbsan.Sec.s_rodata_p109fb
      (2^64 - 1)
    /\ gdesc m 0x9e300 Symbols.AsanUbsan.Sec.s_rodata_p10c40 0x11 0x40 Symbols.AsanUbsan.Sec.s_rodata_pcc73
      Symbols.AsanUbsan.Sec.s_rodata_p109fb (2^64 - 1)
    /\ gdesc m Symbols.AsanUbsan.Sec.s_asan_globals_p1c0 Symbols.AsanUbsan.Sec.s_rodata_p10c80 0x55 0x80
      Symbols.AsanUbsan.Sec.s_rodata_p844c Symbols.AsanUbsan.Sec.s_rodata_p109fb (2^64 - 1)
    /\ gdesc m Symbols.AsanUbsan.Sec.s_asan_globals_p200 Symbols.AsanUbsan.s_crc_table 0x400 0x500
      Symbols.AsanUbsan.Sec.s_rodata_p552c Symbols.AsanUbsan.Sec.s_rodata_p126a0 (2^64 - 1)
    /\ gdesc m Symbols.AsanUbsan.Sec.s_asan_globals_p240 Symbols.AsanUbsan.s_crc_braid_table 0x1000 0x1400
      Symbols.AsanUbsan.Sec.s_rodata_p8453 Symbols.AsanUbsan.Sec.s_rodata_p126a0 (2^64 - 1)
    /\ gdesc m Symbols.AsanUbsan.Sec.s_asan_globals_p280 Symbols.AsanUbsan.Sec.s_rodata_p12600 0x80 0xa0
      Symbols.AsanUbsan.Sec.s_rodata_p5bd3 Symbols.AsanUbsan.Sec.s_rodata_p126a0 (2^64 - 1).
  Proof.
    unfold gdesc. change (2^64 - 1) with 18446744073709551615.
    repeat match goal with |- _ /\ _ => split end.
    all: lazymatch goal with |- rw_cells _ _ ?A ?cs => aimg V m HM A cs H; exact H end.
  Qed.

  Lemma astat_cells :
       rw_cells bsegs m 0x5d49e8 [C4 (Z_to_bv 64 (V 44%nat))]
    /\ rw_cells bsegs m Symbols.AsanUbsan.s_exit_exit_lock [C4 (Z_to_bv 64 0)]
    /\ (exists cdt thr sec tm1, rw_cells bsegs m Symbols.AsanUbsan.s___libc [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0);
      C4 tm1])
    /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE [C1 (Z_to_bv 8 0)]
    /\ rw_cells bsegs m Symbols.AsanUbsan.s___do_fini___finalized [C1 (Z_to_bv 8 0)]
    /\ (exists dso, rw_cells bsegs m Symbols.AsanUbsan.s___dso_handle [C8 dso])
    /\ rw_cells bsegs m 0x5f5188 [C8 (Z_to_bv 64 0)] /\ rw_cells bsegs m Symbols.AsanUbsan.s___stdin_used [C8 (Z_to_bv
      64 0x9e068)]
    /\ rw_cells bsegs m 0x9e068 stdin_cells
    /\ rw_cells bsegs m Symbols.AsanUbsan.s___stdout_used [C8 (Z_to_bv 64 RSTDOUT)] /\ rw_cells bsegs m
      Symbols.AsanUbsan.s___stderr_used [C8 (Z_to_bv 64 RSTDERR)]
    /\ rw_cells bsegs m Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p18 [C4 (Z_to_bv 64 1)]
    /\ rw_cells bsegs m Symbols.AsanUbsan.s____asan_globals_registered [C8 (Z_to_bv 64 1)]
    /\ rw_cells bsegs m Symbols.AsanUbsan.Sec.s_bss_pf70 [C8 (Z_to_bv 64 0)].
  Proof.
    repeat match goal with |- _ /\ _ => split end.
    - mf V m HM (MCell (ZLit 6113768) 4 (ZV 44)) H. exact H.
    - aimg V m HM constr:(Symbols.AsanUbsan.s_exit_exit_lock) [C4 (Z_to_bv 64 0)] H. exact H.
    - mf V m HM (MCell (ZLit Symbols.AsanUbsan.s___libc) 1 (ZLit 1)) H. aimg V m HM
      constr:(Symbols.AsanUbsan.s___libc_p1) [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 (Z_to_bv 64 0)]
      H2.
      exists (Z_to_bv 8 1), (Z_to_bv 8 0), (Z_to_bv 8 0), (Z_to_bv 64 0).
      apply (proj2 (rw_cells_app bsegs m Symbols.AsanUbsan.s___libc [C1 (Z_to_bv 8 1)] _)). split; [exact H| exact H2].
    - aimg V m HM constr:(Symbols.AsanUbsan.s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE) [C1 (Z_to_bv 8 0)] H.
      exact H.
    - aimg V m HM constr:(Symbols.AsanUbsan.s___do_fini___finalized) [C1 (Z_to_bv 8 0)] H. exact H.
    - exists (Z_to_bv 64 Symbols.AsanUbsan.s___dso_handle). aimg V m HM constr:(Symbols.AsanUbsan.s___dso_handle) [C8
      (Z_to_bv 64 Symbols.AsanUbsan.s___dso_handle)] H. exact H.
    - aimg V m HM 0x5f5188 [C8 (Z_to_bv 64 0)] H. exact H.
    - aimg V m HM constr:(Symbols.AsanUbsan.s___stdin_used) [C8 (Z_to_bv 64 0x9e068)] H. exact H.
    - unfold stdin_cells. aimg V m HM 0x9e068 [C4 (Z_to_bv 64 9); C4 z64; C8 z64; C8 z64; C8 (Z_to_bv 64
      Symbols.AsanUbsan.s___stdio_close); C8 z64; C8 z64; C8 z64; C8 z64;
   C8 (Z_to_bv 64 Symbols.AsanUbsan.s___stdio_read); C8 z64; C8 (Z_to_bv 64 Symbols.AsanUbsan.s___stdio_seek); C8
     (Z_to_bv 64 0x5f55a8); C8 (Z_to_bv 64 1024); C8 z64; C8 z64;
   C4 z64; C4 z64; C8 z64; C4 z64; C4 (Z_to_bv 64 0xffffffff)] H. exact H.
    - aimg V m HM constr:(Symbols.AsanUbsan.s___stdout_used) [C8 (Z_to_bv 64 RSTDOUT)] H. exact H.
    - aimg V m HM constr:(Symbols.AsanUbsan.s___stderr_used) [C8 (Z_to_bv 64 RSTDERR)] H. exact H.
    - mf V m HM (MCell (ZLit Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE_p18) 8 (ZLit
      72340168526266369)) H. eapply (rw_C8_C4 _ _ _ _ (Z_to_bv 64 0x01010100)); [exact H| apply bytes_eq_of_unsigned;
      vm_compute; reflexivity].
    - mf V m HM (MCell (ZLit Symbols.AsanUbsan.s____asan_globals_registered) 8 (ZLit 1)) H. exact H.
    - mf V m HM (MCell (ZLit Symbols.AsanUbsan.Sec.s_bss_pf70) 8 (ZLit 0)) H. exact H.
  Qed.
End HandoffFacts.
Section HandoffFacts2.
  Variables (V : nat -> Z) (m : word -> option byte).
  Hypothesis HM : Forall (mfact_ok bsegs V m) both_mem_facts.
  Hypothesis HP : Forall (pfact_ok V) both_pure_facts.
  Notation usp := (32768 * V 0%nat + (16 * V 6%nat + 4096 * V 10%nat)).
  Hypothesis HAT : 32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP.

  Lemma tid_range : 1 <= V 44%nat <= 4194303.
  Proof. clear HAT. pf V HP (PVar 44 1 4194303) H. exact H. Qed.

  Lemma sh_sub0 : forall base len lo hi,
    (forall i, 0 <= i < len -> m (wa (base + i)) = Some (Z_to_bv 8 0)) ->
    base <= lo -> lo <= hi -> hi <= base + len -> 0 <= base -> base + len <= 2^64 ->
    shadow_bytes m lo hi (fun _ => 0).
  Proof.
    clear HAT. intros base len lo hi Hz H1 H2 H3 H4 H5. split; [lia|]. split; [lia|]. intros s Hs.
    replace s with (base + (s - base)) by lia. apply Hz. lia.
  Qed.

  Lemma harness_sh_init : harness_invA m.
  Proof.
    clear HAT. unfold harness_invA.
    replace (shad Symbols.AsanUbsan.s_crc_table) with 2147467772 by reflexivity.
    replace (shad Symbols.AsanUbsan.s_crc_braid_table) with 2147467932 by reflexivity.
    replace (shad Symbols.AsanUbsan.Sec.s_rodata_p12600) with 2147468572 by reflexivity.
    split. { apply (sh_sub0 _ _ _ _ (sh_tab1 V m HM)); lia. }
    split. { apply (sh_sub0 _ _ _ _ (sh_tab2 V m HM)); lia. }
    apply (sh_sub0 _ _ _ _ (sh_tab3 V m HM)); lia.
  Qed.

  Lemma rodata_sh0_init' : rodata_sh0 m.
  Proof.
    clear HAT. unfold rodata_sh0.
    replace (shad 0x10000) with 2147459072 by reflexivity. replace (shad
      Symbols.AsanUbsan.s__ZN6__lsanL16kStdSuppressionsE_pd) with 2147467672 by reflexivity.
    split. { apply (sh_sub0 _ _ _ _ (sh_zero1 V m HM)); lia. }
    mf V m HM (MWr (ZLit 2147459072) 773632) W. eapply wr_at_sub'; [exact W| lia| lia| lia].
  Qed.

  Lemma rclean_stdout_buf_init : rclean m RBstdout.
  Proof.
    clear HAT. unfold RBstdout, rclean, shclean. cbn [r_lo r_hi r_rlo r_rhi].
    mf V m HM (MWr (ZLit 2147459072) 773632) W.
    replace (shad Symbols.AsanUbsan.s_ofl_lock) with 2148231728 by reflexivity. replace (shad 0x5f55c0) with 2148231864
      by reflexivity.
    split; [| lia]. split; [| split; [| split]].
    - eapply (unpoisoned_of_zero m 2148231732 2148231860 (fun _ => 0)); try reflexivity; try lia.
      all: try (rewrite ?shad_div; unfold AsanEmbed.ASHOFF; Z.div_mod_to_equations; lia).
      apply (sh_sub0 _ _ _ _ (sh_zero4 V m HM)); lia.
    - unfold hull64, Shadow.KEND. repeat split; try reflexivity; lia.
    - eapply wr_at_sub'; [exact W| lia| lia| lia].
    - unfold app_blk, Shadow.KLOW, Shadow.KHIGH, Shadow.KEND. lia.
  Qed.

  Lemma rclean_stage_init : rclean m RSTG.
  Proof.
    clear HAT. unfold RSTG, rclean, shclean. cbn [r_lo r_hi r_rlo r_rhi].
    mf V m HM (MWr (ZLit 2147459072) 773632) W.
    replace (shad Symbols.AsanUbsan.s__ZN7__ubsan11ubsan_flagsE_p8) with 2148206632 by reflexivity. replace (shad
      Symbols.AsanUbsan.s__ZN9libunwind13DwarfFDECacheINS_17LocalAddressSpaceEE5_lockE) with 2148214832 by reflexivity.
    split; [| lia]. split; [| split; [| split]].
    - eapply (unpoisoned_of_zero m 2148206632 2148214832 (fun _ => 0)); try reflexivity; try lia.
      all: try (rewrite ?shad_div; unfold AsanEmbed.ASHOFF; Z.div_mod_to_equations; lia).
      apply (sh_sub0 _ _ _ _ (sh_zero4 V m HM)); lia.
    - unfold hull64, Shadow.KEND. repeat split; try reflexivity; lia.
    - eapply wr_at_sub'; [exact W| lia| lia| lia].
    - unfold app_blk, Shadow.KLOW, Shadow.KHIGH, Shadow.KEND. lia.
  Qed.

  Lemma astg_init : ASTG m.
  Proof.
    clear HAT. exists (repeat (Z_to_bv 8 0) ASTAGE_LEN). unfold ASTAGE.
    assert (E : ASTAGE_LEN = Z.to_nat 65536) by (apply Nat2Z.inj; rewrite ASTAGE_LEN_Z, Z2Nat.id by lia; reflexivity).
    rewrite E. mwr V m HM (ZLit 626688) 5618384 W.
    apply img_run_rw_cells; [lia| | eapply wr_at_sub'; [exact W| lia| lia| lia]].
    assert (SC : zscanN Tgt_checksum_fuzzer_both_seg_bytes_003 64
      (Z.to_N (Symbols.AsanUbsan.s_read_stage - 0x9b000)) 65536 = true)
      by (vm_cast_no_check (eq_refl true)).
    apply (img_zero_run (Z.to_N (Symbols.AsanUbsan.s_read_stage - 0x9b000)) 65536 m Symbols.AsanUbsan.s_read_stage
             SC eq_refl ltac:(lia)).
    intros i Hi. apply (mimg_cover bsegs V m _ Symbols.AsanUbsan.s__ZN7__ubsan11ubsan_flagsE_p12
      Symbols.AsanUbsan.s__ZN9libunwind13DwarfFDECacheINS_17LocalAddressSpaceEE5_lockE HM);
        [vm_compute; reflexivity| lia].
  Qed.

  Lemma atx_cells1_init : atx_cells1 m.
  Proof.
    clear HAT. unfold atx_cells1, AATX, AATX_CALL, ACOV_HOOK.
    repeat match goal with |- context [(6245088 + ?b)%Z] => let v := eval vm_compute in
      (Symbols.AsanUbsan.s_finished_atexit + b)%Z in change (Symbols.AsanUbsan.s_finished_atexit + b)%Z with v end.
    split; [|split; [|split; [|split; [|split; [|split]]]]].
    - aimg V m HM constr:(Symbols.AsanUbsan.s_finished_atexit) [C1 (Z_to_bv 8 0)] H. exact H.
    - aimg V m HM 0x5f4ae4 [C4 (Z_to_bv 64 0)] H. exact H.
    - mf V m HM (MCell (ZLit 6245096) 4 (ZLit 1)) H. exact H.
    - mf V m HM (MCell (ZLit 6245104) 8 (ZLit 6245112)) H. exact H.
    - aimg V m HM 0x5f4af8 [C8 (Z_to_bv 64 0)] H. exact H.
    - mf V m HM (MCell (ZLit 6245120) 8 (ZLit Symbols.AsanUbsan.s_call)) H. exact H.
    - mf V m HM (MCell (ZLit Symbols.AsanUbsan.Sec.s_bss_p5567c0) 8 (ZLit Symbols.AsanUbsan.s___sanitizer_cov_dump)) H.
      exact H.
  Qed.

  Lemma atx_cells1w_init : atx_cells1w m.
  Proof.
    clear HAT. split; [exact atx_cells1_init|]. unfold AATX. split.
    - aimg V m HM 0x5f4b08 [C8 (Z_to_bv 64 0)] H. exact H.
    - aimg V m HM constr:(Symbols.AsanUbsan.Sec.s_bss_p5567c8) [C8 (Z_to_bv 64 0)] H. exact H.
  Qed.

  Lemma aincb_init : rw_cells bsegs m AAEF_INCB [C1 (Z_to_bv 8 0)].
  Proof. clear HAT. unfold AAEF_INCB. aimg V m HM constr:(Symbols.AsanUbsan.s_oft_in_callback) [C1 (Z_to_bv 8 0)] H.
    exact H. Qed.
  Lemma alibc_init : exists cdt thr sec tm1, rw_cells bsegs m ALIBC [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1].
  Proof.
    clear HAT. unfold ALIBC.
    mf V m HM (MCell (ZLit Symbols.AsanUbsan.s___libc) 1 (ZLit 1)) H. aimg V m HM constr:(Symbols.AsanUbsan.s___libc_p1)
      [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 (Z_to_bv 64 0)] H2.
    exists (Z_to_bv 8 1), (Z_to_bv 8 0), (Z_to_bv 8 0), (Z_to_bv 64 0).
    apply (proj2 (rw_cells_app bsegs m Symbols.AsanUbsan.s___libc [C1 (Z_to_bv 8 1)] _)). split; [exact H| exact H2].
  Qed.

  Lemma atrun_cells0_init' : rw_cells bsegs m Symbols.AsanUbsan.s_target_run_initialized [C1 (Z_to_bv 8 0)].
  Proof. clear HAT. aimg V m HM constr:(Symbols.AsanUbsan.s_target_run_initialized) [C1 (Z_to_bv 8 0)] H. exact H. Qed.

  Lemma stage2_word_init : bytes_at bsegs m (usp + -8) (le8 z64).
  Proof.
    clear HAT. mf V m HM (MCell (ZAdd (ZAdd (ZMul (ZLit 32768) (ZV 0)) (ZAdd (ZMul (ZLit 16) (ZV 6)) (ZMul (ZLit 4096) (ZV 10)))) (ZLit (-8))) 8 (ZLit 0)) H.
    apply rw_cells_bytes_at in H. cbn [cells_bytes cbytes app] in H. rewrite app_nil_r in H. exact H.
  Qed.


  Lemma stack_shclean_init : forall lo hi RLO RHI,
    ATOP <= RLO -> RLO <= lo -> lo < hi -> hi <= RHI -> hi + 8 <= KEND -> RHI <= KEND -> RLO mod 64 = 0 -> RHI mod 64 = 0 ->
    shclean m lo hi RLO RHI.
  Proof.
    intros lo hi RLO RHI H1 H2 H3 H4 H5 H5' H6 H7. unfold KEND in *.
    pf V HP (PVar 0 4294901760 4294967295) P0. pf V HP (PVar 6 0 255) P6. pf V HP (PVar 10 0 7) P10.
    mf V m HM (MWrS (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 0)) (ZMul (ZLit 512) (ZV 10))) (ZLit 2146402304)) (ZAdd (ZAdd (ZMul (ZLit (-4096)) (ZV 0)) (ZMul (ZLit (-512)) (ZV 10))) (ZLit 17592187092992))) W0.
    mf V m HM (MZeroS (ZAdd (ZAdd (ZMul (ZLit 4096) (ZV 0)) (ZMul (ZLit 512) (ZV 10))) (ZLit 2146402304)) (ZAdd (ZAdd (ZMul (ZLit (-4096)) (ZV 0)) (ZMul (ZLit (-512)) (ZV 10))) (ZLit 17592187092992))) ZW.
    assert (W : wr_at bsegs m (shad ATOP) (17594333495296 - shad ATOP)).
    { rewrite shad_div. unfold AsanEmbed.ASHOFF. eapply wr_at_sub'; [exact W0| | |]; clear - HAT P0 P6 P10; Z.div_mod_to_equations; lia. }
    assert (ZR : forall i, 0 <= i < 17594333495296 - shad ATOP -> m (wa (shad ATOP + i)) = Some (Z_to_bv 8 0)).
    { intros i Hi. rewrite shad_div in Hi |- *. unfold AsanEmbed.ASHOFF in Hi |- *.
      match goal with |- m (wa ?a) = _ =>
        replace a with (4096 * V 0%nat + 512 * V 10%nat + 2146402304 + (a - (4096 * V 0%nat + 512 * V 10%nat + 2146402304))) by (clear; lia) end.
      apply ZW. clear - HAT P0 P6 P10 Hi. Z.div_mod_to_equations. lia. }
    clear W0 ZW.
    split; [| split; [| split]].
    - eapply (unpoisoned_of_zero m (shad lo) (shad (hi - 1) + 1) (fun _ => 0)); try reflexivity; try lia.
      all: try (rewrite ?shad_div; unfold AsanEmbed.ASHOFF; Z.div_mod_to_equations; lia).
      apply (sh_sub0 _ _ _ _ ZR); rewrite ?shad_div; unfold AsanEmbed.ASHOFF; Z.div_mod_to_equations; lia.
    - unfold hull64, Shadow.KEND. repeat split; lia.
    - eapply wr_at_sub'; [exact W| ..]; rewrite !shad_div; unfold AsanEmbed.ASHOFF; Z.div_mod_to_equations; lia.
    - unfold app_blk, Shadow.KLOW, Shadow.KHIGH, Shadow.KEND. lia.
  Qed.
End HandoffFacts2.
(* argv[0] / argv[1]'s pointer words come from both_argv_facts r (AS/MainFactsBoth; r = the kernel
   build's rseq bit, bmain_at's argv-facts conjunct), not from both_mem_facts. *)
Section ArgvPtrs727.
  Variables (V : nat -> Z) (m : word -> option byte) (r : Z).
  Hypothesis HAF : Forall (mfact_ok bsegs V m) (both_argv_facts r).
  Notation usp := (32768 * V 0%nat + (16 * V 6%nat + 4096 * V 10%nat)).

  Lemma argv_ptrs_init :
       bytes_at bsegs m (usp + 8) (word_to_le_bytes 8 (Z_to_bv 64
         (32768 * V 0%nat + (8 * V 1%nat + (8 * V 2%nat + (V 4%nat + (16 * V 6%nat + (4096 * V 10%nat + 8 * V 11%nat)))))
          + (472 + 32 * r))))
    /\ bytes_at bsegs m (usp + 16) (word_to_le_bytes 8 (Z_to_bv 64
         (Z.b2z ((1 mod two64) <? (V 1%nat mod two64))
          * (32768 * V 0%nat + (8 * V 1%nat + (8 * V 2%nat + (V 3%nat + (V 4%nat + (16 * V 6%nat + (4096 * V 10%nat + 8 * V 11%nat))))))
             + (473 + 32 * r))))).
  Proof.
    unfold both_argv_facts, argv0_z, argv1_z, usp_z in HAF.
    apply Forall_cons_iff in HAF as [H0 HAF]. apply Forall_cons_iff in HAF as [H1 _].
    cbn [mfact_ok zv cellw] in H0, H1. split; [exact H0| exact H1].
  Qed.
End ArgvPtrs727.
Lemma firstn_add_split : forall {A} (a b : nat) (l : list A), firstn (a + b) l = firstn a l ++ firstn b (skipn a l).
Proof.
  intros A a b l. revert l. induction a as [|a IH]; intros l; [reflexivity|].
  destruct l as [|x l]; cbn; [destruct b; reflexivity| f_equal; apply IH].
Qed.

Lemma bytes_at_agree : forall (m m' : word -> option byte) a bs,
  bytes_at bsegs m a bs -> (forall z, a <= z < a + Z.of_nat (length bs) -> m' (wa z) = m (wa z)) -> bytes_at bsegs m' a bs.
Proof.
  intros m m' a bs (A & B & H) AG. split; [exact A|]. split; [exact B|]. intros i Hi.
  unfold mrd. rewrite (AG (a + Z.of_nat i)) by lia. apply (H i Hi).
Qed.

(* the strings block of the entry block (StackLayout.build_stack_bytes): the argv and
   envp strings, the exec name, its NUL and an 8-byte zero slot, from Lib/InitMem's str_base up to the stack VMA's
   end [ed_top draw]. *)
Section StringBlock.
  Variables (inp : ProcInput) (mbase : word) (ph : PhdrInfo) (entry sp : word) (draw : EntryDraw) (m : word -> option byte).
  Notation usp := (bv_unsigned sp).
  Notation top := (ed_top draw).
  Notation argv := (in_argv inp).
  Notation envp := (in_envp inp).
  Notation execfn := (in_execfn inp).
  Notation m0 := (wrap_mem inp mbase ph entry sp draw).
  Definition SBLK : list byte :=
    flatten_strings argv ++ flatten_strings envp ++ execfn ++ [Z_to_bv 8 0] ++ repeat (Z_to_bv 8 0) 8.
  Notation SB := (str_base top argv envp execfn).

  Lemma SBLK_length : Z.of_nat (length SBLK) = lsb argv envp execfn + 8.
  Proof.
    unfold SBLK. rewrite !length_app, repeat_length. cbn [length]. rewrite lsb_eq.
    pose proof (flatten_strings_length argv). pose proof (flatten_strings_length envp). lia.
  Qed.

  Lemma SBLK_end : SB + Z.of_nat (length SBLK) = bv_unsigned top.
  Proof. rewrite SBLK_length. unfold str_base. lia. Qed.

  Hypothesis G : geom_ok (kb_rseq (in_kernel inp)) sp top argv envp execfn.
  Hypothesis IMGHI : usp + Z.of_nat (length (entry_stack_image inp mbase ph entry sp draw)) <= 2^64.
  Hypothesis T8 : bv_unsigned top mod 8 = 0.
  Hypothesis HID : forall z, SB <= z < SB + Z.of_nat (length SBLK) -> m (wa z) = m0 (wa z).

  Lemma SBLK_at : bytes_at bsegs m SB SBLK.
  Proof.
    eapply bytes_at_agree; [| exact HID].
    pose proof (init_stack_bytes bsegs inp mbase ph entry sp draw IMGHI) as B.
    change (entry_stack_image inp mbase ph entry sp draw) with
      (build_stack_bytes (launch_auxv inp sp mbase) ph entry sp top argv envp execfn (in_uid inp) (in_gid inp) (in_hwcap inp) draw) in B.
    rewrite build_stack_bytes_eq in B.
    do 9 (apply bytes_at_app in B; destruct B as [_ B]).
    unfold SBLK. eapply bytes_at_eqa; [exact B|].
    rewrite !length_le8, !u64s_length, argv_ptrs_length, envp_ptrs_length, auxv_words_length, !repeat_length.
    rewrite at_random_bytes_split, length_app, !length_le8.
    change (la_rseq (launch_auxv inp sp mbase)) with (kb_rseq (in_kernel inp)).
    pose proof (pad_len_eq _ _ _ _ _ _ G) as PL. pose proof (head_len_eq (kb_rseq (in_kernel inp)) argv envp) as HL.
    unfold str_base. unfold argc, envc in HL. lia.
  Qed.

  Lemma arg_string : forall i s, nth_error argv i = Some s ->
    exists off, nth_error (str_ptrs SB argv) i = Some (SB + off) /\ 0 <= off /\
      let P := SB + off in
      let k := (- (P + Z.of_nat (length s) + 1)) mod 8 in
      exists slack : list byte, zlength slack = k /\ P + Z.of_nat (length s) + 1 + k <= bv_unsigned top - 8
        /\ bytes_at bsegs m P (s ++ Z_to_bv 8 0 :: slack).
  Proof.
    intros i s Hn. destruct (str_ptrs_nth argv SB i s Hn) as (off & Hp & Ho & Ht & Hf).
    exists off. split; [exact Hp|]. split; [exact Ho|]. cbv zeta.
    pose proof SBLK_length as SL. pose proof (lsb_eq argv envp execfn) as LE.
    pose proof (total_arg_bytes_nonneg envp) as TE.
    set (k := (- (SB + off + Z.of_nat (length s) + 1)) mod 8).
    assert (Hk : 0 <= k < 8) by (subst k; Z.div_mod_to_equations; lia).
    assert (FIT : SB + off + Z.of_nat (length s) + 1 + k <= bv_unsigned top - 8).
    { subst k. unfold str_base in *. Z.div_mod_to_equations. lia. }
    exists (firstn (Z.to_nat k) (skipn (Z.to_nat off + (length s + 1)) SBLK)).
    assert (LS : (Z.to_nat off + (length s + 1) + Z.to_nat k <= length SBLK)%nat) by (unfold str_base in FIT; lia).
    split. { unfold zlength. rewrite firstn_length, length_skipn. lia. }
    split; [exact FIT|].
    pose proof (bytes_at_slice bsegs m SB SBLK (Z.to_nat off) (length s + 1 + Z.to_nat k) SBLK_at ltac:(lia)) as B.
    rewrite Z2Nat.id in B by lia. rewrite firstn_add_split in B. rewrite skipn_skipn in B || rewrite <- skipn_add in B || idtac.
    eapply bytes_at_ext; [exact B|].
    replace (length s + 1 + Z.to_nat off)%nat with (Z.to_nat off + (length s + 1))%nat by lia.
    replace (firstn (length s + 1) (skipn (Z.to_nat off) SBLK)) with (s ++ [Z_to_bv 8 0]); [rewrite <- app_assoc; reflexivity|].
    symmetry. unfold SBLK. rewrite skipn_app, firstn_app.
    pose proof (flatten_strings_length argv) as FL.
    rewrite Hf. rewrite length_skipn.
    replace (length s + 1 - (length (flatten_strings argv) - Z.to_nat off))%nat with 0%nat by lia. cbn [firstn]. apply app_nil_r.
  Qed.
End StringBlock.
End CANSEC4.
Ltac lit_divs := repeat match goal with |- context [?a / ?b] =>
  let v := eval vm_compute in (a / b) in lazymatch v with Zpos _ => change (a / b) with v | Z0 => change (a / b) with v end end.

Section CANSEC5. Context {rc : runConstT}.
Section VisRng.
  Variables (lz : list (word * word)) (AL : word -> Prop) (V : nat -> Z).
  Hypothesis A0I : forall p : word, bv_unsigned p mod 4096 = 0 -> aallowed (allow_of 2147450880 V both_vis) p -> AL p.
  Hypothesis HP : Forall (pfact_ok V) both_pure_facts.
  Hypothesis HAT : 32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP.

  Lemma page_base_of_val : forall z, 0 <= z < 2^64 -> bv_unsigned (page_base_of z) = z / 4096 * 4096.
  Proof.
    clear A0I HP HAT. intros z Hz. unfold page_base_of, page_size. rewrite Z_to_bv_unsigned, bv_wrap_small; [reflexivity|].
    unfold bv_modulus. change (2 ^ Z.of_N 64) with (2^64). Z.div_mod_to_equations. lia.
  Qed.

  Lemma vis_rng_gen : forall b n lo len,
    In (pagedown b, pageup (b + n)) (allow_of 2147450880 V both_vis) ->
    b <= lo -> lo + len <= b + n -> 0 <= lo -> lo + len <= 2^64 ->
    rng (fp_ok lz AL) lo len.
  Proof.
    clear HP HAT. intros b n lo len HIN H1 H2 H3 H4. apply rng_fp_ok_allowed; [lia| lia|].
    intros p (z & Hz & ->). pose proof (page_base_of_val z ltac:(lia)) as PV.
    apply A0I; [rewrite PV; Z.div_mod_to_equations; lia|].
    exists (pagedown b, pageup (b + n)). split; [exact HIN|]. cbn [fst snd]. rewrite PV. unfold pagedown, pageup.
    Z.div_mod_to_equations. nia.
  Qed.

  Lemma allow_in_app : forall k bn, nth_error both_vis k = Some bn ->
    In (pagedown (zv V (fst bn)), pageup (zv V (fst bn) + zv V (snd bn))) (allow_of 2147450880 V both_vis)
    /\ In (pagedown (2147450880 + zv V (fst bn) / 8), pageup (2147450880 + (zv V (fst bn) + zv V (snd bn)) / 8)) (allow_of 2147450880 V both_vis).
  Proof.
    clear A0I HP HAT. intros k bn Hk. unfold allow_of. split; apply in_flat_map; exists bn; split; try (eapply nth_error_In; exact Hk); cbn; tauto.
  Qed.

  Lemma vis_rng : forall k bn lo len, nth_error both_vis k = Some bn ->
    zv V (fst bn) <= lo -> lo + len <= zv V (fst bn) + zv V (snd bn) -> 0 <= lo -> lo + len <= 2^64 -> rng (fp_ok lz AL) lo len.
  Proof. clear HP HAT. intros k bn lo len Hk H1 H2 H3 H4. eapply vis_rng_gen; [exact (proj1 (allow_in_app k bn Hk))| lia| lia| lia| lia]. Qed.

  Lemma vis_rng_sh : forall k bn lo len, nth_error both_vis k = Some bn ->
    2147450880 + zv V (fst bn) / 8 <= lo -> lo + len <= 2147450880 + (zv V (fst bn) + zv V (snd bn)) / 8 -> 0 <= lo -> lo + len <= 2^64 ->
    rng (fp_ok lz AL) lo len.
  Proof.
    clear HP HAT. intros k bn lo len Hk H1 H2 H3 H4.
    eapply (vis_rng_gen (2147450880 + zv V (fst bn) / 8) ((zv V (fst bn) + zv V (snd bn)) / 8 - zv V (fst bn) / 8));
      [| lia| lia| lia| lia].
    replace (2147450880 + zv V (fst bn) / 8 + ((zv V (fst bn) + zv V (snd bn)) / 8 - zv V (fst bn) / 8)) with (2147450880 + (zv V (fst bn) + zv V (snd bn)) / 8) by lia.
    exact (proj2 (allow_in_app k bn Hk)).
  Qed.

  Lemma rng_image : forall lo len, 0x10000 <= lo -> lo + len <= 0x5f7000 -> rng (fp_ok lz AL) lo len.
  Proof. clear HP HAT. intros lo len H1 H2. eapply (vis_rng 11); [reflexivity| cbn; lia| cbn; lia| lia| lia]. Qed.
  Lemma rng_image_sh : forall lo len, 0x7fffa000 <= lo -> lo + len <= 0x800b6e00 -> rng (fp_ok lz AL) lo len.
  Proof. clear HP HAT. intros lo len H1 H2. eapply (vis_rng_sh 11); [reflexivity| cbn; lit_divs; lia| cbn; lit_divs; lia| lia| lia]. Qed.
  Lemma rng_stackside : forall lo len, ATOP <= lo -> lo + len <= 2^47 -> rng (fp_ok lz AL) lo len.
  Proof.
    intros lo len H1 H2. atop_facts. pf V HP (PVar 0 4294901760 4294967295) P0. pf V HP (PVar 6 0 255) P6. pf V HP (PVar 10 0 7) P10.
    eapply (vis_rng 12); [reflexivity| cbn; lia| cbn; lia| lia| lia].
  Qed.
  Lemma rng_stackside_sh : forall lo len, shad ATOP <= lo -> lo + len <= 17594333495296 -> rng (fp_ok lz AL) lo len.
  Proof.
    intros lo len H1 H2. atop_facts. pf V HP (PVar 0 4294901760 4294967295) P0. pf V HP (PVar 6 0 255) P6. pf V HP (PVar 10 0 7) P10.
    rewrite shad_div in H1. unfold AsanEmbed.ASHOFF in H1.
    eapply (vis_rng_sh 12); [reflexivity| cbn -[Z.div Z.mul Z.add]; Z.div_mod_to_equations; lia| cbn -[Z.div Z.mul Z.add]; Z.div_mod_to_equations; lia| lia| lia].
  Qed.
  Lemma rng_empty : forall b, 0 <= b <= 2^64 -> rng (fp_ok lz AL) b 0.
  Proof. clear A0I HP HAT. intros b Hb. apply rng_fp_ok; [lia| lia|]. intros z Hz. lia. Qed.
End VisRng.
(* ArgPack over the strings block (StringBlock above): per argv string, its pointer and bytes as arg_string gives them,
   and a region around them with clean shadow; SB = Lib/InitMem's str_base of the stack VMA's end. *)
Section ArgPack.
  Variables (V : nat -> Z) (inp : ProcInput) (mbase : word) (ph : PhdrInfo) (entry sp : word) (draw : EntryDraw)
            (m : word -> option byte).
  Notation usp := (bv_unsigned sp).
  Notation top := (ed_top draw).
  Notation argv := (in_argv inp).
  Notation envp := (in_envp inp).
  Notation execfn := (in_execfn inp).
  Notation SB := (str_base top argv envp execfn).
  Hypothesis HM : Forall (mfact_ok bsegs V m) both_mem_facts.
  Hypothesis HP : Forall (pfact_ok V) both_pure_facts.
  Hypothesis G : geom_ok (kb_rseq (in_kernel inp)) sp top argv envp execfn.
  Hypothesis IMGHI : usp + Z.of_nat (length (entry_stack_image inp mbase ph entry sp draw)) <= 2^64.
  Hypothesis T8 : bv_unsigned top mod 8 = 0.
  Hypothesis THI : bv_unsigned top <= 2^47.
  Hypothesis SPW : ATOP + 8388608 <= usp.
  Hypothesis HAT : 32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP.
  Hypothesis HID : forall z, SB <= z < SB + Z.of_nat (length (SBLK inp)) -> m (wa z) = wrap_mem inp mbase ph entry sp draw (wa z).

  Lemma sb_ge : usp + 24 <= SB.
  Proof.
    pose proof (str_base_ge _ _ _ _ _ _ G) as SG. pose proof (head_len_ge (kb_rseq (in_kernel inp)) argv envp) as HG.
    unfold argc, envc in HG. lia.
  Qed.

  Lemma arg_pack : forall i s, nth_error argv i = Some s ->
    exists off (slack : list byte) (r : region),
      nth_error (str_ptrs SB argv) i = Some (SB + off) /\ 0 <= off
      /\ bytes_at bsegs m (SB + off) (s ++ Z_to_bv 8 0 :: slack)
      /\ (- (SB + off + Z.of_nat (length s) + 1)) mod 8 <= zlength slack
      /\ usp + 24 <= SB + off
      /\ shclean m (r_lo r) (r_hi r) (r_rlo r) (r_rhi r) /\ r_lo r < r_hi r
      /\ inreg r (SB + off) (Z.of_nat (length s) + 1 + zlength slack)
      /\ usp + -112 <= r_rlo r /\ ATOP <= r_rlo r /\ r_rhi r <= 2^47
      /\ SB + off + Z.of_nat (length s) + 1 + zlength slack <= 2^47.
  Proof.
    intros i s Hn.
    destruct (arg_string inp mbase ph entry sp draw m G IMGHI T8 HID i s Hn) as (off & Hp & Ho & slack & SL & FIT & BY).
    cbv zeta in SL, FIT.
    pose proof sb_ge as SG. atop_facts.
    assert (LS : 0 <= zlength slack) by (unfold zlength; lia).
    assert (HE : SB + off + Z.of_nat (length s) + 1 + zlength slack <= 2^47 - 8) by lia.
    assert (D1 : SB + off - 63 <= round_dn64 (SB + off) <= SB + off /\ round_dn64 (SB + off) mod 64 = 0) by (unfold round_dn64; Z.div_mod_to_equations; lia).
    assert (U1 : SB + off + Z.of_nat (length s) + 1 + zlength slack <= round_up64 (SB + off + Z.of_nat (length s) + 1 + zlength slack) <= 2^47
                 /\ round_up64 (SB + off + Z.of_nat (length s) + 1 + zlength slack) mod 64 = 0) by (unfold round_up64; Z.div_mod_to_equations; lia).
    exists off, slack, (mkRegion (SB + off) (SB + off + Z.of_nat (length s) + 1 + zlength slack)
                                 (round_dn64 (SB + off)) (round_up64 (SB + off + Z.of_nat (length s) + 1 + zlength slack))).
    cbn [r_lo r_hi r_rlo r_rhi]. unfold inreg. cbn [r_lo r_hi].
    repeat match goal with |- _ /\ _ => split end; try exact Hp; try exact BY; try lia.
    apply (stack_shclean_init V m HM HP HAT); unfold Shadow.KEND; lia.
  Qed.
End ArgPack.
End CANSEC5.
End PBD_handoff0.

Module PBD_main.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Sorting.Permutation
  Stdlib.Strings.String.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac Image
  MachineStepsAndNumberGoals.ZBridge
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode Arr FP MonadX Bytes InitMem.
Import DrvAgree Keeps FmtFp F_fmt_fp_lib Printf_fmts Printf_pieces.
Import Prelim STree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad Stdio Driver
  ProgramModel.Adapter Prog AsanCtrl AsanEmbed ProgA AsanProgDeps.
Import ExecF ITreeA SysStepF Shadow.
Import AMainBoth.
Import BImg OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import C8_1.ABase.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.RtCells.
Import C8_2.RtCells.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.AProto.
Import C8_1.AProto.
Import BothStatementsAndWalkKit.AMalloc_iface BothStatementsAndWalkKit.AUri_kit
  BothStatementsAndWalkKit.AHarness_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.F_syscalls.
Import C8_2.F_syscalls.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.StdioFiles.
Import C8_2.StdioFiles.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.Stdio_kit.
Import C8_2.Stdio_kit C8_2.Stdio_kit2.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.Stdio_iface
  BothStatementsAndOutput.F_printf_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.MonadF.
Import C8_2.MonadF.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.Strnlen_iface.
Import BothWalks.C8_9.I_printf_formats C8_2.I_read C8_2.I_memcpy.
Import BothOutputAndExit.ADriver_iface.
Import C8_3.ADriver_iface C8_2.AF_atexit C8_3.AD_kit C8_3.AD_ctx C8_10.AD_diag C8_10.AD_main_A C8_10.AD_main_B1
  C8_10.AD_main_B2 C8_10.AD_main_B3 C8_10.AD_main_B4 C8_10.AD_main_C C8_10.AD_main_D C8_10.AD_target_run.
Import PBMain_asm.
Import PAAsanStart PAAsanStartU.
Import StepF.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Local Ltac rpc := apply ret_pc_even; [lia| reflexivity].
Local Ltac fix_ret := match goal with |- context [ret_pc (Z_to_bv 64 ?n)] =>
  lazymatch n with Zpos _ => idtac end; replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; rpc) end.
Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_1.Defaults_Step.addr_diff_default E A.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Notation wz := (Z_to_bv 64).

Section CANSEC1. Context {rc : runConstT}.
Section Main.
  Variable AI : AMallocIface.
  Notation CI := (aci AI).
  Variable rng_fs : alayout -> footprint -> Prop.
  Hypothesis rng_fs_mono : forall L R R', fp_le R R' -> rng_fs L R -> rng_fs L R'.
  Variables (usp TID : Z) (S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 : word) (RSTK : region) (canary : word) (L : alayout).
  Hypothesis RSTK_lo : r_lo RSTK <= ALO usp.
  Hypothesis RSTK_hi : usp + -128 <= r_hi RSTK.
  Hypothesis RSTK_rlo : ATOP <= r_rlo RSTK.
  Hypothesis USP16 : usp mod 16 = 0.
  Hypothesis USPLO : ATOP + 8388608 <= usp.
  Hypothesis USPHI : usp + 24 <= 2^47.
  Hypothesis DRV_CI : forall iv, In iv drv_img_ranges -> In iv CI.
  Hypothesis CI_WF : forall iv, In iv CI -> 0 <= fst iv.
  Hypothesis HT : 0 < TID < 4194304.
  Hypothesis SPG : usp = al_sp0 L.
  Hypothesis BOT : ATOP + 4096 <= ALO usp.
  Hypothesis DMALLOC : dmalloc_stmt AI.
  Hypothesis DFREE : dfree_stmt AI.
  Hypothesis DFREEN : dfree_null_stmt AI.
  Hypothesis ASHENV : ashenv_law AI.
  Hypothesis FUZZ : fuzz_oneA_stmt AI rng_fs.
  Hypothesis HSTRN : strnlen_a_stmt.
  Variables (argv : list (list byte)) (P0 P1 : Z) (slack0 slack1 : list byte) (RA0 RA1 : region).
  Hypothesis VARGV : valid_argv argv.
  Notation argc := (Z.of_nat (length argv)).
  Notation arg0 := (map bv_unsigned (nth 0 argv [])).
  Notation arg1 := (map bv_unsigned (nth 1 argv [])).
  Notation ABASE' j8 := (ABASE usp TID S0 S1 S2 S3 S4 S5 S6 S7 j8 RSTK canary).
  Notation AMFRAME' j8 := (AMFRAME usp S0 S1 S2 S3 S4 S5 S6 S7 j8).
  Notation LO := (ALO usp).
  Notation RNGS' := (RNGS rng_fs usp RSTK L argv P0 P1 slack0 slack1 RA0 RA1).
  Notation AARGV' := (AARGV usp argv P0 P1 slack0 slack1 RA0 RA1).
  Let WOKo := WOK_outside usp USP16 USPLO USPHI.
  Let geoA' := geoA usp USP16 USPLO USPHI.
  Hypothesis UM_e48 : In [AMALLOC_PC; Symbols.AsanUbsan.s_main_p54] (al_U L).
  Hypothesis UM_e9c : In [AMALLOC_PC; Symbols.AsanUbsan.s_main_pa8] (al_U L).
  Hypothesis UF_ec0 : In [AFREE_PC; Symbols.AsanUbsan.s_main_pcc] (al_U L).
  Hypothesis UF_ff0 : In [AFREE_PC; Symbols.AsanUbsan.s_main_p1fc] (al_U L).
  Hypothesis UM_14c : In [AMALLOC_PC; Symbols.AsanUbsan.s_target_run_p64] (al_U L).
  Hypothesis UF_1a0 : In [AFREE_PC; Symbols.AsanUbsan.s_target_run_pf8] (al_U L).
  Hypothesis UM0 : In [AMALLOC_PC] (al_U L).
  Hypothesis UF0 : In [AFREE_PC] (al_U L).

  Notation ioS := (ioA AAllocAsan).
  Notation AENTRY' := (AENTRY AI rng_fs usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L argv P0 P1 slack0 slack1 RA0 RA1).
  Notation AP1' := (AP1 AI rng_fs usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L argv P0 P1 slack0 slack1 RA0 RA1).
  Notation POSTB' j8 := (POSTB AI rng_fs usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L argv P0 P1 slack0 slack1 RA0 RA1 j8).
  Hypothesis HUL : HU L.

  Let TRUN : atarget_run_stmtA AI rng_fs :=
    atarget_run_proofA AI rng_fs rng_fs_mono DRV_CI CI_WF DMALLOC DFREE DFREEN ASHENV FUZZ HSTRN.

  Lemma amain_from_P1 : argc = 2 -> forall RNG st ms, AP1' RNG st ms ->
    implMA RNG (ra <- read_all ioS amalloc_M afree_M ASTAGE arg1 ;;
                match ra with RdExit => mret 2 | RdDone buf content => main_rest buf content end) st RQEXIT ms.
  Proof using rc AI rng_fs rng_fs_mono usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L RSTK_lo RSTK_hi
    RSTK_rlo USP16 USPLO USPHI DRV_CI CI_WF HT SPG BOT DMALLOC DFREE DFREEN ASHENV FUZZ HSTRN argv P0 P1 slack0 slack1
    RA0 RA1 VARGV UM_e48 UM_e9c UF_ec0 UF_ff0 UM_14c UF_1a0 UM0 UF0 HUL. ltac2:(PinC.pin_clear [@rc; @AI; @rng_fs;
    @rng_fs_mono; @usp; @TID; @S0; @S1; @S2; @S3; @S4; @S5; @S6; @S7; @S8; @S9; @S10; @S11; @RSTK; @canary; @L;
    @RSTK_lo; @RSTK_hi; @RSTK_rlo; @USP16; @USPLO; @USPHI; @DRV_CI; @CI_WF; @HT; @SPG; @BOT; @DMALLOC; @DFREE; @DFREEN;
    @ASHENV; @FUZZ; @HSTRN; @argv; @P0; @P1; @slack0; @slack1; @RA0; @RA1; @VARGV; @UM_e48; @UM_e9c; @UF_ec0; @UF_ff0;
    @UM_14c; @UF_1a0; @UM0; @UF0; @HUL]).
    intros E2 RNG st ms HP1.
    destruct HP1 as (t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fc & mm & j8 & -> & BA & SOI & RK & AH & ARG & RG & U8 & FRM & SJ).
    eapply implMA_bind with (Q1 := POSTB' j8).
    { eapply (amain_read_all AI rng_fs); eassumption. }
    cbv beta. intros ra s' RNG' ms' PB. destruct ra as [|buf content]; cbn [POSTB] in PB.
    - apply implMA_ret. apply evtF_done. exact PB.
    - eapply (phaseC AI rng_fs); try eassumption.
      intros DATA A cap cw Lc cfg sc s1 RNG1 ms1 HC R0. rewrite HC.
      eapply (phaseDE AI rng_fs); eassumption.
  Qed.

  Theorem amain_proofA : forall RNG st ms, AENTRY' RNG st ms ->
    implMA RNG (main_model ioS amalloc_M afree_M ASTAGE (alloc_initA AAllocAsan) (runA AAllocAsan) (alloc_countA AAllocAsan) (argv_Z argv)) st
           (fun code s' RNG' ms' => aat_exit code s' RNG' ms') ms.
  Proof using rc AI rng_fs rng_fs_mono usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L RSTK_lo RSTK_hi
    RSTK_rlo USP16 USPLO USPHI DRV_CI CI_WF HT SPG BOT DMALLOC DFREE DFREEN ASHENV FUZZ HSTRN argv P0 P1 slack0 slack1
    RA0 RA1 VARGV UM_e48 UM_e9c UF_ec0 UF_ff0 UM_14c UF_1a0 UM0 UF0 HUL. ltac2:(PinC.pin_clear [@rc; @AI; @rng_fs;
    @rng_fs_mono; @usp; @TID; @S0; @S1; @S2; @S3; @S4; @S5; @S6; @S7; @S8; @S9; @S10; @S11; @RSTK; @canary; @L;
    @RSTK_lo; @RSTK_hi; @RSTK_rlo; @USP16; @USPLO; @USPHI; @DRV_CI; @CI_WF; @HT; @SPG; @BOT; @DMALLOC; @DFREE; @DFREEN;
    @ASHENV; @FUZZ; @HSTRN; @argv; @P0; @P1; @slack0; @slack1; @RA0; @RA1; @VARGV; @UM_e48; @UM_e9c; @UF_ec0; @UF_ff0;
    @UM_14c; @UF_1a0; @UM0; @UF0; @HUL]).
    intros RNG st ms AM.
    destruct (Z.eq_dec argc 2) as [E2|NE2].
    2: { eapply (amain_usage AI rng_fs); eassumption. }
    rewrite (main_model_eq argv E2).
    eapply implMA_mono with (Q := RQEXIT); [| intros code s' RNG' ms' H; exact H].
    eapply implMA_evtF with (P := AP1' RNG st).
    { eapply (amain_to_P1 AI rng_fs); try eassumption. intros ms' H. apply evtF_done. exact H. }
    cbv beta. intros ms' H. exact (amain_from_P1 E2 RNG st ms' H).
  Qed.
End Main.


Definition apat_mainA (AI : AMallocIface) (rng_fs : alayout -> footprint -> Prop)
    (L : alayout) (RNG : footprint) (inp : ProcInput) (s : APS) (ms : machine_state) : Prop :=
  exists (usp TID : Z) (S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 : word) (RSTK : region) (canary : word)
         (P0 P1 : Z) (slack0 slack1 : list byte) (RA0 RA1 : region),
       r_lo RSTK <= ALO usp /\ usp + -128 <= r_hi RSTK /\ ATOP <= r_rlo RSTK
    /\ usp mod 16 = 0 /\ ATOP + 8388608 <= usp /\ usp + 24 <= 2^47
    /\ 0 < TID < 4194304 /\ usp = al_sp0 L /\ ATOP + 4096 <= ALO usp
    /\ In [AMALLOC_PC; Symbols.AsanUbsan.s_main_p54] (al_U L) /\ In [AMALLOC_PC; Symbols.AsanUbsan.s_main_pa8] (al_U L)
      /\ In [AFREE_PC; Symbols.AsanUbsan.s_main_pcc] (al_U L)
    /\ In [AFREE_PC; Symbols.AsanUbsan.s_main_p1fc] (al_U L) /\ In [AMALLOC_PC; Symbols.AsanUbsan.s_target_run_p64]
      (al_U L) /\ In [AFREE_PC; Symbols.AsanUbsan.s_target_run_pf8] (al_U L)
    /\ In [AMALLOC_PC] (al_U L) /\ In [AFREE_PC] (al_U L) /\ HU L
    /\ valid_argv (in_argv inp)
    /\ AENTRY AI rng_fs usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L (in_argv inp) P0 P1 slack0 slack1 RA0 RA1 RNG s ms.

Section Packed.
  Variable AI : AMallocIface.
  Variable rng_fs : alayout -> footprint -> Prop.
  Hypothesis rng_fs_mono : forall L R R', fp_le R R' -> rng_fs L R -> rng_fs L R'.
  Hypothesis DRV_CI : forall iv, In iv drv_img_ranges -> In iv (aci AI).
  Hypothesis CI_WF : forall iv, In iv (aci AI) -> 0 <= fst iv.
  Hypothesis DMALLOC : dmalloc_stmt AI.
  Hypothesis DFREE : dfree_stmt AI.
  Hypothesis DFREEN : dfree_null_stmt AI.
  Hypothesis ASHENV : ashenv_law AI.
  Hypothesis FUZZ : fuzz_oneA_stmt AI rng_fs.
  Hypothesis HSTRN : strnlen_a_stmt.

  Theorem amain_packed : forall L RNG inp s0 ms,
    apat_mainA AI rng_fs L RNG inp s0 ms ->
    implMA RNG (main_model (ioA AAllocAsan) amalloc_M afree_M ASTAGE (alloc_initA AAllocAsan) (runA AAllocAsan)
                           (alloc_countA AAllocAsan) (argv_Z (in_argv inp))) s0
           (fun code s' RNG' ms' => aat_exit code s' RNG' ms') ms.
  Proof using rc AI rng_fs rng_fs_mono DRV_CI CI_WF DMALLOC DFREE DFREEN ASHENV FUZZ HSTRN. ltac2:(PinC.pin_clear [@rc;
    @AI; @rng_fs; @rng_fs_mono; @DRV_CI; @CI_WF; @DMALLOC; @DFREE; @DFREEN; @ASHENV; @FUZZ; @HSTRN; @L; @usp; @TID; @S0;
    @S1; @S2; @S3; @S4; @S5; @S6; @S7; @S8; @S9; @S10; @S11; @RSTK; @canary; @P0; @P1; @slack0; @slack1; @RA0; @RA1;
    @HUL; @VARGV]).
    intros L RNG inp s0 ms HP.
    destruct HP as (usp & TID & S0 & S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11 & RSTK & canary & P0 & P1 & slack0 & slack1 & RA0 & RA1
                    & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & U1 & U2 & U3 & U4 & U5 & U6 & U7 & U8 & HUL & VARGV & AM).
    eapply (amain_proofA AI rng_fs); eassumption.
  Qed.

  Corollary adrv_of_walks : forall (A0 : (nat -> Z) -> alw),
    (forall en inp w V m ms mo,
       valid_entry (mkImage bsegs b_init_pc b_phdrs) en inp -> valid_input_either inp -> bmain_open en inp w V m ms mo ->
       atop_of (en_sp en) = ATOP ->
       exists L, apat_mainA AI rng_fs L (RNG0 A0 V mo) inp (aps_init (a_space_beg0 V) (a_ptr_array0 V) (resv_of V) ATOP) ms) ->
    adrv_stmt A0.
  Proof using rc AI rng_fs rng_fs_mono DRV_CI CI_WF DMALLOC DFREE DFREEN ASHENV FUZZ HSTRN. ltac2:(PinC.pin_clear [@rc;
    @AI; @rng_fs; @rng_fs_mono; @DRV_CI; @CI_WF; @DMALLOC; @DFREE; @DFREEN; @ASHENV; @FUZZ; @HSTRN]). intros A0 APAT.
    exact (adrv_of_parts A0 (apat_mainA AI rng_fs) APAT amain_packed). Qed.
End Packed.
End CANSEC1.
End PBD_main.

Module PBD_handoff.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation Stdlib.Strings.String.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac Image
  MachineStepsAndNumberGoals.ZBridge
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode Arr FP MonadX Bytes InitMem Mem
  Cells OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame.
Import DrvAgree.
Import Prelim STree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad Stdio Driver
  ProgramModel.Adapter Prog AsanCtrl AsanEmbed ProgA AsanProgDeps. Import PAAsanStart PAAsanStartU.
Import ExecF ITreeA SysStepF Shadow AsanMachineSteps_MmapAnswers.ModelX.
Import AsanMainEntry.MainExport. Import MainFactsBoth MainEntryBoth.
Import TopLevel. Import AMainBoth.
Import BImg OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import C8_1.ABase.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ABytes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.RtCells.
Import C8_2.RtCells.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.AProto.
Import C8_1.AProto.
Import BothStatementsAndWalkKit.AMalloc_iface BothStatementsAndWalkKit.AUri_kit
  BothStatementsAndWalkKit.AHarness_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.F_syscalls.
Import C8_2.F_syscalls.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.StdioFiles.
Import C8_2.StdioFiles.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.Stdio_kit.
Import C8_2.Stdio_kit.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.Stdio_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.MonadF.
Import C8_2.MonadF.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.Strnlen_iface
  BothExit.AExit.
Import C8_2.AExit.
Import BothOutputAndExit.F_module_dtor.
Import C8_3.F_module_dtor.
Import BothOutputAndExit.ADriver_iface.
Import C8_3.ADriver_iface C8_2.AF_atexit C8_3.AD_kit C8_3.AD_ctx C8_10.AD_main_A C8_10.AD_main_B4 C8_10.AD_main_C.
Import PBD_main PBMain_asm.
Import BothRuntimeState.ALayout.
Import C8_6.ARepInit_kit.
Import PBD_handoff0.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Ltac div8_goal := repeat match goal with |- context [?x / 8] =>
    lazymatch goal with _ : 8 * (x / 8) <= x |- _ => fail | _ => idtac end;
    pose proof (Z.mul_div_le x 8 ltac:(lia)); pose proof (Z.mul_succ_div_gt x 8 ltac:(lia)) end.

Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ShadowTac.acc_facts Bf ::= pose
  proof C8_2.I_read.BND_ok as Bf; unfold C8_2.I_read.BND,
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.Shadow.KHIGH,
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.Shadow.KEND in Bf.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_1.Defaults_Step.addr_diff_default E A.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Section CANSEC1. Context {rc : runConstT}.
Definition UDRV : list (list Z) :=
  [[AMALLOC_PC; Symbols.AsanUbsan.s_main_p54]; [AMALLOC_PC; Symbols.AsanUbsan.s_main_pa8]; [AFREE_PC;
    Symbols.AsanUbsan.s_main_pcc]; [AFREE_PC; Symbols.AsanUbsan.s_main_p1fc];
   [AMALLOC_PC; Symbols.AsanUbsan.s_target_run_p64]; [AFREE_PC; Symbols.AsanUbsan.s_target_run_pf8]; [AMALLOC_PC];
     [AFREE_PC]]%Z.

Definition LDRV (V : nat -> Z) (w : bool) : alayout := mkALayout (LV V) w UDRV.

Lemma HU_LDRV : forall V w, HU (LDRV V w).
Proof using . ltac2:(PinC.pin_clear []). intros V w. unfold HU, LDRV, UDRV. cbn [al_U]. repeat split; cbn; tauto. Qed.

Definition RSTK0 (usp : Z) : region := mkRegion (ALO usp) (usp + -112) (ALO usp - usp mod 64) (usp - usp mod 64).

Section Handoff.
  Variable AI : AMallocIface.
  Variable rng_fs : alayout -> footprint -> Prop.
  Variable A0 : (nat -> Z) -> alw.
  Hypothesis A0I : A0_init_stmt A0.

  Definition aheap_init_stmt : Prop :=
    forall en inp w V m ms mo,
      valid_entry (mkImage bsegs b_init_pc b_phdrs) en inp -> valid_input_either inp -> bmain_open en inp w V m ms mo ->
      atop_of (en_sp en) = ATOP ->
      AHEAP AI (LDRV V w) (RNG0 A0 V mo) (aps_m (aps_init (a_space_beg0 V) (a_ptr_array0 V) (resv_of V) ATOP)) [] m.
  Hypothesis AHEAP_INIT : aheap_init_stmt.

  Definition aresv_init_stmt : Prop :=
    forall en inp w V m ms mo,
      valid_entry (mkImage bsegs b_init_pc b_phdrs) en inp -> valid_input_either inp -> bmain_open en inp w V m ms mo ->
      aresv_ok (LDRV V w) (resv_of V).
  Hypothesis ARESV_INIT : aresv_init_stmt.

  Definition rng_fs_init_stmt : Prop :=
    forall V w mo, Forall (pfact_ok V) both_pure_facts -> 32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP ->
      rng_fs (LDRV V w) (RNG0 A0 V mo).
  Hypothesis RNGFS_INIT : rng_fs_init_stmt.

  Lemma A0I' : forall V (p : word), bv_unsigned p mod 4096 = 0 -> aallowed (allow_of 2147450880 V both_vis) p -> A0 V p.
  Proof using A0 A0I. ltac2:(PinC.pin_clear [@A0; @A0I]). intros V p H1 H2. apply A0I; assumption. Qed.

  Theorem apat_main_extract : forall en inp w V m ms mo,
    valid_entry (mkImage bsegs b_init_pc b_phdrs) en inp -> valid_input_either inp -> bmain_open en inp w V m ms mo ->
    atop_of (en_sp en) = ATOP ->
    exists L, apat_mainA AI rng_fs L (RNG0 A0 V mo) inp (aps_init (a_space_beg0 V) (a_ptr_array0 V) (resv_of V) ATOP) ms.
  Proof using rc AI rng_fs A0 A0I AHEAP_INIT ARESV_INIT RNGFS_INIT. ltac2:(PinC.pin_clear [@rc; @AI; @rng_fs; @A0; @A0I;
    @AHEAP_INIT; @ARESV_INIT; @RNGFS_INIT]).
    intros en inp w V m ms mo VE VI AM HA. exists (LDRV V w).
    pose proof (AHEAP_INIT en inp w V m ms mo VE VI AM HA) as AH. pose proof (ARESV_INIT en inp w V m ms mo VE VI AM) as ARK.
    destruct en as [sp brk0 mbase rdraw]. rewrite (valid_entry_either _ _ _ _ _ _ _ _ VI) in VE. destruct VE as (VSP & _ & _ & FITS & LOK). cbn [en_sp en_draw en_mmap_base] in *.
    (* the launch conjunct gives the block's geometry, the stack VMA's end (page aligned,
       at most 2^47) and the image's no-wrap bound *)
    pose proof (geom_of_launch Sv48 inp sp brk0 mbase rdraw LOK) as GEOM.
    pose proof (top_of_launch inp sp brk0 mbase rdraw LOK) as THI. change sp_window_hi with (2^47) in THI.
    assert (T8 : bv_unsigned (ed_top rdraw) mod 8 = 0).
    { pose proof LOK as LOK0. cbn [entry_launch_ok_va] in LOK0. destruct LOK0 as ((TM & _ & _) & _ & _).
      unfold page_size in TM. clear -TM. Z.div_mod_to_equations. lia. }
    pose proof (entry_stack_image_no_wrap Sv48 inp mbase b_phdrs (Z_to_bv 64 (Z.of_N b_init_pc)) sp brk0 rdraw LOK) as NW.
    destruct VSP as (SPLO & SPHI & SP16). unfold sp_window_lo in SPLO. unfold sp_window_hi in SPHI. unfold entry_stack_fits, sp_window_hi in FITS.
    pose proof VI as (VARGV & VENVP & _).
    destruct AM as (Hms & HVR & PIN & HMF & HPF & HAF & MI & ST & HID & SH0 & AMOD). cbn [en_sp en_brk en_draw] in *.
    apply Forall_app in HMF as [HM HMW]. apply Forall_app in HPF as [HP HPW].
    destruct PIN as (PV0 & PV6 & PV10 & USP & PV1 & PV2 & PV3 & PV7 & PV4 & PV5 & PV8 & PV9 & PV11).
    unfold atop_of in HA.
    set (usp := bv_unsigned sp) in *.
    set (argv := in_argv inp) in *. set (envp := in_envp inp) in *.
    set (RNG := RNG0 A0 V mo).
    assert (HAT : 32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP) by (rewrite USP; exact HA).
    assert (USP3 : 32768 * V 0%nat + (16 * V 6%nat + 4096 * V 10%nat) = usp) by (clear - USP; lia).
    pose proof (A0I' V) as AL. change (A0 V) with (A0 V) in AL.
    assert (RNGE : RNG = fp_ok (m_vm_lazy (MX mo [])) (A0 V)) by reflexivity.
    pose proof (tid_range V HP) as TID.
    pose proof (argc_pos := proj1 VARGV). cbv beta in argc_pos.
    assert (SPAN24 : usp + 24 <= 2^47).
    { (* usp + 24 <= str_base <= the stack VMA's end <= 2^47 *)
      pose proof (sb_ge inp mbase b_phdrs (Z_to_bv 64 (Z.of_N b_init_pc)) sp rdraw GEOM) as SG. unfold str_base in SG. pose proof (lsb_eq (in_argv inp) (in_envp inp) (in_execfn inp)).
      pose proof (total_arg_bytes_nonneg (in_argv inp)). pose proof (total_arg_bytes_nonneg (in_envp inp)). subst usp argv envp. lia. }
    assert (USPLO : ATOP + 8388608 <= usp) by (subst usp; lia).
    assert (GEO : ATOP <= ALO usp /\ ALO usp + 6144512 = usp /\ KHIGH <= ALO usp) by (unfold ALO, KHIGH in *; lia).
    destruct GEO as (G1 & G2 & G3).
    assert (SPG : usp = al_sp0 (LDRV V w)) by (unfold LDRV; rewrite LV_sp0; lia).
    assert (TOPR : usp - 160 <= al_top (LDRV V w) <= 2^47).
    { unfold al_top. rewrite <- SPG. unfold page_round_up_Z, page_size. clear -SPAN24. Z.div_mod_to_equations. lia. }
    assert (TOPR' : al_top (LDRV V w) <= usp + 3935) by (unfold al_top; rewrite <- SPG; unfold page_round_up_Z, page_size; Z.div_mod_to_equations; lia).
    assert (BOT : ATOP + 4096 <= ALO usp) by (unfold ALO; lia).
    assert (M64 : 0 <= usp mod 64 < 64 /\ (usp - usp mod 64) mod 64 = 0 /\ (ALO usp - usp mod 64) mod 64 = 0).
    { unfold ALO. clear. Z.div_mod_to_equations. lia. }
    destruct M64 as (M64a & M64b & M64c).
    assert (IMGHI : usp + Z.of_nat (length (entry_stack_image inp mbase b_phdrs (Z_to_bv 64 (Z.of_N b_init_pc)) sp rdraw)) <= 2^64) by (subst usp; lia).
    (* amain_at's hidden range reaches the whole strings block *)
    assert (HID' : forall z, str_base (ed_top rdraw) argv envp (in_execfn inp) <= z < str_base (ed_top rdraw) argv envp (in_execfn inp) + Z.of_nat (length (SBLK inp)) ->
                     m (wa z) = wrap_mem inp mbase b_phdrs (Z_to_bv 64 (Z.of_N b_init_pc)) sp rdraw (wa z)).
    { intros z Hz. apply HID. unfold hidden_arg. cbn [en_sp en_draw]. right.
      rewrite SBLK_end in Hz. unfold Wpad. cbn [en_sp en_draw].
      pose proof (pad_len_eq _ _ _ _ _ _ GEOM) as PL. unfold str_base, head_len in *. subst argv envp usp. lia. }
    (* str_base in amain_at's variables (V 4 = the pad, V 11 = the parity, 27 + 2 r auxv pairs) *)
    assert (SBV : str_base (ed_top rdraw) argv envp (in_execfn inp) = 32768 * V 0%nat + (8 * V 1%nat + (8 * V 2%nat + (V 4%nat + (16 * V 6%nat + (4096 * V 10%nat + 8 * V 11%nat))))) + (472 + 32 * AsanPlanCore.APC.rseq_z (kb_rseq (in_kernel inp)))).
    { pose proof (pad_len_eq _ _ _ _ _ _ GEOM) as PL. pose proof (head_len_eq (kb_rseq (in_kernel inp)) (in_argv inp) (in_envp inp)) as HL.
      assert (AXC : Z.of_nat (auxv_count (kb_rseq (in_kernel inp))) = 27 + 2 * AsanPlanCore.APC.rseq_z (kb_rseq (in_kernel inp)))
        by (unfold auxv_count, AsanPlanCore.APC.rseq_z; destruct (kb_rseq (in_kernel inp)); reflexivity).
      unfold Wpad in PV4. cbn [en_sp en_draw] in PV4. unfold gap_len in HL. unfold argc, envc in HL.
      unfold str_base. subst argv envp usp. rewrite PV1, PV2, PV4, PV11. lia. }
    assert (A0S : exists s0, nth_error argv 0 = Some s0 /\ nth 0 argv [] = s0).
    { subst argv. destruct (in_argv inp) as [|a l]; [cbn in argc_pos; lia|]. exists a. split; reflexivity. }
    destruct A0S as (s0 & Hn0 & En0).
    destruct (arg_pack V inp mbase b_phdrs (Z_to_bv 64 (Z.of_N b_init_pc)) sp rdraw m HM HP GEOM IMGHI T8 THI USPLO HAT HID' 0 s0 Hn0)
      as (off0 & slack0 & RA0 & Hp0 & Ho0 & BY0 & SL0 & P024 & SC0 & LT0 & IR0 & RLO0 & RLO0' & RHI0 & END0).
    fold argv envp in Hp0, BY0, SL0, P024, IR0, END0.   (* arg_pack states its block over in_argv inp *)
    assert (Eoff0 : off0 = 0).
    { subst argv. destruct (in_argv inp) as [|a l]; [discriminate|]. cbn in Hp0. injection Hp0. lia. }
    assert (A1S : exists P1 (slack1 : list byte) (RA1 : region),
              2 <= Z.of_nat (length argv) ->
              P1 = str_base (ed_top rdraw) argv envp (in_execfn inp) + Z.of_nat (length s0) + 1
              /\ bytes_at bsegs m P1 (nth 1 argv [] ++ Z_to_bv 8 0 :: slack1)
              /\ (- (P1 + Z.of_nat (length (nth 1 argv [])) + 1)) mod 8 <= zlength slack1
              /\ usp + 24 <= P1
              /\ shclean m (r_lo RA1) (r_hi RA1) (r_rlo RA1) (r_rhi RA1) /\ r_lo RA1 < r_hi RA1
              /\ inreg RA1 P1 (Z.of_nat (length (nth 1 argv [])) + 1 + zlength slack1)
              /\ usp + -112 <= r_rlo RA1 /\ ATOP <= r_rlo RA1 /\ r_rhi RA1 <= 2^47
              /\ P1 + Z.of_nat (length (nth 1 argv [])) + 1 + zlength slack1 <= 2^47).
    { destruct (nth_error argv 1) as [s1|] eqn:Hn1.
      - destruct (arg_pack V inp mbase b_phdrs (Z_to_bv 64 (Z.of_N b_init_pc)) sp rdraw m HM HP GEOM IMGHI T8 THI USPLO HAT HID' 1 s1 Hn1)
          as (off1 & slack1 & RA1 & Hp1 & Ho1 & BY1 & SL1 & P124 & SC1 & LT1 & IR1 & RLO1 & RLO1' & RHI1 & END1).
        assert (En1 : nth 1 argv [] = s1) by (apply nth_error_nth; exact Hn1).
        assert (Eoff1 : off1 = Z.of_nat (length s0) + 1).
        { clear - Hp1 Hn0 Hn1. subst argv. destruct (in_argv inp) as [|a [|b l]]; try discriminate. cbn in Hn0, Hp1. injection Hn0 as ->. injection Hp1. lia. }
        exists (str_base (ed_top rdraw) argv envp (in_execfn inp) + off1), slack1, RA1. intros _. rewrite En1. subst off1.
        repeat match goal with |- _ /\ _ => split end; try assumption. all: lia.
      - exists 0, [], RA0. intros H2. exfalso. apply nth_error_None in Hn1. lia. }
    destruct A1S as (P1 & slack1 & RA1 & A1F).
    unfold apat_mainA.
    exists usp, (V 44%nat), (Z_to_bv 64 (usp + 8)), (Z_to_bv 64 (Z.of_nat (length argv))), (Z_to_bv 64 BMAIN), (Z_to_bv 64 (usp + 8 * Z.of_nat (length argv) + 16)),
           (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0).
    exists (RSTK0 usp), (Z_to_bv 64 (V 45%nat)), (str_base (ed_top rdraw) argv envp (in_execfn inp)), P1, slack0, slack1, RA0, RA1.
    unfold RSTK0. cbn [r_lo r_hi r_rlo r_rhi].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [exact SP16|]. split; [exact USPLO|]. split; [exact SPAN24|].
    split; [lia|]. split; [exact SPG|]. split; [exact BOT|].
    do 8 (split; [unfold LDRV, UDRV; cbn; tauto|]). split; [apply HU_LDRV|].
    split; [subst argv; exact VARGV|].
    unfold AENTRY. subst ms.
    exists (Z_to_bv 64 (V 696%nat)), (Z_to_bv 64 (V 697%nat)), (Z_to_bv 64 (V 698%nat)),
           (Z_to_bv 64 (usp + 8 * Z.of_nat (length argv) + 16)), (Z_to_bv 64 0x6000000000000000),
           (Z_to_bv 64 (V 699%nat)), (Z_to_bv 64 (V 700%nat)), (Z_to_bv 64 (V 701%nat)), (Z_to_bv 64 (V 702%nat)),
           (Z_to_bv 64 (V 703%nat)), (Z_to_bv 64 (V 704%nat)), (Z_to_bv 64 (V 705%nat)), (Z_to_bv 64 (V 706%nat)), m.
    split. { unfold ASTAGE2_RET, AMAIN_PC, BMAIN, ATP, MainEntryBoth.BRA, MainEntryBoth.BGP, MainEntryBoth.BTP, MainEntryBoth.BMAIN. subst argv. replace (usp + -48) with (usp - 48) by lia. reflexivity. }
    split. { destruct (stk_split _ _ (usp - ASTK) (ALO usp) usp ST ltac:(unfold ALO, ASTK; lia)) as [_ ST2]. exact ST2. }
    split; [exact MI|].
    pose proof (astat_cells V m HM) as AC. pose proof (gdesc_init V m HM) as (GD0 & GD1 & GD2 & GD3 & GD4 & GD5 & GD6 & GD7 & GD8 & GD9 & GD10).
    pose proof (astat_shg0 V m HM) as GS0. pose proof (astat_shg1 V m HM) as GS1. pose proof (astat_shg2 V m HM) as GS2. pose proof (astat_shg3 V m HM) as GS3. pose proof (astat_shg4 V m HM) as GS4. pose proof (astat_shg5 V m HM) as GS5. pose proof (astat_shg6 V m HM) as GS6. pose proof (astat_shg7 V m HM) as GS7. pose proof (astat_shg8 V m HM) as GS8. pose proof (astat_shg9 V m HM) as GS9. pose proof (astat_shg10 V m HM) as GS10.
    pose proof (astat_shd V m HM) as GS11.
    decompose [and] AC.
    split. { unfold ASTAT. repeat match goal with |- _ /\ _ => split end; try assumption. }
    split; [exact (stderr_wfile0_init V m HM)|].
    split; [exact (ssp_guard_init V m HM)|].
    split; [split; [exact (atrun_cells0_init' V m HM)| split; [exact (aincb_init V m HM)| split; [exact (atx_cells1w_init V m HM)| exact (alibc_init V m HM)]]]|].
    split; [exact (harness_sh_init V m HM)|].
    split; [exact (rodata_sh0_init' V m HM)|].
    split. { unfold rclean. cbn [r_lo r_hi r_rlo r_rhi]. split; [| lia]. apply (stack_shclean_init V m HM HP HAT); unfold ALO, Shadow.KEND in *; lia. }
    split; [exact (rclean_stdout_buf_init V m HM)|].
    split; [exact (rclean_stage_init V m HM)|].
    split. { exists (Z_to_bv 64 0). rewrite errno_addr_ATP. exact (errno_init V m HM). }
    split; [exact (stdout_file_init V m HM)|].
    split; [reflexivity|].
    split. { split; [exact ARK| reflexivity]. }
    split; [exact AH|].
    pose proof (argv_ptrs_init V m _ HAF) as [AP0 AP1].
    split. { unfold AARGV. split; [| split].
      - rewrite USP3 in AP0. cbn [u64s]. rewrite app_nil_r.
        rewrite SBV. exact AP0.
      - unfold astring. fold argv. rewrite En0. rewrite Eoff0, Z.add_0_r in *.
        repeat match goal with |- _ /\ _ => split end; try assumption.
        + unfold F_fmt_fp_lib.zb. rewrite (zbytes_map_unsigned' s0). exact BY0.
        + destruct (arg_facts 0 argv VARGV 0) as [F _]. rewrite En0 in F. exact F.
        + unfold zlength in *. rewrite length_map. exact SL0.
        + destruct (arg_facts 0 argv VARGV 0) as [_ F]. rewrite En0 in F. exact F.
        + unfold rclean. split; [exact SC0| exact LT0].
        + unfold zlength in *. rewrite length_map. exact IR0.
        + clear - RLO0. lia.
      - intros HARGC2. fold argv. destruct (A1F HARGC2) as (EP1 & BY1 & SL1 & P124 & SC1 & LT1 & IR1 & RLO1 & RLO1' & RHI1 & END1). split.
        + rewrite USP3 in AP1. cbn [u64s]. rewrite app_nil_r.
          replace P1 with (Z.b2z ((1 mod two64) <? (V 1%nat mod two64)) * (32768 * V 0%nat + (8 * V 1%nat + (8 * V 2%nat + (V 3%nat + (V 4%nat + (16 * V 6%nat + (4096 * V 10%nat + 8 * V 11%nat)))))) + (473 + 32 * AsanPlanCore.APC.rseq_z (kb_rseq (in_kernel inp))))); [exact AP1|].
          rewrite EP1, SBV.
          assert (L0 : Z.of_nat (length s0) = V 3%nat) by (rewrite PV3, <- En0; reflexivity).
          rewrite L0.
          assert (B1 : (1 mod two64) <? (V 1%nat mod two64) = true).
          { unfold two64. rewrite (Z.mod_small 1) by lia. rewrite (Z.mod_small (V 1%nat)) by (rewrite PV1; subst argv; lia).
            apply Z.ltb_lt. rewrite PV1. subst argv. lia. }
          rewrite B1. cbn [Z.b2z]. lia.
        + unfold astring.
          repeat match goal with |- _ /\ _ => split end; try assumption.
          * unfold F_fmt_fp_lib.zb. rewrite (zbytes_map_unsigned' (nth 1 argv [])). exact BY1.
          * destruct (arg_facts 0 argv VARGV 1) as [F _]. exact F.
          * unfold zlength in *. rewrite length_map. exact SL1.
          * destruct (arg_facts 0 argv VARGV 1) as [_ F]. exact F.
          * unfold rclean. split; [exact SC1| exact LT1].
          * unfold zlength in *. rewrite length_map. exact IR1.
          * clear - RLO1. lia. }
    split. { unfold RNGS. subst RNG. unfold RNG0, rrng, RFMT, RBstdout. cbn [r_rlo r_rhi].
      pose proof (rng_stackside (m_vm_lazy (MX mo [])) (A0 V) V AL HP HAT) as RS. pose proof (rng_stackside_sh (m_vm_lazy (MX mo [])) (A0 V) V AL HP HAT) as RSS.
      pose proof (rng_image (m_vm_lazy (MX mo [])) (A0 V) V AL) as RI. pose proof (rng_image_sh (m_vm_lazy (MX mo [])) (A0 V) V AL) as RIS.
      unfold MainEntryBoth.ACEIL in *. fold argv. rewrite En0. rewrite Eoff0, Z.add_0_r in *.
      repeat match goal with |- _ /\ _ => split end.
      - apply RS; lia.
      - apply RS; lia.
      - apply RI; lia.
      - apply RIS; lia.
      - apply RNGFS_INIT; [exact HP| exact HAT].
      - apply RSS; rewrite !shad_div; unfold AsanEmbed.ASHOFF; div8_goal; lia.
      - replace (shad 0x10000) with 2147459072 by reflexivity. replace (shad
        Symbols.AsanUbsan.s__ZN6__lsanL16kStdSuppressionsE_pd) with 2147467672 by reflexivity. apply RIS; lia.
      - replace (shad Symbols.AsanUbsan.s_ofl_lock) with 2148231728 by reflexivity. replace (shad 0x5f55c0) with
        2148231864 by reflexivity. apply RIS; lia.
      - intros b Hb. apply rng_empty. exact Hb.
      - apply RS; unfold zlength in *; rewrite ?length_map; lia.
      - destruct SC0 as (_ & HL0 & _). unfold hull64, Shadow.KEND in HL0.
        apply RSS; rewrite !shad_div; unfold AsanEmbed.ASHOFF; div8_goal; lia.
      - intros HARGC2. destruct (A1F HARGC2) as (EP1 & BY1 & SL1 & P124 & SC1 & LT1 & IR1 & RLO1 & RLO1' & RHI1 & END1).
        unfold MainEntryBoth.ACEIL in RLO1'. split.
        + apply RS; unfold zlength in *; rewrite ?length_map; lia.
        + destruct SC1 as (_ & HL1 & _). unfold hull64, Shadow.KEND in HL1.
          apply RSS; rewrite !shad_div; unfold AsanEmbed.ASHOFF; div8_goal; lia. }
    split. { pose proof (stage2_word_init V m HM) as S2W. rewrite USP3 in S2W. exact S2W. }
    exact (astg_init V m HM).
  Qed.

  Hypothesis rng_fs_mono : forall L R R', fp_le R R' -> rng_fs L R -> rng_fs L R'.
  Hypothesis DRV_CI : forall iv, In iv drv_img_ranges -> In iv (aci AI).
  Hypothesis CI_WF : forall iv, In iv (aci AI) -> 0 <= fst iv.
  Hypothesis DMALLOC : dmalloc_stmt AI.
  Hypothesis DFREE : dfree_stmt AI.
  Hypothesis DFREEN : dfree_null_stmt AI.
  Hypothesis FUZZ : fuzz_oneA_stmt AI rng_fs.
  Hypothesis HSTRN : strnlen_a_stmt.

  Theorem adrv_closed : adrv_stmt A0.
  Proof using rc AI rng_fs A0 A0I AHEAP_INIT ARESV_INIT RNGFS_INIT rng_fs_mono DRV_CI CI_WF DMALLOC DFREE DFREEN FUZZ
    HSTRN. ltac2:(PinC.pin_clear [@rc; @AI; @rng_fs; @A0; @A0I; @AHEAP_INIT; @ARESV_INIT; @RNGFS_INIT; @rng_fs_mono;
    @DRV_CI; @CI_WF; @DMALLOC; @DFREE; @DFREEN; @FUZZ; @HSTRN]).
    exact (adrv_of_walks AI rng_fs rng_fs_mono DRV_CI CI_WF DMALLOC DFREE DFREEN (ashenv_law_holds AI) FUZZ HSTRN A0 apat_main_extract).
  Qed.
End Handoff.

End CANSEC1.
End PBD_handoff.
