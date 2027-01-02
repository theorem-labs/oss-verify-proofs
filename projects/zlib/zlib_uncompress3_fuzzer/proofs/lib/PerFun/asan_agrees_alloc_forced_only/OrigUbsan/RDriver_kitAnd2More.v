(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: moved to the UBSan build's addresses (numbers by the address map between the plain
   and UBSan builds, then by symbol; module paths Plain -> PlainUT, the image binding PlainU0/PImg, the image's names
   Src_zlib_checksum_fuzzer_repro -> Tgt_checksum_fuzzer_ubsan), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RDriver_kit.v (lines 1-321), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 20 section
   lemmas. Addresses of this build written as names of its symbol module, Symbols.Ubsan, with offsets. *)
(* Modified by Theorem Labs, 2026-12: 2 Local redefinitions of tactics from Stdlib's Zify, so its
   proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: moved to the UBSan build's addresses (numbers by the address map between the plain
   and UBSan builds, then by symbol; module paths Plain -> PlainUT, the image binding PlainU0/PImg), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_malloc_core.v (lines 1-162), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 3 section lemmas; the
   Requires of RF_malloc_enf and RF_malloc_join removed, as other Requires of this file already load them (the Imports
   of RF_malloc_enf and RF_malloc_join kept). *)
(* Modified by Theorem Labs, 2026-12: its Require and Import lines load Link/W_Ubsan_0a.v, W_Ubsan_P9a.v and
   W_Ubsan_P9b.v in the place of the removed PlainUT files that they replace. *)
(* Modified by Theorem Labs, 2026-12: moved to the UBSan build's addresses (numbers by the address map between the plain
   and UBSan builds, then by symbol; module paths Plain -> PlainUT, the image binding PlainU0/PImg), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RASlot_M0.v (lines 1-155), at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run ZArithSel's hypothesis selection (Local
   redefinitions after its Requires); Proof using lines that clear unused section variables on 7 section lemmas.
   Addresses of this build written as names of its symbol module, Symbols.Ubsan. *)
(* Modified by Theorem Labs, 2026-12: its Require and Import lines load Link/W_Ubsan_0a.v in the place of the removed
   PlainUT files that it replaces. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/RDriver_kit.v, SHA-256
   97d1f10b643f60b65a2becc82077fa26d21f8ac62ca1d2b461ffc5bbf01a7bd4 and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/RF_malloc_core.v, SHA-256
   4fb05295661d2975491f17c90156af008cb4a4cf3c8483ce0bc8bc96e2727f78 and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainUT/RASlot_M0.v, SHA-256
   265899977659c0d9e314143fdda1710fc5b5399ea160a924f2de1ed1b0f2d886; 3 files joined in one, each a module with its old
   name; asan_agrees_alloc_forced_only/PlainUT/RDriver_kit.v for the UBSan program without the zlib patch: its image,
   the names and addresses of its functions and data; asan_agrees_alloc_forced_only/PlainUT/RF_malloc_core.v for the
   UBSan program without the zlib patch: its image, the names and addresses of its functions and data;
   asan_agrees_alloc_forced_only/PlainUT/RASlot_M0.v for the UBSan program without the zlib patch: its image, the names
   and addresses of its functions and data; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/OrigUbsan/RDriver_kitAnd2More_2.v,
   SHA-256 4fe92edee7a86662799e8554be757d3c2faaabf8f963146125f444cbda148a6d; 3 modules of that file joined in this one;
   lemmas, definitions and tactics that nothing uses left out; loads and names of other files brought up to date;
   comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/OrigUbsan/RDriver_kitAnd2More.v,
   SHA-256 8a101ceddad8827b9e97ee2d1af185334dd56b80ea16b0e82f9d4e8e593eb4a3; with the module paths and addresses of this
   target. *)
(* 3 modules, each named after the file that it was; other files name them RDriver_kitAnd2More.<module>: RDriver_kit,
   RF_malloc_core, RASlot_M0. *)
From Stdlib Require ZArith.ZArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation NArith.NArith.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.StackLayout LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Fpu Riscv.Sem Riscv.Instr
  Riscv.Decode Riscv.DecodeC.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac
  RegsEquivAnd2More
  MachineStepsAndNumberGoals SysStepAndMonadX ITree Nodes Decode Arr MemAnd3More InitMem WalkAndLiaTier0U.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  SFW1_lemmasAnd2More Startup_kit SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigUbsan Require
  F_syscallsAndStdioFiles StartupAndRF_mm_syscalls PImg RMallocRepAnd2More RF_ntf_EAnd4More Harness_iface
  RDriver_iface RMallocKit_A2And2More RF_am_KAnd2More UbsanHeapStateAndMalloc
  PrintfEntryAndCore_factsAndRMallocTree_facts RASlot_IAndU2Kit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc Require
  Malloc_ifaceAnd2More MallocTree F_malloc_free MallocFacts_BpresAnd13More ProgDeps Malloc_fp
  HeapMalloc_MallocJoinAndMallocEnf HeapMalloc_MallocSmallAndMallocCore MallocKit_A3AndF_malloc_entry MallocKit_AB
  MallocKit_B MallocKit_B3And4More HeapRepresentationAndInvariant HeapAllocSlot_SlotW0 ASlot_W9 ASlot_W18
  ASlot_IAnd4More ASlot_M0.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require RMallocTree_general
  driver_c_generalAnd3More
  RDriver_kit_general RDriver_kit_general2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim STree
  MallocAnd3More StdioAnd5More Prog MallocCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain Require RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Link Require W_OrigUbsan_0a W_OrigUbsan_P9b
  W_OrigUbsan_P9a.

Module RDriver_kit.
(* The text of asan_agrees_alloc_forced_only/PlainUT/RDriver_kitAnd2More.v (module RDriver_kit)
   for the UBSan program without the zlib patch: that program's image, names and addresses. *)
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Fpu LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac
  RegsEquivAnd2More.Image
  MachineStepsAndNumberGoals.ZBridge
  SysStepAndMonadX.SysStep ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode Arr MemAnd3More.FP
    InitMem.
Import SFW1_lemmasAnd2More.DrvAgree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.Startup_kit.
Import F_syscallsAndStdioFiles.F_syscalls F_syscallsAndStdioFiles.StdioFiles StartupAndRF_mm_syscalls.Startup.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigUbsan.PImg.
Import Malloc_ifaceAnd2More.MallocBlocks MallocTree Malloc_ifaceAnd2More.MallocHINV Malloc_ifaceAnd2More.Malloc_iface.
Import RMallocTree_general.RMallocTree.
Import driver_c_generalAnd3More.driver_c_general.driver_2.
Import RMallocRepAnd2More.RMallocRep RMallocRepAnd2More.RMallocTree RF_ntf_EAnd4More.RMalloc_iface
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigUbsan.Harness_iface
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigUbsan.RDriver_iface.
Import Prelim STree MallocAnd3More.Malloc StdioAnd5More.Monad StdioAnd5More.Stdio StdioAnd5More.Driver
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Prog.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Notation pph := PImg.p_phdrs.


Section CANSEC1. Context {rc : runConstT} {rl : runLaunchT}.
Lemma implM_of_enode : forall {A} (n : node) (pl : resp -> option A) (P : A -> machine_state -> Prop) (s : PState) ms,
  impl psegs (at_node psegs) (enode n pl) (epost P) ms ->
  implM psegs (msys n pl) s (fun a s' ms' => P a ms' /\ s' = s) ms.
Proof using . ltac2:(PinC.pin_clear [@NONE; @m]).
  intros A n pl P s ms H. unfold implM, msys, enode in *. cbn in *.
  eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
  intros rsp. specialize (Hk rsp). destruct (pl rsp) as [a|]; cbn in *; [|exact Hk].
  eapply evt_mono; [exact Hk|]. intros ms2 HQ. cbn. auto.
Qed.

Section Pieces.
  Variables (sp : word) (argv envp : list (list byte)) (uid hw : word) (draw : EntryDraw) (m : mem).
  Notation usp := (bv_unsigned sp).
  Hypothesis IMG : bytes_at psegs m usp (pimg sp argv envp uid hw draw).
  Hypothesis ROK : launch_ok RL_la sp RL_top argv envp RL_execfn.

  Lemma stack_pieces :
    bytes_at psegs m usp (le8 (Z_to_bv 64 (argc argv))) /\
    bytes_at psegs m (usp + 8) (u64s (argv_ptrs RL_top argv envp RL_execfn ++ [Z_to_bv 64 0])) /\
    bytes_at psegs m (auxv_addr sp argv envp)
      (u64s (Startup_B.pauxv RL_la hw pentry uid RL_gid (Z_to_bv 64 (rnd_addr (la_rseq RL_la) sp argv envp))
                             (Z_to_bv 64 (xfn_base RL_top argv envp RL_execfn)))) /\
    bytes_at psegs m (rnd_addr (la_rseq RL_la) sp argv envp) (rnd_bytes draw).
  Proof using rl sp argv envp uid hw draw m IMG ROK. ltac2:(PinC.pin_clear [@rl; @sp; @argv; @envp; @uid; @hw; @draw;
    @m; @IMG; @ROK; @NONE]).
    destruct ROK as (G & _).
    destruct (img_pieces psegs RL_la pph pentry sp RL_top argv envp RL_execfn uid RL_gid hw draw m IMG G)
      as (B0 & B1 & _ & B3 & B4 & _).
    rewrite (Startup_B.pauxv_auxv_words RL_la pentry sp RL_top argv envp RL_execfn uid RL_gid hw) in B3.
    exact (conj B0 (conj B1 (conj B3 B4))).
  Qed.

End Pieces.

(* Where the strings and the block's end sit relative to [sp]. *)
Section Geom.
  Variables (sp : word) (argv envp : list (list byte)) (uid hw : word) (draw : EntryDraw).
  Notation usp := (bv_unsigned sp).
  Hypothesis ROK : launch_ok RL_la sp RL_top argv envp RL_execfn.

  Lemma str_base_lo : usp + 8 * (argc argv + envc envp) + 184 <= str_base RL_top argv envp RL_execfn.
  Proof using rl sp argv envp ROK. ltac2:(PinC.pin_clear [@rl; @sp; @argv; @envp; @ROK; @NONE; @m]).
    destruct ROK as (G & _). pose proof (str_base_ge _ _ _ _ _ _ G) as SB.
    pose proof (head_len_ge (la_rseq RL_la) argv envp) as HL.
    assert (ASZ : (160 <= auxv_size (la_rseq RL_la))%nat) by (unfold auxv_size, auxv_count; destruct (la_rseq RL_la);
      lia).
    lia.
  Qed.

  Lemma pimg_end : usp + Z.of_nat (length (pimg sp argv envp uid hw draw)) = bv_unsigned RL_top
                   /\ bv_unsigned RL_top <= 0x800000000000.
  Proof using rl sp argv envp uid hw draw ROK. ltac2:(PinC.pin_clear [@rl; @sp; @argv; @envp; @uid; @hw; @draw; @ROK;
    @NONE; @m]).
    destruct ROK as (G & TW). unfold sp_window_hi in TW.
    pose proof (img_length RL_la pph pentry sp RL_top argv envp RL_execfn uid RL_gid hw draw G) as L.
    unfold pimg. split; lia.
  Qed.
End Geom.


End CANSEC1.
Ltac pimg_chunk0 NONE m A cs H :=
  let bs := eval vm_compute in (cells_bytes cs) in
  assert (H : rw_cells psegs m A cs);
  [ apply (InitMem.rw_cells_recast psegs m A [CB (length bs) bs] cs);
    [ apply (InitMem.rw_cells_image0 psegs m A bs);
      [ intros a Ha; cbn [length] in Ha; apply NONE; [lia| cbn [outside pcrt_written]; lia] | vm_compute; reflexivity |
        lia | cbn [length]; lia ]
    | cbn; repeat split; exact I | vm_compute; reflexivity | reflexivity ]
  | ].

Import RDriver_kit_general.RDriver_kit RDriver_kit_general2.RDriver_kit.
Section CANSEC2. Context {rc : runConstT} {rl : runLaunchT}.
Section InitFacts.
  Variables (sp0 : word) (argv envp : list (list byte)) (uid hw : word) (draw : EntryDraw) (m : mem).
  Notation usp0 := (bv_unsigned sp0).
  Hypothesis NONE : forall a : word, (0x22000 <= bv_unsigned a < Symbols.OrigUbsan.Seg.top)%Z -> outside (pcrt_written)
    (bv_unsigned a) -> m a = None.
  Hypothesis LIBC1 : rw_cells psegs m Symbols.OrigUbsan.s___libc [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0);
    C1
    (Z_to_bv 8 0); C4 (Z_to_bv 64 0)].
  Hypothesis LIBC2 : rw_cells psegs m Symbols.OrigUbsan.s___libc_p8 [C8 (Z_to_bv 64 (auxv_addr sp0 argv envp)); C8
    (Z_to_bv
    64 0); C8 (Z_to_bv 64 224); C8 (Z_to_bv 64 8); C8 (Z_to_bv 64 0);
                                     C8 (Z_to_bv 64 4096); CB 48 (repeat (Z_to_bv 8 0) 48)].
  Hypothesis GOTG : rw_cells psegs m 0x22f88 [C8 (Z_to_bv 64 Symbols.OrigUbsan.s___stack_chk_guard)].
  Hypothesis GUARD : rw_cells psegs m Symbols.OrigUbsan.s___stack_chk_guard [C8 CAN].
  Hypothesis MI : mem_inv psegs m.
  Hypothesis IMG : bytes_at psegs m usp0 (pimg sp0 argv envp uid hw draw).
  Hypothesis SPLO : sp_window_lo <= usp0.
  Hypothesis HSEC : SECRET = InitMem.draw_secret draw.
  Hypothesis HATOP : ATOP = usp0 - 8388608.
  Hypothesis ROK : launch_ok RL_la sp0 RL_top argv envp RL_execfn.

  Lemma heap_init : RHEAP (ps_init (reservedZ psegs) ATOP) [] m /\ rw_cells psegs m RAUXV_CELL [C8 (Z_to_bv 64
    (auxv_addr sp0 argv envp))].
  Proof using rc sp0 argv envp m NONE LIBC1 LIBC2 GOTG GUARD MI. ltac2:(PinC.pin_clear [@rc; @sp0; @argv; @envp; @m;
    @NONE; @LIBC1; @LIBC2; @GOTG; @GUARD; @MI]).
    apply RMallocKit_A2And2More.RMalloc_ifaceP.RHEAP_init_proof; [| exact LIBC1| exact LIBC2| exact GOTG| exact GUARD|
      exact MI].
    intros a Ha. apply NONE; [lia|]. unfold pcrt_written. cbn. lia.
  Qed.

  Lemma rauxv_ok_init : rauxv_ok m usp0.
  Proof using rc rl sp0 argv envp uid hw draw m NONE LIBC1 LIBC2 GOTG GUARD MI IMG HSEC HATOP ROK. ltac2:(PinC.pin_clear
    [@rc; @rl; @sp0; @argv; @envp; @uid; @hw; @draw; @m; @NONE; @LIBC1; @LIBC2; @GOTG; @GUARD; @MI; @IMG; @HSEC; @HATOP;
    @ROK]).
    destruct (stack_pieces sp0 argv envp uid hw draw m IMG ROK) as (_ & _ & AUXW & RND).
    destruct (pimg_end sp0 argv envp uid hw draw ROK) as [PE TW].
    pose proof (str_base_lo sp0 argv envp ROK) as SBL.
    destruct ROK as (G & _). pose proof (str_base_ge _ _ _ _ _ _ G) as SB.
    pose proof (head_len_eq (la_rseq RL_la) argv envp) as HL. pose proof (lsb_eq argv envp RL_execfn) as LE.
    pose proof (total_arg_bytes_nonneg argv). pose proof (total_arg_bytes_nonneg envp).
    pose proof (bv_unsigned_in_range 64 sp0) as RS0. unfold bv_modulus in RS0. cbn in RS0.
    atop_facts.
    set (VS := map bv_unsigned
                 [la_sysinfo_ehdr RL_la; cw_l1i_size (la_cache RL_la); cw_l1i_geom (la_cache RL_la);
                  cw_l1d_size (la_cache RL_la); cw_l1d_geom (la_cache RL_la); cw_l2_size (la_cache RL_la);
                  cw_l2_geom (la_cache RL_la); cw_l3_size (la_cache RL_la); cw_l3_geom (la_cache RL_la);
                  la_minsigstksz RL_la; hw; Z_to_bv 64 4096; Z_to_bv 64 100; Z_to_bv 64 0x10040;
                  Z_to_bv 64 56; Z_to_bv 64 10; Z_to_bv 64 0; Z_to_bv 64 0; pentry; uid; uid; RL_gid; RL_gid;
                  Z_to_bv 64 0; Z_to_bv 64 (xfn_base RL_top argv envp RL_execfn)]).
    assert (LR : Z.of_nat (length (rauxv_list VS (la_rseq RL_la) (rnd_addr (la_rseq RL_la) sp0 argv envp)))
                 = 2 * Z.of_nat (auxv_count (la_rseq RL_la))).
    { unfold rauxv_list, auxv_count. rewrite length_map. destruct (la_rseq RL_la); reflexivity. }
    exists (auxv_addr sp0 argv envp), VS, (la_rseq RL_la), (rnd_addr (la_rseq RL_la) sp0 argv envp).
    split; [apply (proj2 heap_init)|].
    split.
    { replace (rauxv_list VS (la_rseq RL_la) (rnd_addr (la_rseq RL_la) sp0 argv envp))
        with (Startup_B.pauxv RL_la hw pentry uid RL_gid (Z_to_bv 64 (rnd_addr (la_rseq RL_la) sp0 argv envp))
                              (Z_to_bv 64 (xfn_base RL_top argv envp RL_execfn))); [exact AUXW|].
      subst VS. unfold rauxv_list, Startup_B.pauxv, wz.
      destruct (la_rseq RL_la); cbn [map nth app]; rewrite !Z_to_bv_bv_unsigned; reflexivity. }
    split.
    { rewrite rnd_bytes_split in RND. apply bytes_at_app in RND. destruct RND as [_ R]. rewrite length_le8 in R.
      rewrite HSEC. unfold wz. exact R. }
    rewrite LR. unfold auxv_addr, rnd_addr, str_base, argc, envc in *.
    repeat split; lia.
  Qed.

  Lemma stage_scanN : zscanN TgtO_zlib_uncompress3_fuzzer_ubsan_seg_bytes_003 64 (Z.to_N (PREAD_STAGE - 0x23000)) 65536
    =
    true.
  Proof using . ltac2:(PinC.pin_clear [@NONE; @m]). vm_cast_no_check (@eq_refl bool true). Qed.
  Lemma stage_chunk_bytes : Z.to_N (Uint63.to_Z (PrimString.length TgtO_zlib_uncompress3_fuzzer_ubsan_seg_bytes_003) /
    2) = 0x72000%N.
  Proof using . ltac2:(PinC.pin_clear [@NONE; @m]). vm_compute. reflexivity. Qed.
  Lemma stage_rw_bytes : forall n A, PREAD_STAGE <= A -> A + Z.of_nat n <= PREAD_STAGE + 65536 ->
    InitMem.rw_bytes_b psegs A (repeat (Z_to_bv 8 0) n) = true.
  Proof using . ltac2:(PinC.pin_clear [@NONE; @m]).
    clear. induction n as [|n IH]; intros A HA HB; [reflexivity|].
    cbn [repeat InitMem.rw_bytes_b]. unfold PREAD_STAGE in HA, HB.
    assert (SB : segment_byte_at (seg_bytes TgtO_zlib_uncompress3_fuzzer_ubsan_segment_003) (Z.to_N (A - 0x23000)) =
      Some (Z_to_bv 8 0)).
    { cbn [seg_bytes TgtO_zlib_uncompress3_fuzzer_ubsan_segment_003 segment_byte_at]. rewrite stage_chunk_bytes.
      replace (Z.to_N (A - 0x23000) <? 0x72000)%N with true by (symmetry; apply N.ltb_lt; lia).
      replace (Z.to_N (A - 0x23000)) with (Z.to_N (PREAD_STAGE - 0x23000) + Z.to_N (A - PREAD_STAGE))%N by (unfold
        PREAD_STAGE; lia).
      apply (zscanN_sound _ 64 _ 65536%N stage_scanN). unfold PREAD_STAGE. lia. }
    assert (FS : find_segment psegs (bv_unsigned (wa A)) 1 = Some TgtO_zlib_uncompress3_fuzzer_ubsan_segment_003).
    { rewrite wa_unsigned by lia. rewrite p_find_segment_1 by lia.
      destruct (Z.leb_spec0 0x10000 A); destruct (Z.leb_spec0 (A + 1) 0x14000); cbn [andb]; try lia.
      destruct (Z.leb_spec0 0x14000 A); destruct (Z.leb_spec0 (A + 1) 0x22000); cbn [andb]; try lia.
      destruct (Z.leb_spec0 0x22000 A); destruct (Z.leb_spec0 (A + 1) 0x23000); cbn [andb]; try lia.
      destruct (Z.leb_spec0 0x23000 A); destruct (Z.leb_spec0 (A + 1) Symbols.OrigUbsan.Seg.top); cbn [andb]; try lia.
        reflexivity. }
    unfold seg_rom, memory_read, wview. change (Z.of_N 1) with 1. rewrite FS.
    replace (seg_readable TgtO_zlib_uncompress3_fuzzer_ubsan_segment_003) with true by (vm_compute; reflexivity).
    replace (seg_writable TgtO_zlib_uncompress3_fuzzer_ubsan_segment_003) with true by (vm_compute; reflexivity).
    replace (Z.of_N (seg_base TgtO_zlib_uncompress3_fuzzer_ubsan_segment_003)) with 0x23000 by (vm_compute;
      reflexivity).
    rewrite wa_unsigned by lia. change (N.to_nat 1) with 1%nat. cbn [segment_read_bytes]. rewrite SB.
    rewrite IH by (unfold PREAD_STAGE; lia). reflexivity.
  Qed.
  Lemma stage_init : STG m.
  Proof using rc m NONE. ltac2:(PinC.pin_clear [@rc; @m; @NONE]).
    exists (repeat (Z_to_bv 8 0) PSTAGE_LEN). unfold PREAD_STAGE.
    assert (E : PSTAGE_LEN = Z.to_nat 65536) by (apply Nat2Z.inj; rewrite PSTAGE_LEN_Z, Z2Nat.id by lia; reflexivity).
    rewrite E. replace (Z.to_nat 65536) with (length (repeat (Z_to_bv 8 0) (Z.to_nat 65536))) at 1 by (rewrite
      repeat_length; reflexivity).
    apply (InitMem.rw_cells_image0 psegs m).
    - intros a Ha. rewrite repeat_length, Z2Nat.id in Ha by lia. apply NONE; [lia| cbn [outside pcrt_written]; lia].
    - apply stage_rw_bytes; [unfold PREAD_STAGE; lia | unfold PREAD_STAGE; rewrite Z2Nat.id by lia; lia].
    - lia.
    - rewrite repeat_length, Z2Nat.id by lia. lia.
  Qed.

  Lemma trun_cells0_init : trun_cells0 m.
  Proof using rc m NONE. ltac2:(PinC.pin_clear [@rc; @m; @NONE]).
    unfold trun_cells0, PINIT_FLAG, PGOT_FUZZ_INIT, PFUZZ_INIT, wz.
    pimg_chunk0 NONE m constr:(Symbols.OrigUbsan.s_target_run_initialized) [C1 (Z_to_bv 8 0); CB 3 (repeat (Z_to_bv 8 0)
      3);
      C1 (Z_to_bv 8 0)] H1.
    pimg_chunk0 NONE m 0x22f50 [C8 (Z_to_bv 64 0)] H2.
    split; [exact H1|]. split; [exact H2|].
    apply atx_cells0_init. intros a Ha. unfold atx_addr, PATX, PATX_N, PAEF_INCB in Ha. apply NONE; [lia| unfold
      pcrt_written; cbn; lia].
  Qed.

  Lemma dso_cell_init : rw_cells psegs m Symbols.OrigUbsan.s___dso_handle [C8 (Z_to_bv 64
    Symbols.OrigUbsan.s___dso_handle)].
  Proof using rc m NONE. ltac2:(PinC.pin_clear [@rc; @m; @NONE]). pimg_chunk0 NONE m
    constr:(Symbols.OrigUbsan.s___dso_handle) [C8 (Z_to_bv 64 Symbols.OrigUbsan.s___dso_handle)]
    H. exact H. Qed.

  Lemma stderr_file0_init : stderr_file0 m.
  Proof using rc m NONE. ltac2:(PinC.pin_clear [@rc; @m; @NONE]).
    unfold stderr_file0, file_cells, wz.
    pimg_chunk0 NONE m constr:(Symbols.OrigUbsan.Sec.s_data_p28) (file_cells (Z_to_bv 64 5) 0 0 0
      Symbols.OrigUbsan.s___stdio_write Symbols.OrigUbsan.Sec.s_bss_p70818 0 2 (Z_to_bv 64 0) 0xffffffff (repeat
        (Z_to_bv 8 0)
      80)) H.
    unfold file_cells in H. exact H.
  Qed.
End InitFacts.


Lemma le4_of_bytes : forall b0 b1 b2 b3 : byte, exists w : word, le4 w = [b0; b1; b2; b3].
Proof using . ltac2:(PinC.pin_clear [@NONE; @m]).
  intros b0 b1 b2 b3.
  pose proof (bv_unsigned_in_range 8 b0) as R0. pose proof (bv_unsigned_in_range 8 b1) as R1.
  pose proof (bv_unsigned_in_range 8 b2) as R2. pose proof (bv_unsigned_in_range 8 b3) as R3.
  unfold bv_modulus in R0, R1, R2, R3. cbn in R0, R1, R2, R3.
  set (v := bv_unsigned b0 + 2^8 * bv_unsigned b1 + 2^16 * bv_unsigned b2 + 2^24 * bv_unsigned b3).
  exists (Z_to_bv 64 v). unfold le4. rewrite Z_to_bv_unsigned.
  assert (HV : 0 <= v < 2^32) by (subst v; lia).
  replace (bv_wrap 64 v) with v by (unfold bv_wrap, bv_modulus; rewrite Z.mod_small; [reflexivity|]; cbn; lia).
  cbn [Z_to_le_bytes]. rewrite !Z.shiftr_shiftr by lia. cbn [Z.add].
  rewrite !Z.shiftr_div_pow2 by lia.
  assert (E0 : Z_to_bv 8 v = b0).
  { apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.pow_pos Pos.mul Z.of_N]. subst v.
    Z.div_mod_to_equations. nia. }
  assert (E1 : Z_to_bv 8 (v / 2^8) = b1).
  { apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.pow_pos Pos.mul Z.of_N]. subst v.
    Z.div_mod_to_equations. nia. }
  assert (E2 : Z_to_bv 8 (v / 2^16) = b2).
  { apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.pow_pos Pos.mul Z.of_N]. subst v.
    Z.div_mod_to_equations. nia. }
  assert (E3 : Z_to_bv 8 (v / 2^24) = b3).
  { apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn [Z.pow_pos Pos.mul Z.of_N]. subst v.
    Z.div_mod_to_equations. nia. }
  rewrite E0, E1, E2, E3. reflexivity.
Qed.

Lemma libc_head_byte : forall (m : mem) (a : Z), Symbols.OrigUbsan.s___libc <= a < Symbols.OrigUbsan.s___libc_p8 ->
  exists b : byte, mrd psegs m (wa a) = Some b /\ wview psegs m (wa a) <> None.
Proof using . ltac2:(PinC.pin_clear [@m; @IMG; @NONE]).
  intros m a Ha.
  assert (IMG : exists b0, seg_rom psegs (wa a) = Some b0 /\ wview psegs (fun _ => None) (wa a) <> None).
  { assert (E : a = Symbols.OrigUbsan.s___libc \/ a = Symbols.OrigUbsan.s___libc_p1 \/ a = Symbols.OrigUbsan.s___libc_p2
    \/ a =
    Symbols.OrigUbsan.s___libc_p3 \/ a = Symbols.OrigUbsan.s___libc_p4 \/ a = Symbols.OrigUbsan.s___libc_p5 \/ a =
    Symbols.OrigUbsan.s___libc_p6 \/ a = Symbols.OrigUbsan.s___libc_p7) by lia.
    destruct E as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; (eexists; split; [vm_compute; reflexivity| vm_compute;
      discriminate]). }
  destruct IMG as (b0 & SR & WV).
  destruct (m (wa a)) as [b|] eqn:E.
  - exists b. split; [unfold mrd; rewrite E; reflexivity|]. unfold wview. rewrite E. discriminate.
  - exists b0. split; [unfold mrd; rewrite E; exact SR|]. unfold wview in *. rewrite E. exact WV.
Qed.

Lemma RHEAP_libc_head : forall s LB m, RHEAP s LB m ->
  exists (cdt thr sec : byte) (tm1 : word),
    rw_cells psegs m Symbols.OrigUbsan.s___libc [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1].
Proof using rc. ltac2:(PinC.pin_clear [@rc; @m; @NONE]).
  intros s LB m (st & LB0 & _ & _ & MREP & _).
  destruct MREP as (_ & _ & (_ & NL & _) & _).
  destruct (libc_head_byte m Symbols.OrigUbsan.s___libc ltac:(lia)) as (b0 & R0 & W0).
  destruct (libc_head_byte m Symbols.OrigUbsan.s___libc_p1 ltac:(lia)) as (b1 & R1 & W1).
  destruct (libc_head_byte m Symbols.OrigUbsan.s___libc_p2 ltac:(lia)) as (b2 & R2 & W2).
  destruct (libc_head_byte m Symbols.OrigUbsan.s___libc_p4 ltac:(lia)) as (b4 & R4 & W4).
  destruct (libc_head_byte m Symbols.OrigUbsan.s___libc_p5 ltac:(lia)) as (b5 & R5 & W5).
  destruct (libc_head_byte m Symbols.OrigUbsan.s___libc_p6 ltac:(lia)) as (b6 & R6 & W6).
  destruct (libc_head_byte m Symbols.OrigUbsan.s___libc_p7 ltac:(lia)) as (b7 & R7 & W7).
  destruct (le4_of_bytes b4 b5 b6 b7) as [tm1 Htm].
  destruct NL as [[_ NLB] NLW]. unfold RNEED_LOCKS in NLB, NLW.
  pose proof (proj2 (proj2 NLB) 0%nat ltac:(cbn; lia)) as R3. cbn [cells_bytes cbytes app nth_error b8 MallocRep.b8] in
    R3.
  pose proof (proj2 (proj2 NLW) 0 ltac:(cbn; lia)) as W3.
  exists b0, b1, b2, tm1. split; [split|].
  - cbn. repeat split; exact I.
  - cbn [cells_bytes cbytes app]. rewrite Htm. cbn [app]. split; [lia|]. split; [cbn; lia|].
    intros i Hi. cbn [length] in Hi.
    destruct i as [|[|[|[|[|[|[|[|i]]]]]]]]; cbn [nth_error Z.of_nat Pos.of_succ_nat Pos.succ]; try lia.
    + exact R0. + exact R1. + exact R2.
    + replace (Symbols.OrigUbsan.s___libc + 3) with (Symbols.OrigUbsan.s___libc_p3 + Z.of_nat 0) by lia. exact R3.
    + exact R4. + exact R5. + exact R6. + exact R7.
  - cbn [cells_size csize Nat.add]. split; [lia|]. split; [lia|].
    intros i Hi.
    assert (E : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7) by lia.
    destruct E as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; cbn [Z.add].
    + exact W0. + exact W1. + exact W2.
    + replace (Symbols.OrigUbsan.s___libc + 3) with (Symbols.OrigUbsan.s___libc_p3 + 0) by lia. exact W3.
    + exact W4. + exact W5. + exact W6. + exact W7.
Qed.

Lemma RHEAP_ssp : forall s LB m, RHEAP s LB m -> ssp_cells m CAN.
Proof using rc. ltac2:(PinC.pin_clear [@rc; @m; @NONE]).
  intros s LB m (st & LB0 & _ & _ & MREP & _). destruct MREP as (_ & _ & (_ & _ & _ & G1 & G2) & _).
  unfold ssp_cells, got_ssp, ssp_guard. unfold RGOT_SSP, RSSP_GUARD in G1, G2. split; [exact G1| exact G2].
Qed.
End CANSEC2.
End RDriver_kit.

Module RF_malloc_core.
(* The text of asan_agrees_alloc_forced_only/PlainUT/RDriver_kitAnd2More.v (module RF_malloc_core)
   for the UBSan program without the zlib patch: that program's image, names and addresses. *)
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
  SysStepAndMonadX.SysStep WalkAndLiaTier0U.Walk ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode Arr.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.SFModel.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigUbsan.PImg.
Import F_malloc_free MallocFacts_BpresAnd13More.F_malloc_fast MallocFacts_BpresAnd13More.F_malloc_enframe MallocTree
  MallocFacts_BpresAnd13More.MallocFacts_A MallocFacts_BpresAnd13More.MallocKit_A Malloc_ifaceAnd2More.MallocBlocks.
Import STree MallocAnd3More.Malloc MallocCtrl StdioAnd5More.Monad.
Import ProgDeps.
Import Malloc_fp HeapMalloc_MallocJoinAndMallocEnf.F_malloc_enf HeapMalloc_MallocJoinAndMallocEnf.F_malloc_join
  HeapMalloc_MallocSmallAndMallocCore.F_malloc_small MallocKit_A3AndF_malloc_entry.F_malloc_entry.
Import RMallocRepAnd2More.RMallocRep
  PrintfEntryAndCore_factsAndRMallocTree_facts.RMallocTree_facts2.RMallocTree
  RMallocRepAnd2More.RMallocTree
  W_OrigUbsan_0a.RF_get_meta
  RMallocRepAnd2More.RMallocKit_B
  RF_am_KAnd2More.RMallocKit_B2
  UbsanHeapStateAndMalloc.RMallocKit_A
  driver_c_generalAnd3More.Malloc_fp_general.Malloc_fp UbsanHeapStateAndMalloc.RMalloc_fp
  W_OrigUbsan_P9b.RF_malloc_enf
  RMallocKit_A2And2More.RAllocSlot_iface
  W_OrigUbsan_P9b.RF_malloc_entry
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigUbsan.RF_malloc_join
  W_OrigUbsan_P9a.RF_malloc_small.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Unset Keyed Unification.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Notation RAREACH := (AREACH_from ref_reserved).

Section CANSEC1. Context {rc : runConstT}.
Definition rcoreQ (o m0 : mem) (st : mstate) (s : PState)
    (ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v s4v : word) (F : bvmap 5 word) (fc : bv 32) (n lo : Z)
    (res : mstate * option (aptr * Z)) (s' : PState) (ms' : machine_state) : Prop :=
  match res with
  | (st2, Some (g, idx)) =>
    exists (b : aptr) (r : region) (m1 : mem) (errv : word) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 t3 t4 t5 t6 ra' :
      word),
      ms' = MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 RMLOCK)
                   a0 a1 a2 a3 a4 a5 a6 a7 (pw st2 (Some g)) (wz idx) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 0x1b458) fc None m1 (seg_rom psegs)
      /\ rmrep st2 m1 /\ ticks_ok st2 /\ unk_agree st2 o m1 /\ mem_inv psegs m1
      /\ stk psegs m1 lo (bv_unsigned sp + -48)
      /\ rw_cells psegs m1 (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 ra]
      /\ rw_cells psegs m1 (errno_addr tp) [C4 errv] /\ rauxv_ok m1 (bv_unsigned sp)
      /\ rpres_except (rmalloc_fp st st2 lo (bv_unsigned sp)) m0 m1
      /\ (forall a, r_base r + snd b + 16 + get_stride (get_meta_rec st2 g) * idx - 4 <= a
                   < r_base r + snd b + 16 + get_stride (get_meta_rec st2 g) * idx + get_stride (get_meta_rec st2 g) - 4
                     ->
            rmalloc_fp st st2 lo (bv_unsigned sp) a)
      /\ 0 <= c_mmap_counter (ctx st2) < 2^32
      /\ slot_ok st2 g b r idx n
      /\ (expo_cond st n -> rdv pans_mem o st2 (fst b, snd b + (16 + get_stride (get_meta_rec st2 g) * idx) + -3) = 0)
      /\ mrel st st2 /\ brk_link_ps st2 s' /\ ps_m s' = ps_m s /\ ps_fa s' = ps_fa s /\ ps_so s' = ps_so s
  | (st2, None) =>
    exists (m1 : mem) (errv : word) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0v s1v (wz 0) a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
        t6)
              F (ret_pc ra) fc None m1 (seg_rom psegs)
      /\ rmrep st2 m1 /\ ticks_ok st2 /\ mem_inv psegs m1 /\ stk psegs m1 lo (bv_unsigned sp)
      /\ rw_cells psegs m1 (errno_addr tp) [C4 errv] /\ rauxv_ok m1 (bv_unsigned sp)
      /\ rpres_except (rmalloc_fp st st2 lo (bv_unsigned sp)) m0 m1
      /\ mrel st st2 /\ brk_link_ps st2 s' /\ ps_m s' = ps_m s /\ ps_fa s' = ps_fa s /\ ps_so s' = ps_so s
  end.

Lemma renf_hyp_ret o m0 st s ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v s4v F fc n lo :
  renf_hyp (fun st1 r => ret (st1, r)) o m0 st s (rcoreQ o m0 st s ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v
    s4v F fc n lo)
           ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v s4v F fc n lo.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros st2 g b r idx m1 s' errv t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 t3 t4 t5 t6 ra'; intros.
  apply rimplT_ret. apply evt_done. cbn [rcoreQ].
  exists b, r, m1, errv. do 17 eexists. split; [reflexivity|]. repeat match goal with |- _ /\ _ => split; [assumption|]
    end. assumption.
Qed.

Lemma rfail_hyp_ret o m0 st s ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v s4v F fc n lo :
  rfail_hyp (fun st1 r => ret (st1, r)) o m0 st s (rcoreQ o m0 st s ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v
    s4v F fc n lo)
            ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v s4v F fc lo.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros st2 m1 s' errv t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6; intros.
  apply rimplT_ret. apply evt_done. cbn [rcoreQ].
  exists m1, errv. do 14 eexists. split; [reflexivity|]. repeat match goal with |- _ /\ _ => split; [assumption|] end.
    assumption.
Qed.

Definition rbig_stmt : Prop :=
  forall (o m0 : mem) (st : mstate) (LB : list block) (s : PState)
         (ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v s4v : word) (F : bvmap 5 word) (fc : bv 32) (n lo : Z) (t :
           N)
         (m1 : mem) (errv : word) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2r s3r s4r t3 t4 t5 t6 ra' : word),
  let st1 := set_tick t st in
  RAREACH st LB -> RMFACTS st LB -> rmrep st m0 -> tp = Z_to_bv 64 RATP ->
  ATOP <= lo -> lo <= bv_unsigned sp - 48 - RAM_STACK -> MMAP_THRESHOLD <= n < 2^32 -> brk_link_ps st s ->
  rmrep st1 m1 -> ticks_ok st1 -> unk_agree st1 o m1 -> mem_inv psegs m1 ->
  stk psegs m1 lo (bv_unsigned sp + -48) ->
  rw_cells psegs m1 (bv_unsigned sp + -48) [C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 ra] ->
  rw_cells psegs m1 (errno_addr tp) [C4 errv] -> rauxv_ok m1 (bv_unsigned sp) ->
  rpres_except (rmalloc_fp st st1 lo (bv_unsigned sp)) m0 m1 ->
  rimplT o (malloc_core full_lay st1 n) s (rcoreQ o m0 st s ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0v s1v s2v s3v s4v F fc
    n lo)
        (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 n) (Z_to_bv 64 RMLOCK) (Z_to_bv 64
          131052) a1 a2 a3 a4 a5 a6 a7
                 s2r s3r s4r s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 0x1b1a8) fc None m1 (seg_rom psegs)).

Section CORE.
Variables (as_pre : mstate -> mstate -> Z -> Z -> nat -> Prop) (as_inv : mstate -> mstate -> mstate -> Z -> Z -> Prop).
Hypothesis RAS : ralloc_slot_stmt as_pre as_inv.
Hypothesis AS_PRE : forall st LB t sc n, RAREACH st LB -> RMFACTS st LB -> (s_tick st < t)%N -> 0 <= sc < 48 -> 0 <= n <
  2^32 ->
  n + 4 <= 16 * size_class sc -> as_pre st (set_tick t st) sc n FUEL.
Hypothesis RBIG : rbig_stmt.

Lemma rmalloc_core_implT :
  forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F :
    bvmap 5 word) (fc : bv 32)
         (m : mem) (st : mstate) (LB : list block) (s : PState) (n lo : Z) (errv : word) (t : N),
  RAREACH st LB -> RMFACTS st LB -> rmrep st m -> brk_link_ps st s ->
  rauxv_ok m (bv_unsigned sp) ->
  stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 8192 ->
  rw_cells psegs m (errno_addr tp) [C4 errv] -> mem_inv psegs m ->
  tp = Z_to_bv 64 RATP ->
  a0 = Z_to_bv 64 n -> 0 <= n < 2^32 -> (s_tick st < t)%N ->
  rimplT m (malloc_core full_lay (set_tick t st) n) s
        (rcoreQ m m st s ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0 s1 s2 s3 s4 F fc n lo)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 rmalloc_entry) fc None m (seg_rom psegs)).
Proof using rc as_pre as_inv RAS AS_PRE RBIG. ltac2:(PinC.pin_clear [@rc; @as_pre; @as_inv; @RAS; @AS_PRE; @RBIG]).
  intros until t. intros AR MF MR BL AUX ST CLO LO ERR MI TP HA N TT.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. change (bv_modulus 64) with (2^64) in SPR.
  pose proof (RAS_STACK_ge 0) as ASG.
  assert (RB0 : forall rid r1, (s_regions st) !! rid = Some r1 -> 0 <= r_base r1 /\ r_base r1 + round_up_pg (r_len r1)
    <= ATOP).
  { intros rid r1 H1. pose proof (rregion_facts st m rid r1 MR H1) as (X1 & _ & X2 & _). atop_facts. lia. }
  pose proof MR as (WF0 & CX0 & GL0 & _). destruct GL0 as (_ & NL & _).
  assert (PREP : forall m1, munch [(bv_unsigned sp - 48, bv_unsigned sp)]%Z m m1 -> wmono psegs m m1 ->
            rmrep (set_tick t st) m1 /\ ticks_ok (set_tick t st) /\ unk_agree (set_tick t st) m m1
            /\ rw_cells psegs m1 (errno_addr tp) [C4 errv] /\ rauxv_ok m1 (bv_unsigned sp)
            /\ rpres_except (rmalloc_fp st (set_tick t st) lo (bv_unsigned sp)) m m1).
  { intros m1 MU WM. atop_facts.
    split. { apply rmrep_set_tick. eapply rmrep_transport_high; [exact MR| exact MU| exact WM| intros lo' hi' [E|[]];
      inversion E; atop_facts; lia]. }
    split. { apply ticks_ok_set_tick; [lia|]. exact (mf_ticks _ _ MF). }
    split. { eapply unk_agree_munch; [| exact MU| |].
             - eapply unk_agree_ext; [apply unk_agree_refl| reflexivity| intros; reflexivity| reflexivity].
             - intros rid r1 H1 K1. pose proof (RB0 rid r1 H1). cbn. lia.
             - intros rid r1 H1. pose proof (RB0 rid r1 H1). lia. }
    split. { eapply rw_cells_transport; [exact ERR| exact MU| exact WM|]. subst tp. unfold RATP. rewrite unsigned_lit by
      lia. cbn. lia. }
    split. { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. unfold RAUXV_CELL. constructor; [cbn; lia|
      constructor]. }
    eapply rpres_except_of_munch; [exact MU| exact WM|]. intros a Ha NC. cbn. split; [|exact I]. intros HX. apply NC.
      left. left. lia. }
  destruct (Z.le_gt_cases MMAP_THRESHOLD n) as [TH|TH].
  -
    riprefixT. eapply evt_cut.
    { eapply (rentry_big_walk ra sp gp tp); [exact HA| unfold MMAP_THRESHOLD in *; lia| exact ST| atop_facts; lia| lia|
      exact MI]. }
    intros ms' (a1' & m1 & -> & FR & ST1 & MU & WM & MI1).
    destruct (PREP m1 MU WM) as (MR1 & TK1 & UA1 & ERR1 & AUX1 & PE1).
    apply evt_done.
    eapply (RBIG m m st LB s ra sp gp tp s5 s6 s7 s8 s9 s10 s11 s0 s1 s2 s3 s4 F fc n lo t); try eassumption.
    + unfold RAM_STACK. lia.
    + lia.
  -
    unfold malloc_core.
    replace (size_overflows n) with false by (symmetry; unfold size_overflows; apply Z.leb_gt; lia).
    replace (MMAP_THRESHOLD <=? n) with false by (symmetry; apply Z.leb_gt; lia).
    riprefixT. eapply evt_cut.
    { eapply (rmalloc_entry_walk ra sp gp tp); [exact HA| unfold MMAP_THRESHOLD in *; lia| exact ST| atop_facts; lia|
      lia| exact MI| exact NL]. }
    intros ms' (a0' & a1' & a2' & a3' & m1 & -> & FR & ST1 & MU & WM & MI1).
    destruct (PREP m1 MU WM) as (MR1 & TK1 & UA1 & ERR1 & AUX1 & PE1).
    pose proof (size_to_class_props n ltac:(lia)) as (SCR & SFIT & _).
    apply evt_done.
    eapply (rmalloc_small_implT (fun st1 r => ret (st1, r)) (ret (set_tick t st, None)) m m st LB s _ ra sp gp tp s5 s6
      s7 s8 s9 s10 s11 s0 s1 s2 s3 s4 F fc n lo t as_pre as_inv RAS).
    all: try eassumption.
    + apply renf_hyp_ret.
    + apply rfail_hyp_ret.
    + unfold RAS_STACK. lia.
    + reflexivity.
    + intros sc' Hsc' Hfit'. eapply AS_PRE; [exact AR| exact MF| exact TT| exact Hsc'| lia| exact Hfit'].
Qed.
End CORE.
End CANSEC1.
End RF_malloc_core.

Module RASlot_M0.
(* The text of asan_agrees_alloc_forced_only/PlainUT/RDriver_kitAnd2More.v (module RASlot_M0)
   for the UBSan program without the zlib patch: that program's image, names and addresses. *)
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
  SysStepAndMonadX.SysStep WalkAndLiaTier0U.Walk ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode Arr.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.SFModel.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigUbsan.PImg.
Import F_malloc_free MallocFacts_BpresAnd13More.F_malloc_fast MallocFacts_BpresAnd13More.F_malloc_enframe MallocTree
  MallocFacts_BpresAnd13More.MallocFacts_A Malloc_ifaceAnd2More.MallocHINV MallocFacts_BpresAnd13More.MallocKit_A
  MallocKit_AB MallocFacts_BpresAnd13More.MallocKit_A2 MallocKit_A3AndF_malloc_entry.MallocKit_A3 MallocKit_B
  MallocKit_B3And4More.MallocKit_B3.
Import STree MallocAnd3More.Malloc MallocCtrl StdioAnd5More.Monad.
Import ProgDeps.
Import Malloc_fp HeapRepresentationAndInvariant.MallocNat HeapRepresentationAndInvariant.MallocFacts_AS
  HeapAllocSlot_SlotW0.ASlot_W0 MallocFacts_BpresAnd13More.ASlot_W1 ASlot_W9 ASlot_W18 ASlot_IAnd4More.ASlot_I ASlot_M0.
Import PrintfEntryAndCore_factsAndRMallocTree_facts.RMallocTree_facts2.RMallocTree.
Import RMallocRepAnd2More.RMallocRep RMallocRepAnd2More.RMallocTree.
Import W_OrigUbsan_0a.RF_get_meta.
Import RMallocRepAnd2More.RMallocKit_B
  RF_am_KAnd2More.RMallocKit_B2
  RF_am_KAnd2More.RMallocKit_B3
  UbsanHeapStateAndMalloc.RMallocKit_A
  RMallocKit_A2And2More.RMallocKit_A2
  driver_c_generalAnd3More.Malloc_fp_general.Malloc_fp UbsanHeapStateAndMalloc.RMalloc_fp
  RMallocKit_A2And2More.RAllocSlot_iface
  RASlot_IAndU2Kit.RASlot_I.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section CANSEC1. Context {rc : runConstT}.
Lemma rgmf_of_facts st LB sc g :
  RISTF st LB -> lmem st g -> m_sizeclass (get_meta_rec st g) = sc -> 0 <= sc < 48 -> gmf st sc g.
Proof using rc. ltac2:(PinC.pin_clear [@rc; @st]).
  intros F (MEM & NX & PV) GSC SCR. assert (SC48 : m_sizeclass (get_meta_rec st g) < 48) by lia.
  pose proof (isf_mf _ _ F) as MF. pose proof (isf_lf _ _ F) as LF. pose proof (isf_ghdr _ _ F) as GU.
  destruct (m_mem (get_meta_rec st g)) as [b|] eqn:Hmem; [|congruence].
  pose proof (mf_gmeta _ _ MF) as FG. change (fact_gmeta (strip st)) with (fact_gmeta st) in FG.
  specialize (FG g b Hmem). cbv zeta in FG.
  destruct FG as (MSL & AVr & FRr & LI & FB & SCr & ML0 & (ai & Hgh & AI & AVAI) & _).
  pose proof (lf_mw _ (isf_lf _ _ F) g) as (MW & _ & _). change (get_meta_rec (strip st) g) with (get_meta_rec st g) in
    MW.
  pose proof (mf_masks _ _ MF) as FM. change (fact_masks (strip st)) with (fact_masks st) in FM.
  constructor.
  - exact MSL.
  - exact AVr.
  - exact FRr.
  - exact MW.
  - exact SC48.
  - exact GSC.
  - exists b, (mkGhdr (Some g) ai). split; [exact Hmem|]. split; [exact Hgh|]. split; [reflexivity|]. split; [cbn;
    lia|]. split.
    + intros S0. cbn. pose proof (lf_sc0_full _ LF g b (mkGhdr (Some g) ai)) as X.
      change (get_meta_rec (strip st) g) with (get_meta_rec st g) in X. change (s_groups (strip st)) with (s_groups st)
        in X.
      exact (X Hmem Hgh S0).
    + intros o Ho. exact (GU b _ o Hgh Ho).
  - intros i Hi Hb. destruct (FM g b Hmem) as (F1 & F2 & _). exact (F2 i Hi Hb).
  - intros i Hi Hb. destruct (FM g b Hmem) as (F1 & F2 & _). exact (F1 i Hi Hb).
  - destruct (m_next (get_meta_rec st g)) as [n|] eqn:En; [|congruence]. destruct (m_prev (get_meta_rec st g)) as [p|]
    eqn:Ep; [|congruence].
    exists n, p. split; reflexivity.
Qed.

Lemma rtaf_of_facts st LB sc : RISTF st LB -> 0 <= sc < 48 -> taf st sc.
Proof using rc. ltac2:(PinC.pin_clear [@rc; @st]).
  intros F SC. pose proof (isf_mf _ _ F) as MF. pose proof (isf_lf _ _ F) as LF.
  pose proof (lf_lists _ LF) as (L1 & L2 & L3).
  change (fact_active (strip st)) with (fact_active st).
  pose proof (mf_active _ _ MF) as FA. change (fact_active (strip st)) with (fact_active st) in FA.
  pose proof (lf_links _ LF) as LK.
  constructor.
  - intros g Hg. destruct (FA sc g Hg) as (_ & GSC & _). pose proof (L1 sc g Hg) as LM.
    change (lmem (strip st) g) with (lmem st g) in LM.
    split; [| exact GSC]. eapply rgmf_of_facts; [exact F| exact LM| exact GSC| exact SC].
  - intros g n GM Hn. destruct (gmf_grp _ _ _ GM) as (b & gh & Hmem & _).
    destruct (L2 g n ltac:(change (get_meta_rec (strip st) g) with (get_meta_rec st g); rewrite Hmem; discriminate) Hn)
      as [LMn SCn].
    change (lmem (strip st) n) with (lmem st n) in LMn. change (get_meta_rec (strip st) n) with (get_meta_rec st n) in
      SCn.
    change (get_meta_rec (strip st) g) with (get_meta_rec st g) in SCn.
    split; [eapply rgmf_of_facts; [exact F| exact LMn| rewrite SCn; exact (gmf_cls _ _ _ GM)| exact SC]|].
    split; [exact SCn|].
    destruct (gmf_links _ _ _ GM) as (n' & p' & En & Ep).
    destruct (LK g ltac:(split; [rewrite Hmem; discriminate| split; [rewrite En| rewrite Ep]; discriminate])) as [LKn
      _].
    exact (LKn n Hn).
  - intros g p GM Hp. destruct (gmf_grp _ _ _ GM) as (b & gh & Hmem & _).
    destruct (L3 g p ltac:(change (get_meta_rec (strip st) g) with (get_meta_rec st g); rewrite Hmem; discriminate) Hp)
      as [LMp SCp].
    change (lmem (strip st) p) with (lmem st p) in LMp. change (get_meta_rec (strip st) p) with (get_meta_rec st p) in
      SCp.
    change (get_meta_rec (strip st) g) with (get_meta_rec st g) in SCp.
    split; [eapply rgmf_of_facts; [exact F| exact LMp| rewrite SCp; exact (gmf_cls _ _ _ GM)| exact SC]|].
    destruct (gmf_links _ _ _ GM) as (n' & p' & En & Ep).
    destruct (LK g ltac:(split; [rewrite Hmem; discriminate| split; [rewrite En| rewrite Ep]; discriminate])) as [_
      LKp].
    exact (LKp p Hp).
  - pose proof (mf_ctx _ _ MF) as (_ & _ & _ & _ & B & _). intros i. exact (B i).
Qed.

Section FPER.
Variables (st0 st : mstate) (m : mem).
Hypothesis MR : rmrep st m.
Hypothesis ER : ENTRY_REL st0 st.

Lemma rst0_region rid r : (s_regions st0) !! rid = Some r ->
  0 <= r_base r /\ r_base r + round_up_pg (r_len r) <= ATOP
  /\ (r_base r + round_up_pg (r_len r) <= 0x10000 \/ 0x14000 <= r_base r)
  /\ (r_base r + round_up_pg (r_len r) <= 0x14000 \/ 0x22000 <= r_base r)
  /\ (r_base r + round_up_pg (r_len r) <= 0x22000 \/ 0x23000 <= r_base r)
  /\ (r_base r + round_up_pg (r_len r) <= 0x23000 \/ Symbols.OrigUbsan.Seg.top <= r_base r).
Proof using rc st0 st m MR ER. ltac2:(PinC.pin_clear [@rc; @st0; @st; @m; @MR; @ER]).
  intros Hr. destruct (mrel_regions _ _ (er_mrel _ _ ER) rid r Hr) as (r' & Hr' & K' & B' & L').
  pose proof MR as (WF & _). pose proof WF as (_ & WR & _).
  destruct (WR rid r' Hr') as (RB0 & RBAL & RL0 & RBC & RF). pose proof (rreserved_disjoint _ _ RF) as (D1 & D2 & D3 &
    D4).
  pose proof (round_up_pg_mono _ _ L'). pose proof (round_up_pg_ge (r_len r)). rewrite B' in *. atop_facts. lia.
Qed.

Lemma rmalloc_fp_cases_ER stE mE lo sp a :
  rmrep stE mE -> rmalloc_fp st0 stE lo sp a -> lo <= a < sp \/ a < ATOP.
Proof using rc st0 st m MR ER. ltac2:(PinC.pin_clear [@rc; @st0; @st; @m; @MR; @ER]).
  intros (WF2 & _) H. pose proof WF2 as (_ & WR2 & _).
  atop_facts.
  destruct H as [[H|[H|[H|(rid & r & Hr & _ & Ha)]]]|[(rid & r & Hr & _ & Ha)|[(g & b & r & i & _ & Hr & _ & _ & _ & Ha
    & _)|[(b & gh & r & _ & Hr & _ & Ha & _)|[FC _]]]]].
  - left; exact H.
  - right. rewrite unsigned_lit in H by lia. lia.
  - right. unfold RCTX in H. lia.
  - right. destruct (WR2 rid r Hr) as (_ & _ & _ & RC & _). atop_facts. lia.
  - right. destruct (WR2 rid r Hr) as (_ & _ & _ & RC & _). atop_facts. lia.
  - right. destruct (rst0_region (fst b) r Hr) as (_ & RC & _). atop_facts. lia.
  - right. destruct (rst0_region (fst b) r Hr) as (_ & RC & _). atop_facts. lia.
  - right. atop_facts. lia.
Qed.

Lemma rmalloc_fp_image_ER stE mE lo sp a :
  rmrep stE mE -> rmalloc_fp st0 stE lo sp a -> ATOP <= lo ->
  0x10000 <= a < Symbols.OrigUbsan.Seg.top -> RCTX <= a < RCTX + 928 \/ 0x7425c <= a < 0x74260.
Proof using rc st0 st m MR ER. ltac2:(PinC.pin_clear [@rc; @st0; @st; @m; @MR; @ER]).
  intros (WF2 & _) H CLO HA. pose proof WF2 as (_ & WR2 & _). pose proof MR as ((RS1 & _) & _).
  atop_facts.
  destruct H as [[H|[H|[H|(rid & r & Hr & _ & Ha)]]]|[(rid & r & Hr & _ & Ha)|[(g & b & r & i & _ & Hr & _ & _ & _ & Ha
    & _)|[(b & gh & r & _ & Hr & _ & Ha & _)|[FC FR]]]]].
  - exfalso. lia.
  - right. rewrite unsigned_lit in H by lia. lia.
  - left. exact H.
  - exfalso. destruct (WR2 rid r Hr) as (_ & _ & _ & _ & RF). pose proof (rreserved_disjoint _ _ RF) as (D1 & D2 & D3 &
    D4). pose proof (lr_lo_ge r). lia.
  - exfalso. destruct (WR2 rid r Hr) as (_ & _ & _ & _ & RF). pose proof (rreserved_disjoint _ _ RF) as (D1 & D2 & D3 &
    D4). pose proof (lr_lo_ge r). lia.
  - exfalso. destruct (rst0_region (fst b) r Hr) as (_ & _ & W1 & W2 & W3 & W4). lia.
  - exfalso. destruct (rst0_region (fst b) r Hr) as (_ & _ & W1 & W2 & W3 & W4). lia.
  - exfalso. pose proof (rfresh_image st0 a (conj FC FR) ltac:(rewrite <- (mrel_reserved _ _ (er_mrel _ _ ER)); exact
    (rstatics_reserved _ RS1))). lia.
Qed.

Lemma rauxv_ok_malloc_fp_ER stE mE lo sp m1 m' B :
  rmrep stE mE -> rauxv_ok m1 B -> rpres_except (rmalloc_fp st0 stE lo sp) m1 m' ->
  ATOP <= lo -> sp <= B -> rauxv_ok m' B.
Proof using rc st0 st m MR ER. ltac2:(PinC.pin_clear [@rc; @st0; @st; @m; @MR; @ER]).
  intros MRE AUX PE CLO SB. eapply rauxv_ok_pres; [exact AUX| exact PE| |].
  - intros a Ha Hfp. destruct (rmalloc_fp_cases_ER stE mE lo sp a MRE Hfp); [lia|].
    destruct AUX as (av & vs & r & rnd & _ & _ & _ & HH). atop_facts. lia.
  - intros a Ha Hfp. unfold RAUXV_CELL in Ha.
    destruct (rmalloc_fp_image_ER stE mE lo sp a MRE Hfp CLO ltac:(lia)) as [X|X]; unfold RCTX in X; lia.
Qed.

Lemma rframe_keep_ER stE mE lo sp m1 m' A cs :
  rmrep stE mE -> rpres_except (rmalloc_fp st0 stE lo sp) m1 m' -> rw_cells psegs m1 A cs ->
  sp <= A -> ATOP <= A -> rw_cells psegs m' A cs.
Proof using rc st0 st m MR ER. ltac2:(PinC.pin_clear [@rc; @st0; @st; @m; @MR; @ER]).
  intros MRE PE H HA HC. eapply rpres_except_rw_cells; [exact PE| exact H|].
  intros a Ha Hfp. destruct (rmalloc_fp_cases_ER stE mE lo sp a MRE Hfp); lia.
Qed.
End FPER.
End CANSEC1.
End RASlot_M0.
