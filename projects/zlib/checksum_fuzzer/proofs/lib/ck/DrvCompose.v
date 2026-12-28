(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/PlainImpl.v (lines 22-91: Section
   Compose, here over any image and symbol record, with the driver statements of Prog/driver_c.v as its hypotheses, and
   its plain and UBSan instances), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; lia's entry points first run
   ZArithSel's hypothesis selection (Local redefinitions after its Requires); Proof using lines that clear unused
   section variables on 2 section lemmas. Addresses of these builds written as names of their symbol modules,
   Symbols.Plain and Symbols.Ubsan. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken. *)
(** * One composition for the plain and the UBSan build

    [drv_tree_walk]: an image [segs] whose symbols are the record [SY] implements
    [Prog]'s tree ([PlainModel.tree_walk_stmt]) when
    - its start-up reaches main's state ([driver.pstartup_spec_stmt]),
    - main reaches exit's state ([driver.pmain_stmt]), and
    - exit ends the run ([driver.exit_spec_stmt], with __stdio_exit's
      [driver.stdio_exit_spec_stmt]).
    These are the driver statements of [Prog/driver_c.v] (module [driver]),
    which take the image, the record and the numerals [k2 k5 k6 k7].

    [plain_walk_of_drv] and [ubsan_walk_of_drv] are its two instances: the
    plain image with [Link/Rec_Plain.rec] gives [PlainModel.plain_walk_stmt],
    the UBSan image with [Link/Rec_Ubsan.rec] gives
    [PlainModel.ubsan_walk_stmt].  Each build's walk then proves its four
    driver statements; no build needs a copy of this composition. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Sem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec Mem Cells Exec MachineStepsAndNumberGoals Frame Tac ITree Nodes Decode RegsEquiv.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells Exec
  MachineStepsAndNumberGoals.Step OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode RegsEquiv.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import StartupM.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Image.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import PState Monad Stdio Driver Prog.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only Require Import TopLevel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import InitMem RunConst.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain Require PImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainU0 Require UImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Prog Require Import HeapS.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Prog Require driver_c.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Link Require Rec_Plain Rec_Ubsan.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require PlainModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section DrvCompose.
  Context (segs : list Segment) (SY : HeapS.t) (k2 k5 k6 k7 : Z) (ipc : N) (phdrs : PhdrInfo).

  Hypothesis START : forall (sp0 brk0 mbase : word) (inp : ProcInput) (draw : EntryDraw),
    driver_c.driver.pstartup_spec_stmt segs SY k2 k5 k7 ipc phdrs sp0 brk0 mbase inp draw.
  Hypothesis MAIN : forall (rc : runConstT) (rl : runLaunchT),
    @driver_c.driver.pmain_stmt segs SY k2 k5 k7 ipc phdrs rc rl.
  Hypothesis STDIO_EXIT : driver_c.driver.stdio_exit_spec_stmt segs SY k5 k6 ps_so set_so_ps.
  Hypothesis EXIT : driver_c.driver.exit_spec_stmt segs SY k5 k6 ps_so set_so_ps.

  Lemma drv_exit : forall (s : PState) (Q : Empty_set -> PState -> machine_state -> Prop) code ms,
    driver_c.driver.pat_exit segs SY k5 code s ms -> implM segs (Driver.exit_model Prog.io code) s Q ms.
  Proof using segs SY k5 k6 STDIO_EXIT EXIT. ltac2:(PinC.pin_clear [@segs; @SY; @k5; @k6; @STDIO_EXIT; @EXIT]).
    intros s Q code ms H.
    destruct H as (ra & sp & gp & tp & t0 & t1 & t2 & s0 & s1 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 &
                   s2 & s3 & s4 & s5 & s6 & s7 & s8 & s9 & s10 & s11 & t3 & t4 & t5 & t6 & F & fc & m & lo & t &
                   td0 & td1 & td2 & td3 & guard & cdt & thr & sec & tm1 & -> & H).
    destruct H as (ST & TD & EXL & GF & FA & FIN & GCX & DSO & LCH & ATX & OFL & SIN & SOU & SEU & SOF & SEF & GG & GU & MI & Htp & Ha0 & Ht & LO & LOLO & SP47).
    unfold Prog.io.
    eapply (EXIT STDIO_EXIT s Q);
      [exact ST | exact TD | exact EXL | exact GF | exact FA | exact FIN | exact GCX | exact DSO | exact LCH | exact ATX | exact OFL | exact SIN | exact SOU | exact SEU | exact SOF | exact SEF | exact GG | exact GU | exact MI | exact Htp | exact Ha0 | exact Ht | exact LO | exact LOLO | exact SP47].
  Qed.

  Theorem drv_tree_walk : PlainModel.tree_walk_stmt segs ipc phdrs (driver_c.driver.PREAD_STAGE SY).
  Proof using segs SY k2 k5 k6 k7 ipc phdrs START MAIN STDIO_EXIT EXIT. ltac2:(PinC.pin_clear [@segs; @SY; @k2; @k5;
    @k6; @k7; @ipc; @phdrs; @START; @MAIN; @STDIO_EXIT; @EXIT; @sp0; @draw; @inp; @rc; @rl]).
    intros [sp0 brk mb draw] inp VE VI.
    rewrite (valid_entry_either _ _ _ _ _ _ _ _ VI) in VE.
    (* the entry's launch conjunct LOK and the input's valid_launch feed the start-up and main's launch fact *)
    destruct VE as (VSP & _ & _ & VFIT & LOK).
    pose proof (valid_input_either_launch inp VI) as VLAUNCH.
    destruct VI as (VARGV & VENVP & _).
    unfold ms0. cbn [en_sp en_draw en_mmap_base en_brk].
    unfold Prog.prog, Prog.prog_itree.
    set (rc := run_consts_of (mkEntry sp0 brk mb draw) (driver_c.driver.pcanary draw) VSP).
    change (entry_atop (mkEntry sp0 brk mb draw)) with (@ATOP rc).
    set (s0 := PState.ps_init (Image.reservedZ segs) (@ATOP rc)).
    eapply (impl_ebind _ _ _ _ _ (fun (_ : Empty_set * PState) (_ : machine_state) => True)).
    2:{ intros [v ?] ms' _. destruct v. }
    unfold Prog.prog_with, Prog.startup.
    change (implM segs
              (mbind (mbind (msys NSetTid dec_set_tid) (fun _ => mret tt))
                     (fun _ => mbind (main_model Prog.io raw_malloc raw_free (driver_c.driver.PREAD_STAGE SY)
                                                 Prog.alloc_init Prog.run Prog.alloc_count (argv_Z (in_argv inp)))
                                     (fun code => exit_model Prog.io code)))
              s0 (fun _ _ _ => True) (init_ms segs ipc phdrs sp0 mb draw inp)).
    (* the launch's constants (RunConst.run_launch_of) *)
    set (rl := run_launch_of inp sp0 mb draw).
    eapply (startup_implM_of segs s0 _ _
              (@driver_c.driver.pat_main segs SY k2 k5 k7 ipc phdrs rl sp0 (in_argv inp) (in_envp inp)
                 (in_uid inp) (in_hwcap inp) draw (driver_c.driver.pcanary draw))).
    - exact (START sp0 brk mb inp draw VSP VARGV VLAUNCH LOK).
    - intros ms' AM.
      assert (VD : @driver_c.driver.dvalid_sp rc rl sp0 (in_argv inp) (in_envp inp)).
      { split; [exact VSP|]. split; [reflexivity|]. split; [exact VFIT|].
        subst rl. split; [exact (geom_of_launch Sv48 inp sp0 brk mb draw LOK)
                         | exact (top_of_launch inp sp0 brk mb draw LOK)]. }
      eapply (Monad.implM_bind segs).
      + exact (MAIN rc rl sp0 (in_argv inp) (in_envp inp) (in_uid inp) (in_hwcap inp) draw ms' VD VARGV VENVP eq_refl AM).
      + intros code s' ms'' AE. cbn in AE. exact (drv_exit s' _ code ms'' AE).
  Qed.
End DrvCompose.

(** ** The two instances *)

(** The images: the plain image of [Plain/PImg] and the UBSan image of [PlainU0/UImg], as in
    [PlainModel.plain_walk_stmt] and [PlainModel.ubsan_walk_stmt]. *)
Local Notation psegs := OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.PImg.psegs.
Local Notation p_init_pc := OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.PImg.p_init_pc.
Local Notation p_phdrs := OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.PImg.p_phdrs.
Local Notation usegs := OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainU0.UImg.usegs.
Local Notation u_init_pc := OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainU0.UImg.u_init_pc.
Local Notation u_phdrs := OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainU0.UImg.u_phdrs.

(** The plain image: numerals as in [Prog/driver_c.v]'s plain statements. *)
Theorem plain_walk_of_drv :
  (forall (sp0 brk0 mbase : word) (inp : ProcInput) (draw : EntryDraw),
      driver_c.driver.pstartup_spec_stmt psegs Rec_Plain.rec 0x1e000 Symbols.Plain.Seg.top 6144513 p_init_pc p_phdrs
        sp0 brk0 mbase inp draw) ->
  (forall (rc : runConstT) (rl : runLaunchT),
      @driver_c.driver.pmain_stmt psegs Rec_Plain.rec 0x1e000 Symbols.Plain.Seg.top 6144513 p_init_pc p_phdrs rc rl) ->
  driver_c.driver.stdio_exit_spec_stmt psegs Rec_Plain.rec Symbols.Plain.Seg.top Symbols.Plain.Sec.e_bss ps_so set_so_ps
    ->
  driver_c.driver.exit_spec_stmt psegs Rec_Plain.rec Symbols.Plain.Seg.top Symbols.Plain.Sec.e_bss ps_so set_so_ps ->
  PlainModel.plain_walk_stmt.
Proof.
  intros STARTp MAINp STDIOp EXITp.
  exact (drv_tree_walk psegs Rec_Plain.rec 0x1e000 Symbols.Plain.Seg.top Symbols.Plain.Sec.e_bss 6144513 p_init_pc
    p_phdrs
           STARTp MAINp STDIOp EXITp).
Qed.

(** The UBSan image: the same layout as the plain image (segments 0x10000 to 0x51000), so the same
    numerals but [k6], the end of stdout's buffer. *)
Theorem ubsan_walk_of_drv :
  (forall (sp0 brk0 mbase : word) (inp : ProcInput) (draw : EntryDraw),
      driver_c.driver.pstartup_spec_stmt usegs Rec_Ubsan.rec 0x1e000 Symbols.Ubsan.Seg.top 6144513 u_init_pc u_phdrs
        sp0 brk0 mbase inp draw) ->
  (forall (rc : runConstT) (rl : runLaunchT),
      @driver_c.driver.pmain_stmt usegs Rec_Ubsan.rec 0x1e000 Symbols.Ubsan.Seg.top 6144513 u_init_pc u_phdrs rc rl) ->
  driver_c.driver.stdio_exit_spec_stmt usegs Rec_Ubsan.rec Symbols.Ubsan.Seg.top Symbols.Ubsan.Sec.e_bss ps_so set_so_ps
    ->
  driver_c.driver.exit_spec_stmt usegs Rec_Ubsan.rec Symbols.Ubsan.Seg.top Symbols.Ubsan.Sec.e_bss ps_so set_so_ps ->
  PlainModel.ubsan_walk_stmt.
Proof.
  intros STARTu MAINu STDIOu EXITu.
  exact (drv_tree_walk usegs Rec_Ubsan.rec 0x1e000 Symbols.Ubsan.Seg.top Symbols.Ubsan.Sec.e_bss 6144513 u_init_pc
    u_phdrs
           STARTu MAINu STDIOu EXITu).
Qed.
