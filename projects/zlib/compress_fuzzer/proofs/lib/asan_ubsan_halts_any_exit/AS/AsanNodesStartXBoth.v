(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/AsanNodesStartXAsan.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 36 of its 91 lines of code are new or changed and 40 lines of the source are left out. *)
(* the launch as AsanInit takes it (apc .. sigdef, Hlaunch, Hlau; SINV0 / argH0 /
   x_stmt's rz);
   the proofs are scripts over AsanNodesStartXInit's generic lemmas, filled by
   name (the code facts W_/F_/D_ of Asan_code_startxB). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.World Require Import Tgt_compress_fuzzer_both.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import
  PropExec CatExec CatSim SeqExec StoreOk ShapeAlg SpinAlg AgentLib
  AsanAcct AsanAcctShape AsanAcctImagesB.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import PropExec.
Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import AxSymExec3 AxSymExec3Sound AxSymRun3 AsanPlanCore AsanPlan AsanPlanSound AsanInit AsanPlanImagesB.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import AsanTablesB.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.AS Require Import AsanNodesAux AsanStartLoops AsanNodesStartX AsanNodesStartXInit Asan_code_startxB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.

Section AsanInstance.
  Variable sp : word.
  Variable rdraw : EntryDraw.
  Variable brk0 mbase : word.
  Variable argv envp : list (list byte).
  Variable fs : Fs.Fs.
  Variable stdin : InputStream.
  Variable FS0 : Fs.Fs.
  Hypothesis Hsp : valid_sp sp.
  Hypothesis Hva : valid_argv argv.
  Hypothesis Hve : valid_envp envp.
  Variable uid : word.
  Variable hw : word.
  Hypothesis Hfit : entry_stack_fits sp argv envp.
  (* the launch, as AsanInit takes it *)
  Variable apc : N.
  Variable gid : word.
  Variable groups : list word.
  Variable net : NetQueue.
  Variable kb : KernelBuild.
  Variables nof sigm : word.
  Variable abt : bool.
  Variable urnd : InputStream.
  Variable efn : list byte.
  Variable sigdef : bool.
  Let INP := AsanInit.inp argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef.
  Hypothesis Hlaunch : valid_launch INP.
  Hypothesis Hlau : entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase rdraw) INP.
  (* the run reads ASEGS ++ VSEGS (declared last, so callers append it after Hlau) *)
  Variable VSEGS : list Segment.
  Hypothesis VSEGS_nx : Forall (fun s => seg_executable s = false) VSEGS.

  #[local] Notation SINVA := (SINV0 APH apc sp rdraw brk0 mbase argv envp fs stdin uid gid hw groups net nof sigm abt urnd kb efn sigdef).
  #[local] Notation ARGH := (argH0 sp rdraw argv envp kb efn).
  #[local] Notation RZK := (rseq_z (kb_rseq kb)).

  Section AnySINV.

    Variable SINV : env -> (word -> option byte) -> Prop.
    Hypothesis SINV_SINV0 : forall E M, SINV E M -> SINVA E M.
    Hypothesis SINV_frame : forall E M M', (forall a, ARGH E a = true -> M' a = M a) -> SINV E M -> SINV E M'.
    Hypothesis SINV_agree : forall E E' M, env_agree NX0 E E' -> SINV E M -> SINV E' M.

    Theorem node_x_sound_XEnvScan_asan_gen : x_stmt ASEGS VSEGS ASAN_B NX0 LIMIT RZK SINV ARGH FS0 XEnvScan.
    Proof.
      eapply init_x_sound_envscan with (segs := ASEGS) (vsegs := VSEGS) (A := ASAN_B) (ph := APH)
        (we1 := W_88d40) (we2 := W_88d44) (we3 := W_88d48)
        (apc := apc) (sp := sp) (rdraw := rdraw) (brk0 := brk0) (mbase := mbase) (argv := argv) (envp := envp)
        (fs := fs) (stdin := stdin) (uid := uid) (gid := gid) (hw := hw) (groups := groups) (net := net)
        (kb := kb) (nof := nof) (sigm := sigm) (abt := abt) (urnd := urnd) (efn := efn) (sigdef := sigdef)
        (nx0 := NX0);
        first [ exact asan_wx | exact asan_in_hull | exact asan_hull_ok
              | (cbn [x_envscan x_envscan_k ASAN_B]; lia)
              | exact (fetch_lit _ _ _ _ eq_refl F_88d40) | exact (fetch_lit _ _ _ _ eq_refl F_88d44)
              | exact (fetch_lit _ _ _ _ eq_refl F_88d48)
              | (repeat split; reflexivity)
              | exact D_88d40 | exact D_88d44 | exact D_88d48
              | exact Hsp | exact Hva | exact Hve | exact Hfit | exact Hlaunch | exact Hlau
              | exact VSEGS_nx | exact SINV_SINV0 | exact SINV_frame | exact SINV_agree | exact (le_n NX0) ].
    Qed.

    Theorem node_x_sound_XPnScan_asan_gen : x_stmt ASEGS VSEGS ASAN_B NX0 LIMIT RZK SINV ARGH FS0 XPnScan.
    Proof.
      eapply init_x_sound_pnscan with (segs := ASEGS) (vsegs := VSEGS) (A := ASAN_B) (ph := APH)
        (wp0 := W_88dfc) (wp1 := W_88e00) (wp2 := W_88e04) (wp3 := W_88e08) (wp4 := W_88e0c)
        (apc := apc) (sp := sp) (rdraw := rdraw) (brk0 := brk0) (mbase := mbase) (argv := argv) (envp := envp)
        (fs := fs) (stdin := stdin) (uid := uid) (gid := gid) (hw := hw) (groups := groups) (net := net)
        (kb := kb) (nof := nof) (sigm := sigm) (abt := abt) (urnd := urnd) (efn := efn) (sigdef := sigdef)
        (nx0 := NX0);
        first [ exact asan_wx | exact asan_in_hull | exact asan_hull_ok
              | (cbn [x_pnscan x_pnscan_k ASAN_B]; lia)
              | exact (fetch_lit _ _ _ _ eq_refl F_88dfc) | exact (fetch_lit _ _ _ _ eq_refl F_88e00)
              | exact (fetch_lit _ _ _ _ eq_refl F_88e04) | exact (fetch_lit _ _ _ _ eq_refl F_88e08)
              | exact (fetch_lit _ _ _ _ eq_refl F_88e0c)
              | (repeat split; reflexivity)
              | exact D_88dfc | exact D_88e00 | exact D_88e04 | exact D_88e08 | exact D_88e0c
              | exact Hsp | exact Hva | exact Hve | exact Hfit | exact Hlaunch | exact Hlau
              | exact VSEGS_nx | exact SINV_SINV0 | exact SINV_frame | exact SINV_agree | exact (le_n NX0) ].
    Qed.

  End AnySINV.

End AsanInstance.
