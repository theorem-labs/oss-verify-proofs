(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*          (               )           , lps           the Section takes the 7706 AsanInit's launch (the api tree's
   form,           ); nx0 >= NX0 generic theorems, their NX0 instances, and XLayout. *)
(* w5b-carry (          ): AS/AsanNodesStartXAsan.v, from W5A md5                                  *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  AsanUbsan.World.Tgt_compress_roundtrip_full_fuzzer_both.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.PropExec Core.CatExec
  ubsan_halts.GzW.S1.CatSim Core.SeqExec Core.StoreOk Asan.AS.ShapeAlg Asan.AS.SpinAlg Asan.AS.AgentLib
  Asan.AS.AsanAcct Asan.AS.AsanAcctShape.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanAcctImages.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.PropExec.
Local Instance asanreflect_fx : Core.PropExec.FPState := Core.PropExec.fx0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AxSymExec3
  Asan.AS.AxSymExec3Sound Asan.AS.AxSymRun3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanPlanCore
  AsanUbsan.W5B.AS.AsanPlan AsanUbsan.W5B.AS.AsanPlanSound AsanUbsan.W5B.AS.AsanInit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanPlanImages.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanTablesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.AsanNodesAux
  AsanUbsan.W5B.AS.AsanNodesStartX AsanUbsan.W5B.AS.AsanNodesStartXInit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanStartLoops.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.AS.Asan_code_startx.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.

Section AsanInstance.
  (*          (               )             the launch variables and hypotheses of the 7706 AsanInit (lps         ) *)
  Variables (sp brk0 mbase : word) (inp : ProcInput) (draw : EntryDraw).
  Variable FS0 : Fs.Fs.
  Variable VT : list Segment.   (*                      the run's tail (the vDSO pair) *)
  Hypothesis VT_nx : Forall (fun s => seg_executable s = false) VT.
  Hypothesis Hsp : valid_sp sp.
  Hypothesis Hva : valid_argv (in_argv inp).
  Hypothesis Hve : valid_envp (in_envp inp).
  Hypothesis LOK : entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase draw) inp.

  Section AnySINV.

    Variable SINV : env -> (word -> option byte) -> Prop.
    Hypothesis SINV_SINV0 : forall E M, SINV E M -> SINV0 ASAN_A APH sp brk0 mbase inp draw E M.
    Hypothesis SINV_frame : forall E M M', (forall a, argH0 sp inp draw E a = true -> M' a = M a) -> SINV E M -> SINV E M'.
    Variable nx0 : nat.
    Hypothesis Hnx0 : (NX0 <= nx0)%nat.
    Hypothesis SINV_agree : forall E E' M, env_agree nx0 E E' -> SINV E M -> SINV E' M.

    Theorem node_x_sound_XEnvScan_asan_gen : x_stmt ASEGS VT ASAN_A nx0 LIMIT SINV (argH0 sp inp draw) FS0 XEnvScan.
    Proof using sp brk0 mbase inp draw FS0 VT VT_nx Hsp Hva Hve LOK SINV SINV_SINV0 SINV_frame nx0 Hnx0.
      eapply (init_x_sound_envscan ASEGS VT VT_nx ASAN_A APH asan_wx asan_in_hull asan_hull_ok
                W_88b50 W_88b54 W_88b58
                ltac:(cbn [x_envscan x_envscan_k ASAN_A]; lia)
                (fetch_lit _ _ _ _ eq_refl F_88b50) (fetch_lit _ _ _ _ eq_refl F_88b54) (fetch_lit _ _ _ _ eq_refl F_88b58)
                ltac:(repeat split; reflexivity)
                D_88b50 D_88b54 D_88b58
                sp brk0 mbase inp draw FS0 Hsp Hva Hve LOK SINV SINV_SINV0 SINV_frame nx0 Hnx0).
    Qed.

    Theorem node_x_sound_XPnScan_asan_gen : x_stmt ASEGS VT ASAN_A nx0 LIMIT SINV (argH0 sp inp draw) FS0 XPnScan.
    Proof using sp brk0 mbase inp draw FS0 VT VT_nx Hsp Hva Hve LOK SINV SINV_SINV0 SINV_frame nx0 Hnx0 SINV_agree.
      eapply (init_x_sound_pnscan ASEGS VT VT_nx ASAN_A APH asan_wx asan_in_hull asan_hull_ok
                W_88c0c W_88c10 W_88c14 W_88c18 W_88c1c
                ltac:(cbn [x_pnscan x_pnscan_k ASAN_A]; lia)
                (fetch_lit _ _ _ _ eq_refl F_88c0c) (fetch_lit _ _ _ _ eq_refl F_88c10) (fetch_lit _ _ _ _ eq_refl F_88c14)
                (fetch_lit _ _ _ _ eq_refl F_88c18) (fetch_lit _ _ _ _ eq_refl F_88c1c)
                ltac:(repeat split; reflexivity)
                D_88c0c D_88c10 D_88c14 D_88c18 D_88c1c
                sp brk0 mbase inp draw FS0 Hsp Hva Hve LOK SINV SINV_SINV0 SINV_frame nx0 Hnx0 SINV_agree).
    Qed.

    Theorem node_x_sound_XLayout_asan_gen : x_stmt ASEGS VT ASAN_A nx0 LIMIT SINV (argH0 sp inp draw) FS0 XLayout.
    Proof. apply x_sound_layout. Qed.
  End AnySINV.

  Theorem node_x_sound_XEnvScan_asan :
    x_stmt ASEGS VT ASAN_A NX0 LIMIT (SINV0 ASAN_A APH sp brk0 mbase inp draw) (argH0 sp inp draw) FS0 XEnvScan.
  Proof. apply node_x_sound_XEnvScan_asan_gen; [auto | apply SINV0_frame | apply le_n]. Qed.

  Theorem node_x_sound_XPnScan_asan :
    x_stmt ASEGS VT ASAN_A NX0 LIMIT (SINV0 ASAN_A APH sp brk0 mbase inp draw) (argH0 sp inp draw) FS0 XPnScan.
  Proof. apply (node_x_sound_XPnScan_asan_gen _ (fun E M H => H) (SINV0_frame ASAN_A APH sp brk0 mbase inp draw) NX0 (le_n NX0) (SINV0_agree ASAN_A APH sp brk0 mbase inp draw)). Qed.

  Theorem node_x_sound_XLayout_asan :
    x_stmt ASEGS VT ASAN_A NX0 LIMIT (SINV0 ASAN_A APH sp brk0 mbase inp draw) (argH0 sp inp draw) FS0 XLayout.
  Proof. apply x_sound_layout. Qed.
End AsanInstance.
