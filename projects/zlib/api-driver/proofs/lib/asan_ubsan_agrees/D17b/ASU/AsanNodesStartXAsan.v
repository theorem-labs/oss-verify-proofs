                                                                                                                                                                                                                                                                                      
                                  
                                  
                                  
                                  
                                  
                                  
                                  
                                  

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.World Require Import Tgt_checksum_fuzzer_dsl_asan_ubsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import PropExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import CatExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import CatSim. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import SeqExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import StoreOk. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import ShapeAlgU2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import SpinAlgU2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AgentLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AsanAcct. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AsanAcctShape. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanAcctImages.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3Sound. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymRun3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanSound. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanInit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanPlanImages.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanNodesAux. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AsanStartLoops. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanNodesStartX. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanNodesStartXInit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import Asan_code_startx.
                                  
Unset Lia Cache.
Local Instance asanreflect_fx : PropExec.FPState := PropExec.fx0.                                     
Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.

Section AsanInstance.
                                                                                                        
  Variables (sp brk0 mbase : word) (inp : ProcInput) (draw : EntryDraw).
  Variable FS0 : APS.LaunchFs.
  Variable VT : list Segment.                                                           
  Hypothesis VT_nx : Forall (fun s => seg_executable s = false) VT.
  Hypothesis Hsp : valid_sp sp.
  Hypothesis Hva : valid_argv (in_argv inp).
  Hypothesis Hve : valid_envp (in_envp inp).
  Hypothesis LOK : entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase draw) inp.

  Section AnySINV.
                                      
    Variable SINV : env -> (word -> option byte) -> Prop.
    Hypothesis SINV_SINV0 : forall E M, SINV E M -> SINV0 BOTH APH sp brk0 mbase inp draw E M.
    Hypothesis SINV_frame : forall E M M', (forall a, argH0 sp inp draw E a = true -> M' a = M a) -> SINV E M -> SINV E M'.
                                      
    Variable nx0 : nat.
    Hypothesis Hnx0 : (NX0 <= nx0)%nat.
    Hypothesis SINV_agree : forall E E' M, env_agree nx0 E E' -> SINV E M -> SINV E' M.

    Theorem node_x_sound_XEnvScan_asan_gen : x_stmt ASEGS VT BOTH nx0 LIMIT SINV (argH0 sp inp draw) FS0 XEnvScan.
    Proof.
      eapply (init_x_sound_envscan ASEGS VT VT_nx BOTH APH asan_wx asan_in_hull asan_hull_ok
                W___init_libc__38 W___init_libc__3c W___init_libc__40
                ltac:(cbn [x_envscan x_envscan_k BOTH]; lia)
                (fetch_lit _ _ _ _ eq_refl F___init_libc__38) (fetch_lit _ _ _ _ eq_refl F___init_libc__3c) (fetch_lit _ _ _ _ eq_refl F___init_libc__40)
                ltac:(repeat split; reflexivity)
                D___init_libc__38 D___init_libc__3c D___init_libc__40
                sp brk0 mbase inp draw FS0 Hsp Hva Hve LOK SINV SINV_SINV0 SINV_frame nx0 Hnx0).
    Qed.

    Theorem node_x_sound_XPnScan_asan_gen : x_stmt ASEGS VT BOTH nx0 LIMIT SINV (argH0 sp inp draw) FS0 XPnScan.
    Proof.
      eapply (init_x_sound_pnscan ASEGS VT VT_nx BOTH APH asan_wx asan_in_hull asan_hull_ok
                W___init_libc__f4 W___init_libc__f8 W___init_libc__fc W___init_libc__100 W___init_libc__104
                ltac:(cbn [x_pnscan x_pnscan_k BOTH]; lia)
                (fetch_lit _ _ _ _ eq_refl F___init_libc__f4) (fetch_lit _ _ _ _ eq_refl F___init_libc__f8) (fetch_lit _ _ _ _ eq_refl F___init_libc__fc)
                (fetch_lit _ _ _ _ eq_refl F___init_libc__100) (fetch_lit _ _ _ _ eq_refl F___init_libc__104)
                ltac:(repeat split; reflexivity)
                D___init_libc__f4 D___init_libc__f8 D___init_libc__fc D___init_libc__100 D___init_libc__104
                sp brk0 mbase inp draw FS0 Hsp Hva Hve LOK SINV SINV_SINV0 SINV_frame nx0 Hnx0 SINV_agree).
    Qed.

    Theorem node_x_sound_XLayout_asan_gen : x_stmt ASEGS VT BOTH nx0 LIMIT SINV (argH0 sp inp draw) FS0 XLayout.
    Proof. apply x_sound_layout. Qed.
  End AnySINV.

                                    
  Theorem node_x_sound_XEnvScan_asan :
    x_stmt ASEGS VT BOTH NX0 LIMIT (SINV0 BOTH APH sp brk0 mbase inp draw) (argH0 sp inp draw) FS0 XEnvScan.
  Proof. apply node_x_sound_XEnvScan_asan_gen; [auto | apply SINV0_frame | apply le_n]. Qed.

  Theorem node_x_sound_XPnScan_asan :
    x_stmt ASEGS VT BOTH NX0 LIMIT (SINV0 BOTH APH sp brk0 mbase inp draw) (argH0 sp inp draw) FS0 XPnScan.
  Proof. apply (node_x_sound_XPnScan_asan_gen _ (fun E M H => H) (SINV0_frame BOTH APH sp brk0 mbase inp draw) NX0 (le_n NX0) (SINV0_agree BOTH APH sp brk0 mbase inp draw)). Qed.

  Theorem node_x_sound_XLayout_asan :
    x_stmt ASEGS VT BOTH NX0 LIMIT (SINV0 BOTH APH sp brk0 mbase inp draw) (argH0 sp inp draw) FS0 XLayout.
  Proof. apply x_sound_layout. Qed.
End AsanInstance.
