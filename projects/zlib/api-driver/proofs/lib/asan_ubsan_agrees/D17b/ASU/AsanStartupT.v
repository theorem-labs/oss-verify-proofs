                                  
                                                                                                                                                                                                                                                                               
                                                                                                                  
                                                                                                               
                                                                                                                     
                                                                                                                  
                                                                                                       
                                                                                                            
                                                                                                                  
                                                                                        
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.World Require Import Tgt_checksum_fuzzer_dsl_asan_ubsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import PropExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import ShapeAlgU2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import SpinAlgU2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AgentLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AsanAcct. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanAcctImages. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3Sound. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymRun3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanSound. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanSound2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanPlanImages. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanInit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanNodesIface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanNodesMmA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanNodesMmB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import SumsAsanClose. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanNodesStartX. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanNodesStartXAsan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AsanMaxVA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanNodesMaxVA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanNodesWJoin.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanNodesAux. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanNodesStartXInit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import Asan_code_startx. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanStartup. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanLimitT.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanTailLift.                                          
Local Unset Lia Cache.
Local Instance asanreflect_fxT : PropExec.FPState := PropExec.fx0.
Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.

Section XAllT.
                                                                                                    
  Variables (sp brk0 mbase : word) (inp : ProcInput) (draw : EntryDraw).
  Variable FS0 : APS.LaunchFs.
  Variable VT : list Segment.                                                                               
  Hypothesis VT_nx : Forall (fun s => seg_executable s = false) VT.
  Hypothesis Hsp : valid_sp sp.
  Hypothesis Hva : valid_argv (in_argv inp).
  Hypothesis Hve : valid_envp (in_envp inp).
  Hypothesis LOK : entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase draw) inp.
  Variable SINV : env -> (word -> option byte) -> Prop.
  Hypothesis SINV_SINV0 : forall E M, SINV E M -> SINV0 BOTH APH sp brk0 mbase inp draw E M.
  Hypothesis SINV_frame : forall E M M', (forall a, argH0 sp inp draw E a = true -> M' a = M a) -> SINV E M -> SINV E M'.
  Variable nx0 : nat.
  Hypothesis Hnx0 : (NX0 <= nx0)%nat.
  Hypothesis SINV_agree : forall E E' M, env_agree nx0 E E' -> SINV E M -> SINV E' M.

  Theorem asan_node_x_sound_allT : forall x, x_stmt ASEGS VT BOTH nx0 LIMIT_T SINV (argH0 sp inp draw) FS0 x.
  Proof.
    pose proof (argH0_high sp brk0 mbase inp draw Hsp Hva Hve LOK) as AH.
    assert (AA : forall E E' (a : word), env_agree nx0 E E' -> argH0 sp inp draw E a = argH0 sp inp draw E' a).
    { intros E E' a [Hag Hb]. reflexivity. }
    intros [ | | | | | | | | | | ].
    - apply (asan_node_x_sound_XIMemset VT VT_nx nx0 LIMIT_T SINV _ AH AA SINV_frame SINV_agree FS0).
    - apply (asan_node_x_sound_XIMemcpy VT VT_nx nx0 LIMIT_T SINV _ AH AA SINV_frame SINV_agree FS0).
    - apply (asan_node_x_sound_XMemset VT VT_nx nx0 LIMIT_T SINV _ AH AA SINV_frame SINV_agree FS0).
    - apply (asan_node_x_sound_XMemcpy VT VT_nx nx0 LIMIT_T SINV _ AH AA SINV_frame SINV_agree FS0).
    - apply (asan_node_x_sound_XMemIsZero VT VT_nx nx0 LIMIT_T SINV _ AH AA SINV_frame SINV_agree FS0).
    - exact (x_sound_envscan ASEGS VT VT_nx BOTH nx0 LIMIT_T SINV (argH0 sp inp draw) FS0
              asan_wx asan_in_hull asan_hull_ok SINV_frame
              W___init_libc__38 W___init_libc__3c W___init_libc__40
              ltac:(cbn [x_envscan x_envscan_k BOTH]; lia)
              (fetch_lit _ _ _ _ eq_refl F___init_libc__38) (fetch_lit _ _ _ _ eq_refl F___init_libc__3c) (fetch_lit _ _ _ _ eq_refl F___init_libc__40)
              ltac:(repeat split; reflexivity)
              D___init_libc__38 D___init_libc__3c D___init_libc__40
              (FULL0 BOTH APH sp mbase inp draw) (bv_unsigned sp)
              (bv_unsigned sp + 8 * Z.of_nat (length (in_argv inp)) + 16)
              (InitMem.str_base (ed_top draw) (in_argv inp) (in_envp inp) (in_execfn inp))
              (length (in_envp inp)) (nth 0 (in_argv inp) []) (AsanNodesStartXInit.ep0 inp draw)
              (AsanNodesStartXInit.usp_b sp inp draw Hsp nx0 Hnx0)
              (AsanNodesStartXInit.HEA_i sp inp draw Hsp Hva Hve nx0 Hnx0)
              (AsanNodesStartXInit.Hep_i sp brk0 mbase inp draw LOK)
              (AsanNodesStartXInit.FB_envp_i ASEGS BOTH APH sp brk0 mbase inp draw Hsp Hva Hve LOK nx0 Hnx0)
              (AsanNodesStartXInit.FB_null_i ASEGS BOTH APH sp brk0 mbase inp draw Hsp Hva Hve LOK nx0 Hnx0)
              (AsanNodesStartXInit.SINV0_vals BOTH APH sp brk0 mbase inp draw Hsp Hva Hve LOK SINV SINV_SINV0 nx0 Hnx0)
              (AsanNodesStartXInit.SINV0_sp0 BOTH APH sp brk0 mbase inp draw Hsp Hva Hve LOK SINV SINV_SINV0)
              (AsanNodesStartXInit.SINV0_envp BOTH APH sp brk0 mbase inp draw SINV SINV_SINV0 nx0 Hnx0)).
    - exact (x_sound_pnscan ASEGS VT VT_nx BOTH nx0 LIMIT_T SINV (argH0 sp inp draw) FS0
              asan_wx asan_in_hull asan_hull_ok
              (AsanNodesStartXInit.argH0_high_i sp brk0 mbase inp draw Hsp Hva Hve LOK)
              (AsanNodesStartXInit.argH0_agree_nx sp inp draw nx0) SINV_frame SINV_agree
              W___init_libc__f4 W___init_libc__f8 W___init_libc__fc W___init_libc__100 W___init_libc__104
              ltac:(cbn [x_pnscan x_pnscan_k BOTH]; lia)
              (fetch_lit _ _ _ _ eq_refl F___init_libc__f4) (fetch_lit _ _ _ _ eq_refl F___init_libc__f8) (fetch_lit _ _ _ _ eq_refl F___init_libc__fc)
              (fetch_lit _ _ _ _ eq_refl F___init_libc__100) (fetch_lit _ _ _ _ eq_refl F___init_libc__104)
              ltac:(repeat split; reflexivity)
              D___init_libc__f4 D___init_libc__f8 D___init_libc__fc D___init_libc__100 D___init_libc__104
              (FULL0 BOTH APH sp mbase inp draw) (bv_unsigned sp)
              (bv_unsigned sp + 8 * Z.of_nat (length (in_argv inp)) + 16)
              (InitMem.str_base (ed_top draw) (in_argv inp) (in_envp inp) (in_execfn inp))
              (length (in_envp inp)) (nth 0 (in_argv inp) [])
              (AsanNodesStartXInit.usp_b sp inp draw Hsp nx0 Hnx0)
              (AsanNodesStartXInit.HSTR0_i sp brk0 mbase inp draw Hva Hve LOK nx0 Hnx0)
              (AsanNodesStartXInit.Hs0nz_i sp inp draw Hva nx0 Hnx0)
              (AsanNodesStartXInit.FB_str0_i ASEGS BOTH APH sp brk0 mbase inp draw Hsp Hva Hve LOK nx0 Hnx0)
              (AsanNodesStartXInit.SINV0_vals BOTH APH sp brk0 mbase inp draw Hsp Hva Hve LOK SINV SINV_SINV0 nx0 Hnx0)
              (AsanNodesStartXInit.SINV0_sp0 BOTH APH sp brk0 mbase inp draw Hsp Hva Hve LOK SINV SINV_SINV0)
              (AsanNodesStartXInit.SINV0_str0 BOTH APH sp brk0 mbase inp draw Hva LOK SINV SINV_SINV0 nx0 Hnx0)).
    - apply x_sound_layout.
    - apply (asan_node_x_sound_XIStrncpy VT VT_nx nx0 LIMIT_T SINV _ AH AA SINV_frame SINV_agree FS0).
    - apply (asan_node_x_sound_XPopFree VT VT_nx nx0 LIMIT_T SINV _ AH AA SINV_frame SINV_agree FS0).
    - apply (x_sound_maxva ASEGS VT VT_nx BOTH nx0 LIMIT_T SINV _ FS0 asan_wx asan_in_hull asan_hull_ok SINV_frame asan_maxva_range asan_maxva_code).
  Qed.
End XAllT.

Section StartupT.
                                                                                                       
  Variables (sp brk0 mbase : word) (inp : ProcInput) (draw : EntryDraw).
  Variable lim : Z.
  Hypothesis HlimT : LIMIT_T <= lim.
  Hypothesis Hsp : valid_sp sp.
  Hypothesis Hbrk : valid_brk ASEGS brk0.
  Hypothesis Hmb : valid_mmap_base mbase.
  Hypothesis Hva : valid_argv (in_argv inp).
  Hypothesis Hve : valid_envp (in_envp inp).
  Hypothesis VLAUNCH : valid_launch inp.
  Hypothesis LOK : entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase draw) inp.
  Hypothesis Huid : valid_id (in_uid inp).
  Hypothesis Hhw : valid_hwcap (in_hwcap inp).

  #[local] Notation SINV := (SINV0 BOTH APH sp brk0 mbase inp draw).
  #[local] Notation argH := (argH0 sp inp draw).
  #[local] Notation E0a := (AsanInit.E0 BOTH APH sp brk0 mbase inp draw).
  #[local] Notation fs := (in_fs inp).
  #[local] Notation fsys := (APS.mkLaunchFs (mkFsState (in_fs inp) (in_cwd inp)) (in_channel_reader inp)).                                         
  #[local] Notation LIM := LIMIT_T.
  #[local] Notation V := (vdso_segments (in_kernel inp) sp mbase).                                        

  Variable IT0 : itab.
  Hypothesis IT0_ok : itab_sound ASEGS IT0.
  Variable HS_asan : nat -> option acs.
  Variable startup_plan : plan.
  Variable startup_shape : shape.
  Variables KC0 BFUEL FUEL : nat.
  Hypothesis startup_cert :
    check ASEGS IT0 BOTH NX0 LIM (XNS ASEGS BOTH NX0 LIM) XE0 XB0 HS_asan KC0 BFUEL FUEL None (both_init (kb_rseq (in_kernel inp))) startup_plan = COk startup_shape.

  Variable HOLES : nat -> env -> Fs.Fs -> TSet.
  Hypothesis HOLES_agree : forall h E E' fs', env_agree NX0 E E' -> HOLES h E fs' = HOLES h E' fs'.
  Hypothesis HOLES_nil : forall h E fs', HOLES h E fs' [].
  Hypothesis HOLES_sound : holes_stmt ASEGS V BOTH LIM HS_asan SINV argH HOLES fsys.

  Let AH := argH0_high sp brk0 mbase inp draw Hsp Hva Hve LOK.
  Let AH2 := argH0_high2 BOTH APH sp brk0 mbase inp draw Hsp Hva Hve LOK.
  Let AA := argH0_agree sp inp draw.
  Let SF := SINV0_frame BOTH APH sp brk0 mbase inp draw.
  Let SA := SINV0_agree BOTH APH sp brk0 mbase inp draw.

  Theorem asan_startupT :
    srealizes (run_segments ASEGS inp sp mbase) (init_config (run_segments ASEGS inp sp mbase) Tgt_checksum_fuzzer_dsl_asan_ubsan.M.init_pc APH sp brk0 mbase draw lim inp)
              (sd HOLES t_nil E0a fs startup_shape).
  Proof.
    pose proof asan_img_facts as IMG.
    rewrite (init_config_run_tl ASEGS Tgt_checksum_fuzzer_dsl_asan_ubsan.M.init_pc APH sp brk0 mbase draw lim inp).
    rewrite (init_cfg_eq ASEGS BOTH APH sp brk0 mbase inp draw lim Tgt_checksum_fuzzer_dsl_asan_ubsan.M.init_pc eq_refl).
    pose proof (cs_ok_limit _ _ _ LIMIT_T _ _ _ _ _ _ _ _
                  (init_cs_ok ASEGS BOTH APH sp brk0 mbase inp draw IMG Hsp Hbrk Hmb Hva Hve VLAUNCH LOK Huid Hhw lim
                     (Z.le_trans _ _ _ LIMIT_le_T HlimT))
                  HlimT) as HC.
    pose proof (check_sound ASEGS V (vdso_nx_tl _ _ _) IT0 IT0_ok BOTH NX0 (le_n NX0) LIM HS_asan (XNS ASEGS BOTH NX0 LIM) XE0 XB0
              asan_wx asan_in_hull asan_hull_ok asan_shadow_ok SINV argH AH AA SF SA
              HOLES HOLES_agree HOLES_nil fsys KC0
              (AsanNodesMmB.node_sys_sound ASEGS V BOTH NX0 LIM SINV argH fsys asan_res_len asan_hull_ok asan_shadow_ok AH2 AA SF SA)
              (AsanNodesMmB.node_brk2_sound ASEGS V BOTH NX0 LIM SINV argH fsys asan_in_hull asan_res_len asan_hull_ok asan_shadow_ok AH AH2 SF)
              (node_mmap2_sound_OBL ASEGS V BOTH NX0 LIM SINV argH fsys asan_in_hull asan_res_len asan_res_hull asan_hull_ok asan_shadow_ok asan_hull_cov AH AH2 AA SF SA)
              (node_mmapin_sound_OBL ASEGS V BOTH NX0 LIM SINV argH fsys asan_in_hull asan_res_len asan_res_hull asan_hull_ok asan_shadow_ok asan_hull_cov AH AH2 AA SF SA)
              (node_mprotect2_sound_OBL ASEGS V BOTH NX0 LIM SINV argH fsys asan_in_hull asan_res_len asan_res_hull asan_hull_ok asan_shadow_ok asan_hull_cov AH AH2 AA SF SA)
              (AsanNodesMmB.node_exit_sound ASEGS V BOTH LIM SINV argH fsys)
              (asan_node_x_sound_allT sp brk0 mbase inp draw fsys V (vdso_nx_tl _ _ _) Hsp Hva Hve LOK SINV (fun E M H => H) SF NX0 (le_n NX0) SA)
              (node_join_sound ASEGS V BOTH NX0 LIM SINV argH fsys)
              (XNS_sound ASEGS V BOTH NX0 LIM SINV argH fsys AA SA asan_in_hull asan_hull_ok asan_shadow_ok AH AH2) (XE0_sound _ _ _ _ _ _ _ _) (XB0_sound _ _ _ _ _ _ _ _)
              HOLES_sound FUEL BFUEL None startup_plan (both_init (kb_rseq (in_kernel inp))) startup_shape startup_cert
              _ _ _ _ t_nil HC I eq_refl) as R.
    exact R.
  Qed.
End StartupT.
