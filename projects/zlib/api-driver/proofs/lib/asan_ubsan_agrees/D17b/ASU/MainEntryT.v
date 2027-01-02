                                                                                                                                                                                                                                                                             
                                                                                                                       
                                                           
                                                                                                                    
                                                                                             
                                                                                                                 
                                                                                                                      
                                                                   
                                                                                                               
                                                                                                                      
                                                                                                                  
                                                                                                                       
                                                                   
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import PropExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import ShapeAlgU2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import SpinAlgU2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AsanAcct. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanAcctImages. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3Sound. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymRun3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanSound. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanPlanImages. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanInit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanStartup. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupHS2Asan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanBoot. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import RegsEqv0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import SrzEqv. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import MainExport. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import MainFactsAsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanHoleStates. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanHSChains.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec MState Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import AcctCore TopLevelGenU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import TopLevel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import MainEntry. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanLimitT. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanBootT.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanTailLift.                                               
Local Unset Lia Cache.
Import ListNotations. Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.

Definition amain_atT (en : ExecEntry) (inp : ProcInput) (ms : machine_state) (mo : Model) : Prop :=
  amain_at en inp ms mo /\ target_alloc_limit <= vm_limit (m_vmmaps mo).

Section BridgeT.
                                                                                         
  Variables (sp brk0 mbase : word) (inp : ProcInput) (draw : EntryDraw).
  Hypothesis Hsp : valid_sp sp.
  Hypothesis Hbrk : valid_brk ASEGS brk0.
  Hypothesis Hmb : valid_mmap_base mbase.
  Hypothesis Hva : valid_argv (in_argv inp).
  Hypothesis Hve : valid_envp (in_envp inp).
  Hypothesis VLAUNCH : valid_launch inp.
  Hypothesis LOK : entry_launch_ok_va Sv48 (mkEntry sp brk0 mbase draw) inp.
  Hypothesis Huid : valid_id (in_uid inp).
  Hypothesis Hhw : valid_hwcap (in_hwcap inp).
  Local Notation r := (kb_rseq (in_kernel inp)).
  Local Notation fs := (in_fs inp).
  #[local] Notation fsys := (APS.mkLaunchFs (mkFsState (in_fs inp) (in_cwd inp)) (in_channel_reader inp)).                                                

  #[local] Abbreviation en0T := (MainEntry.en0 sp brk0 mbase draw).
  #[local] Abbreviation SINV := (SINV0 BOTH APH sp brk0 mbase inp draw).
  #[local] Abbreviation argH := (argH0 sp inp draw).

                                                                                                        
  Lemma cs_ok_T_down : forall E hs R FULL mo,
    cs_ok ASEGS BOTH LIMIT_T SINV argH fsys E hs R FULL mo ->
    cs_ok ASEGS BOTH AsanInit.LIMIT SINV argH fsys E hs R FULL mo /\ target_alloc_limit <= vm_limit (m_vmmaps mo).
  Proof.
    intros E hs R FULL mo HC. pose proof (co_limit _ _ _ _ _ _ _ _ _ _ _ HC) as HL.
    split; [| exact HL].
    exact (cs_ok_limit _ _ _ AsanInit.LIMIT _ _ _ _ _ _ _ _ HC (Z.le_trans _ _ _ LIMIT_le_T HL)).
  Qed.

                                                                       
  Theorem amain_bridge_1T : forall E R FULL mo,
    cs_ok ASEGS BOTH LIMIT_T SINV argH fsys E (asan_hs2 r 1) R FULL mo ->
    exists ms, cfg_eqv (cfg_of ASEGS R (pc (asan_hs2 r 1)) FULL mo) (mkCfg ms mo) /\ amain_atT en0T inp ms mo.
  Proof.
    intros E R FULL mo HC. destruct (cs_ok_T_down E (asan_hs2 r 1) R FULL mo HC) as [HC0 HL].
                                                                                                     
    edestruct (amain_bridge_1 sp brk0 mbase inp draw) as (ms & Heqv & Hat); try eassumption;
      [exists ms; split; [exact Heqv | split; [exact Hat | exact HL]] ..].
  Qed.
  Theorem amain_bridge_2T : forall E R FULL mo,
    cs_ok ASEGS BOTH LIMIT_T SINV argH fsys E (asan_hs2 r 2) R FULL mo ->
    exists ms, cfg_eqv (cfg_of ASEGS R (pc (asan_hs2 r 2)) FULL mo) (mkCfg ms mo) /\ amain_atT en0T inp ms mo.
  Proof.
    intros E R FULL mo HC. destruct (cs_ok_T_down E (asan_hs2 r 2) R FULL mo HC) as [HC0 HL].
                                                                                                     
    edestruct (amain_bridge_2 sp brk0 mbase inp draw) as (ms & Heqv & Hat); try eassumption;
      [exists ms; split; [exact Heqv | split; [exact Hat | exact HL]] ..].
  Qed.
  Theorem amain_bridge_hT : forall h ch, AHC.HS2 r h = Some ch -> forall E R FULL mo,
    cs_ok ASEGS BOTH LIMIT_T SINV argH fsys E ch R FULL mo ->
    exists ms, cfg_eqv (cfg_of ASEGS R (pc ch) FULL mo) (mkCfg ms mo) /\ amain_atT en0T inp ms mo.
  Proof.
    intros h ch Hh. destruct (hs2_some r h ch Hh) as [[-> | ->] ->]; [exact amain_bridge_1T | exact amain_bridge_2T].
  Qed.

  Variable T : TSet.
  Hypothesis T_nil : T [].
                                                                                                           
  Hypothesis MAINA : forall ms mo, amain_atT en0T inp ms mo ->
    srealizes (run_segments asegs inp sp mbase) (mkCfg (msrom (seg_rom (run_segments asegs inp sp mbase)) ms) mo) T.

  Theorem asan_main_boot_limT : forall lim, LIMIT_T <= lim ->
    srealizes (run_segments asegs inp sp mbase)
      (init_config (run_segments asegs inp sp mbase) Tgt_checksum_fuzzer_dsl_asan_ubsan.M.init_pc a_phdrs sp brk0 mbase draw lim inp) T.
  Proof.
    intros lim Hlim. change asegs with ASEGS. change a_phdrs with APH.
    apply (asan_bootT sp brk0 mbase inp draw lim Hlim Hsp Hbrk Hmb Hva Hve VLAUNCH LOK Huid Hhw (fun _ _ => T)).
    - intros; reflexivity.
    - intros; exact T_nil.
    - intros h ch Hh E R FULL mo HC.
      destruct (amain_bridge_hT h ch Hh E R FULL mo HC) as (ms & Heqv & Hat).
      apply (srealizes_eqv (ASEGS ++ vdso_segments (in_kernel inp) sp mbase)
               (mkCfg (msrom (seg_rom (ASEGS ++ vdso_segments (in_kernel inp) sp mbase)) ms) mo) T (MAINA ms mo Hat)).
      apply cfg_eqv_sym.
      change (cfg_of (ASEGS ++ vdso_segments (in_kernel inp) sp mbase) R (pc ch) FULL mo)
        with (mkCfg (msrom (seg_rom (ASEGS ++ vdso_segments (in_kernel inp) sp mbase)) (cfg_ms (cfg_of ASEGS R (pc ch) FULL mo))) mo).
      apply cfg_eqv_msrom. exact Heqv.
  Qed.

  Theorem asan_main_bootT :
    srealizes (run_segments asegs inp sp mbase)
      (init_config (run_segments asegs inp sp mbase) Tgt_checksum_fuzzer_dsl_asan_ubsan.M.init_pc a_phdrs sp brk0 mbase draw target_alloc_limit inp) T.
  Proof. apply asan_main_boot_limT. unfold LIMIT_T. apply Z.le_refl. Qed.
End BridgeT.

                                                                                                                  
Theorem asan_side_srz_limT : forall (T : tfam) (lim : Z), LIMIT_T <= lim ->
  (forall en inp, valid_entry (mkImage asegs a_init_pc a_phdrs) en inp -> valid_input_either inp ->
      T inp en [] /\ forall ms mo, amain_atT en inp ms mo ->
        srealizes (runsegs inp en) (mkCfg (msrom (seg_rom (runsegs inp en)) ms) mo) (T inp en)) ->
  forall en inp, valid_entry (mkImage asegs a_init_pc a_phdrs) en inp -> valid_input_either inp ->
    srealizes (runsegs inp en)
      (init_config (runsegs inp en) a_init_pc a_phdrs (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en) lim inp) (T inp en).
Proof.
  intros T lim Hlim HT. intros [sp brk0 mbase draw] inp Hv Hi.
  destruct (HT _ _ Hv Hi) as [Tnil MAINA].
  rewrite (valid_entry_either _ _ _ _ _ _ _ _ Hi) in Hv.
  destruct Hv as (Hsp & Hbrk & Hmb & _ & LOK).
  destruct (vie_parts inp Hi) as (Hva & Hve & VL & Huid & Hhw).
  unfold runsegs in *. cbn [en_sp en_brk en_mmap_base en_draw] in *.
  exact (asan_main_boot_limT sp brk0 mbase inp draw Hsp Hbrk Hmb Hva Hve VL LOK Huid Hhw _ Tnil MAINA lim Hlim).
Qed.

                                                                                                                
                                                                                                 
Theorem asan_side_srzT : forall T : tfam,
  (forall en inp, valid_entry (mkImage asegs a_init_pc a_phdrs) en inp -> valid_input_either inp ->
      T inp en [] /\ forall ms mo, amain_atT en inp ms mo ->
        srealizes (runsegs inp en) (mkCfg (msrom (seg_rom (runsegs inp en)) ms) mo) (T inp en)) ->
  forall en inp, valid_entry (mkImage asegs a_init_pc a_phdrs) en inp -> valid_input_either inp ->
    srealizes (runsegs inp en)
      (init_config (runsegs inp en) a_init_pc a_phdrs (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en)
         target_alloc_limit inp) (T inp en).
Proof. intros T HT. exact (asan_side_srz_limT T target_alloc_limit (Z.le_refl _) HT). Qed.

                                                                                                          
Theorem asan_side_okT : forall T : tfam,
  (forall en inp, valid_entry (mkImage asegs a_init_pc a_phdrs) en inp -> valid_input_either inp ->
      T inp en [] /\ forall ms mo, amain_atT en inp ms mo ->
        srealizes (runsegs inp en) (mkCfg (msrom (seg_rom (runsegs inp en)) ms) mo) (T inp en)) ->
  side_ok asegs a_init_pc a_phdrs target_alloc_limit T.
Proof. intros T HT. apply side_ok_of_srealizes_run. exact (asan_side_srzT T HT). Qed.
