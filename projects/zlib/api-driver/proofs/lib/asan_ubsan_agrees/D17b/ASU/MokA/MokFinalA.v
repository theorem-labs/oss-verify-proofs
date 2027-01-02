                                                                                                                   
                                                                                                                  
                                                                                                                           
                                                                                                                   
                                                                                                                     
                                            
                                                                          
                                                                                                              
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Mem ITree Nodes RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad AsanCtrl AsanQTot AsanQTotM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require RSim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import AcctCore ExecF ITreeAU2 NodesA TsafeQA TsafeQG.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require AsanTopDefs A_j2pBase A_j2pHeap.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokInvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.MokA Require HighWaterA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokLogicA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokTopA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokRulesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokLogicFdsA.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section MokFinalA.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : word -> option byte) (mo : Model).
  Variable NMAX : nat.
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z) (H : Z -> Z) (LIM : Z).
  Local Notation usp := (bv_unsigned (en_sp en)).
  Local Notation LL := (D17b.ASU.AsanTopDefs.L_start en V).
  Local Notation RESV := (D17b.ASU.A_j2pHeap.RESV_of LL).
  Local Notation argv := (map (map bv_unsigned) (in_argv inp)).
  Local Notation s0 := (D17b.ASU.AsanTopDefs.s0A LL).
  Local Notation mo0 := (D17b.ASU.AsanTopDefs.demat mo).
  Local Notation OWNA := (D17b.ASU.MokA.MokRulesA.OWNA_A LIM).
  Local Notation INV := (D17b.ASU.MokA.MokLogicA.INV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).

                                                        
  Definition PREM : Prop :=
    D17b.ASU.A_j2pBase.j2at en inp w V m mo /\ ATOP = usp - stack_max_size /\ SECRET = entry_secret en /\ valid_argv (in_argv inp)
    /\ target_alloc_limit <= vm_limit (m_vmmaps mo).
                                                                                                                     
                                                                                                  
  Definition HFIT : Prop := valid_sp (en_sp en) /\ valid_envp (in_envp inp) /\
    entry_launch_ok_va Sv48 (mkEntry (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en)) inp.

                                                                                                                      
                                                                                                                        
  Hypothesis DRV : PREM -> forall (Q : Empty_set -> D17b.ASU.MokA.MokLogicA.tassn),
    D17b.ASU.MokA.MokLogicA.mspecT NMAX (fun s mo RNG A k => (s = s0 /\ INV [] s mo RNG A k /\ k = 0) /\ D17b.ASU.MokA.MokLogicFdsA.OPENG (nth 1 argv []) mo) (D17b.ASU.AsanTopDefs.progA RESV argv) Q.
                                                                                                     
                                                                                                                    
                                                                                                              
  Hypothesis OPEN0 : PREM -> D17b.ASU.MokA.MokLogicFdsA.OPENG (nth 1 argv []) mo0.

                                                                                                        
  Hypothesis INV_CORE : PREM ->
    OWNA [] s0 mo0 /\ D17b.ASU.MokA.MokInvA.kall B6 L6 B8 NL0 N0 Y0 (psa_m s0) mo0
    /\ HighWaterA.ahw (psa_m s0) /\ HighWaterA.hw_ok H (psa_m s0)
    /\ D17b.ASU.MokA.MokInvA.secs (psa_m s0) [] = [] /\ 0 <= D17b.ASU.MokA.MokInvA.carved_total (psa_m s0) /\ 0 <= a_nres (psa_m s0)
    /\ 0 <= NA0 /\ 0 <= K_SEC /\ nonlazy_bytes mo0 + Z.of_nat NMAX * page_size <= vm_limit (m_vmmaps mo0).
                                                                       
  Variables (RNG0 : footprint) (A0 : alw).
  Hypothesis INV_FP : PREM -> HFIT ->
    D17b.ASU.MokA.MokInvA.mok_finvy NA0 0 (psa_m s0) [] mo0 RNG0 A0 /\ acct_ok NMAX RNG0 A0 mo0.
                                                             
  Hypothesis MOK_OF : (PREM -> HFIT -> D17b.ASU.MokA.MokA.tsafeA2 NMAX RNG0 A0 (D17b.ASU.AsanTopDefs.t_start en inp V) mo0) ->
    D17b.ASU.MokA.MokA.MOK_A en inp w V m mo.

  Lemma walk_at : PREM -> forall RNG A, INV [] s0 mo0 RNG A 0 ->
    tsafeQ node nstepA (D17b.ASU.MokA.MokA.PhiA NMAX) D17b.ASU.MokA.MokA.fstepS2 D17b.ASU.MokA.MokA.alw_stepA (acct_ok NMAX) RNG A
      (D17b.ASU.AsanTopDefs.t_start en inp V) mo0
      (eQ (fun p RNG' A' mo' => exists k', 0 <= k' /\ (fun _ _ _ _ _ _ => True) (fst p) (snd p) mo' RNG' A' k')).
  Proof. intros HP RNG A HI. exact (DRV HP (fun _ _ _ _ _ _ => True) s0 mo0 RNG A 0 (conj (conj eq_refl (conj HI eq_refl)) (OPEN0 HP))). Qed.

  Theorem mok_top : D17b.ASU.MokA.MokA.MOK_A en inp w V m mo.
  Proof.
    apply MOK_OF. intros HP HF.
    destruct (INV_CORE HP) as (HO & HK & Hhw & Hhk & _).
    destruct (INV_FP HP HF) as (Hfv & Ha).
    eapply D17b.ASU.MokA.MokTopA.tsafeA2_of_walk. apply (walk_at HP).
    split; [exact HO|]. split; [exact HK|]. split; [exact Hfv|]. split; [exact Ha|]. split; [exact Hhw|].
    split; [exact Hhk|]. destruct (INV_CORE HP) as (_ & _ & _ & _ & _ & _ & _ & _ & HKs & _). lia.
  Qed.

  Theorem room_top : D17b.ASU.MokA.MokA.ROOM_A en inp w V m mo.
  Proof using INV_CORE OPEN0 DRV LIM H K_SEC Y0 N0 NA0 NL0 B8 L6 B6 NMAX.
    intros J HAT HSEC Hargv _ HLIM. exists NMAX.                                                            
    assert (HP : PREM) by exact (conj J (conj HAT (conj HSEC (conj Hargv HLIM)))).
    destruct (INV_CORE HP) as (HO & HK & Hhw & Hhk & Hs & Hc & Hn & HNA & HKs & Hroom).
    eapply D17b.ASU.MokA.MokTopA.tglob_of_walk. apply (walk_at HP).
    split; [exact HO|]. split; [exact HK|].
    split; [exact (D17b.ASU.MokA.MokTopA.fp_empty_finvy NA0 _ mo0 HNA Hs Hc Hn)|].
    split; [exact (D17b.ASU.MokA.MokTopA.fp_empty_acct NMAX mo0 Hroom)|]. split; [exact Hhw|]. split; [exact Hhk| clear - HKs Hroom HNA Hs Hc Hn; lia].
  Qed.
End MokFinalA.
