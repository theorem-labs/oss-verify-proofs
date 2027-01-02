                                                                                                                                                                                                                                                                           
                                  
                                  
                                  
                                  
                                  
                                  
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.World Require Import Tgt_checksum_fuzzer_dsl_asan_ubsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import PropExec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import ShapeAlgU2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import SpinAlgU2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AgentLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AsanAcct. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanAcctImages. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymExec3Sound. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import AxSymRun3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanSound. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanSound2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanPlanImages. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanInit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanNodesIface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanNodesMmA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanNodesMmB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import SumsAsanClose. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanNodesStartX. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanNodesStartXAsan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanNodesWJoin. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanStartup. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupPlanAsan. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupPlan2Asan.
                                                                                                                
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanHoleStates. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanHSChains. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanStartupCertNA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanStartupCertNC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanStartupCertN2f. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanStartupCertN2t. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import AsanCertBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupHSAsanNf. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupHSAsanNt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupHSAsanNf2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require Import StartupHSAsanNt2.
                                  
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanTailLift.                           
Unset Lia Cache.
Import ListNotations.
Import AX2. Import AX2S. Import AP. Import APS.
Open Scope Z_scope.

                                  
Fixpoint holes_only (s : shape) : bool :=
  match s with
  | SHole _ => true
  | SCase _ _ a b => holes_only a && holes_only b
  | SAlt2 a b => holes_only a && holes_only b
  | _ => false
  end.

Section Boot.
                                                                                                   
  Variables (sp brk0 mbase : word) (inp : ProcInput) (draw : EntryDraw).
  Variable lim : Z.                                     
  Hypothesis Hlim : AsanInit.LIMIT <= lim.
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
  Local Notation V := (vdso_segments (in_kernel inp) sp mbase).                                                

  #[local] Notation SINV := (SINV0 BOTH APH sp brk0 mbase inp draw).
  #[local] Notation argH := (argH0 sp inp draw).
  #[local] Notation E0a := (AsanInit.E0 BOTH APH sp brk0 mbase inp draw).
  #[local] Notation LIM := AsanInit.LIMIT.

                                    
  Variable H : env -> Fs.Fs -> TSet.
  Hypothesis H_agree : forall E E' fs', env_agree NX0 E E' -> H E fs' = H E' fs'.
  Hypothesis H_nil : forall E fs', H E fs' [].
  Hypothesis MAIN : holes_stmt ASEGS V BOTH LIM (AHC.HS2 r) SINV argH (fun _ => H) fsys.                                            

  Let AH := argH0_high sp brk0 mbase inp draw Hsp Hva Hve LOK.
  Let AH2 := argH0_high2 BOTH APH sp brk0 mbase inp draw Hsp Hva Hve LOK.
  Let AA := argH0_agree sp inp draw.
  Let SF := SINV0_frame BOTH APH sp brk0 mbase inp draw.
  Let SA := SINV0_agree BOTH APH sp brk0 mbase inp draw.

                                    
  Definition HH (h : nat) (E : env) (fs' : Fs.Fs) : TSet := H E fs'.
  Lemma HH_agree : forall h E E' fs', env_agree NX0 E E' -> HH h E fs' = HH h E' fs'.
  Proof. intros. unfold HH. apply H_agree. assumption. Qed.
  Lemma HH_nil : forall h E fs', HH h E fs' [].
  Proof. intros. unfold HH. apply H_nil. Qed.

                                    
  Lemma sd_allH : forall E fs' s, holes_only s = true -> t_eq (sd HH t_nil E fs' s) (H E fs').
  Proof.
    assert (ID : forall X Y Z : TSet, Z [] -> t_eq X Z -> t_eq Y Z -> t_eq (t_alt2 X Y) Z).
    { intros X Y Z HZ HX HY tr. unfold t_alt2. specialize (HX tr). specialize (HY tr). tauto. }
    intros E fs' s. induction s as [| |fd ps s IH|a IHa b IHb|e mid a IHa b IHb|h|]; cbn [holes_only sd]; intros Hs; try discriminate.
    - apply andb_prop in Hs as [Ha Hb]. apply ID; [apply H_nil | exact (IHa Ha) | exact (IHb Hb)].
    - apply andb_prop in Hs as [Ha Hb]. destruct (_ <=? _); [exact (IHa Ha) | exact (IHb Hb)].
    - unfold HH. apply t_eq_refl.
  Qed.

                                    
  Section Seg.
    Variable nx : nat.
    Hypothesis Hnx : (NX0 <= nx)%nat.
    Lemma env_agree_nx : forall E E', env_agree nx E E' -> env_agree NX0 E E'.
    Proof. intros E E' [Hag Hb]. split; [|exact Hb]. intros n Hn. apply Hag. lia. Qed.
    Let AAn : forall E E' (a : word), env_agree nx E E' -> argH E a = argH E' a :=
      fun E E' a Hag => AA E E' a (env_agree_nx E E' Hag).
    Let SAn : forall E E' M, env_agree nx E E' -> SINV E M -> SINV E' M :=
      fun E E' M Hag => SA E E' M (env_agree_nx E E' Hag).

                                      
    Lemma seg_sound : forall (IT : itab) (IT_ok : itab_sound ASEGS IT) (HSn : nat -> option acs) (FUEL BFUEL KC : nat)
                             (p : plan) (start : acs) (shp : shape),
      holes_stmt ASEGS V BOTH LIM HSn SINV argH HH fsys ->
      check ASEGS IT BOTH nx LIM (XNS ASEGS BOTH nx LIM) XE0 XB0 HSn KC BFUEL FUEL None start p = COk shp ->
      holes_only shp = true ->
      forall E R FULL model, cs_ok ASEGS BOTH LIM SINV argH fsys E start R FULL model ->
        srealizes (ASEGS ++ V) (cfg_of (ASEGS ++ V) R (pc start) FULL model) (H E (m_fs model)).
    Proof.
      intros IT IT_ok HSn FUEL BFUEL KC p start shp HSOUND CERT Hshp E R FULL model HC.
      pose proof (check_sound ASEGS V (vdso_nx_tl _ _ _) IT IT_ok BOTH nx Hnx LIM HSn (XNS ASEGS BOTH nx LIM) XE0 XB0
                asan_wx asan_in_hull asan_hull_ok asan_shadow_ok SINV argH AH AAn SF SAn
                HH (fun h E1 E2 fs' Hag => HH_agree h E1 E2 fs' (env_agree_nx E1 E2 Hag)) HH_nil fsys KC
                (AsanNodesMmB.node_sys_sound ASEGS V BOTH nx LIM SINV argH fsys asan_res_len asan_hull_ok asan_shadow_ok AH2 AAn SF SAn)
                (AsanNodesMmB.node_brk2_sound ASEGS V BOTH nx LIM SINV argH fsys asan_in_hull asan_res_len asan_hull_ok asan_shadow_ok AH AH2 SF)
                (node_mmap2_sound_OBL ASEGS V BOTH nx LIM SINV argH fsys asan_in_hull asan_res_len asan_res_hull asan_hull_ok asan_shadow_ok asan_hull_cov AH AH2 AAn SF SAn)
                (node_mmapin_sound_OBL ASEGS V BOTH nx LIM SINV argH fsys asan_in_hull asan_res_len asan_res_hull asan_hull_ok asan_shadow_ok asan_hull_cov AH AH2 AAn SF SAn)
                (node_mprotect2_sound_OBL ASEGS V BOTH nx LIM SINV argH fsys asan_in_hull asan_res_len asan_res_hull asan_hull_ok asan_shadow_ok asan_hull_cov AH AH2 AAn SF SAn)
                (AsanNodesMmB.node_exit_sound ASEGS V BOTH LIM SINV argH fsys)
                (asan_node_x_sound_all sp brk0 mbase inp draw fsys V (vdso_nx_tl _ _ _) Hsp Hva Hve LOK SINV (fun E M HH0 => HH0) SF nx Hnx SAn)
                (node_join_sound ASEGS V BOTH nx LIM SINV argH fsys)
                (XNS_sound ASEGS V BOTH nx LIM SINV argH fsys AAn SAn asan_in_hull asan_hull_ok asan_shadow_ok AH AH2) (XE0_sound _ _ _ _ _ _ _ _) (XB0_sound _ _ _ _ _ _ _ _)
                HSOUND FUEL BFUEL None p start shp CERT
                E R FULL model t_nil HC I eq_refl) as R0.
      eapply srz_conseq; [exact R0 | apply sd_allH; exact Hshp].
    Qed.

                                      
    Lemma seg_holes : forall (HSp : nat -> option acs) (h0 : nat) (start : acs),
      (forall h ch, HSp h = Some ch -> h = h0 /\ ch = start) ->
      (forall E R FULL model, cs_ok ASEGS BOTH LIM SINV argH fsys E start R FULL model ->
         srealizes (ASEGS ++ V) (cfg_of (ASEGS ++ V) R (pc start) FULL model) (H E (m_fs model))) ->
      holes_stmt ASEGS V BOTH LIM HSp SINV argH HH fsys.
    Proof.
      intros HSp h0 start Hone Hseg h ch Hh E R FULL model HC. destruct (Hone h ch Hh) as [-> ->]. unfold HH. exact (Hseg E R FULL model HC).
    Qed.
  End Seg.

                                                                                             
  Lemma hs_get_one : forall m k, map fst m = [k] -> forall h ch, AHS.hs_get m h = Some ch -> h = k /\ ch = AHS.get0 m k.
  Proof.
    intros [|[k' c] [|p rm]] k Hm h ch Hh; cbn in Hm; try discriminate.
    injection Hm as <-. cbn in Hh. unfold AHS.get0. cbn. rewrite Nat.eqb_refl.
    destruct (Nat.eqb h k') eqn:E; [|discriminate]. apply Nat.eqb_eq in E. injection Hh as <-. split; [exact E | reflexivity].
  Qed.
  Lemma keysA : forall b : bool, map fst (if b then HSA_t else HSA_f) = [10%nat].
  Proof. intros [|]; vm_compute; reflexivity. Qed.
  Lemma keysB : forall b : bool, map fst (if b then HSB_t else HSB_f) = [11%nat].
  Proof. intros [|]; vm_compute; reflexivity. Qed.
  Lemma keysC : forall b : bool, map fst (if b then HSC_t else HSC_f) = [12%nat].
  Proof. intros [|]; vm_compute; reflexivity. Qed.
  Lemma keysD : forall b : bool, map fst (if b then HSD_t else HSD_f) = [0%nat].
  Proof. intros [|]; vm_compute; reflexivity. Qed.

  Lemma S2_sound : holes_stmt ASEGS V BOTH LIM (AHC.HSD r) SINV argH HH fsys.
  Proof.
    apply (seg_holes (AHC.HSD r) 0%nat (AHC.st2 r)); [exact (hs_get_one _ _ (keysD r)) |].
    apply (seg_sound 453 cb_nx2 AHS.IT2n cb_IT2n_ok (AHC.HS2 r) 3000 400048 0 startup2_plan (AHC.st2 r) shape2);
      [| exact (cb_cert2 r) | reflexivity].
    intros h ch Hh E R FULL model HC. unfold HH. exact (MAIN h ch Hh E R FULL model HC).
  Qed.
  Lemma D_sound : holes_stmt ASEGS V BOTH LIM (AHC.HSC r) SINV argH HH fsys.
  Proof.
    apply (seg_holes (AHC.HSC r) 12%nat (AHC.stD r)); [exact (hs_get_one _ _ (keysC r)) |].
    apply (seg_sound 394 cb_nxD AHS.ITDn cb_ITDn_ok (AHC.HSD r) 3000 400048 0 startup_plan_segC (AHC.stD r) shapeD);
      [exact S2_sound | exact (cb_certD r) | reflexivity].
  Qed.
  Lemma C_sound : holes_stmt ASEGS V BOTH LIM (AHC.HSB r) SINV argH HH fsys.
  Proof.
    apply (seg_holes (AHC.HSB r) 11%nat (AHC.stC r)); [exact (hs_get_one _ _ (keysB r)) |].
    apply (seg_sound 344 cb_nxC AHS.ITCn cb_ITCn_ok (AHC.HSC r) 3000 400048 0 startup_plan_segB (AHC.stC r) shapeC);
      [exact D_sound | exact (cb_certC r) | reflexivity].
  Qed.
  Lemma B_sound : holes_stmt ASEGS V BOTH LIM (AHC.HSA r) SINV argH HH fsys.
  Proof.
    apply (seg_holes (AHC.HSA r) 10%nat (AHC.stB r)); [exact (hs_get_one _ _ (keysA r)) |].
    apply (seg_sound 207 cb_nxB AHS.ITBn cb_ITBn_ok (AHC.HSB r) 3000 400048 0 startup_plan_segA (AHC.stB r) shapeB);
      [exact C_sound | exact (cb_certB r) | reflexivity].
  Qed.

                                    
  Theorem asan_boot_shape :
    srealizes (run_segments ASEGS inp sp mbase) (init_config (run_segments ASEGS inp sp mbase) Tgt_checksum_fuzzer_dsl_asan_ubsan.M.init_pc APH sp brk0 mbase draw lim inp)
              (sd HH t_nil E0a fs shapeA).
  Proof.
    exact (asan_startup sp brk0 mbase inp draw lim Hlim Hsp Hbrk Hmb Hva Hve VLAUNCH LOK Huid Hhw
             AHS.IT0n cb_IT0n_ok (AHC.HSA r) startup_plan shapeA 0 400048 3000 (cb_certA r) HH HH_agree HH_nil B_sound).
  Qed.

                                    
  Theorem asan_boot :
    srealizes (run_segments ASEGS inp sp mbase) (init_config (run_segments ASEGS inp sp mbase) Tgt_checksum_fuzzer_dsl_asan_ubsan.M.init_pc APH sp brk0 mbase draw lim inp)
              (H E0a fs).
  Proof. eapply srz_conseq; [exact asan_boot_shape | apply sd_allH; reflexivity]. Qed.
End Boot.
