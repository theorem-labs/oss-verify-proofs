                                                                                                                      
                                                                                                               
                                                                       
                                                                                                                   
                                                                                                                      
                                                                                                      
                                                                                                    
                                                                                                                    
                                                                        
                                                                                                                         
                                                                          
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState DeflateApi2 DeflateGz.
Import -(notations) ZIface DeflateState Deflate InflateState DeflateApi2 DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokLogicA MokPrimA MokCapsA MokCapsKitA MokPutLibA MokDefLogA MokRunA MokRunB MokWantD2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DState DslMonad DslPrimD ZHooksD ZArmsD ZArmsGen DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require OIdef. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZArmsDef2.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section ArmsDef2.
  Variable NMAX : nat.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z) (H : Z -> Z).
  Variable OWNA : list (aptr * Z) -> PStateA -> Model -> Prop.
  Variable REQOK : list (aptr * Z) -> Z -> Prop.

  #[local] Notation DS := (dstate aptr zt zobj).
  #[local] Notation MD := (DslMonad.MD PStateA aptr zt zobj).
  #[local] Notation dspecT := (D17b.ASU.MokA.MokLogicA.dspecT NMAX).
  #[local] Notation DINV := (D17b.ASU.MokA.MokLogicA.DINV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA (T:=zt) (Hd:=zobj)).
  #[local] Notation DB := (D17b.ASU.MokA.MokPrimA.DB NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  #[local] Notation VMP := (D17b.ASU.MokA.MokPrimA.VMP NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  #[local] Notation LOGOK := (D17b.ASU.MokA.MokCapsA.LOGOK REQOK).
  #[local] Notation CAPS := D17b.ASU.MokA.MokCapsA.CAPS.
  #[local] Notation capsp := D17b.ASU.MokA.MokCapsA.capsp.
  #[local] Notation flaws := (D17b.ASU.MokA.MokPrimA.flaws REQOK LOGOK).
  #[local] Notation DMAL := (amallocD RESV).
  #[local] Notation ZSTEP := (z_stepD_all DMAL afreeD psa_so set_so_psa).
  #[local] Notation KILLD := (z_killD (zkillD_def DMAL afreeD) (zkillD_inf DMAL afreeD)).
  #[local] Notation FW Xdrv w := (fun d => CAPS Xdrv d /\ D17b.ASU.MokA.MokWantD2.WD w d).

  Hypothesis IOR : D17b.ASU.MokA.MokLogicA.IO_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Hypothesis AMR : D17b.ASU.MokA.MokLogicA.AMALLOC_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK.
  Hypothesis OWNA_so : forall X s v mo, OWNA X s mo -> OWNA X (set_so_psa v s) mo.
  Hypothesis RPR : D17b.ASU.MokA.MokLogicA.REPLAY_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK.
  Hypothesis CVM : D17b.ASU.MokA.MokCapsA.CAPS_VM.
  Hypothesis CSET : D17b.ASU.MokA.MokCapsA.SET_LAW.
  Hypothesis CCLR : D17b.ASU.MokA.MokCapsA.CLR_LAW.
  Hypothesis CZL : D17b.ASU.MokA.MokCapsA.ZLIFT_LAW.
  Hypothesis CAR : D17b.ASU.MokA.MokCapsA.ARENA_LAW REQOK.
  Hypothesis INIT_DEF : forall Xdrv (d : DS) lvl wb ml st a g, CAPS Xdrv d -> D17b.ASU.MokA.MokPrimA.HR d ->
    deflateInit2_m (hooksD req_fa G0) (mkZCall [] 0 zstrm0) lvl Z_DEFLATED wb ml st
      (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, g) ->
    LOGOK Xdrv d (rev (zg_log g))
    /\ forall ps, length ps = D17b.ASU.MokA.MokLogicA.nZA (rev (zg_log g)) -> D17b.ASU.MokA.MokWantD2.IDF Xdrv a (D17b.ASU.MokA.MokPrimA.rplay d (rev (zg_log g)) ps (zg_tick g)).
                                                                                                                        
                                                                                                               
                                                                                 
  Definition CDF (Xdrv : list (aptr * Z)) (a : option deflate_state * Z) (d : DS) : Prop :=
    match fst a with
    | Some dd => snd a = Z_OK /\ OIdef.OI_D (ZO_def zstrm0 dd) /\ capsp Xdrv (LibInvD.def_blks dd) d
    | None => CAPS Xdrv d
    end.
  Hypothesis COPY_DEF : forall Xdrv (d : DS) z ds a g, CAPS Xdrv d -> D17b.ASU.MokA.MokWantD2.TB d -> OIdef.OI_D (ZO_def z ds) ->
    Api14.deflateCopy14_m (hooksD req_fa G0) ds (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, g) ->
    LOGOK Xdrv d (rev (zg_log g))
    /\ forall ps, length ps = D17b.ASU.MokA.MokLogicA.nZA (rev (zg_log g)) -> CDF Xdrv a (D17b.ASU.MokA.MokPrimA.rplay d (rev (zg_log g)) ps (zg_tick g)).

                                                                                                                     
  Lemma DB_acct : forall Xdrv kb c F d s mo RNG A k, DB Xdrv kb c F d s mo RNG A k -> acct_ok NMAX RNG A mo.
  Proof. intros Xdrv kb c F d s mo RNG A k HB. eapply D17b.ASU.MokA.MokPrimA.DB_acct. exact HB. Qed.
  Lemma FLC : forall Xdrv, flaws Xdrv (CAPS Xdrv).
  Proof. intros Xdrv. eapply D17b.ASU.MokA.MokCapsKitA.flaws_CAPS; eassumption. Qed.
  Lemma CAPS_vm : forall Xdrv, D17b.ASU.MokA.MokPrimA.vstable (CAPS Xdrv).
  Proof. intros Xdrv. destruct (FLC Xdrv) as [Hv _ _ _ _ _]. exact Hv. Qed.
  Lemma FW_vm : forall Xdrv w, D17b.ASU.MokA.MokPrimA.vstable (FW Xdrv w).
  Proof.
    intros Xdrv w d d' [HC HW] Hv. split; [exact (CAPS_vm Xdrv _ _ HC Hv)|].
    destruct w as [[[[slot hn] z] ds]|]; [| exact I]. destruct Hv as (_ & _ & _ & Hh & _). cbn in HW |- *. rewrite Hh. exact HW.
  Qed.

                                     
  Lemma dspecT_fact {X} (Pp : Prop) (m : MD X) (P : DS -> D17b.ASU.MokA.MokLogicA.tassn) Q :
    (forall d s mo RNG A k, P d s mo RNG A k -> Pp) -> (Pp -> dspecT P m Q) -> dspecT P m Q.
  Proof. intros HPp Hm d s mo RNG A k HP. exact (Hm (HPp _ _ _ _ _ _ HP) d s mo RNG A k HP). Qed.

                                                                       
  Lemma WD_oid : forall Xdrv slot hn z ds d, CAPS Xdrv d -> D17b.ASU.MokA.MokWantD2.WD (Some (slot, hn, z, ds)) d ->
    OIdef.OI_D (ZO_def z ds).
  Proof.
    intros Xdrv slot hn z ds d HC HW. cbn in HW.
    destruct (D17b.ASU.MokA.MokCapsKitA.slot_in Xdrv [] d slot (ZO_def z ds) HC) as [_ Ho]; [rewrite HW; reflexivity| exact Ho].
  Qed.

                                                                           
  Lemma store_same_T : forall slot hn z ds z' ds' hn' Xdrv kb c,
    LibInvD.def_blks ds' = LibInvD.def_blks ds -> OIdef.OI_D (ZO_def z' ds') ->
    dspecT (DB Xdrv kb c (FW Xdrv (Some (slot, hn, z, ds)))) (hstore (St:=PStateA) (ptr:=aptr) slot K_DEF (ZO_def z' ds') hn')
           (fun _ => DB Xdrv kb c (CAPS Xdrv)).
  Proof.
    intros slot hn z ds z' ds' hn' Xdrv kb c Hb Ho. unfold hstore. apply D17b.ASU.MokA.MokLogicA.dspecT_modify.
    intros d s mo RNG A k (HD & (HC & HW) & H1 & H2). split; [exact (D17b.ASU.MokA.MokPrimA.DINV_acct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD)|].
    split; [apply (D17b.ASU.MokA.MokPrimA.DINV_blocks _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD); reflexivity|].
    split; [| split; assumption].
    cbn in HW. destruct (D17b.ASU.MokA.MokCapsKitA.slot_in Xdrv [] d slot (ZO_def z ds) HC) as [Hi _]; [rewrite HW; reflexivity|].
    apply (CSET Xdrv [] [] d slot {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := hn' |} HC Hi).
    - intros Hk. cbn in Hk. discriminate Hk.
    - exact Ho.
    - intros bs [E|E]; discriminate E.
    - unfold D17b.ASU.MokA.MokCapsA.slotA. rewrite HW. cbn [h_p LibInvD.obj_blks]. rewrite Hb. apply Permutation_refl.
  Qed.

  Lemma VMP_hd_get : forall id, VMP (hd_get (St:=PStateA) (ptr:=aptr) id).
  Proof.
    intros id. unfold hd_get. apply D17b.ASU.MokA.MokPrimA.VMP_bind; [apply D17b.ASU.MokA.MokPrimA.VMP_tget|]. intros t. apply D17b.ASU.MokA.MokPrimA.VMP_ret'.
  Qed.

                                                     
  Ltac vstep F HF :=
    lazymatch goal with
    | |- D17b.ASU.MokA.MokLogicA.dspecT _ _ (bindD ?m _) _ =>
        eapply D17b.ASU.MokA.MokLogicA.dspecT_bind;
        [ first [ exact (D17b.ASU.MokA.MokPrimA.VMP_choice NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ _ _ _ F HF)
                | exact (D17b.ASU.MokA.MokPrimA.VMP_u16 NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ _ _ F HF)
                | exact (D17b.ASU.MokA.MokPrimA.VMP_u32 NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ _ _ F HF)
                | exact (D17b.ASU.MokA.MokPrimA.VMP_flag NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ _ _ F HF)
                | exact (D17b.ASU.MokA.MokPrimA.VMP_tget NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ _ _ F HF)
                | exact (D17b.ASU.MokA.MokPrimA.VMP_bounded NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ _ _ _ _ F HF)
                | exact (D17b.ASU.MokA.MokPrimA.VMP_stage NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ _ _ _ _ F HF)
                | exact (D17b.ASU.MokA.MokPrimA.VMP_note NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so _ _ _ _ _ F HF)
                | exact (D17b.ASU.MokA.MokPrimA.VMP_report NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so _ _ _ _ _ _ _ F HF)
                | exact (VMP_hd_get _ _ _ _ F HF) ]
        | intros ?]
    end.

  Lemma ret_end {X} (a : X) Xdrv kb c F : c >= 0 -> (forall d, F d -> CAPS Xdrv d) ->
    dspecT (DB Xdrv kb c F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret a) (fun _ => DB Xdrv kb 0 (CAPS Xdrv)).
  Proof. intros Hc HF. apply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| exact HF]. Qed.

  Lemma want_def_at : forall Xdrv kb,
    dspecT (DB Xdrv kb 8 (fun d => CAPS Xdrv d /\ D17b.ASU.MokA.MokPrimA.HR d)) (want_def DMAL afreeD psa_so set_so_psa)
           (fun w => DB Xdrv kb (3 + match w with Some _ => 1 | None => 0 end) (FW Xdrv w)).
  Proof.
    intros Xdrv kb. eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq;
      [apply (D17b.ASU.MokA.MokWantD2.want_def_T NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR OWNA_so CVM CSET CCLR CZL CAR RPR INIT_DEF
                Xdrv kb 3); lia| |].
    - intros d s mo RNG A k HB. exact HB.
    - intros w d s mo RNG A k (HD & (HF & _) & H1 & H2). split; [exact HD| split; [exact HF| split; assumption]].
  Qed.

                                                                                                                     
                                        
  Theorem ARM_T_11 : D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 ZSTEP 11%N.
  Proof.
    eapply (D17b.ASU.MokA.MokPrimA.ARM_T_of_DB NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 0); [lia| lia|]. intros Xdrv kb.
    cbn [z_stepD_all]. unfold op_def_query.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply want_def_at| intros w].
    vstep (FW Xdrv w) (FW_vm Xdrv w). cbv zeta.
    destruct w as [[[[slot hn] z] ds]|]; [| apply ret_end; [lia| intros d [HC _]; exact HC]].
    destruct (deflatePending14_m ds) as [[rc0 pending] bits].
    vstep (FW Xdrv (Some (slot, hn, z, ds))) (FW_vm Xdrv (Some (slot, hn, z, ds))).
    vstep (FW Xdrv (Some (slot, hn, z, ds))) (FW_vm Xdrv (Some (slot, hn, z, ds))).
    apply ret_end; [lia| intros d [HC _]; exact HC].
  Qed.

                             
  Theorem ARM_T_13 : D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 ZSTEP 13%N.
  Proof.
    eapply (D17b.ASU.MokA.MokPrimA.ARM_T_of_DB NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 0); [lia| lia|]. intros Xdrv kb.
    cbn [z_stepD_all]. unfold op_def_reset_r2.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply want_def_at| intros w].
    destruct w as [[[[slot hn] z] ds]|]; [| apply ret_end; [lia| intros d [HC _]; exact HC]].
    set (W := Some (slot, hn, z, ds)).
    apply (dspecT_fact (OIdef.OI_D (ZO_def z ds))); [intros d s mo RNG A k (_ & (HC & HW) & _); exact (WD_oid Xdrv slot hn z ds d HC HW)|].
    intros Ho.
                                                                                                                               
    destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [ds' zr] eqn:E.
    destruct (ZArmsDef2.reset_facts true ds (mkZCall [] 0 z) ds' zr E Ho) as [Hb Ho'].
    cbv zeta.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (store_same_T slot hn z ds (zr_strm zr) ds' _ Xdrv kb 4 Hb Ho')| intros u].
    vstep (CAPS Xdrv) (CAPS_vm Xdrv). apply ret_end; [lia| intros d HC; exact HC].
  Qed.
                                                                                           
  Theorem ARM_T_9 : D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 ZSTEP 9%N.
  Proof.
    eapply (D17b.ASU.MokA.MokPrimA.ARM_T_of_DB NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 0); [lia| lia|]. intros Xdrv kb.
    cbn [z_stepD_all]. unfold op_def_prime.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply want_def_at| intros w].
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind;
      [exact (D17b.ASU.MokA.MokPrimA.VMP_choice NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ _ _ _ (FW Xdrv w) (FW_vm Xdrv w))| intros bb].
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind;
      [exact (D17b.ASU.MokA.MokPrimA.VMP_u16 NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ _ _ (FW Xdrv w) (FW_vm Xdrv w))| intros value].
    cbv zeta.
    destruct w as [[[[slot hn] z] ds]|]; [| apply ret_end; [lia| intros d [HC _]; exact HC]].
    apply (dspecT_fact (OIdef.OI_D (ZO_def z ds))); [intros d s mo RNG A k (_ & (HC & HW) & _); exact (WD_oid Xdrv slot hn z ds d HC HW)|].
    intros Ho.
    destruct (deflatePending14_m ds) as [[r0 pending0] b0]. cbv beta iota.
    destruct (negb (Z.land hn DEF_USED =? 0) || negb (pending0 =? 0))%bool.
    - destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [dsr zr] eqn:Er.
      destruct (ZArmsDef2.reset_facts true ds (mkZCall [] 0 z) dsr zr Er Ho) as [Hb1 Ho1]. cbv beta iota.
      lazymatch goal with |- D17b.ASU.MokA.MokLogicA.dspecT _ _ (if ?b then _ else _) _ => destruct b end.
      + eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (store_same_T slot hn z ds (zr_strm zr) dsr hn Xdrv kb 4 Hb1 Ho1)| intros u].
        apply ret_end; [lia| intros d HC; exact HC].
      + destruct (Api14.deflatePrime14_m dsr (Z.of_N bb) value) as [ds2 rc2] eqn:Ep.
        destruct (ZArmsDef2.prime_facts dsr (Z.of_N bb) value ds2 rc2 Ep Ho1) as [Hb2 Ho2].
        destruct (deflatePending14_m ds2) as [[r3 pending] pbits]. cbv beta iota.
        eapply D17b.ASU.MokA.MokLogicA.dspecT_bind;
          [apply (store_same_T slot hn z ds (zr_strm zr) ds2 _ Xdrv kb 4); [rewrite Hb2; exact Hb1| exact Ho2]| intros u].
        vstep (CAPS Xdrv) (CAPS_vm Xdrv). apply ret_end; [lia| intros d HC; exact HC].
    - cbv beta iota.
      lazymatch goal with |- D17b.ASU.MokA.MokLogicA.dspecT _ _ (if ?b then _ else _) _ => destruct b end.
      + eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (store_same_T slot hn z ds z ds hn Xdrv kb 4 eq_refl Ho)| intros u].
        apply ret_end; [lia| intros d HC; exact HC].
      + destruct (Api14.deflatePrime14_m ds (Z.of_N bb) value) as [ds2 rc2] eqn:Ep.
        destruct (ZArmsDef2.prime_facts ds (Z.of_N bb) value ds2 rc2 Ep Ho) as [Hb2 Ho2].
        destruct (deflatePending14_m ds2) as [[r3 pending] pbits]. cbv beta iota.
        eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (store_same_T slot hn z ds z ds2 _ Xdrv kb 4 Hb2 Ho2)| intros u].
        vstep (CAPS Xdrv) (CAPS_vm Xdrv). apply ret_end; [lia| intros d HC; exact HC].
  Qed.

                                                                           
  Theorem ARM_T_10 : D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 ZSTEP 10%N.
  Proof.
    eapply (D17b.ASU.MokA.MokPrimA.ARM_T_of_DB NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 0); [lia| lia|]. intros Xdrv kb.
    cbn [z_stepD_all]. unfold op_def_push_r2.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply want_def_at| intros w].
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind;
      [exact (D17b.ASU.MokA.MokPrimA.VMP_tget NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ _ _ (FW Xdrv w) (FW_vm Xdrv w))| intros t].
    destruct w as [[[[slot hn] z] ds]|]; [| apply ret_end; [lia| intros d [HC _]; exact HC]].
    set (W := Some (slot, hn, z, ds)).
    apply (dspecT_fact (OIdef.OI_D (ZO_def z ds))); [intros d s mo RNG A k (_ & (HC & HW) & _); exact (WD_oid Xdrv slot hn z ds d HC HW)|].
    intros Ho.
    lazymatch goal with |- D17b.ASU.MokA.MokLogicA.dspecT _ _ (if ?b then _ else _) _ => destruct b end;
      [apply ret_end; [lia| intros d [HC _]; exact HC]|].
    vstep (FW Xdrv W) (FW_vm Xdrv W). vstep (FW Xdrv W) (FW_vm Xdrv W). vstep (FW Xdrv W) (FW_vm Xdrv W).
    cbv zeta. vstep (FW Xdrv W) (FW_vm Xdrv W).
    lazymatch goal with |- context [deflate_gm ?g ds ?zc ?fl] =>
      destruct (deflate_gm g ds zc fl) as [ds' zr] eqn:Ed;
      destruct (ZArmsDef2.push_facts g ds zc fl ds' zr Ed Ho) as [Hb Ho'] end.
    cbv beta iota zeta.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (store_same_T slot hn z ds (zr_strm zr) ds' _ Xdrv kb 4 Hb Ho')| intros u].
    vstep (CAPS Xdrv) (CAPS_vm Xdrv). vstep (CAPS Xdrv) (CAPS_vm Xdrv).
    unfold note_counters. vstep (CAPS Xdrv) (CAPS_vm Xdrv).
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind.
    { unfold note_msg. lazymatch goal with |- D17b.ASU.MokA.MokLogicA.dspecT _ _ (if ?b then _ else _) _ => destruct b end;
        [exact (D17b.ASU.MokA.MokPrimA.VMP_note NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so _ _ _ _ _ (CAPS Xdrv) (CAPS_vm Xdrv))
        |exact (D17b.ASU.MokA.MokPrimA.VMP_report NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so _ _ _ _ _ _ _ (CAPS Xdrv) (CAPS_vm Xdrv))]. }
    intros u'.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind;
      [apply (D17b.ASU.MokA.MokPrimA.keep_DB NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK LOGOK AMR RPR K_ZBUF _ Xdrv kb 3 (CAPS Xdrv));
         [lia| exact (FLC Xdrv)| discriminate]| intros u''].
    apply ret_end; [lia| intros d HC; exact HC].
  Qed.
                                                                                              
  Lemma CDF_vm : forall Xdrv a, D17b.ASU.MokA.MokPrimA.vstable (CDF Xdrv a).
  Proof.
    intros Xdrv [[dd|] rc0] d d' HI Hv; cbn [CDF fst snd] in HI |- *.
    - destruct HI as (Hr & Ho & HC). split; [exact Hr| split; [exact Ho| eapply D17b.ASU.MokA.MokCapsKitA.flaws_vm; eassumption]].
    - exact (CAPS_vm Xdrv _ _ HI Hv).
  Qed.

  Theorem ARM_T_12 : D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 ZSTEP 12%N.
  Proof.
    eapply (D17b.ASU.MokA.MokPrimA.ARM_T_of_DB NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 0); [lia| lia|]. intros Xdrv kb.
    cbn [z_stepD_all]. unfold op_def_copy.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind;
      [apply (D17b.ASU.MokA.MokWantD2.want_def_T NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR OWNA_so CVM CSET CCLR CZL CAR RPR
                INIT_DEF Xdrv kb 3); lia| intros w].
    destruct w as [[[[slot hn] z] ds]|]; [| apply ret_end; [lia| intros d [[HC _] _]; exact HC]].
    apply (dspecT_fact (OIdef.OI_D (ZO_def z ds))); [intros d s mo RNG A k (_ & ((HC & HW) & _) & _); exact (WD_oid Xdrv slot hn z ds d HC HW)|].
    intros Ho.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb 4 (fun d => CAPS Xdrv d /\ D17b.ASU.MokA.MokWantD2.TB d)).
    { eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq;
        [apply (D17b.ASU.MokA.MokRunB.zalloc_G NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK LOGOK AMR SIZEOF_z_stream Xdrv kb
                  4 (CAPS Xdrv) D17b.ASU.MokA.MokWantD2.TB); [lia| exact (FLC Xdrv)| intros p d Ht; exact Ht]| |].
      - intros d s mo RNG A k (HD & ((HC & _) & Ht) & H1 & H2). rewrite D17b.ASU.MokA.MokWantD2.kinc_stream, Z.add_0_r.
        split; [split; [exact HD| split; [exact HC| split; assumption]]| exact Ht].
      - intros a d s mo RNG A k ((HD & HC & H1 & H2) & Ht). split; [exact HD| split; [split; [exact HC| exact Ht]| split; assumption]]. }
    intros ok. destruct (negb ok); [apply ret_end; [lia| intros d [HC _]; exact HC]|].
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind.
    { apply D17b.ASU.MokA.MokPrimA.dspecT_pt. intros d0.
      eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq;
        [eapply (D17b.ASU.MokA.MokWantD2.ZLA NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK RPR _ req_fa G0 _ Xdrv kb 0 4 d0
                   (CAPS Xdrv d0 /\ D17b.ASU.MokA.MokWantD2.TB d0) (fun _ => 0) (CDF Xdrv) (Z.le_refl 0))| |].
      - intros [HC Ht] ans gh E. cbv beta in E. destruct (COPY_DEF Xdrv d0 z ds ans gh HC Ht Ho E) as [HL HF].
        pose proof (D17b.ASU.MokA.MokDefLogA.deflateCopy_nlarge _ _ _ _ _ _ E) as Hn. rewrite <- D17b.ASU.MokA.MokPrimA.nlarge_rev in Hn.
        split; [exact HL| split; [lia| split; [lia| exact HF]]].
      - intros d s mo RNG A k (-> & HD & (HC & Ht) & H1 & H2). split; [reflexivity|]. split; [split; [exact HC| exact Ht]|].
        split; [exact HD| split; lia].
      - intros ra d s mo RNG A k HB. exact HB. }
    intros [od rc0]. cbv beta iota.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind.
    { exact (D17b.ASU.MokA.MokPrimA.VMP_note NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so Lz _ Xdrv kb (0 + 0) _ (CDF_vm Xdrv (od, rc0))). }
    intros u. destruct od as [dd|]; cbn [fst snd CDF].
    - lazymatch goal with |- D17b.ASU.MokA.MokLogicA.dspecT _ _ (if ?b then _ else _) _ => destruct b eqn:Erc end.
      + eapply D17b.ASU.MokA.MokLogicA.dspecT_bind.
        { eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq with (P := fun d s mo RNG A k =>
              (rc0 = Z_OK /\ OIdef.OI_D (ZO_def z dd)) /\ DB Xdrv kb (0 + 0) (capsp Xdrv (LibInvD.def_blks dd)) d s mo RNG A k);
            [| intros d s mo RNG A k (HD & (Hr & Ho' & HC) & H1 & H2); split; [split; [exact Hr| exact Ho']| split; [exact HD| split; [exact HC| split; assumption]]]
             | intros ra d s mo RNG A k HB; exact HB].
          apply D17b.ASU.MokA.MokPrimA.dspecT_pure_pre. intros [_ Ho'].
          eapply D17b.ASU.MokA.MokPutLibA.hput_lib_caps_DB; first [eassumption| lia| discriminate| reflexivity| (cbn [LibInvD.obj_blks]; apply Permutation_refl)]. }
        intros slot2. apply ret_end; [lia| intros d [HC _]; exact HC].
      + apply D17b.ASU.MokA.MokPrimA.dspecT_false. intros d s mo RNG A k (_ & (Hr & _) & _). cbn [snd] in Hr. rewrite Hr in Erc. discriminate Erc.
    - apply ret_end; [lia| intros d HC; exact HC].
  Qed.
End ArmsDef2.
