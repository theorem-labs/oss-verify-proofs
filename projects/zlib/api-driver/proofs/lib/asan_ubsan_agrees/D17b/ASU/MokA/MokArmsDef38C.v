                                                                           
                                                                                                                       
                                                                         
                                                                                                                     
                                                                                        
                                                                      
                                                                                                                   
                                                                                         
                                                                                                                      
                                                                                                           
                                                                                                               
                                                                                                                                                
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState DeflateApi2 DeflateGz GzHeader.
Import -(notations) ZIface DeflateState Deflate InflateState DeflateApi2 DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokLogicA MokPrimA MokCapsA MokCapsKitA MokPutLibA MokDefLogA MokRunA MokRunB MokWantD2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DState DslMonad DslPrimD ZHooksD ZArmsD ZArmsGen DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require OIdef. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require ZArmsDef2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require KitFacts.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Lemma nthN_set_in {A} : forall (l : list A) i v d, (N.to_nat i < length l)%nat -> nthN i (set_nthN i l v) d = v.
Proof.
  intros l i v d Hi. transitivity (nthN i (set_nthN i l v) v); [|apply D17b.ASU.MokA.MokPrimA.nthN_set_same].
  rewrite !KitFacts.nthN_nth. apply nth_indep. rewrite KitFacts.length_set_nthN. exact Hi.
Qed.

Section ArmsDef38C.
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
  #[local] Notation F0 Xdrv := (fun d => CAPS Xdrv d /\ D17b.ASU.MokA.MokPrimA.HR d).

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

                                                                                                                     
                                                            
  Lemma DB_acct : forall Xdrv kb c F d s mo RNG A k, DB Xdrv kb c F d s mo RNG A k -> acct_ok NMAX RNG A mo.
  Proof. intros Xdrv kb c F d s mo RNG A k HB. eapply D17b.ASU.MokA.MokPrimA.DB_acct. exact HB. Qed.
  Lemma FLC : forall Xdrv, flaws Xdrv (CAPS Xdrv).
  Proof. intros Xdrv. eapply D17b.ASU.MokA.MokCapsKitA.flaws_CAPS; eassumption. Qed.
  Lemma FLP : forall Xdrv P, (length P <= 10)%nat -> flaws Xdrv (capsp Xdrv P).
  Proof. intros Xdrv P HP. eapply D17b.ASU.MokA.MokCapsKitA.flaws_capsp; eassumption. Qed.
  Lemma capsp_vm : forall Xdrv P, D17b.ASU.MokA.MokPrimA.vstable (capsp Xdrv P).
  Proof. intros Xdrv P. eapply D17b.ASU.MokA.MokCapsKitA.flaws_vm; eassumption. Qed.
  Lemma CAPS_vm : forall Xdrv, D17b.ASU.MokA.MokPrimA.vstable (CAPS Xdrv).
  Proof. intros Xdrv. exact (capsp_vm Xdrv []). Qed.
  Lemma FW_vm : forall Xdrv w, D17b.ASU.MokA.MokPrimA.vstable (FW Xdrv w).
  Proof.
    intros Xdrv w d d' [HC HW] Hv. split; [exact (CAPS_vm Xdrv _ _ HC Hv)|].
    destruct w as [[[[slot hn] z] ds]|]; [| exact I]. destruct Hv as (_ & _ & _ & Hh & _). cbn in HW |- *. rewrite Hh. exact HW.
  Qed.
  Lemma F0_vm : forall Xdrv, D17b.ASU.MokA.MokPrimA.vstable (F0 Xdrv).
  Proof. intros Xdrv. exact (D17b.ASU.MokA.MokPrimA.vstable_and _ _ (CAPS_vm Xdrv) D17b.ASU.MokA.MokPrimA.HR_vm). Qed.
  Lemma IDF_vm : forall Xdrv a, D17b.ASU.MokA.MokPrimA.vstable (D17b.ASU.MokA.MokWantD2.IDF Xdrv a).
  Proof.
    intros Xdrv [[ds|] zr] d d' HI Hv; cbn [D17b.ASU.MokA.MokWantD2.IDF fst snd] in HI |- *.
    - destruct HI as (Hr & Ho & HC). split; [exact Hr| split; [exact Ho| exact (capsp_vm Xdrv _ _ _ HC Hv)]].
    - exact (CAPS_vm Xdrv _ _ HI Hv).
  Qed.

                                                                                
  Lemma alaws_FW : forall Xdrv w, D17b.ASU.MokA.MokPrimA.alaws REQOK Xdrv (FW Xdrv w).
  Proof.
    intros Xdrv w. constructor; [exact (FW_vm Xdrv w)|].
    intros n p d X [HC HW] HX Hn Hl. destruct (FLC Xdrv) as [_ Ha _ _ _ _].
    destruct (Ha n p d X HC HX Hn Hl) as [HR HC']. split; [exact HR|]. split; [exact HC'|].
    destruct w as [[[[slot hn] z] ds]|]; [| exact I]. exact HW.
  Qed.

                                     
  Lemma dspecT_fact {X} (Pp : Prop) (m : MD X) (P : DS -> D17b.ASU.MokA.MokLogicA.tassn) Q :
    (forall d s mo RNG A k, P d s mo RNG A k -> Pp) -> (Pp -> dspecT P m Q) -> dspecT P m Q.
  Proof. intros HPp Hm d s mo RNG A k HP. exact (Hm (HPp _ _ _ _ _ _ HP) d s mo RNG A k HP). Qed.

                                  
  Lemma pre_frame {X} (m : MD X) Xdrv kb c (F F' : DS -> Prop) Q : (forall d, F d -> F' d) ->
    dspecT (DB Xdrv kb c F') m Q -> dspecT (DB Xdrv kb c F) m Q.
  Proof.
    intros HF Hm. eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [exact Hm| |intros x d s mo RNG A k H0; exact H0].
    intros d s mo RNG A k (HD & Hf & H1 & H2). split; [exact HD| split; [exact (HF d Hf)| split; assumption]].
  Qed.

                                                                       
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

                                                                                        
  Lemma store_W : forall slot hn z ds z' ds' hn' Xdrv kb c,
    LibInvD.def_blks ds' = LibInvD.def_blks ds -> OIdef.OI_D (ZO_def z' ds') ->
    dspecT (DB Xdrv kb c (FW Xdrv (Some (slot, hn, z, ds)))) (hstore (St:=PStateA) (ptr:=aptr) slot K_DEF (ZO_def z' ds') hn')
           (fun _ => DB Xdrv kb c (FW Xdrv (Some (slot, hn', z', ds')))).
  Proof.
    intros slot hn z ds z' ds' hn' Xdrv kb c Hb Ho. unfold hstore. apply D17b.ASU.MokA.MokLogicA.dspecT_modify.
    intros d s mo RNG A k (HD & (HC & HW) & H1 & H2). split; [exact (D17b.ASU.MokA.MokPrimA.DINV_acct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD)|].
    split; [apply (D17b.ASU.MokA.MokPrimA.DINV_blocks _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD); reflexivity|].
    split; [| split; assumption].
    cbn in HW. destruct (D17b.ASU.MokA.MokCapsKitA.slot_in Xdrv [] d slot (ZO_def z ds) HC) as [Hi _]; [rewrite HW; reflexivity|].
    split.
    - apply (CSET Xdrv [] [] d slot {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := hn' |} HC Hi).
      + intros Hk. cbn in Hk. discriminate Hk.
      + exact Ho.
      + intros bs [E|E]; discriminate E.
      + unfold D17b.ASU.MokA.MokCapsA.slotA. rewrite HW. cbn [h_p LibInvD.obj_blks]. rewrite Hb. apply Permutation_refl.
    - cbn [D17b.ASU.MokA.MokWantD2.WD d_h sd_h]. apply nthN_set_in.
      pose proof (D17b.ASU.MokA.MokCapsA.cp_h _ _ _ HC) as [Hlen _]. rewrite Hlen. exact Hi.
  Qed.

                             
  Lemma VMP_hd_get : forall id, VMP (hd_get (St:=PStateA) (ptr:=aptr) id).
  Proof.
    intros id. unfold hd_get. apply D17b.ASU.MokA.MokPrimA.VMP_bind; [apply D17b.ASU.MokA.MokPrimA.VMP_tget|]. intros t. apply D17b.ASU.MokA.MokPrimA.VMP_ret'.
  Qed.
  Lemma VMP_hd_new : forall h, VMP (hd_new (St:=PStateA) (ptr:=aptr) h).
  Proof.
    intros h. unfold hd_new. apply D17b.ASU.MokA.MokPrimA.VMP_bind; [apply D17b.ASU.MokA.MokPrimA.VMP_tget|]. intros t.
    destruct (zt_new_head t h) as [id t']. apply D17b.ASU.MokA.MokPrimA.VMP_bind; [apply D17b.ASU.MokA.MokPrimA.VMP_tput|]. intros u. apply D17b.ASU.MokA.MokPrimA.VMP_ret'.
  Qed.

  Ltac vmp_head t := lazymatch t with ?f _ => vmp_head f | _ => t end.
  Ltac vmpt :=
    lazymatch goal with
    | |- D17b.ASU.MokA.MokPrimA.VMP _ _ _ _ _ _ _ _ _ _ _ (if ?b then _ else _) => destruct b; vmpt
    | |- D17b.ASU.MokA.MokPrimA.VMP _ _ _ _ _ _ _ _ _ _ _ (match ?x with _ => _ end) => destruct x; vmpt
    | |- D17b.ASU.MokA.MokPrimA.VMP _ _ _ _ _ _ _ _ _ _ _ ?m =>
    first [
      let h := vmp_head m in
      lazymatch h with
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD => apply D17b.ASU.MokA.MokPrimA.VMP_bind; [vmpt| intros ?; vmpt]
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret => apply D17b.ASU.MokA.MokPrimA.VMP_ret'
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.retD => apply D17b.ASU.MokA.MokPrimA.VMP_ret
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_note => apply (D17b.ASU.MokA.MokPrimA.VMP_note NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so)
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_report => apply (D17b.ASU.MokA.MokPrimA.VMP_report NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so)
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.znote => apply (D17b.ASU.MokA.MokPrimA.VMP_note NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so)
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslZlibD.zreport => apply (D17b.ASU.MokA.MokPrimA.VMP_report NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so)
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice => apply D17b.ASU.MokA.MokPrimA.VMP_choice
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u16 => apply D17b.ASU.MokA.MokPrimA.VMP_u16
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u32 => apply D17b.ASU.MokA.MokPrimA.VMP_u32
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_flag => apply D17b.ASU.MokA.MokPrimA.VMP_flag
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_bounded => apply D17b.ASU.MokA.MokPrimA.VMP_bounded
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_take => apply D17b.ASU.MokA.MokPrimA.VMP_take
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsD.stageD => apply D17b.ASU.MokA.MokPrimA.VMP_stage
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget => apply D17b.ASU.MokA.MokPrimA.VMP_tget
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tput => apply D17b.ASU.MokA.MokPrimA.VMP_tput
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.hd_get => apply VMP_hd_get
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.hd_new => apply VMP_hd_new
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.note_msg => unfold note_msg, note_counters; vmpt
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZArmsGen.note_counters => unfold note_msg, note_counters; vmpt
      end
    | first [ apply D17b.ASU.MokA.MokPrimA.VMP_ret' | apply D17b.ASU.MokA.MokPrimA.VMP_ret
          | apply (D17b.ASU.MokA.MokPrimA.VMP_note NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so)
          | apply (D17b.ASU.MokA.MokPrimA.VMP_report NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so)
          | apply D17b.ASU.MokA.MokPrimA.VMP_choice | apply D17b.ASU.MokA.MokPrimA.VMP_u16 | apply D17b.ASU.MokA.MokPrimA.VMP_u32 | apply D17b.ASU.MokA.MokPrimA.VMP_flag
          | apply D17b.ASU.MokA.MokPrimA.VMP_bounded | apply D17b.ASU.MokA.MokPrimA.VMP_take | apply D17b.ASU.MokA.MokPrimA.VMP_stage | apply D17b.ASU.MokA.MokPrimA.VMP_tget
          | apply D17b.ASU.MokA.MokPrimA.VMP_tput | apply VMP_hd_get | apply VMP_hd_new
          | progress unfold note_msg, note_counters; vmpt
          | apply D17b.ASU.MokA.MokPrimA.VMP_bind; [vmpt| intros ?; vmpt]
          | lazymatch goal with
            | |- D17b.ASU.MokA.MokPrimA.VMP _ _ _ _ _ _ _ _ _ _ _ (if ?b then _ else _) => destruct b; vmpt
            | |- D17b.ASU.MokA.MokPrimA.VMP _ _ _ _ _ _ _ _ _ _ _ (match ?x with _ => _ end) => destruct x; vmpt
            end ] ]
    end.

  Lemma VMP_use {X} (m : MD X) Xdrv kb c F : VMP m -> D17b.ASU.MokA.MokPrimA.vstable F -> dspecT (DB Xdrv kb c F) m (fun _ => DB Xdrv kb c F).
  Proof. intros Hm HF. exact (Hm Xdrv kb c F HF). Qed.
  Ltac vstep F HF := eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply VMP_use; [vmpt| exact HF]| intros ?].

                                           
  Lemma vmp_end {X} (m : MD X) Xdrv kb c F : VMP m -> D17b.ASU.MokA.MokPrimA.vstable F -> 0 <= c -> (forall d, F d -> CAPS Xdrv d) ->
    dspecT (DB Xdrv kb c F) m (fun _ => DB Xdrv kb 0 (CAPS Xdrv)).
  Proof.
    intros Hm HF Hc HC. eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [apply (Hm Xdrv kb c F HF)| intros d s mo RNG A k H0; exact H0|].
    intros x d s mo RNG A k (HD & Hf & H1 & H2). split; [exact HD| split; [exact (HC d Hf)| split; lia]].
  Qed.
  Ltac tail F HF := apply vmp_end; [vmpt| exact HF| lia| intros ? HHC; first [exact HHC | exact (proj1 HHC)]].

  Lemma ret_end {X} (a : X) Xdrv kb c F : c >= 0 -> (forall d, F d -> CAPS Xdrv d) ->
    dspecT (DB Xdrv kb c F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret a) (fun _ => DB Xdrv kb 0 (CAPS Xdrv)).
  Proof. intros Hc HF. apply D17b.ASU.MokA.MokPrimA.ret_frame; [lia| exact HF]. Qed.

  Lemma want_def_at : forall Xdrv kb,
    dspecT (DB Xdrv kb 8 (F0 Xdrv)) (want_def DMAL afreeD psa_so set_so_psa)
           (fun w => DB Xdrv kb (3 + match w with Some _ => 1 | None => 0 end) (FW Xdrv w)).
  Proof.
    intros Xdrv kb. eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq;
      [apply (D17b.ASU.MokA.MokWantD2.want_def_T NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR OWNA_so CVM CSET CCLR CZL CAR RPR INIT_DEF
                Xdrv kb 3); lia| |].
    - intros d s mo RNG A k HB. exact HB.
    - intros w d s mo RNG A k (HD & (HF & _) & H1 & H2). split; [exact HD| split; [exact HF| split; assumption]].
  Qed.

                                                                                                                  
  Lemma ZLA : forall A0 req garb (m : zhooks zghost -> SM zghost A0) Xdrv kb c n d0 (Pd : Prop) (N : A0 -> Z)
                          (F' : A0 -> DS -> Prop), 0 <= c ->
    (Pd -> forall a g, m (hooksD req garb) (mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) []) = Prog.MRet (a, g) ->
       LOGOK Xdrv d0 (rev (zg_log g)) /\ 0 <= N a /\ D17b.ASU.MokA.MokLogicA.nlarge (rev (zg_log g)) + N a <= n
       /\ forall ps, length ps = D17b.ASU.MokA.MokLogicA.nZA (rev (zg_log g)) -> F' a (D17b.ASU.MokA.MokPrimA.rplay d0 (rev (zg_log g)) ps (zg_tick g))) ->
    dspecT (fun d s mo RNG A k => d = d0 /\ Pd /\ DINV Xdrv d s mo RNG A k /\ k + (c + n) <= kb /\ kb <= K_SEC)
           (ZHooksD.zliftD (T:=zt) (H:=zobj) DMAL afreeD (A:=A0) req garb m)
           (fun a => DB Xdrv kb (c + N a) (F' a)).
  Proof.
    intros A0 req garb m Xdrv kb c n d0 Pd N F' Hc HL.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq with
      (P := fun d s mo RNG A k => Pd /\ (d = d0 /\ Pd /\ DINV Xdrv d s mo RNG A k /\ k + (c + n) <= kb /\ kb <= K_SEC));
      [| intros d s mo RNG A k HP; split; [exact (proj1 (proj2 HP))| exact HP]| intros x d s mo RNG A k H0; exact H0].
    apply D17b.ASU.MokA.MokPrimA.dspecT_pure_pre. intros HP.
    destruct (m (hooksD req garb) (mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) [])) as [[a0 g0]|bs k0|code|k0] eqn:E.
    - destruct (HL HP a0 g0 eq_refl) as (HLo & HN & Hn & HF).
      eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq;
        [eapply (D17b.ASU.MokA.MokPrimA.zlift_DBR NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK RPR A0 req garb m Xdrv kb
                   (c + N a0) (n - N a0) d0 Pd (fun a d => a = a0 /\ F' a d)); [lia|]| |].
      + intros HP' a g E'. rewrite E in E'. injection E' as <- <-.
        split; [exact HLo| split; [lia| intros ps Hlen; split; [reflexivity| exact (HF ps Hlen)]]].
      + intros d s mo RNG A k (Hd & HP' & HD & H1 & H2). split; [exact Hd| split; [exact HP'| split; [exact HD| split; lia]]].
      + intros a d s mo RNG A k (HD & (-> & Hf) & H1 & H2). split; [exact HD| split; [exact Hf| split; assumption]].
    - eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq;
        [eapply (D17b.ASU.MokA.MokPrimA.zlift_DBR NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK RPR A0 req garb m Xdrv kb
                   c n d0 Pd (fun _ _ => False)); [exact Hc|]| |].
      + intros HP' a g E'. rewrite E in E'. discriminate E'.
      + intros d s mo RNG A k HP'. exact HP'.
      + intros a d s mo RNG A k (_ & [] & _).
    - eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq;
        [eapply (D17b.ASU.MokA.MokPrimA.zlift_DBR NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK RPR A0 req garb m Xdrv kb
                   c n d0 Pd (fun _ _ => False)); [exact Hc|]| |].
      + intros HP' a g E'. rewrite E in E'. discriminate E'.
      + intros d s mo RNG A k HP'. exact HP'.
      + intros a d s mo RNG A k (_ & [] & _).
    - eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq;
        [eapply (D17b.ASU.MokA.MokPrimA.zlift_DBR NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK RPR A0 req garb m Xdrv kb
                   c n d0 Pd (fun _ _ => False)); [exact Hc|]| |].
      + intros HP' a g E'. rewrite E in E'. discriminate E'.
      + intros d s mo RNG A k HP'. exact HP'.
      + intros a d s mo RNG A k (_ & [] & _).
  Qed.

                                                             
  Lemma zalloc_le1 : forall n Xdrv kb c F, 0 <= c -> D17b.ASU.MokA.MokPrimA.alaws REQOK Xdrv F ->
    dspecT (DB Xdrv kb (c + 1) F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc (T:=zt) (H:=zobj) DMAL Lz n) (fun _ => DB Xdrv kb c F).
  Proof.
    intros n Xdrv kb c F Hc HF. eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [eapply D17b.ASU.MokA.MokPrimA.zalloc_DBa; eassumption| |].
    - intros d s mo RNG A k HB. eapply D17b.ASU.MokA.MokPrimA.DB_weak; [|exact HB].
      pose proof (D17b.ASU.MokA.MokPrimA.kinc_range (Z.of_N (DSL_ARENA_HDR Lz + n))). lia.
    - intros a d s mo RNG A k HB. exact HB.
  Qed.
  Lemma cstr_le1 : forall cap Xdrv kb c F, 0 <= c -> D17b.ASU.MokA.MokPrimA.alaws REQOK Xdrv F ->
    dspecT (DB Xdrv kb (c + 1) F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_cstr (T:=zt) (H:=zobj) DMAL Lz cap) (fun _ => DB Xdrv kb c F).
  Proof.
    intros cap Xdrv kb c F Hc HF. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_cstr.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply VMP_use; [vmpt| exact (D17b.ASU.MokA.MokPrimA.al_vm _ _ _ HF)]| intros p].
    eapply D17b.ASU.MokA.MokPrimA.dup_DBa; eassumption.
  Qed.
  Lemma opt_le1 : forall (b : bool) (m : MD (option (list Z))) Xdrv kb c F, 0 <= c -> D17b.ASU.MokA.MokPrimA.vstable F ->
    dspecT (DB Xdrv kb (c + 1) F) m (fun _ => DB Xdrv kb c F) ->
    dspecT (DB Xdrv kb (c + 1) F) (if b then m else OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret None) (fun _ => DB Xdrv kb c F).
  Proof.
    intros b m Xdrv kb c F Hc HF Hm. destruct b; [exact Hm|].
    eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [apply (VMP_use _ Xdrv kb (c + 1) F (D17b.ASU.MokA.MokPrimA.VMP_ret' NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA None) HF)| intros d s mo RNG A k H0; exact H0|].
    intros x d s mo RNG A k HB. eapply D17b.ASU.MokA.MokPrimA.DB_weak; [|exact HB]. lia.
  Qed.

                                                                                                                     
                              
  Theorem ARM_T_6 : D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 ZSTEP 6%N.
  Proof.
    eapply (D17b.ASU.MokA.MokPrimA.ARM_T_of_DB NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 0); [lia| lia|]. intros Xdrv kb.
    cbn [z_stepD_all]. unfold op_def_setdict.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply want_def_at| intros w].
    vstep (FW Xdrv w) (FW_vm Xdrv w).
    destruct w as [[[[slot hn] z] ds]|]; [| apply ret_end; [lia| intros d [HC _]; exact HC]].
    apply (dspecT_fact (OIdef.OI_D (ZO_def z ds))); [intros d s mo RNG A k (_ & (HC & HW) & _); exact (WD_oid Xdrv slot hn z ds d HC HW)|].
    intros Ho.
    lazymatch goal with |- D17b.ASU.MokA.MokLogicA.dspecT _ _ (if ?b then _ else _) _ => destruct b end;
      [apply ret_end; [lia| intros d [HC _]; exact HC]|].
    vstep (FW Xdrv (Some (slot, hn, z, ds))) (FW_vm Xdrv (Some (slot, hn, z, ds))).
                                                              
    lazymatch goal with |- context [Api14.deflateSetDictionary14_m ds ?zc ?dd] =>
      destruct (Api14.deflateSetDictionary14_m ds zc dd) as [ds' zr] eqn:Es;
      destruct (ZArmsDef2.setdict_facts' ds zc dd ds' zr Es Ho) as [Hb Ho'] end.
    cbv beta iota zeta.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (store_same_T slot hn z ds (zr_strm zr) ds' hn Xdrv kb 4 Hb Ho')| intros u].
    tail (CAPS Xdrv) (CAPS_vm Xdrv).
  Qed.

                                                                             
  Theorem ARM_T_7 : D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 ZSTEP 7%N.
  Proof.
    eapply (D17b.ASU.MokA.MokPrimA.ARM_T_of_DB NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 0); [lia| lia|]. intros Xdrv kb.
    cbn [z_stepD_all]. unfold op_def_getdict_r2.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply want_def_at| intros w].
    vstep (FW Xdrv w) (FW_vm Xdrv w).
    destruct w as [[[[slot hn] z] ds]|]; [| apply ret_end; [lia| intros d [HC _]; exact HC]].
    apply (pre_frame _ Xdrv kb _ _ (CAPS Xdrv)); [intros d [HC _]; exact HC|].
    lazymatch goal with |- D17b.ASU.MokA.MokLogicA.dspecT _ _ (if ?b then _ else _) _ => destruct b end;
      [apply ret_end; [lia| intros d HC; exact HC]|].
    lazymatch goal with |- context [deflateGetDictionary_m ds] => destruct (deflateGetDictionary_m ds) as [rc0 dd] end.
    cbv beta iota zeta.
    vstep (CAPS Xdrv) (CAPS_vm Xdrv).
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb 3 (CAPS Xdrv)).
    { lazymatch goal with |- D17b.ASU.MokA.MokLogicA.dspecT _ _ (if ?b then _ else _) _ => destruct b end.
      - vstep (CAPS Xdrv) (CAPS_vm Xdrv).
        apply (D17b.ASU.MokA.MokPrimA.keep_DB NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK LOGOK AMR RPR K_RAW _ Xdrv kb 3 (CAPS Xdrv));
          [lia| exact (FLC Xdrv)| discriminate].
      - eapply D17b.ASU.MokA.MokLogicA.dspecT_conseq; [apply (VMP_use _ Xdrv kb (3 + 1) (CAPS Xdrv) (D17b.ASU.MokA.MokPrimA.VMP_ret' NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA tt) (CAPS_vm Xdrv))|
          intros d s mo RNG A k H0; exact H0|].
        intros x d s mo RNG A k HB. eapply D17b.ASU.MokA.MokPrimA.DB_weak; [|exact HB]. lia. }
    intros u. apply ret_end; [lia| intros d HC; exact HC].
  Qed.

                                                                                     
  Theorem ARM_T_8 : D17b.ASU.MokA.MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 ZSTEP 8%N.
  Proof.
    eapply (D17b.ASU.MokA.MokPrimA.ARM_T_of_DB NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 0); [lia| lia|]. intros Xdrv kb.
    cbn [z_stepD_all]. unfold op_def_header.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply want_def_at| intros w].
    destruct w as [[[[slot hn] z] ds]|]; [| apply ret_end; [lia| intros d [HC _]; exact HC]].
    apply (dspecT_fact (OIdef.OI_D (ZO_def z ds))); [intros d s mo RNG A k (_ & (HC & HW) & _); exact (WD_oid Xdrv slot hn z ds d HC HW)|].
    intros Ho.
                                                                       
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind with (Q1 := fun pre => DB Xdrv kb 4 (fun d => CAPS Xdrv d /\
        match pre with
        | Some (ds1, z1, hn1, _) => D17b.ASU.MokA.MokWantD2.WD (Some (slot, hn1, z1, ds1)) d /\ OIdef.OI_D (ZO_def z1 ds1)
        | None => True
        end)).
    { lazymatch goal with |- D17b.ASU.MokA.MokLogicA.dspecT _ _ (if ?b then _ else _) _ => destruct b end.
      - destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [dsr zr] eqn:Er.
        destruct (ZArmsDef2.reset_facts true ds (mkZCall [] 0 z) dsr zr Er Ho) as [Hb Ho'].
        cbv beta iota zeta.
        lazymatch goal with |- D17b.ASU.MokA.MokLogicA.dspecT _ _ (if ?b then _ else _) _ => destruct b end.
        + eapply D17b.ASU.MokA.MokLogicA.dspecT_bind;
            [apply (store_W slot hn z ds (zr_strm zr) dsr (Z.land hn (Z.lnot DEF_USED)) Xdrv kb 4 Hb Ho')| intros u].
          apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k (HD & (HC & HW) & H1 & H2).
          split; [exact (D17b.ASU.MokA.MokPrimA.DINV_acct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD)|].
          split; [exact HD| split; [split; [exact HC| split; [exact HW| exact Ho']]| split; lia]].
        + eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (store_same_T slot hn z ds (zr_strm zr) dsr hn Xdrv kb 4 Hb Ho')| intros u].
          apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k (HD & HC & H1 & H2).
          split; [exact (D17b.ASU.MokA.MokPrimA.DINV_acct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD)|].
          split; [exact HD| split; [split; [exact HC| exact I]| split; lia]].
      - apply D17b.ASU.MokA.MokLogicA.dspecT_ret. intros d s mo RNG A k (HD & (HC & HW) & H1 & H2).
        split; [exact (D17b.ASU.MokA.MokPrimA.DINV_acct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD)|].
        split; [exact HD| split; [split; [exact HC| split; [exact HW| exact Ho]]| split; lia]]. }
    intros pre. destruct pre as [[[[ds1 z1] hn1] rewound]|]; [| apply ret_end; [lia| intros d [HC _]; exact HC]].
    apply (dspecT_fact (OIdef.OI_D (ZO_def z1 ds1))); [intros d s mo RNG A k (_ & (_ & _ & Ho1) & _); exact Ho1|].
    intros Ho1.
    set (W1 := Some (slot, hn1, z1, ds1)).
    apply (pre_frame _ Xdrv kb _ _ (FW Xdrv W1)); [intros d (HC & HW & _); split; [exact HC| exact HW]|].
    pose proof (alaws_FW Xdrv W1) as AL.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (zalloc_le1 GzHeader.SIZEOF_gz_header Xdrv kb 3 (FW Xdrv W1)); [lia| exact AL]| intros ok].
    destruct (negb ok); [apply ret_end; [lia| intros d [HC _]; exact HC]|].
    do 6 vstep (FW Xdrv W1) (FW_vm Xdrv W1).
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind.
    { apply (opt_le1 _ _ Xdrv kb 2 (FW Xdrv W1)); [lia| exact (FW_vm Xdrv W1)|].
      vstep (FW Xdrv W1) (FW_vm Xdrv W1). eapply D17b.ASU.MokA.MokPrimA.dup_DBa; first [exact AL | lia | eassumption]. }
    intros ex. vstep (FW Xdrv W1) (FW_vm Xdrv W1).
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind;
      [apply (opt_le1 _ _ Xdrv kb 1 (FW Xdrv W1)); [lia| exact (FW_vm Xdrv W1)| apply (cstr_le1 128 Xdrv kb 1 (FW Xdrv W1)); [lia| exact AL]]
      | intros nm].
    vstep (FW Xdrv W1) (FW_vm Xdrv W1).
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind;
      [apply (opt_le1 _ _ Xdrv kb 0 (FW Xdrv W1)); [lia| exact (FW_vm Xdrv W1)| apply (cstr_le1 128 Xdrv kb 0 (FW Xdrv W1)); [lia| exact AL]]
      | intros cm].
    cbv zeta. vstep (FW Xdrv W1) (FW_vm Xdrv W1).
    lazymatch goal with |- context [deflateSetHeader_m ds1 ?hid] =>
      destruct (deflateSetHeader_m ds1 hid) as [ds2 rc2] eqn:Eh;
      destruct (ZArmsDef2.setheader_facts' ds1 hid ds2 rc2 Eh Ho1) as [Hb2 Ho2] end.
    cbv beta iota zeta.
    eapply D17b.ASU.MokA.MokLogicA.dspecT_bind; [apply (store_same_T slot hn1 z1 ds1 z1 ds2 hn1 Xdrv kb 0 Hb2 Ho2)| intros u].
    tail (CAPS Xdrv) (CAPS_vm Xdrv).
  Qed.
End ArmsDef38C.
