(*                      (MokTopA deflate arms 9-13, DEV; rebase of MokArmsDefA onto        's kit r3, MokLogicA r6 and
            's concrete CAPS): MokLogicA.ARM_T 8 for 9 def_prime, 10 def_push, 11 def_query, 12 def_copy and 13
   def_reset of the instance's z_stepD_all over amallocD RESV / afreeD.
   - each arm starts with MokWantD2.want_def_T (the arm's start frame CAPS /\ HR; its stream sits in its slot: WD);
   - prime / push / reset store their stream back by hstore at the same blocks: SET_LAW at P = P' = [] (store_same_T),
     with ZArmsDef2's prime_facts / push_facts / reset_facts (def_blks kept, OI_D = dleg /\ dsz kept);
   - push's keepD is the kit's keep_DB; the refusals (arms 10 / 13) never return (MokRunA.refuse_T);
   - copy (12): new_stream (MokRunB.zalloc_G), deflateCopy through zliftD with the copy's grants pending (CDF), then
     PUT-LIB (hput_lib_caps_DB); exact at 8 (want_def 4, deflateCopy 4).
   Section hypotheses: MokWantD2's (IOR, AMR, OWNA_so, RPR, the five MokCapsA laws, INIT_DEF) and COPY_DEF (deflateCopy's
   run;        's MokDefCapsA.copy_def_A proves it under REQ_ROOM). r2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState DeflateApi2 DeflateGz.
Import -(notations) ZIface DeflateState Deflate InflateState DeflateApi2 DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokLogicA MokPrimA MokCapsA MokCapsKitA MokPutLibA MokDefLogA MokRunA MokRunB MokWantD2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DState DslMonad DslPrimD ZHooksD ZArmsD ZArmsGen DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require OIdef. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZArmsDef2.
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
  #[local] Notation dspecT := (MokLogicA.dspecT NMAX).
  #[local] Notation DINV := (MokLogicA.DINV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA (T:=zt) (Hd:=zobj)).
  #[local] Notation DB := (MokPrimA.DB NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  #[local] Notation VMP := (MokPrimA.VMP NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  #[local] Notation LOGOK := (MokCapsA.LOGOK REQOK).
  #[local] Notation CAPS := MokCapsA.CAPS.
  #[local] Notation capsp := MokCapsA.capsp.
  #[local] Notation flaws := (MokPrimA.flaws REQOK LOGOK).
  #[local] Notation DMAL := (amallocD RESV).
  #[local] Notation ZSTEP := (z_stepD_all DMAL afreeD psa_so set_so_psa).
  #[local] Notation KILLD := (z_killD (zkillD_def DMAL afreeD) (zkillD_inf DMAL afreeD)).
  #[local] Notation FW Xdrv w := (fun d => CAPS Xdrv d /\ MokWantD2.WD w d).

  Hypothesis IOR : MokLogicA.IO_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Hypothesis AMR : MokLogicA.AMALLOC_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK.
  Hypothesis OWNA_so : forall X s v mo, OWNA X s mo -> OWNA X (set_so_psa v s) mo.
  Hypothesis RPR : MokLogicA.REPLAY_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK.
  Hypothesis CVM : MokCapsA.CAPS_VM.
  Hypothesis CSET : MokCapsA.SET_LAW.
  Hypothesis CCLR : MokCapsA.CLR_LAW.
  Hypothesis CZL : MokCapsA.ZLIFT_LAW.
  Hypothesis CAR : MokCapsA.ARENA_LAW REQOK.
  Hypothesis INIT_DEF : forall Xdrv (d : DS) lvl wb ml st a g, CAPS Xdrv d -> MokPrimA.HR d ->
    deflateInit2_m (hooksD req_fa G0) (mkZCall [] 0 zstrm0) lvl Z_DEFLATED wb ml st
      (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, g) ->
    LOGOK Xdrv d (rev (zg_log g))
    /\ forall ps, length ps = MokLogicA.nZA (rev (zg_log g)) -> MokWantD2.IDF Xdrv a (MokPrimA.rplay d (rev (zg_log g)) ps (zg_tick g)).
  (** deflateCopy's run at a CAPS state with the tick bound, from an OI_D stream: LOGOK of its log, and after the replay
      either CAPS (no copy), or Z_OK + OI_D + the copy's grants pending (side 1's ZArmsDef4.deflateCopy_runN at
      MokCapsA's ROOM / ZLIFT laws, as           's copy_caps for inflateCopy) *)
  Definition CDF (Xdrv : list (aptr * Z)) (a : option deflate_state * Z) (d : DS) : Prop :=
    match fst a with
    | Some dd => snd a = Z_OK /\ OIdef.OI_D (ZO_def zstrm0 dd) /\ capsp Xdrv (LibInvD.def_blks dd) d
    | None => CAPS Xdrv d
    end.
  Hypothesis COPY_DEF : forall Xdrv (d : DS) z ds a g, CAPS Xdrv d -> MokWantD2.TB d -> OIdef.OI_D (ZO_def z ds) ->
    Api14.deflateCopy14_m (hooksD req_fa G0) ds (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) = Prog.MRet (a, g) ->
    LOGOK Xdrv d (rev (zg_log g))
    /\ forall ps, length ps = MokLogicA.nZA (rev (zg_log g)) -> CDF Xdrv a (MokPrimA.rplay d (rev (zg_log g)) ps (zg_tick g)).

  (* ------------------------------------------------------------------------------------------------------------- *)
  Lemma DB_acct : forall Xdrv kb c F d s mo RNG A k, DB Xdrv kb c F d s mo RNG A k -> acct_ok NMAX RNG A mo.
  Proof. intros Xdrv kb c F d s mo RNG A k HB. eapply MokPrimA.DB_acct. exact HB. Qed.
  Lemma FLC : forall Xdrv, flaws Xdrv (CAPS Xdrv).
  Proof. intros Xdrv. eapply MokCapsKitA.flaws_CAPS; eassumption. Qed.
  Lemma CAPS_vm : forall Xdrv, MokPrimA.vstable (CAPS Xdrv).
  Proof. intros Xdrv. destruct (FLC Xdrv) as [Hv _ _ _ _ _]. exact Hv. Qed.
  Lemma FW_vm : forall Xdrv w, MokPrimA.vstable (FW Xdrv w).
  Proof.
    intros Xdrv w d d' [HC HW] Hv. split; [exact (CAPS_vm Xdrv _ _ HC Hv)|].
    destruct w as [[[[slot hn] z] ds]|]; [| exact I]. destruct Hv as (_ & _ & _ & Hh & _). cbn in HW |- *. rewrite Hh. exact HW.
  Qed.

  (** a pure fact read off the pre *)
  Lemma dspecT_fact {X} (Pp : Prop) (m : MD X) (P : DS -> MokLogicA.tassn) Q :
    (forall d s mo RNG A k, P d s mo RNG A k -> Pp) -> (Pp -> dspecT P m Q) -> dspecT P m Q.
  Proof. intros HPp Hm d s mo RNG A k HP. exact (Hm (HPp _ _ _ _ _ _ HP) d s mo RNG A k HP). Qed.

  (** the found / made stream meets OI_D (CAPS's cp_okh at its slot) *)
  Lemma WD_oid : forall Xdrv slot hn z ds d, CAPS Xdrv d -> MokWantD2.WD (Some (slot, hn, z, ds)) d ->
    OIdef.OI_D (ZO_def z ds).
  Proof.
    intros Xdrv slot hn z ds d HC HW. cbn in HW.
    destruct (MokCapsKitA.slot_in Xdrv [] d slot (ZO_def z ds) HC) as [_ Ho]; [rewrite HW; reflexivity| exact Ho].
  Qed.

  (** the stream written back at the same blocks: SET_LAW at P = P' = [] *)
  Lemma store_same_T : forall slot hn z ds z' ds' hn' Xdrv kb c,
    LibInvD.def_blks ds' = LibInvD.def_blks ds -> OIdef.OI_D (ZO_def z' ds') ->
    dspecT (DB Xdrv kb c (FW Xdrv (Some (slot, hn, z, ds)))) (hstore (St:=PStateA) (ptr:=aptr) slot K_DEF (ZO_def z' ds') hn')
           (fun _ => DB Xdrv kb c (CAPS Xdrv)).
  Proof.
    intros slot hn z ds z' ds' hn' Xdrv kb c Hb Ho. unfold hstore. apply MokLogicA.dspecT_modify.
    intros d s mo RNG A k (HD & (HC & HW) & H1 & H2). split; [exact (MokPrimA.DINV_acct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD)|].
    split; [apply (MokPrimA.DINV_blocks _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD); reflexivity|].
    split; [| split; assumption].
    cbn in HW. destruct (MokCapsKitA.slot_in Xdrv [] d slot (ZO_def z ds) HC) as [Hi _]; [rewrite HW; reflexivity|].
    apply (CSET Xdrv [] [] d slot {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := hn' |} HC Hi).
    - intros Hk. cbn in Hk. discriminate Hk.
    - exact Ho.
    - intros bs [E|E]; discriminate E.
    - unfold MokCapsA.slotA. rewrite HW. cbn [h_p LibInvD.obj_blks]. rewrite Hb. apply Permutation_refl.
  Qed.

  Lemma VMP_hd_get : forall id, VMP (hd_get (St:=PStateA) (ptr:=aptr) id).
  Proof.
    intros id. unfold hd_get. apply MokPrimA.VMP_bind; [apply MokPrimA.VMP_tget|]. intros t. apply MokPrimA.VMP_ret'.
  Qed.

  (** the VM-private steps, at a vmeq-stable frame *)
  Ltac vstep F HF :=
    lazymatch goal with
    | |- MokLogicA.dspecT _ _ (bindD ?m _) _ =>
        eapply MokLogicA.dspecT_bind;
        [ first [ exact (MokPrimA.VMP_choice NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ _ _ _ F HF)
                | exact (MokPrimA.VMP_u16 NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ _ _ F HF)
                | exact (MokPrimA.VMP_u32 NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ _ _ F HF)
                | exact (MokPrimA.VMP_flag NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ _ _ F HF)
                | exact (MokPrimA.VMP_tget NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ _ _ F HF)
                | exact (MokPrimA.VMP_bounded NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ _ _ _ _ F HF)
                | exact (MokPrimA.VMP_stage NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ _ _ _ _ F HF)
                | exact (MokPrimA.VMP_note NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so _ _ _ _ _ F HF)
                | exact (MokPrimA.VMP_report NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so _ _ _ _ _ _ _ F HF)
                | exact (VMP_hd_get _ _ _ _ F HF) ]
        | intros ?]
    end.

  Lemma ret_end {X} (a : X) Xdrv kb c F : c >= 0 -> (forall d, F d -> CAPS Xdrv d) ->
    dspecT (DB Xdrv kb c F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.ret a) (fun _ => DB Xdrv kb 0 (CAPS Xdrv)).
  Proof. intros Hc HF. apply MokPrimA.ret_frame; [lia| exact HF]. Qed.

  Lemma want_def_at : forall Xdrv kb,
    dspecT (DB Xdrv kb 8 (fun d => CAPS Xdrv d /\ MokPrimA.HR d)) (want_def DMAL afreeD psa_so set_so_psa)
           (fun w => DB Xdrv kb (3 + match w with Some _ => 1 | None => 0 end) (FW Xdrv w)).
  Proof.
    intros Xdrv kb. eapply MokLogicA.dspecT_conseq;
      [apply (MokWantD2.want_def_T NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR OWNA_so CVM CSET CCLR CZL CAR RPR INIT_DEF
                Xdrv kb 3); lia| |].
    - intros d s mo RNG A k HB. exact HB.
    - intros w d s mo RNG A k (HD & (HF & _) & H1 & H2). split; [exact HD| split; [exact HF| split; assumption]].
  Qed.

  (* ------------------------------------------------------------------------------------------------------------- *)
  (** ** arm 11: def_query (no store) *)
  Theorem ARM_T_11 : MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 ZSTEP 11%N.
  Proof.
    eapply (MokPrimA.ARM_T_of_DB NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 0); [lia| lia|]. intros Xdrv kb.
    cbn [z_stepD_all]. unfold op_def_query.
    eapply MokLogicA.dspecT_bind; [apply want_def_at| intros w].
    vstep (FW Xdrv w) (FW_vm Xdrv w). cbv zeta.
    destruct w as [[[[slot hn] z] ds]|]; [| apply ret_end; [lia| intros d [HC _]; exact HC]].
    destruct (deflatePending14_m ds) as [[rc0 pending] bits].
    vstep (FW Xdrv (Some (slot, hn, z, ds))) (FW_vm Xdrv (Some (slot, hn, z, ds))).
    vstep (FW Xdrv (Some (slot, hn, z, ds))) (FW_vm Xdrv (Some (slot, hn, z, ds))).
    apply ret_end; [lia| intros d [HC _]; exact HC].
  Qed.

  (** ** arm 13: def_reset *)
  Theorem ARM_T_13 : MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 ZSTEP 13%N.
  Proof.
    eapply (MokPrimA.ARM_T_of_DB NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 0); [lia| lia|]. intros Xdrv kb.
    cbn [z_stepD_all]. unfold op_def_reset_r2.
    eapply MokLogicA.dspecT_bind; [apply want_def_at| intros w].
    destruct w as [[[[slot hn] z] ds]|]; [| apply ret_end; [lia| intros d [HC _]; exact HC]].
    set (W := Some (slot, hn, z, ds)).
    apply (dspecT_fact (OIdef.OI_D (ZO_def z ds))); [intros d s mo RNG A k (_ & (HC & HW) & _); exact (WD_oid Xdrv slot hn z ds d HC HW)|].
    intros Ho.
    (* zlib 1.4 (                  ): the arms run the Api14 rows (here and in arms 9 / 11); ZArmsDef2's facts are over them *)
    destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [ds' zr] eqn:E.
    destruct (ZArmsDef2.reset_facts true ds (mkZCall [] 0 z) ds' zr E Ho) as [Hb Ho'].
    cbv zeta.
    eapply MokLogicA.dspecT_bind; [apply (store_same_T slot hn z ds (zr_strm zr) ds' _ Xdrv kb 4 Hb Ho')| intros u].
    vstep (CAPS Xdrv) (CAPS_vm Xdrv). apply ret_end; [lia| intros d HC; exact HC].
  Qed.
  (** ** arm 9: def_prime (a reset first when the stream was used or holds pending bits) *)
  Theorem ARM_T_9 : MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 ZSTEP 9%N.
  Proof.
    eapply (MokPrimA.ARM_T_of_DB NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 0); [lia| lia|]. intros Xdrv kb.
    cbn [z_stepD_all]. unfold op_def_prime.
    eapply MokLogicA.dspecT_bind; [apply want_def_at| intros w].
    eapply MokLogicA.dspecT_bind;
      [exact (MokPrimA.VMP_choice NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ _ _ _ (FW Xdrv w) (FW_vm Xdrv w))| intros bb].
    eapply MokLogicA.dspecT_bind;
      [exact (MokPrimA.VMP_u16 NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ _ _ (FW Xdrv w) (FW_vm Xdrv w))| intros value].
    cbv zeta.
    destruct w as [[[[slot hn] z] ds]|]; [| apply ret_end; [lia| intros d [HC _]; exact HC]].
    apply (dspecT_fact (OIdef.OI_D (ZO_def z ds))); [intros d s mo RNG A k (_ & (HC & HW) & _); exact (WD_oid Xdrv slot hn z ds d HC HW)|].
    intros Ho.
    destruct (deflatePending14_m ds) as [[r0 pending0] b0]. cbv beta iota.
    destruct (negb (Z.land hn DEF_USED =? 0) || negb (pending0 =? 0))%bool.
    - destruct (Api14.deflateReset14_m ds (mkZCall [] 0 z)) as [dsr zr] eqn:Er.
      destruct (ZArmsDef2.reset_facts true ds (mkZCall [] 0 z) dsr zr Er Ho) as [Hb1 Ho1]. cbv beta iota.
      lazymatch goal with |- MokLogicA.dspecT _ _ (if ?b then _ else _) _ => destruct b end.
      + eapply MokLogicA.dspecT_bind; [apply (store_same_T slot hn z ds (zr_strm zr) dsr hn Xdrv kb 4 Hb1 Ho1)| intros u].
        apply ret_end; [lia| intros d HC; exact HC].
      + destruct (Api14.deflatePrime14_m dsr (Z.of_N bb) value) as [ds2 rc2] eqn:Ep.
        destruct (ZArmsDef2.prime_facts dsr (Z.of_N bb) value ds2 rc2 Ep Ho1) as [Hb2 Ho2].
        destruct (deflatePending14_m ds2) as [[r3 pending] pbits]. cbv beta iota.
        eapply MokLogicA.dspecT_bind;
          [apply (store_same_T slot hn z ds (zr_strm zr) ds2 _ Xdrv kb 4); [rewrite Hb2; exact Hb1| exact Ho2]| intros u].
        vstep (CAPS Xdrv) (CAPS_vm Xdrv). apply ret_end; [lia| intros d HC; exact HC].
    - cbv beta iota.
      lazymatch goal with |- MokLogicA.dspecT _ _ (if ?b then _ else _) _ => destruct b end.
      + eapply MokLogicA.dspecT_bind; [apply (store_same_T slot hn z ds z ds hn Xdrv kb 4 eq_refl Ho)| intros u].
        apply ret_end; [lia| intros d HC; exact HC].
      + destruct (Api14.deflatePrime14_m ds (Z.of_N bb) value) as [ds2 rc2] eqn:Ep.
        destruct (ZArmsDef2.prime_facts ds (Z.of_N bb) value ds2 rc2 Ep Ho) as [Hb2 Ho2].
        destruct (deflatePending14_m ds2) as [[r3 pending] pbits]. cbv beta iota.
        eapply MokLogicA.dspecT_bind; [apply (store_same_T slot hn z ds z ds2 _ Xdrv kb 4 Hb2 Ho2)| intros u].
        vstep (CAPS Xdrv) (CAPS_vm Xdrv). apply ret_end; [lia| intros d HC; exact HC].
  Qed.

  (** ** arm 10: def_push (keep's arena copy: one large mapping at most) *)
  Theorem ARM_T_10 : MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 ZSTEP 10%N.
  Proof.
    eapply (MokPrimA.ARM_T_of_DB NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 0); [lia| lia|]. intros Xdrv kb.
    cbn [z_stepD_all]. unfold op_def_push_r2.
    eapply MokLogicA.dspecT_bind; [apply want_def_at| intros w].
    eapply MokLogicA.dspecT_bind;
      [exact (MokPrimA.VMP_tget NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA _ _ _ (FW Xdrv w) (FW_vm Xdrv w))| intros t].
    destruct w as [[[[slot hn] z] ds]|]; [| apply ret_end; [lia| intros d [HC _]; exact HC]].
    set (W := Some (slot, hn, z, ds)).
    apply (dspecT_fact (OIdef.OI_D (ZO_def z ds))); [intros d s mo RNG A k (_ & (HC & HW) & _); exact (WD_oid Xdrv slot hn z ds d HC HW)|].
    intros Ho.
    lazymatch goal with |- MokLogicA.dspecT _ _ (if ?b then _ else _) _ => destruct b end;
      [apply ret_end; [lia| intros d [HC _]; exact HC]|].
    vstep (FW Xdrv W) (FW_vm Xdrv W). vstep (FW Xdrv W) (FW_vm Xdrv W). vstep (FW Xdrv W) (FW_vm Xdrv W).
    cbv zeta. vstep (FW Xdrv W) (FW_vm Xdrv W).
    lazymatch goal with |- context [deflate_gm ?g ds ?zc ?fl] =>
      destruct (deflate_gm g ds zc fl) as [ds' zr] eqn:Ed;
      destruct (ZArmsDef2.push_facts g ds zc fl ds' zr Ed Ho) as [Hb Ho'] end.
    cbv beta iota zeta.
    eapply MokLogicA.dspecT_bind; [apply (store_same_T slot hn z ds (zr_strm zr) ds' _ Xdrv kb 4 Hb Ho')| intros u].
    vstep (CAPS Xdrv) (CAPS_vm Xdrv). vstep (CAPS Xdrv) (CAPS_vm Xdrv).
    unfold note_counters. vstep (CAPS Xdrv) (CAPS_vm Xdrv).
    eapply MokLogicA.dspecT_bind.
    { unfold note_msg. lazymatch goal with |- MokLogicA.dspecT _ _ (if ?b then _ else _) _ => destruct b end;
        [exact (MokPrimA.VMP_note NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so _ _ _ _ _ (CAPS Xdrv) (CAPS_vm Xdrv))
        |exact (MokPrimA.VMP_report NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so _ _ _ _ _ _ _ (CAPS Xdrv) (CAPS_vm Xdrv))]. }
    intros u'.
    eapply MokLogicA.dspecT_bind;
      [apply (MokPrimA.keep_DB NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK LOGOK AMR RPR K_ZBUF _ Xdrv kb 3 (CAPS Xdrv));
         [lia| exact (FLC Xdrv)| discriminate]| intros u''].
    apply ret_end; [lia| intros d HC; exact HC].
  Qed.
  (** ** arm 12: def_copy, at the exact count want_def 4 + new_stream 0 + deflateCopy 4 = 8 *)
  Lemma CDF_vm : forall Xdrv a, MokPrimA.vstable (CDF Xdrv a).
  Proof.
    intros Xdrv [[dd|] rc0] d d' HI Hv; cbn [CDF fst snd] in HI |- *.
    - destruct HI as (Hr & Ho & HC). split; [exact Hr| split; [exact Ho| eapply MokCapsKitA.flaws_vm; eassumption]].
    - exact (CAPS_vm Xdrv _ _ HI Hv).
  Qed.

  Theorem ARM_T_12 : MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 ZSTEP 12%N.
  Proof.
    eapply (MokPrimA.ARM_T_of_DB NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 0); [lia| lia|]. intros Xdrv kb.
    cbn [z_stepD_all]. unfold op_def_copy.
    eapply MokLogicA.dspecT_bind;
      [apply (MokWantD2.want_def_T NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR OWNA_so CVM CSET CCLR CZL CAR RPR
                INIT_DEF Xdrv kb 3); lia| intros w].
    destruct w as [[[[slot hn] z] ds]|]; [| apply ret_end; [lia| intros d [[HC _] _]; exact HC]].
    apply (dspecT_fact (OIdef.OI_D (ZO_def z ds))); [intros d s mo RNG A k (_ & ((HC & HW) & _) & _); exact (WD_oid Xdrv slot hn z ds d HC HW)|].
    intros Ho.
    eapply MokLogicA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb 4 (fun d => CAPS Xdrv d /\ MokWantD2.TB d)).
    { eapply MokLogicA.dspecT_conseq;
        [apply (MokRunB.zalloc_G NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK LOGOK AMR SIZEOF_z_stream Xdrv kb
                  4 (CAPS Xdrv) MokWantD2.TB); [lia| exact (FLC Xdrv)| intros p d Ht; exact Ht]| |].
      - intros d s mo RNG A k (HD & ((HC & _) & Ht) & H1 & H2). rewrite MokWantD2.kinc_stream, Z.add_0_r.
        split; [split; [exact HD| split; [exact HC| split; assumption]]| exact Ht].
      - intros a d s mo RNG A k ((HD & HC & H1 & H2) & Ht). split; [exact HD| split; [split; [exact HC| exact Ht]| split; assumption]]. }
    intros ok. destruct (negb ok); [apply ret_end; [lia| intros d [HC _]; exact HC]|].
    eapply MokLogicA.dspecT_bind.
    { apply MokPrimA.dspecT_pt. intros d0.
      eapply MokLogicA.dspecT_conseq;
        [eapply (MokWantD2.ZLA NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK RPR _ req_fa G0 _ Xdrv kb 0 4 d0
                   (CAPS Xdrv d0 /\ MokWantD2.TB d0) (fun _ => 0) (CDF Xdrv) (Z.le_refl 0))| |].
      - intros [HC Ht] ans gh E. cbv beta in E. destruct (COPY_DEF Xdrv d0 z ds ans gh HC Ht Ho E) as [HL HF].
        pose proof (MokDefLogA.deflateCopy_nlarge _ _ _ _ _ _ E) as Hn. rewrite <- MokPrimA.nlarge_rev in Hn.
        split; [exact HL| split; [lia| split; [lia| exact HF]]].
      - intros d s mo RNG A k (-> & HD & (HC & Ht) & H1 & H2). split; [reflexivity|]. split; [split; [exact HC| exact Ht]|].
        split; [exact HD| split; lia].
      - intros ra d s mo RNG A k HB. exact HB. }
    intros [od rc0]. cbv beta iota.
    eapply MokLogicA.dspecT_bind.
    { exact (MokPrimA.VMP_note NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so Lz _ Xdrv kb (0 + 0) _ (CDF_vm Xdrv (od, rc0))). }
    intros u. destruct od as [dd|]; cbn [fst snd CDF].
    - lazymatch goal with |- MokLogicA.dspecT _ _ (if ?b then _ else _) _ => destruct b eqn:Erc end.
      + eapply MokLogicA.dspecT_bind.
        { eapply MokLogicA.dspecT_conseq with (P := fun d s mo RNG A k =>
              (rc0 = Z_OK /\ OIdef.OI_D (ZO_def z dd)) /\ DB Xdrv kb (0 + 0) (capsp Xdrv (LibInvD.def_blks dd)) d s mo RNG A k);
            [| intros d s mo RNG A k (HD & (Hr & Ho' & HC) & H1 & H2); split; [split; [exact Hr| exact Ho']| split; [exact HD| split; [exact HC| split; assumption]]]
             | intros ra d s mo RNG A k HB; exact HB].
          apply MokPrimA.dspecT_pure_pre. intros [_ Ho'].
          eapply MokPutLibA.hput_lib_caps_DB; first [eassumption| lia| discriminate| reflexivity| (cbn [LibInvD.obj_blks]; apply Permutation_refl)]. }
        intros slot2. apply ret_end; [lia| intros d [HC _]; exact HC].
      + apply MokPrimA.dspecT_false. intros d s mo RNG A k (_ & (Hr & _) & _). cbn [snd] in Hr. rewrite Hr in Erc. discriminate Erc.
    - apply ret_end; [lia| intros d HC; exact HC].
  Qed.
End ArmsDef2.
