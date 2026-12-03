(* MokTopA deflate arms 3-8: MokLogicA.ARM_T 8 for 3 def_new, 4 def_params,
   5 def_tune, 6 def_setdict, 7 def_getdict and 8 def_header of the instance's z_stepD_all over amallocD RESV / afreeD,
   on the kit, the concrete CAPS and MokWantD2, in MokArmsDef2's pattern:
   - arm 3 is want_def's new-stream path on its own: the stream's block (zalloc, kinc 0), deflateInit2 through zliftD
     (INIT_DEF, at most 5 large mappings), then the library put of the stream (PUT-LIB);
   - arms 4-8 start with want_def_T (the stream sits in its slot: WD);
   - the stream goes back to its slot at the same blocks (SET_LAW at P = P' = []) with ZArmsDef2's facts; arm 4 and
     arm 8's reset store twice, so the first store keeps WD for the new record (store_W);
   - arm 7 keeps one arena copy (keep_DB, 1); arm 8 makes at most four small arena grants (the gz_header, extra's dup,
     name's and comment's cstr: 1 each, at the frame CAPS /\ WD through the kit's arena laws alone, alaws).
   Section hypotheses: MokArmsDef2's (IOR, AMR, OWNA_so, RPR, the five MokCapsA laws, INIT_DEF). The helpers of
   MokWantD2 / MokArmsDef2 used here are copied, not called across Sections. This file holds arms 3, 4 and 5; MokArmsDef38C holds 6, 7 and 8. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState DeflateApi2 DeflateGz GzHeader.
Import -(notations) ZIface DeflateState Deflate InflateState DeflateApi2 DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokLogicA MokPrimA MokCapsA MokCapsKitA MokPutLibA MokDefLogA MokRunA MokRunB MokWantD2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import DState DslMonad DslPrimD ZHooksD ZArmsD ZArmsGen DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require OIdef. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DslSpec Require ZArmsDef2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require KitFacts.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Lemma nthN_set_in {A} : forall (l : list A) i v d, (N.to_nat i < length l)%nat -> nthN i (set_nthN i l v) d = v.
Proof.
  intros l i v d Hi. transitivity (nthN i (set_nthN i l v) v); [|apply MokPrimA.nthN_set_same].
  rewrite !KitFacts.nthN_nth. apply nth_indep. rewrite KitFacts.length_set_nthN. exact Hi.
Qed.

Section ArmsDef38B.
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
  #[local] Notation F0 Xdrv := (fun d => CAPS Xdrv d /\ MokPrimA.HR d).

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

  (* ------------------------------------------------------------------------------------------------------------- *)
  (** ** the frames (                      / MokArmsDef2) *)
  Lemma DB_acct : forall Xdrv kb c F d s mo RNG A k, DB Xdrv kb c F d s mo RNG A k -> acct_ok NMAX RNG A mo.
  Proof. intros Xdrv kb c F d s mo RNG A k HB. eapply MokPrimA.DB_acct. exact HB. Qed.
  Lemma FLC : forall Xdrv, flaws Xdrv (CAPS Xdrv).
  Proof. intros Xdrv. eapply MokCapsKitA.flaws_CAPS; eassumption. Qed.
  Lemma FLP : forall Xdrv P, (length P <= 10)%nat -> flaws Xdrv (capsp Xdrv P).
  Proof. intros Xdrv P HP. eapply MokCapsKitA.flaws_capsp; eassumption. Qed.
  Lemma capsp_vm : forall Xdrv P, MokPrimA.vstable (capsp Xdrv P).
  Proof. intros Xdrv P. eapply MokCapsKitA.flaws_vm; eassumption. Qed.
  Lemma CAPS_vm : forall Xdrv, MokPrimA.vstable (CAPS Xdrv).
  Proof. intros Xdrv. exact (capsp_vm Xdrv []). Qed.
  Lemma FW_vm : forall Xdrv w, MokPrimA.vstable (FW Xdrv w).
  Proof.
    intros Xdrv w d d' [HC HW] Hv. split; [exact (CAPS_vm Xdrv _ _ HC Hv)|].
    destruct w as [[[[slot hn] z] ds]|]; [| exact I]. destruct Hv as (_ & _ & _ & Hh & _). cbn in HW |- *. rewrite Hh. exact HW.
  Qed.
  Lemma F0_vm : forall Xdrv, MokPrimA.vstable (F0 Xdrv).
  Proof. intros Xdrv. exact (MokPrimA.vstable_and _ _ (CAPS_vm Xdrv) MokPrimA.HR_vm). Qed.
  Lemma IDF_vm : forall Xdrv a, MokPrimA.vstable (MokWantD2.IDF Xdrv a).
  Proof.
    intros Xdrv [[ds|] zr] d d' HI Hv; cbn [MokWantD2.IDF fst snd] in HI |- *.
    - destruct HI as (Hr & Ho & HC). split; [exact Hr| split; [exact Ho| exact (capsp_vm Xdrv _ _ _ HC Hv)]].
    - exact (CAPS_vm Xdrv _ _ HI Hv).
  Qed.

  (** the arena laws at the frame CAPS /\ WD: the push leaves the slots alone *)
  Lemma alaws_FW : forall Xdrv w, MokPrimA.alaws REQOK Xdrv (FW Xdrv w).
  Proof.
    intros Xdrv w. constructor; [exact (FW_vm Xdrv w)|].
    intros n p d X [HC HW] HX Hn Hl. destruct (FLC Xdrv) as [_ Ha _ _ _ _].
    destruct (Ha n p d X HC HX Hn Hl) as [HR HC']. split; [exact HR|]. split; [exact HC'|].
    destruct w as [[[[slot hn] z] ds]|]; [| exact I]. exact HW.
  Qed.

  (** a pure fact read off the pre *)
  Lemma dspecT_fact {X} (Pp : Prop) (m : MD X) (P : DS -> MokLogicA.tassn) Q :
    (forall d s mo RNG A k, P d s mo RNG A k -> Pp) -> (Pp -> dspecT P m Q) -> dspecT P m Q.
  Proof. intros HPp Hm d s mo RNG A k HP. exact (Hm (HPp _ _ _ _ _ _ HP) d s mo RNG A k HP). Qed.

  (** a weaker frame on the pre *)
  Lemma pre_frame {X} (m : MD X) Xdrv kb c (F F' : DS -> Prop) Q : (forall d, F d -> F' d) ->
    dspecT (DB Xdrv kb c F') m Q -> dspecT (DB Xdrv kb c F) m Q.
  Proof.
    intros HF Hm. eapply MokLogicA.dspecT_conseq; [exact Hm| |intros x d s mo RNG A k H0; exact H0].
    intros d s mo RNG A k (HD & Hf & H1 & H2). split; [exact HD| split; [exact (HF d Hf)| split; assumption]].
  Qed.

  (** the found / made stream meets OI_D (CAPS's cp_okh at its slot) *)
  Lemma WD_oid : forall Xdrv slot hn z ds d, CAPS Xdrv d -> MokWantD2.WD (Some (slot, hn, z, ds)) d ->
    OIdef.OI_D (ZO_def z ds).
  Proof.
    intros Xdrv slot hn z ds d HC HW. cbn in HW.
    destruct (MokCapsKitA.slot_in Xdrv [] d slot (ZO_def z ds) HC) as [_ Ho]; [rewrite HW; reflexivity| exact Ho].
  Qed.

  (** the stream written back at the same blocks: SET_LAW at P = P' = [] (MokArmsDef2.store_same_T) ... *)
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

  (** ... and the same with the new record's WD kept, for a second store at that slot *)
  Lemma store_W : forall slot hn z ds z' ds' hn' Xdrv kb c,
    LibInvD.def_blks ds' = LibInvD.def_blks ds -> OIdef.OI_D (ZO_def z' ds') ->
    dspecT (DB Xdrv kb c (FW Xdrv (Some (slot, hn, z, ds)))) (hstore (St:=PStateA) (ptr:=aptr) slot K_DEF (ZO_def z' ds') hn')
           (fun _ => DB Xdrv kb c (FW Xdrv (Some (slot, hn', z', ds')))).
  Proof.
    intros slot hn z ds z' ds' hn' Xdrv kb c Hb Ho. unfold hstore. apply MokLogicA.dspecT_modify.
    intros d s mo RNG A k (HD & (HC & HW) & H1 & H2). split; [exact (MokPrimA.DINV_acct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD)|].
    split; [apply (MokPrimA.DINV_blocks _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HD); reflexivity|].
    split; [| split; assumption].
    cbn in HW. destruct (MokCapsKitA.slot_in Xdrv [] d slot (ZO_def z ds) HC) as [Hi _]; [rewrite HW; reflexivity|].
    split.
    - apply (CSET Xdrv [] [] d slot {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := hn' |} HC Hi).
      + intros Hk. cbn in Hk. discriminate Hk.
      + exact Ho.
      + intros bs [E|E]; discriminate E.
      + unfold MokCapsA.slotA. rewrite HW. cbn [h_p LibInvD.obj_blks]. rewrite Hb. apply Permutation_refl.
    - cbn [MokWantD2.WD d_h sd_h]. apply nthN_set_in.
      pose proof (MokCapsA.cp_h _ _ _ HC) as [Hlen _]. rewrite Hlen. exact Hi.
  Qed.

  (** the VM-private steps *)
  Lemma VMP_hd_get : forall id, VMP (hd_get (St:=PStateA) (ptr:=aptr) id).
  Proof.
    intros id. unfold hd_get. apply MokPrimA.VMP_bind; [apply MokPrimA.VMP_tget|]. intros t. apply MokPrimA.VMP_ret'.
  Qed.
  Lemma VMP_hd_new : forall h, VMP (hd_new (St:=PStateA) (ptr:=aptr) h).
  Proof.
    intros h. unfold hd_new. apply MokPrimA.VMP_bind; [apply MokPrimA.VMP_tget|]. intros t.
    destruct (zt_new_head t h) as [id t']. apply MokPrimA.VMP_bind; [apply MokPrimA.VMP_tput|]. intros u. apply MokPrimA.VMP_ret'.
  Qed.

  Ltac vmp_head t := lazymatch t with ?f _ => vmp_head f | _ => t end.
  Ltac vmpt :=
    lazymatch goal with
    | |- MokPrimA.VMP _ _ _ _ _ _ _ _ _ _ _ (if ?b then _ else _) => destruct b; vmpt
    | |- MokPrimA.VMP _ _ _ _ _ _ _ _ _ _ _ (match ?x with _ => _ end) => destruct x; vmpt
    | |- MokPrimA.VMP _ _ _ _ _ _ _ _ _ _ _ ?m =>
    first [
      let h := vmp_head m in
      lazymatch h with
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.bindD => apply MokPrimA.VMP_bind; [vmpt| intros ?; vmpt]
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.ret => apply MokPrimA.VMP_ret'
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslMonad.retD => apply MokPrimA.VMP_ret
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.dsl_note => apply (MokPrimA.VMP_note NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so)
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.dsl_report => apply (MokPrimA.VMP_report NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so)
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslZlibD.znote => apply (MokPrimA.VMP_note NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so)
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslZlibD.zreport => apply (MokPrimA.VMP_report NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so)
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.dsl_choice => apply MokPrimA.VMP_choice
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.dsl_u16 => apply MokPrimA.VMP_u16
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.dsl_u32 => apply MokPrimA.VMP_u32
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.dsl_flag => apply MokPrimA.VMP_flag
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.dsl_bounded => apply MokPrimA.VMP_bounded
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.dsl_take => apply MokPrimA.VMP_take
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.ZArmsD.stageD => apply MokPrimA.VMP_stage
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.tget => apply MokPrimA.VMP_tget
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.tput => apply MokPrimA.VMP_tput
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.ZArmsGen.hd_get => apply VMP_hd_get
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.ZArmsGen.hd_new => apply VMP_hd_new
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.ZArmsGen.note_msg => unfold note_msg, note_counters; vmpt
      | @OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.ZArmsGen.note_counters => unfold note_msg, note_counters; vmpt
      end
    | first [ apply MokPrimA.VMP_ret' | apply MokPrimA.VMP_ret
          | apply (MokPrimA.VMP_note NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so)
          | apply (MokPrimA.VMP_report NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA IOR OWNA_so)
          | apply MokPrimA.VMP_choice | apply MokPrimA.VMP_u16 | apply MokPrimA.VMP_u32 | apply MokPrimA.VMP_flag
          | apply MokPrimA.VMP_bounded | apply MokPrimA.VMP_take | apply MokPrimA.VMP_stage | apply MokPrimA.VMP_tget
          | apply MokPrimA.VMP_tput | apply VMP_hd_get | apply VMP_hd_new
          | progress unfold note_msg, note_counters; vmpt
          | apply MokPrimA.VMP_bind; [vmpt| intros ?; vmpt]
          | lazymatch goal with
            | |- MokPrimA.VMP _ _ _ _ _ _ _ _ _ _ _ (if ?b then _ else _) => destruct b; vmpt
            | |- MokPrimA.VMP _ _ _ _ _ _ _ _ _ _ _ (match ?x with _ => _ end) => destruct x; vmpt
            end ] ]
    end.

  Lemma VMP_use {X} (m : MD X) Xdrv kb c F : VMP m -> MokPrimA.vstable F -> dspecT (DB Xdrv kb c F) m (fun _ => DB Xdrv kb c F).
  Proof. intros Hm HF. exact (Hm Xdrv kb c F HF). Qed.
  Ltac vstep F HF := eapply MokLogicA.dspecT_bind; [apply VMP_use; [vmpt| exact HF]| intros ?].

  (** a VM-private tail to the arm's end *)
  Lemma vmp_end {X} (m : MD X) Xdrv kb c F : VMP m -> MokPrimA.vstable F -> 0 <= c -> (forall d, F d -> CAPS Xdrv d) ->
    dspecT (DB Xdrv kb c F) m (fun _ => DB Xdrv kb 0 (CAPS Xdrv)).
  Proof.
    intros Hm HF Hc HC. eapply MokLogicA.dspecT_conseq; [apply (Hm Xdrv kb c F HF)| intros d s mo RNG A k H0; exact H0|].
    intros x d s mo RNG A k (HD & Hf & H1 & H2). split; [exact HD| split; [exact (HC d Hf)| split; lia]].
  Qed.
  Ltac tail F HF := apply vmp_end; [vmpt| exact HF| lia| intros ? HHC; first [exact HHC | exact (proj1 HHC)]].

  Lemma ret_end {X} (a : X) Xdrv kb c F : c >= 0 -> (forall d, F d -> CAPS Xdrv d) ->
    dspecT (DB Xdrv kb c F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.ret a) (fun _ => DB Xdrv kb 0 (CAPS Xdrv)).
  Proof. intros Hc HF. apply MokPrimA.ret_frame; [lia| exact HF]. Qed.

  Lemma want_def_at : forall Xdrv kb,
    dspecT (DB Xdrv kb 8 (F0 Xdrv)) (want_def DMAL afreeD psa_so set_so_psa)
           (fun w => DB Xdrv kb (3 + match w with Some _ => 1 | None => 0 end) (FW Xdrv w)).
  Proof.
    intros Xdrv kb. eapply MokLogicA.dspecT_conseq;
      [apply (MokWantD2.want_def_T NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK IOR AMR OWNA_so CVM CSET CCLR CZL CAR RPR INIT_DEF
                Xdrv kb 3); lia| |].
    - intros d s mo RNG A k HB. exact HB.
    - intros w d s mo RNG A k (HD & (HF & _) & H1 & H2). split; [exact HD| split; [exact HF| split; assumption]].
  Qed.

  (** K1 (MokWantD2.ZLA): zliftD with the answer in the budget and the frame, the run split at the pinned state *)
  Lemma ZLA : forall A0 req garb (m : zhooks zghost -> SM zghost A0) Xdrv kb c n d0 (Pd : Prop) (N : A0 -> Z)
                          (F' : A0 -> DS -> Prop), 0 <= c ->
    (Pd -> forall a g, m (hooksD req garb) (mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) []) = Prog.MRet (a, g) ->
       LOGOK Xdrv d0 (rev (zg_log g)) /\ 0 <= N a /\ MokLogicA.nlarge (rev (zg_log g)) + N a <= n
       /\ forall ps, length ps = MokLogicA.nZA (rev (zg_log g)) -> F' a (MokPrimA.rplay d0 (rev (zg_log g)) ps (zg_tick g))) ->
    dspecT (fun d s mo RNG A k => d = d0 /\ Pd /\ DINV Xdrv d s mo RNG A k /\ k + (c + n) <= kb /\ kb <= K_SEC)
           (ZHooksD.zliftD (T:=zt) (H:=zobj) DMAL afreeD (A:=A0) req garb m)
           (fun a => DB Xdrv kb (c + N a) (F' a)).
  Proof.
    intros A0 req garb m Xdrv kb c n d0 Pd N F' Hc HL.
    eapply MokLogicA.dspecT_conseq with
      (P := fun d s mo RNG A k => Pd /\ (d = d0 /\ Pd /\ DINV Xdrv d s mo RNG A k /\ k + (c + n) <= kb /\ kb <= K_SEC));
      [| intros d s mo RNG A k HP; split; [exact (proj1 (proj2 HP))| exact HP]| intros x d s mo RNG A k H0; exact H0].
    apply MokPrimA.dspecT_pure_pre. intros HP.
    destruct (m (hooksD req garb) (mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) [])) as [[a0 g0]|bs k0|code|k0] eqn:E.
    - destruct (HL HP a0 g0 eq_refl) as (HLo & HN & Hn & HF).
      eapply MokLogicA.dspecT_conseq;
        [eapply (MokPrimA.zlift_DBR NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK RPR A0 req garb m Xdrv kb
                   (c + N a0) (n - N a0) d0 Pd (fun a d => a = a0 /\ F' a d)); [lia|]| |].
      + intros HP' a g E'. rewrite E in E'. injection E' as <- <-.
        split; [exact HLo| split; [lia| intros ps Hlen; split; [reflexivity| exact (HF ps Hlen)]]].
      + intros d s mo RNG A k (Hd & HP' & HD & H1 & H2). split; [exact Hd| split; [exact HP'| split; [exact HD| split; lia]]].
      + intros a d s mo RNG A k (HD & (-> & Hf) & H1 & H2). split; [exact HD| split; [exact Hf| split; assumption]].
    - eapply MokLogicA.dspecT_conseq;
        [eapply (MokPrimA.zlift_DBR NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK RPR A0 req garb m Xdrv kb
                   c n d0 Pd (fun _ _ => False)); [exact Hc|]| |].
      + intros HP' a g E'. rewrite E in E'. discriminate E'.
      + intros d s mo RNG A k HP'. exact HP'.
      + intros a d s mo RNG A k (_ & [] & _).
    - eapply MokLogicA.dspecT_conseq;
        [eapply (MokPrimA.zlift_DBR NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK RPR A0 req garb m Xdrv kb
                   c n d0 Pd (fun _ _ => False)); [exact Hc|]| |].
      + intros HP' a g E'. rewrite E in E'. discriminate E'.
      + intros d s mo RNG A k HP'. exact HP'.
      + intros a d s mo RNG A k (_ & [] & _).
    - eapply MokLogicA.dspecT_conseq;
        [eapply (MokPrimA.zlift_DBR NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK RPR A0 req garb m Xdrv kb
                   c n d0 Pd (fun _ _ => False)); [exact Hc|]| |].
      + intros HP' a g E'. rewrite E in E'. discriminate E'.
      + intros d s mo RNG A k HP'. exact HP'.
      + intros a d s mo RNG A k (_ & [] & _).
  Qed.

  (** the arena atoms at a frame with the arena laws alone *)
  Lemma zalloc_le1 : forall n Xdrv kb c F, 0 <= c -> MokPrimA.alaws REQOK Xdrv F ->
    dspecT (DB Xdrv kb (c + 1) F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.dsl_zalloc (T:=zt) (H:=zobj) DMAL Lz n) (fun _ => DB Xdrv kb c F).
  Proof.
    intros n Xdrv kb c F Hc HF. eapply MokLogicA.dspecT_conseq; [eapply MokPrimA.zalloc_DBa; eassumption| |].
    - intros d s mo RNG A k HB. eapply MokPrimA.DB_weak; [|exact HB].
      pose proof (MokPrimA.kinc_range (Z.of_N (DSL_ARENA_HDR Lz + n))). lia.
    - intros a d s mo RNG A k HB. exact HB.
  Qed.
  Lemma cstr_le1 : forall cap Xdrv kb c F, 0 <= c -> MokPrimA.alaws REQOK Xdrv F ->
    dspecT (DB Xdrv kb (c + 1) F) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.dsl_cstr (T:=zt) (H:=zobj) DMAL Lz cap) (fun _ => DB Xdrv kb c F).
  Proof.
    intros cap Xdrv kb c F Hc HF. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.dsl_cstr.
    eapply MokLogicA.dspecT_bind; [apply VMP_use; [vmpt| exact (MokPrimA.al_vm _ _ _ HF)]| intros p].
    eapply MokPrimA.dup_DBa; eassumption.
  Qed.
  Lemma opt_le1 : forall (b : bool) (m : MD (option (list Z))) Xdrv kb c F, 0 <= c -> MokPrimA.vstable F ->
    dspecT (DB Xdrv kb (c + 1) F) m (fun _ => DB Xdrv kb c F) ->
    dspecT (DB Xdrv kb (c + 1) F) (if b then m else OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec.DslPrimD.ret None) (fun _ => DB Xdrv kb c F).
  Proof.
    intros b m Xdrv kb c F Hc HF Hm. destruct b; [exact Hm|].
    eapply MokLogicA.dspecT_conseq; [apply (VMP_use _ Xdrv kb (c + 1) F (MokPrimA.VMP_ret' NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA None) HF)| intros d s mo RNG A k H0; exact H0|].
    intros x d s mo RNG A k HB. eapply MokPrimA.DB_weak; [|exact HB]. lia.
  Qed.

  (* ------------------------------------------------------------------------------------------------------------- *)
  (** ** arm 3: def_new: the stream's block (kinc 0), deflateInit2 (at most 5), the library put *)
  Theorem ARM_T_3 : MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 ZSTEP 3%N.
  Proof.
    eapply (MokPrimA.ARM_T_of_DB NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 0); [lia| lia|]. intros Xdrv kb.
    cbn [z_stepD_all]. unfold op_def_new.
    do 5 vstep (F0 Xdrv) (F0_vm Xdrv). cbv zeta. vstep (F0 Xdrv) (F0_vm Xdrv).
    (* the stream's block keeps the headroom (MokRunB.zalloc_G's second frame) *)
    eapply MokLogicA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb 8 (F0 Xdrv)).
    { eapply MokLogicA.dspecT_conseq;
        [apply (MokRunB.zalloc_G NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK LOGOK AMR SIZEOF_z_stream Xdrv kb
                  8 (CAPS Xdrv) MokPrimA.HR); [lia| exact (FLC Xdrv)| intros p d Hr; exact Hr]| |].
      - intros d s mo RNG A k (HD & (HC & Hr) & H1 & H2). rewrite MokWantD2.kinc_stream, Z.add_0_r.
        split; [split; [exact HD| split; [exact HC| split; assumption]]| exact Hr].
      - intros ra d s mo RNG A k ((HD & HC & H1 & H2) & Hr). split; [exact HD| split; [split; [exact HC| exact Hr]| split; assumption]]. }
    intros ok. destruct (negb ok); [apply ret_end; [lia| intros d [HC _]; exact HC]|].
    cbv zeta.
    eapply MokLogicA.dspecT_bind.
    { apply MokPrimA.dspecT_pt. intros d0.
      eapply MokLogicA.dspecT_conseq;
        [apply (ZLA _ req_fa G0 _ Xdrv kb 3 5 d0 (CAPS Xdrv d0 /\ MokPrimA.HR d0)
                  (fun a => match fst a with Some _ => 1 | None => 0 end) (fun a d => MokWantD2.IDF Xdrv a d) ltac:(lia))| |].
      - intros [HC HR0] ans gh E. cbv beta in E.
        assert (EI : exists lvl wb ml st, deflateInit2_m (hooksD req_fa G0) (mkZCall [] 0 zstrm0) lvl Z_DEFLATED wb ml st
                       (mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) []) = Prog.MRet (ans, gh)).
        { lazymatch type of E with context [if ?b then _ else _] => destruct b end; eexists _, _, _, _; exact E. }
        destruct EI as (lvl & wb & ml & st & E').
        destruct (INIT_DEF Xdrv d0 _ _ _ _ ans gh HC HR0 E') as [HL HF].
        split; [exact HL|]. rewrite MokPrimA.nlarge_rev.
        destruct ans as [[ds|] zr]; cbn [fst].
        + pose proof (MokDefLogA.deflateInit2_nlarge_ok _ _ _ _ _ _ _ _ _ _ _ E' ltac:(cbn; discriminate)).
          split; [lia| split; [lia| intros ps Hlen; exact (HF ps Hlen)]].
        + pose proof (MokDefLogA.deflateInit2_nlarge _ _ _ _ _ _ _ _ _ _ _ E').
          split; [lia| split; [lia| intros ps Hlen; exact (HF ps Hlen)]].
      - intros d s mo RNG A k (-> & HD & (HC & HR0) & H1 & H2). split; [reflexivity|]. split; [split; assumption|].
        split; [exact HD| split; lia].
      - intros ra d s mo RNG A k HB. exact HB. }
    intros [os zr]. cbv beta iota.
    vstep (MokWantD2.IDF Xdrv (os, zr)) (IDF_vm Xdrv (os, zr)).
    destruct os as [ds|]; cbn [fst snd MokWantD2.IDF].
    - lazymatch goal with |- MokLogicA.dspecT _ _ (if ?b then _ else _) _ => destruct b eqn:Erc end.
      + apply (dspecT_fact (OIdef.OI_D (ZO_def (zr_strm zr) ds))); [intros d s mo RNG A k (_ & (_ & Ho & _) & _); exact Ho|].
        intros Ho.
        eapply MokLogicA.dspecT_bind.
        { apply (pre_frame _ Xdrv kb _ _ (capsp Xdrv (LibInvD.def_blks ds))); [intros d (_ & _ & HC); exact HC|].
          eapply MokPutLibA.hput_lib_caps_DB; try eassumption; [lia| discriminate| reflexivity| cbn [LibInvD.obj_blks]; apply Permutation_refl]. }
        intros slot. apply ret_end; [lia| intros d [HC _]; exact HC].
      + apply MokPrimA.dspecT_false. intros d s mo RNG A k (_ & (Hr & _) & _). rewrite Hr in Erc. discriminate Erc.
    - tail (CAPS Xdrv) (CAPS_vm Xdrv).
  Qed.

  (** ** arm 4: def_params: DEF_USED stored first (WD kept), then the params result *)
  Theorem ARM_T_4 : MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 ZSTEP 4%N.
  Proof.
    eapply (MokPrimA.ARM_T_of_DB NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 0); [lia| lia|]. intros Xdrv kb.
    cbn [z_stepD_all]. unfold op_def_params_r2.
    eapply MokLogicA.dspecT_bind; [apply want_def_at| intros w].
    vstep (FW Xdrv w) (FW_vm Xdrv w). vstep (FW Xdrv w) (FW_vm Xdrv w). cbv zeta. vstep (FW Xdrv w) (FW_vm Xdrv w).
    destruct w as [[[[slot hn] z] ds]|]; [| apply ret_end; [lia| intros d [HC _]; exact HC]].
    apply (dspecT_fact (OIdef.OI_D (ZO_def z ds))); [intros d s mo RNG A k (_ & (HC & HW) & _); exact (WD_oid Xdrv slot hn z ds d HC HW)|].
    intros Ho.
    lazymatch goal with |- MokLogicA.dspecT _ _ (if ?b then _ else _) _ => destruct b end;
      [apply ret_end; [lia| intros d [HC _]; exact HC]|].
    cbv zeta.
    eapply MokLogicA.dspecT_bind; [apply (store_W slot hn z ds z ds (Z.lor hn DEF_USED) Xdrv kb 4 eq_refl Ho)| intros u].
    set (W1 := Some (slot, Z.lor hn DEF_USED, z, ds)).
    vstep (FW Xdrv W1) (FW_vm Xdrv W1). cbv zeta.
    vstep (FW Xdrv W1) (FW_vm Xdrv W1).
    lazymatch goal with |- context [deflateParams_pm ?g ds ?zc ?l ?st] =>
      destruct (deflateParams_pm g ds zc l st) as [ds' zr] eqn:Ep;
      destruct (ZArmsDef2.params_facts g ds zc l st ds' zr Ep Ho) as [Hb Ho'] end.
    lazymatch goal with |- context [deflatePending14_m ds'] => destruct (deflatePending14_m ds') as [[r0 pending] bits] end.   (* zlib 1.4 *)
    cbv beta iota zeta.
    eapply MokLogicA.dspecT_bind; [apply (store_same_T slot (Z.lor hn DEF_USED) z ds (zr_strm zr) ds' _ Xdrv kb 4 Hb Ho')| intros u'].
    tail (CAPS Xdrv) (CAPS_vm Xdrv).
  Qed.

  (** ** arm 5: def_tune *)
  Theorem ARM_T_5 : MokLogicA.ARM_T NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 ZSTEP 5%N.
  Proof.
    eapply (MokPrimA.ARM_T_of_DB NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA CAPS 8 0); [lia| lia|]. intros Xdrv kb.
    cbn [z_stepD_all]. unfold op_def_tune.
    eapply MokLogicA.dspecT_bind; [apply want_def_at| intros w].
    do 4 vstep (FW Xdrv w) (FW_vm Xdrv w). cbv zeta.
    destruct w as [[[[slot hn] z] ds]|]; [| apply ret_end; [lia| intros d [HC _]; exact HC]].
    apply (dspecT_fact (OIdef.OI_D (ZO_def z ds))); [intros d s mo RNG A k (_ & (HC & HW) & _); exact (WD_oid Xdrv slot hn z ds d HC HW)|].
    intros Ho.
    lazymatch goal with |- context [deflateTune_m ds ?g ?l ?n ?c] =>
      destruct (deflateTune_m ds g l n c) as [ds' rc0] eqn:Et;
      destruct (ZArmsDef2.tune_facts ds g l n c ds' rc0 Et Ho) as [Hb Ho'] end.
    cbv beta iota zeta.
    eapply MokLogicA.dspecT_bind; [apply (store_same_T slot hn z ds z ds' hn Xdrv kb 4 Hb Ho')| intros u].
    tail (CAPS Xdrv) (CAPS_vm Xdrv).
  Qed.

End ArmsDef38B.
