(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface Deflate InflateState InflateHead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftFacts ArmSpecSA ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLogCompress ZLogUncompress ZArmsFacts12.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokLibSA MokCapsKitSA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState DslZlibDS DslZlibDSA ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokLogicSA MokLogicFdsSA MokPrimSA MokTickKitSA MokCapsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad DslPrimD DslRunD ZHooksD.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Keeps.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SysOkKeep59A.
Import ListNotations.
Open Scope Z_scope.

Section ArmsAllSA.
  Variable NMAX : nat.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z) (H : Z -> Z).
  Variable OWNA : list (aptr * Z) -> PStateA -> Model -> Prop.
  #[local] Notation ZT := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt.
  #[local] Notation ZOBJ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj.
  Variable REQOK : list (aptr * Z) -> Z -> Prop.
  #[local] Notation LOGOK := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.LOGOK REQOK).
  #[local] Notation dspecT := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT NMAX).
  #[local] Notation DINV := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.DINV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA (T:=ZT) (Hd:=ZOBJ)).
  #[local] Notation CAPS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.CAPS.
  #[local] Notation flaws := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.flaws REQOK LOGOK).
  #[local] Notation ZSTEP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZSTEPSA RESV
                                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_sc_io).
  #[local] Notation TGT := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDSA.zlib_targetSA RESV ZSTEP
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKDA RESV)
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKIA RESV)
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKGA RESV)
                              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerDI.zser_defS
                              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerDI.zser_infS
                              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerS.ser_gzS
                              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZSerS.ser_fdS).
  #[local] Notation FSZ d := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.sysm_file_size
                                (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_sys (d_t d))
                              <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FILE_MAX).
  #[local] Notation KS_SA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.KS_SA.
   
  #[local] Notation SOKPRE d := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SysOkKeep59A.sysok_preA d).
  Hypothesis IOR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.IO_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Hypothesis AMRF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicFdsSA.AMALLOC_FDS NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK.
  Hypothesis RPR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.REPLAY_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA LOGOK.
  Hypothesis HFRF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicFdsSA.AFREE_FDS NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Hypothesis OWNA_so : forall X s v mo, OWNA X s mo -> OWNA X (set_so_psa v s) mo.
  Hypothesis OWNA_perm : forall X Y s mo, Permutation X Y -> OWNA X s mo -> OWNA Y s mo.
  Hypothesis HREQ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.REQ_ROOM REQOK.
  Hypothesis HAR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsSA.REQ_ARENA REQOK.
   
  Hypothesis FL : forall Xdrv, flaws Xdrv (CAPS Xdrv).

  #[local] Notation DS := (dstate aptr ZT ZOBJ).
  #[local] Notation vmeq := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.vmeq.
  #[local] Notation vstable := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.vstable.
  #[local] Notation rplay := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.rplay.
  #[local] Notation DB := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.DB NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  #[local] Notation WTA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.WTA.
  #[local] Notation KGZ_TK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S.
  #[local] Notation zliftZC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.zliftZC.
  #[local] Notation has_deny := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny.
  #[local] Notation hooksD := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.hooksD.
  #[local] Notation mkG := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.mkG.
  #[local] Notation zg_log := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.zg_log.
  #[local] Notation zg_tick := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.zg_tick.
  #[local] Notation MRet := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet.

   
  Ltac zc_side := first [ exact IOR | exact RPR | exact OWNA_so
                        | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicFdsSA.amalloc_rule_of_fds
                                   NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK AMRF) ].

   
  Lemma vmeq_errno : forall (d : DS) e,
    vmeq d (sd_t d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt_set_errno (d_t d) e)).
  Proof.
    intros d e. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.vmeq. cbn.
    repeat split.
  Qed.

   
  Lemma zliftZC_DB : forall A0 req garb m Xdrv kb c n d0 (Pd : Prop) (F' : DS -> Prop),
    0 <= c -> vstable F' ->
    (Pd -> forall a g, m (hooksD req garb) (mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) []) = MRet (a, g) ->
       LOGOK Xdrv d0 (rev (zg_log g)) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.nlarge (rev (zg_log g)) <= n
       /\ forall ps, length ps = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.nZA (rev (zg_log g)) ->
                     F' (rplay d0 (rev (zg_log g)) ps (zg_tick g))) ->
    dspecT (fun d s mo RNG A k => d = d0 /\ Pd /\ DINV Xdrv d s mo RNG A k /\ k + (c + n) <= kb /\ kb <= K_SEC)
           (zliftZC (amallocD RESV) afreeD (A:=A0) req garb m)
           (fun _ => DB Xdrv kb c F').
  Proof.
    intros A0 req garb m Xdrv kb c n d0 Pd F' Hc HV HL.
    destruct (Z_le_gt_dec kb K_SEC) as [Hkb|Hkb];
      [| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.dspecT_false; intros d s mo RNG A k (_ & _ & _ & _ & H2); lia].
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_conseq with
      (P := fun d s mo RNG A k => Pd /\ (d = d0 /\ DINV Xdrv d s mo RNG A k /\ k + (c + n) <= kb));
      [| intros d s mo RNG A k (Hd & HP & HD & H1 & H2); split; [exact HP| split; [exact Hd| split; assumption]]
       | intros x d s mo RNG A k H0; exact H0].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.dspecT_pure_pre. intros HP.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.zliftZC.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_bind with (Q1 := fun d1 d s mo RNG A k =>
      d1 = d0 /\ (d = d0 /\ DINV Xdrv d0 s mo RNG A k /\ k + (c + n) <= kb)).
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_get. intros d s mo RNG A k (-> & HD & H1).
      split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.DINV_acct; exact HD|].
      split; [reflexivity| split; [reflexivity| split; assumption]]. }
    intros d1. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.dspecT_pure_pre. intros ->. cbv beta.
    destruct (m (hooksD req garb) (mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) []))
      as [[a g]|bs k0|code|k0] eqn:E;
      [| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_unr; intros d s mo RNG A k (_ & HD & _);
         eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.DINV_acct; exact HD ..].
    destruct (HL HP a g eq_refl) as (HLo & HLn & HLF).
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_bind with (Q1 := fun _ d s mo RNG A k =>
      DINV Xdrv d s mo RNG A k /\ k + c <= kb
      /\ exists ps, length ps = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.nZA (rev (zg_log g))
                    /\ d = sd_blocks d0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.log_apply (rev (zg_log g)) ps (d_blocks d0))).
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_conseq; [apply (RPR Xdrv (kb - c) (rev (zg_log g)) d0)| |].
      + intros d s mo RNG A k (-> & HD & Hk). split; [reflexivity|].
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.nlarge_nonneg (rev (zg_log g))).
        split; [exact HD|]. split; [exact HLo|]. split; lia.
      + intros x d s mo RNG A k (HD & Hk & ps & Hlen & Hd).
        split; [exact HD|]. split; [lia| exists ps; split; [exact Hlen| exact Hd]].
    - intros ?. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb c F').
      + apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_modify. intros d s mo RNG A k (HD & Hk & ps & Hlen & ->).
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.DINV_acct; exact HD|].
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.DINV_blocks; [exact HD| reflexivity| reflexivity]|].
        split; [exact (HLF ps Hlen)| split; assumption].
      + intros ?. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_bind with (Q1 := fun _ => DB Xdrv kb c F').
        * destruct (has_deny (zg_log g)).
          -- apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_modify. intros d s mo RNG A k HB.
             split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.DB_acct; exact HB|].
             eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.DB_vm; [exact HV| exact HB| apply vmeq_errno].
          -- apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_ret. intros d s mo RNG A k HB.
             split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.DB_acct; exact HB| exact HB].
        * intros a'. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_ret. intros d s mo RNG A k HB.
          split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.DB_acct; exact HB| exact HB].
  Qed.

   
  Lemma TK_zliftZC : forall A0 req garb m n, 0 <= n ->
    (forall t sc cf a g, m (hooksD req garb) (mkG t sc cf []) = MRet (a, g) ->
       exists k, zg_tick g = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks k t /\ Z.of_nat k <= n) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.TK (zliftZC (amallocD RESV) afreeD (A:=A0) req garb m) n.
  Proof.
    intros A0 req garb m n Hn Hrun. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.zliftZC.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.TK_getk. intros d s H0 H1. cbv beta.
    destruct (m (hooksD req garb) (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []))
      as [[a g]|bs k0|code|k0] eqn:E; [|exact I ..].
    destruct (Hrun _ _ _ a g E) as (k & Htk & Hk).
    assert (Et : zg_tick g = d_alloc_n d + Z.of_nat k)
      by (rewrite Htk; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks_eq; lia).
    cbv beta iota. unfold bindD, mbind. cbv beta.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Keeps.tall_ebind;
      [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.tall_true|]. intros p _.
    destruct (has_deny (zg_log g)); cbn; rewrite Et; lia.
  Qed.

   
  Lemma KEEPS2_zliftZC : forall A0 req garb m (F F' : DS -> Prop), vstable F' ->
    (forall d0 a g, F d0 -> m (hooksD req garb) (mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) []) = MRet (a, g) ->
       forall ps, length ps = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.nZA (rev (zg_log g)) ->
         F' (rplay d0 (rev (zg_log g)) ps (zg_tick g))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.KEEPS2 F F' (zliftZC (amallocD RESV) afreeD (A:=A0) req garb m).
  Proof.
    intros A0 req garb m F F' HV HL. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.zliftZC.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.KEEPS2_getk. intros d0 Hd0.
    destruct (m (hooksD req garb) (mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) [])) as [[a g]|bs k0|code|k0] eqn:E;
      cbv beta iota zeta; [|apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.KEEPS2_unr ..].
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.KEEPS2_bind
             _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.RSHAPE (rev (zg_log g)) d0));
      [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.replayD_shape2 RESV (rev (zg_log g)) d0)|].
    intros _. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.KEEPS2_bind _ F').
    - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.KEEPS2_modify'. intros d Hd.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.RSHAPE in Hd. destruct Hd as (ps & Hlen & Hd). subst d.
      exact (HL d0 a g Hd0 E ps Hlen).
    - intros _. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.KEEPS2_bind _ F');
        [| intros _; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.KEEPS2_ret'; intros d Hd; exact Hd].
      destruct (has_deny (zg_log g)).
      + apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.KEEPS2_modify'. intros d Hd.
        exact (HV _ _ Hd (vmeq_errno d _)).
      + apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.KEEPS2_ret'. intros d Hd. exact Hd.
  Qed.

   
   
   
  #[local] Notation OKHd := (fun d : DS => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d)).

   
  Lemma okhd_vstable : vstable OKHd.
  Proof.
    intros d d' Hd Hv. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.vmeq in Hv.
    destruct Hv as (_ & _ & _ & Eh & _ & _). cbv beta in Hd |- *. rewrite Eh. exact Hd.
  Qed.

  Ltac zc_kz := unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia.

  

  Lemma TKP_op2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.TKP OKHd
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_uncompress (amallocD RESV) afreeD psa_so set_so_psa)
      (2 + KGZ_TK).
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_uncompress.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.TKP_bind_l with (n1 := 0) (n2 := 2 + KGZ_TK); [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.VMPt_tget; exact okhd_vstable| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.TK_tget| intros t| zc_kz| zc_kz].
    cbv beta zeta.
    match goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.TKP _ (if ?b then _ else _) _ => destruct b end.
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.TKP_of_TK. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.TK_mono _ 0); [first [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.TK_ret' | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.TK_ret]| zc_kz]. }
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.TKP_bind_l with (n1 := 0) (n2 := 2 + KGZ_TK); [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.VMPt_stage; exact okhd_vstable| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.TK_stage| intros inb| zc_kz| zc_kz]. cbv beta zeta.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.TKP_bind_l with (n1 := 0) (n2 := 2 + KGZ_TK); [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.VMPt_bounded; exact okhd_vstable| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.TK_bounded| intros dl| zc_kz| zc_kz]. cbv beta zeta.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.TKP_bind_l with (n1 := 0) (n2 := 2 + KGZ_TK); [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.VMPt_flag; exact okhd_vstable| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.TK_flag| intros two| zc_kz| zc_kz]. cbv beta zeta.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.TKP_bind_l with (n1 := 2) (n2 := KGZ_TK); [| | intros r| zc_kz| lia].
    {  
      apply (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.KEEPS_KEEPS2 _ _)).
      apply KEEPS2_zliftZC; [exact okhd_vstable|].
      intros d0 a g Hd0 _ ps _. cbv beta in Hd0 |- *.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.rplay. exact Hd0. }
    { apply TK_zliftZC; [lia|]. intros t0 sc cf a g E. cbv beta in E.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZLogUncompress.uncompress2_run t0 sc cf
                  (Z.of_N dl) inb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb))
        as (a0 & g0 & E0 & _ & _ & (k & Htk & Hk) & _).
      pose proof (eq_trans (eq_sym E0) E) as Eq. injection Eq as Ea Eg. subst a g.
      exists k. split; [exact Htk| lia]. }
    destruct r as [[[rc0 out] dlen'] slen']. cbv beta iota zeta.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.TKP_bind_l with (n1 := 0) (n2 := KGZ_TK); [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.VMPt_note; exact okhd_vstable| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.TK_note| intros _| zc_kz| lia].
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.TKP_bind_r with (n1 := KGZ_TK) (n2 := 0); [| intros _; first [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.TK_ret' | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.TK_ret]| lia| lia].
    cbv beta zeta.
    match goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.TKP _ (if ?b then _ else _) _ => destruct b end.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.TKP_bind_l with (n1 := 0) (n2 := KGZ_TK); [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zreport; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.VMPt_report; exact okhd_vstable| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zreport; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.TK_report| intros _; cbv beta; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.TK_keep| zc_kz| lia].
    - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.TKP_of_TK. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.TK_mono _ 0); [first [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.TK_ret' | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.TK_ret]| zc_kz].
  Qed.

  Lemma TICK_SA_2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.TICK_T (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d) /\ SOKPRE d) ZSTEP 2%N.
  Proof.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.TICK_T_of_TK _ _ 2%N (2 + KGZ_TK)); [| zc_kz].
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.TKP_mono _ OKHd _ (2 + KGZ_TK) (2 + KGZ_TK)); [intros d [Hd _]; exact Hd| |lia].
    exact TKP_op2.
  Qed.

   
  Lemma OB_op2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.OB
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_uncompress (amallocD RESV) afreeD psa_so set_so_psa) 2.
  Proof.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_uncompress.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.OB_bind_l; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.OB_tget|]. intros t. cbv beta zeta.
    match goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.OB (if ?b then _ else _) _ => destruct b end;
      [apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.OB_mono _ 0); [first [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.OB_ret' | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.OB_ret]| lia]|].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.OB_bind_l; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.OB_stage|]. intros inb. cbv zeta.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.OB_bind_l; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.OB_bounded|]. intros dl. cbv zeta.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.OB_bind_l; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.OB_flag|]. intros two.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.OB_bind_l; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.OB_zliftZC|]. intros r. destruct r as [[[rc0 out] dlen'] slen']. cbv beta iota zeta.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.OB_bind _ _ 1 1 2); [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.OB_znote| |lia]. intros _.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.OB_bind _ _ 1 0 1); [| |lia].
    - cbv beta zeta. match goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.OB (if ?b then _ else _) _ => destruct b end.
      + apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.OB_bind _ _ 1 0 1); [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.OB_zreport| |lia]. intros _. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.OB_mono _ 0); [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.OB_keep| lia].
      + apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.OB_mono _ 0); [first [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.OB_ret' | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.OB_ret]| lia].
    - intros _. first [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.OB_ret' | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.OB_ret].
  Qed.

  Lemma OUTB_SA_2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.OUTB_T (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.RSimD.OKH (d_h d) /\ SOKPRE d) ZSTEP 2%N.
  Proof.
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokTickKitSA.OUTB_T_of_OB _ _ _ 2);
      [exact OB_op2| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_NOTES_MAX; lia].
  Qed.

  

  Lemma zc_arm1_DB : forall Xdrv kb d00,
    dspecT (DB Xdrv kb (KS_SA 1%N) (fun d => CAPS Xdrv d /\ WTA 0 d00 d)) (ZSTEP 1%N)
           (fun _ => DB Xdrv kb 0 (fun d => CAPS Xdrv d /\ WTA (5 + KGZ_TK) d00 d)).
  Proof.
    intros Xdrv kb d00.
    assert (HKS : KS_SA 1%N = 21) by reflexivity.
    assert (Hv : vstable (CAPS Xdrv)) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.fl_vm; exact (FL Xdrv)).
    assert (HF0 : vstable (fun d => CAPS Xdrv d /\ WTA 0 d00 d))
      by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.vstable_and;
          [exact Hv| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.WTA_vm]).
    assert (HF5 : vstable (fun d => CAPS Xdrv d /\ WTA 5 d00 d))
      by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.vstable_and;
          [exact Hv| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.WTA_vm]).
    assert (HF20 : vstable (fun d => CAPS Xdrv d /\ WTA (5 + KGZ_TK) d00 d))
      by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.vstable_and;
          [exact Hv| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.WTA_vm]).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZSTEPSA,
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.z_stepSA_all.
    replace ((1 <=? 26)%N) with true by reflexivity. cbv iota.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.opD_compress,
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote,
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zreport. cbv zeta.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_bind;
      [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.VMP_tget; first [exact HF0| zc_side]|]. intros t. cbv beta.
    match goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT _ _ (if ?b then _ else _) _ => destruct b end.
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.ret_frame; [lia|].
      intros d [Hc Hw]. split; [exact Hc|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.WTA_mono;
        [exact Hw| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia]. }
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_bind;
      [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.stage_res;
         first [exact HF0
               | exact (fun d Hf => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokCapsKitSA.CAPS_BYTES_ok Xdrv d (proj1 Hf))
               | zc_side]|].
    intros inb. cbv beta. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.dspecT_pure_r. intros Hinb.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_bind;
      [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.VMP_flag; first [exact HF0| zc_side]|]. intros f1.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_bind with (Q1 := fun dl d s mo RNG A k =>
      DB Xdrv kb (KS_SA 1%N) (fun d => CAPS Xdrv d /\ WTA 0 d00 d) d s mo RNG A k /\ 0 <= dl).
    { destruct f1.
      - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_ret. intros d s mo RNG A k HB.
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.DB_acct; exact HB| split; [exact HB|]].
        match goal with |- 0 <= (if ?b then _ else _) => destruct b end;
          [lia| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZArmsFacts12.compressBound_nonneg].
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_bind;
          [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.VMP_bounded; first [exact HF0| zc_side]|]. intros b.
        apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_ret. intros d s mo RNG A k HB.
        split; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.DB_acct; exact HB| split; [exact HB| lia]]. }
    intros dlen. cbv beta. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.dspecT_pure_r. intros Hdl.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_bind;
      [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.VMP_choice; first [exact HF0| zc_side]|]. intros lv.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_bind;
      [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.VMP_flag; first [exact HF0| zc_side]|]. intros f2.
     
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_bind with
      (Q1 := fun _ => DB Xdrv kb 16 (fun d => CAPS Xdrv d /\ WTA 5 d00 d)).
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.dspecT_pt. intros d0.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_conseq.
      { apply (zliftZC_DB _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.req_zc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.G0
                 _ Xdrv kb 16 5 d0 (CAPS Xdrv d0 /\ WTA 0 d00 d0) (fun d => CAPS Xdrv d /\ WTA 5 d00 d)); [lia| exact HF5|].
        intros [HC HW] a g E.
        assert (E2 : exists lvl, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Deflate.compress2_m
                                   (hooksD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.req_zc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.G0)
                                   dlen inb lvl (mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) []) = MRet (a, g))
          by (destruct f2; eexists; exact E).
        clear E. destruct E2 as [lvl E2].
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZLogCompress.compress2_run
                    (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) dlen inb lvl)
          as (a0 & g0 & E0 & _ & _ & (k & Htk & Hk) & es & fr & HA & HRq & Hn & _ & HLg & HB).
        pose proof (eq_trans (eq_sym E0) E2) as Eq. injection Eq as Ea Eg. subst a g.
        destruct (HB Hdl Hinb) as (Hfr & _). subst fr.
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.WTA_room_n 0 5 d00 d0 HW
                    ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia) ltac:(lia))
          as [Ht0 Ht5'].
        assert (Ht5 : d_alloc_n d0 + 5 < 2 ^ 32) by (assert (2 ^ 31 < 2 ^ 32) by (vm_compute; reflexivity); lia).
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLibSA.LIBF2_CAPS REQOK HREQ Xdrv d0 es g0 k
                    HC Ht0 Ht5 HA HRq Hn HLg Htk Hk) as [HLo HLF].
        assert (Et : zg_tick g0 = d_alloc_n d0 + Z.of_nat k)
          by (rewrite Htk; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks_eq; lia).
        split; [exact HLo|].
        split; [rewrite HLg; pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.nlarge_lifo es); lia|].
        intros ps Hlen. split; [exact (HLF ps Hlen)|].
        apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.WTA_step 0 5 d00 d0); [exact HW| |lia].
        change (d_alloc_n (rplay d0 (rev (zg_log g0)) ps (zg_tick g0))) with (zg_tick g0).
        rewrite Et. lia. }
      { intros d s mo RNG A k (-> & HD & Hf & H1 & H2). split; [reflexivity|]. split; [exact Hf|].
        split; [exact HD| split; [lia| exact H2]]. }
      { intros x d s mo RNG A k HB. exact HB. } }
    intros [[rc0 out] dlen']. cbv beta iota.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_bind;
      [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.VMP_note; first [exact HF5| zc_side]|]. intros ?.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_bind with
      (Q1 := fun _ => DB Xdrv kb 0 (fun d => CAPS Xdrv d /\ WTA (5 + KGZ_TK) d00 d)).
    { match goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT _ _ (if ?b then _ else _) _ => destruct b end.
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_bind;
          [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.VMP_report; first [exact HF5| zc_side]|]. intros ?.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_conseq;
          [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.keep_DB with (c := 0) (F := CAPS Xdrv) (k := 5) (d00 := d00)
          | intros d s mo RNG A k HB; exact HB
          | intros x d s mo RNG A k HB; exact HB].
        all: try lia.
        all: try exact (FL Xdrv).
        all: try (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX,
                         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia).
        all: try (match goal with |- ~ (_ = _) => discriminate end).
        all: try zc_side.
        all: match goal with |- ?G => idtac "ZC_LEFT_GOAL" G end.
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_conseq;
          [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.VMP_weak with (c := 16) (c' := 0);
             [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.VMP_note; first [zc_side| idtac] | exact HF5| lia]
          | intros d s mo RNG A k HB; exact HB|].
        intros x d s mo RNG A k (HD & (Hc & Hw) & H1 & H2).
        split; [exact HD|]. split; [split; [exact Hc|]|split; assumption].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.WTA_mono;
          [exact Hw| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia]. }
    intros ?. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.VMP_ret'; first [exact HF20| zc_side].
  Qed.

  Lemma ACCT_SA_1 : forall Xdrv kb,
    dspecT (fun d s mo RNG A kk => DINV Xdrv d s mo RNG A kk /\ CAPS Xdrv d /\ kk + KS_SA 1%N <= kb /\ kb <= K_SEC
                                   /\ 0 <= d_alloc_n d /\ d_alloc_n d + 64 < 2 ^ 31)
           (ZSTEP 1%N)
           (fun _ d' s' mo' RNG' A' kk' => DINV Xdrv d' s' mo' RNG' A' kk' /\ kk' <= kb).
  Proof.
    intros Xdrv kb. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.dspecT_pt. intros d00.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_conseq; [exact (zc_arm1_DB Xdrv kb d00)| |].
    - intros d s mo RNG A kk (-> & HD & HC & Hk & Hkb & H0 & H1).
      split; [exact HD|].
      split; [split; [exact HC| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.WTA_start; split; assumption]|].
      split; assumption.
    - intros x d s mo RNG A kk (HD & _ & Hk & _). split; [exact HD| lia].
  Qed.

   
  Lemma zc_arm2_DB : forall Xdrv kb d00,
    dspecT (DB Xdrv kb (KS_SA 2%N) (fun d => CAPS Xdrv d /\ WTA 0 d00 d)) (ZSTEP 2%N)
           (fun _ => DB Xdrv kb 0 (fun d => CAPS Xdrv d /\ WTA (2 + KGZ_TK) d00 d)).
  Proof.
    intros Xdrv kb d00.
    assert (HKS : KS_SA 2%N = 18) by reflexivity.
    assert (Hv : vstable (CAPS Xdrv)) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.fl_vm; exact (FL Xdrv)).
    assert (HF0 : vstable (fun d => CAPS Xdrv d /\ WTA 0 d00 d))
      by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.vstable_and;
          [exact Hv| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.WTA_vm]).
    assert (HF2 : vstable (fun d => CAPS Xdrv d /\ WTA 2 d00 d))
      by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.vstable_and;
          [exact Hv| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.WTA_vm]).
    assert (HF17 : vstable (fun d => CAPS Xdrv d /\ WTA (2 + KGZ_TK) d00 d))
      by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.vstable_and;
          [exact Hv| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.WTA_vm]).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZSTEPSA,
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.z_stepSA_all.
    replace ((2 <=? 26)%N) with true by reflexivity. cbv iota.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.z_stepD_all].
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.opD_uncompress,
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.znote,
           OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibDS.zreport. cbv zeta.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_bind;
      [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.VMP_tget; first [exact HF0| zc_side]|]. intros t. cbv beta.
    match goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT _ _ (if ?b then _ else _) _ => destruct b end.
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.ret_frame; [lia|].
      intros d [Hc Hw]. split; [exact Hc|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.WTA_mono;
        [exact Hw| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia]. }
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_bind;
      [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.VMP_stage; first [exact HF0| zc_side]|]. intros inb.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_bind;
      [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.VMP_bounded; first [exact HF0| zc_side]|]. intros dl.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_bind;
      [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.VMP_flag; first [exact HF0| zc_side]|]. intros two.
     
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_bind with
      (Q1 := fun _ => DB Xdrv kb 16 (fun d => CAPS Xdrv d /\ WTA 2 d00 d)).
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.dspecT_pt. intros d0.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_conseq.
      { apply (zliftZC_DB _ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.req_zc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.G0
                 _ Xdrv kb 16 2 d0 (CAPS Xdrv d0 /\ WTA 0 d00 d0) (fun d => CAPS Xdrv d /\ WTA 2 d00 d)); [lia| exact HF2|].
        intros [HC HW] a g E.
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZLogUncompress.uncompress2_run
                    (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) (Z.of_N dl) inb (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb))
          as (a0 & g0 & E0 & _ & _ & (k & Htk & Hk) & es & HA & HRq & Hn & HLg).
        pose proof (eq_trans (eq_sym E0) E) as Eq. injection Eq as Ea Eg. subst a g.
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.WTA_room_n 0 2 d00 d0 HW
                    ltac:(unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX; lia) ltac:(lia))
          as [Ht0 Ht2'].
        assert (Ht5 : d_alloc_n d0 + 5 < 2 ^ 32) by (assert (2 ^ 31 + 3 <= 2 ^ 32) by (vm_compute; discriminate); lia).
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLibSA.LIBF2_CAPS REQOK HREQ Xdrv d0 es g0 k
                    HC Ht0 Ht5 HA HRq ltac:(lia) HLg Htk ltac:(lia)) as [HLo HLF].
        assert (Et : zg_tick g0 = d_alloc_n d0 + Z.of_nat k)
          by (rewrite Htk; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.ticks_eq; lia).
        split; [exact HLo|].
        split; [rewrite HLg; pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.nlarge_lifo es); lia|].
        intros ps Hlen. split; [exact (HLF ps Hlen)|].
        apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.WTA_step 0 2 d00 d0); [exact HW| |lia].
        change (d_alloc_n (rplay d0 (rev (zg_log g0)) ps (zg_tick g0))) with (zg_tick g0).
        rewrite Et. lia. }
      { intros d s mo RNG A k (-> & HD & Hf & H1 & H2). split; [reflexivity|]. split; [exact Hf|].
        split; [exact HD| split; [lia| exact H2]]. }
      { intros x d s mo RNG A k HB. exact HB. } }
    intros [[[rc0 out] dlen'] slen']. cbv beta iota.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_bind;
      [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.VMP_note; first [exact HF2| zc_side]|]. intros ?.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_bind with
      (Q1 := fun _ => DB Xdrv kb 0 (fun d => CAPS Xdrv d /\ WTA (2 + KGZ_TK) d00 d)).
    { match goal with |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT _ _ (if ?b then _ else _) _ => destruct b end.
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_bind;
          [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.VMP_report; first [exact HF2| zc_side]|]. intros ?.
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_conseq;
          [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.keep_DB with (c := 0) (F := CAPS Xdrv) (k := 2) (d00 := d00)
          | intros d s mo RNG A k HB; exact HB
          | intros x d s mo RNG A k HB; exact HB].
        all: try lia.
        all: try exact (FL Xdrv).
        all: try (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ARM_TICKS_MAX,
                         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia).
        all: try (match goal with |- ~ (_ = _) => discriminate end).
        all: try zc_side.
        all: match goal with |- ?G => idtac "ZC_LEFT_GOAL" G end.
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.ret_frame; [lia|].
        intros d [Hc Hw]. split; [exact Hc|].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.WTA_mono;
          [exact Hw| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia]. }
    intros ?. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.VMP_ret'; first [exact HF17| zc_side].
  Qed.

  Lemma ACCT_SA_2 : forall Xdrv kb,
    dspecT (fun d s mo RNG A kk => DINV Xdrv d s mo RNG A kk /\ CAPS Xdrv d /\ kk + KS_SA 2%N <= kb /\ kb <= K_SEC
                                   /\ 0 <= d_alloc_n d /\ d_alloc_n d + 64 < 2 ^ 31)
           (ZSTEP 2%N)
           (fun _ d' s' mo' RNG' A' kk' => DINV Xdrv d' s' mo' RNG' A' kk' /\ kk' <= kb).
  Proof.
    intros Xdrv kb. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.dspecT_pt. intros d00.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokLogicSA.dspecT_conseq; [exact (zc_arm2_DB Xdrv kb d00)| |].
    - intros d s mo RNG A kk (-> & HD & HC & Hk & Hkb & H0 & H1).
      split; [exact HD|].
      split; [split; [exact HC| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top.MokPrimSA.WTA_start; split; assumption]|].
      split; assumption.
    - intros x d s mo RNG A kk (HD & _ & Hk & _). split; [exact HD| lia].
  Qed.
End ArmsAllSA.
