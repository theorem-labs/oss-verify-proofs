(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS DPSImg RMallocRep RMallocTree RMalloc_iface RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzTsysLawsP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section GzCstore.
  Context {rc : runConstT}.
   
  Variable psegsS : list Segment.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable rclientS : list block -> Z -> Z -> Prop.

   
  Definition GZ_RHEAP_CSTORE : Prop :=
    forall (st : PState) (LB : list block) (sp : Z) (m m' : mem),
      ATOP <= sp -> RHEAP st LB m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsS m m' ->
      (forall x : word, ~ rclientS LB sp (bv_unsigned x) ->
         ~ GzCallP.gz_tsys SYS_B (Z_to_bv 64 RATPS) (bv_unsigned x) -> m' x = m x) ->
      RHEAP st LB m'.

   
  Definition GZ_RAUXV_CSTORE : Prop :=
    forall (st : PState) (LB : list block) (sp : Z) (m m' : mem) (B : Z),
      ATOP <= sp -> rauxv_okS m B -> RHEAP st LB m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsS m m' ->
      (forall x : word, (~ rclientS LB sp (bv_unsigned x)
                         /\ ~ GzCallP.gz_tsys SYS_B (Z_to_bv 64 RATPS) (bv_unsigned x))
                        \/ B <= bv_unsigned x -> m' x = m x) ->
      rauxv_okS m' B.

   
  Definition GZ_RCLIENT_BLK : Prop :=
    forall (LB : list block) (sp a : Z), GzCallP.gz_in_blks LB a -> rclientS LB sp a.
End GzCstore.

 
Section GzCstoreP.
  Context {rc : runConstT}.

  

  Definition img_winsC (W : list (Z * Z)) : list (Z * Z) :=
    (AddrPS.seg2_lo, RMallocRep.RGOT_SSP) :: (RMallocRep.RGOT_SSP + 8, RMallocRep.RSSP_GUARD)
    :: (RMallocRep.RSSP_GUARD + 8, RMallocRep.RLIBC) :: (RMallocRep.RCTX + 928, AddrPS.img_hi) :: W.

  Lemma img_winsC_outside : forall W a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside (img_winsC W) a -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside W a.
  Proof using. intros W a O. cbn [img_winsC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside] in O. destruct O as (_ & _ & _ & _ & O). exact O. Qed.

   
  Lemma img_winsC_cover : forall W a,
    AddrPS.seg2_lo <= a < AddrPS.img_hi -> ~ RMalloc_iface.ralloc_static a -> ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside (img_winsC W) a.
  Proof using.
    intros W a Ha Hs O. unfold RMalloc_iface.ralloc_static in Hs.
    assert (S1 : ~ (RMallocRep.RLIBC <= a < RMallocRep.RCTX + 928)) by tauto.
    assert (S2 : ~ (RMallocRep.RSSP_GUARD <= a < RMallocRep.RSSP_GUARD + 8)) by tauto.
    assert (S3 : ~ (RMallocRep.RGOT_SSP <= a < RMallocRep.RGOT_SSP + 8)) by tauto.
    clear Hs. cbn [img_winsC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside] in O. destruct O as (O1 & O2 & O3 & O4 & _).
    unfold RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP in *. lia.
  Qed.

   
  Lemma img_winsC_ok : forall LB W,
    Forall (RMalloc_iface.rclient_write_ok LB) W -> Forall (RMalloc_iface.rclient_write_ok LB) (img_winsC W).
  Proof using.
    intros LB W FW. unfold img_winsC.
    repeat apply Forall_cons; try exact FW; right; left; cbn [fst snd];
      unfold RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP; lia.
  Qed.

   
  Lemma img_winsC_auxv : forall B W, AddrPS.img_hi <= B ->
    Forall (fun iv : Z * Z => snd iv <= B /\ (snd iv <= DPSImg.RAUXV_CELL \/ DPSImg.RAUXV_CELL + 8 <= fst iv)) W ->
    Forall (fun iv : Z * Z => snd iv <= B /\ (snd iv <= DPSImg.RAUXV_CELL \/ DPSImg.RAUXV_CELL + 8 <= fst iv))
      (img_winsC W).
  Proof using.
    intros B W HB FW. unfold img_winsC.
    repeat apply Forall_cons; try exact FW; cbn [fst snd];
      unfold DPSImg.RAUXV_CELL, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP; lia.
  Qed.

   
  Lemma rclient_outsideC : forall LB sp hi a W,
    ATOP <= sp -> RMalloc_iface.rclient_addr LB sp a -> a < hi -> ~ (ATOP <= a < hi) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside (img_winsC W) a -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside (GzTsysLawsP.blk_winsT LB) a -> False.
  Proof using.
    intros LB sp hi a W HS Hc Hhi O0 OI OB.
    destruct Hc as [Hc|[(Hi & Hs)|(k & Hk & Hr)]].
    - lia.
    - exact (img_winsC_cover W a Hi Hs OI).
    - exact (GzTsysLawsP.outside_blk_winsT LB a k OB Hk Hr).
  Qed.

   
  Lemma gz_rheap_cstoreP :
    @GZ_RHEAP_CSTORE rc DPSImg.psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP RMallocRep.RATP RMalloc_iface.rclient_addr.
  Proof using.
    intros st LB sp m m' HS H WM U.
    eapply (RMalloc_ifaceP.RHEAP_frame_proof st LB m m'
              ((ATOP, 2^64) :: img_winsC
                 ((TrampSysStmt.PLAN_TAB AddrPS.d_fabsent, TrampSysStmt.SYS_END AddrPS.d_fabsent)
                  :: (errno_addr (Z_to_bv 64 RMallocRep.RATP), errno_addr (Z_to_bv 64 RMallocRep.RATP) + 4)
                  :: GzTsysLawsP.blk_winsT LB))); [exact H| |exact WM|].
    - intros x Ox. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside] in Ox. destruct Ox as [O0 OI].
      pose proof (img_winsC_outside _ _ OI) as OT. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside] in OT. destruct OT as (O1 & O2 & OB).
      pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R. change (2 ^ Z.of_N 64) with (2^64) in R.
      apply U.
      + intros Hc. exact (rclient_outsideC LB sp (2^64) (bv_unsigned x) _ HS Hc ltac:(lia) O0 OI OB).
      + intros [Ht|Ht]; [exact (O1 Ht)| exact (O2 Ht)].
    - constructor; [left; cbn [fst]; lia|]. apply img_winsC_ok.
      constructor; [apply GzTsysLawsP.tsys_sys_write_ok|].
      constructor; [apply GzTsysLawsP.tsys_errno_write_ok| apply GzTsysLawsP.blk_winsT_ok].
  Qed.

   
  Lemma gz_rauxv_cstoreP :
    @GZ_RAUXV_CSTORE rc DPSImg.psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP RMallocTree.rauxv_ok RMallocRep.RATP
      RMalloc_iface.rclient_addr.
  Proof using.
    intros st LB sp m m' B HS H HR WM U. pose proof H as (av & vs & r & rnd & _ & _ & _ & AB & _).
    pose proof (@ATOP_lo rc) as AL.
    eapply (RMallocTree.rauxv_ok_frame m m' B
              ((ATOP, B) :: img_winsC
                 ((TrampSysStmt.PLAN_TAB AddrPS.d_fabsent, TrampSysStmt.SYS_END AddrPS.d_fabsent)
                  :: (errno_addr (Z_to_bv 64 RMallocRep.RATP), errno_addr (Z_to_bv 64 RMallocRep.RATP) + 4)
                  :: GzTsysLawsP.blk_winsT LB))); [exact H| |exact WM|].
    - intros x Ox. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside] in Ox. destruct Ox as [O0 OI].
      pose proof (img_winsC_outside _ _ OI) as OT. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside] in OT. destruct OT as (O1 & O2 & OB).
      apply U. destruct (Z_lt_ge_dec (bv_unsigned x) B) as [L|L]; [left; split| right; lia].
      + intros Hc. exact (rclient_outsideC LB sp B (bv_unsigned x) _ HS Hc L O0 OI OB).
      + intros [Ht|Ht]; [exact (O1 Ht)| exact (O2 Ht)].
    - constructor; [cbn [fst snd]; split; [lia|]; right; unfold DPSImg.RAUXV_CELL; lia|].
      apply img_winsC_auxv; [lia|].
      constructor; [cbn [fst snd]; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, DPSImg.RAUXV_CELL;
                    split; [lia| left; lia]|].
      constructor; [cbn [fst snd]; unfold RMallocRep.RATP, DPSImg.RAUXV_CELL; rewrite unsigned_lit by lia;
                    split; [lia| left; lia]|].
      apply List.Forall_forall. intros iv Hiv. unfold GzTsysLawsP.blk_winsT in Hiv. apply in_map_iff in Hiv.
      destruct Hiv as (k & <- & Hk). cbn [fst snd].
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HR Hk) as (A0 & _ & N0 & RA & IMG).
      split; [lia|]. unfold DPSImg.RAUXV_CELL. lia.
  Qed.

   
  Lemma gz_rclient_blkP : GZ_RCLIENT_BLK RMalloc_iface.rclient_addr.
  Proof using. intros LB sp a (k & Hk & Hr). right; right. exists k. split; [exact Hk| exact Hr]. Qed.
End GzCstoreP.
