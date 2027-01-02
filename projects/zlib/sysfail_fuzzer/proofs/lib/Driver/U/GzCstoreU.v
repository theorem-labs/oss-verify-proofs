(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt GzCallP GzCstoreP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS DUSImg RMallocRep RMallocTree RMalloc_iface RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GzTsysLawsU.
Import ListNotations.
Open Scope Z_scope.

Section GzCstoreU.
  Context {rc : runConstT}.

  

  Definition img_winsCU (W : list (Z * Z)) : list (Z * Z) :=
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.seg2_lo, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RGOT_SSP)
    :: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RGOT_SSP + 8,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RSSP_GUARD)
    :: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RSSP_GUARD + 8,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RLIBC)
    :: (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RCTX + 928, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.img_hi)
    :: W.

  Lemma img_winsCU_outside : forall W a,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside (img_winsCU W) a ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside W a.
  Proof using.
    intros W a O. cbn [img_winsCU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside] in O.
    destruct O as (_ & _ & _ & _ & O). exact O.
  Qed.

   
  Lemma img_winsCU_cover : forall W a,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.seg2_lo <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.img_hi ->
    ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.ralloc_static a ->
    ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside (img_winsCU W) a.
  Proof using.
    intros W a Ha Hs O. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.ralloc_static in Hs.
    assert (S1 : ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RLIBC <= a
                    < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RCTX + 928)) by tauto.
    assert (S2 : ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RSSP_GUARD <= a
                    < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RSSP_GUARD + 8)) by tauto.
    assert (S3 : ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RGOT_SSP <= a
                    < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RGOT_SSP + 8)) by tauto.
    clear Hs. cbn [img_winsCU OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside] in O.
    destruct O as (O1 & O2 & O3 & O4 & _).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RLIBC, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RCTX,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RSSP_GUARD,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RGOT_SSP in *. lia.
  Qed.

   
  Lemma img_winsCU_ok : forall LB W,
    Forall (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_write_ok LB) W ->
    Forall (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_write_ok LB) (img_winsCU W).
  Proof using.
    intros LB W FW. unfold img_winsCU.
    repeat apply Forall_cons; try exact FW; right; left; cbn [fst snd];
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RLIBC, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RCTX,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RSSP_GUARD,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RGOT_SSP; lia.
  Qed.

   
  Lemma img_winsCU_auxv : forall B W, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.img_hi <= B ->
    Forall (fun iv : Z * Z => snd iv <= B /\ (snd iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.DUSImg.RAUXV_CELL
                                              \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.DUSImg.RAUXV_CELL + 8 <= fst iv)) W ->
    Forall (fun iv : Z * Z => snd iv <= B /\ (snd iv <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.DUSImg.RAUXV_CELL
                                              \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.DUSImg.RAUXV_CELL + 8 <= fst iv))
      (img_winsCU W).
  Proof using.
    intros B W HB FW. unfold img_winsCU.
    repeat apply Forall_cons; try exact FW; cbn [fst snd];
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.DUSImg.RAUXV_CELL,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RLIBC, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RCTX,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RSSP_GUARD,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RGOT_SSP; lia.
  Qed.

   
  Lemma rclient_outsideCU : forall LB sp hi a W,
    ATOP <= sp -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_addr LB sp a -> a < hi ->
    ~ (ATOP <= a < hi) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside (img_winsCU W) a ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.GzTsysLawsU.blk_winsT LB) a ->
    False.
  Proof using.
    intros LB sp hi a W HS Hc Hhi O0 OI OB.
    destruct Hc as [Hc|[(Hi & Hs)|(k & Hk & Hr)]].
    - lia.
    - exact (img_winsCU_cover W a Hi Hs OI).
    - exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.GzTsysLawsU.outside_blk_winsT LB a k OB Hk Hr).
  Qed.

   
  Lemma gz_rheap_cstoreU :
    @GzCstoreP.GZ_RHEAP_CSTORE rc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.DUSImg.psegsUS
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_addr.
  Proof using.
    intros st LB sp m m' HS H WM U.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_frame_proof st LB m m'
              ((ATOP, 2^64) :: img_winsCU
                 ((TrampSysStmt.PLAN_TAB OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.d_fabsent,
                   TrampSysStmt.SYS_END OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.d_fabsent)
                  :: (errno_addr (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP),
                      errno_addr (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) + 4)
                  :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.GzTsysLawsU.blk_winsT LB))); [exact H| |exact WM|].
    - intros x Ox. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside] in Ox. destruct Ox as [O0 OI].
      pose proof (img_winsCU_outside _ _ OI) as OT. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside] in OT.
      destruct OT as (O1 & O2 & OB).
      pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R. change (2 ^ Z.of_N 64) with (2^64) in R.
      apply U.
      + intros Hc. exact (rclient_outsideCU LB sp (2^64) (bv_unsigned x) _ HS Hc ltac:(lia) O0 OI OB).
      + intros [Ht|Ht]; [exact (O1 Ht)| exact (O2 Ht)].
    - constructor; [left; cbn [fst]; lia|]. apply img_winsCU_ok.
      constructor; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.GzTsysLawsU.tsys_sys_write_ok|].
      constructor; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.GzTsysLawsU.tsys_errno_write_ok|
                    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.GzTsysLawsU.blk_winsT_ok].
  Qed.

   
  Lemma gz_rauxv_cstoreU :
    @GzCstoreP.GZ_RAUXV_CSTORE rc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.DUSImg.psegsUS
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.d_fabsent OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_addr.
  Proof using.
    intros st LB sp m m' B HS H HR WM U. pose proof H as (av & vs & r & rnd & _ & _ & _ & AB & _).
    pose proof (@ATOP_lo rc) as AL.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rauxv_ok_frame m m' B
              ((ATOP, B) :: img_winsCU
                 ((TrampSysStmt.PLAN_TAB OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.d_fabsent,
                   TrampSysStmt.SYS_END OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.AddrUS.d_fabsent)
                  :: (errno_addr (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP),
                      errno_addr (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP) + 4)
                  :: OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.GzTsysLawsU.blk_winsT LB))); [exact H| |exact WM|].
    - intros x Ox. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside] in Ox. destruct Ox as [O0 OI].
      pose proof (img_winsCU_outside _ _ OI) as OT. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside] in OT.
      destruct OT as (O1 & O2 & OB).
      apply U. destruct (Z_lt_ge_dec (bv_unsigned x) B) as [L|L]; [left; split| right; lia].
      + intros Hc. exact (rclient_outsideCU LB sp B (bv_unsigned x) _ HS Hc L O0 OI OB).
      + intros [Ht|Ht]; [exact (O1 Ht)| exact (O2 Ht)].
    - constructor; [cbn [fst snd]; split; [lia|]; right;
                    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.DUSImg.RAUXV_CELL; lia|].
      apply img_winsCU_auxv; [lia|].
      constructor; [cbn [fst snd]; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END,
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.DUSImg.RAUXV_CELL; split; [lia| left; lia]|].
      constructor; [cbn [fst snd]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.RATP,
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.DUSImg.RAUXV_CELL; rewrite unsigned_lit by lia;
                    split; [lia| left; lia]|].
      apply List.Forall_forall. intros iv Hiv.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.GzTsysLawsU.blk_winsT in Hiv. apply in_map_iff in Hiv.
      destruct Hiv as (k & <- & Hk). cbn [fst snd].
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HR Hk)
        as (A0 & _ & N0 & RA & IMG).
      split; [lia|]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.DUSImg.RAUXV_CELL. lia.
  Qed.

   
  Lemma gz_rclient_blkU : GzCstoreP.GZ_RCLIENT_BLK OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rclient_addr.
  Proof using.
    intros LB sp a (k & Hk & Hr). right; right. exists k. split; [exact Hk| exact Hr].
  Qed.
End GzCstoreU.
