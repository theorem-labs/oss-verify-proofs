(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzCallConcP GzDpostSeqP GzZrC0 GzZrC1 GzReadP AddrPS
  RMalloc_iface RMalloc_ifaceP RMallocRep SchedRepS DPSImg ArmStmtS RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section ReadNext.
  Context {rc : runConstT}.

  

  Lemma rd_prelro_buf : forall (st : PState) (LB : list block) (sp : Z) (X : Z -> Prop) (b len : Z) (m m' : mem),
    ArmStmtS.prelro_cells0 m -> RMalloc_iface.RHEAP st LB m -> (forall a, X a -> GzCallP.gz_in_blks LB a) ->
    PSpPres.rpres LB sp
      (fun a => (X a \/ GzReadP.in_buf b len a)
                \/ GzCallP.gz_xsys AddrPS.d_fabsent SchedRepS.sched_fpS (Z_to_bv 64 RMallocRep.RATP) a) m m' ->
    (forall m1 m2 : mem, ArmStmtS.prelro_cells0 m1 ->
       (forall x : word, ~ GzReadP.in_buf b len (bv_unsigned x) -> m2 x = m1 x) -> ArmStmtS.prelro_cells0 m2) ->
    ArmStmtS.prelro_cells0 m'.
  Proof.
    intros st LB sp X b len m m' P0 RH HX RP HPRL a Ha.
    pose proof Ha as Ha0.
    unfold RDriver_iface.PRELRO_LO, RDriver_iface.PRELRO_HI in Ha0.
    destruct (Z.leb_spec b a) as [Hb1|Hb1]; [destruct (Z.ltb_spec a (b + len)) as [Hb2|Hb2]|].
    -  
      set (M2 := fun x : word => if (b <=? bv_unsigned x) && (bv_unsigned x <? b + len) then m' x else None).
      assert (P2 : ArmStmtS.prelro_cells0 M2).
      { apply (HPRL (fun _ => None) M2); [intros a' _; reflexivity|].
        intros x Hx. unfold M2.
        destruct ((b <=? bv_unsigned x) && (bv_unsigned x <? b + len)) eqn:E; [|reflexivity].
        exfalso. apply Hx. apply andb_prop in E. destruct E as [E1 E2].
        apply Z.leb_le in E1. apply Z.ltb_lt in E2. unfold GzReadP.in_buf. lia. }
      pose proof (P2 a Ha) as E2. unfold M2 in E2.
      assert (EU : bv_unsigned (wa a) = a) by (unfold wa; apply unsigned_lit; lia).
      change (m' (wa a) = None).
      change ((if (b <=? bv_unsigned (wa a)) && (bv_unsigned (wa a) <? b + len) then m' (wa a) else None) = None) in E2.
      rewrite EU in E2.
      rewrite (proj2 (Z.leb_le b a) Hb1), (proj2 (Z.ltb_lt a (b + len)) Hb2) in E2. exact E2.
    -  
      pose proof (P0 a Ha) as N0.
      assert (TPV : bv_unsigned (Z_to_bv 64 RMallocRep.RATP) = RMallocRep.RATP)
        by (unfold RMallocRep.RATP; vm_compute; reflexivity).
      destruct (RP a ltac:(lia)) as [E _].
      + right. left. split; [lia|]. unfold RMalloc_iface.ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX,
          RMallocRep.RERRNO, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP. lia.
      + intros [[Xa|Ba]|[S1|[S2|S3]]].
        * destruct (HX a Xa) as (k & Hk & Hr).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ RH Hk) as R.
          unfold RMalloc_iface.rblock_range in R. lia.
        * unfold GzReadP.in_buf in Ba. lia.
        * unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in S1. lia.
        * rewrite TPV in S2. unfold RMallocRep.RATP in S2. lia.
        * unfold SchedRepS.sched_fpS, DPSImg.PAEF_BLOCK, DPSImg.PAEF_EXT in S3. lia.
      + change (m' (wa a) = None). rewrite E. exact N0.
    -  
      pose proof (P0 a Ha) as N0.
      assert (TPV : bv_unsigned (Z_to_bv 64 RMallocRep.RATP) = RMallocRep.RATP)
        by (unfold RMallocRep.RATP; vm_compute; reflexivity).
      destruct (RP a ltac:(lia)) as [E _].
      + right. left. split; [lia|]. unfold RMalloc_iface.ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX,
          RMallocRep.RERRNO, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP. lia.
      + intros [[Xa|Ba]|[S1|[S2|S3]]].
        * destruct (HX a Xa) as (k & Hk & Hr).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ RH Hk) as R.
          unfold RMalloc_iface.rblock_range in R. lia.
        * unfold GzReadP.in_buf in Ba. lia.
        * unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in S1. lia.
        * rewrite TPV in S2. unfold RMallocRep.RATP in S2. lia.
        * unfold SchedRepS.sched_fpS, DPSImg.PAEF_BLOCK, DPSImg.PAEF_EXT in S3. lia.
      + change (m' (wa a) = None). rewrite E. exact N0.
  Qed.

  Lemma rd_nodup_app_disj : forall {A : Type} (l1 l2 : list A) x, List.NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
  Proof.
    intros A l1. induction l1 as [|y l1 IH]; intros l2 x ND H1 H2; [destruct H1|].
    cbn in ND. inversion ND as [|y' l' NI ND']; subst.
    destruct H1 as [<-|H1]; [apply NI; apply in_or_app; right; exact H2| exact (IH l2 x ND' H1 H2)].
  Qed.

  

  Lemma rd_fresh_drop : forall (st : PState) (LB LBL LBL1 : list block) (m : mem) (SP : Z) (X : Z -> Prop)
      (k : block) (a : Z),
    RMalloc_iface.RHEAP st (LB ++ LBL1) m -> In k LBL1 ->
    (forall k', In k' LBL -> In k' LBL1 ->
       blk_id k <> blk_id k' \/ (forall x, blk_addr k' <= x < blk_addr k' + blk_size k' -> X x)) ->
    (forall k', In k' LBL -> In k' LBL1 \/ (forall x, blk_addr k' <= x < blk_addr k' + blk_size k' -> X x)) ->
    ATOP <= SP -> blk_addr k <= a < blk_addr k + blk_size k ->
    X a \/ (~ RMalloc_iface.rclient_addr (LB ++ LBL) SP a /\ ~ GzCallP.gz_in_blks LBL a).
  Proof.
    intros st LB LBL LBL1 m SP X k a RH Hk HDIFF LEAVE AS Ha.
    assert (Hk' : In k (LB ++ LBL1)) by (apply in_or_app; right; exact Hk).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ k RH Hk') as (R1 & R2 & R3 & R4 & R5).
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ RH) as ND.
    assert (INX : forall k', In k' LBL -> blk_addr k' <= a < blk_addr k' + blk_size k' -> X a).
    { intros k' Hk'L Ha'. destruct (LEAVE k' Hk'L) as [Hin|Hall]; [|exact (Hall a Ha')].
      destruct (HDIFF k' Hk'L Hin) as [NE|HXk]; [exfalso| exact (HXk a Ha')].
      pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ k k' RH Hk'
                    ltac:(apply in_or_app; right; exact Hin) NE) as DJ.
      lia. }
    assert (NLB : forall k', In k' LB -> ~ (blk_addr k' <= a < blk_addr k' + blk_size k')).
    { intros k' Hk'B Ha'.
      assert (NE : blk_id k <> blk_id k').
      { intros E. rewrite map_app in ND.
        apply (rd_nodup_app_disj (map blk_id LB) (map blk_id LBL1) (blk_id k) ND);
          [rewrite E; apply in_map; exact Hk'B| apply in_map; exact Hk]. }
      pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ k k' RH Hk'
                    ltac:(apply in_or_app; left; exact Hk'B) NE) as DJ.
      lia. }
    destruct (Exists_dec (fun k' => blk_addr k' <= a < blk_addr k' + blk_size k') LBL) as [EX|NEX].
    { intros k'. destruct (Z_le_dec (blk_addr k') a); [|right; lia].
      destruct (Z_lt_dec a (blk_addr k' + blk_size k')); [left; lia| right; lia]. }
    - left. apply Exists_exists in EX. destruct EX as (k' & Hk'L & Ha'). exact (INX k' Hk'L Ha').
    - right. split.
      + intros [HS|[[H1 H2]|(b & Hb & Hr)]].
        * lia.
        * lia.
        * apply in_app_or in Hb. destruct Hb as [Hb|Hb]; [exact (NLB b Hb Hr)|].
          apply NEX. apply Exists_exists. exists b. split; [exact Hb| exact Hr].
      + intros (k' & Hk'L & Ha'). apply NEX. apply Exists_exists. exists k'. split; [exact Hk'L| exact Ha'].
  Qed.

   
  Lemma zpre_next_pr : forall (D T D2 T2 : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra ra2 sp tp : word) (fc : bv 32) (lo B : Z) (X : Z -> Prop) (st' : PState) (d' : DS) (m' : mem)
      (LBL' : list block) (fc' : bv 32),
    GzZrC0.ZCPRE D T m st d LB LBL ra sp tp fc lo B ->
    GzZrC1.ZCPOSTC sp tp LB LBL X lo m st' d' m' LBL' fc' B ->
    GzCallConcP.gzc_prelro0 m' ->
    (forall i, 0 <= i < 8 -> ~ X (bv_unsigned tp - 48 + i)) ->
    D2 <= D -> bv_unsigned ra2 mod 2 = 0 ->
    DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d' -> DState.d_alloc_n d' + T2 < 2^31 ->
    GzZrC0.ZCPRE D2 T2 m' st' d' LB LBL' ra2 sp tp fc' lo B.
  Proof.
    unfold GzZrC0.ZCPRE, GzZrC1.ZCPOSTC, GzCallP.gz_call_pre, GzCallP.gz_call_post, GzCallP.gz_dpre, GzCallP.gz_xpre,
      GzCallP.gz_dpost, GzCallP.gz_xpost.
    intros D TICKS D2 TICKS2 m st d LB LBL ra ra2 sp tp fc lo B X st' d' m' LBL' fc'
      [(HRH & HLR & HND & HRA & HSPB & HSYS & HERR & HSCH & HATOP & HBRK)
       (HTP & HSP16 & HRA2 & HFRM & HB47 & HPRE & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS)]
      ((HMI' & HSTK' & HRA' & HRH' & HLR' & HRP & HSC' & HERR' & HSCH' & HKEEP) & (HFRM' & HBRK') & HND' & HIDS')
      HPRE' HXT HD2 Hra2 HS32' HCFG' HAN HANT2.
    subst tp.
    unfold TrampSysStmt.sys_pre, TrampSysStmt.errno_pre in *.
    destruct HSYS as (HSC & HSTK & HLO & HMI & HWIN & HTP164).
    destruct HERR as (HEC & HEW1 & HEW2).
    assert (HLOC' : GzCallP.gz_locale_ok GzCallConcP.gzc_psegs m' (Z_to_bv 64 GzCallConcP.gzc_RATP)).
    { destruct HLOC as (H48 & L & c & HL & Hc & Hrom).
      split; [exact H48|].
      pose proof (bv_unsigned_in_range 64 (Z_to_bv 64 GzCallConcP.gzc_RATP)) as Htp.
      change (bv_modulus 64) with (2 ^ 64) in Htp.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_at_bound _ _ _ _ Hc) as [HcA HcB].
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.csize]
        in HcB.
      destruct (GzDpostSeqP.gzpn_ro_c8_rom GzCallConcP.gzc_psegs m' (bv_unsigned L + 40) ltac:(lia) ltac:(lia) Hrom)
        as [c' Hc'].
      exists L, c'. split; [|split; [exact Hc'|exact Hrom]].
      apply (GzDpostSeqP.gzpn_ro_cells_agree GzCallConcP.gzc_psegs m m' _ _ HL).
      intros i Hi. cbn in Hi.
      destruct (GzCallConcP.gzc_tls_client (LB ++ LBL) (bv_unsigned sp) (Z.of_nat i) ltac:(lia)) as [Hcl Hxs].
      refine (proj1 (GzCallConcP.gzc_rpres_client (LB ++ LBL) (bv_unsigned sp) _ m m' _ HRP _ Hcl _)); [lia|].
      intros [HXa | HXs]; [exact (HXT (Z.of_nat i) ltac:(lia) HXa) | exact (Hxs HXs)]. }
    split.
    - refine (conj HRH' (conj HLR' (conj HND' (conj HRA' (conj HSPB (conj _ (conj _ (conj HSCH' (conj HATOP HBRK'))))))))).
      + refine (conj HSC' (conj HSTK' (conj _ (conj HMI' (conj _ HTP164))))); lia.
      + refine (conj HERR' (conj _ HEW2)). lia.
    - refine (conj eq_refl (conj HSP16 (conj Hra2 (conj HFRM' (conj HB47 (conj HPRE' (conj HLOC'
               (conj _ (conj _ (conj HANT2 (conj _ HIDS'))))))))))).
      + rewrite HS32'. exact HS32.
      + lia.
      + rewrite HCFG'. exact HCFG.
  Qed.
End ReadNext.
