(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState Deflate Api14 Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require A_blkInitU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS LibBlkMap LibBlkMapKeep GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDeflInitCalleeS GzDinitSimS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ZLogCompress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP TrampSysStmt SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require DUSImg AddrUS SchedRepSU GzCallConcU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_iface RMallocRep RMalloc_ifaceP GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres ZdStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcHkStmtSUW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdInitZcSUW.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module CC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzCallConcU.
Module URI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.
Module URIP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.
Module URR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocRep.
Module UGR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.

#[local] Abbreviation mem := (word -> option byte).

 
 
 
Lemma blk_lookup_in_mapU : forall {ptr} (x : N) (l : list (N * (ptr * Z))) e,
  ZHooksD.blk_lookup x l = Some e -> In x (map fst l).
Proof.
  intros ptr x l. induction l as [|[b' pq] l IH]; intros e H; cbn in H |- *; [discriminate|].
  destruct (N.eqb b' x) eqn:E.
  - apply N.eqb_eq in E. left. exact E.
  - right. exact (IH e H).
Qed.

Lemma blk_lookup_app_lU : forall {ptr} (x : N) (l1 l2 : list (N * (ptr * Z))) e,
  ZHooksD.blk_lookup x l1 = Some e -> ZHooksD.blk_lookup x (l1 ++ l2) = Some e.
Proof.
  intros ptr x l1 l2. induction l1 as [|[b' pq] l1 IH]; intros e H; cbn in H |- *; [discriminate|].
  destruct (N.eqb b' x); [exact H| exact (IH e H)].
Qed.

Lemma blk_lookup_app_rU : forall {ptr} (x : N) (l1 l2 : list (N * (ptr * Z))),
  ~ In x (map fst l1) -> ZHooksD.blk_lookup x (l1 ++ l2) = ZHooksD.blk_lookup x l2.
Proof.
  intros ptr x l1 l2. induction l1 as [|[b' pq] l1 IH]; intros H; cbn in H |- *; [reflexivity|].
  destruct (N.eqb b' x) eqn:E.
  - apply N.eqb_eq in E. exfalso. apply H. left. exact E.
  - apply IH. intros Hin. apply H. right. exact Hin.
Qed.

Lemma blk_lookup_of_inU : forall {ptr} (x : N) (l : list (N * (ptr * Z))),
  In x (map fst l) -> exists e, ZHooksD.blk_lookup x l = Some e.
Proof.
  intros ptr x l. induction l as [|[b' pq] l IH]; intros H; cbn in H |- *; [contradiction|].
  destruct (N.eqb b' x) eqn:E; [exists pq; reflexivity|].
  destruct H as [H|H]; [apply N.eqb_neq in E; contradiction| exact (IH H)].
Qed.

Lemma nodup_app_disjU : forall {A} (l1 l2 : list A),
  List.NoDup l1 -> List.NoDup l2 -> (forall x, In x l1 -> ~ In x l2) -> List.NoDup (l1 ++ l2).
Proof.
  intros A l1. induction l1 as [|x l1 IH]; intros l2 H1 H2 HD; cbn; [exact H2|].
  inversion H1 as [|? ? Hx H1']; subst. constructor.
  - intros Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin]; [exact (Hx Hin)| exact (HD x (or_introl eq_refl) Hin)].
  - apply IH; [exact H1'| exact H2|]. intros y Hy. apply HD. right. exact Hy.
Qed.

 
Lemma bytes_of_mrdU : forall (segs : list Segment) (m : mem) (n : nat) (a : Z), 0 <= a -> a + Z.of_nat n <= 2^64 ->
  (forall i, (i < n)%nat -> Mem.mrd segs m (Mem.wa (a + Z.of_nat i)) <> None) ->
  exists bs, length bs = n /\ Mem.bytes_at segs m a bs.
Proof.
  intros segs m n. induction n as [|n IH]; intros a H0 H1 H.
  - exists []. split; [reflexivity|]. unfold Mem.bytes_at. cbn [length]. split; [lia|]. split; [lia|].
    intros i Hi. lia.
  - destruct (Mem.mrd segs m (Mem.wa a)) as [b|] eqn:E.
    + destruct (IH (a + 1)) as (bs & L & Bs); [lia| lia| |].
      { intros i Hi. replace (a + 1 + Z.of_nat i) with (a + Z.of_nat (S i)) by lia. apply H. lia. }
      exists (b :: bs). split; [cbn [length]; lia|].
      destruct Bs as (B0 & B1 & B2). unfold Mem.bytes_at. cbn [length]. split; [lia|]. split; [lia|].
      intros [|i] Hi; cbn [nth_error].
      * rewrite Z.add_0_r. exact E.
      * replace (a + Z.of_nat (S i)) with (a + 1 + Z.of_nat i) by lia. apply B2. lia.
    + exfalso. apply (H 0%nat); [lia|]. rewrite Z.add_0_r. exact E.
Qed.

 
Lemma window_cellsU : forall (m : mem) (a : Z) (n : nat),
  0 <= a -> a + Z.of_nat n <= 2^64 -> Mem.wr_at DUSImg.psegsUS m a (Z.of_nat n) ->
  (forall x, a <= x < a + Z.of_nat n -> x + 1 <= AddrUS.img_lo \/ AddrUS.img_hi <= x) ->
  exists bs, rw_cells DUSImg.psegsUS m a [CB n bs].
Proof.
  intros m a n H0 H1 W HO.
  destruct (bytes_of_mrdU DUSImg.psegsUS m n a H0 H1) as (bs & L & Bs).
  { intros i Hi. pose proof W as (_ & _ & W3). pose proof (W3 (Z.of_nat i) ltac:(lia)) as Wi.
    assert (R : 0 <= a + Z.of_nat i < 2^64) by lia.
    assert (Ov : bv_unsigned (Mem.wa (a + Z.of_nat i)) + 1 <= AddrUS.img_lo
                 \/ AddrUS.img_hi <= bv_unsigned (Mem.wa (a + Z.of_nat i))).
    { rewrite Mem.wa_unsigned by exact R. apply HO. lia. }
    rewrite (DUSImg.ref_mrd_overlay m _ Ov). rewrite (DUSImg.ref_wview_overlay m _ Ov) in Wi. exact Wi. }
  exists bs. apply InitMem.rw_cells_of_parts.
  - cbn. split; [exact L| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact Bs.
  - cbn [cells_size csize]. rewrite Nat.add_0_r. exact W.
Qed.

 
 
 
Section GzDinitBridgeU.
  Context {rc : runConstT}.

  Theorem dinit_gz_spec_zSU :
    @GzDeflInitCalleeS.dinit_gz_spec_zS_stmt rc DUSImg.psegsUS AddrUS.d_fabsent CC.gzc_RHEAPU CC.gzc_rpresU
      CC.gzc_lbl_relU CC.gzc_sched_repU CC.gzc_sched_fpU CC.gzc_rauxv_okU CC.gzc_RATPU CC.gzc_prelro0U
      CC.gzc_bmapU UGR.gz_defrepC AddrUS.f_deflateInit2_ ZdStmtDU.U_ZLIB_VERSION_STR ZdStmtDU.ZD_STACK_U.
  Proof using Type.
    unfold GzDeflInitCalleeS.dinit_gz_spec_zS_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL pv level strategy
           lo B junk0 junk1 HC HP8 HP0 HBLK HLV HST PRE.
    destruct PRE as (Hdpre & Hxpre).
    destruct Hdpre as (HR0 & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK).
    destruct Hxpre as (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS).
    subst tp.
    assert (EA : errno_addr (Z_to_bv 64 URR.RATP) = URR.RERRNO) by (vm_compute; reflexivity).
    rewrite EA in HERR.
     
    assert (R0 : GzDinitSimS.dsim_rel (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) (ZHooksS.gs0 d)
                   (ZHooksD.mkG (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) [])).
    { unfold ZHooksS.gs0. cbn. repeat split. }
    destruct (GzDinitSimS.dsim_dinit14 ZHooksD.G0 _ _ (ZIface.mkZCall [] 0 ZIface.zstrm0) level 8 31 8 strategy _ _ R0)
      as ([os zr] & gs' & gz' & _ & ED1 & _).
    assert (ED : Deflate.deflateInit2_m (ZHooksD.hooksD ZHooksD.req_zc ZHooksD.G0) (ZIface.mkZCall [] 0 ZIface.zstrm0) level
                   ZIface.Z_DEFLATED 31 8 strategy
                   (ZHooksD.mkG (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) []) = Prog.MRet ((os, zr), gz')).
    { rewrite <- ZLogCompress.deflateInit2_14_G0. exact ED1. }
    clear ED1 R0.
     
    pose proof (@ZdInitZcSUW.init2_zc_okSUW rc d st LB LBL m ra sp gp (Z_to_bv 64 URR.RATP) t0 t1 t2 s0 s1 s2 s3 s4 s5
                  s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo B pv level 31 8 strategy
                  (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d))) junk0 junk1 HR0 HL0 HSCH HERR eq_refl HBRK HAUX HMI HPRE
                  HSTK HATL ltac:(lia) HSPB HB47 HSP16 eq_refl HRA HFRM HS32 HAN0 HANT HCFG HIDS HC HP8 HP0
                  (or_intror (or_intror HBLK)) (or_introl HBLK) HLV ltac:(lia) ltac:(lia) HST) as Z0.
    eapply (GzDinitSimS.dinit_lift_bridgeV raw_malloc raw_free DUSImg.psegsUS _ level strategy d st _ _ _ (os, zr) gz' ED);
      [| exact Z0].
    clear Z0.
    intros d' st' ms' HPOST. cbv beta iota in HPOST.
    destruct HPOST as (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3' & t4' & t5' & t6' & FR' & fc' & m' & nb & NL
                       & EMS & FRM' & ED' & ERRV & TK & NBR & NBN & LRN & RH' & BRK' & SO' & AEF' & MI' & STK' & ERR'
                       & AUX' & RP' & WR' & RCR & RES).
     
    assert (EB : DState.d_blocks d' = nb ++ DState.d_blocks d) by (rewrite ED'; reflexivity).
    assert (ESC : DState.d_sched32 d' = DState.d_sched32 d) by (rewrite ED'; reflexivity).
    assert (ECF : DState.d_cfg d' = DState.d_cfg d) by (rewrite ED'; reflexivity).
    assert (ESY : DslZlibS.zt_sys (DState.d_t d') = DslZlibS.zt_sys (DState.d_t d)) by (rewrite ED'; reflexivity).
    destruct HIDS as (HID1 & HID2).
    assert (DJ : forall x, In x (map fst nb) -> ~ In x (map fst (DState.d_blocks d))).
    { intros x Hx1 Hx2. apply in_map_iff in Hx2. destruct Hx2 as (y & Ey & Hy).
      rewrite Forall_forall in HID1. pose proof (HID1 y Hy) as Hlt. rewrite Ey in Hlt.
      pose proof (NBR x Hx1) as Hr. lia. }
    assert (ND : List.NoDup (map fst (DState.d_blocks d'))).
    { rewrite EB, map_app. apply nodup_app_disjU; [exact NBN| exact HID2| exact DJ]. }
    assert (LR' : LibBlkMap.lbl_rel (nb ++ DState.d_blocks d) (NL ++ LBL)) by (apply LibBlkMap.lbl_rel_app; assumption).
     
    destruct HBLK as (k & Hk & Hk1 & Hk2).
    pose proof (URIP.RHEAP_block_range_proof _ _ _ k HR0 Hk) as (KB0 & _ & _ & KB1 & KB2).
    assert (WIN : exists j1 j2 : list byte,
               rw_cells DUSImg.psegsUS m' (pv + 16) [CB 8 j1] /\ rw_cells DUSImg.psegsUS m' (pv + 40) [CB 72 j2]).
    { pose proof WR' as (W0 & W1 & _). unfold ZdStmtDU.ZSTRM_SIZE in W1.
      assert (WA : Mem.wr_at DUSImg.psegsUS m' (pv + 16) (Z.of_nat 8)).
      { apply (InitMem.wr_at_sub DUSImg.psegsUS m' pv ZdStmtDU.ZSTRM_SIZE); [exact WR'| lia|].
        unfold ZdStmtDU.ZSTRM_SIZE. lia. }
      assert (WB : Mem.wr_at DUSImg.psegsUS m' (pv + 40) (Z.of_nat 72)).
      { apply (InitMem.wr_at_sub DUSImg.psegsUS m' pv ZdStmtDU.ZSTRM_SIZE); [exact WR'| lia|].
        unfold ZdStmtDU.ZSTRM_SIZE. lia. }
      assert (OA : forall x, pv + 16 <= x < pv + 16 + Z.of_nat 8 -> x + 1 <= AddrUS.img_lo \/ AddrUS.img_hi <= x).
      { intros x Hx. clear - Hx Hk1 Hk2 KB2. lia. }
      assert (OB : forall x, pv + 40 <= x < pv + 40 + Z.of_nat 72 -> x + 1 <= AddrUS.img_lo \/ AddrUS.img_hi <= x).
      { intros x Hx. clear - Hx Hk1 Hk2 KB2. lia. }
      assert (A0 : 0 <= pv + 16) by lia. assert (A1 : pv + 16 + Z.of_nat 8 <= 2^64) by lia.
      assert (B0 : 0 <= pv + 40) by lia. assert (B1 : pv + 40 + Z.of_nat 72 <= 2^64) by lia.
      destruct (window_cellsU m' (pv + 16) 8 A0 A1 WA OA) as (j1 & J1).
      destruct (window_cellsU m' (pv + 40) 72 B0 B1 WB OB) as (j2 & J2).
      exists j1, j2. split; [exact J1| exact J2]. }
    unfold GzDeflInitCalleeS.dinit_post. cbv beta iota.
    exists t0', t1', t2', a1, a2, a3, a4, a5, a6, a7, t3', t4', t5', t6', FR', fc', m', (NL ++ LBL).
    split; [exact EMS|]. split; [exact RCR|].
    split.
    {  
      unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
      split; [| split; [split; [exact FRM'| exact BRK']| split; [exact ND|]]].
      - split; [exact MI'|]. split; [exact STK'|]. split; [exact AUX'|]. split; [exact RH'|].
        split; [rewrite EB; exact LR'|].
        split.
        {  
          intros a Ha Hc Hx. apply RP'; [exact Ha| exact Hc|]. intros HX. apply Hx.
          destruct HX as [HW|HW]; [left; exact HW|].
          right. right. right. left. lia. }
        split.
        {  
          rewrite ESY.
          apply (SysCellsP.sys_cells_magree DUSImg.psegsUS AddrUS.d_fabsent
                   (fun a => URI.rclient_addr (LB ++ LBL) (bv_unsigned sp) a /\ ~ ZcHkStmtSUW.zdcXW pv a) m m');
            [| | exact HSYS].
          - intros a Ha (Hc & Hx). exact (RP' a Ha Hc Hx).
          - intros a Ha. split.
            + right. left. split; [unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in Ha; clear - Ha; lia|].
              unfold URI.ralloc_static, URR.RLIBC, URR.RCTX, URR.RERRNO, URR.RSSP_GUARD, URR.RGOT_SSP.
              unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in Ha. clear - Ha; lia.
            + intros HX. destruct HX as [HW|HW].
              * apply (CC.gzc_heap_apart_xsysU st (LB ++ LBL) m a HR0).
                -- exists k. split; [exact Hk|]. unfold ZcHkStmtSUW.gzdi_win in HW. lia.
                -- left. exact Ha.
              * unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, DUSImg.PAEF_BLOCK in *. clear - Ha HW. lia. }
        split; [rewrite EA; exact ERR'|].
        split; [exact AEF'|].
        intros k0 Hk0. left. apply in_or_app. right. exact Hk0.
      - unfold GzCallP.gz_ids_ok. split; [| exact ND]. rewrite EB.
        apply Forall_app. split.
        + rewrite Forall_forall. intros y Hy. pose proof (NBR (fst y) (in_map fst nb y Hy)) as Hr. lia.
        + rewrite Forall_forall in HID1 |- *. intros y Hy. pose proof (HID1 y Hy) as Hlt. lia. }
    split.
    {  
      intros x e Hx. left. rewrite EB. rewrite blk_lookup_app_rU; [exact Hx|].
      intros Hin. exact (DJ x Hin (blk_lookup_in_mapU x _ e Hx)). }
    split.
    { intros x e k0 _ _ H3. apply in_or_app. right. exact (LibBlkMap.bmap_In _ _ _ _ H3). }
    split; [unfold ZdStmtDU.ZD_TICKS in TK; unfold GzDeflInitCalleeS.GZ_DEFLATEINIT2_TICKS; lia|].
    split; [exact ESC|]. split; [exact ECF|]. split; [exact ESY|].
    unfold GzDeflInitCalleeS.gzdi_res.
    destruct os as [ds|].
    - destruct RES as (RC & PERM & SRP & GH).
      split; [exact RC|].
      split; [rewrite EB; exists (fun _ => None); exact (SRP (fun _ => None))|].
      split; [exact (A_blkInitU.blk_ok_init _ _ _ _ _ _ _ _ _ ds zr gz' ED)|].
      split; [exact GH|].
      split; [| exact WIN].
      intros b Hb.
      assert (Hb1 : In b (map fst nb)) by (apply (Permutation_in b (Permutation_sym PERM)); exact Hb).
      split; [exact (NBR b Hb1)|].
      destruct (blk_lookup_of_inU b nb Hb1) as (e & Ee).
      destruct (LibBlkMapKeep.lookup_bmap (nb ++ DState.d_blocks d) (NL ++ LBL) b e LR'
                  (blk_lookup_app_lU b nb _ e Ee)) as (k0 & Ek0 & _ & _).
      exists k0. rewrite EB. split; [exact Ek0| exact (LibBlkMap.bmap_In _ _ _ _ Ek0)].
    - destruct RES as (RC & Enb & ENL). subst nb NL.
      split; [exact RC|]. split; [reflexivity| exact WIN].
  Qed.
End GzDinitBridgeU.
