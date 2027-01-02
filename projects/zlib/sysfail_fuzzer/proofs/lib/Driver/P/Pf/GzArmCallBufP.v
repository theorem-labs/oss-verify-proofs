(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface SSpFrame StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP TrampSysStmt TrampSysStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP SchedRepS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzArmCallP GzArmCallPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Ltac k3b K3 := apply K3; [ first [ lia | fail 100 "K3-RANGE" ]
                      | first [ (unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia) | fail 100 "K3-RALLOC" ]
                      | first [ (unfold GzCallP.gz_xsys, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, SchedRepS.sched_fpS,
                                   PAEF_BLOCK, PAEF_EXT; rewrite (unsigned_lit RATP) by (unfold RATP; lia); unfold RATP; lia)
                              | fail 100 "K3-XSYS" ]
                      | first [ (unfold S_SC_IO; lia) | fail 100 "K3-SCIO" ] ].



Lemma rw_cells_rejunk_mrd : forall m m' A n (bs : list byte),
  rw_cells psegsS m A [CB n bs] -> (forall i, 0 <= i < Z.of_nat n -> exists b, mrd psegsS m' (wa (A + i)) = Some b) ->
  (forall i, 0 <= i < Z.of_nat n -> wview psegsS m' (wa (A + i)) <> None) ->
  exists bs', rw_cells psegsS m' A [CB n bs'].
Proof.
  intros m m' A n bs [[Hwf (B0 & B1 & B2)] (W0 & W1 & W2)] SOME WV. cbn in Hwf. destruct Hwf as [L _].
  cbn [cells_bytes cbytes app] in B1, B2. rewrite app_nil_r in B1, B2. cbn [cells_size csize Nat.add] in W1, W2. rewrite Nat.add_0_r in W1, W2.
  assert (G : forall k, (k <= n)%nat -> exists bs', length bs' = k /\ forall i, (i < k)%nat -> mrd psegsS m' (wa (A + Z.of_nat i)) = nth_error bs' i).
  { induction k as [|k IH]; intros Hk.
    - exists []. split; [reflexivity|]. intros i Hi; lia.
    - destruct (IH ltac:(lia)) as (bs' & Hlen & Hbs).
      destruct (SOME (Z.of_nat k) ltac:(lia)) as [b Hb].
      exists (bs' ++ [b]). split. { rewrite length_app; cbn; lia. }
      intros i Hi. destruct (Nat.eqb_spec i k).
      + subst i. rewrite nth_error_app2 by lia. rewrite Hlen, Nat.sub_diag. cbn. exact Hb.
      + rewrite nth_error_app1 by lia. apply Hbs. lia. }
  destruct (G n ltac:(lia)) as (bs' & Hlen & Hbs). exists bs'.
  split; [split; [cbn; split; [exact Hlen| exact I]|]|].
  - cbn [cells_bytes cbytes app]. rewrite app_nil_r. split; [exact B0|]. split; [rewrite Hlen; rewrite L in B1; exact B1|].
    intros i Hi. rewrite Hlen in Hi. apply Hbs. exact Hi.
  - cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r. split; [exact W0|]. split; [exact W1|]. intros i Hi. apply WV. exact Hi.
Qed.

 
Lemma rw_cells_CB_byte : forall m A n bs i, rw_cells psegsS m A [CB n bs] -> 0 <= i < Z.of_nat n ->
  exists b, mrd psegsS m (wa (A + i)) = Some b.
Proof.
  intros m A n bs i [[Hwf (B0 & B1 & B2)] _] Hi. cbn in Hwf. destruct Hwf as [L _].
  cbn [cells_bytes cbytes app] in B2. rewrite app_nil_r in B2.
  destruct (nth_error bs (Z.to_nat i)) as [b|] eqn:NE.
  - exists b. pose proof (B2 (Z.to_nat i)) as H. rewrite NE in H.
    assert (LT : (Z.to_nat i < length bs)%nat) by (apply nth_error_Some; congruence).
    specialize (H LT). rewrite Z2Nat.id in H by lia. exact H.
  - exfalso. apply nth_error_None in NE. lia.
Qed.
Lemma rw_cells_CB_wview : forall m A n bs i, rw_cells psegsS m A [CB n bs] -> 0 <= i < Z.of_nat n ->
  wview psegsS m (wa (A + i)) <> None.
Proof.
  intros m A n bs i [_ (_ & _ & HW)] Hi. apply HW. cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r. exact Hi.
Qed.

 
Lemma mrd_eq_of : forall (m m' : word -> option byte) a, m' a = m a -> mrd psegsS m' a = mrd psegsS m a.
Proof. intros m m' a E. unfold mrd. rewrite E. reflexivity. Qed.

Section GzArmCallBufP.
  Context {rc : runConstT}.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  #[local] Abbreviation GZPOST := (GzCallP.gz_call_post psegsS AddrPS.d_fabsent RHEAP PSpPres.rpres LibBlkMap.lbl_rel
                                    (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) SchedRepS.sched_fpS rauxv_ok).

  Definition minv_of_gz_call_post_buf_stmt : Prop :=
    forall (F : actxS) (d d' : DS) (s s' : PState) (m m' : mem) (c : vmc) (LA LBL LBL' : list block) (X : Z -> Prop)
           (sp : Z) (fc' : bv 32) (n : Z),
      sactx_ok F -> ac_lo F <= sp <= gzarm_sp F ->
      MemInvScNL hp F d s m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) ->
      GZPOST (Z_to_bv 64 sp) (Z_to_bv 64 RATP) (ac_lb F ++ LA) LBL X (ac_lo F) m s' d' m' LBL' fc' (ac_ab F) ->
      (forall a, X a -> in_block LBL a \/ (S_SC_IO <= a < S_SC_IO + n)) ->
      0 <= n <= 32769 -> (exists junk, rw_cells psegsS m' S_SC_IO [CB (Z.to_nat n) junk]) ->
      zlift_exit d d' -> 0 <= d_alloc_n d' < 2^31 -> ps_so s' = ps_so s ->
      MemInvScNL hp F d' s' m' c LA LBL' (Z_to_bv 64 (DslZlibS.zt_errno (d_t d')))
      /\ presS F (winArmS F) m m'
      /\ magree psegsS (fun a => sp <= a) m m'
      /\ frm0 fc' /\ List.NoDup (map fst (d_blocks d')) /\ ids_ok (d_blocks d') (d_alloc_n d').

  Lemma minv_of_gz_call_post_buf : minv_of_gz_call_post_buf_stmt.
  Proof.
    unfold minv_of_gz_call_post_buf_stmt.
    intros F d d' s s' m m' c LA LBL LBL' X sp fc' n AOK SPR MI POST XIN NR BUFW ZE AN SO.
    destruct MI as (V & REL & WF & CH & SC & HP & BRK & AEF & SOF & PAY & CFG & B1 & B2 & B3 & ERR & SOP & PRE & SYSC & SB &
                    MEMI & ST & AUX).
    destruct POST as ((MEMI' & STK' & AUX' & HP' & LBR' & RP & SYSC' & ERR' & SCHED' & KL) & (FC' & BRK') & ND' & IDS').
    pose proof AOK as (A16 & ALO & AROOM & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL.
    unfold gzarm_sp, S_DS_FRAME, S_TR_FRAME, ARM_STACK_S in *.
    rewrite (unsigned_lit sp) in STK', RP by lia.
    rewrite (unsigned_lit RATP) in ERR' by (unfold RATP; lia).
    replace (RATP + -164) with RERRNO in ERR' by (unfold RATP, RERRNO; lia).
    pose proof (GzArmCallPf.rpres_magree _ _ _ _ _ RP) as AG. clear RP.
     
    assert (SCR : AddrPS.seg2_lo <= S_SC_IO /\ S_SC_IO + 32769 <= AddrPS.img_hi /\ AddrPS.img_hi <= ATOP).
    { unfold S_SC_IO. pose proof (@ATOP_lo rc) as AL'. unfold ATOP_MIN in AL'. cbn in AL' |- *. lia. }
     
    assert (BR : forall b, In b ((ac_lb F ++ LA) ++ LBL) -> rblock_range (blk_addr b) (blk_size b)).
    { intros b Hb. eapply RMalloc_ifaceP.RHEAP_block_range_proof; [exact HP|]. rewrite <- app_assoc in Hb. exact Hb. }
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDB. rewrite app_assoc in NDB.
    assert (XR : forall a, X a -> a < ATOP).
    { intros a Xa. destruct (XIN a Xa) as [(b & Ib & Ra)|SA]; [| lia].
      destruct (BR b ltac:(apply in_or_app; right; exact Ib)) as (_ & _ & _ & R4 & R5). lia. }
    assert (XD : forall b a, In b (ac_lb F ++ LA) -> blk_addr b <= a < blk_addr b + blk_size b -> ~ X a).
    { intros b a Ib Ra Xa. destruct (XIN a Xa) as [(b2 & Ib2 & Ra2)|SA].
      - pose proof (GzArmCallPf.nodup_app_ids _ _ _ _ NDB Ib Ib2) as NE.
        assert (I1 : In b (ac_lb F ++ LA ++ LBL)) by (rewrite app_assoc; apply in_or_app; left; exact Ib).
        assert (I2 : In b2 (ac_lb F ++ LA ++ LBL)) by (rewrite app_assoc; apply in_or_app; right; exact Ib2).
        destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP I1 I2 NE); lia.
      - destruct (BR b ltac:(apply in_or_app; left; exact Ib)) as (_ & _ & _ & _ & R5). lia. }
     
    assert (XS : forall a, GzCallP.gz_xsys AddrPS.d_fabsent SchedRepS.sched_fpS (Z_to_bv 64 RATP) a ->
                 (AddrPS.img_lo <= a < AddrPS.img_hi) /\ plib_wS a).
    { intros a HX. unfold GzCallP.gz_xsys, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, SchedRepS.sched_fpS,
        PAEF_BLOCK, PAEF_EXT in HX.
      rewrite (unsigned_lit RATP) in HX by (unfold RATP; lia).
      unfold plib_wS, PLIB_W_LO, PLIB_W_HI, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, RATP in *. lia. }
     
    assert (K1 : forall a, sp <= a ->
              rclient_addr ((ac_lb F ++ LA) ++ LBL) sp a
              /\ ~ (X a \/ GzCallP.gz_xsys AddrPS.d_fabsent SchedRepS.sched_fpS (Z_to_bv 64 RATP) a)).
    { intros a Ha. split; [left; exact Ha|]. intros [Xa|Sa].
      - pose proof (XR a Xa). lia.
      - destruct (XS a Sa) as [[_ S2] _]. lia. }
    assert (K2 : forall b a, In b (ac_lb F ++ LA) -> blk_addr b <= a < blk_addr b + blk_size b ->
              rclient_addr ((ac_lb F ++ LA) ++ LBL) sp a
              /\ ~ (X a \/ GzCallP.gz_xsys AddrPS.d_fabsent SchedRepS.sched_fpS (Z_to_bv 64 RATP) a)).
    { intros b a Ib Ra. split.
      - right; right. exists b. split; [apply in_or_app; left; exact Ib| exact Ra].
      - intros [Xa|Sa]; [exact (XD b a Ib Ra Xa)|].
        destruct (BR b ltac:(apply in_or_app; left; exact Ib)) as (_ & _ & _ & _ & R5).
        destruct (XS a Sa) as [[S1 S2] _]. lia. }
    assert (K3 : forall a, AddrPS.seg2_lo <= a < AddrPS.img_hi -> ~ ralloc_static a ->
              ~ GzCallP.gz_xsys AddrPS.d_fabsent SchedRepS.sched_fpS (Z_to_bv 64 RATP) a ->
              ~ (S_SC_IO <= a < S_SC_IO + 32769) ->
              rclient_addr ((ac_lb F ++ LA) ++ LBL) sp a
              /\ ~ (X a \/ GzCallP.gz_xsys AddrPS.d_fabsent SchedRepS.sched_fpS (Z_to_bv 64 RATP) a)).
    { intros a H1 H2 H3 H4. split; [right; left; split; [exact H1| exact H2]|].
      intros [Xa|Sa]; [| exact (H3 Sa)]. destruct (XIN a Xa) as [(b & Ib & Ra)|SA]; [| lia].
      destruct (BR b ltac:(apply in_or_app; right; exact Ib)) as (_ & _ & _ & _ & R5). lia. }
     
    assert (K4 : forall a, S_SC_IO + n <= a < S_SC_IO + 32769 ->
              rclient_addr ((ac_lb F ++ LA) ++ LBL) sp a
              /\ ~ (X a \/ GzCallP.gz_xsys AddrPS.d_fabsent SchedRepS.sched_fpS (Z_to_bv 64 RATP) a)).
    { intros a Ha. split.
      - right; left. split; [lia|]. unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, S_SC_IO in *. lia.
      - intros [Xa|Sa].
        + destruct (XIN a Xa) as [(b & Ib & Ra)|SA]; [| lia].
          destruct (BR b ltac:(apply in_or_app; right; exact Ib)) as (_ & _ & _ & _ & R5). lia.
        + unfold GzCallP.gz_xsys, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, SchedRepS.sched_fpS,
            PAEF_BLOCK, PAEF_EXT in Sa.
          rewrite (unsigned_lit RATP) in Sa by (unfold RATP; lia). unfold RATP, S_SC_IO in *. lia. }
     
    assert (EA : d_arena d' = d_arena d) by (rewrite ZE; destruct d; reflexivity).
    assert (EP : d_prog d' = d_prog d) by (rewrite ZE; destruct d; reflexivity).
    assert (EC : d_cfg d' = d_cfg d) by (rewrite ZE; destruct d; reflexivity).
    assert (EH : d_h d' = d_h d) by (rewrite ZE; destruct d; reflexivity).
    assert (ES : d_steps d' = d_steps d) by (rewrite ZE; destruct d; reflexivity).
    assert (ET : d_t d' = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) (DslZlibS.zt_sys (d_t d')))
                                                (DslZlibS.zt_errno (d_t d'))).
    { etransitivity; [exact (f_equal d_t ZE)|]. destruct d; reflexivity. }
    assert (REL' : vm_rel hp (ac_pay F) (ac_cfg F) d' c) by (rewrite ZE; destruct d; exact REL).
    assert (WF' : vm_wf d') by (rewrite ZE; destruct d; destruct WF; constructor; cbn; try assumption; exact AN).
     
    assert (V' : VAT psegsS m' (ac_sp F + S_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_magree; [exact AG| exact V|]. intros a Ha. apply K1. unfold S_V_OFF in Ha. lia. }
    assert (CH' : arena_chain psegsS m' (mv_arena c) (d_arena d') LA).
    { rewrite EA. eapply GzArmCallPf.arena_chain_magree; [exact AG| exact CH|]. intros b a Ib Ra. apply (K2 b a); [| exact Ra].
      apply in_or_app; right; exact Ib. }
    assert (SC' : scratch_ok m' d' LA).
    { destruct SC as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCS & J1 & J2 & J3).
      unfold scratch_ok. rewrite ET.
      destruct (GzArmCallPf.zt_flags_set (d_t d) (DslZlibS.zt_sys (d_t d')) (DslZlibS.zt_errno (d_t d'))) as (Z1 & Z2 & Z3 & Z4).
      rewrite Z1, Z2, Z3, Z4. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
      assert (IN : forall p A sz, In (p, A, sz) [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] ->
                   In (p, A, sz) (ac_lb F ++ LA)) by (intros p A sz Hi; apply in_or_app; right; rewrite ELA; apply in_or_app; right; exact Hi).
      split. { eapply rw_cells_magree; [exact AG| exact SCS|]. intros a Ha. unfold PDSL_STATICS in Ha. cbn in Ha. k3b K3. }
      split. { eapply rw_cells_magree; [exact AG| exact J1|]. intros a Ha.
               replace (Z.of_nat (cells_size [CB 8192 j1])) with 8192 in Ha by (vm_compute; reflexivity).
               apply (K2 (p1, A1, 8208) a); [apply IN; cbn; tauto| cbn; lia]. }
      split. { eapply rw_cells_magree; [exact AG| exact J2|]. intros a Ha.
               replace (Z.of_nat (cells_size [CB 16384 j2])) with 16384 in Ha by (vm_compute; reflexivity).
               apply (K2 (p2, A2, 16400) a); [apply IN; cbn; tauto| cbn; lia]. }
      eapply rw_cells_magree; [exact AG| exact J3|]. intros a Ha.
      replace (Z.of_nat (cells_size [CB 32768 j3])) with 32768 in Ha by (vm_compute; reflexivity).
      apply (K2 (p3, A3, 32784) a); [apply IN; cbn; tauto| cbn; lia]. }
    assert (SOF' : stdout_file m' (ps_so s')).
    { rewrite SO. destruct SOF as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4).
      exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| exact F4]]].
      - eapply rw_cells_magree; [exact AG| exact F1|]. intros a Ha. cbn in Ha. k3b K3.
      - eapply rw_cells_magree; [exact AG| exact F3|]. intros a Ha. cbn in Ha. k3b K3. }
    assert (LTB : forall l, Z.of_nat (length (to_bytes l)) = zlength l) by (intros l; unfold to_bytes, zlength; rewrite length_map; reflexivity).
    assert (ZP : 0 <= zlength (d_prog d)) by (unfold zlength; lia).
    assert (ZC : 0 <= zlength (d_cfg d)) by (unfold zlength; lia).
    assert (PAY' : bytes_at psegsS m' (ac_pay F) (to_bytes (d_prog d'))).
    { rewrite EP. eapply bytes_at_magree; [exact AG| exact PAY|]. intros a Ha. rewrite LTB in Ha.
      apply (K2 (ac_buf F) a); [apply in_or_app; left; exact INB| lia]. }
    assert (CFG' : bytes_at psegsS m' (ac_cfg F) (to_bytes (d_cfg d'))).
    { rewrite EC. eapply bytes_at_magree; [exact AG| exact CFG|]. intros a Ha. rewrite LTB in Ha.
      apply (K2 (ac_buf F) a); [apply in_or_app; left; exact INB| lia]. }
    assert (SOP' : stdout_ptr_cells m').
    { destruct SOP as [U1 U2]. unfold PGOT_STDOUT, PSTDOUT_CONST in *. split.
      - eapply rw_cells_magree; [exact AG| exact U1|]. intros a Ha. cbn in Ha. unfold PGOT_STDOUT in Ha. k3b K3.
      - eapply rw_cells_magree; [exact AG| exact U2|]. intros a Ha. cbn in Ha. unfold PSTDOUT_CONST in Ha. k3b K3. }
    assert (PRE' : prelro_cells0 m').
    { intros a Ha. rewrite <- (PRE a Ha). unfold PRELRO_LO, PRELRO_HI in Ha.
      assert (KA : rclient_addr ((ac_lb F ++ LA) ++ LBL) sp a
                   /\ ~ (X a \/ GzCallP.gz_xsys AddrPS.d_fabsent SchedRepS.sched_fpS (Z_to_bv 64 RATP) a)) by k3b K3.
      destruct (AG a ltac:(lia) KA) as [E _]. exact E. }
    assert (SB' : sbufs_cellsS m').
    { destruct SB as ((io & S1) & (fb & S2) & (sa & S3) & (sw & S4)).
      unfold sbufs_cellsS, S_SC_FILE, S_SC_ASTR, S_SER_WIN in *.
      split; [| split; [| split]].
      -  
        assert (SCB : 0 <= S_SC_IO /\ S_SC_IO + 32769 < 2^64) by (clear; unfold S_SC_IO; lia).
        destruct BUFW as (junk & BW).
        eapply (rw_cells_rejunk_mrd m m' S_SC_IO 32769 io S1).
        + intros i Hi. change (Z.of_nat 32769) with 32769 in Hi. destruct (Z_lt_ge_dec i n) as [Lt|Ge].
          * exact (rw_cells_CB_byte m' S_SC_IO (Z.to_nat n) junk i BW ltac:(rewrite Z2Nat.id by (clear - NR; lia); clear - Lt Hi; lia)).
          * destruct (rw_cells_CB_byte m S_SC_IO 32769 io i S1 ltac:(change (Z.of_nat 32769) with 32769; clear - Hi; lia)) as [b H].
            exists b.
            destruct (AG (S_SC_IO + i) ltac:(clear - SCB Hi; lia) (K4 (S_SC_IO + i) ltac:(clear - Ge Hi; lia))) as [E _].
            rewrite (mrd_eq_of m m' _ E). exact H.
        + intros i Hi. change (Z.of_nat 32769) with 32769 in Hi. destruct (Z_lt_ge_dec i n) as [Lt|Ge].
          * exact (rw_cells_CB_wview m' S_SC_IO (Z.to_nat n) junk i BW ltac:(rewrite Z2Nat.id by (clear - NR; lia); clear - Lt Hi; lia)).
          * destruct (AG (S_SC_IO + i) ltac:(clear - SCB Hi; lia) (K4 (S_SC_IO + i) ltac:(clear - Ge Hi; lia))) as [_ WV].
            apply WV. exact (rw_cells_CB_wview m S_SC_IO 32769 io i S1 ltac:(change (Z.of_nat 32769) with 32769; clear - Hi; lia)).
      - exists fb. eapply rw_cells_magree; [exact AG| exact S2|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 65536 fb])) with 65536 in Ha by (vm_compute; reflexivity). k3b K3.
      - exists sa. eapply rw_cells_magree; [exact AG| exact S3|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 40001 sa])) with 40001 in Ha by (vm_compute; reflexivity). k3b K3.
      - exists sw. eapply rw_cells_magree; [exact AG| exact S4|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 32768 sw])) with 32768 in Ha by (vm_compute; reflexivity). k3b K3. }
    assert (ST' : stk psegsS m' (ac_lo F) (ac_sp F)).
    { destruct (stk_split psegsS m (ac_lo F) sp (ac_sp F) ST ltac:(lia)) as [_ STH].
      pose proof (GzArmCallPf.stk_magree _ _ _ _ _ AG STH (fun a Ha => K1 a ltac:(lia))) as STH'.
      exact (stk_merge psegsS m' (ac_lo F) sp (ac_sp F) STK' STH' ltac:(lia)). }
     
    assert (PR : presS F (winArmS F) m m').
    { intros a Ha HC. unfold pclientS, S_DS_FRAME in HC.
      destruct HC as [[H1 _]|[(b & Ib & Rb)|[H1 H2]]].
      - exact (AG a Ha (K1 a ltac:(lia))).
      - exact (AG a Ha (K2 b a ltac:(apply in_or_app; left; exact Ib) Rb)).
      - apply AG; [exact Ha|]. apply K3.
        + unfold PRELRO_LO, GLOBALS_TOP in H1. exact H1.
        + intros RS. apply H2. unfold plib_wS. right; left; exact RS.
        + intros SX. apply H2. exact (proj2 (XS a SX)).
        + intros SA. apply H2. unfold plib_wS, PLIB_W_LO, PLIB_W_HI, S_SC_IO in *. left. lia. }
    assert (MAG : magree psegsS (fun a => sp <= a) m m') by (intros a Ha Hs; exact (AG a Ha (K1 a Hs))).
    rewrite <- app_assoc in HP'.
    split; [| split; [exact PR| split; [exact MAG| split; [exact FC'| split; [exact ND'| exact IDS']]]]].
    assert (B2' : ac_cfg F + zlength (d_cfg d') <= ac_pay F) by (rewrite EC; exact B2).
    assert (B3' : ac_pay F + zlength (d_prog d') <= blk_addr (ac_buf F) + blk_size (ac_buf F)) by (rewrite EP; exact B3).
     
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|]. split; [exact CH'|]. split; [exact SC'|].
    split; [exact HP'|]. split; [exact BRK'|]. split; [exact SCHED'|]. split; [exact SOF'|]. split; [exact PAY'|].
    split; [exact CFG'|]. split; [exact B1|]. split; [exact B2'|]. split; [exact B3'|]. split; [exact ERR'|].
    split; [exact SOP'|]. split; [exact PRE'|]. split; [exact SYSC'|]. split; [exact SB'|]. split; [exact MEMI'|].
    split; [exact ST'|].
    first
      [ exact AUX'
      |  
        split; [ exact AUX'
               | pose proof (proj2 AUX) as C23; rewrite <- EH, <- ES in C23; exact C23 ]
      | split; [ exact AUX' |];
        destruct (proj2 AUX) as [C23 ASTRK];
        split; [ rewrite <- EH, <- ES in C23; exact C23 |];
        destruct ASTRK as (saK & CK & AOKK); exists saK; split; [| exact AOKK];
        unfold S_SC_ASTR in CK |- *; eapply rw_cells_magree; [exact AG| exact CK|]; intros a Ha;
        replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 in Ha by (vm_compute; reflexivity); k3b K3 ].
  Qed.
End GzArmCallBufP.
