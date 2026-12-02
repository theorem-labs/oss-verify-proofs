(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2 InflateHead GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarDef InflateCarReq InflateInvCall InflateCarInflate InflateW0Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateTabsCall InflateCarTabs.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.    
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Bytes Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP RDriver_facts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres PA_fr_lib PA_minv PA_supd PA_supdS A_closeXP A_closeXSP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZiStmtDP ZiStmt2DP ZiStmt2DPE ZtRepP ZtLawsP ZtHrepP P_infpush_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require ZtKeepI ZtKeepQ.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require ArmGrowW.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require SyncZsT TSyncT HReadT HdNewT LibRepCurInf_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import inflate_sitePS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
 
Module SLI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.
Module SLB := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.
Module SLR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.    
Module PLR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.
Module PIL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.P_infpush_lib.
Module SZR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtRepP.
Module SZL := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtLawsP.
Module SZH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZtHrepP.
Module SZ1 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmtDP.
Module SZ2 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmt2DP.
Module SZE := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.ZiStmt2DPE.

 
Lemma hd_update_keys : forall (l : list (Z * gz_header)) id g, In id (map fst l) ->
  map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hd_update l id g) = map fst l.
Proof.
  induction l as [|[i x] l IH]; intros id g Hin; [destruct Hin|]. cbn [map fst] in Hin.
  cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hd_update]. destruct (Z.eqb_spec i id) as [->|NE]; cbn [map fst]; [reflexivity|].
  f_equal. apply IH. destruct Hin as [E|Hin]; [exfalso; exact (NE E)| exact Hin].
Qed.
Lemma hd_update_other : forall (l : list (Z * gz_header)) id g k h, k <> id ->
  (In (k, h) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hd_update l id g) <-> In (k, h) l).
Proof.
  induction l as [|[i x] l IH]; intros id g k h NE; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hd_update In].
  - split; [intros [E|[]]; injection E as -> _; exfalso; exact (NE eq_refl)| intros []].
  - destruct (Z.eqb_spec i id) as [->|NI]; cbn [In].
    + split; intros [E|H]; [injection E as -> _; exfalso; exact (NE eq_refl)| right; exact H| | right; exact H].
      injection E as -> _. exfalso. exact (NE eq_refl).
    + split; intros [E|H]; [left; exact E| right; apply (IH id g k h NE); exact H| left; exact E| right; apply (IH id g k h NE); exact H].
Qed.



Lemma lrem_inclI : forall b bl LBL k, SLB.lbl_rel bl LBL -> In k (SLB.lrem b bl LBL) -> In k LBL.
Proof.
  intros b bl LBL k Hr Hk. destruct (SLB.bmap bl LBL b) as [blk|] eqn:Hm.
  - apply (Permutation_in _ (SLB.lrem_perm b bl LBL blk Hr Hm)). right. exact Hk.
  - rewrite (SLB.lrem_none b bl LBL Hr Hm) in Hk. exact Hk.
Qed.
Lemma lrems_inclI : forall F bl LBL k, SLB.lbl_rel bl LBL -> In k (SLB.lrems F bl LBL) -> In k LBL.
Proof.
  induction F as [|b F IH]; intros bl LBL k Hr Hk; cbn in Hk; [exact Hk|].
  apply (lrem_inclI b bl LBL k Hr). exact (IH (SLB.brem b bl) (SLB.lrem b bl LBL) k (SLB.lrem_brem_rel b bl LBL Hr) Hk).
Qed.
Lemma lrem_nodupI : forall b bl LBL, SLB.lbl_rel bl LBL -> List.NoDup LBL -> List.NoDup (SLB.lrem b bl LBL).
Proof.
  intros b bl LBL Hr ND. destruct (SLB.bmap bl LBL b) as [blk|] eqn:Hm.
  - pose proof (Permutation_NoDup (Permutation_sym (SLB.lrem_perm b bl LBL blk Hr Hm)) ND) as ND'.
    inversion ND' as [|x l _ ND'']; exact ND''.
  - rewrite (SLB.lrem_none b bl LBL Hr Hm). exact ND.
Qed.
Lemma lrems_exclI : forall F bl LBL b blk, List.NoDup (map fst bl) -> SLB.lbl_rel bl LBL -> List.NoDup LBL -> In b F ->
  SLB.bmap bl LBL b = Some blk -> ~ In blk (SLB.lrems F bl LBL).
Proof.
  induction F as [|b0 F IH]; intros bl LBL b blk ND Hr NL Hb Hm Hin; cbn in Hb, Hin; [contradiction|].
  assert (Hr' : SLB.lbl_rel (SLB.brem b0 bl) (SLB.lrem b0 bl LBL)) by (apply SLB.lrem_brem_rel; exact Hr).
  destruct (N.eq_dec b b0) as [->|NE].
  - pose proof (lrems_inclI F (SLB.brem b0 bl) (SLB.lrem b0 bl LBL) blk Hr' Hin) as Hin1.
    pose proof (Permutation_NoDup (Permutation_sym (SLB.lrem_perm b0 bl LBL blk Hr Hm)) NL) as ND'.
    inversion ND' as [|x l NIN _]. exact (NIN Hin1).
  - destruct Hb as [E|Hb]; [exfalso; apply NE; symmetry; exact E|].
    apply (IH (SLB.brem b0 bl) (SLB.lrem b0 bl LBL) b blk);
      [apply SLB.NoDup_brem; exact ND| exact Hr'| apply lrem_nodupI; assumption| exact Hb| | exact Hin].
    rewrite SLB.brem_remove. rewrite SLB.bmap_rem; [exact Hm| exact ND| exact NE| exact Hr].
Qed.

 
Lemma bmap_in_newI : forall nb NL bl LBL b k, SLB.lbl_rel nb NL -> In b (map fst nb) -> SLB.bmap (nb ++ bl) (NL ++ LBL) b = Some k ->
  In k NL.
Proof.
  induction nb as [|[i [p n]] nb IH]; intros [|blk NL] bl LBL b k Hr Hn Hk; cbn in Hr, Hn, Hk |- *; try contradiction.
  destruct (N.eqb_spec i b) as [->|NE]; [injection Hk as <-; left; reflexivity|].
  right. apply (IH NL bl LBL b k); [tauto| destruct Hn as [E|Hn]; [exfalso; exact (NE E)| exact Hn]| exact Hk].
Qed.



Lemma hs_rel_same_pI : forall (hp : option DslZlibS.zobj -> Z -> Prop) (hs : list (handle DslZlibS.zobj)) cs i e e',
  hs_rel hp hs cs -> (i < length hs)%nat -> nth i hs h_empty = e ->
  h_kind e' = h_kind e -> h_n e' = h_n e -> (forall pv, hp (h_p e) pv -> 0 <= pv < 2^64 -> hp (h_p e') pv) ->
  hs_rel hp (set_nth i hs e') cs.
Proof.
  induction hs as [|x hs IH]; intros [|y cs] [|i] e e' R Hi E EK EN EP; cbn in R, Hi |- *; try contradiction; try lia.
  - destruct R as [R1 R']. subst e. split; [| exact R']. destruct y as [[k p] n]. cbn in R1 |- *.
    destruct R1 as (R1a & R1b & R1c & R1d). rewrite EK, EN.
    split; [exact R1a|]. split; [exact (EP p R1b R1c)|]. split; [exact R1c| exact R1d].
  - destruct R as [R1 R']. split; [exact R1|]. eapply IH; eauto. lia.
Qed.

Section InflSiteProof.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Variable hfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Z -> Prop.
  Hypothesis ZI : SZE.inflate_stmtP_e srep_inf SZH.hrep SZH.hfp.
  Hypothesis CNT : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.LibRepCurInf_r2.LibRepCur_inf_cnt_r2_stmt librep hp.
  Hypothesis SYNC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.SyncZsT.SLOTSYNC_ZS_T librep srep_inf trep tfp hfp.
  Hypothesis TSYNC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.TSyncT.TSYNC_T trep tfp SZH.hrep.
  Hypothesis HREAD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HReadT.HREAD_T trep tfp hfp SZH.hrep.
  Hypothesis TFP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.HdNewT.TREP_FP_T trep tfp.

  Theorem inflate_sitePS_proof : inflate_sitePS_stmt librep hp srep_inf trep tfp hfp.
  Proof using ZI CNT SYNC TSYNC HREAD TFP.    
    unfold inflate_sitePS_stmt.
    intros F sp d st m c slot hnv z ist inp outp out_cap flush inb frame
           x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           SLAW BLKS ZTI HPS HPNZ ZSTRM AOK MI DINV FRC FRB SP16 SPD DEPTH SLT NTH SIm INBY IBY NRL SOm OPR OCR CNI CAI CNO CAO
           FLR RM RA FRM.
    unfold wz in *.
    pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC).
    pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & G23).
    lazymatch type of G23 with _ /\ _ => destruct G23 as [G23 ASTRm] | _ => idtac end.
    destruct (BLKS _ _ _ _ _ LR) as (PERM0 & BLKR).
    pose proof (ZTI _ _ _ _ _ LR) as ZT.
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    assert (EP : h_p (nthN slot (d_h d) h_empty) = Some (ZO_inf z ist)) by (rewrite NTH; reflexivity).
    assert (NTHn : nth (N.to_nat slot) (d_h d) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |})
      by (rewrite <- nthN_nth; exact NTH).
    destruct (ZSTRM m d (pws c) LA LBL slot (ZO_inf z ist) LR SLT EP (or_intror (ex_intro _ z (ex_intro _ ist eq_refl))))
      as (pz & Az & tz & INz & PVE & PVT).
    set (pv := nthN slot (pws c) 0) in *.
    assert (INzL : In (pz, Az, tz) (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply P_fr_lib.in_lib_arena; exact INz).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INzL) as (Z1 & Z2 & Z3 & Z4 & Z5).
    cbn [blk_addr blk_size fst snd] in Z1, Z2, Z3, Z4, Z5.
    assert (HNR : 0 <= hnv < 2^64).
    { pose proof (vw_h _ WF) as VH. rewrite Forall_forall in VH.
      assert (INE0 : In (nth (N.to_nat slot) (d_h d) h_empty) (d_h d)) by (apply nth_In; rewrite (vw_h_len _ WF); lia).
      pose proof (VH _ INE0) as VH0. rewrite NTHn in VH0. cbn [h_n h_kind] in VH0. exact (proj2 VH0). }
    assert (SPR : 0 <= sp < 2^64) by (clear - AL CE DEPTH SPD AAB AB47; unfold INFL_DEPTH_S, S_DS_FRAME, S_TR_FRAME in *; lia).
    assert (SPL : ac_lo F <= sp <= ac_sp F) by (clear - DEPTH SPD; unfold INFL_DEPTH_S, S_DS_FRAME in *; lia).
    assert (ASP : 0 <= ac_sp F < 2^47) by (clear - AAB AB47 SPR SPL; unfold S_TR_FRAME in *; lia).
    set (nst := zlength inb) in *.
    assert (NR : 0 <= nst <= 8192) by (unfold nst in *; unfold zlength in *; lia).
    set (oc := out_cap) in *.
     
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegsS m _ [C8 (Z_to_bv 64 (A1 + 16))] [C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]) SCC) as [SCI SCR'].
    pose proof (proj1 (rw_cells_app psegsS m _ [C8 (Z_to_bv 64 (A2 + 16))] [C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]) SCR') as [SCO _].
    replace (PDSL_STATICS + 8 + Z.of_nat (cells_size [C8 (Z_to_bv 64 (A1 + 16))])) with (PDSL_STATICS + 16) in SCO by (cbn; lia).
    assert (IN2 : In (p2, A2, 16400) LA) by (rewrite ELA; apply in_or_app; right; right; right; left; reflexivity).
    assert (IN1 : In (p1, A1, 8208) LA) by (rewrite ELA; apply in_or_app; right; right; right; right; left; reflexivity).
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact IN2).
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact IN1).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN2L) as (O1 & O2 & O3 & O4 & O5).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN1L) as (I1 & I2 & I3 & I4 & I5).
    cbn [blk_addr blk_size fst snd] in O1, O2, O3, O4, O5, I1, I2, I3, I4, I5.
    assert (OE : outp = A2 + 16).
    { pose proof (PIL.rw_cells_C8_eq20 _ _ _ _ SOm SCO) as EA. apply (f_equal bv_unsigned) in EA.
      rewrite !unsigned_lit in EA by lia. exact EA. }
    assert (IE : inp = A1 + 16).
    { pose proof (PIL.rw_cells_C8_eq20 _ _ _ _ SIm SCI) as EA. apply (f_equal bv_unsigned) in EA.
      rewrite (unsigned_lit (A1 + 16)) in EA by lia.
      pose proof INBY as (IN0 & IN1' & _). rewrite to_bytes_length in IN1'.
      destruct (Z.eq_dec inp (2^64)) as [E64|N64].
      - exfalso. rewrite E64 in EA.
        assert (U0 : bv_unsigned (Z_to_bv 64 (2^64)) = 0) by (vm_compute; reflexivity).
        rewrite U0 in EA. lia.
      - rewrite unsigned_lit in EA by lia. exact EA. }
    subst inp outp. clear SCI SCO SCR'.
    assert (TLS : scr_tail LA = [(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]).
    { unfold scr_tail. rewrite ELA, length_app. cbn [length]. replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia.
      rewrite skipn_app, skipn_all2 by lia. replace (length LA0 + 1 - length LA0)%nat with 1%nat by lia. reflexivity. }
    assert (TL2 : In (p2, A2, 16400) (scr_tail LA)) by (rewrite TLS; right; left; reflexivity).
    assert (TL1 : In (p1, A1, 8208) (scr_tail LA)) by (rewrite TLS; right; right; left; reflexivity).
    assert (TL3 : In (p3, A3, 32784) (scr_tail LA)) by (rewrite TLS; left; reflexivity).
     
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDB.
    assert (APB : forall b1 b2, In b1 (ac_lb F ++ LA ++ LBL) -> In b2 (ac_lb F ++ LA ++ LBL) -> b1 <> b2 ->
                    blk_addr b1 + blk_size b1 <= blk_addr b2 \/ blk_addr b2 + blk_size b2 <= blk_addr b1).
    { intros b1 b2 H1 H2 NE. destruct (bptr_eq_dec (blk_id b1) (blk_id b2)) as [E|NEi].
      - exfalso. exact (NE (nodup_map_inj blk_id _ b1 b2 NDB H1 H2 E)).
      - exact (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP H1 H2 NEi). }
    assert (B12 : A2 + 16400 <= A1 \/ A1 + 8208 <= A2).
    { pose proof (APB _ _ IN2L IN1L ltac:(discriminate)) as X. cbn [blk_addr blk_size fst snd] in X. exact X. }
    assert (BS2 : ~ (Az <= A2 + 16 < Az + tz) /\ (forall a, A2 <= a < A2 + 16400 -> ~ (Az <= a < Az + tz))).
    { split; [| intros a Ha]; apply (PIL.tail_apart_arena20 st (ac_lb F) LA LBL m (p2, A2, 16400) (pz, Az, tz)); auto;
        cbn [blk_addr blk_size fst snd]; lia. }
    assert (BS1 : forall a, A1 <= a < A1 + 8208 -> ~ (Az <= a < Az + tz)).
    { intros a Ha. apply (PIL.tail_apart_arena20 st (ac_lb F) LA LBL m (p1, A1, 8208) (pz, Az, tz)); auto;
        cbn [blk_addr blk_size fst snd]; lia. }
     
    pose proof (rw_cells_split_CB psegsS m (A2 + 16) [] 16384 j2 [] [Z.to_nat oc; (16384 - Z.to_nat oc)%nat] J2
                  (PIL.split_sizes _ _ (PIL.ztonat_le_lit oc 16384 ltac:(rewrite PIL.nat16384; lia)))) as J2s.
    cbn [mk_CB_cells app] in J2s.
    destruct (proj1 (rw_cells_app psegsS m (A2 + 16) [CB (Z.to_nat oc) (firstn (Z.to_nat oc) j2)] _) J2s) as [OUT6 REST5].
    clear J2s.
     
    pose proof ZT as (ZHF & ZIB & ZDG & ZIH & ZIV & ZFT & ZXL & ZHR & ZIC & ZWB & ZDH & ZGZ).
    assert (INE : In (nth (N.to_nat slot) (d_h d) h_empty) (d_h d)) by (apply nth_In; rewrite (vw_h_len _ WF); lia).
    pose proof (ZIC _ z ist INE ltac:(rewrite NTHn; reflexivity)) as (CAR0 & CQ0 & CW0).
    pose proof (ZIH _ z ist INE ltac:(rewrite NTHn; reflexivity)) as HID.
    set (hd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hd_lookup (zt_heads (d_t d)) (is_head ist)) in *.
    

    lazymatch goal with |- ?G =>
    assert (CORE : forall (HA : Z -> option Z) (hp0 : Z),
      srep_inf m (SLB.bmap (d_blocks d) LBL) HA pv z ist ->
      SZ2.head_at HA ist hp0 ->
      (is_head ist <> 0 -> hp0 <> 0) ->
      (hp0 <> 0 -> SZH.hrep m HA (is_head ist) hd) ->
      (is_head ist <> 0 -> forall r, In r (SZR.head_ranges HA (is_head ist, hd)) -> PLR.in_lib_arena LA (fst r) (snd r)) ->
      (is_head ist <> 0 -> SZR.ranges_apart (SZR.head_ranges HA (is_head ist, hd))) ->
      (is_head ist <> 0 -> forall r a, In r (SZR.head_ranges HA (is_head ist, hd)) -> fst r <= a < fst r + snd r ->
         ~ (pv <= a < pv + 112)) ->
      (forall (m' : mem) (st' : PState) (nb : list (N * (bptr * Z))) (NL : list block) (zr : ZRet) (ist' : inflate_state)
              (hd' : gz_header) (n' : Z),
         is_head ist' = is_head ist ->
         InflateCarDef.CAR ist' /\ InflateCarReq.CARq ist' /\ InflateCarReq.CARw ist' ->
         (hp0 <> 0 -> SZL.bufs_kept hd hd' /\ ZiHdKept.hfit hd') ->
         SLB.lbl_rel nb NL ->
         (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < n') -> List.NoDup (map fst nb) ->
         d_alloc_n d <= n' <= d_alloc_n d + ZIF_TICKS_S ->
         Permutation (map fst nb ++ SLI.inf_blks ist) (SLI.inf_blks ist') ->
         srep_inf m' (SLB.bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist' ->
         (hp0 <> 0 -> SZH.hrep m' HA (is_head ist) hd') ->
         RHEAP st' (ac_lb F ++ LA ++ NL ++ LBL) m' ->
         (forall a, in_block (SLB.lrems (SLI.inf_blks ist) (d_blocks d) LBL) a
                    \/ (in_block (lib_arena LA) a /\ ~ (pv <= a < pv + 112) /\ ~ (hp0 <> 0 /\ SZH.hfp HA (is_head ist) hd' a))
                    \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) -> m' (wa a) = m (wa a)) ->
         (forall a b k, In b (SLI.inf_blks ist') -> SLB.bmap (nb ++ d_blocks d) (NL ++ LBL) b = Some k ->
            blk_addr k <= a < blk_addr k + blk_size k ->
            ~ in_block (SLB.lrems (SLI.inf_blks ist) (d_blocks d) LBL) a /\ ~ in_block (lib_arena LA) a
            /\ ~ (PDSL_STATICS <= a < PDSL_STATICS + 88)) ->
         librep m' (let d2 := hd_put_sync_dS (is_head ist) hd' (sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) n') in
                    sd_h d2 (set_nthN slot (d_h d2) {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |}))
                (pws c) LA (NL ++ LBL)) ->
      G)
    end.
    { intros HA hp0 SREP HAT HPZ HREP0 HRNG HAPART HZS LRCLOSE.
      assert (H0P : is_head ist = 0 -> hp0 = 0).
      { intros E. unfold SZ2.head_at in HAT. rewrite E in HAT. exact HAT. }
      assert (HPN : hp0 <> 0 -> is_head ist <> 0) by (intros N E; exact (N (H0P E))).
       
      assert (HRB : is_head ist <> 0 -> forall r, In r (SZR.head_ranges HA (is_head ist, hd)) ->
                exists blk, In blk (lib_arena LA) /\ In blk (ac_lb F ++ LA ++ LBL) /\ fst r = blk_addr blk + 16
                            /\ 16 + snd r <= blk_size blk).
      { intros NZ r Hr. destruct (HRNG NZ r Hr) as (blk & Hb & Eb & Sb). exists blk.
        pose proof (PLR.pay_arena_sub _ _ Hb) as Hb'.
        split; [exact Hb'|]. split; [apply in_or_app; right; apply in_or_app; left; apply P_fr_lib.in_lib_arena; exact Hb'|].
        split; [exact Eb| exact Sb]. }
      assert (STsp : stk psegsS m (ac_lo F) sp)
        by (exact (proj1 (stk_split psegsS m (ac_lo F) sp (ac_sp F) ST ltac:(clear - SPL; lia)))).
       
      change (Z_to_bv 64 P_INFLATE_S) with (Z_to_bv 64 SZ2.P_INFLATE).
      eapply implM_mono.
      { eapply RDriver_facts.implM_leaves.
        eapply (ZI d st (ac_lb F ++ LA) LBL HA m) with (lo := ac_lo F) (ab := ac_ab F) (pv := pv) (flush := flush)
          (inp := A1 + 16) (outp := A2 + 16) (out_cap := oc) (hp := hp0) (errv := Z_to_bv 64 (zt_errno (d_t d)))
          (inb := inb) (z := z) (ist := ist) (hd := hd) (junk := firstn (Z.to_nat oc) j2).
        -  
          unfold SZ2.zi_hook_pre. rewrite !(unsigned_lit sp) by (clear - SPR; lia).
          split; [rewrite <- app_assoc; exact HP|].
          split; [exact BLKR|]. split; [exact AEF|]. split; [exact ERR|]. split; [exact AUX|]. split; [exact MEMI|].
          split; [exact STsp|]. split; [exact CE|].
          split; [clear - DEPTH; unfold SZ1.ZI_STACK_P; unfold INFL_DEPTH_S in DEPTH; lia|].
          split; [clear - SPD AAB; unfold S_DS_FRAME, S_TR_FRAME in *; lia|]. split; [exact AB47|]. split; [exact SP16|].
          split; [reflexivity|]. split; [exact RA|]. split; [exact FRM|].
          split; [pose proof (vw_sched32 _ WF) as X; clear - X; lia|]. split; [pose proof (vw_alloc_n _ WF) as X; clear - X; lia|].
          split; [clear - RM; unfold SZ2.ZI2_TICKS; unfold ZIF_TICKS_S in RM; lia|].
          split; [exact (vw_cfg _ WF)|].
          exact (di_ids _ DINV).
        - exact CBK.
        - exact SREP.
        - exact HAT.
        - exact HREP0.
        -   intros NZ. exact (ZFT _ z ist INE ltac:(rewrite NTHn; reflexivity) NZ).
        -  
          intros NZ r Hr. destruct (HRB NZ r Hr) as (bq & Hbq & HbqL & Ebq & Sbq).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbqL) as (Q1 & Q2 & Q3 & Q4 & Q5).
          pose proof (PIL.RHEAP_block_wr20 _ _ _ _ HP HbqL) as (W0 & W1 & W).
          rewrite (unsigned_lit sp) by (clear - SPR; lia).
          clear Q2. split; [| split; [| split]].
          + right; right. exists bq. split; [apply in_or_app; right; apply P_fr_lib.in_lib_arena; exact Hbq| clear - Ebq Sbq; lia].
          + split; [clear - Ebq Q1; lia|]. split; [clear - Ebq Sbq W1; lia|]. intros i Hi.
            replace (fst r + i) with (blk_addr bq + (fst r - blk_addr bq + i)) by ring. apply W. clear - Hi Ebq Sbq; lia.
          + destruct Q5 as [Q5|Q5]; [left| right]; clear - Q5 Ebq Sbq; lia.
          + clear - Q4 Ebq Sbq CE ALO AAB. unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME in *. lia.
        - exact HAPART.
        -  
          intros NZ a (r & Hr & Rr). destruct (HRB NZ r Hr) as (bq & Hbq & HbqL & Ebq & Sbq).
          split; [| split].
          + unfold SLR.fp_strm. change (Z.of_N SIZEOF_z_stream) with 112. exact (HZS NZ r a Hr Rr).
          + intros (b0 & blk0 & Hb0 & Hblk0 & R0).
            exact (PIL.arena_lbl_apart20 st (ac_lb F) LA LBL m bq blk0 a HP Hbq (SLB.bmap_In _ _ _ _ Hblk0) R0 ltac:(clear - Rr Ebq Sbq; lia)).
          + intros Hin.
            exact (PIL.tail_apart_arena20 st (ac_lb F) LA LBL m (p1, A1, 8208) bq a HP TL1 Hbq
                     ltac:(cbn [blk_addr blk_size fst snd]; clear - Hin NR; lia) ltac:(clear - Rr Ebq Sbq; lia)).
        - exact CAR0.
        - exact UR.
        -   clear - PVE Z1. lia.
        - change SZ1.ZSTRM_SIZE' with 112. destruct Z5 as [S5|S5]; [left| right]; clear - S5 PVE PVT; lia.
        - rewrite (unsigned_lit sp) by (clear - SPR; lia).
          right; right. exists (pz, Az, tz).
          split; [apply in_or_app; right; apply P_fr_lib.in_lib_arena; exact INz|
                  change SZ1.ZSTRM_SIZE' with 112; cbn [blk_addr blk_size fst snd]; clear - PVE PVT; lia].
        - change SZ1.ZSTRM_SIZE' with 112. clear - PVE PVT Z4 CE ALO AAB. unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME in *. lia.
        -   unfold SZ2.zi_cursors. split; [exact CNI| split; [exact CAI| split; [exact CNO| exact CAO]]].
        - exact INBY.
        - exact IBY.
        - clear - NR. lia.
        -  
          destruct (PIL.arena_chain_cell20 _ _ _ _ _ _ _ CH IN1) as (nx & CC).
          pose proof (proj1 (rw_cells_app psegsS m A1 [C8 (Z_to_bv 64 nx)] [C8 (Z_to_bv 64 8208)]) CC) as [_ CS2].
          change (Z.of_nat (cells_size [C8 (Z_to_bv 64 nx)])) with 8 in CS2.
          pose proof (rw_cells_bytes_at _ _ _ _ CS2) as ZB2.
          replace (cells_bytes [C8 (Z_to_bv 64 8208)]) with (to_bytes [16; 32; 0; 0] ++ to_bytes [0; 0; 0; 0]) in ZB2
            by (vm_compute; repeat first [apply bv_eq; vm_compute; reflexivity | f_equal]).
          apply bytes_at_app in ZB2. destruct ZB2 as [_ ZB2].
          replace (A1 + 8 + Z.of_nat (length (to_bytes [16; 32; 0; 0]))) with (A1 + 16 - 4) in ZB2 by (cbn; ring).
          exact ZB2.
        - destruct I5 as [I5'|I5']; [left| right]; clear - I5' NR; lia.
        - rewrite (unsigned_lit sp) by (clear - SPR; lia).
          right; right. exists (p1, A1, 8208).
          split; [apply in_or_app; right; exact IN1| cbn [blk_addr blk_size fst snd]; clear - NR; lia].
        - clear - I4 NR CE ALO AAB. unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME in *. lia.
        - intros a Ha. split.
          + unfold SLR.fp_strm. change (Z.of_N SIZEOF_z_stream) with 112. intros Hs.
            apply (BS1 a); [clear - Ha NR; lia| clear - Hs PVE PVT; lia].
          + intros (b0 & blk0 & Hb0 & Hblk0 & R0).
            exact (PIL.tail_apart_lbl20 st (ac_lb F) LA LBL m (p1, A1, 8208) blk0 a HP TL1 (SLB.bmap_In _ _ _ _ Hblk0)
                     ltac:(cbn [blk_addr blk_size fst snd]; clear - Ha NR; lia) R0).
        - exact OUT6.
        - clear - OCR. lia.
        - split; [clear - O1; lia| destruct O5 as [O5'|O5']; [left| right]; clear - O5' OCR; lia].
        - rewrite (unsigned_lit sp) by (clear - SPR; lia).
          right; right. exists (p2, A2, 16400).
          split; [rewrite <- app_assoc; exact IN2L| cbn [blk_addr blk_size fst snd]; clear - OCR; lia].
        - clear - O4 OCR CE ALO AAB. unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME in *. lia.
        - exact FLR.
        -  
          intros a Ha.
          assert (RT : blk_addr (p2, A2, 16400) <= a < blk_addr (p2, A2, 16400) + blk_size (p2, A2, 16400))
            by (cbn [blk_addr blk_size fst snd]; clear - Ha OCR; lia).
          split; [| split; [| split; [| split]]].
          + unfold SLR.fp_strm. change (Z.of_N SIZEOF_z_stream) with 112. intros Hs.
            apply (proj2 BS2 a); [clear - Ha OCR; lia| clear - Hs PVE PVT; lia].
          + intros (b0 & blk0 & Hb0 & Hblk0 & R0).
            exact (PIL.tail_apart_lbl20 st (ac_lb F) LA LBL m _ blk0 a HP TL2 (SLB.bmap_In _ _ _ _ Hblk0) RT R0).
          + clear - Ha B12 NR OCR. lia.
          + intros HPn (r & Hr & Rr). destruct (HRB (HPN HPn) r Hr) as (bq & Hbq & HbqL & Ebq & Sbq).
            exact (PIL.tail_apart_arena20 st (ac_lb F) LA LBL m _ bq a HP TL2 Hbq RT ltac:(clear - Rr Ebq Sbq; lia)).
          + intros HX. unfold ZdStmtDP.hook_XP, PAEF_BLOCK in HX. clear - HX Ha O1 O4 O5 OCR. lia.
        -  
          intros _. split; [| split].
          + change SZ1.ZSTRM_SIZE' with 112. intros Hs. apply (proj1 BS2). clear - Hs PVE PVT. lia.
          + clear - B12 NR. lia.
          + intros (b0 & blk0 & Hb0 & Hblk0 & R0).
            exact (PIL.tail_apart_lbl20 st (ac_lb F) LA LBL m _ blk0 (A2 + 16) HP TL2 (SLB.bmap_In _ _ _ _ Hblk0)
                     ltac:(cbn [blk_addr blk_size fst snd]; clear - OCR; lia) ltac:(clear - R0; lia)). }
       
      cbv beta. intros r st6 ms7 [PO7 LF7]. destruct r as [[[ist' zr] hd'] d6]. cbv beta iota in PO7 |- *.
      destruct (PIL.zliftD_leaf20 _ _ _ _ _ _ _ LF7) as (g7 & EM7). cbn [fst] in EM7. clear LF7.
      unfold SZE.zi_hook_post_e in PO7.
      destruct PO7 as (u0 & u1 & u2 & a1x & a2x & a3x & a4x & a5x & a6x & a7x & u3 & u4 & u5 & u6 & FR7 & fc7 & m7 & nb & NL & frl
                       & LBL7 & -> & CB7 & FRM7 & RCR & ED6 & AN6 & NBF & NBND & LNB & LRL7 & LFR & HP7 & SO7 & AEF7 & MI7 & ST7
                       & ERR7 & AUX7 & PR7 & PP7).
      destruct PP7 as (-> & PERM7 & SREP7 & CUR7 & (junk7 & OUT7) & ZCR & ZOR & HREP7 & OUTB).
      cbn [fold_right] in ED6, LRL7. cbn in LFR. subst LBL7.
      remember (d_alloc_n d6) as n6 eqn:EN6. subst d6.
      rewrite (unsigned_lit sp) in PR7, ST7 by (clear - SPR; lia).
      assert (HP7' : RHEAP st6 (ac_lb F ++ LA ++ NL ++ LBL) m7) by (rewrite <- app_assoc in HP7; exact HP7).
       
      assert (IHD : is_head ist' = is_head ist)
        by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.ZtKeepI.ihm_head _ _ _ _ _ _ _ _ _ _ _ _ EM7).
      assert (ZCOK : InflateInvCall.zcall_ok (mkZCall inb oc z)).
      { destruct (CNT F d st m c slot z ist AOK MI SLT EP) as (_ & _ & _ & _ & ZRG1 & ZRG2 & ZRG3 & ZRG4).
        unfold InflateInvCall.zcall_ok. cbn [zc_input zc_avail_out zc_strm].
        assert (NIN32 : ZIface.zlength inb + 4 < 2 ^ 32)
          by (pose proof NR as NR'; unfold nst in NR'; clear - NR'; cbv beta delta [ZIface.zlength Prelim.zlength] in *; lia).
        split; [exact IBY|]. split; [clear - NIN32; lia|].
        split; [clear - OCR; lia|]. exact (conj ZRG1 (conj ZRG2 (conj ZRG3 ZRG4))). }
      assert (NIN4 : ZIface.zlength (zc_input (mkZCall inb oc z)) + 4 < 2 ^ 32)
        by (pose proof NR as NR'; unfold nst in NR'; clear - NR'; cbn [zc_input]; cbv beta delta [ZIface.zlength Prelim.zlength] in *; lia).
      assert (CARS : InflateCarDef.CAR ist' /\ InflateCarReq.CARq ist' /\ InflateCarReq.CARw ist').
      { exact (conj (InflateCarInflate.car_inflate ivar_16 _ _ _ _ _ _ _ _ eq_refl ZCOK NIN4 EM7 CAR0)
                 (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.ZtKeepQ.ihm_carq _ _ _ _ _ _ _ _ _ _ _ _ EM7 CQ0)
                       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.ZtKeepQ.ihm_carw _ _ _ _ _ _ _ _ _ _ _ _ EM7
                          (InflateW0Frame.w0_inflate_car _ _ _ _ _ _ _ _ _ _ _ EM7 eq_refl CAR0 (proj1 (proj2 (proj2 CW0))))
                          (proj2 (InflateCarTabs.cart_tabs _)
                             (@InflateTabsCall.inflate_hm_tabs _ _ _ _ _ _ _ _ _ _ _ _ EM7
                                (proj1 (InflateCarTabs.cart_tabs _) (proj2 (proj2 (proj2 CW0))))))
                          CW0))). }
      assert (BKF : hp0 <> 0 -> SZL.bufs_kept hd hd' /\ ZiHdKept.hfit hd').
      { intros HPn. pose proof (ZFT _ z ist INE ltac:(rewrite NTHn; reflexivity) (HPN HPn)) as FIT. fold hd in FIT.
        pose proof (ZiHdKept.inflate_hm_bufs_kept _ _ _ _ _ _ _ _ _ _ EM7 FIT (PIL.hshort_of_hrep20 _ _ _ _ (HREP7 HPn))) as BK.
        split; [exact BK| exact (PIL.hfit_bufs_kept20 _ _ FIT BK)]. }
      assert (BKh : hp0 <> 0 -> SZH.bufs_kept hd hd').
      { intros HPn. destruct (BKF HPn) as [(K1 & K2 & K3 & _) _]. exact (conj K1 (conj K2 K3)). }
      assert (HFX : forall a, hp0 <> 0 -> SZH.hfp HA (is_head ist) hd' a ->
                exists blk, In blk (lib_arena LA) /\ In blk (ac_lb F ++ LA ++ LBL) /\ blk_addr blk + 16 <= a < blk_addr blk + blk_size blk).
      { intros a HPn Xh. destruct (SZH.hfp_kept _ _ _ _ _ (BKh HPn) Xh) as (r & Hr & Rr).
        destruct (HRB (HPN HPn) r Hr) as (bq & Hbq & HbqL & Ebq & Sbq). exists bq.
        split; [exact Hbq|]. split; [exact HbqL|]. clear - Rr Ebq Sbq. lia. }
       
      set (XL := fun a => SLR.fp_strm pv a \/ SLR.fp_blks (SLB.bmap (d_blocks d) LBL) (SLI.inf_blks ist) a
                          \/ (A2 + 16 <= a < A2 + 16 + oc) \/ (hp0 <> 0 /\ SZH.hfp HA (is_head ist) hd' a)).
      assert (XDOM : libdomS LA LBL XL).
      { intros a [Xs|[(b0 & blk0 & Hb0 & Hblk0 & R0)|[Xo|(HPn & Xh)]]].
        - right; left. exists (pz, Az, tz). split; [exact INz|]. unfold SLR.fp_strm in Xs.
          change (Z.of_N SIZEOF_z_stream) with 112 in Xs. cbn [blk_addr blk_size fst snd]. clear - Xs PVE PVT. lia.
        - left. exists blk0. split; [exact (SLB.bmap_In _ _ _ _ Hblk0)| exact R0].
        - right; right. exists (p2, A2, 16400). split; [exact TL2| cbn [blk_addr blk_size fst snd]; clear - Xo OCR; lia].
        - right; left. destruct (HFX a HPn Xh) as (blk & Hb & _ & Rb). exists blk. split; [exact Hb| exact Rb]. }
      assert (XLHEAP : forall a, XL a -> a < ATOP /\ (a < AddrPS.img_lo \/ AddrPS.img_hi <= a)).
      { intros a Xa. destruct (XDOM a Xa) as [(b & Hb & Hr)|[(b & Hb & Hr)|(b & Hb & Hr)]].
        - assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (R1 & _ & R3 & R4 & R5). clear - Hr R1 R3 R4 R5. lia.
        - assert (HbL : In b (ac_lb F ++ LA ++ LBL))
            by (apply in_or_app; right; apply in_or_app; left; apply P_fr_lib.in_lib_arena; exact Hb).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (R1 & _ & R3 & R4 & R5). clear - Hr R1 R3 R4 R5. lia.
        - assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_scr_tail; exact Hb).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (R1 & _ & R3 & R4 & R5). clear - Hr R1 R3 R4 R5. lia. }
      assert (NXA : forall a, ATOP <= a -> ~ (XL a \/ A_closeXP.hook_XP a)).
      { intros a Ha [X|X]; [pose proof (XLHEAP a X) as [X1 _]; clear - Ha X1; lia| pose proof (hook_X_img a X) as HI; clear - Ha HI AL; lia]. }
      assert (PRo : rpres (ac_lb F ++ LA ++ LBL) sp (fun a => XL a \/ A_closeXP.hook_XP a) m m7).
      { eapply rpres_weaken; [exact PR7| apply Z.le_refl| intros b0 Hb0; rewrite <- app_assoc; exact Hb0|].
        intros a X. unfold SZ2.zi2X in X. destruct X as [X|[X|[X|[X|X]]]];
          [left; left; exact X| left; right; left; exact X| left; right; right; left; exact X
          | left; right; right; right; exact X| right; exact X]. }
      assert (PRw : rpres (ac_lb F ++ LA ++ LBL) sp (lupXH (ac_lo F) (ac_sp F) XL) m m7).
      { eapply rpres_weaken; [exact PRo| apply Z.le_refl| intros b0 Hb0; exact Hb0|]. intros a [X|X]; [left; right; exact X| right; exact X]. }
       
      pose proof (proj2 (di_ids _ DINV)) as NDI.
      assert (NLBL : List.NoDup LBL).
      { pose proof NDB as N1. apply NoDup_map_inv in N1. apply NoDup_app_remove_l in N1. apply NoDup_app_remove_l in N1. exact N1. }
      pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP7') as NDB7.
      assert (APB7 : forall b1 b2, In b1 (ac_lb F ++ LA ++ NL ++ LBL) -> In b2 (ac_lb F ++ LA ++ NL ++ LBL) -> b1 <> b2 ->
                       blk_addr b1 + blk_size b1 <= blk_addr b2 \/ blk_addr b2 + blk_size b2 <= blk_addr b1).
      { intros b1 b2 H1 H2 NE. destruct (bptr_eq_dec (blk_id b1) (blk_id b2)) as [E|NEi].
        - exfalso. exact (NE (nodup_map_inj blk_id _ b1 b2 NDB7 H1 H2 E)).
        - exact (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP7' H1 H2 NEi). }
      assert (STAT : forall a, PDSL_STATICS <= a < PDSL_STATICS + 88 ->
                       AddrPS.seg2_lo <= a < AddrPS.img_hi /\ ~ ralloc_static a /\ AddrPS.img_lo <= a /\ ~ A_closeXP.hook_XP a).
      { intros a Ha. unfold PDSL_STATICS in Ha. unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, A_closeXP.hook_XP, PAEF_BLOCK.
        clear - Ha. lia. }
       
      set (T7 := if is_head ist =? 0 then d_t d else SZL.put_sync (d_t d) (is_head ist) hd').
      set (e1 := {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |}).
      set (d6h := sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) n6).
      set (d7 := sd_h (sd_t d6h T7) (set_nthN slot (d_h (sd_t d6h T7)) e1)).
      assert (E2 : hd_put_sync_dS (is_head ist) hd' d6h = sd_t d6h T7).
      { unfold hd_put_sync_dS, T7, d6h. destruct (is_head ist =? 0); [destruct d; reflexivity| reflexivity]. }
      assert (EOK : forall f : DslZlibS.zt -> bool, (forall t i g, f (SZL.put_sync t i g) = f t) -> f T7 = f (d_t d)).
      { intros f Hf. unfold T7. destruct (is_head ist =? 0); [reflexivity| apply Hf]. }
      assert (DI6h : dinv d6h).
      { apply PIL.dinv_hookS; [exact DINV| |].
        - eapply PIL.ids_ok_grant20; [exact (di_ids _ DINV)| clear - AN6; lia| exact NBF| exact NBND].
        - unfold SZ2.ZI2_TICKS in AN6. unfold ZIF_TICKS_S in RM. clear - AN6 RM. lia. }
      assert (DIp : dinv (sd_t d6h T7)) by (apply PIL.dinv_sd_t20; exact DI6h).
      assert (DI7 : dinv d7).
      { apply ArmGrowW.hstore_dinv; [exact DIp| reflexivity| unfold K_INF; clear; lia| exact HNR]. }
      assert (WF7 : vm_wf d7) by exact (di_wf _ DI7).
      assert (REL7 : vm_rel hp (ac_pay F) (ac_cfg F) d7 c).
      { pose proof REL as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19
                           & r20 & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
        unfold d7, d6h. unfold vm_rel. dvcbn.
        repeat match goal with |- _ /\ _ => split end; try assumption.
        rewrite set_nthN_set_nth. eapply hs_rel_same_pI; [exact HSR| rewrite (vw_h_len _ WF); clear - SLT'; lia| exact NTHn| reflexivity| reflexivity|].
        cbn [h_p]. intros q Hq R. apply HPS. pose proof (HPNZ _ _ Hq) as Q. clear - R Q. lia. }
       
      assert (IMGK : forall A cs, rw_cells psegsS m A cs -> PDSL_STATICS <= A -> A + Z.of_nat (cells_size cs) <= PDSL_STATICS + 88 ->
                       rw_cells psegsS m7 A cs).
      { intros A cs RW H1 H2. eapply rpres_rw_cells; [exact PRo| exact RW| |].
        - right; left. unfold PDSL_STATICS in *. unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP. clear - H1 H2. lia.
        - intros a Ha [X|X].
          + pose proof (XLHEAP a X) as [_ X2]. destruct (STAT a ltac:(clear - Ha H1 H2; lia)) as (S1 & _ & S3 & _). clear - X2 S1 S3. lia.
          + destruct (STAT a ltac:(clear - Ha H1 H2; lia)) as (_ & _ & _ & S4). exact (S4 X). }
      assert (TAILK : forall bt a, In bt (scr_tail LA) -> blk_addr bt <= a < blk_addr bt + blk_size bt -> ~ (A2 + 16 <= a < A2 + 16 + oc) ->
                        m7 (wa a) = m (wa a) /\ (wview psegsS m (wa a) <> None -> wview psegsS m7 (wa a) <> None)).
      { intros bt a Hbt Rbt NO.
        assert (HbtL : In bt (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_scr_tail; exact Hbt).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbtL) as (R1 & _ & R3 & R4 & R5).
        apply (PRo a ltac:(clear - R1 R3 R4 Rbt AH; lia) ltac:(right; right; exists bt; split; [exact HbtL| exact Rbt])).
        intros [[Xs|[(b0 & blk0 & Hb0 & Hblk0 & R0)|[Xo|(HPn & Xh)]]]|HX].
        - apply (PIL.tail_apart_arena20 st (ac_lb F) LA LBL m bt (pz, Az, tz) a HP Hbt INz Rbt).
          unfold SLR.fp_strm in Xs. change (Z.of_N SIZEOF_z_stream) with 112 in Xs. cbn [blk_addr blk_size fst snd]. clear - Xs PVE PVT. lia.
        - exact (PIL.tail_apart_lbl20 st (ac_lb F) LA LBL m bt blk0 a HP Hbt (SLB.bmap_In _ _ _ _ Hblk0) Rbt R0).
        - exact (NO Xo).
        - destruct (HFX a HPn Xh) as (bq & Hbq & _ & Rq).
          exact (PIL.tail_apart_arena20 st (ac_lb F) LA LBL m bt bq a HP Hbt Hbq Rbt ltac:(clear - Rq; lia)).
        - pose proof (hook_X_img a HX) as HI. clear - HI R1 R3 R4 R5 Rbt. lia. }
      assert (SCC7 : rw_cells psegsS m7 (PDSL_STATICS + 8)
                       [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]).
      { apply IMGK; [exact SCC| clear; lia| cbn [cells_size csize Nat.add]; clear; lia]. }
      assert (J17 : rw_cells psegsS m7 (A1 + 16) [CB 8192 j1]).
      { eapply rw_cells_agree'; [exact J1|]. change (Z.of_nat (cells_size [CB 8192 j1])) with 8192. intros a Ha.
        apply (TAILK (p1, A1, 8208) a TL1); [cbn [blk_addr blk_size fst snd]; clear - Ha; lia| clear - Ha B12 OCR; lia]. }
      assert (IN3L : In (p3, A3, 32784) (ac_lb F ++ LA ++ LBL))
        by (apply in_or_app; right; apply in_or_app; left; apply In_scr_tail; exact TL3).
      assert (B23 : A2 + 16400 <= A3 \/ A3 + 32784 <= A2).
      { pose proof (APB _ _ IN2L IN3L ltac:(discriminate)) as X. cbn [blk_addr blk_size fst snd] in X. exact X. }
      assert (J37 : rw_cells psegsS m7 (A3 + 16) [CB 32768 j3]).
      { eapply rw_cells_agree'; [exact J3|]. change (Z.of_nat (cells_size [CB 32768 j3])) with 32768. intros a Ha.
        apply (TAILK (p3, A3, 32784) a TL3); [cbn [blk_addr blk_size fst snd]; clear - Ha; lia| clear - Ha B23 OCR; lia]. }
      change (Z.of_nat (cells_size [CB (Z.to_nat oc) (firstn (Z.to_nat oc) j2)])) with (Z.of_nat (Z.to_nat oc + 0)) in REST5.
      rewrite Nat.add_0_r, Z2Nat.id in REST5 by (clear - OCR; lia).
      lazymatch type of REST5 with rw_cells _ _ _ [CB _ ?rb] => set (RB := rb) in REST5 end.
      assert (RS : Z.of_nat (cells_size [CB (16384 - Z.to_nat oc) RB]) = 16384 - oc).
      { cbn [cells_size csize]. rewrite ?Nat.add_0_r.
        rewrite Nat2Z.inj_sub by (apply PIL.ztonat_le_lit; rewrite PIL.nat16384; clear - OCR; lia).
        rewrite PIL.nat16384, Z2Nat.id by (clear - OCR; lia). reflexivity. }
      assert (REST7 : rw_cells psegsS m7 (A2 + 16 + oc) [CB (16384 - Z.to_nat oc) RB]).
      { eapply rw_cells_agree'; [exact REST5|]. rewrite RS. intros a Ha.
        apply (TAILK (p2, A2, 16400) a TL2); [cbn [blk_addr blk_size fst snd]; clear - Ha OCR; lia| clear - Ha; lia]. }
      set (outl := zr_output zr) in *.
      assert (OL : 0 <= zlength outl <= oc) by (split; [clear; unfold zlength; lia| exact ZOR]).
      assert (OSZ : Z.of_nat (cells_size [CB (length outl) (to_bytes outl); CB (Z.to_nat (oc - zlength outl)) junk7]) = oc).
      { cbn [cells_size csize]. rewrite ?Nat.add_0_r. rewrite Nat2Z.inj_add, Z2Nat.id by (clear - OL; lia).
        unfold zlength in OL |- *. clear - OL. lia. }
      assert (ALL : rw_cells psegsS m7 (A2 + 16)
                      ([CB (length outl) (to_bytes outl); CB (Z.to_nat (oc - zlength outl)) junk7] ++ [CB (16384 - Z.to_nat oc) RB])).
      { apply (proj2 (rw_cells_app psegsS m7 (A2 + 16) _ _)). split; [exact OUT7| rewrite OSZ; exact REST7]. }
      set (l12 := [CB (length outl) (to_bytes outl); CB (Z.to_nat (oc - zlength outl)) junk7] ++ [CB (16384 - Z.to_nat oc) RB]) in ALL.
      pose proof (rw_cells_merge psegsS m7 (A2 + 16) [] l12 [] ltac:(rewrite app_nil_r; exact ALL)) as SCO7.
      assert (S12 : cells_size l12 = 16384%nat).
      { apply Nat2Z.inj. unfold l12. cbn [app cells_size csize]. rewrite ?Nat.add_0_r.
        rewrite !Nat2Z.inj_add, Nat2Z.inj_sub by (apply PIL.ztonat_le_lit; rewrite PIL.nat16384; clear - OCR; lia).
        rewrite !PIL.nat16384, !Z2Nat.id by (clear - OL OCR; lia). unfold zlength in OL |- *. clear - OL OCR. lia. }
      rewrite S12 in SCO7.
      assert (SCR7 : scratch_ok m7 d7 LA).
      { unfold scratch_ok. change (d_t d7) with T7.
        split; [rewrite (EOK zt_in_ok ltac:(intros; reflexivity)); exact T1|].
        split; [rewrite (EOK zt_out_ok ltac:(intros; reflexivity)); exact T2|].
        split; [rewrite (EOK zt_dict_ok ltac:(intros; reflexivity)); exact T3|].
        split; [rewrite (EOK zt_win_ok ltac:(intros; reflexivity)); exact T4|].
        exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, (cells_bytes l12), j3.
        split; [exact ELA|]. split; [exact SCC7|]. split; [exact J17|]. split; [exact SCO7| exact J37]. }
       
      assert (V7 : VAT psegsS m7 (ac_sp F + S_V_OFF) c).
      { unfold VAT in V |- *. eapply rpres_rw_cells; [exact PRo| exact V| left; clear - SPL; unfold S_V_OFF; lia|].
        intros a Ha. apply NXA. clear - Ha SPL CE. unfold S_V_OFF in Ha. lia. }
      assert (ST7' : stk psegsS m7 (ac_lo F) (ac_sp F)).
      { pose proof (proj2 (stk_split psegsS m (ac_lo F) sp (ac_sp F) ST ltac:(clear - SPL; lia))) as STU.
        assert (STU' : stk psegsS m7 sp (ac_sp F)).
        { destruct STU as (U1 & U2 & U3). split; [exact U1|]. split; [exact U2|]. intros a Ha.
          destruct (U3 a Ha) as [W (bb & Hbb)].
          destruct (PRo a ltac:(clear - Ha SPR ASP; lia) ltac:(left; clear - Ha; lia) ltac:(apply NXA; clear - Ha SPL CE; lia)) as [E W'].
          split; [exact (W' W)| exists bb; unfold mrd in *; rewrite E; exact Hbb]. }
        eapply stk_merge; [exact ST7| exact STU'| clear - SPL; lia]. }
       
      assert (KEEP : forall a, in_block (SLB.lrems (SLI.inf_blks ist) (d_blocks d) LBL) a
                    \/ (in_block (lib_arena LA) a /\ ~ (pv <= a < pv + 112) /\ ~ (hp0 <> 0 /\ SZH.hfp HA (is_head ist) hd' a))
                    \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) -> m7 (wa a) = m (wa a)).
      { intros a [(k & Hk & Rk)|[((k & Hk & Rk) & NZS & NHD)|HS]].
        - pose proof (lrems_inclI _ _ _ _ BLKR Hk) as HkL.
          assert (HkB : In k (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact HkL).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HkB) as (R1 & _ & R3 & R4 & R5).
          refine (proj1 (PRo a ltac:(clear - R1 R3 R4 Rk AH; lia) ltac:(right; right; exists k; split; [exact HkB| exact Rk]) _)).
          intros [[Xs|[(b0 & blk0 & Hb0 & Hblk0 & R0)|[Xo|(HPn & Xh)]]]|HX].
          + apply (PIL.arena_lbl_apart20 st (ac_lb F) LA LBL m (pz, Az, tz) k a HP INz HkL Rk).
            unfold SLR.fp_strm in Xs. change (Z.of_N SIZEOF_z_stream) with 112 in Xs. cbn [blk_addr blk_size fst snd]. clear - Xs PVE PVT. lia.
          + assert (NE : k <> blk0) by (intros ->; exact (lrems_exclI _ _ _ _ _ NDI BLKR NLBL Hb0 Hblk0 Hk)).
            pose proof (SLB.bmap_In _ _ _ _ Hblk0) as H0L.
            assert (H0B : In blk0 (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact H0L).
            pose proof (APB _ _ HkB H0B NE) as X. clear - X Rk R0. lia.
          + exact (PIL.tail_apart_lbl20 st (ac_lb F) LA LBL m (p2, A2, 16400) k a HP TL2 HkL
                     ltac:(cbn [blk_addr blk_size fst snd]; clear - Xo OCR; lia) Rk).
          + destruct (HFX a HPn Xh) as (bq & Hbq & _ & Rq).
            exact (PIL.arena_lbl_apart20 st (ac_lb F) LA LBL m bq k a HP Hbq HkL Rk ltac:(clear - Rq; lia)).
          + pose proof (hook_X_img a HX) as HI. clear - HI R1 R3 R4 R5 Rk. lia.
        - assert (HkB : In k (ac_lb F ++ LA ++ LBL))
            by (apply in_or_app; right; apply in_or_app; left; apply P_fr_lib.in_lib_arena; exact Hk).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HkB) as (R1 & _ & R3 & R4 & R5).
          refine (proj1 (PRo a ltac:(clear - R1 R3 R4 Rk AH; lia) ltac:(right; right; exists k; split; [exact HkB| exact Rk]) _)).
          intros [[Xs|[(b0 & blk0 & Hb0 & Hblk0 & R0)|[Xo|Xh]]]|HX].
          + apply NZS. unfold SLR.fp_strm in Xs. change (Z.of_N SIZEOF_z_stream) with 112 in Xs. exact Xs.
          + exact (PIL.arena_lbl_apart20 st (ac_lb F) LA LBL m k blk0 a HP Hk (SLB.bmap_In _ _ _ _ Hblk0) R0 Rk).
          + exact (PIL.tail_apart_arena20 st (ac_lb F) LA LBL m (p2, A2, 16400) k a HP TL2 Hk
                     ltac:(cbn [blk_addr blk_size fst snd]; clear - Xo OCR; lia) Rk).
          + exact (NHD Xh).
          + pose proof (hook_X_img a HX) as HI. clear - HI R1 R3 R4 R5 Rk. lia.
        - destruct (STAT a HS) as (S1 & S2 & S3 & S4).
          refine (proj1 (PRo a ltac:(clear - S1; lia) ltac:(right; left; split; [exact S1| exact S2]) _)).
          intros [X|X]; [pose proof (XLHEAP a X) as [_ X2]; clear - X2 S1 S3; lia| exact (S4 X)]. }
      assert (NEWAP : forall a b k, In b (SLI.inf_blks ist') -> SLB.bmap (nb ++ d_blocks d) (NL ++ LBL) b = Some k ->
            blk_addr k <= a < blk_addr k + blk_size k ->
            ~ in_block (SLB.lrems (SLI.inf_blks ist) (d_blocks d) LBL) a /\ ~ in_block (lib_arena LA) a
            /\ ~ (PDSL_STATICS <= a < PDSL_STATICS + 88)).
      { intros a b k Hb Hk Rk.
        destruct (in_dec N.eq_dec b (map fst nb)) as [Hn|Hn].
        - pose proof (bmap_in_newI nb NL (d_blocks d) LBL b k LNB Hn Hk) as HkN.
          assert (HkB : In k (ac_lb F ++ LA ++ NL ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; exact HkN).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP7' HkB) as (R1 & _ & R3 & R4 & R5).
          split; [| split].
          + intros (k' & Hk' & Rk'). pose proof (lrems_inclI _ _ _ _ BLKR Hk') as Hk'L.
            assert (Hk'B : In k' (ac_lb F ++ LA ++ NL ++ LBL))
              by (apply in_or_app; right; apply in_or_app; right; apply in_or_app; right; exact Hk'L).
            assert (NE : k <> k').
            { intros <-. rewrite app_assoc, app_assoc, map_app in NDB7.
              apply (nodup_app_both _ _ (blk_id k) NDB7); [apply in_map; apply in_or_app; right; exact HkN| apply in_map; exact Hk'L]. }
            pose proof (APB7 _ _ HkB Hk'B NE) as X. clear - X Rk Rk'. lia.
          + intros (k' & Hk' & Rk'). pose proof (P_fr_lib.in_lib_arena _ _ Hk') as Hk'A.
            assert (Hk'B : In k' (ac_lb F ++ LA ++ NL ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hk'A).
            assert (NE : k <> k').
            { intros <-. rewrite app_assoc, map_app in NDB7.
              apply (nodup_app_both _ _ (blk_id k) NDB7); [apply in_map; apply in_or_app; right; exact Hk'A|
                                                             apply in_map; apply in_or_app; left; exact HkN]. }
            pose proof (APB7 _ _ HkB Hk'B NE) as X. clear - X Rk Rk'. lia.
          + intros HS. destruct (STAT a HS) as (S1 & _ & S3 & _). clear - R5 Rk S1 S3. lia.
        - rewrite (SLB.bmap_app_new _ _ _ _ _ LNB Hn) in Hk.
          assert (HbI : In b (SLI.inf_blks ist)).
          { pose proof (Permutation_in _ (Permutation_sym PERM7) Hb) as X. apply in_app_or in X. destruct X as [X|X]; [exfalso; exact (Hn X)| exact X]. }
          pose proof (SLB.bmap_In _ _ _ _ Hk) as HkL.
          assert (HkB : In k (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact HkL).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HkB) as (R1 & _ & R3 & R4 & R5).
          split; [| split].
          + intros (k' & Hk' & Rk'). pose proof (lrems_inclI _ _ _ _ BLKR Hk') as Hk'L.
            assert (Hk'B : In k' (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hk'L).
            assert (NE : k <> k') by (intros <-; exact (lrems_exclI _ _ _ _ _ NDI BLKR NLBL HbI Hk Hk')).
            pose proof (APB _ _ HkB Hk'B NE) as X. clear - X Rk Rk'. lia.
          + intros (k' & Hk' & Rk'). exact (PIL.arena_lbl_apart20 st (ac_lb F) LA LBL m k' k a HP Hk' HkL Rk Rk').
          + intros HS. destruct (STAT a HS) as (S1 & _ & S3 & _). clear - R5 Rk S1 S3. lia. }
       
      assert (LR7 : librep m7 d7 (pws c) LA (NL ++ LBL)).
      { pose proof (LRCLOSE m7 st6 nb NL zr ist' hd' n6 IHD CARS BKF LNB NBF NBND
                      ltac:(unfold ZIF_TICKS_S; unfold SZ2.ZI2_TICKS in AN6; clear - AN6; lia) PERM7 SREP7 HREP7 HP7' KEEP NEWAP) as X.
        cbv zeta in X. fold d6h in X. rewrite E2 in X. exact X. }
      assert (MC7 : MemInvSc librep hp F d7 st6 m7 c).
      { eapply (minvc_close_hookXS librep hp F d d7 st st6 m m7 XL c c LA LBL (NL ++ LBL) LBL sp);
          [ exact V | exact REL | exact WF | exact CH | exact HP | exact PAY | exact CFG | exact IB1 | exact IB2 | exact IB3
          | exact UP | exact UR | exact SO | exact SYS | exact SB | exact AOK | exact PRw | exact XDOM | exact MI7 | exact ST7'
          | exact SO7 | exact HP7' | exact CB7 | exact AEF7 | | exact AUX7 | exact LR7 | exact SCR7 | exact V7 | exact REL7 | exact WF7
          | reflexivity | reflexivity | | reflexivity | reflexivity | ].
        - change (d_t d7) with T7.
          replace (zt_errno T7) with (zt_errno (d_t d)) by (unfold T7; destruct (is_head ist =? 0); reflexivity). exact ERR7.
        - change (d_t d7) with T7. unfold T7. destruct (is_head ist =? 0); reflexivity.
        -  
          assert (FS : forall (x : DS) b0 n0 t0 h0, d_steps (sd_h (sd_t (sd_alloc_n (sd_blocks x b0) n0) t0) h0) = d_steps x
                       /\ d_h (sd_t (sd_alloc_n (sd_blocks x b0) n0) t0) = d_h x
                       /\ d_h (sd_h (sd_t (sd_alloc_n (sd_blocks x b0) n0) t0) h0) = h0)
            by (intros; destruct x; repeat split; reflexivity).
          destruct (FS d (nb ++ d_blocks d) n6 T7 (set_nthN slot (d_h (sd_t d6h T7)) e1)) as (FS1 & FS2 & FS3).
          lazymatch goal with
          | |- _ /\ _ =>
              split;
              [| exact ASTRm ]
          | _ => idtac
          end.
          intros i g Hi Hg.
          change (d_steps d7) with (d_steps (sd_h (sd_t (sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) n6) T7) (set_nthN slot (d_h (sd_t d6h T7)) e1))).
          rewrite FS1.
          change (d_h d7) with (d_h (sd_h (sd_t (sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) n6) T7) (set_nthN slot (d_h (sd_t d6h T7)) e1))) in Hg.
          rewrite FS3 in Hg.
          change (d_h (sd_t d6h T7)) with (d_h (sd_t (sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) n6) T7)) in Hg.
          rewrite FS2 in Hg.
          rewrite nthN_nth, set_nthN_set_nth in Hg.
          destruct (N.eq_dec i slot) as [->|NE].
          + rewrite nth_set_nth_same in Hg by (rewrite (vw_h_len _ WF); clear - SLT'; lia). unfold e1 in Hg. cbn [h_p] in Hg. discriminate Hg.
          + rewrite nth_set_nth_other in Hg by (clear - NE; lia). rewrite <- nthN_nth in Hg. exact (G23 i g Hi Hg). }
       
      exists u0, u1, u2, a1x, a2x, a3x, a4x, a5x, a6x, a7x, u3, u4, u5, u6, FR7, fc7, m7, nb, junk7.
      split; [reflexivity|]. split; [exact FRM7|]. split; [exact RCR|].
      split; [reflexivity|].
      split; [cbn [d_alloc_n sd_alloc_n]; unfold ZIF_TICKS_S; unfold SZ2.ZI2_TICKS in AN6; clear - AN6; lia|].
      split; [exact NBF|]. split; [exact NBND|].
      split; [cbv zeta; fold d6h; rewrite E2; exact MC7|].
      split.
      { eapply rpres_rw_cells; [exact PRo| exact FRC| left; clear; lia|].
        intros a Ha. apply NXA. clear - Ha SPL CE. lia. }
      split.
      {  
        intros a Ha HC. unfold pclientS, winVS, plib_wS, GLOBALS_TOP, PRELRO_LO, PLIB_W_LO, PLIB_W_HI in HC.
        destruct HC as [[H1 H2]|[HC|[HC NU]]].
        - apply PRo; [exact Ha| left; clear - H1 SPD; unfold S_DS_FRAME in *; lia| apply NXA; clear - H1 CE ALO; unfold ARM_STACK_S, S_DS_FRAME in *; lia].
        - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (R1 & _ & R3 & R4 & R5).
          apply PRo; [exact Ha| right; right; exists b; split; [apply in_or_app; left; exact Hb| exact Hr]|].
          intros [X|X].
          + destruct (XDOM a X) as [(b2 & Hb2 & Hr2)|[(b2 & Hb2 & Hr2)|(b2 & Hb2 & Hr2)]];
              (assert (Hb2L : In b2 (LA ++ LBL));
               [first [apply in_or_app; right; exact Hb2| apply in_or_app; left; apply P_fr_lib.in_lib_arena; exact Hb2
                       | apply in_or_app; left; apply In_scr_tail; exact Hb2]|]);
              (assert (NE : b <> b2) by (intros <-; rewrite map_app in NDB; exact (nodup_app_both _ _ (blk_id b) NDB (in_map _ _ _ Hb) (in_map _ _ _ Hb2L))));
              pose proof (APB b b2 ltac:(apply in_or_app; left; exact Hb) ltac:(apply in_or_app; right; exact Hb2L) NE) as X2;
              clear - X2 Hr Hr2; lia.
          + pose proof (hook_X_img a X) as HI. clear - HI R1 R3 R4 R5 Hr. lia.
        - apply PRo; [exact Ha| right; left; split; [clear - HC; lia| intros R; apply NU; right; left; exact R]|].
          intros [X|X]; [pose proof (XLHEAP a X) as [X1 X2]; clear - X1 X2 HC; lia|].
          apply NU. left. unfold A_closeXP.hook_XP, PAEF_BLOCK in X. clear - X. lia. }
      split; [apply IMGK; [exact SOm| clear; lia| cbn [cells_size csize Nat.add]; clear; lia]|].
      split; [exact ZCR|]. split; [exact ZOR|]. split; [exact OUTB|].
      destruct CUR7 as (NI7 & AI7 & NO7 & AO7).
      split; [exact NI7|]. split; [exact AI7|]. split; [exact NO7|]. split; [exact AO7|].
      exact OUT7. }
     
    pose proof (proj2 (di_ids _ DINV)) as NDI.
    assert (NODG : forall (nb : list (N * (bptr * Z))) n', d_alloc_n d <= n' ->
              (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < n') -> List.NoDup (map fst nb) ->
              List.NoDup (map fst (nb ++ d_blocks d))).
    { intros nb n' Hn NBF NBND. exact (proj2 (PIL.ids_ok_grant20 nb (d_blocks d) (d_alloc_n d) n' (di_ids _ DINV) Hn NBF NBND)). }
    assert (PERMG : forall (nb : list (N * (bptr * Z))) (ist' : inflate_state) z',
              Permutation (map fst nb ++ SLI.inf_blks ist) (SLI.inf_blks ist') ->
              Permutation (map fst (nb ++ d_blocks d))
                (SLI.slots_blks (set_nthN slot (d_h d) {| h_kind := K_INF; h_p := Some (ZO_inf z' ist'); h_n := hnv |}))).
    { intros nb ist' z' PM.
      pose proof (SLI.slots_blks_set_nthN (d_h d) slot {| h_kind := K_INF; h_p := Some (ZO_inf z' ist'); h_n := hnv |}
                    ltac:(rewrite (vw_h_len _ WF); clear - SLT'; lia)) as SP.
      rewrite NTH in SP. cbn [h_p SLI.obj_blks] in SP.
      assert (X : Permutation (SLI.slots_blks (set_nthN slot (d_h d) {| h_kind := K_INF; h_p := Some (ZO_inf z' ist'); h_n := hnv |})
                                ++ SLI.inf_blks ist) ((SLI.slots_blks (d_h d) ++ map fst nb) ++ SLI.inf_blks ist)).
      { etransitivity; [exact SP|]. rewrite <- app_assoc. apply Permutation_app_head. symmetry. exact PM. }
      apply Permutation_app_inv_r in X. rewrite map_app. etransitivity; [| symmetry; exact X].
      etransitivity; [apply Permutation_app_comm|]. apply Permutation_app_tail. exact PERM0. }
    assert (STAT0 : forall a, PDSL_STATICS <= a < PDSL_STATICS + 88 -> AddrPS.img_lo <= a < AddrPS.img_hi).
    { intros a Ha. unfold PDSL_STATICS in Ha. clear - Ha. lia. }
    assert (OK0 : SLR.zt_slot_ok (d_t d) (nth (N.to_nat slot) (d_h d) h_empty))
      by (apply PLR.ztinv_slot; [exact ZT| rewrite (vw_h_len _ WF); clear - SLT'; lia]).
    destruct (Z.eq_dec (is_head ist) 0) as [H0|HN].
    -  
      destruct (SLAW m d (pws c) LA LBL slot z ist LR SLT EP (ex_intro _ st (ex_intro _ (ac_lb F) HP)))
        as (HA & SREP & _ & CLOSE & _).
      apply (CORE HA 0 SREP).
      + unfold SZ2.head_at. rewrite H0. reflexivity.
      + intros X. exfalso. exact (X H0).
      + intros X. exfalso. exact (X eq_refl).
      + intros X. exfalso. exact (X H0).
      + intros X. exfalso. exact (X H0).
      + intros X. exfalso. exact (X H0).
      + intros m' st' nb NL zr ist' hd' n' IHD CARS _ LNB NBF NBND AN PERM SREP' _ HP' KEEP NEWAP.
        cbv zeta. unfold hd_put_sync_dS. rewrite H0. cbn [Z.eqb].
        set (d6 := sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) n').
        set (e' := {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |}).
        assert (ZT6 : ZtInvU.ztinv d6) by exact (PLR.ztinv_ext d d6 eq_refl eq_refl ZT).
        assert (OK' : SLR.zt_slot_ok (d_t d6) e').
        { eapply (PLR.zt_slot_ok_inf_keep (d_t d) (nth (N.to_nat slot) (d_h d) h_empty) e' z ist (zr_strm zr) ist');
            [exact OK0| rewrite NTHn; reflexivity| reflexivity| left; exact IHD
            | intros _; exact (proj1 CARS)| intros _; exact (proj1 (proj2 CARS))| intros _; exact (proj2 (proj2 CARS))]. }
        eapply (CLOSE m' _ (NL ++ LBL) (zr_strm zr) ist' (zt_sys (d_t d)) (zt_errno (d_t d)) [] nb NL).
        * cbn [d_h sd_h d6 sd_alloc_n sd_blocks]. rewrite NTH. reflexivity.
        * cbn [d_t sd_h d6 sd_alloc_n sd_blocks]. destruct (d_t d); reflexivity.
        * reflexivity.
        * intros x [].
        * reflexivity.
        * reflexivity.
        * exact LNB.
        * exact NDI.
        * exact (NODG nb n' ltac:(clear - AN; lia) NBF NBND).
        * exact (PERMG nb ist' (zr_strm zr) PERM).
        * rewrite set_nthN_set_nth. exact (PLR.ztinv_set d6 (N.to_nat slot) e' ZT6 OK').
        * exact SREP'.
        * intros a [Ha|[(Ha & NZ)|Ha]]; apply KEEP;
            [left; exact Ha| right; left; split; [exact Ha| split; [exact NZ| intros (X & _); exact (X eq_refl)]]| right; right; exact Ha].
        * intros a b k Hb Hk Rk. exact (NEWAP a b k Hb Hk Rk).
    -  
      destruct (SYNC m d (pws c) LA LBL slot z ist LR SLT EP HN (ex_intro _ st (ex_intro _ (ac_lb F) HP)))
        as (HA & SREP & TR & ZS & CLOSE).
      destruct HID as [X|HIn]; [exfalso; exact (HN X)|].
      destruct (HREAD m (d_t d) LA HA (is_head ist) TR HIn) as (HR & HRNG & HAP & HTF & HSUB).
      fold hd in HR, HRNG, HAP, HTF, HSUB.
      pose proof HR as (_ & (s & HAs & _) & _).
      assert (S0 : 0 < s).
      { assert (Hs : exists n0, In (s, n0) (SZR.head_ranges HA (is_head ist, hd)))
          by (unfold SZR.head_ranges; rewrite HAs; eexists; apply in_or_app; left; left; reflexivity).
        destruct Hs as (n0 & Hs).
        destruct (HRNG _ Hs) as (blk & Hb & Eb & Sb). cbn [fst snd] in Eb, Sb.
        assert (HbL : In blk (ac_lb F ++ LA ++ LBL))
          by (apply in_or_app; right; apply in_or_app; left; apply P_fr_lib.in_lib_arena; exact (PLR.pay_arena_sub _ _ Hb)).
        pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HbL) as (R1 & _). clear - R1 Eb. lia. }
      apply (CORE HA s SREP).
      + unfold SZ2.head_at. rewrite (proj2 (Z.eqb_neq (is_head ist) 0) HN). exact HAs.
      + intros _. clear - S0. lia.
      + intros _. exact HR.
      + intros _. exact HRNG.
      + intros _. exact HAP.
      + intros _ r a Hr Ra. exact (ZS a (proj1 (HTF r a Hr Ra))).
      + intros m' st' nb NL zr ist' hd' n' IHD CARS BKF' LNB NBF NBND AN PERM SREP' HREP' HP' KEEP NEWAP.
        assert (SNZ : s <> 0) by (clear - S0; lia).
        destruct (BKF' SNZ) as (BK & HF'). pose proof (HREP' SNZ) as HR'.
        assert (BKh : SZH.bufs_kept hd hd') by (destruct BK as (K1 & K2 & K3 & _); exact (conj K1 (conj K2 K3))).
        cbv zeta. unfold hd_put_sync_dS. rewrite (proj2 (Z.eqb_neq (is_head ist) 0) HN).
        set (d6 := sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) n').
        set (e' := {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |}).
         
        pose proof OK0 as OKH. unfold SLR.zt_slot_ok in OKH. rewrite NTHn in OKH. cbn [h_p] in OKH.
        destruct OKH as ([Z0|(Gv & GF)] & _); [exfalso; exact (HN Z0)|].
         
        set (t1 := zt_set_heads (d_t d) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hd_update (zt_heads (d_t d)) (is_head ist) hd')).
        assert (ZT1 : ZtInvU.ztinv (sd_t d t1)) by exact (PLR.ztinv_head_put d (is_head ist) hd' ZT Gv HF').
        assert (NDF : forall e z0 ds, In e (d_h (sd_t d t1)) -> h_p e = Some (ZO_def z0 ds) -> ds_gzhead ds <> is_head ist).
        { intros e z0 ds Hin Hp E. destruct ZHR as (RD & RI). apply (RD e z0 ds Hin Hp). rewrite E. exact Gv. }
        assert (ZT2 : ZtInvU.ztinv (sd_t (sd_t d t1)
                        (zt_set_ibufs (d_t (sd_t d t1))
                           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_update (zt_ibufs (d_t (sd_t d t1))) (is_head ist)
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_sync
                                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.ib_lookup (zt_ibufs (d_t (sd_t d t1))) (is_head ist)) hd'))))).
        { apply PLR.ztinv_ibuf_put; [exact ZT1| | exact NDF].
          cbn [d_t sd_t]. unfold t1. cbn [zt_heads zt_set_heads]. rewrite hd_update_keys by exact HIn. exact HIn. }
        assert (ZTT : ZtInvU.ztinv (sd_t d6 (SZL.put_sync (d_t d) (is_head ist) hd')))
          by exact (PLR.ztinv_ext _ _ eq_refl eq_refl ZT2).
        assert (OKT : SLR.zt_slot_ok (SZL.put_sync (d_t d) (is_head ist) hd') e').
        { unfold SLR.zt_slot_ok. unfold e'. cbn [h_p]. split; [| exact CARS].
          rewrite IHD. right. unfold SZL.put_sync. cbn [zt_set_ibufs zt_set_heads zt_heads zt_ibufs].
          split; [apply PLR.zi_ib_update_keys_in; exact Gv| rewrite PLR.zi_hd_lookup_same; exact HF']. }
         
        assert (IAP : SZL.ihdr_apart LA).
        { intros a (k & Hk & Rk) Hi.
          assert (HkB : In k (ac_lb F ++ LA ++ LBL))
            by (apply in_or_app; right; apply in_or_app; left; apply P_fr_lib.in_lib_arena; exact Hk).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HkB) as (R1 & _ & R3 & R4 & R5).
          unfold PLR.ihdr_range in Hi. pose proof (STAT0 a ltac:(clear - Hi; lia)) as S. clear - R5 Rk S. lia. }
        assert (TR' : trep m' (SZL.put_sync (d_t d) (is_head ist) hd') LA HA).
        { apply (TSYNC m m' (d_t d) LA HA (is_head ist) hd' TR IAP HIn (fun _ => Gv) BK HR').
          intros a Ha NR'. apply KEEP. destruct (TFP _ _ _ _ _ TR Ha) as [IH|IA].
          - right; right. unfold PLR.ihdr_range in IH. clear - IH. lia.
          - right; left. split; [exact IA| split; [exact (ZS a Ha)| intros (_ & (r & Hr & Rr)); exact (NR' r Hr Rr)]]. }
        eapply (CLOSE m' _ (NL ++ LBL) (zr_strm zr) ist' [] nb NL).
        * cbn [d_h sd_h sd_t d6 sd_alloc_n sd_blocks]. rewrite NTH. reflexivity.
        * reflexivity.
        * reflexivity.
        * cbn [d_t sd_h sd_t d6 sd_alloc_n sd_blocks]. unfold SZL.put_sync. cbn [zt_set_ibufs zt_set_heads zt_heads zt_ibufs].
          rewrite PLR.zi_hd_lookup_same. reflexivity.
        * reflexivity.
        * cbn [d_t sd_h sd_t d6 sd_alloc_n sd_blocks]. unfold SZL.put_sync. cbn [zt_set_ibufs zt_set_heads zt_heads zt_ibufs].
          exact (hd_update_keys _ _ _ HIn).
        * intros k g NE. cbn [d_t sd_h sd_t d6 sd_alloc_n sd_blocks]. unfold SZL.put_sync. cbn [zt_set_ibufs zt_set_heads zt_heads zt_ibufs].
          exact (hd_update_other _ _ _ _ _ NE).
        * exact TR'.
        * intros a Ha. left. exact (HSUB hd' a BK Ha).
        * intros x [].
        * reflexivity.
        * reflexivity.
        * exact LNB.
        * exact NDI.
        * exact (NODG nb n' ltac:(clear - AN; lia) NBF NBND).
        * exact (PERMG nb ist' (zr_strm zr) PERM).
        * rewrite set_nthN_set_nth. exact (PLR.ztinv_set _ (N.to_nat slot) e' ZTT OKT).
        * exact SREP'.
        * intros a [Ha|[(Ha & NZ & NTF)|Ha]]; apply KEEP; [left; exact Ha| | right; right; exact Ha].
          right; left. split; [exact Ha| split; [exact NZ|]]. intros (_ & Xh).
          destruct (SZH.hfp_kept _ _ _ _ _ BKh Xh) as (r & Hr & Rr). apply NTF. exact (HTF r a Hr Rr).
        * intros a b k Hb Hk Rk. exact (NEWAP a b k Hb Hk Rk).
  Qed.
End InflSiteProof.
