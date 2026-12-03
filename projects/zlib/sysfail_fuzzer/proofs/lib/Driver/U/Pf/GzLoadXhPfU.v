(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzReadM StrError GzErrorS GzReadRun GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP GzCstoreP GzDpostSeqP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS TrampSysStmtSU StrErrorStmtSU GzHandleSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP ZliftThenP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzLoadXhaveSUW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLdModelU GzLdLoopU GzLdRep2U GzLdCallPostU GzLdZlU GzLdCU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLdXPreU GzLdXLoopU GzLdXRepU GzLdXErrComU GzLdPreU GzLdBytesU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GZ_ERRNO_NONNULL_lawSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLdErrMsgU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRheapRoP GzBmapLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLdErrComU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzOpenSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GZ_STR_OUT_RO_lawSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadFacts GzReadF2Keep GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzSkipEofU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation SB := AddrUS.d_fabsent.

 
Lemma apart_of_pointwise : forall x n X Y, 0 < n -> X < Y -> (forall a, x <= a < x + n -> ~ (X <= a < Y)) ->
  GzLdLoopU.apartL x (x + n) X Y.
Proof.
  intros x n X Y Hn HXY H. unfold GzLdLoopU.apartL.
  destruct (Z_le_gt_dec (x + n) X) as [L1|L1]; [left; exact L1|].
  destruct (Z_le_gt_dec Y x) as [L2|L2]; [right; exact L2|].
  exfalso. apply (H (Z.max x X)); lia.
Qed.

 
Lemma apart_sub_block : forall blk bs b len X Y, 0 < bs -> blk <= b -> 0 <= len -> b + len <= blk + bs -> X < Y ->
  (forall a, blk <= a < blk + bs -> ~ (X <= a < Y)) -> GzLdLoopU.apartL b (b + len) X Y.
Proof.
  intros blk bs b len X Y Hbs H1 H0 H2 HXY H. unfold GzLdLoopU.apartL.
  destruct (Z_le_gt_dec (b + len) X) as [L1|L1]; [left; exact L1|].
  destruct (Z_le_gt_dec Y b) as [L2|L2]; [right; exact L2|].
  exfalso.
  destruct (Z_lt_le_dec 0 len) as [Lp|Lz].
  - apply (H (Z.max b X)); lia.
  - destruct (Z_lt_le_dec blk b) as [Bb|Bb].
    + apply (H (b - 1)); lia.
    + apply (H b); lia.
Qed.

Lemma apartL_sym : forall a e a' e', GzLdLoopU.apartL a e a' e' -> GzLdLoopU.apartL a' e' a e.
Proof. unfold GzLdLoopU.apartL. intros. lia. Qed.

 
Lemma wview_ext : forall segs (m m' : word -> option byte) (x : word), m x = m' x -> wview segs m x = wview segs m' x.
Proof. intros segs m m' x E. unfold wview. rewrite E. reflexivity. Qed.

 
Lemma c8_same : forall (m : word -> option byte) (a : Z) (x y : word),
  rw_cells psegsUS m a [C8 x] -> rw_cells psegsUS m a [C8 y] -> x = y.
Proof.
  intros m a x y Hx Hy.
  apply CellBridge.rw_cells_C8_cell in Hx. apply CellBridge.rw_cells_C8_cell in Hy.
  pose proof (bv_unsigned_in_range _ x) as Rx. pose proof (bv_unsigned_in_range _ y) as Ry.
  unfold bv_modulus in Rx, Ry. cbn [Z.of_N] in Rx, Ry.
  destruct (MemRel.cell_read_small psegsUS m a 8 _ Hx ltac:(cbn; lia)) as (b1 & E1 & D1).
  destruct (MemRel.cell_read_small psegsUS m a 8 _ Hy ltac:(cbn; lia)) as (b2 & E2 & D2).
  rewrite E1 in E2. injection E2 as <-. apply bv_eq. rewrite <- D1, <- D2. reflexivity.
Qed.

 
Lemma load_pure_rr : forall f s e fd len acc r bs s' e',
  GzLdModelU.load_pure f s e fd len acc = (r, bs, s', e') -> GzReadF2Keep.rr s s' fd.
Proof.
  induction f as [|f IH]; intros s e fd len acc r bs s' e' H.
  - cbn in H. injection H as _ _ <- _. apply GzReadF2Keep.rr_refl.
  - cbn [GzLdModelU.load_pure] in H. cbv zeta in H.
    destruct (SysState.sys_read s e fd (Z.min (len - Z.of_nat (length acc)) GzReadM.GZ_LOAD_MAX) false)
      as [[[r1 e1] bs1] s1] eqn:SR.
    pose proof (GzReadF2Keep.sys_read_rr _ _ _ _ _ _ _ _ SR) as RR1.
    destruct (r1 <=? 0); [injection H as _ _ <- _; exact RR1|].
    destruct (Z.of_nat (length acc) + r1 <? len).
    + exact (GzReadF2Keep.rr_trans _ _ _ _ RR1 (IH _ _ _ _ _ _ _ _ _ H)).
    + injection H as _ _ <- _. exact RR1.
Qed.

 
Lemma in_heap_app : forall L g (LB LBs : list block),
  GzStateP.gz_in_heap L g LBs -> GzStateP.gz_in_heap L g (LB ++ LBs).
Proof.
  intros L g LB LBs (ND & IN & ID). split; [exact ND|]. split; [| exact ID].
  intros b Hb. destruct (IN b Hb) as (k & Lk & Ik). exists k. split; [exact Lk | apply in_or_app; right; exact Ik].
Qed.

 
Lemma rhinv_xend_xfer : forall g i, GzReadM.gz_rhinv g -> gz_have g = 0 ->
  GzReadM.gz_rhinv (GzLdXRepU.xend i (GzReadM.gz_set_xfer (gz_have g) 0 (gz_pos g) (gz_skip g) g)).
Proof.
  intros g i R H0.
  destruct R as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19).
  unfold GzReadM.gz_rhinv.
  destruct i as [|[|i]]; cbn [GzLdXRepU.xend];
    (split; [exact R1|]); (split; [exact R2|]); (split; [exact R3|]); (split; [exact R4|]);
    (split; [intros Hh; exfalso; change (0 < gz_have g) in Hh; lia|]);
    (split; [exact R6|]); (split; [exact R7|]); (split; [exact R8|]);
    (split; [first [left; reflexivity | right; reflexivity]|]);
    (split; [first [exact R10 | right; reflexivity]|]);
    (split; [exact R11|]); (split; [exact R12|]); (split; [exact R13|]); (split; [exact R14|]);
    (split; [exact R15|]); (split; [exact R16|]); (split; [exact R17|]); (split; [exact R18|]); exact R19.
Qed.

 
Lemma rhinv_set_ho : forall h n bo oo oo1, GzReadM.gz_rhinv h -> gz_out h = Some (bo, oo) ->
  length oo1 = length oo -> gz_next h = 0 -> 0 <= n <= 2 * gz_size h ->
  GzReadM.gz_rhinv (gz_set_have n (gz_set_out (Some (bo, oo1)) h)).
Proof.
  intros h n bo oo oo1 R Ho Hl Hn Hb.
  destruct R as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19).
  unfold GzReadM.gz_rhinv.
  split; [exact R1|]. split; [exact R2|].
  split.
  { destruct R3 as [(_ & _ & Hn0) | (Hs0 & bi & ii & bo' & oo' & Hi & Hli & Ho' & Hlo)].
    - rewrite Ho in Hn0. discriminate Hn0.
    - right. split; [exact Hs0|]. rewrite Ho in Ho'. injection Ho' as <- <-. exists bi, ii, bo, oo1.
      split; [exact Hi|]. split; [exact Hli|]. split; [reflexivity|]. rewrite Hl. exact Hlo. }
  split; [change (0 <= n); lia|].
  split; [intros _; change (0 <= gz_next h /\ gz_next h + n <= 2 * gz_size h); rewrite Hn; lia|].
  split; [exact R6|]. split; [exact R7|]. split; [exact R8|]. split; [exact R9|]. split; [exact R10|].
  split; [exact R11|]. split; [exact R12|]. split; [exact R13|]. split; [exact R14|]. split; [exact R15|].
  split; [exact R16|]. split; [exact R17|]. split; [exact R18|]. exact R19.
Qed.

Section GzLoadXhPf.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable D : Z.
  Hypothesis HD : 112 <= D.
   
  Hypothesis READ : TrampSysStmtSU.tramp_sys_readSU_stmt.
  Hypothesis STR : StrErrorStmtSU.strerrorSU_stmt.
   
  Hypothesis HC : GzCstoreP.GZ_RHEAP_CSTORE psegsUS SB RHEAP RATPS rclientS.
  Hypothesis HA : GzCstoreP.GZ_RAUXV_CSTORE psegsUS SB RHEAP rauxv_okS RATPS rclientS.
  Hypothesis HB : GzCstoreP.GZ_RCLIENT_BLK rclientS.
  Hypothesis HAB : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis HM : GzCallP.GZ_RCLIENT_MONO rclientS.
  Hypothesis HRX : GzCallP.GZ_RPRES_X psegsUS rpresS.
  Hypothesis HRB : GzCallP.GZ_RHEAP_BELOW RHEAP.
  Hypothesis HSF : GzCallP.GZ_SCHED_FRAME psegsUS sched_rep sched_fp.
  Hypothesis HSB : GzCallP.GZ_SCHED_BELOW sched_fp.
  Hypothesis HSD : GzCallP.GZ_SCHED_DSTATE sched_rep.
  Hypothesis HSAT : GzCallP.GZ_SCHED_APART_TSYS SB sched_fp RATPS.
  Hypothesis HTB : GzCallP.GZ_TSYS_BELOW SB RATPS.
  Hypothesis HAPX : GzCallP.GZ_HEAP_APART_XSYS SB RHEAP sched_fp RATPS.
  Hypothesis HTLSC : GzCallP.GZ_TLS_CLIENT SB sched_fp RATPS rclientS.
  Hypothesis HPOS : GzCallP.GZ_RHEAP_POS RHEAP.
  Hypothesis HDISJ : GzCallP.GZ_RHEAP_DISJ RHEAP.
  Hypothesis HRTLS : GzDpostSeqP.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis HTLSB : GzDpostSeqP.GZ_TLS_BELOW RATPS.
   
  Hypothesis GZ_ENN : GZ_ERRNO_NONNULL_lawSU.GZ_ERRNO_NONNULL RATPS.
  

  Variable str_out : Z -> Z -> Prop.
  Hypothesis GZ_SOR : GZ_STR_OUT_RO_lawSU.GZ_STR_OUT_RO str_out.
  Hypothesis HBIN : GzCallP.BMAP_IN bmapS.
  Hypothesis HNRO : GzRheapRoP.GZ_RHEAP_NOT_RO psegsUS RHEAP.
  Hypothesis HPRT : GzCallP.GZ_PRELRO_TSYS psegsUS SB RHEAP RATPS prelro0S.
  Hypothesis HRC : GzCallP.GZ_RPRES_CLIENT psegsUS rpresS rclientS.
  Hypothesis HRT : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis HRW : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis HBLK : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis HBKEEP : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis HNODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Variable GZERROR_STACK_SU : Z.
  Hypothesis HDE : 64 + GZERROR_STACK_SU <= D.
  Hypothesis HDE0 : 0 <= GZERROR_STACK_SU.
  Hypothesis GZERR : @GzOpenSU.gz_error_spec_sU_stmtD rc psegsUS SB RHEAP rpresS lbl_relS sched_rep sched_fp
                       rauxv_okS str_out RATPS prelro0S rclientS (addr! AddrUS.f_gz_error) bmapS gz_defrep gz_infrep
                       GZERROR_STACK_SU.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsUS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsUS gz_infrep.

  

  Lemma xh_mkeep : forall (st1 : PState) (LB LBL LBL1 : list block) (m1 : mem) (d d1 : DS) (g : gzst) e msg alloc,
    GzStateP.gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    lbl_relS (DState.d_blocks d) LBL -> lbl_relS (DState.d_blocks d1) LBL1 -> RHEAP st1 (LB ++ LBL1) m1 ->
    GzCallP.gz_ids_ok (DState.d_blocks d) (DState.d_alloc_n d) ->
    (forall b, alloc = Some b -> b = Z.to_N (DState.d_alloc_n d)) ->
    GzOpenS.gz_error_lookup_keep g d d1 -> GzCallP.gz_lkeep bmapS d d1 LBL LBL1 ->
    forall b0, In b0 (gz_blks g) -> In b0 (gz_blks (gz_error_m g e msg alloc)) ->
      bmapS (DState.d_blocks d1) LBL1 b0 = bmapS (DState.d_blocks d) LBL b0.
  Proof.
    intros st1 LB LBL LBL1 m1 d d1 g e msg alloc INH LR LR1 HR1 IDS AL HLK LK b0 Hb0 Hb1.
    destruct INH as (ND & IN & _). destruct (IN b0 Hb0) as (k & Lk & _).
    pose proof (HBLK _ _ _ _ LR Lk) as LU.
    assert (LT : Z.of_N b0 < DState.d_alloc_n d).
    { destruct IDS as (IDF & _). rewrite Forall_forall in IDF.
      exact (IDF (b0, (blk_id k, blk_size k)) (GzLiftSeqP.gzl_lookup_in b0 _ _ LU)). }
    pose proof (GzSkipEofU.eof_not_freed g e msg alloc (DState.d_alloc_n d) b0 ND Hb0 Hb1 AL LT) as NF.
    pose proof (HLK b0 _ LU NF) as LU1.
    pose proof (LK b0 _ k LU LU1 Lk) as Ik1.
    pose proof (HNODUP st1 (LB ++ LBL1) m1 HR1) as NDL. rewrite map_app in NDL.
    pose proof (NoDup_app_remove_l _ _ NDL) as ND1.
    rewrite (HBKEEP _ _ _ _ b0 k LR LR1 ND1 Lk (eq_trans LU1 (eq_sym LU)) Ik1). exact (eq_sym Lk).
  Qed.

  Lemma gz_load_xhave_KH_proofSU : GzLoadXhaveSUW.gz_load_xhave_KH_stmtSU RHEAP rpresS lbl_relS sched_rep sched_fp
                                     rauxv_okS RATPS prelro0S rclientS bmapS gz_defrep gz_infrep D.
  Proof.
    unfold GzLoadXhaveSUW.gz_load_xhave_KH_stmtSU, GzReadPW2.rdo_contractBKDH.
    intros p g A1 A2 A3 bo oo Hout HA2 HA3 d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6
      a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo B Hargs Hpre Hrep Hheap Hhpre Hdpre Hxpre HW HWc.
    destruct Hargs as (HA0 & -> & -> & ->).
    pose proof Hpre as HCPRE.
    destruct Hpre as (Hdp & Hxp).
    destruct Hdp as (HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK).
    destruct HSYSP as (HSYS & HSTK & HLOD & HMI & HSAP & HTP).
    destruct Hxp as (HTPE & HSP16 & HRA2 & HFRM & HB47 & HPRL & HLOC & HSCHB & HAN0 & HANT & HCFG & HIDS).
    pose proof Hrep as HREP0.
    unfold GzReadP.rep in Hrep.
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 & HP).
    destruct Hhpre as (HPTR & HRH & HCOPY & HHV0 & HWQ & HUI & HAV0 & HMSG & HRDWB & HLOW & HSUM).
    destruct Hxpre as ((k & Hk & HAk & HNX8 & HBTLS) & HEA4 & HHVTLS).
    set (len := 2 * gz_size g) in *.
     
    pose proof HP as (Hs & Hc & L1 & L2 & L3 & L4 & Hr & Hrest & Hb & Hm & Hap).
    pose proof Hr as Hr0. unfold gz_ranges in Hr0.
    destruct Hr0 as (RH & RPOS & RMODE & RFD & RSZ & RWANT & RDIR & RJUNK & RHOW & RAG & RST & REOF & RPAST & RLV
                     & RSTR & RRS & RFN & RSK & RERR & RAV & RAO & RBY & RPB).
    unfold gz_u32, gz_s32 in RFD, RSZ, RAV.
    assert (BU : gz_bufs g = true).
    { destruct (gz_bufs g) eqn:E; [reflexivity|]. destruct (Hb eq_refl) as [_ Hn]. rewrite Hout in Hn. discriminate Hn. }
    pose proof Hrest as (Hpb & Hpc & Hmsg & Hbuf & Hst).
    destruct (Hbuf BU) as [Hi Ho].
    pose proof Ho as Ho0. unfold buf_ok in Ho0. rewrite Hout in Ho0.
    destruct Ho0 as ((k' & Hk' & HAk' & Hnk) & Hlh & Hh & j1 & j2 & COUT).
    rewrite Hk in Hk'. injection Hk' as <-.
    pose proof HRH as (_ & _ & RSC & _).
    assert (OLS : Z.of_nat (length oo) = 2 * gz_size g /\ 0 < gz_size g).
    { destruct RSC as [(_ & _ & Hn) | (Hs0 & bi & ii & bo' & oo' & _ & _ & Ho' & Hlo)].
      - rewrite Hout in Hn. discriminate Hn.
      - rewrite Hout in Ho'. injection Ho' as <- <-. exact (conj Hlo Hs0). }
    destruct OLS as (OL & SZ0).
    pose proof HRH as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SZM & _).
     
    assert (EBl : forall b0, In b0 (gz_owned g) -> In b0 (gz_blks g)).
    { intros b0 H0. change (gz_blks g) with (gz_self g :: gz_owned g). right. exact H0. }
    destruct Hs as (ks & Hks & HAs & Hns).
    pose proof Hheap as (HND0 & HH2 & HH3).
    destruct (HH2 (gz_self g) ltac:(change (gz_blks g) with (gz_self g :: gz_owned g); left; reflexivity))
      as (ks' & Hks' & KSIN). rewrite Hks in Hks'. injection Hks' as <-.
    destruct (HH2 bo (EBl bo (in_owned_out g bo oo Hout))) as (k2 & Hk2 & KIN). rewrite Hk in Hk2. injection Hk2 as <-.
    pose proof (HRB st (LB ++ LBL) m ks HR KSIN) as (KS0 & KS1 & KS2).
    pose proof (HRB st (LB ++ LBL) m k HR KIN) as (K0 & K1 & K2).
    pose proof (HPOS st (LB ++ LBL) m k HR KIN) as KPOS.
     
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR. cbn [Z.of_N] in SPR.
    pose proof (bv_unsigned_in_range _ tp) as TPR. unfold bv_modulus in TPR. cbn [Z.of_N] in TPR.
    pose proof (bv_unsigned_in_range _ A2) as A2R. unfold bv_modulus in A2R. cbn [Z.of_N] in A2R.
    pose proof (HPOS st (LB ++ LBL) m ks HR KSIN) as KSPOS.
    assert (G_p : 0 < p) by lia.
    assert (G_plo : p + 248 <= lo) by lia.
    assert (G_lo : lo <= (bv_unsigned sp - 64) - 48) by lia.
    assert (G_sp : (bv_unsigned sp - 64) + 64 < 2 ^ 64) by lia.
    assert (G_len : 0 <= len < 2 ^ 32) by (unfold len; lia).
    assert (HA2' : bv_unsigned A2 mod 4294967296 = len) by (rewrite HA2; unfold len; apply Z.mod_small; lia).
    assert (G_b : 0 < blk_addr k) by lia.
    assert (G_bl : blk_addr k + len < 2 ^ 64) by (unfold len; lia).
    assert (G_hv : 0 <= p) by lia.
    assert (G_hv64 : p + 4 < 2 ^ 64) by lia.
     
    assert (SELFIN : In (gz_self g) (gz_blks g)) by (change (gz_blks g) with (gz_self g :: gz_owned g); left; reflexivity).
    assert (BOIN : In bo (gz_blks g)) by exact (EBl bo (in_owned_out g bo oo Hout)).
    assert (BONS : bo <> gz_self g).
    { intros E. pose proof HND0 as N0. change (gz_blks g) with (gz_self g :: gz_owned g) in N0.
      apply (list_relations.list.NoDup_cons_1_1 _ _ N0). rewrite <- E. apply list_elem_of_In.
      exact (in_owned_out g bo oo Hout). }
    assert (KDS : blk_addr k + blk_size k <= blk_addr ks \/ blk_addr ks + blk_size ks <= blk_addr k).
    { apply (HDISJ st (LB ++ LBL) m k ks HR KIN KSIN). intros Eid. apply BONS.
      exact (HH3 bo (gz_self g) k ks BOIN SELFIN Hk Hks Eid). }
    assert (INFP : forall a, blk_addr k <= a < blk_addr k + blk_size k ->
                   GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g a).
    { intros a Ha. right. exists bo, k. split; [exact BOIN|]. split; [exact BONS|]. split; [exact Hk | exact Ha]. }
    assert (HXK : forall kk a, In kk (LB ++ LBL) -> blk_addr kk <= a < blk_addr kk + blk_size kk ->
                  ~ GzCallP.gz_xsys SB sched_fp tp a).
    { intros kk a Hkk Ha. rewrite HTPE. apply (HAPX st (LB ++ LBL) m a HR). exists kk. split; [exact Hkk | exact Ha]. }
    assert (PTSE : TrampSysStmt.PLAN_TAB SB < TrampSysStmt.SYS_END SB)
      by (unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia).
    pose proof HERRP as HE. unfold TrampSysStmt.errno_pre in HE. destruct HE as (HE1 & HE2 & HE3).
    

    assert (BK0 : 0 < blk_size k) by (clear - Hnk OL SZ0; lia).
    assert (BK1 : blk_addr k <= blk_addr k) by lia.
    assert (BK3 : blk_addr k + len <= blk_addr k + blk_size k) by (clear - Hnk OL; unfold len; lia).
    assert (BS0 : 0 < blk_size ks) by (clear - Hns; lia).
    assert (BS1 : blk_addr ks <= p) by (clear - HAs; lia).
    assert (BS3 : p + 248 <= blk_addr ks + blk_size ks) by (clear - HAs Hns; lia).
    assert (L0 : 0 <= len) by (clear - G_len; lia).
    assert (A_hp : GzLdLoopU.apartL p (p + 4) (p + 4) (p + 248)) by (unfold GzLdLoopU.apartL; left; lia).
    assert (A_hu : GzLdLoopU.apartL p (p + 4) (blk_addr k) (blk_addr k + len)).
    { unfold GzLdLoopU.apartL. clear - KDS BS1 BS3 BK3 L0. destruct KDS; lia. }
    assert (A_he : GzLdLoopU.apartL p (p + 4) (bv_unsigned tp + -164) (bv_unsigned tp + -164 + 4)).
    { apply (apart_sub_block (blk_addr ks) (blk_size ks)); [exact BS0 | exact BS1 | clear; lia | clear - BS3; lia |
        clear; lia |].
      intros a Ha He. apply (HXK ks a KSIN Ha). right; left. clear - He; lia. }
    assert (A_hr : GzLdLoopU.apartL p (p + 4) ((bv_unsigned sp - 64) - 48) ((bv_unsigned sp - 64) + 64)).
    { unfold GzLdLoopU.apartL. left. clear - G_plo G_lo. lia. }
    assert (A_hs : GzLdLoopU.apartL p (p + 4) (TrampSysStmt.PLAN_TAB SB) (TrampSysStmt.SYS_END SB)).
    { apply (apart_sub_block (blk_addr ks) (blk_size ks)); [exact BS0 | exact BS1 | clear; lia | clear - BS3; lia |
        exact PTSE |].
      intros a Ha Hs'. apply (HXK ks a KSIN Ha). left. exact Hs'. }
    assert (A_up : GzLdLoopU.apartL (blk_addr k) (blk_addr k + len) p (p + 248)).
    { unfold GzLdLoopU.apartL. clear - KDS BS1 BS3 BK3 L0. destruct KDS; lia. }
    assert (A_ue : GzLdLoopU.apartL (blk_addr k) (blk_addr k + len) (bv_unsigned tp + -164)
                     (bv_unsigned tp + -164 + 4)).
    { apply (apart_sub_block (blk_addr k) (blk_size k)); [exact BK0 | exact BK1 | exact L0 | exact BK3 | clear; lia |].
      intros a Ha He. apply (HXK k a KIN Ha). right; left. clear - He; lia. }
    assert (A_ur : GzLdLoopU.apartL (blk_addr k) (blk_addr k + len) lo ((bv_unsigned sp - 64) + 64)).
    { unfold GzLdLoopU.apartL. left. clear - BK3 K2 HATOP. lia. }
    assert (A_us : GzLdLoopU.apartL (blk_addr k) (blk_addr k + len) (TrampSysStmt.PLAN_TAB SB)
                     (TrampSysStmt.SYS_END SB)).
    { apply (apart_sub_block (blk_addr k) (blk_size k)); [exact BK0 | exact BK1 | exact L0 | exact BK3 | exact PTSE |].
      intros a Ha Hs'. apply (HXK k a KIN Ha). left. exact Hs'. }
    assert (A_ep : GzLdLoopU.apartL (bv_unsigned tp + -164) (bv_unsigned tp + -164 + 4) p (p + 248)).
    { apply apartL_sym. apply (apart_sub_block (blk_addr ks) (blk_size ks)); [exact BS0 | exact BS1 | clear; lia |
        exact BS3 | clear; lia |].
      intros a Ha He. apply (HXK ks a KSIN Ha). right; left. clear - He; lia. }
    assert (A_er : GzLdLoopU.apartL (bv_unsigned tp + -164) (bv_unsigned tp + -164 + 4) lo ((bv_unsigned sp - 64) + 64)).
    { unfold GzLdLoopU.apartL. left.
      pose proof (HTB (bv_unsigned tp + -164 + 3) ltac:(rewrite <- HTPE; right; clear; lia)) as T3.
      clear - T3 HATOP. lia. }
    assert (A_es : GzLdLoopU.apartL (bv_unsigned tp + -164) (bv_unsigned tp + -164 + 4) (TrampSysStmt.PLAN_TAB SB)
                     (TrampSysStmt.SYS_END SB)).
    { unfold GzLdLoopU.apartL. clear - HE3. lia. }
    assert (A_ps : GzLdLoopU.apartL p (p + 248) (TrampSysStmt.PLAN_TAB SB) (TrampSysStmt.SYS_END SB)).
    { apply (apart_sub_block (blk_addr ks) (blk_size ks)); [exact BS0 | exact BS1 | clear; lia | exact BS3 | exact PTSE |].
      intros a Ha Hs'. apply (HXK ks a KSIN Ha). left. exact Hs'. }
    assert (A_rs : GzLdLoopU.apartL (TrampSysStmt.PLAN_TAB SB) (TrampSysStmt.SYS_END SB) lo ((bv_unsigned sp - 64) + 64)).
    { unfold GzLdLoopU.apartL. left.
      pose proof (HTB (TrampSysStmt.SYS_END SB - 1) ltac:(rewrite <- HTPE; left; clear - PTSE; lia)) as T4.
      clear - T4 HATOP PTSE. lia. }
     
    assert (SPC : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp - 64)
      by (rewrite unsigned_lit by (clear - SPR HLOD HD K0 K1 K2 HATOP; lia); lia).
    set (lo0 := fst (gz_out_live g)) in *. set (hi0 := snd (gz_out_live g)) in *.
    set (E := j1 ++ zbytes (gz_slice oo lo0 hi0) ++ j2).
    pose proof COUT as [[COW _] _]. cbn [cells_wf cell_wf] in COW. destruct COW as (CW1 & CW2 & CW3 & _).
    assert (EL : length E = length oo).
    { unfold E. rewrite !length_app, CW1, CW2, CW3. clear - Hlh Hh. lia. }
    assert (BUF0 : rw_cells psegsUS m (blk_addr k) [CB (Z.to_nat len) E]).
    { rewrite HAk'. replace (Z.to_nat len) with (length oo) by (clear - OL; unfold len; lia).
      apply (GzLdLoopU.rw_cells_rebytesL m oa _ _ COUT).
      - cbn [cells_wf cell_wf]. split; [exact EL | exact I].
      - cbn [cells_bytes cbytes]. unfold E. rewrite ?app_nil_r, <- ?app_assoc. reflexivity. }
    rewrite GzLdXPreU.gz_cells_split in Hc.
    change (c4 (gz_have g) :: GzLdXPreU.gz_cells_t g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)
      with ([c4 (gz_have g)] ++ GzLdXPreU.gz_cells_t g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) in Hc.
    destruct (GzLdLoopU.rw_cells_split2L m p _ _ Hc) as [HHV HCT].
    cbn [cells_size csize c4] in HCT. cbn [c4] in HHV.
     
    assert (HX2 : A2 = Mem.sx32 A2).
    { apply bv_eq. unfold Mem.sx32.
      assert (SW : bv_swrap 32 (bv_unsigned A2) = bv_unsigned A2).
      { rewrite HA2. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N].
        change (2 ^ 32) with 4294967296. change (2 ^ (32 - 1)) with 2147483648.
        clear - SZM SZ0. Z.div_mod_to_equations. lia. }
      rewrite SW. rewrite unsigned_lit by (clear - A2R; lia). reflexivity. }
    assert (G_fd : - 2 ^ 31 <= gz_fd g < 2 ^ 31) by exact RFD.
    assert (E0 : 0 < bv_unsigned tp + -164).
    { pose proof GZ_ENN as EN. unfold GZ_ERRNO_NONNULL_lawSU.GZ_ERRNO_NONNULL in EN. rewrite <- HTPE in EN. clear - EN; lia. }
    pose proof HSYS as (_ & _ & _ & _ & _ & WF).
    destruct HPTR as (_ & P8).
    assert (HHV4 : p mod 4 = 0) by (clear - P8; Z.div_mod_to_equations; lia).
    destruct HLOC as (H48 & L & c & HL48 & HLc & HROM).
    destruct (GzLdModelU.load_pure (S (Z.to_nat len)) (DslZlibS.zt_sys (DState.d_t d)) 0 (gz_fd g) len [])
      as [[[r bytes] s'] e'] eqn:LP.
    assert (DEC : (0 <= r \/ (e' = 11 /\ bytes <> [])) \/ ~ (0 <= r \/ (e' = 11 /\ bytes <> []))).
    { destruct (Z_le_gt_dec 0 r) as [Rr|Rr]; [left; left; exact Rr|].
      destruct (Z.eq_dec e' 11) as [Re|Re].
      - destruct bytes as [|b0 bs0].
        + right. intros [H|[_ H]]; [clear - H Rr; lia | apply H; reflexivity].
        + left. right. split; [exact Re | discriminate].
      - right. intros [H|[H _]]; [clear - H Rr; lia | exact (Re H)]. }
     
    assert (EA0 : a0 = Z_to_bv 64 p).
    { apply bv_eq. rewrite unsigned_lit by (clear - G_p G_plo G_lo SPR; lia). exact HA0. }
    assert (EA1 : A1 = Z_to_bv 64 (blk_addr k)).
    { apply bv_eq. pose proof (bv_unsigned_in_range _ A1) as R1. unfold bv_modulus in R1. cbn [Z.of_N] in R1.
      rewrite unsigned_lit by (clear - R1 HAk; lia). exact HAk. }
    assert (EA3 : A3 = Z_to_bv 64 p).
    { apply bv_eq. rewrite unsigned_lit by (clear - G_p G_plo G_lo SPR; lia). exact HA3. }
    pose proof (GzLdXLoopU.gz_load_machine READ F fc (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp A2 s6 s7 s8 s9 s10 s11
      p p (blk_addr k) len lo (gz_set_again 0 g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
      ra s0 s1 s2 s3 s4 s5 E
      G_fd G_p G_plo ltac:(rewrite SPC; exact G_lo) ltac:(rewrite SPC; exact G_sp) HTP G_len HA2' HX2 G_b G_bl G_hv
      G_hv64 A_hp A_hu A_he ltac:(rewrite SPC; exact A_hr) A_hs A_up A_ue ltac:(rewrite SPC; exact A_ur) A_us A_ep
      ltac:(rewrite SPC; exact A_er) A_es A_ps ltac:(rewrite SPC; exact A_rs) STR) as MACH0.
    pose proof (MACH0 (fun _ => True) m sp g t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d))) _ L
                  (DslZlibS.zt_sys (DState.d_t d)) eq_refl ltac:(rewrite SPC; clear - SPR; lia) eq_refl HSTK HMI P8 HCT
                  E0 HEA4 HE1 HHV4 HHV HSYS WF BUF0) as MACHT.
    match type of MACHT with ?K -> _ => assert (KEEPL : K) end.
    {
     
    intros m' MU WM.
    pose proof HTLSB as TB. unfold GzDpostSeqP.GZ_TLS_BELOW in TB. rewrite <- HTPE in TB.
    assert (OUT : forall q : nat, (q < 8)%nat ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside
                (GzLdXLoopU.WENTRY (Z_to_bv 64 (bv_unsigned sp + -64)) tp p p ++
                             GzLdXLoopU.WALL (Z_to_bv 64 (bv_unsigned sp + -64)) tp p p (blk_addr k) len)
                (bv_unsigned tp - 48 + Z.of_nat q)).
    { intros q Hq.
      assert (Ia : bv_unsigned tp - 48 <= bv_unsigned tp - 48 + Z.of_nat q < bv_unsigned tp - 40)
        by (clear - Hq; lia).
      assert (NKS : ~ (blk_addr ks <= bv_unsigned tp - 48 + Z.of_nat q < blk_addr ks + blk_size ks)).
      { intros Hq1. apply (HRTLS st (LB ++ LBL) m (bv_unsigned tp - 48 + Z.of_nat q) HR);
          [exists ks; split; [exact KSIN | exact Hq1] | rewrite <- HTPE; exact Ia]. }
      assert (NK : ~ (blk_addr k <= bv_unsigned tp - 48 + Z.of_nat q < blk_addr k + blk_size k)).
      { intros Hq1. apply (HRTLS st (LB ++ LBL) m (bv_unsigned tp - 48 + Z.of_nat q) HR);
          [exists k; split; [exact KIN | exact Hq1] | rewrite <- HTPE; exact Ia]. }
      assert (NS : ~ (TrampSysStmt.PLAN_TAB SB <= bv_unsigned tp - 48 + Z.of_nat q < TrampSysStmt.SYS_END SB)).
      { intros Hq3. destruct (HTLSC (LB ++ LBL) (bv_unsigned sp) (Z.of_nat q) ltac:(clear - Hq; lia)) as (_ & HNX).
        apply HNX. left. rewrite <- HTPE. exact Hq3. }
      unfold GzLdXLoopU.WENTRY, GzLdXLoopU.WALL. cbn [app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. rewrite SPC.
      clear - Ia TB HATOP G_lo NKS NK NS BS1 BS3 BK1 BK3 L0.
      repeat split; lia. }
    split.
    - apply (GzDpostSeqP.gzpn_ro_cells_agree psegsUS m m' _ _ HL48). cbn [cells_size csize]. intros q Hq.
      apply MU. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa.
      rewrite unsigned_lit by (clear - H48 TPR Hq; lia). exact (OUT q Hq).
    - pose proof HLc as [HLcw (HLca & HLcb & _)].
      rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_bytes_length _ HLcw) in HLcb.
      cbn [cells_size csize] in HLcb.
      destruct (GzDpostSeqP.gzpn_ro_c8_rom psegsUS m' (bv_unsigned L + 40) HLca ltac:(clear - HLcb; lia) HROM)
        as (c' & HC').
      exists c'. exact HC'. }
    clear MACHT.
     
    assert (RDG : gz_rd g = true) by (unfold gz_rd; rewrite (proj1 HRH); apply Z.eqb_refl).
    assert (NL : gz_next_live g = false) by (unfold gz_next_live; rewrite RDG, HHV0; reflexivity).
    assert (NXE : Z_to_bv 64 nx = Z_to_bv 64 oa).
    { pose proof HCT as HCT2. unfold GzLdXPreU.gz_cells_t in HCT2. rewrite NL in HCT2. cbv iota in HCT2.
      match type of HCT2 with rw_cells _ _ _ (?c1 :: ?c2 :: ?rest) =>
        change (c1 :: c2 :: rest) with ([c1] ++ [c2] ++ rest) in HCT2 end.
      destruct (GzLdLoopU.rw_cells_split2L m (p + 4) _ _ HCT2) as [_ HCT3].
      destruct (GzLdLoopU.rw_cells_split2L m _ _ _ HCT3) as [HNX0 _].
      assert (A8 : p + 4 + Z.of_nat (cells_size [CB 4 pad1]) = p + 8) by (cbn; lia).
      rewrite A8 in HNX0. unfold c8 in HNX0.
      pose proof (c8_same m (p + 8) _ _ HNX0 HNX8) as E8. unfold GzReadP.wz in E8.
      rewrite E8, <- HAk'. reflexivity. }
    pose proof (GzLdBytesU.load_pure_bytes_wf (S (Z.to_nat len)) (DslZlibS.zt_sys (DState.d_t d)) 0 (gz_fd g) len WF)
      as BWF.
    rewrite LP in BWF. cbv beta iota zeta in BWF.
    pose proof (load_pure_rr _ _ _ _ _ _ _ _ _ _ LP) as RR.
    set (gx := GzReadM.gz_set_xfer (gz_have g) 0 (gz_pos g) (gz_skip g) g) in *.
    destruct DEC as [HOK|HNOK].
    -  
      match goal with |- implM _ _ _ ?Q ?MS => pose proof (GzLdZlU.gz_load_ok_zl gx len d st Q MS) as ZL end.
      change (gz_fd gx) with (gz_fd g) in ZL. rewrite LP in ZL. cbv beta iota zeta in ZL. apply (ZL HOK). clear ZL.
      match goal with |- evt _ ?Q _ => set (QQ := Q) end.
      rewrite EA0, EA3, EA1.
      change (GzReadP.wz (addr! AddrUS.f_gz_load)) with (Z_to_bv 64 (addr! AddrUS.f_gz_load)).
      pose proof (MACH0 QQ m sp g t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d))) _ L
                    (DslZlibS.zt_sys (DState.d_t d)) eq_refl ltac:(rewrite SPC; clear - SPR; lia) eq_refl HSTK HMI P8 HCT
                    E0 HEA4 HE1 HHV4 HHV HSYS WF BUF0 KEEPL) as MACH.
      change (gz_fd (gz_set_again 0 g)) with (gz_fd g) in MACH. rewrite LP in MACH.
      cbv beta iota zeta in MACH. apply MACH; clear MACH.
      2: { intros m' t0' t1' t2' a2v a3' a4' a5' a6' a7' t3' t4' t5' t6' Hneg Hn11. exfalso.
           destruct HOK as [H|H]; [clear - H Hneg; lia | exact (Hn11 H)]. }
       
      intros m' t7 t8 t9 x1 x2 x3 x8 x9 x10 x11 t10 t11 t12 t13 HOK' MU WM INV.
      destruct INV as (SC' & WF' & EC' & ER' & STK' & MI' & PC' & HVC' & LEN' & BY' & REST' & (j1' & FRM')).
      rewrite SPC in STK', FRM'.
      assert (STKR : stk psegsUS m' lo (bv_unsigned sp)).
      { pose proof (Frame.stk_release psegsUS m' lo _ _ STK' FRM' ltac:(clear - G_lo; lia)) as S1.
        cbn [cells_size csize] in S1. replace (bv_unsigned sp - 64 + Z.of_nat (8 + 8 + 8 + 8 + 8 + 8 + 8 + 8))
          with (bv_unsigned sp) in S1 by (clear; lia). exact S1. }
      assert (SPE : Z_to_bv 64 (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) + 64) = sp).
      { rewrite SPC. replace (bv_unsigned sp - 64 + 64) with (bv_unsigned sp) by (clear; lia).
        apply bv_eq. rewrite unsigned_lit by (clear - SPR; lia). reflexivity. }
      rewrite SPE. unfold QQ. cbv beta iota.
      exists t7, t8, t9, x1, x2, x3, x8, x9, x10, x11, t10, t11, t12, t13, F, fc, m', LBL.
      split; [reflexivity|].
       
      split.
      { apply (GzLdCallPostU.call_post_stores RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
                 HC HA HB HAB HM HRX HRB HSF HSB HSD HSAT HTB D GzReadP.GZAVAIL_TICKS_S m st d LB LBL ra sp tp fc lo B
                 _ m' s' e' ltac:(clear - HD; lia) HCPRE WM MI' STKR SC' EC').
        intros x NC. apply MU. unfold GzLdCallPostU.chg in NC.
        unfold GzLdXLoopU.WENTRY, GzLdXLoopU.WALL.
        cbn [app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. rewrite SPC.
        set (a := bv_unsigned x) in *.
        repeat split; intros Hq4.
        all: first
          [   apply NC; left; clear - HD Hq4; lia
          |  
            apply NC; right; left; unfold GzCallP.gz_tsys; first [left; exact Hq4 | right; exact Hq4]
          |  
            apply NC; right; right; split; [left; left; clear - Hq4; lia|];
            split; [right; exists ks; split; [exact KSIN | clear - Hq4 BS1 BS3; lia]|];
            split; [apply (HXK ks a KSIN); clear - Hq4 BS1 BS3; lia | clear - Hq4 KS2 BS3 HATOP HLOD HSPB HD; lia]
          |  
            apply NC; right; right; split; [left; exact (INFP a ltac:(clear - Hq4 BK1 BK3; lia))|];
            split; [right; exists k; split; [exact KIN | clear - Hq4 BK1 BK3; lia]|];
            split; [apply (HXK k a KIN); clear - Hq4 BK1 BK3; lia | clear - Hq4 BK3 K2 HATOP HLOD HSPB HD; lia] ]. }
       
      pose proof (ZliftSKitP.zexit_fields (ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) s' e' [])
                    d) as (ZS & ZE & _ & ZB & _).
      rewrite ZB.
      assert (EXH : exists i,
                 (if r <? 0 then gz_set_again 1 (gz_set_again 0 gx) else if r =? 0 then gz_set_eof 1 (gz_set_again 0 gx)
                  else gz_set_again 0 gx) = GzLdXRepU.xend i gx
                 /\ (if r <? 0 then gz_set_again 1 (gz_set_again 0 g) else if r =? 0 then gz_set_eof 1 (gz_set_again 0 g)
                     else gz_set_again 0 g) = GzLdXRepU.xend i g).
      { destruct (r <? 0); [exists 1%nat; split; reflexivity|].
        destruct (r =? 0); [exists 2%nat; split; reflexivity | exists 0%nat; split; reflexivity]. }
      destruct EXH as (i & EXG & EXM).
      rewrite EXG. rewrite EXM in PC'.
      assert (EFX : (if r =? 0 then (if gz_rd (gz_set_again 0 g) then ef else 1) else ef) = ef).
      { change (gz_rd (gz_set_again 0 g)) with (gz_rd g). rewrite RDG. destruct (r =? 0); reflexivity. }
      set (n := Z.of_nat (length bytes)) in *.
      set (g2 := gz_set_have n (gz_set_out (Some (bo, GzReadM.write_at oo 0 bytes)) (GzLdXRepU.xend i gx))).
      assert (FX : gz_strm g2 = gz_strm g /\ gz_in g2 = gz_in g /\ gz_err g2 = gz_err g /\ gz_msg g2 = gz_msg g
                   /\ gz_avail_in g2 = gz_avail_in g /\ gz_fd g2 = gz_fd g /\ gz_blks g2 = gz_blks g).
      { unfold g2, gx. destruct i as [|[|i]]; cbn [GzLdXRepU.xend];
          (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]);
          (split; [reflexivity|]); (split; [reflexivity|]);
          (erewrite GzLdXErrComU.gz_blks_set_ho; [reflexivity | exact Hout]). }
      destruct FX as (FS & FI & FE & FM & FA & FD & FB).
       
      split; [intros x0 e0 k0 _ _ Hk0; exact (HBIN _ _ _ _ Hk0)|].
       
      split; [unfold GzStateP.gz_in_heap; rewrite FB; exact Hheap|].
       
      split.
      { unfold GzReadPW2.rd_f2s, GzReadPW2.rd_f2. rewrite ZS, ZE. cbn [ZHooksS.gs_sys ZHooksS.gs_errno].
        destruct Hdpre as (F2 & _ & _). unfold GzReadPW2.rd_f2 in F2. destruct RR as (RS & RD).
        split; [| split; [exact WF' | clear - ER'; lia]].
        intros D'. rewrite RS. apply F2. intros X. apply D'. rewrite FD. exact (RD X). }
       
      split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]].
      + eapply (GzLdXRepU.gz_load_xhave_rep_post gz_defrep gz_infrep FDH FIH m m' (bmapS (DState.d_blocks d) LBL) p g i
                 bo oo bytes k pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 _ _ HP Hout Hk RDG HHV0).
        * intros _. exact NXE.
        * apply (GzLdCU.hv_cell_swrap m' p); [clear - LEN' G_len; unfold n in *; lia | exact HVC'].
        * exact PC'.
        * exact EFX.
        * clear - LEN' OL. unfold len in LEN'. lia.
        * exact BWF.
        * clear - HSUM HLOW HHV0 LEN' SZM. unfold GzBoundS.gz_sum, GzBoundS.gz_lowU, GZ_OFF_MAX, GzBoundS.GZ_BND,
            GzBoundS.GZ_STEP in *. unfold len in LEN'. lia.
        * clear - LEN' G_len. unfold len in *. lia.
        * exact HND0.
        *  
          intros b2 k2 B2IN Hne Hk2.
          destruct (HH2 b2 B2IN) as (k2' & Hk2' & K2IN). rewrite Hk2 in Hk2'. injection Hk2' as <-.
          pose proof (HRB st (LB ++ LBL) m k2 HR K2IN) as (K20 & K21 & K22).
          split; [exact K20|]. split; [clear - K22 HATOP HLOD SPR HD; lia|].
          apply (HDISJ st (LB ++ LBL) m k2 k HR K2IN KIN). intros Eid. apply Hne.
          exact (HH3 b2 bo k2 k B2IN BOIN Hk2 Hk Eid).
        * exact WM.
        *  
          intros a Ha GF NK1 NH NP1 NP2. apply MU.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa. rewrite unsigned_lit by exact Ha.
          assert (GB : GzCallP.gz_in_blks (LB ++ LBL) a).
          { destruct GF as [GS | (b3 & k3 & B3 & _ & Hk3 & Ha3)].
            - exists ks. split; [exact KSIN | clear - GS BS1 BS3; lia].
            - destruct (HH2 b3 B3) as (k3' & Hk3' & K3IN). rewrite Hk3 in Hk3'. injection Hk3' as <-.
              exists k3. split; [exact K3IN | exact Ha3]. }
          assert (GA : a < ATOP).
          { destruct GB as (k4 & K4IN & Ha4). pose proof (HRB st (LB ++ LBL) m k4 HR K4IN) as (_ & _ & K42).
            clear - Ha4 K42; lia. }
          assert (GX : ~ GzCallP.gz_xsys SB sched_fp tp a).
          { destruct GB as (k4 & K4IN & Ha4). exact (HXK k4 a K4IN Ha4). }
          unfold GzLdXLoopU.WENTRY, GzLdXLoopU.WALL.
          cbn [app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. rewrite SPC.
          repeat split.
          -- intros Hq5. clear - Hq5 GA HATOP G_lo; lia.
          -- exact NP1.
          -- intros Hq5. apply GX. right; left. exact Hq5.
          -- exact NH.
          -- intros Hq5. clear - Hq5 GA HATOP G_lo; lia.
          -- intros Hq5. apply GX. left. exact Hq5.
          -- intros Hq5. apply NK1. clear - Hq5 OL. unfold len in Hq5. lia.
          -- intros Hq5. apply GX. right; left. exact Hq5.
          -- exact NH.
          -- exact NP2.
        *  
          apply (GzLdLoopU.rw_cells_join2L m' (blk_addr k) [_] [_] BY').
          cbn [cells_size csize]. rewrite Nat.add_0_r.
          replace (length oo - length bytes)%nat with (Z.to_nat (len - Z.of_nat (length bytes)))
            by (clear - LEN' OL; unfold len in *; lia).
          exact REST'.
      + apply (rhinv_set_ho (GzLdXRepU.xend i gx) n bo oo); [exact (rhinv_xend_xfer g i HRH HHV0) | | | |].
        * unfold gx. destruct i as [|[|i]]; exact Hout.
        * apply GzReadFacts.write_at_length.
        * unfold gx. destruct i as [|[|i]]; reflexivity.
        * assert (SZX : gz_size (GzLdXRepU.xend i gx) = gz_size g) by (unfold gx; destruct i as [|[|i]]; reflexivity).
          rewrite SZX. clear - LEN' G_len. unfold n, len in *. lia.
      + unfold GzReadRun.gz_wq. rewrite FS. exact HWQ.
      + unfold GzReadRun.gz_ui. rewrite FS. exact HUI.
      + rewrite FA. exact HAV0.
      + intros b0 _ _. reflexivity.
      + unfold GzReadRun.gz_msgok. rewrite FE, FM. exact HMSG.
      + unfold GzReadRun.gz_rdWB. rewrite FS, FI. exact HRDWB.
    -  
      match goal with |- implM _ ?C _ ?QP _ => set (CC := C); set (QPOST := QP) end.
      apply (implM_evt psegsUS CC st QPOST (fun ms1 => implM psegsUS CC st QPOST ms1)); [| intros ms1 H; exact H].
      rewrite EA0, EA3, EA1.
      change (GzReadP.wz (addr! AddrUS.f_gz_load)) with (Z_to_bv 64 (addr! AddrUS.f_gz_load)).
      pose proof (MACH0 (fun ms1 => implM psegsUS CC st QPOST ms1) m sp g t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6
                    (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d))) _ L (DslZlibS.zt_sys (DState.d_t d)) eq_refl
                    ltac:(rewrite SPC; clear - SPR; lia) eq_refl HSTK HMI P8 HCT E0 HEA4 HE1 HHV4 HHV HSYS WF BUF0 KEEPL)
        as MACH.
      change (gz_fd (gz_set_again 0 g)) with (gz_fd g) in MACH. rewrite LP in MACH.
      cbv beta iota zeta in MACH. apply MACH; clear MACH.
      +  
        intros m' t7 t8 t9 x1 x2 x3 x8 x9 x10 x11 t10 t11 t12 t13 HOK'. exfalso. exact (HNOK HOK').
      +  
        intros m' t0' t1' t2' a2v a3' a4' a5' a6' a7' t3' t4' t5' t6' Hneg Hn11 MU WM INV EL1 EL2 BYS.
        apply evt_done.
        destruct INV as (SC' & WF' & EC' & ER' & STK' & MI' & PC' & HVC' & LEN' & BY' & REST' & (j1' & FRM')).
        assert (STKR : stk psegsUS m' lo (bv_unsigned sp)).
        { rewrite SPC in STK', FRM'.
          pose proof (Frame.stk_release psegsUS m' lo _ _ STK' FRM' ltac:(clear - G_lo; lia)) as S1.
          cbn [cells_size csize] in S1. replace (bv_unsigned sp - 64 + Z.of_nat (8 + 8 + 8 + 8 + 8 + 8 + 8 + 8))
            with (bv_unsigned sp) in S1 by (clear; lia). exact S1. }
        assert (UCH : forall x : word,
                   ~ GzLdCallPostU.chg sched_fp rclientS D sp tp (LB ++ LBL)
                       (fun a => GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ GzReadP.no_buf a) B
                       (bv_unsigned x) -> m' x = m x).
        {  
          intros x NC. apply MU. unfold GzLdCallPostU.chg in NC.
          unfold GzLdXLoopU.WENTRY, GzLdXLoopU.WALL.
          cbn [app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. rewrite SPC.
          set (a := bv_unsigned x) in *.
          repeat split; intros Hq4.
          all: first
            [ apply NC; left; clear - HD Hq4; lia
            | apply NC; right; left; unfold GzCallP.gz_tsys; first [left; exact Hq4 | right; exact Hq4]
            | apply NC; right; right; split; [left; left; clear - Hq4; lia|];
              split; [right; exists ks; split; [exact KSIN | clear - Hq4 BS1 BS3; lia]|];
              split; [apply (HXK ks a KSIN); clear - Hq4 BS1 BS3; lia | clear - Hq4 KS2 BS3 HATOP HLOD HSPB HD; lia]
            | apply NC; right; right; split; [left; exact (INFP a ltac:(clear - Hq4 BK1 BK3; lia))|];
              split; [right; exists k; split; [exact KIN | clear - Hq4 BK1 BK3; lia]|];
              split; [apply (HXK k a KIN); clear - Hq4 BK1 BK3; lia | clear - Hq4 BK3 K2 HATOP HLOD HSPB HD; lia] ]. }
         
        pose proof (GzLdModelU.gz_load_m_pure StrError.strerror_m (@GzErrorS.gz_error_h) ZHooksD.G0 gx len
                      (ZHooksS.gs0 d)) as RUN0.
        cbn [ZHooksS.gs0 ZHooksS.gs_sys ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_log] in RUN0.
        change (gz_fd gx) with (gz_fd g) in RUN0. rewrite LP in RUN0. cbv zeta in RUN0.
        assert (BF : ((e' =? 11) && negb (length bytes =? 0)%nat) = false).
        { destruct (Z.eqb_spec e' 11) as [He|He]; [| reflexivity].
          destruct bytes as [|b0 bs0]; [reflexivity|]. exfalso. apply Hn11. split; [exact He | discriminate]. }
        replace (r <? 0) with true in RUN0 by (symmetry; apply Z.ltb_lt; exact Hneg).
        rewrite BF in RUN0.
        set (g1 := if e' =? 11 then gz_set_again 1 (gz_set_again 0 gx) else gz_set_again 0 gx) in *.
        set (gh' := ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d) s' e' []) in *.
        unfold ZIface.sbind in RUN0. cbv beta in RUN0.
        destruct (GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) g1 ZIface.Z_ERRNO (Some (StrError.strerror_m e')) gh')
          as [[g2 gh2]|x1 x2|x1|x1] eqn:RE.
        2-4: (unfold CC, ZHooksS.zliftS; apply ZcLift.implMD_get_l; cbv beta; rewrite RUN0; cbn [Prog.mbind];
              apply implM_unr).
        cbn [Prog.mbind fst snd] in RUN0. unfold ZIface.sret in RUN0.
         
        unfold CC.
        apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsUS _ ZHooksD.G0
                        (fun hk => GzReadM.gz_load_m StrError.strerror_m (@GzErrorS.gz_error_h) hk gx len) d
                        (-1, bytes, g2) gh2 st QPOST _ RUN0)).
        apply (ZliftSKitP.replayD_zexit raw_malloc raw_free psegsUS (rev (ZHooksS.gs_log gh2)) (-1, bytes, g2) gh' gh2 d
                 st QPOST _).
        set (d1 := ZliftSKitP.zexit gh' d).
        assert (GS1 : ZHooksS.gs0 d1 = gh') by (apply GzLdErrComU.gs0_zexit; reflexivity).
        pose (MERR := fun hk : ZHooksS.gzhooks ZHooksS.zgS =>
                      ZIface.sbind (GzErrorS.gz_error_h hk g1 ZIface.Z_ERRNO (Some (StrError.strerror_m e')))
                        (fun g3 => ZIface.sret (-1, bytes, g3))).
        assert (RUN2 : MERR (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d1) = Prog.MRet ((-1, bytes, g2), gh2)).
        { unfold MERR, ZIface.sbind. cbv beta. rewrite GS1, RE. reflexivity. }
        apply (proj1 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsUS _ ZHooksD.G0 MERR d1 (-1, bytes, g2) gh2 st
                        QPOST _ RUN2)).
        

        set (n := Z.of_nat (length bytes)) in *.
        set (X := Some (bo, GzReadM.write_at oo 0 bytes)).
        set (g1' := gz_set_have n (gz_set_out X g1)).
        pose proof (GzLdXErrComU.gz_error_h_set_ho ZHooksD.G0 n X g1 ZIface.Z_ERRNO (Some (StrError.strerror_m e')) gh')
          as RE'.
        rewrite RE in RE'. cbn [Prog.mbind fst snd] in RE'. fold g1' in RE'.
        destruct (GzLdXErrComU.err_h_fields _ _ _ _ _ _ _ RE) as (FS2 & FI2 & FA2 & FD2 & FH2 & FO2 & FN2 & FZ2).
        assert (EXE : exists i, g1 = GzLdXRepU.xend i gx
                   /\ (if e' =? 11 then gz_set_again 1 (gz_set_again 0 g) else gz_set_again 0 g) = GzLdXRepU.xend i g).
        { unfold g1. destruct (e' =? 11); [exists 1%nat | exists 0%nat]; split; reflexivity. }
        destruct EXE as (i & EXG & EXM).
        assert (G1F : gz_out g1 = Some (bo, oo) /\ gz_next g1 = 0 /\ gz_size g1 = gz_size g /\ gz_fd g1 = gz_fd g
                      /\ gz_strm g1 = gz_strm g /\ gz_in g1 = gz_in g /\ gz_avail_in g1 = gz_avail_in g
                      /\ gz_blks g1 = gz_blks g).
        { unfold g1, gx. destruct (e' =? 11); repeat split; first [exact Hout | reflexivity]. }
        destruct G1F as (G1O & G1N & G1Z & G1D & G1S & G1I & G1A & G1B).
        assert (BLK1 : gz_blks g1' = gz_blks g).
        { unfold g1', X. erewrite GzLdXErrComU.gz_blks_set_ho; [exact G1B | exact G1O]. }
        assert (INH1 : GzStateP.gz_in_heap (bmapS (DState.d_blocks d1) LBL) g1' (LB ++ LBL)).
        { change (DState.d_blocks d1) with (DState.d_blocks d).
          unfold GzStateP.gz_in_heap. rewrite BLK1. exact Hheap. }
        assert (E1L : (fun hk => GzErrorS.gz_error_h hk g1' ZIface.Z_ERRNO (Some (StrError.strerror_m e')))
                        (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d1)
                      = Prog.MRet (gz_set_have n (gz_set_out X g2), gh2)).
        { cbv beta. rewrite GS1. exact RE'. }
        eapply (ZliftThenP.zliftS_then raw_malloc raw_free psegsUS _ _ ZHooksD.G0 MERR
                  (fun hk => GzErrorS.gz_error_h hk g1' ZIface.Z_ERRNO (Some (StrError.strerror_m e')))
                  (fun r => Prog.MRet ((-1, bytes, gz_set_have (gz_have g1) (gz_set_out (gz_out g1) (fst r))), snd r))
                  (fun g3 => (-1, bytes, gz_set_have (gz_have g1) (gz_set_out (gz_out g1) g3))) d1 st _ QPOST _).
        *  
          unfold MERR, ZIface.sbind. cbv beta. rewrite GS1, RE, RE'. cbn [Prog.mbind fst snd]. unfold ZIface.sret.
          rewrite GzLdXErrComU.gz_set_ho_ho, <- FH2, <- FO2, GzLdXErrComU.gz_set_ho_self. reflexivity.
        * intros a3 g3. reflexivity.
        *  
          eapply GzLiftSeqP.gzl_implM_leaves;
            [| exact (GzLiftSeqP.gzl_lift_leaves raw_malloc raw_free gzst ZHooksD.G0 _ d1 _ _ E1L)].
          change (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                    (fun hk => GzErrorS.gz_error_h hk g1' ZIface.Z_ERRNO (Some (StrError.strerror_m e'))) d1)
            with (GzOpenS.gz_error_z g1' ZIface.Z_ERRNO (Some (StrError.strerror_m e')) d1).
          eapply (GZERR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m' st d1 LB LBL p g1'
                    ZIface.Z_ERRNO (Some (StrError.strerror_m e')) lo B).
          --   apply unsigned_lit. clear - G_p G_plo G_lo SPR. lia.
          -- exact (conj G_p P8).
          -- reflexivity.
          -- unfold gz_s32, ZIface.Z_ERRNO. lia.
          -- 

             apply (GzLdErrMsgU.strerror_msgD str_out GZ_SOR sched_fp rclientS (LB ++ LBL) _ tp _ p g1' m' e' _ MI' EL1 EL2 BYS).
             intros x GX. apply (HNRO st (LB ++ LBL) m x HR).
             destruct GX as [GX | [GX | (b & HBf & bq & kq & Hbq & Hkq & Haq)]].
             ++ exists ks. split; [exact KSIN | clear - GX BS1 BS3; lia].
             ++ exists ks. split; [exact KSIN | clear - GX BS1 BS3; lia].
             ++ destruct Hbq as [Ebq | []]. subst bq.
                unfold g1', X in HBf. rewrite GzLdXErrComU.gz_msg_freed_set_ho in HBf.
                change (DState.d_blocks d1) with (DState.d_blocks d) in Hkq.
                unfold g1 in HBf.
                destruct (e' =? 11);
                  (rewrite ?GzLdErrComU.gz_msg_freed_set_again in HBf;
                   destruct (GzLdErrComU.msg_freed_in g b HBf) as (sq0 & EMq);
                   pose proof (EBl b (in_owned_msg g b sq0 EMq)) as BINq;
                   destruct (HH2 b BINq) as (kq2 & Hkq2 & Kq2IN);
                   rewrite Hkq2 in Hkq; injection Hkq as <-;
                   exists kq2; split; [exact Kq2IN | exact Haq]).
          --  
             pose proof HRH as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HPOK).
             unfold g1', X. apply GzLdXErrComU.gz_path_ok_set_ho. unfold g1, gx.
             destruct (e' =? 11); repeat apply GzLdErrComU.gz_path_ok_set_again; exact HPOK.
          --  
             change (DState.d_blocks d1) with (DState.d_blocks d).
             unfold g1'. rewrite EXG. rewrite EXM in PC'.
             eapply (GzLdXRepU.gz_load_xhave_rep_post gz_defrep gz_infrep FDH FIH m m' (bmapS (DState.d_blocks d) LBL) p g
                       i bo oo bytes k pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 _ ef HP Hout Hk RDG HHV0).
             ++ intros _. exact NXE.
             ++ apply (GzLdCU.hv_cell_swrap m' p); [clear - LEN' G_len; unfold n in *; lia | exact HVC'].
             ++ exact PC'.
             ++ reflexivity.
             ++ clear - LEN' OL. unfold len in LEN'. lia.
             ++ exact BWF.
             ++ clear - HSUM HLOW HHV0 LEN' SZM. unfold GzBoundS.gz_sum, GzBoundS.gz_lowU, GZ_OFF_MAX, GzBoundS.GZ_BND,
                  GzBoundS.GZ_STEP in *. unfold len in LEN'. lia.
             ++ clear - LEN' G_len. unfold len in *. lia.
             ++ exact HND0.
             ++ intros b2 k2 B2IN Hne Hk2.
                destruct (HH2 b2 B2IN) as (k2' & Hk2' & K2IN). rewrite Hk2 in Hk2'. injection Hk2' as <-.
                pose proof (HRB st (LB ++ LBL) m k2 HR K2IN) as (K20 & K21 & K22).
                split; [exact K20|]. split; [clear - K22 HATOP HLOD SPR HD; lia|].
                apply (HDISJ st (LB ++ LBL) m k2 k HR K2IN KIN). intros Eid. apply Hne.
                exact (HH3 b2 bo k2 k B2IN BOIN Hk2 Hk Eid).
             ++ exact WM.
             ++ intros a Ha GF NK1 NH NP1 NP2. apply MU.
                unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa. rewrite unsigned_lit by exact Ha.
                assert (GB : GzCallP.gz_in_blks (LB ++ LBL) a).
                { destruct GF as [GS | (b3 & k3 & B3 & _ & Hk3 & Ha3)].
                  - exists ks. split; [exact KSIN | clear - GS BS1 BS3; lia].
                  - destruct (HH2 b3 B3) as (k3' & Hk3' & K3IN). rewrite Hk3 in Hk3'. injection Hk3' as <-.
                    exists k3. split; [exact K3IN | exact Ha3]. }
                assert (GA : a < ATOP).
                { destruct GB as (k4 & K4IN & Ha4). pose proof (HRB st (LB ++ LBL) m k4 HR K4IN) as (_ & _ & K42).
                  clear - Ha4 K42; lia. }
                assert (GX : ~ GzCallP.gz_xsys SB sched_fp tp a).
                { destruct GB as (k4 & K4IN & Ha4). exact (HXK k4 a K4IN Ha4). }
                unfold GzLdXLoopU.WENTRY, GzLdXLoopU.WALL.
                cbn [app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. rewrite SPC.
                repeat split.
                ** intros Hq5. clear - Hq5 GA HATOP G_lo; lia.
                ** exact NP1.
                ** intros Hq5. apply GX. right; left. exact Hq5.
                ** exact NH.
                ** intros Hq5. clear - Hq5 GA HATOP G_lo; lia.
                ** intros Hq5. apply GX. left. exact Hq5.
                ** intros Hq5. apply NK1. clear - Hq5 OL. unfold len in Hq5. lia.
                ** intros Hq5. apply GX. right; left. exact Hq5.
                ** exact NH.
                ** exact NP2.
             ++ apply (GzLdLoopU.rw_cells_join2L m' (blk_addr k) [_] [_] BY').
                cbn [cells_size csize]. rewrite Nat.add_0_r.
                replace (length oo - length bytes)%nat with (Z.to_nat (len - Z.of_nat (length bytes)))
                  by (clear - LEN' OL; unfold len in *; lia).
                exact REST'.
          --  
             change (DState.d_blocks d1) with (DState.d_blocks d).
             unfold GzStateP.gz_in_heap. rewrite BLK1.
             split; [exact HND0|]. split; [| exact HH3].
             intros b0 Hb0. destruct (HH2 b0 Hb0) as (k0 & Hk0 & _). exists k0. split; [exact Hk0|].
             exact (HBIN _ _ _ _ Hk0).
          --  
             unfold GzOpenS.cpre.
             apply (GzLdCallPostU.callee_pre_stores RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
                      HC HA HB HAB HM HRX HRB HSF HSB HSD HSAT HTB HTLSB HTLSC D GzReadP.GZAVAIL_TICKS_S GZERROR_STACK_SU
                      GzOpenS.GZERROR_TICKS m st d LB LBL ra (Z_to_bv 64 (addr! (AddrUS.f_gz_load + 0x100))) sp (Z_to_bv 64 (bv_unsigned sp + -64)) tp
                      fc lo B (fun a => GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ GzReadP.no_buf a) m' s' e'
                      ltac:(clear - HD; lia) HDE0 ltac:(rewrite SPC; clear - HDE; lia) ltac:(rewrite SPC; clear; lia)
                      ltac:(rewrite SPC, Zminus_mod, HSP16; reflexivity) ltac:(rewrite unsigned_lit by lia; reflexivity)
                      ltac:(unfold GzOpenS.GZERROR_TICKS, GzReadP.GZAVAIL_TICKS_S; lia)
                      HCPRE WM MI' STKR SC' EC').
             ++ exact UCH.
             ++  
                intros iq Hiq [GF | NB]; [| destruct NB].
                assert (GB : GzCallP.gz_in_blks (LB ++ LBL) (bv_unsigned tp - 48 + iq)).
                { destruct GF as [GS | (b3 & k3 & B3 & _ & Hk3 & Ha3)].
                  - exists ks. split; [exact KSIN | clear - GS BS1 BS3; lia].
                  - destruct (HH2 b3 B3) as (k3' & Hk3' & K3IN). rewrite Hk3 in Hk3'. injection Hk3' as <-.
                    exists k3. split; [exact K3IN | exact Ha3]. }
                apply (HRTLS st (LB ++ LBL) m _ HR GB). rewrite <- HTPE. clear - Hiq; lia.
             ++  
                apply (HPRT st (LB ++ LBL) m m' HPRL HR WM).
                intros x XAq NBq NTq. apply MU.
                unfold GzLdXLoopU.WENTRY, GzLdXLoopU.WALL.
                cbn [app OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside]. rewrite SPC.
                set (a := bv_unsigned x) in *.
                repeat split; intros Hq4.
                all: first [ clear - Hq4 XAq HATOP G_lo; lia
                           | apply NBq; exists ks; split; [exact KSIN | clear - Hq4 BS1 BS3; lia]
                           | apply NBq; exists k; split; [exact KIN | clear - Hq4 BK1 BK3; lia]
                           | apply NTq; subst tp; unfold GzCallP.gz_tsys; first [left; exact Hq4 | right; exact Hq4] ].
        *  
          intros a1r g0r RUNE d0 s12 ms1 [HPD LV].
          rewrite E1L in RUNE. injection RUNE as <- <-.
          destruct LV as (_ & _ & _ & _ & Esys & Eerr). cbn [ZHooksS.gs_sys ZHooksS.gs_errno] in Esys, Eerr.
          set (a1r := gz_set_have n (gz_set_out X g2)) in *.
          unfold GzOpenS.gz_error_postD, GzOpenS.gz_error_postC, GzOpenS.gz_error_post in HPD.
          cbv beta iota in HPD.
          destruct HPD as (F' & fc' & HF' & ((t0e & t1e & t2e & a0e & a1e & a2e & a3e & a4e & a5e & a6e & a7e & t3e & t4e & t5e
                           & t6e & m2 & LBL2 & EMS & CPE & BKE & LKE & REPE & HEAPE) & LKP)).
          subst ms1.
          assert (RP : ret_pc (Z_to_bv 64 (addr! (AddrUS.f_gz_load + 0x100))) = Z_to_bv 64 (addr! (AddrUS.f_gz_load + 0x100))) by (apply bv_eq; reflexivity).
          rewrite RP.
          apply GzLdPreU.gz_load_neg1.
           
          assert (XER : forall a, GzOpenS.gz_error_x (bmapS (DState.d_blocks d1) LBL) p g1' a ->
                          GzCallP.gz_in_blks (LB ++ LBL) a).
          { intros a GX. destruct GX as [GX | [GX | (bm & HBm & bq & kq & Hbq & Hkq & Haq)]].
            - exists ks. split; [exact KSIN | clear - GX BS1 BS3; lia].
            - exists ks. split; [exact KSIN | clear - GX BS1 BS3; lia].
            - destruct Hbq as [Ebq | []]. subst bq.
              unfold g1', X in HBm. rewrite GzLdXErrComU.gz_msg_freed_set_ho in HBm.
              change (DState.d_blocks d1) with (DState.d_blocks d) in Hkq.
              unfold g1 in HBm.
              destruct (e' =? 11);
                (rewrite ?GzLdErrComU.gz_msg_freed_set_again in HBm;
                 destruct (GzLdErrComU.msg_freed_in g bm HBm) as (sq0 & EMq);
                 pose proof (EBl bm (in_owned_msg g bm sq0 EMq)) as BINq;
                 destruct (HH2 bm BINq) as (kq2 & Hkq2 & Kq2IN);
                 rewrite Hkq2 in Hkq; injection Hkq as <-;
                 exists kq2; split; [exact Kq2IN | exact Haq]). }
           
          pose proof CPE as CPE0. unfold GzOpenS.cpost, GzCallP.gz_call_post, GzCallP.gz_dpost in CPE0.
          destruct CPE0 as ((MI2 & STK2 & AUX2 & RH2 & LR2 & RPE & SC2 & EC2 & SCH2 & BL2) & XP2).
          assert (ABV : forall a, lo <= a ->
                    ~ GzOpenS.gz_error_x (bmapS (DState.d_blocks d1) LBL) p g1' a /\ ~ GzCallP.gz_xsys SB sched_fp tp a).
          { intros a Ha. split.
            - intros GX. destruct (XER a GX) as (k4 & K4IN & Ha4).
              pose proof (HRB st (LB ++ LBL) m k4 HR K4IN) as (_ & _ & K42). clear - Ha Ha4 K42 HATOP; lia.
            - intros GXS. assert (AT : a < ATOP).
              { unfold GzCallP.gz_xsys in GXS. destruct GXS as [G1 | [G1 | G1]].
                - apply HTB. rewrite <- HTPE. unfold GzCallP.gz_tsys. left. exact G1.
                - apply HTB. rewrite <- HTPE. unfold GzCallP.gz_tsys. right. exact G1.
                - exact (proj2 (HSB a G1)). }
              clear - Ha AT HATOP; lia. }
          assert (MF : DrvAgree.magree psegsUS (fun a => bv_unsigned sp - 64 <= a < bv_unsigned sp) m' m2).
          { intros a Ha Hpa.
            assert (CL : rclientS (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64))) a)
              by (rewrite SPC; apply HAB; lia).
            apply (HRC (LB ++ LBL) _ _ m' m2 a RPE Ha CL).
            destruct (ABV a ltac:(clear - Hpa HLOD HD; lia)) as [NX NS]. intros [Hx | Hx]; [exact (NX Hx) | exact (NS Hx)]. }
          assert (FRM2 : rw_cells psegsUS m2 (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)))
                           [CB 8 j1'; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
          { apply (DrvAgree.rw_cells_magree psegsUS _ m' m2 _ _ MF FRM'). cbn [cells_size csize]. rewrite SPC.
            intros a Ha. clear - Ha; lia. }
          apply (GzLdPreU.gz_load_epi _ m2 F' fc' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                   ra s0 s1 s2 s3 s4 s5 j1' FRM2).
          assert (SPE : Z_to_bv 64 (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) + 64) = sp).
          { rewrite SPC. replace (bv_unsigned sp - 64 + 64) with (bv_unsigned sp) by (clear; lia).
            apply bv_eq. rewrite unsigned_lit by (clear - SPR; lia). reflexivity. }
          rewrite SPE. unfold QPOST. cbv beta iota.
          exists t0e, t1e, t2e, a1e, a2e, a3e, a4e, a5e, a6e, a7e, t3e, t4e, t5e, t6e, F', fc', m2, LBL2.
          split; [reflexivity|].
           
          assert (XEF : forall a, GzOpenS.gz_error_x (bmapS (DState.d_blocks d1) LBL) p g1' a ->
                          GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g a).
          { intros a GX. unfold GzStateP.gzfp.
            destruct GX as [GX | [GX | (bm & HBm & bq & kq & Hbq & Hkq & Haq)]].
            - left. clear - GX; lia.
            - left. clear - GX; lia.
            - destruct Hbq as [Ebq | []]. subst bq.
              unfold g1', X in HBm. rewrite GzLdXErrComU.gz_msg_freed_set_ho in HBm.
              change (DState.d_blocks d1) with (DState.d_blocks d) in Hkq.
              unfold g1 in HBm.
              destruct (e' =? 11);
                (rewrite ?GzLdErrComU.gz_msg_freed_set_again in HBm;
                 destruct (GzLdErrComU.msg_freed_in g bm HBm) as (sq0 & EMq);
                 right; exists bm, kq; split; [exact (EBl bm (in_owned_msg g bm sq0 EMq))|];
                 split; [| split; [exact Hkq | exact Haq]];
                 intros Es; pose proof HND0 as N0; change (gz_blks g) with (gz_self g :: gz_owned g) in N0;
                 apply (list_relations.list.NoDup_cons_1_1 _ _ N0); rewrite <- Es; apply list_elem_of_In;
                 exact (in_owned_msg g bm sq0 EMq)). }
           
          assert (GR : gz_set_have (Z.of_nat (length bytes)) (gz_set_out (Some (bo, GzReadM.write_at oo 0 bytes))
                         (gz_set_have (gz_have g1) (gz_set_out (gz_out g1) a1r))) = a1r).
          { unfold a1r. rewrite !GzLdXErrComU.gz_set_ho_ho. reflexivity. }
          rewrite GR.
           
          destruct (GzSkipEofU.eof_err_h_alloc _ _ _ _ _ _ _ RE') as (alloc & EAL & ALF).
          assert (A1F : gz_strm a1r = gz_strm g /\ gz_in a1r = gz_in g /\ gz_avail_in a1r = gz_avail_in g
                        /\ gz_fd a1r = gz_fd g).
          { unfold a1r. split; [| split; [| split]].
            - transitivity (gz_strm g2); [reflexivity | rewrite FS2; exact G1S].
            - transitivity (gz_in g2); [reflexivity | rewrite FI2; exact G1I].
            - transitivity (gz_avail_in g2); [reflexivity | rewrite FA2; exact G1A].
            - transitivity (gz_fd g2); [reflexivity | rewrite FD2; exact G1D]. }
          destruct A1F as (A1S & A1I & A1A & A1D).
          split; [| split; [| split; [| split]]].
          --  
             pose proof (GzLdCallPostU.call_post_stores RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                           rclientS HC HA HB HAB HM HRX HRB HSF HSB HSD HSAT HTB D GzReadP.GZAVAIL_TICKS_S m st d LB LBL ra
                           sp tp fc lo B (fun a => GzStateP.gzfp (bmapS (DState.d_blocks d) LBL) p g a \/ GzReadP.no_buf a)
                           m' s' e' ltac:(clear - HD; lia) HCPRE WM MI' STKR SC' EC' UCH) as CP1.
             unfold GzCallP.gz_call_post, GzCallP.gz_dpost in CP1.
             destruct CP1 as ((_ & _ & _ & _ & _ & RP1 & _) & _).
             assert (STKF : stk psegsUS m2 lo (bv_unsigned sp)).
             { rewrite SPC in STK2, FRM2.
               pose proof (Frame.stk_release psegsUS m2 lo _ _ STK2 FRM2 ltac:(clear - G_lo; lia)) as S1.
               cbn [cells_size csize] in S1. replace (bv_unsigned sp - 64 + Z.of_nat (8 + 8 + 8 + 8 + 8 + 8 + 8 + 8))
                 with (bv_unsigned sp) in S1 by (clear; lia). exact S1. }
             unfold GzCallP.gz_call_post, GzCallP.gz_dpost.
             split; [| exact XP2].
             split; [exact MI2|]. split; [exact STKF|]. split; [exact AUX2|]. split; [exact RH2|]. split; [exact LR2|].
             split.
             { apply (HRT (LB ++ LBL) (bv_unsigned sp) _ m m' m2 RP1).
               apply (HRW (LB ++ LBL) (LB ++ LBL) _ (bv_unsigned sp) _ _ m' m2 RPE);
                 [rewrite SPC; clear; lia | intros b0 H0; exact H0 |].
               intros a [GX | GS]; [left; left; exact (XEF a GX) | right; exact GS]. }
             split; [exact SC2|]. split; [exact EC2|]. split; [exact SCH2|].
             intros k0 K0IN. destruct (BL2 k0 K0IN) as [I2 | AX]; [left; exact I2|].
             right. intros a Ha. left. exact (XEF a (AX a Ha)).
          --  
             exact LKE.
          --  
             exact (in_heap_app _ _ _ _ HEAPE).
          --  
             unfold GzReadPW2.rd_f2s, GzReadPW2.rd_f2.
             rewrite Esys, Eerr, (GzSkipEofU.eof_err_h_sys _ _ _ _ _ _ _ RE').
             destruct Hdpre as (F2 & _ & _). unfold GzReadPW2.rd_f2 in F2. destruct RR as (RS & RD).
             split; [| split; [exact WF' | exact (GzSkipEofU.eof_err_h_errno _ _ _ _ _ _ _ RE' ltac:(cbn; clear - ER'; lia))]].
             intros D'. cbn [ZHooksS.gs_sys] in D' |- *. rewrite RS. apply F2. intros Xq. apply D'.
             rewrite A1D. exact (RD Xq).
          --  
             assert (RHG2 : GzReadM.gz_rhinv g2).
             { destruct (GzSkipEofU.eof_err_h_alloc _ _ _ _ _ _ _ RE) as (al2 & -> & _).
               apply (GzLdXErrComU.rhinv_errm g1 ZIface.Z_ERRNO (Some (StrError.strerror_m e')) al2).
               - cbn [In]. right; right; left; reflexivity.
               - rewrite EXG. exact (rhinv_xend_xfer g i HRH HHV0). }
             split; [| split; [| split; [| split; [| split; [| split; [| split]]]]]].
             ++ exact REPE.
             ++ unfold a1r. apply (rhinv_set_ho g2 n bo oo); [exact RHG2 | rewrite FO2; exact G1O |
                  apply GzReadFacts.write_at_length | rewrite FN2; exact G1N |].
                rewrite FZ2, G1Z. clear - LEN' G_len. unfold n, len in *. lia.
             ++ unfold GzReadRun.gz_wq. rewrite A1S. exact HWQ.
             ++ unfold GzReadRun.gz_ui. rewrite A1S. exact HUI.
             ++ rewrite A1A. exact HAV0.
             ++  
                intros b0 Hb0 Hb1. rewrite <- BLK1 in Hb0. rewrite EAL in Hb1.
                exact (xh_mkeep s12 LB LBL LBL2 m2 d1 d0 g1' _ _ alloc INH1 HL LR2 RH2 HIDS ALF LKP LKE b0 Hb0 Hb1).
             ++ rewrite EAL. apply GzLdXErrComU.errm_msgok.
             ++ unfold GzReadRun.gz_rdWB. rewrite A1S, A1I. exact HRDWB.
  Qed.
End GzLoadXhPf.
