(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS GzqS GzqM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzLeafStateAU GzLeafRebuildAU GzClearerrSAU ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzClearerrWalkSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require StackA ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzFreeStepSAU GzLeafKeepAU GzFreeListSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation chg := (GzCallAU.gz_stk_chgA psegsAUS).
#[local] Abbreviation gzc_afterAU := GzClearerrWalkSAU.gzc_afterAU.

 
 
 
 
Lemma gzc_bad_runAU : forall garb g (d : DSA), GzqS.gz_valid g = false ->
  GzqM.gzclearerr_hm (ZHooksS.hooksS garb) g (ZHooksS.gs0 d) = Prog.MRet (g, ZHooksS.gs0 d).
Proof. intros garb g d GV. unfold GzqM.gzclearerr_hm. rewrite GV. reflexivity. Qed.

 
Lemma gzc_nofree_runAU : forall garb g (d : DSA), GzqS.gz_valid g = true ->
  gz_msg_freed (GzqS.gz_clearerr_eof g) = None ->
  GzqM.gzclearerr_hm (ZHooksS.hooksS garb) g (ZHooksS.gs0 d) = Prog.MRet (gzc_afterAU g, ZHooksS.gs0 d).
Proof.
  intros garb g d GV HF. unfold GzqM.gzclearerr_hm. rewrite GV.
  unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h. rewrite HF. rewrite ZIface.sbind_ret_l. reflexivity.
Qed.

 
Lemma chg_of_munchA : forall (m m' : mem) lo sp K, lo <= sp - K -> 0 <= K ->
  munch [(sp - K, sp)] m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' -> chg lo sp m m'.
Proof.
  intros m m' lo sp K HL HK MU WM. split; [exact WM|]. intros x Hx. apply MU. cbn [outside]. split; [lia | exact I].
Qed.

 
 
 
Lemma gzc_after_sameAU : forall g, GzStateRebuildP.gz_same_blocks g (gzc_afterAU g).
Proof.
  intros g. unfold GzStateRebuildP.gz_same_blocks, GzClearerrWalkSAU.gzc_afterAU, GzqS.gz_clearerr_eof, gz_set_errmsg.
  destruct (gz_mode g =? GZ_READ); cbn; repeat split; right; reflexivity.
Qed.

Lemma gzc_after_modeAU : forall g, gz_mode (gzc_afterAU g) = gz_mode g.
Proof.
  intros g. unfold GzClearerrWalkSAU.gzc_afterAU, GzqS.gz_clearerr_eof, gz_set_errmsg.
  destruct (gz_mode g =? GZ_READ); reflexivity.
Qed.

Lemma gzc_after_blksAU : forall g, gz_msg g = GzNoMsg -> gz_blks (gzc_afterAU g) = gz_blks g.
Proof.
  intros g Em. unfold gz_blks, GzClearerrWalkSAU.gzc_afterAU, GzqS.gz_clearerr_eof, gz_set_errmsg.
  destruct (gz_mode g =? GZ_READ); cbn; rewrite ?Em; reflexivity.
Qed.

Lemma gzc_after_rangesAU : forall g, gz_ranges g -> gz_ranges (gzc_afterAU g).
Proof.
  intros g H. unfold GzClearerrWalkSAU.gzc_afterAU, GzqS.gz_clearerr_eof, gz_set_errmsg.
  destruct (gz_mode g =? GZ_READ); unfold gz_ranges, gz_bytes_ok, gz_posbound in *;
    cbn [gz_set_msg gz_set_err gz_set_eof gz_set_past gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want
         gz_direct gz_junk gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err
         gz_avail_in gz_avail_out gz_next_in gz_next_out gz_strm gz_msg gz_in gz_out gz_self gz_path gz_path_blk];
    unfold gz_u32, gz_s32, gz_s64 in *; try unfold ZIface.Z_OK; try unfold Z_OK; intuition lia.
Qed.

Lemma gzrestA_after : forall dr ir (m : mem) L p g pa ma ia oa,
  GzLeafStateAU.gzrestA dr ir m L p g pa ma ia oa -> GzLeafStateAU.gzrestA dr ir m L p (gzc_afterAU g) pa 0 ia oa.
Proof.
  intros dr ir m L p g pa ma ia oa (H1 & H2 & H2s & H3 & H4 & H5).
  unfold GzClearerrWalkSAU.gzc_afterAU, GzqS.gz_clearerr_eof, gz_set_errmsg.
  destruct (gz_mode g =? GZ_READ);
    (split; [exact H1|]; split; [exact H2|]; split; [exact H2s|]; split; [unfold GzLeafStateAU.msg_okA; exact eq_refl|];
     split; [exact H4| exact H5]).
Qed.

 
Lemma gzrepA_after_nomsg : forall dr ir (m m' : mem) L p g pa ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  GzLeafStateAU.GZA_DEFREP_HEAP_FRAME dr -> GzLeafStateAU.GZA_INFREP_HEAP_FRAME ir ->
  GzLeafStateAU.gzrepA dr ir m L p g -> gz_msg g = GzNoMsg -> GzLeafStateAU.gzrestA dr ir m L p g pa 0 ia oa ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' ->
  GzLeafRebuildAU.gz_stw_keepA L p g m m' ->
  rw_cells psegsAUS m' p (GzStateP.gz_cells (gzc_afterAU g) pa 0 ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  GzLeafStateAU.gzrepA dr ir m' L p (gzc_afterAU g).
Proof.
  intros dr ir m m' L p g pa ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 FDH FIH Hrep Em Hrest
         L1 L2 L3 L4 Hmono Ha Hc.
  assert (Hrg : gz_ranges g /\ (GzStateP.gz_bufs g = false -> gz_in g = None /\ gz_out g = None)
                /\ (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE)).
  { destruct Hrep as (pa0 & ma0 & ia0 & oa0 & nx0 & st0 & jk0 & hw0 & ef0 & rs0 & fn0 & ni0 & no0 & ao0 &
                      q1 & q2 & q3 & q4 & _ & _ & _ & _ & _ & _ & Hr & _ & Hb & Hm & _). auto. }
  destruct Hrg as (Hr & Hb & Hm).
  apply (GzLeafRebuildAU.gzrepA_rebuild dr ir m m' L p g (gzc_afterAU g) pa 0 ia oa nx st jk hw ef rs fn ni no ao
           pad1 pad2 zr1 zr2 FDH FIH Hrep (gzc_after_sameAU g) (gzrestA_after dr ir m L p g pa 0 ia oa Hrest)
           (gzc_after_rangesAU g Hr)); [| rewrite gzc_after_modeAU; exact Hm| exact L1| exact L2| exact L3| exact L4
                                       | exact Hmono| exact Ha| exact Hc].
  unfold GzClearerrWalkSAU.gzc_afterAU, GzqS.gz_clearerr_eof, gz_set_errmsg.
  destruct (gz_mode g =? GZ_READ); exact Hb.
Qed.

 
Lemma gzc_free_runAU : forall garb g (d : DSA) b, GzqS.gz_valid g = true ->
  gz_msg_freed (GzqS.gz_clearerr_eof g) = Some b ->
  GzqM.gzclearerr_hm (ZHooksS.hooksS garb) g (ZHooksS.gs0 d)
  = Prog.MRet (gzc_afterAU g,
               ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d)
                 (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) [ZHooksD.ZF b]).
Proof.
  intros garb g d b GV HF. unfold GzqM.gzclearerr_hm. rewrite GV.
  unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h. rewrite HF. reflexivity.
Qed.

 
Lemma zexit_blocksA : forall (d : DSA) (X : list (N * (aptrA * Z))) (l : list ZHooksD.zev),
  ZliftSKitP.zexit (ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d)
                      (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) l)
    (DState.sd_blocks d X) = DState.sd_blocks d X.
Proof.
  intros d X l. unfold ZliftSKitP.zexit. destruct d. cbn.
  match goal with |- context [DslZlibS.zt_set_sys ?t _] => destruct t end. reflexivity.
Qed.

 
Lemma gzc_after_blks_msgAU : forall g b s, gz_msg g = GzMsg b s ->
  gz_blks g = ([gz_self g; gz_path_blk g] ++ match gz_in g with Some (b0, _) => [b0] | None => [] end
                 ++ match gz_out g with Some (b0, _) => [b0] | None => [] end) ++ b :: gz_strm_blks (gz_strm g)
  /\ gz_blks (gzc_afterAU g)
     = ([gz_self g; gz_path_blk g] ++ match gz_in g with Some (b0, _) => [b0] | None => [] end
          ++ match gz_out g with Some (b0, _) => [b0] | None => [] end) ++ gz_strm_blks (gz_strm g).
Proof.
  intros g b s Em. unfold gz_blks, GzClearerrWalkSAU.gzc_afterAU, GzqS.gz_clearerr_eof, gz_set_errmsg.
  destruct (gz_mode g =? GZ_READ); cbn; destruct (gz_in g) as [[bi si]|]; destruct (gz_out g) as [[bo so]|];
    rewrite ?Em; cbn; split; reflexivity.
Qed.

Lemma gzc_after_keptAU : forall g b s b0, gz_msg g = GzMsg b s -> stdpp.base.NoDup (gz_blks g) ->
  In b0 (gz_blks (gzc_afterAU g)) -> b0 <> b /\ In b0 (gz_blks g).
Proof.
  intros g b s b0 Em ND Hin. destruct (gzc_after_blks_msgAU g b s Em) as (E1 & E2).
  rewrite E1 in ND |- *. rewrite E2 in Hin.
  split; [exact (GzFreeListSAU.NoDup_mid_neS _ _ _ b b0 ND Hin)|].
  apply in_app_or in Hin. apply in_or_app. destruct Hin as [H|H]; [left; exact H| right; right; exact H].
Qed.

 
Lemma blk_lookup_notinA : forall (b : N) (bl : list (N * (aptrA * Z))),
  ~ In b (map fst bl) -> ZHooksD.blk_lookup b bl = None.
Proof.
  intros b bl. induction bl as [|[j e] bl IH]; intros NI; cbn [ZHooksD.blk_lookup]; [reflexivity|].
  destruct (N.eqb_spec j b) as [E|NE]; [exfalso; apply NI; cbn [map fst]; left; exact E|].
  apply IH. intros H. apply NI. cbn [map fst]. right. exact H.
Qed.

Lemma blk_lookup_remove_noneA : forall (b : N) (bl : list (N * (aptrA * Z))),
  List.NoDup (map fst bl) -> ZHooksD.blk_lookup b (ZHooksD.blk_remove b bl) = None.
Proof.
  intros b bl. induction bl as [|[i e] bl IH]; intros ND; cbn [ZHooksD.blk_remove]; [reflexivity|].
  cbn [map fst] in ND. inversion ND as [|x l NI ND' E]; subst.
  destruct (N.eqb_spec i b) as [E|NE].
  - subst i. exact (blk_lookup_notinA b bl NI).
  - cbn [ZHooksD.blk_lookup]. destruct (N.eqb_spec i b) as [E|_]; [contradiction|]. exact (IH ND').
Qed.

Lemma Forall_blk_removeA : forall (P : N * (aptrA * Z) -> Prop) (b : N) (bl : list (N * (aptrA * Z))),
  Forall P bl -> Forall P (ZHooksD.blk_remove b bl).
Proof.
  intros P b bl H. induction H as [|[i e] l Hx Hl IH]; cbn [ZHooksD.blk_remove]; [constructor|].
  destruct (i =? b)%N; [exact Hl| constructor; [exact Hx| exact IH]].
Qed.

Section GzClearerrPfSAU.
  Context {rc : runConstT}.
  Variable AI : AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPS := (AMalloc_iface.AHEAP AI).
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_preA : Z -> mem -> SysState.sysS -> word -> word -> Z -> Prop.
  Variable errno_preA : Z -> mem -> word -> word -> word -> Prop.
  Variable sys_cellsA : mem -> SysState.sysS -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  #[local] Abbreviation RATPA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
  Variable RESV : list (Z * Z).
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.

  #[local] Abbreviation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
       sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
       errno_addrA sys_fpA rt_cellsS glob_shzS).
  #[local] Abbreviation repA := (GzLeafStateAU.gzrepA gz_defrep gz_infrep).
  #[local] Abbreviation bmapA := LibBlkMapA.bmapA.
  #[local] Abbreviation DSTK := GzClearerrSAU.GZCLEARERR_STACK_SAU.

   
  Hypothesis HPF : @GzCallAU.GZA_PRE_FRAME rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L2 : GzCallAU.GZA_ERRNO_CELL psegsAUS errno_preA errno_addrA.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallAU.GZA_AHEAP_FP AHEAPS.
  Hypothesis L5 : @GzCallAU.GZA_APRES_STK rc psegsAUS apresS.
  Hypothesis L6 : GzCallAU.GZA_RT_SHBASE psegsAUS rt_cellsS.
   
  Hypothesis FDK : GzLeafKeepAU.GZA_DEFREP_HEAP_KEEP gz_defrep.
  Hypothesis FIK : GzLeafKeepAU.GZA_INFREP_HEAP_KEEP gz_infrep.
  Lemma FDH : GzLeafStateAU.GZA_DEFREP_HEAP_FRAME gz_defrep.
  Proof. exact (GzLeafKeepAU.gz_defrep_frame_of_keepA gz_defrep FDK). Qed.
  Lemma FIH : GzLeafStateAU.GZA_INFREP_HEAP_FRAME gz_infrep.
  Proof. exact (GzLeafKeepAU.gz_infrep_frame_of_keepA gz_infrep FIK). Qed.

  Lemma dstk_ge : 48 <= DSTK.
  Proof. unfold GzClearerrSAU.GZCLEARERR_STACK_SAU, ABase.AFREE_STACK. lia. Qed.

   
  Lemma gzc_entryAU : forall L RNG m st d LB LBL FK ra sp tp fc lo B p g,
    call_preA DSTK GzClearerrSAU.GZCLEARERR_TICKS_SAU L RNG m st d LB LBL FK ra sp tp fc lo B ->
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    mem_inv psegsAUS m /\ stk psegsAUS m lo (bv_unsigned sp)
    /\ lo + 48 <= bv_unsigned sp /\ ATOP <= lo /\ lo <= bv_unsigned sp - DSTK
    /\ rng RNG lo (bv_unsigned sp - lo) /\ rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)
    /\ shbase_ok psegsAUS m /\ gz_fpA RNG p
    /\ (p + 248 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= p)
    /\ (0 <= p /\ p + 248 <= ATOP)
    /\ (forall k, In k (LB ++ LBL) ->
          0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP).
  Proof.
    intros L RNG m st d LB LBL FK ra sp tp fc lo B p g Hpre Hrep HIH.
    pose proof dstk_ge as DG.
    destruct Hpre as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                      (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct (L1 _ _ _ _ _ _ P6) as (SC & ST & LD).
    destruct P15 as (F1 & F2 & F3 & F4).
    unfold GzCallAU.GZA_PAGE in P9.
    assert (HB : forall k, In k (LB ++ LBL) ->
              0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP).
    { intros k Hin.
      assert (INB : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK))
        by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; exact Hin).
      exact (L3 _ _ _ _ _ _ P1 INB). }
    unfold GzLeafStateAU.gzrepA in Hrep.
    destruct Hrep as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & (k & Hk & Hka & Hks) & _).
    destruct HIH as (_ & HIN & _).
    destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk0 & Hin0).
    rewrite Hk in Hk0. injection Hk0 as <-.
    assert (Hin : In k (LB ++ LBL)) by (apply in_or_app; right; exact Hin0).
    assert (INB : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; exact Hin).
    destruct (HB k Hin) as (B0 & BS0 & B1).
    destruct (L4 _ _ _ _ _ k P1 INB) as (R1 & R2).
    rewrite Hka in R1, R2, B0, B1.
    assert (NL : Z.of_nat (nshz p 248) <= Z.of_nat (nshz p (LibBlkMapA.ab3_size k))).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    apply (fun H => ExecF.rng_sub RNG p (LibBlkMapA.ab3_size k) p 248 H (Z.le_refl p) ltac:(lia)) in R1.
    apply (fun H => ExecF.rng_sub RNG (shadow_of p) (Z.of_nat (nshz p (LibBlkMapA.ab3_size k))) (shadow_of p)
                      (Z.of_nat (nshz p 248)) H (Z.le_refl _) ltac:(lia)) in R2.
    split; [exact P10|]. split; [exact ST|]. split; [lia|]. split; [lia|]. split; [exact LD|].
    split; [apply (ExecF.rng_sub RNG lo (ABase.al_top L - lo)); [exact F1 | lia | lia]|].
    split; [exact F3|]. split; [exact (L6 m P11)|]. split; [exact (conj R1 R2)|].
    split; [left; lia|]. split; [lia | exact HB].
  Qed.

   
  Lemma gzc_callpost_stkAU : forall L RNG m m' st d LB LBL FK ra sp tp fc lo B (X : Z -> Prop),
    call_preA DSTK GzClearerrSAU.GZCLEARERR_TICKS_SAU L RNG m st d LB LBL FK ra sp tp fc lo B ->
    chg lo (bv_unsigned sp) m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo (bv_unsigned sp) ->
    call_postA DSTK sp tp L RNG LB LBL FK X lo m st d m' LBL fc B RNG.
  Proof.
    intros L RNG m m' st d LB LBL FK ra sp tp fc lo B X Hpre CHG MI' ST'.
    pose proof Hpre as Hpre0.
    destruct Hpre0 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                       (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct (L1 _ _ _ _ _ _ P6) as (_ & _ & LD).
    pose proof (HPF DSTK _ L RNG m m' st d LB LBL FK ra sp tp fc lo B Hpre LD MI' CHG) as Hpre'.
    destruct Hpre' as [(Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13 & Q14 & Q15 & Q16) _].
    unfold GzCallAU.GZA_PAGE in P9.
    unfold GzCallAU.gz_call_postA, GzCallAU.gz_xpostA, GzCallAU.gz_dpostA.
    split; [| split; [exact X4 | split; [exact P3 | exact X11]]].
    split; [apply AFpZone.fpk_refl|].
    split; [exact MI'|]. split; [exact ST'|]. split; [exact Q4|]. split; [exact Q1|]. split; [exact P2|].
    split; [apply (L5 _ lo (bv_unsigned sp) _ m m'); [lia | intros b Hb; exact (proj2 (proj2 (L3 _ _ _ _ _ _ P1 Hb))) | exact CHG]|].
    split; [exact (proj1 (L1 _ _ _ _ _ _ Q6))|].
    split; [exact (L2 _ _ _ _ _ Q7)|].
    split; [exact Q8|].
    split; [exact (fun k Hk => or_introl Hk)|].
    split; [exact Q11|]. split; [exact Q12|]. split; [exact Q13 | exact Q14].
  Qed.

   
  Lemma gzc_in_heap_appAU : forall (Lm : N -> option ablk3) g (LB LBL : list ablk3),
    GzStateBlkA.gz_in_heapA Lm g LBL -> GzStateBlkA.gz_in_heapA Lm g (LB ++ LBL).
  Proof.
    intros Lm g LB LBL (H1 & H2 & H3). split; [exact H1|]. split; [| exact H3].
    intros b Hb. destruct (H2 b Hb) as (k & Hk & Hin). exists k. split; [exact Hk | apply in_or_app; right; exact Hin].
  Qed.

   
  Lemma gzclearerr_bad_routeAU : forall (L : alayout) (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
      (FK : list ablock) (p : Z) (g : gzst) (lo B : Z),
    bv_unsigned a0 = p -> 0 < p ->
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    call_preA DSTK GzClearerrSAU.GZCLEARERR_TICKS_SAU L RNG m st d LB LBL FK ra sp tp fc lo B ->
    GzqS.gz_valid g = false ->
    ImplA.implMDA RNG
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (fun hk => GzqM.gzclearerr_hm hk g) d) st
      (GzClearerrSAU.gzclearerr_postSAU AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
         rt_cellsS glob_shzS gz_defrep gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L RNG d LB LBL
         FK lo p B g m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzclearerr) fc None m (seg_rom psegsAUS)).
  Proof.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL FK p g lo B Ha0 Hp Hrep HIH Hpre GV.
    apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0 _ g d st);
      [exact (gzc_bad_runAU ZHooksD.G0 g d GV)|].
    destruct (gzc_entryAU L RNG m st d LB LBL FK ra sp tp fc lo B p g Hpre Hrep HIH)
      as (MI & ST & LO48 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof (@ATOP_hi rc) as AHI.
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & _ & _ & _ & _ & Hrg & _ & _ & _ & _ & BLK).
    assert (MR : gz_mode g <> GZ_READ /\ gz_mode g <> GZ_WRITE).
    { unfold GzqS.gz_valid in GV. apply Bool.orb_false_iff in GV. destruct GV as [G1 G2].
      apply Z.eqb_neq in G1. apply Z.eqb_neq in G2. split; assumption. }
    assert (MS32 : - 2 ^ 31 <= gz_mode g < 2 ^ 31) by (unfold gz_ranges, gz_s32 in Hrg; tauto).
    assert (Ea0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    eapply (GzClearerrWalkSAU.gzc_bad_machineAU RNG _ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
              s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
              Ea0 Hp ltac:(lia) (proj1 MR) (proj2 MR) MS32 Hc MI ST LO48 LOA FSTK FIMG SB BLK FPA SEP).
    intros a1' a2' m' MU WM MI' ST'. apply ExecF.evtF_done.
    assert (CHG : chg lo (bv_unsigned sp) m m')
      by (apply (chg_of_munchA m m' lo (bv_unsigned sp) 48); [lia | lia | exact MU | exact WM]).
    unfold GzClearerrSAU.gzclearerr_postSAU.
    exists t0, t1, t2, a0, a1', a2', a3, a4, a5, a6, a7, t3, t4, t5, t6, m', LBL.
    split; [reflexivity|].
    split; [exact (gzc_callpost_stkAU L RNG m m' st d LB LBL FK ra sp tp fc lo B _ Hpre CHG MI' ST')|].
    split.
    { destruct CHG as (WM0 & EQ).
      exact (GzLeafStateAU.gzrepA_stk_chg gz_defrep gz_infrep m m' _ p g (LB ++ LBL) lo (bv_unsigned sp) FDH FIH Hrep
               (gzc_in_heap_appAU _ g LB LBL HIH) HB LOA WM0 EQ). }
    split; [exact HIH|].
    split; [intros x e k _ _ Hk; exact (LibBlkMapA.bmapA_In _ _ _ _ Hk)|].
    split.
    { intros a Ha _. apply (proj2 CHG). rewrite wa_unsigned by lia. lia. }
    split; [| intros b _ _; reflexivity].
    intros b k a Hb _ Hk Hr.
    assert (Hbb : In b (gz_blks g)) by (change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right; exact Hb).
    destruct HIH as (_ & HIN & _). destruct (HIN b Hbb) as (k' & Hk' & Hin').
    rewrite Hk in Hk'. injection Hk' as <-.
    destruct (HB k (in_or_app _ _ _ (or_intror Hin'))) as (K0 & K1 & K2).
    apply (proj2 CHG). rewrite wa_unsigned by lia. lia.
  Qed.

   
   
   
  #[local] Abbreviation wr_okA := GzCallAU.gz_wr_okA.
  Hypothesis W_AHEAP : @GzCallAU.GZA_AHEAP_WR rc psegsAUS AHEAPS.
  Hypothesis W_RAUXV : @GzCallAU.GZA_RAUXV_WR rc psegsAUS AHEAPS rauxv_okA.
  Hypothesis W_SCHED : @GzCallAU.GZA_SCHED_WR rc psegsAUS AHEAPS sched_rep.
  Hypothesis W_SYS : @GzCallAU.GZA_SYS_WR rc psegsAUS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : @GzCallAU.GZA_ERRNO_WR rc psegsAUS AHEAPS errno_addrA RATPA.
  Hypothesis W_RT : @GzCallAU.GZA_RT_WR rc psegsAUS AHEAPS rt_cellsS.
  Hypothesis W_GLOB : @GzCallAU.GZA_GLOB_WR rc psegsAUS AHEAPS glob_shzS.
  Hypothesis W_STKSH : @GzCallAU.GZA_STKSH_WR rc psegsAUS AHEAPS.
   
  Hypothesis W_APRES : @GzCallAU.GZA_APRES_WR rc psegsAUS apresS.

   
  Lemma gzc_callpost_wrAU : forall L RNG m m' st d LB LBL FK ra sp tp fc lo B (X : Z -> Prop) W,
    call_preA DSTK GzClearerrSAU.GZCLEARERR_TICKS_SAU L RNG m st d LB LBL FK ra sp tp fc lo B ->
    munch W m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' ->
    wr_okA (GzCallAU.gz_blocksA LB LBL FK) lo (bv_unsigned sp) W ->
    Forall (fun iv => (lo <= fst iv /\ snd iv <= bv_unsigned sp) \/ (forall a, fst iv <= a < snd iv -> X a)) W ->
    mem_inv psegsAUS m' -> stk psegsAUS m' lo (bv_unsigned sp) ->
    call_postA DSTK sp tp L RNG LB LBL FK X lo m st d m' LBL fc B RNG.
  Proof.
    intros L RNG m m' st d LB LBL FK ra sp tp fc lo B X W Hpre MU WM WOK WX MI' ST'.
    destruct Hpre as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                      (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct (L1 _ _ _ _ _ _ P6) as (SC & _ & LD).
    assert (S47 : bv_unsigned sp <= 2 ^ 47) by lia.
    assert (LA : ATOP <= lo) by (unfold GzCallAU.GZA_PAGE in P9; lia).
    destruct (W_STKSH L RNG _ _ m m' lo (bv_unsigned sp) W DSTK P13 P14 P1 P9 S47 LD MU WM WOK) as (K1 & K2).
    unfold GzCallAU.gz_call_postA, GzCallAU.gz_xpostA, GzCallAU.gz_dpostA.
    split; [| split; [exact X4 | split; [exact P3 | exact X11]]].
    split; [apply AFpZone.fpk_refl|].
    split; [exact MI'|]. split; [exact ST'|].
    split; [exact (W_RAUXV L RNG _ _ m m' lo (bv_unsigned sp) W B P4 P1 P9 S47 P5 MU WM WOK)|].
    split; [exact (W_AHEAP L RNG _ _ m m' lo (bv_unsigned sp) W P1 P9 S47 MU WM WOK)|].
    split; [exact P2|].
    split.
    { apply (W_APRES _ lo (bv_unsigned sp) _ W m m' LA);
        [intros b Hb; exact (proj2 (proj2 (L3 _ _ _ _ _ _ P1 Hb))) | exact MU | exact WM |].
      eapply Forall_impl; [| exact WX].
      intros iv [H|H]; [left; exact H | right; intros a Ha; left; exact (H a Ha)]. }
    split; [exact (W_SYS L RNG _ _ m m' lo (bv_unsigned sp) W _ SC P1 P9 S47 MU WM WOK)|].
    split; [exact (W_ERRNO L RNG _ _ m m' lo (bv_unsigned sp) W tp _ (L2 _ _ _ _ _ P7) P1 P9 S47 X1 MU WM WOK)|].
    split; [exact (W_SCHED L RNG _ _ m m' lo (bv_unsigned sp) W d P8 P1 P9 S47 MU WM WOK)|].
    split; [exact (fun k Hk => or_introl Hk)|].
    split; [exact (W_RT L RNG _ _ m m' lo (bv_unsigned sp) W P11 P1 P9 S47 MU WM WOK)|].
    split; [exact (W_GLOB L RNG _ _ m m' lo (bv_unsigned sp) W P12 P1 P9 S47 MU WM WOK)|].
    split; [exact K1 | exact K2].
  Qed.

   
  Lemma gzc_keepAU : forall (m m' : mem) (Lm : N -> option ablk3) p g (LBs : list ablk3) lo sp,
    munch [(sp - 48, sp); (p + 88, p + 96); (p + 120, p + 136)] m m' ->
    GzStateBlkA.gz_in_heapA Lm g LBs ->
    (forall k, In k LBs ->
       0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) ->
    GzStateBlkA.gz_apartA Lm g p -> amem_rng p 248 -> 0 <= p -> p + 248 <= ATOP -> ATOP <= lo -> lo <= sp - 48 ->
    GzLeafRebuildAU.gz_stw_keepA Lm p g m m'.
  Proof.
    intros m m' Lm p g LBs lo sp MU HIH HB Hap RV HP0 HPB LOA LO48.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    assert (OWN : forall b k a, In b (GzStateBlkA.gz_ownedA g) -> Lm b = Some k ->
              LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
              0 <= a < ATOP /\ (a < p \/ p + 248 <= a)).
    { intros b k a Hb Hk Hr.
      assert (Hbb : In b (gz_blks g)) by (change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right; exact Hb).
      destruct HIH as (_ & HIN & _). destruct (HIN b Hbb) as (k' & Hk' & Hin'). rewrite Hk in Hk'. injection Hk' as <-.
      destruct (HB k Hin') as (K0 & K1 & K2). pose proof (Hap b k Hb Hk). lia. }
    assert (OWN0 : forall b k, In b (GzStateBlkA.gz_ownedA g) -> Lm b = Some k ->
              0 <= LibBlkMapA.ab3_addr k <= ATOP).
    { intros b k Hb Hk.
      assert (Hbb : In b (gz_blks g)) by (change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right; exact Hb).
      destruct HIH as (_ & HIN & _). destruct (HIN b Hbb) as (k' & Hk' & Hin'). rewrite Hk in Hk'. injection Hk' as <-.
      destruct (HB k Hin') as (K0 & K1 & K2). lia. }
     
    assert (SH : forall a, 0 <= a <= ATOP -> m' (wa (shadow_of a)) = m (wa (shadow_of a))).
    { intros a Ha. apply MU. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite wa_unsigned by (Z.div_mod_to_equations; lia).
      unfold amem_rng, SHB, HIGHMEM_LO in RV.
      cbn [outside]. repeat split; try exact I; Z.div_mod_to_equations; lia. }
    split; [| split].
    - intros a [Hp|(b & k & Hb & Hk & Hr)] Hw.
      + apply MU. rewrite wa_unsigned by lia. unfold GzStateP.gz_state_w in Hw.
        cbn [outside]. repeat split; try exact I; lia.
      + destruct (OWN b k a Hb Hk Hr) as (R1 & R2). apply MU. rewrite wa_unsigned by lia.
        cbn [outside]. repeat split; try exact I; lia.
    - intros a [Hp|(b & k & Hb & Hk & Hr)]; apply SH; [lia|].
      destruct (OWN b k a Hb Hk Hr) as (R1 & R2). lia.
    - intros b k Hb Hk. apply SH. exact (OWN0 b k Hb Hk).
  Qed.

   
  Lemma gzclearerr_nofree_routeAU : forall (L : alayout) (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
      (FK : list ablock) (p : Z) (g : gzst) (lo B : Z),
    bv_unsigned a0 = p -> 0 < p ->
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    call_preA DSTK GzClearerrSAU.GZCLEARERR_TICKS_SAU L RNG m st d LB LBL FK ra sp tp fc lo B ->
    GzqS.gz_valid g = true -> gz_msg_freed (GzqS.gz_clearerr_eof g) = None ->
    ImplA.implMDA RNG
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (fun hk => GzqM.gzclearerr_hm hk g) d) st
      (GzClearerrSAU.gzclearerr_postSAU AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
         rt_cellsS glob_shzS gz_defrep gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L RNG d LB LBL
         FK lo p B g m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzclearerr) fc None m (seg_rom psegsAUS)).
  Proof.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL FK p g lo B Ha0 Hp Hrep HIH Hpre GV HF.
    apply (ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0 _ (gzc_afterAU g) d st);
      [exact (gzc_nofree_runAU ZHooksD.G0 g d GV HF)|].
    destruct (gzc_entryAU L RNG m st d LB LBL FK ra sp tp fc lo B p g Hpre Hrep HIH)
      as (MI & ST & LO48 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof (@ATOP_hi rc) as AHI. pose proof dstk_ge as DG.
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & LL1 & LL2 & LL3 & LL4 & Hrg & Hrest & Hbf & Hmd & Hap & BLK).
     
    assert (EM : gz_msg g = GzNoMsg /\ ma = 0).
    { destruct Hrest as (_ & _ & _ & Hmsg & _). unfold GzLeafStateAU.msg_okA in Hmsg.
      unfold gz_msg_freed, GzqS.gz_clearerr_eof in HF.
      destruct (gz_mode g =? GZ_READ); cbn [gz_msg gz_err gz_set_past gz_set_eof] in HF;
        (destruct (gz_msg g) as [|b s] eqn:Em; [split; [reflexivity | exact Hmsg]|];
         destruct Hmsg as (He & _); destruct (Z.eqb_spec (gz_err g) Z_MEM_ERROR); [contradiction | discriminate]). }
    destruct EM as (Em & Ema). subst ma.
    assert (ER : - 2 ^ 31 <= gz_err g < 2 ^ 31) by (unfold gz_ranges, gz_s32 in Hrg; tauto).
    assert (Ea0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    eapply (GzClearerrWalkSAU.gzc_nofree_machineAU RNG _ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
              s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo p g pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
              Ea0 Hp ltac:(lia) Hmd (or_introl eq_refl) ltac:(lia) ER Hc MI ST LO48 LOA FSTK FIMG SB BLK FPA SEP).
    intros a0' a1' a2' m' MU WM MI' ST' Hc'. apply ExecF.evtF_done.
    destruct Hs as (ks & Hks & Hka & Hkz).
    assert (INS : In ks LBL).
    { destruct HIH as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk0 & Hin0).
      rewrite Hks in Hk0. injection Hk0 as <-. exact Hin0. }
    assert (KP : GzLeafRebuildAU.gz_stw_keepA (bmapA (DState.d_blocks d) LBL) p g m m').
    { destruct BLK as (_ & _ & RV).
      apply (gzc_keepAU m m' _ p g (LB ++ LBL) lo (bv_unsigned sp) MU (gzc_in_heap_appAU _ g LB LBL HIH) HB Hap RV
               HP0 HPB LOA ltac:(lia)). }
    unfold GzClearerrSAU.gzclearerr_postSAU.
    exists t0, t1, t2, a0', a1', a2', a3, a4, a5, a6, a7, t3, t4, t5, t6, m', LBL.
    split; [reflexivity|].
    split.
    { apply (gzc_callpost_wrAU L RNG m m' st d LB LBL FK ra sp tp fc lo B _
               [(bv_unsigned sp - 48, bv_unsigned sp); (p + 88, p + 96); (p + 120, p + 136)] Hpre MU WM);
        [| | exact MI' | exact ST'].
      - assert (INB : In (GzCallAU.to_ablockS ks) (GzCallAU.gz_blocksA LB LBL FK))
          by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact INS).
        unfold GzCallAU.gz_wr_okA.
        apply Forall_cons; [cbn [fst snd]; left; lia|].
        apply Forall_cons; [cbn [fst snd]; right; exists ks; split; [exact INB | lia]|].
        apply Forall_cons; [cbn [fst snd]; right; exists ks; split; [exact INB | lia]|].
        apply Forall_nil.
      - apply Forall_cons; [cbn [fst snd]; left; lia|].
        apply Forall_cons; [cbn [fst snd]; right; intros a Ha; left; lia|].
        apply Forall_cons; [cbn [fst snd]; right; intros a Ha; left; lia|].
        apply Forall_nil. }
    split.
    { exact (gzrepA_after_nomsg gz_defrep gz_infrep m m' _ p g pa ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
               FDH FIH Hrep Em Hrest LL1 LL2 LL3 LL4 WM KP Hc'). }
    split; [unfold GzStateBlkA.gz_in_heapA; rewrite (gzc_after_blksAU g Em); exact HIH|].
    split; [intros x e k _ _ Hk; exact (LibBlkMapA.bmapA_In _ _ _ _ Hk)|].
    split.
    { intros a Ha Hn. apply MU. rewrite wa_unsigned by lia. cbn [outside]. repeat split; try exact I; lia. }
    split; [| intros b _ _; reflexivity].
    intros b k a Hb _ Hk Hr. destruct KP as (K1 & _).
    apply K1; [right; exists b, k; split; [exact Hb|]; split; [exact Hk | exact Hr]|].
    pose proof (Hap b k Hb Hk). unfold GzStateP.gz_state_w. lia.
  Qed.

   
   
   
  

  #[local] Abbreviation cli LBs sp m m' := (apresS LBs sp (fun _ : Z => False) m m').
  Hypothesis K_RAUXV : GzCallAU.GZA_RAUXV_KEEP apresS rauxv_okA.
  Hypothesis K_SCHED : GzCallAU.GZA_SCHED_KEEP apresS sched_rep.
  Hypothesis K_SYS : GzCallAU.GZA_SYS_KEEP apresS sys_cellsA.
  Hypothesis K_ERRNO : GzCallAU.GZA_ERRNO_KEEP psegsAUS apresS errno_addrA RATPA.
  Hypothesis K_RT : GzCallAU.GZA_RT_HEAP AHEAPS rt_cellsS.
  Hypothesis K_GLOB : GzCallAU.GZA_GLOB_KEEP apresS glob_shzS.
  Hypothesis K_STKSH : @GzCallAU.GZA_STKSH_KEEP rc psegsAUS apresS.
  Hypothesis A_TRANS : GzCallAU.GZA_APRES_TRANS apresS.
  Hypothesis A_MONO : GzCallAU.GZA_APRES_MONO apresS.
  Hypothesis A_DROP : GzCallAU.GZA_APRES_DROP AHEAPS apresS.
  Hypothesis A_BRIDGE : forall LBs sp (X : Z -> Prop) (m m' : mem),
    AMalloc_iface.aheap_pres (AMalloc_iface.aci AI) LBs sp m m' -> apresS LBs sp X m m'.
  Hypothesis H_ROW : forall L : alayout, atraces_okS L ->
    In [ABase.AFREE_PC; AddrAUS.f_gzclearerr + 212] (ABase.al_U L).

   
  Lemma implMDA_prefixS : forall {A} RNG (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.M PStateA A) s Q ms,
    ExecF.evtF psegsAUS RNG (fun ms' => ImplA.implMDA RNG c s Q ms') ms -> ImplA.implMDA RNG c s Q ms.
  Proof.
    intros A RNG c s Q ms H. rewrite ZliftSKitA.implMDA_is_implMF.
    eapply ZliftSKitF.implMF_evt; [exact H|]. intros ms' H'. rewrite <- ZliftSKitA.implMDA_is_implMF. exact H'.
  Qed.

  

  Lemma gzclearerr_free_headAU : forall (L : alayout) (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
      (FK : list ablock) (p : Z) (g : gzst) (lo B : Z) (b : N) (pm : aptrA) (ma nm : Z)
      (pa ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
      (Q : gzst * DSA -> PStateA -> footprint -> machine_state -> Prop),
    bv_unsigned a0 = p -> 0 < p ->
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    call_preA DSTK GzClearerrSAU.GZCLEARERR_TICKS_SAU L RNG m st d LB LBL FK ra sp tp fc lo B ->
    GzqS.gz_valid g = true -> gz_msg_freed (GzqS.gz_clearerr_eof g) = Some b ->
    bmapA (DState.d_blocks d) LBL b = Some (pm, ma, nm) ->
    rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    (forall (st' : PStateA) (RNG' : footprint)
            (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m2 m3 : mem) (j8 : list byte),
       munch [(bv_unsigned sp - 48, bv_unsigned sp); (p + 88, p + 96); (p + 120, p + 136)] m m2 ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m2 ->
       rw_cells psegsAUS m2 (bv_unsigned sp + -48) [CB 8 j8; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
       rw_cells psegsAUS m2 p
         (GzStateP.gz_cells (GzqS.gz_clearerr_eof g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       AHEAPS L RNG (ModelA.psa_m st) (GzCallAU.gz_blocksA LB LBL FK) m2 ->
       AFpZone.fpk L RNG RNG' -> ModelA.psa_so st' = ModelA.psa_so st ->
       mem_inv psegsAUS m3 -> stk psegsAUS m3 lo (bv_unsigned sp - 48) ->
       AMalloc_iface.aheap_pres (AMalloc_iface.aci AI) (ABase.lb_remove pm (GzCallAU.gz_blocksA LB LBL FK))
         (bv_unsigned sp - 48) m2 m3 ->
       AHEAPS L RNG' (ModelA.psa_m st') (ABase.lb_remove pm (GzCallAU.gz_blocksA LB LBL FK)) m3 ->
       ExecF.evtF psegsAUS RNG'
         (Q (gzc_afterAU g, DState.sd_blocks d (ZHooksD.blk_remove b (DState.d_blocks d))) st' RNG')
         (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzclearerr + 212)) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2'
                  (Z_to_bv 64 (p + 120)) (Z_to_bv 64 (p + 128)) a0' a1' a2' a3' a4' a5' a6' a7'
                  (Z_to_bv 64 SHB) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 16)) s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (Z_to_bv 64 (AddrAUS.f_gzclearerr + 212)) fc None m3 (seg_rom psegsAUS))) ->
    ImplA.implMDA RNG
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (fun hk => GzqM.gzclearerr_hm hk g) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzclearerr) fc None m (seg_rom psegsAUS)).
  Proof.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL FK p g lo B b pm ma nm pa ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Q
      Ha0 Hp Hrep HIH Hpre GV HF Hkm Hc K.
    apply (proj2 (ZliftSKitA.zliftS_unfoldA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0 _ d (gzc_afterAU g) _
                    st Q _ (gzc_free_runAU ZHooksD.G0 g d b GV HF))).
    cbn [ZHooksS.gs_log rev app].
    destruct (gzc_entryAU L RNG m st d LB LBL FK ra sp tp fc lo B p g Hpre Hrep HIH)
      as (MI & ST & LO48 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO. pose proof dstk_ge as DG.
    destruct Hrep as (pa0 & ma0 & ia0 & oa0 & nx0 & st00 & jk0 & hw0 & ef0 & rs0 & fn0 & ni0 & no0 & ao0 & q1 & q2 & q3
                      & q4 & Hs & _ & _ & _ & _ & _ & Hrg & _ & _ & Hmd & _ & BLK).
    destruct Hpre as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                      (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct P15 as (F1 & _).
    unfold GzCallAU.GZA_PAGE in P9.
    assert (Herr : gz_err g <> Z_MEM_ERROR).
    { unfold gz_msg_freed, GzqS.gz_clearerr_eof in HF.
      destruct (gz_mode g =? GZ_READ); cbn [gz_msg gz_err gz_set_past gz_set_eof] in HF;
        (destruct (gz_msg g) as [|b0 s]; [discriminate HF|];
         destruct (Z.eqb_spec (gz_err g) Z_MEM_ERROR); [discriminate HF| assumption]). }
    assert (ER : - 2 ^ 31 <= gz_err g < 2 ^ 31) by (unfold gz_ranges, gz_s32 in Hrg; tauto).
    assert (HA0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    pose proof (LibBlkMapA.bmapA_In _ _ _ _ Hkm) as INm.
    assert (INBm : In (GzCallAU.to_ablockS (pm, ma, nm)) (GzCallAU.gz_blocksA LB LBL FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact INm).
    destruct (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ P1 INBm) as (MB1 & MB2 & MB3).
    cbn [GzCallAU.to_ablockS ABase.ab_addr ABase.ab_size fst snd] in MB1, MB2, MB3.
    assert (I0 : 0 < ABase.AIMG_HI) by (vm_compute; reflexivity).
    destruct Hs as (ks & Hks & Hka & Hkz).
    assert (INS : In ks LBL).
    { destruct HIH as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk0 & Hin0).
      rewrite Hks in Hk0. injection Hk0 as <-. exact Hin0. }
    assert (INBs : In (GzCallAU.to_ablockS ks) (GzCallAU.gz_blocksA LB LBL FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact INS).
    assert (S47 : bv_unsigned sp <= 2 ^ 47) by lia.
    assert (RAV : 4096 <= AddrAUS.f_gzclearerr + 212 < 2 ^ 47) by (vm_compute; split; [discriminate| reflexivity]).
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp - 48)
      by (rewrite unsigned_lit by lia; lia).
    assert (URA : bv_unsigned (Z_to_bv 64 (AddrAUS.f_gzclearerr + 212)) = AddrAUS.f_gzclearerr + 212)
      by (apply unsigned_lit; lia).
    assert (US0 : bv_unsigned (Z_to_bv 64 (p + 120)) = p + 120) by (apply unsigned_lit; lia).
    apply implMDA_prefixS.
    eapply (GzClearerrWalkSAU.gzc_entry_to_freeAU RNG _ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5
              s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
              HA0 Hp ltac:(lia) Hmd ltac:(lia) Herr ER Hc MI ST LO48 LOA FSTK FIMG SB BLK FPA SEP).
    intros m2 j8 MU1 WM1 MI2 ST2 FR2 Hc2. apply ExecF.evtF_done.
    assert (HA2 : AHEAPS L RNG (ModelA.psa_m st) (GzCallAU.gz_blocksA LB LBL FK) m2).
    { apply (W_AHEAP L RNG _ _ m m2 lo (bv_unsigned sp) _ P1 P9 S47 MU1 WM1).
      unfold GzCallAU.gz_wr_okA.
      apply Forall_cons; [cbn [fst snd]; left; lia|].
      apply Forall_cons; [cbn [fst snd]; right; exists ks; split; [exact INBs | lia]|].
      apply Forall_cons; [cbn [fst snd]; right; exists ks; split; [exact INBs | lia]|].
      apply Forall_nil. }
    eapply (GzFreeStepSAU.gz_free_stepA AI RESV L RNG _ _ gp tp
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              F fc m2 st d (GzCallAU.gz_blocksA LB LBL FK) b pm nm ma nm lo []).
    - exact (LibBlkMapKeepA.bmapA_lookup _ _ _ _ P2 Hkm).
    - exact HA2.
    - exact INBm.
    - exact MI2.
    - rewrite USP. exact ST2.
    - lia.
    - rewrite USP. unfold GzClearerrSAU.GZCLEARERR_STACK_SAU in LD. lia.
    - exact X1.
    - reflexivity.
    - rewrite USP. lia.
    - rewrite USP, US0. lia.
    - rewrite URA. exact (H_ROW L X13).
    - exact F1.
    - rewrite URA. lia.
    - rewrite URA. unfold ABase.AFREE_PC. vm_compute. discriminate.
    - rewrite USP. revert X2. generalize (bv_unsigned sp). intros z Hz. Z.div_mod_to_equations. lia.
    - intros st' RNG' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m3 FPK SOE MI3 ST3 HPR HA3.
      rewrite USP in ST3, HPR.
      cbn [ZHooksD.replayD].
      match goal with |- ImplA.implMDA ?R _ ?s ?Q0 ?ms0 =>
        change (ExecF.evtF psegsAUS R
                  (Q0 (gzc_afterAU g,
                       ZliftSKitP.zexit
                         (ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d)
                            (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) [ZHooksD.ZF b])
                         (DState.sd_blocks d (ZHooksD.blk_remove b (DState.d_blocks d)))) s R) ms0)
      end.
      rewrite zexit_blocksA.
      rewrite (ret_pc_even (AddrAUS.f_gzclearerr + 212) ltac:(lia) ltac:(vm_compute; reflexivity)).
      exact (K st' RNG' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m2 m3 j8
               MU1 WM1 FR2 Hc2 HA2 FPK SOE MI3 ST3 HPR HA3).
  Qed.

  

  Lemma gzc_free_m3AU : forall (L : alayout) (RNG RNG' : footprint) (st st' : PStateA) (m m2 m3 : mem) (d : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (ra sp tp : word) (fc : bv 32) (lo B p : Z) (g : gzst)
      (b : N) (s : list Z) (pm : aptrA) (ma nm : Z) (cs fr : list cell),
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    call_preA DSTK GzClearerrSAU.GZCLEARERR_TICKS_SAU L RNG m st d LB LBL FK ra sp tp fc lo B ->
    gz_msg g = GzMsg b s ->
    bmapA (DState.d_blocks d) LBL b = Some (pm, ma, nm) ->
    munch [(bv_unsigned sp - 48, bv_unsigned sp); (p + 88, p + 96); (p + 120, p + 136)] m m2 ->
    Z.of_nat (cells_size cs) = 248 -> Z.of_nat (cells_size fr) = 48 ->
    rw_cells psegsAUS m2 p cs -> rw_cells psegsAUS m2 (bv_unsigned sp + -48) fr ->
    AHEAPS L RNG (ModelA.psa_m st) (GzCallAU.gz_blocksA LB LBL FK) m2 ->
    AFpZone.fpk L RNG RNG' ->
    AMalloc_iface.aheap_pres (AMalloc_iface.aci AI) (ABase.lb_remove pm (GzCallAU.gz_blocksA LB LBL FK))
      (bv_unsigned sp - 48) m2 m3 ->
    AHEAPS L RNG' (ModelA.psa_m st') (ABase.lb_remove pm (GzCallAU.gz_blocksA LB LBL FK)) m3 ->
    ABase.lb_remove pm (GzCallAU.gz_blocksA LB LBL FK)
      = GzCallAU.gz_blocksA LB (LibBlkMapA.lremA b (DState.d_blocks d) LBL) FK
    /\ (exists ks, bmapA (ZHooksD.blk_remove b (DState.d_blocks d)) (LibBlkMapA.lremA b (DState.d_blocks d) LBL)
                     (gz_self g) = Some ks
                   /\ bmapA (DState.d_blocks d) LBL (gz_self g) = Some ks
                   /\ LibBlkMapA.ab3_addr ks = p /\ 248 <= LibBlkMapA.ab3_size ks)
    /\ rw_cells psegsAUS m3 p cs /\ rw_cells psegsAUS m3 (bv_unsigned sp + -48) fr
    /\ gz_blkA m3 p /\ gz_fpA RNG' p
    /\ rng RNG' lo (bv_unsigned sp - lo) /\ rng RNG' AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)
    /\ (forall a, p <= a < p + 248 ->
          m3 (wa a) = m2 (wa a) /\ m3 (wa (shadow_of a)) = m (wa (shadow_of a))
          /\ (wview psegsAUS m2 (wa a) <> None -> wview psegsAUS m3 (wa a) <> None)).
  Proof.
    intros L RNG RNG' st st' m m2 m3 d LB LBL FK ra sp tp fc lo B p g b s pm ma nm cs fr
      Hrep HIH Hpre Em Hkm MU1 SZC SZF Hc2 FR2 HA2 FPK HPR HA3.
    destruct (gzc_entryAU L RNG m st d LB LBL FK ra sp tp fc lo B p g Hpre Hrep HIH)
      as (MI & ST & LO48 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO.
    destruct Hrep as (pa0 & ma0 & ia0 & oa0 & nx0 & st00 & jk0 & hw0 & ef0 & rs0 & fn0 & ni0 & no0 & ao0 & q1 & q2 & q3
                      & q4 & Hs & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hap & BLK).
    destruct Hpre as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                      (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    assert (S47 : bv_unsigned sp <= 2 ^ 47) by lia.
     
    pose proof (GzFreeListSAU.lb_remove_lremS (DState.d_blocks d) LBL b (pm, ma, nm) LB FK P2 Hkm
                  (AMalloc_iface.AI_hb_ids AI _ _ _ _ _ HA2)) as ELB.
    cbn [fst] in ELB. rewrite ELB in HPR, HA3.
     
    pose proof Hs as Hs0. destruct Hs0 as (ks & Hks & Hka & Hkz).
    assert (NEB : gz_self g <> b).
    { intros E. apply (GzLeafStateAU.owned_not_selfA _ g p b Hap Hs (GzStateP.in_owned_msg g b s Em)). symmetry. exact E. }
    pose proof (LibBlkMapA.bmapA_rem b (DState.d_blocks d) LBL (gz_self g) P3 NEB P2) as Hks'. rewrite Hks in Hks'.
    assert (INS : In ks LBL) by exact (LibBlkMapA.bmapA_In _ _ _ _ Hks).
    assert (INS' : In ks (LibBlkMapA.lremA b (DState.d_blocks d) LBL)) by exact (LibBlkMapA.bmapA_In _ _ _ _ Hks').
    assert (INBs : In (GzCallAU.to_ablockS ks) (GzCallAU.gz_blocksA LB LBL FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact INS).
    assert (INBs' : In (GzCallAU.to_ablockS ks) (GzCallAU.gz_blocksA LB (LibBlkMapA.lremA b (DState.d_blocks d) LBL) FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact INS').
    destruct (L4 _ _ _ _ _ ks HA3 INBs') as (R1 & R2).
    destruct ks as [[pk Ak] nk]. cbn [LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd] in Hka, Hkz, R1, R2.
    subst Ak.
    assert (NL : Z.of_nat (nshz p 248) <= Z.of_nat (nshz p nk)).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    apply (fun H => ExecF.rng_sub RNG' p nk p 248 H (Z.le_refl p) ltac:(lia)) in R1.
    apply (fun H => ExecF.rng_sub RNG' (shadow_of p) (Z.of_nat (nshz p nk)) (shadow_of p)
                      (Z.of_nat (nshz p 248)) H (Z.le_refl _) ltac:(lia)) in R2.
     
    destruct BLK as (AL & SZ & RV).
    pose proof (gzc_keepAU m m2 _ p g (LB ++ LBL) lo (bv_unsigned sp) MU1 (gzc_in_heap_appAU _ g LB LBL HIH) HB Hap RV
                  HP0 HPB LOA ltac:(lia)) as (_ & KSH & _).
     
    assert (PB : forall a, p <= a < p + 248 ->
              m3 (wa a) = m2 (wa a) /\ m3 (wa (shadow_of a)) = m (wa (shadow_of a))
              /\ (wview psegsAUS m2 (wa a) <> None -> wview psegsAUS m3 (wa a) <> None)).
    { intros a Ha.
      destruct (GzFreeStepSAU.gz_pres_blockA AI L RNG _ _ m2 _ _ m2 m3 (GzCallAU.to_ablockS (pk, p, nk)) a
                  HA2 INBs INBs' HPR ltac:(cbn [GzCallAU.to_ablockS ABase.ab_addr ABase.ab_size fst snd]; lia))
        as (E1 & W1).
      split; [exact E1|]. split; [| exact W1].
      rewrite (GzFreeStepSAU.gz_blk_shadow_sameA AI L RNG _ _ m2 L RNG' _ _ m3 pk p nk a HA2 HA3 INBs INBs'
                 ltac:(lia)).
      apply KSH. left. exact Ha. }
    split; [exact ELB|].
    split; [exists (pk, p, nk); split; [exact Hks'|]; split; [exact Hks|]; split; [reflexivity| exact Hkz]|].
    split.
    { apply (GzLeafKeepAU.rw_cells_agree_wkA m2 m3 p cs Hc2).
      - intros a Ha Hw. cbv beta in Ha. rewrite SZC in Ha. exact (proj2 (proj2 (PB a Ha)) Hw).
      - intros a Ha. rewrite SZC in Ha. exact (proj1 (PB a Ha)). }
    assert (PS : forall a, bv_unsigned sp - 48 <= a < bv_unsigned sp ->
              m3 (wa a) = m2 (wa a) /\ (wview psegsAUS m2 (wa a) <> None -> wview psegsAUS m3 (wa a) <> None)).
    { intros a Ha. unfold AMalloc_iface.aheap_pres in HPR. apply HPR; [lia|].
      unfold AMalloc_iface.aclient_addr. left. lia. }
    split.
    { apply (GzLeafKeepAU.rw_cells_agree_wkA m2 m3 _ fr FR2).
      - intros a Ha Hw. cbv beta in Ha. rewrite SZF in Ha. exact (proj2 (PS a ltac:(lia)) Hw).
      - intros a Ha. rewrite SZF in Ha. exact (proj1 (PS a ltac:(lia))). }
    split.
    { split; [exact AL|]. split; [| exact RV].
      apply (GzLeafStateAU.shz0_agreeA psegsAUS m m3 p 248 HP0 ltac:(lia) SZ). intros x Hx. exact (proj1 (proj2 (PB x Hx))). }
    split; [exact (conj R1 R2)|].
    split; [exact (AFpZone.rng_fpk L RNG RNG' _ _ FPK FSTK (AFpZone.zapart_atop L _ _ LOA))|].
    split; [| exact PB].
    apply (AFpZone.rng_fpk L RNG RNG' _ _ FPK FIMG). apply AFpZone.zapart_img. unfold ABase.AIMG_HI. lia.
  Qed.

   
  Hypothesis S_BLOCKS : GzCallAU.GZA_SCHED_BLOCKS sched_rep.

   
  Lemma gzc_free_callpostAU : forall (L : alayout) (RNG RNG' : footprint) (m m2 m3 m' : mem) (st st' : PStateA)
      (d : DSA) (LB LBL : list ablk3) (FK : list ablock) (ra sp tp : word) (fc : bv 32) (lo B p : Z) (g : gzst)
      (b : N) (pm : aptrA) (ma nm : Z) (ks : ablk3),
    call_preA DSTK GzClearerrSAU.GZCLEARERR_TICKS_SAU L RNG m st d LB LBL FK ra sp tp fc lo B ->
    In b (gz_blks g) -> b <> gz_self g ->
    bmapA (DState.d_blocks d) LBL b = Some (pm, ma, nm) ->
    In (GzCallAU.to_ablockS ks) (GzCallAU.gz_blocksA LB LBL FK) ->
    In (GzCallAU.to_ablockS ks) (GzCallAU.gz_blocksA LB (LibBlkMapA.lremA b (DState.d_blocks d) LBL) FK) ->
    LibBlkMapA.ab3_addr ks = p -> 248 <= LibBlkMapA.ab3_size ks -> 0 <= p ->
    munch [(bv_unsigned sp - 48, bv_unsigned sp); (p + 88, p + 96); (p + 120, p + 136)] m m2 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m2 ->
    AHEAPS L RNG (ModelA.psa_m st) (GzCallAU.gz_blocksA LB LBL FK) m2 ->
    AFpZone.fpk L RNG RNG' ->
    AMalloc_iface.aheap_pres (AMalloc_iface.aci AI) (ABase.lb_remove pm (GzCallAU.gz_blocksA LB LBL FK))
      (bv_unsigned sp - 48) m2 m3 ->
    AHEAPS L RNG' (ModelA.psa_m st') (GzCallAU.gz_blocksA LB (LibBlkMapA.lremA b (DState.d_blocks d) LBL) FK) m3 ->
    munch [(p + 120, p + 136)] m3 m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m3 m' ->
    mem_inv psegsAUS m' -> stk psegsAUS m' lo (bv_unsigned sp) ->
    call_postA DSTK sp tp L RNG LB LBL FK (GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) LBL) p g) lo m st'
      (DState.sd_blocks d (ZHooksD.blk_remove b (DState.d_blocks d))) m'
      (LibBlkMapA.lremA b (DState.d_blocks d) LBL) fc B RNG'.
  Proof.
    intros L RNG RNG' m m2 m3 m' st st' d LB LBL FK ra sp tp fc lo B p g b pm ma nm ks
      Hpre Hbin Hbne Hkm INBs INBs' Hka Hkz HP0 MU1 WM1 HA2 FPK HPR HA3 MU3 WM3 MI' ST'.
    destruct Hpre as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                      (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct (L1 _ _ _ _ _ _ P6) as (SC & _ & LD).
    assert (S47 : bv_unsigned sp <= 2 ^ 47) by lia.
    assert (LA : ATOP <= lo) by (unfold GzCallAU.GZA_PAGE in P9; lia).
    pose proof dstk_ge as DG.
    assert (HBD : forall b0, In b0 (GzCallAU.gz_blocksA LB LBL FK) -> ABase.ab_addr b0 + ABase.ab_size b0 <= ATOP)
      by (intros b0 Hb0; exact (proj2 (proj2 (L3 _ _ _ _ _ _ P1 Hb0)))).
    pose proof (LibBlkMapA.bmapA_In _ _ _ _ Hkm) as INm.
    assert (INBm : In (GzCallAU.to_ablockS (pm, ma, nm)) (GzCallAU.gz_blocksA LB LBL FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact INm).
    set (W1 := [(bv_unsigned sp - 48, bv_unsigned sp); (p + 88, p + 96); (p + 120, p + 136)]) in *.
    set (W3 := [(p + 120, p + 136)]) in *.
    assert (WOK1 : GzCallAU.gz_wr_okA (GzCallAU.gz_blocksA LB LBL FK) lo (bv_unsigned sp) W1).
    { unfold GzCallAU.gz_wr_okA, W1.
      apply Forall_cons; [cbn [fst snd]; left; lia|].
      apply Forall_cons; [cbn [fst snd]; right; exists ks; split; [exact INBs | lia]|].
      apply Forall_cons; [cbn [fst snd]; right; exists ks; split; [exact INBs | lia]|].
      apply Forall_nil. }
    assert (WOK3 : GzCallAU.gz_wr_okA (GzCallAU.gz_blocksA LB (LibBlkMapA.lremA b (DState.d_blocks d) LBL) FK) lo
                     (bv_unsigned sp) W3).
    { unfold GzCallAU.gz_wr_okA, W3.
      apply Forall_cons; [cbn [fst snd]; right; exists ks; split; [exact INBs' | lia]|]. apply Forall_nil. }
    pose proof (A_BRIDGE _ _ (fun _ : Z => False) m2 m3 HPR) as CLI.
     
    pose proof (W_RAUXV L RNG _ _ m m2 lo (bv_unsigned sp) W1 B P4 P1 P9 S47 P5 MU1 WM1 WOK1) as R2.
    assert (SPB : bv_unsigned sp - 48 <= B) by lia.
    pose proof (K_RAUXV _ _ m2 m3 B R2 CLI SPB) as R3.
    pose proof (W_RAUXV L RNG' _ _ m3 m' lo (bv_unsigned sp) W3 B R3 HA3 P9 S47 P5 MU3 WM3 WOK3) as R4.
    pose proof (W_SYS L RNG _ _ m m2 lo (bv_unsigned sp) W1 _ SC P1 P9 S47 MU1 WM1 WOK1) as S2.
    pose proof (K_SYS _ _ m2 m3 _ S2 CLI) as S3.
    pose proof (W_SYS L RNG' _ _ m3 m' lo (bv_unsigned sp) W3 _ S3 HA3 P9 S47 MU3 WM3 WOK3) as S4.
    pose proof (W_ERRNO L RNG _ _ m m2 lo (bv_unsigned sp) W1 tp _ (L2 _ _ _ _ _ P7) P1 P9 S47 X1 MU1 WM1 WOK1) as E2.
    pose proof (K_ERRNO _ _ m2 m3 tp _ E2 CLI X1) as E3.
    pose proof (W_ERRNO L RNG' _ _ m3 m' lo (bv_unsigned sp) W3 tp _ E3 HA3 P9 S47 X1 MU3 WM3 WOK3) as E4.
    pose proof (W_SCHED L RNG _ _ m m2 lo (bv_unsigned sp) W1 d P8 P1 P9 S47 MU1 WM1 WOK1) as D2.
    pose proof (K_SCHED _ _ m2 m3 d D2 CLI) as D3.
    pose proof (W_SCHED L RNG' _ _ m3 m' lo (bv_unsigned sp) W3 d D3 HA3 P9 S47 MU3 WM3 WOK3) as D4.
    pose proof (W_RT L RNG _ _ m m2 lo (bv_unsigned sp) W1 P11 P1 P9 S47 MU1 WM1 WOK1) as T2.
    pose proof (K_RT L L RNG RNG' _ _ _ _ m2 m3 HA2 HA3 T2) as T3.
    pose proof (W_RT L RNG' _ _ m3 m' lo (bv_unsigned sp) W3 T3 HA3 P9 S47 MU3 WM3 WOK3) as T4.
    pose proof (W_GLOB L RNG _ _ m m2 lo (bv_unsigned sp) W1 P12 P1 P9 S47 MU1 WM1 WOK1) as G2.
    pose proof (K_GLOB _ _ m2 m3 G2 CLI) as G3.
    pose proof (W_GLOB L RNG' _ _ m3 m' lo (bv_unsigned sp) W3 G3 HA3 P9 S47 MU3 WM3 WOK3) as G4.
    destruct (W_STKSH L RNG _ _ m m2 lo (bv_unsigned sp) W1 DSTK P13 P14 P1 P9 S47 LD MU1 WM1 WOK1) as (K1a & K1b).
    assert (ASD : ATOP <= bv_unsigned sp - DSTK) by lia.
    destruct (K_STKSH _ _ m2 m3 (bv_unsigned sp) DSTK K1a K1b CLI ASD S47) as (K2a & K2b).
    destruct (W_STKSH L RNG' _ _ m3 m' lo (bv_unsigned sp) W3 DSTK K2a K2b HA3 P9 S47 LD MU3 WM3 WOK3) as (K3a & K3b).
    pose proof (W_AHEAP L RNG' _ _ m3 m' lo (bv_unsigned sp) W3 HA3 P9 S47 MU3 WM3 WOK3) as H4.
    assert (ET : forall X, DState.d_t (DState.sd_blocks d X) = DState.d_t d) by (intros X; destruct d; reflexivity).
    assert (EBk : forall X, DState.d_blocks (DState.sd_blocks d X) = X) by (intros X; destruct d; reflexivity).
    assert (EN : forall X, DState.d_alloc_n (DState.sd_blocks d X) = DState.d_alloc_n d)
      by (intros X; destruct d; reflexivity).
    unfold GzCallAU.gz_call_postA, GzCallAU.gz_xpostA, GzCallAU.gz_dpostA. rewrite ?ET, ?EBk, ?EN.
    split; [| split; [exact X4 | split]].
    - split; [exact FPK|]. split; [exact MI'|]. split; [exact ST'|]. split; [exact R4|]. split; [exact H4|].
      split; [exact (LibBlkMapA.lbl_relA_rem b _ _ P2)|].
      split.
      { apply (A_TRANS _ _ _ m m2 m').
        - apply (W_APRES _ lo (bv_unsigned sp) _ W1 m m2 LA HBD MU1 WM1). unfold W1.
          apply Forall_cons; [cbn [fst snd]; left; lia|].
          apply Forall_cons; [cbn [fst snd]; right; intros a Ha; left; left; lia|].
          apply Forall_cons; [cbn [fst snd]; right; intros a Ha; left; left; lia|].
          apply Forall_nil.
        - apply (A_TRANS _ _ _ m2 m3 m').
          + apply (A_DROP L RNG _ _ m2 pm ma nm _ _ m2 m3 HA2 INBm).
            * intros a Ha. left. right. exists b, (pm, ma, nm).
              split; [exact Hbin|]. split; [exact Hbne|]. split; [exact Hkm| exact Ha].
            * eapply A_MONO; [eapply A_BRIDGE; exact HPR| lia| intros a H; exact H].
          + apply (W_APRES _ lo (bv_unsigned sp) _ W3 m3 m' LA HBD MU3 WM3). unfold W3.
            apply Forall_cons; [cbn [fst snd]; right; intros a Ha; left; left; lia|]. apply Forall_nil. }
      split; [exact S4|]. split; [exact E4|]. split; [exact (S_BLOCKS m' d _ D4)|].
      split.
      { intros k Hk. pose proof (LibBlkMapA.lremA_perm b _ _ _ P2 Hkm) as PM.
        destruct (Permutation.Permutation_in k (Permutation.Permutation_sym PM) Hk) as [E|Hin]; [| left; exact Hin].
        right. subst k. intros a Ha. right. exists b, (pm, ma, nm).
        split; [exact Hbin|]. split; [exact Hbne|]. split; [exact Hkm| exact Ha]. }
      split; [exact T4|]. split; [exact G4|]. split; [exact K3a| exact K3b].
    - rewrite <- LibBlkMapA.bremA_remove. apply LibBlkMapA.NoDup_bremA. exact P3.
    - destruct X11 as (I1 & I2). split; [exact (Forall_blk_removeA _ b _ I1)|].
      rewrite <- LibBlkMapA.bremA_remove. apply LibBlkMapA.NoDup_bremA. exact I2.
  Qed.

  

  Lemma gzc_free_keepAU : forall (L : alayout) (RNG RNG' : footprint) (st st' : PStateA) (m m2 m3 m' : mem) (d : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (lo sp p : Z) (g : gzst) (b : N) (s : list Z),
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    (forall k, In k (LB ++ LBL) ->
       0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) ->
    GzStateBlkA.gz_apartA (bmapA (DState.d_blocks d) LBL) g p -> amem_rng p 248 -> 0 <= p -> p + 248 <= ATOP ->
    ATOP <= lo -> lo <= sp - 48 ->
    gz_msg g = GzMsg b s ->
    LibBlkMapA.lbl_relA (DState.d_blocks d) LBL -> List.NoDup (map fst (DState.d_blocks d)) ->
    munch [(sp - 48, sp); (p + 88, p + 96); (p + 120, p + 136)] m m2 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m2 ->
    AHEAPS L RNG (ModelA.psa_m st) (GzCallAU.gz_blocksA LB LBL FK) m2 ->
    AMalloc_iface.aheap_pres (AMalloc_iface.aci AI)
      (GzCallAU.gz_blocksA LB (LibBlkMapA.lremA b (DState.d_blocks d) LBL) FK) (sp - 48) m2 m3 ->
    AHEAPS L RNG' (ModelA.psa_m st') (GzCallAU.gz_blocksA LB (LibBlkMapA.lremA b (DState.d_blocks d) LBL) FK) m3 ->
    (forall a, p <= a < p + 248 ->
       m3 (wa a) = m2 (wa a) /\ m3 (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAUS m2 (wa a) <> None -> wview psegsAUS m3 (wa a) <> None)) ->
    munch [(p + 120, p + 136)] m3 m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m3 m' ->
    GzLeafKeepAU.gz_wkeepA
      (fun a => p <= a < p + 248
                \/ GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d) LBL) (GzStateBlkA.gz_ownedA (gzc_afterAU g)) a)
      m m'
    /\ GzLeafRebuildAU.gz_stw_keepA (bmapA (DState.d_blocks d) LBL) p (gzc_afterAU g) m m'.
  Proof.
    intros L RNG RNG' st st' m m2 m3 m' d LB LBL FK lo sp p g b s
      HIH HB Hap RV HP0 HPB LOA LO48 Em P2 P3 MU1 WM1 HA2 HPR HA3 PB MU3 WM3.
    pose proof (gzc_keepAU m m2 _ p g (LB ++ LBL) lo sp MU1 (gzc_in_heap_appAU _ g LB LBL HIH) HB Hap RV
                  HP0 HPB LOA LO48) as (K1a & K1s & K1f).
    assert (MU3' : munch [(sp - 48, sp); (p + 88, p + 96); (p + 120, p + 136)] m3 m').
    { intros x Hx. apply MU3. cbn [outside] in Hx |- *. destruct Hx as (_ & _ & H3 & _). split; [exact H3| exact I]. }
    pose proof (gzc_keepAU m3 m' _ p g (LB ++ LBL) lo sp MU3' (gzc_in_heap_appAU _ g LB LBL HIH) HB Hap RV
                  HP0 HPB LOA LO48) as (K3a & K3s & K3f).
    assert (OW : forall b0 k, In b0 (GzStateBlkA.gz_ownedA (gzc_afterAU g)) ->
              bmapA (DState.d_blocks d) LBL b0 = Some k ->
              In b0 (GzStateBlkA.gz_ownedA g)
              /\ m3 (wa (shadow_of (LibBlkMapA.ab3_addr k))) = m2 (wa (shadow_of (LibBlkMapA.ab3_addr k)))
              /\ (forall a, LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
                    m3 (wa a) = m2 (wa a) /\ m3 (wa (shadow_of a)) = m2 (wa (shadow_of a))
                    /\ (wview psegsAUS m2 (wa a) <> None -> wview psegsAUS m3 (wa a) <> None))).
    { intros b0 k Hb0 Hk.
      assert (Hbb : In b0 (gz_blks (gzc_afterAU g)))
        by (change (gz_blks (gzc_afterAU g)) with (gz_self (gzc_afterAU g) :: GzStateBlkA.gz_ownedA (gzc_afterAU g));
            right; exact Hb0).
      destruct HIH as (ND & _ & _). destruct (gzc_after_keptAU g b s b0 Em ND Hbb) as (NEb & _).
      pose proof (GzStateRebuildP.owned_same_blocks g (gzc_afterAU g) (gzc_after_sameAU g) b0 Hb0) as OSb.
      pose proof (LibBlkMapA.bmapA_In _ _ _ _ Hk) as INk.
      pose proof (LibBlkMapA.bmapA_rem b (DState.d_blocks d) LBL b0 P3 NEb P2) as Hk'. rewrite Hk in Hk'.
      pose proof (LibBlkMapA.bmapA_In _ _ _ _ Hk') as INk'.
      assert (INB : In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK))
        by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact INk).
      assert (INB' : In (GzCallAU.to_ablockS k)
                       (GzCallAU.gz_blocksA LB (LibBlkMapA.lremA b (DState.d_blocks d) LBL) FK))
        by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact INk').
      destruct k as [[pk Ak] nk]. cbn [LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd].
      destruct (AMalloc_iface.AI_block AI _ _ _ _ _ _ _ _ HA2 INB) as (N1 & _). cbn [fst snd] in N1.
      split; [exact OSb|]. split.
      - apply (GzFreeStepSAU.gz_blk_shadow_sameA AI L RNG _ _ m2 L RNG' _ _ m3 pk Ak nk Ak HA2 HA3 INB INB'). lia.
      - intros a Hr.
        destruct (GzFreeStepSAU.gz_pres_blockA AI L RNG _ _ m2 _ _ m2 m3 (GzCallAU.to_ablockS (pk, Ak, nk)) a
                    HA2 INB INB' HPR ltac:(cbn [GzCallAU.to_ablockS ABase.ab_addr ABase.ab_size fst snd]; lia))
          as (E1 & W1).
        split; [exact E1|]. split; [| exact W1].
        exact (GzFreeStepSAU.gz_blk_shadow_sameA AI L RNG _ _ m2 L RNG' _ _ m3 pk Ak nk a HA2 HA3 INB INB' Hr). }
    split.
    - intros a [Hp|(b0 & k & Hb0 & Hk & Hr)] Hw.
      + apply WM3. apply (proj2 (proj2 (PB a Hp))). apply WM1. exact Hw.
      + destruct (OW b0 k Hb0 Hk) as (_ & _ & OA). apply WM3. apply (proj2 (proj2 (OA a Hr))). apply WM1. exact Hw.
    - split; [| split].
      + intros a [Hp|(b0 & k & Hb0 & Hk & Hr)] Hw.
        * rewrite (K3a a (or_introl Hp) Hw), (proj1 (PB a Hp)). exact (K1a a (or_introl Hp) Hw).
        * destruct (OW b0 k Hb0 Hk) as (OSb & _ & OA).
          assert (GF : GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d) LBL) (GzStateBlkA.gz_ownedA g) a)
            by (exists b0, k; split; [exact OSb|]; split; [exact Hk| exact Hr]).
          rewrite (K3a a (or_intror GF) Hw), (proj1 (OA a Hr)). exact (K1a a (or_intror GF) Hw).
      + intros a [Hp|(b0 & k & Hb0 & Hk & Hr)].
        * rewrite (K3s a (or_introl Hp)). exact (proj1 (proj2 (PB a Hp))).
        * destruct (OW b0 k Hb0 Hk) as (OSb & _ & OA).
          assert (GF : GzStateBlkA.gz_blks_fpA (bmapA (DState.d_blocks d) LBL) (GzStateBlkA.gz_ownedA g) a)
            by (exists b0, k; split; [exact OSb|]; split; [exact Hk| exact Hr]).
          rewrite (K3s a (or_intror GF)), (proj1 (proj2 (OA a Hr))). exact (K1s a (or_intror GF)).
      + intros b0 k Hb0 Hk. destruct (OW b0 k Hb0 Hk) as (OSb & OF & _).
        rewrite (K3f b0 k OSb Hk), OF. exact (K1f b0 k OSb Hk).
  Qed.

   
  Lemma gzclearerr_free_routeAU : forall (L : alayout) (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
      (FK : list ablock) (p : Z) (g : gzst) (lo B : Z) (b : N),
    bv_unsigned a0 = p -> 0 < p ->
    repA m (bmapA (DState.d_blocks d) LBL) p g ->
    GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
    call_preA DSTK GzClearerrSAU.GZCLEARERR_TICKS_SAU L RNG m st d LB LBL FK ra sp tp fc lo B ->
    GzqS.gz_valid g = true -> gz_msg_freed (GzqS.gz_clearerr_eof g) = Some b ->
    ImplA.implMDA RNG
      (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0 (fun hk => GzqM.gzclearerr_hm hk g) d) st
      (GzClearerrSAU.gzclearerr_postSAU AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
         rt_cellsS glob_shzS gz_defrep gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L RNG d LB LBL
         FK lo p B g m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzclearerr) fc None m (seg_rom psegsAUS)).
  Proof.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL FK p g lo B b Ha0 Hp Hrep HIH Hpre GV HF.
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc & LL1 & LL2 & LL3 & LL4 & Hrg & Hrest & Hbf & Hmd & Hap & BLK).
    assert (EM : exists s, gz_msg g = GzMsg b s).
    { unfold gz_msg_freed, GzqS.gz_clearerr_eof in HF.
      destruct (gz_mode g =? GZ_READ); cbn [gz_msg gz_err gz_set_past gz_set_eof] in HF;
        (destruct (gz_msg g) as [|b0 s]; [discriminate HF|];
         destruct (Z.eqb_spec (gz_err g) Z_MEM_ERROR); [discriminate HF|];
         injection HF as EB; subst b0; exists s; reflexivity). }
    destruct EM as (s & Em).
    pose proof Hrest as Hrest0. destruct Hrest0 as (_ & _ & _ & Hmsg & _).
    unfold GzLeafStateAU.msg_okA in Hmsg. rewrite Em in Hmsg.
    destruct Hmsg as (_ & (km & Hkm & Hkma & _) & _ & _).
    destruct km as [[pm Am] nm]. cbn [LibBlkMapA.ab3_addr fst snd] in Hkma. subst Am.
    destruct (gzc_entryAU L RNG m st d LB LBL FK ra sp tp fc lo B p g Hpre Hrep HIH)
      as (MI & ST & LO48 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof (@ATOP_hi rc) as AHI. pose proof dstk_ge as DG.
    pose proof Hpre as Hpre0.
    destruct Hpre0 as [(P1 & P2 & P3 & P4 & P5 & P6) (X1 & X2 & X3 & X4 & X5 & X6)].
    assert (S47 : bv_unsigned sp <= 2 ^ 47) by lia.
    pose proof BLK as (_ & _ & RV).
    assert (Hbin : In b (gz_blks g))
      by (change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g); right;
          exact (GzStateP.in_owned_msg g b s Em)).
    assert (Hbne : b <> gz_self g)
      by exact (GzLeafStateAU.owned_not_selfA _ g p b Hap Hs (GzStateP.in_owned_msg g b s Em)).
    assert (SZC : forall g0 ma0, Z.of_nat (cells_size (GzStateP.gz_cells g0 pa ma0 ia oa nx st0 jk hw ef rs fn ni no ao
                                                        pad1 pad2 zr1 zr2)) = 248).
    { intros g0 ma0. cbn [GzStateP.gz_cells cells_size csize GzStateP.c4 GzStateP.c8]. lia. }
    assert (SZF : forall j, Z.of_nat (cells_size [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]) = 48)
      by (intros j; reflexivity).
    eapply (gzclearerr_free_headAU L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
              s10 s11 t3 t4 t5 t6 F fc m st d LB LBL FK p g lo B b pm ma nm pa ia oa nx st0 jk hw ef rs fn ni no ao
              pad1 pad2 zr1 zr2 _ Ha0 Hp Hrep HIH Hpre GV HF Hkm Hc).
    intros st' RNG' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m2 m3 j8 MU1 WM1 FR2 Hc2 HA2 FPK SOE
      MI3 ST3 HPR0 HA30.
    destruct (gzc_free_m3AU L RNG RNG' st st' m m2 m3 d LB LBL FK ra sp tp fc lo B p g b s pm ma nm _ _
                Hrep HIH Hpre Em Hkm MU1 (SZC _ _) (SZF _) Hc2 FR2 HA2 FPK HPR0 HA30)
      as (ELB & (ks & Hks' & Hks & Hka & Hkz) & Hc3 & FR3 & BLK3 & FPA3 & FSTK3 & FIMG3 & PB).
    pose proof HPR0 as HPR. pose proof HA30 as HA3. rewrite ELB in HPR, HA3.
    assert (INBs : In (GzCallAU.to_ablockS ks) (GzCallAU.gz_blocksA LB LBL FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right;
          exact (LibBlkMapA.bmapA_In _ _ _ _ Hks)).
    assert (INBs' : In (GzCallAU.to_ablockS ks) (GzCallAU.gz_blocksA LB (LibBlkMapA.lremA b (DState.d_blocks d) LBL) FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right;
          exact (LibBlkMapA.bmapA_In _ _ _ _ Hks')).
    eapply (GzClearerrWalkSAU.gzc_from_freeAU RNG' _ (Z_to_bv 64 (AddrAUS.f_gzclearerr + 212)) sp gp tp t0' t1' t2'
              a0' a1' a2' a3' a4' a5' a6' a7' s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6'
              ra s0 s1 s2 s3 j8 F fc m3 lo p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
              Hp ltac:(lia) Hmd Hc3 MI3 ST3 FR3 LO48 LOA S47 FSTK3 FIMG3 BLK3 FPA3 SEP).
    intros a0'' m' MU3 WM3 MI' ST' Hc'. apply ExecF.evtF_done.
    assert (LO48' : lo <= bv_unsigned sp - 48) by lia.
    destruct (gzc_free_keepAU L RNG RNG' st st' m m2 m3 m' d LB LBL FK lo (bv_unsigned sp) p g b s
                HIH HB Hap RV HP0 HPB LOA LO48' Em P2 P3 MU1 WM1 HA2 HPR HA3 PB MU3 WM3) as (WK & KP).
    assert (EBk : forall X, DState.d_blocks (DState.sd_blocks d X) = X) by (intros X; destruct d; reflexivity).
    assert (LEQ : forall b0, b0 <> b ->
              bmapA (ZHooksD.blk_remove b (DState.d_blocks d)) (LibBlkMapA.lremA b (DState.d_blocks d) LBL) b0
              = bmapA (DState.d_blocks d) LBL b0)
      by (intros b0 Hne; exact (LibBlkMapA.bmapA_rem b _ LBL b0 P3 Hne P2)).
    assert (AK : forall b0, In b0 (gz_blks (gzc_afterAU g)) -> b0 <> b /\ In b0 (gz_blks g))
      by (intros b0 H0; exact (gzc_after_keptAU g b s b0 Em (proj1 HIH) H0)).
    unfold GzClearerrSAU.gzclearerr_postSAU.
    exists t0', t1', t2', a0'', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m',
           (LibBlkMapA.lremA b (DState.d_blocks d) LBL).
    rewrite !EBk.
    split; [reflexivity|].
    split.
    { exact (gzc_free_callpostAU L RNG RNG' m m2 m3 m' st st' d LB LBL FK ra sp tp fc lo B p g b pm ma nm ks
               Hpre Hbin Hbne Hkm INBs INBs' Hka Hkz HP0 MU1 WM1 HA2 FPK HPR0 HA3 MU3 WM3 MI' ST'). }
    split.
    { apply (GzLeafKeepAU.gzrepA_rebuild_dropK gz_defrep gz_infrep m m' _ _ p g (gzc_afterAU g) pa 0 ia oa nx st0 jk hw
               ef rs fn ni no ao pad1 pad2 zr1 zr2 FDK FIK Hrep (gzc_after_sameAU g)).
      - intros b0 [E|H0]; apply LEQ.
        + subst b0. intros E. apply Hbne. symmetry. exact E.
        + apply (AK b0).
          change (gz_blks (gzc_afterAU g)) with (gz_self (gzc_afterAU g) :: GzStateBlkA.gz_ownedA (gzc_afterAU g)).
          right. exact H0.
      - exact (gzrestA_after gz_defrep gz_infrep m _ p g pa ma ia oa Hrest).
      - exact (gzc_after_rangesAU g Hrg).
      - unfold GzClearerrWalkSAU.gzc_afterAU, GzqS.gz_clearerr_eof, gz_set_errmsg.
        destruct (gz_mode g =? GZ_READ); exact Hbf.
      - rewrite gzc_after_modeAU. exact Hmd.
      - exact LL1.
      - exact LL2.
      - exact LL3.
      - exact LL4.
      - exact WK.
      - exact KP.
      - exact Hc'. }
    split.
    { destruct HIH as (ND & HIN & HINJ). destruct (gzc_after_blks_msgAU g b s Em) as (E1 & E2).
      split; [rewrite E2; rewrite E1 in ND; exact (GzFreeListSAU.NoDup_mid_dropS _ _ _ _ ND)|].
      split.
      - intros b0 H0. destruct (AK b0 H0) as (Hne & Hin0). destruct (HIN b0 Hin0) as (k & Hk & _).
        exists k. split; [rewrite (LEQ b0 Hne); exact Hk|].
        apply (LibBlkMapA.bmapA_In (ZHooksD.blk_remove b (DState.d_blocks d)) _ b0). rewrite (LEQ b0 Hne). exact Hk.
      - intros b1 b2 k1 k2 H1 H2 Hk1 Hk2 Ef. destruct (AK b1 H1) as (N1 & I1). destruct (AK b2 H2) as (N2 & I2).
        rewrite (LEQ b1 N1) in Hk1. rewrite (LEQ b2 N2) in Hk2. exact (HINJ b1 b2 k1 k2 I1 I2 Hk1 Hk2 Ef). }
    split.
    { unfold GzCallAU.gz_lkeepA. intros x e k H1 H2 Hk. rewrite EBk in H2.
      destruct (N.eq_dec x b) as [E|Hne].
      - subst x. rewrite (blk_lookup_remove_noneA b _ P3) in H2. discriminate H2.
      - apply (LibBlkMapA.bmapA_In (ZHooksD.blk_remove b (DState.d_blocks d)) _ x). rewrite (LEQ x Hne). exact Hk. }
    split.
    { intros a Ha Hn.
      assert (E3 : m' (wa a) = m3 (wa a))
        by (apply MU3; rewrite wa_unsigned by lia; cbn [outside]; repeat split; try exact I; lia).
      assert (E1 : m2 (wa a) = m (wa a))
        by (apply MU1; rewrite wa_unsigned by lia; cbn [outside]; repeat split; try exact I; lia).
      rewrite E3, (proj1 (PB a Ha)). exact E1. }
    split.
    { intros b0 k a Hb0 Hb0' Hk Hr. apply (proj1 KP).
      - right. exists b0, k. split; [| split; [exact Hk| exact Hr]].
        change (gz_blks (gzc_afterAU g)) with (gz_self (gzc_afterAU g) :: GzStateBlkA.gz_ownedA (gzc_afterAU g)) in Hb0'.
        destruct Hb0' as [E|H0]; [| exact H0]. exfalso.
        apply (GzLeafStateAU.owned_not_selfA _ g p b0 Hap Hs Hb0). rewrite <- E. exact (proj1 (gzc_after_sameAU g)).
      - pose proof (Hap b0 k Hb0 Hk). unfold GzStateP.gz_state_w. lia. }
    intros b0 H0 H0'. exact (LEQ b0 (proj1 (AK b0 H0'))).
  Qed.

   
  Theorem gzclearerr_specSAU :
    GzClearerrSAU.gzclearerr_stmtSAU AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
      errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV gz_defrep gz_infrep.
  Proof.
    unfold GzClearerrSAU.gzclearerr_stmtSAU.
    intros L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc m st d LB LBL FK p g lo B Ha0 Hp Hrep HIH Hpre.
    destruct (GzqS.gz_valid g) eqn:GV.
    - destruct (gz_msg_freed (GzqS.gz_clearerr_eof g)) as [b|] eqn:HF.
      + exact (gzclearerr_free_routeAU L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL FK p g lo B b Ha0 Hp Hrep HIH Hpre GV HF).
      + exact (gzclearerr_nofree_routeAU L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8
                 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL FK p g lo B Ha0 Hp Hrep HIH Hpre GV HF).
    - exact (gzclearerr_bad_routeAU L RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
               s11 t3 t4 t5 t6 F fc m st d LB LBL FK p g lo B Ha0 Hp Hrep HIH Hpre GV).
  Qed.
End GzClearerrPfSAU.
