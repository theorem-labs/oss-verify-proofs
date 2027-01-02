(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS GzRunFacts GzReadRun GzPathS GzRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorRun GzArmReqsB.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzWriteSAU ShadowA GzHandleSAU GzStateAU GzStateKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostSeqAU GzLiftSeqA GzOpenSAU GzVprintfSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftTblF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftDexitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftSKitA GzRclientLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzCallP GzStateP ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzVprintfKitAU GzVprintfPhasesAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMZ A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation psa_m := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_m.
Module SRF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunFacts.

 
Definition gzv_oldkeepA (d d' : DSA) : Prop :=
  forall (x : N) (e : aptrA * Z), Z.of_N x < DState.d_alloc_n d ->
    ZHooksD.blk_lookup x (DState.d_blocks d') = Some e -> ZHooksD.blk_lookup x (DState.d_blocks d) = Some e.

 
Lemma gzv_bmap_lookupA : forall (bl : list (N * (aptrA * Z))) (LBL : list ablk3) (x : N),
  LibBlkMapA.lbl_relA bl LBL ->
  (forall k, LibBlkMapA.bmapA bl LBL x = Some k ->
     exists n, ZHooksD.blk_lookup x bl = Some (fst (fst k), n) /\ LibBlkMapA.ab3_size k = n)
  /\ (forall pq, ZHooksD.blk_lookup x bl = Some pq ->
     exists k, LibBlkMapA.bmapA bl LBL x = Some k /\ fst (fst k) = fst pq /\ LibBlkMapA.ab3_size k = snd pq).
Proof.
  induction bl as [| [b [pp nn]] bl IH]; intros LBL x R.
  - destruct LBL as [| blk LBL]; cbn in R; [| contradiction].
    split; intros ? H; cbn in H; discriminate H.
  - destruct LBL as [| blk LBL]; cbn in R; [contradiction |]. destruct R as (E1 & E2 & R).
    destruct (IH LBL x R) as (IH1 & IH2).
    cbn [LibBlkMapA.bmapA ZHooksD.blk_lookup].
    destruct (N.eqb_spec b x) as [Hb | Hb].
    + split.
      * intros k Hk. injection Hk as <-. exists nn. rewrite E1. split; [reflexivity | exact E2].
      * intros pq Hpq. injection Hpq as <-. exists blk. split; [reflexivity |].
        cbn [fst snd]. split; [exact E1 | exact E2].
    + split; [exact IH1 | exact IH2].
Qed.



Lemma gzv_lkeep_transA : forall (d d1 d2 : DSA) (LBL LBL1 LBL2 : list ablk3),
  GzCallAU.gz_lkeepA d d1 LBL LBL1 -> GzCallAU.gz_lkeepA d1 d2 LBL1 LBL2 -> gzv_oldkeepA d1 d2 ->
  Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d) -> DState.d_alloc_n d <= DState.d_alloc_n d1 ->
  LibBlkMapA.lbl_relA (DState.d_blocks d) LBL -> LibBlkMapA.lbl_relA (DState.d_blocks d1) LBL1 ->
  List.NoDup (map fst (DState.d_blocks d1)) ->
  (forall k1 k2 : ablk3, In k1 LBL1 -> In k2 LBL1 -> fst (fst k1) = fst (fst k2) -> k1 = k2) ->
  GzCallAU.gz_lkeepA d d2 LBL LBL2.
Proof.
  intros d d1 d2 LBL LBL1 LBL2 K1 K2 OK LT TM R R1 ND1 U1 x e k L0 L2 M0.
  assert (Xlt : Z.of_N x < DState.d_alloc_n d1).
  { pose proof (ZliftTblF.blk_lookup_In x _ e L0) as Hm. rewrite Forall_forall in LT.
    pose proof (LT _ Hm) as H. cbn [fst] in H. lia. }
  pose proof (OK x e Xlt L2) as L1.
  pose proof (K1 x e k L0 L1 M0) as I1.
  assert (M1 : LibBlkMapA.bmapA (DState.d_blocks d1) LBL1 x = Some k).
  { destruct (proj1 (gzv_bmap_lookupA _ _ x R) k M0) as (n & Hn & _).
    rewrite L0 in Hn. injection Hn as He.
    destruct (proj2 (gzv_bmap_lookupA _ _ x R1) e L1) as (k' & Mk' & Pk' & _).
    rewrite Mk'. f_equal. apply U1; [exact (LibBlkMapA.bmapA_In _ _ _ _ Mk') | exact I1 |].
    rewrite Pk', He. reflexivity. }
  exact (K2 x e k L1 L2 M1).
Qed.

 
Lemma gzv_scratch_splitA : forall (m : mem) (a : Z) (j : list byte) (cs : list cell),
  rw_cells psegsAUS m a (CB 24%nat j :: cs) ->
  exists w0 w8 w16 : word, rw_cells psegsAUS m a (C8 w0 :: C8 w8 :: C8 w16 :: cs).
Proof.
  intros m a j cs [[Hwf Hb] Hw]. cbn [cells_wf cell_wf] in Hwf. destruct Hwf as [Hl Hcs].
  exists (le_bytes_to_word (firstn 8 j)), (le_bytes_to_word (firstn 8 (skipn 8 j))), (le_bytes_to_word (skipn 16 j)).
  assert (J : firstn 8 j ++ firstn 8 (skipn 8 j) ++ skipn 16 j = j).
  { replace (skipn 16 j) with (skipn 8 (skipn 8 j)) by (rewrite skipn_skipn; reflexivity).
    rewrite firstn_skipn. apply firstn_skipn. }
  assert (E : cells_bytes (C8 (le_bytes_to_word (firstn 8 j)) :: C8 (le_bytes_to_word (firstn 8 (skipn 8 j)))
                :: C8 (le_bytes_to_word (skipn 16 j)) :: cs) = cells_bytes (CB 24%nat j :: cs)).
  { cbn [cells_bytes cbytes].
    rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABytes.le8_of_bytes by (rewrite ?firstn_length, ?skipn_length; lia).
    transitivity ((firstn 8 j ++ firstn 8 (skipn 8 j) ++ skipn 16 j) ++ cells_bytes cs);
      [rewrite <- !app_assoc; reflexivity | rewrite J; reflexivity]. }
  split; [split |].
  - cbn [cells_wf cell_wf]. tauto.
  - rewrite E. exact Hb.
  - cbn [cells_size csize] in Hw |- *.
    replace (8 + (8 + (8 + cells_size cs)))%nat with (24 + cells_size cs)%nat by lia. exact Hw.
Qed.

Lemma gzv_scratch_joinA : forall (m : mem) (a : Z) (w0 w8 w16 : word) (cs : list cell),
  rw_cells psegsAUS m a (C8 w0 :: C8 w8 :: C8 w16 :: cs) ->
  exists j : list byte, rw_cells psegsAUS m a (CB 24%nat j :: cs).
Proof.
  intros m a w0 w8 w16 cs H. exists (cells_bytes [C8 w0; C8 w8; C8 w16]).
  exact (rw_cells_merge psegsAUS m a [] [C8 w0; C8 w8; C8 w16] cs H).
Qed.

 
Lemma gzv_ticks_valA : forall (k : nat) (t : Z), 0 <= t -> t + Z.of_nat k < 2^32 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks k t = t + Z.of_nat k.
Proof.
  induction k as [| k IH]; intros t T0 TB; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks]; [lia |].
  rewrite IH by lia. rewrite DslBytes.m32_mod. unfold DslBytes.two32. rewrite Z.mod_small by lia. lia.
Qed.

 
Lemma gzv_granted_ofA : forall (es : list ZHooksD.zev) (x : N) (req : Z),
  In (ZHooksD.ZA x req) es -> In x (GzRunS.gz_granted es).
Proof.
  induction es as [| [b r | i | b] es IH]; intros x req H; cbn [GzRunS.gz_granted In] in *; [destruct H | | |].
  - destruct H as [H | H]; [injection H as -> _; left; reflexivity | right; exact (IH x req H)].
  - destruct H as [H | H]; [discriminate H | exact (IH x req H)].
  - destruct H as [H | H]; [discriminate H | exact (IH x req H)].
Qed.

 
Lemma gzv_granted_rangeA : forall (es : list ZHooksD.zev) (t : Z) (own gr : list N),
  GzRunS.gz_events_ok t own gr es -> 0 <= t -> t + Z.of_nat (GzRunS.gz_ntick es) < 2^32 ->
  forall b, In b (GzRunS.gz_granted es) -> t <= Z.of_N b < t + Z.of_nat (GzRunS.gz_ntick es).
Proof.
  induction es as [| [b0 r0 | i0 | b0] es IH]; intros t own gr EV T0 TB b Hb;
    cbn [GzRunS.gz_granted GzRunS.gz_ntick GzRunS.gz_events_ok In] in *.
  - destruct Hb.
  - destruct EV as [E EV]. rewrite DslBytes.m32_mod in EV. unfold DslBytes.two32 in EV.
    rewrite Z.mod_small in EV by lia.
    destruct Hb as [<- | Hb].
    + subst b0. rewrite Z2N.id by lia. lia.
    + pose proof (IH (t + 1) own (b0 :: gr) EV ltac:(lia) ltac:(lia) b Hb). lia.
  - destruct EV as [_ EV]. rewrite DslBytes.m32_mod in EV. unfold DslBytes.two32 in EV.
    rewrite Z.mod_small in EV by lia.
    pose proof (IH (t + 1) own gr EV ltac:(lia) ltac:(lia) b Hb). lia.
  - destruct EV as [_ EV]. exact (IH t own gr EV T0 TB b Hb).
Qed.



Lemma gzv_nodup_listA : forall {T : Type} (l : list T), stdpp.base.NoDup l -> List.NoDup l.
Proof.
  intros T l H. induction H as [| x l Hx _ IH]; constructor; [| exact IH].
  intros HIn. apply Hx. clear Hx IH. revert HIn.
  induction l as [| y l IHl]; intros HIn; [destruct HIn |].
  destruct HIn as [-> | HIn]; [constructor 1 | constructor 2; exact (IHl HIn)].
Qed.

Section GzVprintfStepAU.
  Context {rc : runConstT}.
   
  Variable AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop.
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_preA : Z -> mem -> SysState.sysS -> word -> word -> Z -> Prop.
  Variable errno_preA : Z -> mem -> word -> word -> word -> Prop.
  Variable sys_cellsA : mem -> SysState.sysS -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  Variable RATPA : Z.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
  Variable LOCPS : Z.
  Variable RESV : list (Z * Z).
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option ablk3) -> Z -> gzst -> Prop.
  Variable aclientS : list ablock -> Z -> Z -> Prop.
  Variables (DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A GZERROR_DEPTH_A : Z).
  Variables (MEMSET_DEPTH_A MEMCPY_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A : Z).
  Variable str_out : Z -> Z -> Prop.
  Variables (GZVACATE_DEPTH_A AMEMMOVE_DEPTH_A ICVSN_DEPTH_A : Z).

  #[local] Abbreviation Lof d LBL := (LibBlkMapA.bmapA (DState.d_blocks d) LBL).
  #[local] Abbreviation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA
       errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  #[local] Abbreviation whandleA := (GzWriteSAU.gz_whandleAU gz_defrep gz_infrep).
  #[local] Abbreviation xsysA := (GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA).
  #[local] Abbreviation lpinA := (GzCallAU.gz_locale_pinA psegsAUS LOCPS).
  #[local] Abbreviation liftA := (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0).
  #[local] Abbreviation gzfpA := GzStateBlkA.gzfpA.
  #[local] Abbreviation blocksA := GzCallAU.gz_blocksA.
  #[local] Abbreviation STK := (GzVprintfSAU.GZVPRINTF_DEPTH_A DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A
                              GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A GZVACATE_DEPTH_A
                              AMEMMOVE_DEPTH_A ICVSN_DEPTH_A).

   
  Hypothesis HPF : @GzCallAU.GZA_PRE_FRAME rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA
    errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L2 : GzCallAU.GZA_ERRNO_CELL psegsAUS errno_preA errno_addrA.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallAU.GZA_AHEAP_FP AHEAPS.
  Hypothesis P_SYS : GzCallAU.GZA_SYS_PUSH psegsAUS sys_preA.
  Hypothesis P_ERRNO : GzCallAU.GZA_ERRNO_PUSH errno_preA.
  Hypothesis N_SYS : GzCallAU.GZA_SYS_NEXT psegsAUS sys_preA sys_cellsA.
  Hypothesis N_ERRNO : GzCallAU.GZA_ERRNO_NEXT psegsAUS errno_preA errno_addrA.
  Hypothesis W_AHEAP : @GzCallAU.GZA_AHEAP_WR rc psegsAUS AHEAPS.
  Hypothesis W_RAUXV : @GzCallAU.GZA_RAUXV_WR rc psegsAUS AHEAPS rauxv_okA.
  Hypothesis W_SCHED : @GzCallAU.GZA_SCHED_WR rc psegsAUS AHEAPS sched_rep.
  Hypothesis W_SYS : @GzCallAU.GZA_SYS_WR rc psegsAUS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : @GzCallAU.GZA_ERRNO_WR rc psegsAUS AHEAPS errno_addrA RATPA.
  Hypothesis W_RT : @GzCallAU.GZA_RT_WR rc psegsAUS AHEAPS rt_cellsS.
  Hypothesis W_GLOB : @GzCallAU.GZA_GLOB_WR rc psegsAUS AHEAPS glob_shzS.
  Hypothesis W_STKSH : @GzCallAU.GZA_STKSH_WR rc psegsAUS AHEAPS.
  Hypothesis W_LOCALE : GzCallAU.GZA_LOCALE_WR psegsAUS AHEAPS RATPA.
  Hypothesis W_APRES : @GzCallAU.GZA_APRES_WR rc psegsAUS apresS.
  Hypothesis A_TRANS : GzCallAU.GZA_APRES_TRANS apresS.
  Hypothesis A_MONO : GzCallAU.GZA_APRES_MONO apresS.
  Hypothesis A_LIST : GzCallAU.GZA_APRES_LIST apresS.
  Hypothesis A_SHIFT : GzCallAU.GZA_APRES_SHIFT apresS.
  Hypothesis C_APRES : GzCallAU.GZA_APRES_CLIENT psegsAUS apresS aclientS.
  Hypothesis C_ABOVE : GzCallAU.GZA_ACLIENT_ABOVE aclientS.
  Hypothesis C_STKSH : GzCallAU.GZA_ACLIENT_STKSH aclientS.
  Hypothesis C_HEAP : GzCallAU.GZA_ACLIENT_HEAP aclientS.
  Hypothesis A_OFFX : GzCallAU.GZA_AHEAP_OFF_XSYS AHEAPS sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis X_STKSH : GzCallAU.GZA_XSYS_OFF_STKSH sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis X_BELOW : GzCallAU.GZA_XSYS_BELOW sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis LP_APRES : GzCallAU.GZA_LOCPIN_APRES psegsAUS apresS RATPA LOCPS.
  Hypothesis LP_XSYS : GzCallAU.GZA_LOCPIN_XSYS sched_fp errno_addrA sys_fpA RATPA LOCPS.
  Hypothesis E_ZAPART : GzCallAU.GZA_ERRNO_ZAPART errno_addrA RATPA.
  Hypothesis A_IDEQ : GzCallAU.GZA_AHEAP_ID_EQ AHEAPS.
  Hypothesis FDK : GzStateKeepAU.GZA_DEFREP_HEAP_KEEP gz_defrep.
  Hypothesis FIK : GzStateKeepAU.GZA_INFREP_HEAP_KEEP gz_infrep.
   
  Hypothesis H_SYSWF : forall (m : mem) (s : SysState.sysS), sys_cellsA m s -> SysState.sys_wf s.
   
  Hypothesis A_NONCL : GzRclientLawsAU.GZA_APRES_NONCLIENT apresS aclientS.
   
  Hypothesis HGERR : @GzOpenSAU.gz_error_spec_sAU_stmtD rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA
    sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS RESV str_out gz_defrep
    gz_infrep GZERROR_DEPTH_A LOCPS.

   
  Lemma gzv_lift_sysA : forall {A : Type} (RNG : footprint) (m : GH -> SMZ A) (d : DSA) (a : A) (g : ZHooksS.zgS)
      (st : PStateA) (Q : A * DSA -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    m (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.Prog.MRet (a, g) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (liftA m d) st Q ms ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (liftA m d) st
      (fun r s' RNG' ms' => Q r s' RNG' ms' /\ DslZlibS.zt_sys (DState.d_t (snd r)) = ZHooksS.gs_sys g) ms.
  Proof.
    intros A RNG m d a g st Q ms E H.
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.implMDA_is_implMF in *.
    apply (proj1 (ZliftSKitF.zliftS_unfoldF _ _ _ (ModelA.amallocD RESV) ModelA.afreeD RNG A ZHooksD.G0 m d a g st Q
                    ms E)) in H.
    apply (proj2 (ZliftSKitF.zliftS_unfoldF _ _ _ (ModelA.amallocD RESV) ModelA.afreeD RNG A ZHooksD.G0 m d a g st _
                    ms E)).
    eapply ZliftSKitF.implMF_bind_contP; [apply ZcLift.replayD_leaves | exact H |].
    intros u D' s' RNG' ms' _ H'.
    apply ZliftSKitF.implMF_modify_r in H'. apply ZliftSKitF.implMF_modify_l.
    apply (proj2 (ZliftSKitF.implMF_retD _ _ _ RNG' a (ZliftSKitP.zexit g D') s' Q ms')) in H'.
    apply (proj1 (ZliftSKitF.implMF_retD _ _ _ RNG' a (ZliftSKitP.zexit g D') s' _ ms')).
    eapply evtF_mono; [exact H' |]. intros ms1 HQ. cbn [fst snd].
    split; [exact HQ |]. exact (proj1 (ZliftSKitP.zexit_fields g D')).
  Qed.

  

  Lemma gzv_seqA : forall {A Bt : Type} (m1 : GH -> SMZ A) (k : A -> GH -> SMZ Bt) (RNG : footprint) (d : DSA)
      (st : PStateA) (n1 j1 n2 j2 : Z) (own1 : list N) (R1 : A -> list N -> Prop) (own2 : A -> list N)
      (R2 : A -> Bt -> list N -> Prop) (Qc : A * DSA -> PStateA -> footprint -> machine_state -> Prop)
      (Q : Bt * DSA -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
    SRF.gz_runL n1 j1 ZHooksD.G0 m1 own1 R1 ->
    (forall a kept, R1 a kept -> SRF.gz_runL n2 j2 ZHooksD.G0 (k a) (own2 a) (R2 a)) ->
    (forall a, SRF.gz_lfr ZHooksD.G0 (k a)) ->
    List.NoDup own1 -> incl own1 (map fst (DState.d_blocks d)) ->
    List.NoDup (map fst (DState.d_blocks d)) -> Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d) ->
    0 <= DState.d_alloc_n d -> DState.d_alloc_n d + n1 < 2^31 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (liftA m1 d) st Qc ms ->
    (forall a1 d1 st1 RNG1 ms1, Qc (a1, d1) st1 RNG1 ms1 ->
       (exists kept, R1 a1 kept /\ (forall b, In b kept -> In b own1 \/ DState.d_alloc_n d <= Z.of_N b)) ->
       gzv_oldkeepA d d1 ->
       DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
       DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + n1 ->
       SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG1 (liftA (k a1) d1) st1 Q ms1) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (liftA (fun hk => ZIface.sbind (m1 hk) (fun a => k a hk)) d) st Q ms.
  Proof.
    intros A Bt m1 k RNG d st n1 j1 n2 j2 own1 R1 own2 R2 Qc Q ms SW RUN1 RUN2 LFR NDO INC ND LT T0 TB H HK.
    destruct (RUN1 (ZHooksS.gs0 d) SW) as (a1 & g1 & es & E1 & EL & ES & EC & EV & ET & EN & EQ & EP & SW1 & HR1).
    cbn [ZHooksS.gs_log ZHooksS.gs0 ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg] in EL, EV, ET.
    rewrite app_nil_r in EL.
    unfold SRF.gz_tick_end in ET. rewrite gzv_ticks_valA in ET by lia.
    pose proof (gzv_granted_rangeA es (DState.d_alloc_n d) own1 [] EV ltac:(lia) ltac:(lia)) as GR.
    assert (ZAR : forall x req, In (ZHooksD.ZA x req) (ZHooksS.gs_log g1) ->
                    DState.d_alloc_n d <= Z.of_N x < DState.d_alloc_n d + n1).
    { intros x req Hx. rewrite EL in Hx. apply (proj2 (in_rev es _)) in Hx.
      pose proof (GR x (gzv_granted_ofA es x req Hx)). lia. }
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.implMDA_is_implMF in H.
    pose proof (ZliftTblF.zliftS_tblF _ _ _ (ModelA.amallocD RESV) ModelA.afreeD RNG A ZHooksD.G0 m1 d a1 g1 st Qc ms
                  E1 H) as H1.
    pose proof (ZliftDexitF.zliftS_dexitF _ _ _ (ModelA.amallocD RESV) ModelA.afreeD RNG A ZHooksD.G0 m1 d a1 g1 st _ ms
                  E1 H1) as H2.
    rewrite <- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.implMDA_is_implMF in H2.
    pose proof (gzv_lift_sysA RNG m1 d a1 g1 st _ ms E1 H2) as H3.
    apply (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzLiftSeqA.gzl_seqA aptrA (ModelA.amallocD RESV) ModelA.afreeD RNG A Bt ZHooksD.G0 m1 k d n1 j1 n2 j2
             own1 R1 own2 R2 st _ Q ms SW RUN1 RUN2 LFR H3).
    intros a1' d1 s1 RNG1 ms1 (((HQc & TBL) & HA & HS & HC & HT) & HSY). cbn [fst snd] in *. subst a1'.
    apply (HK a1 d1 s1 RNG1 ms1 HQc).
    - exists (GzRunS.gz_kept own1 es). split; [exact HR1 |].
      intros b Hb. destruct (SRF.gz_kept_incl es own1 b Hb) as [Ho | Hg]; [left; exact Ho |].
      right. pose proof (GR b Hg). lia.
    - intros x e Hx Hl.
      destruct (ZliftTblF.zexit_tbl_lookupF (DState.d_blocks d) (DState.d_blocks d1) (ZHooksS.gs_log g1)
                  (DState.d_alloc_n d) (DState.d_alloc_n d + n1) ND TBL ZAR x e Hl) as [HL | HR]; [exact HL | lia].
    - exact HS.
    - exact HC.
    - rewrite HT, ET. lia.
    - rewrite HSY. exact SW1.
  Qed.

   
  Lemma gzv_whandle_agreeA : forall (m m' : mem) (d : DSA) (LBL : list ablk3) (p : Z) (g : gzst),
    whandleA m d LBL p g -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m' -> GzStateAU.gz_keepA (Lof d LBL) p g m m' ->
    whandleA m' d LBL p g.
  Proof using FDK FIK.
    intros m m' d LBL p g (HM & HR & HH & HW & HI) WM KP.
    split; [exact HM |]. split.
    { apply (GzStateAU.gzrepA_agree gz_defrep gz_infrep m m' (Lof d LBL) (Lof d LBL) p g).
      - apply GzStateKeepAU.gz_defrep_frame_of_keepA. exact FDK.
      - apply GzStateKeepAU.gz_infrep_frame_of_keepA. exact FIK.
      - exact HR.
      - exact WM.
      - intros b _. reflexivity.
      - exact KP. }
    split; [exact HH |]. split; [| exact HI].
    destruct HW as (HWW & HWC). split; [exact HWW |].
    intros NZ. destruct (HWC NZ) as (b & s & k & Hb & Hk & HC).
    exists b, s, k. split; [exact Hb |]. split; [exact Hk |].
    apply (DrvAgree.rw_cells_magree psegsAUS (fun a => p <= a < p + 248) m m' (p + 136) _); [| exact HC |].
    - intros a Ha Hp. destruct KP as (KA & _). destruct (KA a (or_introl Hp)) as (E & _).
      split; [exact E |]. intros Hw. exact (WM _ Hw).
    - intros a Ha. cbn [cells_size csize GzStateP.c8] in Ha. lia.
  Qed.

  

  Lemma gzv_whandle_after_errorA : forall (Dk : Z) (spk tp : word) (L : alayout) (RNG RNG1 : footprint)
      (LB LBL LBL1 : list ablk3) (FK : list ablock) (lo B p : Z) (m m1 : mem) (st1 : PStateA) (d d1 : DSA) (fc1 : bv 32)
      (g g1 : gzst) (err : Z) (msg : option (list Z)),
    whandleA m d LBL p g ->
    (exists alloc, g1 = gz_error_m g err msg alloc) ->
    call_postA Dk spk tp L RNG LB LBL FK (GzOpenSAU.gz_error_xA (Lof d LBL) p g) lo m st1 d1 m1 LBL1 fc1 B RNG1 ->
    GzCallAU.gz_lkeepA d d1 LBL LBL1 -> GzOpenSAU.gz_error_lookup_keepA g d d1 ->
    GzStateAU.gzrepA gz_defrep gz_infrep m1 (Lof d1 LBL1) p g1 -> GzStateBlkA.gz_in_heapA (Lof d1 LBL1) g1 LBL1 ->
    tp = Z_to_bv 64 RATPA ->
    List.NoDup (map fst (DState.d_blocks d)) -> LibBlkMapA.lbl_relA (DState.d_blocks d) LBL ->
    whandleA m1 d1 LBL1 p g1.
  Proof using C_APRES C_HEAP A_OFFX A_IDEQ.
    intros Dk spk tp L RNG RNG1 LB LBL LBL1 FK lo B p m m1 st1 d d1 fc1 g g1 err msg W (alloc & EG) Hpost LK ELK REP1 INH1
      HT ND LR.
    destruct W as (HM & HR & HH & HW & HI).
    destruct (GzErrorRun.gz_error_m_errmsg g err msg alloc) as (e0 & mm & EM & _).
    destruct Hpost as ((_ & _ & _ & _ & AH1 & LR1 & AP & _) & _ & ND1 & _).
    pose proof HR as HR0.
    destruct HR0 as (pa & ma & ia & oa & nx & stt & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 & BI & _ & _ & _
                     & _ & _ & _ & _ & _ & _ & APT & _).
    destruct BI as (ks & Hks & Aks & Sks).
    destruct HI as (NDB & _ & _). apply gzv_nodup_listA in NDB.
     
    assert (KEEP : forall b k, gz_msg_freed g <> Some b -> Lof d LBL b = Some k -> In k LBL1 /\ Lof d1 LBL1 b = Some k).
    { intros b k NF Hk.
      destruct (proj1 (gzv_bmap_lookupA _ _ b LR) k Hk) as (n & Hlk & Hn).
      pose proof (ELK b _ Hlk NF) as Hlk1.
      pose proof (LK b _ k Hlk Hlk1 Hk) as INk.
      split; [exact INk |].
      destruct (proj2 (gzv_bmap_lookupA _ _ b LR1) _ Hlk1) as (k' & Hk' & Pk' & Sk').
      rewrite Hk'. f_equal.
      apply (A_IDEQ L RNG1 (psa_m st1) (blocksA LB LBL1 FK) m1 k' k AH1).
      - unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right.
        exact (LibBlkMapA.bmapA_In _ _ _ _ Hk').
      - unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. exact INk.
      - rewrite Pk'. reflexivity. }
     
    assert (MSGOWN : forall bm, gz_msg_freed g = Some bm -> In bm (GzStateBlkA.gz_ownedA g)).
    { intros bm E. unfold gz_msg_freed in E. unfold GzStateBlkA.gz_ownedA, gz_blks. cbn [tl app].
      destruct (gz_msg g) eqn:EM2; try discriminate E.
      destruct (gz_err g =? Z_MEM_ERROR); [discriminate E |]. injection E as <-.
      right. apply in_or_app. right. apply in_or_app. right. apply in_or_app. left. left. reflexivity. }
    assert (NFself : gz_msg_freed g <> Some (gz_self g)).
    { intros E. pose proof (MSGOWN _ E) as HO. unfold GzStateBlkA.gz_ownedA, gz_blks in HO, NDB. cbn [tl app] in HO, NDB.
      apply NoDup_cons_iff in NDB. destruct NDB as [NI _]. exact (NI HO). }
    split. { rewrite EG, EM. exact HM. }
    split; [exact REP1 |].
    split. { rewrite EG, EM. exact HH. }
    split; [| exact INH1].
    split. { rewrite EG. apply GzErrorRun.gz_error_m_wokw. exact (proj1 HW). }
    intros NZ.
    assert (NZ0 : gz_size g <> 0) by (rewrite EG, EM in NZ; exact NZ).
    destruct (proj2 HW NZ0) as (b & s & k & Hin & Hk & HC).
    assert (NFin : gz_msg_freed g <> Some b).
    { intros E. unfold gz_msg_freed in E.
      destruct (gz_msg g) eqn:EM2; try discriminate E.
      destruct (gz_err g =? Z_MEM_ERROR); [discriminate E |]. injection E as Eb.
      unfold gz_blks in NDB. rewrite Hin, EM2 in NDB. cbn [app] in NDB.
      apply NoDup_cons_iff in NDB. destruct NDB as [_ NDB]. apply NoDup_cons_iff in NDB. destruct NDB as [_ NDB].
      apply NoDup_cons_iff in NDB. destruct NDB as [NI _]. apply NI. subst.
      apply in_or_app. right. left. reflexivity. }
    exists b, s, k.
    split. { rewrite EG, EM. exact Hin. }
    split. { exact (proj2 (KEEP b k NFin Hk)). }
    

    destruct (KEEP _ ks NFself Hks) as (INks1 & _).
    assert (INL : In (GzCallAU.to_ablockS ks) (blocksA LB LBL FK)).
    { unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right.
      exact (LibBlkMapA.bmapA_In _ _ _ _ Hks). }
    assert (INL1 : In (GzCallAU.to_ablockS ks) (blocksA LB LBL1 FK)).
    { unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. exact INks1. }
    rewrite EG, EM.
    apply (DrvAgree.rw_cells_magree psegsAUS (fun a => p + 136 <= a < p + 144) m m1 (p + 136) _); [| exact HC |].
    - intros a Ha Hp.
      assert (INa : LibBlkMapA.ab3_addr ks <= a < LibBlkMapA.ab3_addr ks + LibBlkMapA.ab3_size ks).
      { unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size in *. lia. }
      apply (C_APRES _ _ _ m m1 a AP Ha).
      + exact (C_HEAP _ _ a ks INL INa).
      + intros [HX | HX].
        * destruct HX as [HX | [HX | (bm & Ebm & bq & kq & Hbq & Lq & Aq)]]; [lia | lia |].
          destruct Hbq as [<- | []].
          pose proof (APT _ kq (MSGOWN _ Ebm) Lq) as HAP. lia.
        * rewrite HT in HX. apply (A_OFFX L RNG1 (psa_m st1) (blocksA LB LBL1 FK) m1 (GzCallAU.to_ablockS ks) a AH1 INL1);
            [| exact HX].
          unfold GzCallAU.to_ablockS. cbn. unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size in INa. exact INa.
    - intros a Ha. cbn [cells_size csize GzStateP.c8] in Ha. lia.
  Qed.

   
  Lemma gzv_frame_not_xsysA : forall (D T fk : Z) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (ra sp tp : word) (fc : bv 32) (lo B : Z),
    fk <= D -> call_preA D T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    forall a, bv_unsigned sp - fk <= a < bv_unsigned sp -> ~ xsysA tp a.
  Proof using L1 X_BELOW.
    intros D T fk L RNG m st d LB LBL FK ra sp tp fc lo B HD Hpre a Ha HX.
    destruct Hpre as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                      (X1 & _)].
    destruct (L1 _ _ _ _ _ _ P6) as (_ & _ & LD).
    unfold GzCallAU.GZA_PAGE in P9. subst tp.
    pose proof (X_BELOW a HX) as HB. lia.
  Qed.

   
  Lemma gzv_keep_frameA : forall (Dk : Z) (sp' tp : word) (L : alayout) (RNG : footprint) (LB LBL : list ablk3)
      (FK : list ablock) (X : Z -> Prop) (lo : Z) (m1 : mem) (st2 : PStateA) (d2 : DSA) (m2 : mem) (LBL2 : list ablk3)
      (fc2 : bv 32) (B : Z) (RNG2 : footprint) (S : Z) (cs : list cell),
    call_postA Dk sp' tp L RNG LB LBL FK X lo m1 st2 d2 m2 LBL2 fc2 B RNG2 ->
    bv_unsigned sp' <= S -> S + Z.of_nat (cells_size cs) <= 2^47 ->
    (forall a, S <= a < S + Z.of_nat (cells_size cs) -> ~ X a /\ ~ xsysA tp a) ->
    rw_cells psegsAUS m1 S cs -> rw_cells psegsAUS m2 S cs.
  Proof using C_APRES C_ABOVE.
    intros Dk sp' tp L RNG LB LBL FK X lo m1 st2 d2 m2 LBL2 fc2 B RNG2 S cs CP HS HTOP HX C.
    destruct CP as ((_ & _ & _ & _ & _ & _ & AP & _) & _).
    apply (DrvAgree.rw_cells_magree psegsAUS (fun a => bv_unsigned sp' <= a < 2^47 /\ ~ X a /\ ~ xsysA tp a) m1 m2 S cs);
      [| exact C |].
    - intros a Ha (H1 & H2 & H3).
      apply (C_APRES _ _ _ m1 m2 a AP Ha).
      + apply C_ABOVE; lia.
      + intros [HXa | HXa]; [exact (H2 HXa) | exact (H3 HXa)].
    - intros a Ha. destruct (HX a Ha) as (N1 & N2). split; [lia | split; assumption].
  Qed.

  

  Lemma gzv_callee_preA : forall (Dc Tc T : Z) (L : alayout) (RNG : footprint) (m m1 : mem) (st : PStateA) (d : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (ra ra' sp tp : word) (fc : bv 32) (lo B : Z) (X : Z -> Prop)
      (W : list (Z * Z)),
    call_preA STK T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    0 < Dc -> 128 + Dc <= STK -> Tc <= T -> bv_unsigned ra' mod 2 = 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m1 ->
    GzDpostSeqAU.gz_wfx_okA (blocksA LB LBL FK) (bv_unsigned sp - 128) (bv_unsigned sp) X W ->
    Mem.mem_inv psegsAUS m1 -> stk psegsAUS m1 lo (bv_unsigned sp) ->
    call_preA Dc Tc L RNG m1 st d LB LBL FK ra' (Z_to_bv 64 (bv_unsigned sp - 128)) tp fc lo B.
  Proof using W_AHEAP W_RAUXV W_SCHED W_RT W_GLOB W_STKSH W_LOCALE L1 L2 W_SYS W_ERRNO N_SYS N_ERRNO P_SYS P_ERRNO.
    intros Dc Tc T L RNG m m1 st d LB LBL FK ra ra' sp tp fc lo B X W Hpre HDc HD HT HRA MU WM WF MI1 ST1.
    pose proof Hpre as Hpre0.
    destruct Hpre0 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16) _].
    destruct (L1 _ _ _ _ _ _ P6) as (_ & _ & LD).
    apply (GzDpostSeqAU.gz_call_pre_push_wA psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA
             errno_preA sys_cellsA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS
             W_AHEAP W_RAUXV W_SCHED W_RT W_GLOB W_STKSH W_LOCALE L1 L2 W_SYS W_ERRNO N_SYS N_ERRNO P_SYS P_ERRNO
             STK T Dc Tc L RNG m m1 st d LB LBL FK ra ra' sp tp fc (bv_unsigned sp - 128) lo B X W Hpre);
      [lia | lia | lia | lia | | exact HT | exact HRA | exact MU | exact WM | exact WF | exact MI1 | exact ST1].
    replace (bv_unsigned sp - (bv_unsigned sp - 128)) with 128 by lia. reflexivity.
  Qed.

  

  Lemma gzv_callee_postA : forall (Dc T : Z) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (ra sp tp : word) (fc fc' : bv 32) (lo B : Z) (m1 m2 m' : mem)
      (Xk X : Z -> Prop) (st' : PStateA) (d' : DSA) (LBL' : list ablk3) (RNG' : footprint) (W1 W2 : list (Z * Z)),
    call_preA STK T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    0 < Dc -> 128 + Dc <= STK -> Dc mod 8 = 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W1 m m1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m1 ->
    GzDpostSeqAU.gz_wfx_okA (blocksA LB LBL FK) (bv_unsigned sp - 128) (bv_unsigned sp) X W1 ->
    call_postA Dc (Z_to_bv 64 (bv_unsigned sp - 128)) tp L RNG LB LBL FK Xk lo m1 st' d' m2 LBL' fc' B RNG' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W2 m2 m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m2 m' ->
    GzDpostSeqAU.gz_wfx_okA (blocksA LB LBL' FK) (bv_unsigned sp - 128) (bv_unsigned sp) X W2 ->
    Mem.mem_inv psegsAUS m' -> stk psegsAUS m' (bv_unsigned sp - 128) (bv_unsigned sp) ->
    (forall a, Xk a -> X a \/ (bv_unsigned sp - 128 <= a < bv_unsigned sp)) ->
    (forall a, bv_unsigned sp - STK <= a < bv_unsigned sp -> ~ Xk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a)) ->
    call_postA STK sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG'.
  Proof using W_AHEAP L3 W_APRES W_RAUXV W_SCHED W_RT W_GLOB W_STKSH L1 W_SYS W_ERRNO A_TRANS A_SHIFT C_APRES
              C_STKSH X_STKSH.
    intros Dc T L RNG m st d LB LBL FK ra sp tp fc fc' lo B m1 m2 m' Xk X st' d' LBL' RNG' W1 W2
      Hpre HD0 HD HD8 MU1 WM1 OK1 Hpost MU2 WM2 OK2 MI' STF XS XSH.
    pose proof Hpre as Hp0.
    destruct Hp0 as [(P1 & _ & _ & _ & P5 & P6 & _ & _ & P9 & _ & _ & _ & P13 & P14 & _) (X1 & X2 & _ & _ & X5 & _)].
    destruct (L1 _ _ _ _ _ _ P6) as (_ & ST & LD).
    unfold GzCallAU.GZA_PAGE in P9.
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN in AR.
    pose proof (bv_unsigned_in_range _ sp) as R. unfold bv_modulus in R.
    assert (USK : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 128)) = bv_unsigned sp - 128).
    { change (Z_to_bv 64 (bv_unsigned sp - 128)) with (Mem.wa (bv_unsigned sp - 128)). apply Mem.wa_unsigned. lia. }
    set (sk := Z_to_bv 64 (bv_unsigned sp - 128)) in *.
     
    pose proof (GzDpostSeqAU.wfx_wr_okA (blocksA LB LBL FK) lo (bv_unsigned sp - 128) (bv_unsigned sp) X W1
                  ltac:(lia) OK1) as WO1.
    destruct (W_STKSH L RNG (psa_m st) (blocksA LB LBL FK) m m1 lo (bv_unsigned sp) W1 STK P13 P14 P1 P9
                ltac:(lia) LD MU1 WM1 WO1) as [B1 B2].
    assert (SK1 : GzDpostSeqAU.shok psegsAUS m1 (bv_unsigned sp - STK) STK) by exact (conj B1 B2).
    assert (M8 : (bv_unsigned sk - Dc) mod 8 = 0) by (rewrite USK; Z.div_mod_to_equations; lia).
    assert (K8 : bv_unsigned sk mod 8 = 0) by (rewrite USK; Z.div_mod_to_equations; lia).
     
    assert (SHK : Dc < STK - 128 -> GzDpostSeqAU.shok psegsAUS m1 (bv_unsigned sk - (STK - 128)) (STK - 128 - Dc)).
    { intros HLT.
      apply (GzDpostSeqAU.shok_castA psegsAUS m1 (bv_unsigned sp - STK) (STK - 128 - Dc)); [lia | reflexivity |].
      exact (GzDpostSeqAU.shok_sub psegsAUS m1 (bv_unsigned sp - STK) STK (bv_unsigned sp - STK) (STK - 128 - Dc) SK1
               ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). }
    pose proof (@GzDpostSeqAU.gz_call_post_depthA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                  errno_addrA sys_fpA RATPA rt_cellsS glob_shzS aclientS C_APRES C_STKSH X_STKSH
                  (STK - 128) Dc sk tp L RNG RNG' LB LBL LBL' FK Xk lo B m1 m2 st' d' fc'
                  HD0 ltac:(lia) M8 ltac:(lia) ltac:(lia) X1 SHK Hpost (fun a Ha => XSH a ltac:(lia))) as Hpost2.
    assert (OK1' : GzDpostSeqAU.gz_wfx_okA (blocksA LB LBL FK) (bv_unsigned sk) (bv_unsigned sp) X W1)
      by (rewrite USK; exact OK1).
    assert (OK2' : GzDpostSeqAU.gz_wfx_okA (blocksA LB LBL' FK) (bv_unsigned sk) (bv_unsigned sp) X W2)
      by (rewrite USK; exact OK2).
    assert (STF' : stk psegsAUS m' (bv_unsigned sk) (bv_unsigned sp)) by (rewrite USK; exact STF).
    assert (XS' : forall a, Xk a -> X a \/ (bv_unsigned sk <= a < bv_unsigned sp))
      by (intros a Ha; rewrite USK; exact (XS a Ha)).
    exact (@GzDpostSeqAU.gz_call_post_seq_wfA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS apresS sched_rep sched_fp
             rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
             aresv_okS aclientS
             W_AHEAP L3 W_APRES W_RAUXV W_SCHED W_RT W_GLOB W_STKSH L1 W_SYS W_ERRNO A_TRANS A_SHIFT C_APRES C_STKSH
             X_STKSH
             STK (STK - 128) T L RNG m st d LB LBL FK ra sp sk tp fc fc' lo B m1 m2 m' Xk X st' d' LBL' RNG' W1 W2
             Hpre ltac:(lia) ltac:(lia) ltac:(lia) K8 MU1 WM1 OK1' Hpost2 MU2 WM2 OK2' MI' STF' XS'
             (fun a Ha => XSH a ltac:(lia))).
  Qed.

  

  Lemma gzv_post_foldA : forall (sp tp : word) (L : alayout) (RNG RNG2 RNGf : footprint) (LB LBL LBL2 LBLf : list ablk3)
      (FK : list ablock) (lo B p : Z) (m m2 mf : mem) (st2 stf : PStateA) (d d2 df : DSA) (fc2 fcf : bv 32)
      (g g2 gf : gzst) (Xt : Z -> Prop),
    call_postA STK sp tp L RNG LB LBL FK (fun a => gzfpA (Lof d LBL) p g a \/ gzfpA (Lof d2 LBL2) p g2 a) lo m st2 d2 m2
      LBL2 fc2 B RNG2 ->
    GzCallAU.gz_bkeepA d d2 LBL (fun a => gzfpA (Lof d LBL) p g a \/ gzfpA (Lof d2 LBL2) p g2 a) ->
    GzCallAU.gz_lkeepA d d2 LBL LBL2 ->
    (forall a, gzfpA (Lof d2 LBL2) p g2 a ->
       gzfpA (Lof d LBL) p g a \/ ~ aclientS (blocksA LB LBL FK) (bv_unsigned sp) a) ->
    DState.d_alloc_n d <= DState.d_alloc_n d2 ->
    Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d) ->
    LibBlkMapA.lbl_relA (DState.d_blocks d) LBL ->
    call_postA STK sp tp L RNG2 LB LBL2 FK Xt lo m2 stf df mf LBLf fcf B RNGf ->
    GzCallAU.gz_bkeepA d2 df LBL2 Xt -> GzCallAU.gz_lkeepA d2 df LBL2 LBLf -> gzv_oldkeepA d2 df ->
    (forall a, Xt a -> gzfpA (Lof d2 LBL2) p g2 a \/ gzfpA (Lof d LBL) p g a
                       \/ ~ aclientS (blocksA LB LBL FK) (bv_unsigned sp) a) ->
    call_postA STK sp tp L RNG LB LBL FK (fun a => gzfpA (Lof d LBL) p g a \/ gzfpA (Lof df LBLf) p gf a) lo m stf df mf
      LBLf fcf B RNGf
    /\ GzCallAU.gz_bkeepA d df LBL (fun a => gzfpA (Lof d LBL) p g a \/ gzfpA (Lof df LBLf) p gf a)
    /\ GzCallAU.gz_lkeepA d df LBL LBLf.
  Proof using A_TRANS A_MONO A_LIST A_NONCL C_HEAP A_IDEQ.
    intros sp tp L RNG RNG2 RNGf LB LBL LBL2 LBLf FK lo B p m m2 mf st2 stf d d2 df fc2 fcf g g2 gf Xt
      Q1 BK1 LK1 H1 A12 LT LR Q2 BK2 LK2 OK2 H2.
    set (X1 := fun a => gzfpA (Lof d LBL) p g a \/ gzfpA (Lof d2 LBL2) p g2 a) in *.
    pose proof Q1 as Q1c. destruct Q1c as ((_ & _ & _ & _ & AH2 & LR2 & _ & _ & _ & _ & KP1 & _) & _ & ND2 & _).
    pose proof (@GzDpostSeqAU.gz_call_post_transA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA
                  sys_fpA rt_cellsS glob_shzS A_TRANS A_MONO A_LIST STK sp tp L RNG RNG2 RNGf LB LBL LBL2 LBLf FK X1 Xt lo B
                  m m2 mf st2 stf d2 df fc2 fcf Q1 Q2) as QT.
     
    assert (NAR : forall a, aclientS (blocksA LB LBL FK) (bv_unsigned sp) a -> (X1 a \/ Xt a) -> gzfpA (Lof d LBL) p g a).
    { intros a CL [[HA | HA] | HA].
      - exact HA.
      - destruct (H1 a HA) as [HB | HB]; [exact HB | contradiction].
      - destruct (H2 a HA) as [HB | [HB | HB]]; [| exact HB | contradiction].
        destruct (H1 a HB) as [HC | HC]; [exact HC | contradiction]. }
     
    assert (CLK : forall k a, In k LBL -> LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
                    aclientS (blocksA LB LBL FK) (bv_unsigned sp) a).
    { intros k a Hk Ha. apply (C_HEAP _ _ a k); [| exact Ha].
      unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. exact Hk. }
    destruct QT as ((FPK & MI & STKf & RX & AHf & LRf & APf & SC & EC & SR & KPf & RT & GL & SZ & SW) & XP & NDf & IDS).
    split; [| split].
    - split; [| exact (conj XP (conj NDf IDS))].
      unfold GzCallAU.gz_dpostA.
      split; [exact FPK |]. split; [exact MI |]. split; [exact STKf |]. split; [exact RX |]. split; [exact AHf |].
      split; [exact LRf |].
      split.
      { apply (A_NONCL _ _ _ _ m mf APf). intros a [HX | HX]; [| left; right; exact HX].
        destruct HX as [[HA | HA] | HA].
        - left. left. left. exact HA.
        - destruct (H1 a HA) as [HB | HB]; [left; left; left; exact HB | right; exact HB].
        - destruct (H2 a HA) as [HB | [HB | HB]].
          + destruct (H1 a HB) as [HC | HC]; [left; left; left; exact HC | right; exact HC].
          + left. left. left. exact HB.
          + right. exact HB. }
      split; [exact SC |]. split; [exact EC |]. split; [exact SR |].
      split.
      { intros k Hk. destruct (KPf k Hk) as [HL | HB]; [left; exact HL |].
        right. intros a Ha. left. exact (NAR a (CLK k a Hk Ha) (HB a Ha)). }
      split; [exact RT |]. split; [exact GL |]. exact (conj SZ SW).
    - intros x e Hl. destruct (BK1 x e Hl) as [Hl2 | ALL1].
      + destruct (BK2 x e Hl2) as [Hlf | ALL2]; [left; exact Hlf |].
        right. intros k Hk Pk a Ha. left.
        destruct (KP1 k Hk) as [Hk2 | B1].
        * exact (NAR a (CLK k a Hk Ha) (or_intror (ALL2 k Hk2 Pk a Ha))).
        * exact (NAR a (CLK k a Hk Ha) (or_introl (B1 a Ha))).
      + right. intros k Hk Pk a Ha. left. exact (NAR a (CLK k a Hk Ha) (or_introl (ALL1 k Hk Pk a Ha))).
    - apply (gzv_lkeep_transA d d2 df LBL LBL2 LBLf LK1 LK2 OK2 LT A12 LR LR2 ND2).
      intros k1 k2 I1 I2 E. apply (A_IDEQ L RNG2 (psa_m st2) (blocksA LB LBL2 FK) m2 k1 k2 AH2); [| | exact E].
      + unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. exact I1.
      + unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. exact I2.
  Qed.

  

  Theorem gzv_error_segA : forall {Bt : Type} (k : gzst -> GH -> SMZ Bt)
      (err : Z) (msg : option (list Z)) (n2 j2 : Z) (own2 : gzst -> list N) (R2 : gzst -> Bt -> list N -> Prop)
      (fk : Z) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (lo B q p : Z) (g : gzst) (cs : list cell)
      (Q : Bt * DSA -> PStateA -> footprint -> machine_state -> Prop),
    call_preA GZERROR_DEPTH_A GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
    lpinA m tp ->
    bv_unsigned sp = q - fk -> q <= 2 ^ 47 ->
    rw_cells psegsAUS m (q - fk) cs -> Z.of_nat (cells_size cs) = fk ->
    (forall a, q - fk <= a < q -> ~ GzOpenSAU.gz_error_xA (Lof d LBL) p g a /\ ~ xsysA tp a) ->
    bv_unsigned a0 = p -> 0 < p -> bv_signed a1 = err -> gz_s32 err ->
    match msg with
    | Some s =>
        GzCallP.cstr_at psegsAUS str_out m (bv_unsigned a2) s /\ 0 < bv_unsigned a2 /\ bv_unsigned a2 <= ATOP
        /\ Z.of_nat (length s) <= 40
        /\ (exists slack : list byte,
              GzOpenS.msg_slack psegsAUS m (bv_unsigned a2) s slack
              /\ GzOpenSAU.kept_roA sched_fp errno_addrA sys_fpA aclientS (blocksA LB LBL FK) sp tp (bv_unsigned a2)
                   (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
              /\ GzOpenSAU.str_shA RNG m (bv_unsigned a2) (Z.of_nat (length s) + 1)
                   (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
              /\ GzOpenSAU.gz_msg_roA (bv_unsigned a2) s
              /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m (bv_unsigned a2)
                   (Z.of_nat (length s) + 1)
              /\ GzOpenSAU.msg_avoids_xA (Lof d LBL) p g (bv_unsigned a2) (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
              /\ bv_unsigned a2 + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= 2^47)
    | None => bv_unsigned a2 = 0
    end ->
    GzPathS.gz_path_ok g ->
    GzStateAU.gzrepA gz_defrep gz_infrep m (Lof d LBL) p g ->
    GzStateBlkA.gz_in_heapA (Lof d LBL) g LBL ->
    GzReadRun.gz_msgok g -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
    (forall g1 kept, (Permutation (gz_blks g1) kept /\ exists alloc, g1 = gz_error_m g err msg alloc) ->
       SRF.gz_runL n2 j2 ZHooksD.G0 (k g1) (own2 g1) (R2 g1)) ->
    (forall g1, SRF.gz_lfr ZHooksD.G0 (k g1)) ->
    (forall (g1 : gzst) (d1 : DSA) (st1 : PStateA) (RNG1 : footprint) (m1 : mem) (LBL1 : list ablk3)
            (F1 : bvmap 5 word) (fc1 : bv 32) (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       (exists alloc, g1 = gz_error_m g err msg alloc) ->
       (forall r, bv_unsigned r <> 10 ->
          LinuxProcessSemantics.Riscv.Sem.reg_get F1 r = LinuxProcessSemantics.Riscv.Sem.reg_get F r) ->
       call_postA GZERROR_DEPTH_A sp tp L RNG LB LBL FK (GzOpenSAU.gz_error_xA (Lof d LBL) p g) lo m st1 d1 m1 LBL1 fc1 B
         RNG1 ->
       GzCallAU.gz_bkeepA d d1 LBL (GzOpenSAU.gz_error_xA (Lof d LBL) p g) ->
       GzCallAU.gz_lkeepA d d1 LBL LBL1 ->
       GzOpenSAU.gz_error_lookup_keepA g d d1 ->
       GzStateAU.gzrepA gz_defrep gz_infrep m1 (Lof d1 LBL1) p g1 ->
       GzStateBlkA.gz_in_heapA (Lof d1 LBL1) g1 LBL1 ->
       rw_cells psegsAUS m1 (q - fk) cs ->
       DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
       DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + GzOpenS.GZERROR_TICKS ->
       SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) ->
       gzv_oldkeepA d d1 ->
       (forall b, In b (gz_blks g1) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG1 (liftA (k g1) d1) st1 Q
         (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3' t4' t5' t6')
             F1 (ret_pc ra) fc1 None m1 (seg_rom psegsAUS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (liftA (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g err msg) (fun g1 => k g1 hk)) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gz_error) fc None m (seg_rom psegsAUS)).
  Proof using HGERR C_APRES C_ABOVE.
    intros Bt k err msg n2 j2 own2 R2 fk L RNG m st d LB LBL FK ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4
      s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo B q p g cs Q
      Hpre HLP HSP HQ RC HFK HX Ha0 Hp Ha1 Herr Hmsg Hpath Hrep Hinh Hmok SW RUN2 LFR HC.
    pose proof Hpre as Hp0.
    destruct Hp0 as [(_ & LR & NDd & _ & P5 & _) (X1 & _ & _ & _ & X5 & _ & _ & A0 & AT & _ & (IDLT & _) & _)].
     
    assert (RQ : forall s, msg = Some s -> forall b, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT (ZHooksD.ZA b (gz_msg_size g s))).
    { intros s Es b. subst msg. destruct Hmsg as (_ & _ & _ & Hlen & _).
      apply GzArmReqsB.req_ok_range. unfold gz_msg_size. unfold GzPathS.gz_path_ok, GzPathS.GZ_PATH_MAX in Hpath. lia. }
    pose proof (GzErrorRun.gz_error_runL ZHooksD.G0 g err msg (gz_blks g) Hmok ltac:(apply Permutation_refl) RQ) as RUN1.
    pose proof (HGERR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc L RNG
                  m st d LB LBL FK p g err msg lo B Ha0 Hp Ha1 Herr ltac:(destruct msg; [destruct Hmsg as (str & positive & _ & facts); exact (conj str (conj positive facts))|exact Hmsg]) Hpath Hrep Hinh HLP Hpre) as HG.
    destruct Hinh as (NDB & INB & _). apply gzv_nodup_listA in NDB.
    eapply (gzv_seqA (fun hk => GzErrorS.gz_error_h hk g err msg) k RNG d st 1 1 n2 j2 (gz_blks g) _ own2 R2 _ Q _ SW RUN1
             RUN2 LFR).
    - exact NDB.
    - intros b Hb. destruct (INB b Hb) as (kb & Lb & _).
      destruct (proj1 (gzv_bmap_lookupA _ _ b LR) kb Lb) as (n & Hl & _).
      apply in_map_iff. exists (b, (fst (fst kb), n)). split; [reflexivity | exact (ZliftTblF.blk_lookup_In b _ _ Hl)].
    - exact NDd.
    - exact IDLT.
    - exact A0.
    - unfold GzOpenS.GZERROR_TICKS in AT. lia.
    - exact HG.
    - intros g1 d1 st1 RNG1 ms1 (F' & fc' & HF & POST) (kept & (PK & EG) & KB) OLD SCH CFG ALC SW1.
      destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & LBL1
                        & EMS & CP & BK & LK & REP1 & INH1 & ELK).
      subst ms1.
      apply (HC g1 d1 st1 RNG1 m1 LBL1 F' fc' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' EG HF CP BK LK ELK
               REP1 INH1).
      + apply (gzv_keep_frameA GZERROR_DEPTH_A sp tp L RNG LB LBL FK (GzOpenSAU.gz_error_xA (Lof d LBL) p g) lo m st1 d1 m1 LBL1
                 fc' B RNG1 (q - fk) cs CP); [lia | lia | | exact RC].
        intros a Ha. apply HX. lia.
      + exact SCH.
      + exact CFG.
      + unfold GzOpenS.GZERROR_TICKS. lia.
      + exact SW1.
      + exact OLD.
      + intros b Hb. apply KB. eapply Permutation_in; [exact PK | exact Hb].
  Qed.
End GzVprintfStepAU.
