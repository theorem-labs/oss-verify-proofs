(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP TrampSysStmtS SchedRepS GzRheapGapP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep VmCells DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZLiftFacts ZLiftSFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require KillFrameS GzCloseRunNoWf GzBoundS GzOpenM GzDopenM ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunS GzRunFacts GzRunNoWf GzOpenRunNoWf GzDopenRun LibBlkMap GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt GzCallP GzStateP GzLocaleP ZliftSExitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRepsC GzCallConcP kill_stmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzArmCallP GzArmCallPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzDopenS GzOpenSB GzOpenWrapSB GzStrKeptRoP GzCloseS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdErrno GzWrErrno HdropModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require LibRepPendGzS gzdopen_siteOS gzopen_siteOS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import hput_siteS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
Module GSG := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.
Module GRC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.    
Module RIPG := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.RMalloc_ifaceP.    
Module ZLSG := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.

 
 
 
Lemma mbind_ret_invG : forall (A B : Type) (m : Prog.M A) (f : A -> Prog.M B) (b : B),
  Prog.mbind m f = Prog.MRet b -> exists a, m = Prog.MRet a /\ f a = Prog.MRet b.
Proof. intros A B m f b H. destruct m; cbn in H; try discriminate. exists a. split; [reflexivity| exact H]. Qed.

Lemma sbind_ret_invG : forall (St A B : Type) (m : ZIface.SM St A) (f : A -> ZIface.SM St B) (s : St) (b : B) (s' : St),
  ZIface.sbind m f s = Prog.MRet (b, s') -> exists a s1, m s = Prog.MRet (a, s1) /\ f a s1 = Prog.MRet (b, s').
Proof.
  intros St A B m f s b s' H. unfold ZIface.sbind in H.
  destruct (mbind_ret_invG _ _ _ _ _ H) as ([a s1] & E1 & E2). exists a, s1. split; [exact E1| exact E2].
Qed.

Local Ltac rcG H := cbv beta iota in H; unfold ZIface.sret in H; cbv beta iota in H; congruence.

Definition opened_shapeG (g : GSG.gzst) : Prop :=
  exists self pblk path gm fd st, g = GSG.gz_opened self pblk path gm fd st.

Lemma gz_open_tail_shapeG : forall (G : Type) (hk : ZHooksS.gzhooks G) self pblk path gm fd s g s',
  GzOpenM.gz_open_tail hk self pblk path gm fd s = Prog.MRet (Some g, s') -> opened_shapeG g.
Proof.
  intros G hk self pblk path gm fd s g s' H. unfold GzOpenM.gz_open_tail in H. revert H.
  destruct (GSG.gm_mode gm =? GSG.GZ_APPEND); intros H.
  - destruct (sbind_ret_invG _ _ _ _ _ _ _ _ H) as (a & s1 & _ & E2). cbn in E2. injection E2 as <- _.
    eexists _, _, _, _, _, _. reflexivity.
  - revert H. destruct (GSG.gm_mode gm =? GSG.GZ_READ); intros H.
    + destruct (sbind_ret_invG _ _ _ _ _ _ _ _ H) as (a & s1 & _ & E2). cbn in E2. injection E2 as <- _.
      eexists _, _, _, _, _, _. reflexivity.
    + cbn in H. injection H as <- _. eexists _, _, _, _, _, _. reflexivity.
Qed.

Lemma gz_open_shapeG : forall (G : Type) (hk : ZHooksS.gzhooks G) path fd mode s g s',
  GzOpenM.gz_open_m hk path fd mode s = Prog.MRet (Some g, s') -> opened_shapeG g.
Proof.
  intros G hk path fd mode s g s' H. unfold GzOpenM.gz_open_m in H.
  destruct (sbind_ret_invG _ _ _ _ _ _ _ _ H) as (r & s1 & _ & H1). clear H. cbv beta in H1.
  destruct r as [[self ?]|]; [| rcG H1].
  revert H1. destruct (GSG.gz_mode_of mode) as [gm|] eqn:GM; intros H1.
  2:{ destruct (sbind_ret_invG _ _ _ _ _ _ _ _ H1) as (a & s2 & _ & E2). rcG E2. }
  destruct (sbind_ret_invG _ _ _ _ _ _ _ _ H1) as (r2 & s2 & _ & H2). clear H1. cbv beta in H2.
  destruct r2 as [[pblk ?]|].
  2:{ destruct (sbind_ret_invG _ _ _ _ _ _ _ _ H2) as (a & s3 & _ & E3). rcG E3. }
  revert H2. destruct (fd =? -1); intros H2.
  - destruct (sbind_ret_invG _ _ _ _ _ _ _ _ H2) as (fd' & s3 & _ & H3). clear H2. cbv beta in H3.
    revert H3. destruct (fd' =? -1); intros H3.
    + destruct (sbind_ret_invG _ _ _ _ _ _ _ _ H3) as (a & s4 & _ & H4). cbv beta in H4.
      destruct (sbind_ret_invG _ _ _ _ _ _ _ _ H4) as (a' & s5 & _ & H5). rcG H5.
    + exact (gz_open_tail_shapeG _ _ _ _ _ _ _ _ _ _ H3).
  - destruct (sbind_ret_invG _ _ _ _ _ _ _ _ H2) as (u & s3 & _ & H3). cbv beta in H3.
    exact (gz_open_tail_shapeG _ _ _ _ _ _ _ _ _ _ H3).
Qed.

Lemma gzopen_shapeG : forall (G : Type) (hk : ZHooksS.gzhooks G) path mode s g s',
  GzOpenM.gzopen_m hk path mode s = Prog.MRet (Some g, s') -> opened_shapeG g.
Proof. intros G hk path mode s g s' H. unfold GzOpenM.gzopen_m in H. exact (gz_open_shapeG _ _ _ _ _ _ _ _ H). Qed.

 
Lemma opened_freshG : forall g, opened_shapeG g ->
  GzBoundS.gz_lowU g /\ GzBoundS.gz_sum g = 0 /\ GSG.gz_have g = 0 /\ GSG.gz_size g = 0 /\ GSG.gz_strm g = GSG.GzNoStrm.
Proof.
  intros g (self & pblk & path & gm & fd & st & ->). unfold GzBoundS.gz_lowU, GzBoundS.gz_sum, GSG.gz_opened.
  destruct (GSG.gm_mode gm =? GSG.GZ_READ); cbn; repeat split; try lia; reflexivity.
Qed.



Lemma opened_rhinv_restG : forall g, opened_shapeG g ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.WQ g
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzUI g
  /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzWB g
  /\ (GSG.gz_how g = GSG.COPY -> GSG.gz_avail_in g = 0).
Proof.
  intros g (self & pblk & path & gm & fd & st & ->).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.WQ, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzUI,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.GzWB, GSG.gz_opened.
  destruct (GSG.gm_mode gm =? GSG.GZ_READ); cbn;
    repeat split; intros; first [discriminate | reflexivity | exact I | lia | idtac].
Qed.



Lemma opened_rhinv_newG : forall g, opened_shapeG g -> GSG.gz_mode g = GSG.GZ_READ ->
  (GSG.gz_size g = 0 -> GSG.gz_how g = GSG.LOOK /\ GSG.gz_again g = 0)
  /\ (GSG.gz_how g <> GSG.COPY -> GSG.gz_eof g <> 0 -> GSG.gz_again g = 0 \/ GSG.gz_avail_in g = 0).
Proof.
  intros g (self & pblk & path & gm & fd & st & ->). unfold GSG.gz_opened. cbv zeta.
  destruct (GSG.gm_mode gm =? GSG.GZ_READ); cbn; intros MR.
  - split; [intros _; split; reflexivity| intros _ E; exfalso; apply E; reflexivity].
  - exfalso. unfold GSG.GZ_READ, GSG.GZ_WRITE in MR. lia.
Qed.

 
Definition open_RKG (r : option GSG.gzst) (kept : list N) : Prop :=
  match r with None => kept = [] | Some g => kept = GSG.gz_blks g /\ GzOpenRunNoWf.gz_open_ok g end.

Lemma gzopen_runKG : forall garb path mode, Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX ->
  GzRunNoWf.gz_runL_nowf GzOpenRunNoWf.GZOPEN_TICKS GzOpenRunNoWf.GZOPEN_TICKS garb
    (fun hk => GzOpenM.gzopen_m hk path mode) [] open_RKG.
Proof.
  intros garb path mode HP.
  apply (GzRunNoWf.gz_runL_weaken_nowf GzOpenRunNoWf.GZOPEN_TICKS GzOpenRunNoWf.GZOPEN_TICKS GzOpenRunNoWf.GZOPEN_TICKS
           GzOpenRunNoWf.GZOPEN_TICKS garb _ [] (GzOpenRunNoWf.open_Ro []));
    [lia| lia| | exact (GzOpenRunNoWf.gz_open_runL garb [] path (-1) mode HP)].
  intros [g|] kept [HN HS]; unfold open_RKG.
  - destruct (HS g eq_refl) as [Ek Hok]. cbn [app] in Ek. split; [exact Ek| exact Hok].
  - pose proof (HN eq_refl) as H0. apply Permutation_sym, Permutation_nil in H0. exact H0.
Qed.

 
Lemma m32_smallG : forall x, 0 <= x < 2^32 -> DslBytes.m32 x = x.
Proof. intros x H. rewrite DslBytes.m32_mod. unfold DslBytes.two32. apply Z.mod_small. lia. Qed.

Lemma blk_lookup_app_inG : forall (nb bs : list (N * (bptr * Z))) b, In b (map fst nb) ->
  exists e, ZHooksD.blk_lookup b (nb ++ bs) = Some e.
Proof.
  induction nb as [|[b' e'] nb IH]; intros bs b Hin; cbn in Hin |- *; [contradiction|].
  destruct (N.eqb_spec b' b) as [->|NE]; [exists e'; reflexivity|].
  destruct Hin as [E|Hin]; [exfalso; exact (NE E)| exact (IH bs b Hin)].
Qed.

Lemma blk_remove_app_inG : forall (nb bs : list (N * (bptr * Z))) b, In b (map fst nb) ->
  ZHooksD.blk_remove b (nb ++ bs) = ZHooksD.blk_remove b nb ++ bs.
Proof.
  induction nb as [|[b' e'] nb IH]; intros bs b Hin; cbn in Hin |- *; [contradiction|].
  destruct (N.eqb_spec b' b) as [->|NE]; [reflexivity|].
  destruct Hin as [E|Hin]; [exfalso; exact (NE E)| rewrite (IH bs b Hin); reflexivity].
Qed.

Lemma blk_lookup_notinG : forall (l : list (N * (bptr * Z))) b, ~ In b (map fst l) -> ZHooksD.blk_lookup b l = None.
Proof.
  induction l as [|[b' e'] l IH]; intros b Hn; cbn in Hn |- *; [reflexivity|].
  destruct (N.eqb_spec b' b) as [->|NE]; [exfalso; apply Hn; left; reflexivity|].
  apply IH. intros Hin. apply Hn. right. exact Hin.
Qed.

Lemma map_fst_blk_removeG : forall (l : list (N * (bptr * Z))) b,
  map fst (ZHooksD.blk_remove b l) = GzRunS.gz_rem1 b (map fst l).
Proof.
  induction l as [|[b' e'] l IH]; intros b; [reflexivity|]. cbn.
  destruct (N.eqb b' b); [reflexivity| cbn; rewrite IH; reflexivity].
Qed.

Lemma gz_rem1_notinG : forall b l, ~ In b l -> GzRunS.gz_rem1 b l = l.
Proof.
  induction l as [|x l IH]; intros Hn; [reflexivity|]. cbn.
  destruct (N.eqb_spec x b) as [->|NE]; [exfalso; apply Hn; left; reflexivity|].
  rewrite IH; [reflexivity|]. intros Hin. apply Hn. right. exact Hin.
Qed.

Lemma gz_rem1_inclG : forall b l x, In x (GzRunS.gz_rem1 b l) -> In x l.
Proof.
  induction l as [|y l IH]; intros x H; cbn in H; [contradiction|].
  destruct (N.eqb y b); [right; exact H|]. destruct H as [<-|H]; [left; reflexivity| right; exact (IH x H)].
Qed.

Lemma gz_rem1_nodupG : forall b l, List.NoDup l -> List.NoDup (GzRunS.gz_rem1 b l).
Proof.
  induction l as [|y l IH]; intros ND; [constructor|]. inversion ND as [|y' l' NI ND' E]; subst. cbn.
  destruct (N.eqb y b); [exact ND'|]. constructor; [| exact (IH ND')]. intros Hin. apply NI. exact (gz_rem1_inclG b l y Hin).
Qed.

Lemma gz_kept_consG : forall own e es, GzRunS.gz_kept own (e :: es) =
  GzRunS.gz_kept (match e with ZHooksD.ZA b _ => own ++ [b] | ZHooksD.ZF b => GzRunS.gz_rem1 b own | ZHooksD.ZD _ => own end) es.
Proof. intros own e es. reflexivity. Qed.

Lemma rapply_grantsG : forall (bs : list (N * (bptr * Z))) t0 es t G L nb ps,
  GzRunS.gz_events_ok t [] G es ->
  (forall x, In x bs -> Z.of_N (fst x) < t0) ->
  (forall b, In b G -> t0 <= Z.of_N b < t) ->
  (forall b, In b L -> In b G) ->
  Permutation (map fst nb) L -> List.NoDup (map fst nb) ->
  0 <= t0 <= t -> t + Z.of_nat (GzRunS.gz_ntick es) < 2^32 ->
  length ps = ZLSG.nZA es ->
  exists nb', ZLSG.rapply es ps (nb ++ bs) = nb' ++ bs
    /\ Permutation (map fst nb') (GzRunS.gz_kept L es) /\ List.NoDup (map fst nb')
    /\ (forall b, In b (map fst nb') -> t0 <= Z.of_N b).
Proof.
  intros bs t0. induction es as [|e es IH]; intros t G L nb ps EV BS GR LG PM ND T0 TN PS.
  - exists nb. split; [reflexivity|]. split; [exact PM|]. split; [exact ND|].
    intros b Hb. apply (GR b). apply LG. eapply Permutation_in; [exact PM| exact Hb].
  - destruct e as [b req|i|b]; cbn [GzRunS.gz_events_ok] in EV; rewrite gz_kept_consG.
    + destruct EV as [Eb EV]. cbn [ZLSG.nZA] in PS. destruct ps as [|p ps]; [discriminate PS|]. cbn [length] in PS.
      injection PS as PS. cbn [GzRunS.gz_ntick] in TN. rewrite Nat2Z.inj_succ in TN.
      rewrite m32_smallG in EV by lia.
      assert (Bt : Z.of_N b = t) by (subst b; rewrite Z2N.id; lia).
      assert (NB : ~ In b (map fst nb)).
      { intros Hin. assert (HG : In b G) by (apply LG; eapply Permutation_in; [exact PM| exact Hin]).
        pose proof (GR b HG). lia. }
      destruct (IH (t + 1) (b :: G) (L ++ [b]) ((b, (p, req)) :: nb) ps EV BS) as (nb' & E & P & N & F).
      * intros x [<-|Hx]; [lia| pose proof (GR x Hx); lia].
      * intros x Hx. apply in_app_or in Hx. destruct Hx as [Hx|[<-|[]]]; [right; exact (LG x Hx)| left; reflexivity].
      * cbn [map fst]. eapply Permutation_trans; [| apply Permutation_cons_append]. apply Permutation_cons; [reflexivity| exact PM].
      * cbn [map fst]. constructor; [exact NB| exact ND].
      * lia.
      * lia.
      * exact PS.
      * exists nb'. split; [cbn [ZLSG.rapply app]; exact E| auto].
    + destruct EV as [Ei EV]. cbn [ZLSG.nZA] in PS. cbn [GzRunS.gz_ntick] in TN. rewrite Nat2Z.inj_succ in TN.
      rewrite m32_smallG in EV by lia.
      destruct (IH (t + 1) G L nb ps EV BS) as (nb' & E & P & N & F); try assumption; try lia.
      * intros x Hx. pose proof (GR x Hx). lia.
      * exists nb'. split; [cbn [ZLSG.rapply]; exact E| auto].
    + destruct EV as [[[]|HbG] EV]. cbn [ZLSG.nZA] in PS. cbn [GzRunS.gz_ntick] in TN.
      destruct (in_dec N.eq_dec b (map fst nb)) as [Hin|Hn].
      * destruct (blk_lookup_app_inG nb bs b Hin) as (e & Le).
        destruct (IH t G (GzRunS.gz_rem1 b L) (ZHooksD.blk_remove b nb) ps EV BS GR) as (nb' & E & P & N & F).
        -- intros x Hx. apply LG. exact (gz_rem1_inclG b L x Hx).
        -- rewrite map_fst_blk_removeG. apply GzRunFacts.gz_rem1_perm_cong. exact PM.
        -- rewrite map_fst_blk_removeG. apply gz_rem1_nodupG. exact ND.
        -- exact T0.
        -- exact TN.
        -- exact PS.
        -- exists nb'. split; [| auto]. cbn [ZLSG.rapply]. rewrite Le, blk_remove_app_inG by exact Hin. exact E.
      * assert (NBS : ~ In b (map fst (nb ++ bs))).
        { rewrite map_app. intros Hx. apply in_app_or in Hx. destruct Hx as [Hx|Hx]; [exact (Hn Hx)|].
          apply in_map_iff in Hx. destruct Hx as (x & Ex & Hx). pose proof (BS x Hx). pose proof (GR b HbG). subst b. lia. }
        assert (NL : ~ In b L) by (intros HL; apply Hn; eapply Permutation_in; [apply Permutation_sym; exact PM| exact HL]).
        rewrite (gz_rem1_notinG b L NL).
        destruct (IH t G L nb ps EV BS GR LG PM ND T0 TN PS) as (nb' & E & P & N & F).
        exists nb'. split; [| auto]. cbn [ZLSG.rapply]. rewrite (blk_lookup_notinG _ b NBS). exact E.
Qed.

 
 
 
Lemma lbl_rel_splitG : forall nb bl (L : list block), LibBlkMap.lbl_rel (nb ++ bl) L ->
  exists NL L0, L = NL ++ L0 /\ LibBlkMap.lbl_rel nb NL /\ LibBlkMap.lbl_rel bl L0.
Proof.
  induction nb as [|[b [p n]] nb IH]; intros bl L H.
  - exists [], L. split; [reflexivity|]. split; [exact I| exact H].
  - destruct L as [|k L]; cbn in H; [contradiction|]. destruct H as (E1 & E2 & H).
    destruct (IH bl L H) as (NL & L0 & -> & H1 & H2). exists (k :: NL), L0. split; [reflexivity|].
    split; [cbn; repeat split; assumption| exact H2].
Qed.

Lemma lbl_rel_idsG : forall bl (L : list block), LibBlkMap.lbl_rel bl L -> map blk_id L = map (fun x => fst (snd x)) bl.
Proof.
  induction bl as [|[b [p n]] bl IH]; intros [|k L] H; cbn in H |- *; try contradiction; try reflexivity.
  destruct H as (E1 & E2 & H). rewrite E1, (IH L H). reflexivity.
Qed.

Lemma lbl_rel_uniqG : forall bl (A B : list block), LibBlkMap.lbl_rel bl A -> LibBlkMap.lbl_rel bl B ->
  List.NoDup (map blk_id B) -> (forall k, In k A -> In k B) -> A = B.
Proof.
  induction bl as [|[b [p n]] bl IH]; intros [|a A] [|b' B] HA HB ND INC; cbn in HA, HB; try contradiction; try reflexivity.
  destruct HA as (EA1 & EA2 & HA). destruct HB as (EB1 & EB2 & HB).
  cbn [map] in ND. inversion ND as [|x xs NI ND' Ex]; subst x xs.
  assert (IDS : map blk_id A = map blk_id B) by (rewrite (lbl_rel_idsG _ _ HA), (lbl_rel_idsG _ _ HB); reflexivity).
  assert (Ea : a = b').
  { destruct (INC a (or_introl eq_refl)) as [E|Ia]; [symmetry; exact E|].
    exfalso. apply NI. rewrite EB1, <- EA1. apply in_map. exact Ia. }
  subst b'. f_equal. apply (IH A B HA HB ND').
  intros k Hk. destruct (INC k (or_intror Hk)) as [E|Ik]; [| exact Ik].
  exfalso. apply NI. rewrite E, <- IDS. apply in_map. exact Hk.
Qed.

 
Lemma lbl_keep_splitG : forall nb bl (LBL LBL' : list block), LibBlkMap.lbl_rel bl LBL -> LibBlkMap.lbl_rel (nb ++ bl) LBL' ->
  List.NoDup (map blk_id LBL') -> (forall k, In k LBL -> In k LBL') ->
  exists NL, LBL' = NL ++ LBL /\ LibBlkMap.lbl_rel nb NL.
Proof.
  intros nb bl LBL LBL' R0 R' ND IN.
  destruct (lbl_rel_splitG nb bl LBL' R') as (NL & L0 & -> & R1 & R2).
  assert (EQ : LBL = L0).
  { apply (lbl_rel_uniqG bl LBL L0 R0 R2).
    - rewrite map_app in ND. exact (NoDup_app_remove_l _ _ ND).
    - intros k Hk. destruct (in_app_or _ _ _ (IN k Hk)) as [Hn|Hl]; [| exact Hl]. exfalso.
      assert (Ik : In (blk_id k) (map blk_id L0)).
      { rewrite (lbl_rel_idsG _ _ R2), <- (lbl_rel_idsG _ _ R0). apply in_map. exact Hk. }
      apply in_map_iff in Ik. destruct Ik as (k2 & E2 & I2).
      exact (GzArmCallPf.nodup_app_ids NL L0 k k2 ND Hn I2 (eq_sym E2)). }
  exists NL. rewrite EQ. split; [reflexivity| exact R1].
Qed.

 
Lemma bmap_of_inG : forall bl (L : list block) k, LibBlkMap.lbl_rel bl L -> List.NoDup (map fst bl) -> In k L ->
  exists x e, ZHooksD.blk_lookup x bl = Some e /\ LibBlkMap.bmap bl L x = Some k.
Proof.
  induction bl as [|[b [p n]] bl IH]; intros [|k0 L] k H ND Hk; cbn in H, Hk; try contradiction.
  destruct H as (E1 & E2 & H). cbn [map fst] in ND. inversion ND as [|x xs NI ND' Ex]; subst x xs.
  destruct Hk as [<-|Hk].
  - exists b, (p, n). cbn. rewrite N.eqb_refl. split; reflexivity.
  - destruct (IH L k H ND' Hk) as (x & e & Lx & Bx). exists x, e.
    assert (NE : b <> x).
    { intros <-. apply NI. clear -Lx. induction bl as [|[b' e'] bl IHb]; cbn in Lx |- *; [discriminate Lx|].
      destruct (N.eqb_spec b' b) as [->|_]; [left; reflexivity| right; exact (IHb Lx)]. }
    cbn. destruct (N.eqb_spec b x) as [E|_]; [exfalso; exact (NE E)|]. split; [exact Lx| exact Bx].
Qed.

 
Lemma blk_lookup_app_notinG : forall (nb bl : list (N * (bptr * Z))) x, ~ In x (map fst nb) ->
  ZHooksD.blk_lookup x (nb ++ bl) = ZHooksD.blk_lookup x bl.
Proof.
  induction nb as [|[b e] nb IH]; intros bl x Hn; [reflexivity|]. cbn in Hn |- *.
  destruct (N.eqb_spec b x) as [->|_]; [exfalso; apply Hn; left; reflexivity|].
  apply IH. intros H. apply Hn. right. exact H.
Qed.

Lemma lookup_some_inG : forall (bl : list (N * (bptr * Z))) x e, ZHooksD.blk_lookup x bl = Some e -> In x (map fst bl).
Proof.
  induction bl as [|[b e'] bl IH]; intros x e H; cbn in H |- *; [discriminate H|].
  destruct (N.eqb_spec b x) as [->|_]; [left; reflexivity| right; exact (IH x e H)].
Qed.

 
Lemma zapplyS_fieldsG : forall l ps g (d : DS),
  d_blocks (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftSFacts.zapplyS l ps g d) = ZLSG.rapply l ps (d_blocks d)
  /\ d_h (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftSFacts.zapplyS l ps g d) = d_h d
  /\ d_alloc_n (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftSFacts.zapplyS l ps g d) = ZHooksS.gs_tick g
  /\ d_t (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftSFacts.zapplyS l ps g d)
     = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) (ZHooksS.gs_sys g)) (ZHooksS.gs_errno g)
  /\ GzArmCallP.zlift_exit d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftSFacts.zapplyS l ps g d).
Proof. intros l ps g d. destruct d; repeat split; reflexivity. Qed.

 
Lemma bmap_app_inG : forall nb bl (NL L : list block) b k, LibBlkMap.lbl_rel nb NL -> In b (map fst nb) ->
  LibBlkMap.bmap (nb ++ bl) (NL ++ L) b = Some k -> In k NL.
Proof.
  induction nb as [|[b' [p n]] nb IH]; intros bl NL L b k R Hb Hk; cbn in Hb; [contradiction|].
  destruct NL as [|k0 NL]; cbn in R; [contradiction|]. destruct R as (_ & _ & R).
  cbn in Hk. destruct (N.eqb_spec b' b) as [->|NE].
  - injection Hk as <-. left. reflexivity.
  - right. destruct Hb as [E|Hb]; [exfalso; exact (NE E)|]. exact (IH bl NL L b k R Hb Hk).
Qed.

Lemma lib_arena_inG : forall (LA : list block) k, In k (lib_arena LA) -> In k LA.
Proof.
  intros LA k H. unfold lib_arena in H. rewrite <- (firstn_skipn (length LA - 3) LA). apply in_or_app. left. exact H.
Qed.

Lemma rw_cells_CB_bytesG : forall m A n bs, rw_cells psegsS m A [CB n bs] -> bytes_at psegsS m A bs.
Proof. intros m A n bs [[_ B] _]. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B. Qed.

 


 
 
Local Ltac k3G K3 := apply K3; [ first [ lia | fail 100 "K3-RANGE" ]
                     | first [ (unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; lia) | fail 100 "K3-RALLOC" ]
                     | first [ (unfold GzCallP.gz_xsys, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, SchedRepS.sched_fpS,
                                  PAEF_BLOCK, PAEF_EXT; rewrite (unsigned_lit RATP) by (unfold RATP; lia); unfold RATP; lia)
                             | fail 100 "K3-XSYS" ] ].

Module ZIUG := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.
 
Lemma ztinv_sys_errnoG : forall (d d' : DS) s er, ZIUG.ztinv d -> d_h d' = d_h d ->
  d_t d' = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) s) er -> GzRdErrno.erange er -> ZIUG.ztinv d'.
Proof.
  intros d d' s er Z EH ET ER.
  unfold ZIUG.ztinv, ZIUG.HDR_IDS_FRESH, ZIUG.IBUF_IDS, ZIUG.DEF_GZHEAD_NUL, ZIUG.INF_HEAD_IDS, ZIUG.IHDR_VIEW,
    ZIUG.INF_HEAD_FIT, ZIUG.DEF_GZHEAD_XLEN, ZIUG.HEAD_ROLES, ZIUG.INF_CAR, ZIUG.WIN_BYTES, ZIUG.DEF_HDRP,
    ZIUG.GZ_SLOT_MODE, ZIUG.def_hdr_ok in *.
  rewrite EH, ET. set (t0 := d_t d) in *. clearbody t0. destruct t0.
  cbn [DslZlibS.zt_set_errno DslZlibS.zt_set_sys] in *.
   
  first [ exact Z
        | destruct Z as (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & Z10 & Z11 & Z12 & _);
          refine (conj Z1 (conj Z2 (conj Z3 (conj Z4 (conj Z5 (conj Z6 (conj Z7 (conj Z8 (conj Z9 (conj Z10 (conj Z11
                    (conj Z12 _))))))))))));
          hnf; rewrite ET; cbn; unfold GzRdErrno.erange in ER; first [exact ER | lia] ].
Qed.

 
Lemma pay_arena_headG : forall (hb : block) (LA : list block), (4 <= length LA)%nat -> In hb (pay_arena (hb :: LA)).
Proof.
  intros hb LA H. unfold pay_arena. cbn [length].
  replace (S (length LA) - 4)%nat with (S (length LA - 4)) by lia. cbn [firstn]. left. reflexivity.
Qed.

Section BridgesG.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  #[local] Abbreviation GZPRE := (GzCallP.gz_call_pre GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
                                   GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_rauxv_ok
                                   GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0).
  #[local] Abbreviation GZPOST := (GzCallP.gz_call_post GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
                                    GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep
                                    GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok).

  

  Lemma pre_anyG : forall (F : actxS) (d : DS) (s : PState) (m : mem) (c : vmc) (LA LBL : list block) (sp D TICKS : Z)
      (ra : word) (fc : bv 32),
    sactx_ok F -> MemInvScNL hp F d s m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) -> librep m d (pws c) LA LBL ->
    LR_BLKS_lawS librep -> dinv d -> d_alloc_n d + TICKS < 2^31 ->
    0 <= sp -> ac_lo F + D <= sp -> sp <= GzArmCallP.gzarm_sp F -> sp mod 16 = 0 -> 0 <= TICKS <= ARM_TICKS_MAX ->
    bv_unsigned ra mod 2 = 0 -> frm0 fc ->
    GzLocaleP.LOCALE_OK psegsS m (Z_to_bv 64 RATP) ->
    GZPRE D TICKS m s d (ac_lb F ++ LA) LBL ra (Z_to_bv 64 sp) (Z_to_bv 64 RATP) fc (ac_lo F) (ac_ab F).
  Proof.
    intros F d s m c LA LBL sp D TICKS ra fc AOK MI LR LRB DI RMT SP0 DLO DHI SP16 TR RA FC LOC.
    destruct MI as (V & REL & WF & CH & SC & HP & BRK & AEF & SO & PAY & CFG & B1 & B2 & B3 & ERR & SOP & PRE & SYSC & SB &
                    MEMI & ST & AUX & GZB).
    destruct AOK as (A16 & ALO & AROOM & AAB & AB47 & INB & PKC).
    destruct (LRB _ _ _ _ _ LR) as [_ LBR].
    pose proof (di_ids _ DI) as IDS.
    pose proof (vw_sched32 _ WF) as WS. pose proof (vw_alloc_n _ WF) as WA. pose proof (vw_cfg _ WF) as WC.
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    unfold GzArmCallP.gzarm_sp, ARM_STACK_S, ARM_TICKS_MAX, S_DS_FRAME, S_TR_FRAME in *.
    assert (STL : stk psegsS m (ac_lo F) sp).
    { destruct (Z_le_gt_dec (ac_lo F) sp) as [L1|L1].
      - exact (proj1 (stk_split psegsS m (ac_lo F) sp (ac_sp F) ST ltac:(lia))).
      - destruct ST as (S0 & S1 & _). split; [exact S0|]. split; [lia|]. intros a Ha. lia. }
    assert (RT : 0 <= RATP < 2^64) by (unfold RATP; lia).
    unfold GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre, TrampSysStmt.sys_pre, TrampSysStmt.errno_pre,
      TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END.
    rewrite !(unsigned_lit sp) by lia. rewrite !(unsigned_lit RATP) by exact RT.
    replace (RATP + -164) with RERRNO by (unfold RATP, RERRNO; lia).
    split.
    -  
      split; [rewrite <- app_assoc; exact HP|].
      split; [exact LBR|].
      split; [exact (proj2 IDS)|].
      split; [exact AUX|].
      split; [lia|].
      split; [split; [exact SYSC| split; [exact STL| split; [lia| split; [exact MEMI| split; [left; lia| unfold RATP; lia]]]]]|].
      split; [split; [exact ERR| split; unfold RERRNO; lia]|].
      split; [unfold SchedRepS.sched_repS; exact AEF|].
      split; [exact ALO| exact BRK].
    -  
      split; [reflexivity|].
      split; [exact SP16|].
      split; [exact RA|].
      split; [exact FC|].
      split; [exact AB47|].
      split; [exact PRE|].
      split; [exact LOC|].
      split; [exact WS|].
      split; [lia|].
      split; [lia|].
      split; [exact WC|].
      exact IDS.
  Qed.

  

  Lemma post_anyG : forall (F : actxS) (d d' : DS) (s s' : PState) (m m' : mem) (c : vmc) (LA LBL LBL' : list block)
      (X : Z -> Prop) (sp : Z) (fc' : bv 32),
    sactx_ok F -> ac_lo F <= sp <= GzArmCallP.gzarm_sp F ->
    MemInvScNL hp F d s m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) ->
    GZPOST (Z_to_bv 64 sp) (Z_to_bv 64 RATP) (ac_lb F ++ LA) LBL X (ac_lo F) m s' d' m' LBL' fc' (ac_ab F) ->
    (forall a, X a -> in_block LBL a) ->
    GzArmCallP.zlift_exit d d' -> 0 <= d_alloc_n d' < 2^31 -> ps_so s' = ps_so s ->
    MemInvScNL hp F d' s' m' c LA LBL' (Z_to_bv 64 (DslZlibS.zt_errno (d_t d')))
    /\ presS F (winArmS F) m m'
    /\ magree psegsS (fun a => sp <= a) m m'
    /\ frm0 fc' /\ List.NoDup (map fst (d_blocks d')) /\ ids_ok (d_blocks d') (d_alloc_n d')
    /\ (forall a, in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) -> ~ X a ->
          m' (wa a) = m (wa a))
    /\ magree psegsS (fun a => exists b, In b (ac_lb F ++ LA) /\ blk_addr b <= a < blk_addr b + blk_size b) m m'.
  Proof.
    intros F d d' s s' m m' c LA LBL LBL' X sp fc' AOK SPR MI POST XIN ZE AN SO.
    destruct MI as (V & REL & WF & CH & SC & HP & BRK & AEF & SOF & PAY & CFG & B1 & B2 & B3 & ERR & SOP & PRE & SYSC & SB &
                    MEMI & ST & AUX & GZB).
    destruct POST as ((MEMI' & STK' & AUX' & HP' & LBR' & RP & SYSC' & ERR' & SCHED' & KL) & (FC' & BRK') & ND' & IDS').
    pose proof AOK as (A16 & ALO & AROOM & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL.
    unfold GzArmCallP.gzarm_sp, S_DS_FRAME, S_TR_FRAME, ARM_STACK_S in *.
    rewrite (unsigned_lit sp) in STK', RP by lia.
    rewrite (unsigned_lit RATP) in ERR' by (unfold RATP; lia).
    replace (RATP + -164) with RERRNO in ERR' by (unfold RATP, RERRNO; lia).
    pose proof (GzArmCallPf.rpres_magree _ _ _ _ _ RP) as AG. clear RP.
     
    assert (BR : forall b, In b ((ac_lb F ++ LA) ++ LBL) -> rblock_range (blk_addr b) (blk_size b)).
    { intros b Hb. eapply RIPG.RHEAP_block_range_proof; [exact HP|]. rewrite <- app_assoc in Hb. exact Hb. }
    pose proof (RIPG.RHEAP_blocks_nodup_proof _ _ _ HP) as NDB. rewrite app_assoc in NDB.
    assert (XR : forall a, X a -> a < ATOP /\ (a < AddrPS.img_lo \/ AddrPS.img_hi <= a)).
    { intros a Xa. destruct (XIN a Xa) as (b & Ib & Ra).
      destruct (BR b ltac:(apply in_or_app; right; exact Ib)) as (_ & _ & _ & R4 & R5). lia. }
    assert (XD : forall b a, In b (ac_lb F ++ LA) -> blk_addr b <= a < blk_addr b + blk_size b -> ~ X a).
    { intros b a Ib Ra Xa. destruct (XIN a Xa) as (b2 & Ib2 & Ra2).
      pose proof (GzArmCallPf.nodup_app_ids _ _ _ _ NDB Ib Ib2) as NE.
      assert (I1 : In b (ac_lb F ++ LA ++ LBL)) by (rewrite app_assoc; apply in_or_app; left; exact Ib).
      assert (I2 : In b2 (ac_lb F ++ LA ++ LBL)) by (rewrite app_assoc; apply in_or_app; right; exact Ib2).
      destruct (RIPG.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP I1 I2 NE); lia. }
     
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
      - destruct (XR a Xa) as [X1 _]. lia.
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
              rclient_addr ((ac_lb F ++ LA) ++ LBL) sp a
              /\ ~ (X a \/ GzCallP.gz_xsys AddrPS.d_fabsent SchedRepS.sched_fpS (Z_to_bv 64 RATP) a)).
    { intros a H1 H2 H3. split; [right; left; split; [exact H1| exact H2]|].
      intros [Xa|Sa]; [| exact (H3 Sa)]. destruct (XR a Xa) as [_ [X2|X2]]; lia. }
     
    assert (EA : d_arena d' = d_arena d) by (rewrite ZE; destruct d; reflexivity).
    assert (EP : d_prog d' = d_prog d) by (rewrite ZE; destruct d; reflexivity).
    assert (EC : d_cfg d' = d_cfg d) by (rewrite ZE; destruct d; reflexivity).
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
      split. { eapply rw_cells_magree; [exact AG| exact SCS|]. intros a Ha. unfold PDSL_STATICS in Ha. cbn in Ha. k3G K3. }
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
      - eapply rw_cells_magree; [exact AG| exact F1|]. intros a Ha. cbn in Ha. k3G K3.
      - eapply rw_cells_magree; [exact AG| exact F3|]. intros a Ha. cbn in Ha. k3G K3. }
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
      - eapply rw_cells_magree; [exact AG| exact U1|]. intros a Ha. cbn in Ha. unfold PGOT_STDOUT in Ha. k3G K3.
      - eapply rw_cells_magree; [exact AG| exact U2|]. intros a Ha. cbn in Ha. unfold PSTDOUT_CONST in Ha. k3G K3. }
    assert (PRE' : prelro_cells0 m').
    { intros a Ha. rewrite <- (PRE a Ha). unfold PRELRO_LO, PRELRO_HI in Ha.
      assert (KA : rclient_addr ((ac_lb F ++ LA) ++ LBL) sp a
                   /\ ~ (X a \/ GzCallP.gz_xsys AddrPS.d_fabsent SchedRepS.sched_fpS (Z_to_bv 64 RATP) a)) by k3G K3.
      destruct (AG a ltac:(lia) KA) as [E _]. exact E. }
    assert (SB' : sbufs_cellsS m').
    { destruct SB as ((io & S1) & (fb & S2) & (sa & S3) & (sw & S4)).
      unfold sbufs_cellsS, S_SC_IO, S_SC_FILE, S_SC_ASTR, S_SER_WIN in *.
      split; [| split; [| split]].
      - exists io. eapply rw_cells_magree; [exact AG| exact S1|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 32769 io])) with 32769 in Ha by (vm_compute; reflexivity). k3G K3.
      - exists fb. eapply rw_cells_magree; [exact AG| exact S2|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 65536 fb])) with 65536 in Ha by (vm_compute; reflexivity). k3G K3.
      - exists sa. eapply rw_cells_magree; [exact AG| exact S3|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 40001 sa])) with 40001 in Ha by (vm_compute; reflexivity). k3G K3.
      - exists sw. eapply rw_cells_magree; [exact AG| exact S4|]. intros a Ha.
        replace (Z.of_nat (cells_size [CB 32768 sw])) with 32768 in Ha by (vm_compute; reflexivity). k3G K3. }
    assert (ST' : stk psegsS m' (ac_lo F) (ac_sp F)).
    { destruct (Z_le_gt_dec (ac_lo F) sp) as [L1|L1].
      - destruct (stk_split psegsS m (ac_lo F) sp (ac_sp F) ST ltac:(lia)) as [_ STH].
        pose proof (GzArmCallPf.stk_magree _ _ _ _ _ AG STH (fun a Ha => K1 a ltac:(lia))) as STH'.
        exact (stk_merge psegsS m' (ac_lo F) sp (ac_sp F) STK' STH' ltac:(lia)).
      - exact (GzArmCallPf.stk_magree _ _ _ _ _ AG ST (fun a Ha => K1 a ltac:(lia))). }
     
    assert (PR : presS F (winArmS F) m m').
    { intros a Ha HC. unfold pclientS, S_DS_FRAME in HC.
      destruct HC as [[H1 _]|[(b & Ib & Rb)|[H1 H2]]].
      - exact (AG a Ha (K1 a ltac:(lia))).
      - exact (AG a Ha (K2 b a ltac:(apply in_or_app; left; exact Ib) Rb)).
      - apply AG; [exact Ha|]. apply K3.
        + unfold PRELRO_LO, GLOBALS_TOP in H1. exact H1.
        + intros RS. apply H2. unfold plib_wS. right; left; exact RS.
        + intros SX. apply H2. exact (proj2 (XS a SX)). }
    assert (MAG : magree psegsS (fun a => sp <= a) m m') by (intros a Ha Hs; exact (AG a Ha (K1 a Hs))).
    assert (MAGB : magree psegsS (fun a => exists b, In b (ac_lb F ++ LA) /\ blk_addr b <= a < blk_addr b + blk_size b) m m')
      by (intros a Ha (b & Ib & Rb); exact (AG a Ha (K2 b a Ib Rb))).
     
    assert (AGL : forall a, in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88) -> ~ X a ->
                  m' (wa a) = m (wa a)).
    { intros a Ha NXa. destruct Ha as [(k & Ik & Rk)|[(k & Ik & Rk)|Hs]].
      - destruct (BR k ltac:(apply in_or_app; right; exact Ik)) as (R1 & R2 & R3 & R4 & R5).
        apply (AG a ltac:(lia)). split.
        + right; right. exists k. split; [apply in_or_app; right; exact Ik| exact Rk].
        + intros [Xa|Sa]; [exact (NXa Xa)|]. destruct (XS a Sa) as [[S1 S2] _]. lia.
      - pose proof (lib_arena_inG LA k Ik) as IkL.
        destruct (BR k ltac:(apply in_or_app; left; apply in_or_app; right; exact IkL)) as (R1 & R2 & R3 & R4 & R5).
        exact (proj1 (AG a ltac:(lia) (K2 k a ltac:(apply in_or_app; right; exact IkL) Rk))).
      - unfold PDSL_STATICS in Hs. apply (AG a ltac:(lia)). k3G K3. }
    rewrite <- app_assoc in HP'.
    split; [| split; [exact PR| split; [exact MAG| split; [exact FC'| split; [exact ND'| split; [exact IDS'| split; [exact AGL| exact MAGB]]]]]]].
    assert (B2' : ac_cfg F + zlength (d_cfg d') <= ac_pay F) by (rewrite EC; exact B2).
    assert (B3' : ac_pay F + zlength (d_prog d') <= blk_addr (ac_buf F) + blk_size (ac_buf F)) by (rewrite EP; exact B3).
    refine (conj V' (conj REL' (conj WF' (conj CH' (conj SC' (conj HP' (conj BRK' (conj SCHED' (conj SOF' (conj PAY'
             (conj CFG' (conj B1 (conj B2' (conj B3' (conj ERR' (conj SOP' (conj PRE' (conj SYSC' (conj SB' (conj MEMI'
             (conj ST' (conj AUX' _)))))))))))))))))))))).
    destruct GZB as [GZB ASTRK].
    split; [rewrite ZE; destruct d; exact GZB|].
    destruct ASTRK as (saK & CK & AOKK). exists saK. split; [| exact AOKK].
    unfold S_SC_ASTR in CK |- *. eapply rw_cells_magree; [exact AG| exact CK|]. intros a Ha.
    replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 in Ha by (vm_compute; reflexivity). k3G K3.
  Qed.

   
  Lemma mode_cstr_keptG : forall (F : actxS) (LA LBL : list block) (m : mem) (sp ma : Z) (mode : list Z),
    sactx_ok F -> 0 <= sp <= ac_sp F - S_DS_FRAME ->
    rw_cells psegsS m ma [CB (length mode + 1) (map (Z_to_bv 8) (mode ++ [0]))] ->
    Forall (fun b => 0 < b < 256) mode ->
    ac_sp F - S_DS_FRAME <= ma -> ma + Z.of_nat (length mode) + 1 <= ac_sp F - S_DS_FRAME + S_DS_SAVES_OFF ->
    GzCallP.cstr_at psegsS (str_out F LA) m ma mode
    /\ GzCallP.gz_str_kept AddrPS.d_fabsent SchedRepS.sched_fpS rclient_addr ((ac_lb F ++ LA) ++ LBL)
         (Z_to_bv 64 sp) (Z_to_bv 64 RATP) ma (Z.of_nat (length mode) + 1).
  Proof.
    intros F LA LBL m sp ma mode AOK SPR RW FB MLO MHI.
    pose proof AOK as (A16 & ALO & AROOM & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    unfold S_DS_FRAME, S_DS_SAVES_OFF, ARM_STACK_S, S_TR_FRAME in *.
    split.
    - unfold GzCallP.cstr_at. split; [| split; [exact FB|]].
      + unfold GzStateP.zbytes. exact (rw_cells_CB_bytesG _ _ _ _ RW).
      + unfold str_out. split; [lia|]. intros x Hx. left. unfold winDS, S_DS_FRAME, S_DS_SAVES_OFF. lia.
    - intros x Hx. rewrite (unsigned_lit sp) by lia. split; [left; lia|].
      intros HX. unfold GzCallP.gz_xsys, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, SchedRepS.sched_fpS,
        PAEF_BLOCK, PAEF_EXT in HX.
      rewrite (unsigned_lit RATP) in HX by (unfold RATP; lia).
      unfold plib_wS, PLIB_W_LO, PLIB_W_HI, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, RATP in *. lia.
  Qed.
  

  Lemma path_cstr_keptG : forall (F : actxS) (LA LBL : list block) (m : mem) (sp pa : Z) (path : list Z) (hb : block),
    (4 <= length LA)%nat -> In hb (ac_lb F ++ LA) -> rblock_range (blk_addr hb) (blk_size hb) -> 0 <= sp < 2^64 ->
    rw_cells psegsS m pa [CB (length path + 1) (map (Z_to_bv 8) (path ++ [0]))] ->
    Forall (fun b => 0 < b < 256) path ->
    blk_addr hb <= pa -> pa + Z.of_nat (length path) + 1 <= blk_addr hb + blk_size hb ->
    GzCallP.cstr_at psegsS (str_out F (hb :: LA)) m pa path
    /\ GzCallP.gz_str_kept AddrPS.d_fabsent SchedRepS.sched_fpS rclient_addr ((ac_lb F ++ LA) ++ LBL)
         (Z_to_bv 64 sp) (Z_to_bv 64 RATP) pa (Z.of_nat (length path) + 1).
  Proof.
    intros F LA LBL m sp pa path hb L4 Ihb RG SPR RW FB PLO PHI.
    destruct RG as (R1 & R2 & R3 & R4 & R5).
    split.
    - unfold GzCallP.cstr_at. split; [| split; [exact FB|]].
      + unfold GzStateP.zbytes. exact (rw_cells_CB_bytesG _ _ _ _ RW).
      + unfold str_out. split; [lia|]. intros x Hx. right; left. exists hb.
        split; [exact (pay_arena_headG hb LA L4)| lia].
    - intros x Hx. rewrite (unsigned_lit sp) by lia. split.
      + right; right. exists hb. split; [apply in_or_app; left; exact Ihb| lia].
      + intros HX.
        assert (XI : AddrPS.img_lo <= x < AddrPS.img_hi).
        { unfold GzCallP.gz_xsys, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, SchedRepS.sched_fpS,
            PAEF_BLOCK, PAEF_EXT in HX.
          rewrite (unsigned_lit RATP) in HX by (unfold RATP; lia).
          unfold plib_wS, PLIB_W_LO, PLIB_W_HI, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, RATP in *. lia. }
        lia.
  Qed.
End BridgesG.

 
 
 
Section GzopenSiteOSPf.
  Context {rc : runConstT}.
   
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
   
  Variable GZOPEN_STACK_S : Z.
   
  Hypothesis GZOPEN_STACK_NN : 0 <= GZOPEN_STACK_S.

   
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_strm pv a
                 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_blks L (def_blks ds) a ->
                 m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_strm pv a
                 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_blks L (inf_blks st) a ->
                 m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis trep_t : forall m t t' LA HA, trep m t LA HA -> DslZlibS.zt_win t' = DslZlibS.zt_win t ->
      DslZlibS.zt_ihdr t' = DslZlibS.zt_ihdr t ->
      DslZlibS.zt_heads t' = DslZlibS.zt_heads t -> DslZlibS.zt_ibufs t' = DslZlibS.zt_ibufs t -> trep m t' LA HA.
  Hypothesis tfp_t : forall t t' LA HA a, DslZlibS.zt_win t' = DslZlibS.zt_win t -> DslZlibS.zt_ihdr t' = DslZlibS.zt_ihdr t ->
      DslZlibS.zt_heads t' = DslZlibS.zt_heads t -> DslZlibS.zt_ibufs t' = DslZlibS.zt_ibufs t ->
      tfp t' LA HA a -> tfp t LA HA a.
  Hypothesis AM_KILL_DEFS : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.kill_stmtSx srep_def srep_inf trep tfp S_DEFLATE_END
        (ZArmsD.zkillD_defP z ds) pv F i d.
  Hypothesis AM_KILL_INFS : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.kill_stmtSx srep_def srep_inf trep tfp S_INFLATE_END
        (ZArmsD.zkillD_infP z st) pv F i d.
  Hypothesis AM_KILL_GZS : forall F d i g pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
      forall LA HA, kill_stmtS.kill_stmtPS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.librepPat srep_def srep_inf trep tfp LA HA)
                      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.hpP S_GZCLOSE GzCloseS.GZCLOSE_STACK_S
                      kill_frame_gz (ZArmsD.zkillD_gzP g) pv F i d.
  Hypothesis GZ_RUN_NOWF : GzCloseRunNoWf.gzclose_run_nowf_stmt.

   
  Hypothesis GZOPEN_P : forall (F : actxS) (LA : list block),
      @GzOpenWrapSB.gzopen_spec_s_stmtB rc GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
        GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
        (GzCallConcP.gzc_str_out F LA) GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient
        GzCallConcP.gzc_bmap GRC.gz_defrepC GRC.gz_infrepC GZOPEN_STACK_S.

  #[local] Abbreviation LRPX := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.librepPx srep_def srep_inf trep tfp).

   
  Lemma word_apartG : forall (st' : PState) (m m' : mem) (d : DS) (ps : list Z) (LB LA NL LBL : list block) HA (k : block),
    LRPX m d ps LA LBL HA -> RHEAP st' (LB ++ LA ++ NL ++ LBL) m' -> In k NL ->
    forall j, (j < 16)%nat -> h_p (nth j (d_h d) h_empty) <> None -> nth j ps 0 <> blk_addr k.
  Proof.
    intros st' m m' d ps LB LA NL LBL HA k LX HP Ik j Hj HN E.
    pose proof (RIPG.RHEAP_blocks_nodup_proof _ _ _ HP) as NDH.
    pose proof (RIPG.RHEAP_block_range_proof _ _ _ k HP
                  ltac:(apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; exact Ik)) as (K1 & K2 & K3 & K4 & K5).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lux_slot_rep LX j Hj) as SLj.
    destruct (h_p (nth j (d_h d) h_empty)) as [o|] eqn:EJ; [| exact (HN eq_refl)].
    destruct o as [bs|bs|z ds|z st|g|fd].
    1-4: destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.slot_rep_blk _ _ _ _ _ _ _ _ SLj
                     ltac:(rewrite EJ; discriminate) ltac:(intros ? C; rewrite EJ in C; discriminate C)
                     ltac:(intros ? C; rewrite EJ in C; discriminate C)) as (x & n & Hx & Epj & Rn & Hn & _);
         pose proof (lib_arena_inG _ _ Hx) as HxL;
         assert (NE : blk_id x <> blk_id k)
           by (rewrite app_assoc in NDH;
               exact (GzArmCallPf.nodup_app_ids (LB ++ LA) (NL ++ LBL) x k NDH
                        ltac:(apply in_or_app; right; exact HxL) ltac:(apply in_or_app; left; exact Ik)));
         destruct (GzRheapGapP.GZ_RHEAP_GAP_P st' _ m' x k HP
                     ltac:(apply in_or_app; right; apply in_or_app; left; exact HxL)
                     ltac:(apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; exact Ik) NE); lia.
    -  
      destruct SLj as (_ & _ & R). rewrite EJ in R. destruct R as [GI _].
      destruct GI as ((pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 & Hs & _) & _).
      destruct Hs as (kj & Hkj & Ekj & Rkj).
      pose proof (LibBlkMap.bmap_In _ _ _ _ Hkj) as Ikj.
      assert (NE : blk_id kj <> blk_id k).
      { intros Eid. rewrite app_assoc in NDH. rewrite map_app in NDH. pose proof (NoDup_app_remove_l _ _ NDH) as ND2.
        exact (GzArmCallPf.nodup_app_ids NL LBL k kj ND2 Ik Ikj (eq_sym Eid)). }
      destruct (GzRheapGapP.GZ_RHEAP_GAP_P st' _ m' kj k HP
                  ltac:(apply in_or_app; right; apply in_or_app; right; apply in_or_app; right; exact Ikj)
                  ltac:(apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; exact Ik) NE); lia.
    -  
      destruct SLj as (_ & _ & R). rewrite EJ in R. destruct R as (Epv & _ & Fb).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.rheap_floor _ _ _ k HP
                    ltac:(apply in_or_app; right; apply in_or_app; right; apply in_or_app; left; exact Ik)) as FL.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FD_BASE,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.NFD in Fb. lia.
  Qed.

   
  Lemma laws_gzG : forall (g : GSG.gzst) pv nb n, 0 < pv < 2^64 -> gzdopen_siteOS.gz_slot_n_ok g n ->
    pend_lawsS ZArmsD.zkillD_defP ZArmsD.zkillD_infP ZArmsD.zkillD_gzP
      GRC.gz_defrepC GRC.gz_infrepC GRC.gz_rhinvC GRC.gz_whinvC
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.librepP srep_def srep_inf trep tfp)
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.hpP
      (LibRepPendGzS.librepPendGzS srep_def srep_inf trep tfp g pv nb) K_GZ (ZO_gz g) pv n.
  Proof using srep_def_frame srep_inf_frame srep_def_map srep_inf_map trep_frame trep_fp tfp_t AM_KILL_DEFS AM_KILL_INFS
              AM_KILL_GZS GZ_RUN_NOWF.
    intros g pv nb n PVR SN.
    exact (LibRepPendGzS.pend_laws_gzS srep_def srep_inf trep tfp srep_def_frame srep_inf_frame srep_def_map
             srep_inf_map trep_frame trep_fp tfp_t AM_KILL_DEFS AM_KILL_INFS AM_KILL_GZS GZ_RUN_NOWF g pv nb n PVR SN).
  Qed.

  

  Lemma pendgz_frame_S : forall (g : GzStateS.gzst) pv nb,
    LR_FRAME_S_lawS (LibRepPendGzS.librepPendGzS srep_def srep_inf trep tfp g pv nb).
  Proof using srep_def_frame srep_inf_frame trep_frame trep_fp.
    intros g pv nb m m' d ps LA LBL (NL & LBL0 & bl0 & HA & -> & LRn & EB & LX & PM & FRS & PVR & GI & GS & TA & DW) AG AB.
    exists NL, LBL0, bl0, HA. split; [reflexivity|]. split; [exact LRn|]. split; [exact EB|].
    split.
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lrH_frame_s srep_def srep_inf trep srep_def_frame srep_inf_frame
                tfp trep_frame trep_fp HA); [exact LX| | exact AB].
      intros a Ha. apply AG. destruct Ha as [(b & Hb & R)|Ha];
        [left; exists b; split; [apply in_or_app; right; exact Hb| exact R]| right; exact Ha]. }
    split; [exact PM|]. split; [exact FRS|]. split; [exact PVR|].
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.slot_rep_frame srep_def srep_inf srep_def_frame srep_inf_frame
                  m m' (LibBlkMap.bmap (nb ++ bl0) (NL ++ LBL0)) HA LA pv (HdropModelS.hput_eS K_GZ (ZO_gz g) 0)
                  (LibRepPendGzS.pgz_slot_repS srep_def srep_inf m _ HA LA pv g 0 PVR GI GS)) as SR'.
    destruct (LibRepPendGzS.pgz_of_slot_repS srep_def srep_inf m' _ HA LA pv g 0
                (SR' ltac:(intros a Ha; apply AG; left;
                           exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.fp_blks_in_block _ _ _ a Ha)))) as [GI' GS'].
    split; [exact GI'|]. split; [exact GS'|]. split; [exact TA| exact DW].
  Qed.

   
  Theorem gzopen_siteOS_proof :
    gzopen_siteOS.gzopen_siteOS_stmt ZArmsD.zkillD_defP ZArmsD.zkillD_infP ZArmsD.zkillD_gzP
      GRC.gz_defrepC GRC.gz_infrepC GRC.gz_rhinvC GRC.gz_whinvC
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.librepP srep_def srep_inf trep tfp)
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.hpP GZOPEN_STACK_S.
  Proof using GZOPEN_STACK_NN srep_def_frame srep_inf_frame srep_def_map srep_inf_map trep_frame trep_fp trep_t tfp_t
              AM_KILL_DEFS AM_KILL_INFS AM_KILL_GZS GZ_RUN_NOWF GZOPEN_P.
    unfold gzopen_siteOS.gzopen_siteOS_stmt.
    intros F d st m c path pa mode ma sp frame ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           t3 t4 t5 t6 FR fc AOK MI DI FRM FRB SP16 SPHI SPLO AN0 ANR PC PB PH MB MODE MALO MAHI RA FC A0 A1 LOC ERR.
    destruct (proj1 (MemInvSc_NL _ _ F d st m c) MI) as (LA & LBL & MN & [HA LX]). clear MI.
    pose proof AOK as (A16 & ALO & AROOM & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
    assert (SP0 : 0 <= sp) by (destruct FRM as [_ (W0 & _)]; exact W0).
    assert (SPL : ac_lo F <= sp) by lia.
    assert (SPG : sp <= GzArmCallP.gzarm_sp F) by (unfold GzArmCallP.gzarm_sp; exact SPHI).
    assert (SPB : sp < 2^64) by (unfold S_DS_FRAME, S_TR_FRAME in *; lia).
    assert (MAB : 0 < ma < 2^64) by (unfold S_DS_FRAME, S_DS_SAVES_OFF, S_TR_FRAME, ARM_STACK_S in *; lia).
    pose proof (di_ids _ DI) as IDS0.
     
    destruct PH as (pb & n & ar & EAR & EPA & PN).
    pose proof MN as (_ & _ & _ & CH & SC & HP0 & _).
    assert (HB : exists hb LAr, LA = hb :: LAr /\ blk_addr hb = mv_arena c /\ blk_size hb = n /\ 16 <= n <= 16 + 65536).
    { rewrite EAR in CH. destruct LA as [|[[b0 A] sz] LAr]; cbn in CH; [destruct CH|].
      destruct CH as (_ & Esz & EA & _ & SZR & _). exists (b0, A, sz), LAr. cbn. split; [reflexivity| lia]. }
    destruct HB as (hb & LAr & ELA & HBA & HBS & HBN).
    assert (L4 : (4 <= length LA)%nat).
    { destruct SC as (_ & _ & _ & _ & LA0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & q10 & q11 & ELA0 & _).
      rewrite ELA0, length_app. cbn. lia. }
    assert (IHB : In hb (ac_lb F ++ LA)) by (rewrite ELA; apply in_or_app; right; left; reflexivity).
    pose proof (RIPG.RHEAP_block_range_proof _ _ _ hb HP0
                  ltac:(rewrite app_assoc; apply in_or_app; left; exact IHB)) as RGB.
    assert (PLEN : Z.of_nat (length path) <= GzPathS.GZ_PATH_MAX) by (unfold GzPathS.GZ_PATH_MAX; lia).
    assert (PAB : 0 < pa < 2^64) by (destruct RGB as (R1 & _ & _ & R4 & _); lia).
    assert (PIN : forall x, pa <= x < pa + Z.of_nat (length path) + 1 -> blk_addr hb <= x < blk_addr hb + blk_size hb)
      by (intros x Hx; lia).
    destruct (path_cstr_keptG F LA LBL m sp pa path hb L4 IHB RGB ltac:(lia) PC PB ltac:(lia) ltac:(lia))
      as [PCSTR PKEPT].
     
    destruct (gzopen_runKG ZHooksD.G0 path mode PLEN (ZHooksS.gs0 d))
      as (a & gh' & es & E & L & S & C & EV & T & K & Q & P & HR).
    cbn [ZHooksS.gs_log ZHooksS.gs0] in L. rewrite app_nil_r in L.
    cbn [ZHooksS.gs_tick ZHooksS.gs0] in EV, T.
    unfold GzOpenRunNoWf.GZOPEN_TICKS in K.
     
    destruct (mode_cstr_keptG F (hb :: LA) LBL m sp ma mode AOK ltac:(unfold S_DS_FRAME in *; lia) MB MODE MALO MAHI)
      as [CSTR _].
    destruct (mode_cstr_keptG F LA LBL m sp ma mode AOK ltac:(unfold S_DS_FRAME in *; lia) MB MODE MALO MAHI)
      as [_ KEPT].
    assert (PRE : GzCallP.gz_call_pre GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
                    GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP
                    GzCallConcP.gzc_prelro0 GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d (ac_lb F ++ LA) LBL ra
                    (Z_to_bv 64 sp) (Z_to_bv 64 RATP) fc (ac_lo F) (ac_ab F)).
    { exact (pre_anyG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.librepP srep_def srep_inf trep tfp)
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.hpP F d st m c LA LBL sp GZOPEN_STACK_S
               GzOpenS.GZOPEN_TICKS ra fc AOK MN (ex_intro _ HA LX)
               (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lr_blks_ok srep_def srep_inf trep tfp) DI ANR SP0 SPLO SPG SP16
               ltac:(unfold GzOpenS.GZOPEN_TICKS, ARM_TICKS_MAX; lia) RA FC LOC). }
     
    pose proof (GZOPEN_P F (hb :: LA) ra (Z_to_bv 64 sp) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3
                  a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m st d (ac_lb F ++ LA) LBL path mode
                  (ac_lo F) (ac_ab F)) as HC.
    rewrite A0, A1, (unsigned_lit pa), (unsigned_lit ma) in HC by lia.
     
    assert (PSLACK : GzOpenSB.path_slackB DPSImg.psegsS GzCallConcP.gzc_SYS_B GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rclient
                       ((ac_lb F ++ LA) ++ LBL) (Z_to_bv 64 sp) (Z_to_bv 64 RATP) pa path).
    { exists hb. split; [apply in_or_app; left; exact IHB|].
      split; [lia|]. split; [lia|].
      unfold GzOpenS.kept_ro. apply GzStrKeptRoP.gz_str_kept_ro_of_kept. exact PKEPT. }
    specialize (HC PCSTR ltac:(lia) PKEPT PSLACK PLEN CSTR ltac:(lia) KEPT PRE).
     
    pose proof (ZliftSExitP.implMD_tallP psegsS _
                  (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzOpenM.gzopen_m hk path mode)) d st _ _ _ HC
                  (ZliftSExitP.zliftS_exit _ ZHooksD.G0 (fun hk => GzOpenM.gzopen_m hk path mode) d a gh' st E)) as HX.
    rewrite A0, A1. eapply implM_mono; [exact HX|].
    intros [r d'] st' ms' [HQ (Ea & (ps & Lps & Ed) & Eso)]. cbn [fst snd] in Ea, Ed, Eso. subst r.
    rewrite L, rev_involutive in Ed. rewrite L, ZliftSExitP.nZA_rev in Lps.
    destruct (zapplyS_fieldsG es ps gh' d) as (DB & DH & DA & DT & ZE). rewrite <- Ed in DB, DH, DA, DT, ZE.
    assert (TA : d_alloc_n d' = d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es)).
    { rewrite DA, T. unfold GzRunFacts.gz_tick_end.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq; [exact AN0|].
      unfold GzOpenS.GZOPEN_TICKS in ANR. lia. }
     
    destruct (rapply_grantsG (d_blocks d) (d_alloc_n d) es (d_alloc_n d) [] [] [] ps EV
                (fun x Hx => proj1 (Forall_forall _ _) (proj1 IDS0) x Hx) (fun b Hb => False_ind _ Hb) (fun b Hb => Hb)
                (Permutation_refl _) (NoDup_nil _) ltac:(lia)
                ltac:(unfold GzOpenS.GZOPEN_TICKS in ANR; lia) Lps) as (nb & ER & PK & NDK & FK).
    cbn [app] in ER. rewrite ER in DB.
     
    unfold GzOpenS.gz_open_post in HQ.
     
    first
      [ destruct HQ as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & LBL' & p'
                        & FR' & fc' & EMS & CP & BK & LK & RR)
      | (destruct HQ as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & LBL' & p'
                         & EMS & CP & BK & LK & RR);
         pose (FR' := FR); pose (fc' := fc)) ].
     
    try (destruct RR as [RR FPK]).
    unfold GzOpenS.cpost in CP.
    pose proof CP as ((_ & _ & _ & HP' & LBR' & _) & _).
    destruct (post_anyG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.librepP srep_def srep_inf trep tfp)
                OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.hpP F d d' st st' m m' c LA LBL LBL'
                (fun _ => False) sp fc' AOK (conj SPL SPG) MN CP (fun a Xa => False_ind _ Xa) ZE
                ltac:(rewrite TA; unfold GzOpenS.GZOPEN_TICKS in ANR; lia) Eso)
      as (MN' & PR & MAG & FC' & ND' & IDS' & AGL & MAGB).
    rewrite <- app_assoc in HP'.
    pose proof (RIPG.RHEAP_blocks_nodup_proof _ _ _ HP') as NDH.
    assert (NDL' : List.NoDup (map blk_id LBL'))
      by (rewrite !map_app in NDH; exact (NoDup_app_remove_l _ _ (NoDup_app_remove_l _ _ NDH))).
     
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lux_lbl_rel LX) as LR0.
    assert (KEEP : forall k, In k LBL -> In k LBL').
    { intros k Hk. destruct (bmap_of_inG (d_blocks d) LBL k LR0 (proj2 IDS0) Hk) as (x & e & Lx & Bx).
      apply (LK x e k Lx); [| exact Bx].
      rewrite DB, blk_lookup_app_notinG; [exact Lx|].
      intros Hx. pose proof (FK x Hx) as F1. pose proof (lookup_some_inG _ _ _ Lx) as Ix.
      apply in_map_iff in Ix. destruct Ix as (y & Ey & Iy). pose proof (proj1 (Forall_forall _ _) (proj1 IDS0) y Iy) as F2.
      subst x. cbv beta in F2. lia. }
    rewrite DB in LBR'.
    destruct (lbl_keep_splitG nb (d_blocks d) LBL LBL' LR0 LBR' NDL' KEEP) as (NL & ELBL' & LRN).
     
    assert (AGF : forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lib_fp tfp d (pws c) LA LBL HA a -> m' (wa a) = m (wa a)).
    { intros q Hq. apply (AGL q); [| exact (fun H => H)].
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lib_fp_sub srep_def srep_inf trep tfp trep_fp m d (pws c) LA LBL HA q LX Hq). }
    assert (FRM' : rw_cells psegsS m' sp frame).
    { eapply rw_cells_magree; [exact MAG| exact FRM|]. intros q Hq. lia. }
    assert (PATH' : rw_cells psegsS m' pa [CB (length path + 1) (map (Z_to_bv 8) (path ++ [0]))]).
    { eapply rw_cells_magree; [exact MAGB| exact PC|]. intros q Hq. exists hb. split; [exact IHB|].
      apply PIN. cbn in Hq. lia. }
    unfold gzopen_siteOS.gzopen_postS. cbv beta iota.
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m', p'.
    split; [exact EMS|]. split; [exact FC'|]. split; [exact ZE|].
    split; [rewrite TA; unfold GzOpenS.GZOPEN_TICKS; lia|].
    split; [exact ND'|]. split; [exact IDS'|]. split; [exact PR|]. split; [exact FRM'|]. split; [exact PATH'|].
    destruct a as [g|].
    -  
      destruct HR as (KE & OKg).
      destruct RR as (GZR & GIH & GPO).
      destruct (opened_freshG g (gzopen_shapeG _ _ path mode _ g gh' E)) as (LOWU & SUM0 & HAVE0 & SIZE0 & STRM0).
      rewrite KE in PK.
      pose proof GZR as (pa0 & ma' & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                         (k & Hk & Ek & Rk) & _).
      pose proof (LibBlkMap.bmap_In _ _ _ _ Hk) as IkL'.
      assert (IkH : In k (ac_lb F ++ LA ++ LBL')) by (apply in_or_app; right; apply in_or_app; right; exact IkL').
      pose proof (RIPG.RHEAP_block_range_proof _ _ _ k HP' IkH) as (KR1 & KR2 & KR3 & KR4 & KR5).
      assert (PVR : 0 < p' < 2^64) by lia.
      assert (IkN : In k NL).
      { rewrite DB, ELBL' in Hk. apply (bmap_app_inG nb (d_blocks d) NL LBL (GSG.gz_self g) k LRN); [| exact Hk].
        eapply Permutation_in; [apply Permutation_sym; exact PK|]. unfold GSG.gz_blks. left. reflexivity. }
      split; [exact PVR|].
       
      split; [clear - Ek KR2; Z.div_mod_to_equations; lia|]. split; [exact LOWU|]. split; [exact SUM0|].
      exists (LibRepPendGzS.librepPendGzS srep_def srep_inf trep tfp g p' nb).
      split; [intros n0 SN; exact (laws_gzG g p' nb n0 PVR SN)|]. split.
      + exact (pendgz_frame_S g p' nb).
      + apply (proj2 (MemInvSc_NL _ _ F d' st' m' c)). exists LA, LBL'. split; [exact MN'|].
        rewrite ELBL'.
        apply (LibRepPendGzS.pend_intro_gzS srep_def srep_inf trep tfp srep_def_frame srep_inf_frame trep_frame trep_t tfp_t
                 m m' d d' (pws c) LA LBL HA g p' nb NL LX AGF LRN).
        * intros b x Hb Hx Ex. pose proof (FK b Hb) as F1. pose proof (proj1 (Forall_forall _ _) (proj1 IDS0) x Hx) as F2.
          cbv beta in F2. rewrite Ex in F2. lia.
        * exact PK.
        * exact PVR.
        * rewrite <- DB, <- ELBL'. split; [exact GZR|]. split.
          -- intros MR. destruct OKg as ([[_ RH]|[MW _]] & _ & _).
             ++ unfold GRC.gz_rhinvC. split; [exact RH|].
                pose proof (opened_rhinv_restG g (gzopen_shapeG _ _ path mode _ g gh' E)) as (Q1 & Q2 & Q3 & Q4).
                first [ exact (conj Q1 (conj Q2 (conj Q3 Q4)))
                      | (pose proof (opened_rhinv_newG g (gzopen_shapeG _ _ path mode _ g gh' E) MR) as (Q5 & Q6);
                         exact (conj Q1 (conj Q2 (conj Q3 (conj Q4 (conj Q5 Q6)))))) ].
             ++ exfalso. rewrite MR in MW. unfold GSG.GZ_READ, GSG.GZ_WRITE in MW. lia.
          -- intros MW. split; [exact HAVE0|]. unfold GRC.gz_whinvC, GzCallP.gz_whinv. split.
             ++ destruct OKg as ([[MR _]|[_ WOK]] & _ & _); [| exact WOK].
                exfalso. rewrite MW in MR. unfold GSG.GZ_READ, GSG.GZ_WRITE in MR. lia.
             ++ intros NZ. exfalso. exact (NZ SIZE0).
        * rewrite <- DB, <- ELBL'. intros a [Ha|(b & kb & Ib & Nb & Hkb & Rb)] Hs.
          -- exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.rheap_not_statics _ _ _ k a HP' IkH ltac:(lia) Hs).
          -- pose proof (LibBlkMap.bmap_In _ _ _ _ Hkb) as Ikb.
             exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.rheap_not_statics _ _ _ kb a HP'
                      ltac:(apply in_or_app; right; apply in_or_app; right; exact Ikb) Rb Hs).
        * apply (LibRepPendGzS.pend_tfp_apart_gzS srep_def srep_inf trep tfp trep_fp m d (pws c) LA LBL HA p' LX).
          intros a Ha. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_strm in Ha.
          assert (Ra : blk_addr k <= a < blk_addr k + blk_size k).
          { split; [lia|]. assert (Z.of_N SIZEOF_z_stream <= 248) by (vm_compute; discriminate). lia. }
          split.
          -- intros Hih. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.ihdr_range in Hih.
             exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.rheap_not_statics _ _ _ k a HP' IkH Ra ltac:(lia)).
          -- intros (b' & Ib' & Rb').
             pose proof (lib_arena_inG _ _ Ib') as IbL.
             assert (NE : blk_id b' <> blk_id k).
             { rewrite app_assoc in NDH.
               exact (GzArmCallPf.nodup_app_ids (ac_lb F ++ LA) LBL' b' k NDH
                        ltac:(apply in_or_app; right; exact IbL) IkL'). }
             destruct (RIPG.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP'
                         ltac:(apply in_or_app; right; apply in_or_app; left; exact IbL) IkH NE); lia.
        * rewrite <- Ek. rewrite ELBL' in HP'.
          exact (word_apartG st' m m' d (pws c) (ac_lb F) LA NL LBL HA k LX HP' IkN).
        * exact DH.
        * exact DB.
        *  
          exists (ZHooksS.gs_sys gh'), (ZHooksS.gs_errno gh'). split; [exact DT|].
          pose proof (GzWrErrno.gzopen_m_errno ZHooksD.G0 path mode (ZHooksS.gs0 d) (Some g) gh'
                        ltac:(unfold GzRdErrno.erange; cbn [ZHooksS.gs_errno ZHooksS.gs0]; exact ERR) E) as ER'.
          unfold GzRdErrno.erange in ER'. exact ER'.
    -  
      cbn in HR. rewrite HR in PK. apply Permutation_sym, Permutation_nil in PK.
      destruct nb as [|? ?]; [| discriminate PK]. cbn [app] in DB.
      apply LibBlkMap.lbl_rel_nil_inv in LRN. subst NL. cbn [app] in ELBL'. subst LBL'.
      split; [exact RR|].
      apply (proj2 (MemInvSc_NL _ _ F d' st' m' c)). exists LA, LBL. split; [exact MN'|].
      exists HA.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lrx_frame_fine srep_def srep_inf trep srep_def_frame
                    srep_inf_frame tfp trep_frame m m' d (pws c) LA LBL HA LX AGF) as LXm.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lux_ztinv srep_def srep_inf trep tfp m d (pws c) LA LBL HA LX)
        as ZI0.
      assert (ZI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.ztinv d').
      { refine (ztinv_sys_errnoG d d' _ _ ZI0 DH DT _).
         
        exact (GzWrErrno.gzopen_m_errno ZHooksD.G0 path mode (ZHooksS.gs0 d) _ gh'
                 ltac:(unfold GzRdErrno.erange; cbn [ZHooksS.gs_errno ZHooksS.gs0]; exact ERR) E). }
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.LibRepP.lrx_t srep_def srep_inf trep tfp trep_t tfp_t m' d d' (pws c) LA
               LBL HA LXm DH DB); try exact ZI; rewrite DT; destruct (d_t d); reflexivity.
  Qed.
End GzopenSiteOSPf.
