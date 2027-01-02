(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Mem Cells Step Frame ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad PState Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS LibBlkMap ZHooksS StrError GzErrorS GzReadM GzReadFuel GzReadRun
  GzRunFacts GzRunS SysState GzBoundS GzGetsM GzReadRunL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzRepsC GzLocaleP GzReadPW2 GzReadPW2C ZliftSKitP GzReadSkipW GzCallConcP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_kit gzgets_siteP_facts gzgets_siteP_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_kit2 gzgets_siteP_loop GzArmCallP GzArmCallPf GzLiftSeqP GzLiftDropP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadReadW GzReadP SpineGlueS ExitKitP ZliftSExitP GzOpenS GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzReadLoopDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRunPd GzErrorRun GzReadLfrS GzReadCP0 GzReadKeepS SysReach GzRdSFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_runW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdErrno GzReadSzPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).
#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).
#[local] Abbreviation drC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_defrepC.
#[local] Abbreviation irC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzRepsC.gz_infrepC.
#[local] Abbreviation wz := (Z_to_bv 64).
#[local] Abbreviation hk0 := (ZHooksS.hooksS ZHooksD.G0).
#[local] Abbreviation INVW := GzReadSkipW.INVW.
#[local] Abbreviation psiL := GzReadRunL.gz_psiL.
#[local] Abbreviation Lmap := gzgets_siteP_kit.Lmap.
#[local] Abbreviation WQ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.OIdef.WQ.

 
 
Definition LTm (len : Z) (f : nat) (g : gzst) : GH -> SMG (option (list Z) * gzst) :=
  fun hk => ZIface.sbind
    (if len - 1 =? 0 then ZIface.sret ([], g) else gzgets_siteP_loop.gl f (Z.to_nat (len - 1)) (len - 1) [] g hk)
    (fun r => gzgets_siteP_loop.gtail len r hk).
 
Definition RESTm (len : Z) (f : nat) (r : Z * gzst) : GH -> SMG (option (list Z) * gzst) :=
  fun hk => let '(rs, g) := r in if rs =? -1 then ZIface.sret (None, g) else LTm len f g hk.
 
Definition skl (f n : nat) (g : gzst) : GH -> SMG (Z * gzst) :=
  fun hk => GzReadM.gz_skip_loop strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk n f g.
Definition SKm (len : Z) (f n : nat) (g : gzst) : GH -> SMG (option (list Z) * gzst) :=
  fun hk => ZIface.sbind (skl f n g hk) (fun r => RESTm len f r hk).
 
Definition NEXTm (f k : nat) (r : Z * gzst) : GH -> SMG (Z * gzst) :=
  fun hk => let '(rc, g1) := r in
    if (rc =? -1) && (gz_have g1 =? 0) then ZIface.sret (-1, g1)
    else if gz_skip g1 =? 0 then ZIface.sret (0, g1) else skl f k g1 hk.
Definition KFm (len : Z) (f k : nat) (r : Z * gzst) : GH -> SMG (option (list Z) * gzst) :=
  fun hk => ZIface.sbind (NEXTm f k r hk) (fun r' => RESTm len f r' hk).
 
Definition K1m (len : Z) (f sf : nat) (g : gzst) : GH -> SMG (option (list Z) * gzst) :=
  fun hk => ZIface.sbind (if negb (gz_skip g =? 0) then skl f sf g hk else ZIface.sret (0, g)) (fun r => RESTm len f r hk).



Inductive skipnx (f : nat) : nat -> gzst -> ZHooksS.zgS -> Prop :=
| skipnx_turn : forall (n : nat) (g : gzst) (gh : ZHooksS.zgS),
    n <> O ->
    (gz_have g <> 0 -> gz_skip (GzReadM.gz_skip_have_m g) <> 0 -> skipnx f (pred n) (GzReadM.gz_skip_have_m g) gh) ->
    (gz_have g = 0 -> ~ (gz_eof g <> 0 /\ gz_avail_in g = 0) ->
       forall (rc : Z) (g1 : gzst) (gh1 : ZHooksS.zgS),
         GzReadM.gz_fetch_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
           (@GzReadFuel.rd_decomp StrError.strerror_m f) (ZHooksS.hooksS ZHooksD.G0) f g gh = Prog.MRet ((rc, g1), gh1) ->
         ~ (rc = -1 /\ gz_have g1 = 0) -> gz_skip g1 <> 0 -> skipnx f (pred n) g1 gh1) ->
    skipnx f n g gh.



Definition skiphave_rep_stmt : Prop :=
  forall (m m' : mem) (L : N -> option block) (p : Z) (g : gzst)
         (pa ma ia oa nx st0 jk hw ef rs fn ni no ao nx' : Z) (pad1 pad2 zr1 zr2 : list byte),
    GzStateP.blk_is L (gz_self g) p 248 ->
    rw_cells psegsS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    gz_ranges g -> GzStateP.gzrest psegsS drC irC m L p g pa ma ia oa ->
    (GzStateP.gz_bufs g = false -> gz_in g = None /\ gz_out g = None) ->
    GzStateP.gz_apart L g p -> GzReadM.gz_rhinv g ->
    0 < gz_have g -> 0 < gz_skip g ->
    Frame.munch [(p, p + 248)] m m' -> Frame.wmono psegsS m m' ->
    rw_cells psegsS m' p
      (GzStateP.gz_cells (GzReadM.gz_skip_have_m g) pa ma ia oa nx' st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    GzStateP.gzrep psegsS drC irC m' L p (GzReadM.gz_skip_have_m g).
Definition eofres_rep_stmt : Prop :=
  forall (m m' : mem) (L : N -> option block) (p : Z) (g : gzst)
         (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte),
    GzStateP.blk_is L (gz_self g) p 248 ->
    rw_cells psegsS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
    gz_ranges g -> GzStateP.gzrest psegsS drC irC m L p g pa ma ia oa ->
    (GzStateP.gz_bufs g = false -> gz_in g = None /\ gz_out g = None) ->
    GzStateP.gz_apart L g p -> GzReadM.gz_rhinv g ->
    Frame.munch [(p, p + 248)] m m' -> Frame.wmono psegsS m m' ->
    rw_cells psegsS m' p
      (GzStateP.gz_cells (GzReadLoopDS.eofres g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    GzStateP.gzrep psegsS drC irC m' L p (GzReadLoopDS.eofres g).
 
Definition fetch_ps_stmt (f : nat) : Prop :=
  forall g gh rc g1 gh1, gzgets_siteP_kit.fetch_m f g hk0 gh = Prog.MRet ((rc, g1), gh1) ->
    gz_pos g1 = gz_pos g /\ gz_skip g1 = gz_skip g /\ (WQ g -> WQ g1).

 
Lemma sbind_assoc_ret : forall {St A B C} (m : ZIface.SM St A) (k1 : A -> ZIface.SM St B) (k2 : B -> ZIface.SM St C) s a s1,
  m s = Prog.MRet (a, s1) ->
  ZIface.sbind (ZIface.sbind m k1) k2 s = ZIface.sbind m (fun a => ZIface.sbind (k1 a) k2) s.
Proof. intros St A B C m k1 k2 s a s1 E. unfold ZIface.sbind. rewrite E. reflexivity. Qed.

 
Lemma fetch_rc : forall f g gh r gh', gzgets_siteP_kit.fetch_m f g hk0 gh = Prog.MRet (r, gh') -> fst r = 0 \/ fst r = -1.
Proof.
  intros f g gh r gh' H. unfold gzgets_siteP_kit.fetch_m, GzReadM.gz_fetch_m in H.
  destruct (GzReadM.gz_serious g && (gz_again g =? 0)).
  { apply GzReadCP0.sret_mret in H as (-> & _). right. reflexivity. }
  revert g gh r gh' H. generalize f at 2 as fu. intros fu. induction fu as [|fu IH]; intros g gh r gh' H;
    cbn [GzReadM.gz_fetch_loop] in H.
  { apply GzReadCP0.sret_mret in H as (-> & _). right. reflexivity. }
  repeat (cbv beta iota zeta in H; first
    [ (apply GzReadCP0.sret_mret in H as (-> & _); cbn [fst]; first [left; reflexivity | right; reflexivity])
    | (exact (IH _ _ _ _ H))
    | (let x := fresh "x" in let s := fresh "s" in apply GzReadCP0.sbind_mret in H as (x & s & _ & H))
    | match type of H with
      | (if ?b then _ else _) _ = Prog.MRet _ => destruct b
      | (match ?x with _ => _ end) _ = Prog.MRet _ => destruct x
      | (if ?b then _ else _) = _ => destruct b
      end ]).
Qed.

 
#[local] Abbreviation TT := (fun (_ : option (list Z) * gzst) (_ : list N) => True).

Lemma run_LT : forall len f g, 1 <= len -> INVW g -> GzRunFacts.gz_runL 7 7 ZHooksD.G0 (LTm len f g) (gz_blks g) TT.
Proof.
  intros len f g L1 HI. pose proof (GzReadSkipW.psiL_range g) as PR. unfold LTm.
  destruct (len - 1 =? 0) eqn:EZ.
  - eapply GzReadRunPf.gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 0) (j2 := 0)
      (R1 := fun r k => r = ([], g) /\ k = gz_blks g);
      [lia | lia | lia | apply GzRunFacts.gz_runL_ret; [lia | lia | split; reflexivity] |].
    intros r kk [-> ->]. unfold gzgets_siteP_loop.gtail. cbv beta iota.
    destruct (_ && _); apply GzRunFacts.gz_runL_ret; [lia | lia | exact I | lia | lia | exact I].
  - apply Z.eqb_neq in EZ.
    eapply GzReadRunPf.gz_runL_bindN with (n1 := psiL g + 1) (j1 := psiL g + 1) (n2 := 0) (j2 := 0);
      [lia | lia | lia | |].
    + exact (gzgets_siteP_runW.gzs43_loop_runW GzReadRunPd.gz_fetch_runPdL (Z.to_nat (len - 1)) f (len - 1) [] g ltac:(lia) HI).
    + intros [bytes g2] kept2 _. unfold gzgets_siteP_loop.gtail. cbv beta iota.
      destruct (_ && _); apply GzRunFacts.gz_runL_ret; [lia | lia | exact I | lia | lia | exact I].
Qed.

Lemma run_REST : forall len f r, 1 <= len -> INVW (snd r) -> GzRunFacts.gz_runL 7 7 ZHooksD.G0 (RESTm len f r) (gz_blks (snd r)) TT.
Proof.
  intros len f [rs g] L1 HI. cbn [snd] in HI |- *. unfold RESTm.
  destruct (rs =? -1); [apply GzRunFacts.gz_runL_ret; [lia | lia | exact I] | exact (run_LT len f g L1 HI)].
Qed.

Lemma run_skl : forall f n g, INVW g ->
  GzRunFacts.gz_runL (psiL g) (psiL g) ZHooksD.G0 (skl f n g) (gz_blks g) (GzReadRun.rrelI INVW g).
Proof.
  intros f n g HI.
  exact (GzReadLoopDS.gz_skip_loop_runL (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) f psiL INVW
           (GzReadSkipW.fetch_inst GzReadRunPd.gz_fetch_runPdL f) GzReadSkipW.INVW_msgok GzReadSkipW.INVW_path
           GzReadSkipW.INVW_skip_have GzReadSkipW.psiL_skip_have GzReadSkipW.psiL_nonneg GzReadSkipW.psiL_eofmsg
           GzReadSkipW.INVW_have_nonneg GzReadSkipW.INVW_eof GzReadSkipW.INVW_eof_err n g HI).
Qed.

Lemma run_SK : forall len f n g, 1 <= len -> INVW g -> GzRunFacts.gz_runL 13 13 ZHooksD.G0 (SKm len f n g) (gz_blks g) TT.
Proof.
  intros len f n g L1 HI. pose proof (GzReadSkipW.psiL_range g) as PR. unfold SKm.
  eapply GzReadRunPf.gz_runL_bindN with (n1 := psiL g) (j1 := psiL g) (n2 := 7) (j2 := 7); [lia | lia | lia | exact (run_skl f n g HI) |].
  intros a kept (HI1 & P1 & _).
  eapply GzRunFacts.gz_runL_perm; [exact P1 | intros; exact I | exact (run_REST len f a L1 HI1)].
Qed.

Lemma run_KF : forall len f k r, 1 <= len -> INVW (snd r) -> GzRunFacts.gz_runL 20 20 ZHooksD.G0 (KFm len f k r) (gz_blks (snd r)) TT.
Proof.
  intros len f k [rc g1] L1 HI. cbn [snd] in HI |- *. pose proof (GzReadSkipW.psiL_range g1) as PR. unfold KFm, NEXTm.
  destruct ((rc =? -1) && (gz_have g1 =? 0)); [|destruct (gz_skip g1 =? 0)].
  1: eapply GzReadRunPf.gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 7) (j2 := 7)
       (R1 := fun r kk => r = (-1, g1) /\ kk = gz_blks g1);
     [lia | lia | lia | apply GzRunFacts.gz_runL_ret; [lia | lia | split; reflexivity] |];
     intros r kk [-> ->]; exact (run_REST len f (-1, g1) L1 HI).
  1: eapply GzReadRunPf.gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 7) (j2 := 7)
       (R1 := fun r kk => r = (0, g1) /\ kk = gz_blks g1);
     [lia | lia | lia | apply GzRunFacts.gz_runL_ret; [lia | lia | split; reflexivity] |];
     intros r kk [-> ->]; exact (run_REST len f (0, g1) L1 HI).
  eapply GzRunFacts.gz_runL_weaken; [| | | exact (run_SK len f k g1 L1 HI)]; [lia | lia | intros; exact I].
Qed.

Lemma run_K1 : forall len f sf g, 1 <= len -> INVW g -> GzRunFacts.gz_runL 20 20 ZHooksD.G0 (K1m len f sf g) (gz_blks g) TT.
Proof.
  intros len f sf g L1 HI. unfold K1m.
  destruct (negb (gz_skip g =? 0)).
  - eapply GzRunFacts.gz_runL_weaken; [| | | exact (run_SK len f sf g L1 HI)]; [lia | lia | intros; exact I].
  - eapply GzReadRunPf.gz_runL_bindN with (n1 := 0) (j1 := 0) (n2 := 7) (j2 := 7)
      (R1 := fun r kk => r = (0, g) /\ kk = gz_blks g);
      [lia | lia | lia | apply GzRunFacts.gz_runL_ret; [lia | lia | split; reflexivity] |].
    intros r kk [-> ->]. exact (run_REST len f (0, g) L1 HI).
Qed.

 
Lemma lf_fetch : forall f fu g, GzReadLfrS.lf
  (GzReadM.gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk0 fu g).
Proof. intros f fu g. exact (GzReadLfrS.gz_fetch_m_lfr_rd strerr f ZHooksD.G0 fu g). Qed.
Lemma lf_skl : forall f n g, GzReadLfrS.lf (skl f n g hk0).
Proof. intros f n g. exact (GzReadLfrS.gz_skip_m_lfr_rd strerr f ZHooksD.G0 n f g). Qed.
Lemma lf_gl : forall f fuel left acc g, GzReadLfrS.lf (gzgets_siteP_loop.gl f fuel left acc g hk0).
Proof.
  intros f fuel. unfold gzgets_siteP_loop.gl. induction fuel as [|fu IH]; intros left acc g; cbn [GzGetsM.gzgets_loop];
    GzReadLfrS.lf_go ltac:(first [apply IH | apply lf_fetch]).
Qed.
Lemma lf_LT : forall len f g, GzReadLfrS.lf (LTm len f g hk0).
Proof. intros len f g. unfold LTm, gzgets_siteP_loop.gtail. GzReadLfrS.lf_go ltac:(first [apply lf_gl]). Qed.
Lemma lf_REST : forall len f r, GzReadLfrS.lf (RESTm len f r hk0).
Proof. intros len f r. unfold RESTm. GzReadLfrS.lf_go ltac:(first [apply lf_LT]). Qed.
Lemma lfr_KF : forall len f k r, GzRunFacts.gz_lfr ZHooksD.G0 (KFm len f k r).
Proof. intros len f k r. apply GzReadLfrS.lfr_of_lf. unfold KFm, NEXTm. GzReadLfrS.lf_go ltac:(first [apply lf_REST | apply lf_skl]). Qed.
Lemma lfr_K1 : forall len f sf g, GzRunFacts.gz_lfr ZHooksD.G0 (K1m len f sf g).
Proof. intros len f sf g. apply GzReadLfrS.lfr_of_lf. unfold K1m. GzReadLfrS.lf_go ltac:(first [apply lf_REST | apply lf_skl]). Qed.
Lemma lfr_LT : forall len f g, GzRunFacts.gz_lfr ZHooksD.G0 (LTm len f g).
Proof. intros len f g. apply GzReadLfrS.lfr_of_lf. apply lf_LT. Qed.

 
Lemma gs_app_gs0 : forall (d : DS) gh', ZHooksS.gs_tick gh' = d_alloc_n d -> ZHooksS.gs_sched32 gh' = d_sched32 d ->
  ZHooksS.gs_cfg gh' = d_cfg d -> ZHooksS.gs_sys gh' = DslZlibS.zt_sys (d_t d) -> ZHooksS.gs_errno gh' = DslZlibS.zt_errno (d_t d) ->
  gh' = GzRunFacts.gs_app (ZHooksS.gs0 d) (ZHooksS.gs_log gh').
Proof.
  intros d [t sc cf sy er lg] T S C Y E. cbn in *. subst. unfold GzRunFacts.gs_app, ZHooksS.gs_with. cbn. reflexivity.
Qed.
Lemma gs_app_app : forall gh l1 l2, GzRunFacts.gs_app (GzRunFacts.gs_app gh l1) l2 = GzRunFacts.gs_app gh (l1 ++ l2).
Proof. intros [t sc cf sy er lg] l1 l2. unfold GzRunFacts.gs_app, ZHooksS.gs_with. cbn. rewrite app_assoc. reflexivity. Qed.
Lemma gs_app_nil : forall gh, GzRunFacts.gs_app gh [] = gh.
Proof. intros [t sc cf sy er lg]. unfold GzRunFacts.gs_app, ZHooksS.gs_with. cbn. rewrite app_nil_r. reflexivity. Qed.

 
Lemma rpc_98 : ret_pc (wz gzgets_siteP_walk.S_GG_98) = wz gzgets_siteP_walk.S_GG_98.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.
Lemma rpc_10c : ret_pc (wz gzgets_siteP_walk.S_GG_10C) = wz gzgets_siteP_walk.S_GG_10C.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.
Lemma rpc_214 : ret_pc (wz gzgets_siteP_walk.S_GG_214) = wz gzgets_siteP_walk.S_GG_214.
Proof. apply bv_eq. vm_compute. reflexivity. Qed.

 
Lemma im_walk : forall {A} (c : Monad.M PState A) s Q ms,
  evt psegsS (fun ms' => implM psegsS c s Q ms') ms -> implM psegsS c s Q ms.
Proof. intros A c s Q ms H. eapply Monad.implM_evt; [exact H|]. intros ms' X. exact X. Qed.

 
Lemma io0 : forall (m : mem), sbufs_cellsS m ->
  exists junk, rw_cells psegsS m S_SC_IO [CB (length (@nil Z)) (to_bytes []); CB (32769 - length (@nil Z)) junk].
Proof.
  intros m ((io & [[W B] R]) & _). exists io. cbn [length]. rewrite Nat.sub_0_r.
  split; [split|].
  - split; [reflexivity | exact W].
  - exact B.
  - exact R.
Qed.

 
Lemma fetch_run : forall f g, INVW g -> gz_have g = 0 -> negb (gz_eof g =? 0) && (gz_avail_in g =? 0) = false ->
  GzRunFacts.gz_runLd (fun r => Z.max 0 (if GzReadRun.gz_exitR r then psiL g else psiL g - psiL (snd r))) 5 ZHooksD.G0
    (gzgets_siteP_kit.fetch_m f g) (gz_blks g)
    (fun r kept => GzReadRun.rrelI INVW g r kept /\ (GzReadRun.gz_exitR r = false -> psiL (snd r) <= psiL g)).
Proof.
  intros f g HI H0 NE.
  eapply GzRunFacts.gz_runLd_weaken; [| | | exact (GzReadSkipW.fetch_inst GzReadRunPd.gz_fetch_runPdL f g HI H0 NE)];
    [intros r; apply Z.le_max_r | lia | intros r kept X; exact X].
Qed.


 
Definition io_keep_stmt {rc : runConstT} (hp : option DslZlibS.zobj -> Z -> Prop) : Prop :=
  forall (F : actxS) (d d' : DS) (st st' : PState) (m m' : mem) (c : vmc) (LA LBL LBL' : list block) (W : Z -> Prop)
         (sp : Z) (fc' : bv 32) (g : gzst),
    sactx_ok F -> MemInvScNL hp F d st m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) ->
    GzStateP.gz_in_heap (Lmap d LBL) g ((ac_lb F ++ LA) ++ LBL) ->
    ac_lo F <= sp <= GzArmCallP.gzarm_sp F ->
    GzCallP.gz_call_post GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
      GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
      (Z_to_bv 64 sp) (Z_to_bv 64 RATP) (ac_lb F ++ LA) LBL W (ac_lo F) m st' d' m' LBL' fc' (ac_ab F) ->
    (forall a, W a -> in_block LBL a \/ GzReadP.no_buf a) ->
    forall a, S_SC_IO <= a < S_SC_IO + 32769 -> m' (wa a) = m (wa a).

Lemma io_keep : forall {rc : runConstT} (hp : option DslZlibS.zobj -> Z -> Prop), io_keep_stmt hp.
Proof.
  intros rc hp F d d' st st' m m' c LA LBL LBL' W sp fc' g AOK MI _ SPR CP WB a Ha.
  destruct CP as ((_ & _ & _ & _ & _ & RP & _) & _).
  pose proof MI as (_ & _ & _ & _ & _ & HP & _).
  assert (RA : bv_unsigned (Z_to_bv 64 RATP) = RATP) by (unfold RATP; vm_compute; reflexivity).
  refine (proj1 (RP a _ _ _)).
  - unfold S_SC_IO in Ha. lia.
  - right; left. split; [unfold S_SC_IO in Ha; lia|].
    unfold ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, S_SC_IO in *. lia.
  - intros [Wa|Xa].
    + destruct (WB a Wa) as [(k & Hk & Hr)|[]].
      assert (Hk' : In k (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hk).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hk') as (Q1 & _ & _ & Q4 & Q5).
      unfold S_SC_IO in Ha. lia.
    + unfold GzCallP.gz_xsys, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, SchedRepS.sched_fpS, PAEF_BLOCK, PAEF_EXT in Xa.
      rewrite RA in Xa. unfold RATP, S_SC_IO in *. lia.
Qed.

Lemma frame12_size : forall x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26,
  Z.of_nat (cells_size (gzgets_siteP_loop.frame12 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26)) = 96.
Proof. reflexivity. Qed.

Lemma s64_id : forall x, -2^63 <= x < 2^63 -> SysState.s64 x = x.
Proof.
  intros x Hx. unfold SysState.s64, SysState.m64.
  destruct (Z.le_gt_cases 0 x) as [Hp|Hn].
  - rewrite Z.mod_small by lia. destruct (Z.ltb_spec x (2^63)); lia.
  - replace (x mod 2^64) with ((x + 1 * 2^64) mod 2^64) by (apply Z.mod_add; lia).
    rewrite Z.mod_small by lia. destruct (Z.ltb_spec (x + 1 * 2^64) (2^63)); lia.
Qed.

Lemma skip_have_ps : forall g, 0 <= gz_have g -> 0 <= gz_skip g -> -2^63 <= gz_pos g -> gz_pos g + gz_skip g < 2^63 ->
  gz_pos (GzReadM.gz_skip_have_m g) + gz_skip (GzReadM.gz_skip_have_m g) = gz_pos g + gz_skip g.
Proof.
  intros g H S P Q. unfold GzReadM.gz_skip_have_m, GzReadM.gz_set_xfer.
  change (gz_pos (gz_set_skip (gz_skip g - Z.min (gz_have g) (gz_skip g)) (gz_set_x (gz_have g - Z.min (gz_have g) (gz_skip g))
            (gz_next g + Z.min (gz_have g) (gz_skip g)) (SysState.s64 (gz_pos g + Z.min (gz_have g) (gz_skip g))) g)))
    with (SysState.s64 (gz_pos g + Z.min (gz_have g) (gz_skip g))).
  change (gz_skip (gz_set_skip (gz_skip g - Z.min (gz_have g) (gz_skip g)) (gz_set_x (gz_have g - Z.min (gz_have g) (gz_skip g))
            (gz_next g + Z.min (gz_have g) (gz_skip g)) (SysState.s64 (gz_pos g + Z.min (gz_have g) (gz_skip g))) g)))
    with (gz_skip g - Z.min (gz_have g) (gz_skip g)).
  rewrite s64_id by lia. lia.
Qed.

Section Prefix.
  Context {rc : runConstT}.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
   
  Variable GZFETCH_DEPTH_S : Z.
  Hypothesis GZF : @GzReadPW2C.gz_fetch_stmtPW2 rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
    GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
    GzCallConcP.gzc_rauxv_ok GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0 GzCallConcP.gzc_rclient GzCallConcP.gzc_bmap
    drC irC AddrPS.f_gz_fetch GZFETCH_DEPTH_S.
  Hypothesis GZFD : 0 <= GZFETCH_DEPTH_S.
  Variable GZERROR_STACK_S : Z.
  Hypothesis GZE : forall (F : actxS) (LA : list block),
    @GzOpenS.gz_error_spec_s_stmtD rc GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP
      GzCallConcP.gzc_rpres GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp
      GzCallConcP.gzc_rauxv_ok (GzCallConcP.gzc_str_out F LA) GzCallConcP.gzc_RATP GzCallConcP.gzc_prelro0
      GzCallConcP.gzc_rclient AddrPS.f_gz_error GzCallConcP.gzc_bmap drC irC GZERROR_STACK_S.
  Hypothesis GZED : 0 <= GZERROR_STACK_S.

  

  Lemma gzs_fetch_callG : forall {B : Type} (F : actxS) (d : DS) (st : PState) (m : mem) (c : vmc) (LA LBL : list block)
      (sp p : Z) (g : gzst) (f : nat) (k : Z * gzst -> GH -> SMG B)
      (n1 : Z * gzst -> Z) (N1 j1 : Z) (R1 : Z * gzst -> list N -> Prop) (n2 j2 : Z) (own2 : Z * gzst -> list N) (R2 : Z * gzst -> B -> list N -> Prop)
      (Q : B * DS -> PState -> machine_state -> Prop)
      (ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    sactx_ok F -> MemInvScNL hp F d st m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) ->
    LibBlkMap.lbl_rel (d_blocks d) LBL -> List.NoDup (map fst (d_blocks d)) -> ids_ok (d_blocks d) (d_alloc_n d) ->
    d_alloc_n d + N1 < 2^31 -> GzReadPW2.GZFETCH_TICKS_W <= N1 -> (forall a, 0 <= n1 a <= N1) ->
    ac_lo F + GZFETCH_DEPTH_S <= sp -> sp <= GzArmCallP.gzarm_sp F -> sp mod 16 = 0 ->
    bv_unsigned ra mod 2 = 0 -> frm0 fc -> GzLocaleP.LOCALE_OK psegsS m (Z_to_bv 64 RATP) ->
    0 <= p < 2^64 ->
    GzStateP.gzrep psegsS drC irC m (Lmap d LBL) p g ->
    GzStateP.gz_in_heap (Lmap d LBL) g ((ac_lb F ++ LA) ++ LBL) ->
    gzgets_siteP_kit.fetch_hpre g -> GzReadPW2.rd_f2s g d -> (GzReadM.GZ_RD_FUEL <= f)%nat ->
    GzRunFacts.gz_runLd n1 j1 ZHooksD.G0 (gzgets_siteP_kit.fetch_m f g) (gz_blks g) R1 ->
    (forall a kept, R1 a kept -> forall b, In b (gz_blks (snd a)) -> In b kept) ->
    (forall a kept, R1 a kept -> GzRunFacts.gz_runL n2 j2 ZHooksD.G0 (k a) (own2 a) (R2 a)) ->
    (forall a, GzRunFacts.gz_lfr ZHooksD.G0 (k a)) ->
    (forall rcv g' d' st' m' LBL' fc' (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word),
       gzgets_siteP_kit.fetch_post hp F d st m c LA LBL sp p g (n1 (rcv, g')) rcv g' d' st' m' LBL' fc' ->
       (exists kept, R1 (rcv, g') kept) ->
       (exists gh', gzgets_siteP_kit.fetch_m f g (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet ((rcv, g'), gh')
                    /\ gh' = GzRunFacts.gs_app (ZHooksS.gs0 d') (ZHooksS.gs_log gh')) ->
       implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (k (rcv, g')) d') st' Q
         (MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP) t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc ra) fc' None m' (seg_rom psegsS))) ->
    implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                    (fun hk => ZIface.sbind (gzgets_siteP_kit.fetch_m f g hk) (fun a => k a hk)) d) st Q
      (MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP) t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 AddrPS.f_gz_fetch) fc None m (seg_rom psegsS)).
  Proof using GZF GZFD.
    intros B F d st m c LA LBL sp p g f k n1 N1 j1 R1 n2 j2 own2 R2 Q ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
      s8 s9 s10 s11 t3 t4 t5 t6 FR fc AOK NL LBR NDB IDS ROOM NT NB DLO DHI SP16 RA FC LOC PR REP INH HPRE F2S FU RUN1d RINC RUN2
      LF2 K.
    pose proof (GzRunFacts.gz_runL_of_runLd n1 N1 j1 ZHooksD.G0 (gzgets_siteP_kit.fetch_m f g) (gz_blks g) R1 (fun a => proj2 (NB a)) RUN1d) as RUN1.
    pose proof F2S as (_ & SW & _).
    destruct (RUN1d (ZHooksS.gs0 d) SW) as (a & gh' & es & E & LG & SC & CF & EV & TK & NTK & _ & _ & _ & HR1).
    destruct a as [rcv g'].
    pose proof NL as (_ & _ & WF0 & _).
    assert (T0 : 0 <= d_alloc_n d) by (pose proof (vw_alloc_n _ WF0); lia).
    assert (EV0 : GzRunS.gz_events_ok (d_alloc_n d) (gz_blks g) [] es) by exact EV.
    assert (RL : rev (ZHooksS.gs_log gh') = es).
    { rewrite LG. cbn [ZHooksS.gs_log ZHooksS.gs0]. rewrite app_nil_r, rev_involutive. reflexivity. }
    assert (TB : d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es) < 2^31) by (pose proof (NB (rcv, g')); lia).
    assert (EV1 : GzRunS.gz_events_ok (d_alloc_n d) (gz_blks g) [] (rev (ZHooksS.gs_log gh'))) by (rewrite RL; exact EV0).
    assert (TB1 : d_alloc_n d + Z.of_nat (GzRunS.gz_ntick (rev (ZHooksS.gs_log gh'))) < 2^31) by (rewrite RL; exact TB).
    assert (IDL : forall y, In y (d_blocks d) -> Z.of_N (fst y) < d_alloc_n d)
      by (intros y Hy; exact (proj1 (Forall_forall _ _) (proj1 IDS) y Hy)).
    pose proof (GzLiftSeqP.gzl_fresh raw_malloc raw_free _ ZHooksD.G0 (gzgets_siteP_kit.fetch_m f g) d (rcv, g') gh' (gz_blks g)
                  E EV1 T0 TB1 NDB) as FL.
    pose proof (GzLiftDropP.gzl_dropped raw_malloc raw_free _ ZHooksD.G0 (gzgets_siteP_kit.fetch_m f g) d (rcv, g') gh' (gz_blks g)
                  E EV1 T0 TB1 NDB IDL) as DL.
    eapply (GzLiftSeqP.gzl_seq raw_malloc raw_free psegsS _ _ ZHooksD.G0 (gzgets_siteP_kit.fetch_m f g) k d N1 j1 n2 j2 (gz_blks g) R1 own2
              R2 st _ Q _ SW RUN1 RUN2 LF2).
    - eapply GzLiftSeqP.gzl_implM_leaves; [eapply GzLiftSeqP.gzl_implM_leaves; [eapply GzLiftSeqP.gzl_implM_leaves|] |].
      2: exact (GzLiftSeqP.gzl_lift_leaves raw_malloc raw_free _ ZHooksD.G0 (gzgets_siteP_kit.fetch_m f g) d (rcv, g') gh' E).
      2: exact FL.
      2: exact DL.
      refine (ZliftSExitP.zliftS_exit_implM psegsS _ ZHooksD.G0 _ d (rcv, g') gh' st _ _ E _).
      refine (GZF p g a1 a2 f FU d st (ac_lb F ++ LA) LBL m ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP)
                t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                FR fc (ac_lo F) (ac_ab F) _ _ _ _ _ _ _ _ _).
      + split; [apply unsigned_lit; lia | split; reflexivity].
      + refine (gzgets_siteP_kit.gzs_call_pre_lbl hp F d st m c LA LBL sp GZFETCH_DEPTH_S GzReadPW2.GZFETCH_TICKS_W ra fc AOK NL LBR _ _ GZFD DLO DHI SP16 _ RA FC LOC); [exact IDS | lia | unfold GzReadPW2.GZFETCH_TICKS_W, ARM_TICKS_MAX; lia].
      + exact REP.
      + exact INH.
      + exact HPRE.
      + exact F2S.
      + exact I.
      + intros a0 [].
      + intros a0 [].
    - intros [rcv0 g0] d1 s1' ms1 ((((POST & FA & ZX & TKD & SO') & LV) & FRSH) & DRP).
      cbn [fst snd] in FA, LV, FRSH, DRP. injection FA as -> ->.
      destruct LV as (_ & LS & LC & LA1 & LY & LE).
      cbv beta iota in POST.
      destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m' & LBL'
                        & -> & GPOST & LK & INH' & F2S' & (((REP' & RH') & WQ' & UI' & CP0') & MK & MSG' & WB')).
      cbn [fst snd] in *.
      pose proof GPOST as ((_ & _ & _ & _ & LRB' & _) & (FRM' & _) & NDB' & IDS').
      pose proof NL as (_ & _ & WF & _).
      assert (ALB : d_alloc_n d <= d_alloc_n d1 <= d_alloc_n d + n1 (rcv, g')).
      { rewrite TKD, TK. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        pose proof (vw_alloc_n _ WF) as WA. pose proof (NB (rcv, g')) as NBa. clear - WA ROOM NTK NBa.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia. }
      assert (ALN : 0 <= d_alloc_n d1 < 2^31) by (pose proof (vw_alloc_n _ WF); pose proof (NB (rcv, g')); lia).
      assert (SPR : ac_lo F <= sp <= GzArmCallP.gzarm_sp F) by lia.
      destruct (GzArmCallPf.minv_of_gz_call_post hp F d d1 st s1' m m' c LA LBL LBL' _ sp fc'
                  AOK SPR NL GPOST (fun a Ha => gzgets_siteP_kit.gzs_xin d LBL p g m a REP Ha) ZX ALN SO')
        as (NL' & PRC & MAG & FRM'' & NDB'' & IDS'').
      assert (FIDS : gzgets_siteP_kit.fetch_ids d d1 g g').
      { split; [exact FRSH|]. split; [exact DRP|].
        intros b Hb. destruct (GzRunFacts.gz_kept_incl es (gz_blks g) b (RINC _ _ HR1 b Hb)) as [Hb'|Hb'];
          [left; exact Hb'| right].
        exact (GzLiftSeqP.gzl_granted_ge es (d_alloc_n d) (gz_blks g) [] EV0 T0 TB b Hb'). }
      apply (K rcv g' d1 s1' m' LBL' fc' t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F').
      3: { exists gh'. split; [exact E|]. apply gs_app_gs0.
           - rewrite TKD. reflexivity.
           - rewrite LS, SC. reflexivity.
           - rewrite LC, CF. reflexivity.
           - rewrite LY. reflexivity.
           - rewrite LE. reflexivity. }
      2: { exists (GzRunS.gz_kept (gz_blks g) es). exact HR1. }
      unfold gzgets_siteP_kit.fetch_post.
      refine (conj NL' (conj PRC (conj MAG (conj FRM'' (conj NDB'' (conj IDS'' (conj LRB' (conj ZX (conj SO'
               (conj ALB (conj _ (conj RH' (conj WQ' (conj UI' (conj CP0' (conj MSG' (conj WB' (conj INH' (conj F2S'
               (conj MK (conj LK (conj (ex_intro _ f (ex_intro _ gh' E)) (conj GPOST FIDS))))))))))))))))))))))).
      exact REP'.
  Qed.


   
    Lemma gzs_error_callG : forall {B : Type} (F : actxS) (d : DS) (st : PState) (m : mem) (c : vmc) (LA LBL : list block)
      (sp p : Z) (g : gzst) (err : Z) (msg : option (list Z)) (k : gzst -> GH -> SMG B)
      (n1 : gzst -> Z) (N1 j1 : Z) (R1 : gzst -> list N -> Prop) (n2 j2 : Z) (own2 : gzst -> list N)
      (R2 : gzst -> B -> list N -> Prop) (Q : B * DS -> PState -> machine_state -> Prop)
      (ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    sactx_ok F -> MemInvScNL hp F d st m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) ->
    LibBlkMap.lbl_rel (d_blocks d) LBL -> List.NoDup (map fst (d_blocks d)) -> ids_ok (d_blocks d) (d_alloc_n d) ->
    d_alloc_n d + N1 < 2^31 -> GzOpenS.GZERROR_TICKS <= N1 -> (forall a, 0 <= n1 a <= N1) ->
    ac_lo F + GZERROR_STACK_S <= sp -> sp <= GzArmCallP.gzarm_sp F -> sp mod 16 = 0 ->
    bv_unsigned ra mod 2 = 0 -> frm0 fc -> GzLocaleP.LOCALE_OK psegsS m (Z_to_bv 64 RATP) ->
    0 <= p < 2^64 ->
    bv_signed a1 = err -> In err gzgets_siteP_kit2.rd_errs -> gzgets_siteP_kit2.err_msg_pre F LA LBL d m sp p g msg a2 ->
    GzStateP.gzrep psegsS drC irC m (Lmap d LBL) p g ->
    GzStateP.gz_in_heap (Lmap d LBL) g ((ac_lb F ++ LA) ++ LBL) ->
    gzgets_siteP_kit2.err_hpre g -> GzReadPW2.rd_f2s g d ->
    GzRunFacts.gz_runLd n1 j1 ZHooksD.G0 (gzgets_siteP_kit2.err_m g err msg) (gz_blks g) R1 ->
    (forall a kept, R1 a kept -> forall b, In b (gz_blks a) -> In b kept) ->
    (forall a kept, R1 a kept -> GzRunFacts.gz_runL n2 j2 ZHooksD.G0 (k a) (own2 a) (R2 a)) ->
    (forall a, GzRunFacts.gz_lfr ZHooksD.G0 (k a)) ->
    (forall g' d' st' m' LBL' fc' (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
            (FR' : bvmap 5 word),
       gzgets_siteP_kit2.err_post hp F d st m c LA LBL sp p g err msg (n1 g') g' d' st' m' LBL' fc' ->
       (forall r, bv_unsigned r <> 10 ->
          LinuxProcessSemantics.Riscv.Sem.reg_get FR' r = LinuxProcessSemantics.Riscv.Sem.reg_get FR r) ->
       (exists kept, R1 g' kept) ->
       GzCallP.gz_call_post GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
         GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
         (Z_to_bv 64 sp) (Z_to_bv 64 RATP) (ac_lb F ++ LA) LBL (GzOpenS.gz_error_x (Lmap d LBL) p g) (ac_lo F) m st' d' m'
         LBL' fc' (ac_ab F) ->
       implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (k g') d') st' Q
         (MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP) t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc ra) fc' None m' (seg_rom psegsS))) ->
    implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                    (fun hk => ZIface.sbind (gzgets_siteP_kit2.err_m g err msg hk) (fun a => k a hk)) d) st Q
      (MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP) t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (Z_to_bv 64 AddrPS.f_gz_error) fc None m (seg_rom psegsS)).
  Proof using GZE GZED.
    intros B F d st m c LA LBL sp p g err msg k n1 N1 j1 R1 n2 j2 own2 R2 Q ra gp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc AOK NL LBR NDB IDS ROOM NT NB DLO DHI SP16 RA FC LOC PR
      A1 ERR MSG REP INH HPRE F2S RUN1d RINC RUN2 LF2 K.
    pose proof (GzRunFacts.gz_runL_of_runLd n1 N1 j1 ZHooksD.G0 (gzgets_siteP_kit2.err_m g err msg) (gz_blks g) R1
                  (fun a => proj2 (NB a)) RUN1d) as RUN1.
    pose proof F2S as (F2 & SW & F2E).
    destruct (RUN1d (ZHooksS.gs0 d) SW) as (g' & gh' & es & E & LG & _ & _ & EV & TK & NTK & _ & _ & _ & HR1).
    pose proof NL as (_ & _ & WF0 & _).
    assert (T0 : 0 <= d_alloc_n d) by (pose proof (vw_alloc_n _ WF0); lia).
    assert (EV0 : GzRunS.gz_events_ok (d_alloc_n d) (gz_blks g) [] es) by exact EV.
    assert (RL : rev (ZHooksS.gs_log gh') = es).
    { rewrite LG. cbn [ZHooksS.gs_log ZHooksS.gs0]. rewrite app_nil_r, rev_involutive. reflexivity. }
    assert (TB : d_alloc_n d + Z.of_nat (GzRunS.gz_ntick es) < 2^31) by (pose proof (NB g'); lia).
    assert (EV1 : GzRunS.gz_events_ok (d_alloc_n d) (gz_blks g) [] (rev (ZHooksS.gs_log gh'))) by (rewrite RL; exact EV0).
    assert (TB1 : d_alloc_n d + Z.of_nat (GzRunS.gz_ntick (rev (ZHooksS.gs_log gh'))) < 2^31) by (rewrite RL; exact TB).
    assert (IDL : forall y, In y (d_blocks d) -> Z.of_N (fst y) < d_alloc_n d)
      by (intros y Hy; exact (proj1 (Forall_forall _ _) (proj1 IDS) y Hy)).
    pose proof (GzLiftSeqP.gzl_fresh raw_malloc raw_free _ ZHooksD.G0 (gzgets_siteP_kit2.err_m g err msg) d g' gh'
                  (gz_blks g) E EV1 T0 TB1 NDB) as FL.
    pose proof (GzLiftDropP.gzl_dropped raw_malloc raw_free _ ZHooksD.G0 (gzgets_siteP_kit2.err_m g err msg) d g' gh'
                  (gz_blks g) E EV1 T0 TB1 NDB IDL) as DL.
    destruct (gzgets_siteP_kit2.gzs_err_run_facts ZHooksD.G0 g err msg (ZHooksS.gs0 d) g' gh' E ERR HPRE)
      as (SHP & HPRE' & MSG' & _ & SAME & CODE & SYS').
    cbn [ZHooksS.gs_sys ZHooksS.gs0] in SYS'.
    eapply (GzLiftSeqP.gzl_seq raw_malloc raw_free psegsS _ _ ZHooksD.G0 (gzgets_siteP_kit2.err_m g err msg) k d N1 j1 n2 j2 (gz_blks g) R1
              own2 R2 st _ Q _ SW RUN1 RUN2 LF2).
    - eapply GzLiftSeqP.gzl_implM_leaves; [eapply GzLiftSeqP.gzl_implM_leaves|].
      2: exact FL.
      2: exact DL.
      refine (GzLiftSeqP.gzl_implM_leaves psegsS _ (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (gzgets_siteP_kit2.err_m g err msg)) d st
                _ _ _ _ (GzLiftSeqP.gzl_lift_leaves raw_malloc raw_free _ ZHooksD.G0 (gzgets_siteP_kit2.err_m g err msg) d g' gh' E)).
      refine (ZliftSExitP.zliftS_exit_implM psegsS _ ZHooksD.G0 (gzgets_siteP_kit2.err_m g err msg) d g' gh' st _ _ E _).
      refine (GZE F LA ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP) t0 t1 t2 s0 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m st d (ac_lb F ++ LA) LBL p g err msg (ac_lo F) (ac_ab F)
                _ A1 (gzgets_siteP_kit2.gzs_rd_errs_s32 err ERR) MSG (GzReadM.gz_rhinv_path g (proj1 HPRE)) REP
                (gzgets_siteP_kit2.gzs_inh_lbl d LBL g _ INH) _).
      + apply unsigned_lit. lia.
      + refine (gzgets_siteP_kit.gzs_call_pre_lbl hp F d st m c LA LBL sp GZERROR_STACK_S GzOpenS.GZERROR_TICKS ra fc
                  AOK NL LBR IDS _ GZED DLO DHI SP16 _ RA FC LOC);
          [lia | unfold GzOpenS.GZERROR_TICKS, ARM_TICKS_MAX; lia].
    - intros g0 d1 s1' ms1 ((((POST & FA & ZX & TKD & SO') & LV) & FRSH) & DRP).
      cbn [fst snd] in FA, TKD, LV, FRSH, DRP. subst g0.
      destruct LV as (_ & _ & _ & _ & SY & SE).
      destruct POST as (F' & fc' & FPR & POST & LKP).
      cbv beta iota in POST.
      destruct POST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & LBL'
                        & -> & GPOST & BK & LK & REP' & INH').
      unfold GzOpenS.cpost in GPOST.
      pose proof GPOST as ((_ & _ & _ & _ & LRB' & _) & _).
      pose proof NL as (_ & _ & WF & _).
      assert (ALB : d_alloc_n d <= d_alloc_n d1 <= d_alloc_n d + n1 g').
      { rewrite TKD, TK. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        pose proof (vw_alloc_n _ WF) as WA. pose proof (NB g') as NBa. clear - WA ROOM NTK NBa.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia. }
      assert (ALN : 0 <= d_alloc_n d1 < 2^31) by (pose proof (vw_alloc_n _ WF); pose proof (NB g'); lia).
      assert (SPR : ac_lo F <= sp <= GzArmCallP.gzarm_sp F) by lia.
      destruct (GzArmCallPf.minv_of_gz_call_post hp F d d1 st s1' m m' c LA LBL LBL' _ sp fc'
                  AOK SPR NL GPOST (fun a Ha => gzgets_siteP_kit2.gzs_err_xin d LBL p g m a REP Ha) ZX ALN SO')
        as (NL' & PRC & MAG & FRM'' & NDB'' & IDS'').
      assert (F2S' : GzReadPW2.rd_f2s g' d1).
      { pose proof SAME as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FD & _).
        unfold GzReadPW2.rd_f2s, GzReadPW2.rd_f2 in *. rewrite SY, SYS', FD.
        refine (conj F2 (conj SW _)).
        pose proof (GzRdErrno.error_ek ZHooksD.G0 g err msg (ZHooksS.gs0 d) g' gh' F2E E) as ER1.
        unfold GzRdErrno.erange in ER1. first [rewrite SE; exact ER1 | rewrite <- SE; exact ER1]. }
      assert (FIDS : gzgets_siteP_kit.fetch_ids d d1 g g').
      { split; [exact FRSH|]. split; [exact DRP|].
        intros b Hb. destruct (GzRunFacts.gz_kept_incl es (gz_blks g) b (RINC _ _ HR1 b Hb)) as [Hb'|Hb'];
          [left; exact Hb'| right].
        exact (GzLiftSeqP.gzl_granted_ge es (d_alloc_n d) (gz_blks g) [] EV0 T0 TB b Hb'). }
      apply (K g' d1 s1' m' LBL' fc' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F').
      4: { exact GPOST. }
      3: { exists (GzRunS.gz_kept (gz_blks g) es). exact HR1. }
      2: { exact FPR. }
      unfold gzgets_siteP_kit2.err_post.
      refine (conj NL' (conj PRC (conj MAG (conj FRM'' (conj NDB'' (conj IDS'' (conj LRB' (conj ZX (conj SO'
               (conj ALB (conj REP' (conj _ (conj F2S' (conj BK (conj LKP (conj LK (conj SHP
               (conj (conj HPRE' (conj MSG' (gzgets_siteP_kit2.gzs_rep_lowU _ _ _ _ REP'))) (conj SAME (conj CODE (conj FIDS GPOST))))))))))))))))))))).
      exact (gzgets_siteP_kit2.gzs_inh_app _ _ _ _ INH').
  Qed.

  Variables (F : actxS) (c : vmc) (LA : list block) (p len : Z) (f sf : nat).
  Variables (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word).
  Variable TMAX : Z.
  Variable POST : (option (list Z) * gzst) * DS -> PState -> machine_state -> Prop.
  Variable AG : DS -> PState -> mem -> list block -> gzst -> Prop.
  Variable M0 : mem.
   
  Variable EA : gzst -> Prop.

  #[local] Abbreviation SPD := (ac_sp F - S_DS_FRAME).
  #[local] Abbreviation SP := (ac_sp F - S_DS_FRAME + -96).
  #[local] Notation LIZ := (gzgets_siteP_loop.LI0 hp F c LA p len x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 AG M0 []).

  Hypothesis STMINV : gzgets_siteP_facts.state_minv_stmt hp.
  Hypothesis LOCK : gzgets_siteP_facts.locale_keep_stmt hp.
  Hypothesis SKHREP : skiphave_rep_stmt.
  Hypothesis EOFREP : eofres_rep_stmt.
  Hypothesis FPS : fetch_ps_stmt f.
  Hypothesis AOK : sactx_ok F.
  Hypothesis LEN : 1 <= len <= 32769.
  Hypothesis PR : 0 < p /\ p + 248 <= ATOP.
  Hypothesis FU : (GzReadM.GZ_RD_FUEL <= f)%nat.
  Hypothesis TMR : 0 <= TMAX /\ TMAX + 8 < 2^31.
  Hypothesis DFE : ac_lo F + GZFETCH_DEPTH_S <= SP.
  Hypothesis DER : ac_lo F + GZERROR_STACK_S <= SP.
   
  Hypothesis AG_fetch : forall acc g d st m LBL fc n rcv g' d' st' m' LBL' fc' kept,
    gzgets_siteP_loop.LI0 hp F c LA p len x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 AG M0 acc g d st m LBL fc ->
    gzgets_siteP_kit.fetch_post hp F d st m c LA LBL SP p g n rcv g' d' st' m' LBL' fc' ->
    GzReadRun.rrelW g (rcv, g') kept ->
    AG d' st' m' LBL' g'.
  Hypothesis AG_state : forall d st m m' LBL g g',
    AG d st m LBL g -> Frame.munch [(p, p + 248)] m m' -> Frame.wmono psegsS m m' ->
    GzStateP.gzrep psegsS drC irC m' (Lmap d LBL) p g' ->
    gz_blks g' = gz_blks g -> gz_self g' = gz_self g -> AG d st m' LBL g'.
  Hypothesis AG_err : forall g d st m LBL fc err msg n g' d' st' m' LBL' fc',
    gzgets_siteP_loop.LI0 hp F c LA p len x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 AG M0 [] g d st m LBL fc ->
    gzgets_siteP_kit2.err_post hp F d st m c LA LBL SP p g err msg n g' d' st' m' LBL' fc' ->
    AG d' st' m' LBL' g'.
   
  Hypothesis EX_SOME : forall acc g d st m LBL fc (FR : bvmap 5 word) (y1 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y20 y21 y22 y23 y24 y25 y26
                                                     y28 y29 y30 y31 x5 x6 x7 : word),
    gzgets_siteP_loop.LI0 hp F c LA p len x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 AG M0 acc g d st m LBL fc ->
    Z.of_nat (length acc) <= len - 1 -> ((0 < length acc)%nat \/ len < 2) ->
    evt psegsS (POST ((Some (acc ++ [0]), g), d) st)
      (MS (mkR y1 (wz SP) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz S_SC_IO) y9 y10 y11 y12 y13 y14 y15 y16 y17
               y18 (wz (S_SC_IO + Z.of_nat (length acc))) y20 y21 y22 y23 y24 y25 y26 x27 y28 y29 y30 y31)
          FR (wz gzgets_siteP_walk.S_GG_240) fc None m (seg_rom psegsS)).
  Hypothesis EX_NULL : forall g d st m LBL fc (FR : bvmap 5 word) (y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 x5 x6 x7 : word),
    LIZ g d st m LBL fc ->
    POST ((None, g), d) st
      (MS (mkR x1 (wz SPD) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9 (wz 0) y11 y12 y13 y14 y15 y16 y17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) FR (ret_pc x1) fc None m (seg_rom psegsS)).
   
  Hypothesis LOOPH : 2 <= len -> forall fuel,
    gzgets_siteP_loop.LOOPS hp F c LA p len f x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 TMAX POST AG M0 fuel.
   
  Hypothesis SKIPNX : forall (n : nat) (g : gzst) (gh : ZHooksS.zgS),
    GzReadRun.gz_rhinvE g -> GzReadRun.gz_rdW g -> SysState.sys_wf (ZHooksS.gs_sys gh) -> GzReadCP0.gz_cp0 g -> EA g ->
    (SysState.desc_of (ZHooksS.gs_sys gh) (gz_fd g) <> None -> SysState.s_size (ZHooksS.gs_sys gh) <= GzReadM.GZ_RD_FILE_MAX) ->
    (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= n)%nat -> skipnx f n g gh.
  Hypothesis EA_ERR : forall g, EA g -> EA (gz_error_m g ZIface.Z_OK None None).
   
  Hypothesis MSGPRE : forall g d st m LBL fc, LIZ g d st m LBL fc ->
    gzgets_siteP_kit2.err_msg_pre F LA LBL d m SP p g (Some GzReadM.msg_unexpected_eof) (wz gzgets_siteP_walk.S_GG_MSG).

   
  Lemma state_apart : forall g d st m LBL fc, LIZ g d st m LBL fc ->
    p + 248 <= SP /\ (p + 248 <= S_SC_IO \/ S_SC_IO + 32769 <= p)
    /\ exists k, In k LBL /\ blk_addr k = p /\ 248 <= blk_size k.
  Proof using AG AOK F FU LA M0 PR TMAX TMR c f hp len p rc x1 x18 x19 x20 x21 x22 x23 x24 x25 x26 x8 x9.
    intros g d st m LBL fc HI.
    pose proof HI as (MI & _ & _ & _ & _ & _ & REP & _).
    pose proof MI as (_ & _ & _ & _ & _ & HP & _).
    destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & (k & Lk & Ak & Sk) & _).
    pose proof (LibBlkMap.bmap_In _ _ _ _ Lk) as Ik.
    assert (Ik' : In k (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Ik).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Ik') as (Q1 & _ & _ & Q4 & Q5).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc). pose proof PR.
    unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME, S_SC_IO in *.
    split; [lia|]. split; [lia|]. exists k. split; [exact Ik|]. split; [exact Ak | lia].
  Qed.

   
  Lemma li_store : forall g g' d st m m' LBL fc,
    LIZ g d st m LBL fc -> Frame.munch [(p, p + 248)] m m' -> Frame.wmono psegsS m m' -> mem_inv psegsS m' ->
    GzStateP.gzrep psegsS drC irC m' (Lmap d LBL) p g' -> gz_blks g' = gz_blks g -> gz_self g' = gz_self g ->
    INVW g' -> (gz_how g' = COPY -> gz_avail_in g' = 0) -> gz_fd g' = gz_fd g -> gz_strm g' = gz_strm g ->
    gz_pos g' + gz_skip g' <= gz_pos g + gz_skip g ->
    gz_size g' = gz_size g -> gz_how g' = gz_how g -> gz_again g' = gz_again g -> LIZ g' d st m' LBL fc.
  Proof using AG AG_state AOK F FU LA LOCK M0 PR STMINV TMAX TMR c f hp len p rc x1 x18 x19 x20 x21 x22 x23 x24 x25 x26 x8 x9.
    intros g g' d st m m' LBL fc HI MU WM MI' REP' EB ES INV' CP' EF ESM EP ESZ EHW EAG.
    destruct (state_apart g d st m LBL fc HI) as (AP1 & AP2 & k & Ik & Ak & Sk).
    destruct HI as (MI & LBR & NDB & IDS & FRC & LOC & REP & INH & MR & INV & CP0 & LOW & SUM & F2S & IO & M0K & ACCB & FC & WQ0 & SZ0 & AGH).
    pose proof (STMINV F d st m m' c LA LBL _ k p AOK MI Ik Ak Sk MU WM MI') as MI2.
    pose proof MI2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SB2 & _).
    refine (conj MI2 (conj LBR (conj NDB (conj IDS (conj _ (conj _ (conj REP' (conj _ (conj _ (conj INV' (conj CP'
             (conj (gzgets_siteP_kit2.gzs_rep_lowU _ _ _ _ REP') (conj _ (conj _ (conj (io0 m' SB2) (conj _
             (conj ACCB (conj FC (conj _ (conj _ (AG_state d st m m' LBL g g' AGH MU WM REP' EB ES))))))))))))))))))))).
    - eapply rw_cells_transport; [exact FRC | exact MU | exact WM |]. rewrite frame12_size. cbn [disjoint_from]. split; [lia | exact I].
    - apply (LOCK F d st m m' c LA LBL _ p (p + 248) AOK MI LOC); [| exact MU | exact WM].
      right; left. exists k. split; [exact Ik|]. lia.
    - unfold GzStateP.gz_in_heap in *. rewrite EB. exact INH.
    - destruct INV' as [[RH _] _]. exact (proj1 RH).
    - cbn [length Z.of_nat] in *. lia.
    - unfold GzReadPW2.rd_f2s, GzReadPW2.rd_f2 in *. rewrite EF. exact F2S.
    - intros _ a Ha. rewrite <- (M0K eq_refl a Ha). apply MU.
      pose proof (@ATOP_hi rc). unfold S_SC_IO in *. rewrite wa_unsigned by lia. cbn [outside]. split; [lia | exact I].
    - unfold WQ in *. rewrite ESM. exact WQ0.
    - intros HS. rewrite EHW, EAG. apply SZ0. rewrite <- ESZ. exact HS.
  Qed.

   
  Lemma li_fetch : forall g d st m LBL fc n rcv g' d' st' m' LBL' fc' kept,
    LIZ g d st m LBL fc -> gzgets_siteP_kit.fetch_post hp F d st m c LA LBL SP p g n rcv g' d' st' m' LBL' fc' ->
    GzReadRun.rrelI INVW g (rcv, g') kept -> gz_pos g' = gz_pos g -> gz_skip g' = gz_skip g -> WQ g' ->
    LIZ g' d' st' m' LBL' fc'.
  Proof using AG AG_fetch AOK F FU LA M0 TMAX TMR c f hp len p rc x1 x18 x19 x20 x21 x22 x23 x24 x25 x26 x8 x9.
    intros g d st m LBL fc n rcv g' d' st' m' LBL' fc' kept HI FP RRI PS SK WQ1.
    pose proof HI as (MI & LBR & NDB & IDS & FRC & LOC & REP & INH & MR & INV & CP0 & LOW & SUM & F2S & IO & M0K & ACCB & FC & WQ0 & SZ0 & AGH).
    pose proof FP as (NL' & PRC & MAG & FRM & NDB' & IDS' & LRB' & ZX & SO & ALB & REP' & RH' & WQ' & UI' & CP' & MSG' & WB'
                      & INH' & F2S' & MK & LK & EX & GP & FIDS).
    pose proof NL' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SB2 & _).
    destruct RRI as ((RHE & RDW) & P & S).
    assert (SPR : ac_lo F <= SP <= GzArmCallP.gzarm_sp F).
    { pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold GzArmCallP.gzarm_sp, ARM_STACK_S, S_DS_FRAME in *. lia. }
    pose proof (io_keep hp F d d' st st' m m' c LA LBL LBL' _ SP fc' g AOK MI INH SPR GP
                  (fun a Ha => or_introl (gzgets_siteP_kit.gzs_xin d LBL p g m a REP Ha))) as IOK.
    refine (conj NL' (conj LRB' (conj NDB' (conj IDS' (conj _ (conj _ (conj REP' (conj INH' (conj (proj1 RH')
             (conj (conj RHE RDW) (conj CP' (conj (gzgets_siteP_kit2.gzs_rep_lowU _ _ _ _ REP') (conj _ (conj F2S'
             (conj (io0 m' SB2) (conj _ (conj ACCB (conj FRM (conj WQ1 (conj _ (AG_fetch [] g d st m LBL fc n rcv g' d' st' m' LBL' fc' kept HI FP
                (conj (conj RHE (conj P S)) RDW)))))))))))))))))))))).
    - eapply (DrvAgree.rw_cells_magree psegsS (fun a => SP <= a)); [exact MAG | exact FRC |].
      rewrite frame12_size. intros a Ha. lia.
    - apply (ExitKitP.LOCALE_OK_magreeP (pclientS F (winArmS F)) m m'); [exact PRC | | exact LOC].
      intros a Ha. apply (SpineGlueS.exit_kit_outside_winS F (winArmS F) a). right; right. exact Ha.
    - rewrite PS, SK. exact SUM.
    - intros _ a Ha. rewrite (IOK a Ha). exact (M0K eq_refl a Ha).
    - destruct EX as (f0 & gh0 & E0).
      exact (proj1 (GzReadSzPf.fetch_sz ZHooksD.G0 f0 f0 g SZ0 (GzReadSzPf.rhinv_want g (proj1 (proj1 INV))) _ _ _ E0)).
  Qed.

   
  Lemma li_err : forall g d st m LBL fc err msg n g' d' st' m' LBL' fc',
    LIZ g d st m LBL fc -> gzgets_siteP_kit2.err_post hp F d st m c LA LBL SP p g err msg n g' d' st' m' LBL' fc' ->
    GzCallP.gz_call_post GzCallConcP.gzc_psegs GzCallConcP.gzc_SYS_B GzCallConcP.gzc_RHEAP GzCallConcP.gzc_rpres
      GzCallConcP.gzc_lbl_rel GzCallConcP.gzc_sched_rep GzCallConcP.gzc_sched_fp GzCallConcP.gzc_rauxv_ok
      (Z_to_bv 64 SP) (Z_to_bv 64 RATP) (ac_lb F ++ LA) LBL (GzOpenS.gz_error_x (Lmap d LBL) p g) (ac_lo F) m st' d' m'
      LBL' fc' (ac_ab F) ->
    LIZ g' d' st' m' LBL' fc'.
  Proof using AG AG_err AOK F FU LA M0 TMAX TMR c f hp len p rc x1 x18 x19 x20 x21 x22 x23 x24 x25 x26 x8 x9.
    intros g d st m LBL fc err msg n g' d' st' m' LBL' fc' HI EP GP.
    pose proof HI as (MI & LBR & NDB & IDS & FRC & LOC & REP & INH & MR & INV & CP0 & LOW & SUM & F2S & IO & M0K & ACCB & FC & WQ0 & SZ0 & AGH).
    pose proof EP as (NL' & PRC & MAG & FRM & NDB' & IDS' & LRB' & ZX & SO & ALB & REP' & INH' & F2S' & BK & LKP & LK & SHP
                      & ((RH & WQr & UI & WB & CP) & MSG' & LOW') & SAME & CODE & _).
    pose proof NL' as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SB2 & _).
    pose proof SAME as (MD & _ & _ & PS & SK & _ & _ & _ & _ & _ & _ & _ & _ & SM & _).
    assert (SPR : ac_lo F <= SP <= GzArmCallP.gzarm_sp F).
    { pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold GzArmCallP.gzarm_sp, ARM_STACK_S, S_DS_FRAME in *. lia. }
    pose proof (io_keep hp F d d' st st' m m' c LA LBL LBL' _ SP fc' g AOK MI INH SPR GP
                  (fun a Ha => or_introl (gzgets_siteP_kit2.gzs_err_xin d LBL p g m a REP Ha))) as IOK.
    refine (conj NL' (conj LRB' (conj NDB' (conj IDS' (conj _ (conj _ (conj REP' (conj INH' (conj _
             (conj (conj (conj RH MSG') (conj WB (conj WQr UI))) (conj CP (conj LOW' (conj _ (conj F2S'
             (conj (io0 m' SB2) (conj _ (conj ACCB (conj FRM (conj _ (conj _ (AG_err g d st m LBL fc err msg n g' d' st' m' LBL' fc' HI EP))))))))))))))))))))).
    - eapply (DrvAgree.rw_cells_magree psegsS (fun a => SP <= a)); [exact MAG | exact FRC |].
      rewrite frame12_size. intros a Ha. lia.
    - apply (ExitKitP.LOCALE_OK_magreeP (pclientS F (winArmS F)) m m'); [exact PRC | | exact LOC].
      intros a Ha. apply (SpineGlueS.exit_kit_outside_winS F (winArmS F) a). right; right. exact Ha.
    - rewrite MD. exact MR.
    - rewrite PS, SK. exact SUM.
    - intros _ a Ha. rewrite (IOK a Ha). exact (M0K eq_refl a Ha).
    - unfold WQ in *. rewrite SM. exact WQ0.
    - destruct SHP as [al ->]. unfold gz_error_m, gz_set_errmsg.
      destruct msg as [s|]; [destruct (err =? Z_MEM_ERROR); [|destruct al]|]; exact SZ0.
  Qed.

   
  Lemma li_rng : forall g d st m LBL fc, LIZ g d st m LBL fc ->
    0 <= gz_have g < 2^31 /\ 0 <= gz_skip g < 2^63 /\ -2^31 <= gz_eof g < 2^31 /\ 0 <= gz_avail_in g < 2^32
    /\ -2^31 <= gz_how g < 2^31 /\ -2^31 <= gz_err g < 2^31 /\ -2^31 <= gz_again g < 2^31 /\ -2^63 <= gz_pos g < 2^63
    /\ 0 < p /\ p + 248 < 2^64.
  Proof using AG F FU LA M0 PR TMAX TMR c f hp len p rc x1 x18 x19 x20 x21 x22 x23 x24 x25 x26 x8 x9.
    intros g d st m LBL fc HI.
    pose proof HI as (_ & _ & _ & _ & _ & _ & REP & _ & _ & [[RH _] _] & _).
    destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & _ & _ & _ & _ & _ & _ & RG & _).
    destruct RG as (RHv & RPs & RMd & RFd & RSz & RWn & RDi & RJk & RHw & RAg & RSt & REf & RPa & RLv & RSg & RRs & RFn & RSk
                    & REr & RAi & RAo & _).
    destruct RH as (_ & _ & _ & H4 & H5 & _ & _ & H8 & _ & _ & _ & _ & _ & _ & H15 & _).
    pose proof (@ATOP_hi rc). pose proof PR.
    unfold gz_u32, gz_s32, gz_s64 in *.
    assert (gz_have g < 2^31) by (destruct (Z.eq_dec (gz_have g) 0); [lia | destruct (H5 ltac:(lia)); lia]).
    repeat split; lia.
  Qed.

   
  Lemma gzs_tail : forall g d st m LBL fc (FR : bvmap 5 word)
      (y1 x5 x6 x7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y24 y25 y26 y28 y29 y30 y31 : word),
    LIZ g d st m LBL fc -> d_alloc_n d + psiL g + 1 <= TMAX ->
    (len - 1 <> 0 -> implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (LTm len f g) d) st POST
       (MS (mkR y1 (wz SP) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz S_SC_IO) (wz len) y10 y11 y12 y13 y14 y15 y16 y17
                (wz p) (wz S_SC_IO) y20 y21 y22 (wz (len - 1)) y24 y25 y26 x27 y28 y29 y30 y31)
           FR (wz gzgets_siteP_walk.S_GG_12C) fc None m (seg_rom psegsS)))
    /\ (len - 1 = 0 -> implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (LTm len f g) d) st POST
       (MS (mkR y1 (wz SP) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz S_SC_IO) (wz len) y10 y11 y12 y13 y14 y15 y16 y17
                (wz p) (wz S_SC_IO) y20 y21 y22 (wz (len - 1)) y24 y25 y26 x27 y28 y29 y30 y31)
           FR (wz gzgets_siteP_walk.S_GG_240) fc None m (seg_rom psegsS))).
  Proof using AG EX_SOME F FU LA LEN LOOPH M0 POST PR TMAX TMR c f hp len p rc x1 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x8 x9.
    intros g d st m LBL fc FR y1 x5 x6 x7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y24 y25 y26 y28 y29 y30 y31 HI BUD.
    pose proof (li_rng g d st m LBL fc HI) as (RHv & _ & _ & _ & _ & _ & _ & _ & P0 & P1).
    split; intros EZ.
    - pose proof HI as (_ & _ & _ & _ & _ & _ & REP & _).
      destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & _ & Hc & Lp1 & Lp2 & Lp3 & Lp4 & _).
      apply im_walk.
      eapply (gzgets_siteP_walk.gzw8_12c _ p m FR fc g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2);
        [exact P0 | exact P1 | exact Hc | exact Lp1 | exact Lp2 | exact Lp3 | exact Lp4 | exact RHv |].
      apply evt_done.
      apply (gzgets_siteP_loop.zliftS_congr _ (gzgets_siteP_loop.LM f len (Z.to_nat (len - 1)) (len - 1) [] g)).
      { unfold LTm, gzgets_siteP_loop.LM. replace (len - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact EZ).
        reflexivity. }
      exact (LOOPH ltac:(lia) (Z.to_nat (len - 1)) (len - 1) [] g d st m LBL fc FR y1 y10 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y26
               y28 y29 y30 y31 x5 x6 x7 (conj HI BUD) ltac:(lia) ltac:(cbn [length Z.of_nat]; lia) ltac:(lia)).
    - apply (gzgets_siteP_loop.zliftS_congr _ (fun _ => ZIface.sret (Some ([] ++ [0]), g))).
      { unfold LTm, gzgets_siteP_loop.gtail. replace (len - 1 =? 0) with true by (symmetry; apply Z.eqb_eq; exact EZ).
        unfold ZIface.sbind, ZIface.sret. cbn [Prog.mbind fst snd length Nat.eqb andb].
        replace (1 <? len) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity. }
      apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsS _ ZHooksD.G0 (Some ([] ++ [0]), g) d st _ _)).
      unfold retD. apply Monad.implM_ret.
      exact (EX_SOME [] g d st m LBL fc FR y1 (wz len) y10 y11 y12 y13 y14 y15 y16 y17 (wz p) y20 y21 y22 (wz (len - 1))
               y24 y25 y26 y28 y29 y30 y31 x5 x6 x7 HI ltac:(cbn [length Z.of_nat]; lia) ltac:(right; lia)).
  Qed.

   
  Lemma gzs_tail120 : forall g d st m LBL fc (FR : bvmap 5 word)
      (y1 x5 x6 x7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y28 y29 y30 y31 : word),
    LIZ g d st m LBL fc -> d_alloc_n d + psiL g + 1 <= TMAX ->
    implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (LTm len f g) d) st POST
      (MS (mkR y1 (wz SP) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz S_SC_IO) (wz len) y10 y11 y12 y13 y14 y15 y16 y17
               (wz p) y19 y20 y21 y22 y23 y24 y25 y26 x27 y28 y29 y30 y31)
          FR (wz gzgets_siteP_walk.S_GG_120) fc None m (seg_rom psegsS)).
  Proof using AG EX_SOME F FU LA LEN LOOPH M0 POST PR TMAX TMR c f hp len p rc x1 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x8 x9.
    intros g d st m LBL fc FR y1 x5 x6 x7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y28 y29 y30 y31 HI BUD.
    apply im_walk.
    eapply (gzgets_siteP_walk.gzw7 _ len m FR fc); [lia | intros EZ | intros EZ]; apply evt_done.
    - exact (proj1 (gzs_tail g d st m LBL fc FR y1 x5 x6 x7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y24 y25 y26
                     y28 y29 y30 y31 HI BUD) EZ).
    - exact (proj2 (gzs_tail g d st m LBL fc FR y1 x5 x6 x7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y24 y25 y26
                     y28 y29 y30 y31 HI BUD) EZ).
  Qed.

   
  Lemma gzs_214 : forall g d st m LBL fc (FR : bvmap 5 word)
      (y1 x5 x6 x7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y28 y29 y30 y31 : word),
    LIZ g d st m LBL fc -> INVW (GzReadLoopDS.eofres g) -> d_alloc_n d + psiL (GzReadLoopDS.eofres g) + 1 <= TMAX ->
    implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (LTm len f (GzReadLoopDS.eofres g)) d) st POST
      (MS (mkR y1 (wz SP) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz S_SC_IO) (wz len) y10 y11 y12 y13 y14 y15 y16 y17
               (wz p) y19 y20 y21 y22 y23 y24 y25 y26 x27 y28 y29 y30 y31)
          FR (wz gzgets_siteP_walk.S_GG_214) fc None m (seg_rom psegsS)).
  Proof using AG AG_state AOK EOFREP EX_SOME F FU LA LEN LOCK LOOPH M0 POST PR STMINV TMAX TMR c f hp len p rc x1 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x8 x9.
    intros g d st m LBL fc FR y1 x5 x6 x7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y28 y29 y30 y31
      HI INV2 BUD.
    pose proof (li_rng g d st m LBL fc HI) as (_ & RSk & _ & _ & _ & _ & _ & _ & P0 & P1).
    pose proof HI as (MI & _ & _ & _ & _ & _ & REP & _ & _ & [[RH _] _] & CP0 & _).
    pose proof MI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & _).
    destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & BIS & Hc & Lp1 & Lp2 & Lp3 & Lp4 & RG & RST & BF & MOD & APT).
    apply im_walk.
    eapply (gzgets_siteP_walk.gzw6_214 _ p len m FR fc g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2);
      [exact MEMI | exact P0 | exact P1 | exact Hc | exact Lp1 | exact Lp2 | exact Lp3 | exact Lp4 | lia | |];
      intros EZ m' MU WM MI' Hc'; apply evt_done.
    all: assert (LI2 : LIZ (GzReadLoopDS.eofres g) d st m' LBL fc)
      by (apply (li_store g _ d st m m' LBL fc HI MU WM MI'
                   (EOFREP m m' _ p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 BIS Hc Lp1 Lp2 Lp3 Lp4 RG RST
                      BF APT RH MU WM Hc')
                   eq_refl eq_refl INV2 CP0 eq_refl eq_refl); [cbn; lia | reflexivity | reflexivity | reflexivity]).
    - exact (proj1 (gzs_tail _ d st m' LBL fc FR y1 x5 x6 x7 (wz 1) y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y24 y25 y26
                     y28 y29 y30 y31 LI2 BUD) EZ).
    - exact (proj2 (gzs_tail _ d st m' LBL fc FR y1 x5 x6 x7 (wz 1) y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y24 y25 y26
                     y28 y29 y30 y31 LI2 BUD) EZ).
  Qed.

   
  Lemma gzs_skip : forall n g gh, skipnx f n g gh ->
    forall d st m LBL fc (FR : bvmap 5 word)
      (y1 x5 x6 x7 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y24 y25 y26 y28 y29 y30 y31 : word) (l : list ZHooksD.zev),
    gh = GzRunFacts.gs_app (ZHooksS.gs0 d) l -> LIZ g d st m LBL fc -> d_alloc_n d + psiL g + 2 <= TMAX -> 0 < gz_skip g ->
    implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (SKm len f n g) d) st POST
      (MS (mkR y1 (wz SP) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz S_SC_IO) (wz len) (wz (gz_skip g)) y11 y12 y13 y14 y15 y16
               y17 (wz p) (wz (-1)) y20 y21 y22 y23 y24 y25 y26 x27 y28 y29 y30 y31)
          FR (wz gzgets_siteP_walk.S_GG_DC) fc None m (seg_rom psegsS)).
  Proof using GZF GZFD GZE GZED STMINV LOCK SKHREP EOFREP FPS AOK LEN PR FU TMR DFE DER AG_fetch AG_state AG_err
    EX_SOME EX_NULL LOOPH MSGPRE.
    intros n g gh H. induction H as [n g gh N C2 IH2 C3 IH3].
    intros d st m LBL fc FR y1 x5 x6 x7 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y24 y25 y26 y28 y29 y30 y31 l EG HI BUD SK0.
    destruct n as [|k]; [exfalso; exact (N eq_refl)|]. cbn [pred] in C2, C3, IH2, IH3.
    pose proof (li_rng g d st m LBL fc HI) as (RHv & RSk & REf & RAi & RHw & REr & RAg & RPs & P0 & P1).
    pose proof HI as (MI & LBR & NDB & IDS & FRC & LOC & REP & INH & MR & INV & CP0 & LOW & SUM & F2S & IO & M0K & ACCB & FC & WQ0 & SZ0 & AGH).
    pose proof INV as [[RH MO] [WB [WQ UI]]].
    pose proof MI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & _).
    pose proof REP as REP0.
    destruct REP0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & BIS & Hc & Lp1 & Lp2 & Lp3 & Lp4 & RG & RST & BF & MOD & APT).
    pose proof (GzReadSkipW.psiL_range g) as PRg.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (SPR : 2^40 <= SPD < 2^47) by (unfold S_TR_FRAME, ARM_STACK_S, S_DS_FRAME in *; lia).
    assert (SP16 : SP mod 16 = 0) by (unfold S_DS_FRAME; lia).
    assert (SPH : SP <= GzArmCallP.gzarm_sp F) by (unfold GzArmCallP.gzarm_sp; lia).
    destruct (Z.eq_dec (gz_have g) 0) as [H0|H0].
    -  
      assert (HB0 : negb (gz_have g =? 0) = false) by (rewrite H0; reflexivity).
      apply im_walk.
      eapply (gzgets_siteP_walk.gzw5_nohave _ p m FR fc g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2);
        [exact P0 | exact P1 | exact Hc | exact Lp1 | exact Lp2 | exact Lp3 | exact Lp4 | exact MR | exact H0 | exact REf
        | exact RAi | |].
      +  
        intros NE a0' a1'.
        assert (NEb : negb (gz_eof g =? 0) && (gz_avail_in g =? 0) = false).
        { destruct NE as [E|E]; [rewrite E; reflexivity | apply andb_false_intro2; apply Z.eqb_neq; exact E]. }
        eapply (gzgets_siteP_walk.gzw5_call _ p m FR fc). apply evt_done.
        pose proof (fetch_run f g INV H0 NEb) as RUN1.
        destruct (RUN1 (ZHooksS.gs0 d) (proj1 (proj2 F2S))) as ([rc0 g0] & gh0 & es0 & E0 & _).
        unfold gzgets_siteP_kit.fetch_m in E0.
        apply (gzgets_siteP_loop.zliftS_congr _ (fun hk => ZIface.sbind (gzgets_siteP_kit.fetch_m f g hk) (fun a => KFm len f k a hk))).
        { unfold SKm, skl. cbn [GzReadM.gz_skip_loop]. cbv zeta. rewrite HB0, NEb.
          rewrite (sbind_assoc_ret _ _ _ _ _ _ E0). reflexivity. }
        unfold gzgets_siteP_walk.S_GG_FETCH.
        eapply (gzs_fetch_callG F d st m c LA LBL SP p g f (KFm len f k)
                  (fun r => Z.max 0 (if GzReadRun.gz_exitR r then psiL g else psiL g - psiL (snd r))) 9 5 _ 20 20
                  (fun a => gz_blks (snd a)) (fun _ => TT) POST);
          [exact AOK | exact MI | exact LBR | exact NDB | exact IDS | lia
          | unfold GzReadPW2.GZFETCH_TICKS_W; lia | | exact DFE | exact SPH | exact SP16 | vm_compute; reflexivity | exact FC | exact LOC | first [solve [clear - PR; pose proof (@ATOP_hi rc); lia] | lia] | exact REP
          | exact INH | | exact F2S | exact FU | exact RUN1 | | | | ].
        * intros r. pose proof (GzReadSkipW.psiL_range (snd r)) as PRr. clear - PRr PRg. destruct (GzReadRun.gz_exitR r); lia.
        * split; [exact (conj RH H0)|]. split; [exact WQ|]. split; [exact UI|]. split; [exact MO|]. split; [exact WB|].
          split; [exact CP0|]. split; [exact LOW|]. split; [| exact SZ0]. unfold GzBoundS.gz_sum, GzBoundS.GZ_BND, GzBoundS.GZ_STEP in *.
          cbn [length Z.of_nat] in SUM. lia.
        * intros a kept ((_ & PK & _) & _) b Hb. exact (Permutation_in _ PK Hb).
        * intros a kept ((HI1 & _ & _) & _). exact (run_KF len f k a ltac:(lia) HI1).
        * intros a. apply lfr_KF.
        * intros rcv g' d' st' m' LBL' fc' t0' t1' t2' a1'' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' FP
            (kept & RRI & PL) (gh1 & E1 & EG1).
          destruct (FPS g (ZHooksS.gs0 d) rcv g' gh1 E1) as (PS & SKe & WQK).
          pose proof (fetch_rc f g (ZHooksS.gs0 d) (rcv, g') gh1 E1) as RC. cbn [fst] in RC.
          pose proof (li_fetch g d st m LBL fc _ rcv g' d' st' m' LBL' fc' kept HI FP RRI PS SKe (WQK WQ0)) as LI1.
          pose proof FP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ALB & _).
          pose proof (li_rng g' d' st' m' LBL' fc' LI1) as (RHv1 & RSk1 & _ & _ & _ & _ & _ & _ & _ & _).
          pose proof LI1 as (MI1 & _ & _ & _ & FRC1 & _ & REP1 & _).
          pose proof MI1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI1 & _).
          destruct REP1 as (pa1 & ma1 & ia1 & oa1 & nx1 & st1 & jk1 & hw1 & ef1 & rs1 & fn1 & ni1 & no1 & ao1 & pad11 & pad21
                            & zr11 & zr21 & _ & Hc1 & Lq1 & Lq2 & Lq3 & Lq4 & _).
          pose proof (GzReadSkipW.psiL_range g') as PRg'.
          rewrite rpc_10c. apply im_walk.
          eapply (gzgets_siteP_walk.gzw5_back _ SPD p rcv m' F' fc' g' pa1 ma1 ia1 oa1 nx1 st1 jk1 hw1 ef1 rs1 fn1 ni1 no1 ao1
                    pad11 pad21 zr11 zr21 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26);
            [exact SPR | exact MEMI1 | exact P0 | exact P1 | exact FRC1 | exact Hc1 | exact Lq1 | exact Lq2 | exact Lq3
            | exact Lq4 | first [solve [clear - RC; lia] | lia] | exact RHv1 | first [exact RSk1 | lia] | | |].
          --  
             intros ERC EH a1x. apply evt_done. subst rcv.
             apply (gzgets_siteP_loop.zliftS_congr _ (fun _ => ZIface.sret (@None (list Z), g'))).
             { unfold KFm, NEXTm, RESTm. rewrite EH. reflexivity. }
             apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsS _ ZHooksD.G0 (@None (list Z), g') d' st' _ _)).
             unfold retD. apply Monad.implM_ret. apply evt_done. exact (EX_NULL g' d' st' m' LBL' fc' F' _ _ _ _ _ _ _ _ _ _ _ _ _ _ LI1).
          --  
             intros NX SKN. apply evt_done.
             assert (EXF : (rcv =? -1) && (gz_have g' =? 0) = false).
             { destruct NX as [X|X]; [apply andb_false_intro1 | apply andb_false_intro2]; apply Z.eqb_neq; exact X. }
             assert (EXR : GzReadRun.gz_exitR (rcv, g') = false) by exact EXF.
             cbv beta in ALB. rewrite EXR in ALB. pose proof (PL EXR) as PL'. cbn [snd] in PL'.
             apply (gzgets_siteP_loop.zliftS_congr _ (SKm len f k g')).
             { unfold KFm, NEXTm. rewrite EXF. replace (gz_skip g' =? 0) with false by (symmetry; apply Z.eqb_neq; exact SKN).
               reflexivity. }
             eapply IH3 with (rc := rcv) (g1 := g') (gh1 := GzRunFacts.gs_app gh1 l) (l := ZHooksS.gs_log gh1 ++ l)
               (d := d') (st := st') (m := m') (LBL := LBL') (fc := fc') (FR := F').
             all: try first [ exact H0 | exact SKN | exact LI1
                        | (intros (X1 & X2); destruct NE as [E|E]; [exact (X1 E) | exact (E X2)])
                        | (intros (X1 & X2); destruct NX as [X|X]; [exact (X X1) | exact (X X2)])
                        | (rewrite EG; exact (lf_fetch f f g (ZHooksS.gs0 d) (rcv, g') gh1 E1 l))
                        | (rewrite <- gs_app_app; f_equal; exact EG1) ].
             ++ cbn [snd] in ALB. clear - ALB BUD PRg PRg' PL'. lia.
             ++ clear - SKe SK0. lia.
          --  
             intros NX SKN. apply evt_done.
             assert (EXF : (rcv =? -1) && (gz_have g' =? 0) = false).
             { destruct NX as [X|X]; [apply andb_false_intro1 | apply andb_false_intro2]; apply Z.eqb_neq; exact X. }
             assert (EXR : GzReadRun.gz_exitR (rcv, g') = false) by exact EXF.
             cbv beta in ALB. rewrite EXR in ALB. pose proof (PL EXR) as PL'. cbn [snd] in PL'.
             apply (gzgets_siteP_loop.zliftS_congr _ (LTm len f g')).
             { unfold KFm, NEXTm, RESTm. rewrite EXF, SKN. reflexivity. }
             eapply gzs_tail120; [exact LI1 | cbn [snd] in ALB; clear - ALB BUD PRg PRg' PL'; lia].
      +  
        intros EF A0 a0' a1'.
        assert (EEb : negb (gz_eof g =? 0) && (gz_avail_in g =? 0) = true).
        { apply andb_true_intro. split; [apply negb_true_iff, Z.eqb_neq; exact EF | apply Z.eqb_eq; exact A0]. }
        eapply (gzgets_siteP_walk.gzw6_eof _ p m FR fc g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2);
          [exact P0 | exact P1 | exact Hc | exact Lp1 | exact Lp2 | exact Lp3 | exact Lp4 | exact MR | exact RHw | exact REr | |].
        *  
          intros HG ER0. apply evt_done.
          assert (GOb : (gz_how g =? GZIP) && (gz_err g =? ZIface.Z_OK) = true) by (rewrite HG, ER0; reflexivity).
          assert (RQ : forall s, Some GzReadM.msg_unexpected_eof = Some s -> forall b,
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT (ZHooksD.ZA b (gz_msg_size g s))).
          { intros s Es b. injection Es as <-. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT].
            pose proof (GzReadM.gz_rhinv_path_req g RH). unfold gz_msg_size.
            change (Z.of_nat (length GzReadM.msg_unexpected_eof)) with 22.
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ArmSpec.LIBREQ_MAX. lia. }
          pose proof (GzErrorRun.gz_error_runL ZHooksD.G0 g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) (gz_blks g)
                        MO (Permutation_refl _) RQ) as RUNE.
          destruct (RUNE (ZHooksS.gs0 d) (proj1 (proj2 F2S))) as (ge & ghe & ese & EE & _). cbv beta in EE.
          apply (gzgets_siteP_loop.zliftS_congr _
                   (fun hk => ZIface.sbind (gzgets_siteP_kit2.err_m g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof) hk)
                                (fun a => LTm len f (GzReadLoopDS.eofres a) hk))).
          { unfold SKm, skl. cbn [GzReadM.gz_skip_loop]. cbv zeta. rewrite HB0, EEb, GOb.
            rewrite (sbind_assoc_ret _ _ _ _ _ _ EE). reflexivity. }
          unfold gzgets_siteP_walk.S_GG_ERR.
          eapply (gzs_error_callG F d st m c LA LBL SP p g ZIface.Z_BUF_ERROR (Some GzReadM.msg_unexpected_eof)
                    (fun a hk => LTm len f (GzReadLoopDS.eofres a) hk) (fun _ => 1) 1 1 _ 7 7
                    (fun a => gz_blks (GzReadLoopDS.eofres a)) (fun _ => TT) POST);
            [exact AOK | exact MI | exact LBR | exact NDB | exact IDS | first [solve [clear - BUD TMR; lia] | lia]
        | first [solve [clear; unfold GzOpenS.GZERROR_TICKS; lia] | (unfold GzOpenS.GZERROR_TICKS; lia)]
        | first [solve [intros; clear; cbv beta; lia] | (intros; lia)]
            | exact DER | exact SPH | exact SP16 | vm_compute; reflexivity | exact FC | exact LOC | first [solve [clear - PR; pose proof (@ATOP_hi rc); lia] | lia] | vm_compute; reflexivity
            | right; left; reflexivity | exact (MSGPRE g d st m LBL fc HI) | exact REP | exact INH
            | exact (conj RH (conj WQ (conj UI (conj WB CP0)))) | exact F2S
            | exact (GzRunFacts.gz_runLd_of_runL _ _ _ _ _ _ RUNE) | | | | ].
          -- intros a kept (P & _) b Hb. exact (Permutation_in _ P Hb).
          -- intros a kept (_ & alloc & ->).
             exact (run_LT len f _ ltac:(lia) (GzReadSkipW.INVW_eof_err g alloc INV EEb GOb)).
          -- intros a. apply lfr_LT.
          -- intros g' d' st' m' LBL' fc' t0' t1' t2' a0'' a1'' a2'' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' EP _
               (kept & _ & alloc & Eg') GP.
             pose proof (li_err g d st m LBL fc _ _ _ g' d' st' m' LBL' fc' HI EP GP) as LI1.
             pose proof EP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ALB & _). cbv beta in ALB.
             pose proof (GzReadSkipW.psiL_eof_err g alloc INV EEb GOb) as PE.
             subst g'. rewrite rpc_214.
             apply (gzs_214 _ d' st' m' LBL' fc' F' _ t0' t1' t2' a0'' a1'' a2'' a3' a4' a5' a6' a7' _ y20 y21 y22 y23 y24 y25
                      y26 t3' t4' t5' t6' LI1 (GzReadSkipW.INVW_eof_err g alloc INV EEb GOb)).
             lia.
        *  
          intros NG a0'' a1''.
          assert (GOb : (gz_how g =? GZIP) && (gz_err g =? ZIface.Z_OK) = false).
          { destruct NG as [X|X]; [apply andb_false_intro1 | apply andb_false_intro2]; apply Z.eqb_neq; exact X. }
          apply evt_done.
          apply (gzgets_siteP_loop.zliftS_congr _ (LTm len f (GzReadLoopDS.eofres g))).
          { unfold SKm, skl. cbn [GzReadM.gz_skip_loop]. cbv zeta. rewrite HB0, EEb, GOb. reflexivity. }
          apply (gzs_214 g d st m LBL fc FR); [exact HI | exact (GzReadSkipW.INVW_eof g INV EEb) |].
          rewrite GzReadSkipW.psiL_eofres. lia.
    -  
      assert (HB1 : negb (gz_have g =? 0) = true) by (apply negb_true_iff, Z.eqb_neq; exact H0).
      assert (LIH : forall m' nx', Frame.munch [(p, p + 248)] m m' -> Frame.wmono psegsS m m' -> mem_inv psegsS m' ->
                rw_cells psegsS m' p (GzStateP.gz_cells (GzReadM.gz_skip_have_m g) pa ma ia oa nx' st0 jk hw ef rs fn ni no ao
                                        pad1 pad2 zr1 zr2) ->
                LIZ (GzReadM.gz_skip_have_m g) d st m' LBL fc).
      { intros m' nx' MU WM MI' Hc'.
        apply (li_store g _ d st m m' LBL fc HI MU WM MI'
                 (SKHREP m m' _ p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao nx' pad1 pad2 zr1 zr2 BIS Hc Lp1 Lp2 Lp3 Lp4
                    RG RST BF APT RH ltac:(lia) SK0 MU WM Hc')
                 (GzReadLoopDS.lpd_skip_have_blks g) (GzReadLoopDS.lpd_skip_have_self g)
                 (GzReadSkipW.INVW_skip_have g INV ltac:(lia)) CP0 eq_refl eq_refl); [| reflexivity | reflexivity | reflexivity].
        cbn [length Z.of_nat] in SUM. unfold GzBoundS.GZ_BND, GzBoundS.GZ_STEP in SUM.
        rewrite skip_have_ps by (clear - SUM RHv RPs SK0 LEN; lia). lia. }
      apply im_walk.
      eapply (gzgets_siteP_walk.gzw5_have _ p m FR fc g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2);
        [exact MEMI | exact P0 | exact P1 | exact Hc | exact Lp1 | exact Lp2 | exact Lp3 | exact Lp4 | exact MR | lia | lia | |];
        intros SKE m' nx' a1' a2' a3' a4' MU WM MI' Hc'; apply evt_done;
        pose proof (LIH m' nx' MU WM MI' Hc') as LI2.
      +  
        apply (gzgets_siteP_loop.zliftS_congr _ (LTm len f (GzReadM.gz_skip_have_m g))).
        { unfold SKm, skl. cbn [GzReadM.gz_skip_loop]. cbv zeta. rewrite HB1.
          replace (gz_skip (GzReadM.gz_skip_have_m g) =? 0) with true by (symmetry; apply Z.eqb_eq; exact SKE). reflexivity. }
        eapply gzs_tail120; [exact LI2 | rewrite GzReadSkipW.psiL_skip_have; clear - BUD; lia].
      +  
        apply (gzgets_siteP_loop.zliftS_congr _ (SKm len f k (GzReadM.gz_skip_have_m g))).
        { unfold SKm, skl. cbn [GzReadM.gz_skip_loop]. cbv zeta. rewrite HB1.
          replace (gz_skip (GzReadM.gz_skip_have_m g) =? 0) with false by (symmetry; apply Z.eqb_neq; exact SKE). reflexivity. }
        pose proof (li_rng _ d st m' LBL fc LI2) as (_ & RSk2 & _).
        apply (IH2 H0 SKE d st m' LBL fc FR y1 x5 x6 x7 a1' a2' a3' a4' y15 y16 y17 y20 y21 y22 y23 y24 y25 y26 y28 y29 y30 y31 l
                 EG LI2); [rewrite GzReadSkipW.psiL_skip_have; clear - BUD; lia | clear - SKE RSk2; lia].
  Qed.

   
  Lemma gzs_98 : forall g d st m LBL fc (FR : bvmap 5 word)
      (y1 x5 x6 x7 a0 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y28 y29 y30 y31 : word),
    LIZ g d st m LBL fc -> d_alloc_n d + 8 <= TMAX -> EA g -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
    implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (K1m len f sf g) d) st POST
      (MS (mkR y1 (wz SP) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz S_SC_IO) (wz len) a0 y11 y12 y13 y14 y15 y16 y17
               (wz p) y19 y20 y21 y22 y23 y24 y25 y26 x27 y28 y29 y30 y31)
          FR (wz gzgets_siteP_walk.S_GG_98) fc None m (seg_rom psegsS)).
  Proof using GZF GZFD GZE GZED STMINV LOCK SKHREP EOFREP FPS AOK LEN PR FU TMR DFE DER AG_fetch AG_state AG_err
    EX_SOME EX_NULL LOOPH MSGPRE SKIPNX.
    intros g d st m LBL fc FR y1 x5 x6 x7 a0 y11 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y28 y29 y30 y31
      HI BUD HEA HSF.
    pose proof (li_rng g d st m LBL fc HI) as (RHv & RSk & _ & _ & _ & _ & _ & _ & P0 & P1).
    pose proof HI as (MI & _ & _ & _ & _ & _ & REP & _ & _ & INV & CP0 & _ & _ & F2S & _).
    pose proof MI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & _).
    destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & _ & Hc & Lp1 & Lp2 & Lp3 & Lp4 & _).
    pose proof (GzReadSkipW.psiL_range g) as PRg.
    apply im_walk.
    destruct (Z.eq_dec (gz_skip g) 0) as [S0|S0].
    - eapply (gzgets_siteP_walk.gzw4_none _ p m FR fc g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2);
        [exact MEMI | exact P0 | exact P1 | exact Hc | exact Lp1 | exact Lp2 | exact Lp3 | exact Lp4 | exact S0 |].
      intros a0'. apply evt_done.
      apply (gzgets_siteP_loop.zliftS_congr _ (LTm len f g)).
      { unfold K1m, RESTm. rewrite S0. reflexivity. }
      eapply gzs_tail120; [exact HI | clear - BUD PRg; lia].
    - eapply (gzgets_siteP_walk.gzw4_skip _ p m FR fc g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2);
        [exact MEMI | exact P0 | exact P1 | exact Hc | exact Lp1 | exact Lp2 | exact Lp3 | exact Lp4 | lia |].
      apply evt_done.
      apply (gzgets_siteP_loop.zliftS_congr _ (SKm len f sf g)).
      { unfold K1m, SKm. replace (negb (gz_skip g =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact S0).
        reflexivity. }
      destruct INV as [RHE RDW].
      apply (gzs_skip sf g (ZHooksS.gs0 d)
               (SKIPNX sf g (ZHooksS.gs0 d) RHE RDW (proj1 (proj2 F2S)) CP0 HEA (proj1 F2S) FU HSF)
               d st m LBL fc FR y1 x5 x6 x7 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y24 y25 y26 y28 y29 y30 y31 []);
        [symmetry; apply gs_app_nil | exact HI | clear - BUD PRg; lia | clear - S0 RSk; lia].
  Qed.

   
  Lemma gzs_prefix : forall g d st m LBL fc (FR : bvmap 5 word)
      (y1 x5 x6 x7 a0 a1 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y28 y29 y30 y31 : word),
    LIZ g d st m LBL fc -> d_alloc_n d + 8 <= TMAX -> EA g -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
    (gz_err g = 0 \/ gz_err g = -5 \/ gz_again g <> 0 \/ gz_have g <> 0) ->
    implM psegsS
      (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
         (fun hk => GzGetsM.gzgets_m StrError.strerror_m (@GzErrorS.gz_error_h)
                      (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f)
                      hk sf f len g) d) st POST
      (MS (mkR y1 (wz SP) (wz (ac_gp F)) (wz RATP) x5 x6 x7 (wz S_SC_IO) (wz len) a0 a1 y12 y13 y14 y15 y16 y17
               (wz p) y19 y20 y21 y22 y23 y24 y25 y26 x27 y28 y29 y30 y31)
          FR (wz gzgets_siteP_walk.S_GG_80) fc None m (seg_rom psegsS)).
  Proof using GZF GZFD GZE GZED STMINV LOCK SKHREP EOFREP FPS AOK LEN PR FU TMR DFE DER AG_fetch AG_state AG_err
    EX_SOME EX_NULL LOOPH MSGPRE SKIPNX EA_ERR.
    intros g d st m LBL fc FR y1 x5 x6 x7 a0 a1 y12 y13 y14 y15 y16 y17 y19 y20 y21 y22 y23 y24 y25 y26 y28 y29 y30 y31
      HI BUD HEA HSF GO.
    pose proof (li_rng g d st m LBL fc HI) as (_ & _ & _ & _ & _ & _ & RAg & _ & P0 & P1).
    pose proof HI as (MI & LBR & NDB & IDS & FRC & LOC & REP & INH & MR & INV & CP0 & LOW & SUM & F2S & IO & M0K & ACCB & FC & WQ0 & SZ0 & AGH).
    pose proof INV as [[RH MO] [WB [WQ UI]]].
    pose proof MI as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI & _).
    pose proof REP as REP0.
    destruct REP0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & _ & Hc & Lp1 & Lp2 & Lp3 & Lp4 & _).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (SP16 : SP mod 16 = 0) by (unfold S_DS_FRAME; lia).
    assert (SPH : SP <= GzArmCallP.gzarm_sp F) by (unfold GzArmCallP.gzarm_sp; lia).
     
    assert (GB : negb (gz_err g =? ZIface.Z_OK) && negb (gz_err g =? ZIface.Z_BUF_ERROR) && (gz_again g =? 0) && (gz_have g =? 0)
                 = false).
    { destruct GO as [E|[E|[E|E]]].
      - rewrite E. reflexivity.
      - rewrite E. cbn [negb andb]. rewrite andb_false_r. reflexivity.
      - replace (gz_again g =? 0) with false by (symmetry; apply Z.eqb_neq; exact E). rewrite !andb_false_r. reflexivity.
      - replace (gz_have g =? 0) with false by (symmetry; apply Z.eqb_neq; exact E). rewrite andb_false_r. reflexivity. }
    assert (GM : forall hk gh, GzGetsM.gzgets_m StrError.strerror_m (@GzErrorS.gz_error_h)
                      (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f) hk sf f len g gh
                 = ZIface.sbind (if negb (gz_again g =? 0) then GzErrorS.gz_error_h hk g ZIface.Z_OK None else ZIface.sret g)
                     (fun g1 => K1m len f sf g1 hk) gh).
    { intros hk gh. unfold GzGetsM.gzgets_m.
      replace (len <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
      replace (gz_mode g =? GZ_READ) with true by (rewrite MR; symmetry; apply Z.eqb_refl).
      cbn [negb]. rewrite GB. reflexivity. }
    apply im_walk.
    destruct (Z.eq_dec (gz_again g) 0) as [A0|A0].
    -  
      eapply (gzgets_siteP_walk.gzw3_none _ p m FR fc g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2);
        [exact MEMI | exact P0 | exact P1 | exact Hc | exact Lp1 | exact Lp2 | exact Lp3 | exact Lp4 | exact A0 |].
      intros a0'. apply evt_done.
      apply (gzgets_siteP_loop.zliftS_congr _ (K1m len f sf g)).
      { rewrite GM. rewrite A0. reflexivity. }
      eapply gzs_98; [exact HI | exact BUD | exact HEA | exact HSF].
    -  
      eapply (gzgets_siteP_walk.gzw3_err _ p m FR fc g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2);
        [exact MEMI | exact P0 | exact P1 | exact Hc | exact Lp1 | exact Lp2 | exact Lp3 | exact Lp4 | exact RAg | exact A0 |].
      apply evt_done.
      apply (gzgets_siteP_loop.zliftS_congr _
               (fun hk => ZIface.sbind (gzgets_siteP_kit2.err_m g ZIface.Z_OK None hk) (fun a => K1m len f sf a hk))).
      { rewrite GM. replace (negb (gz_again g =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact A0).
        reflexivity. }
      pose proof (GzErrorRun.gz_error_none_runL ZHooksD.G0 g ZIface.Z_OK (gz_blks g) MO (Permutation_refl _)) as RUNE.
      unfold gzgets_siteP_walk.S_GG_ERR.
      eapply (gzs_error_callG F d st m c LA LBL SP p g ZIface.Z_OK None (K1m len f sf) (fun _ => 0) 1 0 _ 20 20
                (fun a => gz_blks a) (fun _ => TT) POST);
        [exact AOK | exact MI | exact LBR | exact NDB | exact IDS | first [solve [clear - BUD TMR; lia] | lia]
        | first [solve [clear; unfold GzOpenS.GZERROR_TICKS; lia] | (unfold GzOpenS.GZERROR_TICKS; lia)]
        | first [solve [intros; clear; cbv beta; lia] | (intros; lia)]
        | exact DER | exact SPH | exact SP16 | vm_compute; reflexivity | exact FC | exact LOC | first [solve [clear - PR; pose proof (@ATOP_hi rc); lia] | lia] | vm_compute; reflexivity
        | left; reflexivity | vm_compute; reflexivity | exact REP | exact INH
        | exact (conj RH (conj WQ (conj UI (conj WB CP0)))) | exact F2S
        | exact (GzRunFacts.gz_runLd_of_runL _ _ _ _ _ _ RUNE) | | | | ].
      + intros a kept (P & _) b Hb. exact (Permutation_in _ P Hb).
      + intros a kept (_ & ->).
        exact (run_K1 len f sf _ ltac:(lia) (GzReadReadW.rdl_INVW_error g ZIface.Z_OK None None INV ltac:(left; reflexivity))).
      + intros a. apply lfr_K1.
      + intros g' d' st' m' LBL' fc' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' EP _ (kept & _ & Eg') GP.
        pose proof (li_err g d st m LBL fc _ _ _ g' d' st' m' LBL' fc' HI EP GP) as LI1.
        pose proof EP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & ALB & _). cbv beta in ALB.
        subst g'. rewrite rpc_98.
        apply (gzs_98 _ d' st' m' LBL' fc' F' _ t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' _ y20 y21 y22 y23 y24 y25 y26
                 t3' t4' t5' t6' LI1); [clear - ALB BUD; lia | exact (EA_ERR g HEA) | exact HSF].
  Qed.
End Prefix.
