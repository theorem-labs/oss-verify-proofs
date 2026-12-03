(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LocPin0SA LocPin0InstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipRuntimePinA GzipPrintShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PinnedSequenceA.


From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP TrampSysStmt ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AFpZone AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzStateA GzStateKeepA GzDpostSeqA GzCloseCalleeSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ZliftSKitA ZliftSKitF.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAS := DASImg.psegsAS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation HK0 := (ZHooksS.hooksS ZHooksD.G0).

 
 
 
Definition gz_oldkeepA (d d' : DSA) : Prop :=
  forall (x : N) (e : aptrA * Z), Z.of_N x < DState.d_alloc_n d ->
    ZHooksD.blk_lookup x (DState.d_blocks d') = Some e -> ZHooksD.blk_lookup x (DState.d_blocks d) = Some e.

Lemma gz_oldkeepA_refl : forall d, gz_oldkeepA d d.
Proof. intros d x e _ H. exact H. Qed.

Lemma gz_oldkeepA_trans : forall d d1 d2, DState.d_alloc_n d <= DState.d_alloc_n d1 ->
  gz_oldkeepA d d1 -> gz_oldkeepA d1 d2 -> gz_oldkeepA d d2.
Proof. intros d d1 d2 HA H1 H2 x e Hx He. apply H1; [exact Hx|]. apply H2; [lia | exact He]. Qed.

 
 
 
Section GzCloseKitLiftA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  #[local] Abbreviation zl := (@ZHooksS.zliftS PStateA aptrA (ModelA.amallocD RESV) ModelA.afreeD).

  

  Lemma gzk_seqA : forall {A B} RNG (m1 : GH -> ZIface.SM ZHooksS.zgS A) (m2 : A -> GH -> ZIface.SM ZHooksS.zgS B)
      (d : DSA) (a1 : A) (t1 : Z) (s1 : SysState.sysS) (e1 : Z) (l1 : list ZHooksD.zev)
      (a2 : B) (t2 : Z) (s2 : SysState.sysS) (e2 : Z) (l2 : list ZHooksD.zev) (st : PStateA)
      (Q : B * DSA -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    m1 HK0 (ZHooksS.gs0 d) = Prog.MRet (a1, ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l1) ->
    (forall l, m2 a1 HK0 (ZHooksS.mkGS t1 (DState.d_sched32 d) (DState.d_cfg d) s1 e1 l)
               = Prog.MRet (a2, ZHooksS.mkGS t2 (DState.d_sched32 d) (DState.d_cfg d) s2 e2 (l2 ++ l))) ->
    ImplA.implMDA RNG (zl ZHooksD.G0 m1 d) st
      (fun r s' RNG' ms' => ImplA.implMDA RNG' (zl ZHooksD.G0 (m2 (fst r)) (snd r)) s' Q ms') ms ->
    ImplA.implMDA RNG (zl ZHooksD.G0 (fun hk => ZIface.sbind (m1 hk) (fun a => m2 a hk)) d) st Q ms.
  Proof.
    intros A B RNG m1 m2 d a1 t1 s1 e1 l1 a2 t2 s2 e2 l2 st Q ms H1 H2 H3.
    apply (@ZliftSKitA.zliftS_seqA aptrA (ModelA.amallocD RESV) ModelA.afreeD RNG A B ZHooksD.G0 m1 m2 d
             a1 t1 s1 e1 l1 a2 t2 s2 e2 l2 st
             (fun r s' RNG' ms' => ImplA.implMDA RNG' (zl ZHooksD.G0 (m2 (fst r)) (snd r)) s' Q ms')
             Q ms H1 H2 H3).
    intros d1 s1' RNG1 ms1 H. exact H.
  Qed.

   
  Lemma gzk_run_eqA : forall {A} RNG (m m' : GH -> ZIface.SM ZHooksS.zgS A) (d : DSA) (st : PStateA)
      (Q : A * DSA -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    m HK0 (ZHooksS.gs0 d) = m' HK0 (ZHooksS.gs0 d) ->
    ImplA.implMDA RNG (zl ZHooksD.G0 m' d) st Q ms ->
    ImplA.implMDA RNG (zl ZHooksD.G0 m d) st Q ms.
  Proof.
    intros A RNG m m' d st Q ms E H.
    rewrite ZliftSKitA.implMDA_is_implMF in *. unfold ZHooksS.zliftS in *.
    apply ZliftSKitF.implMF_get_l. apply ZliftSKitF.implMF_get_r in H. cbv beta in *. rewrite E. exact H.
  Qed.

  

  Lemma gzk_lift_ghostA : forall {A} RNG (m : GH -> ZIface.SM ZHooksS.zgS A) (d : DSA) (a : A) (g : ZHooksS.zgS)
      (st : PStateA) (Q : A * DSA -> PStateA -> footprint -> machine_state -> Prop) (ms : machine_state),
    m HK0 (ZHooksS.gs0 d) = Prog.MRet (a, g) -> ZHooksS.gs_log g = [] ->
    ExecF.evtF psegsAS RNG (Q (a, ZliftSKitP.zexit g d) st RNG) ms ->
    ImplA.implMDA RNG (zl ZHooksD.G0 m d) st Q ms.
  Proof.
    intros A RNG m d a g st Q ms HR HL HE.
    apply (proj2 (@ZliftSKitA.zliftS_unfoldA aptrA (ModelA.amallocD RESV) ModelA.afreeD RNG A ZHooksD.G0 m d a g st Q
                    ms HR)).
    rewrite HL. cbn [rev ZHooksD.replayD].
    rewrite ZliftSKitA.implMDA_is_implMF.
    apply ZliftSKitF.implMF_modify_l. exact HE.
  Qed.
End GzCloseKitLiftA.

 


 
Section GzCloseKitCallA.
  Context {rc : runConstT}.
  Variable AI : AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPS := (AMalloc_iface.AHEAP AI).
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_fpA : Z -> Prop.
  #[local] Abbreviation sys_preA := (TrampSysStmt.sys_pre psegsAS AddrAS.d_fabsent).
  #[local] Abbreviation errno_preA := (TrampSysStmt.errno_pre psegsAS AddrAS.d_fabsent).
  #[local] Abbreviation sys_cellsA := (TrampSysStmt.sys_cells psegsAS AddrAS.d_fabsent).
  #[local] Abbreviation errno_addrA := (fun tp : word => errno_addr tp).
  #[local] Abbreviation RATPA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ATP.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
  Variable LOCPS : Z.
  Variable aclientS : list ablock -> Z -> Z -> Prop.

  #[local] Abbreviation call_preA :=
    (@GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS sched_rep rauxv_okA
       sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Abbreviation call_postA :=
    (@GzCallA.gz_call_postA rc psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
       errno_addrA sys_fpA rt_cellsS glob_shzS).
  #[local] Abbreviation lpinA := (GzipRuntimePinA.pin psegsAS LOCPS).
  #[local] Abbreviation lfpA := (GzipRuntimePinA.region LOCPS).

   
  Hypothesis HPF : @GzCallA.GZA_PRE_FRAME rc psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Lemma gzk_sys_preA : GzCallA.GZA_SYS_PRE psegsAS sys_preA sys_cellsA.
  Proof. unfold GzCallA.GZA_SYS_PRE. intros D m s sp tp lo (H1 & H2 & H3 & _). exact (conj H1 (conj H2 H3)). Qed.
  Lemma gzk_errno_cellA : GzCallA.GZA_ERRNO_CELL psegsAS errno_preA errno_addrA.
  Proof. unfold GzCallA.GZA_ERRNO_CELL. intros D m sp tp errv (H1 & _). exact H1. Qed.
  Hypothesis L3 : @GzCallA.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis W_AHEAP : @GzCallA.GZA_AHEAP_WR rc psegsAS AHEAPS.
  Hypothesis W_RAUXV : @GzCallA.GZA_RAUXV_WR rc psegsAS AHEAPS rauxv_okA.
  Hypothesis W_SCHED : @GzCallA.GZA_SCHED_WR rc psegsAS AHEAPS sched_rep.
  Hypothesis W_SYS : @GzCallA.GZA_SYS_WR rc psegsAS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : @GzCallA.GZA_ERRNO_WR rc psegsAS AHEAPS errno_addrA RATPA.
  Hypothesis W_RT : @GzCallA.GZA_RT_WR rc psegsAS AHEAPS rt_cellsS.
  Hypothesis W_GLOB : @GzCallA.GZA_GLOB_WR rc psegsAS AHEAPS glob_shzS.
  Hypothesis W_STKSH : @GzCallA.GZA_STKSH_WR rc psegsAS AHEAPS.
  Hypothesis W_APRES : @GzCallA.GZA_APRES_WR rc psegsAS apresS.
  Hypothesis W_LOCALE : @GzCallA.GZA_LOCALE_WR rc psegsAS AHEAPS RATPA.
  Hypothesis P_SYS : GzCallA.GZA_SYS_PUSH psegsAS sys_preA.
  Hypothesis P_ERRNO : GzCallA.GZA_ERRNO_PUSH errno_preA.
  Hypothesis N_SYS : GzCallA.GZA_SYS_NEXT psegsAS sys_preA sys_cellsA.
  Hypothesis N_ERRNO : GzCallA.GZA_ERRNO_NEXT psegsAS errno_preA errno_addrA.
  Hypothesis P_APRES : GzipRuntimePinA.call_law psegsAS apresS RATPA LOCPS.
  Hypothesis P_XSYS : GzipRuntimePinA.controls_law sched_fp errno_addrA sys_fpA RATPA LOCPS.
  Hypothesis Z_ERRNO : @GzCallA.GZA_ERRNO_ZAPART rc errno_addrA RATPA.
  Hypothesis A_TRANS : GzCallA.GZA_APRES_TRANS apresS.
  Hypothesis A_MONO : GzCallA.GZA_APRES_MONO apresS.
  Hypothesis A_LIST : GzCallA.GZA_APRES_LIST apresS.
  Hypothesis A_SHIFT : @GzCallA.GZA_APRES_SHIFT rc apresS.
  Hypothesis C_APRES : GzCallA.GZA_APRES_CLIENT psegsAS apresS aclientS.
  Hypothesis C_ABOVE : GzCallA.GZA_ACLIENT_ABOVE aclientS.
  Hypothesis C_STKSH : GzCallA.GZA_ACLIENT_STKSH aclientS.
  Hypothesis X_STKSH : @GzCallA.GZA_XSYS_OFF_STKSH rc sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis X_BELOW : @GzCallA.GZA_XSYS_BELOW rc sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis C_HEAP : GzCallA.GZA_ACLIENT_HEAP aclientS.
  Hypothesis A_OFFX : GzCallA.GZA_AHEAP_OFF_XSYS AHEAPS sched_fp errno_addrA sys_fpA RATPA.

   
  Lemma gzk_img_okA : AddrAS.img_lo <= AddrAS.img_hi /\ AddrAS.img_hi <= ABase.AIMG_HI.
  Proof. split; vm_compute; discriminate. Qed.

   
  Lemma gzk_stk_keepA : forall (m m' : mem) (l h : Z),
    stk psegsAS m l h ->
    (forall a, l <= a < h -> m' (Mem.wa a) = m (Mem.wa a)
                             /\ (wview psegsAS m (Mem.wa a) <> None -> wview psegsAS m' (Mem.wa a) <> None)) ->
    stk psegsAS m' l h.
  Proof.
    intros m m' l h (S0 & S1 & S2) K. split; [exact S0|]. split; [exact S1|].
    intros a Ha. destruct (S2 a Ha) as [Wa (b & Hb)]. destruct (K a Ha) as [E WK].
    split; [exact (WK Wa)|]. exists b. unfold mrd in *. rewrite E. exact Hb.
  Qed.

   
  Lemma gzk_usk : forall sp : word, 32 <= bv_unsigned sp ->
    bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32)) = bv_unsigned sp - 32.
  Proof.
    intros sp H. pose proof (bv_unsigned_in_range _ sp) as R. unfold bv_modulus in R.
    change (Z_to_bv 64 (bv_unsigned sp - 32)) with (Mem.wa (bv_unsigned sp - 32)). apply wa_unsigned. lia.
  Qed.

   
   
   
   
  Lemma gzk_frame_postA : forall (D T : Z) (L : alayout) (RNG : footprint) (m m1 : mem) (st : PStateA) (d : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (ra sp tp : word) (fc : bv 32) (lo B : Z) (X : Z -> Prop)
      (W : list (Z * Z)),
    call_preA D T L RNG m st d LB LBL FK ra sp tp fc lo B -> 32 <= D ->
    Frame.munch W m m1 -> Frame.wmono psegsAS m m1 ->
    GzDpostSeqA.gz_wfx_okA (GzCallA.gz_blocksA LB LBL FK) (bv_unsigned sp - 32) (bv_unsigned sp) X W ->
    mem_inv psegsAS m1 -> stk psegsAS m1 lo (bv_unsigned sp) ->
    call_postA D sp tp L RNG LB LBL FK X lo m st d m1 LBL fc B RNG.
  Proof using L3 W_AHEAP W_APRES W_RAUXV W_SCHED W_RT W_GLOB W_STKSH W_SYS W_ERRNO.
    intros D T L RNG m m1 st d LB LBL FK ra sp tp fc lo B X W Hpre HD MU WM OK MI ST.
    pose proof Hpre as Hp0. destruct Hp0 as [(_ & _ & _ & _ & _ & P6 & _) _].
    destruct (gzk_sys_preA _ _ _ _ _ _ P6) as (_ & _ & LD).
    exact (@GzDpostSeqA.gz_call_post_wrA rc psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS apresS sched_rep sched_fp
             rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS
             W_AHEAP L3 W_APRES W_RAUXV W_SCHED W_RT W_GLOB W_STKSH gzk_sys_preA gzk_errno_cellA W_SYS W_ERRNO
             D T L RNG m m1 st d LB LBL FK ra sp tp fc lo B (bv_unsigned sp - 32) X W Hpre ltac:(lia) MU WM OK MI ST).
  Qed.

   
  Lemma gzk_first_preA : forall (D T Dk Tk : Z) (L : alayout) (RNG : footprint) (m m1 : mem) (st : PStateA) (d : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (ra rak sp tp : word) (fc : bv 32) (lo B : Z) (W : list (Z * Z)),
    call_preA D T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    0 < Dk -> Dk + 32 <= D -> Tk <= T -> bv_unsigned rak mod 2 = 0 ->
    Frame.munch W m m1 -> Frame.wmono psegsAS m m1 ->
    GzDpostSeqA.gz_wfx_okA (GzCallA.gz_blocksA LB LBL FK) (bv_unsigned sp - 32) (bv_unsigned sp) (fun _ => False) W ->
    mem_inv psegsAS m1 -> stk psegsAS m1 lo (bv_unsigned sp) ->
    call_preA Dk Tk L RNG m1 st d LB LBL FK rak (Z_to_bv 64 (bv_unsigned sp - 32)) tp fc lo B.
  Proof using W_AHEAP W_RAUXV W_SCHED W_RT W_GLOB W_STKSH W_LOCALE W_SYS W_ERRNO N_SYS N_ERRNO P_SYS P_ERRNO.
    intros D T Dk Tk L RNG m m1 st d LB LBL FK ra rak sp tp fc lo B W Hpre HD0 HD HT HRA MU WM OK MI ST.
    pose proof Hpre as Hp0. destruct Hp0 as [(_ & _ & _ & _ & _ & P6 & _) _].
    destruct (gzk_sys_preA _ _ _ _ _ _ P6) as (_ & _ & LD).
    assert (M16 : (bv_unsigned sp - (bv_unsigned sp - 32)) mod 16 = 0)
      by (replace (bv_unsigned sp - (bv_unsigned sp - 32)) with 32 by lia; reflexivity).
    exact (@GzDpostSeqA.gz_call_pre_push_wA rc psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS sched_rep rauxv_okA
             sys_preA errno_preA sys_cellsA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS
             W_AHEAP W_RAUXV W_SCHED W_RT W_GLOB W_STKSH W_LOCALE gzk_sys_preA gzk_errno_cellA W_SYS W_ERRNO N_SYS N_ERRNO P_SYS P_ERRNO
             D T Dk Tk L RNG m m1 st d LB LBL FK ra rak sp tp fc (bv_unsigned sp - 32) lo B (fun _ => False) W
             Hpre HD0 ltac:(lia) ltac:(lia) ltac:(lia) M16 HT HRA MU WM OK MI ST).
  Qed.

   
   
   
   
  Lemma gzk_resumeA : forall (D T Tk : Z) (L : alayout) (RNG RNG' : footprint) (m : mem) (st : PStateA) (d : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (ra sp tp : word) (fc : bv 32) (lo B : Z) (X : Z -> Prop)
      (st' : PStateA) (d' : DSA) (m' : mem) (LBL' : list ablk3) (fc' : bv 32),
    call_preA D T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    lpinA m tp ->
    call_postA D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG' ->
    (forall a, lfpA tp a -> ~ X a) -> 0 < D ->
    DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d' -> DState.d_alloc_n d' + Tk < 2 ^ 31 ->
    call_preA D Tk L RNG' m' st' d' LB LBL' FK ra sp tp fc' lo B /\ lpinA m' tp.
  Proof using N_SYS N_ERRNO P_APRES P_XSYS Z_ERRNO.
    intros D T Tk L RNG RNG' m st d LB LBL FK ra sp tp fc lo B X st' d' m' LBL' fc'
      Hpre PIN Hpost HX HD0 HS32 HCFG HAN HANT.
    pose proof Hpre as Hp0. destruct Hp0 as [_ (_ & _ & X3 & _)].
    destruct gzk_img_okA as [I0 I1].
    exact (@PinnedSequenceA.gz_call_pre_nextA rc psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS apresS sched_rep sched_fp
             rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
             aresv_okS LOCPS gzk_sys_preA N_SYS N_ERRNO P_APRES P_XSYS Z_ERRNO I0 I1
             D T D Tk L RNG RNG' m st d LB LBL FK ra ra sp tp fc lo B X st' d' m' LBL' fc'
             Hpre PIN Hpost HX ltac:(lia) X3 HS32 HCFG HAN HANT).
  Qed.
  

  Lemma gzk_next_preA : forall (D T Dk Tk : Z) (L : alayout) (RNG RNG' : footprint) (m : mem) (st : PStateA) (d : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (ra rak sp tp : word) (fc : bv 32) (lo B : Z) (X : Z -> Prop)
      (st' : PStateA) (d' : DSA) (m' : mem) (LBL' : list ablk3) (fc' : bv 32),
    call_preA D T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    lpinA m tp ->
    call_postA D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG' ->
    (forall a, lfpA tp a -> ~ X a) ->
    0 < Dk -> Dk + 32 <= D -> bv_unsigned rak mod 2 = 0 ->
    DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n d' -> DState.d_alloc_n d' + Tk < 2 ^ 31 ->
    call_preA Dk Tk L RNG' m' st' d' LB LBL' FK rak (Z_to_bv 64 (bv_unsigned sp - 32)) tp fc' lo B
    /\ lpinA m' tp.
  Proof using HPF N_SYS N_ERRNO P_APRES P_XSYS Z_ERRNO P_SYS P_ERRNO.
    intros D T Dk Tk L RNG RNG' m st d LB LBL FK ra rak sp tp fc lo B X st' d' m' LBL' fc'
      Hpre PIN Hpost HX HD0 HD HRA HS32 HCFG HAN HANT.
    pose proof Hpre as Hp0. destruct Hp0 as [_ (_ & _ & X3 & _)].
    destruct gzk_img_okA as [I0 I1].
    destruct (@PinnedSequenceA.gz_call_pre_nextA rc psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS apresS sched_rep sched_fp
                rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
                aresv_okS LOCPS gzk_sys_preA N_SYS N_ERRNO P_APRES P_XSYS Z_ERRNO I0 I1
                D T D Tk L RNG RNG' m st d LB LBL FK ra ra sp tp fc lo B X st' d' m' LBL' fc'
                Hpre PIN Hpost HX ltac:(lia) X3 HS32 HCFG HAN HANT) as [Hpre' PIN'].
    split; [| exact PIN'].
    pose proof Hpre' as Hp1. destruct Hp1 as [(_ & _ & _ & _ & _ & P6 & _ & _ & _ & MI & _) _].
    destruct (gzk_sys_preA _ _ _ _ _ _ P6) as (_ & ST & LD).
    assert (M16 : (bv_unsigned sp - (bv_unsigned sp - 32)) mod 16 = 0)
      by (replace (bv_unsigned sp - (bv_unsigned sp - 32)) with 32 by lia; reflexivity).
    assert (CHG : GzCallA.gz_stk_chgA psegsAS (bv_unsigned sp - 32) (bv_unsigned sp) m' m')
      by (split; [apply Frame.wmono_refl | intros x _; reflexivity]).
    assert (STq : stk psegsAS m' lo (bv_unsigned sp - 32)).
    { destruct ST as (S0 & S1 & S2). split; [exact S0|]. split; [lia|]. intros a Ha. apply S2. lia. }
    exact (@GzDpostSeqA.gz_call_pre_pushA rc psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS sched_rep rauxv_okA
             sys_preA errno_preA sys_cellsA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS
             HPF gzk_sys_preA P_SYS P_ERRNO
             D Tk Dk Tk L RNG' m' m' st' d' LB LBL' FK ra rak sp tp fc' (bv_unsigned sp - 32) lo B
             Hpre' HD0 ltac:(lia) ltac:(lia) ltac:(lia) M16 ltac:(lia) HRA CHG MI STq).
  Qed.

   
   
   
  Lemma gzk_callee_postA : forall (D T Dk : Z) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (ra sp tp : word) (fc : bv 32) (lo B : Z) (Xk X : Z -> Prop)
      (st' : PStateA) (d' : DSA) (m' : mem) (LBL' : list ablk3) (fc' : bv 32) (RNG' : footprint),
    call_preA D T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    0 < Dk -> Dk mod 8 = 0 -> Dk + 32 <= D ->
    call_postA Dk (Z_to_bv 64 (bv_unsigned sp - 32)) tp L RNG LB LBL FK Xk lo m st' d' m' LBL' fc' B RNG' ->
    (forall a, Xk a -> X a) ->
    (forall a, bv_unsigned sp - 32 <= a < bv_unsigned sp -> ~ Xk a) ->
    (forall a, bv_unsigned sp - D <= a < bv_unsigned sp -> ~ Xk (shadow_of a)) ->
    call_postA D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG'.
  Proof using L3 W_AHEAP W_APRES W_RAUXV W_SCHED W_RT W_GLOB W_STKSH W_SYS W_ERRNO A_TRANS A_SHIFT C_APRES C_ABOVE
              C_STKSH X_STKSH X_BELOW.
    intros D T Dk L RNG m st d LB LBL FK ra sp tp fc lo B Xk X st' d' m' LBL' fc' RNG'
      Hpre HD0 HD8 HD Hpost HXX HXF HXS.
    pose proof Hpre as Hp0.
    destruct Hp0 as [(_ & _ & _ & _ & P5 & P6 & _ & _ & P9 & _ & _ & _ & P13 & P14 & _) (X1 & X2 & _ & _ & X5 & _)].
    destruct (gzk_sys_preA _ _ _ _ _ _ P6) as (_ & ST & LD).
    unfold GzCallA.GZA_PAGE in P9.
    pose proof (@ATOP_lo rc) as ALO.
    assert (USK : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32)) = bv_unsigned sp - 32) by (apply gzk_usk; lia).
    set (sk := Z_to_bv 64 (bv_unsigned sp - 32)) in *.
    pose proof Hpost as Hq. destruct Hq as ((_ & MI2 & _) & _).
     
    assert (SK : GzDpostSeqA.shok psegsAS m (bv_unsigned sp - D) D) by exact (conj P13 P14).
    assert (M8 : (bv_unsigned sk - Dk) mod 8 = 0) by (rewrite USK; Z.div_mod_to_equations; lia).
    assert (K8 : bv_unsigned sk mod 8 = 0) by (rewrite USK; Z.div_mod_to_equations; lia).
    assert (SHK : Dk < D - 32 -> GzDpostSeqA.shok psegsAS m (bv_unsigned sk - (D - 32)) (D - 32 - Dk)).
    { intros HLT.
      apply (GzDpostSeqA.shok_castA psegsAS m (bv_unsigned sp - D) (D - 32 - Dk)); [lia | reflexivity |].
      exact (GzDpostSeqA.shok_sub psegsAS m (bv_unsigned sp - D) D (bv_unsigned sp - D) (D - 32 - Dk) SK
               ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)). }
    pose proof (@GzDpostSeqA.gz_call_post_depthA rc psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                  errno_addrA sys_fpA RATPA rt_cellsS glob_shzS aclientS C_APRES C_STKSH X_STKSH
                  (D - 32) Dk sk tp L RNG RNG' LB LBL LBL' FK Xk lo B m m' st' d' fc'
                  HD0 ltac:(lia) M8 ltac:(lia) ltac:(lia) X1 SHK Hpost (fun a Ha => HXS a ltac:(lia))) as Hpost2.
     
    assert (STF : stk psegsAS m' (bv_unsigned sk) (bv_unsigned sp)).
    { rewrite USK. apply (gzk_stk_keepA m m').
      - destruct ST as (S0 & S1 & S2). split; [lia|]. split; [lia|]. intros a Ha. apply S2. lia.
      - intros a Ha.
        apply (@GzDpostSeqA.gz_call_post_stk_sameA rc psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
                 errno_addrA sys_fpA rt_cellsS glob_shzS aclientS C_APRES C_ABOVE
                 Dk sk tp L RNG RNG' LB LBL LBL' FK Xk lo B m m' st' d' fc' a Hpost ltac:(lia) ltac:(lia)
                 (HXF a Ha)).
        intros HXa. rewrite X1 in HXa. pose proof (X_BELOW a HXa). lia. }
    exact (@GzDpostSeqA.gz_call_post_seq_wfA rc psegsAS AddrAS.img_lo AddrAS.img_hi AHEAPS apresS sched_rep sched_fp
             rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
             aresv_okS aclientS
             W_AHEAP L3 W_APRES W_RAUXV W_SCHED W_RT W_GLOB W_STKSH gzk_sys_preA W_SYS W_ERRNO A_TRANS A_SHIFT C_APRES C_STKSH
             X_STKSH
             D (D - 32) T L RNG m st d LB LBL FK ra sp sk tp fc fc' lo B m m' m' Xk X st' d' LBL' RNG' [] []
             Hpre ltac:(lia) ltac:(lia) ltac:(lia) K8 (Frame.munch_refl [] m) (Frame.wmono_refl psegsAS m)
             (Forall_nil _) Hpost2 (Frame.munch_refl [] m') (Frame.wmono_refl psegsAS m') (Forall_nil _) MI2 STF
             (fun a Ha => or_introl (HXX a Ha)) (fun a Ha => HXS a ltac:(lia))).
  Qed.

   
  Lemma gzk_transA : forall (D : Z) (sp tp : word) (L : alayout) (RNG RNG1 RNG2 : footprint) (LB LBL LBL1 LBL2 : list ablk3)
      (FK : list ablock) (X1 X2 : Z -> Prop) (lo B : Z) (m m1 m2 : mem) (st1 st2 : PStateA) (d1 d2 : DSA)
      (fc1 fc2 : bv 32),
    call_postA D sp tp L RNG LB LBL FK X1 lo m st1 d1 m1 LBL1 fc1 B RNG1 ->
    call_postA D sp tp L RNG1 LB LBL1 FK X2 lo m1 st2 d2 m2 LBL2 fc2 B RNG2 ->
    call_postA D sp tp L RNG LB LBL FK (fun a => X1 a \/ X2 a) lo m st2 d2 m2 LBL2 fc2 B RNG2.
  Proof using A_TRANS A_MONO A_LIST.
    exact (@GzDpostSeqA.gz_call_post_transA rc psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA
             sys_fpA rt_cellsS glob_shzS A_TRANS A_MONO A_LIST).
  Qed.

   
   
   
  

  Lemma gzk_cells_backA : forall (Dk : Z) (sp_k tp : word) (L : alayout) (RNG RNG' : footprint) (LB LBL LBL' : list ablk3)
      (FK : list ablock) (Xk : Z -> Prop) (lo B : Z) (m m' : mem) (st' : PStateA) (d' : DSA) (fc' : bv 32) (A : Z)
      (cs : list cell),
    call_postA Dk sp_k tp L RNG LB LBL FK Xk lo m st' d' m' LBL' fc' B RNG' ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) ->
       0 <= a < 2 ^ 64 /\ aclientS (GzCallA.gz_blocksA LB LBL FK) (bv_unsigned sp_k) a /\ ~ Xk a
       /\ ~ GzCallA.gz_xsysA sched_fp errno_addrA sys_fpA tp a) ->
    rw_cells psegsAS m A cs -> rw_cells psegsAS m' A cs.
  Proof using C_APRES.
    intros Dk sp_k tp L RNG RNG' LB LBL LBL' FK Xk lo B m m' st' d' fc' A cs Hpost HA RC.
    destruct Hpost as ((_ & _ & _ & _ & _ & _ & AP2 & _) & _).
    assert (K : forall a, A <= a < A + Z.of_nat (cells_size cs) ->
                  m' (Mem.wa a) = m (Mem.wa a)
                  /\ (wview psegsAS m (Mem.wa a) <> None -> wview psegsAS m' (Mem.wa a) <> None)).
    { intros a Ha. destruct (HA a Ha) as (R & CL & NX & NS).
      apply (C_APRES _ _ _ m m' a AP2 R CL). intros [H | H]; [exact (NX H) | exact (NS H)]. }
    apply (GzStateKeepA.rw_cells_agree_wkA m m' A cs RC); [intros a Ha; exact (proj2 (K a Ha)) |].
    intros a Ha. exact (proj1 (K a Ha)).
  Qed.

   
  Lemma gzk_heap_clientA : forall (L : alayout) (RNG : footprint) (s : astateA) (LBs : list ablock) (m : mem) (k : ablk3)
      (sp : Z) (a : Z),
    AHEAPS L RNG s LBs m -> In (GzCallA.to_ablockS k) LBs ->
    LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k ->
    aclientS LBs sp a /\ ~ GzCallA.gz_xsysA sched_fp errno_addrA sys_fpA (Z_to_bv 64 RATPA) a.
  Proof using C_HEAP A_OFFX.
    intros L RNG s LBs m k sp a HA IN Ha. split; [exact (C_HEAP LBs sp a k IN Ha)|].
    apply (A_OFFX L RNG s LBs m (GzCallA.to_ablockS k) a HA IN).
    unfold GzCallA.to_ablockS. cbn. unfold LibBlkMapA.ab3_addr, LibBlkMapA.ab3_size in Ha. exact Ha.
  Qed.

   
  Lemma gzk_frame_backA : forall (Dk : Z) (sp_k tp : word) (L : alayout) (RNG RNG' : footprint) (LB LBL LBL' : list ablk3)
      (FK : list ablock) (Xk : Z -> Prop) (lo B : Z) (m m' : mem) (st' : PStateA) (d' : DSA) (fc' : bv 32) (A : Z)
      (cs : list cell),
    call_postA Dk sp_k tp L RNG LB LBL FK Xk lo m st' d' m' LBL' fc' B RNG' ->
    tp = Z_to_bv 64 RATPA -> ATOP <= bv_unsigned sp_k -> bv_unsigned sp_k <= A ->
    A + Z.of_nat (cells_size cs) <= 2 ^ 47 ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ Xk a) ->
    rw_cells psegsAS m A cs -> rw_cells psegsAS m' A cs.
  Proof using C_APRES C_ABOVE X_BELOW.
    intros Dk sp_k tp L RNG RNG' LB LBL LBL' FK Xk lo B m m' st' d' fc' A cs Hpost HT HS HA H47 HX RC.
    assert (K : forall a, A <= a < A + Z.of_nat (cells_size cs) ->
                  m' (Mem.wa a) = m (Mem.wa a)
                  /\ (wview psegsAS m (Mem.wa a) <> None -> wview psegsAS m' (Mem.wa a) <> None)).
    { intros a Ha.
      apply (@GzDpostSeqA.gz_call_post_stk_sameA rc psegsAS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA
               errno_addrA sys_fpA rt_cellsS glob_shzS aclientS C_APRES C_ABOVE
               Dk sp_k tp L RNG RNG' LB LBL LBL' FK Xk lo B m m' st' d' fc' a Hpost ltac:(lia) ltac:(lia) (HX a Ha)).
      intros HXa. rewrite HT in HXa. pose proof (X_BELOW a HXa). lia. }
    apply (GzStateKeepA.rw_cells_agree_wkA m m' A cs RC); [intros a Ha; exact (proj2 (K a Ha)) |].
    intros a Ha. exact (proj1 (K a Ha)).
  Qed.

   
  Lemma gzk_post_weakenA : forall (D : Z) (sp tp : word) (L : alayout) (RNG : footprint) (LB LBL : list ablk3)
      (FK : list ablock) (X X' : Z -> Prop) (lo : Z) (m : mem) (st' : PStateA) (d' : DSA) (m' : mem)
      (LBL' : list ablk3) (fc' : bv 32) (B : Z) (RNG' : footprint),
    call_postA D sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG' -> (forall a, X a -> X' a) ->
    call_postA D sp tp L RNG LB LBL FK X' lo m st' d' m' LBL' fc' B RNG'.
  Proof using A_MONO.
    intros D sp tp L RNG LB LBL FK X X' lo m st' d' m' LBL' fc' B RNG' Hpost HX.
    destruct Hpost as ((FPK & MI2 & STK2 & RX2 & AH2 & LR2 & AP2 & SC2 & EC2 & SR2 & KP2 & RT2 & GL2 & SZ2 & SW2)
                       & XP & ND & IDS).
    split; [| exact (conj XP (conj ND IDS))].
    unfold GzCallA.gz_dpostA.
    split; [exact FPK|]. split; [exact MI2|]. split; [exact STK2|]. split; [exact RX2|]. split; [exact AH2|].
    split; [exact LR2|].
    split.
    { apply (A_MONO _ _ _ _ _ m m' AP2); [lia|]. intros a [Ha | Ha]; [left; exact (HX a Ha) | right; exact Ha]. }
    split; [exact SC2|]. split; [exact EC2|]. split; [exact SR2|].
    split; [intros k Hk; destruct (KP2 k Hk) as [H | H]; [left; exact H | right; intros a Ha; exact (HX a (H a Ha))]|].
    split; [exact RT2|]. split; [exact GL2|]. exact (conj SZ2 SW2).
  Qed.

   
   
   
  Hypothesis H_SYS_POST : forall (D T : Z) (L : alayout) (RNG : footprint) (m m' : mem) (st : PStateA) (d d' : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (ra sp tp : word) (fc : bv 32) (lo B : Z) (X : Z -> Prop)
      (W : list (Z * Z)) (s' : SysState.sysS) (e' : Z),
    call_preA D T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    munch W m m' -> wmono psegsAS m m' ->
    Forall (fun iv => (lo <= fst iv /\ snd iv <= bv_unsigned sp)
                      \/ ((exists k : ablk3, In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA LB LBL FK)
                              /\ LibBlkMapA.ab3_addr k <= fst iv
                              /\ snd iv <= LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k)
                          /\ (forall a, fst iv <= a < snd iv -> X a))
                      \/ (fst iv < snd iv /\ forall a, fst iv <= a < snd iv -> sys_fpA a)
                      \/ (errno_addrA tp <= fst iv /\ snd iv <= errno_addrA tp + 4)) W ->
    mem_inv psegsAS m' -> stk psegsAS m' lo (bv_unsigned sp) ->
    sys_cellsA m' s' -> rw_cells psegsAS m' (errno_addrA tp) [C4 (Z_to_bv 64 e')] ->
    DslZlibS.zt_sys (DState.d_t d') = s' -> DslZlibS.zt_errno (DState.d_t d') = e' ->
    DState.d_alloc_n d' = DState.d_alloc_n d -> DState.d_blocks d' = DState.d_blocks d ->
    DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
    call_postA D sp tp L RNG LB LBL FK X lo m st d' m' LBL fc B RNG.
  Hypothesis H_SYS_FP : forall a : Z,
    TrampSysStmt.PLAN_TAB AddrAS.d_fabsent <= a < TrampSysStmt.SYS_END AddrAS.d_fabsent -> sys_fpA a.

   
  Lemma gzk_close_preA : forall (D T : Z) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (ra sp tp : word) (fc : bv 32) (lo B : Z),
    call_preA D T L RNG m st d LB LBL FK ra sp tp fc lo B -> 16 + 32 <= D ->
    sys_preA 16 m (DslZlibS.zt_sys (DState.d_t d)) (Z_to_bv 64 (bv_unsigned sp - 32)) tp lo
    /\ errno_preA 16 m (Z_to_bv 64 (bv_unsigned sp - 32)) tp (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d)))
    /\ ExecF.rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo)
    /\ ExecF.rng RNG lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32)) - lo)
    /\ ExecF.rng RNG (errno_addr tp) 4.
  Proof using P_SYS P_ERRNO.
    intros D T L RNG m st d LB LBL FK ra sp tp fc lo B Hpre HD.
    destruct Hpre as [(_ & _ & _ & _ & _ & P6 & P7 & _ & _ & _ & _ & _ & _ & _ & P15 & P16)
                      (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & X12 & _)].
    destruct (gzk_sys_preA _ _ _ _ _ _ P6) as (_ & ST & LD).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    destruct ST as (S0 & S1 & S2).
    assert (STq : stk psegsAS m lo (bv_unsigned sp - 32)) by (split; [lia|]; split; [lia|]; intros a Ha; apply S2; lia).
    assert (USK : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32)) = bv_unsigned sp - 32) by (apply gzk_usk; lia).
    destruct P15 as (F1 & F2 & F3 & F4).
    split; [exact (P_SYS D 16 m _ sp tp lo (bv_unsigned sp - 32) P6 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                     ltac:(lia) STq)|].
    split; [exact (P_ERRNO D 16 m sp tp _ (bv_unsigned sp - 32) P7 ltac:(lia) ltac:(lia) ltac:(lia))|].
    split; [exact F3|].
    split; [rewrite USK; apply (ExecF.rng_sub RNG lo (ABase.al_top L - lo)); [exact F1 | lia | lia]|].
    exact P16.
  Qed.

  

  Lemma gzk_close_postA : forall (D T : Z) (L : alayout) (RNG : footprint) (m m' : mem) (st : PStateA) (d d' : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (ra sp tp : word) (fc : bv 32) (lo B : Z) (X : Z -> Prop)
      (s' : SysState.sysS) (e' : Z),
    call_preA D T L RNG m st d LB LBL FK ra sp tp fc lo B -> 16 + 32 <= D ->
    munch ([(bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32)) - 16, bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32)));
            (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent, TrampSysStmt.SYS_END AddrAS.d_fabsent)]
           ++ [TrampSysStmt.errno_ivl tp]) m m' ->
    wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32))) ->
    sys_cellsA m' s' -> rw_cells psegsAS m' (errno_addr tp) [C4 (Z_to_bv 64 e')] ->
    DslZlibS.zt_sys (DState.d_t d') = s' -> DslZlibS.zt_errno (DState.d_t d') = e' ->
    DState.d_alloc_n d' = DState.d_alloc_n d -> DState.d_blocks d' = DState.d_blocks d ->
    DState.d_sched32 d' = DState.d_sched32 d -> DState.d_cfg d' = DState.d_cfg d ->
    call_postA D sp tp L RNG LB LBL FK X lo m st d' m' LBL fc B RNG.
  Proof using H_SYS_POST H_SYS_FP.
    intros D T L RNG m m' st d d' LB LBL FK ra sp tp fc lo B X s' e' Hpre HD MU WM MI ST' SC EC DS DE DA DB DS32 DC.
    pose proof Hpre as Hp0.
    destruct Hp0 as [(_ & _ & _ & _ & _ & P6 & P7 & _) _].
    destruct (gzk_sys_preA _ _ _ _ _ _ P6) as (_ & ST & LD).
    destruct P6 as (_ & _ & _ & _ & SYA & _). destruct P7 as (_ & ERA & _).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof ST as (S0 & S1 & S2).
    assert (USK : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32)) = bv_unsigned sp - 32) by (apply gzk_usk; lia).
    rewrite USK in MU, ST'.
    assert (PS : TrampSysStmt.PLAN_TAB AddrAS.d_fabsent < TrampSysStmt.SYS_END AddrAS.d_fabsent)
      by (vm_compute; reflexivity).
    apply (H_SYS_POST D T L RNG m m' st d d' LB LBL FK ra sp tp fc lo B X _ s' e' Hpre MU WM); try assumption.
    - cbn [app]. apply Forall_cons; [| apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]].
      + left. cbn [fst snd]. lia.
      + right. right. left. cbn [fst snd]. split; [exact PS|]. exact H_SYS_FP.
      + right. right. right. unfold TrampSysStmt.errno_ivl. cbn [fst snd]. lia.
    -  
      apply (Frame.stk_merge psegsAS m' lo (bv_unsigned sp - 32) (bv_unsigned sp)); [exact ST' | | lia].
      eapply (Frame.stk_transport psegsAS _ m m' (bv_unsigned sp - 32) (bv_unsigned sp)); [| exact MU | exact WM |].
      + split; [lia|]. split; [lia|]. intros a Ha. apply S2. lia.
      + intros x Hx. left. unfold TrampSysStmt.errno_ivl. cbn [app Frame.outside fst snd].
        repeat split; try exact I; lia.
  Qed.

   
  Lemma gzk_close_frameA : forall (D T : Z) (L : alayout) (RNG : footprint) (m m' : mem) (st : PStateA) (d : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (ra sp tp : word) (fc : bv 32) (lo B A : Z) (cs : list cell),
    call_preA D T L RNG m st d LB LBL FK ra sp tp fc lo B -> 16 + 32 <= D ->
    munch ([(bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32)) - 16, bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32)));
            (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent, TrampSysStmt.SYS_END AddrAS.d_fabsent)]
           ++ [TrampSysStmt.errno_ivl tp]) m m' ->
    wmono psegsAS m m' ->
    bv_unsigned sp - 32 <= A -> A + Z.of_nat (cells_size cs) <= bv_unsigned sp ->
    rw_cells psegsAS m A cs -> rw_cells psegsAS m' A cs.
  Proof.
    intros D T L RNG m m' st d LB LBL FK ra sp tp fc lo B A cs Hpre HD MU WM HA1 HA2 RC.
    destruct Hpre as [(_ & _ & _ & _ & _ & P6 & P7 & _) _].
    destruct (gzk_sys_preA _ _ _ _ _ _ P6) as (_ & ST & LD).
    destruct P6 as (_ & _ & _ & _ & SYA & _). destruct P7 as (_ & ERA & _).
    destruct ST as (S0 & S1 & _).
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    assert (USK : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 32)) = bv_unsigned sp - 32) by (apply gzk_usk; lia).
    rewrite USK in MU.
    apply (GzStateKeepA.rw_cells_agree_wkA m m' A cs RC); [intros a _; exact (WM (Mem.wa a)) |].
    intros a Ha. apply MU. rewrite Mem.wa_unsigned by lia.
    unfold TrampSysStmt.errno_ivl. cbn [app Frame.outside fst snd].
    repeat split; try exact I; lia.
  Qed.
End GzCloseKitCallA.

 


 
Lemma ablk3_eq_decA : forall x y : ablk3, {x = y} + {x <> y}.
Proof.
  intros [[a1 b1] c1] [[a2 b2] c2].
  destruct (N.eq_dec a1 a2) as [-> | E]; [| right; intros H; injection H; intros; contradiction].
  destruct (Z.eq_dec b1 b2) as [-> | E]; [| right; intros H; injection H; intros; contradiction].
  destruct (Z.eq_dec c1 c2) as [-> | E]; [left; reflexivity | right; intros H; injection H; intros; contradiction].
Defined.

Lemma opt_ablk3_decA : forall (o : option ablk3) (k : ablk3), {o = Some k} + {o <> Some k}.
Proof.
  intros [k' |] k.
  - destruct (ablk3_eq_decA k' k) as [-> | E]; [left; reflexivity | right; intros H; injection H; contradiction].
  - right. discriminate.
Defined.

Definition gzk_freed_invA (Lm : N -> option ablk3) (d0 d : DSA) (LBL0 LBL : list ablk3) (Fd : list N) : Prop :=
  (forall x k, ~ In x Fd -> Lm x = Some k -> LibBlkMapA.bmapA (DState.d_blocks d) LBL x = Some k)
  /\ (forall k, In k LBL0 -> In k LBL \/ exists b, In b Fd /\ Lm b = Some k)
  /\ (forall x, ZHooksD.blk_lookup x (DState.d_blocks d)
                = if existsb (N.eqb x) Fd then None else ZHooksD.blk_lookup x (DState.d_blocks d0)).

Lemma gzk_freed_inv0A : forall (d : DSA) (LBL : list ablk3),
  gzk_freed_invA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) d d LBL LBL [].
Proof.
  intros d LBL. split; [intros x k _ H; exact H|]. split; [intros k Hk; left; exact Hk|].
  intros x. reflexivity.
Qed.

 
Lemma gzk_freed_stepA : forall (Lm : N -> option ablk3) (d0 d d' : DSA) (LBL0 LBL LBL' : list ablk3) (Fd F : list N),
  gzk_freed_invA Lm d0 d LBL0 LBL Fd -> GzCloseCalleeSA.freed_postA d d' LBL LBL' F ->
  (forall b, In b F -> ~ In b Fd /\ exists k, Lm b = Some k) ->
  gzk_freed_invA Lm d0 d' LBL0 LBL' (Fd ++ F).
Proof.
  intros Lm d0 d d' LBL0 LBL LBL' Fd F (I1 & I2 & I3) (_ & F2 & F3 & F4) HF.
  split; [| split].
  - intros x k Hx Hk. apply F4; [intros H; apply Hx; apply in_or_app; right; exact H|].
    apply I1; [intros H; apply Hx; apply in_or_app; left; exact H | exact Hk].
  - intros k Hk. destruct (I2 k Hk) as [H | (b & Hb & Hbk)]; [| right; exists b; split; [apply in_or_app; left; exact Hb | exact Hbk]].
    destruct (List.Exists_dec (fun b => LibBlkMapA.bmapA (DState.d_blocks d) LBL b = Some k) F
                (fun b => opt_ablk3_decA _ k)) as [EX | NEX].
    + apply Exists_exists in EX. destruct EX as (b & Hb & Hbk).
      destruct (HF b Hb) as (NB & (kb & Hkb)).
      pose proof (I1 b kb NB Hkb) as E. rewrite E in Hbk. injection Hbk as ->.
      right. exists b. split; [apply in_or_app; right; exact Hb | exact Hkb].
    + left. apply (F3 k H). intros b Hb Hbk. apply NEX. apply Exists_exists. exists b. exact (conj Hb Hbk).
  - intros x. rewrite F2, I3, existsb_app.
    destruct (existsb (N.eqb x) Fd); destruct (existsb (N.eqb x) F); reflexivity.
Qed.

 
Lemma gzk_freed_sameA : forall (Lm : N -> option ablk3) (d0 d d' : DSA) (LBL0 LBL : list ablk3) (Fd : list N),
  gzk_freed_invA Lm d0 d LBL0 LBL Fd -> DState.d_blocks d' = DState.d_blocks d ->
  gzk_freed_invA Lm d0 d' LBL0 LBL Fd.
Proof. intros Lm d0 d d' LBL0 LBL Fd H E. unfold gzk_freed_invA in *. rewrite E. exact H. Qed.
