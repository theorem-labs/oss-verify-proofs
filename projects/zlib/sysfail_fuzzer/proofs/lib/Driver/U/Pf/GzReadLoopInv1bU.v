(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS LibBlkMap GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP GzReadPW2 GzKeepSeqP GzFpResultP GzFpResultInstP
  GzBmapLawsInstP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU RMalloc_iface RMallocTree GzRpresFreshU GzFpResultU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzReadLoopInvU GzReadCallKitU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Nodes.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcU.gzc_psegsU.
#[local] Notation Lof d LBL := (GzCallConcU.gzc_bmapU (DState.d_blocks d) LBL).
#[local] Abbreviation RHEAPP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP.

Lemma rl1_gzfp_ext : forall (L : N -> option block) p g g' a, gz_blks g' = gz_blks g -> gz_self g' = gz_self g ->
  gzfp L p g' a -> gzfp L p g a.
Proof. intros L p g g' a Eb Es H. unfold gzfp in *. rewrite Eb, Es in H. exact H. Qed.

Lemma rl1_in_blks_app_l : forall (L1 L2 : list block) a, GzCallP.gz_in_blks L2 a -> GzCallP.gz_in_blks (L1 ++ L2) a.
Proof. intros L1 L2 a (k & Hk & Ha). exists k. split; [apply in_or_app; right; exact Hk| exact Ha]. Qed.

Lemma rl1_wa_val : forall a, 0 <= a < 2^64 -> bv_unsigned (wa a) = a.
Proof. intros a Ha. unfold wa. apply unsigned_lit. lia. Qed.

 
Lemma rl1_lookup_bmap : forall (bl : list (N * (bptr * Z))) (LBL : list block) (y : N) (e : bptr * Z),
  LibBlkMap.lbl_rel bl LBL -> ZHooksD.blk_lookup y bl = Some e ->
  exists k, LibBlkMap.bmap bl LBL y = Some k /\ blk_id k = fst e.
Proof.
  induction bl as [|[b' [p' n']] bl IH]; intros [|blk LBL] y e HR HL; cbn in HR, HL |- *;
    try discriminate; try contradiction.
  destruct HR as (HI & _ & HR).
  destruct (b' =? y)%N.
  - injection HL as <-. exists blk. split; [reflexivity| exact HI].
  - eapply IH; eassumption.
Qed.



Lemma rl1_tickb_step : forall {A B : Type} (m1 : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A)
    (k : A -> ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS B) (gs : ZHooksS.zgS) (a : A) (gh1 : ZHooksS.zgS)
    (r : B) (ghF : ZHooksS.zgS) (d1 : DS) (N : Z),
  ZIface.sbind (m1 (ZHooksS.hooksS ZHooksD.G0)) (fun x => k x (ZHooksS.hooksS ZHooksD.G0)) gs = Prog.MRet (r, ghF) ->
  ZHooksS.gs_tick ghF <= N ->
  m1 (ZHooksS.hooksS ZHooksD.G0) gs = Prog.MRet (a, gh1) ->
  DState.d_alloc_n d1 = ZHooksS.gs_tick gh1 -> DState.d_sched32 d1 = ZHooksS.gs_sched32 gh1 ->
  DState.d_cfg d1 = ZHooksS.gs_cfg gh1 -> DslZlibS.zt_sys (DState.d_t d1) = ZHooksS.gs_sys gh1 ->
  DslZlibS.zt_errno (DState.d_t d1) = ZHooksS.gs_errno gh1 ->
  GzRunFacts.gz_lfr ZHooksD.G0 (k a) ->
  (exists r' gh', k a (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d1) = Prog.MRet (r', gh')) ->
  (forall r2 gh2, k a (ZHooksS.hooksS ZHooksD.G0) gh1 = Prog.MRet (r2, gh2) -> ZHooksS.gs_tick gh1 <= ZHooksS.gs_tick gh2) ->
  DState.d_alloc_n d1 <= N /\
  exists r' gh', k a (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d1) = Prog.MRet (r', gh') /\ ZHooksS.gs_tick gh' <= N.
Proof.
  intros A B m1 k gs a gh1 r ghF d1 N EW TF E1 Ft Fs Fc Fy Fe LFR (r' & gh' & E2) MONO.
  unfold ZIface.sbind in EW. rewrite E1 in EW. cbn [Prog.mbind fst snd] in EW.
  assert (G : gh1 = GzRunFacts.gs_app (ZHooksS.gs0 d1) (ZHooksS.gs_log gh1)).
  { destruct gh1 as [t sc cf sy er lg]. unfold GzRunFacts.gs_app, ZHooksS.gs_with, ZHooksS.gs0.
    cbn [ZHooksS.gs_tick ZHooksS.gs_sched32 ZHooksS.gs_cfg ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_log app] in *.
    rewrite Ft, Fs, Fc, Fy, Fe. reflexivity. }
  pose proof (LFR _ _ _ E2 (ZHooksS.gs_log gh1)) as E3. rewrite <- G in E3. rewrite EW in E3.
  injection E3 as Er Eg.
  assert (T : ZHooksS.gs_tick ghF = ZHooksS.gs_tick gh') by (rewrite Eg; reflexivity).
  split.
  - rewrite Ft. pose proof (MONO r ghF EW). lia.
  - exists r', gh'. split; [exact E2| lia].
Qed.

 
Lemma rl1_bmap_lookup : forall (bl : list (N * (bptr * Z))) (LBL : list block) (y : N) (k : block),
  LibBlkMap.lbl_rel bl LBL -> LibBlkMap.bmap bl LBL y = Some k ->
  exists e, ZHooksD.blk_lookup y bl = Some e /\ blk_id k = fst e.
Proof.
  induction bl as [|[b' [p' n']] bl IH]; intros [|blk LBL] y k HR HM; cbn in HR, HM |- *;
    try discriminate; try contradiction.
  destruct HR as (HI & _ & HR).
  destruct (b' =? y)%N.
  - injection HM as <-. exists (p', n'). split; [reflexivity| exact HI].
  - eapply IH; eassumption.
Qed.



Lemma rl1_lkeeph : forall (d d' : DS) (LBL LBL' : list block) (X : Z -> Prop),
  LibBlkMap.lbl_rel (DState.d_blocks d) LBL ->
  GzCallP.gz_bkeep d d' LBL X -> GzCallP.gz_lkeep GzCallConcU.gzc_bmapU d d' LBL LBL' ->
  List.NoDup (map fst (DState.d_blocks d)) ->
  forall k, In k LBL -> In k LBL' \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> X a).
Proof.
  intros d d' LBL LBL' X HR BK LK ND k Hk.
  destruct (GzFpResultInstP.bmap_named _ LBL k HR ND Hk) as (x & Ex).
  destruct (rl1_bmap_lookup _ LBL x k HR Ex) as (e & Lx & Id).
  destruct (BK x e Lx) as [Lx'|HX].
  - left. exact (LK x e k Lx Lx' Ex).
  - right. exact (HX k Hk Id).
Qed.



Lemma rl1_bkeep_of_dropped : forall (d d' : DS) (LBL : list block) (p : Z) (g : gzst),
  LibBlkMap.lbl_rel (DState.d_blocks d) LBL -> List.NoDup (map blk_id LBL) ->
  (forall (x : N) (e : bptr * Z), ZHooksD.blk_lookup x (DState.d_blocks d) = Some e ->
     ZHooksD.blk_lookup x (DState.d_blocks d') = Some e \/ (In x (gz_blks g) /\ x <> gz_self g)) ->
  GzCallP.gz_bkeep d d' LBL (gzfp (Lof d LBL) p g).
Proof.
  intros d d' LBL p g HR ND DROP x e Lx.
  destruct (DROP x e Lx) as [K|[Ix Nx]]; [left; exact K| right].
  intros k Hk Eid a Ha.
  destruct (rl1_lookup_bmap _ LBL x e HR Lx) as (k' & Ek' & Id').
  assert (E : k' = k)
    by exact (GzFpResultInstP.nodup_map_eq blk_id LBL k' k ND (LibBlkMap.bmap_In _ _ _ _ Ek') Hk (eq_trans Id' (eq_sym Eid))).
  subst k'. right. exists x, k. split; [exact Ix|]. split; [exact Nx|]. split; [exact Ek'| exact Ha].
Qed.

Section Inv1b.
  Context {rc : runConstT}.
  Variables (Dr Tr : Z).
  Variables (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (fc0 : bv 32) (lo B p : Z)
            (g0 : gzst) (b len : Z) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (m1 : mem).
  Variable f : nat.
  #[local] Notation spk := (Z_to_bv 64 (bv_unsigned sp + -80)).
  Hypothesis PRE0 : GzReadLoopInvU.ZCPREU Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B.
  Hypothesis HDr : 80 <= Dr.
  Variable ra1 : word.
  Hypothesis PRE1 : GzReadLoopInvU.ZCPREU (Dr - 80) 0 m1 st0 d0 LB LBL0 ra1 spk tp fc0 lo B.
   
  Hypothesis H_ENTRY : GzReadLoopInvU.ENTRYF Dr d0 LB LBL0 sp tp lo B p g0 b len f.

  #[local] Notation INVK := (GzReadLoopInvU.INVK Dr d0 LB LBL0 ra sp tp lo B p g0 b len s0 s1 s2 s3 s4 s5 s6 m1).
  #[local] Notation RHND := (GzReadLoopInvU.RHND LB p).
  #[local] Notation BAPART := (GzReadLoopInvU.BAPART p b len).
  #[local] Notation Xe := (GzReadLoopInvU.Xe d0 LBL0 p g0 b len).
  #[local] Notation Xc := (GzReadLoopInvU.Xc d0 LB LBL0 sp p g0 b len).

   
  Lemma rl1_pre0_facts : ATOP <= lo /\ lo <= bv_unsigned sp - Dr /\ tp = Z_to_bv 64 GzCallConcU.gzc_RATPU
                         /\ bv_unsigned sp <= 2^47.
  Proof.
    destruct (GzReadCallKitU.zcpre_memU Dr Tr m0 st0 d0 LB LBL0 ra sp tp fc0 lo B PRE0) as (_ & _ & Hlo).
    pose proof PRE0 as [DP XP].
    destruct DP as (_ & _ & _ & _ & HSPB & _ & _ & _ & HAT & _). destruct XP as (Etp & _ & _ & _ & HB47 & _).
    split; [exact HAT|]. split; [exact Hlo|]. split; [exact Etp| lia].
  Qed.

  Lemma rl1_spk_val : bv_unsigned spk = bv_unsigned sp + -80.
  Proof.
    destruct rl1_pre0_facts as (HAT & Hlo & _ & HS). pose proof (@ATOP_lo rc) as AL.
    apply unsigned_lit. lia.
  Qed.

  Lemma rl1_heap_below : forall st (LBx : list block) m a, RHEAPP st LBx m -> GzCallP.gz_in_blks LBx a ->
    a < bv_unsigned spk.
  Proof.
    intros st LBx m a RH (k & Hk & Ha).
    destruct (GzCallConcU.gzc_rheap_belowU st LBx m k RH Hk) as (_ & _ & H2).
    destruct rl1_pre0_facts as (HAT & Hlo & _ & _). rewrite rl1_spk_val. lia.
  Qed.

   
  Lemma rl1_state_listed : forall m d (LBL : list block) g, RHND m d LBL g ->
    forall a, p <= a < p + 248 -> GzCallP.gz_in_blks LBL a.
  Proof.
    intros m d LBL g (Hrep & _) a Ha.
    destruct Hrep as (pa & ma & ia & oa & nx & st' & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      HS & _).
    destruct HS as (k & Ek & Eka & Hks).
    exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Ek)| lia].
  Qed.

  Lemma rl1_fp_listed : forall (d : DS) (LBL : list block) g a, (forall a, p <= a < p + 248 -> GzCallP.gz_in_blks LBL a) ->
    gzfp (Lof d LBL) p g a -> GzCallP.gz_in_blks LBL a.
  Proof.
    intros d LBL g a HS [Hp|(b0 & k & _ & _ & Ek & Ha)]; [exact (HS a Hp)|].
    exists k. split; [exact (LibBlkMap.bmap_In _ _ _ _ Ek)| exact Ha].
  Qed.

   
  Lemma rl1_frame_store : forall (m m' : mem) (W : Z -> Prop), Frame.wmono PS m m' ->
    (forall x : word, ~ W (bv_unsigned x) -> m' x = m x) -> (forall a, W a -> a < bv_unsigned spk) ->
    GzReadLoopInvU.grd_frameU ra sp s0 s1 s2 s3 s4 s5 s6 m ->
    GzReadLoopInvU.grd_frameU ra sp s0 s1 s2 s3 s4 s5 s6 m'.
  Proof.
    intros m m' W WM Hout HW (j & FR). exists j.
    apply (GzStateP.rw_cells_agree PS m m' _ _ FR WM).
    intros a Ha. cbn [cells_size csize Nat.add] in Ha.
    destruct rl1_pre0_facts as (HAT & Hlo & _ & HS). pose proof rl1_spk_val as Ek. pose proof (@ATOP_lo rc) as AL.
    apply Hout. rewrite (rl1_wa_val a ltac:(lia)). intros Hw. pose proof (HW a Hw). lia.
  Qed.

  Lemma rl1_xsys_below : forall a, GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp a -> a < ATOP.
  Proof.
    intros a H. destruct rl1_pre0_facts as (_ & _ & Etp & _).
    destruct H as [H|[H|H]].
    - apply (GzCallConcU.gzc_tsys_belowU a). left. exact H.
    - apply (GzCallConcU.gzc_tsys_belowU a). right. rewrite <- Etp. exact H.
    - exact (proj2 (GzCallConcU.gzc_sched_belowU a H)).
  Qed.

   
  Lemma rl1_frame_kept : forall (LBx : list block) (X : Z -> Prop) (m m' : mem),
    USpPres.rpres LBx (bv_unsigned spk) (fun a => X a \/ GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp a)
      m m' ->
    (forall a, X a -> a < bv_unsigned spk) ->
    GzReadLoopInvU.grd_frameU ra sp s0 s1 s2 s3 s4 s5 s6 m ->
    GzReadLoopInvU.grd_frameU ra sp s0 s1 s2 s3 s4 s5 s6 m'.
  Proof.
    intros LBx X m m' RP HX (j & FR). exists j.
    destruct rl1_pre0_facts as (HAT & Hlo & _ & HS). pose proof rl1_spk_val as Ek.
    pose proof (@ATOP_lo rc) as AL.
    refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rpres_except_rw_cells (fun a => a < bv_unsigned spk)
              m m' _ _ _ FR _).
    - intros a Ha Hn.
      exact (RP a Ha ltac:(left; lia) ltac:(intros [Hx|Hx]; [pose proof (HX a Hx); lia| pose proof (rl1_xsys_below a Hx); lia])).
    - intros a Ha.
      change (Z.of_nat (cells_size [CB 16 j; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])) with 80 in Ha. lia.
  Qed.

   
   
  Lemma rl1_inv_pre : forall (m : mem) st d LBL fc g (D T : Z) (ra' : word),
    INVK m st d LBL fc g -> 0 <= D -> D + 80 <= Dr -> 0 <= T -> DState.d_alloc_n d + T < 2^31 ->
    bv_unsigned ra' mod 2 = 0 -> GzReadLoopInvU.ZCPREU D T m st d LB LBL ra' spk tp fc lo B.
  Proof using Type.
    intros m st d LBL fc g D T ra' (P1 & _) HD0 HD HT0 HT Hra. exact (P1 D T ra' HD0 HD HT0 HT Hra).
  Qed.
   
  Lemma rl1_inv_tick : forall (m : mem) st d LBL fc g (T : Z),
    INVK m st d LBL fc g -> DState.d_alloc_n d0 + GzReadPW2.GZREAD_TICKS_W < 2^31 -> 0 <= T <= GzReadPW2.GZFETCH_TICKS_W ->
    DState.d_alloc_n d + T < 2^31.
  Proof using Type.
    intros m st d LBL fc g T INV HE HT.
    destruct INV as (_ & _ & _ & _ & _ & _ & _ & _ & TK & _).
    unfold GzReadPW2.GZREAD_TICKS_W, GzReadPW2.GZFETCH_TICKS_W, GzReadP.GZREAD_TICKS_S in *. lia.
  Qed.
   
  Lemma rl1_inv_mem : forall (m : mem) st d LBL fc g, INVK m st d LBL fc g ->
    mem_inv PS m /\ RHEAPP st (LB ++ LBL) m /\ LibBlkMap.lbl_rel (DState.d_blocks d) LBL
    /\ stk PS m lo (bv_unsigned spk).
  Proof using Type.
    intros m st d LBL fc g (_ & CP & _). destruct CP as [DP _].
    destruct DP as (MI & STK & _ & RH & LR & _). auto.
  Qed.

   
  Lemma rl1_inv_frame : forall (m : mem) st d LBL fc g, INVK m st d LBL fc g ->
    GzReadLoopInvU.grd_frameU ra sp s0 s1 s2 s3 s4 s5 s6 m.
  Proof using Type. intros m st d LBL fc g (_ & _ & _ & _ & _ & FR & _). exact FR. Qed.
   
  Lemma rl1_inv_ticks : forall (m : mem) st d LBL fc g, INVK m st d LBL fc g ->
    DState.d_alloc_n d0 <= DState.d_alloc_n d /\ DState.d_alloc_n d <= DState.d_alloc_n d0 + GzReadP.GZREAD_TICKS_S.
  Proof using Type. intros m st d LBL fc g (_ & _ & _ & _ & _ & _ & AN & _ & TK & _). exact (conj AN TK). Qed.
   
  Lemma rl1_inv_bkeep : forall (m : mem) st d LBL fc g, INVK m st d LBL fc g ->
    GzCallP.gz_bkeep d0 d LBL0 (gzfp (Lof d0 LBL0) p g0).
  Proof using Type. intros m st d LBL fc g (_ & _ & _ & _ & _ & _ & _ & _ & _ & BK0). exact BK0. Qed.

   
  Lemma rl1_inv_buf_client : forall (m : mem) st d LBL fc g, INVK m st d LBL fc g ->
    forall a, GzReadP.in_buf b len a -> GzCallConcU.gzc_rclientU (LB ++ LBL) (bv_unsigned spk) a.
  Proof using H_ENTRY HDr PRE0.
    intros m st d LBL fc g INV a Ha.
    destruct INV as (_ & _ & I8 & _).
    pose proof H_ENTRY as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BCL & BFP & _).
    pose proof rl1_spk_val as Ek. destruct rl1_pre0_facts as (HAT & Hlo & _ & HS). pose proof (@ATOP_lo rc) as AL.
    apply (GzCallConcU.gzc_rclient_monoU (LB ++ LBL0) (LB ++ LBL) (bv_unsigned sp) (bv_unsigned spk) a (BCL a Ha)
             ltac:(lia)).
    intros (k & Hk & Hka). apply in_app_or in Hk. destruct Hk as [Hk|Hk].
    - exists k. split; [apply in_or_app; left; exact Hk| exact Hka].
    - destruct (I8 k Hk) as [HkL|HA].
      + exists k. split; [apply in_or_app; right; exact HkL| exact Hka].
      + exfalso. destruct (HA a Hka) as [F0|[_ NF]].
        * exact (BFP a Ha F0).
        * apply NF. exists k. split; [exact Hk| exact Hka].
  Qed.

   
  Lemma rl1_bapart : GzReadLoopInvU.BAPART_CALLEE_stmt Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                       s0 s1 s2 s3 s4 s5 s6 m1.
  Proof using H_ENTRY HDr PRE0.
    intros m st d LBL fc g INV HRH a Hb Hfp.
    destruct (rl1_inv_mem m st d LBL fc g INV) as (_ & RH & _ & _).
    destruct INV as (_ & _ & _ & _ & FP & _).
    pose proof H_ENTRY as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BCL & BFP & _).
    pose proof rl1_spk_val as Ek. destruct rl1_pre0_facts as (HAT & Hlo & _ & HS). pose proof (@ATOP_lo rc) as AL.
    pose proof (rl1_state_listed m d LBL g HRH) as SB.
    assert (IB : GzCallP.gz_in_blks (LB ++ LBL) a) by exact (rl1_in_blks_app_l LB LBL a (rl1_fp_listed d LBL g a SB Hfp)).
    assert (LT : a < bv_unsigned spk) by exact (rl1_heap_below st (LB ++ LBL) m a RH IB).
    destruct (FP a Hfp) as [F0|NI].
    - exact (BFP a Hb F0).
    - apply (GzRpresFreshU.gz_rclient_freshU st (LB ++ LBL0) (LB ++ LBL) m (bv_unsigned spk) a RH IB NI LT).
      exact (GzCallConcU.gzc_rclient_monoU (LB ++ LBL0) (LB ++ LBL0) (bv_unsigned sp) (bv_unsigned spk) a (BCL a Hb)
               ltac:(lia) (fun H => H)).
  Qed.

   
  Lemma rl1_bufkeep : forall (m : mem) st d LBL fc g (m' : mem) st' d' LBL' fc' (Wc : Z -> Prop),
    INVK m st d LBL fc g -> RHND m d LBL g -> BAPART d LBL g -> (forall a, Wc a -> gzfp (Lof d LBL) p g a) ->
    GzReadLoopInvU.ZCPOSTCU spk tp LB LBL Wc lo m st' d' m' LBL' fc' B ->
    DrvAgree.magree PS (GzReadP.in_buf b len) m m'.
  Proof using H_ENTRY HDr PRE0.
    intros m st d LBL fc g m' st' d' LBL' fc' Wc INV HRH BAP HW CP a Ha Hb.
    pose proof H_ENTRY as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BX & _).
    destruct CP as [DP _]. destruct DP as (_ & _ & _ & _ & _ & RP & _).
    apply (RP a Ha (rl1_inv_buf_client m st d LBL fc g INV a Hb)).
    intros [Hw|Hx]; [exact (BAP a Hb (HW a Hw))| exact (BX a Hb Hx)].
  Qed.

   
  Lemma rl1_inv_store : GzReadLoopInvU.INV_STORE_stmt Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                          s0 s1 s2 s3 s4 s5 s6 m1.
  Proof using HDr PRE0 PRE1.
    intros m m' st d LBL fc g g' INV HRH WM MI _ Hout Es Eb.
    pose proof (rl1_state_listed m d LBL g HRH) as SB.
    destruct INV as (P1 & CP & BK & LK & FP & FR & AN & MK & TK & BK0).
    pose proof CP as CP0. destruct CP0 as [DP _]. destruct DP as (_ & _ & _ & RH & _).
    assert (SBb : forall a, p <= a < p + 248 -> a < bv_unsigned spk)
      by (intros a Ha; exact (rl1_heap_below st (LB ++ LBL) m a RH (rl1_in_blks_app_l LB LBL a (SB a Ha)))).
    refine (conj _ (conj _ (conj BK (conj LK (conj _ (conj _ (conj AN (conj _ (conj TK BK0))))))))).
    - intros D T ra' HD0 HD HT0 HT Hra.
      exact (GzReadCallKitU.zpre_storesU (Dr - 80) T D T m m' st d LB LBL ra' ra' spk tp fc lo B (fun a => p <= a < p + 248)
               (P1 (Dr - 80) T ra' ltac:(lia) ltac:(lia) HT0 HT Hra) ltac:(lia)
               (fun a Ha => rl1_in_blks_app_l LB LBL a (SB a Ha)) Hout WM MI ltac:(lia) Hra HT).
    - apply (GzReadCallKitU.cpost_storesU (Dr - 80) 0 m1 st0 d0 LB LBL0 ra1 spk tp fc0 lo B Xc m st d LBL fc m' PRE1 ltac:(lia)
               CP); [| exact WM| exact MI].
      intros x Hx. apply Hout. intros Hr. apply Hx. split.
      + left. left. unfold gzfp. left. exact Hr.
      + exact (rl1_in_blks_app_l LB LBL _ (SB _ Hr)).
    - intros a Ha. apply FP. exact (rl1_gzfp_ext _ p g g' a Eb Es Ha).
    - exact (rl1_frame_store m m' (fun a => p <= a < p + 248) WM Hout SBb FR).
    - intros b0 H0 H1. apply MK; [exact H0|]. rewrite <- Eb. exact H1.
  Qed.

   
   
  Lemma rl1_ids0 : List.NoDup (map fst (DState.d_blocks d0)) /\
                   Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d0) (DState.d_blocks d0)
                   /\ LibBlkMap.lbl_rel (DState.d_blocks d0) LBL0.
  Proof using PRE0.
    pose proof PRE0 as [DP XP]. destruct DP as (_ & LR & ND & _).
    destruct XP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ID).
    destruct ID as [LT _]. auto.
  Qed.
   
  Lemma rl1_inv_ids : forall (m : mem) st d LBL fc g, INVK m st d LBL fc g ->
    List.NoDup (map fst (DState.d_blocks d)) /\ Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d).
  Proof using Type. intros m st d LBL fc g (_ & CP & _). destruct CP as (_ & _ & ND & LT & _). auto. Qed.

   
  Lemma rl1_wc_xc : forall (m : mem) st d LBL fc g (Wc : Z -> Prop), INVK m st d LBL fc g -> RHND m d LBL g ->
    (forall a, Wc a -> gzfp (Lof d LBL) p g a \/ GzReadP.in_buf b len a) -> forall a, Wc a -> Xc a.
  Proof using HDr PRE0.
    intros m st d LBL fc g Wc INV HRH HW a Ha.
    destruct (rl1_inv_mem m st d LBL fc g INV) as (_ & RH & _ & _).
    destruct INV as (_ & _ & _ & _ & FP & _).
    pose proof (rl1_state_listed m d LBL g HRH) as SB.
    unfold GzReadLoopInvU.Xc, GzReadLoopInvU.Xe, GzReadLoopInvU.Fr.
    destruct (HW a Ha) as [Hf|Hb].
    - destruct (FP a Hf) as [F0|NI]; [left; left; exact F0| right; left].
      assert (IB : GzCallP.gz_in_blks (LB ++ LBL) a) by exact (rl1_in_blks_app_l LB LBL a (rl1_fp_listed d LBL g a SB Hf)).
      split.
      + exact (GzRpresFreshU.gz_rclient_freshU st (LB ++ LBL0) (LB ++ LBL) m (bv_unsigned spk) a RH IB NI
                 (rl1_heap_below st (LB ++ LBL) m a RH IB)).
      + intros HL. apply NI. exact (rl1_in_blks_app_l LB LBL0 a HL).
    - left. right. exact Hb.
  Qed.

   
  Lemma rl1_in_buf_dec : forall a, GzReadP.in_buf b len a \/ ~ GzReadP.in_buf b len a.
  Proof using Type.
    intros a. unfold GzReadP.in_buf.
    destruct (Z_le_dec b a); destruct (Z_lt_dec a (b + len)); [left; lia| right; lia| right; lia| right; lia].
  Qed.

   
  Definition rl1_mix (m m' : mem) : mem :=
    fun x => if (Z.leb b (bv_unsigned x) && Z.ltb (bv_unsigned x) (b + len))%bool then m' x else m x.
  Lemma rl1_mix_in : forall (m m' : mem) (x : word), GzReadP.in_buf b len (bv_unsigned x) -> rl1_mix m m' x = m' x.
  Proof using Type.
    intros m m' x H. unfold rl1_mix, GzReadP.in_buf in *.
    destruct (Z.leb_spec b (bv_unsigned x)) as [H1|H1]; destruct (Z.ltb_spec (bv_unsigned x) (b + len)) as [H2|H2];
      cbn [andb]; try reflexivity; exfalso; lia.
  Qed.
  Lemma rl1_mix_out : forall (m m' : mem) (x : word), ~ GzReadP.in_buf b len (bv_unsigned x) -> rl1_mix m m' x = m x.
  Proof using Type.
    intros m m' x H. unfold rl1_mix, GzReadP.in_buf in *.
    destruct (Z.leb_spec b (bv_unsigned x)) as [H1|H1]; destruct (Z.ltb_spec (bv_unsigned x) (b + len)) as [H2|H2];
      cbn [andb]; try reflexivity. exfalso. apply H. split; assumption.
  Qed.
  Lemma rl1_wview_eq : forall (m m' : mem) (x : word), m' x = m x -> wview PS m' x = wview PS m x.
  Proof using Type. intros m m' x E. unfold wview. rewrite E. reflexivity. Qed.

   
  Lemma rl1_frame_kept2 : forall (LBx : list block) (X : Z -> Prop) (m m' : mem),
    USpPres.rpres LBx (bv_unsigned spk) (fun a => X a \/ GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU tp a)
      m m' ->
    (forall a, X a -> ~ (bv_unsigned spk <= a < bv_unsigned sp)) ->
    GzReadLoopInvU.grd_frameU ra sp s0 s1 s2 s3 s4 s5 s6 m ->
    GzReadLoopInvU.grd_frameU ra sp s0 s1 s2 s3 s4 s5 s6 m'.
  Proof using HDr PRE0.
    intros LBx X m m' RP HX (j & FR). exists j.
    destruct rl1_pre0_facts as (HAT & Hlo & _ & HS). pose proof rl1_spk_val as Ek.
    pose proof (@ATOP_lo rc) as AL.
    refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMallocTree.rpres_except_rw_cells
              (fun a => ~ (bv_unsigned spk <= a < bv_unsigned sp)) m m' _ _ _ FR _).
    - intros a Ha Hn.
      exact (RP a Ha ltac:(left; lia)
               ltac:(intros [Hx|Hx]; [exact (Hn (HX a Hx))| pose proof (rl1_xsys_below a Hx); lia])).
    - intros a Ha.
      change (Z.of_nat (cells_size [CB 16 j; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra])) with 80 in Ha. lia.
  Qed.

   
  Hypothesis H_G0IN : GzStateP.gz_in_heap (Lof d0 LBL0) g0 (LB ++ LBL0).
   
  Hypothesis H_PREB : forall (D T : Z) (m m' : mem) (st : PState) (d : DS) (LBL : list block) (ra' : word) (fc : bv 32),
    GzReadLoopInvU.ZCPREU D T m st d LB LBL ra' spk tp fc lo B ->
    (forall a, GzReadP.in_buf b len a -> GzCallConcU.gzc_rclientU (LB ++ LBL) (bv_unsigned spk) a) ->
    Frame.wmono PS m m' -> mem_inv PS m' ->
    (forall x : word, ~ GzReadP.in_buf b len (bv_unsigned x) -> m' x = m x) ->
    GzReadLoopInvU.ZCPREU D T m' st d LB LBL ra' spk tp fc lo B.

   
  Lemma rl1_inv_callee : GzReadLoopInvU.INV_CALLEE_stmt Dr d0 LB LBL0 ra sp tp lo B p g0 b len
                           s0 s1 s2 s3 s4 s5 s6 m1.
  Proof using H_ENTRY HDr PRE0 PRE1 H_G0IN H_PREB.
    intros m st d LBL fc g m' st' d' LBL' fc' g' Wc INV HRH BAP HW HWM CP BK LK OK HRH' Eself BREL Esc Ecf AM TK' MK'.
    destruct (rl1_inv_mem m st d LBL fc g INV) as (MI & RH & R1 & STK).
    destruct (rl1_inv_ids m st d LBL fc g INV) as (ND1 & LT1).
    destruct rl1_ids0 as (_ & LT0 & R0).
    pose proof (rl1_wc_xc m st d LBL fc g Wc INV HRH HW) as WXC.
    pose proof (rl1_inv_buf_client m st d LBL fc g INV) as BCL.
    pose proof (rl1_inv_ticks m st d LBL fc g INV) as [_ TKd].
    pose proof H_ENTRY as (_ & _ & _ & _ & _ & _ & _ & HB0 & HBL & _ & BX & _ & _ & BFP & _ & _ & _ & _ & _ & _ & BSTK & HT0
                         & _).
    destruct rl1_pre0_facts as (HAT & Hlo & _ & HS). pose proof rl1_spk_val as Ek. pose proof (@ATOP_lo rc) as AL.
    pose proof (rl1_state_listed m d LBL g HRH) as SB.
    assert (X2in : forall a, gzfp (Lof d LBL) p g a -> GzCallP.gz_in_blks (LB ++ LBL) a)
      by (intros a Ha; exact (rl1_in_blks_app_l LB LBL a (rl1_fp_listed d LBL g a SB Ha))).
    assert (NDL1 : List.NoDup (map blk_id LBL)).
    { pose proof (GzBmapLawsInstP.rheap_nodup_U st (LB ++ LBL) m RH) as NDA.
      rewrite map_app in NDA. exact (NoDup_app_remove_l _ _ NDA). }
    pose proof (rl1_lkeeph d d' LBL LBL' (gzfp (Lof d LBL) p g) R1 BK LK ND1) as LKH.
    pose proof CP as CP0. destruct CP0 as [DP2 [XP2 [ND2 ID2]]].
    destruct DP2 as (MI2 & STK2 & AUX2 & RH2 & LR2 & RP2 & SC2 & ER2 & SCH2 & LV2).
    pose proof INV as INV0.
    destruct INV0 as (P1 & CPc & I8 & LK0 & FP & FR & AN & MK & TK & BK0).
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj TK' _))))))))).
    -  
      intros D T ra' HD0 HD HT0' HT Hra.
      set (mm := rl1_mix m m').
      assert (P_m : GzReadLoopInvU.ZCPREU (Dr - 80) 0 m st d LB LBL ra' spk tp fc lo B).
      { apply (P1 (Dr - 80) 0 ra'); [lia| lia| lia| | exact Hra].
        unfold GzReadPW2.GZREAD_TICKS_W, GzReadP.GZREAD_TICKS_S in *. lia. }
      assert (WMmm : Frame.wmono PS m mm).
      { intros x Hx. destruct (rl1_in_buf_dec (bv_unsigned x)) as [Hb|Hb].
        - rewrite (rl1_wview_eq m' mm x (rl1_mix_in m m' x Hb)). intros Hn.
          assert (NW : ~ Wc (bv_unsigned x)).
          { intros Hw. apply (HWM (bv_unsigned x) Hb Hw). rewrite (Nodes.wa_unsigned_id x). exact Hn. }
          pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R. change (2 ^ Z.of_N 64) with (2^64) in R.
          destruct (RP2 (bv_unsigned x) ltac:(lia) (BCL _ Hb)) as [_ W2].
          + intros [Hw|Hx']; [exact (NW Hw)| exact (BX _ Hb Hx')].
          + rewrite (Nodes.wa_unsigned_id x) in W2. exact (W2 Hx Hn).
        - rewrite (rl1_wview_eq m mm x (rl1_mix_out m m' x Hb)). exact Hx. }
      assert (MImm : mem_inv PS mm).
      { intros x v Hv. unfold mm in Hv. destruct (rl1_in_buf_dec (bv_unsigned x)) as [Hb|Hb].
        - rewrite (rl1_mix_in m m' x Hb) in Hv. exact (MI2 x v Hv).
        - rewrite (rl1_mix_out m m' x Hb) in Hv. exact (MI x v Hv). }
      pose proof (H_PREB (Dr - 80) 0 m mm st d LBL ra' fc P_m BCL WMmm MImm (fun x Hx => rl1_mix_out m m' x Hx)) as P_mm.
      assert (POSTmm : GzReadLoopInvU.ZCPOSTCU spk tp LB LBL (gzfp (Lof d LBL) p g) lo mm st' d' m' LBL' fc' B).
      { split; [| exact (conj XP2 (conj ND2 ID2))].
        unfold GzCallP.gz_dpost.
        refine (conj MI2 (conj STK2 (conj AUX2 (conj RH2 (conj LR2 (conj _ (conj SC2 (conj ER2 (conj SCH2 LKH))))))))).
        intros a Ha HC HX.
        destruct (rl1_in_buf_dec a) as [Hb|Hb].
        - assert (E : mm (wa a) = m' (wa a)) by (unfold mm; apply rl1_mix_in; rewrite (rl1_wa_val a Ha); exact Hb).
          split; [symmetry; exact E|]. rewrite (rl1_wview_eq m' mm (wa a) E). intros H; exact H.
        - assert (E : mm (wa a) = m (wa a)) by (unfold mm; apply rl1_mix_out; rewrite (rl1_wa_val a Ha); exact Hb).
          destruct (RP2 a Ha HC) as [E2 W2].
          + intros [Hw|Hx]; [destruct (HW a Hw) as [Hf|Hb']; [exact (HX (or_introl Hf))| exact (Hb Hb')]|
                             exact (HX (or_intror Hx))].
          + split; [rewrite E; exact E2|]. rewrite (rl1_wview_eq m mm (wa a) E). exact W2. }
      exact (GzReadCallKitU.zpre_nextU (Dr - 80) 0 D T mm st d LB LBL ra' ra' spk tp fc lo B (gzfp (Lof d LBL) p g)
               st' d' m' LBL' fc' P_mm POSTmm X2in ltac:(lia) Hra Esc Ecf AM HT).
    -  
      apply (GzReadCallKitU.cpost_shrinkU spk tp LB LBL0 LBL' Xc Wc lo B m1 m' st' d' fc'
               (GzReadCallKitU.cpost_transU spk tp LB LBL0 LBL LBL' Xc Wc lo B m1 m m' st st' d d' fc fc' CPc CP)).
      intros a Ha. left. exact (WXC a Ha).
    -  
      intros k Hk. destruct (I8 k Hk) as [HkL|HA]; [| right; exact HA].
      destruct (LKH k HkL) as [HkL'|HF]; [left; exact HkL'| right].
      intros a Ha. left. destruct (FP a (HF a Ha)) as [F0|NI]; [exact F0|].
      exfalso. apply NI. exists k. split; [apply in_or_app; right; exact Hk| exact Ha].
    -  
      exact (GzKeepSeqP.gz_lkeep_trans d0 d d' LBL0 LBL LBL' LK0 LK OK LT0 AN R0 R1 NDL1).
    -  
      intros a Ha.
      destruct (GzFpResultU.gz_fp_keepU st' d d' LB LBL LBL' m' p g g' (gzfp (Lof d LBL) p g) RH2 R1 ND1 LR2 ND2 LKH BK
                  (conj LT1 ND1) Eself BREL a Ha) as [H1|[H1|H1]].
      + exact (FP a H1).
      + exact (FP a H1).
      + destruct (GzFpResultInstP.in_blks_dec (LB ++ LBL0) a) as [(k0 & Hk0 & Ha0)|Hn]; [| right; exact Hn].
        apply in_app_or in Hk0. destruct Hk0 as [Hk0|Hk0].
        * exfalso. apply H1. exists k0. split; [apply in_or_app; left; exact Hk0| exact Ha0].
        * destruct (I8 k0 Hk0) as [HkL|HXc].
          -- exfalso. apply H1. exists k0. split; [apply in_or_app; right; exact HkL| exact Ha0].
          -- destruct (HXc a Ha0) as [He|[_ HnL]]; [left; exact He|].
             exfalso. apply HnL. exists k0. split; [exact Hk0| exact Ha0].
    -  
      refine (rl1_frame_kept2 (LB ++ LBL) Wc m m' RP2 _ FR).
      intros a Ha. destruct (HW a Ha) as [Hf|Hb].
      + pose proof (rl1_heap_below st (LB ++ LBL) m a RH (X2in a Hf)). lia.
      + pose proof (BSTK a Hb). lia.
    -  
      lia.
    -  
      intros b0 I0 I2.
      assert (I1 : In b0 (gz_blks g)).
      { destruct (BREL b0 I2) as [H|H]; [exact H|].
        exfalso. destruct H_G0IN as (_ & HIN & _). destruct (HIN b0 I0) as (k & Ek0 & _).
        pose proof (GzFpResultInstP.bmap_key _ LBL0 b0 k Ek0) as Hkey.
        rewrite Forall_forall in LT0. apply in_map_iff in Hkey. destruct Hkey as ([x e] & Ex & Hx). cbn in Ex. subst x.
        pose proof (LT0 _ Hx) as Hlt. cbn in Hlt. lia. }
      rewrite (MK' b0 I1 I2). exact (MK b0 I0 I1).
    -  
      intros x e L0. destruct (BK0 x e L0) as [Ld|HX]; [| right; exact HX].
      destruct (BK x e Ld) as [Ld'|HX2]; [left; exact Ld'| right].
      intros k Hk Eid a Ha.
      destruct (I8 k Hk) as [HkL|HA].
      + destruct (FP a (HX2 k HkL Eid a Ha)) as [He|Hn]; [exact He|].
        exfalso. apply Hn. exists k. split; [apply in_or_app; right; exact Hk| exact Ha].
      + destruct (HA a Ha) as [He|[_ HnL]]; [exact He|].
        exfalso. apply HnL. exists k. split; [exact Hk| exact Ha].
  Qed.
End Inv1b.
