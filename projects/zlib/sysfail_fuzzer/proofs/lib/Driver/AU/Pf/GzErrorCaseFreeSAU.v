(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzStateRebuildP GzOpenS ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFpZone AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzLeafStateAU GzLeafRebuildAU GzLeafKeepAU GzOpenSAU ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzFreeStepSAU GzFreeListSAU GzFreeRouteKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrNullAU GzErrorWalkSAU GzErrorNullKitSAU GzErrorCellsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrorFreeKitSAU GzErrorCaseNullSAU.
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

 
 
 
 
Lemma blk_lookup_remove_neA : forall (b x : N) (bl : list (N * (aptrA * Z))), x <> b ->
  ZHooksD.blk_lookup x (ZHooksD.blk_remove b bl) = ZHooksD.blk_lookup x bl.
Proof.
  intros b x bl NE. induction bl as [|[i e] bl IH]; cbn [ZHooksD.blk_remove]; [reflexivity|].
  destruct (N.eqb_spec i b) as [->|NI].
  - cbn [ZHooksD.blk_lookup]. destruct (N.eqb_spec b x) as [E|_]; [exfalso; exact (NE (eq_sym E))| reflexivity].
  - cbn [ZHooksD.blk_lookup]. destruct (i =? x)%N; [reflexivity| exact IH].
Qed.

Lemma nodup_app_lA : forall {T : Type} (l l' : list T), List.NoDup (l ++ l') -> List.NoDup l.
Proof.
  intros T l l'. induction l as [|x l IH]; intros H; [constructor|].
  cbn [app] in H. inversion H as [|y z NI ND]; subst.
  constructor; [intros Hin; apply NI; apply in_or_app; left; exact Hin| exact (IH ND)].
Qed.

Lemma nodup_app_rA : forall {T : Type} (l l' : list T), List.NoDup (l ++ l') -> List.NoDup l'.
Proof.
  intros T l l'. induction l as [|x l IH]; intros H; [exact H|].
  cbn [app] in H. inversion H as [|y z NI ND]; subst. exact (IH ND).
Qed.

Lemma nodup_map_eqA : forall {T U : Type} (f : T -> U) (l : list T) (x y : T),
  List.NoDup (map f l) -> In x l -> In y l -> f x = f y -> x = y.
Proof.
  intros T U f l x y. induction l as [|z l IH]; intros ND Hx Hy E; [destruct Hx|].
  cbn [map] in ND. inversion ND as [|w v NI ND']; subst.
  destruct Hx as [<-|Hx]; destruct Hy as [<-|Hy].
  - reflexivity.
  - exfalso. apply NI. rewrite E. apply in_map. exact Hy.
  - exfalso. apply NI. rewrite <- E. apply in_map. exact Hx.
  - exact (IH ND' Hx Hy E).
Qed.

 
Lemma hb_ids_to_ablockSA : forall (L : list ablk3) (FK : list ablock),
  ABase.hb_ids (map GzCallAU.to_ablockS L ++ FK) = map (fun k : ablk3 => fst (fst k)) L ++ ABase.hb_ids FK.
Proof.
  intros L FK. induction L as [|k L IH]; [reflexivity|].
  cbn [map app]. unfold ABase.hb_ids in *. cbn [flat_map]. rewrite IH. reflexivity.
Qed.

 
Lemma lbl_one_ptrA : forall (LB LBL : list ablk3) (FK : list ablock) (k k' : ablk3),
  List.NoDup (ABase.hb_ids (GzCallAU.gz_blocksA LB LBL FK)) -> In k LBL -> In k' LBL ->
  fst (fst k) = fst (fst k') -> k = k'.
Proof.
  intros LB LBL FK k k' ND Hk Hk' E. unfold GzCallAU.gz_blocksA in ND.
  rewrite hb_ids_to_ablockSA, map_app in ND.
  apply nodup_app_lA in ND. apply nodup_app_rA in ND.
  exact (nodup_map_eqA (fun k0 : ablk3 => fst (fst k0)) LBL k k' ND Hk Hk' E).
Qed.

Lemma gecf_afree_pos : 0 < ABase.AFREE_STACK.
Proof. unfold ABase.AFREE_STACK. lia. Qed.

Section GzErrorCaseFreeSAU.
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
  Variable GZERROR_DEPTH_SA : Z.

  #[local] Abbreviation cpreS :=
    (@GzOpenSAU.cpreA rc AHEAPS sched_rep rauxv_okA sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS
       atraces_okS aresv_okS).
  #[local] Abbreviation postD :=
    (@GzOpenSAU.gz_error_postDA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA rt_cellsS
       glob_shzS gz_defrep gz_infrep GZERROR_DEPTH_SA).
  #[local] Abbreviation repA := (GzLeafStateAU.gzrepA gz_defrep gz_infrep).
  #[local] Abbreviation bmapA := LibBlkMapA.bmapA.

   
  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L2 : GzCallAU.GZA_ERRNO_CELL psegsAUS errno_preA errno_addrA.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallAU.GZA_AHEAP_FP AHEAPS.
  Hypothesis L6 : GzCallAU.GZA_RT_SHBASE psegsAUS rt_cellsS.
   
  Hypothesis W_AHEAP : @GzCallAU.GZA_AHEAP_WR rc psegsAUS AHEAPS.
  Hypothesis W_RAUXV : @GzCallAU.GZA_RAUXV_WR rc psegsAUS AHEAPS rauxv_okA.
  Hypothesis W_SCHED : @GzCallAU.GZA_SCHED_WR rc psegsAUS AHEAPS sched_rep.
  Hypothesis W_SYS : @GzCallAU.GZA_SYS_WR rc psegsAUS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : @GzCallAU.GZA_ERRNO_WR rc psegsAUS AHEAPS errno_addrA RATPA.
  Hypothesis W_RT : @GzCallAU.GZA_RT_WR rc psegsAUS AHEAPS rt_cellsS.
  Hypothesis W_GLOB : @GzCallAU.GZA_GLOB_WR rc psegsAUS AHEAPS glob_shzS.
  Hypothesis W_STKSH : @GzCallAU.GZA_STKSH_WR rc psegsAUS AHEAPS.
  Hypothesis W_APRES : @GzCallAU.GZA_APRES_WR rc psegsAUS apresS.
   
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
  Hypothesis S_BLOCKS : GzCallAU.GZA_SCHED_BLOCKS sched_rep.
   
  Hypothesis FDK : GzLeafKeepAU.GZA_DEFREP_HEAP_KEEP gz_defrep.
  Hypothesis FIK : GzLeafKeepAU.GZA_INFREP_HEAP_KEEP gz_infrep.
   
  Hypothesis H_ROWE : forall L : alayout, atraces_okS L ->
    In [ABase.AFREE_PC; AddrAUS.f_gz_error + 144] (ABase.al_U L).
  Hypothesis HDEPTH : 80 + ABase.AFREE_STACK <= GZERROR_DEPTH_SA.

   
   
   
  Definition release_effects (sp tp : word) (fc : bv 32) L RNG LB LBL FK lo B p g m (d : DSA) (b : N)
    (g' : gzst) (st' : PStateA) (RNG' : footprint) (m' : mem) : Prop :=
    let d' := DState.sd_blocks d (ZHooksD.blk_remove b (DState.d_blocks d)) in
    let LBL' := LibBlkMapA.lremA b (DState.d_blocks d) LBL in
    let X := GzOpenSAU.gz_error_xA (bmapA (DState.d_blocks d) LBL) p g in
    @GzOpenSAU.cpostA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
      rt_cellsS glob_shzS GZERROR_DEPTH_SA sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc B RNG'
    /\ GzCallAU.gz_bkeepA d d' LBL X /\ GzCallAU.gz_lkeepA d d' LBL LBL'
    /\ repA m' (bmapA (DState.d_blocks d') LBL') p g'
    /\ GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d') LBL') g' LBL'
    /\ GzOpenSAU.gz_error_lookup_keepA g d d'.

   
  Definition cleared_at_join
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 text : word) (F : bvmap 5 word) (fc : bv 32)
    (lo p actual : Z) (post : gzst * DSA -> PStateA -> footprint -> mem -> Prop)
    (r : gzst * DSA) (st' : PStateA) (RNG' : footprint) (ms : machine_state) : Prop :=
    exists (m' : mem) (j8 : list byte) (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
      ms = MS (mkR (Z_to_bv 64 (AddrAUS.f_gz_error + 144)) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 text
        (Z_to_bv 64 (p+120)) (Z_to_bv 64 p) (Z_to_bv 64 actual) (Z_to_bv 64 0) a3 a4 a5 a6 a7 (Z_to_bv 64 (p+128))
        (Z_to_bv 64 p) (Z_to_bv 64 SHB) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 16)) (Z_to_bv 64 actual) s7
        s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrAUS.f_gz_error + 164)) fc None m' (seg_rom psegsAUS)
      /\ rw_cells psegsAUS m' (bv_unsigned sp + -80) [CB 8 j8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
      /\ stk psegsAUS m' lo (bv_unsigned sp - 80)
      /\ rw_cells psegsAUS m' (p+128) [C8 (Z_to_bv 64 0)]
      /\ u8ro psegsAUS m' (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31)
      /\ post r st' RNG' m'.


   
  Lemma gecf_until :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (err : Z) (msg : option (list Z)) (lo B : Z)
           (b : N) (cut : bool) (actual : Z),
      gz_msg_freed g = Some b -> (msg = None \/ err = Z_MEM_ERROR) ->
      (if cut then err = gz_err g else actual = err) -> (if cut then True else msg = None -> bv_unsigned a2 = 0) ->
      bv_unsigned a2 <= ATOP ->
      bv_unsigned a0 = p -> 0 < p -> bv_signed a1 = actual -> gz_s32 err ->
      repA m (bmapA (DState.d_blocks d) LBL) p g ->
      GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
      cpreS GZERROR_DEPTH_SA GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      ImplA.implMDA RNG (GzOpenSAU.gz_error_zA RESV g err msg d) st
        (if cut then cleared_at_join ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a2 F fc lo p actual
           (fun r st' R m' => r = (GzErrorNullKitSAU.gzerr_nullA g err, DState.sd_blocks d (ZHooksD.blk_remove b (DState.d_blocks d)))
             /\ release_effects sp tp fc L RNG LB LBL FK lo B p g m d b (fst r) st' R m') else postD ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L RNG LB LBL FK lo B p g
           (bmapA (DState.d_blocks d) LBL) m d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gz_error) fc None m (seg_rom psegsAUS)).
  Proof.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc L RNG m st d LB LBL FK p g err msg lo B b cut actual EF Hc route Hq H2A Ha0 Hp Ha1 Herr Hrep HIH Hpre.
    destruct (GzErrorFreeKitSAU.gzerr_freedA g b EF) as ((s & Em) & HE0).
    set (g' := GzErrorNullKitSAU.gzerr_nullA g err).
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc0 & LL1 & LL2 & LL3 & LL4 & Hrg & Hrest & Hbf & Hmd & Hap & BLK).
    pose proof Hrest as Hrest0. destruct Hrest0 as (_ & _ & _ & Hmsg & _).
    unfold GzLeafStateAU.msg_okA in Hmsg. rewrite Em in Hmsg.
    destruct Hmsg as (_ & (km & Hkm & Hkma & _) & _ & _).
    destruct km as [[pm Am] nm]. cbn [LibBlkMapA.ab3_addr fst snd] in Hkma. subst Am.
     
    unfold GzOpenSAU.gz_error_zA.
    apply (proj2 (ZliftSKitA.zliftS_unfoldA (ModelA.amallocD RESV) ModelA.afreeD RNG _ ZHooksD.G0
                    (fun hk => GzErrorS.gz_error_h hk g err msg) d g' _ st _ _
                    (GzErrorFreeKitSAU.gzerr_free_runA ZHooksD.G0 g err msg d b EF Hc))).
    cbn [ZHooksS.gs_log rev app].
     
    pose proof Hs as (ks & Hks & Hka & Hkz).
    assert (INS : In ks LBL).
    { destruct HIH as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk0 & Hin0).
      rewrite Hks in Hk0. injection Hk0 as <-. exact Hin0. }
    pose proof Hpre as Hpre0. unfold GzOpenSAU.cpreA in Hpre0.
    destruct (GzErrNullAU.gze_entryAU AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                rt_cellsS glob_shzS atraces_okS aresv_okS ABase.AFREE_STACK GZERROR_DEPTH_SA L1 L3 L4 L6 HDEPTH
                gecf_afree_pos L RNG m st d LB LBL FK ra sp tp fc lo B p ks Hpre0 INS Hka Hkz)
      as (MI & ST & LO80 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof Hpre0 as Q0.
    destruct Q0 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                    (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct P15 as (F1 & _).
    destruct (L1 _ _ _ _ _ _ P6) as (SC & _ & LD6).
    unfold GzCallAU.GZA_PAGE in P9.
    pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO. pose proof gecf_afree_pos as AFP.
    assert (S47 : bv_unsigned sp <= 2 ^ 47) by lia.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    assert (ER0 : - 2 ^ 31 <= gz_err g < 2 ^ 31) by (unfold gz_ranges, gz_s32 in Hrg; tauto).
    assert (ER : - 2 ^ 31 <= err < 2 ^ 31) by (unfold gz_s32 in Herr; lia).
    assert (EN0 : gz_err g <> -4) by (unfold Z_MEM_ERROR in HE0; exact HE0).
    assert (Ea0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (Ea1 : a1 = Z_to_bv 64 actual) by (rewrite <- Ha1; symmetry; apply GzErrorCaseNullSAU.gea_wz_signedA).
    subst a0 a1.
    assert (KD : 0 <= 80 <= GZERROR_DEPTH_SA) by lia.
     
    pose proof (LibBlkMapA.bmapA_In _ _ _ _ Hkm) as INm.
    assert (INBm : In (GzCallAU.to_ablockS (pm, ma, nm)) (GzCallAU.gz_blocksA LB LBL FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact INm).
    destruct (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ P1 INBm) as (MB1 & MB2 & MB3).
    cbn [GzCallAU.to_ablockS ABase.ab_addr ABase.ab_size fst snd] in MB1, MB2, MB3.
    assert (I0 : 0 < ABase.AIMG_HI) by (vm_compute; reflexivity).
    assert (MA : 0 < ma < 2 ^ 64) by lia.
    assert (Hbne : b <> gz_self g) by exact (GzLeafStateAU.owned_not_selfA _ g p b Hap Hs (GzStateP.in_owned_msg g b s Em)).
    pose proof HIH as (ND & HIN & HINJ).
     
    set (cs := GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) in *.
    assert (SZC : Z.of_nat (cells_size cs) = 248)
      by (subst cs; cbn [GzStateP.gz_cells cells_size csize GzStateP.c4 GzStateP.c8]; lia).
    destruct (GzErrorCellsSAU.ge_cells_split psegsAUS m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                Hc0 LL1 LL2) as (_ & _ & _ & K3 & _ & K5 & _).
    pose proof BLK as (AL & _ & RV).
     
    apply GzFreeRouteKitAU.implMDA_prefixA.
    eapply (GzErrorWalkSAU.gea_entry_freeA RNG _ ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 p) (Z_to_bv 64 actual) a2 a3 a4 a5
              a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo p ma (gz_err g) eq_refl Hp ltac:(lia) MA ER0
              EN0 K5 K3 MI ST LO80 LOA FSTK FIMG SB BLK FPA SEP).
    intros m2 j8 MU1 WM1 MI2 ST2 FR2 C128a C120a SZ2. apply ExecF.evtF_done.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) = bv_unsigned sp - 80)
      by (rewrite unsigned_lit by lia; lia).
    assert (RAV : 4096 <= AddrAUS.f_gz_error + 144 < 2 ^ 47) by (vm_compute; split; [discriminate| reflexivity]).
    assert (URA : bv_unsigned (Z_to_bv 64 (AddrAUS.f_gz_error + 144)) = AddrAUS.f_gz_error + 144)
      by (apply unsigned_lit; lia).
    assert (WOK1 : GzCallAU.gz_wr_okA (GzCallAU.gz_blocksA LB LBL FK) lo (bv_unsigned sp)
                     [(bv_unsigned sp - 80, bv_unsigned sp)]).
    { unfold GzCallAU.gz_wr_okA. apply Forall_cons; [cbn [fst snd]; left; lia| apply Forall_nil]. }
    pose proof (W_AHEAP L RNG _ _ m m2 lo (bv_unsigned sp) _ P1 P9 S47 MU1 WM1 WOK1) as HA2.
    assert (Hc2 : rw_cells psegsAUS m2 p cs).
    { eapply rw_cells_transport; [exact Hc0 | exact MU1 | exact WM1 |]. rewrite SZC. cbn [disjoint_from].
      repeat split; try exact I; lia. }
    assert (KS1 : GzLeafRebuildAU.gz_stw_keepA (bmapA (DState.d_blocks d) LBL) p g m m2).
    { eapply GzFreeRouteKitAU.gz_stw_keep_munchA with (LBs := LB ++ LBL) (lo := lo) (sp := bv_unsigned sp);
        [exact MU1 | | exact (GzErrorCaseNullSAU.gecn_in_heap_appA _ g LB LBL HIH) | exact HB | exact Hap | exact RV
        | lia | lia | exact LOA].
      apply Forall_cons; [left; cbn [fst snd]; lia| apply Forall_nil]. }
     
    eapply (GzFreeStepSAU.gz_free_stepA AI RESV L RNG _ _ gp tp
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
              F fc m2 st d (GzCallAU.gz_blocksA LB LBL FK) b pm nm ma nm lo []).
    - exact (LibBlkMapKeepA.bmapA_lookup _ _ _ _ P2 Hkm).
    - exact HA2.
    - exact INBm.
    - exact MI2.
    - rewrite USP. exact ST2.
    - lia.
    - rewrite USP. lia.
    - exact X1.
    - reflexivity.
    - rewrite USP. lia.
    - rewrite USP. lia.
    - rewrite URA. exact (H_ROWE L X13).
    - exact F1.
    - rewrite URA. lia.
    - rewrite URA. unfold ABase.AFREE_PC. vm_compute. discriminate.
    - rewrite USP. revert X2. generalize (bv_unsigned sp). intros z Hz. Z.div_mod_to_equations. lia.
    - intros st' RNG' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m3 FPK SOE MI3 ST3 HPR HA3.
      rewrite USP in ST3, HPR.
      cbn [ZHooksD.replayD].
      match goal with |- ImplA.implMDA ?R _ ?s ?Q0 ?ms0 =>
        change (ExecF.evtF psegsAUS R
                  (Q0 (g',
                       ZliftSKitP.zexit
                         (ZHooksS.mkGS (DState.d_alloc_n d) (DState.d_sched32 d) (DState.d_cfg d)
                            (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)) [ZHooksD.ZF b])
                         (DState.sd_blocks d (ZHooksD.blk_remove b (DState.d_blocks d)))) s R) ms0)
      end.
      rewrite GzFreeRouteKitAU.zexit_blocksA.
      rewrite (ret_pc_even (AddrAUS.f_gz_error + 144) ltac:(lia) ltac:(vm_compute; reflexivity)).
       
      assert (SZF : Z.of_nat (cells_size [CB 8 j8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]) = 80)
        by reflexivity.
      edestruct GzFreeRouteKitAU.gz_free_m3A with (m := m) (m2 := m2) (m3 := m3)
        as (ELB & (ks' & Hks' & Hks2 & Hka' & Hkz') & Hc3 & FR3 & BLK3 & FPA3 & FSTK3 & FIMG3 & PB);
        try eassumption.
      pose proof HPR as HPRr. rewrite ELB in HPRr.
      pose proof HA3 as HA3r. rewrite ELB in HA3r.
      destruct (GzErrorCellsSAU.ge_cells_split psegsAUS m3 p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1
                  zr2 Hc3 LL1 LL2) as (T0 & T1 & T2 & T3 & T4 & T5 & T6).
       
      eapply (GzErrorWalkSAU.gea_from_freeA RNG' _ (Z_to_bv 64 (AddrAUS.f_gz_error + 144))
                (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0' t1' t2' a2 (Z_to_bv 64 (p + 120)) a0' a1' a2' a3' a4' a5'
                a6' a7' (Z_to_bv 64 SHB) (Z_to_bv 64 actual) s7 s8 s9 s10 s11 t3' t4' t5' t6' F fc m3 p (Z_to_bv 64 ma)
                Hp ltac:(lia) MI3 T5 BLK3 FPA3).
      intros m4 MU4 WM4 MI4 C128d SZ4.
      assert (BLK4 : gz_blkA m4 p).
      { split; [exact AL|]. split; [| exact RV]. unfold shz0. rewrite (nshz_248 p ltac:(lia) AL). unfold shadow_of.
        exact SZ4. }
      assert (ST4 : stk psegsAUS m4 lo (bv_unsigned sp - 80)).
      { eapply stk_transport_disjoint; [exact ST3 | exact MU4 | exact WM4 |]. cbn [disjoint_from].
        repeat split; try exact I; lia. }
      assert (FR4 : rw_cells psegsAUS m4 (bv_unsigned sp + -80)
                      [CB 8 j8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { eapply rw_cells_transport; [exact FR3 | exact MU4 | exact WM4 |]. rewrite SZF. cbn [disjoint_from].
        repeat split; try exact I; lia. }
      assert (C120c : rw_cells psegsAUS m4 (p + 120) [C4 (Z_to_bv 64 (gz_err g))]).
      { eapply rw_cells_transport; [exact T3 | exact MU4 | exact WM4 |]. cbn [disjoint_from].
        repeat split; try exact I; cbn; lia. }
      assert (finish : forall m',
        munch [(p + 120, p + 124)] m4 m' -> wmono psegsAUS m4 m' ->
        mem_inv psegsAUS m' -> stk psegsAUS m' lo (bv_unsigned sp) ->
        rw_cells psegsAUS m' (p + 120) [C4 (Z_to_bv 64 err)] ->
        u8ro psegsAUS m' (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) ->
        release_effects sp tp fc L RNG LB LBL FK lo B p g m d b g' st' RNG' m').
      { intros m' MU5 WM5 MI' ST' C120' SZ5.
         
        assert (MU35 : munch [(p + 128, p + 136); (p + 120, p + 124)] m3 m').
        { assert (S1 : sub_fp [(p + 128, p + 136)] [(p + 128, p + 136); (p + 120, p + 124)])
            by (intros x Hx; clear - Hx; cbn [outside] in Hx |- *; tauto).
          assert (S2 : sub_fp [(p + 120, p + 124)] [(p + 128, p + 136); (p + 120, p + 124)])
            by (intros x Hx; clear - Hx; cbn [outside] in Hx |- *; tauto).
          exact (munch_trans _ _ _ _ (munch_weaken _ _ _ _ S1 MU4) (munch_weaken _ _ _ _ S2 MU5)). }
        pose proof (wmono_trans _ _ _ _ WM4 WM5) as WM35.
         
        assert (SZ0 : Z.of_nat (cells_size (firstn 6 cs)) = 32) by (subst cs; reflexivity).
        assert (SZ2' : Z.of_nat (cells_size (firstn 16 (skipn 7 cs))) = 80) by (subst cs; reflexivity).
        assert (SZ6 : Z.of_nat (cells_size (skipn 26 cs)) = 112) by (subst cs; reflexivity).
        assert (U0 : rw_cells psegsAUS m' p (firstn 6 cs)).
        { eapply rw_cells_transport; [exact T0 | exact MU35 | exact WM35 |]. rewrite SZ0. cbn [disjoint_from].
          repeat split; try exact I; lia. }
        assert (U1 : rw_cells psegsAUS m' (p + 32) [C8 (Z_to_bv 64 pa)]).
        { eapply rw_cells_transport; [exact T1 | exact MU35 | exact WM35 |]. cbn [disjoint_from].
          repeat split; try exact I; cbn; lia. }
        assert (U2 : rw_cells psegsAUS m' (p + 40) (firstn 16 (skipn 7 cs))).
        { eapply rw_cells_transport; [exact T2 | exact MU35 | exact WM35 |]. rewrite SZ2'. cbn [disjoint_from].
          repeat split; try exact I; lia. }
        assert (U4 : rw_cells psegsAUS m' (p + 124) [CB 4 pad2]).
        { eapply rw_cells_transport; [exact T4 | exact MU35 | exact WM35 |]. cbn [disjoint_from].
          repeat split; try exact I; cbn; lia. }
        assert (U5 : rw_cells psegsAUS m' (p + 128) [C8 (Z_to_bv 64 0)]).
        { eapply rw_cells_transport; [exact C128d | exact MU5 | exact WM5 |]. cbn [disjoint_from].
          repeat split; try exact I; cbn; lia. }
        assert (U6 : rw_cells psegsAUS m' (p + 136) (skipn 26 cs)).
        { eapply rw_cells_transport; [exact T6 | exact MU35 | exact WM35 |]. rewrite SZ6. cbn [disjoint_from].
          repeat split; try exact I; lia. }
        assert (CN : rw_cells psegsAUS m' p
                       (GzStateP.gz_cells g' pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
        { subst cs g'.
          exact (GzErrorCellsSAU.ge_cells_join psegsAUS m' p g (GzErrorNullKitSAU.gzerr_nullA g err) pa ma 0 ia oa nx st0 jk
                   hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                   (GzErrorCellsSAU.ge_cells_errmsg g err GzNoMsg pa ma 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1
                      zr2)
                   LL1 U0 U1 U2 C120' U4 U5 U6). }
         
        assert (INBs' : In (GzCallAU.to_ablockS ks')
                          (GzCallAU.gz_blocksA LB (LibBlkMapA.lremA b (DState.d_blocks d) LBL) FK))
          by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right;
              exact (LibBlkMapA.bmapA_In _ _ _ _ Hks')).
        assert (XB : forall a, ma <= a < ma + nm -> GzOpenSAU.gz_error_xA (bmapA (DState.d_blocks d) LBL) p g a).
        { intros a Ha. unfold GzOpenSAU.gz_error_xA. right. right. exists b. split; [exact EF|].
          exists b, (pm, ma, nm). split; [left; reflexivity|]. split; [exact Hkm|].
          cbn [LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd]. lia. }
        assert (FW1 : Forall (fun iv => (lo <= fst iv /\ snd iv <= bv_unsigned sp)
                                        \/ (forall a, fst iv <= a < snd iv ->
                                              GzOpenSAU.gz_error_xA (bmapA (DState.d_blocks d) LBL) p g a))
                        [(bv_unsigned sp - 80, bv_unsigned sp)]).
        { apply Forall_cons; [cbn [fst snd]; left; lia| apply Forall_nil]. }
        assert (WOK3 : GzCallAU.gz_wr_okA (GzCallAU.gz_blocksA LB (LibBlkMapA.lremA b (DState.d_blocks d) LBL) FK) lo
                         (bv_unsigned sp) [(p + 128, p + 136); (p + 120, p + 124)]).
        { unfold GzCallAU.gz_wr_okA.
          apply Forall_cons; [cbn [fst snd]; right; exists ks'; split; [exact INBs' | lia]|].
          apply Forall_cons; [cbn [fst snd]; right; exists ks'; split; [exact INBs' | lia]|].
          apply Forall_nil. }
        assert (FW3 : Forall (fun iv => (lo <= fst iv /\ snd iv <= bv_unsigned sp)
                                        \/ (forall a, fst iv <= a < snd iv ->
                                              GzOpenSAU.gz_error_xA (bmapA (DState.d_blocks d) LBL) p g a))
                        [(p + 128, p + 136); (p + 120, p + 124)]).
        { unfold GzOpenSAU.gz_error_xA.
          apply Forall_cons; [cbn [fst snd]; right; intros a Ha; right; left; lia|].
          apply Forall_cons; [cbn [fst snd]; right; intros a Ha; left; lia|].
          apply Forall_nil. }
         
        assert (KS3 : GzLeafRebuildAU.gz_stw_keepA (bmapA (DState.d_blocks d) LBL) p g m3 m').
        { eapply GzFreeRouteKitAU.gz_stw_keep_munchA with (LBs := LB ++ LBL) (lo := lo) (sp := bv_unsigned sp);
            [exact MU35 | | exact (GzErrorCaseNullSAU.gecn_in_heap_appA _ g LB LBL HIH) | exact HB | exact Hap
            | exact RV | lia | lia | exact LOA].
          unfold GzStateP.gz_state_w.
          apply Forall_cons; [cbn [fst snd]; right; intros a Ha; lia|].
          apply Forall_cons; [cbn [fst snd]; right; intros a Ha; lia|].
          apply Forall_nil. }
        assert (AK : forall b0, In b0 (gz_blks g') -> b0 <> b /\ In b0 (gz_blks g))
          by (intros b0 H0; exact (GzErrorFreeKitSAU.gzerr_free_keptA g err b s b0 Em ND H0)).
        assert (OWN : forall b0, In b0 (GzStateBlkA.gz_ownedA g') -> b0 <> b /\ In b0 (GzStateBlkA.gz_ownedA g)).
        { intros b0 H0.
          assert (Hb' : In b0 (gz_blks g'))
            by (change (gz_blks g') with (gz_self g' :: GzStateBlkA.gz_ownedA g'); right; exact H0).
          destruct (AK b0 Hb') as (NE & Hin). split; [exact NE|].
          change (gz_blks g) with (gz_self g :: GzStateBlkA.gz_ownedA g) in Hin.
          destruct Hin as [E|Hin]; [| exact Hin]. exfalso.
          pose proof (GzErrorFreeKitSAU.gzerr_free_nodupA g err b s Em ND) as ND'.
          pose proof (GzFreeListSAU.NoDup_mid_neS _ [] (GzStateBlkA.gz_ownedA g') (gz_self g') b0 ND' H0) as NS.
          apply NS. rewrite <- E. reflexivity. }
        edestruct GzFreeRouteKitAU.gz_free_keepA with (m := m) (m2 := m2) (m3 := m3) (m' := m') as (WK & KP);
          try eassumption.
        assert (EBk : forall X, DState.d_blocks (DState.sd_blocks d X) = X) by (intros X; destruct d; reflexivity).
        assert (LEQ : forall b0, b0 <> b ->
                  bmapA (ZHooksD.blk_remove b (DState.d_blocks d)) (LibBlkMapA.lremA b (DState.d_blocks d) LBL) b0
                  = bmapA (DState.d_blocks d) LBL b0)
          by (intros b0 Hne; exact (LibBlkMapA.bmapA_rem b _ LBL b0 P3 Hne P2)).
        unfold release_effects. cbv zeta. rewrite !EBk.
        split.
        { unfold GzOpenSAU.cpostA.
          eapply GzFreeRouteKitAU.gz_free_callpostA with (m2 := m2) (m3 := m3)
            (W1 := [(bv_unsigned sp - 80, bv_unsigned sp)]) (W3 := [(p + 128, p + 136); (p + 120, p + 124)]);
            eassumption. }
        split.
        { unfold GzCallAU.gz_bkeepA. intros x e Hx. rewrite EBk.
          destruct (N.eq_dec x b) as [E|Hne].
          - subst x. right. intros k Hk Hpk a Ha.
            pose proof (LibBlkMapKeepA.bmapA_lookup _ _ _ _ P2 Hkm) as Lb. rewrite Lb in Hx. injection Hx as <-.
            cbn [fst] in Hpk.
            assert (Ek : k = (pm, ma, nm)).
            { apply (lbl_one_ptrA LB LBL FK k (pm, ma, nm) (AMalloc_iface.AI_hb_ids AI _ _ _ _ _ P1) Hk INm).
              cbn [fst]. exact Hpk. }
            subst k. cbn [LibBlkMapA.ab3_addr LibBlkMapA.ab3_size fst snd] in Ha. exact (XB a Ha).
          - left. rewrite (blk_lookup_remove_neA b x _ Hne). exact Hx. }
        split.
        { unfold GzCallAU.gz_lkeepA. intros x e k H1 H2 Hk. rewrite EBk in H2.
          destruct (N.eq_dec x b) as [E|Hne].
          - subst x. rewrite (GzFreeRouteKitAU.blk_lookup_remove_noneA b _ P3) in H2. discriminate H2.
          - apply (LibBlkMapA.bmapA_In (ZHooksD.blk_remove b (DState.d_blocks d)) _ x). rewrite (LEQ x Hne). exact Hk. }
        split.
        { apply (GzLeafKeepAU.gzrepA_rebuild_dropK gz_defrep gz_infrep m m' _ _ p g g' pa 0 ia oa nx st0 jk hw ef rs fn
                   ni no ao pad1 pad2 zr1 zr2 FDK FIK Hrep (GzErrorNullKitSAU.gzerr_null_sameA g err)).
          - intros b0 [E|H0]; apply LEQ.
            + subst b0. intros E. apply Hbne. symmetry. exact E.
            + apply (AK b0).
              change (gz_blks g') with (gz_self g' :: GzStateBlkA.gz_ownedA g'). right. exact H0.
          - exact (GzErrorFreeKitSAU.gzerr_free_restA gz_defrep gz_infrep m _ p g err pa ma ia oa Hrest).
          - exact (GzErrorNullKitSAU.gzerr_null_rangesA g err Hrg Herr).
          - exact Hbf.
          - exact Hmd.
          - exact LL1.
          - exact LL2.
          - exact LL3.
          - exact LL4.
          - exact WK.
          - exact KP.
          - exact CN. }
        split.
        { destruct (GzErrorFreeKitSAU.gzerr_free_blks_msgA g err b s Em) as (E1 & E2).
          split; [exact (GzErrorFreeKitSAU.gzerr_free_nodupA g err b s Em ND)|].
          split.
          - intros b0 H0. destruct (AK b0 H0) as (Hne & Hin0). destruct (HIN b0 Hin0) as (k & Hk & _).
            exists k. split; [rewrite (LEQ b0 Hne); exact Hk|].
            apply (LibBlkMapA.bmapA_In (ZHooksD.blk_remove b (DState.d_blocks d)) _ b0). rewrite (LEQ b0 Hne). exact Hk.
          - intros b1 b2 k1 k2 H1 H2 Hk1 Hk2 Ef. destruct (AK b1 H1) as (N1 & I1). destruct (AK b2 H2) as (N2 & I2).
            rewrite (LEQ b1 N1) in Hk1. rewrite (LEQ b2 N2) in Hk2. exact (HINJ b1 b2 k1 k2 I1 I2 Hk1 Hk2 Ef). }
        unfold GzOpenSAU.gz_error_lookup_keepA. intros x e Hx Hnf. rewrite EBk.
        assert (Hne : x <> b) by (intros E; apply Hnf; rewrite E; exact EF).
        rewrite (blk_lookup_remove_neA b x _ Hne). exact Hx. }
      destruct cut.
      + cbn in route. subst err. apply ExecF.evtF_done.
        unfold cleared_at_join. exists m4, j8, t0',t1',t2',a3',a4',a5',a6',a7',t3',t4',t5',t6'.
        split; [reflexivity|]. split; [exact FR4|]. split; [exact ST4|].
        split; [exact C128d|]. split; [exact SZ4|]. split; [reflexivity|].
        eapply finish; try first [assumption|apply munch_refl|apply wmono_refl].
        pose proof FR4 as frame4. pose proof ST4 as low4.
        release_frame frame4 low4 (bv_unsigned sp). exact low4.
      + cbn in route, Hq. subst actual.
        assert (HC : err = -4 \/ bv_unsigned a2 = 0).
        { destruct Hc as [E|E]; [right; exact (Hq E)|left; rewrite E; reflexivity]. }
        eapply (GzErrorWalkSAU.gea_set_retA RNG' _ (Z_to_bv 64 (AddrAUS.f_gz_error + 144)) sp gp tp t0' t1' t2' a2
                  (Z_to_bv 64 p) (Z_to_bv 64 0) a3' a4' a5' a6' a7' (Z_to_bv 64 (p + 128)) (Z_to_bv 64 p)
                  (Z_to_bv 64 (Z.shiftr p 3 + SHB + 16)) (Z_to_bv 64 err) s7 s8 s9 s10 s11 t3' t4' t5' t6'
                  ra s0 s1 s2 s3 s4 s5 s6 s7 j8 F fc m4 lo p err (Z_to_bv 64 (gz_err g))
                  Hp ltac:(lia) ER HC MI4 ST4 FR4 LO80 LOA S47 FSTK3 C120c BLK4 FPA3 SEP).
        intros m' MU5 WM5 MI' ST' C120' SZ5. apply ExecF.evtF_done.
        unfold GzOpenSAU.gz_error_postDA. exists F, fc. split; [intros k _; reflexivity|].
        unfold GzOpenSAU.gz_error_postCA. cbv beta iota.
        exists t0', t1', t2', (Z_to_bv 64 p), (Z_to_bv 64 err), (Z_to_bv 64 (-4)), a3', a4', a5', a6', a7', t3', t4', t5',
               t6', m', (LibBlkMapA.lremA b (DState.d_blocks d) LBL). split; [reflexivity|].
        eapply finish; eassumption.
  Qed.

  Lemma gecf_routeA :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (err : Z) (msg : option (list Z)) (lo B : Z)
           (b : N),
      gz_msg_freed g = Some b -> (msg = None \/ err = Z_MEM_ERROR) -> (msg = None -> bv_unsigned a2 = 0) ->
      bv_unsigned a2 <= ATOP ->
      bv_unsigned a0 = p -> 0 < p -> bv_signed a1 = err -> gz_s32 err ->
      repA m (bmapA (DState.d_blocks d) LBL) p g ->
      GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) LBL) g LBL ->
      cpreS GZERROR_DEPTH_SA GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      ImplA.implMDA RNG (GzOpenSAU.gz_error_zA RESV g err msg d) st
        (postD ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L RNG LB LBL FK lo B p g
           (bmapA (DState.d_blocks d) LBL) m d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gz_error) fc None m (seg_rom psegsAUS)).
  Proof.
    intros. eapply (gecf_until ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      F fc L RNG m st d LB LBL FK p g err msg lo B b false err); first [eassumption|reflexivity].
  Qed.
End GzErrorCaseFreeSAU.
