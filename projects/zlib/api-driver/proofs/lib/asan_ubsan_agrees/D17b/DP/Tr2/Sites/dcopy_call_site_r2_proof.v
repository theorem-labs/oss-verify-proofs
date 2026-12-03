(*           for        (claim                       ; sites/dcopy_call_site_r2.TAKEN; R3.4,    )            (api r2          PLAIN,
   lps         ): THE PROOF of the site                                    (         ,         ) at the instance
   librep := Tr2/LibRepP.librepP srep_def srep_inf trep tfp, hp := LibRepP.hpP. Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.dcopy_call_site_r2_proof.
   The word-for-word TWIN of          's icopy_call_site_r2_proof (                                            ),       's request:
   the same Section, the same steps; the deflate side is the 11-15 arm proof w2 D17b/DP/Sp/P_dcopyO.v (      ), l.440-606 and
   l.654-660, the part between the alloc's grant and deflateCopy's return. BlkApi.blk_copy_run is proved here (   ; BlkApi's
   cone reaches the 11-15 ArmStmtU and cannot build on r2). Its r2 simplification is          's: the site's pre
   [zinl_grantP] already carries the grant, so the 11-15 PA_grow2.minvc_close_grow2P step (l.440-450, opened at l.458-461) is
   replaced by its result: librepPx at the grown D-state over the old list (Tr2/LibRepP.lrx_vm).
   Differences from the icopy twin, and only these: ZD_COPY :                                    srep_def (11-15 P_dcopyO.v l.153)
   in place of ZI_COPY, applied with the 11-15 premise list of l.512-539; the slot's K_DEF / ZO_def z ds; the source's block fact
   (LibRepP.lux_slot_blk, l.501-503) and the copy's (BlkApi.blk_copy_run, l.598) for pend_laws' K_DEF filing law; the copy's
   table agreement zt_obj_ok by LibRepP.zt_slot_ok_def_keep + A_deffU.dho_hpk (l.596-597).
   THE SECTION (closed: each item becomes a premise of dcopy_call_site_r2_proof, in this order), as the icopy twin:
   - the 11-15 Section laws of P_dcopyO.v l.138-146: srep_def_frame, srep_inf_frame, trep_frame, trep_fp, trep_arena;
   - the premises of       's A_hputLP.pend_laws_librepPend (the     instance law): srep_def_map, srep_inf_map (11-15
     A_hputLP.v l.164-167), AM_KILL_DEFX, AM_KILL_INFX (l.248-251);
   - the contract (     it stays a premise): ZD_COPY : Tr2/Sp/ZdStmt2DP.deflateCopy_stmtP srep_def (11-15 P_dcopyO.v l.153). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateCarrier InflateCarrier14 InflateCarDef InflateCarReq Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateHpk.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP RDriver_facts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require BudApi.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require P_zleaf.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmtDP ZdStmt2DP PA_zsite.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import PA_fr_lib PA_lib PA_minv PA_hnO A_closeXP A_hputLP A_pendCP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec ArmKitP DslMonad DslPrimD DslZlibD LibInvD ZHooksD ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import zinl_mallocO_r2 zinl_grantO_r2 PendRep_r2 dcopy_call_site_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import LibRepP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** RULING      the copy's block fact. 11-15 D17b/DslSpec/BlkApi.v:81 blk_copy_run, proved here because BlkApi cannot build
    on r2 (its import cone reaches the 11-15 ArmStmtU, which names AddrU.f_dsl_step:       STATUS       , CHANGES C5). Same
    statement; the proof is BlkApi's with its two row steps (D17b/DU/Zd/ZdRdiLf2U.lf2_of_lf4, ZdRdiSymLoU.symlo_of_sl4, whose
    modules reach the same cone) replaced by the two field-equality facts below over the built DU/Zd/ZdRdiBlkDefU predicates. *)
Lemma r_lf2_of_fields : forall s t : deflate_state,
  ds_last_flush t = ds_last_flush s -> ds_strstart t = ds_strstart s -> ds_block_start t = ds_block_start s ->
  ds_lookahead t = ds_lookahead s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiBlkDefU.r_lf2 s ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiBlkDefU.r_lf2 t.
Proof.
  intros s t E1 E2 E3 E4 LF. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiBlkDefU.r_lf2 in *. rewrite E1, E2, E3, E4. exact LF.
Qed.
Lemma r_symlo_of_fields : forall s t : deflate_state,
  ds_level t = ds_level s -> ds_sym_next t = ds_sym_next s -> ds_block_start t = ds_block_start s ->
  ds_strstart t = ds_strstart s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiBlkDefU.r_symlo s ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiBlkDefU.r_symlo t.
Proof.
  intros s t E1 E2 E3 E4 SL. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiBlkDefU.r_symlo in *. rewrite E1, E2, E3, E4. exact SL.
Qed.
Lemma blk_copy_run : forall {G} (hk : zhooks G) s g a g' dd,
  Api14.deflateCopy14_m hk s g = Prog.MRet (a, g') -> fst a = Some dd ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiBlkDefU.dsk_blk s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiBlkDefU.dsk_blk dd.
Proof.
  intros G hk s g a g' dd E Hs (LF & SL). unfold Api14.deflateCopy14_m in E. destruct (Deflate.deflateStateCheck s).
  { cbn in E. injection E as <- _. discriminate Hs. }
  unfold sbind in E. apply BudApi.prog_bind_ret in E as ([r0 g1] & _ & E). cbn [fst snd] in E.
  destruct r0 as [[b0 x0]|]; [| cbn in E; injection E as <- _; discriminate Hs].
  apply BudApi.prog_bind_ret in E as ([rw g2] & _ & E). cbn [fst snd] in E.
  apply BudApi.prog_bind_ret in E as ([rp g3] & _ & E). cbn [fst snd] in E.
  apply BudApi.prog_bind_ret in E as ([rh g4] & _ & E). cbn [fst snd] in E.
  apply BudApi.prog_bind_ret in E as ([rb g5] & _ & E). cbn [fst snd] in E.
  destruct rw as [[bw ?]|], rp as [[bp ?]|], rh as [[bh ?]|], rb as [[bb ?]|];
    try (cbn in E; injection E as <- _; injection Hs as <-;
         split; [apply (r_lf2_of_fields s); [reflexivity| reflexivity| reflexivity| reflexivity| exact LF]
                | apply (r_symlo_of_fields s); [reflexivity| reflexivity| reflexivity| reflexivity| exact SL]]);
    unfold sbind in E;
    repeat (apply BudApi.prog_bind_ret in E as ([? ?] & _ & E); cbn [fst snd] in E);
    cbn in E; injection E as <- _; discriminate Hs.
Qed.

Section DcopyCallSiteProof.
  Context {rc : runConstT}.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlib.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlib.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  (** the 11-15 Section laws (P_dcopyO.v l.138-146) *)
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (def_blks ds) a -> m' (wa a) = m (wa a)) -> srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (inf_blks st) a -> m' (wa a) = m (wa a)) -> srep_inf m' L HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis trep_arena : forall m t LA HA blk, trep m t LA HA -> (3 <= length LA)%nat ->
      trep m t (blk :: LA) HA /\ (forall a, tfp t (blk :: LA) HA a -> tfp t LA HA a).
  (** the premises of the     instance law A_hputLP.pend_laws_librepPend (11-15 A_hputLP.v l.164-167, l.248-251) *)
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Hypothesis AM_KILL_DEFX : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      kill_stmtPx srep_def srep_inf trep tfp P_DEFLATE_END (zkillD_defP z ds) pv F i d.
  Hypothesis AM_KILL_INFX : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
      kill_stmtPx srep_def srep_inf trep tfp P_INFLATE_END (zkillD_infP z st) pv F i d.
  (** the contract (   ): 11-15 P_dcopyO.v l.153 *)
  Hypothesis ZD_COPY : ZdStmt2DP.deflateCopy_stmtP srep_def.

  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).
  #[local] Abbreviation LIBX := (librepPx srep_def srep_inf trep tfp).

  Theorem dcopy_call_site_r2_proof : dcopy_call_site_r2_stmt LIB hpP.
  Proof.
    unfold dcopy_call_site_r2_stmt.
    intros F d st0 st4 m0 m4 c LA LBL errv4 p A pv hnv slot z ds
           x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK GR BAND4 IB1 IB2 IB3 DI PC TK SLT NTH PWSL PVP HNR RA2 FRM.
    destruct GR as (ZC & RBR & LIVE & V4 & REL4 & WF4 & CH4 & SCR4 & HP4 & LR4 & ZB4).
    pose proof ZC as (MI4 & ST4 & ERR4 & AUX4 & SOE4 & AEF4 & SO4 & PAY4 & CFG4 & UP4 & UR4 & FRK4 & PR24 & RP24).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    set (cg := zgrow_c c A (16 + 112)) in *.
    set (dg := zgrant d p (16 + 112)) in *.
    assert (EARg : mv_arena cg = A) by (subst cg; unfold zgrow_c; vmcbn; reflexivity).
    assert (EHVg : mv_h cg = mv_h c) by (subst cg; unfold zgrow_c; vmcbn; reflexivity).
    assert (PWSg : pws cg = pws c) by (unfold pws; rewrite EHVg; reflexivity).
    assert (G_h : d_h dg = d_h d) by reflexivity. assert (G_t : d_t dg = d_t d) by reflexivity.
    assert (G_bl : d_blocks dg = d_blocks d) by reflexivity. assert (G_ar : d_arena dg = (p, 16 + 112) :: d_arena d) by reflexivity.
    assert (G_pc : d_pc dg = d_pc d) by reflexivity. assert (G_fe : d_fe dg = d_fe d) by reflexivity.
    assert (G_pg : d_prog dg = d_prog d) by reflexivity. assert (G_cf : d_cfg dg = d_cfg d) by reflexivity.
    assert (G_an : d_alloc_n dg = d_alloc_n d) by reflexivity. assert (G_sc : d_sched32 dg = d_sched32 d) by reflexivity.
    (* ==== the representation at the grown D-state over the old list (replaces 11-15 l.440-461) ==== *)
    destruct LR4 as [HAg LX4].
    assert (LX0 : LIBX m4 dg (pws cg) LA LBL HAg).
    { rewrite PWSg. eapply lrx_vm; [exact LX4| exact G_h| exact G_t| exact G_bl]. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 ltac:(apply in_or_app; right; left; reflexivity)) as (G1 & G2 & G3 & G4 & G5).
    cbn [blk_addr blk_size fst snd] in G1, G2, G3, G4, G5.
    pose proof (LibRepP.lux_slot_rep LX0) as SLR. pose proof (LibRepP.lux_lbl_rel LX0) as LRL. pose proof (LibRepP.lux_la3 LX0) as HL0.
    set (pd := A + 16) in *.
    assert (NTHg : nthN slot (d_h dg) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}) by (rewrite G_h; exact NTH).
    assert (PWSLg : nthN slot (pws cg) 0 = pv) by (rewrite PWSg; exact PWSL).
    assert (SLOTR : slot_rep srep_def srep_inf m4 (bmap (d_blocks dg) LBL) HAg LA pv {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}).
    { pose proof (SLR (N.to_nat slot) ltac:(lia)) as X. rewrite <- !nthN_nth, NTHg, PWSLg in X. exact X. }
    unfold slot_rep in SLOTR. cbn [h_kind h_p h_n kind_of] in SLOTR.
    destruct SLOTR as (_ & _ & ILA & SRC).
    assert (OK0 : zt_slot_ok (d_t dg) {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}).
    { pose proof (lux_slot_ok srep_def srep_inf trep tfp m4 dg (pws cg) LA LBL HAg (N.to_nat slot) LX0 ltac:(lia)) as X.
      rewrite <- nthN_nth, NTHg in X. exact X. }
    assert (NXs : forall a, ac_lo F <= a -> ~ ((pd <= a < pd + 112) \/ ZdStmtDP.hook_XP a)).
    { intros a Ha [X|X]; [subst pd; lia| pose proof (hook_X_img a X) as (_ & HI); lia]. }
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP4) as ND.
    assert (INH : In (p, A, 16 + 112) (ac_lb F ++ ((p, A, 16 + 112) :: LA) ++ LBL)) by (apply in_or_app; right; left; reflexivity).
    assert (OUTH : forall b a, In b (LA ++ LBL) -> blk_addr b <= a < blk_addr b + blk_size b -> ~ (A <= a < A + 128)).
    { intros b a Hb Ra.
      assert (NE : blk_id b <> blk_id (p, A, 16 + 112)).
      { intros E. apply (ids_apart_parts (ac_lb F) [(p, A, 16 + 112)] (LA ++ LBL) (p, A, 16 + 112) b ND (or_introl eq_refl) Hb). symmetry. exact E. }
      pose proof (rheap_apart st4 _ m4 b (p, A, 16 + 112) a HP4 ltac:(apply in_or_app; right; right; exact Hb) INH NE Ra) as X. cbn [blk_addr blk_size fst snd] in X. exact X. }
    assert (APART : forall a, pd <= a < pd + 112 -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks dg) LBL) (def_blks ds) a).
    { intros a Ha. split.
      - intros FS. destruct (in_lib_arena_strm LA pv a ILA FS) as (b0 & Hb0 & Rb0).
        apply (OUTH b0 a); [apply in_or_app; left; apply In_lib_arena; exact Hb0| exact Rb0| subst pd; lia].
      - intros FB. apply fp_blks_in_block in FB. destruct FB as (b & Hb & Rb).
        apply (OUTH b a); [apply in_or_app; right; exact Hb| exact Rb| subst pd; lia]. }
    assert (TKg : d_alloc_n dg + ZdStmtDP.ZD_TICKS < 2^31) by (rewrite G_an; unfold ZdStmtDP.ZD_TICKS; unfold ZD_TICKS in TK; lia).
    (* the source's block fact, from the opened relation (11-15 l.501-503): the copy's (below) is pend_laws' K_DEF filing premise *)
    assert (DSB : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiBlkDefU.dsk_blk ds).
    { eapply (LibRepP.lux_slot_blk LX0 (N.to_nat slot) z ds); [lia|].
      rewrite <- nthN_nth, NTHg. reflexivity. }
    (* ==== the copy call: ZdStmt2DP.deflateCopy_stmtP at callee level, sp = SPF (11-15 l.505-539) ==== *)
    eapply implM_mono.
    { apply RDriver_facts.implM_leaves.
      eapply (ZD_COPY dg st4 (ac_lb F ++ (p, A, 16 + 112) :: LA) LBL m4 HAg x1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)
                 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc (ac_lo F) (ac_ab F) pv pd errv4 z ds
                 (repeat (Z_to_bv 8 0) (Z.to_nat 112))).
      - rewrite <- app_assoc; exact HP4.
      - exact LRL.
      - exact AEF4.
      - exact ERR4.
      - exact AUX4.
      - exact MI4.
      - rewrite (unsigned_lit (ac_sp F)) by lia. exact ST4.
      - exact CE.
      - rewrite (unsigned_lit (ac_sp F)) by lia. unfold ZdStmtDP.ZD_STACK_P. lia.
      - rewrite (unsigned_lit (ac_sp F)) by lia. lia.
      - exact AB47.
      - rewrite (unsigned_lit (ac_sp F)) by lia. exact A16.
      - reflexivity.
      - exact RA2.
      - exact FRM.
      - exact (vw_sched32 _ WF4).
      - pose proof (vw_alloc_n _ WF4). lia.
      - exact TKg.
      - exact (vw_cfg _ WF4).
      - exact (di_ids _ DI).
      - exact SRC.
      - unfold ZdStmtDP.ZSTRM_SIZE. exact ZB4.
      - subst pd. clear - G2. Z.div_mod_to_equations. lia.
      - subst pd. lia.
      - unfold ZdStmtDP.ZSTRM_SIZE. rewrite (unsigned_lit (ac_sp F)) by lia.
        right; right; exists (p, A, 16 + 112); split; [apply in_or_app; left; apply in_or_app; right; left; reflexivity| cbn; subst pd; lia].
      - unfold ZdStmtDP.ZSTRM_SIZE. subst pd; destruct G5 as [G5|G5]; [left| right]; lia.
      - unfold ZdStmtDP.ZSTRM_SIZE. subst pd; lia.
      - unfold ZdStmtDP.ZSTRM_SIZE. destruct ILA as (sb & SBin & SBE & SBS); exists sb; split;
          [apply in_or_app; left; apply in_or_app; right; right; apply lib_arena_sub; exact (LibRepP.pay_arena_sub _ _ SBin)
          | change (Z.of_N SIZEOF_z_stream) with 112 in SBS; lia].
      - unfold ZdStmtDP.ZSTRM_SIZE. exact APART. }
    (* ==== the call's post (11-15 l.540-590) ==== *)
    cbv beta. intros [[od rcv] d1] st1 ms1 [PO LEAF].
    destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR1 & fc1 & m5 & errv5 & nb & NL
                    & -> & FRM5 & RCR & ED1 & AN1 & IDS1 & NDnb & LRn & HP5 & SO5 & AEF5 & MI5 & ST5 & ERR5 & AUX5 & RP5 & SRCk & OD).
    rewrite (unsigned_lit (ac_sp F)) in ST5, RP5 by lia. unfold ZdStmtDP.zdiX, ZdStmtDP.ZSTRM_SIZE in RP5.
    rewrite <- app_assoc in HP5, RP5.
    destruct (P_zleaf.zliftD_leaf _ _ _ _ _ _ _ LEAF) as (g1 & EZL). cbv beta in EZL. cbn [fst] in EZL.
    assert (V5 : VAT psegs m5 (ac_sp F + P_V_OFF) cg).
    { unfold VAT in *. eapply rpres_rw_cells; [exact RP5| exact V4| left; unfold P_V_OFF; lia| intros a Ha; apply NXs; unfold P_V_OFF in Ha; lia]. }
    assert (BAND5 : PCONSTS_any F m5).
    { eapply pconsts_rpresO; [exact BAND4| exact RP5| unfold P_BAND_OFF; lia| intros a Ha; apply NXs; unfold P_BAND_OFF in Ha; lia
                              | intros a Ha; apply NXs; unfold P_PRIME_OFF in Ha; lia]. }
    assert (FRK5 : forall A0 cs, rw_cells psegs m4 A0 cs -> ac_sp F <= A0 -> A0 + Z.of_nat (cells_size cs) <= ac_sp F + P_V_OFF -> rw_cells psegs m5 A0 cs).
    { intros A0 cs HC LoA HiA. eapply rpres_rw_cells; [exact RP5| exact HC| left; lia| intros a Ha; apply NXs; unfold P_V_OFF in HiA; lia]. }
    assert (E1 : d_h d1 = d_h dg /\ d_t d1 = d_t dg /\ d_blocks d1 = nb ++ d_blocks dg /\ d_arena d1 = d_arena dg /\ d_prog d1 = d_prog dg
                 /\ d_cfg d1 = d_cfg dg /\ d_pc d1 = d_pc dg /\ d_fe d1 = d_fe dg /\ d_out_bytes d1 = d_out_bytes dg) by (rewrite ED1; repeat split; reflexivity).
    destruct E1 as (Eh1 & Et1 & Eb1 & Ea1 & Ep1 & Ec1 & Epc1 & Efe1 & Eob1).
    assert (REL5 : vm_rel hpP (ac_pay F) (ac_cfg F) d1 cg) by (rewrite ED1; exact REL4).
    assert (WF5 : vm_wf d1) by (rewrite ED1; destruct WF4; constructor; cbn; try assumption; unfold ZdStmtDP.ZD_TICKS in *; lia).
    assert (DIg : dinv dg) by (subst dg; apply PA_zsite.zgrant_dinv; [exact DI| lia| exact LIVE]).
    assert (FRS : forall b x, In b (map fst nb) -> In x (d_blocks dg) -> fst x <> b).
    { intros b x Hb Hx E. pose proof (IDS1 b Hb) as Rb. destruct (di_ids _ DIg) as [FI _].
      pose proof (proj1 (Forall_forall _ _) FI x Hx) as Rx. cbn beta in Rx. rewrite E in Rx. lia. }
    assert (DI1 : dinv d1).
    { rewrite ED1. destruct DIg as [W L0 Ar H0 HB [FI NDb]]. constructor; cbn; try assumption.
      - destruct W; constructor; cbn; try assumption; unfold ZdStmtDP.ZD_TICKS in *; lia.
      - split.
        + apply Forall_app. split; [apply Forall_forall; intros x Hx; pose proof (IDS1 (fst x) (in_map _ _ _ Hx)); lia|].
          eapply Forall_impl; [| exact FI]. cbn. intros x Hx. lia.
        + rewrite map_app. apply List.NoDup_app; [exact NDnb| exact NDb|].
          intros b Hb Hb'. apply in_map_iff in Hb' as (x & Ex & Hx). exact (FRS b x Hb Hx Ex). }
    assert (MF1 : mf ZD_TICKS dg d1) by (rewrite ED1; unfold ZD_TICKS, ZdStmtDP.ZD_TICKS in *; constructor; cbn; try reflexivity; try lia; exists []; reflexivity).
    assert (PR45 : presP F (winVP F) m4 m5).
    { eapply (presP_supdX F st4 ((p, A, 16 + 112) :: LA) LBL _ m4 m5 HP4 AOK); [eapply rpres_call_up; [| exact RP5]; lia| apply head_libdom; [exact HL0| reflexivity| cbn; lia]]. }
    (* ==== the post of the site ==== *)
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR1, fc1, m5.
    split; [reflexivity|]. split; [exact FRM5|]. split; [exact RCR|]. split; [exact DI1|]. split; [exact MF1|]. split; [exact PR45|]. split; [exact FRK5|].
    destruct od as [dd|].
    - (* ======== Z_OK: the copy is pending (11-15 l.592-606) ======== *)
      destruct OD as (RC0 & PMd & SRd & GZ1 & GZ2 & GZ3 & GZ4).
      (* r2: ZdStmt2DP's post states the copy's representation over nb ++ d_blocks dg already (pend_close's form) *)
      assert (ZOKd : zt_obj_ok (d_t dg) (ZO_def z dd) hnv).
      { unfold zt_obj_ok. eapply zt_slot_ok_def_keep; [exact OK0| reflexivity| reflexivity| exact GZ1|].
        cbn [h_n]. apply A_deffU.dho_hpk. unfold DeflateHpk.hpk. rewrite GZ1, GZ2, GZ3, GZ4. reflexivity. }
      (* the copy's block fact (11-15 Orig/DslSpec/BlkApi.blk_copy_run on the call's model equation, l.598) *)
      assert (DSBd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd.ZdRdiBlkDefU.dsk_blk dd) by exact (blk_copy_run _ ds _ _ _ dd EZL eq_refl DSB).
      split; [exact RC0|].
      exists (librepPend srep_def srep_inf trep tfp (ZO_def z dd) pd hnv nb), nb.
      split.
      + eapply (pend_laws_librepPend srep_def srep_inf trep tfp srep_def_frame srep_inf_frame trep_frame trep_fp srep_def_map srep_inf_map
                  AM_KILL_DEFX AM_KILL_INFX K_DEF (ZO_def z dd) pd hnv nb).
        * subst pd; lia.
        * left. split; [reflexivity| exists z, dd; reflexivity].
        * intros z' ds' E. injection E as _ <-. exact DSBd.
      + eapply (pend_close srep_def srep_inf trep tfp srep_def_frame srep_inf_frame trep_frame trep_fp trep_arena F dg d1 st4 st1 m4 m5 cg (p, A, 16 + 112) LA LBL HAg
                  (ZO_def z dd) pd hnv (ac_sp F) nb NL errv5);
          first [exact AOK| exact V4| exact REL4| exact WF4| exact HP4| exact LX0| exact PAY4| exact CFG4| exact IB1| exact IB2| exact IB3
                | exact UP4| exact UR4| exact SO4| exact RP5| exact MI5| exact ST5| exact SO5| exact BAND5| exact HP5| exact AEF5| exact ERR5| exact AUX5
                | exact V5| exact REL5| exact WF5| exact Eh1| exact Et1| exact Eb1| exact Ea1| exact Ep1| exact Ec1| exact LRn| exact FRS
                | exact PMd| exact SRd| exact ZOKd| (rewrite EARg; exact CH4)| exact SCR4| reflexivity| (cbn; lia)| lia].
    - (* ======== the copy failed: no grant (11-15 l.654-660) ======== *)
      destruct OD as (RCN & -> & ->).
      cbn [app] in HP5, Eb1.
      split; [exact RCN|].
      eapply (plain_close srep_def srep_inf trep tfp srep_def_frame srep_inf_frame trep_frame trep_fp trep_arena F dg d1 st4 st1 m4 m5 cg (p, A, 16 + 112) LA LBL HAg
                pd (ac_sp F) errv5);
        first [exact AOK| exact V4| exact REL4| exact WF4| exact HP4| exact LX0| exact PAY4| exact CFG4| exact IB1| exact IB2| exact IB3
              | exact UP4| exact UR4| exact SO4| exact RP5| exact MI5| exact ST5| exact SO5| exact BAND5| exact HP5| exact AEF5| exact ERR5| exact AUX5
              | exact V5| exact REL5| exact WF5| exact Eh1| exact Et1| exact Eb1| exact Ea1| exact Ep1| exact Ec1| (rewrite EARg; exact CH4)| exact SCR4
              | reflexivity| (cbn; lia)| lia].
  Qed.
End DcopyCallSiteProof.
