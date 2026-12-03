(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog Api14 DeflateHpk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_ifaceP RDriver_facts TrampSysStmtSU RMallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep ZHooksD DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiBlkDefU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require BudApi.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmtDU ZdStmt2DU ZdStmt2DUE U_zleaf HookU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import PA_fr_lib PA_minv PA_supd A_closeXP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require P_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZKillPendS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseRunS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Pf.ArmI Require ZKillPendT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import KillFrameS HdropModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import kill_stmtSU hput_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import A_hputLU A_pendCSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import dsl_zalloc_spec_r2 zalloc_siteA_r2 zinl_grantO_r2 dcopy_call_siteSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Module ZDPS3 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.
Module ZDPE3 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DUE.
Module RMISU3 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.
Module BLKD := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Lemma r_lf2_of_fieldsS : forall s t : deflate_state,
  ds_last_flush t = ds_last_flush s -> ds_strstart t = ds_strstart s -> ds_block_start t = ds_block_start s ->
  ds_lookahead t = ds_lookahead s -> BLKD.r_lf2 s -> BLKD.r_lf2 t.
Proof.
  intros s t E1 E2 E3 E4 LF. unfold BLKD.r_lf2 in *. rewrite E1, E2, E3, E4. exact LF.
Qed.
Lemma r_symlo_of_fieldsS : forall s t : deflate_state,
  ds_level t = ds_level s -> ds_sym_next t = ds_sym_next s -> ds_block_start t = ds_block_start s ->
  ds_strstart t = ds_strstart s -> BLKD.r_symlo s -> BLKD.r_symlo t.
Proof.
  intros s t E1 E2 E3 E4 SL. unfold BLKD.r_symlo in *. rewrite E1, E2, E3, E4. exact SL.
Qed.
Lemma blk_copy_runS : forall {G} (hk : zhooks G) s g a g' dd,
  Api14.deflateCopy14_m hk s g = Prog.MRet (a, g') -> fst a = Some dd -> BLKD.dsk_blk s -> BLKD.dsk_blk dd.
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
         split; [apply (r_lf2_of_fieldsS s); [reflexivity| reflexivity| reflexivity| reflexivity| exact LF]
                | apply (r_symlo_of_fieldsS s); [reflexivity| reflexivity| reflexivity| reflexivity| exact SL]]);
    unfold sbind in E;
    repeat (apply BudApi.prog_bind_ret in E as ([? ?] & _ & E); cbn [fst snd] in E);
    cbn in E; injection E as <- _; discriminate Hs.
Qed.

 
Lemma stk_rpresDcU : forall {rc : runConstT} L SP X (m m' : mem) lo hi, stk psegsUS m lo hi -> rpres L SP X m m' -> SP <= lo ->
  (forall a, lo <= a < hi -> ~ X a) -> stk psegsUS m' lo hi.
Proof.
  intros rc L SP X m m' lo hi (H0 & H1 & H) RP SL NX. split; [exact H0|]. split; [exact H1|]. intros a Ha.
  destruct (H a Ha) as (W & b & R). destruct (RP a ltac:(lia) ltac:(left; lia) (NX a Ha)) as (E & WV).
  split; [exact (WV W)|]. exists b. unfold mrd in *. rewrite E. exact R.
Qed.

 
Lemma zgrow_wfDcU : forall (d : DS) p t, vm_wf d -> 0 <= t -> d_live d + t <= 4194304 ->
  vm_wf (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.zgrant d p t).
Proof.
  intros d p t WF T0 TL. destruct WF; constructor; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.zgrant;
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.dvcbn; try assumption. lia.
Qed.
Lemma zgrant_dinvDcU : forall (d : DS) p t, dinv d -> 16 <= t <= 16 + 65536 -> d_live d + t <= 4194304 ->
  dinv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.zgrant d p t).
Proof.
  intros d p t [W L A H0 HB HI] T TL. pose proof (vw_live _ W) as RL.
  constructor; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_zalloc_spec_r2.zgrant;
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.dvcbn; try assumption.
  - apply zgrow_wfDcU; [exact W| lia| exact TL].
  - rewrite L. change (arena_total ((p, t) :: d_arena d)) with (snd (p, t) + arena_total (d_arena d)). cbn [snd]. lia.
  - constructor; [cbn; lia| exact A].
Qed.

Section DcopySiteProofSU.
  Context {rc : runConstT}.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Variable GZCLOSE_STACK_SU : Z.
  Hypothesis srep_def_frame : forall m m' L HA pv z ds, srep_def m L HA pv z ds ->
      (forall a, fp_strm pv a \/ fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a -> m' (wa a) = m (wa a)) ->
      srep_def m' L HA pv z ds.
  Hypothesis srep_inf_frame : forall m m' L HA pv z st, srep_inf m L HA pv z st ->
      (forall a, fp_strm pv a \/ fp_blks L (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) a -> m' (wa a) = m (wa a)) ->
      srep_inf m' L HA pv z st.
  Hypothesis trep_frame : forall m m' t LA HA, trep m t LA HA ->
      (forall a, tfp t LA HA a -> m' (wa a) = m (wa a)) -> trep m' t LA HA.
  Hypothesis trep_fp : forall m t LA HA a, trep m t LA HA -> tfp t LA HA a -> ihdr_range a \/ in_block (lib_arena LA) a.
  Hypothesis srep_def_map : forall m L L' HA pv z ds, srep_def m L HA pv z ds ->
      (forall b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) -> L' b = L b) -> srep_def m L' HA pv z ds.
  Hypothesis srep_inf_map : forall m L L' HA pv z st, srep_inf m L HA pv z st ->
      (forall b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) -> L' b = L b) -> srep_inf m L' HA pv z st.
  Hypothesis AM_KILL_DEFX : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
      kill_stmtSUx srep_def srep_inf trep tfp SU_DEFLATE_END (zkill_def z ds) pv F i d.
  Hypothesis AM_KILL_INFX : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
      kill_stmtSUx srep_def srep_inf trep tfp SU_INFLATE_END (zkill_inf z st) pv F i d.
  Hypothesis AM_KILL_GZX : forall F d i g pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
      forall LA HA, kill_stmtPSU (librepPat srep_def srep_inf trep tfp LA HA) hpP SU_GZCLOSE GZCLOSE_STACK_SU kill_frame_gz (zkill_gz g) pv F i d.
  Hypothesis PEND_OKT_DEF : forall nb z ds,
      Forall (fun b => ~ In b (map fst nb)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.pend_okT nb (zkill_def z ds).
  Hypothesis PEND_OKT_INF : forall nb z st,
      Forall (fun b => ~ In b (map fst nb)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.inf_blks st) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.pend_okT nb (zkill_inf z st).
  Hypothesis PEND_OKT_GZ : forall nb g,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunS.gzclose_ok g ->
      Forall (fun b => ~ In b (map fst nb)) (GzStateS.gz_blks g) ->
      forall (d : DS) st, 0 <= d_alloc_n d < 2^31 /\ Forall (fun b => Z.of_N b < d_alloc_n d) (map fst nb) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DP.Tr2.Pf.ArmI.ZKillPendT.teq
        (zkill_gz g (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.addnb nb d) st)
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.mbind (zkill_gz g d)
           (fun r => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.mret (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillPendS.liftnb nb r)) st).
  Hypothesis tfp_t : forall t t' LA HA a, zt_win t' = zt_win t -> zt_ihdr t' = zt_ihdr t ->
      zt_heads t' = zt_heads t -> zt_ibufs t' = zt_ibufs t -> tfp t' LA HA a -> tfp t LA HA a.
  Hypothesis trep_arena : forall m t LA HA blk, trep m t LA HA -> (3 <= length LA)%nat ->
      trep m t (blk :: LA) HA /\ (forall a, tfp t (blk :: LA) HA a -> tfp t LA HA a).
  Hypothesis ZD_COPY_E : ZDPE3.deflateCopy_stmtU_e srep_def.
  #[local] Abbreviation LIB := (librepP srep_def srep_inf trep tfp).
  #[local] Abbreviation LIBX := (librepPx srep_def srep_inf trep tfp).

  Theorem dcopy_call_siteSU_proof :
    dcopy_call_siteSU_stmt zkill_def zkill_inf zkill_gz
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_defrepC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_infrepC
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_rhinvC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsC.gz_whinvC
      LIB hpP GZCLOSE_STACK_SU.
  Proof.
    unfold dcopy_call_siteSU_stmt.
    intros F sp frame d st0 st m0 m c LA LBL errv p A pv hnv slot z ds
           x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK FRc FSZ SPA SPHI SPLO GR ERRE SYS SB STK CB G23 IB1 IB2 IB3 DI PC TK SLT NTH PWSL PVP HNR RA2 FRM.
    lazymatch type of G23 with _ /\ _ => destruct G23 as [G23 ASTRm] | _ => idtac end.
    destruct GR as (ZC & ERRV & RBR & LIVE & V & REL & WF & CH & SCR & HP & BRK & LRG & ZB).
    destruct ZC as (MI & STsp & ERR & AUX & SOE & AEF & SO & PAY & CFG & UP & UR & SYSc & SBc & FRK & PR0 & RP0).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold SU_TR_FRAME, ARM_STACK_SU in ALO, AAB. unfold DCOPY_DEPTH_SU in SPLO.
    assert (ZSP : ZDPS3.ZD_STACK_U = 16384) by reflexivity. assert (ZT5 : ZDPS3.ZD_TICKS = 5) by reflexivity.
    set (cg := zgrow_c c A (16 + 112)) in *.
    set (dg := zgrant d p (16 + 112)) in *.
    assert (EARg : mv_arena cg = A) by (subst cg; unfold zgrow_c; vmcbn; reflexivity).
    assert (EHVg : mv_h cg = mv_h c) by (subst cg; unfold zgrow_c; vmcbn; reflexivity).
    assert (PWSg : pws cg = pws c) by (unfold pws; rewrite EHVg; reflexivity).
    assert (G_h : d_h dg = d_h d) by reflexivity. assert (G_t : d_t dg = d_t d) by reflexivity.
    assert (G_bl : d_blocks dg = d_blocks d) by reflexivity.
    assert (G_pc : d_pc dg = d_pc d) by reflexivity. assert (G_fe : d_fe dg = d_fe d) by reflexivity.
    assert (G_pg : d_prog dg = d_prog d) by reflexivity. assert (G_cf : d_cfg dg = d_cfg d) by reflexivity.
    assert (G_an : d_alloc_n dg = d_alloc_n d) by reflexivity. assert (G_st : d_steps dg = d_steps d) by reflexivity.
     
    destruct LRG as [HAg LX4].
    assert (LX0 : LIBX m dg (pws cg) LA LBL HAg).
    { rewrite PWSg. eapply lrx_vm; [exact LX4| exact G_h| exact G_t| exact G_bl]. }
    pose proof (RMISU3.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; left; reflexivity)) as (G1 & G2 & G3 & G4 & G5).
    cbn [blk_addr blk_size fst snd] in G1, G2, G3, G4, G5.
    pose proof (LibRepP.lux_slot_rep LX0) as SLR. pose proof (LibRepP.lux_lbl_rel LX0) as LRL. pose proof (LibRepP.lux_la3 LX0) as HL0.
    set (pd := A + 16) in *.
    assert (NTHg : nthN slot (d_h dg) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}) by (rewrite G_h; exact NTH).
    assert (PWSLg : nthN slot (pws cg) 0 = pv) by (rewrite PWSg; exact PWSL).
    assert (SLOTR : slot_rep srep_def srep_inf m (bmap (d_blocks dg) LBL) HAg LA pv {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}).
    { pose proof (SLR (N.to_nat slot) ltac:(lia)) as X. rewrite <- !nthN_nth, NTHg, PWSLg in X. exact X. }
    unfold slot_rep in SLOTR. cbn [h_kind h_p h_n kind_of] in SLOTR.
    destruct SLOTR as (_ & _ & ILA & SRC).
    assert (OK0 : zt_slot_ok (d_t dg) {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}).
    { pose proof (LibRepP.lux_slot_ok srep_def srep_inf trep tfp _ _ _ _ _ _ (N.to_nat slot) LX0 ltac:(lia)) as X. rewrite <- nthN_nth, NTHg in X. exact X. }
    assert (NXs : forall a, ac_lo F <= a -> ~ ZDPS3.zdiX pd a).
    { intros a Ha [X|X]; [unfold ZDPS3.ZSTRM_SIZE in X; subst pd; lia| pose proof (hook_X_img a X) as (_ & _ & HI); lia]. }
    pose proof (RMISU3.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    assert (INH : In (p, A, 16 + 112) (ac_lb F ++ ((p, A, 16 + 112) :: LA) ++ LBL)) by (apply in_or_app; right; left; reflexivity).
    assert (OUTH : forall b a, In b (LA ++ LBL) -> blk_addr b <= a < blk_addr b + blk_size b -> ~ (A <= a < A + 128)).
    { intros b a Hb Ra.
      assert (NE : blk_id b <> blk_id (p, A, 16 + 112)).
      { intros E. apply (ids_apart_parts (ac_lb F) [(p, A, 16 + 112)] (LA ++ LBL) (p, A, 16 + 112) b ND (or_introl eq_refl) Hb). symmetry. exact E. }
      pose proof (rheap_apart st _ m b (p, A, 16 + 112) a HP ltac:(apply in_or_app; right; right; exact Hb) INH NE Ra) as X.
      cbn [blk_addr blk_size fst snd] in X. exact X. }
    assert (APART : forall a, pd <= a < pd + 112 -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks dg) LBL) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a).
    { intros a Ha. split.
      - intros FS. destruct (in_lib_arena_strm LA pv a ILA FS) as (b0 & Hb0 & Rb0).
        apply (OUTH b0 a); [apply in_or_app; left; apply In_lib_arena; exact Hb0| exact Rb0| subst pd; lia].
      - intros FB. apply fp_blks_in_block in FB. destruct FB as (b & Hb & Rb).
        apply (OUTH b a); [apply in_or_app; right; exact Hb| exact Rb| subst pd; lia]. }
    assert (TKg : d_alloc_n dg + ZDPS3.ZD_TICKS < 2^31) by (rewrite G_an, ZT5; unfold ZD_TICKS_SU in TK; lia).
     
    assert (SP64 : 0 <= sp < 2^64) by lia.
    assert (USP : bv_unsigned (Z_to_bv 64 sp) = sp) by (apply unsigned_lit; exact SP64).
    assert (HP' : RHEAP st ((ac_lb F ++ (p, A, 16 + 112) :: LA) ++ LBL) m) by (rewrite <- app_assoc; exact HP).
     
    unfold wz.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Monad.implM_mono.
    { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RDriver_facts.implM_leaves.
      eapply (ZD_COPY_E dg st (ac_lb F ++ (p, A, 16 + 112) :: LA) LBL m HAg x1 (Z_to_bv 64 sp) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)
                 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc (ac_lo F) (ac_ab F) pv pd errv z ds
                 (repeat (Z_to_bv 8 0) (Z.to_nat 112))).
      - exact HP'.
      - exact CB.
      - exact LRL.
      - exact AEF.
      - exact ERR.
      - exact AUX.
      - exact MI.
      - rewrite USP. exact STsp.
      - exact CE.
      - rewrite USP, ZSP. lia.
      - rewrite USP. lia.
      - exact AB47.
      - rewrite USP. exact SPA.
      - reflexivity.
      - exact RA2.
      - exact FRM.
      - exact (vw_sched32 _ WF).
      - pose proof (vw_alloc_n _ WF). lia.
      - exact TKg.
      - exact (vw_cfg _ WF).
      - exact (di_ids _ DI).
      - exact SRC.
      - unfold ZDPS3.ZSTRM_SIZE. exact ZB.
      - subst pd. clear - G2. Z.div_mod_to_equations. lia.
      - subst pd. lia.
      - unfold ZDPS3.ZSTRM_SIZE. rewrite USP.
        right; right; exists (p, A, 16 + 112); split; [apply in_or_app; left; apply in_or_app; right; left; reflexivity| cbn; subst pd; lia].
      - unfold ZDPS3.ZSTRM_SIZE. subst pd; destruct G5 as [G5|G5]; [left| right]; lia.
      - unfold ZDPS3.ZSTRM_SIZE. subst pd; lia.
      - unfold ZDPS3.ZSTRM_SIZE. destruct ILA as (sb & SBin & SBE & SBS); exists sb; split;
          [apply in_or_app; left; apply in_or_app; right; right; apply lib_arena_sub; exact (LibRepP.pay_arena_sub _ _ SBin)
          | change (Z.of_N SIZEOF_z_stream) with 112 in SBS; lia].
      - unfold ZDPS3.ZSTRM_SIZE. exact APART. }
     
    cbv beta. intros [[od rcv] d1] st1 ms1 [PO LEAF].
    destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR1 & fc1 & m1 & nb & NL
                    & -> & FRM1 & RCR & ED1 & AN1 & IDS1 & NDnb & LRn & HP1 & CB1 & SO1 & AEF1 & MI1 & ST1 & ERR1 & AUX1 & RP1 & SRCk & OD).
    rewrite USP in ST1, RP1. rewrite <- app_assoc in HP1, RP1.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_zleaf.zliftD_leaf _ _ _ _ _ _ _ LEAF) as (g1 & EZL). cbv beta in EZL. cbn [fst] in EZL.
    assert (FRc1 : rw_cells psegsUS m1 sp frame).
    { eapply rpres_rw_cells; [exact RP1| exact FRc| left; lia| intros a Ha; apply NXs; lia]. }
    assert (V1 : VAT psegsUS m1 (ac_sp F + SU_V_OFF) cg).
    { unfold VAT in *. eapply rpres_rw_cells; [exact RP1| exact V| left; unfold SU_V_OFF; lia| intros a Ha; apply NXs; unfold SU_V_OFF in Ha; lia]. }
    assert (FRK1 : forall A0 cs, rw_cells psegsUS m A0 cs -> sp <= A0 -> A0 + Z.of_nat (cells_size cs) <= ac_sp F + SU_V_OFF -> rw_cells psegsUS m1 A0 cs).
    { intros A0 cs HC LoA HiA. eapply rpres_rw_cells; [exact RP1| exact HC| left; lia| intros a Ha; apply NXs; unfold SU_V_OFF in HiA; lia]. }
    destruct (stk_split _ _ _ sp _ STK ltac:(lia)) as [STlo SThi].
    assert (STH1 : stk psegsUS m1 sp (ac_sp F)).
    { eapply (stk_rpresDcU _ sp _ m m1 sp (ac_sp F)); [exact SThi| exact RP1| lia| intros a Ha; apply NXs; lia]. }
    assert (STF1 : stk psegsUS m1 (ac_lo F) (ac_sp F)) by (eapply (stk_merge psegsUS m1 (ac_lo F) sp (ac_sp F)); [exact ST1| exact STH1| lia]).
    assert (RP1h : rpres (ac_lb F ++ ((p, A, 16 + 112) :: LA) ++ LBL) (ac_sp F - SU_DS_FRAME)
                     (fun a => (fun a0 => pd <= a0 < pd + 112) a \/ hook_XP a) m m1).
    { eapply rpres_weaken; [exact RP1| lia| intros b0 Hb0; exact Hb0|]. intros a [X|X]; [left; exact X| right; exact X]. }
    assert (PRf : presSU F (fun _ => False) m m1).
    { eapply (presSU_callX F st ((p, A, 16 + 112) :: LA) LBL LBL (fun a => pd <= a < pd + 112) m m1 HP AOK RP1h).
      exact (head_libdomSU (p, A, 16 + 112) LA LBL pd HL0 eq_refl ltac:(cbn [blk_size fst snd]; lia)). }
    assert (PR01 : presSU F (winVSU F) m m1) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.P_fr_lib.presSU_mono; [| exact PRf]; intros a []).
    assert (E1 : d_h d1 = d_h dg /\ d_t d1 = d_t dg /\ d_blocks d1 = nb ++ d_blocks dg /\ d_arena d1 = d_arena dg /\ d_prog d1 = d_prog dg
                 /\ d_cfg d1 = d_cfg dg /\ d_steps d1 = d_steps dg) by (rewrite ED1; repeat split; reflexivity).
    destruct E1 as (Eh1 & Et1 & Eb1 & Ea1 & Ep1 & Ec1 & Es1).
    assert (REL1 : vm_rel hpP (ac_pay F) (ac_cfg F) d1 cg) by (rewrite ED1; exact REL).
    assert (WF1 : vm_wf d1) by (rewrite ED1; destruct WF; constructor; cbn; try assumption; rewrite ZT5 in *; lia).
    assert (DIg : dinv dg) by (subst dg; apply zgrant_dinvDcU; [exact DI| lia| exact LIVE]).
    assert (FRS : forall b x, In b (map fst nb) -> In x (d_blocks dg) -> fst x <> b).
    { intros b x Hb Hx E. pose proof (IDS1 b Hb) as Rb. destruct (di_ids _ DIg) as [FI _].
      pose proof (proj1 (Forall_forall _ _) FI x Hx) as Rx. cbn beta in Rx. rewrite E in Rx. lia. }
    assert (DI1 : dinv d1).
    { rewrite ED1. destruct DIg as [W L0 Ar H0 HB [FI NDb]]. constructor; cbn; try assumption.
      - destruct W; constructor; cbn; try assumption; rewrite ZT5 in *; lia.
      - split.
        + apply Forall_app. split; [apply Forall_forall; intros x Hx; pose proof (IDS1 (fst x) (in_map _ _ _ Hx)); lia|].
          eapply Forall_impl; [| exact FI]. cbn. intros x Hx. lia.
        + rewrite map_app. apply List.NoDup_app; [exact NDnb| exact NDb|].
          intros b Hb Hb'. apply in_map_iff in Hb' as (x & Ex & Hx). exact (FRS b x Hb Hx Ex). }
    assert (MF1 : mf ZD_TICKS_SU dg d1) by (rewrite ED1; unfold ZD_TICKS_SU; rewrite ZT5 in *; constructor; cbn; try reflexivity; try lia; exists []; reflexivity).
    assert (G231 : forall i g, (i < 16)%N -> h_p (nthN i (d_h d1) h_empty) = Some (ZO_gz g) ->
                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_runU (d_steps d1) g).
    { intros i g Hi Hg. rewrite Es1, G_st. rewrite Eh1, G_h in Hg. exact (G23 i g Hi Hg). }
    assert (ERR1' : rw_cells psegsUS m1 RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t dg)))]) by (rewrite G_t, <- ERRE; exact ERR1).
    assert (SYSg : TrampSysStmtSU.sys_cells m (DslZlibS.zt_sys (d_t dg))) by (rewrite G_t; exact SYS).
     
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR1, fc1, m1.
    split; [reflexivity|]. split; [exact FRM1|]. split; [exact RCR|]. split; [exact DI1|]. split; [exact MF1|].
    split; [exact PR01|]. split; [exact ERR1|]. split; [exact FRc1|]. split; [exact FRK1|].
    destruct od as [dd|].
    -  
      destruct OD as (RC0 & PMd & SRd & GZ1 & GZ2 & GZ3 & GZ4).
      assert (ZOKd : zt_obj_ok (d_t dg) (ZO_def z dd) hnv).
      { unfold zt_obj_ok. eapply LibRepP.zt_slot_ok_def_keep; [exact OK0| reflexivity| reflexivity| exact GZ1|].
        cbn [h_n]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp.A_deffU.dho_hpk. unfold DeflateHpk.hpk. rewrite GZ1, GZ2, GZ3, GZ4. reflexivity. }
       
      split; [exact RC0|].
      exists (librepPend srep_def srep_inf trep tfp (ZO_def z dd) pd hnv nb). split.
      + apply pend_laws_librepPend;
          first [assumption| (subst pd; lia)| reflexivity| (left; exists z, dd; reflexivity)
                | exact I| (intros; exact I)].
      + refine (pend_closeSU srep_def srep_inf trep tfp srep_def_frame srep_inf_frame trep_frame trep_fp trep_arena
                 F dg d1 st st1 m m1 cg (p, A, 16 + 112) LA LBL HAg (ZO_def z dd) pd hnv sp nb NL
                 AOK V REL WF ltac:(rewrite EARg; exact CH) SCR HP LX0 PAY CFG IB1 IB2 IB3 UP UR SO SYSg SB eq_refl ltac:(cbn [blk_size fst snd]; lia)
                 RP1 MI1 STF1 SO1 HP1 CB1 AEF1 ERR1' AUX1
                 V1 REL1 WF1 Eh1 Et1 Eb1 Ea1 Ep1 Ec1 _ LRn FRS eq_refl PMd SRd ZOKd);
          lazymatch goal with |- _ /\ _ => exact (conj G231 ASTRm) | _ => exact G231 end.
    -  
      destruct OD as (RCN & -> & ->).
      cbn [app] in HP1, Eb1.
      split; [exact RCN|].
      refine (plain_closeSU srep_def srep_inf trep tfp srep_def_frame srep_inf_frame trep_frame trep_fp trep_arena
               F dg d1 st st1 m m1 cg (p, A, 16 + 112) LA LBL HAg pd sp
               AOK V REL WF ltac:(rewrite EARg; exact CH) SCR HP LX0 PAY CFG IB1 IB2 IB3 UP UR SO SYSg SB eq_refl ltac:(cbn [blk_size fst snd]; lia)
               RP1 MI1 STF1 SO1 HP1 CB1 AEF1 ERR1' AUX1
               V1 REL1 WF1 Eh1 Et1 Eb1 Ea1 Ep1 Ec1 _);
        lazymatch goal with |- _ /\ _ => exact (conj G231 ASTRm) | _ => exact G231 end.
  Qed.
End DcopySiteProofSU.
