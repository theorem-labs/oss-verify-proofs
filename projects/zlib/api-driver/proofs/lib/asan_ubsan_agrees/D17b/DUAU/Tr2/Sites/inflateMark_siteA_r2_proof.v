(*                         (sites/au/inflateMark_siteA_r2.TAKEN       ;            's ask       , the     's order       ):
   PROOF of the AU site                                         (         ,         , placed) at the AU instance (RA-1 ed.2)
   librep := LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA, hp := LibRepA.hpA.
   Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflateMark_siteA_r2_proof.
   Route (no green ASan twin site proof exists): the DU twin's proof                                       (         ,
   03b66323) carried to the AU kits, in the layout of            's AU sites/au/inflateReset_siteA_r2_proof.v: the slot's
   stream out of the opened invariant (LibRepA.slot_repA), the call through MARK (Zi/ZiPureStmtA.inflateMark_stmtA, the
   11-15 Both A21_callA.v hypothesis MARK, l.413; a contract, no zlib walk here) at sp = ac_sp F with its stack floor
   lo := ac_lo F + 4096 (so its write window [lo, ac_sp F) is an arm window, A_minvA.warmA), then MemInvAc re-closed by
   the PROVED A_minvA.minvc_close_armA (the window above, no scratch payloads, the same d / s / c), and presFA with the
   empty window from the call's munch / wmono (every client address of the context lies below ATOP or at / above ac_sp F).
   Section hypotheses:
   - RL : LibRepA.rep_lawsA at the instance (11-15 REPL; LibRepAP.LIB_LAWS_A_ok turns it into lib_lawsA for LR_FRAME / LR_VM);
   - LAWS : sites/au/AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA (GS_FRAME, ACI_FILE, ACI_BUF projected inside);
   - MARK : Zi/ZiPureStmtA.inflateMark_stmtA (the zlib contract,     ).
   REFILE_S (A_refileIS.refile_infSA_stmt) is NOT needed: the call is pure, the slot is not re-filed. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem MState SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface ABase AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA ShadowWrA StdioFilesA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irwStmt A_leafStmt ZiPureStmtA ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP A_ksiteA ShadowKitA ASpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import inflateMark_siteA_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
#[local] Abbreviation LIBA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.librepA
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA).
#[local] Abbreviation HPA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.hpA.

Section ImkSiteAProof.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  (** the laws (11-15 Both A21_callA.v / A21A.v REPL and the image laws) *)
  Hypothesis RL : rep_lawsA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  (** inflateMark's pure call (    ; 11-15 Both A21_callA.v l.413) *)
  Hypothesis MARK : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiPureStmtA.inflateMark_stmtA.

  Theorem inflateMark_siteA_r2_proof : inflateMark_siteA_r2_stmt LIBA HPA AI glob_shzA.
  Proof.
    unfold inflateMark_siteA_r2_stmt.
    intros F RNG d s m c slot z ist hnv
           x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK S1SP FP MC SLT NTH X1E FRM.
    (* ---- the laws ---- *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepAP.LIB_LAWS_A_ok _ _ _ _ RL) as LL.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_gs_frame _ _ LAWS) as GS_ACI.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_file _ _ LAWS) as ACI_FILE.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_buf _ _ LAWS) as ACI_BUF.
    (* ---- the context, the footprint, the opened invariant ---- *)
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & SM3 & TR1 & TR2 & VR & VIM & VAB
                       & SM0 & SM2 & ATR).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FFK & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct (proj1 (MemInvAc_iff LIBA HPA AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
    fold (LBa F LA LBL) in HP.
    destruct LR as (HA & LX).
    pose proof LX as (_ & (_ & SLR) & _).
    unfold ARM_STACK_A in LOS.
    assert (SPR : 0 <= ac_sp F < 2^64) by lia.
    (* ---- the slot's stream ---- *)
    assert (SLT' : (N.to_nat slot < 16)%nat) by lia.
    remember (nthN slot (pws c) 0) as pv eqn:PWS.
    pose proof (SLR (N.to_nat slot) SLT') as SL.
    rewrite <- !nthN_nth, <- PWS, NTH in SL.
    unfold slot_repA in SL. cbn [h_kind h_p h_n] in SL. destruct SL as (_ & PVP & ILA & SREP).
    destruct ILA as (sblk & INsblk & EPV & SBSZ).
    assert (INsL : In sblk (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left. apply In_lib_arenaA. apply LibRepAP.pay_arenaA_sub. exact INsblk. }
    pose proof (blkA_range AI _ _ _ F LA LBL m _ HP INsL) as (SB1 & SB2 & SB3).
    assert (INsB : In (to_ablock sblk) (LBa F LA LBL)) by (apply In_LBa_l; exact INsL).
    (* every live block of the context ends below ATOP *)
    assert (BLK : forall b, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b + ab3_size b <= ATOP).
    { intros b Hb. pose proof (blkA_range AI _ _ _ F LA LBL m _ HP Hb) as (BK & _ & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK. lia. }
    (* ==== inflateMark (MARK, at sp = ac_sp F, its stack floor ac_lo F + 4096) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_mono.
    { eapply (MARK RNG m (bmapA (d_blocks d) LBL) HA FR fc x1 (wz (ac_sp F)) (wz (ac_gp F)) (wz RATP_A) x5 x6 x7 x8 x9
                   x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
                   (ac_lo F + 4096) pv z ist).
      - exact SREP.
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.zi_preA.
        rewrite (MState.unsigned_lit (ac_sp F)) by lia.
        destruct (stk_split psegs m (ac_lo F) (ac_lo F + 4096) (ac_sp F) STK ltac:(lia)) as [_ STH].
        split; [exact MI|]. split; [exact RT|]. split; [exact STH|].
        split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiPureStmtA.ILEAF_STACK_A; lia|].
        split; [lia|]. split; [unfold HIGHMEM_LO; lia|]. split; [lia|].
        split; [clear - A32; Z.div_mod_to_equations; lia|].
        split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 in *;
                eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs); [| | | | | exact SZS0];
                unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiPureStmtA.ILEAF_STACK_A, ARM_STACK_A; lia|].
        split; [exact X1E| exact FRM].
      - (* the stream lies below the stack floor *)
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.zi_apartA,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.strm_ivlsIA,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.blk_ivlsIA.
        constructor; [right; cbn [snd]; pose proof (BLK sblk INsL); unfold ab3_addr, ab3_size in *; lia|].
        apply Forall_forall. intros iv Hiv. apply in_flat_map in Hiv. destruct Hiv as (b & Hb & Hiv).
        destruct (bmapA (d_blocks d) LBL b) as [blk|] eqn:EB; [| destruct Hiv].
        destruct Hiv as [<-|[]]. right. cbn [fst snd].
        assert (INBk : In blk (ac_lb F ++ LA ++ LBL)).
        { apply in_or_app; right; apply in_or_app; right. exact (LibRepAP.bmapA_In _ _ _ _ EB). }
        pose proof (BLK blk INBk). lia.
      - (* the footprint: the image and its shadow, the leaf's stack window, the stream *)
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.zi_fpA.
        rewrite (MState.unsigned_lit (ac_sp F)) by lia.
        split; [exact FIMG|]. split; [exact FIMGS|].
        split; [eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub; [exact FSTK| |];
                unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiPureStmtA.ILEAF_STACK_A; lia|].
        split.
        + intros P' n' H1 H2 H3.
          destruct sblk as [[ps As] ns]. unfold ab3_addr, ab3_size in *. cbn [fst snd] in *.
          apply (A_ksiteA.blk_factsK AI _ _ _ _ _ ps As ns P' n' HP); [| lia| lia| lia].
          change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap ps) As ns)
            with (to_ablock (ps, As, ns)). exact INsB.
        + intros b blk Hb EB P' n' H1 H2 H3.
          assert (INBk : In blk (ac_lb F ++ LA ++ LBL)).
          { apply in_or_app; right; apply in_or_app; right. exact (LibRepAP.bmapA_In _ _ _ _ EB). }
          destruct blk as [[pb' Ab'] nb']. unfold ab3_addr, ab3_size in *. cbn [fst snd] in *.
          apply (A_ksiteA.blk_factsK AI _ _ _ _ _ pb' Ab' nb' P' n' HP); [| lia| lia| lia].
          change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap pb') Ab' nb')
            with (to_ablock (pb', Ab', nb')). apply In_LBa_l. exact INBk. }
    cbv beta. intros ms' (MKR & ZR).
    destruct ZR as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & fc' & m' & -> & FRM'
                    & MU & WM & MI' & RT' & ST' & SZ16 & SREP').
    rewrite (MState.unsigned_lit (ac_sp F)) in MU, ST', SZ16 by lia.
    cbn [app] in MU.
    (* the call wrote only inside [ac_lo F + 4096, ac_sp F) *)
    assert (DJ : forall A n, 0 <= n -> A + n <= ATOP + 4096 -> disjoint_from [(ac_lo F + 4096, ac_sp F)] A n).
    { intros A n H1 H2. cbn [disjoint_from]. split; [lia| exact I]. }
    (* ---- the post ---- *)
    unfold imk_postA. split; [exact MKR|].
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', fc', m'.
    split; [reflexivity|]. split; [exact FRM'|].
    split.
    { (* MemInvAc at m' with the same d / s / c: A_minvA.minvc_close_armA over the call's window *)
      assert (ST'' : stk psegs m' (ac_lo F) (ac_sp F)).
      { destruct (stk_split psegs m (ac_lo F) (ac_lo F + 4096) (ac_sp F) STK ltac:(lia)) as [STL _].
        pose proof (stk_transport_disjoint psegs _ m m' _ _ STL MU WM ltac:(cbn [disjoint_from]; split; [lia| exact I])) as STL'.
        exact (stk_merge psegs m' (ac_lo F) (ac_lo F + 4096) (ac_sp F) STL' ST' ltac:(lia)). }
      assert (SO' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StdioFilesA.stdout_file m' (psa_so s)).
      { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.stdout_file_munchA; [exact SO| exact MU| |];
          apply DJ; lia. }
      assert (SZ' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 psegs m' (ac_sp F) ARM_STACK_A).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 in *.
        eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ASpPres.shz0_munchA; [exact SZS0| exact MU|]. apply DJ; [lia|].
        unfold ARM_STACK_A. rewrite nshz_val by lia. rewrite shadow_of_div. unfold SHB. Z.div_mod_to_equations. lia. }
      assert (V' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT psegs m' (V_A F) c).
      { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT in *.
        eapply (rw_cells_transport psegs); [exact V| exact MU| exact WM|].
        rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vcells_size. apply DJ; [unfold VSIZE; lia|].
        destruct VFK as (c0 & INV & VSZ). pose proof (FKA _ INV) as FKV. cbn in FKV.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FKV.
        unfold V_A, A_V_OFF, A_V_SIZE, VSIZE in *. lia. }
      assert (SCR' : scratch_okA m' d LA).
      { destruct SCR as (Z1 & Z2 & Z3 & Z4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA
                         & C1 & C2 & C3 & C4 & C5 & C6 & C7).
        assert (INA : forall p A n, In (p, A, n) LA -> A + n <= ATOP).
        { intros p A n H. apply (BLK (p, A, n)). apply in_or_app; right; apply in_or_app; left; exact H. }
        assert (I1 : A1 + 8208 <= ATOP) by (apply (INA p1); rewrite ELA; apply in_or_app; right; cbn; tauto).
        assert (I2 : A2 + 16400 <= ATOP) by (apply (INA p2); rewrite ELA; apply in_or_app; right; cbn; tauto).
        assert (I3 : A3 + 32784 <= ATOP) by (apply (INA p3); rewrite ELA; apply in_or_app; right; cbn; tauto).
        assert (W8 : forall w, Z.of_nat (cells_size [C8 w]) = 8) by (intros; reflexivity).
        assert (B1 : forall j, Z.of_nat (cells_size [CB 8192 j]) = 8192) by (intros; vm_compute; reflexivity).
        assert (B2 : forall j, Z.of_nat (cells_size [CB 16384 j]) = 16384) by (intros; vm_compute; reflexivity).
        assert (B3 : forall j, Z.of_nat (cells_size [CB 32768 j]) = 32768) by (intros; vm_compute; reflexivity).
        split; [exact Z1|]. split; [exact Z2|]. split; [exact Z3|]. split; [exact Z4|].
        exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
        split; [eapply (rw_cells_transport psegs); [exact C1| exact MU| exact WM| rewrite W8; apply DJ; lia]|].
        split; [eapply (rw_cells_transport psegs); [exact C2| exact MU| exact WM| rewrite W8; apply DJ; lia]|].
        split; [eapply (rw_cells_transport psegs); [exact C3| exact MU| exact WM| rewrite W8; apply DJ; lia]|].
        split; [eapply (rw_cells_transport psegs); [exact C4| exact MU| exact WM| rewrite W8; apply DJ; lia]|].
        split; [eapply (rw_cells_transport psegs); [exact C5| exact MU| exact WM| rewrite B1; apply DJ; lia]|].
        split; [eapply (rw_cells_transport psegs); [exact C6| exact MU| exact WM| rewrite B2; apply DJ; lia]|].
        eapply (rw_cells_transport psegs); [exact C7| exact MU| exact WM| rewrite B3; apply DJ; lia]. }
      exact (A_minvA.minvc_close_armA LIBA HPA AI glob_shzA (LibRepA.ll_frameA _ _ LL) (LibRepA.ll_vmA _ _ LL) GS_ACI ACI_FILE ACI_BUF
               F RNG d d s s m m' [(ac_lo F + 4096, ac_sp F)] [] c c LA LBL errv MO (actx_okA_site _ AOK) MU WM
               (warmA_cons_stk F (ac_lo F + 4096) (ac_sp F) [] [] ltac:(lia) ltac:(lia) (warmA_nil F [])) (fun iv H => match H with end)
               MI' ST'' SO' eq_refl SZ' SCR' V' REL WF eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl). }
    (* presFA with the empty window: every client address of the context lies below ATOP or at / above ac_sp F *)
    intros a Ha C. unfold aclientA in C.
    assert (Ha' : outside [(ac_lo F + 4096, ac_sp F)] a).
    { cbn [outside]. split; [| exact I].
      destruct C as [[C1 _]|[(b & Hb & C)|[(b & Hb & C & _)|[(C & _)|(a' & [C|(b & Hb & C)] & _ & ->)]]]].
      - lia.
      - assert (Hb' : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
        pose proof (BLK b Hb'). lia.
      - pose proof (FKA b Hb) as FB.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FB. lia.
      - destruct C as (iv & IN & I1 & I2).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv IN) as X1.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in X1. lia.
      - rewrite shadow_of_div. unfold SHB. Z.div_mod_to_equations. lia.
      - pose proof (FKA b Hb) as FB.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in FB.
        rewrite shadow_of_div. unfold SHB. Z.div_mod_to_equations. lia. }
    split; [apply MU; rewrite Mem.wa_unsigned by lia; exact Ha'| intros W0; apply WM; exact W0].
  Qed.
End ImkSiteAProof.
