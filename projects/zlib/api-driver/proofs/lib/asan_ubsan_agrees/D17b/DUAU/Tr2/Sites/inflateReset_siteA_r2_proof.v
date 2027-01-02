(*                        (AU_A15;            's YES       , form       ): PROOF of the AU site
                                            ED.2 (mine, 7a3c56e8, placed l0bn) at the AU instance (RA-1 ed.2)
   librep := LibRepA.librepA ZdRepA.srep_defA ZiRepA.srep_infA ZtRepA.trepA ZtRepA.tfpA, hp := LibRepA.hpA.
   Module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflateReset_siteA_r2_proof.
   Route: the 11-15 ASan+UBSan arm 15 D17b/Both/DUA/Sp/A_resetA.v l.930-1037 (           , replay 0), the which = 0 call on:
   the slot's stream out of the opened invariant, the call through IR (A_irwStmt.inflateReset_stmtA, the zfree hook's free
   inside) with its leaf kept (A_zleafA.implMDA_leaves, for CARw by InflateCarrier14.carw_resetH), the slot re-filed by
   Sp/A_refileIF.refile_infFA (the 11-15 Section hypothesis REFILE_F l.370, here PROVED:                         ), closed
   into MemInvAc; dinv and mfA of the shrunk D-state as ZdKillA1.dinv_killA. Layout as          's AU
   sites/au/inflateSetDictionary_siteA_r2_proof.v (REFILE G).
   Section hypotheses, each an 11-15 Both DUA/Sp/A_resetA.v hypothesis carried to r2 (brief item 2):
   - RL : LibRepA.rep_lawsA at the instance = 11-15 REPL (l.374);
   - LAWS : sites/au/AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA = 11-15 GS_ACI, ACI_DSLC, ACI_ERRNO, ACI_AUXV, ACI_FILE,
     ACI_BUF, ACI_SSP, ACI_BUFH, ACI_RSEG (l.339-353) in ONE law, projected inside (                  , as the setdict proof);
   - ACI_GOTSTD / ACI_STDC : RelroLawsA's = 11-15 l.346-347;
   - HCI : Zi/A_hookStmt.hook_ciA CI = 11-15 l.354;
   - IR : Zi/A_irwStmt.inflateReset_stmtA AI RESV = 11-15 l.364 (the zlib contract,     ).
   Not carried: SREP_IA (l.366) closes at ZiRepA.srep_infA (the instance), REFILE_F (l.370) is proved.
   NEW pure lemmas (no AU home found,     search over DUAU/Tr2/Sp A_ksiteS / A_ksiteA / ArmKit25A / ArmKitM2A):
   mfA_blocksR (A_ksiteS.mfA over sd_blocks); ir2_fr_inclR (     the 11-15 A_resetA.v l.153 lemma, same name). Their one
   home is this file; sites/au/inflateReset2_siteA_r2_proof.v restates them (and hpA_infR) as Local Lemmas under the same
   names (   ), so it does not Require this site proof. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState InflateSync InflateCarDef InflateCarReq InflateCarrier14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplA ImplAKit RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmCells VmRepA ArmSpecA ZHooksD DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt A_irStmt A_irwStmt ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA ZdKillA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP A_ksiteS A_ksiteA A_hsiteS A_refileIS A_refileIF A_zleafA RelroLawsA ShadowKitA ZKillPendA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import inflateReset_siteA_r2.   (* LAST *)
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

(** the shrunk D-state of a freeing call (the table only) is an arm step of any budget (A_ksiteS.mfA) *)
Lemma mfA_blocksR : forall k (d : DS) bl, 0 <= k -> d_pc d <= d_fe d ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_ksiteS.mfA k d (sd_blocks d bl).
Proof.
  intros k d bl K PC. destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

(** 11-15 Both DUA/Sp/A_resetA.v l.153 (   , same name): the ids inflateReset / inflateReset2 free are the stream's *)
Lemma ir2_fr_inclR : forall st st', incl (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.ir2_frA st st') (inf_blksA st).
Proof.
  intros st st' x. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.ir2_frA.
  destruct (is_window_blk st) as [bw|] eqn:E; destruct (is_window_blk st'); intros H; try destruct H as [<-|[]];
    try destruct H.
  unfold inf_blksA. rewrite E. cbn. right; left; reflexivity.
Qed.

(** hpA does not look into an inflate stream (A_refileIF's HPI at hpA) *)
Lemma hpA_infR : forall z st z' st' pv, HPA (Some (ZO_inf z st)) pv -> HPA (Some (ZO_inf z' st')) pv.
Proof. intros z st z' st' pv H. exact H. Qed.

Section IResetSiteAProof.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  (** the laws (11-15 A_resetA.v l.339-354, l.374) *)
  Hypothesis RL : rep_lawsA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA CI.
  (** inflateReset's whole call (    ; 11-15 l.364) *)
  Hypothesis IR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.inflateReset_stmtA AI RESV.

  Theorem inflateReset_siteA_r2_proof : inflateReset_siteA_r2_stmt LIBA HPA AI glob_shzA RESV.
  Proof.
    unfold inflateReset_siteA_r2_stmt.
    intros F RNG d s m c slot hnv z ist
           x1 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK S1SP FP MC DI PCFE ANR ARS SLT NTH X1E FRM.
    (* ---- the laws ---- *)
    pose proof RL as (SDF & SIF & SDM & SIM & TRF & TFP & TAR & TCE & TBE & TTT).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_gs_frame _ _ LAWS) as GS_ACI.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_dslc _ _ LAWS) as ACI_DSLC.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_errno _ _ LAWS) as ACI_ERRNO.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_auxv _ _ LAWS) as ACI_AUXV.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_file _ _ LAWS) as ACI_FILE.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_buf _ _ LAWS) as ACI_BUF.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_ssp _ _ LAWS) as ACI_SSP.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_bufh _ _ LAWS) as ACI_BUFH.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.al_aci_rseg _ _ LAWS) as ACI_RSEG.
    (* ---- the context, the footprint, the opened invariant ---- *)
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & U2 & U1 & VR & VIM & VAB & VAB2 & SMF0 & SMF3 & ATR).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FFK & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    destruct (proj1 (MemInvAc_iff LIBA HPA AI glob_shzA F RNG d s m c) MC) as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
    fold (LBa F LA LBL) in HP.
    destruct LR as (HA & LX).
    pose proof LX as (_ & (_ & SLR) & LRL & _ & _ & _ & _ & _ & _ & ZTI & _).
    assert (SPR : 0 <= ac_sp F < 2^64) by (unfold ARM_STACK_A in LOS; lia).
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
    (* the slot's carriers: the table invariant's INF_CAR *)
    assert (CARS0 : LibRepA.CARS ist).
    { pose proof ZTI as (_ & _ & _ & _ & _ & _ & _ & _ & ICAR & _).
      apply (ICAR {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |} z ist); [| reflexivity].
      rewrite <- NTH, nthN_nth. apply nth_In. rewrite (vw_h_len _ WF). exact SLT'. }
    (* ==== inflateReset (IR, at sp = ac_sp F; the zfree hook's free inside) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zleafA.implMDA_leaves.
      eapply IR with (L := ac_L F) (RNG := RNG) (d := d) (s := s) (LB := ac_lb F ++ LA) (LBL := LBL) (FK := ac_fk F)
                     (HA := HA) (lo := ac_lo F).
      - unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.zi_hook_preA.
        rewrite (MState.unsigned_lit (ac_sp F)) by lia.
        repeat match goal with |- _ /\ _ => split end;
          lazymatch goal with
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP _ _ _ _ _ _ => rewrite <- app_assoc; exact HP
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok _ _ => exact ARS
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA _ => exact HCI
          | |- LibRepA.lbl_relA _ _ => exact LRL
          | |- aef_cells _ _ _ _ _ => exact AEF
          | |- 0 <= d_sched32 _ => exact (proj1 (vw_sched32 _ WF))
          | |- d_sched32 _ < _ => exact (proj2 (vw_sched32 _ WF))
          | |- 0 <= d_alloc_n _ => pose proof (vw_alloc_n _ WF); lia
          | |- d_alloc_n _ + 1 < _ => lia
          | |- Forall _ (d_cfg _) => exact (vw_cfg _ WF)
          | |- ids_ok _ _ => exact (di_ids _ DI)
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv _ _ => exact MI
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA _ => exact RT
          | |- stk _ _ _ _ => exact STK
          | |- ATOP + 4096 <= _ => exact ALO
          | |- HIGHMEM_LO <= _ => unfold HIGHMEM_LO; lia
          | |- _ + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.IR_STACK_A <= _ =>
              unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.IR_STACK_A,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK in *; lia
          | |- _ <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top _ => exact STOP
          | |- _ mod 16 = 0 => clear - A32; Z.div_mod_to_equations; lia
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 _ _ _ _ =>
              unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 in *;
              eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ShadowKitA.shz0_sub psegs); [| | | | | exact SZS0];
              unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.IR_STACK_A,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK in *; lia
          | |- _ = Z_to_bv 64 RATP_A => reflexivity
          | |- bv_unsigned _ mod 2 = 0 => exact X1E
          | |- frm0 _ => exact FRM
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng _ _ _ => first [exact FSTK| exact FSTKS| exact FIMG| exact FIMGS]
          | |- ?g => idtac "UNM" g; fail "UNMATCHED"
          end.
      - apply atraces_inA; [exact ATR| unfold ATRACES_A; repeat first [left; reflexivity| right]].
      - exact SREP.
      - exact (LibRepA.cars_carq _ CARS0).
      - exact (LibRepA.cars_carw _ CARS0).
      - exists sblk. split; [| unfold ab3_addr, ab3_size in *; lia].
        apply in_or_app; right. apply In_lib_arenaA. apply LibRepAP.pay_arenaA_sub. exact INsblk.
      - (* the stream lies below the arm's stack *)
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.zi_apartA,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.strm_ivlsIA,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.blk_ivlsIA.
        constructor; [right; cbn [snd]; unfold ab3_addr, ab3_size in *; lia|].
        apply Forall_forall. intros iv Hiv. apply in_flat_map in Hiv. destruct Hiv as (b & Hb & Hiv).
        destruct (bmapA (d_blocks d) LBL b) as [blk|] eqn:EB; [| destruct Hiv].
        destruct Hiv as [<-|[]]. right. cbn [fst snd].
        assert (INBk : In blk (ac_lb F ++ LA ++ LBL)).
        { apply in_or_app; right; apply in_or_app; right. exact (LibRepAP.bmapA_In _ _ _ _ EB). }
        pose proof (blkA_range AI _ _ _ F LA LBL m _ HP INBk) as (_ & _ & BT). lia.
      - (* the stream's footprint: its z_stream and its blocks, slices of live heap blocks *)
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
    cbv beta. intros [[[ist' z'] rcv] d'] s' RNG' ms' [PO LEAF].
    (* the model's row at the call's leaf: CARw kept (InflateCarrier14.carw_resetH); CAR and CARq are the post's *)
    assert (WS : InflateCarReq.CARw ist -> InflateCarReq.CARw ist').
    { destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zleafA.zliftD_leafA _ _ _ _ _ _ _ _ _ LEAF) as (g & EZL).
      cbv beta in EZL. cbn [fst] in EZL.
      intros CW. exact (InflateCarrier14.carw_resetH _ _ _ _ _ _ _ _ _ EZL CW). }
    cbv beta iota delta [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.irw_postA] in PO.
    destruct PO as (FPK & i0 & i1 & i2 & i3 & i4 & i5 & i6 & i7 & i8 & i9 & i10 & i11 & i12 & i13 & FR' & fc' & m'
                    & -> & FRM' & ED & HP' & SOE & AEF' & MI' & RT' & STK' & SZS' & FRK & RCR & PERM & SREP' & CAR'
                    & HD0 & HDN & CQ').
    subst d'.
    rewrite (MState.unsigned_lit (ac_sp F)) in STK', SZS', FRK by lia.
    set (fr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.ir2_frA ist ist') in *.
    (* ==== the slot re-filed (Sp/A_refileIF.refile_infFA = the 11-15 Section hypothesis REFILE_F) ==== *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIF.refile_infFA
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.trepA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZtRepA.tfpA
                  AI TFP ACI_DSLC HPA glob_shzA RL hpA_infR GS_ACI ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
                  ACI_SSP ACI_BUFH ACI_RSEG) as RF.
    destruct (RF F RNG RNG' d s s' m m' c LA LBL errv HA slot z z' ist ist' hnv pv (ac_sp F) fr
                (actx_okA_site _ AOK) MO LX DI SLT NTH (eq_sym PWS) ltac:(unfold ARM_STACK_A in LOS; lia) ltac:(lia) FPK
                ltac:(intros a H1 H2 H3; apply FRK; [exact H1| unfold LBa in H2; rewrite <- app_assoc; exact H2
                                                    | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIS.strm_XIA in H3; exact H3])
                (ir2_fr_inclR ist ist')
                ltac:(unfold LBa; rewrite <- app_assoc in HP'; exact HP') SOE AEF' MI' RT' STK'
                SREP' PERM (LibRepA.cars_step _ _ CAR' (fun _ => CQ') WS)
                ltac:(destruct (Z.eq_dec rcv Z_OK) as [R|R]; [left; exact (HD0 R)| right; rewrite (HDN R); reflexivity]))
      as (MOR & PRR & DIR & LXR).
    (* ==== the post ==== *)
    split; [exact FPK|].
    cbv beta iota.
    exists i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, FR', fc', m'.
    split; [reflexivity|]. split; [exact FRM'|]. split; [exact RCR|].
    split; [exact (ZKillPendA.dinv_blocksA _ _ DI (ZdKillA1.ids_ok_bremsA _ _ _ (di_ids _ DI)))|].
    split; [exact (mfA_blocksR 2 d _ ltac:(lia) PCFE)|].
    split; [| exact PRR].
    apply (proj2 (MemInvAc_iff LIBA HPA AI glob_shzA F RNG' _ s' m' c)).
    exists LA, (lremsA fr (d_blocks d) LBL), errv. exact MOR.
  Qed.
End IResetSiteAProof.
