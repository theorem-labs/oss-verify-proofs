(*                      (                                                 ;            's YES       , form       ): PROOF of
   the AU site                                                  (mine, f307dca3, placed in l0bj) at the AU instance (RA-1)
   librep := LibRepA.librepA srep_defA srep_infA trepA tfpA, hp := LibRepA.hpA. Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.inflateSetDictionary_siteA_r2_proof.
   Route: the 11-15 ASan+UBSan arm 16 D17b/Both/DUA/Sp/A_setdictA.v l.468-656 (           , replay 0) from the call on: the
   slot's stream and sc_dict's scratch payload out of the opened invariant, the call through ZI_SD
   (A_irwStmt.inflateSetDictionary_stmtA) with its leaf kept (A_zleafA.implMDA_leaves, for CARq / CARw by DU/ZtKeepQ), the
   slot re-filed by A_refileIG.refile_infGA (11-15 Section hypothesis REFILE_G, here proved), closed into MemInvAc.
   Section laws (                    as the 11-15 arm, ONE LAWS projected inside): REPL : LibRepA.rep_lawsA,
   LAWS : sites/au/AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA (ed.2: GS_ACI and the ACI_* client ranges), ACI_GOTSTD /
   ACI_STDC : RelroLawsA's, HCI : A_hookStmt.hook_ciA (the zalloc hook's cells; not in LAWS), ZI_SD (    , the zlib
   contract), SREP_IA : srep_infA <-> ZiRepA.srep_infA (closes by iff_refl at the composition's ZiRepA instance).
   Small pure lemmas without a built r2 twin are restated under their 11-15 names (          ). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Inflate InflateCarDef InflateCarReq.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU ZtKeepQ.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt A_irwStmt ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_minvA LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP A_ksiteA A_hsiteS A_refileIS A_refileIG A_zleafA RelroLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require AsanLawsA_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites Require Import inflateSetDictionary_siteA_r2.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Ltac zlen := cbv beta delta [ZIface.zlength Prelim.zlength] in *.

(** 11-15 P_infO_lib.v l.85 (rw_cells_C8_eqO), over any segment list;     *)
Lemma rw_cells_C8_eqA : forall ps (m : word -> option byte) A (x y : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells ps m A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells ps m A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 y] -> x = y.
Proof.
  intros ps m A x y R1 R2.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.SysStep.rw_cells_bytes_at _ _ _ _ R1) as (_ & _ & H1).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.SysStep.rw_cells_bytes_at _ _ _ _ R2) as (_ & _ & H2).
  cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cbytes] in H1, H2.
  rewrite !app_nil_r in H1, H2.
  assert (E : Mem.le8 x = Mem.le8 y).
  { apply List.nth_error_ext. intros i. pose proof (Mem.length_le8 x) as Lx. pose proof (Mem.length_le8 y) as Ly.
    destruct (Nat.lt_ge_cases i 8) as [LT|GE].
    - rewrite <- (H1 i ltac:(lia)), <- (H2 i ltac:(lia)). reflexivity.
    - rewrite (proj2 (nth_error_None (Mem.le8 x) i)) by lia. rewrite (proj2 (nth_error_None (Mem.le8 y) i)) by lia. reflexivity. }
  rewrite <- (Mem.le_bytes_to_word_le8 x), <- (Mem.le_bytes_to_word_le8 y), E. reflexivity.
Qed.

Section ISetDictSiteAProof.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable srep_defA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> DslZlib.zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : DslZlib.zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Variable glob_shzA : mem -> Prop.
  #[local] Abbreviation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  #[local] Abbreviation LIB := (librepA srep_defA srep_infA trepA tfpA).
  (** the laws (11-15 A_setdictA.v l.171-220;                   ) *)
  Hypothesis REPL : rep_lawsA srep_defA srep_infA trepA tfpA.
  Hypothesis LAWS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sites.AsanLawsA_r2.asan_lawsA_r2 AI glob_shzA.
  Hypothesis ACI_GOTSTD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.got_std_lawA.
  Hypothesis ACI_STDC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.RelroLawsA.stdc_lawA.
  Hypothesis HCI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA CI.
  (** inflateSetDictionary's whole call (    ) and the instance's inflate streams (11-15 l.216-218) *)
  Hypothesis ZI_SD : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.inflateSetDictionary_stmtA AI RESV.
  Hypothesis SREP_IA : forall m L HA pv z st,
    srep_infA m L HA pv z st <-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.srep_infA m L HA pv z st.

  (** hpA does not look into an inflate stream (A_refileIG's HPI at hpA) *)
  Lemma hpA_infSD : forall z st z' st' pv, hpA (Some (ZO_inf z st)) pv -> hpA (Some (ZO_inf z' st')) pv.
  Proof. intros z st z' st' pv H. exact H. Qed.

  Theorem inflateSetDictionary_siteA_r2_proof : inflateSetDictionary_siteA_r2_stmt RESV LIB hpA AI glob_shzA.
  Proof.
    unfold inflateSetDictionary_siteA_r2_stmt.
    intros F RNG d s m c LA LBL errv slot hnv z ist dp dc
           x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK FP MO DI SLT NTH SDC DCB DCR DCL SLI ANR ARS TR2 TR1 ES1 SZW SWW X1E FRM.
    (* ---- the laws ---- *)
    pose proof REPL as (SDF & SIF & SDM & SIM & TRF & TFP & TAR & TCE & TBE & TTT).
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
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INB & STOP & FAKE & FKA & VFK & U2 & U1 & VR & VIM & VAB & ATR).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & FFK & FV & FVS & FFR & FFRS).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK
                      & AUX & RT & SZS0 & SW0 & SZV & GS & VH & PEN).
    fold (LBa F LA LBL) in HP.
    destruct LR as (HA & LX).
    pose proof LX as (_ & (_ & SLR) & LRL & _ & _ & _ & _ & _ & _ & ZTI & _).
    unfold ZI2_TICKS_A_r2 in ANR.
    assert (SPR : 0 <= ac_sp F < 2^64) by (unfold ARM_STACK_A in LOS; lia).
    (* ---- sc_dict: dp is the third scratch block's payload ---- *)
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA
                       & C1 & C2 & C3 & C4 & B1 & B2 & B3).
    assert (IN3L : In (p3, A3, 32784) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; left; reflexivity. }
    pose proof (blkA_range AI _ _ _ F LA LBL m _ HP IN3L) as (Z1 & Z2 & Z3).
    unfold ab3_addr, ab3_size in Z1, Z2, Z3. cbn [fst snd] in Z1, Z2, Z3.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in Z1.
    assert (Z1' : AddrAU.img_hi <= A3) by lia. clear Z1.
    assert (DPR : 0 <= dp <= 2^64) by (destruct DCB as (D0 & D1 & _); lia).
    assert (ESD : dp = A3 + 16).
    { pose proof (rw_cells_C8_eqA _ _ _ _ _ SDC C3) as E. apply (f_equal bv_unsigned) in E.
      rewrite (MState.unsigned_lit (A3 + 16)) in E by lia.
      rewrite Z_to_bv_unsigned in E. unfold bv_wrap, bv_modulus in E. change (2 ^ Z.of_N 64) with (2^64) in E.
      destruct (Z.eq_dec dp (2^64)) as [Eq|Ne].
      - subst dp. rewrite Z_mod_same_full in E. lia.
      - rewrite Z.mod_small in E by lia. exact E. }
    subst dp.
    assert (TLE3 : scr_tailA LA = [(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]).
    { unfold scr_tailA. rewrite ELA, length_app. cbn [length].
      replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia.
      rewrite skipn_app, skipn_all2 by lia. replace (length LA0 + 1 - length LA0)%nat with 1%nat by lia. reflexivity. }
    set (S3 := [(A3 + 16, A3 + 16 + 32768)]).
    assert (SI3 : scr_ivsA LA S3).
    { intros iv [<-|[]]. exists (p3, A3, 32784). split; [rewrite TLE3; cbn; tauto|]. unfold ab3_addr, ab3_size; cbn [fst snd]. lia. }
    pose proof (scr_factsA_of AI _ _ _ F LA LBL m S3 HP SI3) as SF3.
    assert (IN3B : In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p3) A3 32784) (LBa F LA LBL)).
    { change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p3) A3 32784)
        with (to_ablock (p3, A3, 32784)). apply In_LBa_l. exact IN3L. }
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
    pose proof DCL as DCL'. zlen.
    assert (NR : 0 <= Z.of_nat (length dc)) by lia.
    (* ==== inflateSetDictionary (ZI_SD, at sp = ac_sp F) ==== *)
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplAKit.implMDA_mono.
    { apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zleafA.implMDA_leaves.
      eapply ZI_SD with (L := ac_L F) (RNG := RNG) (d := d) (s := s) (LB := ac_lb F ++ LA) (LBL := LBL) (FK := ac_fk F)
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
          | |- _ + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.ISDW_STACK_A <= _ =>
              unfold ARM_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.ISDW_STACK_A,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.HOOK_STACK_A,
                OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK in *; lia
          | |- _ <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top _ => exact STOP
          | |- _ mod 16 = 0 => clear - A32; Z.div_mod_to_equations; lia
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 _ _ _ _ => exact SZW
          | |- _ = Z_to_bv 64 RATP_A => reflexivity
          | |- bv_unsigned _ mod 2 = 0 => exact X1E
          | |- frm0 _ => exact FRM
          | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng _ _ _ => first [exact FSTK| exact FSTKS| exact FIMG| exact FIMGS]
          | |- ?g => idtac "UNM" g; fail "UNMATCHED"
          end.
      - exact TR2.
      - exact TR1.
      - apply (proj1 (SREP_IA _ _ _ _ _ _)). exact SREP.
      - exists sblk. split; [rewrite <- app_assoc; exact INsL| unfold ab3_addr, ab3_size in *; lia].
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
            with (to_ablock (pb', Ab', nb')). apply In_LBa_l. exact INBk.
      - exact DCB.
      - exact DCR.
      - zlen; lia.
      - lia.
      - exists (p3, A3, 32784). split; [rewrite <- app_assoc; exact IN3L|].
        unfold ab3_addr, ab3_size; cbn [fst snd]. zlen; lia.
      - left. zlen. lia.
      - (* the dictionary (sc_dict's payload) lies apart from the stream *)
        intros a Ha. pose proof (sfa_blk _ _ _ _ SF3) as SFB.
        split.
        + intros Hs. unfold fp_strmA in Hs.
          destruct (SFB (A3 + 16, A3 + 16 + 32768) sblk (or_introl eq_refl)
                      ltac:(apply in_or_app; right; apply in_or_app; left; apply LibRepAP.pay_arenaA_sub; exact INsblk))
            as [X|X]; cbn [fst snd] in X; unfold ab3_addr, ab3_size in *; zlen; lia.
        + intros (b & blk & Hb & EB & Hr).
          destruct (SFB (A3 + 16, A3 + 16 + 32768) blk (or_introl eq_refl)
                      ltac:(apply in_or_app; right; apply in_or_app; right; exact (LibRepAP.bmapA_In _ _ _ _ EB)))
            as [X|X]; cbn [fst snd] in X; zlen; lia.
      - exact SLI.
      - (* the slot's carrier: the table invariant's INF_CAR *)
        pose proof ZTI as (_ & _ & _ & _ & _ & _ & _ & _ & ICAR & _).
        apply (ICAR {| h_kind := K_INF; h_p := Some (ZO_inf z ist); h_n := hnv |} z ist); [| reflexivity].
        rewrite <- NTH, nthN_nth. apply nth_In. rewrite (vw_h_len _ WF). exact SLT'. }
    cbv beta. intros [[ist' zr] d'] s' RNG' ms' [PO LEAF].
    (* the model's row at the call's leaf: CARq and CARw kept (DU/ZtKeepQ.isetdict_carq / isetdict_carw) *)
    assert (CQW : (InflateCarReq.CARq ist -> InflateCarReq.CARq ist') /\ (InflateCarReq.CARw ist -> InflateCarReq.CARw ist')).
    { destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zleafA.zliftD_leafA _ _ _ _ _ _ _ _ _ LEAF) as (g & EZL).
      cbv beta in EZL. cbn [fst] in EZL.
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtKeepQ.isetdict_carq _ _ _ _ _ _ _ _ _ EZL)
             | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.ZtKeepQ.isetdict_carw _ _ _ _ _ _ _ _ _ EZL)]. }
    cbv beta iota delta [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.isdw_postA] in PO.
    destruct PO as (FPLE & i0 & i1 & i2 & i3 & i4 & i5 & i6 & i7 & i8 & i9 & i10 & i11 & i12 & i13 & FR' & fc' & m' & nb & NL
                    & -> & FRM' & ED & AN & NBF & NBND & LRN & HP' & SOE & AEF' & MI' & RT' & STK' & SZS' & FRK & RCR
                    & PERM & SREP' & CARK & HEADK).
    rewrite (MState.unsigned_lit (ac_sp F)) in STK', SZS', FRK by lia.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le (ac_L F) _ _ FPLE) as FPK.
    (* ==== the slot re-filed (A_refileIG.refile_infGA = the 11-15 Section hypothesis REFILE_G) ==== *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIG.refile_infGA srep_defA srep_infA trepA tfpA AI
                  TFP ACI_DSLC hpA glob_shzA REPL hpA_infSD GS_ACI ACI_ERRNO ACI_GOTSTD ACI_STDC ACI_AUXV ACI_FILE ACI_BUF
                  ACI_SSP ACI_BUFH ACI_RSEG) as RG.
    destruct (RG F RNG RNG' d d' s s' m m' c LA LBL NL errv HA slot z (zr_strm zr) ist ist' hnv pv (ac_sp F) nb
                AOK MO LX DI SLT NTH (eq_sym PWS) ltac:(unfold ARM_STACK_A in LOS; lia) ltac:(lia) FPK
                ltac:(intros a H1 H2 H3; apply FRK; [exact H1| unfold LBa in H2; rewrite <- app_assoc; exact H2
                                                    | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_irwStmt.isdX,
                                                        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_refileIS.strm_XIA in *; tauto])
                ED AN ltac:(lia) NBF NBND LRN
                ltac:(unfold LBa; rewrite <- app_assoc in HP'; exact HP') SOE AEF' MI' RT' STK'
                (proj2 (SREP_IA _ _ _ _ _ _) SREP') PERM (LibRepA.cars_step _ _ CARK (proj1 CQW) (proj2 CQW))
                (or_intror HEADK)) as (MOR & PRR & DIR & LXR).
    (* ==== the post ==== *)
    split; [exact FPK|].
    unfold isdA_postA. cbv beta iota.
    exists i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, FR', fc', m', nb.
    split; [reflexivity|]. split; [exact FRM'|]. split; [exact RCR|].
    split; [exact ED|]. split; [unfold ZI2_TICKS_A_r2; lia|].
    split; [exact NBF|]. split; [exact NBND|].
    split; [| exact PRR].
    apply (proj2 (MemInvAc_iff LIB hpA AI glob_shzA F RNG' _ s' m' c)).
    exists LA, (NL ++ LBL), errv. exact MOR.
  Qed.
End ISetDictSiteAProof.
