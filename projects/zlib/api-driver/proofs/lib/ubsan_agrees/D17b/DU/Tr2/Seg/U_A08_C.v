(*                        (                   ,              ): STAGE C of r2 UBSan arm 8 [def_header] (         UBSAN, pin
                       , lps         ), target_run+0x1794 .. +0x17b8. Module SegUS05J.U_A08_C.
     u8_comm_of_tail : a8_tail_stmt librep hp -> a8_comm_stmt librep hp
   (statements:          's SegUA08.U_A08_stages, read only).                                              dhdr_comm (and its
   dhdr_comm_fin / dhdr_seth,       , plain-tactic source w2): the comment's flag, s3 / s6 / s11 re-set (us19: the basis from
   the constant band B at SPF + 224), no comment -> deflateSetHeader's stage at once, a comment -> dsl_cstr(V), the pointer's
   store [sd a0,56(s0)], deflateSetHeader's stage. The struct is handed to the tail in du/HdNew_r2's form (hdr_cellsO,
   SegUS05J.U_A08_NC.a8_struct_hdrO) with the header a8_gzhO's facts (hdr_fitsO, the three max fields and done 0, hdr_nul,
   hdr_xlen), as 11-15 dhdr_seth. The flag call, a8K_callV / a8K_storeH, dsl_cstr: as SegUS05J.U_A08_N.
   SECTION HYPOTHESES: LR_FRAME, MALLOC : rmalloc_stmt, TW : towrite_stmt (as SegUS05J.U_A08_NC). *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame MState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Pf Require Import F_printf_iface.   (* towrite_stmt *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm USpPres U_u8 A26_sim.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad DslPrimD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require ArmKitP VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import PA_fr_lib PA_minv PA_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require PA_model.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import LibRepPin_r2 HdNew_r2 dsl_flag_spec_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require u8_pre_ofA_r2_proof dsl_flag_spec_r2_proof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A08_cseg U_A08_cstr U_A08_NC.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_A08_seg U_A08_model U_A08_head U_A08_stages.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Local Ltac zl8g := cbv beta delta [ZIface.zlength Prelim.zlength DslBytes.byte].
Local Ltac zl8h H := cbv beta delta [ZIface.zlength Prelim.zlength DslBytes.byte] in H.

(** the header the arm files fits its cells, and its extra_len fits 31 bits (11-15 P_dhdrO_c.v dhdr_seth's lines) *)
Lemma a8_gzh_fitsO : forall (text : bool) (time : Z) (os xf : N) (hcrc : bool) (ex nm cm : option (list Z)),
  0 <= time < 2^32 -> (os < 256)%N -> (xf < 256)%N -> 0 <= xlenO ex < 2^16 ->
  hdr_fitsO (a8_gzhO text time os xf hcrc ex nm cm).
Proof.
  intros text time os xf hcrc ex nm cm TR OSR XFR XLR. unfold hdr_fitsO, a8_gzhO.
  cbn [gzh_text gzh_time gzh_xflags gzh_os gzh_extra_len gzh_extra_max gzh_name_max gzh_comm_max gzh_hcrc gzh_done].
  change (match ex with Some l => zlength l | None => 0 end) with (xlenO ex).
  repeat split; try lia; first [destruct text; lia | destruct hcrc; lia].
Qed.

Lemma xlenO_range : forall (m : mem) pre ex eb pe, hbufO m pre ex eb pe -> 0 <= xlenO ex < 2^16.
Proof.
  intros m pre ex eb pe HBE. revert HBE. unfold hbufO, xlenO. destruct ex as [l|]; intros HBE; [| lia].
  destruct HBE as (_ & _ & _ & _ & _ & LN). zl8h LN. zl8g. lia.
Qed.

Section U8C.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
    arena_blocks_of d LA -> librep m' d ps LA LBL.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis TW : towrite_stmt.

  (** the tail stage from the struct in the arm's four parts (11-15 P_dhdrO_c.v:149 dhdr_seth, at the r2 tail statement) *)
  Lemma dhdr_sethO : a8_tail_stmt librep hp ->
    forall (F : actxP) (d dT : DS) (m mT : mem) (st : PState) (cT : vmc) (LA0 pre : list block) (b : DS)
      (slot : N) (hnv : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rw pv : Z)
      (text : bool) (time : Z) (os xf : N) (hcrc : bool) (ex nm cm : option (list Z))
      (hb eb nb cb : block) (pe pn pc : Z) (FR : bvmap 5 word) (fc : bv 32)
      (y1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x26 x28 x29 x30 x31 : word),
    pactx_ok F -> arm_room d -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dT st mT cT ->
    a8_struct mT (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) (xlenO ex) (if hcrc then 1 else 0) pe pn pc ->
    0 <= time < 2^32 -> (os < 256)%N -> (xf < 256)%N ->
    hbufO mT pre ex eb pe -> hbufO mT pre nm nb pn -> hbufO mT pre cm cb pc ->
    (ex <> None -> eb <> hb) -> (nm <> None -> nb <> hb /\ (ex <> None -> nb <> eb)) ->
    (cm <> None -> cb <> hb /\ (ex <> None -> cb <> eb) /\ (nm <> None -> cb <> nb)) ->
    (forall l, nm = Some l -> In 0 l) -> (forall l, cm = Some l -> In 0 l) -> frm0 fc ->
    implM psegs (a8_tailMO slot hnv ds1 z1 hn1 rw (a8_gzhO text time os xf hcrc ex nm cm) dT) st (a8_qacc librep hp F d m)
      (MS (mkR y1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7 (Z_to_bv 64 (blk_addr hb + 16)) x9
               x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 P_FNV_BASIS)
               (Z_to_bv 64 rw) (Z_to_bv 64 8) (Z_to_bv 64 (ac_sp F + P_VH_OFF)) (Z_to_bv 64 pv) (Z_to_bv 64 PDSL_STATICS)
               (Z_to_bv 64 (ac_sp F + P_VH_END)) x26 (Z_to_bv 64 1) x28 x29 x30 x31)
          FR (Z_to_bv 64 U8_SETH) fc None mT (seg_rom psegs)).
  Proof using Type.
    intros TAIL F d dT m mT st cT LA0 pre b slot hnv ds1 z1 hn1 rw pv text time os xf hcrc ex nm cm hb eb nb cb pe pn pc FR fc
           y1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x26 x28 x29 x30 x31
           AOK ROOM NOK NLE NSK K STR TR OSR XFR HBE HBN HBC DE DN DC NULN NULC FRM.
    pose proof (xlenO_range _ _ _ _ _ HBE) as XLR.
    eapply (TAIL F d dT m mT st cT LA0 pre b slot hnv ds1 z1 hn1 rw pv (a8_gzhO text time os xf hcrc ex nm cm) hb eb nb cb pe pn pc FR fc);
      [ exact AOK | exact ROOM | exact NOK | exact NLE | exact NSK | exact K
      | exact (a8_struct_hdrO mT (blk_addr hb) text time os xf hcrc ex nm cm pe pn pc STR)
      | exact (a8_gzh_fitsO text time os xf hcrc ex nm cm TR OSR XFR XLR)
      | reflexivity | reflexivity | reflexivity | reflexivity
      | cbn [a8_gzhO gzh_extra_len]; change (match ex with Some l => zlength l | None => 0 end) with (xlenO ex); lia
      | cbn [a8_gzhO gzh_hcrc]; destruct hcrc; lia
      | split; [exact NULN| exact NULC]
      | exact (a8_gzh_xlenO text time os xf hcrc ex nm cm)
      | exact HBE | exact HBN | exact HBC | exact DE | exact DN | exact DC | exact FRM ].
  Qed.

  Theorem u8_comm_of_tail : a8_tail_stmt librep hp -> a8_comm_stmt librep hp.
  Proof using LR_FRAME MALLOC TW.
    intros TAIL. unfold a8_comm_stmt.
    intros F d dC m mC st cC LA0 pre b slot hnv ds1 z1 hn1 rw pv text time os xf hcrc ex nm hb eb nb pe pn FR fc
           y1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x26 x28 x29 x30 x31
           AOK ROOM NOK NLE NSK K STR TR OSR XFR HBE HBN DE DN NULN FRM.
    pose proof K as ((LBL & errv & V & REL & WF & BAND & CH & SCR & HP & PA & PH & PT & PB & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & MEMI & ST & AUX) & DI & MF & SLT & NTH & PWSL & USED & RWR & INhb & HBS & BD & PRA).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof (u8_pre_ofA_r2_proof.u8_pre_ofA_r2_proof hp F dC st mC cC (pre ++ LA0) LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
    pose proof PRE as (_ & _ & _ & _ & PL & PCFEc & FEPL & _ & _).
    assert (ZPL : zlength (d_prog dC) = mv_prog_len cC) by (rewrite <- PL, to_bytes_length; reflexivity).
    assert (PCFE : d_pc dC <= d_fe dC) by (pose proof (vw_cur _ WF) as X; lia).
    destruct (pre_rangeO st (ac_lb F) pre LA0 LBL mC hb HP INhb) as (RH1 & RH3 & RH4 & RH5).
    set (P := to_bytes (d_prog dC)) in *.
    (* ==== the model's flag ==== *)
    unfold a8_cMO.
    eapply (implMD_run_bind DslPrimD.dsl_flag PA_model.flagD); [intros st0; apply PA_model.dsl_flag_run|]. cbv beta.
    pose proof (PA_model.flag_sim hp (ac_pay F) (ac_cfg F) dC cC REL WF) as (FV & FREL & FWF & FKEEP). fold P in FV, FREL.
    pose proof FKEEP as (F_pg & F_cf & F_fe & F_h & F_t & F_ar & F_bl & F_sc & F_an & _).
    assert (FVR : 0 <= flag_val cC P <= 1) by (rewrite <- FV; destruct (fst (PA_model.flagD dC)); cbn; lia).
    (* ==== the machine: us18 ; dsl_flag(V) ==== *)
    apply implM_prefix'. unfold a8_ms.
    eapply (us18 _ (ac_sp F) mC FR fc); [lia| lia|].
    eapply evt_cut.
    { eapply (dsl_flag_spec_r2_proof.dsl_flag_spec_r2 (ac_sp F) (ac_sp F + 504) cC P (ac_lo F) mC FR fc);
        [ exact V | unfold u8ro; rewrite E1; exact PAY | exact MEMI | exact PRE | exact (flag_okO hp _ _ dC cC REL WF) | exact ST
        | lia | lia | rewrite E1, <- ZPL; lia ]. }
    cbv beta. intros ms' PO. unfold dsl_flag_post in PO.
    destruct PO as (x1' & x11' & x12' & x13' & m1 & -> & MU1 & WM1 & MI1 & V1 & U1 & ST1).
    rewrite (ret_pc_even U8_RET_F5) by (unfold U8_RET_F5; cbn; lia).
    set (dF := snd (PA_model.flagD dC)) in *. set (c1 := flag_vmc cC P) in *.
    assert (CW1 : a8_callW F [(ac_sp F + 504 + 16, ac_sp F + 504 + 24); (ac_sp F + 504 + 576, ac_sp F + 504 + 584); (ac_sp F - 16, ac_sp F)]).
    { unfold a8_callW, P_V_OFF. constructor; [right; cbn; lia|]. constructor; [right; cbn; lia|]. constructor; [left; cbn; lia| constructor]. }
    assert (K1 : a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dF st m1 c1).
    { eapply (a8K_callV librep hp LR_FRAME F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dC dF st mC m1 cC c1 _ AOK K MU1 WM1 CW1 MI1 ST1 V1 FREL FWF);
        [ reflexivity | reflexivity | exact F_ar | exact F_h | exact F_t | exact F_bl | exact F_pg | exact F_cf | exact F_sc | exact F_an
        | exact (PA_model.flagD_dinv dC DI) | exact (PA_model.flagD_mf dC PCFE) ]. }
    assert (KH1 : forall A0 cs, rw_cells psegs mC A0 cs -> 0 <= A0 -> A0 + Z.of_nat (cells_size cs) <= ATOP -> rw_cells psegs m1 A0 cs).
    { intros A0 cs RC H1 H2. eapply rw_cells_transport; [exact RC| exact MU1| exact WM1|]. cbn [disjoint_from].
      split; [left; lia|]. split; [left; lia|]. split; [left; lia| exact I]. }
    assert (STR1 : a8_struct m1 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) (xlenO ex) (if hcrc then 1 else 0) pe pn 0).
    { eapply a8_struct_keepO; [exact HBS| exact STR|]. intros A0 cs RC H1 H2. apply KH1; [exact RC| lia| lia]. }
    assert (KB1 : forall b0 A0 cs, In b0 pre -> rw_cells psegs mC A0 cs -> blk_addr b0 <= A0 ->
                    A0 + Z.of_nat (cells_size cs) <= blk_addr b0 + blk_size b0 -> rw_cells psegs m1 A0 cs).
    { intros b0 A0 cs Hb RC H1 H2. destruct (pre_rangeO st (ac_lb F) pre LA0 LBL mC b0 HP Hb) as (Q1 & Q3 & Q4 & Q5).
      apply KH1; [exact RC| lia| lia]. }
    assert (HBE1 : hbufO m1 pre ex eb pe) by exact (hbufO_keepO mC m1 pre pre ex eb pe HBE (fun x H => H) KB1).
    assert (HBN1 : hbufO m1 pre nm nb pn) by exact (hbufO_keepO mC m1 pre pre nm nb pn HBN (fun x H => H) KB1).
    (* the basis word of band B, for us19's [ld s3,224(sp)] *)
    pose proof K1 as ((_ & _ & _ & _ & _ & BAND1 & _) & _).
    pose proof (pconsts_basis F m1 BAND1) as BAS1.
    (* ==== us19: back from dsl_flag ; s11 / s6 / s3 re-set ==== *)
    eapply (us19 _ (ac_sp F) (flag_val cC P) P_FNV_BASIS m1 FR fc); [lia| lia| lia| exact MI1| exact BAS1| |].
    - (* ===== no comment: deflateSetHeader's stage at once ===== *)
      intros FZ. rewrite FZ in FV. revert FV. destruct (fst (PA_model.flagD dC)); intros FV; [cbn in FV; lia|].
      apply evt_done. cbv beta iota.
      eapply (implMD_run_bind _ (fun d0 : DS => (@None (list Z), d0))); [intros st0; reflexivity|]. cbv beta. cbn [fst snd].
      eapply (dhdr_sethO TAIL F d dF m m1 st c1 LA0 pre b slot hnv ds1 z1 hn1 rw pv text time os xf hcrc ex nm None hb eb nb hb pe pn 0 FR fc);
        [ exact AOK | exact ROOM | exact NOK | exact NLE | exact NSK | exact K1 | exact STR1 | exact TR | exact OSR | exact XFR
        | exact HBE1 | exact HBN1 | reflexivity | exact DE | exact DN | intros X; exfalso; apply X; reflexivity
        | exact NULN | intros l X; discriminate X | exact FRM ].
    - (* ===== a comment: dsl_cstr(V) ===== *)
      intros FNZ.
      assert (FT : fst (PA_model.flagD dC) = true) by (revert FV; destruct (fst (PA_model.flagD dC)); intros FV; [reflexivity| cbn in FV; lia]).
      rewrite FT. apply evt_done. cbv beta iota.
      eapply implMD_bind.
      { eapply (cstr_a8K librep hp LR_FRAME MALLOC TW F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre dF st m1 c1 FR fc); [exact AOK| exact K1| exact FRM]. }
      intros o d2 st2 ms2 PO. cbv beta in PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & c2 & -> & KEEPB & CASE).
      cbn [fst snd] in CASE.
      rewrite (ret_pc_even U8_RET_C2) by (unfold U8_RET_C2; cbn; lia).
      assert (STR2 : a8_struct m2 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) (xlenO ex) (if hcrc then 1 else 0) pe pn 0).
      { eapply a8_struct_keepO; [exact HBS| exact STR1|]. intros A0 cs RC H1 H2. exact (KEEPB hb A0 cs INhb RC H1 H2). }
      pose proof (midT_comm_cell _ _ _ _ _ _ (proj1 (proj2 STR2))) as CC2.
      replace (blk_addr hb + 40 + 32) with (blk_addr hb + 16 + 56) in CC2 by lia.
      apply implM_prefix'.
      destruct o as [bs|]; cbv beta iota in CASE.
      + (* granted: the comment in the payload of the new block *)
        destruct CASE as (nbk & EA0 & K2 & NIN & NSZ & CELLS & LEN & BYTES & NUL). subst a0.
        pose proof K2 as ((LBL2 & errv2 & _ & _ & _ & _ & _ & _ & HP2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI2 & _ & _) & _).
        assert (NHB : nbk <> hb) by (intros E; apply NIN; rewrite E; exact INhb).
        eapply (us20 _ (ac_sp F) (blk_addr hb + 16) (wz (blk_addr nbk + 16)) (Z_to_bv 64 0) m2 FR fc); [lia| lia| exact MI2| exact CC2|].
        intros m3 C3 MU3 WM3 MI3. apply evt_done. cbv beta.
        assert (K3 : a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb (nbk :: pre) d2 st2 m3 c2).
        { eapply (a8K_storeH librep hp LR_FRAME F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb (nbk :: pre) d2 st2 m2 m3 c2
                    (blk_addr hb + 16 + 56) (blk_addr hb + 16 + 64));
            [exact AOK| exact K2| exact MU3| exact WM3| exact MI3| lia| lia| lia]. }
        assert (STR3 : a8_struct m3 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) (xlenO ex) (if hcrc then 1 else 0)
                         pe pn (blk_addr nbk + 16)).
        { destruct STR2 as (S1 & S2 & S3 & S4).
          split; [eapply rw_cells_transport; [exact S1| exact MU3| exact WM3| cbn; lia]|].
          split.
          { eapply midT_set_comm; [exact S2| | exact WM3|].
            - replace (blk_addr hb + 40 + 32) with (blk_addr hb + 16 + 56) by lia.
              replace (blk_addr hb + 40 + 40) with (blk_addr hb + 16 + 64) by lia. exact MU3.
            - replace (blk_addr hb + 40 + 32) with (blk_addr hb + 16 + 56) by lia. exact C3. }
          split; [eapply rw_cells_transport; [exact S3| exact MU3| exact WM3| cbn; lia]|].
          eapply rw_cells_transport; [exact S4| exact MU3| exact WM3| cbn; lia]. }
        assert (HBE2 : hbufO m2 (nbk :: pre) ex eb pe) by exact (hbufO_keepO m1 m2 pre (nbk :: pre) ex eb pe HBE1 (fun x H => or_intror H) KEEPB).
        assert (HBN2 : hbufO m2 (nbk :: pre) nm nb pn) by exact (hbufO_keepO m1 m2 pre (nbk :: pre) nm nb pn HBN1 (fun x H => or_intror H) KEEPB).
        assert (HBE3 : hbufO m3 (nbk :: pre) ex eb pe).
        { eapply (hbufO_storeO st2 (ac_lb F) (nbk :: pre) LA0 LBL2 m2 m3 ex eb pe hb (blk_addr hb + 16 + 56) (blk_addr hb + 16 + 64));
            [exact HP2| right; exact INhb| exact DE| lia| lia| exact MU3| exact WM3| exact HBE2]. }
        assert (HBN3 : hbufO m3 (nbk :: pre) nm nb pn).
        { eapply (hbufO_storeO st2 (ac_lb F) (nbk :: pre) LA0 LBL2 m2 m3 nm nb pn hb (blk_addr hb + 16 + 56) (blk_addr hb + 16 + 64));
            [exact HP2| right; exact INhb| intros X; exact (proj1 (DN X))| lia| lia| exact MU3| exact WM3| exact HBN2]. }
        assert (HBC3 : hbufO m3 (nbk :: pre) (Some bs) nbk (blk_addr nbk + 16)).
        { eapply (hbufO_storeO st2 (ac_lb F) (nbk :: pre) LA0 LBL2 m2 m3 (Some bs) nbk _ hb (blk_addr hb + 16 + 56) (blk_addr hb + 16 + 64));
            [exact HP2| right; exact INhb| intros _; exact NHB| lia| lia| exact MU3| exact WM3|].
          unfold hbufO. split; [left; reflexivity|]. split; [reflexivity|].
          split; [rewrite NSZ; zl8g; lia|]. split; [exact CELLS|].
          split; [exact BYTES|]. zl8h LEN. zl8g. lia. }
        eapply (dhdr_sethO TAIL F d d2 m m3 st2 c2 LA0 (nbk :: pre) b slot hnv ds1 z1 hn1 rw pv text time os xf hcrc ex nm (Some bs)
                  hb eb nb nbk pe pn (blk_addr nbk + 16) FR fc);
          [ exact AOK | exact ROOM | exact NOK | exact NLE | exact NSK | exact K3 | exact STR3 | exact TR | exact OSR | exact XFR
          | exact HBE3 | exact HBN3 | exact HBC3 | exact DE | exact DN | | exact NULN | intros l X; injection X as <-; exact NUL | exact FRM ].
        intros _. split; [exact NHB|]. split.
        * intros EX E. apply NIN. rewrite E. revert HBE1. unfold hbufO. destruct ex as [l|]; [intros (Hb & _); exact Hb| congruence].
        * intros NX E. apply NIN. rewrite E. revert HBN1. unfold hbufO. destruct nm as [l|]; [intros (Hb & _); exact Hb| congruence].
      + (* refused: no comment *)
        destruct CASE as (EA0 & K2). subst a0.
        pose proof K2 as ((LBL2 & errv2 & _ & _ & _ & _ & _ & _ & HP2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI2 & _ & _) & _).
        eapply (us20 _ (ac_sp F) (blk_addr hb + 16) (wz 0) (Z_to_bv 64 0) m2 FR fc); [lia| lia| exact MI2| exact CC2|].
        intros m3 C3 MU3 WM3 MI3. apply evt_done. cbv beta.
        assert (K3 : a8K librep hp F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre d2 st2 m3 c2).
        { eapply (a8K_storeH librep hp LR_FRAME F d m slot hnv hn1 rw pv z1 ds1 LA0 b hb pre d2 st2 m2 m3 c2
                    (blk_addr hb + 16 + 56) (blk_addr hb + 16 + 64));
            [exact AOK| exact K2| exact MU3| exact WM3| exact MI3| lia| lia| lia]. }
        assert (STR3 : a8_struct m3 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) (xlenO ex) (if hcrc then 1 else 0) pe pn 0).
        { destruct STR2 as (S1 & S2 & S3 & S4).
          split; [eapply rw_cells_transport; [exact S1| exact MU3| exact WM3| cbn; lia]|].
          split.
          { eapply midT_set_comm; [exact S2| | exact WM3|].
            - replace (blk_addr hb + 40 + 32) with (blk_addr hb + 16 + 56) by lia.
              replace (blk_addr hb + 40 + 40) with (blk_addr hb + 16 + 64) by lia. exact MU3.
            - replace (blk_addr hb + 40 + 32) with (blk_addr hb + 16 + 56) by lia. exact C3. }
          split; [eapply rw_cells_transport; [exact S3| exact MU3| exact WM3| cbn; lia]|].
          eapply rw_cells_transport; [exact S4| exact MU3| exact WM3| cbn; lia]. }
        assert (HBE2 : hbufO m2 pre ex eb pe) by exact (hbufO_keepO m1 m2 pre pre ex eb pe HBE1 (fun x H => H) KEEPB).
        assert (HBN2 : hbufO m2 pre nm nb pn) by exact (hbufO_keepO m1 m2 pre pre nm nb pn HBN1 (fun x H => H) KEEPB).
        assert (HBE3 : hbufO m3 pre ex eb pe).
        { eapply (hbufO_storeO st2 (ac_lb F) pre LA0 LBL2 m2 m3 ex eb pe hb (blk_addr hb + 16 + 56) (blk_addr hb + 16 + 64));
            [exact HP2| exact INhb| exact DE| lia| lia| exact MU3| exact WM3| exact HBE2]. }
        assert (HBN3 : hbufO m3 pre nm nb pn).
        { eapply (hbufO_storeO st2 (ac_lb F) pre LA0 LBL2 m2 m3 nm nb pn hb (blk_addr hb + 16 + 56) (blk_addr hb + 16 + 64));
            [exact HP2| exact INhb| intros X; exact (proj1 (DN X))| lia| lia| exact MU3| exact WM3| exact HBN2]. }
        eapply (dhdr_sethO TAIL F d d2 m m3 st2 c2 LA0 pre b slot hnv ds1 z1 hn1 rw pv text time os xf hcrc ex nm None hb eb nb hb pe pn 0 FR fc);
          [ exact AOK | exact ROOM | exact NOK | exact NLE | exact NSK | exact K3 | exact STR3 | exact TR | exact OSR | exact XFR
          | exact HBE3 | exact HBN3 | reflexivity | exact DE | exact DN | intros X; exfalso; apply X; reflexivity
          | exact NULN | intros l X; discriminate X | exact FRM ].
  Qed.
End U8C.
