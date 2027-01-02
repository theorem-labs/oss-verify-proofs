(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateHeaderAcquireAU DriverAstrInflateHeaderAllocateAU DriverAstrInflateHeaderBuffersAU DriverAstrInflateHeaderFieldsAU DriverAstrInflateHeaderFrameAU DriverAstrInflateHeaderNativeAU DriverAstrInflateHeaderNoteAU DriverAstrInflateHeaderRangeAU DriverAstrInflateHeaderReadAU DriverAstrInflateHeaderScopeAU DriverAstrInflateHeaderStoreAU DriverAstrInflateHeaderUpdateAU DriverAstrOperationsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState InflateApi2 GzHeader.
Import -(notations) ZIface DeflateState InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen ArmKitPA BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import HeaderReadWalkAU HeaderAllocWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A18_wkit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation evtFA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
#[local] Abbreviation evtF_doneA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.
#[local] Abbreviation fpk_trans := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans.
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.
#[local] Abbreviation infh := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.infh.
#[local] Abbreviation mdl_hd_new := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hd_new.
#[local] Abbreviation mdl_ib_put := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_put.
#[local] Abbreviation mdl_hd_put := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hd_put.
#[local] Abbreviation mdl_hstore := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hstore.
Local Notation wz z := (Z_to_bv 64 z).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU HeaderSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflateHeaderScopeAU DriverAstrInflateHeaderFrameAU DriverAstrInflateHeaderAcquireAU DriverAstrInflateHeaderAllocateAU DriverAstrInflateHeaderReadAU DriverAstrInflateHeaderBuffersAU DriverAstrInflateHeaderStoreAU DriverAstrInflateHeaderFieldsAU HeaderFieldWalkAU DriverAstrInflateHeaderRangeAU DriverAstrInflateHeaderNativeAU DriverAstrInflateHeaderNoteAU DriverAstrInflateHeaderUpdateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverOperationsA DriverDispatchA DriverCloseSiteA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require FilingModel.
Section Operation.
Context {rc:runConstT}.
Variable resv:list (Z*Z).
Variable close:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv.
Local Notation header := (DriverAstrInflateHeaderNativeAU.native resv).
  Ltac dret18 RT FRn :=
    destruct RT as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & FRn & ->).
Theorem operation_18 : DriverAstrOperationsAU.operation resv 18%N.
Proof.
    unfold DriverAstrOperationsAU.operation, arm_stmtSAUx.
    intros F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 FR fc m
           AOK ESP BK FPA MI LSV DF DK DI ROOM NB0 RSV -> -> FRM _ GZR XK.
    change (dtD_step _ 18%N d) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_header (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD resv) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD psa_so set_so_psa d).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_header. rewrite <- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderReadWalkAU.entry.
    assert (CTX : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderSpecAU.ctx18 resv F FB sv) by exact (conj AOK (conj ESP (conj BK (conj LSV RSV)))).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderSpecAU.s1_num18 resv F FB sv CTX) as (S0 & SBB & S8).
    assert (SB : ac_s1 F + 120 <= 2^64) by lia.
    assert (KW0:0<=21) by lia. assert (KWN:21+1<=64) by lia.
    destruct (DriverAstrInflateHeaderFrameAU.store resv F FB RNG d s m lo mid sv CTX FPA MI DF DK) as (w0 & MEMI & N0 & RH & ST1).
    assert (RM0 : room18 d 0 d).
    { pose proof ROOM as ((PCFE & _) & _).
      exact (conj ROOM (conj GZR (conj (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_reflA 0 d ltac:(lia) PCFE) DI))). }
    apply implMDA_prefix18. unfold arm_regsSAU.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderReadWalkAU.want _ RNG (ac_s1 F) w0 m FR fc); [exact S0| exact SB| exact S8| exact MEMI| exact N0| exact RH|].
    intros m1 MU1 WM1 MI1 N1. apply evtF_doneA.
    destruct (ST1 m1 MU1 WM1 MI1 N1) as [S1 PR01].
    pose proof S1 as (c1 & w72a & w80a & _ & _ & _ & _ & _ & GS1).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep (arm_ctxA F FB) (winArmSAU F FB) m m1 XK PR01 GS1) as LOC1.
    eapply implMDA_bindD18.
    { eapply (DriverAstrInflateHeaderAcquireAU.want resv close F FB RNG d s m1 sv); [exact CTX| exact S1| exact RM0| exact LOC1| exact FRM]. }
    cbv beta. intros w d2 ps2 RNG2 ms2 PO2. cbn [fst snd] in PO2. unfold wi_post18 in PO2.
    destruct PO2 as (FK2 & pv & hw2 & fc2 & m2 & c2 & w72b & w80b & RT2 & FRM2 & S2 & PR2 & RM2 & WRES).
    dret18 RT2 FR2.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderSpecAU.presFA_trans18 AI _ _ _ _ _ PR01 PR2) as PR02.
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
    apply implMDA_prefix18. unfold arm_regsSAU.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderReadWalkAU.allocate _ RNG2 pv m2 FR2 fc2); [exact PVR| |].
    {
      intros PV0. destruct w as [[[[slot hnv] z] ist]|]; [destruct WRES as (X & _); exfalso; lia|].
      apply evtF_doneA. cbv beta iota zeta.
      apply (implMDA_run18 RNG2 _ (fun d0 : DS => (DSL_SKIP, d0))); [intros s0; reflexivity|].
      apply evtF_doneA.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderSpecAU.post18 LR HP AI F FB RNG RNG2 d d2 ps2 m m2 sv hw2 _ _ DSL_SKIP 21);
        [exact FK2| exists c2, w72b, w80b; exact S2| exact FRM2| unfold DSL_SKIP; lia| exact PR02| exact RM2| lia]. }
    intros PNZ. destruct w as [[[[slot hnv] z] ist]|]; [| exfalso; exact (PNZ WRES)].
    apply evtF_doneA. cbv beta iota zeta.
    eapply implMDA_bindD18.
    { eapply (DriverAstrInflateHeaderAllocateAU.node resv F FB RNG2 d d2 ps2 m2 c2 sv w72b w80b hw2 slot hnv z ist pv 21);
        [exact CTX| exact S2| exact RM2| exact KW0| exact FRM2| exact WRES| reflexivity]. }
    cbv beta. intros ok d3 ps3 RNG3 ms3 PO3. cbn [fst snd] in PO3. unfold zas_post18 in PO3.
    destruct PO3 as (FK3 & hb & fc3 & m3 & RT3 & FRM3 & PR3 & RM3 & RES3).
    dret18 RT3 FR3.
    pose proof (fpk_trans _ _ _ _ FK2 FK3) as FK03.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderSpecAU.presFA_trans18 AI _ _ _ _ _ PR02 PR3) as PR03.
    destruct ok; cbn [negb]; cbv beta iota.
    2: {
      destruct RES3 as (-> & S3).
      apply implMDA_prefix18. unfold arm_regsSAU.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderReadWalkAU.extra _ RNG3 0 m3 FR3 fc3); [lia| | intros X; exfalso; lia].
      intros _. apply evtF_doneA.
      apply (implMDA_run18 RNG3 _ (fun d0 : DS => (DSL_SKIP, d0))); [intros s0; reflexivity|].
      apply evtF_doneA.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderSpecAU.post18 LR HP AI F FB RNG RNG3 d d3 ps3 m m3 sv hw2 _ _ DSL_SKIP 21);
        [exact FK03| exact S3| exact FRM3| unfold DSL_SKIP; lia| exact PR03| exact RM3| lia]. }
    destruct RES3 as (HBR & w80c & G3).
    apply implMDA_prefix18. unfold arm_regsSAU.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderReadWalkAU.extra _ RNG3 hb m3 FR3 fc3); [lia| intros X; exfalso; lia|].
    intros HNZ. apply evtF_doneA.
    eapply implMDA_bindD18.
    { eapply (DriverAstrInflateHeaderReadAU.bounded resv F FB RNG3 d d3 ps3 m3 sv w80c slot hnv z ist pv hb [] 21 256%N extra_ret);
        [exact CTX| exact G3| exact RM3| exact KW0| exact FRM3| left; reflexivity| left; reflexivity]. }
    cbv beta. intros em d4 ps4 RNG4 ms4 PO4. cbn [fst snd] in PO4. unfold bd_post18 in PO4.
    destruct PO4 as (FK4 & u1v & fc4 & m4 & RT4 & FRM4 & U1R & EM & MI4 & IMG4 & G4 & PR4 & RM4).
    dret18 RT4 FR4.
    pose proof (fpk_trans _ _ _ _ FK03 FK4) as FK04.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderSpecAU.presFA_trans18 AI _ _ _ _ _ PR03 PR4) as PR04.
    apply implMDA_prefix18. unfold arm_regsSAU.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderReadWalkAU.name. apply evtF_doneA.
    set (emz:=u1v) in *. assert (EMZR:0<=emz<257) by lia.
    eapply implMDA_bindD18.
    { eapply (DriverAstrInflateHeaderReadAU.bounded resv F FB RNG4 d d4 ps4 m4 sv w80c slot hnv z ist pv hb [] 21 128%N name_ret);
        [exact CTX| exact G4| exact RM4| exact KW0| exact FRM4| right; reflexivity| right; left; reflexivity]. }
    cbv beta. intros nm d5 ps5 RNG5 ms5 PO5. cbn [fst snd] in PO5. unfold bd_post18 in PO5.
    destruct PO5 as (FK5 & u2v & fc5 & m5 & RT5 & FRM5 & U2R & ENM & MI5 & IMG5 & G5 & PR5 & RM5).
    dret18 RT5 FR5.
    pose proof (fpk_trans _ _ _ _ FK04 FK5) as FK05.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderSpecAU.presFA_trans18 AI _ _ _ _ _ PR04 PR5) as PR05.
    apply implMDA_prefix18. unfold arm_regsSAU.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderReadWalkAU.comment. apply evtF_doneA.
    set (nmz:=u2v) in *. assert (NMZR:0<=nmz<129) by lia.
    eapply implMDA_bindD18.
    { eapply (DriverAstrInflateHeaderReadAU.bounded resv F FB RNG5 d d5 ps5 m5 sv w80c slot hnv z ist pv hb [] 21 128%N comment_ret);
        [exact CTX| exact G5| exact RM5| exact KW0| exact FRM5| right; reflexivity| right; right; reflexivity]. }
    cbv beta. intros cm d6 ps6 RNG6 ms6 PO6. cbn [fst snd] in PO6. unfold bd_post18 in PO6.
    destruct PO6 as (FK6 & u3v & fc6 & m6 & RT6 & FRM6 & U3R & ECM & MI6 & IMG6 & G6 & PR6 & RM6).
    dret18 RT6 FR6.
    pose proof (fpk_trans _ _ _ _ FK05 FK6) as FK06.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderSpecAU.presFA_trans18 AI _ _ _ _ _ PR05 PR6) as PR06.
    set (cmz:=u3v) in *.
    assert (CMZR : 0 <= cmz < 129) by lia.
    lazymatch goal with
    | |- implMDA _ (bindD _ ?K _) _ ?QQ _ =>
        assert (KE : forall (eok : bool) (pe : Z) (RNGe : footprint) (de : DS) (pse : PStateA) (me : mem) (fce : bv 32)
                       (FRe : bvmap 5 word) (rae e0 e1 e2 e10 e11 e12 e13 e14 e15 e16 e17 e3 e4 e5 e6 : word),
                   fpk (ac_L F) RNG RNGe -> presFA AI (arm_ctxA F FB) (winArmSAU F FB) m me -> room18 d 21 de -> frm0 fce ->
                   DriverAstrInflateHeaderScopeAU.pending F FB RNGe de pse me sv w80c slot hnv z ist pv hb [(pe, emz)] ->
                   rw_cells psegsAUS me (ac_s1 F+88) [C8(wz(V_A F))] -> rng RNGe (ac_s1 F+88) 8 ->
                    (eok = true -> 0 < pe < 2^64) -> (eok = false -> pe = 0) ->
                   implMDA RNGe (K eok de) pse QQ
                     (MS (arm_regsSAU F FB (wz cmz) rae (wz (ac_gp F)) (wz RATP_A) e0 e1 e2 e10 e11 e12 e13 e14 e15 e16
                            e17 (wz hb) (wz pv) (wz emz) (wz pe) (wz SHB) (wz nmz) e3 e4 e5 e6)
                         FRe (wz name_select) fce None me (seg_rom psegsAUS)))
    end.
    {
      intros eok pe RNGe de pse me fce FRe rae e0 e1 e2 e10 e11 e12 e13 e14 e15 e16 e17 e3 e4 e5 e6
             FKe PRe RMe FRMe Ge VMe RVe EOK1 EOK0.
      cbv beta.
      lazymatch goal with
      | |- implMDA _ (bindD _ ?K2 _) _ ?QQ _ =>
          assert (KN : forall (nok : bool) (pn : Z) (RNGn : footprint) (dn : DS) (psn : PStateA) (mn : mem) (fcn : bv 32)
                         (FRn : bvmap 5 word) (ran n0 n1 n2 n11 n12 n13 n14 n15 n16 n17 n3 n4 n5 n6 : word),
                     fpk (ac_L F) RNG RNGn -> presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mn -> room18 d 21 dn ->
                     frm0 fcn ->
                     DriverAstrInflateHeaderScopeAU.pending F FB RNGn dn psn mn sv w80c slot hnv z ist pv hb [(pe, emz); (pn, nmz)] ->
                     rw_cells psegsAUS mn (ac_s1 F+88) [C8(wz(V_A F))] -> rng RNGn (ac_s1 F+88) 8 ->
                    (nok = true -> 0 < pn < 2^64) -> (nok = false -> pn = 0) ->
                     implMDA RNGn (K2 nok dn) psn QQ
                       (MS (arm_regsSAU F FB (wz cmz) ran (wz (ac_gp F)) (wz RATP_A) n0 n1 n2 (wz pn) n11 n12 n13 n14 n15 n16
                              n17 (wz hb) (wz pv) (wz emz) (wz pe) (wz SHB) (wz nmz) n3 n4 n5 n6)
                           FRn (wz comment_select) fcn None mn (seg_rom psegsAUS)))
      end.
      {
        intros nok pn RNGn dn psn mn fcn FRn ran n0 n1 n2 n11 n12 n13 n14 n15 n16 n17 n3 n4 n5 n6
               FKn PRn RMn FRMn Gn VMn RVn NOK1 NOK0.
        cbv beta.
        lazymatch goal with
        | |- implMDA _ (bindD _ ?K3 _) _ ?QQ _ =>
            assert (KC : forall (cok : bool) (pc : Z) (RNGc : footprint) (dc : DS) (psc : PStateA) (mc : mem)
                           (fcc : bv 32) (FRc : bvmap 5 word)
                           (rac q0 q1 q2 q10 q11 q12 q13 q15 q16 q17 q3 q4 q5 q6 : word),
                       fpk (ac_L F) RNG RNGc -> presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mc -> room18 d 21 dc ->
                       frm0 fcc ->
                       DriverAstrInflateHeaderScopeAU.pending F FB RNGc dc psc mc sv (wz pn) slot hnv z ist pv hb [(pe, emz); (pn, nmz); (pc, cmz)] ->
                       rw_cells psegsAUS mc (ac_s1 F+88) [C8(wz(V_A F))] -> rng RNGc (ac_s1 F+88) 8 ->
                    (cok = true -> 0 < pc < 2^64) -> (cok = false -> pc = 0) ->
                       implMDA RNGc (K3 cok dc) psc QQ
                         (MS (arm_regsSAU F FB (wz cmz) rac (wz (ac_gp F)) (wz RATP_A) q0 q1 q2 q10 q11 q12 q13 (wz pc) q15
                                q16 q17 (wz hb) (wz pv) (wz emz) (wz pe) (wz SHB) (wz nmz) q3 q4 q5 q6)
                             FRc (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderAllocWalkAU.fields) fcc None mc (seg_rom psegsAUS)))
        end.
        {
          intros cok pc RNGc dc psc mc fcc FRc rac q0 q1 q2 q10 q11 q12 q13 q15 q16 q17 q3 q4 q5 q6
                 FKc PRc RMc FRMc Gc VMc RVc COK1 COK0.
          cbv beta zeta.
          pose proof (buf_range18 eok pe EOK1 EOK0) as PER.
          pose proof (buf_range18 nok pn NOK1 NOK0) as PNR.
          pose proof (buf_range18 cok pc COK1 COK0) as PCR.
          pose proof (max_eq18 eok pe em emz EM EOK1 EOK0) as MXE.
          pose proof (max_eq18 nok pn nm nmz ENM NOK1 NOK0) as MXN.
          pose proof (max_eq18 cok pc cm cmz ECM COK1 COK0) as MXC.
          rewrite MXE, MXN, MXC.
          set (mxe := max18A pe emz) in *. set (mxn := max18A pn nmz) in *. set (mxc := max18A pc cmz) in *.
          assert (MER : 0 <= mxe < 2^31) by (subst mxe; apply max18A_range; lia).
          assert (MNR : 0 <= mxn < 2^31) by (subst mxn; apply max18A_range; lia).
          assert (MCR : 0 <= mxc < 2^31) by (subst mxc; apply max18A_range; lia).
          lazymatch goal with
                  | |- implMDA _ (bindD (mdl_hd_new ?h) _ _) _ _ _ => set (hh := h) in *
                  end.
          destruct (DriverAstrInflateHeaderFieldsAU.store resv F FB RNGc dc psc mc sv slot hnv z ist pv hb pe pn pc emz nmz cmz CTX Gc)
            as (H0 & HB & H8 & MIc & SZc & HS0 & HS1 & D1 & D2 & D3
                & (j24 & j36 & j40 & j48 & j56 & j64 & w72 & C24 & C36 & C40 & C48 & C56 & C64 & CS72 & CS80)
                & RHc & RHSc & RSc & FINH).
          apply implMDA_prefix18. unfold arm_regsSAU.
          eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderFieldWalkAU.guarded_stores _ RNGc (ac_s1 F) hb pe pn pc emz nmz cmz j24 j36 j40 j48 j56 j64 w72 mc FRc fcc);
            [exact S0| exact SB| exact S8| exact H0| exact HB| exact H8| exact MIc| exact PER| exact PNR| exact PCR
            | lia| lia| lia| exact SZc| exact HS0| exact HS1| exact D1| exact D2| exact D3
            | exact C24| exact C36| exact C40| exact C48| exact C56| exact C64| exact CS72| exact CS80
            | exact RHc| exact RHSc| exact RSc|].
          intros mh MUh WMh MIh N24 N36 N40 N48 N56 N64 N72 N80.
          destruct (FINH mh MUh WMh MIh N24 N36 N40 N48 N56 N64 N72 N80) as [Hc PRh].
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderSpecAU.presFA_trans18 AI _ _ _ _ _ PRc PRh) as PRch.
          eapply (header _ F FB RNGc d dc psc mh sv slot hnv z ist pv hb pe pn pc mxe mxn mxc 21 em nm cm eok nok cok hh);
            [exact CTX| exact Hc| exact RMc| exact KW0| exact FRMc| |reflexivity
            | symmetry; exact MXE| symmetry; exact MXN| symmetry; exact MXC
            | exact EOK1| exact EOK0| exact NOK1| exact NOK0| exact COK1| exact COK0|].
          { eapply rw_cells_transport;[exact VMc|exact MUh|exact WMh|];cbn [disjoint_from cells_size csize];repeat split;try exact I;lia. }
          intros ms9 PO9. apply evtF_doneA. unfold igh_post18 in PO9.
          destruct PO9 as (rcv & fc9 & m9 & hid & d91 & d92 & d93 & dF & ist' & h' & RT9 & FRM9 & RCR & E1 & E2 & E3 & E4
                           & E5 & MI9 & C112 & R112 & HNR & C88 & R88 & N9 & PR9 & RM9).
          dret18 RT9 FR9.
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderSpecAU.presFA_trans18 AI _ _ _ _ _ PRch PR9) as PRc9.
          eapply (implMDA_run_bind18 RNGc _ _ dc (hid, d91)); [exact E1|].
          cbn [fst snd]. cbv beta.
          eapply (implMDA_run_bind18 RNGc _ _ d91 (tt, d92)); [exact E2|].
          cbn [fst snd]. cbv beta.
          rewrite E3.
          cbv beta iota.
          eapply (implMDA_run_bind18 RNGc _ _ d92 (tt, d93)); [exact E4|].
          cbn [fst snd]. cbv beta.
          eapply (implMDA_run_bind18 RNGc _ _ d93 (tt, dF)); [exact E5|].
          cbn [fst snd]. cbv beta.
          apply implMDA_prefix18. unfold arm_regsSAU.
          eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderReadWalkAU.note _ RNGc (ac_s1 F) hnv mxe mxn mxc (wz rcv) (wz(V_A F)) m9 FR9 fc9);
            [exact S0| exact SB| exact S8| exact MI9| exact HNR|exact C88|exact R88|exact C112| exact R112|].
          apply evtF_doneA.
          eapply implMDA_bindD18.
          { eapply (DriverAstrInflateHeaderNoteAU.note resv F FB RNGc d dF psc m9 sv hnv hb pe pn pc mxe mxn mxc hid 21 rcv);
                      [exact CTX| exact N9| exact RM9| exact KW0| exact KWN| exact RCR| exact FRM9]. }
          cbv beta. intros [] d10 ps10 RNG10 ms10 PO10. cbn [fst snd] in PO10. unfold nt_post18 in PO10.
          destruct PO10 as (FK10 & y0 & fc10 & m10 & RT10 & FRM10 & N10 & (hw10 & S10) & PR10 & RM10).
          dret18 RT10 FR10.
          pose proof (fpk_trans _ _ _ _ FKc FK10) as FKx.
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderSpecAU.presFA_trans18 AI _ _ _ _ _ PRc9 PR10) as PRx.
          destruct (DriverAstrInflateHeaderUpdateAU.update resv F FB RNG10 d d10 ps10 m10 sv hnv hb pe pn pc mxe mxn mxc hid (21 + 1) CTX N10 RM10)
            as (MI10 & IMG10 & (j0 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & IH10) & RI10 & RF10 & C72 & C80 & FINI).
          destruct (Z.eq_dec rcv Z_OK) as [RZ|RNZ].
          -
            subst rcv. rewrite Z.eqb_refl. cbv beta iota.
            apply implMDA_prefix18. unfold arm_regsSAU.
            eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderReadWalkAU.finish _ RNG10 (ac_s1 F) Z_OK j0 j1 j2 j3 j4 j5 j6 j7 (wz pe) (wz pn) m10 FR10 fc10);
              [exact RCR| exact S0| exact SB| exact S8| exact IMG10| exact MI10| exact IH10| exact RI10| exact RF10| exact C72
              | exact C80| intros X; exfalso; apply X; reflexivity|].
            intros _ m11 v10 v11 IH11 MU11 WM11 MI11. apply evtF_doneA.
            destruct (FINI m11 IH11 MU11 WM11 MI11) as (dI & RUNI & hw11 & S11 & PR11 & RM11).
            apply (implMDA_run18 RNG10 _ (fun _ : DS => (DSL_OK, dI))); [exact RUNI|].
            apply evtF_doneA.
            eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderSpecAU.post18 LR HP AI F FB RNG RNG10 d dI ps10 m m11 sv hw11 _ _ DSL_OK (21 + 1));
                      [exact FKx| exact S11| exact FRM10| unfold DSL_OK; lia
                      | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderSpecAU.presFA_trans18 AI _ _ _ _ _ PRx PR11)| exact RM11| lia].
          -
            rewrite (proj2 (Z.eqb_neq rcv Z_OK) RNZ). cbv beta iota.
            apply (implMDA_run18 RNG10 _ (fun d0 : DS => (DSL_LIBERR, d0))); [intros s0; reflexivity|].
            unfold arm_regsSAU.
            eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderReadWalkAU.finish _ RNG10 (ac_s1 F) rcv j0 j1 j2 j3 j4 j5 j6 j7 (wz pe) (wz pn) m10 FR10 fc10);
              [exact RCR| exact S0| exact SB| exact S8| exact IMG10| exact MI10| exact IH10| exact RI10| exact RF10| exact C72
              | exact C80| | intros X; exfalso; exact (RNZ X)].
            intros _. apply evtF_doneA.
            eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderSpecAU.post18 LR HP AI F FB RNG RNG10 d d10 ps10 m m10 sv hw10 _ _ DSL_LIBERR (21 + 1));
                      [exact FKx| exact S10| exact FRM10| unfold DSL_LIBERR; lia| exact PRx| exact RM10| lia].
        }
        destruct (DriverAstrInflateHeaderStoreAU.spill resv F FB RNGn dn psn mn sv w80c slot hnv z ist pv hb [(pe,emz);(pn,nmz)] false CTX Gn)
          as (spill_valid & (old & cell) & region & restore).
        apply implMDA_prefix18. unfold arm_regsSAU. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderAllocWalkAU.comment_buffer;
          [exact S0|exact SB|exact S8|exact spill_valid|lia|exact cell|exact region|exact VMn|exact RVn| |].
        - intros empty mx mu mono valid at80. apply evtF_doneA.
          destruct (restore mx (wz pn) mu mono valid at80) as (Gx & PRx).
          pose proof (DriverAstrInflateHeaderRangeAU.preserve F mn mx VMn mu mono) as at88.
          replace (cm=?0)%N with true by (symmetry;apply N.eqb_eq;lia). cbv iota.
          eapply (implMDA_run_bind18 RNGn _ _ dn (false,dn));[intros s0;reflexivity|]. cbn [fst snd];cbv beta.
          eapply (KC false 0 RNGn dn psn mx fcn FRn);
            [exact FKn|exact (presFA_trans18 AI _ _ _ _ _ PRn PRx)|exact RMn|exact FRMn|
            rewrite empty;exact (DriverAstrInflateHeaderScopeAU.absent _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0 Gx)|exact at88|exact RVn|discriminate|reflexivity].
        - intros nonzero mx mu mono valid at80. apply evtF_doneA.
          destruct (restore mx (wz pn) mu mono valid at80) as (Gx & PRx).
          pose proof (DriverAstrInflateHeaderRangeAU.preserve F mn mx VMn mu mono) as at88.
          replace (cm=?0)%N with false by (symmetry;apply N.eqb_neq;lia). cbv iota.
          eapply implMDA_bindD18.
          { eapply (DriverAstrInflateHeaderBuffersAU.buffer resv F FB RNGn d dn psn mx sv (wz pn) slot hnv z ist pv hb [(pe,emz);(pn,nmz)] 21 cm cmz comment_alloc);
            [exact CTX|exact Gx|exact RMn|lia|exact FRMn|exact at88|exact ECM|lia|right;right;reflexivity]. }
          cbv beta. intros ok dx sx Rx ms post. cbn [fst snd] in post. unfold zab_post18 in post.
          destruct post as (grow & pc & fcx & my & rt & frm & ptr & Gy & vm & pry & room).
          dret18 rt fr. apply implMDA_prefix18. unfold arm_regsSAU. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderAllocWalkAU.comment_return. apply evtF_doneA.
          eapply (KC ok pc Rx dx sx my fcx fr);
            [exact (fpk_trans _ _ _ _ FKn grow)|exact (presFA_trans18 AI _ _ _ _ _ (presFA_trans18 AI _ _ _ _ _ PRn PRx) pry)
            |exact room|exact frm|exact Gy|exact vm|eapply DriverAstrInflateHeaderRangeAU.stack_slot;[exact CTX|exact Gy]|destruct ok;congruence|destruct ok;congruence].
      }
      assert (MIe:mem_inv psegsAUS me) by (pose proof Ge as (c & p & pre & tail & lb & er & w & before & _ & _ & inv & _);unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in inv;tauto).
      apply implMDA_prefix18. unfold arm_regsSAU. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderAllocWalkAU.name_buffer;
      [exact S0|exact SB|exact S8|exact MIe|lia|exact VMe|exact RVe| |].
      - intros empty. apply evtF_doneA. replace (nm=?0)%N with true by (symmetry;apply N.eqb_eq;lia). cbv iota.
        eapply (implMDA_run_bind18 RNGe _ _ de (false,de));[intros s0;reflexivity|]. cbn [fst snd];cbv beta.
        eapply (KN false 0 RNGe de pse me fce FRe);[exact FKe|exact PRe|exact RMe|exact FRMe|rewrite empty;exact (DriverAstrInflateHeaderScopeAU.absent _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0 Ge)|exact VMe|exact RVe|discriminate|reflexivity].
      - intros nonzero. apply evtF_doneA. replace (nm=?0)%N with false by (symmetry;apply N.eqb_neq;lia). cbv iota.
        eapply implMDA_bindD18.
        { eapply (DriverAstrInflateHeaderBuffersAU.buffer resv F FB RNGe d de pse me sv w80c slot hnv z ist pv hb [(pe,emz)] 21 nm nmz name_alloc);
          [exact CTX|exact Ge|exact RMe|lia|exact FRMe|exact VMe|exact ENM|lia|right;left;reflexivity]. }
        cbv beta. intros ok dx sx Rx ms post. cbn [fst snd] in post. unfold zab_post18 in post.
        destruct post as (grow & pn & fcx & my & rt & frm & ptr & Gy & vm & pry & room).
        dret18 rt fr. apply implMDA_prefix18. unfold arm_regsSAU. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderAllocWalkAU.name_return. apply evtF_doneA.
        eapply (KN ok pn Rx dx sx my fcx fr);[exact (fpk_trans _ _ _ _ FKe grow)|exact (presFA_trans18 AI _ _ _ _ _ PRe pry)
          |exact room|exact frm|exact Gy|exact vm|eapply DriverAstrInflateHeaderRangeAU.stack_slot;[exact CTX|exact Gy]|destruct ok;congruence|destruct ok;congruence].
    }
    destruct (DriverAstrInflateHeaderStoreAU.spill resv F FB RNG6 d6 ps6 m6 sv w80c slot hnv z ist pv hb [] true CTX G6)
      as (spill_valid & (old & cell) & region & restore).
    apply implMDA_prefix18. unfold arm_regsSAU. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderAllocWalkAU.extra_buffer;
      [exact S0|exact SB|exact S8|exact spill_valid|lia|exact cell|exact region| |].
    - intros empty mx mu mono valid at88. apply evtF_doneA.
      destruct (restore mx (wz(V_A F)) mu mono valid at88) as (Gx & PRx).
      replace (em=?0)%N with true by (symmetry;apply N.eqb_eq;lia). cbv iota.
      eapply (implMDA_run_bind18 RNG6 _ _ d6 (false,d6));[intros s0;reflexivity|]. cbn [fst snd];cbv beta.
      eapply (KE false 0 RNG6 d6 ps6 mx fc6 FR6);[exact FK06|exact (presFA_trans18 AI _ _ _ _ _ PR06 PRx)|exact RM6|exact FRM6|rewrite empty;exact (DriverAstrInflateHeaderScopeAU.absent _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0 Gx)|exact at88|exact region|discriminate|reflexivity].
    - intros nonzero mx mu mono valid at88. apply evtF_doneA.
      destruct (restore mx (wz(V_A F)) mu mono valid at88) as (Gx & PRx).
      replace (em=?0)%N with false by (symmetry;apply N.eqb_neq;lia). cbv iota.
      eapply implMDA_bindD18.
      { eapply (DriverAstrInflateHeaderBuffersAU.buffer resv F FB RNG6 d d6 ps6 mx sv w80c slot hnv z ist pv hb [] 21 em emz extra_alloc);
        [exact CTX|exact Gx|exact RM6|lia|exact FRM6|exact at88|exact EM|lia|left;reflexivity]. }
      cbv beta. intros ok dx sx Rx ms post. cbn [fst snd] in post. unfold zab_post18 in post.
      destruct post as (grow & pe & fcx & my & rt & frm & ptr & Gy & vm & pry & room).
      dret18 rt fr. apply implMDA_prefix18. unfold arm_regsSAU. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.HeaderAllocWalkAU.extra_return. apply evtF_doneA.
      eapply (KE ok pe Rx dx sx my fcx fr);[exact (fpk_trans _ _ _ _ FK06 grow)|exact (presFA_trans18 AI _ _ _ _ _ (presFA_trans18 AI _ _ _ _ _ PR06 PRx) pry)
        |exact room|exact frm|exact Gy|exact vm|eapply DriverAstrInflateHeaderRangeAU.stack_slot;[exact CTX|exact Gy]|destruct ok;congruence|destruct ok;congruence].
  Qed.
End Operation.
