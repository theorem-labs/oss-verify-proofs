(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrSerializationFrameAU GzipPrintfPreservationAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzqS GzqM SysState SysAbsentOk.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.

Local Notation librep := DriverAstrRepAU.rep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LblNoDupA LibRepAP GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU GzStateAU ZtRepA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferHeapPostAU BufferMachineAU GzErrorCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBufferS.

Section Handle.
  Context {rc : runConstT}.
  Lemma gzbuffer_call F FB RNG d0 d (s : PStateA) (m : mem) c (sv : list word) i e g p sz
      (Q : machine_state -> Prop) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) :
    actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv = 13%nat ->
    fpA F RNG -> MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c ->
    (exists lo mid, dframeA F FB lo mid sv m) -> dfkA FB m ->
    d_alloc_n d0 + ARM_TICKS_MAX < 2^31 -> ArmKitPA.mfSA 0 d0 d -> dinv d ->
    ShadowGzipHandle.source d c i e g p -> 0<=sz<=2^31 -> (sz<>2^31 -> sz<=65536) -> frm0 fc ->
    (forall m' rv g' (y11 y12 y13 y14 y15 : word),
      (rv,g')=GzBufferS.gzbuffer_m g sz -> (rv=0 \/ rv= -1) ->
      (fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG (ShadowGzipHandle.store i (h_n e) g' d) s m' c
       /\ (exists lo mid, dframeA F FB lo mid sv m') /\ dfkA FB m') ->
      presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m' ->
      ArmKitPA.mfSA 0 d0 (ShadowGzipHandle.store i (h_n e) g' d) -> dinv (ShadowGzipHandle.store i (h_n e) g' d) ->
      ShadowGzipHandle.source (ShadowGzipHandle.store i (h_n e) g' d) c i {| h_kind:=K_GZ;h_p:=Some (ZO_gz g');h_n:=h_n e|} g' p ->
      ExecF.evtF psegsAUS RNG Q
        (MS (mkR x1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 x9 (wz rv) y11 y12 y13 y14 y15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            FR (ret_pc x1) fc None m' (seg_rom psegsAUS))) ->
    ExecF.evtF psegsAUS RNG Q
      (MS (mkR x1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 x9 (wz p) (sx32 (wz sz)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz AddrAUS.f_gzbuffer) fc None m (seg_rom psegsAUS)).
  Proof.
    intros OK ESP BK LEN FP MC REAL FAKE AC MF DI SRC SZ SC FC POST.
    pose proof SRC as (PV & SL & HN & HK & HG & HE & PW). rewrite <- HE in HG.
    destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC) as (LA & LBL & er & MO).
    apply (proj1 (DriverAstrSerializationFrameAU.opened OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA hp AI _ _ _ _ _ _ _ _ _)) in MO as [ordinary buffer].
    rename ordinary into MO.
    pose proof MO as (_ & _ & WF & _ & _ & HH & LR & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _ &
                      _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BND).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LblNoDupA.lbl_ptr_nodupA (ac_lb (arm_ctxA F FB)) LA LBL (ac_fk (arm_ctxA F FB))
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_hb_ids AI _ _ _ _ _ HH)) as NDP.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.LR_GZ_REP_LAW_A_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.trepA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.tfpA
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.gz_defrepCA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzRepsCAU.gz_infrepCA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzRhinvCAU.gz_rhinvCA m d (pws c) LA LBL i g LR SL
      (proj2 (di_ids _ DI)) NDP HG) as (HI & IH).
    rewrite PW in HI.
    pose proof (proj1 HI) as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
          SELF & _).
    destruct (GzErrorCallAU.handle_cells F FB RNG d s m c i g p BK (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) MC)) DI ltac:(lia) SL HG PW)
      as (_ & SHBOK & GB & GFP & PTOP & VALID & _ & ST).
    pose proof OK as (_ & ALO & ROOMSP & AAB & AB47 & _ & _ & ATOPL & _).
    pose proof (@ATOP_lo rc) as AL. unfold ATOP_MIN in AL.
    assert (SPR : ac_lo F+16<=ac_s1 F /\ 0<=ac_s1 F<2^64 /\ ac_s1 F<=ac_sp F)
      by (unfold SAU_DS_FRAME, ARM_STACK_A in *;lia).
    destruct SPR as (S0 & S1 & S2).
    pose proof (proj1 (stk_split psegsAUS m (ac_lo F) (ac_s1 F) (ac_sp F) ST ltac:(lia))) as ST'.
    assert (US : bv_unsigned (wz (ac_s1 F)) = ac_s1 F) by (apply Mem.wa_unsigned;lia).
    eapply (BufferMachineAU.native_call RNG _ p (ac_lo F) _ m FR fc
       _ LBL g); rewrite ?US.
    - exact MI.
    - exact ST'.
    - exact S0.
    - lia.
    - pose proof FP as (RF & _). eapply ExecF.rng_sub;[exact RF|lia|unfold SAU_DS_FRAME in ESP;lia].
    - exact (proj1 (proj2 (proj2 FP))).
    - exact SZ.
    - exact SC.
    - lia.
    - exact PTOP.
    - exact SHBOK.
    - exact GB.
    - exact GFP.
    - exact HI.
    - exact IH.
    - intros k KIN. assert (IN : In k (ac_lb (arm_ctxA F FB)++LA++LBL))
        by (apply in_or_app;right;apply in_or_app;right;exact KIN).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI _ _ _ _ _ _ _ _ HH IN) as (AB & R & T).
      change (0<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k + ab3_size k <= ATOP).
      change ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI<=ab3_addr k /\ ab3_addr k+ab3_size k<=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS) \/
        (HIGHMEM_LO<=ab3_addr k /\ ab3_addr k+ab3_size k<=ATOP)) in AB.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, HIGHMEM_LO in AB. lia.
    - intros m' rv g' y11 y12 y13 y14 y15 MODEL RC BL MD BD HI' MU WM MI' STK'.
      pose proof (BufferHeapPostAU.restore F FB RNG d0 d s m m' c sv LA LBL er i e g g' p fc
        OK ESP BK LEN FP MO REAL FAKE AC MF DI SRC MD BL (BD _ (BND i g SL HG)) HI' SELF IH MU WM MI' STK' FC)
        as (STATE & PR & MF' & DI' & SRC').
      destruct STATE as (nextfp & next & rest).
      assert (keep : KeepDefsSAU.astr_okSAU m').
      { pose proof SELF as (block & mapped & addr & size). change (ab3_addr block=p) in addr.
        assert (inside : In block (ac_lb (arm_ctxA F FB) ++ LA ++ LBL)).
        { apply in_or_app;right;apply in_or_app;right. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMapA.bmapA_In;exact mapped. }
        destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.blkA_range AI _ _ _ _ _ _ _ _ HH inside) as (band & _).
        change ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI<=ab3_addr block /\ ab3_addr block+ab3_size block<=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS) \/ (HIGHMEM_LO<=ab3_addr block /\ ab3_addr block+ab3_size block<=ATOP)) in band.
        assert (low : GzipPrintfPreservationAU.end_address <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI) by (apply Z.leb_le;vm_compute;reflexivity).
        assert (high : GzipPrintfPreservationAU.end_address <= HIGHMEM_LO) by (apply Z.leb_le;vm_compute;reflexivity).
        pose proof (GzipPrintfPreservationAU.stack_bound _ OK ESP) as stack_low.
        eapply GzipPrintfPreservationAU.outside_writes;[exact MU|exact WM| |exact buffer].
        cbn [disjoint_from fst snd]. fold GzipPrintfPreservationAU.end_address. repeat split; try exact I;left;lia. }
      apply (POST m' rv g' y11 y12 y13 y14 y15 MODEL RC);try assumption.
      split;[exact nextfp|]. split;[apply DriverAstrRepAU.cells;exact (conj next keep)|exact rest].
  Qed.
End Handle.
