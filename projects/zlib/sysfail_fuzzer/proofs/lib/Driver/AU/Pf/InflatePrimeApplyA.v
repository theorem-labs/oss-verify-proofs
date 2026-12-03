(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState InflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit FrameOccA RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA ArmLocalKitSA LibLawsSlotSetA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require inflatePrime_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import InflatePrimeWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePrimeBodyA DeflateTuneSuffixAU.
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
#[local] Abbreviation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.
#[local] Abbreviation rd_keep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep.
#[local] Abbreviation rw_cells_keep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep.
#[local] Abbreviation rd_keep_eq := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.rd_keep_eqLK.
#[local] Abbreviation inf_slot_setA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsSlotSetA.inf_slot_setA.
#[local] Abbreviation gzst := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst.
Local Notation wz z := (Z_to_bv 64 z).

Lemma mf_inf_slot_set19 : forall (k : Z) (d0 d : DS) (slot : N) (z : zstrm) (ist : inflate_state) (n : Z),
  mfSA k d0 d -> mfSA k d0 (inf_slot_setA d slot z ist n).
Proof.
  intros k d0 d slot z ist n M.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsSlotSetA.inf_slot_setA.
  destruct M. constructor; first [assumption | cbn; assumption | simpl; assumption].
Qed.

Section PRIME19cl.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.

  Hypothesis IPSITE :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.inflatePrime_siteSA.inflatePrime_siteSA_stmt librep hp AI.

  Lemma PRIME19_cl : forall (F : actxA) (FB : Z) (RNG : footprint) (d0 d : DS) (s : PStateA) (m : mem) (c : vmc)
      (sv : list word) (slot : N) (hnv : Z) (z : zstrm) (ist : inflate_state) (pv bits value : Z)
      (ist' : inflate_state) (rcv : Z)
      (t0 t1 t2 a3 a4 a5 a6 a7 status s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32),
    (InflatePrimeBodyA.ctx19 RESV) F FB sv -> (InflatePrimeBodyA.st19c librep hp AI) F FB RNG d s m c sv -> InflatePrimeBodyA.room19 d0 21 d -> InflatePrimeBodyA.src19 d c slot hnv z ist pv ->
    -2^31 <= bits < 2^31 -> 0 <= value < 2^16 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateApi2.inflatePrime_m ist bits value = (ist', rcv) -> frm0 fc ->
    implMDA RNG (InflatePrimeBodyA.mST19 slot z ist' hnv d) s
      (fun r s' RNG' ms' => (InflatePrimeBodyA.ip_post19 librep hp AI) F FB RNG d0 m sv rcv status s6 s7 s8 s9 s10 s11 (snd r) s' RNG' ms')
      (MS (arm_regsSAU F FB status (wz IP) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) (wz bits) (wz value)
             a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz AddrAUS.f_inflatePrime) fc None m (seg_rom psegsAUS)).
  Proof using IPSITE.
    intros F FB RNG d0 d s m c sv slot hnv z ist pv bits value ist' rcv
           t0 t1 t2 a3 a4 a5 a6 a7 status s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           CTX ST RM SRC BR VR EIP FRM.
    destruct CTX as (AOK & ESP & BK & LSV & RSV).
    destruct ST as (FPA & MC & (lo & mid & DF) & DK).
    destruct RM as (ROOM0 & GZR0 & MF & DI).
    destruct SRC as (PV0 & SLT & HNR & NTH & PWS).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_site_ofSA F FB AOK BK) as (SITE & _ & _ & INF).
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    subst pv.
    assert (RP : ret_pc (wz IP) = wz IP) by (apply bv_eq; vm_compute; reflexivity).
    assert (RA2 : bv_unsigned (wz IP) mod 2 = 0) by (vm_compute; reflexivity).

    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePrimeBodyA.mST19.
    eapply (InflatePrimeBodyA.implMDA_run19 RNG _ (fun d1 : DS => (tt, inf_slot_setA d1 slot z ist' hnv)) d s);
            [intros ?; reflexivity|].
    cbv beta. cbn [fst snd].

    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_mono.
    { unfold arm_regsSAU.
      eapply (IPSITE (arm_ctxA F FB) RNG (ac_s1 F) d s m c slot z ist hnv bits value).
      - exact SITE.
      - exact FPA.
      - exact MC.
      - (unfold arm_ctxA, push_fkA; cbn [ac_sp]; unfold SAU_DS_FRAME in *; lia).
      - (clear - A32 ESP; unfold SAU_DS_FRAME in *; Z.div_mod_to_equations; lia).
      - (unfold arm_ctxA, push_fkA; cbn [ac_sp];
                 unfold ARM_STACK_A, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.inflatePrime_siteSA.INFLATEPRIME_DEPTH_SA,
                   SAU_DS_FRAME in *; lia).
      - exact DI.
      - exact SLT.
      - exact NTH.
      - exact BR.
      - lia.
      - exact RA2.
      - exact FRM. }

    cbv beta. intros ms' PO.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites.inflatePrime_siteSA.iprime_postSA in PO.
    rewrite EIP in PO.
    cbv beta iota in PO.
    destruct PO as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fc' & m'
                            & EMS & FRM' & RCR & MC' & DI' & PV & WM & KP).
    rewrite RP in EMS.

    assert (AP : FB <> ac_fr F /\ (FB + 1024 <= V_A F \/ V_A F + SAU_V_SIZE <= FB)).
    { destruct MC as (LA & LBL & errv & MO).
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.arm_fb_apartSA; [exact AOK| exact MO]. }
    destruct AP as (_ & APV).
    destruct (DeflateTuneSuffixAU.tune_frames05 AI F FB lo mid sv m m' APV PV KP DF DK) as (DF' & DK').
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePrimeBodyA.ip_post19.
    split; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_refl|].
    exists fc', m'.
    split.
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePrimeBodyA.ret19.
      exists (wz IP), u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, FR.
      exact EMS. }
    split; [exact FRM'|].
    split; [exact RCR|].
    split.
    { (exists c; exact (conj FPA (conj MC' (conj (ex_intro _ lo (ex_intro _ mid DF')) DK')))). }
    split.
    {
      (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA; [| exact PV];
               intros a H; unfold winArmSAU; right; exact H). }

    exact (conj ROOM0 (conj GZR0 (conj (mf_inf_slot_set19 _ _ _ _ _ _ _ MF) DI'))).
  Qed.
End PRIME19cl.
