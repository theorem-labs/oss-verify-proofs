(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_wantinfWA.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr Frame RunConst Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslPrimD KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA SAUSpFrame StdioFilesA StackA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ArmFrameKitSA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require InfNoteA InfCallerFramesA DriverDispatchA DriverRuntimeKitA
   AFpZoneSAU A_wantinfWA ArmNoteRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation LR := LibRepFullA.librepFullA.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Module Note := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_nsiteS.
Module Words := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.want_inf_tail_stmtOSU_proof.
Section Print.
Context {rc:runConstT}.
Variable rep : mem -> DS -> list Z -> list (AsanCtrl.aptr*Z*Z) -> list (AsanCtrl.aptr*Z*Z) -> Prop.
Variables (F:actxA) (FB:Z) (R:ExecF.footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc).
Variables (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 nw:word) (lo mid:list BvBase.byte) (sv:list word).
Variables (hn q wb rcz:Z).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation V := (V_A F).
#[local] Abbreviation sp := (ac_s1 F + -64).
#[local] Abbreviation save m_ := (A_wantinfWA.wi_frameA ra s0 s1 s2 s3 s4 s5 (ac_s1 F) m_ nw).
#[local] Abbreviation line := (Words.wi_lineO wb rcz).
#[local] Abbreviation dnext := (Note.vnote_dA true line d).
#[local] Abbreviation cnext := (U_vnote.vnote_vmc 1 c line (U_vnote.vnote_emitted c (zlength line))).
#[local] Abbreviation ret := (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_wantinfWA.A_WI_RET_NOTE).
Definition returned m' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc :=
  MS (mkR ret (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz hn) (wz q) a0 a1 a2 a3 a4 a5 a6 a7
    (wz V) (wz wb) (wz rcz) (wz SHB) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc ret) fc None m' (seg_rom psegsAUS).
Definition ready s' R' m' := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' /\ fpA F R' /\ MemInvAc rep HP AI G R' dnext s' m' cnext /\
  save m' /\ dframeA F FB lo mid sv m' /\ dfkA FB m' /\ presFA AI G (winArmSAU F FB) m m' /\ dinv dnext /\ mfSA 1 d dnext /\
  DriverRuntimeKitA.kit m'.
Theorem collect r s' R' ms' : actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat -> fpA F R ->
  MemInvAc rep HP AI G R d s m c -> dinv d -> d_out_bytes d+239 < 2^63 ->
  save m -> dframeA F FB lo mid sv m -> dfkA FB m -> DriverRuntimeKitA.kit m ->
  InfNoteA.post rep F FB R d m c hn q wb rcz s6 s7 s8 s9 s10 s11 r s' R' ms' ->
  exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m',
    ms'=returned m' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc /\ frm0 fc /\ snd r=dnext /\ ready s' R' m'.
Proof.
  intros ctx top fake len fp inv di room saved frame fk kit
   (grown & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fr & fc & m' &
    -> & f0 & updated & closed & pres & _ & _ & above).
  rewrite updated in closed. pose proof (proj1 (arm_site_ofSA F FB ctx fake)) as site.
  pose proof inv as (LA & LBL & er & opened).
  pose proof (InfCallerFramesA.keep F FB R d s m m' c LA LBL er ra s0 s1 s2 s3 s4 s5 nw lo mid sv rep
    ctx top fake len opened (InfCallerFramesA.of_bytes F m m' above) pres saved frame fk) as (save' & frame' & fk' & keep).
  assert (fp':fpA F R') by (change (fpA G R');eapply AFpZoneSAU.fpA_fpk_minvc;[exact site|exact inv|exact grown|exact fp]).
  pose proof (Words.wi_lineO_len wb rcz) as limit. pose proof (vw_cur _ (di_wf _ di)) as bound.
  assert (di':dinv dnext) by (apply ArmNoteRetSA.dinv_vnoteA;[lia|exact room|exact di]).
  assert (mf:mfSA 1 d dnext) by (apply ArmNoteRetSA.mf_vnoteA;lia).
  assert (kit':DriverRuntimeKitA.kit m').
  { eapply DriverDispatchA.exit_kit_keep;[exact kit|exact pres|]. clear - closed.
    destruct closed as (la & lb & e & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & global & _);exact global. }
  do 18 eexists. split;[reflexivity|]. split;[exact f0|]. split;[exact updated|]. unfold ready.
  repeat first [assumption|split;[assumption|]].
Qed.
End Print.
