(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes RunConst Mem FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Export SAU_A53_state SAU_A44_walk.
Open Scope Z_scope.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Local Notation wz z := (Z_to_bv 64 z).

Definition IO44 (F : actxA) (RNG : footprint) (m : mem) (bs : list Z) :=
  bytes_at psegsAUS m AddrAUS.d_sc_io (to_bytes bs) /\ Forall (fun b => 0 <= b < 256) bs /\
  Z.of_nat (length bs) <= 32768.

Definition handle44 (w : option (N * handle zobj)) (d : DS) (c : vmc) (pv : Z) :=
  match w with
  | None => pv = 0
  | Some (slot,e) => exists g, h_p e = Some (ZO_gz g) /\ e = nthN slot (d_h d) h_empty /\ h_kind e = K_GZ /\ gzslot53 d c slot g pv
  end.

Lemma keep_handle44 : forall w d c pv d' c', handle44 w d c pv -> d_h d' = d_h d ->
  mv_h c' = mv_h c -> handle44 w d' c' pv.
Proof.
  intros [[slot e]|] d c pv d' c' H EH EC; [|exact H].
  destruct H as (g & HP & E & K & B & SL & PG & PW). exists g. split; [exact HP|]. split; [now rewrite EH|]. split; [exact K|].
  split; [exact B|]. split; [exact SL|]. split; [now rewrite EH|]. unfold pws in *. now rewrite EC.
Qed.

Section Carry.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list (aptrA * Z * Z) -> list (aptrA * Z * Z) -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : AMalloc_iface.AMallocIface.
  Definition carry44 (F : actxA) FB R0 d0 m0 sv w pv R d s m c :=
    AFpZone.fpk (ac_L F) R0 R /\ st53c librep hp AI F FB R d s m c sv /\
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m /\ room53 d0 0 d /\ d_h d = d_h d0 /\ handle44 w d c pv.
  Definition get_post44 F FB R0 d0 m0 sv s6 s7 s8 s9 s10 s11 (r : option (N * handle zobj) * DS) s R ms :=
    exists pv fc m c, ret53 F FB (wz 2) SA44_RET_HGET (wz pv) s6 s7 s8 s9 s10 s11 fc m ms /\
      frm0 fc /\ carry44 F FB R0 d0 m0 sv (fst r) pv R (snd r) s m c.
  Definition bytes_post44 F FB R0 d0 m0 sv w pv s6 s8 s9 s10 s11 (r : list Z * DS) s R ms :=
    let bs := fst r in exists fc m c,
    ret53 F FB (wz 2) SA44_RET_STAGE (wz (zlength bs)) s6 (wz pv) s8 s9 s10 s11 fc m ms /\
    frm0 fc /\ carry44 F FB R0 d0 m0 sv w pv R (snd r) s m c /\
    IO44 F R m bs.
  Definition sent_post44 F FB R0 d0 m0 sv w pv bs s8 s9 s10 s11 (r : bool * DS) s R ms :=
    exists fc m c, ret53 F FB (wz 2) SA44_RET_FLAG (wz (Z.b2z (fst r)))
      (wz (zlength bs)) (wz pv) s8 s9 s10 s11 fc m ms /\ frm0 fc /\
      carry44 F FB R0 d0 m0 sv w pv R (snd r) s m c /\ IO44 F R m bs.
End Carry.
