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

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Export SAU_A44_io ItemWalkReadAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Definition entry45 : Z := (addr! (AddrAUS.f_dsl_step+0x24f0)).
Definition get45 : Z := (addr! (AddrAUS.f_dsl_step+0x2500)).
Definition stage45 : Z := (addr! (AddrAUS.f_dsl_step+0x251c)).
Definition byte45 : Z := (addr! (AddrAUS.f_dsl_step+0x2528)).
Definition flag45 : Z := (addr! (AddrAUS.f_dsl_step+0x254c)).
Definition wrote45 : Z := (addr! (AddrAUS.f_dsl_step+0x32f0)).
Section Carry.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list (aptrA * Z * Z) -> list (aptrA * Z * Z) -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : AMalloc_iface.AMallocIface.
  Definition get_post F FB R0 d0 m0 sv s6 s7 s8 s9 s10 s11 (r : option (N * handle zobj) * DS) s R ms :=
    exists pv fc m c, ret53 F FB (wz 2) get45 (wz pv) s6 s7 s8 s9 s10 s11 fc m ms /\
      frm0 fc /\ carry44 librep hp AI F FB R0 d0 m0 sv (fst r) pv R (snd r) s m c.
  Definition bytes_post F FB R0 d0 m0 sv w pv s6 s8 s9 s10 s11 (r : list Z * DS) s R ms :=
    let bs := fst r in exists fc m c,
    ret53 F FB (wz 2) stage45 (wz (zlength bs)) s6 (wz pv) s8 s9 s10 s11 fc m ms /\
    frm0 fc /\ carry44 librep hp AI F FB R0 d0 m0 sv w pv R (snd r) s m c /\
    IO44 F R m bs.
  Definition byte_post F FB R0 d0 m0 sv w pv bs s8 s9 s10 s11 (r : N * DS) s R ms :=
    exists b fc m c, ret53 F FB (wz 2) byte45 (wz b) (wz (zlength bs)) (wz pv) s8 s9 s10 s11 fc m ms
    /\ frm0 fc /\ carry44 librep hp AI F FB R0 d0 m0 sv w pv R (snd r) s m c /\ IO44 F R m bs
    /\ 0<=b<256 /\ Z.of_N (fst r)=b mod 17.
  Definition flag_post F FB R0 d0 m0 sv w pv bs sz s8 s10 s11 (r : bool * DS) s R ms :=
    exists fc m c, ret53 F FB (wz 2) flag45 (wz (Z.b2z (fst r))) (wz (zlength bs)) (wz pv) s8 (wz sz) s10 s11 fc m ms
    /\ frm0 fc /\ carry44 librep hp AI F FB R0 d0 m0 sv w pv R (snd r) s m c /\ IO44 F R m bs.
End Carry.
