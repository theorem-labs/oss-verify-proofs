(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM3UInstD — the DEFLATE half of m3u at the UBSan instance, from        's M0J UBSan G arms (       ,
                ; split                         takes every instance FIT).  NEW.
    The UBSan twin of plain                        / dend_z and RtM3InstD.deflate_z / deflatef_z: RtM3UInstStkM's
    DINIT, DEFLATE, DEFLATEF and DEND slots at RtM3UInstZ.zstk_instU (the arms' own stacks) and        's deflate rep
    ZL2W/RtM0DRepGU.dsrG / dsownG, from        's switches GSwitchGU.rt_dinit_brGS / rt_dend_brGS (their one premise
    DJunk6G.DFG_DD_ALL, proved in live M0J/DM0InitAll), GSwitchFullGU.rt_deflate_brGS and
    GSwitchFileGU.rt_deflate_file_brGS; DSR_K from RtRepLXUD.dsr_k_lxU.
    [m3u_inst_stmt_d] is RtM3UInstI.m3u_inst_stmt_i (the inflate half) with these five discharged: what is left of
    m3u is BOUND / COMPRESS2 / UNCOMPRESS2 (       's RtCalleeClosedU, route (E)) and SD (ubsan-sd-r2). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad
  ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Ubsan.ZL2W.RtM2UDefs Ubsan.ZL2W.RtM2UMemDefs Ubsan.ZL2W.RtM2UZDefs Ubsan.ZL2W.RtM2URun Ubsan.ZL2W.RtEnvLXU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.UU_rt_settings_decode
  UbsanAgrees.ZL2W.RtTopUStmt UbsanAgrees.ZL2W.RtM3UInstZ UbsanAgrees.ZL2W.RtStkInstU UbsanAgrees.ZL2W.RtM3UInstI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.RtM0DRepGU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DJunk6G Core.M0J.DM0InitAll.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require UbsanAgrees.M0J.GSwitchGU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require UbsanAgrees.M0J.GSwitchFullGU
  UbsanAgrees.M0J.GSwitchFileGU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require UbsanAgrees.ZL2L.RtRepLXUD.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageU.rtu_psegs.
Local Notation mem := (word -> option byte).


Section D.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
(** the G switch's one premise, proved in live M0J/DM0InitAll (         ) *)
Let HDD : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DJunk6G.DFG_DD_ALL :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.DM0InitAll.dfg_dd_all.

Local Notation z := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.rzc_spec cu u2win).
Local Notation addr := RtEnvLXU.raddr.
Local Notation env := RtEnvLXU.rt_env.
Local Notation frame := RtEnvLXU.rt_frame.
Local Notation client := RtEnvLXU.rt_client.
Local Notation zstk := RtM3UInstZ.zstk_instU.
Local Notation cstk := RtStkInstU.cstk_instU.
Local Notation dsr := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtM0DRepGU.dsrG
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr).
Local Notation dsown := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.ZL2W.RtM0DRepGU.dsownG
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr).

Lemma dinit_zU : rt_dinit_spec z addr env frame client zstk dsr dsown.
Proof.
  first [ exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.M0J.GSwitchGU.rt_dinit_brGS cu
    u2win Z_DEFLATEINIT_STACK eq_refl HDD)
        | (eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.M0J.GSwitchGU.rt_dinit_brGS;
          first [reflexivity| exact HDD]) ].
Qed.

Lemma dend_zU : rt_dend_spec z addr env frame client zstk dsr dsown.
Proof.
  first [ exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.M0J.GSwitchGU.rt_dend_brGS cu
    u2win Z_DEFLATEEND_STACK eq_refl)
        | exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.M0J.GSwitchGU.rt_dend_brGS cu
          u2win Z_DEFLATEEND_STACK eq_refl HDD)
        | (eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.M0J.GSwitchGU.rt_dend_brGS; first
          [reflexivity| exact HDD]) ].
Qed.

Lemma deflate_zU : rt_deflate_spec z addr env frame client zstk dsr dsown.
Proof.
  first [ exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.M0J.GSwitchFullGU.rt_deflate_brGS
    cu u2win Z_DEFLATE_STACK eq_refl)
        | (eapply
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.M0J.GSwitchFullGU.rt_deflate_brGS;
          reflexivity) ].
Qed.

Lemma deflatef_zU : rt_deflate_spec_file z addr env frame client zstk dsr dsown.
Proof.
  first [ exact
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.M0J.GSwitchFileGU.rt_deflate_file_brGS cu
    u2win Z_DEFLATE_STACK eq_refl)
        | (eapply
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.M0J.GSwitchFileGU.rt_deflate_file_brGS;
          reflexivity) ].
Qed.

Lemma dsr_k_zU : forall ds m m' S, dsr ds m S ->
  keeps psegs ((S + 48, S + 112) :: fp_of addr (dsown ds)) m m' -> dsr ds m' S.
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.UbsanAgrees.ZL2L.RtRepLXUD.dsr_k_lxU. Qed.

Hypothesis BOUND : rt_bound_spec z addr env frame cstk.
Hypothesis COMPRESS2 : rt_compress2_spec z addr env frame client cstk.
Hypothesis UNCOMPRESS2 : rt_uncompress2_spec z addr env frame client cstk.
Hypothesis SD : UU_rt_settings_decode.rtu_settings_decode_stmt.

(** m3u at the instance, both halves of the zlib stream calls discharged *)
Theorem m3u_inst_stmt_d :
  RtTopUStmt.m3u_inst_stmt cu u2win RtStkInstU.cstk_instU RtStkInstU.hstk_instU RtStkInstU.fcstk_instU.
Proof.
  exact (RtM3UInstI.m3u_inst_stmt_i cu u2win dsr dsown dsr_k_zU dinit_zU deflate_zU deflatef_zU dend_zU
           BOUND COMPRESS2 UNCOMPRESS2 SD).
Qed.
End D.
