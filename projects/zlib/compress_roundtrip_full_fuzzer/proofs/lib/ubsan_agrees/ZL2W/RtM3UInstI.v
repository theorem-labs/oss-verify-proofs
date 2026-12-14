(** * ZL2W.RtM3UInstI — the INFLATE half of m3u at the UBSan instance, from        's M0J UBSan arms (       ,
                ).  NEW.
    The UBSan twin of plain                        / iend_z and RtM3InstD.inflate_z: RtM3UInstStkM's IINIT, IEND and
    INFLATE slots at RtM3UInstZ.zstk_instU (the arms' own stacks) and M0J/IRepU's isr / isown, from        's gfrz-r6c
    IBiRTU.rt_iinit_br, IBeRTU.rt_iend_br and IBrClosedU.rt_inflate_closed; with ISR_K (RtRepLXU.isr_k_lxU) beside them.
    [m3u_inst_stmt_i] is RtM3UInstStkM.m3u_inst_stmt_stkM with those four premises discharged: what is left is the
    deflate rep (dsr / dsown / DSR_K), DINIT / DEFLATE / DEFLATEF / DEND, BOUND / COMPRESS2 / UNCOMPRESS2 and SD. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs ubsan_agrees.Gz.GzRel ubsan_agrees.Gz.GzContracts ubsan_agrees.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require Import RtImageU RtM2UDefs RtM2UMemDefs RtM2UZDefs RtM2URun RtEnvLXU.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require UU_rt_settings_decode RtTopUStmt RtM3UInstZ RtStkInstU RtM3UInstStkM.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IRepU.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IBiRTU OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IBeRTU.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IBrClosedU.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2L.RtRepLXU.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageU.rtu_psegs.
Local Notation mem := (word -> option byte).

(* kitfix4 alias stage: Module RMSi := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec expanded *)
(* kitfix4 alias stage: Module IRi := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IRepU expanded *) Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
(* kitfix4 alias stage: Module IBii := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IBiRTU expanded *)
(* kitfix4 alias stage: Module IBei := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IBeRTU expanded *)
(* kitfix4 alias stage: Module IBci := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IBrClosedU expanded *)

Section I.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Local Notation z := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.rzc_spec cu u2win).
Local Notation addr := RtEnvLXU.raddr.
Local Notation env := RtEnvLXU.rt_env.
Local Notation frame := RtEnvLXU.rt_frame.
Local Notation client := RtEnvLXU.rt_client.
Local Notation zstk := RtM3UInstZ.zstk_instU.
Local Notation cstk := RtStkInstU.cstk_instU.

Lemma iinit_zU : rt_iinit_spec z addr env frame client zstk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IRepU.isr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IRepU.isown.
Proof.
  first [ exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IBiRTU.rt_iinit_br cu u2win Z_INFLATEINIT_STACK eq_refl)
        | (eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IBiRTU.rt_iinit_br; reflexivity) ].
Qed.

Lemma iend_zU : rt_iend_spec z addr env frame client zstk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IRepU.isr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IRepU.isown.
Proof.
  first [ exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IBeRTU.rt_iend_br cu u2win Z_INFLATEEND_STACK eq_refl)
        | (eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IBeRTU.rt_iend_br; reflexivity) ].
Qed.

Lemma inflate_zU : rt_inflate_spec z addr env frame client zstk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IRepU.isr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IRepU.isown.
Proof.
  first [ exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IBrClosedU.rt_inflate_closed cu u2win Z_INFLATE_STACK eq_refl)
        | (eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IBrClosedU.rt_inflate_closed; reflexivity) ].
Qed.

Lemma isr_k_zU : forall is m m' S, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IRepU.isr is m S ->
  keeps psegs ((S + 48, S + 112) :: fp_of addr (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IRepU.isown is)) m m' -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IRepU.isr is m' S.
Proof. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2L.RtRepLXU.isr_k_lxU. Qed.

Variable dsr : zDS z -> mem -> Z -> Prop.
Variable dsown : zDS z -> list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.gptr * Z).
Hypothesis DSR_K : forall ds m m' S, dsr ds m S -> keeps psegs ((S + 48, S + 112) :: fp_of addr (dsown ds)) m m' ->
  dsr ds m' S.
Hypothesis DINIT : rt_dinit_spec z addr env frame client zstk dsr dsown.
Hypothesis DEFLATE : rt_deflate_spec z addr env frame client zstk dsr dsown.
Hypothesis DEFLATEF : rt_deflate_spec_file z addr env frame client zstk dsr dsown.
Hypothesis DEND : rt_dend_spec z addr env frame client zstk dsr dsown.
Hypothesis BOUND : rt_bound_spec z addr env frame cstk.
Hypothesis COMPRESS2 : rt_compress2_spec z addr env frame client cstk.
Hypothesis UNCOMPRESS2 : rt_uncompress2_spec z addr env frame client cstk.
Hypothesis SD : UU_rt_settings_decode.rtu_settings_decode_stmt.

(** m3u at the instance, the inflate half discharged *)
Theorem m3u_inst_stmt_i :
  RtTopUStmt.m3u_inst_stmt cu u2win RtStkInstU.cstk_instU RtStkInstU.hstk_instU RtStkInstU.fcstk_instU.
Proof using CE__ RN__ cu u2win dsr dsown DSR_K DINIT DEFLATE DEFLATEF DEND BOUND COMPRESS2 UNCOMPRESS2 SD.
  exact (RtM3UInstStkM.m3u_inst_stmt_stkM cu u2win dsr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IRepU.isr dsown OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IRepU.isown DSR_K isr_k_zU
           DINIT iinit_zU DEFLATE DEFLATEF inflate_zU DEND iend_zU BOUND COMPRESS2 UNCOMPRESS2 SD).
Qed.
End I.
