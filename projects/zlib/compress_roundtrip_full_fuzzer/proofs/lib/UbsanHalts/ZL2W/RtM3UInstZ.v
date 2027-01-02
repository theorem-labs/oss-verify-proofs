(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                     RtM3UInst v6 (                 ) premises FSTAT / GETCWD / ERRNO / EA_OK supplied from ZL2L/RtFileCU (                ), EA = its RERRNO; FCSTK 112 -> 4144 (getcwd's      , as plain). *)
(** * ZL2W.RtM3UInstZ — m3u_inst with its libc, file and file-mode inflate premises discharged (       ,           ;
      the UBSan twin of           's RtM3InstZ).  NEW.

    The instance's zlib stacks [zstk_instU] are W5U/U/Zlib_iface's Z_*_STACK (memset's is 0), as plain's.
    Discharged here, each from a walk on RtImageU:
    - memset / memcmp / memchr / memcpy from ZL2L/RtLibcLXU; open / read / close from ZL2L/RtFileCU (112 <= fcstk);
    - the file-mode inflate call (icf) from RtM2UIcF.ic_file, its read at the file callees' stack.
    Left as premises: the stream reps and their keep laws, the zlib calls' contracts (DINIT, IINIT, DEFLATE, DEFLATEF,
    INFLATE, DEND, IEND:        's M0J UBSan twins; plain's RtM3InstZ discharges four of them from live M0J arms, and
    the UBSan twins of those arms are        's (b) / (c)), BOUND / COMPRESS2 / UNCOMPRESS2 (       's RtCallee*
    twins), SD (ubsan-sd-r1), RMALLOC62 (note-1726) and the stack budgets (RtStkInstU). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad
  ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Ubsan.ZL2W.RtM2UDefs Ubsan.ZL2W.RtM2UMemDefs Ubsan.ZL2W.RtM2UZDefs Ubsan.ZL2W.RtM2URun Ubsan.ZL2W.RtEnvLXU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.ZL2W.RtM2UICGenDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2W.UU_rt_settings_decode
  UbsanHalts.ZL2W.RtTopUStmt UbsanHalts.ZL2W.RtM3UInst Ubsan.ZL2W.RtM2UIcF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.ZL2L.RtEnvLawsU
  Ubsan.ZL2L.RtEnvLXClientU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.ZL2W.RtM2UFileDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.ZL2L.RtLibcLXU UbsanHalts.ZL2L.RtFileCU
  Ubsan.ZL2L.RtHeapCU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5U.MallocU.RMalloc_iface.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageU.rtu_psegs.
Local Notation mem := (word -> option byte).


Section Z.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.

Local Notation z := (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.rzc_spec cu u2win).
Local Notation addr := RtEnvLXU.raddr.
Local Notation env := RtEnvLXU.rt_env.
Local Notation frame := RtEnvLXU.rt_frame.
Local Notation client := RtEnvLXU.rt_client.

(** the zlib callees' stacks: the arms' own *)
Definition zstk_instU (k : rt_zcallee) : Z :=
  match k with
  | ZDInit => Z_DEFLATEINIT_STACK | ZDeflate => Z_DEFLATE_STACK | ZDEnd => Z_DEFLATEEND_STACK
  | ZIInit => Z_INFLATEINIT_STACK | ZInflate => Z_INFLATE_STACK | ZIEnd => Z_INFLATEEND_STACK
  | ZMemset => 0
  end.

(** the monad laws at the model's effect record (as RtM3UInst's) *)
Lemma mon_reff_zU : rt_eff_spec_monad OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.reff.
Proof. unfold rt_eff_spec_monad. repeat split; intros; reflexivity. Qed.

(** the C library at RtEnvLXU: RtLibcLXU (the plain walks relocated to RtImageU), at every stack *)
Lemma memset_zU : rt_memset_spec env frame client zstk_instU.
Proof. exact (RtLibcLXU.rt_memset_okX zstk_instU). Qed.
Lemma memcmp_zU : forall cstk : rt_callee -> Z, rt_memcmp_spec addr env frame cstk.
Proof. exact RtLibcLXU.rt_memcmp_okX. Qed.
Lemma memchr_zU : forall stk : Z, rt_memchr_cspec addr env frame stk.
Proof. exact RtLibcLXU.rt_memchr_okX. Qed.
Lemma memcpy_zU : forall stk : Z, rt_memcpy_cspec addr env frame stk.
Proof. exact RtLibcLXU.rt_memcpy_okX. Qed.

(** open / read / close at RtEnvLXU: RtFileCU; the model's three effects are C's by reflexivity *)
Lemma e_open_reffU : forall name, e_open
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.reff name = RtFileCU.s_open_c name.
Proof. intros name. reflexivity. Qed.
Lemma e_read_reffU : forall fd b want, e_read
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.reff fd b want = RtFileCU.s_read_c fd b
  want.
Proof. intros fd b want. reflexivity. Qed.
Lemma e_close_reffU : forall fd, e_close
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.reff fd = RtFileCU.s_close_c fd.
Proof. intros fd. reflexivity. Qed.
(** fstat and getcwd (the v6 file pass): the model's effects are C's by reflexivity as well (plain RtM3InstZ) *)
Lemma e_fstat_reffU : forall fd, e_fstat
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.reff fd = RtFileCU.s_fstat_c fd.
Proof. intros fd. reflexivity. Qed.
Lemma e_getcwd_reffU : e_getcwd OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.reff =
  RtFileCU.s_getcwd_c.
Proof. reflexivity. Qed.

Section Files.
Variable fcstk : Z.
Hypothesis FCSTK : 4144 <= fcstk.
Lemma open_zU : rt_open_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.reff addr env
  frame (fun _ => fcstk).
Proof. eapply RtFileCU.rt_open_ok; first [exact e_open_reffU | cbn; lia]. Qed.
Lemma read_zU : rt_read_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.reff addr env
  frame (fun _ => fcstk).
Proof. eapply RtFileCU.rt_read_ok; first [exact e_read_reffU | exact e_open_reffU | exact e_close_reffU | cbn; lia]. Qed.
Lemma close_zU : rt_close_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.reff addr env
  frame (fun _ => fcstk).
Proof. eapply RtFileCU.rt_close_ok; first [exact e_close_reffU | exact e_read_reffU | exact e_open_reffU | cbn; lia]. Qed.
End Files.

(** ** m3u at the instance with these rows discharged *)
Section Top.
(** the stream reps (       's UBSan twins; RtRepLXU proves the keep laws) *)
Variable dsr : zDS z -> mem -> Z -> Prop.
Variable isr : zIS z -> mem -> Z -> Prop.
Variable dsown : zDS z -> list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.gptr * Z).
Variable isown : zIS z -> list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.gptr * Z).
Hypothesis DSR_K : forall ds m m' S, dsr ds m S -> keeps psegs ((S + 48, S + 112) :: fp_of addr (dsown ds)) m m' ->
  dsr ds m' S.
Hypothesis ISR_K : forall is m m' S, isr is m S -> keeps psegs ((S + 48, S + 112) :: fp_of addr (isown is)) m m' ->
  isr is m' S.
Variables (cstk : rt_callee -> Z) (hstk : rt_hcallee -> Z) (icstk fcstk : Z).
Hypothesis FCSTK : 4144 <= fcstk.
Hypothesis HRI : 0 <= zstk_instU ZMemset /\ 0 <= zstk_instU ZDInit /\ 0 <= zstk_instU ZIInit /\ 0 <= cstk RCMalloc
  /\ 48 + zstk_instU ZMemset <= hstk HRunInit /\ 48 + zstk_instU ZDInit <= hstk HRunInit
  /\ 48 + zstk_instU ZIInit <= hstk HRunInit /\ 48 + cstk RCMalloc <= hstk HRunInit.
Hypothesis HIC : 0 <= zstk_instU ZInflate /\ 0 <= cstk RCMemcmp /\ 64 + zstk_instU ZInflate <= icstk
  /\ 64 + cstk RCMemcmp <= icstk.
Hypothesis HDS : 0 <= zstk_instU ZDeflate /\ 0 <= icstk /\ 160 + zstk_instU ZDeflate <= hstk HDeflateStep
  /\ 160 + icstk <= hstk HDeflateStep.
Hypothesis HRE : 0 <= zstk_instU ZDEnd /\ 0 <= zstk_instU ZIEnd /\ 0 <= cstk RCFree
  /\ 32 + zstk_instU ZDEnd <= hstk HRunEnd /\ 32 + zstk_instU ZIEnd <= hstk HRunEnd
  /\ 32 + cstk RCFree <= hstk HRunEnd.
Hypothesis HSD : 0 <= hstk HStreamDone.
Hypothesis CSTK_MALLOC : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.MallocU.RMalloc_iface.RMALLOC_STACK <= cstk RCMalloc.
Hypothesis CSTK_FREE : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.MallocU.RMalloc_iface.RFREE_STACK <= cstk RCFree.
Hypothesis RMALLOC62 : RtHeapCU.rmalloc_stmt62.
Hypothesis DINIT : rt_dinit_spec z addr env frame client zstk_instU dsr dsown.
Hypothesis IINIT : rt_iinit_spec z addr env frame client zstk_instU isr isown.
Hypothesis DEFLATE : rt_deflate_spec z addr env frame client zstk_instU dsr dsown.
Hypothesis DEFLATEF : rt_deflate_spec_file z addr env frame client zstk_instU dsr dsown.
Hypothesis INFLATE : rt_inflate_spec z addr env frame client zstk_instU isr isown.
Hypothesis DEND : rt_dend_spec z addr env frame client zstk_instU dsr dsown.
Hypothesis IEND : rt_iend_spec z addr env frame client zstk_instU isr isown.
Hypothesis BOUND : rt_bound_spec z addr env frame cstk.
Hypothesis COMPRESS2 : rt_compress2_spec z addr env frame client cstk.
Hypothesis UNCOMPRESS2 : rt_uncompress2_spec z addr env frame client cstk.
Hypothesis SD : UU_rt_settings_decode.rtu_settings_decode_stmt.
(** the file-mode inflate call: RtM2UIcF.ic_file, its read at the file callees' stack *)
Hypothesis HICF : 0 <= fcstk /\ 64 + fcstk <= icstk.
Lemma icf_zU : forall (fd : Z) (eb : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.gptr),
  ic_gen_spec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.reff z addr env frame client
    dsr isr dsown isown icstk
    (fun r s m R => es_rel addr (m_es z r) 0 m R /\ RtM2UFileDefs.fcmp z addr fd eb r s m R) [] [(eb, RT_PIECE_MAX)].
Proof.
  intros fd eb. eapply (RtM2UIcF.ic_file
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.NoAsan.ZL2.RtMSpec.reff z addr env frame client cstk
    zstk_instU (fun _ => fcstk));
    first [ exact rt_env_lawsS | exact mon_reff_zU | exact DSR_K | exact ISR_K
          | exact rx_cmono | exact rx_cstate | exact rx_csub | exact rx_fclient | exact rx_cwl
          | exact INFLATE | exact (memcmp_zU cstk) | exact (read_zU fcstk FCSTK)
          | (destruct HIC as (HI1 & HI2 & HI3 & HI4); destruct HICF as (HF1 & HF2);
             repeat split; assumption)
          | eassumption ].
Qed.

Theorem m3u_inst_z : RtTopUStmt.m3u_inst_stmt cu u2win cstk hstk fcstk.
Proof using CE__ RN__ cu u2win dsr isr dsown isown DSR_K ISR_K cstk hstk icstk fcstk FCSTK HRI HIC HDS HRE CSTK_MALLOC CSTK_FREE RMALLOC62 DINIT IINIT DEFLATE DEFLATEF INFLATE DEND IEND BOUND COMPRESS2 UNCOMPRESS2 SD HICF.
  eapply (RtM3UInst.m3u_inst_stmt_ok cu u2win dsr isr dsown isown DSR_K ISR_K cstk hstk zstk_instU icstk fcstk);
    first [ exact memset_zU | exact (memcmp_zU cstk) | exact (memchr_zU fcstk) | exact (memcpy_zU fcstk)
          | exact (open_zU fcstk FCSTK) | exact (read_zU fcstk FCSTK) | exact (close_zU fcstk FCSTK)
          | exact icf_zU
          | (eapply RtFileCU.rt_fstat_ok; first [exact e_fstat_reffU | exact e_getcwd_reffU | exact e_close_reffU | exact e_read_reffU | exact e_open_reffU | cbn; lia])
          | (eapply RtFileCU.rt_getcwd_ok; first [exact e_fstat_reffU | exact e_getcwd_reffU | exact e_close_reffU | exact e_read_reffU | exact e_open_reffU | cbn; lia])
          | exact (RtFileCU.rt_errno_ok (fun _ => fcstk))
          | eassumption
          | (split; vm_compute; reflexivity) ].
Qed.
End Top.

End Z.
