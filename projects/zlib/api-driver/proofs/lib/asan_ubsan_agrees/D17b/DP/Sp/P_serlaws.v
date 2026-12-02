(*         (Part D,           ): the K_INF serializer's read law on the PLAIN image, STATEMENT ONLY:        's ZiSerU.SREP_INF_SER
   over DPImg's segments and LibRepP's footprints (the field offsets are the same notations in AddrU and AddrP: one dsl.c, one
   zlib, one ABI). The consumer is the plain K_INF walk (P_serkinf / P_serinf); the proof for mmap-port's srep_infP is the
   representation owner's (team      10-28         mmap-port takes srep_infP and every SI_*_P / SREP_INF_*_P law). *)
(*                                (                 G10's cone,    , names only): SUPERSEDES                 l.46's short
   `LibRepP.fp_blks` in SREP_INF_SER_P's statement is written `DP.Tr2.LibRepP.fp_blks`, the module this text Requires
   (l.14), so the name cannot resolve to the DU Tr2 LibRepP that a D17b.DU text may load. Nothing else changed *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg ZRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiSerU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require LibRepP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require LibInvD.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation SREPI := (mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop).

(** the cells: the state struct at [S], the head pointer [h] (ZiSerU.ser_inf_cells over the plain image) *)
Definition ser_inf_cellsP (m : mem) (S h : Z) (s : inflate_state) : Prop :=
  ro_cells psegs m (S + AddrP.o_inflate_state__total) [C8 (Z_to_bv 64 (is_total s))]
  /\ ro_cells psegs m (S + AddrP.o_inflate_state__mode) [C4 (Z_to_bv 64 (is_mode s))]
  /\ ro_cells psegs m (S + AddrP.o_inflate_state__last) [C4 (Z_to_bv 64 (is_last s))]
  /\ ro_cells psegs m (S + AddrP.o_inflate_state__wrap) [C4 (Z_to_bv 64 (is_wrap s))]
  /\ ro_cells psegs m (S + AddrP.o_inflate_state__havedict) [C4 (Z_to_bv 64 (is_havedict s))]
  /\ ro_cells psegs m (S + AddrP.o_inflate_state__flags) [C4 (Z_to_bv 64 (is_flags s))]
  /\ ro_cells psegs m (S + AddrP.o_inflate_state__dmax) [C4 (Z_to_bv 64 (is_dmax s))]
  /\ ro_cells psegs m (S + AddrP.o_inflate_state__hold) [C8 (Z_to_bv 64 (is_hold s))]
  /\ ro_cells psegs m (S + AddrP.o_inflate_state__bits) [C4 (Z_to_bv 64 (is_bits s))]
  /\ ro_cells psegs m (S + AddrP.o_inflate_state__sane) [C4 (Z_to_bv 64 (is_sane s))]
  /\ ro_cells psegs m (S + AddrP.o_inflate_state__back) [C4 (Z_to_bv 64 (is_back s))]
  /\ ro_cells psegs m (S + AddrP.o_inflate_state__wbits) [C4 (Z_to_bv 64 (is_wbits s))]
  /\ ro_cells psegs m (S + AddrP.o_inflate_state__wsize) [C4 (Z_to_bv 64 (is_wsize s))]
  /\ ro_cells psegs m (S + AddrP.o_inflate_state__whave) [C4 (Z_to_bv 64 (is_whave s))]
  /\ ro_cells psegs m (S + AddrP.o_inflate_state__wnext) [C4 (Z_to_bv 64 (is_wnext s))]
  /\ ro_cells psegs m (S + AddrP.o_inflate_state__head) [C8 (Z_to_bv 64 h)].

(** THE LAW (ZiSerU.SREP_INF_SER's twin): one state struct S for the z_stream (its state pointer) and the fields; the ranges
    are the model's (ZiSerU.ser_inf_ranges) *)
Definition SREP_INF_SER_P (srep_inf : SREPI) : Prop :=
  forall (m : mem) L HA pv z s, srep_inf m L HA pv z s ->
    exists S h, zsrep m pv S z /\ S mod 8 = 0 /\ S + 2^13 <= 2^64 /\ gzh_addr HA (is_head s) h
      /\ ser_inf_cellsP m S h s /\ ZiSerU.ser_inf_ranges s
      /\ (forall a, S <= a < S + ISLayout.isl_SIZE -> DP.Tr2.LibRepP.fp_blks L (LibInvD.inf_blks s) a).
