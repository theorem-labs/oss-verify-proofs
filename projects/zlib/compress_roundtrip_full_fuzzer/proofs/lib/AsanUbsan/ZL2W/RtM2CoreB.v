(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2W/RtM2CoreB.v from ZL2W/RtM2CoreA.v, stage md5                                  *)
(** * ZL2W.RtM2CoreB — DRAFT r0 (g-residue,           ;       's ASan composition), for           's freeze.
      RtM2Run's run relation ([rcells], [rcore_c]) on the round-trip ASan image (RtImageB): the same text with
      [psegs := RtImageB.rtb_psegs].  [zpub], [bufs_ok] and [rown_c] are image-free and reused from RtM2Run.
    r7 (g-residue       ,           's (R)          mirrored): rcellsA ends with cbuf's and obuf's writability. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB
  Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs Core.ZL2W.RtM2Run.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section CoreA.
Context {St ptr : Type}.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variable dsr : zDS z -> mem -> Z -> Prop.
Variable isr : zIS z -> mem -> Z -> Prop.

Definition rcellsA (r : mrun z) (m : mem) (R PL : Z) : Prop :=
  rw_cells psegs m R [C8 (wz PL)]
  /\ (exists (nin nout aout : Z) (p1 p2 : list byte),
        rw_cells psegs m (R + 8) (zpub nin (rlen (m_din z r)) (zc_dtin z (m_ds z r)) nout aout (zc_dtout z (m_ds z r)) p1 p2))
  /\ (exists (nin nout aout : Z) (p1 p2 : list byte),
        rw_cells psegs m (R + 120) (zpub nin (rlen (m_iin z r)) (zc_itin z (m_is z r)) nout aout (zc_itout z (m_is z r)) p1 p2)
        /\ bytes_at psegs m nin (zbytes (m_iin z r)) /\ Forall (fun x => 0 <= x < 256) (m_iin z r)
        /\ ((m_iin z r = [] /\ nin = 0)
            \/ (addr (m_cbuf z r) <= nin /\ nin + rlen (m_iin z r) <= addr (m_cbuf z r) + RT_PIECE_MAX)))
  /\ rw_cells psegs m (R + 232) [C8 (wz (addr (m_cbuf z r))); C8 (wz (addr (m_obuf z r))); C8 (wz (Z.of_nat (m_ik z r)));
                                 C4 (wz (Z.b2z (m_end z r)))]
  /\ rlen (m_din z r) < 2 ^ 31 /\ rlen (m_iin z r) < 2 ^ 31 /\ bufs_ok (addr (m_cbuf z r)) (addr (m_obuf z r))
  (* r7 (          's cure (R),           s1, mirrored): cbuf's and obuf's writability, from run_init's mallocs *)
  /\ wr_at psegs m (addr (m_cbuf z r)) RT_PIECE_MAX /\ wr_at psegs m (addr (m_obuf z r)) RT_PIECE_MAX.

Definition rcore_cA (r : mrun z) (s : St) (m : mem) (R PL : Z) : Prop :=
  rcellsA r m R PL /\ dsr (m_ds z r) m (R + 8) /\ isr (m_is z r) m (R + 120).

End CoreA.
