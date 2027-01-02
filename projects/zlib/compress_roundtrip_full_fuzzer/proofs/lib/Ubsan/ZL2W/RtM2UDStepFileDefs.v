(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM2UDStepFileDefs — UBSan twin of           's RtM2DStepFileDefs r6 (       ,           ): statement only, r6 (          ,           ;           s2): deflate_step's
      contract in streaming-file mode, for g-residue's M2-file to cite as a named hypothesis until RtM2DStep proves
      both modes in one proof.

    deflate_step(r, p, n, flush, room) is the same code in both modes; only inflate_call's expect differs (whole-file:
    memcmp against exp; streaming-file: read the second descriptor into ebuf, then memcmp). So this statement is
    RtM2MemDefs.rt_deflate_step_spec with its comparison-source facts replaced by an abstract file-mode invariant
    [FCMP] that M2-file defines (the second descriptor's position in the lps state against inflate's total_out,
    ebuf's bytes, ...), and with the piece in a block the harness owns (its read buffer) rather than in caller
    memory:
    - pre:  es_rel (MFile ..) at the run, FCMP before the call, the piece's bytes inside an owned block of [Ob];
    - post: deflate_step's return value (0 to go on, 1 = RT_STOP when expect's read failed: the file loop
      branches on it), es_rel and FCMP after, the run's core and its 320 bytes, m_iin empty. (r1: the return value,
      g-residue's        objection. r2: the read buffer [(addr pb, addr pb + kb)] is in the
      keep list, so its bytes and writability survive the call for the next read; g-residue's        note.)

    OPEN POINTS (for the TL and g-residue, not settled by this draft):
    1. SETTLED (r5 of the M2 contracts): RtM2ZDefs.rt_deflate_spec_file, the file-mode deflate contract, takes
       deflate's input as client memory OR inside a kept owned block (the harness's malloc'd read buffer).
    2. SETTLED (          s1, r3): no input-total or output-total conjunct here or in the file-mode deflate
       contract (RtM2ZDefsOwnedDraft.rt_deflate_spec_file): a file may be of any size. M0 proves that contract
       under a named premise of its own lemma while the every-size work is owed.  r7 below replaces the input-total
       half of this point.
    3. inflate_call's file-mode contract (g-residue) must preserve FCMP; its shape comes with RtM2DStep's generic
       form.
    r4 (r5 of the M2 contracts): the pre gains [R mod 8 = 0] (the z_streams' 8-alignment, unit-d        (1)) and
    [iflush_ok pl] (inflate's flush is the harness's own, 0 .. 6), as the memory-mode contract's.
    r5: the post's total_in clause is [0 <= total_in' < 2 ^ 64] (was [0 <= total_in' <= total_in + rlen p], which
    no proof can give: the pre bounds no total_in, and file-mode deflate keeps total_in mod 2 ^ 64).  Every
    deflate_step calls deflate at least once, and the file-mode deflate contract ends at a total mod 2 ^ 64.
    r6 (for RtM2DStepF, the file-mode twin of RtM2DStep,           s1):
    - the comparison's own blocks [Oc] (streaming-file mode: ebuf) are named, and the owned list is
      [(Oc ++ Ob) ++ rown r]: [FCMP] reads ebuf, and across deflate's calls only the call's owned blocks are kept, so
      with ebuf outside the owned list no proof could return [FCMP].  [fcmp_stable] and [fcmp_home] are the two laws
      of [FCMP] the twin takes (the caller proves them for its own [FCMP]): [FCMP] reads the run only through its
      comparison source and memory only inside [Oc], and it holds the buffer es_rel reads (at ebuf) inside [Oc];
    - the pre and the post bound inflate's total_out below 2 ^ 64: the drain compares it with deflate's total_in as
      64-bit words, from the entry's value when deflate made no bytes;
    - inflate's input is empty after the call only when it goes on: on RT_STOP inflate_call returns with the piece
      it was fed possibly not all used (RtMProg's minflate_feed / minflate_drain return its run as it is).
    r7 (          ,           ,           s2): the input total.  The file-mode deflate contract now asks
    [zc_dtin z ds + rlen din < 2 ^ 64] at each call (RtM2ZDefs r9), so the pre gives the entry total and room for the
    piece ([0 <= total_in] and [total_in + rlen p < 2 ^ 64]), and the post bounds the exit total by the entry total
    plus the piece, on every exit.  It is a bound, not an equation: on the Z_FINISH exit the deflate contract does not
    say that deflate used all its input.  The file loop needs only the bound (its total_in is at most the bytes read,
    and a file holds fewer than 2^63 bytes). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.FP ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Ubsan.ZL2W.UU_rt_plan_chainA Ubsan.ZL2W.UU_rt_plan_chain Ubsan.ZL2W.RtM2UDefs Ubsan.ZL2W.RtM2UMemDefs.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageU.rtu_psegs.

Section DStepFile.
Context {St ptr Cl : Type}.
Variable e : rt_eff (@M St) ptr.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable hstk : rt_hcallee -> Z.
Variable rcore : mrun z -> St -> mem -> Z -> Z -> Prop.
Variable rown : mrun z -> list (ptr * Z).
(** M2-file's comparison invariant: the run's file-mode source at [R] in state [s] and memory [m] *)
Variable FCMP : mrun z -> St -> mem -> Z -> Prop.
(** the blocks [FCMP] reads (streaming-file mode: ebuf), owned by the caller and written by inflate_call *)
Variable Oc : list (ptr * Z).

(** [FCMP] reads the run only through its comparison source, and memory only inside [Oc] *)
Definition fcmp_stable : Prop :=
  forall (r r' : mrun z) (s s' : St) (m m' : mem) (R : Z),
  FCMP r s m R -> m_es z r' = m_es z r -> keeps psegs (fp_of addr Oc) m m' -> FCMP r' s' m' R.

(** [FCMP] holds the run's comparison buffer (es_rel's bytes at ebuf) inside [Oc] *)
Definition fcmp_home : Prop :=
  forall (r : mrun z) (s : St) (m : mem) (R fd : Z) (eb : ptr) (buf : list Z),
  FCMP r s m R -> m_es z r = MFile fd eb buf -> In (eb, RT_PIECE_MAX) Oc.

Local Notation call := (call_contract psegs env frame).

Definition rt_deflate_step_file_spec : Prop :=
  forall (Ob : list (ptr * Z)) (pl : rt_plan) (fuel : nat) (r : mrun z) (R PL Q : Z) (p : list Z) (fl room : Z)
         (pb : ptr) (kb : Z),
  call (rt_hcallee_pc HDeflateStep) (hstk HDeflateStep) ((Oc ++ Ob) ++ rown r) (mdeflate_step e z pl fuel r p fl room)
    [(R, R + RT_RUN)] [(addr pb, addr pb + kb)] (fun res => (Oc ++ Ob) ++ rown (snd res))
    (fun c s m sp a0 a1 a2 a3 a4 _ _ _ =>
       a0 = wz R /\ a1 = wz Q /\ a2 = wz (rlen p) /\ a3 = wz fl /\ a4 = wz room
       /\ rcore r s m R PL /\ es_rel addr (m_es z r) 0 m R /\ (exists fd eb buf, m_es z r = MFile fd eb buf)
       /\ FCMP r s m R
       /\ plan_cellsU m PL pl /\ plan_ok pl
       /\ bytes_at psegs m Q (zbytes p) /\ Forall (fun x => 0 <= x < 256) p
       /\ In (pb, kb) Ob /\ addr pb <= Q /\ Q + rlen p <= addr pb + kb
       /\ bv_unsigned sp <= R /\ bv_unsigned sp <= PL
       /\ R + RT_RUN <= 2 ^ 64 /\ PL + 432 <= 2 ^ 64 /\ (R + RT_RUN <= PL \/ PL + 432 <= R)
       /\ 0 <= Q /\ Q + rlen p < 2 ^ 64 /\ 0 <= fl <= 5 /\ 0 <= room <= RT_PIECE_MAX /\ rlen p <= RT_PIECE_MAX
       /\ m_iin z r = []
       /\ (exists j : list byte, rw_cells psegs m R [CB 320 j]) /\ client c s sp R RT_RUN
       /\ 0 < room /\ (R mod 8 = 0 /\ iflush_ok pl) /\ 0 <= zc_itout z (m_is z r) < 2 ^ 64
       /\ 0 <= zc_dtin z (m_ds z r) /\ zc_dtin z (m_ds z r) + rlen p < 2 ^ 64
       (* UBSan: the walk's further trap premises (       ), as RtM2UMemDefs' memory-mode contract *)
       /\ (0 < PL /\ PL mod 8 = 0))
    (fun res s' m' a0' =>
       a0' = wz (if fst res then 0 else 1)
       /\ rcore (snd res) s' m' R PL /\ es_rel addr (m_es z (snd res)) 0 m' R /\ FCMP (snd res) s' m' R
       /\ 0 <= zc_dtin z (m_ds z (snd res)) < 2 ^ 64 /\ (fst res = true -> m_iin z (snd res) = [])
       /\ (exists j : list byte, rw_cells psegs m' R [CB 320 j])
       /\ 0 <= zc_itout z (m_is z (snd res)) < 2 ^ 64
       /\ zc_dtin z (m_ds z (snd res)) <= zc_dtin z (m_ds z r) + rlen p).

End DStepFile.
