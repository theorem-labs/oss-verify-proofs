(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM2UICGenDefs — UBSan twin of           's RtM2ICGenDefs r1 (       ,           ): inflate_call's contract generic over the comparison source (          ,           ;   
             s2,        s1).  NEW, statement only (DRAFT r1).

    inflate_call(r, &moved) is the same code in both modes up to expect: whole-file mode compares inflate's bytes
    with the data at exp + exp_off (memcmp); streaming-file mode first reads the second descriptor into ebuf, then
    compares (g-residue's M2-file).  So the contract is stated over the mode's comparison invariant:
    - [CMP r s m]: the run's comparison source at [R] (whole-file: es_rel at MWhole over the data at PE, the data's
      bytes, total_out = the offset compared; streaming-file: es_rel at MFile and g-residue's fcmp);
    - [CF]: the client ranges it reads, given to the call as client memory (whole-file: the data; file: none);
    - [CO]: the owned blocks it may write (whole-file: none; streaming-file: ebuf, refilled by read).  The rest of
      the caller's blocks [Ok], the deflate stream's, cbuf and the deflate stream's public cells are kept.
    It returns 0 (go on) or 1 (RT_STOP: the comparison's read failed, streaming-file mode only), with go = true
    exactly when it returns 0.  The streaming-file instance is g-residue's; RtM2DStepF (the file-mode deflate_step)
    takes it as a hypothesis.
    r1 (for RtM2DStepF): [CMP] takes the run's address [R]; the owned list is [(CO ++ Ok) ++ rown r] (the blocks
    inflate_call may write first, as the file loop holds ebuf before its read buffer); the post gives inflate's
    total_out below 2 ^ 64 (deflate_step's drain compares it with deflate's total_in as 64-bit words). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Ubsan.ZL2W.UU_rt_plan_chainA Ubsan.ZL2W.UU_rt_plan_chain Ubsan.ZL2W.RtM2UDefs Ubsan.ZL2W.RtM2UMemDefs
  Ubsan.ZL2W.RtM2URun.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageU.rtu_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section ICGen.
Context {St ptr Cl : Type}.
Variable e : rt_eff (@M St) ptr.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable dsr : zDS z -> mem -> Z -> Prop.
Variable isr : zIS z -> mem -> Z -> Prop.
Variable dsown : zDS z -> list (ptr * Z).
Variable isown : zIS z -> list (ptr * Z).
Variable icstk : Z.

Local Notation rcore := (rcore_c z addr dsr isr).
Local Notation rown := (rown_c z dsown isown).

(** inflate_call at the comparison invariant [CMP] (reading the client ranges [CF], writing the owned blocks [CO]) *)
Definition ic_gen_spec (CMP : mrun z -> St -> mem -> Z -> Prop) (CF : list (Z * Z)) (CO : list (ptr * Z)) : Prop :=
  forall (Ok : list (ptr * Z)) (pl : rt_plan) (fuel : nat) (r : mrun z) (R PL MV : Z),
  call_contract psegs env frame rtu_inflate_call_entry icstk ((CO ++ Ok) ++ rown r) (minflate_call e z pl fuel r)
    ([(R, R + RT_RUN); (MV, MV + 4)])
    ((R + 8, R + 120) :: fp_of addr (Ok ++ dsown (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)]))
    (fun res => (CO ++ Ok) ++ rown (snd res))
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       a0 = wz R /\ a1 = wz MV
       /\ rcore r s m R PL /\ CMP r s m R
       /\ plan_cellsU m PL pl /\ plan_ok pl /\ iflush_ok pl
       /\ Forall (fun iv => client c s sp (fst iv) (snd iv - fst iv)) CF
       /\ Forall (fun iv => snd iv <= MV \/ R + RT_RUN <= fst iv) CF
       /\ m_end z r = false
       /\ (exists j : list byte, rw_cells psegs m R [CB 320 j]) /\ (exists xmv : word, rw_cells psegs m MV [C4 xmv])
       /\ client c s sp R RT_RUN /\ client c s sp MV 4
       /\ bv_unsigned sp <= MV /\ MV + 4 <= R /\ R + RT_RUN <= 2 ^ 64
       /\ MV + 4 <= PL /\ PL + 432 <= 2 ^ 64 /\ (R + RT_RUN <= PL \/ PL + 432 <= R) /\ R mod 8 = 0
       (* UBSan: the walk's trap premises (       ), as RtM2UIcW's pre *)
       /\ (0 < PL /\ PL mod 8 = 0 /\ MV mod 4 = 0))
    (fun res s' m' a0' =>
       a0' = wz (if fst (fst res) then 0 else 1)
       /\ rcore (snd res) s' m' R PL /\ CMP (snd res) s' m' R
       /\ rw_cells psegs m' MV [C4 (wz (Z.b2z (snd (fst res))))]
       /\ (exists j : list byte, rw_cells psegs m' R [CB 320 j])
       /\ m_ds z (snd res) = m_ds z r /\ m_din z (snd res) = m_din z r
       /\ m_cbuf z (snd res) = m_cbuf z r /\ m_obuf z (snd res) = m_obuf z r
       /\ m_ik z (snd res) = S (m_ik z r) /\ (m_iin z r = [] -> m_iin z (snd res) = [])
       /\ 0 <= zc_itout z (m_is z (snd res)) < 2 ^ 64).

End ICGen.
