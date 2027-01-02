(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2W/RtM2ICGenDefsB.v from ZL2W/RtM2ICGenDefsA.v, stage md5                                  *)
(** * ZL2W.RtM2ICGenDefsB — DRAFT r1 (g-residue,           ;       's ASan composition), for           's freeze.
      RtM2ICGenDefs r1's generic inflate_call contract on the round-trip ASan image (RtImageB, inflate_call at
             ).

    What changes from RtM2ICGenDefs, and nothing else:
    - [psegs := RtImageB.rtb_psegs]; the core is RtM2CoreB's [rcore_cA]; the plan's cells are RtM2MemDefsB's
      [plan_cellsA];
    - the pre adds the run's and the plan's shadow ([rsha]), the plan as client memory, the moved flag's zero
      shadow, and the client ranges [CF] as addressable (whole-file mode's memcmp interceptor reads them);
    - r1: the post restates no shadow (RtM2ShB r1's law_sha_frame keeps every client byte's shadow);
    - r3 (           YES       ): the run and the plan may lie below the moved flag (on the fake-stack arm the
      entry's frame is a fake frame below lo): [MV + 4 <= R / PL] become [0 <= R / PL] and apartness from the flag,
      and each client range [CF] is apart from the flag and from the run. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.FP.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs Core.ZL2W.RtM2Run AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2MemDefsB
  AsanUbsan.ZL2W.RtM2CoreB.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section ICGenA.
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

Local Notation rcore := (rcore_cA z addr dsr isr).
Local Notation rown := (rown_c z dsown isown).

Definition ic_gen_specA (CMP : mrun z -> St -> mem -> Z -> Prop) (CF : list (Z * Z)) (CO : list (ptr * Z)) : Prop :=
  forall (Ok : list (ptr * Z)) (pl : rt_plan) (fuel : nat) (r : mrun z) (R PL MV : Z),
  call_contract psegs env frame rtb_inflate_call_entry icstk ((CO ++ Ok) ++ rown r) (minflate_call e z pl fuel r)
    ([(R, R + RT_RUN); (MV, MV + 4)])
    ((R + 8, R + 120) :: fp_of addr (Ok ++ dsown (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)]))
    (fun res => (CO ++ Ok) ++ rown (snd res))
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       a0 = wz R /\ a1 = wz MV
       /\ rcore r s m R PL /\ CMP r s m R
       /\ plan_cellsA m PL pl /\ plan_ok pl /\ iflush_ok pl
       /\ Forall (fun iv => client c s sp (fst iv) (snd iv - fst iv)) CF
       /\ Forall (fun iv => (snd iv <= MV \/ MV + 4 <= fst iv) /\ (snd iv <= R \/ R + RT_RUN <= fst iv)) CF
       /\ m_end z r = false
       /\ (exists j : list byte, rw_cells psegs m R [CB 320 j]) /\ (exists xmv : word, rw_cells psegs m MV [C4 xmv])
       /\ client c s sp R RT_RUN /\ client c s sp MV 4
       /\ bv_unsigned sp <= MV /\ (0 <= R /\ MV + 4 <= 2 ^ 64 /\ (MV + 4 <= R \/ R + RT_RUN <= MV)) /\ R + RT_RUN <= 2 ^ 64
       /\ (0 <= PL /\ (MV + 4 <= PL \/ PL + 432 <= MV)) /\ PL + 432 <= 2 ^ 64 /\ (R + RT_RUN <= PL \/ PL + 432 <= R) /\ R mod 8 = 0
       /\ rsha m R PL /\ client c s sp PL 432 /\ zshR psegs m MV 1
       /\ Forall (fun iv => acc psegs m (fst iv) (snd iv - fst iv)) CF
       (* r2 (                  11-10,               ): UBSan: the both-image walk's trap premises, RtM2UICGenDefs
          l.68 word for word, as the last conjunct (PL mod 8 = 0 is also in rsha; 0 < PL and MV mod 4 = 0 are new) *)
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

End ICGenA.
