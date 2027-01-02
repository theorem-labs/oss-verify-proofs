(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2W/RtM2DStepFileDefsB.v from ZL2W/RtM2DStepFileDefsA.v, stage md5                                  *)
(** * ZL2W.RtM2DStepFileDefsB — DRAFT r3 (g-residue,           ;       's ASan composition), for           's
      freeze.  RtM2DStepFileDefs r6 (        ) on the round-trip ASan image (RtImageB, deflate_step at        ).
    r3 (           YES       ): [bv_unsigned sp <= R / PL] become [0 <= R / PL] (the fake-stack arm's frame lies
    below lo; the composition takes GzEnvLaws.law_client_stack).

    What changes from r6, and nothing else:
    - [psegs := RtImageB.rtb_psegs]; [es_relA] and [plan_cellsA] (RtM2MemDefsB); the entry is this image's;
    - the pre adds the run's and the plan's shadow ([rsha]) and the plan as client memory;
    - r1: the post restates no shadow (RtM2ShB r1's law_sha_frame keeps every client byte's shadow).
    [fcmp_stable] / [fcmp_home] are r6's (image-free) and reused.
    r4 (asan r6, g-residue       ):           's r7 (        ) mirrored: the pre's input total
    [0 <= zc_dtin /\ zc_dtin + rlen p < 2 ^ 64] (last conjunct), the post's bound
    [zc_dtin (exit) <= zc_dtin (entry) + rlen p] (last conjunct). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.FP ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2MemDefsB.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

Section DStepFileA.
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
Variable FCMP : mrun z -> St -> mem -> Z -> Prop.
Variable Oc : list (ptr * Z).

Local Notation call := (call_contract psegs env frame).

(** r6's [fcmp_stable] on this image (its [keeps] reads the image's segments; [fcmp_home] is image-free) *)
Definition fcmp_stableA : Prop :=
  forall (r r' : mrun z) (s s' : St) (m m' : mem) (R : Z),
  FCMP r s m R -> m_es z r' = m_es z r -> keeps psegs (fp_of addr Oc) m m' -> FCMP r' s' m' R.

Definition rta_deflate_step_file_spec : Prop :=
  forall (Ob : list (ptr * Z)) (pl : rt_plan) (fuel : nat) (r : mrun z) (R PL Q : Z) (p : list Z) (fl room : Z)
         (pb : ptr) (kb : Z),
  call (rta_hcallee_pc HDeflateStep) (hstk HDeflateStep) ((Oc ++ Ob) ++ rown r) (mdeflate_step e z pl fuel r p fl room)
    [(R, R + RT_RUN)] [(addr pb, addr pb + kb)] (fun res => (Oc ++ Ob) ++ rown (snd res))
    (fun c s m sp a0 a1 a2 a3 a4 _ _ _ =>
       a0 = wz R /\ a1 = wz Q /\ a2 = wz (rlen p) /\ a3 = wz fl /\ a4 = wz room
       /\ rcore r s m R PL /\ es_relA addr (m_es z r) 0 m R /\ (exists fd eb buf, m_es z r = MFile fd eb buf)
       /\ FCMP r s m R
       /\ plan_cellsA m PL pl /\ plan_ok pl
       /\ bytes_at psegs m Q (zbytes p) /\ Forall (fun x => 0 <= x < 256) p
       /\ In (pb, kb) Ob /\ addr pb <= Q /\ Q + rlen p <= addr pb + kb
       /\ 0 <= R /\ 0 <= PL
       /\ R + RT_RUN <= 2 ^ 64 /\ PL + 432 <= 2 ^ 64 /\ (R + RT_RUN <= PL \/ PL + 432 <= R)
       /\ 0 <= Q /\ Q + rlen p < 2 ^ 64 /\ 0 <= fl <= 5 /\ 0 <= room <= RT_PIECE_MAX /\ rlen p <= RT_PIECE_MAX
       /\ m_iin z r = []
       /\ (exists j : list byte, rw_cells psegs m R [CB 320 j]) /\ client c s sp R RT_RUN
       /\ 0 < room /\ (R mod 8 = 0 /\ iflush_ok pl) /\ 0 <= zc_itout z (m_is z r) < 2 ^ 64
       /\ rsha m R PL /\ client c s sp PL 432
       (* r5: the granule of deflate_step's *moved slot, below its sp (was LA1's free-stack conjunct) *)
       /\ zshR psegs m (bv_unsigned sp - 112) 1
       (* r6 (          s2):           's RtM2DStepFileDefs r7 (        ) input total, mirrored *)
       /\ 0 <= zc_dtin z (m_ds z r) /\ zc_dtin z (m_ds z r) + rlen p < 2 ^ 64
       (* B r2 (                  11-10;                 ): UBSan: the both-image walk trap premises, RtM2UDStepFileDefs
          l.110 word for word, as the last conjunct (as RtM2MemDefsB r2 for the memory-mode spec) *)
       /\ (0 < PL /\ PL mod 8 = 0))
    (fun res s' m' a0' =>
       a0' = wz (if fst res then 0 else 1)
       /\ rcore (snd res) s' m' R PL /\ es_relA addr (m_es z (snd res)) 0 m' R /\ FCMP (snd res) s' m' R
       /\ 0 <= zc_dtin z (m_ds z (snd res)) < 2 ^ 64 /\ (fst res = true -> m_iin z (snd res) = [])
       /\ (exists j : list byte, rw_cells psegs m' R [CB 320 j])
       /\ 0 <= zc_itout z (m_is z (snd res)) < 2 ^ 64
       (* r6: r7's post bound, mirrored *)
       /\ zc_dtin z (m_ds z (snd res)) <= zc_dtin z (m_ds z r) + rlen p).

End DStepFileA.
