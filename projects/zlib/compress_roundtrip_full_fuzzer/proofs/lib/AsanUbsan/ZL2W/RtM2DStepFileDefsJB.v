(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2W/RtM2DStepFileDefsJB.v from ZL2W/RtM2DStepFileDefsJ.v, stage md5                                  *)
(** * ZL2W.RtM2DStepFileDefsJB — RtM2DStepFileDefsB's deflate_step (file mode) contract at J (g-residue,           ;
      R1 option 2; my statement layer).  NEW.  STATEMENTS ONLY.  Word for word, with GzCallJB.call_contractJ. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.FP ubsan_halts.Lib.Frame ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2MemDefsB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtM2DStepFileDefsB
  AsanUbsan.ZL2W.GzCallJB.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

Section DStepFileJ.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : RT_iface.rt_sig.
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
Variable gl : RT_iface.rts RT -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.

Local Notation call := (call_contractJ step nexit silent MR RT env frame gl).

Definition rta_deflate_step_file_specJ : Prop :=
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
       /\ zshR psegs m (bv_unsigned sp - 112) 1
       /\ 0 <= zc_dtin z (m_ds z r) /\ zc_dtin z (m_ds z r) + rlen p < 2 ^ 64
       (* B carry (           round fzb5,        11-10;                 ): RtM2DStepFileDefsB r2 trap premises, word
          for word and in the same (last) position *)
       /\ (0 < PL /\ PL mod 8 = 0))
    (fun res s' m' a0' =>
       a0' = wz (if fst res then 0 else 1)
       /\ rcore (snd res) s' m' R PL /\ es_relA addr (m_es z (snd res)) 0 m' R /\ FCMP (snd res) s' m' R
       /\ 0 <= zc_dtin z (m_ds z (snd res)) < 2 ^ 64 /\ (fst res = true -> m_iin z (snd res) = [])
       /\ (exists j : list byte, rw_cells psegs m' R [CB 320 j])
       /\ 0 <= zc_itout z (m_is z (snd res)) < 2 ^ 64
       /\ zc_dtin z (m_ds z (snd res)) <= zc_dtin z (m_ds z r) + rlen p).

End DStepFileJ.
