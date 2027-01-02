(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM2ICGenDefsJ — RtM2ICGenDefsA's generic inflate-call contract at J (g-residue,           ; R1 option 2;
      my statement layer).  NEW.  STATEMENTS ONLY.  Word for word, with GzCallJ.call_contractJ. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.FP ubsan_halts.Lib.Frame ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5D.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.ZL2W.RtImageA Asan.ZL2W.RtKitA
  Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs Core.ZL2W.RtM2Run AsanOnly.ZL2W.RtM2ShA AsanOnly.ZL2W.RtM2MemDefsA
  AsanOnly.ZL2W.RtM2CoreA AsanOnly.ZL2W.RtM2ICGenDefsA AsanOnly.ZL2W.GzCallJ.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageA.rta_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section ICGenJ.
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
Variable dsr : zDS z -> mem -> Z -> Prop.
Variable isr : zIS z -> mem -> Z -> Prop.
Variable dsown : zDS z -> list (ptr * Z).
Variable isown : zIS z -> list (ptr * Z).
Variable icstk : Z.
Variable gl : RT_iface.rts RT -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.

Local Notation rcore := (rcore_cA z addr dsr isr).
Local Notation rown := (rown_c z dsown isown).

Definition ic_gen_specJ (CMP : mrun z -> St -> mem -> Z -> Prop) (CF : list (Z * Z)) (CO : list (ptr * Z)) : Prop :=
  forall (Ok : list (ptr * Z)) (pl : rt_plan) (fuel : nat) (r : mrun z) (R PL MV : Z),
  call_contractJ step nexit silent MR RT env frame gl rta_inflate_call_entry icstk ((CO ++ Ok) ++ rown r)
    (minflate_call e z pl fuel r)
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
       /\ Forall (fun iv => acc psegs m (fst iv) (snd iv - fst iv)) CF)
    (fun res s' m' a0' =>
       a0' = wz (if fst (fst res) then 0 else 1)
       /\ rcore (snd res) s' m' R PL /\ CMP (snd res) s' m' R
       /\ rw_cells psegs m' MV [C4 (wz (Z.b2z (snd (fst res))))]
       /\ (exists j : list byte, rw_cells psegs m' R [CB 320 j])
       /\ m_ds z (snd res) = m_ds z r /\ m_din z (snd res) = m_din z r
       /\ m_cbuf z (snd res) = m_cbuf z r /\ m_obuf z (snd res) = m_obuf z r
       /\ m_ik z (snd res) = S (m_ik z r) /\ (m_iin z r = [] -> m_iin z (snd res) = [])
       /\ 0 <= zc_itout z (m_is z (snd res)) < 2 ^ 64).

End ICGenJ.
