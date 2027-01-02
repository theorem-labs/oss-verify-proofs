(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2W/RtM2IcWDefsJB.v from ZL2W/RtM2IcWDefsJ.v, stage md5                                  *)
(** * ZL2W.RtM2IcWDefsJB — RtM2IcWB's whole-file inflate-call contract (ic_whole_spec_genA / ic_whole_specA) at J
      (g-residue,           ; R1 option 2; my statement layer).  NEW.  STATEMENTS ONLY.  Word for word, with
      GzCallJB.call_contractJ.  The statement lives here so that the proof file RtM2IcWB (              's half of the
      rename) and its consumers read one J text. *)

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
  Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs Core.ZL2W.RtM2Run AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2MemDefsB
  AsanUbsan.ZL2W.RtM2CoreB AsanUbsan.ZL2W.GzCallJB.
Import ListNotations.
Open Scope Z_scope.
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section IcWJ.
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

Definition ic_whole_spec_genJ (IKP : nat -> Prop) : Prop :=
  forall (Ob : list (ptr * Z)) (pl : rt_plan) (fuel : nat) (r : mrun z) (R PL PE MV : Z) (exp : list Z),
  call_contractJ step nexit silent MR RT env frame gl rtb_inflate_call_entry icstk (Ob ++ rown r)
    (minflate_call e z pl fuel r)
    [(R, R + RT_RUN); (MV, MV + 4)] ((R + 8, R + 120) :: fp_of addr (Ob ++ dsown (m_ds z r) ++ [(m_cbuf z r, RT_PIECE_MAX)]))
    (fun res => Ob ++ rown (snd res))
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       a0 = wz R /\ a1 = wz MV
       /\ rcore r s m R PL /\ es_relA addr (m_es z r) PE m R /\ es_whole (m_es z r) exp
       /\ plan_cellsA m PL pl /\ plan_ok pl
       /\ bytes_at psegs m PE (zbytes exp) /\ Forall (fun x => 0 <= x < 256) exp /\ client c s sp PE (rlen exp)
       /\ ((PE + rlen exp <= MV \/ MV + 4 <= PE) /\ (PE + rlen exp <= R \/ R + RT_RUN <= PE))
       /\ m_end z r = false /\ IKP (m_ik z r) /\ zc_itout z (m_is z r) = es_off (m_es z r)
       /\ (exists j : list byte, rw_cells psegs m R [CB 320 j]) /\ (exists xmv : word, rw_cells psegs m MV [C4 xmv])
       /\ client c s sp R RT_RUN /\ client c s sp MV 4
       /\ bv_unsigned sp <= MV /\ (0 <= R /\ MV + 4 <= 2 ^ 64 /\ (MV + 4 <= R \/ R + RT_RUN <= MV)) /\ R + RT_RUN <= 2 ^ 64
       /\ (0 <= PL /\ (MV + 4 <= PL \/ PL + 432 <= MV)) /\ PL + 432 <= 2 ^ 64 /\ (R + RT_RUN <= PL \/ PL + 432 <= R)
       /\ (R mod 8 = 0 /\ iflush_ok pl)
       /\ rsha m R PL /\ client c s sp PL 432 /\ zshR psegs m MV 1 /\ acc psegs m PE (rlen exp)
       (* B carry (           round fzb5,        11-10;                 ): the B IcW spec trap premises (       
          RtM2IcWB ic_whole_spec_genA l.312), word for word and in the same (last) position *)
       /\ (0 < PL /\ PL mod 8 = 0 /\ MV mod 4 = 0 /\ 0 < PE))
    (fun res s' m' a0' =>
       a0' = wz 0 /\ fst (fst res) = true
       /\ rcore (snd res) s' m' R PL /\ es_relA addr (m_es z (snd res)) PE m' R /\ es_whole (m_es z (snd res)) exp
       /\ zc_itout z (m_is z (snd res)) = es_off (m_es z (snd res))
       /\ rw_cells psegs m' MV [C4 (wz (Z.b2z (snd (fst res))))]
       /\ (exists j : list byte, rw_cells psegs m' R [CB 320 j])
       /\ m_ds z (snd res) = m_ds z r /\ m_din z (snd res) = m_din z r
       /\ m_cbuf z (snd res) = m_cbuf z r /\ m_obuf z (snd res) = m_obuf z r
       /\ m_ik z (snd res) = S (m_ik z r) /\ (m_iin z r = [] -> m_iin z (snd res) = [])).

Definition ic_whole_specJ : Prop := ic_whole_spec_genJ (fun _ => True).

End IcWJ.
