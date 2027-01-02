(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2W/RtM2MemDefsJB.v from ZL2W/RtM2MemDefsJ.v, stage md5                                  *)
(** * ZL2W.RtM2MemDefsJB — the four harness-function contracts of RtM2MemDefsB at J (g-residue,           ; R1 option
      2,             ; my statement layer for the JM re-instantiation,       's        split).  NEW.  STATEMENTS ONLY.

    Each spec is RtM2MemDefsB's word for word, with       's GzCallJB.call_contractJ (the walk-level judgment JM,
    W5D/ImplJA) in place of Gz/GzContracts' call_contract: the call's ghost [Σ] linked at the pre by [gl], and the
    ghost link at the end ghost [Σ'] in the post (gz_postJ).  The J instance ([step], [nexit], [silent], [MR], [RT])
    and the ghost link [gl] are parameters; at AX the link is RtEnvBX's envAXS at Σ (asan r13). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Step ubsan_halts.Lib.Arr
  ubsan_halts.Lib.FP ubsan_halts.Lib.Frame ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts Core.Gz.GzEnvLaws.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop Core.ZL2.RtMProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5E.ImplJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.RtImageB Asan.ZL2W.RtKitA
  Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs AsanUbsan.ZL2W.RtM2ShB AsanUbsan.ZL2W.RtM2MemDefsB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.ZL2W.GzCallJB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_rt_settings_decode
  Core.ZL2W.U_rt_plan_chain.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

Section MemJ.
(** the J instance and the runtime record *)
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Context {St ptr Cl : Type}.
(** RtM2MemDefsB's own parameters *)
Variable e : rt_eff (@M St) ptr.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Variable hstk : rt_hcallee -> Z.
Variable rcore : mrun z -> St -> mem -> Z -> Z -> Prop.
Variable rown : mrun z -> list (ptr * Z).
(** the ghost link (GzCallJB) *)
Variable gl : rts RT -> Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.

Local Notation call := (call_contractJ step nexit silent MR RT env frame gl).

Definition rta_run_init_specJ : Prop :=
  forall (O : list (ptr * Z)) (pl : rt_plan) (R PL : Z),
  call (rta_hcallee_pc HRunInit) (hstk HRunInit) O (mrun_init e z pl) [(R, R + RT_RUN)] [] (fun r => O ++ rown r)
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       a0 = wz R /\ a1 = wz PL
       /\ (exists j : list byte, rw_cells psegs m R [CB 320 j]) /\ plan_cellsA m PL pl /\ plan_ok pl
       /\ 0 <= R /\ 0 <= PL /\ R + RT_RUN <= 2 ^ 64 /\ PL + 432 <= 2 ^ 64
       /\ (R + RT_RUN <= PL \/ PL + 432 <= R) /\ client c s sp R RT_RUN /\ R mod 8 = 0
       /\ rsha m R PL /\ client c s sp PL 432)
    (fun r s' m' _ => rcore r s' m' R PL /\ es_relA addr (m_es z r) 0 m' R /\ m_es z r = MWhole [] 0
                      /\ zc_itout z (m_is z r) = 0 /\ zc_dtin z (m_ds z r) = 0 /\ m_iin z r = []
                      /\ (exists j : list byte, rw_cells psegs m' R [CB 320 j])).

Definition rta_deflate_step_specJ : Prop :=
  forall (Ob : list (ptr * Z)) (pl : rt_plan) (fuel : nat) (r : mrun z) (R PL PE Q : Z) (exp p : list Z) (fl room : Z),
  call (rta_hcallee_pc HDeflateStep) (hstk HDeflateStep) (Ob ++ rown r) (mdeflate_step e z pl fuel r p fl room)
    [(R, R + RT_RUN)] [] (fun res => Ob ++ rown (snd res))
    (fun c s m sp a0 a1 a2 a3 a4 _ _ _ =>
       a0 = wz R /\ a1 = wz Q /\ a2 = wz (rlen p) /\ a3 = wz fl /\ a4 = wz room
       /\ rcore r s m R PL /\ es_relA addr (m_es z r) PE m R /\ es_whole (m_es z r) exp
       /\ plan_cellsA m PL pl /\ plan_ok pl
       /\ bytes_at psegs m PE (zbytes exp) /\ Forall (fun x => 0 <= x < 256) exp /\ client c s sp PE (rlen exp)
       /\ bytes_at psegs m Q (zbytes p) /\ Forall (fun x => 0 <= x < 256) p /\ PE <= Q /\ Q + rlen p <= PE + rlen exp
       /\ (0 <= R /\ (PE + rlen exp <= R \/ R + RT_RUN <= PE)) /\ 0 <= PL
       /\ PE + rlen exp <= bv_unsigned sp - hstk HDeflateStep
       /\ R + RT_RUN <= 2 ^ 64 /\ PL + 432 <= 2 ^ 64 /\ (R + RT_RUN <= PL \/ PL + 432 <= R)
       /\ 0 <= Q /\ Q + rlen p < 2 ^ 64 /\ 0 <= fl <= 5 /\ 0 <= room <= RT_PIECE_MAX /\ rlen p <= RT_PIECE_MAX
       /\ zc_itout z (m_is z r) = es_off (m_es z r) /\ 0 <= zc_dtin z (m_ds z r) <= Q - PE /\ m_iin z r = []
       /\ (exists j : list byte, rw_cells psegs m R [CB 320 j]) /\ client c s sp R RT_RUN
       /\ 0 < room
       /\ (R mod 8 = 0 /\ iflush_ok pl)
       /\ rsha m R PL /\ client c s sp PL 432 /\ acc psegs m PE (rlen exp)
       /\ zshR psegs m (bv_unsigned sp - 112) 1
       (* r3 (                  11-10,               ): RtM2MemDefsB r2's UBSan trap premises, word for word and in
          the same position, so that the J form stays RtM2MemDefsB's word for word *)
       /\ (0 < PL /\ PL mod 8 = 0 /\ 0 < PE))
    (fun res s' m' _ =>
       rcore (snd res) s' m' R PL /\ es_relA addr (m_es z (snd res)) PE m' R /\ es_whole (m_es z (snd res)) exp
       /\ zc_itout z (m_is z (snd res)) = es_off (m_es z (snd res))
       /\ 0 <= zc_dtin z (m_ds z (snd res)) <= Q + rlen p - PE /\ m_iin z (snd res) = []
       /\ (exists j : list byte, rw_cells psegs m' R [CB 320 j])).

Definition rta_stream_done_specJ : Prop :=
  forall (Ob : list (ptr * Z)) (r : mrun z) (R PL total : Z),
  call (rta_hcallee_pc HStreamDone) (hstk HStreamDone) (Ob ++ rown r) (mstream_done e z r total) [] (fp_of addr Ob)
    (fun _ => Ob ++ rown r)
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       a0 = wz R /\ a1 = wz total /\ rcore r s m R PL /\ 0 <= R /\ 0 <= total < 2 ^ 64
       /\ R + RT_RUN <= 2 ^ 64 /\ sha_run m R 40 /\ client c s sp R RT_RUN)
    (fun _ s' m' _ => rcore r s' m' R PL).

Definition rta_run_end_specJ : Prop :=
  forall (Ob : list (ptr * Z)) (r : mrun z) (R PL : Z) (fin : bool),
  call (rta_hcallee_pc HRunEnd) (hstk HRunEnd) (Ob ++ rown r) (mrun_end e z r fin) [(R, R + RT_ES)] []
    (fun _ => Ob)
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       a0 = wz R /\ a1 = wz (Z.b2z fin) /\ rcore r s m R PL /\ 0 <= R /\ R + RT_RUN <= 2 ^ 64
       /\ (exists j : list byte, rw_cells psegs m R [CB 320 j])
       /\ (client c s sp R RT_RUN /\ R mod 8 = 0) /\ sha_run m R 40)
    (fun _ _ m' _ => exists j : list byte, rw_cells psegs m' R [CB 320 j]).

End MemJ.
