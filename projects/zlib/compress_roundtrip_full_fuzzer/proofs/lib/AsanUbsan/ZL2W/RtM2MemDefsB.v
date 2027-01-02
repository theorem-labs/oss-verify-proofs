(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): ZL2W/RtM2MemDefsB.v from ZL2W/RtM2MemDefsA.v, stage md5                                  *)
(** * ZL2W.RtM2MemDefsB — DRAFT r3 (g-residue,           ;       's ASan composition), for           's freeze.
      RtM2MemDefs' run relation and the four harness-function contracts on the round-trip ASan image (RtImageB).
    - r3 (           YES       ): no pre puts the run or the plan above sp (on the fake-stack arm the entry's frame
      is a fake frame below lo): [bv_unsigned sp <= R / PL] become [0 <= R / PL]; the composition takes
      GzEnvLaws.law_client_stack instead; deflate_step's pre states the data apart from the run (sp <= R gave it);
      run_end's pre gives the whole run as client memory (RT_RUN, was RT_ES: with the run below lo, sp <= R no
      longer keeps the run's last 56 bytes off the free stack).

    What changes from RtM2MemDefs, and nothing else:
    - [psegs := RtImageB.rtb_psegs] (so [es_rel] and [rcore_xport] are restated: [es_relA], [rcore_xportA]);
      the entries are this image's (RtImageB's rta_*_entry);
    - each pre adds the run's and the plan's shadow ([RtM2ShB.rsha]) and the plan as client memory (so a call keeps
      the plan's shadow by law_sha_frame); deflate_step's pre adds the data as addressable ([acc]: inflate_call's
      memcmp interceptor reads it);
    - r1: no post restates the run's shadow (RtM2ShB r1's law_sha_frame keeps every client byte's shadow).
    The image-free definitions (rt_hcallee, RT_RUN, RT_ES, apart_iv, step_ok, dset_ok, iset_ok, set_ok, plan_ok,
    iflush_ok, es_whole, es_off) are RtM2MemDefs' own. *)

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
  Core.ZL2W.RtM2Defs Core.ZL2W.RtM2MemDefs AsanUbsan.ZL2W.RtM2ShB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.U_rt_settings_decode
  Core.ZL2W.U_rt_plan_chain.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageB.rtb_psegs.

Definition rta_hcallee_pc (h : rt_hcallee) : Z :=
  match h with
  | HRunInit => rtb_run_init_entry
  | HDeflateStep => rtb_deflate_step_entry
  | HStreamDone => rtb_stream_done_entry
  | HRunEnd => rtb_run_end_entry
  end.

(** a plan's 432 bytes from [SP]: U_rt_plan_chain.plan_cells on this image (settings_cells / step_cells are
    image-free) *)
Definition plan_cellsA (m : mem) (SP : Z) (pl : rt_plan) : Prop :=
  rw_cells psegs m SP (U_rt_settings_decode.settings_cells (p_set pl))
  /\ rw_cells psegs m (SP + 28) [C4 (wz (Z.b2z (p_file pl))); C4 (wz (Z.b2z (p_finlast pl)));
                                 C4 (wz (Z.of_nat (p_nd pl)))]
  /\ rw_cells psegs m (SP + 40) [C4 (wz (Z.of_nat (p_ni pl)))]
  /\ (forall k, (0 <= k < 8)%nat ->
        rw_cells psegs m (SP + 48 + 24 * Z.of_nat k) (U_rt_plan_chain.step_cells (nth k (p_d pl) U_rt_plan_chain.dflt_step)))
  /\ (forall k, (0 <= k < 8)%nat ->
        rw_cells psegs m (SP + 240 + 24 * Z.of_nat k) (U_rt_plan_chain.step_cells (nth k (p_i pl) U_rt_plan_chain.dflt_step))).

Section MemA.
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
(* r4 (mirrors           's      RtM2MemDefs         ,          ): no output-total budget; the totals are mod 2^64 *)

Local Notation call := (call_contract psegs env frame).

Definition es_relA (es : @msrc ptr) (PE : Z) (m : mem) (R : Z) : Prop :=
  match es with
  | MWhole exp off =>
      rw_cells psegs m (R + 264) [C8 (wz PE); C8 (wz (rlen exp)); C8 (wz off); C4 (wz (-1))]
      /\ rw_cells psegs m (R + 296) [C8 (wz 0); C8 (wz 0); C8 (wz 0)]
      /\ 0 <= off <= rlen exp /\ 0 <= PE /\ PE + rlen exp < 2 ^ 64
  | MFile fd eb buf =>
      exists H : Z,
      rw_cells psegs m (R + 264) [C8 (wz 0); C8 (wz 0); C8 (wz 0); C4 (wz fd)]
      /\ rw_cells psegs m (R + 296) [C8 (wz (addr eb)); C8 (wz H); C8 (wz (H - rlen buf))]
      /\ bytes_at psegs m (addr eb + H - rlen buf) (zbytes buf)
      (* r7 (the fd cure mirrored): a descriptor open returned, so at least 3 *)
      /\ rlen buf <= H <= RT_PIECE_MAX /\ 3 <= fd < 2 ^ 31
  end.

Definition rcore_xportA : Prop :=
  forall r s m m' R PL W,
  rcore r s m R PL -> munch W m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  apart_iv W ((R, R + RT_ES) :: fp_of addr (rown r)) ->
  rcore r s m' R PL.

Definition rta_run_init_spec : Prop :=
  forall (O : list (ptr * Z)) (pl : rt_plan) (R PL : Z),
  call (rta_hcallee_pc HRunInit) (hstk HRunInit) O (mrun_init e z pl) [(R, R + RT_RUN)] [] (fun r => O ++ rown r)
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       a0 = wz R /\ a1 = wz PL
       /\ (exists j : list byte, rw_cells psegs m R [CB 320 j]) /\ plan_cellsA m PL pl /\ plan_ok pl
       /\ 0 <= R /\ 0 <= PL /\ R + RT_RUN <= 2 ^ 64 /\ PL + 432 <= 2 ^ 64
       /\ (R + RT_RUN <= PL \/ PL + 432 <= R) /\ client c s sp R RT_RUN /\ R mod 8 = 0
       /\ rsha m R PL /\ client c s sp PL 432)
    (fun r s' m' _ => rcore r s' m' R PL /\ es_relA (m_es z r) 0 m' R /\ m_es z r = MWhole [] 0
                      /\ zc_itout z (m_is z r) = 0 /\ zc_dtin z (m_ds z r) = 0 /\ m_iin z r = []
                      /\ (exists j : list byte, rw_cells psegs m' R [CB 320 j])).

Definition rta_deflate_step_spec : Prop :=
  forall (Ob : list (ptr * Z)) (pl : rt_plan) (fuel : nat) (r : mrun z) (R PL PE Q : Z) (exp p : list Z) (fl room : Z),
  call (rta_hcallee_pc HDeflateStep) (hstk HDeflateStep) (Ob ++ rown r) (mdeflate_step e z pl fuel r p fl room)
    [(R, R + RT_RUN)] [] (fun res => Ob ++ rown (snd res))
    (fun c s m sp a0 a1 a2 a3 a4 _ _ _ =>
       a0 = wz R /\ a1 = wz Q /\ a2 = wz (rlen p) /\ a3 = wz fl /\ a4 = wz room
       /\ rcore r s m R PL /\ es_relA (m_es z r) PE m R /\ es_whole (m_es z r) exp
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
       (* r5: the granule of deflate_step's *moved slot, below its sp (was LA1's free-stack conjunct) *)
       /\ zshR psegs m (bv_unsigned sp - 112) 1
       (* r2 (                  11-10,               ): UBSan: the walk's further trap premises, RtM2UMemDefs
          deflate_step word for word, as the last conjunct (PL mod 8 = 0 is also in rsha; 0 < PL and 0 < PE are
          new).  run_init / stream_done / run_end need none: rsha / sha_run carry U's R / PL alignment *)
       /\ (0 < PL /\ PL mod 8 = 0 /\ 0 < PE))
    (fun res s' m' _ =>
       rcore (snd res) s' m' R PL /\ es_relA (m_es z (snd res)) PE m' R /\ es_whole (m_es z (snd res)) exp
       /\ zc_itout z (m_is z (snd res)) = es_off (m_es z (snd res))
       /\ 0 <= zc_dtin z (m_ds z (snd res)) <= Q + rlen p - PE /\ m_iin z (snd res) = []
       /\ (exists j : list byte, rw_cells psegs m' R [CB 320 j])).

(** stream_done reads the core only; its walk reads the run through ASan's checks, so the pre adds the shadow *)
Definition rta_stream_done_spec : Prop :=
  forall (Ob : list (ptr * Z)) (r : mrun z) (R PL total : Z),
  (* r7 (          's RtM2MemDefs (R)         , mirrored): stream_done keeps the harness's other owned blocks *)
  call (rta_hcallee_pc HStreamDone) (hstk HStreamDone) (Ob ++ rown r) (mstream_done e z r total) [] (fp_of addr Ob)
    (fun _ => Ob ++ rown r)
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       a0 = wz R /\ a1 = wz total /\ rcore r s m R PL /\ 0 <= R /\ 0 <= total < 2 ^ 64
       /\ R + RT_RUN <= 2 ^ 64 /\ sha_run m R 40 /\ client c s sp R RT_RUN)
    (fun _ s' m' _ => rcore r s' m' R PL).

Definition rta_run_end_spec : Prop :=
  forall (Ob : list (ptr * Z)) (r : mrun z) (R PL : Z) (fin : bool),
  call (rta_hcallee_pc HRunEnd) (hstk HRunEnd) (Ob ++ rown r) (mrun_end e z r fin) [(R, R + RT_ES)] []
    (fun _ => Ob)
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       a0 = wz R /\ a1 = wz (Z.b2z fin) /\ rcore r s m R PL /\ 0 <= R /\ R + RT_RUN <= 2 ^ 64
       /\ (exists j : list byte, rw_cells psegs m R [CB 320 j])
       /\ (client c s sp R RT_RUN /\ R mod 8 = 0) /\ sha_run m R 40)
    (fun _ _ m' _ => exists j : list byte, rw_cells psegs m' R [CB 320 j]).

End MemA.
