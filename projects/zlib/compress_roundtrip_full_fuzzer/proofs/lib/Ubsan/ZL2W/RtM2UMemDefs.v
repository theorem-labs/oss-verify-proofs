(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtM2UMemDefs — the UBSan twin of           's RtM2MemDefs (        ),                     the UBSan
      image, its harness entries (the rtu_ names), the UBSan plan chain's [plan_cellsU] (the same struct at the plan's address)
      and RtM2UDefs; and the trap premises of the UBSan walks in the four specs' preconditions (UBSan's checks trap
      on a misaligned or NULL record): [R mod 8 = 0] in all four, [PL mod 8 = 0] in run_init's and deflate_step's,
      [0 < PL] in deflate_step's.  In the UBSan frame R = fp + 480 and PL = fp + 16, so the callers discharge them
      from the frame's alignment.

    Plain text follows.
    ZL2W.RtM2MemDefs — definitions only: the run record of zlib-98kb's harness (plain 1.3.1 image), its relation to
      the model's run ([RtMProg.mrun]), and the contracts of the four harness functions the model's whole-file stream
      ([RtMProg.mstream_mem]) calls: run_init, deflate_step, stream_done and run_end.

    rt_run (320 bytes): pl 0, ds 8 (z_stream, 112), is 120 (z_stream, 112), cbuf 232, obuf 240, ik 248,
    inf_end 256 (int), exp 264, exp_n 272, exp_off 280, efd 288 (int), ebuf 296, e_have 304, e_off 312.

    The run's CORE (its first 264 bytes, and every block the run owns: the two zlib states' allocations, cbuf and
    obuf) is related to the model's run by [rcore], a parameter here: the zlib states, the buffers, the step counter
    and the end flag are its business, and the contracts are stated over it.  The run's COMPARISON SOURCE, its last
    56 bytes, is stated here ([es_rel]): in whole-file mode the data's address, its length and the offset compared
    so far; in streaming-file mode the second descriptor, its buffer, and the bytes read but not yet compared.  The
    split follows the harness: between the calls it writes only exp and exp_n (whole-file mode) or efd and ebuf
    (streaming-file mode), never the core. *)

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
  Ubsan.ZL2W.UU_rt_plan_chainA Ubsan.ZL2W.UU_rt_plan_chain Ubsan.ZL2W.RtM2UDefs.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageU.rtu_psegs.

(** the harness functions the whole-file stream calls, and their entries in the plain image *)
Inductive rt_hcallee : Type := HRunInit | HDeflateStep | HStreamDone | HRunEnd.

Definition rt_hcallee_pc (h : rt_hcallee) : Z :=
  match h with
  | HRunInit => rtu_run_init_entry
  | HDeflateStep => rtu_deflate_step_entry
  | HStreamDone => rtu_stream_done_entry
  | HRunEnd => rtu_run_end_entry
  end.

(** the run's size, and where its comparison source starts *)
Definition RT_RUN : Z := 320.
Definition RT_ES : Z := 264.

(** every interval of [W] lies apart from every interval of [V] *)
Definition apart_iv (W V : list (Z * Z)) : Prop :=
  Forall (fun iv => Forall (fun ov => snd iv <= fst ov \/ snd ov <= fst iv) V) W.

Lemma apart_iv_disjoint : forall W lo hi A n, apart_iv W [(lo, hi)] -> lo <= A -> A + n <= hi -> disjoint_from W A n.
Proof.
  induction W as [|[l h] W IH]; intros lo hi A n H H1 H2; cbn; [exact I|].
  inversion H as [|? ? Hx Hr]; subst. inversion Hx as [|? ? Hy _]; subst. cbn in Hy.
  split; [lia| exact (IH lo hi A n Hr H1 H2)].
Qed.

Lemma apart_iv_app : forall W V1 V2, apart_iv W (V1 ++ V2) -> apart_iv W V1 /\ apart_iv W V2.
Proof.
  intros W V1 V2 H. unfold apart_iv in *. split; eapply Forall_impl; [| exact H| | exact H];
    intros iv Hiv; apply Forall_app in Hiv; tauto.
Qed.

Lemma apart_iv_sub : forall W lo hi lo' hi', apart_iv W [(lo, hi)] -> lo <= lo' -> hi' <= hi -> lo' <= hi' ->
  apart_iv W [(lo', hi')].
Proof.
  intros W lo hi lo' hi' H H1 H2 H3. unfold apart_iv in *. eapply Forall_impl; [| exact H].
  intros iv Hiv. inversion Hiv as [|? ? Hx _]; subst. cbn in Hx. constructor; [cbn; lia| constructor].
Qed.

Section Mem.
Context {St ptr Cl : Type}.
Variable e : rt_eff (@M St) ptr.
Variable z : rt_zc (@M St) ptr.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
(** each harness function's stack budget below the caller's sp (from its walks) *)
Variable hstk : rt_hcallee -> Z.
(** the run's core at [R], with its plan at [PL] *)
Variable rcore : mrun z -> St -> mem -> Z -> Z -> Prop.
(** the blocks the run owns *)
Variable rown : mrun z -> list (ptr * Z).
(* r8 (         ): no output-total budget; the totals are mod 2^64 (RtM2ZDefs r8) (UBSan twin:        ,      mirror) *)

Local Notation call := (call_contract psegs env frame).

(** The comparison source at [R + 264]: whole-file mode reads the data at [PE]; streaming-file mode reads the
    descriptor [fd] into its buffer [eb], which holds [H] bytes of which the last [buf] are not yet compared. *)
Definition es_rel (es : @msrc ptr) (PE : Z) (m : mem) (R : Z) : Prop :=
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
      /\ rlen buf <= H <= RT_PIECE_MAX /\ 3 <= fd < 2 ^ 31
  end.

(** whole-file mode against [exp] *)
Definition es_whole (es : @msrc ptr) (exp : list Z) : Prop :=
  match es with MWhole exp' _ => exp' = exp | MFile _ _ _ => False end.

(** the offset whole-file mode has compared up to *)
Definition es_off (es : @msrc ptr) : Z := match es with MWhole _ off => off | MFile _ _ _ => 0 end.

(** The harness's own writes between its calls (its frame, outside the core and every block the run owns) keep the
    core.  [apart_iv W V]: every written interval lies apart from every interval of [V]. *)
Definition rcore_xport : Prop :=
  forall r s m m' R PL W,
  rcore r s m R PL -> munch W m m' -> wmono psegs m m' -> mem_inv psegs m' ->
  apart_iv W ((R, R + RT_ES) :: fp_of addr (rown r)) ->
  rcore r s m' R PL.

(** A plan as plan_decode makes it: one to eight steps of each kind, each taking at least one byte, every room at
    least one byte (piece_of), and every flush an int. *)
Definition step_ok (st : rt_step) : Prop :=
  1 <= st_in st <= 65536 /\ 1 <= st_out st <= 65536 /\ 0 <= st_flush st < 2 ^ 31.

(** The settings run_init passes to deflateInit2_ / inflateInit2_ are C ints. *)
(** The settings deflateInit2_ accepts, as the harness can make them: level -1..9, memLevel 1..9, strategy 0..4,
    windowBits 8..15 (zlib), -15..-9 (raw) or 25..31 (gzip). *)
Definition dset_ok (lv wb ml stg : Z) : Prop :=
  -1 <= lv <= 9 /\ 1 <= ml <= 9 /\ 0 <= stg <= 4 /\ (8 <= wb <= 15 \/ -15 <= wb <= -9 \/ 25 <= wb <= 31).

(** The windowBits inflateInit2_ accepts, as the harness can make them: 0 (from the header) or 9..15 (zlib),
    -15..-9 (raw), 16 or 25..31 (gzip), 32 or 41..47 (zlib or gzip, detected). *)
Definition iset_ok (iwb : Z) : Prop :=
  iwb = 0 \/ 9 <= iwb <= 15 \/ -15 <= iwb <= -9 \/ iwb = 16 \/ 25 <= iwb <= 31 \/ iwb = 32 \/ 41 <= iwb <= 47.

Definition set_ok (st : rt_settings) : Prop :=
  - 2 ^ 31 <= s_level st < 2 ^ 31 /\ - 2 ^ 31 <= s_strategy st < 2 ^ 31 /\ - 2 ^ 31 <= s_wbits st < 2 ^ 31
  /\ - 2 ^ 31 <= s_mem st < 2 ^ 31 /\ - 2 ^ 31 <= s_iwbits st < 2 ^ 31
  /\ dset_ok (s_level st) (s_wbits st) (s_mem st) (s_strategy st) /\ iset_ok (s_iwbits st).

Definition plan_ok (pl : rt_plan) : Prop :=
  (1 <= p_nd pl <= 8)%nat /\ (1 <= p_ni pl <= 8)%nat
  /\ (forall k, (k < 8)%nat -> step_ok (nth k (p_d pl) dflt_step))
  /\ (forall k, (k < 8)%nat -> step_ok (nth k (p_i pl) dflt_step))
  /\ (forall k, (k < 8)%nat -> st_flush (nth k (p_d pl) dflt_step) <= 5)
  /\ set_ok (p_set pl).

(** r5 (unit-d        (3)): a plan's inflate steps flush with one of the harness's own values, 0 .. 6 (RtLoop's
    iflush_of: none, sync, block, trees, finish); RtPlanDFlush.plan_decode_iflush proves it of every decoded plan *)
Definition iflush_ok (pl : rt_plan) : Prop :=
  forall k, (k < 8)%nat -> 0 <= st_flush (nth k (p_i pl) dflt_step) <= 6.

(** The core and the blocks the run owns do not depend on the comparison source (the harness sets exp / exp_n, or
    efd / ebuf, between run_init and the first step, and the model sets [m_es] there). *)
Definition rcore_es : Prop :=
  forall r es s m R PL, rcore r s m R PL -> rcore (mset_es z r es) s m R PL.

Definition rown_es : Prop := forall r es, rown (mset_es z r es) = rown r.

(** The core lies in the run's first 264 bytes and the blocks it owns, and is apart from the plan. *)
Definition rcore_in : Prop :=
  forall r s m R PL, rcore r s m R PL -> 0 <= R /\ R + RT_RUN <= 2 ^ 64 /\ (R + RT_RUN <= PL \/ PL + 432 <= R).

(** run_init(r, pl): the run's 320 bytes are the caller's (its frame); after the call the core holds the model's
    first run, whose comparison source is whole-file mode with no data ([MWhole [] 0]: exp = NULL, efd = -1). *)
Definition rt_run_init_spec : Prop :=
  forall (O : list (ptr * Z)) (pl : rt_plan) (R PL : Z),
  call (rt_hcallee_pc HRunInit) (hstk HRunInit) O (mrun_init e z pl) [(R, R + RT_RUN)] [] (fun r => O ++ rown r)
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       a0 = wz R /\ a1 = wz PL
       /\ (exists j : list byte, rw_cells psegs m R [CB 320 j]) /\ plan_cellsU m PL pl /\ plan_ok pl
       /\ bv_unsigned sp <= R /\ bv_unsigned sp <= PL /\ R + RT_RUN <= 2 ^ 64 /\ PL + 432 <= 2 ^ 64
       /\ (R + RT_RUN <= PL \/ PL + 432 <= R) /\ client c s sp R RT_RUN
       /\ R mod 8 = 0 /\ PL mod 8 = 0)
    (fun r s' m' _ => rcore r s' m' R PL /\ es_rel (m_es z r) 0 m' R /\ m_es z r = MWhole [] 0
                      /\ zc_itout z (m_is z r) = 0 /\ zc_dtin z (m_ds z r) = 0 /\ m_iin z r = []
                      /\ (exists j : list byte, rw_cells psegs m' R [CB 320 j])).

(** deflate_step(r, p, n, flush, room) in whole-file mode: the piece [p] at [Q] and the data at [PE] are the
    caller's, read only, and lie below the call's stack use; the call writes the run (its core and comparison
    offset) and the blocks the run owns. *)
Definition rt_deflate_step_spec : Prop :=
  forall (Ob : list (ptr * Z)) (pl : rt_plan) (fuel : nat) (r : mrun z) (R PL PE Q : Z) (exp p : list Z) (fl room : Z),
  call (rt_hcallee_pc HDeflateStep) (hstk HDeflateStep) (Ob ++ rown r) (mdeflate_step e z pl fuel r p fl room)
    [(R, R + RT_RUN)] [] (fun res => Ob ++ rown (snd res))
    (fun c s m sp a0 a1 a2 a3 a4 _ _ _ =>
       a0 = wz R /\ a1 = wz Q /\ a2 = wz (rlen p) /\ a3 = wz fl /\ a4 = wz room
       /\ rcore r s m R PL /\ es_rel (m_es z r) PE m R /\ es_whole (m_es z r) exp
       /\ plan_cellsU m PL pl /\ plan_ok pl
       /\ bytes_at psegs m PE (zbytes exp) /\ Forall (fun x => 0 <= x < 256) exp /\ client c s sp PE (rlen exp)
       /\ bytes_at psegs m Q (zbytes p) /\ Forall (fun x => 0 <= x < 256) p /\ PE <= Q /\ Q + rlen p <= PE + rlen exp
       /\ bv_unsigned sp <= R /\ bv_unsigned sp <= PL /\ PE + rlen exp <= bv_unsigned sp - hstk HDeflateStep
       /\ R + RT_RUN <= 2 ^ 64 /\ PL + 432 <= 2 ^ 64 /\ (R + RT_RUN <= PL \/ PL + 432 <= R)
       /\ 0 <= Q /\ Q + rlen p < 2 ^ 64 /\ 0 <= fl <= 5 /\ 0 <= room <= RT_PIECE_MAX /\ rlen p <= RT_PIECE_MAX
       /\ zc_itout z (m_is z r) = es_off (m_es z r) /\ 0 <= zc_dtin z (m_ds z r) <= Q - PE /\ m_iin z r = []
       /\ (exists j : list byte, rw_cells psegs m R [CB 320 j]) /\ client c s sp R RT_RUN
       /\ 0 < room
       /\ (R mod 8 = 0 /\ iflush_ok pl)
       (* UBSan: the walk's further trap premises (       ) *)
       /\ (0 < PL /\ PL mod 8 = 0 /\ 0 < PE))
    (fun res s' m' _ =>
       rcore (snd res) s' m' R PL /\ es_rel (m_es z (snd res)) PE m' R /\ es_whole (m_es z (snd res)) exp
       /\ zc_itout z (m_is z (snd res)) = es_off (m_es z (snd res))
       /\ 0 <= zc_dtin z (m_ds z (snd res)) <= Q + rlen p - PE /\ m_iin z (snd res) = []
       /\ (exists j : list byte, rw_cells psegs m' R [CB 320 j])).

(** stream_done(r, total): reads the core only. *)
Definition rt_stream_done_spec : Prop :=
  forall (Ob : list (ptr * Z)) (r : mrun z) (R PL total : Z),
  call (rt_hcallee_pc HStreamDone) (hstk HStreamDone) (Ob ++ rown r) (mstream_done e z r total) [] (fp_of addr Ob)
    (fun _ => Ob ++ rown r)
    (fun _ s m sp a0 a1 _ _ _ _ _ _ =>
       a0 = wz R /\ a1 = wz total /\ rcore r s m R PL /\ bv_unsigned sp <= R /\ 0 <= total < 2 ^ 64
       /\ R + RT_RUN <= 2 ^ 64 /\ R mod 8 = 0)
    (fun _ s' m' _ => rcore r s' m' R PL).

(** run_end(r, finished): ends both streams and frees the buffers; the run owns nothing after it. *)
Definition rt_run_end_spec : Prop :=
  forall (Ob : list (ptr * Z)) (r : mrun z) (R PL : Z) (fin : bool),
  call (rt_hcallee_pc HRunEnd) (hstk HRunEnd) (Ob ++ rown r) (mrun_end e z r fin) [(R, R + RT_ES)] []
    (fun _ => Ob)
    (fun c s m sp a0 a1 _ _ _ _ _ _ =>
       a0 = wz R /\ a1 = wz (Z.b2z fin) /\ rcore r s m R PL /\ bv_unsigned sp <= R /\ R + RT_RUN <= 2 ^ 64
       /\ (exists j : list byte, rw_cells psegs m R [CB 320 j])
       /\ (client c s sp R RT_ES /\ R mod 8 = 0))
    (fun _ _ m' _ => exists j : list byte, rw_cells psegs m' R [CB 320 j]).

End Mem.
