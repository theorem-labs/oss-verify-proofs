(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the m_channel_reader conjunct of the walk invariant). *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/Lib/RzCPS.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 82 of its 105 lines of code are new or changed and 360 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_halts_any_exit/GzAH/TrapA.v of this fuzz target, with its module paths and module names changed; 1 line of the source is left out. *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Monad Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.AS Require Import ShapeAlg AsanAcct AsanAcctShape.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzA Require Import RzCPS_gz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.FO Require Import FOCore FOStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.FO Require Import RzCfg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require PropExec.
Import ListNotations.

Section TrapA.
Variable segs : list Segment.
Variable segtop : Z.

(** Silent alternatives over a nonempty index are the common continuation. *)
Lemma t_alt_emit_nil : forall {I : Type} (i0 : I) (T : TSet), T [] -> t_eq (t_alt (fun _ : I => t_emit [] T)) T.
Proof.
  intros I i0 T H0 tr. split.
  - intros [_ Ht]. exact (proj1 (t_emit_nil_eq T H0 tr) Ht).
  - intros Ht. exists i0. exact (proj2 (t_emit_nil_eq T H0 tr) Ht).
Qed.

(** One trap, the answers [eff i] / [mdl i] for [i : I] at every tail (every answer the step relation keeps is one
    of them), each with no event, each to an AST config of its own. *)
Lemma ast_trapI : forall A Pm PM (I : Type) (i0 : I) (K : I -> machine_state -> Prop) (KM : I -> Model -> Prop)
    ms mo x8,
  AST segtop A Pm PM (mkCfg ms mo) ->
  ms_svc_pending ms = Some x8 ->
  (forall i, mat_stable (KM i)) ->
  (forall tail, tail_ok tail -> exists (eff : I -> SyscallEffect) (mdl : I -> Model),
     (forall i, syscall_spec (sys_input (segs ++ tail) (set_rom (PropExec.seg_rom (segs ++ tail)) ms) x8) mo
                  (Ok (eff i) (mdl i) []))
     /\ (forall e m' ev,
           syscall_spec (sys_input (segs ++ tail) (set_rom (PropExec.seg_rom (segs ++ tail)) ms) x8) mo (Ok e m' ev) ->
           ~ spurious_refusal_cfg rz_cfg (sys_input (segs ++ tail) (set_rom (PropExec.seg_rom (segs ++ tail)) ms) x8)
               mo e ->
           exists i, e = eff i /\ m' = mdl i /\ ev = [])
     /\ (forall e m' ev,
           syscall_spec (sys_input (segs ++ tail) (set_rom (PropExec.seg_rom (segs ++ tail)) ms) x8) mo (Ok e m' ev) ->
           m_halted m' = None)
     /\ ~ syscall_spec (sys_input (segs ++ tail) (set_rom (PropExec.seg_rom (segs ++ tail)) ms) x8) mo Unmodeled
     /\ (forall i, vm_same mo (mdl i))
     /\ (forall i, io_eff (eff i))
     /\ (forall i, ranges_avoid (HID A mo) (syscall_effect_accesses (eff i)))
     /\ (forall i, K i (nretA (restrict (HID A mo) ms) (eff i)))
     /\ (forall i, KM i (mdl i))
     /\ (forall i, ~ spurious_refusal_cfg rz_cfg
                       (sys_input (segs ++ tail) (set_rom (PropExec.seg_rom (segs ++ tail)) ms) x8) mo (eff i))) ->
  cps segs (eq (mkCfg ms mo)) (fun c => exists i, AST segtop A (K i) (KM i) c).
Proof.
  intros A Pm PM I i0 K KM ms mo x8 Hc Hsvc Hms Hall T c E Hk tail Htl. subst c.
  destruct (Hall tail Htl) as (eff & mdl & Hs & Hcpl & Hnoh & Hnoun & Hvm & Hio & Hav & HK & HKM & Hns).
  assert (Erm : restrict (HID A mo) (set_rom (PropExec.seg_rom (segs ++ tail)) ms)
                = set_rom (PropExec.seg_rom (segs ++ tail)) (restrict (HID A mo) ms)) by reflexivity.
  destruct (ast_node_core_fo (segs ++ tail) segtop A (at_rom (PropExec.seg_rom (segs ++ tail)) Pm) PM I (fun _ => [])
              (fun i => at_rom (PropExec.seg_rom (segs ++ tail)) (K i)) KM
              (set_rom (PropExec.seg_rom (segs ++ tail)) ms) mo x8 eff mdl
              (RzCPS.AST_at_rom segtop A Pm PM (PropExec.seg_rom (segs ++ tail)) ms mo Hc) Hsvc Hs Hcpl Hnoh Hnoun
              Hvm Hio Hav) as (nx & Hnd & Hnx).
  - intros i. exists (nretA (restrict (HID A mo) ms) (eff i)). split; [exact (HK i)|].
    rewrite Erm, nretA_set_rom. reflexivity.
  - exact HKM.
  - exact Hms.
  - exact Hns.
  - unfold run_cfg. cbn [cfg_ms cfg_model].
    assert (HT : forall i, realizes (segs ++ tail) (nx i) T).
    { intros i. destruct (RzCPS.AST_of_at_rom segtop A (K i) (KM i) (PropExec.seg_rom (segs ++ tail)) (nx i) (Hnx i))
        as (c' & Hc' & Hnxe).
      rewrite Hnxe. exact (Hk c' (ex_intro (fun j => AST segtop A (K j) (KM j) c') i Hc') tail Htl). }
    apply (rz_conseq (segs ++ tail) _ (t_alt (fun _ : I => t_emit [] T))).
    + exact (rz_node (segs ++ tail) _ I (fun _ => []) nx (fun _ => T) i0 Hnd HT).
    + apply (t_alt_emit_nil i0). exact (realizes_nonempty (segs ++ tail) _ _ (HT i0)).
Qed.

(** [ast_trapI] from the old premises at [segs]: per tail, lps's answers at the tail are those at [segs], and the
    spurious-refusal test agrees both ways. *)
Lemma ast_trapI_eqv : forall A Pm PM (I : Type) (i0 : I) (K : I -> machine_state -> Prop) (KM : I -> Model -> Prop)
    ms mo x8 (eff : I -> SyscallEffect) (mdl : I -> Model),
  AST segtop A Pm PM (mkCfg ms mo) ->
  ms_svc_pending ms = Some x8 ->
  (forall tail, tail_ok tail -> forall o,
     syscall_spec (sys_input (segs ++ tail) (set_rom (PropExec.seg_rom (segs ++ tail)) ms) x8) mo o
     <-> syscall_spec (sys_input segs ms x8) mo o) ->
  (forall tail, tail_ok tail -> forall e,
     ~ spurious_refusal_cfg rz_cfg (sys_input segs ms x8) mo e ->
     ~ spurious_refusal_cfg rz_cfg (sys_input (segs ++ tail) (set_rom (PropExec.seg_rom (segs ++ tail)) ms) x8) mo e) ->
  (forall tail, tail_ok tail -> forall e,
     ~ spurious_refusal_cfg rz_cfg (sys_input (segs ++ tail) (set_rom (PropExec.seg_rom (segs ++ tail)) ms) x8) mo e ->
     ~ spurious_refusal_cfg rz_cfg (sys_input segs ms x8) mo e) ->
  (forall i, syscall_spec (sys_input segs ms x8) mo (Ok (eff i) (mdl i) [])) ->
  (forall e m' ev, syscall_spec (sys_input segs ms x8) mo (Ok e m' ev) ->
     ~ spurious_refusal_cfg rz_cfg (sys_input segs ms x8) mo e -> exists i, e = eff i /\ m' = mdl i /\ ev = []) ->
  (forall e m' ev, syscall_spec (sys_input segs ms x8) mo (Ok e m' ev) -> m_halted m' = None) ->
  ~ syscall_spec (sys_input segs ms x8) mo Unmodeled ->
  (forall i, vm_same mo (mdl i)) ->
  (forall i, io_eff (eff i)) ->
  (forall i, ranges_avoid (HID A mo) (syscall_effect_accesses (eff i))) ->
  (forall i, K i (nretA (restrict (HID A mo) ms) (eff i))) ->
  (forall i, KM i (mdl i)) ->
  (forall i, mat_stable (KM i)) ->
  (forall i, ~ spurious_refusal_cfg rz_cfg (sys_input segs ms x8) mo (eff i)) ->
  cps segs (eq (mkCfg ms mo)) (fun c => exists i, AST segtop A (K i) (KM i) c).
Proof.
  intros A Pm PM I i0 K KM ms mo x8 eff mdl Hc Hsvc Heq Hsf Hsb Hs Hcpl Hnoh Hnoun Hvm Hio Hav HK HKM Hms Hns.
  apply (ast_trapI A Pm PM I i0 K KM ms mo x8 Hc Hsvc Hms).
  intros tail Htl. exists eff, mdl.
  refine (conj _ (conj _ (conj _ (conj _ (conj Hvm (conj Hio (conj Hav (conj HK (conj HKM _))))))))).
  - intros i. exact (proj2 (Heq tail Htl _) (Hs i)).
  - intros e m' ev H1 H2. exact (Hcpl e m' ev (proj1 (Heq tail Htl _) H1) (Hsb tail Htl e H2)).
  - intros e m' ev H1. exact (Hnoh e m' ev (proj1 (Heq tail Htl _) H1)).
  - intros H1. exact (Hnoun (proj1 (Heq tail Htl _) H1)).
  - intros i. exact (Hsf tail Htl (eff i) (Hns i)).
Qed.

End TrapA.
