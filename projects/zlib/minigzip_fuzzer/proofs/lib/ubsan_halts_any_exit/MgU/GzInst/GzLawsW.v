(** * GzInst.GzLawsW — R0's law_frame_drop and law_client_belowL at        's plain W instance (              ,
      2026-11-02,    )

    [GzInst.GzEnvW]'s genvW / gframeW / gclientW wrap the plain ones ([env_f] / [frame_f] / [client_f] at [gclean],
    with the locale cell and its [loc_away]); the laws follow from GzInst.GzFrameDropP's at [gclean s]. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step FP Frame Image Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMalloc_iface.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MallocP Require Import RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require Import Layout.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnv.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnvW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzFrameDropP.
Import ListNotations.
Local Open Scope Z_scope.

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

Theorem gframeW_drop : forall c s s' m m' O (sp sp' tp : word) lo X X',
  genvW c s m O sp tp lo -> lo <= bv_unsigned sp' ->
  gframeW c s s' m m' sp' X -> bv_unsigned sp' <= bv_unsigned sp ->
  (forall x, outside X' x -> (bv_unsigned sp' <= x < bv_unsigned sp) \/ outside X x) ->
  gframeW c s s' m m' sp X'.
Proof.
  intros c s s' m m' O sp sp' tp lo X X' (Henv & _) Hlo (Hfr & HK) Hsp HX.
  split; [exact (gframe_drop c (gclean s) (gclean s') m m' O sp sp' tp lo X X' Henv Hlo Hfr Hsp HX) | exact HK].
Qed.

Theorem gclientW_belowL : forall c s m O (sp tp : word) lo (sp' : word) E n,
  genvW c s m O sp tp lo -> lo <= bv_unsigned sp' -> bv_unsigned sp' <= E -> E + n <= bv_unsigned sp ->
  gclientW c s sp' E n.
Proof.
  intros c s m O sp tp lo sp' E n (Henv & _) Hlo H1 H2. split.
  - exact (gclient_below c (gclean s) m O sp tp lo sp' E n Henv H1 H2).
  - unfold loc_away, LOCALE_CELL, RATP. right.
    destruct Henv as (_ & _ & _ & _ & _ & _ & _ & _ & HG & _). unfold GLOBALS_TOP in HG. lia.
Qed.

(** law_heap_top (GzR.GzReadCallsG, TL 18:52Z (b)) at the plain env and the W env: mallocng's [rblock_range] puts
    every block under [alloc_ceiling] < 2^47. *)
Theorem g_heap_top : forall c s m O (sp tp : word) lo,
  genv c s m O sp tp lo -> Forall (fun iv => snd iv <= 2 ^ 47) (fp_of gaddr O).
Proof.
  intros c s m O sp tp lo (HP & _). apply Forall_forall. intros iv Hiv.
  destruct (fp_of_oblocks O iv Hiv) as (b & Hb & ->). cbn [snd].
  destruct (RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (_ & _ & _ & H4 & _).
  pose proof alloc_ceiling_lt_2p47. lia.
Qed.

Theorem gclientW_off_stack : forall c s m O (sp tp : word) lo E n,
  genvW c s m O sp tp lo -> gclientW c s sp E n -> bv_unsigned sp <= E \/ E + n <= lo.
Proof.
  intros c s m O sp tp lo E n (Henv & _) (Hc & _). exact (gclient_off_stack c (gclean s) m O sp tp lo E n Henv Hc).
Qed.

Theorem gW_heap_top : forall c s m O (sp tp : word) lo,
  genvW c s m O sp tp lo -> Forall (fun iv => snd iv <= 2 ^ 47) (fp_of gaddr O).
Proof. intros c s m O sp tp lo (Henv & _). exact (g_heap_top c (gclean s) m O sp tp lo Henv). Qed.

End WithCeiling.
