(* pc-inflate U5 (b), 2026-11-04: the UBSan twin (minigzip-ubsan, DU/AddrU, J6U) of InflEnvF.v (md5 54efc635), made by
            's token map, then fixed by hand where the build says so. *)
(*         2026-11-02 (HNE-2 plain P5, gzio; image-free): where an owned interval lies, from gzio's env laws. An owned
   block is positive and 16-aligned (so at least 16), below the stack's low bound, and off the image
   (law_heap_below / law_owned_align / law_heap_img; positivity as port-small's GzEnv.g_owned_pos). The walk's
   placement premises (blocks_ok, AP, IMG, the input / output bounds) are these facts and lia. NEW. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel GzContracts GzEnvLaws GzDeflCalls.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation mem := (word -> option byte).

Section EnvF.
Context {St ptr Cl : Type}.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Hypothesis L_heap : law_heap_below addr env.
Hypothesis L_img : law_heap_img addr env 0x10000 0x62000.
Hypothesis L_al : law_owned_align addr env.
Hypothesis L_pos : forall c s m O sp tp lo, env c s m O sp tp lo -> Forall (fun iv => 0 < fst iv) (fp_of addr O).

Lemma fp_facts : forall c s m O sp tp lo lo' hi', env c s m O sp tp lo -> In (lo', hi') (fp_of addr O) ->
  16 <= lo' /\ lo' mod 16 = 0 /\ hi' <= lo /\ (hi' <= 0x10000 \/ 0x62000 <= lo').
Proof.
  intros c s m O sp tp lo lo' hi' E Hin.
  pose proof (proj1 (Forall_forall _ _) (L_heap _ _ _ _ _ _ _ E) _ Hin) as H1.
  pose proof (proj1 (Forall_forall _ _) (L_img _ _ _ _ _ _ _ E) _ Hin) as H2.
  pose proof (proj1 (Forall_forall _ _) (L_al _ _ _ _ _ _ _ E) _ Hin) as H3.
  pose proof (proj1 (Forall_forall _ _) (L_pos _ _ _ _ _ _ _ E) _ Hin) as H4.
  cbn [fst snd] in H1, H2, H3, H4. split; [lia|]. split; [exact H3|]. split; [exact H1| exact H2].
Qed.

(** an owned interval [a, b) *)
Lemma owned_iv_facts : forall c s m O sp tp lo a b, env c s m O sp tp lo -> owned_in addr O [(a, b)] ->
  exists lo' hi', In (lo', hi') (fp_of addr O) /\ lo' <= a /\ b <= hi'
    /\ 16 <= lo' /\ lo' mod 16 = 0 /\ hi' <= lo /\ (hi' <= 0x10000 \/ 0x62000 <= lo').
Proof.
  intros c s m O sp tp lo a b E OW. unfold owned_in in OW. apply Forall_cons_iff in OW.
  destruct OW as [(lo' & hi' & Hin & L1 & L2) _]. cbn [fst snd] in L1, L2.
  destruct (fp_facts c s m O sp tp lo lo' hi' E Hin) as (F1 & F2 & F3 & F4).
  exists lo', hi'. repeat split; assumption.
Qed.

(** a block of the owned list itself *)
Lemma block_facts : forall c s m O sp tp lo (p : ptr) n, env c s m O sp tp lo -> In (p, n) O ->
  16 <= addr p /\ addr p mod 16 = 0 /\ addr p + n <= lo /\ (addr p + n <= 0x10000 \/ 0x62000 <= addr p).
Proof.
  intros c s m O sp tp lo p n E Hin. apply (fp_facts c s m O sp tp lo); [exact E|].
  unfold fp_of. apply in_map_iff. exists (p, n). split; [reflexivity| exact Hin].
Qed.

End EnvF.
