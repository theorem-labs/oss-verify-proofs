(** * GzLB.LBInst — gzio's allocator and its four zlib calls that allocate, at the live budget (NOENOMEM_TREE_A
    step 3, part 2; port-small, 2026-10-21)

    GzSt's [g_malloc] / [g_free] / [g_fresh] meet GzLB/LBPrim's allocator hypotheses over [QIp X]: LBDrv's [QIg] of
    the (block, size) list [X] of gz pointers with their addresses dropped ([gpz]).  So GzModels' [gr_d_init2] /
    [gr_d_end] / [gm_i_init2] / [gm_i_end] meet their live-budget specs ([gm_d_init2_LS] ..), with the room
    premises discharged from a count and a byte sum of the live list ([droom_ok], [iroom_ok]). *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Malloc Driver Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LB_Logic LB_Raw.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzProg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzModelsRS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require DInstance.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require IInstance.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LBLogicS LBDrv LBPrim.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section WithCeiling.
Context {CE__ : Ceiling}.

(** A gz pointer's block, with the size. *)
Definition gpz (pn : gptr * Z) : bptr * Z := (fst (fst pn), snd pn).

Definition QIp (X : list (gptr * Z)) : assn GSt := QIg (map gpz X).
Definition mal_okP (X : list (gptr * Z)) (n : Z) : Prop := mal_okG (map gpz X) n.

Lemma QIp_perm : forall X Y s mo, Permutation X Y -> QIp X s mo -> QIp Y s mo.
Proof. intros X Y s mo HP H. unfold QIp in *. eapply QIg_perm; [apply Permutation_map; exact HP| exact H]. Qed.

Lemma QIp_live : forall X s mo, QIp X s mo -> live mo <= LBUDGET.
Proof. intros X s mo H. exact (QIg_live _ _ _ H). Qed.

(** ** The allocator *)

Lemma g_malloc_LS : forall X n, 0 <= n ->
  mspecLS LBUDGET (fun s mo => QIp X s mo /\ mal_okP X n) (g_malloc n) (fun r => QIp (optz r n ++ X)).
Proof.
  intros X n Hn. unfold g_malloc.
  eapply mspecLS_bind; [apply mspecL_LS; exact (drv_malloc_g_L (map gpz X) n Hn)|].
  intros [b|]; cbv beta iota.
  - unfold pick_z. eapply mspecLS_bind with (Q1 := fun _ s mo => QIg ((b, n) :: map gpz X) s mo).
    + eapply mspecLS_bind; [apply mspecLS_pick|]. intros bs. apply mspecLS_ret. intros s mo [[H _] _]. exact H.
    + intros a. apply mspecLS_ret. intros s mo H. exact H.
  - apply mspecLS_ret. intros s mo H. exact H.
Qed.

Lemma g_free_LS : forall X p n, mspecLS LBUDGET (QIp ((p, n) :: X)) (g_free (Some p)) (fun _ => QIp X).
Proof. intros X p n. unfold g_free. apply mspecL_LS. exact (drv_free_g_L (map gpz X) (fst p) n). Qed.

Lemma g_fresh_LS : forall X p n, mspecLS LBUDGET (QIp X) (g_fresh p n) (fun _ => QIp X).
Proof.
  intros X p n. unfold g_fresh. eapply mspecLS_bind; [apply mspecLS_pick|].
  intros bs. apply mspecLS_ret. intros s mo [H _]. exact H.
Qed.

(** ** The room, from a count and a byte sum *)

Lemma szsumG_app : forall X Y, szsumG (X ++ Y) = szsumG X + szsumG Y.
Proof. induction X as [|x X IH]; intros Y; unfold szsumG in *; cbn [app fold_right]; [lia| rewrite IH; lia]. Qed.

Lemma mal_okP_of : forall X n, (length X <= 31)%nat -> Forall (fun xb => 0 <= snd xb) X ->
  szsumG (map gpz X) <= SUMMAX_G -> 0 <= n <= MAX_INPUT + 1 -> mal_okP X n.
Proof.
  intros X n HL HN HS Hn. unfold mal_okP. apply OK_sumG; [rewrite length_map; exact HL| | exact HS| exact Hn].
  unfold nonnegXG. apply Forall_map. eapply Forall_impl; [| exact HN]. intros [p z] H. exact H.
Qed.

Lemma szsum_small : forall Y : list (gptr * Z), Forall (fun yb => snd yb = 65536 \/ snd yb = 5968) Y ->
  szsumG (map gpz Y) <= 65536 * Z.of_nat (length Y).
Proof.
  induction 1 as [|[p z] Y Hz SY IH]; [unfold szsumG; cbn; lia|].
  unfold szsumG in *. cbn [map fold_right snd gpz length] in *. cbn [snd] in Hz. lia.
Qed.

Lemma droom_ok : forall X, (length X <= 27)%nat -> Forall (fun xb => 0 <= snd xb) X ->
  szsumG (map gpz X) + 4 * 65536 <= SUMMAX_G -> droom mal_okP X.
Proof.
  intros X HL HN HS. split.
  - apply mal_okP_of; [lia| exact HN| lia| unfold MAX_INPUT; lia].
  - intros Y HY SY. assert (SZ : szsumG (map gpz Y) <= 4 * 65536) by (pose proof (szsum_small Y SY); lia).
    apply mal_okP_of.
    + rewrite length_app. lia.
    + apply Forall_app. split; [| exact HN]. eapply Forall_impl; [| exact SY]. intros xb [E|E]; rewrite E; lia.
    + rewrite map_app, szsumG_app. lia.
    + unfold MAX_INPUT. lia.
Qed.


(** ** The four zlib calls that allocate or free *)

Lemma gm_d_init2_LS : forall X level strategy,
  mspecLS LBUDGET (fun s mo => QIp X s mo /\ droom mal_okP X) (gr_d_init2 level strategy)
    (fun r => QIp (match r with inl d => DInstance.dblocks d | inr _ => [] end ++ X)).
Proof.
  intros X level strategy. unfold gr_d_init2.
  apply (gd_init2_LS LBUDGET QIp mal_okP g_malloc g_free g_fresh); first [exact g_malloc_LS| exact g_free_LS|
    exact g_fresh_LS| exact QIp_perm].
Qed.

Lemma gm_d_end_LS : forall X d, mspecLS LBUDGET (QIp (DInstance.dblocks d ++ X)) (gr_d_end d) (fun _ => QIp X).
Proof.
  intros X d. unfold gr_d_end.
  apply (gd_end_LS LBUDGET QIp g_free); first [exact g_free_LS| exact QIp_perm].
Qed.


End WithCeiling.
