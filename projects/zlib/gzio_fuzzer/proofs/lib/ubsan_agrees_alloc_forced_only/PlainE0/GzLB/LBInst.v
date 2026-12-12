(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad MSafe Malloc Driver Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.Spec Require Import LB_Logic LB_Raw.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzInst Require Import GzModelsL.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzW Require DInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzI Require IInstance.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.PlainE0.GzLB Require Import LBLogicS LBDrv LBPrim.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_LBInst () := KReplay.lz_vm "##>hI47Corelib4Init9Datatypes4list00!sF=prod00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only6GzInst4GzSt4gptr!tF,7Numbers7BinNums1Z00C:!tDh7PlainE04GzLB6LBPrim;gd_init2_LSI!uSu3GSt!u6uSpec6LB_Raw7LBUDGETC;!vAxInst;WithCeiling3QIp!t9~!t9/7mal_okP!z1v8g_m!sG$!t&v6g_free!t$v7!t$$sh!wF~!wF/;!vC'_LS!tA~!tA/9!vZ%!t?~!t?2:!vq&!t@~!t@28QIp_perm!#5&v8LBLogicS7mspecLS!#7u;3sum!#4Fs!zk&9GzModelsL3GDSI4ELinuxProcessSemantics?!s<25State5!s`$!#9~35!uM$3and!#8[~m5droom!v4~!v4$:gm_!#9k%C!wf<app!#3Ii3GzW9DInstance7dblocksK!#>G@1".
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
  mspecLS LBUDGET (fun s mo => QIp X s mo /\ droom mal_okP X) (gm_d_init2 level strategy)
    (fun r => QIp (match r with inl d => DInstance.dblocks d | inr _ => [] end ++ X)).
Proof.
  ltac2:(KReplay.run1z_chk (kr_t_LBInst ()) [] "##'dp%1p'2g0000g000Pg0010S10g002HS11O2S12O1S13Q11Q11g002fg004MS14Q!sN$5fS15g007IS16g0094S17g00:cp,4CE__O1g00<?!s4/=Yg00?4g00@gg00BXg00DJf2f1f0O?g00F:Q14Q!s~$G_S18g00H>S19Q!ta%:Q14g00Ibg00JXQ16f4!sa$3g00K3Q10Q17f4O3O2i202mopB0120i211s!s1$1g00LT!t`&!s`%Q1:Q!u6$N?Q12Q18Q!t<$Q13f0g00N\Q10f0O2g00P9Q12O1i221ri231di241zn200112200021012310124f3O3O1!tC$2O6ei258strategy!s;$5i265level!s5$6i271X!s1$7o").
Qed.

Lemma gm_d_end_LS : forall X d, mspecLS LBUDGET (QIp (DInstance.dblocks d ++ X)) (gm_d_end d) (fun _ => QIp X).
Proof.
  intros X d. unfold gm_d_end.
  apply (gd_end_LS LBUDGET QIp g_free); first [exact g_free_LS| exact QIp_perm].
Qed.

Lemma gm_i_init2_LS : forall X,
  mspecLS LBUDGET (fun s mo => QIp X s mo /\ mal_okP X IInstance.GI_STATE_SIZE) gm_i_init2
    (fun r => QIp (match r with inl i => IInstance.iblocks i | inr _ => [] end ++ X)).
Proof. intros X. unfold gm_i_init2. apply (gi_init2_LS LBUDGET QIp mal_okP g_malloc). exact g_malloc_LS. Qed.

Lemma gm_i_end_LS : forall X i, mspecLS LBUDGET (QIp (IInstance.iblocks i ++ X)) (gm_i_end i) (fun _ => QIp X).
Proof. intros X i. unfold gm_i_end. apply (gi_end_LS LBUDGET QIp g_free). exact g_free_LS. Qed.

End WithCeiling.
