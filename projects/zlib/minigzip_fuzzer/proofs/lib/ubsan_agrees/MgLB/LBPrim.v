(** * GzLB.LBPrim — the deflate and inflate models' init and end at the live budget (NOENOMEM_TREE_A step 3, part 1;
    port-small, 2026-10-21)

    GzW/DInstance's [gd_init2_of] / [gd_end_of] and GzI/IInstance's [gi_init2_of] / [gi_end_of], for any allocator
    ([mal] / [fre] / [fresh]) that meets its live-budget specs over an ownership predicate [own] of (block, size)
    lists: deflateInit2 adds the five blocks [DInstance.dblocks] (none on a failure), deflateEnd frees them;
    inflateInit2 adds [IInstance.iblocks], inflateEnd frees it.  [optz r n] is the block an allocation [r] of [n]
    bytes added ([[]] for a failure). *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad MSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require DInstance.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require IInstance.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LBLogicS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition optz {ptr : Type} (r : option ptr) (n : Z) : list (ptr * Z) :=
  match r with Some p => [(p, n)] | None => [] end.

Lemma optz_len : forall {ptr : Type} (r : option ptr) n, (length (optz r n) <= 1)%nat.
Proof. intros ptr [p|] n; cbn; lia. Qed.

Lemma optz_sizes : forall {ptr : Type} (r : option ptr) n (P : Z -> Prop), P n -> Forall (fun yb => P (snd yb)) (optz r n).
Proof. intros ptr [p|] n P H; cbn; repeat constructor; exact H. Qed.

Section Prim.
Context {St ptr : Type}.
Variable B : Z.
Variable own : list (ptr * Z) -> assn St.
Variable mal_ok : list (ptr * Z) -> Z -> Prop.
Variable mal : Z -> M St (option ptr).
Variable fre : option ptr -> M St unit.
Variable fresh : ptr -> Z -> M St (list Z).
Hypothesis Hmal : forall X n, 0 <= n ->
  mspecLS B (fun s mo => own X s mo /\ mal_ok X n) (mal n) (fun r => own (optz r n ++ X)).
Hypothesis Hfre : forall X p n, mspecLS B (own ((p, n) :: X)) (fre (Some p)) (fun _ => own X).
Hypothesis Hfresh : forall X p n, mspecLS B (own X) (fresh p n) (fun _ => own X).
Hypothesis Hperm : forall X Y s mo, Permutation X Y -> own X s mo -> own Y s mo.

Lemma ofree_LS : forall X r n, mspecLS B (own (optz r n ++ X)) (DInstance.ofree fre r) (fun _ => own X).
Proof. intros X [p|] n; cbn [DInstance.ofree optz app]; [apply Hfre|]. apply mspecLS_ret. auto. Qed.

Lemma ofresh_LS : forall X r n, mspecLS B (own X) (DInstance.ofresh fresh r n) (fun _ => own X).
Proof. intros X [p|] n; cbn [DInstance.ofresh]; [apply Hfresh|]. apply mspecLS_ret. auto. Qed.

(** A free of a block somewhere in the list. *)
Lemma fre_mid_LS : forall L X p n, mspecLS B (own (L ++ (p, n) :: X)) (fre (Some p)) (fun _ => own (L ++ X)).
Proof.
  intros L X p n. eapply mspecLS_pre; [apply (Hfre (L ++ X) p n)|].
  intros s mo H. eapply Hperm; [|exact H]. apply Permutation_sym, Permutation_middle.
Qed.

(** deflateInit2's room: the state block, then each 64 KiB buffer on top of at most four blocks of the five. *)
Definition droom (X : list (ptr * Z)) : Prop :=
  mal_ok X 5968
  /\ forall Y, (length Y <= 4)%nat -> Forall (fun yb => snd yb = 65536 \/ snd yb = 5968) Y -> mal_ok (Y ++ X) 65536.

Lemma gd_init2_LS : forall X level strategy,
  mspecLS B (fun s mo => own X s mo /\ droom X) (DInstance.gd_init2_of mal fre fresh level strategy)
    (fun r => own (match r with inl d => DInstance.dblocks d | inr _ => [] end ++ X)).
Proof.
  intros X level strategy. unfold DInstance.gd_init2_of. cbv zeta. apply mspecLS_pure. intros (OK0 & OKY).
  apply mspecLS_if; intros _; [apply mspecLS_ret; intros s mo H; exact H|].
  eapply mspecLS_bind; [eapply mspecLS_pre; [apply (Hmal X 5968); lia| intros s mo H; exact (conj H OK0)]|].
  intros [p0|]; cbv beta iota; [| apply mspecLS_ret; intros s mo H; exact H].
  eapply mspecLS_seq; [apply Hfresh|]. intros j0.
  assert (S5 : 65536 = 65536 \/ 65536 = 5968) by (left; reflexivity).
  assert (S0 : 5968 = 65536 \/ 5968 = 5968) by (right; reflexivity).
  (* the first buffer *)
  eapply mspecLS_bind.
  { eapply mspecLS_pre; [apply (Hmal (optz (Some p0) 5968 ++ X) 65536); lia|].
    intros s mo H. split; [exact H|]. apply OKY; [cbn; lia| apply (optz_sizes (Some p0) 5968 (fun z => z = 65536 \/ z = 5968) S0)]. }
  intros rw. eapply mspecLS_seq; [apply ofresh_LS|]. intros jw.
  (* the second *)
  eapply mspecLS_bind.
  { eapply mspecLS_pre; [apply (Hmal (optz rw 65536 ++ optz (Some p0) 5968 ++ X) 65536); lia|].
    intros s mo H. split; [exact H|]. rewrite app_assoc. apply OKY.
    - rewrite length_app. pose proof (optz_len rw 65536). cbn [optz length]. lia.
    - apply Forall_app. split; [apply (optz_sizes rw 65536 (fun z => z = 65536 \/ z = 5968) S5)|].
      apply (optz_sizes (Some p0) 5968 (fun z => z = 65536 \/ z = 5968) S0). }
  intros rp. eapply mspecLS_seq; [apply ofresh_LS|]. intros jp.
  (* the third *)
  eapply mspecLS_bind.
  { eapply mspecLS_pre; [apply (Hmal (optz rp 65536 ++ optz rw 65536 ++ optz (Some p0) 5968 ++ X) 65536); lia|].
    intros s mo H. split; [exact H|]. rewrite !app_assoc. apply OKY.
    - rewrite !length_app. pose proof (optz_len rw 65536). pose proof (optz_len rp 65536). cbn [optz length]. lia.
    - rewrite !Forall_app. repeat split; try apply (optz_sizes _ 65536 (fun z => z = 65536 \/ z = 5968) S5).
      apply (optz_sizes (Some p0) 5968 (fun z => z = 65536 \/ z = 5968) S0). }
  intros rh. eapply mspecLS_seq; [apply ofresh_LS|]. intros jh.
  (* the fourth *)
  eapply mspecLS_bind.
  { eapply mspecLS_pre;
      [apply (Hmal (optz rh 65536 ++ optz rp 65536 ++ optz rw 65536 ++ optz (Some p0) 5968 ++ X) 65536); lia|].
    intros s mo H. split; [exact H|]. rewrite !app_assoc. apply OKY.
    - rewrite !length_app. pose proof (optz_len rw 65536). pose proof (optz_len rp 65536).
      pose proof (optz_len rh 65536). cbn [optz length]. lia.
    - rewrite !Forall_app. repeat split; try apply (optz_sizes _ 65536 (fun z => z = 65536 \/ z = 5968) S5).
      apply (optz_sizes (Some p0) 5968 (fun z => z = 65536 \/ z = 5968) S0). }
  intros rb. eapply mspecLS_seq; [apply ofresh_LS|]. intros jb.
  destruct rw as [pw|], rp as [pp|], rh as [ph|], rb as [pb|]; cbv beta iota.
  (* all four: the state's five blocks *)
  1: { apply mspecLS_ret. intros s mo H.
       assert (PP : Permutation [(pb, 65536); (ph, 65536); (pp, 65536); (pw, 65536); (p0, 5968)]
                                [(p0, 5968); (pw, 65536); (pp, 65536); (ph, 65536); (pb, 65536)])
         by exact (Permutation_rev [(pb, 65536); (ph, 65536); (pp, 65536); (pw, 65536); (p0, 5968)]).
       exact (Hperm _ _ _ _ (Permutation_app_tail X PP) H). }
  (* a failure: what it got, freed in deflateEnd's order, then the state block *)
  all: eapply mspecLS_seq; [apply ofree_LS|]; intros _;
       eapply mspecLS_seq; [apply ofree_LS|]; intros _;
       eapply mspecLS_seq; [apply ofree_LS|]; intros _;
       eapply mspecLS_seq; [apply ofree_LS|]; intros _;
       eapply mspecLS_seq; [apply Hfre|]; intros _;
       apply mspecLS_ret; intros s mo H; exact H.
Qed.

Lemma gd_end_LS : forall X d,
  mspecLS B (own (DInstance.dblocks d ++ X)) (DInstance.gd_end_of fre d) (fun _ => own X).
Proof.
  intros X d. unfold DInstance.gd_end_of, DInstance.dblocks. cbn [app].
  eapply mspecLS_seq; [apply (fre_mid_LS [(DInstance.dd_s d, 5968); (DInstance.dd_w d, 65536);
                                           (DInstance.dd_p d, 65536); (DInstance.dd_h d, 65536)])|]. intros _.
  eapply mspecLS_seq; [apply (fre_mid_LS [(DInstance.dd_s d, 5968); (DInstance.dd_w d, 65536);
                                           (DInstance.dd_p d, 65536)])|]. intros _.
  eapply mspecLS_seq; [apply (fre_mid_LS [(DInstance.dd_s d, 5968); (DInstance.dd_w d, 65536)])|]. intros _.
  eapply mspecLS_seq; [apply (fre_mid_LS [(DInstance.dd_s d, 5968)])|]. intros _.
  eapply mspecLS_seq; [apply Hfre|]. intros _.
  apply mspecLS_ret. auto.
Qed.

Lemma gi_init2_LS : forall X,
  mspecLS B (fun s mo => own X s mo /\ mal_ok X IInstance.GI_STATE_SIZE) (IInstance.gi_init2_of mal)
    (fun r => own (match r with inl i => IInstance.iblocks i | inr _ => [] end ++ X)).
Proof.
  intros X. unfold IInstance.gi_init2_of.
  eapply mspecLS_bind; [apply Hmal; unfold IInstance.GI_STATE_SIZE; lia|].
  intros [p|]; apply mspecLS_ret; intros s mo H; exact H.
Qed.

Lemma gi_end_LS : forall X i, mspecLS B (own (IInstance.iblocks i ++ X)) (IInstance.gi_end_of fre i) (fun _ => own X).
Proof.
  intros X i. unfold IInstance.gi_end_of, IInstance.iblocks. cbn [app].
  eapply mspecLS_seq; [apply Hfre|]. intros _. apply mspecLS_ret. auto.
Qed.

End Prim.
