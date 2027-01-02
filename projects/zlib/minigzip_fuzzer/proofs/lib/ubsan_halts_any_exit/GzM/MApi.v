(** * GzM.MApi — the model side's shared pieces for the API lemmas (owner pc-inflate)

    What both halves of piece D (port-design the write half, pc-inflate the read half) use:
    - [MOwn.own_k X F FS] ([own_g X] at the fixed ghost [F], [FS]): the gz layer's allocator keeps the ghost
      ([g_malloc_spec_k], [g_free_spec_k], [g_free_o_spec_k]), so a handle's ghost facts ([MHandle.h_ok], which
      reads only the ghost: [h_ok_ghost]) carry across every allocation and free.
    - [hblk_split_msg]: the message's block, apart from the rest of what a handle owns.
    - [gz_error_m]: gz_error on a handle the gz layer owns, with pc-deflate's [GzContracts.err_result] for what it
      leaves; [gz_reset_m]: gz_reset. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe STree Malloc Stdio Prog KInv KStep KStepC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn MHandle.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** Moving a middle list to the front. *)
Lemma ma_perm_mid : forall {A} (a c : A) (B M R : list A), Permutation (a :: B ++ c :: M ++ R) (M ++ a :: B ++ c :: R).
Proof.
  intros A a c B M R.
  replace (a :: B ++ c :: M ++ R) with ((a :: B ++ [c]) ++ M ++ R) by (simpl; rewrite <- app_assoc; reflexivity).
  replace (M ++ a :: B ++ c :: R) with (M ++ (a :: B ++ [c]) ++ R) by (simpl; rewrite <- app_assoc; reflexivity).
  apply Permutation_app_swap_app.
Qed.

(** Record eta for the two updates gz_error may leave undone. *)
Lemma set_have_same : forall {ptr DS IS} (g : gzst ptr DS IS), set_have (x_have (g_x g)) g = g.
Proof. intros ptr DS IS g. destruct g as [s [h n p] ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ? ?]. reflexivity. Qed.

Lemma set_msg_same : forall {ptr DS IS} (g : gzst ptr DS IS), set_msg (g_msg g) g = g.
Proof. intros ptr DS IS g. destruct g. reflexivity. Qed.

Section WithCeiling.
Context {CE__ : Ceiling}.

(* ------------------------------------------------------------------------- *)
(* The gz allocator at a fixed ghost ([MOwn.own_k])                          *)
(* ------------------------------------------------------------------------- *)

(** The gz layer's malloc: the block, if any, as [oblk] counts it. *)
Lemma g_malloc_spec_k : forall X n F FS, 0 <= n ->
  mspec (own_k X F FS) (g_malloc n) (fun r => own_k (oblk r ++ X) F FS).
Proof.
  intros X n F FS Hn. unfold g_malloc. eapply mspec_bind; [exact (g_raw_malloc_spec_k X n F FS Hn)|].
  intros [b|]; cbn beta iota.
  - unfold pick_z. eapply mspec_bind with (Q1 := fun _ s mo => own_k (b :: X) F FS s mo).
    + eapply mspec_bind; [apply mspec_pick|]. intros bs. apply mspec_ret. intros s mo [[H _] _]. exact H.
    + intros a. apply mspec_ret. intros s mo H. exact H.
  - apply mspec_ret. intros s mo H. exact H.
Qed.

Lemma g_free_spec_k : forall X p F FS, mspec (own_k (fst p :: X) F FS) (g_free (Some p)) (fun _ => own_k X F FS).
Proof. intros X p F FS. unfold g_free. apply g_raw_free_spec_k. Qed.

Lemma g_free_o_spec_k : forall X o F FS, mspec (own_k (oblk o ++ X) F FS) (g_free o) (fun _ => own_k X F FS).
Proof.
  intros X [p|] F FS; [apply g_free_spec_k|]. unfold g_free. apply mspec_ret. intros s mo H. exact H.
Qed.

Section Handle.
Context {DS IS : Type}.
Context {ISI__ : ISInv IS}.
Variables (dblocks : DS -> list (gptr * Z)) (iblocks : IS -> list (gptr * Z)).
Variables (dsinv : bool -> DS -> Prop) (obound : gzst gptr DS IS -> Z).
Local Notation G := (gzst gptr DS IS).
Local Notation hblk := (hblk dblocks iblocks).

(** The handle invariant reads only the ghost. *)
Lemma h_ok_ghost : forall s s' f C, gs_fds s' = gs_fds s -> gs_fs s' = gs_fs s ->
  h_ok dsinv obound s f C -> h_ok dsinv obound s' f C.
Proof.
  intros s s' f C E1 E2 (HA & HM & HG). split; [exact HA|]. split; [exact HM|].
  intros g Eg. destruct (HG g Eg) as (H1 & H2 & H3 & H4 & H5). split; [exact H1|]. split; [exact H2|].
  (*          e3: [wr_roomb] no longer reads [only_fd] *)
  unfold h_file, flen, wr_roomb, rd_emptyb, rd_offb, gfd in *. rewrite E1, E2. auto.
Qed.

(** The message's block, apart from the rest. *)
Lemma hblk_split_msg : forall (g : G) Y,
  Permutation (hblk (Some g) ++ Y) (oblk (option_map fst (g_msg g)) ++ hblk (Some (set_msg None g)) ++ Y).
Proof.
  intros g Y. rewrite !hblk_eq.
  cbn [g_msg set_msg g_self g_size g_in g_out g_path g_strm option_map oblk app].
  do 4 (rewrite <- ?app_assoc; cbn [app]). apply ma_perm_mid.
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_error, gz_reset                                                        *)
(* ------------------------------------------------------------------------- *)

Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> Monad.M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> Monad.M GSt Z.
Variable i_init2 : Monad.M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> Monad.M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> Monad.M GSt Z.
Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate
                               i_reset i_end).

(** gz_error(state, err, msg): pc-deflate's [err_result], the message rule [msg_ok], no message when given none,
    and the handle's blocks owned as before with the message's block exchanged. *)
Lemma gz_error_m : forall Y (g : G) err msg F FS, msg_ok g ->
  (* msg_short (       , 2026-11-03): "path: msg" fits 79 bytes *)
  (forall bs, msg = Some bs -> zlen (snd (g_path g)) + zlen bs <= 77
                               /\ Forall (fun c => 0 < c < 256) (snd (g_path g)) /\ Forall (fun c => 0 < c < 256) bs) ->
  mspec (own_k (hblk (Some g) ++ Y) F FS) (gz_error gops g err msg)
        (fun g' s mo => own_k (hblk (Some g') ++ Y) F FS s mo /\ err_result g err g' /\ msg_ok g'
                        /\ (msg = None -> g_msg g' = None)).
Proof.
  intros Y g err msg F FS Hmo Hlen. unfold gz_error. cbn [gbind gret gfree gmalloc gzops].
  eapply mspec_bind with (Q1 := fun g1 s mo => own_k (hblk (Some g1) ++ Y) F FS s mo /\ g1 = set_msg None g).
  - destruct (g_msg g) as [[p bs]|] eqn:Em.
    + assert (Hne : g_err g <> Z_MEM_ERROR) by (intros E; pose proof (proj1 Hmo E) as E'; congruence).
      replace (negb (g_err g =? Z_MEM_ERROR)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hne); reflexivity).
      cbv iota. eapply mspec_seq.
      * eapply mspec_pre; [apply (g_free_spec_k (hblk (Some (set_msg None g)) ++ Y) p F FS)|].
        intros s mo H. eapply own_k_perm; [| exact H]. pose proof (hblk_split_msg g Y) as P. rewrite Em in P. exact P.
      * intros _. apply mspec_ret. intros s mo H. split; [exact H| reflexivity].
    + apply mspec_ret. intros s mo H. split; [exact H|].
      rewrite <- Em. symmetry. apply set_msg_same.
  - intros g1. apply mspec_pure. intros ->. cbv zeta.
    (* x.have kept (1.4, O5: a fatal error no longer clears it): the head as [set_have h] of the message-free
       handle, h = x.have *)
    assert (Eh : exists h, (h = 0 \/ h = x_have (g_x g))
                 /\ set_err err (set_msg None g) = set_err err (set_have h (set_msg None g))).
    { exists (x_have (g_x g)). split; [right; reflexivity|]. f_equal. symmetry.
      exact (set_have_same (set_msg None g)). }
    destruct Eh as (h & Hh & Eh). rewrite Eh. clear Eh.
    assert (Hb : forall e, hblk (Some (set_err e (set_have h (set_msg None g)))) = hblk (Some (set_msg None g)))
      by (intros e; rewrite !hblk_eq; reflexivity).
    assert (Her : forall e msg', (e = err \/ e = Z_MEM_ERROR) ->
                  err_result g err (set_msg msg' (set_err e (set_have h (set_msg None g))))).
    { intros e msg' He. exists h, e, msg'. split; [reflexivity|]. split; [exact He|].
      destruct Hh as [->| ->]; [left; reflexivity| right; reflexivity]. }
    destruct msg as [m|].
    + destruct (Z.eqb_spec err Z_MEM_ERROR) as [Emm|Emm].
      * apply mspec_ret. intros s mo H. rewrite Hb. split; [exact H|].
        split; [exact (Her err None (or_introl eq_refl))|].
        split; [split; [intros _; reflexivity| intros p bs E; discriminate E]| intros E; discriminate E].
      * eapply mspec_bind; [apply g_malloc_spec_k; unfold zlen; lia|]. intros [q|]; cbn beta iota.
        -- apply mspec_ret. intros s mo H. split.
           ++ eapply own_k_perm; [| exact H]. apply Permutation_sym.
              pose proof (hblk_split_msg (set_msg (Some (q, snd (g_path g) ++ [58; 32] ++ m))
                                                  (set_err err (set_have h (set_msg None g)))) Y) as P.
              cbn [g_msg set_msg option_map oblk fst] in P.
              assert (E3 : hblk (Some (set_msg None (set_msg (Some (q, snd (g_path g) ++ [58; 32] ++ m))
                                                            (set_err err (set_have h (set_msg None g))))))
                           = hblk (Some (set_msg None g))) by (rewrite !hblk_eq; reflexivity).
              rewrite E3 in P. exact P.
           ++ split; [exact (Her err _ (or_introl eq_refl))|].
              split; [split; [intros E; cbn [g_err set_msg set_err set_have set_x] in E; contradiction|]
                     | intros E; discriminate E].
              (* msg_short: "path: msg" *)
              intros p0 bs0 E. cbn [g_msg set_msg] in E. injection E as _ Eb. subst bs0.
              destruct (Hlen m eq_refl) as (HL & Fp & Fm). cbn [g_path set_err set_have set_msg]. split.
              ** unfold zlen in HL |- *. rewrite !length_app. cbn [length]. lia.
              ** apply Forall_app. split; [exact Fp|]. constructor; [lia|]. constructor; [lia| exact Fm].
        -- apply mspec_ret. intros s mo H. split.
           ++ assert (E3 : hblk (Some (set_err Z_MEM_ERROR (set_err err (set_have h (set_msg None g)))))
                           = hblk (Some (set_msg None g))) by (rewrite !hblk_eq; reflexivity).
              rewrite E3. exact H.
           ++ split; [exact (Her Z_MEM_ERROR None (or_intror eq_refl))|].
              split; [split; [intros _; reflexivity| intros p bs E; discriminate E]| intros E; discriminate E].
    + apply mspec_ret. intros s mo H. rewrite Hb. split; [exact H|].
      split; [exact (Her err None (or_introl eq_refl))|].
      split; [split; [intros _; reflexivity| intros p bs E; discriminate E]| intros _; reflexivity].
Qed.

(** gz_reset(state): the reset fields, then gz_error(state, Z_OK, NULL), then x.pos and avail_in cleared. *)
Lemma gz_reset_m : forall Y (g : G) F FS, msg_ok g ->
  mspec (own_k (hblk (Some g) ++ Y) F FS) (gz_reset gops g)
        (fun g' s mo => own_k (hblk (Some g') ++ Y) F FS s mo
           /\ exists g4, err_result (set_skip14 0 (set_again 0
                                       (if g_mode g =? GZ_READ
                                        then set_junk (-1) (set_how LOOK (set_eof 0 (set_past 0 (set_have 0 g))))
                                        else set_reset 0 (set_past 0 (set_have 0 g))))) Z_OK g4
                         /\ msg_ok g4 /\ g_msg g4 = None /\ g' = set_ain 0 (set_pos 0 g4)).
Proof.
  (* 1.4 (gzlib.c 1.4 l.69-84): past cleared in both modes, junk = -1 when reading, again = 0, skip = 0 *)
  intros Y g F FS Hmo. unfold gz_reset. cbv zeta. cbn [gbind gret gzops].
  set (g3 := set_skip14 0 (set_again 0
               (if g_mode (set_past 0 (set_have 0 g)) =? GZ_READ
                then set_junk (-1) (set_how LOOK (set_eof 0 (set_past 0 (set_have 0 g))))
                else set_reset 0 (set_past 0 (set_have 0 g))))).
  assert (Eb : hblk (Some g3) = hblk (Some g))
    by (unfold g3; destruct (g_mode (set_past 0 (set_have 0 g)) =? GZ_READ); rewrite !hblk_eq; reflexivity).
  assert (Hm3 : msg_ok g3)
    by (unfold g3, msg_ok in *; destruct (g_mode (set_past 0 (set_have 0 g)) =? GZ_READ); exact Hmo).
  eapply mspec_bind;
    [eapply mspec_pre; [exact (gz_error_m Y g3 Z_OK None F FS Hm3 (fun bs E => ltac:(discriminate E)))
                       | intros s mo H; rewrite Eb; exact H]|].
  intros g4. apply mspec_ret. intros s mo (H & Her & Hm4 & Hn4). split.
  - assert (E : hblk (Some (set_ain 0 (set_pos 0 g4))) = hblk (Some g4)) by (rewrite !hblk_eq; reflexivity).
    rewrite E. exact H.
  - exists g4. split; [exact Her|]. split; [exact Hm4|]. split; [exact (Hn4 eq_refl)| reflexivity].
Qed.

End Handle.
End WithCeiling.
