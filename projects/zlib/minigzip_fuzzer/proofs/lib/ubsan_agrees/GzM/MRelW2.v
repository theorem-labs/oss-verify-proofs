(** * GzM.MRelW2 — MRelW's second half (gz_zero, gz_write): Section Write from rcW1 on; split from MRelW
    under the 5-minute rule.  MRelW re-exports both halves.

    zlib 1.4 (B1,             , 2026-11-12): the rows follow Gz/GzWrite's 1.4 operations.  gz_zero and its loop
    read the pending skip from the handle (no [len]); gz_wbuf_loop / gz_wdir_loop answer [option Z] (the bytes
    left after a failed gz_comp); gz_wdir_loop counts only what gz_comp consumed and gz_write points next_in back
    at [in] after it.  Statement changes are listed in              *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzWrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.GzM Require Import MRel MRelO.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.GzM Require Import MRelW1.
Import ListNotations.
Local Open Scope Z_scope.

Section Write.
Context {M1 M2 : Type -> Type} {p1 p2 DS1 DS2 IS1 IS2 : Type}.
Context {ops1 : gz_ops M1 p1 DS1 IS1} {ops2 : gz_ops M2 p2 DS2 IS2}.
Context {RD : DS1 -> DS2 -> Prop} {RI : IS1 -> IS2 -> Prop}.
Context {RM : forall A B, (A -> B -> Prop) -> M1 A -> M2 B -> Prop}.
Arguments RM {A B}.
Variable RH : RelHyps ops1 ops2 RD RI (@RM).
Variable gfuel : nat.
Local Notation G1 := (gzst p1 DS1 IS1).
Local Notation G2 := (gzst p2 DS2 IS2).
Local Notation RG := (RG RD RI).

(** next_in points into a caller's buffer only with no input pending (true between API calls: gz_write's large
    writes end with deflate having used all of it).  Small writes need it: they append at next_in + avail_in. *)
Local Notation UOK g := (in_user g = true -> s_ain (g_strm g) = 0).
(** ... and input pending in [in] starts at its start (gzprintf compresses [in]'s first [size] bytes and moves the
    rest down from [in + size]).  A gz_comp short of Z_FINISH leaves no input pending, so the next write resets
    next_in to [in]; only a failed one leaves next_in past the start with input after it. *)
Local Notation ZOK g := (zok g).

(** The calls rules so far, with their side goals. *)
Local Ltac rcW0 :=
  let H := rh_of in
  first [ apply (rh_free _ _ _ _ _ H) | apply (rh_i_init2 _ _ _ _ _ H)
        | eapply (W_malloc H); rsideW | eapply (W_fresh H); rsideW | eapply (W_write H); rsideW
        | eapply (W_lseek H); rsideW | eapply (W_close H); rsideW | eapply (W_d_init2 H); rsideW
        | apply (rh_d_end _ _ _ _ _ H); assumption | apply (rh_i_end _ _ _ _ _ H); assumption
        | eapply (R_c_write H); rsideW | eapply (R_c_read H); rsideW | eapply (R_c_lseek H); rsideW
        | eapply (R_c_close H); rsideW | eapply (R_c_open H); rsideW
        | match goal with |- _ (gz_error _ _ ?e _) _ =>
            let Hn := fresh "Hn" in assert (Hn : e <> Z_OK) by rerr_ne;
            eapply (R_gz_error_ne H); [rsideW | rsideW | rsideW | exact Hn]
          end
        | eapply (R_gz_error_f H); rsideW | eapply (R_gz_reset H); rsideW ].

Local Ltac rcW1 :=
  first [rcW0 | eapply (R_gz_init RH); rsideW | eapply (R_gz_comp_nf RH gfuel); rsideW
        | eapply (R_gz_comp RH gfuel); rsideW].

(** zlib 1.4: a side goal about a state the walker built (a setter chain over a call's result): the rule's own
    solver first, then the setters reduced and arithmetic. *)
Local Ltac rsz := first [ rsideW | (gsimp; rarith) | (autorewrite with gzu gzv; gsimp; rarith) | rnu | rins ].

(** zlib 1.4: after a gz_comp that did not fail, nothing is pending (wherever next_in points). *)
Local Ltac rain0 :=
  repeat match goal with
  | HC : zlen (in_avail ?a) = 0, HR : MRel.RG _ _ ?a _ |- _ =>
      lazymatch goal with _ : s_ain (g_strm a) = 0 |- _ => fail | _ => idtac end;
      pose proof (ain_of_avail0 a (rg_wf _ _ _ _ HR) HC)
  end.

(** [zin] of a setter chain over a state whose [in] the context names. *)
Local Ltac rzin14 :=
  unfold zin in *; let i := fresh "i" in let Hi := fresh "Hi" in intros i Hi; gsimp;
  do 6 (try match goal with H : g_in ?a = _ |- context [g_in ?a] => rewrite H end);
  simpl;
  first [ apply nth_lput_zrep0; lia
        | match goal with Zh : forall j, _ -> nth j (b_data (g_in ?x)) 0 = 0 |- nth _ (b_data (g_in ?x)) 0 = 0 =>
            apply Zh; lia end ].

(** gz_zero's loop: zeros at the start of [in] (written in the first round, reused after: gz_comp keeps [in] and
    the pending skip, so a later round's chunk is no longer than the first's). *)
Lemma R_gz_zero_loop : forall n (g1 : G1) (g2 : G2) first kb, RG g1 g2 -> g_mode g1 <> GZ_READ ->
  0 < g_size g1 -> (first = false -> Z.min (g_size g1) (g_skip g1) <= kb /\ zin g1 kb /\ zin g2 kb) ->
  RM (fun r1 r2 => Rgz RG r1 r2 /\ g_mode (fst r1) = g_mode g1 /\ (snd r1 <> -1 -> UOK g1 -> UOK (fst r1))
                   /\ (snd r1 = -1 -> g_err (fst r1) <> Z_OK) /\ g_size (fst r1) = g_size g1
                   /\ (snd r1 <> -1 -> ZOK g1 -> ZOK (fst r1)) /\ in_user (fst r1) = false /\ ins (fst r1))
     (gz_zero_loop ops1 gfuel n g1 first) (gz_zero_loop ops2 gfuel n g2 first).
Proof.
  induction n as [|n IH]; intros g1 g2 first kb H Hm Hs Hz; cbn [gz_zero_loop].
  - runr.
  - destruct first.
    + rwalk rcW1 nrm_W.
      all: repeat match goal with Hc : g_size _ <> 0 -> _ |- _ => specialize (Hc ltac:(simpl; lia)) end; rhyp.
      all: rtests; rmp; rhyp; rain0.
      all: try (eapply (rh_mono _ _ _ _ _ RH);
                [ first [ eapply (IH _ _ _ (g_size g1));
                          [rsz | rsz | rsz | intros _; split; [gsimp; rarith | split; rzin14]]
                        | eapply (IH _ _ _ (g_skip g1));
                          [rsz | rsz | rsz | intros _; split; [gsimp; rarith | split; rzin14]] ]
                | intros ? ? ?; rhyp; try rfinW ]).
      all: try rfinW; rdone.
    + destruct (Hz eq_refl) as (Hk & Z1 & Z2).
      rwalk rcW1 nrm_W.
      all: repeat match goal with Hc : g_size _ <> 0 -> _ |- _ => specialize (Hc ltac:(simpl; lia)) end; rhyp.
      all: rtests; rmp; rhyp; rain0.
      all: try (eapply (rh_mono _ _ _ _ _ RH);
                [ eapply (IH _ _ _ kb); [rsz | rsz | rsz | intros _; split; [gsimp; rarith | split; rzin14]]
                | intros ? ? ?; rhyp; try rfinW ]).
      all: try rfinW; rdone.
Qed.

(** gz_zero: allocate if nothing is, compress what is pending, then the zeros. *)
Lemma R_gz_zero : forall (g1 : G1) (g2 : G2), RG g1 g2 -> g_mode g1 <> GZ_READ ->
  RM (fun r1 r2 => Rgz RG r1 r2 /\ g_mode (fst r1) = g_mode g1 /\ (snd r1 <> -1 -> UOK g1 -> UOK (fst r1))
                   /\ (snd r1 = -1 -> g_err (fst r1) <> Z_OK) /\ (g_size g1 <> 0 -> g_size (fst r1) = g_size g1)
                   /\ (snd r1 <> -1 -> ZOK g1 -> ZOK (fst r1))
                   /\ (in_user g1 = false -> in_user (fst r1) = false) /\ (ins g1 -> ins (fst r1)))
     (gz_zero ops1 gfuel g1) (gz_zero ops2 gfuel g2).
Proof.
  intros g1 g2 H Hm. unfold gz_zero.
  rwalk rcW1 nrm_W.
  all: repeat match goal with Hc : _ <> _ -> _ |- _ => specialize (Hc ltac:(simpl; lia)) end; rhyp.
  all: try (eapply (rh_mono _ _ _ _ _ RH);
            [ eapply (R_gz_zero_loop _ _ _ _ 0); [rsideW | rsideW | rsideW | intros Hf; discriminate]
            | intros ? ? ?; rhyp; try rfinW ]).
  all: try rfinW; rdone.
Qed.

(** A pending seek: its zeros.  zlib 1.4: the test is on the pending skip itself (the ghost [g_seek] follows it). *)
Lemma R_gz_seek_pending : forall (g1 : G1) (g2 : G2), RG g1 g2 -> g_mode g1 <> GZ_READ ->
  RM (fun r1 r2 => Rgz RG r1 r2 /\ g_mode (fst r1) = g_mode g1 /\ (snd r1 <> -1 -> UOK g1 -> UOK (fst r1))
                   /\ (snd r1 = -1 -> g_err (fst r1) <> Z_OK) /\ (g_size g1 <> 0 -> g_size (fst r1) = g_size g1)
                   /\ (snd r1 <> -1 -> ZOK g1 -> ZOK (fst r1))
                   /\ (g_skip g1 = 0 -> ain0 g1 -> ain0 (fst r1))
                   /\ (in_user g1 = false -> in_user (fst r1) = false) /\ (ins g1 -> ins (fst r1)))
     (gz_seek_pending ops1 gfuel g1) (gz_seek_pending ops2 gfuel g2).
Proof.
  intros g1 g2 H Hm. unfold gz_seek_pending.
  rwalk ltac:(first [rcW1 | eapply R_gz_zero; rsideW]) nrm_W.
  all: try rfinW; rdone.
Qed.

(** [UOK] of a state the walker reached, from the facts in the context. *)
Local Ltac ruok :=
  let Hu := fresh "Hu" in intro Hu; rtests; rspec_with rprem2; rhyp; rmp;
  first [assumption | rarith | congruence].
(** A call rule's side goal, also from the implications in the context. *)
Local Ltac rsideW2 :=
  first [ rsideW | rtests; rspec_with rprem2; rhyp; rmp; first [assumption | rarith | req] ].

(** zlib 1.4: the loops answer [option Z]; the walker's facts on [None] / [Some _] answers, by cases. *)
Local Ltac ropt :=
  repeat match goal with
  | Hc : Some _ <> None -> _ |- _ => specialize (Hc ltac:(discriminate))
  | Hc : None = None -> _ |- _ => specialize (Hc eq_refl)
  | Hc : @None ?A <> None -> _ |- _ => clear Hc
  | Hc : Some _ = None -> _ |- _ => clear Hc
  end.

(** Small writes: the caller's bytes appended to the pending input in [in], compressed whenever it fills. *)
Lemma R_gz_wbuf_loop : forall n (g1 : G1) (g2 : G2) buf len, RG g1 g2 -> g_mode g1 <> GZ_READ ->
  0 < g_size g1 -> 0 <= len <= zlen buf -> UOK g1 -> ins g1 ->
  RM (fun r1 r2 => Rgz RG r1 r2 /\ g_mode (fst r1) = g_mode g1
                   /\ in_user (fst r1) = false /\ ins (fst r1) /\ (snd r1 <> None -> g_err (fst r1) <> Z_OK))
     (gz_wbuf_loop ops1 gfuel n g1 buf len) (gz_wbuf_loop ops2 gfuel n g2 buf len).
Proof.
  induction n as [|n IH]; intros g1 g2 buf len H Hm Hs Hl HU HI; cbn [gz_wbuf_loop].
  - runr.
  - pose proof (rg_wf _ _ _ _ H) as W.
    destruct (in_user g1) eqn:Eu.
    + (* next_in in a caller's buffer: no input is pending, so it moves to [in] *)
      assert (Ea : s_ain (g_strm g1) = 0) by (apply HU; reflexivity).
      cbv zeta. rsync. rewrite Ea. cbn [Z.eqb].
      rwalk rcW1 nrm_W.
      all: repeat match goal with Hc : g_size _ <> 0 -> _ |- _ => specialize (Hc ltac:(simpl; lia)) end; rhyp.
      all: try (eapply (rh_mono _ _ _ _ _ RH);
                [ eapply IH; [rsideW | rsideW | rsideW | rsideW | ruok | rins]
                | intros ? ? ?; rhyp; try rfinW ]).
      all: try rfinW; rdone.
    + (* zlib 1.4 (B1): the bound by size is the row's [ins], not WF's *)
      pose proof (in_off_soff _ Eu) as Eos. pose proof (proj1 (in_room _ W Eu)) as Hr0.
      assert (Hr : 0 <= in_off g1 /\ in_off g1 + s_ain (g_strm g1) <= g_size g1)
        by (split; [exact Hr0 | rewrite Eos; exact HI]).
      cbv zeta. rsync. destruct (s_ain (g_strm g1) =? 0) eqn:Ea0; cbv iota.
      all: rwalk rcW1 nrm_W.
      all: repeat match goal with Hc : g_size _ <> 0 -> _ |- _ => specialize (Hc ltac:(simpl; lia)) end; rhyp.
      all: try (eapply (rh_mono _ _ _ _ _ RH);
                [ eapply IH; [rsideW | rsideW | rsideW | rsideW | ruok | rins]
                | intros ? ? ?; rhyp; try rfinW ]).
      all: try rfinW; rdone.
Qed.

(** After a large write's round: where next_in is and in which list (deflate's advance keeps [ssig]). *)
Local Ltac wdir_sig :=
  repeat match goal with
  | HS : ssig ?a = ssig _ |- _ =>
      let E1 := fresh "E1" in let E2 := fresh "E2" in
      autorewrite with gzv in HS; unfold ssig in HS; injection HS as E1 E2; simpl in E1
  end.
(** A premise of the next round, on the state [set_pos _ a]. *)
Local Ltac wdir_side :=
  first [ rsideW
        | autorewrite with gzv in *; gsimp;
          repeat match goal with |- context [ubuf (set_pos ?p ?x)] => change (ubuf (set_pos p x)) with (ubuf x) end;
          repeat match goal with E : ubuf ?x = _ |- context [ubuf ?x] => rewrite E end;
          first [assumption | congruence | rarith] ].

(** Large writes: compress straight from the caller's buffer, at most UINT_MAX bytes a round.  zlib 1.4: a round
    that did not fail used all of its chunk; a failed one points next_in back at [in] with nothing pending. *)
Lemma R_gz_wdir_loop : forall n (g1 : G1) (g2 : G2) len, RG g1 g2 -> g_mode g1 <> GZ_READ ->
  0 < g_size g1 -> in_user g1 = true -> 0 <= len < 2 ^ 31 -> soff g1 + len <= zlen (ubuf g1) ->
  RM (fun r1 r2 => Rgz RG r1 r2 /\ g_mode (fst r1) = g_mode g1
                   /\ (snd r1 = None -> s_ain (g_strm (fst r1)) = 0) /\ (snd r1 <> None -> g_err (fst r1) <> Z_OK)
                   /\ (snd r1 <> None -> in_user (fst r1) = false) /\ (snd r1 <> None -> ins (fst r1)))
     (gz_wdir_loop ops1 gfuel n g1 len) (gz_wdir_loop ops2 gfuel n g2 len).
Proof.
  induction n as [|n IH]; intros g1 g2 len H Hm Hs Hu1 Hl Hb; cbn [gz_wdir_loop].
  - runr.
  - pose proof (soff_nonneg _ (rg_wf _ _ _ _ H)) as Ho.
    rwalk rcW1 nrm_W.
    all: repeat match goal with Hc : g_size _ <> 0 -> _ |- _ => specialize (Hc ltac:(simpl; lia)) end; rhyp.
    all: rtests; rspec; rmp; rain0; wdir_sig.
    all: try (eapply (rh_mono _ _ _ _ _ RH);
              [ eapply IH; [wdir_side | wdir_side | wdir_side | wdir_side | wdir_side | wdir_side]
              | intros ? ? ?; rhyp; ropt; try rfinW ]).
    all: try rfinW; rdone.
Qed.

(** What gz_write gives (zlib 1.4): next_in points into [in] on every exit. *)
Local Notation Rwrite g1 := (fun (r1 : G1 * Z) (r2 : G2 * Z) =>
  Rgz RG r1 r2 /\ g_mode (fst r1) = g_mode g1 /\ in_user (fst r1) = false /\ ins (fst r1)).

(** After the pending seek: small writes into [in], or large ones from the caller's buffer. *)
Lemma R_gzw_tail : forall (g1 : G1) (g2 : G2) buf len, RG g1 g2 -> g_mode g1 <> GZ_READ -> 0 < g_size g1 ->
  in_user g1 = false -> ins g1 -> 0 <= len <= zlen buf -> len < 2 ^ 31 ->
  RM (Rwrite g1) (gzw_tail ops1 gfuel g1 buf len) (gzw_tail ops2 gfuel g2 buf len).
Proof.
  intros g1 g2 buf len H Hm Hs Hnu HI Hl Hl31. unfold gzw_tail.
  rwalk ltac:(first [ rcW1
                    | eapply R_gz_wbuf_loop; [rsideW2 | rsideW2 | rsideW2 | rsideW2 | ruok | first [rsideW2 | rins]]
                    | eapply R_gz_wdir_loop; rsideW2 ]) nrm_W.
  (* zlib 1.4: the loops' [option Z] answers, by cases; then their facts *)
  all: repeat match goal with |- context [match ?fl with None => _ | Some _ => _ end] => is_var fl; destruct fl end.
  all: rhyp; ropt; rtests; rspec; rmp.
  all: try rfinW; rdone.
Qed.

(** gz_write: allocate, the pending seek, then its tail. *)
Lemma R_gz_write : forall (g1 : G1) (g2 : G2) buf len, RG g1 g2 -> g_mode g1 <> GZ_READ -> in_user g1 = false ->
  ins g1 -> 0 <= len <= zlen buf -> len < 2 ^ 31 ->
  RM (Rwrite g1) (gz_write ops1 gfuel g1 buf len) (gz_write ops2 gfuel g2 buf len).
Proof.
  intros g1 g2 buf len H Hm Hnu HI Hl Hl31. rewrite (gz_write_tail ops1), (gz_write_tail ops2).
  rwalk ltac:(first [ rcW1 | eapply R_gz_seek_pending; rsideW
                    | eapply R_gzw_tail; [rsideW | rsideW2 | rsideW2 | first [rsideW2 | rnu] | first [rsideW2 | rins]
                                         | rsideW | rsideW] ]) nrm_W.
  all: try rfinW; rdone.
Qed.

(** The API's first test, on related handles. *)
Lemma not_writing_rg : forall (g1 : G1) (g2 : G2), RG g1 g2 -> not_writing g2 = not_writing g1.
Proof.
  intros g1 g2 H. unfold not_writing.
  rewrite <- (rc_mode _ _ (rg_c _ _ _ _ H)), <- (rc_err _ _ (rg_c _ _ _ _ H)), <- (rc_again _ _ (rg_c _ _ _ _ H)).
  reflexivity.
Qed.

(** zlib 1.4 (B1, 2026-11-12): a write handle is written to with no error set, or after a stall ([again]). *)
Lemma not_writing_false : forall (g : G1), not_writing g = false ->
  g_mode g = GZ_WRITE /\ (g_err g = Z_OK \/ g_again g <> 0).
Proof.
  intros g E. unfold not_writing in E. apply orb_false_iff in E as [E1 E2].
  apply negb_false_iff, Z.eqb_eq in E1. split; [exact E1|].
  apply andb_false_iff in E2 as [E2|E2].
  - left. apply negb_false_iff, Z.eqb_eq in E2. exact E2.
  - right. apply Z.eqb_neq in E2. exact E2.
Qed.

End Write.
