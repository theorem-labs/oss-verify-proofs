(** * GzM.MRelR — the related runs of Gz/GzRead's internals, part 4 of 4 (learnings-courier, 2026-10-21; E0's SOUND,
    read side)

    gz_decomp, gz_fetch, gz_skip, gz_skip_pending and gz_read.  The file was split under the 5-minute per-file rule:
    GzM/MRelR0 holds the definitions ([RK]), the buffer rules, the tactics and gz_error .. gz_look; GzM/MRelRDt and
    GzM/MRelRDf hold gz_decomp's inflate loop at each value of [user], joined here.  This file re-exports the three, so
    its importers see one module as before.

    zlib 1.4 (B2, 2026-11-12), over        's 1.4 Gz/GzRead: gz_decomp sets x.have / x.next after a failure too;
    gz_fetch's COPY arm cannot fail (no read fails: GzM/MRelR0's [R_c_read1]); gz_skip reads the pending skip from the
    handle; gz_read's loop answers the length still wanted.

    minigzip (             S1, 2026-11-12), over S2's g7 Gz/GzRead: a read may answer an errno (never EAGAIN), so
    gz_fetch's COPY arm CAN fail: with no byte read it answers -1 and leaves x.have = 0 (GzM/MRelR0's
    [RG_load_fail]); with bytes read the model is [unr] on both sides (g7).  The statements here are the donor's. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.GzM Require Import MRel MRelU MRelO MRelW.
Import ListNotations.
Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.GzM Require Export MRelR0 MRelRDt MRelRDf.

Section Read.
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

(** MRelR0's section-local call tactics, with its lemmas' section arguments. *)
Local Ltac rcRk :=
  first [ match goal with |- _ (gz_error _ _ ?e _) _ =>
            let Hn := fresh "Hn" in assert (Hn : e <> Z_OK) by rerr_ne;
            eapply (R_gz_error_kne RH); [rsideR | rsideR | rsideR | exact Hn]
          end
        | eapply (R_gz_error_kf RH); rsideR
        | rcR0 ].
Local Ltac rcR1 :=
  first [ eapply (W_fresh_len RH); rsideR | rcRk | eapply (R_gz_avail RH gfuel); [rsideR | rkR | rsideR] ].

(** What the inflate loop keeps: avail_out goes down and stays non-negative; to [out], next_out moves up by what
    avail_out lost; x.have is kept or dropped to 0 (by gz_error). *)
Local Notation DFR user g h := (0 <= s_aout (g_strm h) <= s_aout (g_strm g)
  /\ (user = false -> s_nout (g_strm h) + s_aout (g_strm h) = s_nout (g_strm g) + s_aout (g_strm g))
  /\ (x_have (g_x h) = x_have (g_x g) \/ x_have (g_x h) = 0)).

Local Notation RDL g1 user := (fun r1 r2 => Rprod (Rprod RG eq) eq r1 r2 /\ RK (fst (fst r1))
  /\ g_mode (fst (fst r1)) = g_mode g1 /\ g_size (fst (fst r1)) = g_size g1
  /\ DFR user g1 (fst (fst r1))).

(** The inflate loop of gz_decomp, to [out] or to the caller's buffer: the two cases' files. *)
Lemma R_gz_decomp_loop : forall n (g1 : G1) (g2 : G2) user acc had rprev, RG g1 g2 -> RK g1 ->
  g_mode g1 = GZ_READ -> 0 <= s_aout (g_strm g1) ->
  RM (RDL g1 user) (gz_decomp_loop ops1 gfuel n g1 user acc had rprev)
     (gz_decomp_loop ops2 gfuel n g2 user acc had rprev).
Proof.
  intros n g1 g2 [|] acc had rprev H K Hm Ha;
    [exact (R_gz_decomp_loop_t RH gfuel n g1 g2 acc had rprev H K Hm Ha)
    | exact (R_gz_decomp_loop_f RH gfuel n g1 g2 acc had rprev H K Hm Ha)].
Qed.

Lemma set_have_have : forall {ptr DS IS} (g : gzst ptr DS IS) a b, set_have a (set_have b g) = set_have a g.
Proof. reflexivity. Qed.
Lemma set_have_how : forall {ptr DS IS} (g : gzst ptr DS IS) a b v,
  set_have a (set_how v (set_have b g)) = set_how v (set_have a g).
Proof. reflexivity. Qed.
(** zlib 1.4: a completed stream also clears [junk]. *)
Lemma set_have_how_junk : forall {ptr DS IS} (g : gzst ptr DS IS) a b v j,
  set_have a (set_how v (set_junk j (set_have b g))) = set_how v (set_junk j (set_have a g)).
Proof. reflexivity. Qed.

(** gz_decomp: to [out] ([user = false]) its window is what inflate wrote; to the caller's buffer ([user = true])
    x.have counts the bytes returned, and [out] is not read there (gz_read drops x.have at once).  zlib 1.4: also
    after a failure (the loop breaks, and x.have / x.next are set all the same). *)
Lemma R_gz_decomp : forall (g1 : G1) (g2 : G2) user, RG g1 g2 -> RK g1 -> g_mode g1 = GZ_READ ->
  0 <= s_aout (g_strm g1) -> (user = false -> s_aout (g_strm g1) <= 2 * g_size g1) ->
  (user = true -> x_have (g_x g1) = 0) ->
  RM (fun r1 r2 => (if user then RG (set_have 0 (fst (fst r1))) (set_have 0 (fst (fst r2)))
                                 /\ g_x (fst (fst r1)) = g_x (fst (fst r2))
                    else RG (fst (fst r1)) (fst (fst r2)))
                   /\ snd (fst r1) = snd (fst r2) /\ snd r1 = snd r2 /\ RK (fst (fst r1))
                   /\ g_mode (fst (fst r1)) = g_mode g1 /\ g_size (fst (fst r1)) = g_size g1
                   /\ (user = true -> 0 <= x_have (g_x (fst (fst r1))) <= s_aout (g_strm g1)))
     (gz_decomp ops1 gfuel g1 user) (gz_decomp ops2 gfuel g2 user).
Proof.
  intros g1 g2 user H K Hm Ha Hf Ht. unfold gz_decomp. cbv zeta.
  rewrite <- (rc_aout _ _ (rg_c _ _ _ _ H)).
  apply (rh_bind _ _ _ _ _ RH _ _ _ _ (RDL g1 user)).
  { apply R_gz_decomp_loop; assumption. }
  intros [[s1 acc1] r1] [[s2 acc2] r2] HR. cbv beta iota.
  destruct HR as (HP & Ks & Ems & Ezs & Hao & Hsum & Hhv). unfold Rprod in HP. cbn [fst snd] in *.
  destruct HP as [[Hs Eacc] Er]. subst acc2 r2.
  rewrite <- (rc_aout _ _ (rg_c _ _ _ _ Hs)).
  pose proof (wf_nout _ (rg_wf _ _ _ _ H)) as Hn0.
  pose proof (rc_x _ _ (rg_c _ _ _ _ Hs)) as Ex.
  destruct user.
  - (* to the caller's buffer *)
    destruct (r1 =? Z_STREAM_END); rret; cbv beta; cbn [fst snd].
    + split; [split|].
      * rewrite !set_have_how_junk.
        apply RG_how; [apply RG_junk; [apply RG_have0; exact Hs | reflexivity] | reflexivity].
      * gsimp. rewrite Ex. reflexivity.
      * repeat match goal with |- _ /\ _ => split end;
          first [reflexivity | (gsimp; assumption) | rkR | (intros _; gsimp; lia)].
    + split; [split|].
      * rewrite !set_have_have. apply RG_have0. exact Hs.
      * gsimp. rewrite Ex. reflexivity.
      * repeat match goal with |- _ /\ _ => split end;
          first [reflexivity | (gsimp; assumption) | rkR | (intros _; gsimp; lia)].
  - (* to [out] *)
    specialize (Hsum eq_refl). specialize (Hf eq_refl).
    destruct (r1 =? Z_STREAM_END); rret; cbv beta; cbn [fst snd].
    + split; [| repeat match goal with |- _ /\ _ => split end;
                first [reflexivity | (gsimp; assumption) | rkR | intros E; discriminate]].
      apply RG_how; [| reflexivity]. apply RG_junk; [| reflexivity].
      apply RG_win; try assumption; gsimp; try reflexivity;
        try (rewrite (rc_nout _ _ (rg_c _ _ _ _ Hs)); reflexivity); try lia.
    + split; [| repeat match goal with |- _ /\ _ => split end;
                first [reflexivity | (gsimp; assumption) | rkR | intros E; discriminate]].
      apply RG_win; try assumption; gsimp; try reflexivity;
        try (rewrite (rc_nout _ _ (rg_c _ _ _ _ Hs)); reflexivity); try lia.
Qed.

Local Ltac rcR3 :=
  first [ rcR1
        | eapply (R_gz_look RH gfuel); [rsideR | rkR | rsideR]
        | eapply (R_gz_load RH gfuel); rsideR
        | eapply R_gz_decomp; [ first [rsideR | (idtac "DECOMP P1"; fail)]
                              | first [rkR | (idtac "DECOMP P2"; fail)]
                              | first [rsideR | (idtac "DECOMP P3"; fail)]
                              | first [rsideR | (idtac "DECOMP P4"; fail)]
                              | first [rsideR | (idtac "DECOMP P5"; fail)]
                              | first [rsideR | (idtac "DECOMP P6"; fail)] ] ].

(** gz_fetch's loop: look, copy or decompress until there is output or the input is used up. *)
Lemma R_gz_fetch_loop : forall n (g1 : G1) (g2 : G2), RG g1 g2 -> RK g1 -> g_mode g1 = GZ_READ ->
  RM (fun r1 r2 => Rgz RG r1 r2 /\ RK (fst r1) /\ g_mode (fst r1) = g_mode g1 /\ (0 < g_size g1 -> 0 < g_size (fst r1)))
     (gz_fetch_loop ops1 gfuel n g1) (gz_fetch_loop ops2 gfuel n g2).
Proof.
  induction n as [|n IH]; intros g1 g2 H K Hm; cbn [gz_fetch_loop].
  - runr.
  - rwalk ltac:(first [rcR3 | eapply IH; [rsideR | rkR | rsideR]]) nrm0.
    all: try rfinK.
    all: rdbg.
Qed.

(** gz_fetch (zlib 1.4): nothing more is fetched after a serious error, unless the handle is stalled. *)
Lemma R_gz_fetch : forall (g1 : G1) (g2 : G2), RG g1 g2 -> RK g1 -> g_mode g1 = GZ_READ ->
  RM (fun r1 r2 => Rgz RG r1 r2 /\ RK (fst r1) /\ g_mode (fst r1) = g_mode g1 /\ (0 < g_size g1 -> 0 < g_size (fst r1)))
     (gz_fetch ops1 gfuel g1) (gz_fetch ops2 gfuel g2).
Proof.
  intros g1 g2 H K Hm. unfold gz_fetch.
  rewrite <- (rc_err _ _ (rg_c _ _ _ _ H)), <- (rc_again _ _ (rg_c _ _ _ _ H)).
  destruct (negb ((g_err g1 =? Z_OK) || (g_err g1 =? Z_BUF_ERROR)) && (g_again g1 =? 0)).
  - rret. cbv beta. cbn [fst snd]. split; [split; [exact H | reflexivity]|].
    split; [exact K | split; [reflexivity | intros Hs; exact Hs]].
  - apply R_gz_fetch_loop; assumption.
Qed.

Local Ltac rcR4 := first [ rcR3 | eapply R_gz_fetch; [rsideR | rkR | rsideR] ].

(** gz_skip's loop (zlib 1.4): skip the handle's pending [skip] uncompressed bytes, or to the end of the file. *)
Lemma R_gz_skip_loop : forall n (g1 : G1) (g2 : G2), RG g1 g2 -> RK g1 -> g_mode g1 = GZ_READ ->
  RM (fun r1 r2 => Rgz RG r1 r2 /\ RK (fst r1) /\ g_mode (fst r1) = g_mode g1 /\ (0 < g_size g1 -> 0 < g_size (fst r1)))
     (gz_skip_loop ops1 gfuel n g1) (gz_skip_loop ops2 gfuel n g2).
Proof.
  induction n as [|n IH]; intros g1 g2 H K Hm; cbn [gz_skip_loop]; unfold gz_skip_have; cbv zeta.
  - runr.
  - rwalk ltac:(first [rcR4 | eapply IH; [rsideR | rkR | rsideR]]) nrm0.
    all: try rfinK.
    all: rdbg.
Qed.

Lemma R_gz_skip : forall (g1 : G1) (g2 : G2), RG g1 g2 -> RK g1 -> g_mode g1 = GZ_READ ->
  RM (fun r1 r2 => Rgz RG r1 r2 /\ RK (fst r1) /\ g_mode (fst r1) = g_mode g1 /\ (0 < g_size g1 -> 0 < g_size (fst r1)))
     (gz_skip ops1 gfuel g1) (gz_skip ops2 gfuel g2).
Proof. intros g1 g2 H K Hm. unfold gz_skip. apply R_gz_skip_loop; assumption. Qed.

(** A pending skip (zlib 1.4: [skip <> 0]): skip forward. *)
Lemma R_gz_skip_pending : forall (g1 : G1) (g2 : G2), RG g1 g2 -> RK g1 -> g_mode g1 = GZ_READ ->
  RM (fun r1 r2 => Rgz RG r1 r2 /\ RK (fst r1) /\ g_mode (fst r1) = g_mode g1 /\ (0 < g_size g1 -> 0 < g_size (fst r1)))
     (gz_skip_pending ops1 gfuel g1) (gz_skip_pending ops2 gfuel g2).
Proof.
  intros g1 g2 H K Hm. unfold gz_skip_pending.
  rwalk ltac:(first [rcR4 | eapply R_gz_skip; [rsideR | rkR | rsideR]]) nrm0.
  all: try rfinK.
  all: rdbg.
Qed.

Local Ltac rcR5 := first [ rcR4 | eapply R_gz_skip_pending; [rsideR | rkR | rsideR] ].

(** gz_read's loop: copy from [out], fetch, or read / decompress straight into the caller's buffer; the bytes
    delivered are the same on both sides, and (zlib 1.4) so is the length still wanted. *)
Lemma R_gz_read_loop : forall n (g1 : G1) (g2 : G2) len acc1 acc2, acc1 = acc2 -> RG g1 g2 -> RK g1 ->
  g_mode g1 = GZ_READ -> 0 < len ->
  RM (fun r1 r2 => Rprod (Rprod RG eq) eq r1 r2 /\ RK (fst (fst r1)) /\ g_mode (fst (fst r1)) = g_mode g1)
     (gz_read_loop ops1 gfuel n g1 len acc1) (gz_read_loop ops2 gfuel n g2 len acc2).
Proof.
  induction n as [|n IH]; intros g1 g2 len acc1 acc2 Ea H K Hm Hl; subst acc2; cbn [gz_read_loop].
  - runr.
  - rwalk ltac:(first [rcR5 | eapply IH; [rwinR | rsideR | rkR | rsideR | rsideR]
                      | (do 3 (try match goal with Ex : g_x ?a = g_x ?b |- context [g_x ?b] =>
                                     progress rewrite <- Ex end));
                        eapply IH; [rwinR | rsideR | rkR | rsideR | rsideR]]) nrm0.
    all: try rfinK.
    all: try (rtests; rmp; cbv beta; cbn [fst snd]; unfold Rprod; cbn [fst snd];
              repeat match goal with |- _ /\ _ => split end; first [rwinR | rkR | rfinR | rfinL | rdbg]).
    all: rdbg.
Qed.

(** gz_read: a pending skip first, then the loop; zlib 1.4: the bytes read are returned also before an error, and
    [past] is set when bytes were still wanted at the end of the file. *)
Lemma R_gz_read : forall (g1 : G1) (g2 : G2) len, RG g1 g2 -> RK g1 -> g_mode g1 = GZ_READ -> 0 <= len ->
  RM (fun r1 r2 => Rgz RG r1 r2 /\ RK (fst r1) /\ g_mode (fst r1) = g_mode g1)
     (gz_read ops1 gfuel g1 len) (gz_read ops2 gfuel g2 len).
Proof.
  intros g1 g2 len H K Hm Hl. unfold gz_read.
  rwalk ltac:(first [rcR5 | eapply R_gz_read_loop; [reflexivity | rsideR | rkR | rsideR | rsideR]]) nrm0.
  all: try (match goal with |- context [if ?c then set_past 1 ?x else ?x] => destruct c eqn:? end).
  all: try rfinK.
  all: rdbg.
Qed.

End Read.
