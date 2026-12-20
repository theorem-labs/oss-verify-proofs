(** * GzM.MRelRDt — gz_decomp's inflate loop to the caller's buffer (learnings-courier, 2026-10-21; E0's SOUND, read side, part 2 of 4)

    One of GzM/MRelR's lemmas, alone in its file under the 5-minute per-file rule; GzM/MRelR joins the two cases.

    zlib 1.4 (B2, 2026-11-12): the loop takes [had] and [rprev] and answers C's [ret]; inflate runs in the monad
    ([W_inflate], applied by [rinfl14], which also cases 1.4's "any output clears junk" test so that no state is
    left under an [if]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.GzM Require Import MRel MRelU MRelO MRelW MRelR0.
Import ListNotations.
Local Open Scope Z_scope.

Section ReadDt.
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

(** inflate's bind (the walker stops at it: no default relation at its result type), then 1.4's junk test cased
    (the same test on both sides once the fields are read off the plain state). *)
Local Ltac rinfl14 :=
  match goal with
  | |- _ (gbind _ (gi_inflate _ _ _ _) _) (gbind _ (gi_inflate _ _ _ _) _) =>
      eapply (rh_bind _ _ _ _ _ RH);
      [ eapply (W_inflate RH); [ eassumption | first [reflexivity | req] | first [reflexivity | req] ]
      | intros ? ? ? ];
      rhyp; cbv beta iota zeta; simpl; try rsync;
      try (match goal with |- context [if ?c then set_junk 0 ?x else ?x] => destruct c eqn:? end)
  end.

(** What the inflate loop keeps: avail_out goes down and stays non-negative; to [out], next_out moves up by what
    avail_out lost; x.have is kept or dropped to 0 (by gz_error). *)
Local Notation DFR user g h := (0 <= s_aout (g_strm h) <= s_aout (g_strm g)
  /\ (user = false -> s_nout (g_strm h) + s_aout (g_strm h) = s_nout (g_strm g) + s_aout (g_strm g))
  /\ (x_have (g_x h) = x_have (g_x g) \/ x_have (g_x h) = 0)).

Local Notation RDL g1 user := (fun r1 r2 => Rprod (Rprod RG eq) eq r1 r2 /\ RK (fst (fst r1))
  /\ g_mode (fst (fst r1)) = g_mode g1 /\ g_size (fst (fst r1)) = g_size g1
  /\ DFR user g1 (fst (fst r1))).

(** The inflate loop of gz_decomp, to the caller's buffer (user = true). *)
Lemma R_gz_decomp_loop_t : forall n (g1 : G1) (g2 : G2) acc had rprev, RG g1 g2 -> RK g1 -> g_mode g1 = GZ_READ ->
  0 <= s_aout (g_strm g1) ->
  RM (RDL g1 true) (gz_decomp_loop ops1 gfuel n g1 true acc had rprev)
     (gz_decomp_loop ops2 gfuel n g2 true acc had rprev).
Proof.
  induction n as [|n IH]; intros g1 g2 acc had rprev H K Hm Ha; cbn [gz_decomp_loop].
  - runr.
  - rwalk ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    all: try rinfl14.
    all: rwalk ltac:(first [rcR1 | eapply IH; [rsideR | rkR | rsideR | rsideR]]) nrm0.
    all: try rfinK.
    all: rdbg.
Qed.

End ReadDt.
