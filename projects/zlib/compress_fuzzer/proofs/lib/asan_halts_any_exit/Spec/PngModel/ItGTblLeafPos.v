(* SPDX-License-Identifier: MIT *)
(** * OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.ItGTblLeafPos — guarded positivity of distance-table values

    The fetch-loop proof's remaining case: it needs, at [inf_DIST]'s [set_offset]
    ([Inflate.v:1039-1042]), that the entry it is about to use has
    [1 <= c_val] — so a match copy cannot read the cell it is about to write.
    The fixed tables they closed themselves; what is left is the DYNAMIC
    distance table, i.e. [it_model]'s output.

    THE TRAP THEY FLAGGED IS REAL, AND IT DECIDES THE STATEMENT.  A TOTAL
    statement of the form "[op & 64 = 0] implies [1 <= c_val]" is FALSE, and not
    only at the unwritten indices they spotted: it is false of any entry whose
    [op] is 0, because [Z.land 0 64 = 0] satisfies the antecedent and [c_val] is
    then whatever the caller's table held.  Their fix was an index bound; this
    file uses the OTHER exclusion available at the same site, and it costs
    nothing because the consumer already computes it:

      [inf_decode] sends an entry to [inf_fetch2] — never to [set_offset] —
      exactly when [Z.land (c_op h) 240 = 0] ([sub_dist], Inflate.v:1027).

    So the entry that reaches [set_offset] satisfies BOTH [op & 240 <> 0] and
    [op & 64 = 0], and the statement below carries both as antecedents
    ([LeafPosE]).  With the [240] clause the property is TRUE TOTALLY — over
    every index, with no region bound at all — because every entry the
    unwritten region could hold, every pointer, and every invalid marker fails
    one of the two antecedents.  The residue is a single premise on the caller's
    table [t0], which is where the C's unzeroed [ZALLOC] genuinely lives.

    ONE FACT HERE IS LOAD-BEARING FOR THE CONSUMER, NOT JUST FOR THIS PROOF.
    "A sub-table pointer has [op <= 15]" is what makes [sub_dist] classify
    pointers as pointers.  If [it_subsz] could return 16 or more, the decoder
    would read a pointer as a leaf and use a TABLE OFFSET as a distance.  So the
    bound is proved here from [it_subsz]'s own recursion ([it_subsz_le]) rather
    than assumed.

    THE ALL-[k] FORM.  This file needs the bound for every [k], not only
    the IN-RANGE guarded form ([0 <= k < 32]),
    because the work symbol's
    range is not available at this layer — and does not need it, since an
    out-of-range [dext] is 0 and the [240] clause excludes it.
    Different statement from the in-range form. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel
  Require Import Base Inftrees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import ItGTblRev ItGTblGeom ItGTblSortWin ItGTblCover ItGTblRepl.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_ItGTblLeafPos () := "C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4zarrI47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4ztblI:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItCtx00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees4ItSt00I47Corelib4Init5Logic2eq00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItPre00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees6it_preC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees8CT_DISTSK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItPre04C56Stdlib6ZArith6BinInt1Z3eqbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees:it_findmaxK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees7MAXBITSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees8it_countC56Stdlib6ZArith6BinInt1Z6to_natK47Corelib7Numbers7BinNums1Z01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base5zzeroI47Corelib4Init9Datatypes4bool00K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItPre02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4tsetC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base7mkCodeTK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees8it_kraftC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees=it_incompleteK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItPre01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees9it_enoughC56Stdlib6ZArith6BinInt1Z6shiftlC56Stdlib6ZArith6BinInt1Z3ltbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees:it_findminK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItPre03K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItCtx01C56Stdlib6ZArith6BinInt1Z3subC47Corelib4Init9Datatypes3sndC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees7it_sortC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees7it_offsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4zsetC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees7CT_LENSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5lbaseC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5dbaseC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees4lextC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees4dextK47Corelib7Numbers7BinNums8positive01K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees4ItSt01I47Corelib4Init5Logic3and00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees7x_matchC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees6x_baseC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees7x_extraC47Corelib4Init5Logic6eq_indI47Corelib4Init5Logic5False00I47Corelib4Init5Logic4True00K47Corelib4Init5Logic4True01C47Corelib4Init5Logic9False_indC47Corelib4Init5Logic7f_equalC56Stdlib6ZArith6BinInt1Z3gebC56Stdlib6ZArith6BinInt1Z3addK47Corelib4Init5Logic3and01K47Corelib4Init5Logic2eq01".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Open Scope Z_scope.

(* ######################################################################### *)
(* 1.  The property, and the three entry kinds the antecedents exclude        *)
(* ######################################################################### *)

(** The consumer's own two tests, as antecedents: [240] is [sub_dist]'s (the
    entry is a LEAF, not a sub-table pointer) and [64] is the invalid-code
    rejection [inf_DIST] applies before [set_offset]. *)
Definition LeafPosE (e : Code) : Prop :=
  Z.land (c_op e) 240 <> 0 -> Z.land (c_op e) 64 = 0 -> 1 <= c_val e.

Definition LeafPosT (t : ztbl) : Prop := forall i, LeafPosE (t i).

(* ---- HYPOTHESIS-POSITION CONSTANTS, pinned rather than disclosed ----------
   A rule learned from a premise that carried a hand-converted
   constant wrong by 512 while every gate stayed green: every constant in
   hypothesis position needs either an in-tree consumer that DERIVES it or an
   explicit declaration that it is unchecked.  The two that appear in this
   chain's premises are pinned here by computation against the tree's own
   definitions, so neither is a stored value.

   [15] is the model's [MAXBITS] and appears in every width premise
   ([1 <= root0 <= 15], [2 ^ 15]); [32] is the length of the distance arrays and
   bounds the reflection in §2.  The other statement-position literals are 0, 1,
   2, 3 (structural) and 256, which is [u8]'s modulus and is satisfied with slack
   from [x_root c <= 15] — an error THERE could only make the premise harder to
   discharge, never make a false statement provable, which is the one direction
   that needs no pin. *)
Example maxbits_is_15 : MAXBITS = 15.
Proof. reflexivity. Qed.

Example dext_l_length_is_32 : length dext_l = 32%nat.
Proof. reflexivity. Qed.

Example dbase_l_length_is_32 : length dbase_l = 32%nat.
Proof. reflexivity. Qed.

(** Finite ranges by reflection, in ONE lemma used at two widths.  Deliberately
    NOT "[assert (x = 0 \/ ... \/ x = 15) by lia]": a 16- or 32-way disjunction is
    a [lia] blowup shape (the search branches per disjunct), and the
    membership route below is linear.  This file also cannot use
    [CbEmit.forallb_zseq'] — that spec file is not in this file's [-Q] tree, and
    copying it in would be a versionless duplicate. *)
Lemma forallb_range : forall (f : Z -> bool) (n : nat),
  forallb f (map Z.of_nat (seq 0 n)) = true ->
  forall k, 0 <= k < Z.of_nat n -> f k = true.
Proof.
  intros f n Hf k Hk. rewrite forallb_forall in Hf. apply Hf.
  apply in_map_iff. exists (Z.to_nat k). split; [lia|]. apply in_seq. lia.
Qed.

(** Small [op]s carry no bit in [0xF0]. *)
Definition land240_b (x : Z) : bool := Z.eqb (Z.land x 240) 0.

Lemma land240_b_all : forallb land240_b (map Z.of_nat (seq 0 16)) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma land_small_240 : forall x, 0 <= x <= 15 -> Z.land x 240 = 0.
Proof.
  intros x Hx. apply Z.eqb_eq.
  exact (forallb_range land240_b 16%nat land240_b_all x ltac:(cbn; lia)).
Qed.

(** A SUB-TABLE POINTER is excluded, and this is the fact the decoder's
    classification depends on. *)
Lemma leafpos_ptr : forall op b v, 0 <= op <= 15 -> LeafPosE (mkCodeT op b v).
Proof.
  intros op b v Hop Hne _. exfalso. apply Hne.
  unfold mkCodeT. cbn [c_op]. rewrite u8_id by lia.
  apply land_small_240. exact Hop.
Qed.

(** A LITERAL/LENGTH entry from the [work]-symbol arm has [op = 0]: excluded by
    the same clause, which is also why the unwritten region is harmless. *)
Lemma leafpos_op_zero : forall b v, LeafPosE (mkCodeT 0 b v).
Proof. intros b v. apply leafpos_ptr. lia. Qed.

(** An INVALID-CODE marker carries bit 64, so it fails the second antecedent. *)
Lemma leafpos_marker : forall op b v, Z.land (u8 op) 64 <> 0 -> LeafPosE (mkCodeT op b v).
Proof.
  intros op b v H _ Hg. exfalso. apply H.
  unfold mkCodeT in Hg. cbn [c_op] in Hg. exact Hg.
Qed.

(* ######################################################################### *)
(* 2.  The distance arrays, at EVERY index                                    *)
(* ######################################################################### *)

(** In range, by reflection over the 32 rows.  The predicate is the guarded
    property itself, so one [vm_compute] settles both the [dext = 64] rows and
    the [u16] fit that a base at or above 65536 would break. *)
Definition dist_leaf_b (k : Z) : bool :=
  Z.eqb (Z.land (u8 (dext k)) 240) 0
  || negb (Z.eqb (Z.land (u8 (dext k)) 64) 0)
  || Z.leb 1 (u16 (dbase k)).

Lemma dist_leaf_b_all : forallb dist_leaf_b (map Z.of_nat (seq 0 32)) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma dist_leaf_in_range : forall k, 0 <= k < 32 -> dist_leaf_b k = true.
Proof.
  intros k Hk.
  exact (forallb_range dist_leaf_b 32%nat dist_leaf_b_all k ltac:(cbn; lia)).
Qed.

(** Above the table, [zlist] reads its default 0 — and [op = 0] is excluded. *)
Lemma dext_above : forall k, 32 <= k -> dext k = 0.
Proof.
  intros k Hk. unfold dext, zlist. apply nth_overflow.
  change (length dext_l) with 32%nat. lia.
Qed.

(** Below it, [Z.to_nat] clamps to 0, so a negative index aliases index 0 —
    [dext = 16], [dbase = 1] — and the property holds there rather than being
    excluded.  Worth stating explicitly: the natural guess ("out of range reads
    0") is HALF right, and the half that is wrong is the half that would make a
    proof by "excluded everywhere outside" fail. *)
Lemma dext_below : forall k, k <= 0 -> dext k = dext 0.
Proof.
  intros k Hk. unfold dext, zlist.
  assert (H : Z.to_nat k = Z.to_nat 0) by lia.
  rewrite H. reflexivity.
Qed.

Lemma dbase_below : forall k, k <= 0 -> dbase k = dbase 0.
Proof.
  intros k Hk. unfold dbase, zlist.
  assert (H : Z.to_nat k = Z.to_nat 0) by lia.
  rewrite H. reflexivity.
Qed.

(** THE ARITHMETIC, TOTAL IN [k]. *)
Theorem leafpos_dist_entry : forall k b, LeafPosE (mkCodeT (dext k) b (dbase k)).
Proof.
  intros k b.
  destruct (Z_lt_le_dec k 0) as [Hneg | Hnn].
  - rewrite (dext_below k ltac:(lia)), (dbase_below k ltac:(lia)).
    intros _ _.
    (* Reduce the ARGUMENT, never the comparison.  [vm_compute] on [1 <= 1]
       unfolds [Z.le] to its raw [Eq = Gt -> False] and [lia] then reports
       "Cannot find witness" — the trap ItGTblCover's own witness section
       documents, hit again here. *)
    assert (Hv : c_val (mkCodeT (dext 0) b (dbase 0)) = 1)
      by (vm_compute; reflexivity).
    rewrite Hv. lia.
  - destruct (Z_lt_le_dec k 32) as [Hlt | Hge].
    + pose proof (dist_leaf_in_range k ltac:(lia)) as Hb.
      unfold dist_leaf_b in Hb.
      intros H240 H64. unfold mkCodeT in *. cbn [c_op c_val] in *.
      apply orb_true_iff in Hb. destruct Hb as [Hb | Hv].
      * apply orb_true_iff in Hb. destruct Hb as [H0 | Hm].
        -- exfalso. apply H240. apply Z.eqb_eq. exact H0.
        -- exfalso. apply negb_true_iff, Z.eqb_neq in Hm. exact (Hm H64).
      * apply Z.leb_le. exact Hv.
    + rewrite (dext_above k Hge). apply leafpos_op_zero.
Qed.

(** And [it_here] at a DISTS context: three arms, each excluded or covered. *)
Theorem leafpos_here_dists : forall c st,
  x_match c = 0 -> x_base c = dbase -> x_extra c = dext ->
  LeafPosE (it_here c st).
Proof.
  intros c st Hm Hb He. unfold it_here. cbv zeta.
  destruct (Z.ltb (x_work c (s_sym st) + 1) (x_match c)).
  - apply leafpos_op_zero.
  - destruct (Z.leb (x_match c) (x_work c (s_sym st))).
    + rewrite He, Hb, Hm, Z.sub_0_r. apply leafpos_dist_entry.
    + apply leafpos_marker. vm_compute. discriminate.
Qed.

(* ######################################################################### *)
(* 3.  Sub-table widths are at most 15 — from [it_subsz]'s own recursion       *)
(* ######################################################################### *)

Lemma it_subsz_ge : forall n cnt drop mx curr left,
  curr <= it_subsz n cnt drop mx curr left.
Proof.
  induction n as [|k IH]; intros cnt drop mx curr left;
    cbn [it_subsz]; cbv zeta; [lia|].
  destruct (Z.ltb (curr + drop) mx); [|lia].
  destruct (Z.leb (left - cnt (curr + drop)) 0); [lia|].
  pose proof (IH cnt drop mx (curr + 1) ((left - cnt (curr + drop)) * 2)). lia.
Qed.

Lemma it_subsz_le : forall n cnt drop mx curr left,
  it_subsz n cnt drop mx curr left <= Z.max curr (mx - drop).
Proof.
  induction n as [|k IH]; intros cnt drop mx curr left;
    cbn [it_subsz]; cbv zeta; [lia|].
  destruct (Z.ltb (curr + drop) mx) eqn:Hg; [|lia].
  apply Z.ltb_lt in Hg.
  destruct (Z.leb (left - cnt (curr + drop)) 0); [lia|].
  pose proof (IH cnt drop mx (curr + 1) ((left - cnt (curr + drop)) * 2)). lia.
Qed.

(* ######################################################################### *)
(* 4.  Preservation through the writes                                        *)
(* ######################################################################### *)

Lemma leafpos_tset : forall t i e,
  LeafPosT t -> LeafPosE e -> LeafPosT (tset t i e).
Proof.
  intros t i e Ht He j. unfold tset.
  destruct (Z.eqb j i); [exact He | exact (Ht j)].
Qed.

Lemma leafpos_fill : forall n t bi incr h,
  LeafPosT t -> LeafPosE h -> LeafPosT (it_fill n t bi incr h).
Proof.
  induction n as [|m IH]; intros t bi incr h Ht Hh; cbn [it_fill].
  - exact Ht.
  - apply IH; [apply leafpos_tset; [exact Ht | exact Hh] | exact Hh].
Qed.

(** The step's table, read through the match-valued predicate discipline (never
    [injection]: the [ItCont] records carry [it_subsz] at literal fuel).  The
    right disjunct exposes the pointer's WIDTH with its bounds, because those
    bounds are provable here — where [curr'] is a concrete term — and not later,
    where it is an opaque variable. *)
Definition PtrShape (c : ItCtx) (st : ItSt) (r : ItStep) : Prop :=
  match r with
  | ItCont s =>
      s_tbl s = it_fill (Z.to_nat (Z.shiftl 1 (s_curr st) / Z.shiftl 1 (s_len st - s_drop st)))
                  (s_tbl st) (s_next st + Z.shiftr (s_huff st) (s_drop st))
                  (Z.shiftl 1 (s_len st - s_drop st)) (it_here c st)
      \/ (exists cv nx,
            s_tbl s = tset (it_fill (Z.to_nat (Z.shiftl 1 (s_curr st) / Z.shiftl 1 (s_len st - s_drop st)))
                              (s_tbl st) (s_next st + Z.shiftr (s_huff st) (s_drop st))
                              (Z.shiftl 1 (s_len st - s_drop st)) (it_here c st))
                        (s_low s) (mkCodeT cv (x_root c) nx)
            /\ 1 <= cv <= Z.max (s_len s - s_drop s) (x_max c - s_drop s))
  | ItBreak s =>
      s_tbl s = it_fill (Z.to_nat (Z.shiftl 1 (s_curr st) / Z.shiftl 1 (s_len st - s_drop st)))
                  (s_tbl st) (s_next st + Z.shiftr (s_huff st) (s_drop st))
                  (Z.shiftl 1 (s_len st - s_drop st)) (it_here c st)
  | ItOverflow t =>
      t = it_fill (Z.to_nat (Z.shiftl 1 (s_curr st) / Z.shiftl 1 (s_len st - s_drop st)))
            (s_tbl st) (s_next st + Z.shiftr (s_huff st) (s_drop st))
            (Z.shiftl 1 (s_len st - s_drop st)) (it_here c st)
  end.

Lemma ptr_shape : forall c st,
  0 <= s_drop st <= x_root c -> PtrShape c st (it_step c st).
Proof.
  intros c st Hd. unfold PtrShape, it_step. cbv zeta.
  match goal with |- context [if ?b then _ else _] => destruct b eqn:Hbrk end.
  - cbn [s_tbl]. reflexivity.
  - match goal with |- context [if ?b then _ else _] => destruct b eqn:Hsub end.
    + match goal with |- context [if ?b then _ else _] => destruct b eqn:Hen end.
      * reflexivity.
      * right. cbn [s_tbl s_low s_len s_drop].
        (* witness taken FROM the goal: an [eexists] would reach the bound goal
           with the width still an open metavariable *)
        match goal with
        | |- exists cv nx, tset _ _ (mkCodeT ?CV _ ?NX) = _ /\ _ =>
            exists CV; exists NX
        end.
        split; [reflexivity|].
        assert (Hlt : x_root c
                      < (if Z.eqb (zset (s_count st) (s_len st) (s_count st (s_len st) - 1)
                                     (s_len st)) 0
                         then x_lens c (x_work c (s_sym st + 1)) else s_len st)).
        { apply Z.ltb_lt. destruct (andb_prop _ _ Hsub) as [Hl _]. exact Hl. }
        split.
        -- (* the width is at least the initial [len - drop], which is positive *)
           pose proof (it_subsz_ge 16%nat
             (zset (s_count st) (s_len st) (s_count st (s_len st) - 1))
             (if Z.eqb (s_drop st) 0 then x_root c else s_drop st)
             (x_max c)
             ((if Z.eqb (zset (s_count st) (s_len st) (s_count st (s_len st) - 1)
                           (s_len st)) 0
               then x_lens c (x_work c (s_sym st + 1)) else s_len st)
              - (if Z.eqb (s_drop st) 0 then x_root c else s_drop st))
             (Z.shiftl 1 ((if Z.eqb (zset (s_count st) (s_len st)
                                       (s_count st (s_len st) - 1) (s_len st)) 0
                           then x_lens c (x_work c (s_sym st + 1)) else s_len st)
                          - (if Z.eqb (s_drop st) 0 then x_root c else s_drop st))))
             as Hge.
           destruct (Z.eqb (s_drop st) 0); lia.
        -- apply it_subsz_le.
    + cbn [s_tbl]. left. reflexivity.
Qed.

(** One trip preserves the property.  The pointer's [op <= 15] comes from the
    shape lemma's bound plus the invariant's width facts: in the sub-table phase
    [drop = root >= 1] and [len <= 15], so the width is at most 14. *)
Lemma leafpos_step_cont : forall c cnt0 st st',
  CovCtxOk c cnt0 -> CovInv c cnt0 st -> CovInv c cnt0 st' ->
  x_match c = 0 -> x_base c = dbase -> x_extra c = dext ->
  LeafPosT (s_tbl st) -> it_step c st = ItCont st' -> LeafPosT (s_tbl st').
Proof.
  intros c cnt0 st st' Hctx Hinv Hinv' Hm Hb He Ht Hstep.
  pose proof Hctx as Hctx2.
  destruct Hctx as (Hroot & _ & Hmx & _ & _ & _ & _ & _ & _ & _ & _ & _ & _).
  pose proof Hinv as Hinv2.
  destruct Hinv as (Hlen & _ & _ & _ & _ & _ & _ & Hphase).
  assert (Hdrop : 0 <= s_drop st <= x_root c)
    by (destruct Hphase as [(Hd & _) | (Hd & _)]; lia).
  assert (Hfill : LeafPosT (it_fill
      (Z.to_nat (Z.shiftl 1 (s_curr st) / Z.shiftl 1 (s_len st - s_drop st)))
      (s_tbl st) (s_next st + Z.shiftr (s_huff st) (s_drop st))
      (Z.shiftl 1 (s_len st - s_drop st)) (it_here c st)))
    by (apply leafpos_fill; [exact Ht | exact (leafpos_here_dists c st Hm Hb He)]).
  pose proof (ptr_shape c st Hdrop) as Hsh. rewrite Hstep in Hsh.
  cbn [PtrShape] in Hsh.
  destruct Hsh as [Htbl | (cv & nx & Htbl & Hcv)].
  - rewrite Htbl. exact Hfill.
  - rewrite Htbl. apply leafpos_tset; [exact Hfill|].
    apply leafpos_ptr.
    destruct Hinv' as (Hlen' & _ & _ & _ & _ & _ & _ & Hphase').
    destruct Hphase' as [(Hd' & _) | (Hd' & Hrl' & _)]; lia.
Qed.

Lemma leafpos_step_break : forall c cnt0 st st1,
  CovInv c cnt0 st -> CovCtxOk c cnt0 ->
  x_match c = 0 -> x_base c = dbase -> x_extra c = dext ->
  LeafPosT (s_tbl st) -> it_step c st = ItBreak st1 -> LeafPosT (s_tbl st1).
Proof.
  intros c cnt0 st st1 Hinv Hctx Hm Hb He Ht Hstep.
  destruct Hctx as (Hroot & _).
  destruct Hinv as (Hlen & _ & _ & _ & _ & _ & _ & Hphase).
  assert (Hdrop : 0 <= s_drop st <= x_root c)
    by (destruct Hphase as [(Hd & _) | (Hd & _)]; lia).
  pose proof (ptr_shape c st Hdrop) as Hsh. rewrite Hstep in Hsh.
  cbn [PtrShape] in Hsh. rewrite Hsh.
  apply leafpos_fill; [exact Ht | exact (leafpos_here_dists c st Hm Hb He)].
Qed.

Lemma leafpos_step_over : forall c cnt0 st t,
  CovInv c cnt0 st -> CovCtxOk c cnt0 ->
  x_match c = 0 -> x_base c = dbase -> x_extra c = dext ->
  LeafPosT (s_tbl st) -> it_step c st = ItOverflow t -> LeafPosT t.
Proof.
  intros c cnt0 st t Hinv Hctx Hm Hb He Ht Hstep.
  destruct Hctx as (Hroot & _).
  destruct Hinv as (Hlen & _ & _ & _ & _ & _ & _ & Hphase).
  assert (Hdrop : 0 <= s_drop st <= x_root c)
    by (destruct Hphase as [(Hd & _) | (Hd & _)]; lia).
  pose proof (ptr_shape c st Hdrop) as Hsh. rewrite Hstep in Hsh.
  cbn [PtrShape] in Hsh. rewrite Hsh.
  apply leafpos_fill; [exact Ht | exact (leafpos_here_dists c st Hm Hb He)].
Qed.

(** The loop, threading [CovInv] exactly as the coverage and replication loops
    do — the invariant is needed here only for the width facts. *)
Lemma leafpos_loop : forall n c cnt0 st r,
  CovCtxOk c cnt0 -> CovInv c cnt0 st ->
  x_match c = 0 -> x_base c = dbase -> x_extra c = dext ->
  LeafPosT (s_tbl st) -> it_loop n c st = Some r -> LeafPosT (step_tbl r).
Proof.
  induction n as [|k IH]; intros c cnt0 st r Hctx Hinv Hm Hb He Ht Hloop;
    cbn [it_loop] in Hloop; [discriminate Hloop|].
  destruct (it_step c st) as [st'|st1|t] eqn:Hs.
  - apply (IH c cnt0 st' r Hctx (cov_step_cont c cnt0 st st' Hctx Hinv Hs)
            Hm Hb He
            (leafpos_step_cont c cnt0 st st' Hctx Hinv
               (cov_step_cont c cnt0 st st' Hctx Hinv Hs) Hm Hb He Ht Hs)
            Hloop).
  - injection Hloop as <-. cbn [step_tbl].
    exact (leafpos_step_break c cnt0 st st1 Hinv Hctx Hm Hb He Ht Hs).
  - injection Hloop as <-. cbn [step_tbl].
    exact (leafpos_step_over c cnt0 st t Hinv Hctx Hm Hb He Ht Hs).
Qed.

(** The incomplete-code fix-up writes an invalid marker, which fails the second
    antecedent. *)
Lemma leafpos_finish : forall st, LeafPosT (s_tbl st) -> LeafPosT (it_finish st).
Proof.
  intros st Ht. unfold it_finish.
  destruct (Z.eqb (s_huff st) 0); [exact Ht|].
  apply leafpos_tset; [exact Ht|].
  apply leafpos_marker. vm_compute. discriminate.
Qed.

(* ######################################################################### *)
(* 5.  The DISTS context, and the theorem                                     *)
(* ######################################################################### *)

(** [it_pre]'s three [ty]-dependent fields at a DISTS call.  Same peel as
    [ItGTblRepl.it_pre_go_tbl]: branch booleans destructed without reducing
    them, the constructor inverted by a lemma proved ON VARIABLES. *)
Lemma it_pre_go_dists : forall lens codes root0 t0 c st,
  it_pre CT_DISTS lens codes root0 t0 = PreGo c st ->
  x_match c = 0 /\ x_base c = dbase /\ x_extra c = dext.
Proof.
  ltac2:(KReplay.run1 (kr_t_ItGTblLeafPos ()) [] "p%1p%2p%3p%4p%5p'2g0000S10g001HS11Q11g001fg003>S12g004]S13g006;S14g006US15g0084g009RS16f5f4f3f2O5g00;2S17f1f0O2O3g00<QS18g00<nS19g00>PS1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:g00>oO1O1O1O1O1O1O1O1O1O1O1O1O1O1S1;O1S1<g00?NS1=g00@mS1>g00BMS1?f5O1g00BmS1@f6g00CKS1AO4O3Q1@O2g00DdS1BQ1BQ14Q15Q1BQ15f0g00EDS1Cg00FcS1DQ1Df5Q1@g00H;g00IVS1Eg00J4S1FQ1FQ1FQ1FQ1FQ1Fg00JYS1GO1O1S1HO1S1IO1S1JO1O1S1KO1Q1EQ1GO1Q1@O3S1LO3Q1EQ1GO1Q1LO3O1S1Mg00K>S1NQ11Q15g00K`S1OQ1<Q1EQ1GO1Q1EQ1GO1Q1>Q1?f7O1Q1@f8Q1AO4S1PO4S1QQ1BQ15g00M@S1RQ16f0Q19Q1<Q1=Q1>Q1?f8O1Q1@f9Q1AO4S1SO3S1TO3g00NeS1UQ1BQ15g00PDS1VQ16g00QeS1WQ1EQ1GO1Q1BQ11g00RES1XQ1BQ11Q1XQ1Tf7O2Q1Tf7n0100000020000S1Yg00RbS1ZQ1:Q1<O1S1[Q1EQ1GO1Q1TQ1SO4S1\O2Q1\Q1Yn0100000020101S1]O2S1^O2g00TDS1_Q17g00UcS1`Q16f8f9Q1]Q1Tg00WBS1aQ1^Q1EQ1GO1O2g00W_S1bQ10Q10g00X<S1cQ1?f8O1Q1@f9g00Y[S1dQ1;Q1EQ1GO1Q1Sg00[:S1eQ1AQ1EQ1GO1Q1@O3S1fO4Q1AO5O3S1gQ1BQ10Q18Q16g00\RO2S1hg00^1S1iQ1BQ10Q18Q16Q16O2S1jg00_NS1kQ1gn0100000020000n0100000020001Q1BQ10Q1hg00`kS1lQ1BQ10Q1jg00bGS1mQ1gn0100000020000n0100000020001Q1BQ11Q1hQ1Eg00ccS1nQ1FQ1KO1O1O1Q1BQ11Q1jQ1@Q1EQ1FQ1FQ1nQ1FQ1GO1O1S1oO1S1pO1O1n0100000020000n0100000020000S1qO:g00dHS1rQ1@Q1@Q1\Q1@Q1]Q1@Q1EQ1nQ1nQ1nQ1nQ1nQ1nQ1nQ1nQ1nQ1nQ1nQ1nQ1nQ1nQ1nQ1nQ1nQ1nQ1nQ1nQ1nQ1nQ1nQ1nQ1nQ1nQ1nQ1nQ1nQ1nQ1nQ1GO1O1S1sO1S1tO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1uQ1^Q1\Q1Sf6O;O2n0100000020001n0100000020001Q1Ui201xi213lftn10112000021112100n0100000020001Q17f4f3O2S1vO3g00efS1wQ14Q11g00fAS1xf5O1Q1@O3Q1wQ14Q10g00g`S1yf5O1Q1kO3Q14Q10g00i>S1zf5O1Q1mO3O2O2S1{i221HpB1122f0Q14Q15Q1CQ1DQ1Df4Q1@Q1LO3Q1EQ1GO1Q1LO3O1Q17f3f2O2S1|O3g00j]S1}Q15Q1MQ15Q15p-0f0g00k9S1~g00kVS20Q1~Q1~i231ii241ti251ci262stn01123000400101240020125126i271epB0127g00l2S21Q1vf0O6Q1~g00lNS22Q1{f0O2i282H0pB2128pB0122Q14Q15Q1NQ11Q15Q1OQ1<Q1EQ1GO1Q1EQ1GO1Q1>Q1?f6O1Q1@f7Q1AO4O4Q1BQ15Q1RQ16f0Q19Q1<Q1=Q1PO3S23O3Q1UQ1BQ15Q1VQ16Q1WQ1EQ1GO1Q1BQ11Q1XQ1BQ11Q1XQ23f6O2Q23f6n0100000020000S24Q1ZQ1[Q1EQ1GO1Q23Q1PO4S25O2Q25Q24n0100000020101S26O2S27O2Q1_Q17Q1`Q16f7f8Q26Q23Q1aQ27Q1EQ1GO1O2Q1bQ10Q10Q1cQ1?f7O1Q1@f8Q1dQ1;Q1EQ1GO1Q1PQ1fO4Q1AO5O3S28Q1BQ10Q1hQ1iQ1BQ10Q1jQ1kQ28n0100000020000n0100000020001Q1BQ10Q1hQ1lQ1BQ10Q1jQ1mQ28n0100000020000n0100000020001Q1qO:Q1rQ1@Q1@Q25Q1@Q26Q1@Q1uQ27Q25Q1Pf5O;O2n0100000020001n0100000020001Q1Un10112000021112100Q1|O3Q1QQ1NQ11O1Q1NQ11Q14Q15Q1NQ11Q15f0Q1BQ15Q1RQ16f0Q19Q1<Q1=Q1>Q1?f:O1Q1@f;Q1AO4S29O3S2:O3Q1UQ1BQ15Q1VQ16Q1WQ1EQ1GO1Q1BQ11Q1XQ1BQ11Q1XQ2:f9O2Q2:f9n0100000020000S2;Q1ZQ1[Q1EQ1GO1Q2:Q29O4S2<O2Q2<Q2;n0100000020101S2=O2S2>O2Q1_Q17Q1`Q16f:f;Q2=Q2:Q1aQ2>Q1EQ1GO1O2Q1bQ10Q10Q1cQ1?f:O1Q1@f;Q1dQ1;Q1EQ1GO1Q29Q1fO4Q1AO5O3S2?Q1BQ10Q1hQ1iQ1BQ10Q1jQ1kQ2?n0100000020000n0100000020001Q1BQ10Q1hQ1lQ1BQ10Q1jQ1mQ2?n0100000020000n0100000020001Q1qO:Q1rQ1@Q1@Q2<Q1@Q2=Q1@Q1uQ2>Q2<Q29f8O;O2n0100000020001n0100000020001S2@Q1Un10112000021112100Q17f6f5O2S2AO3Q1wQ14Q11Q1xf7O1Q1@O3Q1wQ14Q10Q1yf7O1Q1kO3Q14Q10Q1zf7O1Q1mO3O2O2S2BpB1122f0Q11Q14Q15Q2@Q17f7f6O2O3Q1RQ16f1Q19Q1<Q1=Q1>Q1?f;O1Q1@f<Q1AO4O3O3Q1BQ1BQ14Q15Q1BQ15f0Q1UQ1BQ15Q1VQ16Q1WQ1EQ1GO1Q1BQ11Q1XQ1BQ11Q1XQ19Q1<Q1=Q1>Q1?f=O1Q1@f>Q1AO4S2CO3S2Df<O2Q2Df<n0100000020000S2EQ1ZQ1[Q1EQ1GO1Q2DQ2CO4S2FO2Q2FQ2En0100000020101S2GO2S2HO2S2IQ1_Q17Q1`Q16f=f>Q2GQ2DQ1aQ2HQ1EQ1GO1O2Q1bQ10Q10Q1cQ1?f=O1Q1@f>Q1dQ1;Q1EQ1GO1Q2CQ1fO4Q1AO5O3S2JQ1BQ10Q1hQ1iQ1BQ10Q1jQ1kQ2Jn0100000020000n0100000020001Q1BQ10Q1hQ1lQ1BQ10Q1jQ1mQ2Jn0100000020000n0100000020001Q1qO:Q1rQ1@Q1@Q2FQ1@Q2GQ1@Q1uQ2HQ2FQ2Cf;O;O2n0100000020001n0100000020001Q17f:f9O2S2KO3Q1wQ14Q11Q1xf;O1Q1@O3Q1wQ14Q10Q1yf;O1Q1kO3Q14Q10Q1zf;O1Q1mO3O2O2S2LpB1122f0Q14Q15Q1UQ17f9f8O2S2MO3Q1}Q15Q1UQ15Q15p-0f0Q20Q1~Q1~Q1~n01123000400101240020125126pB0127S2NQ21Q2Kf0O6Q1~Q22Q2Lf0O2pB2128pB0122Q14Q15Q1BQ15Q1VQ16Q1WQ1EQ1GO1Q1BQ11Q1XQ1BQ11Q1XQ19Q1<Q1=Q1>Q1?f<O1Q1@f=Q1AO4S2OO3S2Pf;O2Q2Pf;n0100000020000S2QQ1ZQ1[Q1EQ1GO1Q2PQ2OO4S2RO2Q2RQ2Qn0100000020101S2SO2S2TO2Q1_Q17Q1`Q16f<f=Q2SQ2PQ1aQ2TQ1EQ1GO1O2Q1bQ10Q10Q1cQ1?f<O1Q1@f=Q1dQ1;Q1EQ1GO1Q2OQ1fO4Q1AO5O3S2UQ1BQ10Q1hQ1iQ1BQ10Q1jQ1kQ2Un0100000020000n0100000020001Q1BQ10Q1hQ1lQ1BQ10Q1jQ1mQ2Un0100000020000n0100000020001Q1qO:Q1rQ1@Q1@Q2RQ1@Q2SQ1@Q1uQ2TQ2RQ2Of:O;O2n0100000020001Q2MO3Q2IQ1BQ1BQ14Q15Q1BQ15f0Q1_Q17Q1`Q16f?f@Q1BQ11Q1XQ1BQ11Q1XQ19Q1<Q1=Q1>Q1?f?O1Q1@f@Q1AO4S2VO3S2Wf>O2Q2Wf>n0100000020000S2XQ1ZQ1[Q1EQ1GO1Q2WQ2VO4S2YO2Q2YQ2Xn0100000020101S2ZQ2WQ1aQ1WQ1EQ1GO1Q2ZO2S2[Q1EQ1GO1O2Q1bQ10Q10Q1cQ1?f?O1Q1@f@Q1dQ1;Q1EQ1GO1Q2VQ1fO4Q1AO5O3S2\Q1BQ10Q1hQ1iQ1BQ10Q1jQ1kQ2\n0100000020000n0100000020001Q1BQ10Q1hQ1lQ1BQ10Q1jQ1mQ2\n0100000020000n0100000020001Q1qO:Q1rQ1@Q1@Q2YQ1@Q2ZQ1@Q1uQ2[Q2YQ2Vf=O;O2S2]n0100000020001Q17f<f;O2S2^O3Q1wQ14Q11Q1xf=O1Q1@O3Q1wQ14Q10Q1yf=O1Q1kO3Q14Q10Q1zf=O1Q1mO3O2O2S2_pB1122f0Q14Q15Q1_Q17f;f:O2S2`O3Q1}Q15Q1_Q15Q15p-0f0Q1~Q1~Q20Q1~n01123000400101240020125126pB0127Q21Q2^f0O6Q1~Q22Q2_f0O2pB2128pB0122Q14Q15Q17Q1`Q16f>f?Q1BQ11Q1XQ1BQ11Q1XQ19Q1<Q1=Q1>Q1?f>O1Q1@f?Q1AO4S2aO3S2bf=O2Q2bf=n0100000020000S2cQ1ZQ1[Q1EQ1GO1Q2bQ2aO4S2dO2Q2dQ2cn0100000020101S2eQ2bQ1aQ1WQ1EQ1GO1Q2eO2S2fQ1EQ1GO1O2Q1bQ10Q10Q1cQ1?f>O1Q1@f?Q1dQ1;Q1EQ1GO1Q2aQ1fO4Q1AO5O3S2gQ1BQ10Q1hQ1iQ1BQ10Q1jQ1kQ2gn0100000020000n0100000020001Q1BQ10Q1hQ1lQ1BQ10Q1jQ1mQ2gn0100000020000n0100000020001Q1qO:Q1rQ1@Q1@Q2dQ1@Q2eQ1@Q1uQ2fQ2dQ2af<O;O2Q2`O3g00lmS2hQ15Q13Q15Q15Q13f0Q1rQ1@Q1@Q1ZQ1[Q1EQ1GO1Q19Q1<Q1=Q1>Q1?f@O1Q1@fAQ1AO4S2iO3S2jQ2iO4S2kQ1@Q1BQ11Q1XQ1BQ11Q1XQ2jf?O2Q2jf?n0100000020000S2lQ2kO2Q2kQ2ln0100000020101S2mQ1@Q1uQ1WQ1EQ1GO1Q2mO2S2nQ2kQ2if>O;S2oQ1rQ1@Q1@Q1ZQ1[Q1EQ1GO1Q19Q1<Q1=Q1>Q1?fAO1Q1@fBQ1AO4S2pO3S2qQ2pO4S2rQ1@Q1BQ11Q1XQ1BQ11Q1XQ2qf@O2Q2qf@n0100000020000S2sQ2rO2Q2rQ2sn0100000020101S2tQ1@Q1uQ1WQ1EQ1GO1Q2tO2S2uQ2rQ2pf?O;Q2of0n01123000401111240120125126pB0127Q2]Q2^f0O6Q14Q13Q1rQ1@Q1@Q1BQ11g00mJS2vQ1EQ1GO1Q1BQ11Q18Q1>Q1?f?O1Q1@f@Q1AQ1=O5Q1@O2Q1BQ11Q18Q1>Q1?f?O1Q1@f@Q1AQ1EQ1FQ1sO1O1S2wO5Q1@O2S2xQ1BQ11Q18Q1>Q1?f?O1Q1@f@Q1AQ1EQ1nQ1FQ1nQ1GO1O1S2yO1O1S2zO5Q1@O2S2{Q1BQ11Q18Q1>Q1?f?O1Q1@f@Q1AQ1EQ1FQ2yO1O1S2|O5Q1@O2S2}Q1BQ11Q18Q1>Q1?f?O1Q1@f@Q1AQ1EQ1nQ1oO1O1S2~O5Q1@O2S30Q1BQ11Q18Q1>Q1?f?O1Q1@f@Q1AQ1EQ1pO1S31O5Q1@O2S32Q1BQ11Q18Q1>Q1?f?O1Q1@f@Q1AQ1EQ1nQ1HO1O1S33O5Q1@O2S34Q1BQ11Q18Q1>Q1?f?O1Q1@f@Q1AQ1EQ1IO1S35O5Q1@O2S36Q1BQ11Q18Q1>Q1?f?O1Q1@f@Q1AQ1EQ1sO1S37O5Q1@O2S38Q1BQ11Q18Q1>Q1?f?O1Q1@f@Q1AQ1EQ2yO1S39O5Q1@O2S3:Q1BQ11Q18Q1>Q1?f?O1Q1@f@Q1AQ1EQ1oO1S3;O5Q1@O2S3<Q1BQ11Q18Q1>Q1?f?O1Q1@f@Q1AQ1EQ1HO1S3=O5Q1@O2S3>Q1BQ11Q18Q1>Q1?f?O1Q1@f@Q1AQ1EQ1nQ1GO1O1S3?O5Q1@O2S3@Q1BQ11Q18Q1>Q1?f?O1Q1@f@Q1AQ1EQ1FQ1GO1O1S3AO5Q1@O2S3BQ1BQ11Q18Q1>Q1?f?O1Q1@f@Q1AQ1EQ1GO1O5Q1@O2S3CQ1@Q1EQ1GO1n0100000020000Q3An0100000020000Q3?n0100000020000Q3=n0100000020100Q3;n0100000020100Q39n0100000020100Q37n0100000020100Q35n0100000020100Q33n0100000020100Q31n0100000020100Q2~n0100000020100Q2|n0100000020100Q2zn0100000020100Q2wn0100000020100Q1=n0100000020100S3DO2Q3DQ1BQ11Q3CQ1BQ11Q2vQ3AQ3DO2Q3DQ1BQ11Q3BQ1BQ11Q2vQ3?Q3DO2Q3DQ1BQ11Q3@Q1BQ11Q2vQ3=Q3DO2Q3DQ1BQ11Q3>Q1BQ11Q2vQ3;Q3DO2Q3DQ1BQ11Q3<Q1BQ11Q2vQ39Q3DO2Q3DQ1BQ11Q3:Q1BQ11Q2vQ37Q3DO2Q3DQ1BQ11Q38Q1BQ11Q2vQ35Q3DO2Q3DQ1BQ11Q36Q1BQ11Q2vQ33Q3DO2Q3DQ1BQ11Q34Q1BQ11Q2vQ31Q3DO2Q3DQ1BQ11Q32Q1BQ11Q2vQ2~Q3DO2Q3DQ1BQ11Q30Q1BQ11Q2vQ2|Q3DO2Q3DQ1BQ11Q2}Q1BQ11Q2vQ2zQ3DO2Q3DQ1BQ11Q2{Q1BQ11Q2vQ2wQ3DO2Q3DQ1BQ11Q2xQ1BQ11Q2vQ1EQ1tO1S3EQ3DO2Q3DQ1BQ11Q18Q1>Q1?f?O1Q1@f@Q1AQ3EO5Q1@O2Q1BQ11Q2vQ1EQ1JO1S3FQ3DO2Q3DQ1BQ11Q18Q1>Q1?f?O1Q1@f@Q1AQ3FO5Q1@O2Q3DQ3Fn0100000020100n0100000020101Q3En0100000020100n0100000020101Q2wn0100000020100n0100000020101Q2zn0100000020100n0100000020101Q2|n0100000020100n0100000020101Q2~n0100000020100n0100000020101Q31n0100000020100n0100000020101Q33n0100000020100n0100000020101Q35n0100000020100n0100000020101Q37n0100000020100n0100000020101Q39n0100000020100n0100000020101Q3;n0100000020100n0100000020101Q3=n0100000020100n0100000020101Q3?n0100000020100n0100000020101Q3An0100000020100n0100000020101Q1EQ1GO1n0100000020100n0100000020101S3GQ1@Q1BQ11Q1XQ1BQ11Q1XQ3Df>O2Q3Df>n0100000020100S3HQ3GO2Q3GQ3Hn0100000020101S3IQ1@Q1uQ1WQ1EQ1GO1Q3IO2Q3GQ2Vf=O;f;O3Q2hQ15Q12Q15Q15Q12f0Q1`Q16fAfBQ2tQ2qQ1aQ2uQ1EQ1GO1O2Q1bQ10Q10Q1cQ1?fAO1Q1@fBQ1dQ1;Q1EQ1GO1Q2pQ1fO4Q1AO5O3S3JQ1BQ10Q1hQ1iQ1BQ10Q1jQ1kQ3Jn0100000020000n0100000020001Q1BQ10Q1hQ1lQ1BQ10Q1jQ1mQ3Jn0100000020000n0100000020001Q1qO:S3KQ1`Q16fBfCQ1BQ11Q1XQ1BQ11Q1XQ19Q1<Q1=Q1>Q1?fBO1Q1@fCQ1AO4S3LO3S3MfAO2Q3MfAn0100000020000S3NQ1ZQ1[Q1EQ1GO1Q3MQ3LO4S3OO2Q3OQ3Nn0100000020101S3PQ3MQ1aQ1WQ1EQ1GO1Q3PO2Q1EQ1GO1O2Q1bQ10Q10Q1cQ1?fBO1Q1@fCQ1dQ1;Q1EQ1GO1Q3LQ1fO4Q1AO5O3S3QQ1BQ10Q1hQ1iQ1BQ10Q1jQ1kQ3Qn0100000020000n0100000020001Q1BQ10Q1hQ1lQ1BQ10Q1jQ1mQ3Qn0100000020000n0100000020001Q1qO:Q3Kf1n01123000401111240120125126pB0127Q17Q1`Q16f@fAQ2mQ2jQ1aQ2nQ1EQ1GO1O2Q1bQ10Q10Q1cQ1?f@O1Q1@fAQ1dQ1;Q1EQ1GO1Q2iQ1fO4Q1AO5O3S3RQ1BQ10Q1hQ1iQ1BQ10Q1jQ1kQ3Rn0100000020000n0100000020001Q1BQ10Q1hQ1lQ1BQ10Q1jQ1mQ3Rn0100000020000n0100000020001Q1qO:Q2oO2Q17f=f<O2f1O6Q14Q12Q1`Q16f@fAQ1BQ11Q1XQ1BQ11Q1XQ1BQ11Q18Q1>Q1?f@O1Q1@fAQ1AQ1=O5Q1@O2Q1BQ11Q18Q1>Q1?f@O1Q1@fAQ1AQ2wO5S3SQ1@O2S3TQ1BQ11Q18Q1>Q1?f@O1Q1@fAQ1AQ2zO5S3UQ1@O2S3VQ1BQ11Q18Q1>Q1?f@O1Q1@fAQ1AQ2|O5S3WQ1@O2S3XQ1BQ11Q18Q1>Q1?f@O1Q1@fAQ1AQ2~O5S3YQ1@O2S3ZQ1BQ11Q18Q1>Q1?f@O1Q1@fAQ1AQ31O5S3[Q1@O2S3\Q1BQ11Q18Q1>Q1?f@O1Q1@fAQ1AQ33O5S3]Q1@O2S3^Q1BQ11Q18Q1>Q1?f@O1Q1@fAQ1AQ35O5S3_Q1@O2S3`Q1BQ11Q18Q1>Q1?f@O1Q1@fAQ1AQ37O5S3aQ1@O2S3bQ1BQ11Q18Q1>Q1?f@O1Q1@fAQ1AQ39O5S3cQ1@O2S3dQ1BQ11Q18Q1>Q1?f@O1Q1@fAQ1AQ3;O5S3eQ1@O2S3fQ1BQ11Q18Q1>Q1?f@O1Q1@fAQ1AQ3=O5S3gQ1@O2S3hQ1BQ11Q18Q1>Q1?f@O1Q1@fAQ1AQ3?O5S3iQ1@O2S3jQ1BQ11Q18Q1>Q1?f@O1Q1@fAQ1AQ3AO5S3kQ1@O2S3lQ1BQ11Q18Q1>Q1?f@O1Q1@fAQ1AQ1EQ1GO1O5S3mQ1@O2S3nQ1@Q1EQ1GO1n0100000020000Q3An0100000020000Q3?n0100000020000Q3=n0100000020100Q3;n0100000020100Q39n0100000020100Q37n0100000020100Q35n0100000020100Q33n0100000020100Q31n0100000020100Q2~n0100000020100Q2|n0100000020100Q2zn0100000020100Q2wn0100000020100Q1=n0100000020100S3of?O2Q3of?n0100000020100S3pQ1BQ11Q2vQ1EQ1GO1Q3oO2Q3oQ1BQ11Q3nQ1BQ11Q2vQ3AQ3oO2Q3oQ1BQ11Q3lQ1BQ11Q2vQ3?Q3oO2Q3oQ1BQ11Q3jQ1BQ11Q2vQ3=Q3oO2Q3oQ1BQ11Q3hQ1BQ11Q2vQ3;Q3oO2Q3oQ1BQ11Q3fQ1BQ11Q2vQ39Q3oO2Q3oQ1BQ11Q3dQ1BQ11Q2vQ37Q3oO2Q3oQ1BQ11Q3bQ1BQ11Q2vQ35Q3oO2Q3oQ1BQ11Q3`Q1BQ11Q2vQ33Q3oO2Q3oQ1BQ11Q3^Q1BQ11Q2vQ31Q3oO2Q3oQ1BQ11Q3\Q1BQ11Q2vQ2~Q3oO2Q3oQ1BQ11Q3ZQ1BQ11Q2vQ2|Q3oO2Q3oQ1BQ11Q3XQ1BQ11Q2vQ2zQ3oO2Q3oQ1BQ11Q3VQ1BQ11Q2vQ2wQ3oO2Q3oQ1BQ11Q3TQ1BQ11Q2vQ3EQ3oO2Q3oQ1BQ11Q18Q1>Q1?f@O1Q1@fAQ1AQ3EO5Q1@O2Q1BQ11Q2vQ3FQ3oO2Q3oQ1BQ11Q18Q1>Q1?f@O1Q1@fAQ1AQ3FO5Q1@O2Q3oQ3Fn0100000020100n0100000020101Q3En0100000020100n0100000020101Q2wn0100000020100n0100000020101Q2zn0100000020100n0100000020101Q2|n0100000020100n0100000020101Q2~n0100000020100n0100000020101Q31n0100000020100n0100000020101Q33n0100000020100n0100000020101Q35n0100000020100n0100000020101Q37n0100000020100n0100000020101Q39n0100000020100n0100000020101Q3;n0100000020100n0100000020101Q3=n0100000020100n0100000020101Q3?n0100000020100n0100000020101Q3An0100000020100n0100000020101Q1EQ1GO1n0100000020100n0100000020101S3qO2Q3qQ3pn0100000020101S3rQ3oQ1aQ1WQ1EQ1GO1Q3rO2Q1EQ1GO1O2Q1bQ10Q10Q1cQ1?f@O1Q1@fAQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1fQ3AQ3mO3S3sQ3?g00mgS3tQ1eQ1fQ3AQ3mQ3AO4Q3kO2S3uO3S3vQ3=Q3tQ1eQ3sQ3?Q3uQ3?O4Q3iO2S3wO3S3xQ3;Q3tQ1eQ3vQ3=Q3wQ3=O4Q3gO2S3yO3S3zQ39Q3tQ1eQ3xQ3;Q3yQ3;O4Q3eO2S3{O3S3|Q37Q3tQ1eQ3zQ39Q3{Q39O4Q3cO2S3}O3S3~Q35Q3tQ1eQ3|Q37Q3}Q37O4Q3aO2S40O3S41Q33Q3tQ1eQ3~Q35Q40Q35O4Q3_O2S42O3S43Q31Q3tQ1eQ41Q33Q42Q33O4Q3]O2S44O3S45Q2~Q3tQ1eQ43Q31Q44Q31O4Q3[O2S46O3S47Q2|Q3tQ1eQ45Q2~Q46Q2~O4Q3YO2S48O3S49Q2zQ3tQ1eQ47Q2|Q48Q2|O4Q3WO2S4:O3S4;Q2wQ3tQ1eQ49Q2zQ4:Q2zO4Q3UO2S4<O3Q3EQ3tQ1eQ4;Q2wQ4<Q2wO4Q3SO2O3Q1AO5O3Q1kQ1mQ1@O:f=O3Q14Q12Q1`Q16fAfBQ1BQ11Q1XQ1BQ11Q1XQ1BQ11Q18Q1>Q1?fAO1Q1@fBQ1AQ1=O5Q1@O2Q1BQ11Q18Q1>Q1?fAO1Q1@fBQ1AQ2wO5S4=Q1@O2S4>Q1BQ11Q18Q1>Q1?fAO1Q1@fBQ1AQ2zO5S4?Q1@O2S4@Q1BQ11Q18Q1>Q1?fAO1Q1@fBQ1AQ2|O5S4AQ1@O2S4BQ1BQ11Q18Q1>Q1?fAO1Q1@fBQ1AQ2~O5S4CQ1@O2S4DQ1BQ11Q18Q1>Q1?fAO1Q1@fBQ1AQ31O5S4EQ1@O2S4FQ1BQ11Q18Q1>Q1?fAO1Q1@fBQ1AQ33O5S4GQ1@O2S4HQ1BQ11Q18Q1>Q1?fAO1Q1@fBQ1AQ35O5S4IQ1@O2S4JQ1BQ11Q18Q1>Q1?fAO1Q1@fBQ1AQ37O5S4KQ1@O2S4LQ1BQ11Q18Q1>Q1?fAO1Q1@fBQ1AQ39O5S4MQ1@O2S4NQ1BQ11Q18Q1>Q1?fAO1Q1@fBQ1AQ3;O5S4OQ1@O2S4PQ1BQ11Q18Q1>Q1?fAO1Q1@fBQ1AQ3=O5S4QQ1@O2S4RQ1BQ11Q18Q1>Q1?fAO1Q1@fBQ1AQ3?O5S4SQ1@O2S4TQ1BQ11Q18Q1>Q1?fAO1Q1@fBQ1AQ3AO5S4UQ1@O2S4VQ1BQ11Q18Q1>Q1?fAO1Q1@fBQ1AQ1EQ1GO1O5S4WQ1@O2S4XQ1@Q1EQ1GO1n0100000020000Q3An0100000020000Q3?n0100000020000Q3=n0100000020100Q3;n0100000020100Q39n0100000020100Q37n0100000020100Q35n0100000020100Q33n0100000020100Q31n0100000020100Q2~n0100000020100Q2|n0100000020100Q2zn0100000020100Q2wn0100000020100Q1=n0100000020100S4Yf@O2Q4Yf@n0100000020100S4ZQ1BQ11Q2vQ1EQ1GO1Q4YO2Q4YQ1BQ11Q4XQ1BQ11Q2vQ3AQ4YO2Q4YQ1BQ11Q4VQ1BQ11Q2vQ3?Q4YO2Q4YQ1BQ11Q4TQ1BQ11Q2vQ3=Q4YO2Q4YQ1BQ11Q4RQ1BQ11Q2vQ3;Q4YO2Q4YQ1BQ11Q4PQ1BQ11Q2vQ39Q4YO2Q4YQ1BQ11Q4NQ1BQ11Q2vQ37Q4YO2Q4YQ1BQ11Q4LQ1BQ11Q2vQ35Q4YO2Q4YQ1BQ11Q4JQ1BQ11Q2vQ33Q4YO2Q4YQ1BQ11Q4HQ1BQ11Q2vQ31Q4YO2Q4YQ1BQ11Q4FQ1BQ11Q2vQ2~Q4YO2Q4YQ1BQ11Q4DQ1BQ11Q2vQ2|Q4YO2Q4YQ1BQ11Q4BQ1BQ11Q2vQ2zQ4YO2Q4YQ1BQ11Q4@Q1BQ11Q2vQ2wQ4YO2Q4YQ1BQ11Q4>Q1BQ11Q2vQ3EQ4YO2Q4YQ1BQ11Q18Q1>Q1?fAO1Q1@fBQ1AQ3EO5Q1@O2Q1BQ11Q2vQ3FQ4YO2Q4YQ1BQ11Q18Q1>Q1?fAO1Q1@fBQ1AQ3FO5Q1@O2Q4YQ3Fn0100000020100n0100000020101Q3En0100000020100n0100000020101Q2wn0100000020100n0100000020101Q2zn0100000020100n0100000020101Q2|n0100000020100n0100000020101Q2~n0100000020100n0100000020101Q31n0100000020100n0100000020101Q33n0100000020100n0100000020101Q35n0100000020100n0100000020101Q37n0100000020100n0100000020101Q39n0100000020100n0100000020101Q3;n0100000020100n0100000020101Q3=n0100000020100n0100000020101Q3?n0100000020100n0100000020101Q3An0100000020100n0100000020101Q1EQ1GO1n0100000020100n0100000020101S4[O2Q4[Q4Zn0100000020101S4\Q4YQ1aQ1WQ1EQ1GO1Q4\O2Q1EQ1GO1O2Q1bQ10Q10Q1cQ1?fAO1Q1@fBQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1fQ3AQ4WO3S4]Q3?Q3tQ1eQ1fQ3AQ4WQ3AO4Q4UO2S4^O3S4_Q3=Q3tQ1eQ4]Q3?Q4^Q3?O4Q4SO2S4`O3S4aQ3;Q3tQ1eQ4_Q3=Q4`Q3=O4Q4QO2S4bO3S4cQ39Q3tQ1eQ4aQ3;Q4bQ3;O4Q4OO2S4dO3S4eQ37Q3tQ1eQ4cQ39Q4dQ39O4Q4MO2S4fO3S4gQ35Q3tQ1eQ4eQ37Q4fQ37O4Q4KO2S4hO3S4iQ33Q3tQ1eQ4gQ35Q4hQ35O4Q4IO2S4jO3S4kQ31Q3tQ1eQ4iQ33Q4jQ33O4Q4GO2S4lO3S4mQ2~Q3tQ1eQ4kQ31Q4lQ31O4Q4EO2S4nO3S4oQ2|Q3tQ1eQ4mQ2~Q4nQ2~O4Q4CO2S4pO3S4qQ2zQ3tQ1eQ4oQ2|Q4pQ2|O4Q4AO2S4rO3S4sQ2wQ3tQ1eQ4qQ2zQ4rQ2zO4Q4?O2S4tO3Q3EQ3tQ1eQ4sQ2wQ4tQ2wO4Q4=O2O3Q1AO5O3Q1kQ1mQ1@O:f>O3Q14Q13Q1rQ1@Q1@Q1BQ11Q2vQ1EQ1GO1Q1BQ11Q18Q1>Q1?fBO1Q1@fCQ1AQ1=O5Q1@O2Q1BQ11Q18Q1>Q1?fBO1Q1@fCQ1AQ2wO5Q1@O2S4uQ1BQ11Q18Q1>Q1?fBO1Q1@fCQ1AQ2zO5Q1@O2S4vQ1BQ11Q18Q1>Q1?fBO1Q1@fCQ1AQ2|O5Q1@O2S4wQ1BQ11Q18Q1>Q1?fBO1Q1@fCQ1AQ2~O5Q1@O2S4xQ1BQ11Q18Q1>Q1?fBO1Q1@fCQ1AQ31O5Q1@O2S4yQ1BQ11Q18Q1>Q1?fBO1Q1@fCQ1AQ33O5Q1@O2S4zQ1BQ11Q18Q1>Q1?fBO1Q1@fCQ1AQ35O5Q1@O2S4{Q1BQ11Q18Q1>Q1?fBO1Q1@fCQ1AQ37O5Q1@O2S4|Q1BQ11Q18Q1>Q1?fBO1Q1@fCQ1AQ39O5Q1@O2S4}Q1BQ11Q18Q1>Q1?fBO1Q1@fCQ1AQ3;O5Q1@O2S4~Q1BQ11Q18Q1>Q1?fBO1Q1@fCQ1AQ3=O5Q1@O2S50Q1BQ11Q18Q1>Q1?fBO1Q1@fCQ1AQ3?O5Q1@O2S51Q1BQ11Q18Q1>Q1?fBO1Q1@fCQ1AQ3AO5Q1@O2S52Q1BQ11Q18Q1>Q1?fBO1Q1@fCQ1AQ1EQ1GO1O5Q1@O2S53Q1@Q1EQ1GO1n0100000020000Q3An0100000020000Q3?n0100000020000Q3=n0100000020100Q3;n0100000020100Q39n0100000020100Q37n0100000020100Q35n0100000020100Q33n0100000020100Q31n0100000020100Q2~n0100000020100Q2|n0100000020100Q2zn0100000020100Q2wn0100000020100Q1=n0100000020100S54O2Q54Q1BQ11Q53Q1BQ11Q2vQ3AQ54O2Q54Q1BQ11Q52Q1BQ11Q2vQ3?Q54O2Q54Q1BQ11Q51Q1BQ11Q2vQ3=Q54O2Q54Q1BQ11Q50Q1BQ11Q2vQ3;Q54O2Q54Q1BQ11Q4~Q1BQ11Q2vQ39Q54O2Q54Q1BQ11Q4}Q1BQ11Q2vQ37Q54O2Q54Q1BQ11Q4|Q1BQ11Q2vQ35Q54O2Q54Q1BQ11Q4{Q1BQ11Q2vQ33Q54O2Q54Q1BQ11Q4zQ1BQ11Q2vQ31Q54O2Q54Q1BQ11Q4yQ1BQ11Q2vQ2~Q54O2Q54Q1BQ11Q4xQ1BQ11Q2vQ2|Q54O2Q54Q1BQ11Q4wQ1BQ11Q2vQ2zQ54O2Q54Q1BQ11Q4vQ1BQ11Q2vQ2wQ54O2Q54Q1BQ11Q4uQ1BQ11Q2vQ3EQ54O2Q54Q1BQ11Q18Q1>Q1?fBO1Q1@fCQ1AQ3EO5Q1@O2Q1BQ11Q2vQ3FQ54O2Q54Q1BQ11Q18Q1>Q1?fBO1Q1@fCQ1AQ3FO5Q1@O2Q54Q3Fn0100000020100n0100000020101Q3En0100000020100n0100000020101Q2wn0100000020100n0100000020101Q2zn0100000020100n0100000020101Q2|n0100000020100n0100000020101Q2~n0100000020100n0100000020101Q31n0100000020100n0100000020101Q33n0100000020100n0100000020101Q35n0100000020100n0100000020101Q37n0100000020100n0100000020101Q39n0100000020100n0100000020101Q3;n0100000020100n0100000020101Q3=n0100000020100n0100000020101Q3?n0100000020100n0100000020101Q3An0100000020100n0100000020101Q1EQ1GO1n0100000020100n0100000020101S55Q1@Q1BQ11Q1XQ1BQ11Q1XQ54fAO2Q54fAn0100000020100S56Q55O2Q55Q56n0100000020101S57Q1@Q1uQ1WQ1EQ1GO1Q57O2Q55Q3Lf@O;f>O3Q1}Q12Q1`Q16fCfDQ1BQ11Q1XQ1BQ11Q1XQ1BQ11Q18Q1>Q1?fCO1Q1@fDQ1AQ1=O5Q1@O2Q1BQ11Q18Q1>Q1?fCO1Q1@fDQ1AQ2wO5S58Q1@O2S59Q1BQ11Q18Q1>Q1?fCO1Q1@fDQ1AQ2zO5S5:Q1@O2S5;Q1BQ11Q18Q1>Q1?fCO1Q1@fDQ1AQ2|O5S5<Q1@O2S5=Q1BQ11Q18Q1>Q1?fCO1Q1@fDQ1AQ2~O5S5>Q1@O2S5?Q1BQ11Q18Q1>Q1?fCO1Q1@fDQ1AQ31O5S5@Q1@O2S5AQ1BQ11Q18Q1>Q1?fCO1Q1@fDQ1AQ33O5S5BQ1@O2S5CQ1BQ11Q18Q1>Q1?fCO1Q1@fDQ1AQ35O5S5DQ1@O2S5EQ1BQ11Q18Q1>Q1?fCO1Q1@fDQ1AQ37O5S5FQ1@O2S5GQ1BQ11Q18Q1>Q1?fCO1Q1@fDQ1AQ39O5S5HQ1@O2S5IQ1BQ11Q18Q1>Q1?fCO1Q1@fDQ1AQ3;O5S5JQ1@O2S5KQ1BQ11Q18Q1>Q1?fCO1Q1@fDQ1AQ3=O5S5LQ1@O2S5MQ1BQ11Q18Q1>Q1?fCO1Q1@fDQ1AQ3?O5S5NQ1@O2S5OQ1BQ11Q18Q1>Q1?fCO1Q1@fDQ1AQ3AO5S5PQ1@O2S5QQ1BQ11Q18Q1>Q1?fCO1Q1@fDQ1AQ1EQ1GO1O5S5RQ1@O2S5SQ1@Q1EQ1GO1n0100000020000Q3An0100000020000Q3?n0100000020000Q3=n0100000020100Q3;n0100000020100Q39n0100000020100Q37n0100000020100Q35n0100000020100Q33n0100000020100Q31n0100000020100Q2~n0100000020100Q2|n0100000020100Q2zn0100000020100Q2wn0100000020100Q1=n0100000020100S5TfBO2Q5TfBn0100000020100S5UQ1BQ11Q2vQ1EQ1GO1Q5TO2Q5TQ1BQ11Q5SQ1BQ11Q2vQ3AQ5TO2Q5TQ1BQ11Q5QQ1BQ11Q2vQ3?Q5TO2Q5TQ1BQ11Q5OQ1BQ11Q2vQ3=Q5TO2Q5TQ1BQ11Q5MQ1BQ11Q2vQ3;Q5TO2Q5TQ1BQ11Q5KQ1BQ11Q2vQ39Q5TO2Q5TQ1BQ11Q5IQ1BQ11Q2vQ37Q5TO2Q5TQ1BQ11Q5GQ1BQ11Q2vQ35Q5TO2Q5TQ1BQ11Q5EQ1BQ11Q2vQ33Q5TO2Q5TQ1BQ11Q5CQ1BQ11Q2vQ31Q5TO2Q5TQ1BQ11Q5AQ1BQ11Q2vQ2~Q5TO2Q5TQ1BQ11Q5?Q1BQ11Q2vQ2|Q5TO2Q5TQ1BQ11Q5=Q1BQ11Q2vQ2zQ5TO2Q5TQ1BQ11Q5;Q1BQ11Q2vQ2wQ5TO2Q5TQ1BQ11Q59Q1BQ11Q2vQ3EQ5TO2Q5TQ1BQ11Q18Q1>Q1?fCO1Q1@fDQ1AQ3EO5Q1@O2Q1BQ11Q2vQ3FQ5TO2Q5TQ1BQ11Q18Q1>Q1?fCO1Q1@fDQ1AQ3FO5Q1@O2Q5TQ3Fn0100000020100n0100000020101Q3En0100000020100n0100000020101Q2wn0100000020100n0100000020101Q2zn0100000020100n0100000020101Q2|n0100000020100n0100000020101Q2~n0100000020100n0100000020101Q31n0100000020100n0100000020101Q33n0100000020100n0100000020101Q35n0100000020100n0100000020101Q37n0100000020100n0100000020101Q39n0100000020100n0100000020101Q3;n0100000020100n0100000020101Q3=n0100000020100n0100000020101Q3?n0100000020100n0100000020101Q3An0100000020100n0100000020101Q1EQ1GO1n0100000020100n0100000020101S5VO2Q5VQ5Un0100000020101S5WQ5TQ1aQ1WQ1EQ1GO1Q5WO2Q1EQ1GO1O2Q1bQ10Q10Q1cQ1?fCO1Q1@fDQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1eQ1fQ3AQ5RO3S5XQ3?Q3tQ1eQ1fQ3AQ5RQ3AO4Q5PO2S5YO3S5ZQ3=Q3tQ1eQ5XQ3?Q5YQ3?O4Q5NO2S5[O3S5\Q3;Q3tQ1eQ5ZQ3=Q5[Q3=O4Q5LO2S5]O3S5^Q39Q3tQ1eQ5\Q3;Q5]Q3;O4Q5JO2S5_O3S5`Q37Q3tQ1eQ5^Q39Q5_Q39O4Q5HO2S5aO3S5bQ35Q3tQ1eQ5`Q37Q5aQ37O4Q5FO2S5cO3S5dQ33Q3tQ1eQ5bQ35Q5cQ35O4Q5DO2S5eO3S5fQ31Q3tQ1eQ5dQ33Q5eQ33O4Q5BO2S5gO3S5hQ2~Q3tQ1eQ5fQ31Q5gQ31O4Q5@O2S5iO3S5jQ2|Q3tQ1eQ5hQ2~Q5iQ2~O4Q5>O2S5kO3S5lQ2zQ3tQ1eQ5jQ2|Q5kQ2|O4Q5<O2S5mO3S5nQ2wQ3tQ1eQ5lQ2zQ5mQ2zO4Q5:O2S5oO3Q3EQ3tQ1eQ5nQ2wQ5oQ2wO4Q58O2O3Q1AO5O3Q1kQ1mQ1@O:S5pQ12Q1wQ14Q11Q1xf0O1Q1@O3Q1wQ14Q10Q1yf0O1Q1kO3Q14Q10Q1zf0O1Q1mO3O2O2pB0125g00nDS5qQ14Q11Q1@Q1@O3S5rQ1wQ14Q10Q1kQ1kO3S5sQ14Q10Q1mQ1mO3S5tO2S5ug00n_S5vQ11Q1@O2Q5qQ5sQ5tQ5vQ10Q1kO2Q5vQ10Q1mO2O4O4Q1wQ5rQ5uO2dQ1wQ14Q11Q1xQ5pO1Q1@O3Q1wQ14Q10Q1yQ5pO1Q1kO3Q14Q10Q1zQ5pO1Q1mO3O2O2ef@f1O6i292_HpB0129i2:2HcpB012:f0O1pB2128f0O1pB2128pB0122i2;1bn0112;01020001f1O1pB212;pB0122n0112;01020001f1O1pB212;pB0122pB0121f0O1Q14Q15Q1UQ17f5f4O2O3Q1}Q15Q1UQ2NQ21Q2Af0O6Q1~Q22Q2Bf0O2pB2128pB0122i2<1oi2=1zn10112<01021112=00f1O1pB212<pB0122n0112;01020101f1O1pB212;pB0122pB0126pB0125i2>2t0pB012>i2?5root0pB012?i2@5codespB012@i2A4lenspB012Ao").
Qed.

(** THE MAIN RESULT.  One premise, on the caller's table, and it is exactly the
    C's unzeroed [ZALLOC] — the honest residue, not a convenience. *)
Theorem it_model_leafpos : forall lens codes root0 t0 out,
  0 <= codes ->
  (forall i, 0 <= i < codes -> 0 <= lens i <= 15) ->
  1 <= root0 <= 15 ->
  LeafPosT t0 ->
  it_model CT_DISTS lens codes root0 t0 = Some out ->
  LeafPosT (o_tbl out).
Proof.
  intros lens codes root0 t0 out Hcodes Hlens Hroot0 Ht0 Hmodel.
  unfold it_model in Hmodel.
  destruct (it_pre CT_DISTS lens codes root0 t0) as [ | temp | | c st] eqn:Hpre.
  - injection Hmodel as <-. cbn [o_tbl]. exact Ht0.
  - rewrite (it_pre_empty_shape CT_DISTS lens codes root0 t0 temp Hpre) in Hmodel.
    injection Hmodel as <-. cbn [o_tbl].
    apply leafpos_tset; [apply leafpos_tset; [exact Ht0|]|];
      apply leafpos_marker; vm_compute; discriminate.
  - injection Hmodel as <-. cbn [o_tbl]. exact Ht0.
  - destruct (cov_pre CT_DISTS lens codes root0 t0 c st Hcodes Hlens Hroot0 Hpre)
      as [Hctx Hinv].
    destruct (it_pre_go_dists lens codes root0 t0 c st Hpre) as (Hm & Hb & He).
    assert (Htbl : LeafPosT (s_tbl st))
      by (rewrite (it_pre_go_tbl CT_DISTS lens codes root0 t0 c st Hpre); exact Ht0).
    destruct (it_loop (S (Z.to_nat codes)) c st) as [[st'|st'|tt]|] eqn:Hloop;
      try discriminate Hmodel; injection Hmodel as <-; cbn [o_tbl].
    + apply leafpos_finish.
      exact (leafpos_loop (S (Z.to_nat codes)) c (sw_cnt lens codes) st
               (ItBreak st') Hctx Hinv Hm Hb He Htbl Hloop).
    + exact (leafpos_loop (S (Z.to_nat codes)) c (sw_cnt lens codes) st
               (ItOverflow tt) Hctx Hinv Hm Hb He Htbl Hloop).
Qed.

(** And the form the call site consumes: standing behind BOTH tests the decoder
    already performs, the value it hands to [set_offset] is positive. *)
Corollary it_model_dist_offset_pos : forall lens codes root0 t0 out i,
  0 <= codes ->
  (forall j, 0 <= j < codes -> 0 <= lens j <= 15) ->
  1 <= root0 <= 15 ->
  LeafPosT t0 ->
  it_model CT_DISTS lens codes root0 t0 = Some out ->
  Z.land (c_op (o_tbl out i)) 240 <> 0 ->
  Z.land (c_op (o_tbl out i)) 64 = 0 ->
  1 <= c_val (o_tbl out i).
Proof.
  intros lens codes root0 t0 out i Hcodes Hlens Hroot0 Ht0 Hmodel H240 H64.
  exact (it_model_leafpos lens codes root0 t0 out Hcodes Hlens Hroot0 Ht0 Hmodel
           i H240 H64).
Qed.

(* ######################################################################### *)
(* 6.  THE PREMISE IS SATISFIABLE, THE CONCLUSION IS NOT VACUOUS, AND THE      *)
(*     GUARD CLAUSE IS NECESSARY                                              *)
(* ######################################################################### *)

(** The premise holds of the table the [makefixed] call sites pass, so it is not
    an unsatisfiable shape. *)
Lemma leafpos_tnone : LeafPosT tnone.
Proof.
  intros i Hne _. exfalso. apply Hne.
  (* [mkCode] is a CONSTRUCTOR, not a definition: [unfold] on it fails with
     "cannot coerce to an evaluable reference".  Project instead. *)
  unfold tnone. cbn [c_op]. reflexivity.
Qed.

Definition lens_dist_122 : zarr := zlist [1;2;2].

(** A real accepted DISTS call where BOTH antecedents HOLD — so the conclusion is
    doing work rather than being excluded.  Computed: all
    four root entries have [op = 16], hence [op & 240 = 16 <> 0] and
    [op & 64 = 0], with values [1;2;1;3].  The positivity below is taken FROM the
    theorem, not from that dump. *)
Example it_model_leafpos_instantiated :
  exists out,
    it_model CT_DISTS lens_dist_122 3 2 tnone = Some out
    /\ Z.land (c_op (o_tbl out 0)) 240 <> 0
    /\ Z.land (c_op (o_tbl out 0)) 64 = 0
    /\ 1 <= c_val (o_tbl out 0).
Proof.
  assert (H3 : 0 <= 3) by lia.
  assert (Hr2 : 1 <= 2 <= 15) by lia.
  assert (Hlens : forall i, 0 <= i < 3 -> 0 <= lens_dist_122 i <= 15).
  { intros i Hi. assert (Hd : i = 0 \/ i = 1 \/ i = 2) by lia.
    destruct Hd as [H0 | [H1 | H2]].
    - rewrite H0. assert (E : lens_dist_122 0 = 1) by reflexivity. rewrite E. lia.
    - rewrite H1. assert (E : lens_dist_122 1 = 2) by reflexivity. rewrite E. lia.
    - rewrite H2. assert (E : lens_dist_122 2 = 2) by reflexivity. rewrite E. lia. }
  destruct (it_model CT_DISTS lens_dist_122 3 2 tnone) as [out|] eqn:E;
    [|vm_compute in E; discriminate].
  exists out. split; [reflexivity|].
  assert (Hop : c_op (o_tbl out 0) = 16)
    by (vm_compute in E; injection E as E'; rewrite <- E'; vm_compute; reflexivity).
  assert (H240 : Z.land (c_op (o_tbl out 0)) 240 <> 0)
    by (rewrite Hop; vm_compute; discriminate).
  assert (H64 : Z.land (c_op (o_tbl out 0)) 64 = 0)
    by (rewrite Hop; vm_compute; reflexivity).
  split; [exact H240|]. split; [exact H64|].
  exact (it_model_dist_offset_pos lens_dist_122 3 2 tnone out 0
           H3 Hlens Hr2 leafpos_tnone E H240 H64).
Qed.

(** AND THE [240] CLAUSE IS NOT DECORATION.  Drop it and the statement is false
    of a real accepted call — at any index the call never wrote, where the entry's
    [op] is 0, [op & 64 = 0] holds and [c_val] is 0.  Kept as a Qed'd refutation
    for the same reason as the distance-offset one: the premise is not removable.
    (This is also the general form of
    the default-entry trap: the index bound and this clause exclude the
    same entries, and the clause is the one the CONSUMER already computes.) *)
Theorem leaf240_clause_necessary :
  ~ (forall lens codes root0 t0 out,
        LeafPosT t0 ->
        it_model CT_DISTS lens codes root0 t0 = Some out ->
        forall i, Z.land (c_op (o_tbl out i)) 64 = 0 -> 1 <= c_val (o_tbl out i)).
Proof.
  intro H.
  destruct (it_model CT_DISTS lens_dist_122 3 2 tnone) as [out|] eqn:E;
    [|vm_compute in E; discriminate].
  assert (Hop : Z.land (c_op (o_tbl out 100)) 64 = 0)
    by (vm_compute in E; injection E as E'; rewrite <- E'; vm_compute; reflexivity).
  pose proof (H lens_dist_122 3 2 tnone out leafpos_tnone E 100 Hop) as Hpos.
  assert (Hval : c_val (o_tbl out 100) = 0)
    by (vm_compute in E; injection E as E'; rewrite <- E'; vm_compute; reflexivity).
  rewrite Hval in Hpos. lia.
Qed.

Print Assumptions maxbits_is_15.
Print Assumptions dext_l_length_is_32.
Print Assumptions dbase_l_length_is_32.
Print Assumptions forallb_range.
Print Assumptions land240_b_all.
Print Assumptions land_small_240.
Print Assumptions leafpos_ptr.
Print Assumptions leafpos_op_zero.
Print Assumptions leafpos_marker.
Print Assumptions dist_leaf_b_all.
Print Assumptions dist_leaf_in_range.
Print Assumptions dext_above.
Print Assumptions dext_below.
Print Assumptions dbase_below.
Print Assumptions leafpos_dist_entry.
Print Assumptions leafpos_here_dists.
Print Assumptions it_subsz_ge.
Print Assumptions it_subsz_le.
Print Assumptions leafpos_tset.
Print Assumptions leafpos_fill.
Print Assumptions ptr_shape.
Print Assumptions leafpos_step_cont.
Print Assumptions leafpos_step_break.
Print Assumptions leafpos_step_over.
Print Assumptions leafpos_loop.
Print Assumptions leafpos_finish.
Print Assumptions it_pre_go_dists.
Print Assumptions it_model_leafpos.
Print Assumptions it_model_dist_offset_pos.
Print Assumptions leafpos_tnone.
Print Assumptions it_model_leafpos_instantiated.
Print Assumptions leaf240_clause_necessary.
