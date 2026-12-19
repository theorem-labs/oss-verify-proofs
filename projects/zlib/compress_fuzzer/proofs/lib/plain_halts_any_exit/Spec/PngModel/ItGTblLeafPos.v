(** * OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel.ItGTblLeafPos — guarded positivity of distance-table values

    huffman-id's remaining case. They need, at [inf_DIST]'s [set_offset]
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

    Relation to [gd/GtDistOffset.v] (delivered earlier today): that file proves
    the IN-RANGE guarded form ([0 <= k < 32]) plus the refutation of the
    unguarded one.  This file needs the ALL-[k] form, because the work symbol's
    range is not available at this layer — and does not need it, since an
    out-of-range [dext] is 0 and the [240] clause excludes it.  Different
    statement, not a copy; the two scratch trees also sit at different logical
    roots, so neither can import the other.

    GTBL-ARMS, 2026-08-18.  Scratch; not landed. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel
  Require Import Base Inftrees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import ItGTblRev ItGTblGeom ItGTblSortWin ItGTblCover ItGTblRepl.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_ItGTblLeafPos () := KReplay.lz_vm "##UBC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel4Base4zarrI47Corelib7Numbers7BinNums1Z00!tEytblI!t#q8Inftrees5ItCtx00!t-{4ItSt00!vT,4Init5Logic2eq!tG}5ItPre!wXt!t-+6it_pre!t,{8CT_DISTSK!v>~re04C56Stdlib6ZArith6BinInt1Z3eqb!uT{:it_findmaxK!y019Datatypes3nat02!sEA1!to{7MAXBITS!xM|it_count!wE<6to_natK!#3u>1!#3uv5zzeroI!w>;4bool00!zU~Pre02!#6Gwtset!t#w7mkCodeT!ws@2!sD=8positive!sKI3!wc<6option!#5L|8it_kraft!t/{=it_incomplete!y|~Pre!#3E|9it_enough!~>=shiftl!#6}<lt!#6}~!#6}$in!w$~Pre03!t-~Ctx01!v^=subC!#93;snd!#91{it_sort!t-~_offs!#EAx!#5xt!u/,CT_LEN!#<B{5lbas!#Bo{5d!t+~s4lex!w?|4dext!#9OF1!}d{!#I|$1!#I|73and!#:O|7x_match!t-{6x_!y-~s7x_extraC!vX76eq_ind!vt85False!#N794True00K!sB=1!t?89!s{$_ind!sE87f_equa!#:r=geb!sC=addK!y7<1!sA82eq01".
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
   rt-scout's rule (hours old, from a lane whose premise carried a hand-converted
   constant wrong by 512 while every gate stayed green): every constant in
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
    the registered [lia] blowup shape (the search branches per disjunct), and the
    membership route below is linear.  This file also cannot use
    [CbEmit.forallb_zseq'] — that spec file is not in this lane's [-Q] tree, and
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
       documents, hit here by me, in the next file along. *)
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
  ltac2:(KReplay.run1z (kr_t_ItGTblLeafPos ()) [] "#%Obp%1p%2p%3p%4p%5p'2g0000S10g001IS11Q11g001gg003@S12g004`S13g006?S14g006YS15g0089g009XS16f5f4f3f2O5g00;9S17f1f0O2O3g00<YS18g00=6S19g00>YS1:Q!s%Lg00?8O1!s$=S1;O1S1<g00?WS1=g00A7S1>g00BXS1?f5O1g00C8S1@f6g00CVS1AO4O3Q1@O2g00E0S1BQ1BQ14Q15!s/$5f0g00EPS1Cg00G0S1DQ1Df5Q1@g00HIg00IeS1Eg00JCS1FQ!s%1g00JhS1G!tn%HO1S1IO1S1J!s7%KO1Q1EQ1GO1Q1@O3S1LO3!s8,LO3O1S1Mg00KMS1NQ11Q!w8$KoS1OQ1<!sQ,!s-'>Q1?f7!su$f8Q1AO4S1PO4S1Q!uE%g00MPS1RQ16f0Q19!sk$=!s^&8!s^%9!s^&SO3S1T!x&$O6S1U!sh+PVS1VQ16g00R8S1W!tM,B!yM%RXS1X!s4%Q1XQ1Tf7O2!s,$n010!s#$2!z-%Yg00S5S1Z!xS$<O1S1[!su,TQ1SO4S1\O2Q1\Q1Y!se-101S1]O2S1^!x'$TXS1_Q17g00V8S1`Q16f8f9Q1]Q1Tg00WXS1aQ1^!t+'!s[$X5S1bQ10Q!{_$XRS1c!v#/g00Z2S1dQ1;!tc,Sg00[RS1eQ1A!x+2fO4Q1AO5O3S1g!uv$0Q18!vH%\kO2S1hg00^KS1i!sD/Q16O2S1jg00_iS1kQ1g!vF1!s401!sa'hg00aGS1l!s7'jg00bdS1m!sgG1Q1hQ!zw$dAS1n!zn$K!|X%!sF'jQ1@!uX$!{4%!sJ%!{2&oO1S1pO1O1!t8>0S1qO:g00dfS1r!st$@!x7$@!w]$!t'%n!s%~!t|'sO1S1tO1!s$[S1u!yQ$\Q1Sf6O;O2!vp1!v~3Ui201xi213lftn1011!v,$211121!wU57f4f3O2S1v!||$fES1wQ14!|[%f`S1xf5!y{&Q!s@&0g00h@S1y!s@%kO3!s=+i_S1z!s=%mO3O2O2S1{i221HpB1122f0!#57&CQ!#4}$4!wR$!#4&4Q17f3f!sg$|!th$k?S1}!sa$M!s+$5p-0f0g00k[S1~g00l8S20Q1~Q1~i231ii241ti251ci262stn0112300040010124!~%$25126i271epB0127g00lTS21Q1vf0O6Q!t%$m0S22Q1{f0O2i282H0pB2128!sY$2!uI'!#5{%Q!#5v>6!~=%7Q1AO4O4!#5-$Q!#5k4PO3S23O3Q!#5R&Q1V!}e$!#5H1Q!#5C-23f6O2!s,$!{r224Q1ZQ!#56,23Q1PO4S25O2Q25Q24!#56126O2S27O2Q1_Q17Q!#5+$7f8Q26!sd$aQ27!#5#+Q!#4z&Q!#4u$!#8V+!#4p0PQ!#4X-28!#3W'Q!#4F+jQ1kQ28!#46GQ!#41,Q1m!s]DqO:Q!~m+25!s+$6!s5$uQ27!s8$Pf5!|tF!|h5Q1|O3Q1Q!xw%O1!y#'!y30f0!xa<!y6$:!vV%;!#;N$29O3S2:!xuS:f9O2!s,$!xu3;!xu3:Q29O4S2<O2Q2<Q2;!xu3=O2S2>!xu2:f;Q2=Q2:!xu$>!xu=!uE,!xu029!xu1?!xu=?!xuY?!xuO<!s+$=!xu'>!v$$9f8!xuCS2@!xx:7f6f5O2S2A!#65+1Q1x!{~&!#6J,Q1y!s;%!#6E'Q1z!s8%!#6@&2B!#6;+!yf'2@Q17f7f6O2O3!yc&1!yc3;!wD%<!#3s$3O3!vB$!#E:1!yqP!t/2=!t/%>!zl&CO3S2Df!yb$Df<!z;3E!z;3DQ2CO4S2FO2Q2FQ2E!z;3GO2S2HO2S2I!z>0=f>Q2GQ2D!z>$H!z>=!to,!z>1C!z>1J!z>=J!z>YJ!z>OF!s+$G!z>'H!v'$Cf;!#45D7f!~J$S2K!y~2;!y~7;!y~4;!y~0L!#=;2UQ17f9f8O2S2MO3Q!#<o%U!#<o,Q!#<b&Q1~!#<P=!#<K$S2NQ21Q2K!#<I%Q22Q2Lf0O2!#<>6!zSZ<!xb%=!zS&OO3S2Pf;O2Q2Pf;!zS3Q!zS3PQ2OO4S2RO2Q2RQ2Q!zS3SO2S2T!#5h1<f=Q2SQ2P!zP$T!zP=!tl,!zP1O!zP1U!zP=U!zPYU!zPOR!s+$S!zP'T!v$$Of:!zP5Q!y/$2I!t;$!#3a3!v@-?f@!x&E?!v<%@!x&&VO3S2Wf>O2Q2Wf>!x&3X!x&3WQ2VO4S2YO2Q2YQ2X!x&3ZQ2WQ1a!yf/2ZO2S2[!wx=!tb,!wx1V!wx1\!wx=\!wxY\!wxOY!s+$Z!wx'[!uv$Vf=O;O2S2]!#3?4<f!s@$^!#3?1=!#3?6=!#3?3=!#3?/_!#3?2_Q17f;f:O2S2`!#3?+_!#3?-!#3<$20!#3?FQ21Q2^!#3<-_!#3<:!z-'>f?!z-E>!xJ%?!z-&aO3S2bf=O2Q2bf=!z-3c!z-3bQ2aO4S2dO2Q2dQ2c!z-3eQ2b!z-3eO2S2f!z-=!tb,!z-1a!z-1g!z-=g!z-Yg!z-Od!s+$e!z-'f!uv$af<O;O2Q2`O3g00mOS2h!w[$3!xg%Q13f0!sk,!vl1!wa2@!u}%A!wa&iO3S2jQ2iO4S2k!sd$!#Fw4jf?O2!s,$!x%3lQ2kO2Q2kQ2l!wk3m!u;&!wk/mO2S2n!sV$if>O;S2o!u-JA!u-%B!u-&pO3S2qQ2pO4S2r!u-:qf@O2!s,$!u-3sQ2rO2Q2rQ2s!u-3t!u-6tO2S2u!sV$pf?O;Q2of0!|m-11112401!|m3]!|m+4!wt$!ua+B!#U`$mlS2v!#<r28!#7\4Q1=O5Q1@O2!sK@!#Zw$sO1O1S2w!sX&S2x!s[Cn!#[T&!#YS$2y!s,%z!sh+{!tEE!s['|!s[+}!tEFo!s[%~!s['30!s[CpO1S31!sV+2!t3FH!t3$33!s[+4!s[CIO1S35!sV+6!sVCsO1S37!sV+8!sVB2yO1S39!sV+:!t-CoO1S3;!sV+<!sVCHO1S3!yI'S3>!vCF!xi%3?!s[+@!z%F!s[&A!s[+B!s[CGO!x&,C!{q$!s;%!}X1Q3A!s73!#4&1Q3!#9>-100Q3;!s739!s737!s735!s733!s731!s722~!s73|!s73z!s73w!s721!u12S3DO2Q3D!vZ&3C!s/&2vQ3AQ!sC2B!sC-?!sC3@!sC-=!sC3>!sC-;!sC3<!sC-9!sC3:!sC-7!sC38!sC-5!sC36!sC-3!sC34!sC-1!sC32!sC,2~!sC30!sC-|!sC2!#3~'2vQ2z!sC3{!sC-w!sC3x!sC,1EQ1tO1S3E!sK2!{@83E!#7E0!sg&JO1S3F!sgHF!sg'3DQ3F!y61!s401Q3E!sE@!z,3!sE3z!sEA|!sEA~!tiA1!sEA3!sEA5!sEA7!sEA9!sEA;!sEA=!sEA?!sEAA!sE@!#5:4!sJ4S3G!#@T83Df>!y,$!#Ng/100S3HQ3GO2Q3GQ3H!st3I!#@T43I!sS%!#L-$f;O3Q!#Dv%2!#Dv&2f0!#I^%AfBQ2tQ2qQ1aQ2u!#7b'!#G~3!#Bw+!#G~0p!#G~/3!#[R<3!#[RX3!#[RDS3K!uD&BfC!vy6!#E91B!u@%C!#E9$3LO3S3MfAO2Q3Mf!#:-1S3N!#F-13MQ3LO4S3OO2Q3OQ3N!wY3PQ3M!#K|13PO2!vy=!t_,!vy03L!vy1Q!vy=Q!vyYQ!vyDQ3Kf1!#G#D!#PE'@fAQ2mQ2j!ye$n!uj=!#Kf+!ye1i!uj1R!uj=R!ujYR!ujE2oO2Q17f=f<O2f1!#IM%2!uY-!yz6!#8B0!#N=,!#IJ<!sK/2wO5S3S!#Ah%T!sQ@zO5S3U!sQ&V!sQ@|O5S3W!sQ&!tt@2~O5S3Y!sQ&Z!sQ?31O5S3[!sQ&\!sQ@3O5S3]!sQ&^!sQ@5O5S3_!sQ&`!sQ@7O5S3a!sQ&b!sQ@9O5S3c!sQ&d!sQ@;O5S3e!sQ&f!sQ@=O5S3g!sQ&h!sQ@?O5S3i!sQ&j!sQ@AO5S3k!sQ&l!yj@!#H1&S3m!sV&n!#H4~!#H4~!#H4sof?O2Q3of!#=c1S3p!vr&!#T;,3o!sR$!s?&3n!sH,3A!sC3l!sC-?!sC3j!sC-=!sC3h!sC-;!sC3f!sC-9!sC3d!sC-7!sC3b!sC-5!sC3`!sC-3!sC3^!sC-!u{4\!sC,2~!sC3Z!sC-|!sC3X!sC-z!sC3V!sC-w!sC3T!t_-E!sC2!|<9!#HZ43F!s_H!#HR+o!#HR~!#HR~!#HR~!#HR~!#HR~!#HRMqO2Q3qQ3p!s?3r!yR$!#CB0r!#CB>!yo,e!s%LfQ3AQ3mO3S3sQ3?g00nIS3t!sB/Q3AO4Q3kO2S3uO3S3!#3[$!sJ$!s[$Q3uQ3?O4Q3iO2S3wO3S3xQ3;!sJ'!sV%wQ3=O4Q3gO2S3yO3S3zQ39!sJ'!sV%yQ3;O4Q3eO2S3{O3S3|Q37!sJ'!sV%{Q39O4Q3cO2S3}O3S3~Q35!sJ'!sV%}Q37O4Q3aO2S40O3S41Q33!sJ'!sV$40Q35O4Q3_O2S42O3S43Q31!sJ&!sV%42Q33O4Q3]O2S44O3S45Q2~!sJ'!sV$44Q31O4Q3[O2S46O3S47Q2|!sJ'!sV$46Q2~O4Q3YO2S48O3S49Q2z!sJ'!sV$48Q2|O4Q3WO2S4:O3S4;Q2w!sJ'!sV$4:Q2zO4Q3UO2S4<O3Q3E!sG'!sS$4<Q2wO4Q3S!$+{$AO5O3Q1kQ1mQ1@O:f=!#rX%2!#N1,!#4M%!#Do<!#i~,!#Do<!sK/2wO5S4=!#>K$4>!sQ@zO5S4?!sQ&@!sQ@|O5S4A!sQ&B!sQ@~O5S4C!sQ&D!sQ?31O5S4E!sQ&F!sQ@3O5S4G!sQ&H!sQ@5O5S4I!sQ&J!sQ@7O5S4K!sQ&L!sQ@9O5S4M!sQ&N!sQ@;O5S4O!sQ&P!sQ@=O5S4Q!sQ&R!sQ@?O5S4!#J8%4T!sQ@AO5S4!#J8%4V!yj@!#Do'4!#J=%4X!#Do~!#Do~!#Dor4Yf@O2Q4Y!#sW/!s@$!#A3,!#8n&4Y!sR$!s?&4!#A8,3A!sC3!#A8,3?!sC3!#A8-=!sC3R!sC-;!sC3P!sC-9!sC3N!sC-7!sC3L!sC-5!sC3J!sC-3!sC3H!sC-!u{4F!sC,2~!sC3D!sC-|!sC3!#im,2z!sC3!#im,2w!sC3!#im-E!sC2!|<9!#Do7!s_G!#Do'4Y!#Do~!#Do~!#Do~!#Do~!#Do~!#DoL4[O2Q4[Q4Z!s?3\!yR$!#Do/4\!#Do>!yo,!#DoQ4WO3S4]Q3?Q!#Dj-4W!#Dj$4UO2S4^O3S4_!#Dj+!sV%4^!#Dj$4SO2S4`O3S4a!#Dj+!sV%4`!#Dj$4QO2S4bO3S4c!#Dj+!sV%4b!#Dj$4OO2S4dO3S4e!#Dj+!sV%4d!#Dj$4MO2S4fO3S4g!#Dj+!sV%4f!#Dj$4KO2S4hO3S4i!#Dj+!sV%4h!#Dj$4IO2S4jO3S4k!#Dj,!sV$4j!#Dj$4GO2S4lO3S4m!#Dj,!sV$4l!#Dj$4EO2S4nO3S4o!#Dj,!sV$4n!#Dj$4CO2S4pO3S4q!#Dj,!sV$4p!#Dj$4AO2S4rO3S4s!#Dj,!sV$4r!#Dj$4?O2S4t!#Dj/!sS$4t!#Dj$4=!#Dj9>!#Dj%!$,&2Q!$+}<!#iU,!#Dh<!sK/!$+p+4u!sN@!$+V'4v!sN@!$+I'4w!sN@!$+<'4x!sN?!$+4+4y!sN@!$+#'4z!sN@!$'w'4{!sN@!$'o'4|!sN@!$'g'4}!sN@!$'_'4~!sN@!$'W'50!sN@!$'J'5!xs@!$'=+5!xv@!#DA'!sS&3!#D>~!#D>~!#D>r54O2Q5!$$T&5!$Tv$!#Ch&!sC2!#?3-?!sC31!sC-=!sC3!$$z,3;!sC2!yG+!#Ch$!sC2!$%?,37!sC3|!sC-5!sC3!$%\,33!sC3z!sC-1!sC3y!sC,2~!sC3!$&>,2|!sC3w!sC-z!sC3v!sC-w!sC3u!t_-E!sC2!{`9!#Ch7!s_G!#Ch'54!#Ch~!#Ch~!#Ch~!#Ch~!#Ch~!#ChL55!$',854fA!y,$f!t22S56Q55O2Q55Q56!st37!$',457!sS%3Lf@O;!#>$$}!#[l+CfD!tM6!zr2C!zr%DQ!#>&>!sK/2wO5S58!#80%9!sQ@zO5S5:!sQ&;!sQ@|O5S5<!sQ&=!sQ@~O5S5>!sQ&?!sQ?31O5S5@!sQ&A!sQ@3O5S5B!sQ&C!sQ@5O5S5D!sQ&E!sQ@7O5S5F!sQ&G!sQ@9O5S5H!sQ&I!sQ@;O5S5J!sQ&K!sQ@=O5S5L!sQ&M!sQ@?O5S5N!sQ&O!sQ@AO5S5P!sQ&Q!yj@!#[l'5R!sV&S!#>T~!#>T~!#>TsTfBO2Q5TfB!s@3!$au$!#Hs/5T!sR$!s?&5S!sH,3A!sC3Q!sC-?!sC3O!sC-=!sC3M!sC-;!sC3K!sC-9!sC3I!sC-7!sC3G!sC-5!sC3E!sC-3!sC3!$Ey-!u{4A!sC,2~!sC3?!sC-|!sC3=!sC-z!sC3;!sC-w!sC39!t_-E!sC2!|<9!#?&8!s_F!#?&+T!#?&~!#?&~!#?&~!#?&~!#?&~!#?&MVO2Q5VQ5U!s?3W!yR$!#[l/5W!#[l>!yo,!#[lQ5RO3S5X!#[l25R!#[l$5PO2S5YO3S5Z!#[l+!sV%5Y!#[l$5NO2S5[O3S5\!#[l+!sV%5[!#[l$5LO2S5]O3S5^!#[l+!sV%5]!#[l$5JO2S5_O3S5`!#[l+!sV%5_!#[l$5HO2S5aO3S5b!#[l+!sV%5a!#[l$5FO2S5cO3S5d!#[l+!sV%5c!#[l$5DO2S5eO3S5f!#[l+!sV%5e!#[l$5BO2S5gO3S5h!#[l+!sV%5g!#[l$5@O2S5iO3S5j!#[l+!sV%5i!#[l$5>O2S5kO3S5l!#[l+!sV%5k!#[l$5<O2S5mO3S5n!#[l+!sV%5m!#[l$5:O2S5o!#[l-!sS%5o!#[l$58!#[l8S5pQ12!$m^/0!yF$!$m^1!s;$!$m^/!s8$!$m^%pB0125g00nfS5q!sq'@!sm$S5r!sp-k!sl$S5s!s7'm!sk$S5tO2S5ug00oAS5v!sf%O2Q5qQ5sQ5tQ5v!sf%O2!s1'mO2!%6G$wQ5rQ5uO2d!u>/Q5p!u?6!s<&!u@/!s9&!uA&ef@f1O6i292_H!uN$9i2:2Hc!s2$:f0O1!$nz$!s0,!$o+$i2;1bn0112;01!$CY$f1!sI&;!sI%!sDA!s+$1!vv%!$}[,5f4!x%%!$}X&!$|x%A!$pb-B!$pb2i2<1oi2=1z!%-c$<01!%-c$=00!tG+<!te41!te:!$H;$5i2>2t0!s2$>i2?5roo!s5&?i2@5codes!s5$@i2A4len!s4%Ao").
Qed.

(** THE DELIVERABLE.  One premise, on the caller's table, and it is exactly the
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
    doing work rather than being excluded.  Measured (probe/LeafWitProbe.v): all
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
    for the same reason [GtDistOffset]'s is: a premise that looks removable is
    exactly the one a later reader removes.  (This is also the general form of
    huffman-id's default-entry trap: their index bound and this clause exclude the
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
