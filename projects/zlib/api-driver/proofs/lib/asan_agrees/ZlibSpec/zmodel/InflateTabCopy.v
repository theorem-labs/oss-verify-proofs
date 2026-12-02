(*                   (            's order, board        /         driver patch 02 is dropped; the delivered driver
   has zlib 1.4's ISSUED inflateCopy). IMAGE-FREE; one text for all four builds. UNREAD.
   THE ISSUED inflateCopy (inflate.c, after the whole-state memcpy) tests ONE pointer, lencode, against the source's
   codes[] and under that one test moves BOTH lencode and distcode into the copy's codes[]:
       if (state->lencode >= state->codes && state->lencode <= state->codes + ENOUGH - 1) {
           copy->lencode = copy->codes + (state->lencode - state->codes);
           copy->distcode = copy->codes + (state->distcode - state->codes);
       }
   (patch 02 tested each pointer for itself). THE MODEL (Api14.inflateCopy14_m) copies the two SYMBOLIC pointers as
   they are. So the code's copy is the model's copy exactly when the two pointers are on the same side of codes[]:
   InflateTabSame.tab_same, the first half of the invariant InflateTabSame.TABS (      ,           ).
   THIS TEXT: the two cells the issued code stores ([reb], [reb_dc]) as functions of the source's two cell values, and
   THE LAW [copy_cells_orig]: on a TABS state they are the model's two pointers at the copy. Also [copy_dc_guard]: the
   UBSan build's bounds check on the distcode sum (index at most ENOUGH) never fires on a TABS state.
   THE SHAPES: [cpa] is J6S/ISLayout.codeptr_addr's body word for word (codes[] at 1384, 4 bytes an entry; the
   layout is the same in all four builds); [reb] / [reb_dc] are       's A_icStmt.rebaseA / rebase_dcA word for word
   (S + 7156 = the last entry, 1384 + 4 * 1443); [reb_alt] / [reb_dc_alt] give the form with the last entry written
   S + 1384 + 5772, which is what DU/Zi/ZiCopyU.rebase / rebase_issued_dist (and DP's) compute to.
   No Admitted, no Axiom. *)
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflateTabSame.
Local Open Scope Z_scope.

(** a symbolic code pointer's address in a state block at [S]; [LF] / [DF] = the build's two static tables *)
Definition cpa (LF DF S : Z) (c : codeptr) : Z :=
  match c with CDyn ofs => S + 1384 + 4 * ofs | CLenfix => LF | CDistfix => DF end.

(** the issued code's ONE test: [p] is an entry of the codes[] of the state at [S] *)
Definition in_codes (S p : Z) : bool := (S + 1384 <=? p) && (p <=? S + 7156).

(** the store to copy->lencode: moved into the copy [C] when the source's lencode [p] is in codes[], kept otherwise *)
Definition reb (S C p : Z) : Z := if (S + 1384 <=? p) && (p <=? S + 7156) then C + 1384 + (p - (S + 1384)) else p.

(** the store to copy->distcode: moved by the same distance when LENCODE [lc] is in codes[], kept otherwise; no
    test of [dc] itself *)
Definition reb_dc (S C lc dc : Z) : Z :=
  if (S + 1384 <=? lc) && (lc <=? S + 7156) then C + 1384 + (dc - (S + 1384)) else dc.

(** a dynamic pointer is an entry of codes[] (what the representations' ranges give: ZiRepU / ZiRepP / ZiRepA's
    two clauses on is_lencode / is_distcode) *)
Definition cp_rng (c : codeptr) : Prop := match c with CDyn ofs => 0 <= ofs < 1444 | _ => True end.

(** the two static tables are not entries of the codes[] of the state at [S] (a state block lies outside the image) *)
Definition tabs_out (LF DF S : Z) : Prop := ~ (S + 1384 <= LF <= S + 7156) /\ ~ (S + 1384 <= DF <= S + 7156).

Lemma tabs_out_below : forall LF DF S, LF < S + 1384 -> DF < S + 1384 -> tabs_out LF DF S.
Proof. intros LF DF S H1 H2. split; lia. Qed.
Lemma tabs_out_above : forall LF DF S, S + 7156 < LF -> S + 7156 < DF -> tabs_out LF DF S.
Proof. intros LF DF S H1 H2. split; lia. Qed.

(** the test answers "dynamic" *)
Lemma in_codes_cdyn : forall LF DF S c, cp_rng c -> tabs_out LF DF S ->
  in_codes S (cpa LF DF S c) = InflateTabSame.cdyn c.
Proof.
  intros LF DF S c R [OL OD]. unfold in_codes. destruct c as [o| |]; cbn [cpa InflateTabSame.cdyn cp_rng] in *.
  - apply andb_true_intro. split; apply Z.leb_le; lia.
  - destruct (Z.leb_spec (S + 1384) LF); destruct (Z.leb_spec LF (S + 7156)); cbn [andb]; try reflexivity.
    exfalso. apply OL. lia.
  - destruct (Z.leb_spec (S + 1384) DF); destruct (Z.leb_spec DF (S + 7156)); cbn [andb]; try reflexivity.
    exfalso. apply OD. lia.
Qed.

(** lencode's store is the model's pointer at the copy (this half needs no invariant: patch 02's law for one pointer) *)
Theorem reb_cpa : forall LF DF S C c, cp_rng c -> tabs_out LF DF S -> reb S C (cpa LF DF S c) = cpa LF DF C c.
Proof.
  intros LF DF S C c R TO. pose proof (in_codes_cdyn LF DF S c R TO) as E. unfold in_codes in E. unfold reb. rewrite E.
  destruct c as [o| |]; cbn [InflateTabSame.cdyn cpa]; [lia| reflexivity| reflexivity].
Qed.

(** THE LAW: on a state whose two table pointers are on the same side, the issued inflateCopy's two stores are the
    model's two pointers at the copy *)
Theorem copy_cells_same : forall LF DF S C s, InflateTabSame.tab_same s ->
  cp_rng (is_lencode s) -> cp_rng (is_distcode s) -> tabs_out LF DF S ->
  reb S C (cpa LF DF S (is_lencode s)) = cpa LF DF C (is_lencode s)
  /\ reb_dc S C (cpa LF DF S (is_lencode s)) (cpa LF DF S (is_distcode s)) = cpa LF DF C (is_distcode s).
Proof.
  intros LF DF S C s T RL RD TO. split; [exact (reb_cpa LF DF S C _ RL TO)|].
  pose proof (in_codes_cdyn LF DF S _ RL TO) as EL. unfold in_codes in EL. unfold reb_dc. rewrite EL.
  unfold InflateTabSame.tab_same in T. rewrite T. clear EL T RL.
  destruct (is_distcode s) as [o| |]; cbn [InflateTabSame.cdyn cpa]; [lia| reflexivity| reflexivity].
Qed.

Theorem copy_cells_orig : forall LF DF S C s, InflateTabSame.TABS s ->
  cp_rng (is_lencode s) -> cp_rng (is_distcode s) -> tabs_out LF DF S ->
  reb S C (cpa LF DF S (is_lencode s)) = cpa LF DF C (is_lencode s)
  /\ reb_dc S C (cpa LF DF S (is_lencode s)) (cpa LF DF S (is_distcode s)) = cpa LF DF C (is_distcode s).
Proof. intros LF DF S C s T. exact (copy_cells_same LF DF S C s (proj1 T)). Qed.

(** the UBSan build checks the index of copy->codes + (distcode - codes) against ENOUGH (a trap past it) on the path
    where lencode's test holds: on a TABS state the source's distcode is then an entry of codes[] *)
Theorem copy_dc_guard : forall LF DF S s, InflateTabSame.TABS s ->
  cp_rng (is_lencode s) -> cp_rng (is_distcode s) -> tabs_out LF DF S ->
  in_codes S (cpa LF DF S (is_lencode s)) = true ->
  S + 1384 <= cpa LF DF S (is_distcode s) < S + 1384 + 4 * 1444.
Proof.
  intros LF DF S s T RL RD TO H. rewrite (in_codes_cdyn LF DF S _ RL TO) in H.
  rewrite (InflateTabSame.tabs_same s T) in H. clear T RL.
  destruct (is_distcode s) as [o| |]; cbn [InflateTabSame.cdyn cpa cp_rng] in *; [lia| discriminate H| discriminate H].
Qed.

(** WITHOUT the fact the two stores differ from the model's: lencode dynamic, distcode on its static table (the
    state zlib 1.3.1's LENLENS left; zlib 1.4's LENLENS stores both pointers, InflateTabSame.lenlens_store_dyn) *)
Theorem copy_cells_differ : forall LF DF S C o, 0 <= o < 1444 -> tabs_out LF DF S -> C <> S ->
  reb_dc S C (cpa LF DF S (CDyn o)) (cpa LF DF S CDistfix) <> cpa LF DF C CDistfix.
Proof.
  intros LF DF S C o R TO NE. pose proof (in_codes_cdyn LF DF S (CDyn o) R TO) as E. unfold in_codes in E.
  unfold reb_dc. rewrite E. cbn [InflateTabSame.cdyn cpa]. lia.
Qed.

(** the forms with the last entry written S + 1384 + 5772 (what ZiCopyU.rebase / rebase_issued_dist compute to) *)
Lemma reb_alt : forall S C p,
  (if (S + 1384 <=? p) && (p <=? S + 1384 + 5772) then C + 1384 + (p - (S + 1384)) else p) = reb S C p.
Proof. intros S C p. unfold reb. replace (S + 1384 + 5772) with (S + 7156) by lia. reflexivity. Qed.
Lemma reb_dc_alt : forall S C lc dc,
  (if (S + 1384 <=? lc) && (lc <=? S + 1384 + 5772) then C + 1384 + (dc - (S + 1384)) else dc) = reb_dc S C lc dc.
Proof. intros S C lc dc. unfold reb_dc. replace (S + 1384 + 5772) with (S + 7156) by lia. reflexivity. Qed.
