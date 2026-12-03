(*        (          ; "U-MODEL rows 13 / 14",             's order of       ): at every represented deflate stream the
   driver's patch-13 and patch-14 predicates are FALSE. Model level, image free: it reads nothing but
   DU/Zd/ZdRdiDefU.dsk_rdi (the invariant srep_def carries on every image), so the one text serves U, P and A, and
   both worlds (it is proved over today's dsk_rdi, no guard premise).
   - patch 13, DslZlibD.dslp_win13 ds = (high_water <? strstart + lookahead): false by DeflateDeqLz.HWI's first
     conjunct, which is dsk_rdi's fourth;
   - patch 14, ZArmsD.dslp_window_bad ds: at level 0 it is (block_start <? 0), false by DeflateInv's di_bs0; otherwise it
     is (high_water <? strstart + lookahead) || (4 <= level, a lazy strategy, match_available <> 0, strstart = 0),
     false by HWI and by di_ma / di_ma1 (a pending literal has strstart >= 1). With a gzip header record the DI facts
     are read through dsk_rdi's r_DIG, whose normalization r_hn changes the status, gzhead and the bit buffer only;
   - hence ZArmsD.dslp_deflate_bad gzh ds ai ao flush = false for every call (its first test), which is the premise
     deflate_stmtU / P / A, deflateParams_stmtU / P / A and ZdRdiDeflStmtU.RDI_DEFLATE take from the guard today.
   So an arm of the unpatched driver feeds those premises from srep_def, and in the patched driver the two guards
   never fire. No Admitted, no Axiom; nothing here reads an image or a walk. *)
From Stdlib Require Import ZArith Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflateDeqLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsD DslZlibD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU.
Local Open Scope Z_scope.

(** the four window facts of a represented stream, by name (DI at gzhead 0, the header branch's DI otherwise; HWI) *)
Lemma rdi_window_facts : forall ds z, ZdRdiDefU.dsk_rdi ds z ->
  (ds_level ds = 0 -> 0 <= ds_block_start ds)
  /\ (ds_match_available ds = 0 \/ ds_match_available ds = 1)
  /\ (ds_match_available ds = 1 -> ds_level ds <> 0 -> 1 <= ds_strstart ds)
  /\ ds_strstart ds + ds_lookahead ds <= ds_high_water ds.
Proof.
  intros ds z (_ & D0 & DG & HW & _).
  destruct HW as [HW1 _].
  destruct (Z.eq_dec (ds_gzhead ds) 0) as [G0 | G1].
  - destruct (D0 G0) as [_ I].
    pose proof (di_bs0 _ _ _ _ I) as B0. pose proof (di_ma _ _ _ _ I) as MA. pose proof (di_ma1 _ _ _ _ I) as M1.
    unfold zin in B0, MA, M1. dsr in B0. dsr in MA. dsr in M1.
    split; [exact B0|]. split; [exact MA|]. split; [exact M1 | exact HW1].
  - destruct (DG G1) as ([[_ I] _] & _).
    pose proof (di_bs0 _ _ _ _ I) as B0. pose proof (di_ma _ _ _ _ I) as MA. pose proof (di_ma1 _ _ _ _ I) as M1.
    unfold zin, ZdRdiDefU.r_hn, ZdRdiDefU.r_hs, ZdRdiDefU.r_zb, ZdRdiDefU.r_sg in B0, MA, M1.
    destruct (ZdRdiDefU.r_hz ds); dsr in B0; dsr in MA; dsr in M1;
      (split; [exact B0|]; split; [exact MA|]; split; [exact M1 | exact HW1]).
Qed.

(** ROW 13: patch 13's predicate is false (op 7 OP_DEF_GETDICT, and dsl_serialize's K_DEF entry) *)
Theorem rdi_win13_false : forall ds z, ZdRdiDefU.dsk_rdi ds z -> DslZlibD.dslp_win13 ds = false.
Proof.
  intros ds z H. destruct (rdi_window_facts ds z H) as (_ & _ & _ & HW).
  unfold DslZlibD.dslp_win13. apply Z.ltb_ge. exact HW.
Qed.

(** ROW 14: patch 14's window test is false *)
Theorem rdi_window_bad_false : forall ds z, ZdRdiDefU.dsk_rdi ds z -> ZArmsD.dslp_window_bad ds = false.
Proof.
  intros ds z H. destruct (rdi_window_facts ds z H) as (B0 & MA & M1 & HW).
  unfold ZArmsD.dslp_window_bad.
  destruct (Z.eqb_spec (ds_level ds) 0) as [L0 | L1].
  - apply Z.ltb_ge. exact (B0 L0).
  - apply Bool.orb_false_iff. split; [apply Z.ltb_ge; exact HW|].
    destruct MA as [E | E].
    + rewrite E. change (negb (0 =? 0)) with false. rewrite Bool.andb_false_r. reflexivity.
    + assert (S0 : (ds_strstart ds =? 0) = false).
      { apply Z.eqb_neq. pose proof (M1 E L1) as S1. intros X. rewrite X in S1. exact (Zle_not_lt _ _ S1 Z.lt_0_1). }
      rewrite S0. apply Bool.andb_false_r.
Qed.

(** ... so patch 14's guard says no at every call: op 10's premise (deflate_stmt, RDI_DEFLATE) *)
Theorem rdi_deflate_bad_false : forall gzh ds z ai ao flush, ZdRdiDefU.dsk_rdi ds z ->
  ZArmsD.dslp_deflate_bad gzh ds ai ao flush = false.
Proof.
  intros gzh ds z ai ao flush H. unfold ZArmsD.dslp_deflate_bad.
  rewrite (rdi_window_bad_false ds z H). reflexivity.
Qed.

(** ... and op 4's premise, in deflateParams_stmt's own words (the flush's deflate(Z_BLOCK)) *)
Corollary rdi_params_flush_ok : forall gzh ds z level strategy out_cap, ZdRdiDefU.dsk_rdi ds z ->
  ZArmsD.dslp_params_flush ds level strategy = false
  \/ ZArmsD.dslp_deflate_bad gzh ds 0 out_cap Z_BLOCK = false.
Proof. intros gzh ds z level strategy out_cap H. right. exact (rdi_deflate_bad_false gzh ds z 0 out_cap Z_BLOCK H). Qed.

(** ROW 17, rev 2 (            's word of                  ; the keep-reset guard as decided: C
    `if (!full && state->lookahead != 0 && state->lit_bufsize != 0) exit(252);`, model
    `if negb full && negb (ds_lookahead ds =? 0) && negb (ds_lit_bufsize ds =? 0) then refuse`):
    lit_bufsize is never 0 at a represented stream. DeflateInv.dcfg has lit_bufsize = 2 ^ (hash_bits - 1) with
    8 <= hash_bits <= 16 (dcfg_sizes: 128 .. 32768); with a header record the fact is read through r_DIG's
    normalization, which does not touch the field. So the guard's third conjunct is inert ([rdi_guard17_narrow]) and a
    keep-reset that runs has lookahead = 0 ([rdi_guard17_keep_la0]). A row over dsk_rdi: no new conjunct. *)
Lemma rdi_lit_bufsize : forall ds z, ZdRdiDefU.dsk_rdi ds z -> 128 <= ds_lit_bufsize ds <= 32768.
Proof.
  intros ds z (_ & D0 & DG & _).
  destruct (Z.eq_dec (ds_gzhead ds) 0) as [G0 | G1].
  - destruct (D0 G0) as [C _]. destruct (dcfg_sizes _ C) as (_ & _ & S & _). exact S.
  - destruct (DG G1) as ([[C _] _] & _). destruct (dcfg_sizes _ C) as (_ & _ & S & _).
    unfold ZdRdiDefU.r_hn, ZdRdiDefU.r_hs, ZdRdiDefU.r_zb, ZdRdiDefU.r_sg in S.
    destruct (ZdRdiDefU.r_hz ds); dsr in S; exact S.
Qed.

Theorem rdi_lit_bufsize_nonzero : forall ds z, ZdRdiDefU.dsk_rdi ds z -> (ds_lit_bufsize ds =? 0) = false.
Proof. intros ds z H. pose proof (rdi_lit_bufsize ds z H) as R. apply Z.eqb_neq. lia. Qed.

(** the decided guard is `negb full && negb (lookahead =? 0)` at every represented stream *)
Theorem rdi_guard17_narrow : forall ds z (full : bool), ZdRdiDefU.dsk_rdi ds z ->
  negb full && negb (ds_lookahead ds =? 0) && negb (ds_lit_bufsize ds =? 0)
  = negb full && negb (ds_lookahead ds =? 0).
Proof. intros ds z full H. rewrite (rdi_lit_bufsize_nonzero ds z H). cbn [negb]. apply Bool.andb_true_r. Qed.

(** a keep-reset the guard lets through (full = false, the guard false) has nothing looked ahead *)
Corollary rdi_guard17_keep_la0 : forall ds z, ZdRdiDefU.dsk_rdi ds z ->
  negb false && negb (ds_lookahead ds =? 0) && negb (ds_lit_bufsize ds =? 0) = false -> ds_lookahead ds = 0.
Proof.
  intros ds z H G. rewrite (rdi_guard17_narrow ds z false H) in G. cbn [negb andb] in G.
  apply Bool.negb_false_iff in G. apply Z.eqb_eq in G. exact G.
Qed.
