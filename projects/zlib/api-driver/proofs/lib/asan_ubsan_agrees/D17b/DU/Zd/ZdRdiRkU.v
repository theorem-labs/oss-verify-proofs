(*        (          , zlib 1.4; the team lead's        on TEAM-BOARD       ): RDI_RESETKEEP / RDI_RESET over the 1.4
   rows spec/zmodel/Api14's deflateResetKeep14_m / deflateReset14_m (ZdRdiStmtU names them now).        's 1.3.1 text
   is DU/Zd/ZdRdiRkBaseU (its lemmas, and the 1.3.1 rows as rdi_resetkeep131 / rdi_reset131); this text keeps the
   names rdi_resetkeep / rdi_reset that DslZlibClosed and DUA/Sp/ASpMachTac cite. Model level, no walk.
   What 1.4 changes (ZdRows14U.resetkeep14_eq): the keep-reset's state is 1.3.1's with gzhead := 0, matches := the old
   value at level 0 (else 0), block_start := strstart mod 2^32, lookahead := 0, match_length := prev_length :=
   MIN_MATCH - 1, match_available := 0. So the result always has gzhead = 0 and carries DI itself (1.3.1 gave DI only
   through the header normalization when a record was set): [rk_key] gives DI of 1.3.1's state with gzhead zeroed at
   either gzhead, [rk14_DI] carries it across the 1.4 stores (block_start = strstart leaves no span to cover).
   deflateReset14's state is lm_init of 1.3.1's with gzhead := 0 and matches := 0 ([lm_init14_eq]), so its row is
   1.3.1's row plus [DI_set_matches14]. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz Deflate DeflateInvHash.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import OverlayFBS DeflateInvKeep DeflateInv DeflInvTally.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflInvStep DeflateApi2 Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiStmtU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRows14U.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflInvCore AdlerModel DeflateDeqLz DeflateLz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdRdiRkBaseU.
Import ListNotations.
Local Open Scope Z_scope.

#[local] Abbreviation rk14 := ZdRows14U.rk14_post.

(* ===================================================================== *)
(** ** DeflateInv across the 1.4 stores *)

Lemma rk14_dcfg : forall k mt bs, dcfg (set_gzhead k 0) -> dcfg (rk14 k mt bs).
Proof.
  intros k mt bs C. unfold ZdRows14U.rk14_post.
  destruct C; constructor; unfold cfg_ok, cfg_okt, fbs_tree_lens, deflateStateCheck in *; dsr in *; assumption.
Qed.

(** block_start := strstart, lookahead := 0, the match fields at their initial values, no symbols *)
Lemma rk14_dinv : forall rm hb fz k mt, dinvR rm hb fz (set_gzhead k 0) -> 0 <= mt <= 2 -> ds_sym_next k = 0 ->
  dinvR rm hb fz (rk14 k mt (ds_strstart k)).
Proof.
  intros rm hb fz k mt I MT SN.
  pose proof (di_syms _ _ _ _ I) as (sy & Dy & _).
  assert (Esy : sy = []).
  { pose proof (sy_next _ _ Dy) as X. dsr in X. rewrite SN in X. destruct sy; [reflexivity | cbn in X; lia]. }
  subst sy.
  assert (CT : cty (rk14 k mt (ds_strstart k))).
  { pose proof (di_cty _ _ _ _ I) as CT0. unfold ZdRows14U.rk14_post.
    apply cty_set_match_available, cty_set_prev_length, cty_set_match_length, cty_set_lookahead, cty_set_block_start,
      cty_set_matches. exact CT0. }
  assert (DS : dsyms [] (rk14 k mt (ds_strstart k))).
  { unfold ZdRows14U.rk14_post. eapply dsyms_keep; [exact Dy | dsr; reflexivity ..]. }
  (* the five facts the changed fields need, by name: lia over the whole destructed record (about 45 hypotheses, many
     of them implications) ran past 300 s (b107x) *)
  pose proof (di_str _ _ _ _ I) as STR. pose proof (di_look _ _ _ _ I) as LOOK. pose proof (di_sl _ _ _ _ I) as SL.
  pose proof (di_negwrap _ _ _ _ I) as NW. pose proof (di_finlook _ _ _ _ I) as FL.
  dsr in STR. dsr in LOOK. dsr in SL. dsr in NW. dsr in FL.
  destruct I; constructor; try exact CT.
  all: try (exists []; split; [exact DS | intros _; unfold ZdRows14U.rk14_post; dsr; rewrite zcovS_nil; clear; lia]; fail).
  all: unfold ZdRows14U.rk14_post, lz_strat, dhashb, fastpl_ok, slow1_ok, init_ok in *; dsr in *; try assumption.
  all: unfold MIN_MATCH, MAX_MATCH in *.
  all: clear - STR LOOK SL NW FL MT SN; first [ solve [intros; lia] | solve [intros; exfalso; lia] ].
Qed.

(* the two sides are store chains in different orders: normalize both, then compare (a bare `reflexivity` on such a
   pair ran past 100 s in ZdRows14U.tr_init_gz, b102x) *)
Lemma zin_rk14 : forall k mt bs, zin (rk14 k mt bs) = rk14 (zin k) mt bs.
Proof. intros [] mt bs. cbv -[Z.sub]. reflexivity. Qed.

Lemma zin_set_gzhead : forall k g, zin (set_gzhead k g) = set_gzhead (zin k) g.
Proof. intros [] g. cbv. reflexivity. Qed.

Lemma rk14_DI : forall k mt, DI (set_gzhead k 0) -> 0 <= mt <= 2 -> ds_sym_next k = 0 ->
  DI (rk14 k mt (ds_strstart k)).
Proof.
  intros k mt [C I] MT SN. split; [exact (rk14_dcfg k mt _ C)|].
  rewrite zin_rk14. rewrite zin_set_gzhead in I.
  replace (ds_strstart k) with (ds_strstart (zin k)) by (destruct k; reflexivity).
  apply rk14_dinv; [exact I | exact MT | destruct k; exact SN].
Qed.

(** a store to matches *)
Lemma dcfg_set_matches14 : forall s v, dcfg s -> dcfg (set_matches s v).
Proof.
  intros s v C.
  destruct C; constructor; unfold cfg_ok, cfg_okt, fbs_tree_lens, deflateStateCheck in *; dsr in *; assumption.
Qed.

Lemma dinv_set_matches14 : forall rm hb fz s v, dinvR rm hb fz s -> 0 <= v <= 2 -> dinvR rm hb fz (set_matches s v).
Proof.
  intros rm hb fz s v I V. pose proof (di_syms _ _ _ _ I) as (sy & Dy & Cv).
  assert (CT : cty (set_matches s v)) by (apply cty_set_matches; exact (di_cty _ _ _ _ I)).
  destruct I; constructor; try exact CT.
  all: try (exists sy; split; [eapply dsyms_keep; [exact Dy | dsr; reflexivity ..] | dsr; exact Cv]; fail).
  all: unfold lz_strat, dhashb, fastpl_ok, slow1_ok, init_ok in *; dsr; assumption.
Qed.

Lemma DI_set_matches14 : forall s v, DI s -> 0 <= v <= 2 -> DI (set_matches s v).
Proof.
  intros s v [C I] V. split; [exact (dcfg_set_matches14 s v C)|].
  replace (zin (set_matches s v)) with (set_matches (zin s) v) by (destruct s; cbv; reflexivity).
  exact (dinv_set_matches14 _ _ _ _ v I V).
Qed.

(* ===================================================================== *)
(** ** DI of 1.3.1's keep-reset state with gzhead zeroed, at either gzhead of the input *)

Lemma rk_key : forall ds z, deflateStateCheck ds = false -> ZdRdiDefU.dsk_rdi ds z ->
  ds_strstart ds - ds_block_start ds <= 2 ^ 30 ->
  DI (set_gzhead (fst (deflateResetKeep (set_strm ds (cstrm_of_call (mkZCall [] 0 z))))) 0).
Proof.
  intros ds z CK RD SP.
  destruct RD as (DW & D0 & DG & HW & AD & LZ).
  set (st := cstrm_of_call (mkZCall [] 0 z)).
  pose proof (rk_u8a_call z) as U. fold st in U.
  assert (CKs : deflateStateCheck (set_strm ds st) = false) by (unfold deflateStateCheck in *; dsr; exact CK).
  destruct (Z.eq_dec (ds_gzhead ds) 0) as [G0 | G1].
  - pose proof (rk_DI ds (mkZCall [] 0 z) (D0 G0) U SP) as DIk.
    assert (Efst : fst (DeflateApi2.deflateResetKeep_m ds (mkZCall [] 0 z)) = fst (deflateResetKeep (set_strm ds st)))
      by (unfold DeflateApi2.deflateResetKeep_m; fold st; destruct (deflateResetKeep (set_strm ds st)); reflexivity).
    rewrite Efst in DIk.
    pose proof (rk_cfields (set_strm ds st) CKs) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fgz & _).
    cbv zeta in Fgz.
    set (K := fst (deflateResetKeep (set_strm ds st))) in *.
    assert (Gr0 : ds_gzhead K = 0) by (rewrite Fgz; dsr; exact G0).
    assert (EK : set_gzhead K 0 = K) by (rewrite <- Gr0; apply set_gzhead_same).
    rewrite EK. exact DIk.
  - destruct (DG G1) as (DGs & _ & _).
    pose proof (rk_rDIG ds st CK DGs U SP) as [DIr _].
    rewrite (rk_r_hn (set_strm ds st) CKs) in DIr. exact DIr.
Qed.

(** a represented stream's strstart is not negative (DI at gzhead 0, the header branch's DI otherwise); the 1.4 DEQ row
    ZdRows14U.deq_resetkeep14_tl takes it for the stored block_start *)
Lemma rdi_strstart0 : forall ds z, ZdRdiDefU.dsk_rdi ds z -> 0 <= ds_strstart ds.
Proof.
  intros ds z (_ & D0 & DG & _).
  destruct (Z.eq_dec (ds_gzhead ds) 0) as [G0 | G1].
  - destruct (D0 G0) as [_ I]. pose proof (di_str _ _ _ _ I) as S0. unfold zin in S0. dsr in S0. exact S0.
  - destruct (DG G1) as ([[_ I] _] & _). pose proof (di_str _ _ _ _ I) as S0.
    unfold zin, ZdRdiDefU.r_hn, ZdRdiDefU.r_hs, ZdRdiDefU.r_zb, ZdRdiDefU.r_sg in S0.
    destruct (ZdRdiDefU.r_hz ds); dsr in S0; exact S0.
Qed.

(* ===================================================================== *)
(** ** RDI_RESETKEEP (zlib 1.4) *)

Theorem rdi_resetkeep : ZdRdiStmtU.RDI_RESETKEEP.
Proof.
  intros ds z R4 RD SP. cbv zeta.
  pose proof R4 as (_ & (CK & MR & _) & _).
  pose proof RD as (_ & _ & _ & HW & _ & _).
  set (st := cstrm_of_call (mkZCall [] 0 z)).
  set (s := set_strm ds st).
  assert (CKs : deflateStateCheck s = false) by (unfold s; unfold deflateStateCheck in *; dsr; exact CK).
  pose proof (rk_key ds z CK RD SP) as DIg. fold st in DIg. fold s in DIg.
  pose proof (ZdRows14U.resetkeep14_eq s CKs) as EQ.
  pose proof (rk_adler ds z CK) as EA.
  unfold DeflateApi2.deflateResetKeep_m in EA. fold st in EA. fold s in EA.
  pose proof (rk_fields s CKs) as (Ess & Ela & Eins & Ebs & Elv & Ehw & Ews & Eih & Ems & Epm & Eml & Epl & Ema & Emt
                                   & Est & Ehd & Epv & Ehs & Esn & Ese & Ebv & Ebb & Epd & Epo & Elb & Elf & Ewr & Esta).
  cbv zeta in Ess, Ela, Ehw, Esn, Ewr.
  assert (EK : deflateResetKeep s = (fst (deflateResetKeep s), Z_OK))
    by (rewrite (Api14.deflateResetKeep_prefix s CKs); reflexivity).
  set (k := fst (deflateResetKeep s)) in *. clearbody k.   (* a variable from here on: every projection below is read off k *)
  rewrite EK in EA. cbv beta iota in EA. cbn [fst snd] in EA.
  unfold Api14.deflateResetKeep14_m. fold st. fold s. rewrite EQ. cbv beta iota. cbn [fst snd].
  unfold s in Ess, Ela, Ehw, Ewr. dsr in Ess. dsr in Ela. dsr in Ehw. dsr in Ewr.
  (* the ranges of the reset state's strstart *)
  pose proof (di_str _ _ _ _ (proj2 DIg)) as S0. pose proof (di_look _ _ _ _ (proj2 DIg)) as L0.
  pose proof (di_sl _ _ _ _ (proj2 DIg)) as SL. pose proof (dcfg_sizes _ (proj1 DIg)) as (Sw & _).
  unfold zin in S0, L0, SL. dsr in S0. dsr in L0. dsr in SL. dsr in Sw.
  assert (EB : ds_strstart s mod 2 ^ 32 = ds_strstart k).
  { unfold s. dsr. rewrite <- Ess. apply Z.mod_small. lia. }
  rewrite EB.
  assert (MT : 0 <= ZdRows14U.rk14_mt s <= 2) by (apply ZdRows14U.rk14_mt_range; unfold s; dsr; exact MR).
  pose proof (rk14_DI k (ZdRows14U.rk14_mt s) DIg MT Esn) as DIR.
  set (R := rk14 k (ZdRows14U.rk14_mt s) (ds_strstart k)) in *.
  unfold ZdRdiDefU.dsk_rdi.
  split; [intros _; exact (DeflInvCore.DI_dwf _ DIR)|].
  split; [intros _; exact DIR|].
  split; [intros X; exfalso; apply X; reflexivity|].
  split.
  { unfold DeflateDeqLz.HWI in *. destruct HW as (HW1 & _).
    change (ds_strstart R) with (ds_strstart k). change (ds_lookahead R) with 0.
    change (ds_high_water R) with (ds_high_water k).
    split; [rewrite Ess, Ehw; rewrite Ela in L0; lia
           | intros _ X; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in X; lia]. }
  split.
  { change (ds_wrap R) with (ds_wrap k). change (ds_strm R) with (ds_strm k). rewrite Ewr, EA.
    unfold ZdRdiDefU.r_dadler2. destruct (rk_wrap (ds_wrap ds) =? 2) eqn:E2.
    - apply Z.eqb_eq in E2. rewrite E2. unfold DeflateLz.crc32_init. split; [lia | intros X; discriminate X].
    - unfold DeflateLz.adler32_init. split; [lia | intros _; exact AdlerModel.adler_canon_1]. }
  { unfold ZdRdiDefU.r_lz0s, ZdRdiDefU.r_slowlz.
    change (ds_match_length R) with (MIN_MATCH - 1). change (ds_prev_length R) with (MIN_MATCH - 1).
    change (ds_match_available R) with 0. unfold MIN_MATCH.
    repeat split; try lia; intros; lia. }
Qed.

(* ===================================================================== *)
(** ** RDI_RESET (zlib 1.4): lm_init14 after the 1.4 keep-reset *)

Lemma lm_init14_eq : forall k mt bs, Api14.lm_init14 (rk14 k mt bs) = set_matches (set_gzhead (lm_init k) 0) 0.
Proof.
  intros [] mt bs.
  (* normalize both sides with the table row still folded, open the row, normalize again: the arithmetic and the two
     array operations stay folded, and the two records are then equal field by field *)
  cbv -[arr_fill arr_set Z.sub Z.mul Z.add configuration_table].
  destruct (configuration_table _) as [[[g l] n] c].
  cbv -[arr_fill arr_set Z.sub Z.mul Z.add]. reflexivity.
Qed.

Theorem rdi_reset : ZdRdiStmtU.RDI_RESET.
Proof.
  intros ds z R4 RD. cbv zeta.
  pose proof R4 as (_ & (CK & _) & _).
  set (st := cstrm_of_call (mkZCall [] 0 z)).
  set (s := set_strm ds st).
  assert (CKs : deflateStateCheck s = false) by (unfold s; unfold deflateStateCheck in *; dsr; exact CK).
  (* 1.3.1's row, on lm_init of 1.3.1's keep-reset state *)
  pose proof (rdi_reset131 ds z R4 RD) as OLD. cbv zeta in OLD.
  pose proof (ZdRows14U.resetkeep14_eq s CKs) as EQ.
  pose proof (rk_fields s CKs) as (Ess & Ela & Eins & Ebs & Elv & Ehw & Ews & Eih & Ems & Epm & Eml & Epl & Ema & Emt
                                   & Est & Ehd & Epv & Ehs & Esn & Ese & Ebv & Ebb & Epd & Epo & Elb & Elf & Ewr & Esta).
  cbv zeta in Epd, Esta.
  assert (EK : deflateResetKeep s = (fst (deflateResetKeep s), Z_OK))
    by (rewrite (Api14.deflateResetKeep_prefix s CKs); reflexivity).
  set (k := fst (deflateResetKeep s)) in *.
  assert (E131 : DeflateApi2.deflateReset_m ds (mkZCall [] 0 z) = (lm_init k, zret_of_cs (ds_strm (lm_init k)) Z_OK)).
  { unfold DeflateApi2.deflateReset_m, deflateReset. fold st. fold s. rewrite EK. reflexivity. }
  assert (E14 : Api14.deflateReset14_m ds (mkZCall [] 0 z)
                = (set_matches (set_gzhead (lm_init k) 0) 0,
                   zret_of_cs (ds_strm (set_matches (set_gzhead (lm_init k) 0) 0)) Z_OK)).
  { unfold Api14.deflateReset14_m, Api14.deflateReset14. fold st. fold s. rewrite EQ.
    rewrite <- (lm_init14_eq k (ZdRows14U.rk14_mt s) (ds_strstart s mod 2 ^ 32)). reflexivity. }
  pose proof (lm_fields k) as (Lss & Lla & Lins & Lbs & Lml & Lpl & Lma & Lih & Lhd & Llv & Lst & Lws & Lpv & Lhs
                               & Lsn & Lse & Lbv & Lbb & Lpd & Lpo & Llb & Llf & Lwr & Lsta & Lhw & Lms & Lpm & Lmt
                               & Lgz & Lstrm & Lwsz).
  cbv zeta in Lpd, Lsta.
  assert (SR : ds_status (lm_init k) = INIT_STATE \/ ds_status (lm_init k) = GZIP_STATE)
    by (rewrite Lsta, Esta; destruct (rk_wrap _ =? 2); [right | left]; reflexivity).
  assert (PR : ds_pending (lm_init k) = 0) by (rewrite Lpd, Epd; reflexivity).
  (* (C) the setter-chain cure (                 ; the statement is untouched): lm_init k becomes a REAL variable L,
     with the two facts of it the tail uses and the two equations, BEFORE the equations are rewritten in: `revert` /
     `generalize` / `intros` put an application into the proof term, so the kernel checks the tail over an abstract
     L. The laid proof wrote `set (L := lm_init k) in *` and `clearbody L` AFTER the rewrites: `clearbody` removes
     the body for the tactics only; the term keeps `let L := lm_init k`, so at Qed the kernel met `fst (lm_init k, _)`
     against `lm_init k` and the tail's T against L with both expanded (coqtop: Qed 44.4 s; now 0.06 s) *)
  revert SR PR E131 E14. generalize (lm_init k). intros L SR PR E131 E14.
  rewrite E131 in OLD. rewrite E14. cbn [fst snd] in OLD |- *.
  pose proof OLD as (_ & D0 & DG & HWo & ADo & LZo).
  assert (DIg : DI (set_gzhead L 0)).
  { destruct (Z.eq_dec (ds_gzhead L) 0) as [G0 | G1].
    - assert (EL : set_gzhead L 0 = L) by (rewrite <- G0; apply set_gzhead_same).
      rewrite EL. exact (D0 G0).
    - destruct (DG G1) as ([DIh _] & _). rewrite (hn_simple L PR SR) in DIh. exact DIh. }
  pose proof (DI_set_matches14 _ 0 DIg ltac:(lia)) as DIT.
  set (T := set_matches (set_gzhead L 0) 0) in *.
  unfold ZdRdiDefU.dsk_rdi.
  split; [intros _; exact (DeflInvCore.DI_dwf _ DIT)|].
  split; [intros _; exact DIT|].
  split; [intros X; exfalso; apply X; reflexivity|].
  split; [exact HWo|]. split; [exact ADo | exact LZo].
Qed.
