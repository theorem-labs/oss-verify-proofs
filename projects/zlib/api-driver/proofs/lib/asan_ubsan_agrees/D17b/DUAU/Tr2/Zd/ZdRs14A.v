(*                      (                     writer;                      (                   /        /       ; AU_A08 Section hypothesis ZdStmt2A.deflateSetHeader_stmtA)): D17b/DUAU/Tr2/Zd/ZdRs14A.v =
   relabel_au r14 (                 , TOOLS         ) of the PLACED DUA r2 text                           md5                                   paths D17b.DUA.Tr2 -> D17b.DUAU.Tr2, AddrA -> AddrAU by name. REVIEW decisions: none (r14 printed no REVIEW line). Literal scans (                   , self-tested): no complement of an old image address, no LAYOUT literal (old symbol distance / segment size that moves on AU). This text walks no zlib code and names no deflateSetHeader address (deflateSetHeader is NOT byte-equal ASan vs AU: AddrA fz 396, AddrAU fz 428). *)
(*                     (                   ; C5 DUA group A10,                  ): r2 port of         D17b/DUA/Zd/ZdRs14A.v by           's relabel_a1 + repath_a1 (base md5         ); no hand edit; BYTECMP: the deflate functions of api-driver.asan are equal to               ; statements and proofs as 11-15. *)
(*        (          ; NEW): ZdRs14A, the model-level RS rows the ASan deflate lifts' last steps use, in a text that
   imports NO walk: srep_defA's three model-side facts (ZdRepA.dsk_ranges4A, dsk_legalA, dsk_symA) hold of the
   state a call leaves.
   - RS_tuneA / RS_sethdrA: U's DU/Zd/ZdLiftU.RS_tune / RS_sethdr with their R4_ / RC_ / SY_ lemmas, word for word
     over the A names (ZdLiftU imports every U lift, so a text citing it waits behind all of U's walks).
   - RS_resetkeep14 / RS_reset14: NEW at zlib 1.4, the rows of spec/zmodel/Api14's deflateResetKeep14_m and
     deflateReset14_m (at 1.3.1: ZdLiftU.RS_resetkeep / RS_reset over the 1.3.1 rows). The 1.4 reset keeps matches
     at level 0 (else 0), stores block_start := strstart mod 2^32 and match_available := 0; lm_init14 zeroes
     matches. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2 DeflateLz Trees TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* ===================================================================== *)
(** ** generic pieces (ZdLiftU's, word for word over the A names) *)

(** the check reads the status alone *)
Lemma ck_statusA : forall s s', ds_status s' = ds_status s -> deflateStateCheck s' = deflateStateCheck s.
Proof. intros s s' E. unfold deflateStateCheck. rewrite E. reflexivity. Qed.

Ltac r4_closeA :=
  repeat match goal with |- context [if ?b then _ else _] => destruct b end;
  unfold ZdRepA.dsk_ranges4A in *; cbn; try tauto; try lia.

Ltac if_splitA := repeat match goal with |- context [if ?b then _ else _] => destruct b end.

Lemma cfg_niceA : forall l, 0 <= snd (fst (configuration_table l)) <= 258.
Proof.
  intros l. unfold configuration_table.
  destruct l as [|p|p]; [cbn; lia| |cbn; lia].
  repeat (destruct p as [p|p|]; try (cbn; lia)).
Qed.

Definition sym3A (s : deflate_state) : Z * Z * Z := (ds_sym_next s, ds_lit_bufsize s, ds_pending_buf_size s).

Lemma SY_keepA : forall s s', sym3A s' = sym3A s -> ZdRepA.dsk_symA s -> ZdRepA.dsk_symA s'.
Proof.
  intros s s' E Y. unfold sym3A in E. injection E as E1 E2 E3. unfold ZdRepA.dsk_symA in *. rewrite E1, E2, E3. exact Y.
Qed.

Lemma SY_clearA : forall s s', sym3A s' = (0, ds_lit_bufsize s, ds_pending_buf_size s) -> ZdRepA.dsk_symA s ->
  ZdRepA.dsk_symA s'.
Proof.
  intros s s' E Y. unfold sym3A in E. injection E as E1 E2 E3. unfold ZdRepA.dsk_symA in *. rewrite E1, E2, E3. lia.
Qed.

(* ===================================================================== *)
(** ** deflateTune / deflateSetHeader (unchanged at 1.4) *)

Lemma R4_tuneA : forall ds good lazy nice chain, ZdRepA.dsk_ranges4A ds -> -2^31 <= nice < 2^31 ->
  ZdRepA.dsk_ranges4A (fst (deflateTune_m ds good lazy nice chain)).
Proof. intros ds good lazy nice chain R N. unfold deflateTune_m. r4_closeA. Qed.

Lemma R4_sethdrA : forall ds hid, ZdRepA.dsk_ranges4A ds -> ZdRepA.dsk_ranges4A (fst (deflateSetHeader_m ds hid)).
Proof. intros ds hid R. unfold deflateSetHeader_m. r4_closeA. Qed.

Lemma RC_tuneA : forall ds good lazy nice chain, ZdRepA.dsk_ranges4A ds /\ ZdRepA.dsk_legalA ds -> -2^31 <= nice < 2^31 ->
  ZdRepA.dsk_ranges4A (fst (deflateTune_m ds good lazy nice chain))
  /\ ZdRepA.dsk_legalA (fst (deflateTune_m ds good lazy nice chain)).
Proof.
  intros ds good lazy nice chain [R [C M]] N. split; [exact (R4_tuneA ds good lazy nice chain R N)|].
  unfold deflateTune_m. rewrite C. cbv beta iota zeta. cbn [fst].
  split; [rewrite (ck_statusA ds); [exact C| reflexivity]| exact M].
Qed.

Lemma RC_sethdrA : forall ds hid, ZdRepA.dsk_ranges4A ds /\ ZdRepA.dsk_legalA ds ->
  ZdRepA.dsk_ranges4A (fst (deflateSetHeader_m ds hid)) /\ ZdRepA.dsk_legalA (fst (deflateSetHeader_m ds hid)).
Proof.
  intros ds hid [R [C M]]. split; [exact (R4_sethdrA ds hid R)|].
  unfold deflateSetHeader_m. destruct (_ || _)%bool; cbn [fst];
    [split; [exact C| exact M]| split; [rewrite (ck_statusA ds); [exact C| reflexivity]| exact M]].
Qed.

Lemma RS_tuneA : forall ds good lazy nice chain,
  ZdRepA.dsk_ranges4A ds /\ ZdRepA.dsk_legalA ds /\ ZdRepA.dsk_symA ds -> -2^31 <= nice < 2^31 ->
  let d := fst (deflateTune_m ds good lazy nice chain) in
  ZdRepA.dsk_ranges4A d /\ ZdRepA.dsk_legalA d /\ ZdRepA.dsk_symA d.
Proof.
  intros ds good lazy nice chain (R & C & Y) N. cbv zeta.
  destruct (RC_tuneA ds good lazy nice chain (conj R C) N) as [R' C']. split; [exact R'|]. split; [exact C'|].
  apply (SY_keepA ds); [| exact Y]. unfold deflateTune_m. if_splitA; reflexivity.
Qed.

Lemma RS_sethdrA : forall ds hid, ZdRepA.dsk_ranges4A ds /\ ZdRepA.dsk_legalA ds /\ ZdRepA.dsk_symA ds ->
  let d := fst (deflateSetHeader_m ds hid) in ZdRepA.dsk_ranges4A d /\ ZdRepA.dsk_legalA d /\ ZdRepA.dsk_symA d.
Proof.
  intros ds hid (R & C & Y). cbv zeta.
  destruct (RC_sethdrA ds hid (conj R C)) as [R' C']. split; [exact R'|]. split; [exact C'|].
  apply (SY_keepA ds); [| exact Y]. unfold deflateSetHeader_m. if_splitA; reflexivity.
Qed.

(* ===================================================================== *)
(** ** zlib 1.4: Api14.deflateResetKeep14 on an accepted state *)

(* c61 .. c64: a proof that opens tr_init / init_block under the reset's lets, or reads a field of the reset's
   setter nest by cbn / cbv, runs into the per-text cap: at the latest at Qed, where the kernel re-checks such a
   step as a conversion between a projection of the nest and a projection of `tr_init ..` and tries the two
   arguments against each other first. So: the accepted reset is ONE equation (rk14_eq; both sides the same lets,
   as s2's ZdResetU.rk_post / drk_ok), and every field fact is a lemma over VARIABLE states, applied by rewrite. *)

Lemma ck_of_statusA : forall s, ds_status s = INIT_STATE \/ ds_status s = GZIP_STATE -> deflateStateCheck s = false.
Proof. intros s [E|E]; unfold deflateStateCheck; rewrite E; reflexivity. Qed.

(** the stores after _tr_init, the same lets in the same order as Api14.deflateResetKeep14's tail *)
Definition rk_postA (d : deflate_state) (mt : Z) : deflate_state :=
  let s := set_matches d mt in
  let s := set_block_start s (ds_strstart s mod 2 ^ 32) in
  let s := set_lookahead s 0 in
  let s := set_match_length s (MIN_MATCH - 1) in
  let s := set_prev_length s (MIN_MATCH - 1) in
  set_match_available s 0.

(** the matches value the code keeps across _tr_init *)
Definition rk14_mtA (s : deflate_state) : Z :=
  if Z.eqb (ds_level (set_gzhead (Api14.rk_prefix s) 0)) 0 then ds_matches (set_gzhead (Api14.rk_prefix s) 0) else 0.

Lemma rk14_eq : forall s, deflateStateCheck s = false ->
  fst (Api14.deflateResetKeep14 s) = rk_postA (tr_init (set_gzhead (Api14.rk_prefix s) 0)) (rk14_mtA s).
Proof.
  intros s C. unfold Api14.deflateResetKeep14. rewrite C. unfold rk_postA, rk14_mtA. cbv beta iota zeta. reflexivity.
Qed.

Lemma rk_postA_keep : forall d mt,
  ds_strategy (rk_postA d mt) = ds_strategy d /\ ds_last_flush (rk_postA d mt) = ds_last_flush d
  /\ ds_nice_match (rk_postA d mt) = ds_nice_match d /\ ds_match_available (rk_postA d mt) = 0
  /\ ds_bi_valid (rk_postA d mt) = ds_bi_valid d /\ ds_status (rk_postA d mt) = ds_status d
  /\ ds_sym_next (rk_postA d mt) = ds_sym_next d /\ ds_lit_bufsize (rk_postA d mt) = ds_lit_bufsize d
  /\ ds_pending_buf_size (rk_postA d mt) = ds_pending_buf_size d
  /\ ds_matches (rk_postA d mt) = mt /\ ds_block_start (rk_postA d mt) = ds_strstart d mod 2 ^ 32.
Proof. intros d mt. unfold rk_postA. repeat match goal with |- _ /\ _ => split end; reflexivity. Qed.

(** _tr_init: bi_valid := 0 and init_block (sym_next := 0); the other fields the three facts read are kept *)
Lemma tr_init_keepA : forall Y,
  ds_status (tr_init Y) = ds_status Y /\ ds_strategy (tr_init Y) = ds_strategy Y
  /\ ds_last_flush (tr_init Y) = ds_last_flush Y /\ ds_nice_match (tr_init Y) = ds_nice_match Y
  /\ ds_bi_valid (tr_init Y) = 0 /\ ds_sym_next (tr_init Y) = 0
  /\ ds_lit_bufsize (tr_init Y) = ds_lit_bufsize Y /\ ds_pending_buf_size (tr_init Y) = ds_pending_buf_size Y.
Proof.
  intros Y. unfold tr_init, init_block, set_Freq. repeat match goal with |- _ /\ _ => split end; reflexivity.
Qed.

Lemma gz0_keepA : forall R v,
  ds_strategy (set_gzhead R v) = ds_strategy R /\ ds_last_flush (set_gzhead R v) = ds_last_flush R
  /\ ds_nice_match (set_gzhead R v) = ds_nice_match R /\ ds_status (set_gzhead R v) = ds_status R
  /\ ds_lit_bufsize (set_gzhead R v) = ds_lit_bufsize R
  /\ ds_pending_buf_size (set_gzhead R v) = ds_pending_buf_size R
  /\ ds_level (set_gzhead R v) = ds_level R /\ ds_matches (set_gzhead R v) = ds_matches R.
Proof. intros R v. repeat match goal with |- _ /\ _ => split end; reflexivity. Qed.

(** the lines 1.3.1 and 1.4 share: status INIT or GZIP, last_flush := -2 *)
Lemma rk_prefix_keepA : forall s,
  (ds_status (Api14.rk_prefix s) = INIT_STATE \/ ds_status (Api14.rk_prefix s) = GZIP_STATE)
  /\ ds_strategy (Api14.rk_prefix s) = ds_strategy s /\ ds_last_flush (Api14.rk_prefix s) = -2
  /\ ds_nice_match (Api14.rk_prefix s) = ds_nice_match s
  /\ ds_lit_bufsize (Api14.rk_prefix s) = ds_lit_bufsize s
  /\ ds_pending_buf_size (Api14.rk_prefix s) = ds_pending_buf_size s.
Proof.
  intros s. unfold Api14.rk_prefix. cbv zeta.
  if_splitA; repeat match goal with |- _ /\ _ => split end;
    first [reflexivity | (left; reflexivity) | (right; reflexivity)].
Qed.

(** the fields the three facts read: kept, or stored by the reset *)
Lemma rk14_keep : forall s, deflateStateCheck s = false ->
  let d := fst (Api14.deflateResetKeep14 s) in
  ds_strategy d = ds_strategy s /\ ds_last_flush d = -2 /\ ds_nice_match d = ds_nice_match s
  /\ ds_match_available d = 0 /\ ds_bi_valid d = 0
  /\ (ds_status d = INIT_STATE \/ ds_status d = GZIP_STATE)
  /\ ds_sym_next d = 0 /\ ds_lit_bufsize d = ds_lit_bufsize s /\ ds_pending_buf_size d = ds_pending_buf_size s.
Proof.
  intros s C. cbv zeta. rewrite (rk14_eq s C).
  destruct (rk_postA_keep (tr_init (set_gzhead (Api14.rk_prefix s) 0)) (rk14_mtA s))
    as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & _ & _).
  rewrite Q1, Q2, Q3, Q4, Q5, Q6, Q7, Q8, Q9.
  destruct (tr_init_keepA (set_gzhead (Api14.rk_prefix s) 0)) as (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8).
  rewrite T1, T2, T3, T4, T5, T6, T7, T8.
  destruct (gz0_keepA (Api14.rk_prefix s) 0) as (G1 & G2 & G3 & G4 & G5 & G6 & _ & _).
  rewrite G1, G2, G3, G4, G5, G6.
  destruct (rk_prefix_keepA s) as (P1 & P2 & P3 & P4 & P5 & P6).
  rewrite P2, P3, P4, P5, P6.
  repeat match goal with |- _ /\ _ => split end; try reflexivity. exact P1.
Qed.

Lemma rk14_ck : forall s, deflateStateCheck s = false ->
  deflateStateCheck (fst (Api14.deflateResetKeep14 s)) = false.
Proof.
  intros s C. pose proof (rk14_keep s C) as K. cbv zeta in K. destruct K as (_ & _ & _ & _ & _ & ST & _).
  apply ck_of_statusA. exact ST.
Qed.

Lemma rk14_s3 : forall s, deflateStateCheck s = false ->
  sym3A (fst (Api14.deflateResetKeep14 s)) = (0, ds_lit_bufsize s, ds_pending_buf_size s).
Proof.
  intros s C. pose proof (rk14_keep s C) as K. cbv zeta in K. destruct K as (_ & _ & _ & _ & _ & _ & S1 & S2 & S3).
  unfold sym3A. rewrite S1, S2, S3. reflexivity.
Qed.

(** matches: kept at level 0, else cleared (1.4's deflateResetKeep; 1.3.1's init_block always cleared it) *)
Lemma rk14_mt : forall s, deflateStateCheck s = false ->
  ds_matches (fst (Api14.deflateResetKeep14 s)) = if ds_level s =? 0 then ds_matches s else 0.
Proof.
  intros s C. rewrite (rk14_eq s C).
  destruct (rk_postA_keep (tr_init (set_gzhead (Api14.rk_prefix s) 0)) (rk14_mtA s))
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Q10 & _).
  rewrite Q10. unfold rk14_mtA.
  destruct (gz0_keepA (Api14.rk_prefix s) 0) as (_ & _ & _ & _ & _ & _ & G7 & G8). rewrite G7, G8.
  destruct (Api14.rk_prefix_keeps s) as (EL & EM & _). rewrite EL, EM. reflexivity.
Qed.

(** block_start := strstart mod 2^32 *)
Lemma rk14_bs : forall s, deflateStateCheck s = false -> 0 <= ds_block_start (fst (Api14.deflateResetKeep14 s)).
Proof.
  intros s C. rewrite (rk14_eq s C).
  destruct (rk_postA_keep (tr_init (set_gzhead (Api14.rk_prefix s) 0)) (rk14_mtA s))
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Q11).
  rewrite Q11.
  match goal with |- 0 <= ?v mod ?b => exact (proj1 (Z.mod_pos_bound v b ltac:(lia))) end.
Qed.

Lemma RS_resetkeep14 : forall ds zc, ZdRepA.dsk_ranges4A ds /\ ZdRepA.dsk_legalA ds /\ ZdRepA.dsk_symA ds ->
  let d := fst (Api14.deflateResetKeep14_m ds zc) in
  ZdRepA.dsk_ranges4A d /\ ZdRepA.dsk_legalA d /\ ZdRepA.dsk_symA d.
Proof.
  intros ds zc (R & (C & M & _) & Y). cbv zeta. unfold Api14.deflateResetKeep14_m.
  assert (C0 : deflateStateCheck (set_strm ds (cstrm_of_call zc)) = false)
    by (rewrite (ck_statusA ds); [exact C | reflexivity]).
  pose proof (rk14_ck _ C0) as K1. pose proof (rk14_mt _ C0) as K2. pose proof (rk14_keep _ C0) as K3.
  pose proof (rk14_bs _ C0) as K4. pose proof (rk14_s3 _ C0) as K5. cbv zeta in K3.
  destruct (Api14.deflateResetKeep14 (set_strm ds (cstrm_of_call zc))) as [s rc]. cbn [fst] in K1, K2, K3, K4, K5 |- *.
  destruct K3 as (E1 & E2 & E3 & E4 & E5 & _). destruct R as (R1 & _ & R3 & _).
  split.
  { unfold ZdRepA.dsk_ranges4A. rewrite E1, E2, E3, E4.
    split; [exact R1|]. split; [clear; lia|]. split; [exact R3 | clear; lia]. }
  split.
  { unfold ZdRepA.dsk_legalA. split; [exact K1|].
    split; [rewrite K2; destruct (ds_level (set_strm ds (cstrm_of_call zc)) =? 0); [exact M | clear; lia]|].
    split; [rewrite E2; clear; lia|]. split; [clear - K4; lia|]. intros _. rewrite E5. clear; lia. }
  exact (SY_clearA ds s K5 Y).
Qed.

(* ===================================================================== *)
(** ** zlib 1.4: Api14.lm_init14 and deflateReset14 *)

Lemma lm14_keep : forall s,
  let d := Api14.lm_init14 s in
  ds_status d = ds_status s /\ ds_strategy d = ds_strategy s /\ ds_last_flush d = ds_last_flush s
  /\ ds_nice_match d = snd (fst (configuration_table (ds_level s))) /\ ds_match_available d = 0
  /\ ds_matches d = 0 /\ ds_block_start d = 0 /\ ds_bi_valid d = ds_bi_valid s /\ sym3A d = sym3A s.
Proof.
  intros s. cbv zeta. unfold Api14.lm_init14, Api14.lm_init14_c, clear_hash. rewrite cfg_eta.
  repeat match goal with |- _ /\ _ => split end; reflexivity.
Qed.

Lemma RS_reset14 : forall ds zc, ZdRepA.dsk_ranges4A ds /\ ZdRepA.dsk_legalA ds /\ ZdRepA.dsk_symA ds ->
  let d := fst (Api14.deflateReset14_m ds zc) in
  ZdRepA.dsk_ranges4A d /\ ZdRepA.dsk_legalA d /\ ZdRepA.dsk_symA d.
Proof.
  intros ds zc (R & (C & M & _) & Y). cbv zeta. unfold Api14.deflateReset14_m, Api14.deflateReset14.
  assert (C0 : deflateStateCheck (set_strm ds (cstrm_of_call zc)) = false)
    by (rewrite (ck_statusA ds); [exact C | reflexivity]).
  pose proof (rk14_ck _ C0) as K1. pose proof (rk14_mt _ C0) as K2. pose proof (rk14_keep _ C0) as K3.
  pose proof (rk14_bs _ C0) as K4. pose proof (rk14_s3 _ C0) as K5. cbv zeta in K3.
  destruct (Api14.deflateResetKeep14 (set_strm ds (cstrm_of_call zc))) as [s rc]. cbn [fst] in K1, K2, K3, K4, K5.
  destruct K3 as (E1 & E2 & E3 & E4 & E5 & _). destruct R as (R1 & _ & R3 & _).
  assert (YS : ZdRepA.dsk_symA s) by exact (SY_clearA ds s K5 Y).
  destruct (rc =? Z_OK); cbn [fst].
  - pose proof (lm14_keep s) as LK. cbv zeta in LK.
    destruct LK as (L1 & L2 & L3 & L4 & L5 & L6 & L7 & L8 & L9).
    pose proof (cfg_niceA (ds_level s)) as N.
    split.
    { unfold ZdRepA.dsk_ranges4A. rewrite L2, L3, L4, L5, E1, E2.
      split; [exact R1|]. split; [clear; lia|]. split; [clear - N; lia | clear; lia]. }
    split.
    { unfold ZdRepA.dsk_legalA. split; [rewrite (ck_statusA s); [exact K1 | exact L1]|].
      split; [rewrite L6; clear; lia|]. split; [rewrite L3, E2; clear; lia|]. split; [rewrite L7; clear; lia|].
      intros _. rewrite L8, E5. clear; lia. }
    exact (SY_keepA s _ L9 YS).
  - split.
    { unfold ZdRepA.dsk_ranges4A. rewrite E1, E2, E3, E4.
      split; [exact R1|]. split; [clear; lia|]. split; [exact R3 | clear; lia]. }
    split.
    { unfold ZdRepA.dsk_legalA. split; [exact K1|].
      split; [rewrite K2; destruct (ds_level (set_strm ds (cstrm_of_call zc)) =? 0); [exact M | clear; lia]|].
      split; [rewrite E2; clear; lia|]. split; [clear - K4; lia|]. intros _. rewrite E5. clear; lia. }
    exact YS.
Qed.
