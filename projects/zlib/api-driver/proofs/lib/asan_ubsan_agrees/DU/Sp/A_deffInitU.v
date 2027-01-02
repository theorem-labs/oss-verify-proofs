(*         (E7.0f, ztinv r7,           ;                            (a)): deflateInit2_m's fresh stream meets the slot's
   DEF facts at the n its create tail files it with. For a Some state ds of deflateInit2_m called with windowBits wb,
   ZtInvU.def_hdr_ok t (wb + WB_BIAS) ds for every t:
   - the state leaves deflateReset (INIT, or GZIP with wrap 2, as ZdHdrpApiU.reset_ok's RESET_OK says; restated here as
     reset_sw so that this file does not load ZdHdrpApiU, which sets the zify division flag globally), or, when the
     reset refuses, is s_setup's INIT state itself;
   - |wrap| is |di_wrap wb| (deflateReset keeps it), which is 2 only for 15 < wb;
   - di_bad being false keeps wb in [-15, 31], so WB_OF (wb + WB_BIAS) = wb.
   The four create tails (U A3_ctail / A_wdtail, P A3P_ctail / A_wantdefPT) cite def_hdr_ok_init. Model level, U only. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState InflateState Trees DeflateLz Deflate DeflateApi2
  Inflate InflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog InflateSync.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateHdrpDef.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtInvU ZtKeepU.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

(** deflateReset: INIT, or GZIP with wrap 2, and |wrap| kept; or (refused) the state itself *)
Lemma sw_tr_init : forall y, ds_status (tr_init y) = ds_status y /\ ds_wrap (tr_init y) = ds_wrap y.
Proof. intros y. split; reflexivity. Qed.
Lemma sw_lm_init : forall y, ds_status (lm_init y) = ds_status y /\ ds_wrap (lm_init y) = ds_wrap y.
Proof. intros y. unfold lm_init. cbv zeta. destruct (configuration_table _) as [[[g l] n] c]. split; reflexivity. Qed.
Lemma reset_sw : forall s,
  ((ds_status (fst (deflateReset s)) = INIT_STATE
    \/ (ds_status (fst (deflateReset s)) = GZIP_STATE /\ ds_wrap (fst (deflateReset s)) = 2))
   /\ Z.abs (ds_wrap (fst (deflateReset s))) = Z.abs (ds_wrap s))
  \/ fst (deflateReset s) = s.
Proof.
  intros s. unfold deflateReset, deflateResetKeep.
  destruct (deflateStateCheck s); [right; reflexivity|]. left. cbv zeta. cbn [fst snd]. rewrite Z.eqb_refl. cbn [fst].
  match goal with |- context [lm_init (tr_init ?X)] => set (Y := X) end.
  destruct (sw_lm_init (tr_init Y)) as [A B]. destruct (sw_tr_init Y) as [C D]. rewrite A, B, C, D. clear A B C D.
  subst Y. cbn [ds_status ds_wrap set_last_flush set_strm set_status set_wrap set_pending set_pending_out].
  destruct (Z.ltb_spec (ds_wrap s) 0) as [N|N];
    cbn [ds_status ds_wrap set_last_flush set_strm set_status set_wrap set_pending set_pending_out];
    match goal with |- context [?x =? 2] => destruct (Z.eqb_spec x 2) as [E|E] end;
    (split; [first [left; reflexivity | right; split; [reflexivity | exact E]] | lia]).
Qed.

(** the setup's status and wrap ride through the five grants and s_fin *)
Lemma sw_s_win : forall s rw, ds_status (s_win s rw) = ds_status s /\ ds_wrap (s_win s rw) = ds_wrap s.
Proof. intros s [[b g]|]; cbn; split; reflexivity. Qed.
Lemma sw_s_prv : forall s rp, ds_status (s_prv s rp) = ds_status s /\ ds_wrap (s_prv s rp) = ds_wrap s.
Proof. intros s [[b g]|]; cbn; split; reflexivity. Qed.
Lemma sw_s_hd : forall s rh, ds_status (s_hd s rh) = ds_status s /\ ds_wrap (s_hd s rh) = ds_wrap s.
Proof. intros s [[b g]|]; cbn; split; reflexivity. Qed.
Lemma sw_s_lbs : forall s ml, ds_status (s_lbs s ml) = ds_status s /\ ds_wrap (s_lbs s ml) = ds_wrap s.
Proof. intros. cbn. split; reflexivity. Qed.
Lemma sw_s_pb : forall s rb, ds_status (s_pb s rb) = ds_status s /\ ds_wrap (s_pb s rb) = ds_wrap s.
Proof. intros s [[b g]|]; cbn; split; reflexivity. Qed.
Lemma sw_s_fin : forall s l st m, ds_status (s_fin s l st m) = ds_status s /\ ds_wrap (s_fin s l st m) = ds_wrap s.
Proof. intros. cbn. split; reflexivity. Qed.
Lemma sw_s_setup : forall g0 b0 cs wrap wbits ml,
  ds_status (s_setup g0 b0 cs wrap wbits ml) = INIT_STATE /\ ds_wrap (s_setup g0 b0 cs wrap wbits ml) = wrap.
Proof. intros. unfold s_setup. cbn. split; reflexivity. Qed.

(** a state deflateInit2_m RETURNS: INIT, or GZIP with wrap 2; its |wrap| is |di_wrap wb| *)
Lemma dinit2_status_wrap : forall St (hooks : zhooks St) zc lvl method wb ml strat g ds zr g',
  deflateInit2_m hooks zc lvl method wb ml strat g = Prog.MRet ((Some ds, zr), g') ->
  di_bad lvl method wb ml strat = false
  /\ (ds_status ds = INIT_STATE \/ (ds_status ds = GZIP_STATE /\ ds_wrap ds = 2))
  /\ Z.abs (ds_wrap ds) = Z.abs (di_wrap wb).
Proof.
  intros St hooks zc lvl method wb ml strat g ds zr g' E. unfold deflateInit2_m in E.
  destruct (di_bad _ _ _ _ _) eqn:DB; [unfold sret in E; congruence|].
  split; [reflexivity|].
  unfold dinit_body, sbind in E. apply ZtKeepU.mbind_ret_inv in E. destruct E as ([r0 g1] & _ & E). cbv beta in E. cbn [fst snd] in E.
  destruct r0 as [[b0 g0]|]; [| unfold sret in E; congruence].
  unfold dinit_k1, sbind in E. apply ZtKeepU.mbind_ret_inv in E. destruct E as ([rw g2] & _ & E). cbv beta in E. cbn [fst snd] in E.
  unfold dinit_k2, sbind in E. apply ZtKeepU.mbind_ret_inv in E. destruct E as ([rp g3] & _ & E). cbv beta in E. cbn [fst snd] in E.
  unfold dinit_k3, sbind in E. apply ZtKeepU.mbind_ret_inv in E. destruct E as ([rh g4] & _ & E). cbv beta in E. cbn [fst snd] in E.
  unfold dinit_k4, sbind in E. apply ZtKeepU.mbind_ret_inv in E. destruct E as ([rb g5] & _ & E). cbv beta in E. cbn [fst snd] in E.
  set (S5 := s_pb (s_lbs (s_hd (s_prv (s_win (s_setup g0 b0 (cs_init zc) (di_wrap wb) (di_wb9 wb) ml) rw) rp) rh) ml) rb) in E.
  assert (SW5 : ds_status S5 = INIT_STATE /\ ds_wrap S5 = di_wrap wb).
  { unfold S5.
    destruct (sw_s_pb (s_lbs (s_hd (s_prv (s_win (s_setup g0 b0 (cs_init zc) (di_wrap wb) (di_wb9 wb) ml) rw) rp) rh) ml) rb) as [A1 B1].
    destruct (sw_s_lbs (s_hd (s_prv (s_win (s_setup g0 b0 (cs_init zc) (di_wrap wb) (di_wb9 wb) ml) rw) rp) rh) ml) as [A2 B2].
    destruct (sw_s_hd (s_prv (s_win (s_setup g0 b0 (cs_init zc) (di_wrap wb) (di_wb9 wb) ml) rw) rp) rh) as [A3 B3].
    destruct (sw_s_prv (s_win (s_setup g0 b0 (cs_init zc) (di_wrap wb) (di_wb9 wb) ml) rw) rp) as [A4 B4].
    destruct (sw_s_win (s_setup g0 b0 (cs_init zc) (di_wrap wb) (di_wb9 wb) ml) rw) as [A5 B5].
    destruct (sw_s_setup g0 b0 (cs_init zc) (di_wrap wb) (di_wb9 wb) ml) as [A6 B6].
    rewrite A1, A2, A3, A4, A5, A6, B1, B2, B3, B4, B5, B6. split; reflexivity. }
  clearbody S5. unfold dinit_k5 in E.
  destruct (ds_window_blk S5), (ds_prev_blk S5), (ds_head_blk S5), (ds_pending_buf_blk S5);
    try (cbv zeta in E; unfold sbind in E; apply ZtKeepU.mbind_ret_inv in E; destruct E as (u & _ & E); cbv beta in E; unfold sret in E;
         congruence).
  destruct (sw_s_fin S5 (di_level lvl) strat method) as [SF WF].
  pose proof (reset_sw (s_fin S5 (di_level lvl) strat method)) as R.
  destruct (deflateReset (s_fin S5 (di_level lvl) strat method)) as [s rc]. cbn [fst snd] in R.
  unfold sret in E. injection E as Es _ _. subst ds.
  destruct R as [(S & W) | Es].
  - split; [exact S|]. rewrite W, WF, (proj2 SW5). reflexivity.
  - subst s. rewrite SF, WF, (proj1 SW5), (proj2 SW5). split; [left; reflexivity | reflexivity].
Qed.

(** di_bad = false: wb in [-15, 31] *)
Lemma di_ok_range : forall lvl method wb ml strat, di_bad lvl method wb ml strat = false -> -15 <= wb <= 31.
Proof.
  intros lvl method wb ml strat B. unfold di_bad, di_chk, di_wb in B.
  apply orb_false_iff in B as [B1 B2]. repeat (apply orb_false_iff in B2 as [B2 ?]).
  destruct (Z.ltb_spec wb 0) as [N|N]; destruct (Z.ltb_spec 15 wb) as [L|L]; cbn [andb negb] in *;
    repeat match goal with H : (_ <? _) = false |- _ => apply Z.ltb_ge in H end;
    try (apply andb_false_iff in B1 as [B1|B1]; apply Z.ltb_ge in B1); lia.
Qed.

(** THE FACT: a fresh stream's DEF facts at its create tail's n *)
Theorem def_hdr_ok_init : forall St (hooks : zhooks St) zc lvl method wb ml strat g ds zr g' (t : DslZlib.zt),
  deflateInit2_m hooks zc lvl method wb ml strat g = Prog.MRet ((Some ds, zr), g') ->
  ZtInvU.def_hdr_ok t (wb + DslZlib.WB_BIAS) ds.
Proof.
  intros St hooks zc lvl method wb ml strat g ds zr g' t E.
  destruct (dinit2_status_wrap St hooks zc lvl method wb ml strat g ds zr g' E) as (DB & S & W).
  pose proof (di_ok_range lvl method wb ml strat DB) as RG.
  assert (WB : DslZlib.WB_OF (wb + DslZlib.WB_BIAS) = wb).
  { unfold DslZlib.WB_OF, DslZlib.WB_BIAS. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
    rewrite Z.mod_small by (change (2 ^ 8) with 256; lia). lia. }
  unfold ZtInvU.def_hdr_ok. split; [destruct S as [I | (Gz & W2)]; [apply HDRP_init; exact I | apply HDRP_gzip; assumption]|].
  split.
  - intros A. rewrite WB. rewrite W in A. unfold di_wrap in A.
    destruct (Z.ltb_spec wb 0); [cbn in A; lia|]. destruct (Z.ltb_spec 15 wb); [lia | cbn in A; lia].
  - intros _. destruct S as [I | (Gz & _)]; [left; exact I | right; exact Gz].   (* ztinv r8 (       ): no wrap premise *)
Qed.
