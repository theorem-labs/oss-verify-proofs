(*                   (zlib 1.4): this text is        's DU/Zd/ZdRdiRkU as it stood at zlib 1.3.1, under a NEW name,
   with one change: its two closing theorems carry their 1.3.1 statements inline and are named rdi_resetkeep131 /
   rdi_reset131 (ZdRdiStmtU.RDI_RESETKEEP / RDI_RESET name the 1.4 rows now). DU/Zd/ZdRdiRkU proves the 1.4 rows from
   the lemmas here and keeps the names rdi_resetkeep / rdi_reset. The split keeps this text's 660 s of proofs out of
   every rebuild of the 1.4 rows. *)
(*                   (the cure of this text's build time; no statement of a consumed lemma changed): a build with
   `Time` on every sentence (b130x, 633 s) put 628 s into two Qed's, lm_dcfg (284 s) and rdi_reset131 (344 s), and
   under 1 s into everything else. Both proofs now go through field equations over a state that is a variable
   (new lemmas lm_cfields, lm_cfg, reset_fst, reset_m_fst, reset_m_ret, rs_key). *)
(*         (RDI posts,           item 1: Reset / ResetKeep / Init2): deflateResetKeep keeps DeflateInv's invariant.
   A non-full reset empties the symbol buffer but keeps strstart - block_start; A1's slack (zcovS = zcov + 2^30)
   absorbs that span, given the arm budget's ss - bs <= 2^30. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz Deflate DeflateInvHash.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import OverlayFBS DeflateInvKeep DeflateInv DeflInvTally.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflInvStep DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdRdiDefU ZdRdiStmtU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflInvCore AdlerModel DeflateDeqLz DeflateLz.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac rk_cty :=
  match goal with |- cty (tr_init _) => apply cty_tr_init end;
  repeat match goal with
  | |- cty (set_last_flush _ _) => apply cty_set_last_flush
  | |- cty (set_status _ _) => apply cty_set_status
  | |- cty (set_wrap _ _) => apply cty_set_wrap
  | |- cty (set_pending_out _ _) => apply cty_set_pending_out
  | |- cty (set_pending _ _) => apply cty_set_pending
  | |- cty (set_strm _ _) => apply cty_set_strm_in; [| dsr; reflexivity]
  end; assumption.

Definition rk_wrap (w : Z) : Z := if w <? 0 then - w else w.

(** the fields of deflateResetKeep's state that DeflateInv reads *)
Lemma rk_fields : forall s, deflateStateCheck s = false ->
  let r := fst (deflateResetKeep s) in
  ds_strstart r = ds_strstart s /\ ds_lookahead r = ds_lookahead s /\ ds_insert r = ds_insert s
  /\ ds_block_start r = ds_block_start s /\ ds_level r = ds_level s /\ ds_high_water r = ds_high_water s
  /\ ds_w_size r = ds_w_size s /\ ds_ins_h r = ds_ins_h s /\ ds_match_start r = ds_match_start s
  /\ ds_prev_match r = ds_prev_match s /\ ds_match_length r = ds_match_length s
  /\ ds_prev_length r = ds_prev_length s /\ ds_match_available r = ds_match_available s
  /\ ds_matches r = 0 /\ ds_strategy r = ds_strategy s /\ ds_head r = ds_head s /\ ds_prev r = ds_prev s
  /\ ds_hash_size r = ds_hash_size s /\ ds_sym_next r = 0 /\ ds_sym_end r = ds_sym_end s
  /\ ds_bi_valid r = 0 /\ ds_bi_buf r = 0 /\ ds_pending r = 0 /\ ds_pending_out r = 0
  /\ ds_lit_bufsize r = ds_lit_bufsize s /\ ds_last_flush r = -2
  /\ ds_wrap r = rk_wrap (ds_wrap s)
  /\ ds_status r = (if rk_wrap (ds_wrap s) =? 2 then GZIP_STATE else INIT_STATE).
Proof.
  intros s CK. cbv zeta. unfold deflateResetKeep, rk_wrap. rewrite CK. cbv zeta. dsr.
  destruct (ds_wrap s <? 0); repeat split; reflexivity.
Qed.

(** the configuration fields (dcfg's) of deflateResetKeep's state *)
Lemma rk_cfields : forall s, deflateStateCheck s = false ->
  let r := fst (deflateResetKeep s) in
  ds_window_blk r = ds_window_blk s /\ ds_prev_blk r = ds_prev_blk s /\ ds_head_blk r = ds_head_blk s
  /\ ds_pending_buf_blk r = ds_pending_buf_blk s /\ ds_w_bits r = ds_w_bits s /\ ds_w_mask r = ds_w_mask s
  /\ ds_window_size r = ds_window_size s /\ ds_hash_bits r = ds_hash_bits s /\ ds_hash_mask r = ds_hash_mask s
  /\ ds_hash_shift r = ds_hash_shift s /\ ds_pending_buf_size r = ds_pending_buf_size s /\ ds_window r = ds_window s
  /\ ds_pending_buf r = ds_pending_buf s /\ ds_gzhead r = ds_gzhead s /\ ds_method r = ds_method s
  /\ ds_good_match r = ds_good_match s /\ ds_max_lazy_match r = ds_max_lazy_match s
  /\ ds_nice_match r = ds_nice_match s /\ ds_max_chain_length r = ds_max_chain_length s
  /\ arr_len (ds_dyn_ltree_fc r) = arr_len (ds_dyn_ltree_fc s) /\ ds_dyn_ltree_dl r = ds_dyn_ltree_dl s
  /\ arr_len (ds_dyn_dtree_fc r) = arr_len (ds_dyn_dtree_fc s) /\ ds_dyn_dtree_dl r = ds_dyn_dtree_dl s
  /\ arr_len (ds_bl_tree_fc r) = arr_len (ds_bl_tree_fc s) /\ ds_bl_tree_dl r = ds_bl_tree_dl s
  /\ ds_bl_count r = ds_bl_count s /\ ds_heap r = ds_heap s /\ ds_depth r = ds_depth s.
Proof.
  intros s CK. cbv zeta. unfold deflateResetKeep. rewrite CK. cbv zeta. dsr.
  destruct (ds_wrap s <? 0); unfold tr_init, init_block, set_Freq, set_tree_fc, tree_fc; dsr;
    rewrite ?arr_len_set, ?arr_len_fill; repeat split; reflexivity.
Qed.

Lemma rk_dcfg : forall s, dcfg s -> dcfg (fst (deflateResetKeep s)).
Proof.
  intros s C. pose proof (cf_check _ C) as CK. pose proof (cf_tl _ C) as TLs.
  pose proof (rk_fields s CK) as (Ess & Ela & Eins & Ebs & Elv & Ehw & Ews & Eih & Ems & Epm & Eml & Epl & Ema & Emt
                                  & Est & Ehd & Epv & Ehs & Esn & Ese & Ebv & Ebb & Epd & Epo & Elb & Elf & Ewr & Esta).
  pose proof (rk_cfields s CK) as (Fwb & Fpb & Fhb & Fbb & Fwbits & Fwm & Fwsz & Fhbits & Fhm & Fhsh & Fpbs & Fwin
                                   & Fpbuf & Fgz & Fme & Fgm & Flz & Fnm & Fch & Flfc & Fldl & Fdfc & Fddl & Fbfc & Fbdl
                                   & Fbc & Fhp & Fdp).
  cbv zeta in *.
  set (r := fst (deflateResetKeep s)) in *. clearbody r.
  destruct C; constructor; unfold cfg_ok, cfg_okt, fbs_tree_lens in *;
    rewrite ?Ess, ?Ela, ?Eins, ?Ebs, ?Elv, ?Ehw, ?Ews, ?Eih, ?Ems, ?Epm, ?Eml, ?Epl, ?Ema, ?Emt, ?Est, ?Ehd, ?Epv,
            ?Ehs, ?Esn, ?Ese, ?Ebv, ?Ebb, ?Epd, ?Epo, ?Elb, ?Elf, ?Ewr, ?Esta,
            ?Fwb, ?Fpb, ?Fhb, ?Fbb, ?Fwbits, ?Fwm, ?Fwsz, ?Fhbits, ?Fhm, ?Fhsh, ?Fpbs, ?Fwin, ?Fpbuf, ?Fgz, ?Fme, ?Fgm,
            ?Flz, ?Fnm, ?Fch, ?Flfc, ?Fldl, ?Fdfc, ?Fddl, ?Fbfc, ?Fbdl, ?Fbc, ?Fhp, ?Fdp; try assumption.
  - unfold deflateStateCheck. rewrite Esta. destruct (rk_wrap (ds_wrap s) =? 2); reflexivity.
  - unfold rk_wrap. destruct (Z.ltb_spec (ds_wrap s) 0); lia.
Qed.

Lemma rk_dinv : forall hb fz s, dinvR 3 hb fz s -> dcfg s -> deflateStateCheck s = false ->
  ds_strstart s - ds_block_start s <= 2 ^ 30 ->
  dinvR 3 hb fz (fst (deflateResetKeep s)).
Proof.
  intros hb fz s I C CK SP.
  pose proof (cf_tl _ C) as TLs.
  pose proof (cf_symend _ C) as SE.
  pose proof (cf_wrap _ C) as WR.
  pose proof (dcfg_sizes _ C) as (Sw & Sh & Sl & Shl).
  pose proof (di_ma _ _ _ _ I) as MA.
  assert (CTr : cty (fst (deflateResetKeep s))).
  { pose proof (di_cty _ _ _ _ I). unfold deflateResetKeep. rewrite CK. cbv zeta. dsr.
    destruct (ds_wrap s <? 0); dsr; rk_cty. }
  assert (DSr : dsyms [] (fst (deflateResetKeep s))).
  { unfold deflateResetKeep. rewrite CK. cbv zeta. dsr.
    destruct (ds_wrap s <? 0); dsr; unfold tr_init; apply dsyms_init_block; destruct TLs; constructor; dsr; assumption. }
  pose proof (rk_fields s CK) as (Ess & Ela & Eins & Ebs & Elv & Ehw & Ews & Eih & Ems & Epm & Eml & Epl & Ema & Emt
                                  & Est & Ehd & Epv & Ehs & Esn & Ese & Ebv & Ebb & Epd & Epo & Elb & Elf & Ewr & Esta).
  cbv zeta in *.
  set (r := fst (deflateResetKeep s)) in *. clearbody r.
  assert (RW : 0 <= rk_wrap (ds_wrap s) <= 2) by (unfold rk_wrap; destruct (Z.ltb_spec (ds_wrap s) 0); lia).
  assert (RW1 : rk_wrap (ds_wrap s) <> 2 -> rk_wrap (ds_wrap s) <= 1) by lia.
  destruct I; constructor; unfold lz_strat, dhashb, fastpl_ok, slow1_ok, init_ok in *;
    rewrite ?Ess, ?Ela, ?Eins, ?Ebs, ?Elv, ?Ehw, ?Ews, ?Eih, ?Ems, ?Epm, ?Eml, ?Epl, ?Ema, ?Emt, ?Est, ?Ehd, ?Epv,
            ?Ehs, ?Esn, ?Ese, ?Ebv, ?Ebb, ?Epd, ?Epo, ?Elb, ?Elf, ?Ewr, ?Esta; try assumption.
  all: try (match goal with |- exists syms : list (Z * Z), _ => idtac end;
            exists []; split; [exact DSr | intros _; rewrite ?Ess, ?Ebs, ?Ema, zcovS_nil; clear - SP MA; lia]; fail).
  all: try (clear; lia).
  all: try (clear - SE Sl; lia).
  all: try (unfold lz_strat in *; rewrite ?Est; assumption).
  all: destruct (rk_wrap (ds_wrap s) =? 2) eqn:E2; unfold GZIP_STATE, INIT_STATE, FINISH_STATE;
       [apply Z.eqb_eq in E2 | apply Z.eqb_neq in E2];
       first [ clear - E2 RW; lia | intros H; clear - H E2 RW; lia ].
Qed.

(** DI after the API call deflateResetKeep_m, from DI before: the call sets the stream first, then resets *)
Lemma rk_DI : forall ds zc, DI ds -> u8a (cs_input (cstrm_of_call zc)) ->
  ds_strstart ds - ds_block_start ds <= 2 ^ 30 ->
  DI (fst (DeflateApi2.deflateResetKeep_m ds zc)).
Proof.
  intros ds zc [C I] U SP.
  set (s0 := set_strm ds (cstrm_of_call zc)).
  assert (C0 : dcfg s0) by (apply DeflInvStep.dcfg_set_strm; exact C).
  assert (I0 : dinv s0) by (subst s0; rewrite <- set_strm_zin; apply DeflInvStep.dinv_set_strm; [exact I | exact U]).
  replace (fst (DeflateApi2.deflateResetKeep_m ds zc)) with (fst (deflateResetKeep s0))
    by (unfold DeflateApi2.deflateResetKeep_m; change (set_strm ds (cstrm_of_call zc)) with s0;
        destruct (deflateResetKeep s0); reflexivity).
  split; [exact (rk_dcfg s0 C0) |].
  apply DeflInvStep.dinv_zin. apply rk_dinv; [exact I0 | exact C0 | exact (cf_check _ C0) | subst s0; dsr; exact SP].
Qed.

(** ---- the header branch: r_DIG after deflateResetKeep ---- *)

Lemma set_status_same : forall s, set_status s (ds_status s) = s.
Proof. intros s. destruct s. reflexivity. Qed.

(** after the reset, the header normalization only zeroes gzhead (status INIT / GZIP, nothing pending) *)
Lemma rk_r_hn : forall s, deflateStateCheck s = false ->
  ZdRdiDefU.r_hn (fst (deflateResetKeep s)) = set_gzhead (fst (deflateResetKeep s)) 0.
Proof.
  intros s CK.
  pose proof (rk_fields s CK) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                  & _ & _ & _ & _ & _ & _ & _ & _ & Epd & _ & _ & _ & _ & Esta).
  cbv zeta in *. set (r := fst (deflateResetKeep s)) in *. clearbody r.
  unfold ZdRdiDefU.r_hn, ZdRdiDefU.r_hz, ZdRdiDefU.r_hdr4, ZdRdiDefU.r_hs, ZdRdiDefU.r_sg, ZdRdiDefU.r_hst.
  rewrite Epd, Esta. destruct (rk_wrap (ds_wrap s) =? 2); cbn;
    rewrite <- Esta, set_status_same; reflexivity.
Qed.


(** ---- the header branch: r_DIG after deflateResetKeep, through a state t that agrees with the input s on every
    field the reset keeps (t = the header-normalized input, whose DI r_DIG gives) ---- *)

Definition rk_agree (s t : deflate_state) : Prop :=
  ds_strstart s = ds_strstart t /\ ds_lookahead s = ds_lookahead t /\ ds_insert s = ds_insert t
  /\ ds_block_start s = ds_block_start t /\ ds_level s = ds_level t /\ ds_high_water s = ds_high_water t
  /\ ds_w_size s = ds_w_size t /\ ds_ins_h s = ds_ins_h t /\ ds_match_start s = ds_match_start t
  /\ ds_prev_match s = ds_prev_match t /\ ds_match_length s = ds_match_length t
  /\ ds_prev_length s = ds_prev_length t /\ ds_match_available s = ds_match_available t
  /\ ds_strategy s = ds_strategy t /\ ds_head s = ds_head t /\ ds_prev s = ds_prev t
  /\ ds_hash_size s = ds_hash_size t /\ ds_sym_end s = ds_sym_end t /\ ds_lit_bufsize s = ds_lit_bufsize t
  /\ ds_wrap s = ds_wrap t.

Lemma rk_dinv_ag : forall hb fz s t, dinvR 3 hb fz t -> dcfg t -> deflateStateCheck s = false ->
  rk_agree s t -> cty s -> fbs_tree_lens s ->
  ds_strstart t - ds_block_start t <= 2 ^ 30 ->
  dinvR 3 hb fz (fst (deflateResetKeep s)).
Proof.
  intros hb fz s t I C CK AG CTs TLs SP.
  destruct AG as (Ass & Ala & Ains & Abs & Alv & Ahw & Aws & Aih & Ams & Apm & Aml & Apl & Ama & Ast & Ahd & Apv
                  & Ahs & Ase & Alb & Awr).
  pose proof (cf_symend _ C) as SE.
  pose proof (cf_wrap _ C) as WR.
  pose proof (dcfg_sizes _ C) as (Sw & Sh & Sl & Shl).
  pose proof (di_ma _ _ _ _ I) as MA.
  assert (CTr : cty (fst (deflateResetKeep s))).
  { unfold deflateResetKeep. rewrite CK. cbv zeta. dsr.
    destruct (ds_wrap s <? 0); dsr; rk_cty. }
  assert (DSr : dsyms [] (fst (deflateResetKeep s))).
  { unfold deflateResetKeep. rewrite CK. cbv zeta. dsr.
    destruct (ds_wrap s <? 0); dsr; unfold tr_init; apply dsyms_init_block; destruct TLs; constructor; dsr; assumption. }
  pose proof (rk_fields s CK) as (Ess & Ela & Eins & Ebs & Elv & Ehw & Ews & Eih & Ems & Epm & Eml & Epl & Ema & Emt
                                  & Est & Ehd & Epv & Ehs & Esn & Ese & Ebv & Ebb & Epd & Epo & Elb & Elf & Ewr & Esta).
  cbv zeta in *.
  set (r := fst (deflateResetKeep s)) in *. clearbody r.
  rewrite Ass, Ala, Ains, Abs, Alv, Ahw, Aws, Aih, Ams, Apm, Aml, Apl, Ama, Ast, Ahd, Apv, Ahs, Ase, Alb, Awr in *.
  assert (RW : 0 <= rk_wrap (ds_wrap t) <= 2) by (unfold rk_wrap; destruct (Z.ltb_spec (ds_wrap t) 0); lia).
  destruct I; constructor; unfold lz_strat, dhashb, fastpl_ok, slow1_ok, init_ok in *;
    rewrite ?Ess, ?Ela, ?Eins, ?Ebs, ?Elv, ?Ehw, ?Ews, ?Eih, ?Ems, ?Epm, ?Eml, ?Epl, ?Ema, ?Emt, ?Est, ?Ehd, ?Epv,
            ?Ehs, ?Esn, ?Ese, ?Ebv, ?Ebb, ?Epd, ?Epo, ?Elb, ?Elf, ?Ewr, ?Esta; try assumption.
  all: try (match goal with |- exists syms : list (Z * Z), _ => idtac end;
            exists []; split; [exact DSr | intros _; rewrite ?Ess, ?Ebs, ?Ema, zcovS_nil; clear - SP MA; lia]; fail).
  all: try (clear; lia).
  all: try (clear - SE Sl; lia).
  all: try (unfold lz_strat in *; rewrite ?Est; assumption).
  all: destruct (rk_wrap (ds_wrap t) =? 2) eqn:E2; unfold GZIP_STATE, INIT_STATE, FINISH_STATE;
       [apply Z.eqb_eq in E2 | apply Z.eqb_neq in E2];
       first [ clear - E2 RW; lia | intros H; clear - H E2 RW; lia ].
Qed.

Definition rk_cagree (s t : deflate_state) : Prop :=
  ds_window_blk s = ds_window_blk t /\ ds_prev_blk s = ds_prev_blk t /\ ds_head_blk s = ds_head_blk t
  /\ ds_pending_buf_blk s = ds_pending_buf_blk t /\ ds_w_bits s = ds_w_bits t /\ ds_w_mask s = ds_w_mask t
  /\ ds_window_size s = ds_window_size t /\ ds_hash_bits s = ds_hash_bits t /\ ds_hash_mask s = ds_hash_mask t
  /\ ds_hash_shift s = ds_hash_shift t /\ ds_pending_buf_size s = ds_pending_buf_size t /\ ds_window s = ds_window t
  /\ ds_pending_buf s = ds_pending_buf t /\ ds_method s = ds_method t
  /\ ds_good_match s = ds_good_match t /\ ds_max_lazy_match s = ds_max_lazy_match t
  /\ ds_nice_match s = ds_nice_match t /\ ds_max_chain_length s = ds_max_chain_length t
  /\ arr_len (ds_dyn_ltree_fc s) = arr_len (ds_dyn_ltree_fc t) /\ ds_dyn_ltree_dl s = ds_dyn_ltree_dl t
  /\ arr_len (ds_dyn_dtree_fc s) = arr_len (ds_dyn_dtree_fc t) /\ ds_dyn_dtree_dl s = ds_dyn_dtree_dl t
  /\ arr_len (ds_bl_tree_fc s) = arr_len (ds_bl_tree_fc t) /\ ds_bl_tree_dl s = ds_bl_tree_dl t
  /\ ds_bl_count s = ds_bl_count t /\ ds_heap s = ds_heap t /\ ds_depth s = ds_depth t.

(** dcfg of the reset state with gzhead zeroed, from dcfg of an agreeing state *)
Lemma rk_dcfg_ag : forall s t, dcfg t -> deflateStateCheck s = false -> rk_agree s t -> rk_cagree s t ->
  dcfg (set_gzhead (fst (deflateResetKeep s)) 0).
Proof.
  intros s t C CK AG CA.
  destruct AG as (Ass & Ala & Ains & Abs & Alv & Ahw & Aws & Aih & Ams & Apm & Aml & Apl & Ama & Ast & Ahd & Apv
                  & Ahs & Ase & Alb & Awr).
  destruct CA as (Bwb & Bpb & Bhb & Bbb & Bwbits & Bwm & Bwsz & Bhbits & Bhm & Bhsh & Bpbs & Bwin & Bpbuf & Bme & Bgm
                  & Blz & Bnm & Bch & Blfc & Bldl & Bdfc & Bddl & Bbfc & Bbdl & Bbc & Bhp & Bdp).
  pose proof (rk_fields s CK) as (Ess & Ela & Eins & Ebs & Elv & Ehw & Ews & Eih & Ems & Epm & Eml & Epl & Ema & Emt
                                  & Est & Ehd & Epv & Ehs & Esn & Ese & Ebv & Ebb & Epd & Epo & Elb & Elf & Ewr & Esta).
  pose proof (rk_cfields s CK) as (Fwb & Fpb & Fhb & Fbb & Fwbits & Fwm & Fwsz & Fhbits & Fhm & Fhsh & Fpbs & Fwin
                                   & Fpbuf & Fgz & Fme & Fgm & Flz & Fnm & Fch & Flfc & Fldl & Fdfc & Fddl & Fbfc & Fbdl
                                   & Fbc & Fhp & Fdp).
  cbv zeta in *.
  set (r := fst (deflateResetKeep s)) in *. clearbody r.
  destruct C; constructor; unfold cfg_ok, cfg_okt, fbs_tree_lens in *; dsr;
    rewrite ?Ess, ?Ela, ?Eins, ?Ebs, ?Elv, ?Ehw, ?Ews, ?Eih, ?Ems, ?Epm, ?Eml, ?Epl, ?Ema, ?Emt, ?Est, ?Ehd, ?Epv,
            ?Ehs, ?Esn, ?Ese, ?Ebv, ?Ebb, ?Epd, ?Epo, ?Elb, ?Elf, ?Ewr, ?Esta,
            ?Fwb, ?Fpb, ?Fhb, ?Fbb, ?Fwbits, ?Fwm, ?Fwsz, ?Fhbits, ?Fhm, ?Fhsh, ?Fpbs, ?Fwin, ?Fpbuf, ?Fme, ?Fgm,
            ?Flz, ?Fnm, ?Fch, ?Flfc, ?Fldl, ?Fdfc, ?Fddl, ?Fbfc, ?Fbdl, ?Fbc, ?Fhp, ?Fdp;
    rewrite ?Ass, ?Ala, ?Ains, ?Abs, ?Alv, ?Ahw, ?Aws, ?Aih, ?Ams, ?Apm, ?Aml, ?Apl, ?Ama, ?Ast, ?Ahd, ?Apv, ?Ahs, ?Ase,
            ?Alb, ?Awr, ?Bwb, ?Bpb, ?Bhb, ?Bbb, ?Bwbits, ?Bwm, ?Bwsz, ?Bhbits, ?Bhm, ?Bhsh, ?Bpbs, ?Bwin, ?Bpbuf, ?Bme,
            ?Bgm, ?Blz, ?Bnm, ?Bch, ?Blfc, ?Bldl, ?Bdfc, ?Bddl, ?Bbfc, ?Bbdl, ?Bbc, ?Bhp, ?Bdp; try assumption;
    try reflexivity.
  - unfold deflateStateCheck. dsr. rewrite Esta. destruct (rk_wrap _ =? 2); reflexivity.
  - unfold rk_wrap. destruct (Z.ltb_spec (ds_wrap t) 0); lia.
Qed.

Lemma cty_set_gzhead : forall s v, cty s -> cty (set_gzhead s v).
Proof. intros s v H. destruct H; constructor; dsr; assumption. Qed.

Lemma dinv_set_gzhead : forall rm hb fz s v, dinvR rm hb fz s -> dinvR rm hb fz (set_gzhead s v).
Proof.
  intros rm hb fz s v I. pose proof (di_syms _ _ _ _ I) as (sy & Dy & Cv).
  destruct I; constructor; unfold lz_strat, dhashb, fastpl_ok, slow1_ok, init_ok in *; dsr; try assumption.
  - apply cty_set_gzhead; assumption.
  - exists sy. split; [eapply dsyms_keep; [exact Dy | dsr; reflexivity ..] | dsr; exact Cv].
Qed.

(** the header branch's DIG after deflateResetKeep (the API call sets the stream first) *)
Lemma rk_rDIG : forall ds st, deflateStateCheck ds = false -> ZdRdiDefU.r_DIG ds -> u8a (cs_input st) ->
  ds_strstart ds - ds_block_start ds <= 2 ^ 30 ->
  ZdRdiDefU.r_DIG (fst (deflateResetKeep (set_strm ds st))).
Proof.
  intros ds st CK [[C0 I0] _] U SP.
  set (s := set_strm ds st). set (t := set_strm (ZdRdiDefU.r_hn ds) st).
  assert (CKs : deflateStateCheck s = false) by (subst s; unfold deflateStateCheck in *; dsr; exact CK).
  assert (Ct : dcfg t) by (subst t; apply DeflInvStep.dcfg_set_strm; exact C0).
  assert (It : dinvR 3 0 true t)
    by (subst t; rewrite <- set_strm_zin; apply DeflInvStep.dinv_set_strm; [exact I0 | exact U]).
  assert (AG : rk_agree s t).
  { subst s t. unfold rk_agree, ZdRdiDefU.r_hn, ZdRdiDefU.r_hs, ZdRdiDefU.r_zb, ZdRdiDefU.r_sg.
    destruct (ZdRdiDefU.r_hz ds); dsr; repeat split; reflexivity. }
  assert (CA : rk_cagree s t).
  { subst s t. unfold rk_cagree, ZdRdiDefU.r_hn, ZdRdiDefU.r_hs, ZdRdiDefU.r_zb, ZdRdiDefU.r_sg.
    destruct (ZdRdiDefU.r_hz ds); dsr; repeat split; reflexivity. }
  assert (CTs : cty s).
  { pose proof (di_cty _ _ _ _ I0) as CT. subst s.
    unfold zin, ZdRdiDefU.r_hn, ZdRdiDefU.r_hs, ZdRdiDefU.r_zb, ZdRdiDefU.r_sg in CT.
    destruct (ZdRdiDefU.r_hz ds); destruct CT; constructor; dsr in *; assumption. }
  assert (TLs : fbs_tree_lens s).
  { pose proof (cf_tl _ C0) as TL. subst s.
    unfold fbs_tree_lens, ZdRdiDefU.r_hn, ZdRdiDefU.r_hs, ZdRdiDefU.r_zb, ZdRdiDefU.r_sg in *.
    destruct (ZdRdiDefU.r_hz ds); dsr in *; exact TL. }
  assert (SPt : ds_strstart t - ds_block_start t <= 2 ^ 30).
  { subst t. unfold ZdRdiDefU.r_hn, ZdRdiDefU.r_hs, ZdRdiDefU.r_zb, ZdRdiDefU.r_sg.
    destruct (ZdRdiDefU.r_hz ds); dsr; exact SP. }
  pose proof (rk_dinv_ag 0 true s t It Ct CKs AG CTs TLs SPt) as Ir.
  pose proof (rk_dcfg_ag s t Ct CKs AG CA) as Cr.
  pose proof (rk_fields s CKs) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                   & Ebv & Ebb & _ & _ & _ & _ & _ & Esta).
  cbv zeta in *.
  unfold ZdRdiDefU.r_DIG. rewrite (rk_r_hn s CKs).
  split; [split; [exact Cr | apply DeflInvStep.dinv_zin, dinv_set_gzhead, Ir] |].
  rewrite Ebv, Ebb. split; [lia|]. split; [lia|].
  split; [intros H; unfold ZdRdiDefU.r_hdr4 in H; rewrite Esta in H;
          match type of H with context [if ?b then _ else _] => destruct b end; discriminate H
         | intros _; lia].
Qed.

(** ---- RDI_RESETKEEP (r3 text) ---- *)

Lemma rk_u8a_call : forall z, u8a (cs_input (cstrm_of_call (mkZCall [] 0 z))).
Proof. intros z. change (u8a (arr_of_list [])). apply DeflInvCore.u8a_of_list. constructor. Qed.

(** the returned stream's adler: the reset's init value for the wrapper it leaves *)
Lemma rk_adler : forall ds z, deflateStateCheck ds = false ->
  zs_adler (zr_strm (snd (DeflateApi2.deflateResetKeep_m ds (mkZCall [] 0 z))))
  = (if rk_wrap (ds_wrap ds) =? 2 then DeflateLz.crc32_init else DeflateLz.adler32_init).
Proof.
  intros ds z CK. unfold DeflateApi2.deflateResetKeep_m, deflateResetKeep, rk_wrap.
  assert (CK0 : deflateStateCheck (set_strm ds (cstrm_of_call (mkZCall [] 0 z))) = false)
    by (unfold deflateStateCheck in *; dsr; exact CK).
  rewrite CK0. cbv zeta. dsr. destruct (ds_wrap ds <? 0); reflexivity.
Qed.

Theorem rdi_resetkeep131 :
  forall (ds : deflate_state) (z : zstrm),
    ZdRdiStmtU.rdi_r4 ds -> ZdRdiDefU.dsk_rdi ds z -> (ds_level ds = 0 -> ds_matches ds = 0) ->
    ds_strstart ds - ds_block_start ds <= 2 ^ 30 ->
    let r := DeflateApi2.deflateResetKeep_m ds (mkZCall [] 0 z) in ZdRdiDefU.dsk_rdi (fst r) (zr_strm (snd r)).
Proof.
  intros ds z R4 RD M0 SP. cbv zeta.
  destruct R4 as (_ & (CK & _) & _).
  destruct RD as (DW & D0 & DG & HW & AD & LZ).
  set (st := cstrm_of_call (mkZCall [] 0 z)).
  pose proof (rk_u8a_call z) as U. fold st in U.
  set (s := set_strm ds st).
  assert (CKs : deflateStateCheck s = false) by (unfold s; unfold deflateStateCheck in *; dsr; exact CK).
  assert (Efst : fst (DeflateApi2.deflateResetKeep_m ds (mkZCall [] 0 z)) = fst (deflateResetKeep s))
    by (unfold DeflateApi2.deflateResetKeep_m; fold st; fold s; destruct (deflateResetKeep s); reflexivity).
  pose proof (rk_adler ds z CK) as EA.
  pose proof (rk_fields s CKs) as (Ess & Ela & Eins & Ebs & Elv & Ehw & Ews & Eih & Ems & Epm & Eml & Epl & Ema & Emt
                                   & Est & Ehd & Epv & Ehs & Esn & Ese & Ebv & Ebb & Epd & Epo & Elb & Elf & Ewr & Esta).
  pose proof (rk_cfields s CKs) as (_ & _ & _ & _ & _ & _ & Fwsz & _ & _ & _ & _ & _ & _ & Fgz & _).
  cbv zeta in *.
  assert (DIr : ds_gzhead ds = 0 -> DeflateInv.DI (fst (DeflateApi2.deflateResetKeep_m ds (mkZCall [] 0 z))))
    by (intros G0; exact (rk_DI ds (mkZCall [] 0 z) (D0 G0) U SP)).
  rewrite Efst in DIr |- *.
  set (r := fst (deflateResetKeep s)) in *.
  assert (Gr : ds_gzhead r = ds_gzhead ds) by (rewrite Fgz; unfold s; dsr; reflexivity).
  assert (Wr : ds_wrap r = rk_wrap (ds_wrap ds)) by (rewrite Ewr; unfold s; dsr; reflexivity).
  unfold ZdRdiDefU.dsk_rdi. rewrite Gr, Wr.
  split; [intros G0; exact (DeflInvCore.DI_dwf _ (DIr G0)) |].
  split; [exact DIr |].
  split.
  { intros G1. destruct (DG G1) as (DGs & _ & W2).
    assert (RW2 : rk_wrap (ds_wrap ds) = 2) by (unfold rk_wrap; destruct W2 as [-> | ->]; reflexivity).
    rewrite RW2. split; [| split; [intros _; reflexivity | left; reflexivity]].
    unfold r, s. exact (rk_rDIG ds st CK DGs U SP). }
  split.
  { unfold DeflateDeqLz.HWI in *. rewrite Ess, Ela, Ehw, Elv, Fwsz. unfold s. dsr. exact HW. }
  split.
  { rewrite EA. unfold ZdRdiDefU.r_dadler2. destruct (rk_wrap (ds_wrap ds) =? 2) eqn:E2.
    - apply Z.eqb_eq in E2. rewrite E2. unfold DeflateLz.crc32_init. split; [lia | intros X; discriminate X].
    - unfold DeflateLz.adler32_init. split; [lia | intros _; exact AdlerModel.adler_canon_1]. }
  { unfold ZdRdiDefU.r_lz0s, ZdRdiDefU.r_slowlz, DeflateInv.lz_strat in *.
    rewrite Eml, Epl, Ela, Elv, Est, Ema, Ebs, Ess. unfold s. dsr. exact LZ. }
Qed.

(** ---- deflateReset = lm_init after deflateResetKeep ---- *)

Local Ltac lm_open :=
  unfold lm_init, clear_hash; cbv zeta;
  match goal with |- context [configuration_table ?x] =>
    let E := fresh "E" in destruct (configuration_table x) as [[[?g ?l] ?n] ?c] eqn:E; dsr in E end; dsr.

(** the fields of lm_init's state that DeflateInv / dcfg read *)
Lemma lm_fields : forall s,
  let r := lm_init s in
  ds_strstart r = 0 /\ ds_lookahead r = 0 /\ ds_insert r = 0 /\ ds_block_start r = 0
  /\ ds_match_length r = MIN_MATCH - 1 /\ ds_prev_length r = MIN_MATCH - 1 /\ ds_match_available r = 0
  /\ ds_ins_h r = 0 /\ ds_head r = ds_head (clear_hash s)
  /\ ds_level r = ds_level s /\ ds_strategy r = ds_strategy s /\ ds_w_size r = ds_w_size s /\ ds_prev r = ds_prev s
  /\ ds_hash_size r = ds_hash_size s /\ ds_sym_next r = ds_sym_next s /\ ds_sym_end r = ds_sym_end s
  /\ ds_bi_valid r = ds_bi_valid s /\ ds_bi_buf r = ds_bi_buf s /\ ds_pending r = ds_pending s
  /\ ds_pending_out r = ds_pending_out s /\ ds_lit_bufsize r = ds_lit_bufsize s /\ ds_last_flush r = ds_last_flush s
  /\ ds_wrap r = ds_wrap s /\ ds_status r = ds_status s /\ ds_high_water r = ds_high_water s
  /\ ds_match_start r = ds_match_start s /\ ds_prev_match r = ds_prev_match s /\ ds_matches r = ds_matches s
  /\ ds_gzhead r = ds_gzhead s /\ ds_strm r = ds_strm s /\ ds_window_size r = 2 * ds_w_size s.
Proof. intros s. cbv zeta. lm_open. repeat split; reflexivity. Qed.

Lemma lm_dinv : forall hb fz s, dinvR 3 hb fz s -> dcfg (set_gzhead s 0) -> ds_sym_next s = 0 ->
  dinvR 3 0 fz (lm_init s).
Proof.
  intros hb fz s I C SN.
  pose proof (cf_hl _ C) as HL.
  pose proof (dcfg_sizes _ C) as (Sw & Sh & Sl & Shl).
  dsr in HL. dsr in Sw. dsr in Sh. dsr in Sl. dsr in Shl.
  pose proof (di_syms _ _ _ _ I) as (sy & Dy & _).
  assert (Esy : sy = []) by (pose proof (sy_next _ _ Dy) as X; rewrite SN in X; destruct sy; [reflexivity | cbn in X; lia]).
  subst sy.
  assert (CTr : cty (lm_init s)).
  { pose proof (di_cty _ _ _ _ I) as CT. pose proof (ct_head _ CT) as HH.
    assert (HU : u16a (ds_head (lm_init s))).
    { lm_open. apply u16a_fill; [apply u16a_set; [exact HH | unfold NIL; lia] | lia]. }
    apply (cty_K (set_head s (ds_head (lm_init s)))); [apply cty_set_head; [exact CT | exact HU] | ..].
    all: lm_open; reflexivity. }
  assert (DSr : dsyms [] (lm_init s)).
  { lm_open. eapply dsyms_keep; [exact Dy | dsr; reflexivity ..]. }
  pose proof (lm_fields s) as (Lss & Lla & Lins & Lbs & Lml & Lpl & Lma & Lih & Lhd & Llv & Lst & Lws & Lpv & Lhs
                               & Lsn & Lse & Lbv & Lbb & Lpd & Lpo & Llb & Llf & Lwr & Lsta & Lhw & Lms & Lpm & Lmt
                               & Lgz & Lstrm & Lwsz).
  cbv zeta in *.
  set (r := lm_init s) in *. clearbody r.
  destruct I; constructor; unfold lz_strat, dhashb, fastpl_ok, slow1_ok, init_ok in *;
    rewrite ?Lss, ?Lla, ?Lins, ?Lbs, ?Lml, ?Lpl, ?Lma, ?Lih, ?Lhd, ?Llv, ?Lst, ?Lws, ?Lpv, ?Lhs, ?Lsn, ?Lse, ?Lbv,
            ?Lbb, ?Lpd, ?Lpo, ?Llb, ?Llf, ?Lwr, ?Lsta, ?Lhw, ?Lms, ?Lpm, ?Lmt; try assumption.
  all: try (match goal with |- exists syms : list (Z * Z), _ => idtac end;
            exists []; split; [exact DSr | intros _; rewrite zcovS_nil; clear; lia]; fail).
  all: try (intros _; exists (fun _ : Z => False); rewrite Z.add_0_r; apply hc_inv_empty;
            intros h Hh; apply DeflInvCore.clear_hash_head0; assumption).
  all: unfold MIN_MATCH, MAX_MATCH in *; try (clear; lia).
  - clear - Sw. lia.
  - intros W. match goal with H : ds_wrap s < 0 -> _ |- _ => destruct (H W) as [A _] end. split; [exact A | reflexivity].
  - intros _. split; [reflexivity | exact SN].
Qed.

(** the configuration fields of lm_init's state (dcfg's), beside lm_fields *)
Lemma lm_cfields : forall s,
  let r := lm_init s in
  ds_window_blk r = ds_window_blk s /\ ds_prev_blk r = ds_prev_blk s /\ ds_head_blk r = ds_head_blk s
  /\ ds_pending_buf_blk r = ds_pending_buf_blk s /\ ds_w_bits r = ds_w_bits s /\ ds_w_mask r = ds_w_mask s
  /\ ds_hash_bits r = ds_hash_bits s /\ ds_hash_mask r = ds_hash_mask s /\ ds_hash_shift r = ds_hash_shift s
  /\ ds_pending_buf_size r = ds_pending_buf_size s /\ ds_window r = ds_window s
  /\ ds_pending_buf r = ds_pending_buf s /\ ds_method r = ds_method s
  /\ arr_len (ds_head r) = arr_len (ds_head s)
  /\ ds_dyn_ltree_fc r = ds_dyn_ltree_fc s /\ ds_dyn_ltree_dl r = ds_dyn_ltree_dl s
  /\ ds_dyn_dtree_fc r = ds_dyn_dtree_fc s /\ ds_dyn_dtree_dl r = ds_dyn_dtree_dl s
  /\ ds_bl_tree_fc r = ds_bl_tree_fc s /\ ds_bl_tree_dl r = ds_bl_tree_dl s
  /\ ds_bl_count r = ds_bl_count s /\ ds_heap r = ds_heap s /\ ds_depth r = ds_depth s.
Proof. intros s. cbv zeta. lm_open. rewrite ?arr_len_fill, ?arr_len_set. repeat split; reflexivity. Qed.

(** lm_init's four tuning fields are the level's table row, which meets cfg_okt *)
Lemma lm_cfg : forall s, 0 <= ds_level s <= 9 ->
  cfg_okt (ds_good_match (lm_init s)) (ds_max_lazy_match (lm_init s)) (ds_nice_match (lm_init s))
          (ds_max_chain_length (lm_init s)) (ds_level s).
Proof.
  intros s LV. pose proof (cfg_table_ok (ds_level s) LV) as T.
  unfold cfg_okt. lm_open. rewrite E in T. exact T.
Qed.

(*                    this proof's Qed took 284 s (every tactic sentence under 0.2 s: the kernel re-checked the
   conversions of `dsr` / `lm_open` over lm_init's opened setter chain in each of dcfg's 27 fields). Now by rk_dcfg's
   pattern: the fields of lm_init's state as equations (lm_fields, lm_cfields, lm_cfg), the state itself a variable. *)
Lemma lm_dcfg : forall s, dcfg (set_gzhead s 0) -> dcfg (set_gzhead (lm_init s) 0).
Proof.
  intros s C. pose proof (cf_level _ C) as LV. dsr in LV.
  pose proof (lm_cfg s LV) as CF.
  pose proof (lm_fields s) as (Lss & Lla & Lins & Lbs & Lml & Lpl & Lma & Lih & Lhd & Llv & Lst & Lws & Lpv & Lhs
                               & Lsn & Lse & Lbv & Lbb & Lpd & Lpo & Llb & Llf & Lwr & Lsta & Lhw & Lms & Lpm & Lmt
                               & Lgz & Lstrm & Lwsz).
  pose proof (lm_cfields s) as (Kwb & Kpb & Khb & Kbb & Kwbits & Kwm & Khbits & Khm & Khsh & Kpbs & Kwin & Kpbuf & Kme
                                & Khl & Klfc & Kldl & Kdfc & Kddl & Kbfc & Kbdl & Kbc & Khp & Kdp).
  cbv zeta in *.
  set (r := lm_init s) in *. clearbody r.
  destruct C; constructor; unfold cfg_ok, fbs_tree_lens, deflateStateCheck in *; cbv zeta in *; dsr in *;
    rewrite ?Lwsz, ?Llv, ?Lst, ?Lws, ?Lpv, ?Lhs, ?Lse, ?Llb, ?Lwr, ?Lsta,
            ?Kwb, ?Kpb, ?Khb, ?Kbb, ?Kwbits, ?Kwm, ?Khbits, ?Khm, ?Khsh, ?Kpbs, ?Kwin, ?Kpbuf, ?Kme, ?Khl,
            ?Klfc, ?Kldl, ?Kdfc, ?Kddl, ?Kbfc, ?Kbdl, ?Kbc, ?Khp, ?Kdp; try assumption; try reflexivity.
Qed.

(** ---- RDI_RESET: lm_init after deflateResetKeep; no span premise is needed, lm_init sets ss = bs = 0 ---- *)

Lemma set_gzhead_same : forall s, set_gzhead s (ds_gzhead s) = s.
Proof. intros s. destruct s. reflexivity. Qed.

Lemma rk_agree_refl : forall s, rk_agree s s.
Proof. intros s. unfold rk_agree. repeat split; reflexivity. Qed.

Lemma rk_cagree_refl : forall s, rk_cagree s s.
Proof. intros s. unfold rk_cagree. repeat split; reflexivity. Qed.

(** DeflateInv of the reset state, from DeflateInv of a state t that agrees with the input s *)
Lemma rs_dinv_ag : forall hb fz s t, dinvR 3 hb fz t -> dcfg t -> deflateStateCheck s = false ->
  rk_agree s t -> cty s -> fbs_tree_lens s ->
  dinvR 3 0 fz (lm_init (fst (deflateResetKeep s))).
Proof.
  intros hb fz s t I C CK AG CTs TLs.
  destruct AG as (Ass & Ala & Ains & Abs & Alv & Ahw & Aws & Aih & Ams & Apm & Aml & Apl & Ama & Ast & Ahd & Apv
                  & Ahs & Ase & Alb & Awr).
  pose proof (cf_hl _ C) as HL.
  pose proof (cf_symend _ C) as SE. pose proof (cf_wrap _ C) as WR.
  pose proof (dcfg_sizes _ C) as (Sw & Sh & Sl & Shl).
  assert (CTr : cty (fst (deflateResetKeep s))).
  { unfold deflateResetKeep. rewrite CK. cbv zeta. dsr. destruct (ds_wrap s <? 0); dsr; rk_cty. }
  assert (DSr : dsyms [] (fst (deflateResetKeep s))).
  { unfold deflateResetKeep. rewrite CK. cbv zeta. dsr.
    destruct (ds_wrap s <? 0); dsr; unfold tr_init; apply dsyms_init_block; destruct TLs; constructor; dsr; assumption. }
  pose proof (rk_fields s CK) as (Ess & Ela & Eins & Ebs & Elv & Ehw & Ews & Eih & Ems & Epm & Eml & Epl & Ema & Emt
                                  & Est & Ehd & Epv & Ehs & Esn & Ese & Ebv & Ebb & Epd & Epo & Elb & Elf & Ewr & Esta).
  cbv zeta in *.
  set (r := fst (deflateResetKeep s)) in *. clearbody r.
  assert (CTR : cty (lm_init r)).
  { pose proof (ct_head _ CTr) as HH.
    assert (HU : u16a (ds_head (lm_init r))).
    { lm_open. apply u16a_fill; [apply u16a_set; [exact HH | unfold NIL; lia] | lia]. }
    apply (cty_K (set_head r (ds_head (lm_init r)))); [apply cty_set_head; [exact CTr | exact HU] | ..].
    all: lm_open; reflexivity. }
  assert (DSR : dsyms [] (lm_init r)).
  { lm_open. eapply dsyms_keep; [exact DSr | dsr; reflexivity ..]. }
  assert (HL' : arr_len (ds_head r) = ds_hash_size r) by (rewrite Ehd, Ehs, Ahd, Ahs; exact HL).
  pose proof (lm_fields r) as (Lss & Lla & Lins & Lbs & Lml & Lpl & Lma & Lih & Lhd & Llv & Lst & Lws & Lpv & Lhs
                               & Lsn & Lse & Lbv & Lbb & Lpd & Lpo & Llb & Llf & Lwr & Lsta & Lhw & Lms & Lpm & Lmt
                               & Lgz & Lstrm & Lwsz).
  cbv zeta in *.
  set (R := lm_init r) in *. clearbody R.
  assert (RW : 0 <= rk_wrap (ds_wrap t) <= 2) by (unfold rk_wrap; destruct (Z.ltb_spec (ds_wrap t) 0); lia).
  destruct I; constructor; unfold lz_strat, dhashb, fastpl_ok, slow1_ok, init_ok in *;
    rewrite ?Lss, ?Lla, ?Lins, ?Lbs, ?Lml, ?Lpl, ?Lma, ?Lih, ?Lhd, ?Llv, ?Lst, ?Lws, ?Lpv, ?Lhs, ?Lsn, ?Lse, ?Lbv,
            ?Lbb, ?Lpd, ?Lpo, ?Llb, ?Llf, ?Lwr, ?Lsta, ?Lhw, ?Lms, ?Lpm, ?Lmt;
    rewrite ?Ess, ?Ela, ?Eins, ?Ebs, ?Elv, ?Ehw, ?Ews, ?Eih, ?Ems, ?Epm, ?Eml, ?Epl, ?Ema, ?Emt, ?Est, ?Ehd, ?Epv,
            ?Ehs, ?Esn, ?Ese, ?Ebv, ?Ebb, ?Epd, ?Epo, ?Elb, ?Elf, ?Ewr, ?Esta;
    rewrite ?Ass, ?Ala, ?Ains, ?Abs, ?Alv, ?Ahw, ?Aws, ?Aih, ?Ams, ?Apm, ?Aml, ?Apl, ?Ama, ?Ast, ?Ahd, ?Apv, ?Ahs,
            ?Ase, ?Alb, ?Awr; try assumption.
  all: try (match goal with |- exists syms : list (Z * Z), _ => idtac end;
            exists []; split; [exact DSR | intros _; rewrite zcovS_nil; clear; lia]; fail).
  all: try (intros _; exists (fun _ : Z => False); rewrite Z.add_0_r; apply hc_inv_empty;
            intros h Hh; apply DeflInvCore.clear_hash_head0; [exact HL' | rewrite Ehs, Ahs; exact Hh]).
  all: unfold MIN_MATCH, MAX_MATCH in *; try (clear; lia).
  all: try (clear - SE Sl; lia).
  all: try (clear - Sw; lia).
  all: try (destruct (rk_wrap (ds_wrap t) =? 2) eqn:E2; unfold GZIP_STATE, INIT_STATE, FINISH_STATE;
            [apply Z.eqb_eq in E2 | apply Z.eqb_neq in E2];
            first [ clear - E2 RW; lia | intros H; clear - H E2 RW; lia ]).
Qed.

Lemma hn_simple : forall X, ds_pending X = 0 -> ds_status X = INIT_STATE \/ ds_status X = GZIP_STATE ->
  ZdRdiDefU.r_hn X = set_gzhead X 0.
Proof.
  intros X P S. unfold ZdRdiDefU.r_hn, ZdRdiDefU.r_hz, ZdRdiDefU.r_hdr4, ZdRdiDefU.r_hs, ZdRdiDefU.r_sg,
    ZdRdiDefU.r_hst.
  rewrite P. destruct S as [E | E]; rewrite E; cbn; rewrite <- E, set_status_same; reflexivity.
Qed.

(*                    rdi_reset131's Qed took 344 s (every tactic sentence under 0.1 s). Its model equations and the
   invariant of the reset state are lemmas of their own now, each over a state that is a variable, so the kernel
   re-checks no conversion between two setter chains; the theorem's statement and its reading are unchanged. *)

(** deflateReset on a checked state: lm_init after deflateResetKeep, Z_OK *)
Lemma reset_fst : forall s, deflateStateCheck s = false ->
  deflateReset s = (lm_init (fst (deflateResetKeep s)), Z_OK).
Proof.
  intros s CK.
  assert (ROK : snd (deflateResetKeep s) = Z_OK) by (unfold deflateResetKeep; rewrite CK; reflexivity).
  unfold deflateReset. destruct (deflateResetKeep s) as [r0 rc]. cbn [snd] in ROK. subst rc. reflexivity.
Qed.

(** the driver's call: its state *)
Lemma reset_m_fst : forall ds zc, deflateStateCheck (set_strm ds (cstrm_of_call zc)) = false ->
  fst (DeflateApi2.deflateReset_m ds zc) = lm_init (fst (deflateResetKeep (set_strm ds (cstrm_of_call zc)))).
Proof.
  intros ds zc CK. unfold DeflateApi2.deflateReset_m.
  set (s := set_strm ds (cstrm_of_call zc)) in *. clearbody s.
  rewrite (reset_fst s CK). reflexivity.
Qed.

(** the driver's call: its return is deflateResetKeep_m's (lm_init keeps the stream; both return Z_OK) *)
Lemma reset_m_ret : forall ds zc, deflateStateCheck (set_strm ds (cstrm_of_call zc)) = false ->
  snd (DeflateApi2.deflateReset_m ds zc) = snd (DeflateApi2.deflateResetKeep_m ds zc).
Proof.
  intros ds zc CK. unfold DeflateApi2.deflateReset_m, DeflateApi2.deflateResetKeep_m.
  set (s := set_strm ds (cstrm_of_call zc)) in *. clearbody s.
  rewrite (reset_fst s CK).
  assert (ROK : snd (deflateResetKeep s) = Z_OK) by (unfold deflateResetKeep; rewrite CK; reflexivity).
  pose proof (lm_fields (fst (deflateResetKeep s))) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                                        & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Lstrm & _).
  cbv zeta in Lstrm.
  destruct (deflateResetKeep s) as [r0 rc]. cbn [fst snd] in *. subst rc.
  cbv beta iota zeta delta [fst snd]. rewrite Lstrm. reflexivity.
Qed.

(** the invariant and the configuration of the reset state, from DI of the input (gzhead = 0) or from the header
    branch's r_DIG *)
Lemma rs_key : forall ds st, deflateStateCheck ds = false -> u8a (cs_input st) ->
  DeflateInv.DI ds \/ ZdRdiDefU.r_DIG ds ->
  dinvR 3 0 true (lm_init (fst (deflateResetKeep (set_strm ds st))))
  /\ dcfg (set_gzhead (lm_init (fst (deflateResetKeep (set_strm ds st)))) 0).
Proof.
  intros ds st CK U [[C I] | [[C0 I0] _]].
  - set (s := set_strm ds st).
    assert (CKs : deflateStateCheck s = false) by (unfold s; unfold deflateStateCheck in *; dsr; exact CK).
    assert (C0 : dcfg s) by (unfold s; apply DeflInvStep.dcfg_set_strm; exact C).
    assert (I0 : dinvR 3 0 true s)
      by (unfold s; rewrite <- set_strm_zin; apply DeflInvStep.dinv_set_strm; [exact I | exact U]).
    clearbody s.
    split; [exact (rs_dinv_ag 0 true s s I0 C0 CKs (rk_agree_refl s) (di_cty _ _ _ _ I0) (cf_tl _ C0)) |].
    apply lm_dcfg.
    pose proof (rk_dcfg s C0) as Cr.
    pose proof (rk_cfields s CKs) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fgz & _).
    cbv zeta in Fgz.
    set (r := fst (deflateResetKeep s)) in *. clearbody r.
    assert (Gr0 : ds_gzhead r = 0) by (rewrite Fgz; exact (cf_gzhead _ C0)).
    rewrite <- Gr0, set_gzhead_same. exact Cr.
  - set (s := set_strm ds st). set (t := set_strm (ZdRdiDefU.r_hn ds) st).
    assert (CKs : deflateStateCheck s = false) by (unfold s; unfold deflateStateCheck in *; dsr; exact CK).
    assert (Ct : dcfg t) by (unfold t; apply DeflInvStep.dcfg_set_strm; exact C0).
    assert (It : dinvR 3 0 true t)
      by (unfold t; rewrite <- set_strm_zin; apply DeflInvStep.dinv_set_strm; [exact I0 | exact U]).
    assert (AG : rk_agree s t).
    { unfold s, t, rk_agree, ZdRdiDefU.r_hn, ZdRdiDefU.r_hs, ZdRdiDefU.r_zb, ZdRdiDefU.r_sg.
      destruct (ZdRdiDefU.r_hz ds); dsr; repeat split; reflexivity. }
    assert (CA : rk_cagree s t).
    { unfold s, t, rk_cagree, ZdRdiDefU.r_hn, ZdRdiDefU.r_hs, ZdRdiDefU.r_zb, ZdRdiDefU.r_sg.
      destruct (ZdRdiDefU.r_hz ds); dsr; repeat split; reflexivity. }
    assert (CTs : cty s).
    { pose proof (di_cty _ _ _ _ I0) as CT. unfold s.
      unfold zin, ZdRdiDefU.r_hn, ZdRdiDefU.r_hs, ZdRdiDefU.r_zb, ZdRdiDefU.r_sg in CT.
      destruct (ZdRdiDefU.r_hz ds); destruct CT; constructor; dsr in *; assumption. }
    assert (TLs : fbs_tree_lens s).
    { pose proof (cf_tl _ C0) as TL. unfold s.
      unfold fbs_tree_lens, ZdRdiDefU.r_hn, ZdRdiDefU.r_hs, ZdRdiDefU.r_zb, ZdRdiDefU.r_sg in *.
      destruct (ZdRdiDefU.r_hz ds); dsr in *; exact TL. }
    clearbody s t.
    split; [exact (rs_dinv_ag 0 true s t It Ct CKs AG CTs TLs) |].
    apply lm_dcfg. exact (rk_dcfg_ag s t Ct CKs AG CA).
Qed.

(** what the closing theorem reads of the reset state, as equations *)
Lemma rs_eqs : forall s, deflateStateCheck s = false ->
  let R := lm_init (fst (deflateResetKeep s)) in
  ds_gzhead R = ds_gzhead s /\ ds_wrap R = rk_wrap (ds_wrap s)
  /\ (ds_status R = INIT_STATE \/ ds_status R = GZIP_STATE) /\ ds_pending R = 0
  /\ ds_bi_valid R = 0 /\ ds_bi_buf R = 0 /\ ds_strstart R = 0 /\ ds_lookahead R = 0
  /\ ds_match_length R = MIN_MATCH - 1 /\ ds_prev_length R = MIN_MATCH - 1 /\ ds_match_available R = 0.
Proof.
  intros s CK.
  pose proof (rk_fields s CK) as (Ess & Ela & Eins & Ebs & Elv & Ehw & Ews & Eih & Ems & Epm & Eml & Epl & Ema & Emt
                                  & Est & Ehd & Epv & Ehs & Esn & Ese & Ebv & Ebb & Epd & Epo & Elb & Elf & Ewr & Esta).
  pose proof (rk_cfields s CK) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fgz & _).
  cbv zeta in *.
  set (r := fst (deflateResetKeep s)) in *. clearbody r.
  pose proof (lm_fields r) as (Lss & Lla & Lins & Lbs & Lml & Lpl & Lma & Lih & Lhd & Llv & Lst & Lws & Lpv & Lhs
                               & Lsn & Lse & Lbv & Lbb & Lpd & Lpo & Llb & Llf & Lwr & Lsta & Lhw & Lms & Lpm & Lmt
                               & Lgz & Lstrm & Lwsz).
  cbv zeta in *.
  set (R := lm_init r) in *. clearbody R.
  split; [rewrite Lgz, Fgz; reflexivity |].
  split; [rewrite Lwr, Ewr; reflexivity |].
  split; [rewrite Lsta, Esta; destruct (rk_wrap (ds_wrap s) =? 2); [right | left]; reflexivity |].
  split; [rewrite Lpd, Epd; reflexivity |].
  split; [rewrite Lbv, Ebv; reflexivity |].
  split; [rewrite Lbb, Ebb; reflexivity |].
  split; [exact Lss |]. split; [exact Lla |]. split; [exact Lml |]. split; [exact Lpl | exact Lma].
Qed.

(** dsk_rdi of a state from what the closing theorem reads of it (the state is a variable here) *)
Lemma rs_asm : forall (ds R : deflate_state) (zs : zstrm),
  (ds_gzhead ds <> 0 -> ds_wrap ds = 2 \/ ds_wrap ds = -2) ->
  dinvR 3 0 true R -> dcfg (set_gzhead R 0) ->
  ds_gzhead R = ds_gzhead ds -> ds_wrap R = rk_wrap (ds_wrap ds) ->
  ds_status R = INIT_STATE \/ ds_status R = GZIP_STATE -> ds_pending R = 0 ->
  ds_bi_valid R = 0 -> ds_bi_buf R = 0 -> ds_strstart R = 0 -> ds_lookahead R = 0 ->
  ds_match_length R = MIN_MATCH - 1 -> ds_prev_length R = MIN_MATCH - 1 -> ds_match_available R = 0 ->
  zs_adler zs = (if rk_wrap (ds_wrap ds) =? 2 then DeflateLz.crc32_init else DeflateLz.adler32_init) ->
  ZdRdiDefU.dsk_rdi R zs.
Proof.
  intros ds R zs W2 DIR CR GR WR SR PR BV BB SS LA ML PL MA EA.
  assert (DIg : DeflateInv.DI (set_gzhead R 0))
    by (split; [exact CR | apply DeflInvStep.dinv_zin, dinv_set_gzhead, DIR]).
  unfold ZdRdiDefU.dsk_rdi. rewrite GR, WR.
  assert (DI0 : ds_gzhead ds = 0 -> DeflateInv.DI R).
  { intros G0. rewrite <- (set_gzhead_same R), GR, G0. exact DIg. }
  split; [intros G0; exact (DeflInvCore.DI_dwf _ (DI0 G0)) |].
  split; [exact DI0 |].
  split.
  { intros G1.
    assert (RW2 : rk_wrap (ds_wrap ds) = 2) by (unfold rk_wrap; destruct (W2 G1) as [-> | ->]; reflexivity).
    rewrite RW2. split; [| split; [intros _; reflexivity | left; reflexivity]].
    unfold ZdRdiDefU.r_DIG. rewrite (hn_simple _ PR SR).
    split; [exact DIg |].
    rewrite BV, BB. split; [lia|]. split; [lia|].
    split; [intros H; unfold ZdRdiDefU.r_hdr4 in H; destruct SR as [E | E]; rewrite E in H; discriminate H
           | intros _; lia]. }
  split.
  { unfold DeflateDeqLz.HWI. rewrite SS, LA. pose proof (di_hw _ _ _ _ DIR) as HWR.
    split; [lia | intros _ X; unfold MIN_LOOKAHEAD, MAX_MATCH, MIN_MATCH in X; lia]. }
  split.
  { rewrite EA. unfold ZdRdiDefU.r_dadler2. destruct (rk_wrap (ds_wrap ds) =? 2) eqn:E2.
    - apply Z.eqb_eq in E2. rewrite E2. unfold DeflateLz.crc32_init. split; [lia | intros X; discriminate X].
    - unfold DeflateLz.adler32_init. split; [lia | intros _; exact AdlerModel.adler_canon_1]. }
  { unfold ZdRdiDefU.r_lz0s, ZdRdiDefU.r_slowlz. rewrite ML, PL, MA, LA. unfold MIN_MATCH.
    repeat split; try lia; intros; lia. }
Qed.

Theorem rdi_reset131 :
  forall (ds : deflate_state) (z : zstrm),
    ZdRdiStmtU.rdi_r4 ds -> ZdRdiDefU.dsk_rdi ds z ->
    let r := DeflateApi2.deflateReset_m ds (mkZCall [] 0 z) in ZdRdiDefU.dsk_rdi (fst r) (zr_strm (snd r)).
Proof.
  intros ds z R4 RD. cbv zeta.
  destruct R4 as (_ & (CK & _) & _).
  destruct RD as (DW & D0 & DG & HW & AD & LZ).
  pose proof (rk_u8a_call z) as U.
  assert (CKs : deflateStateCheck (set_strm ds (cstrm_of_call (mkZCall [] 0 z))) = false)
    by (unfold deflateStateCheck in *; dsr; exact CK).
  pose proof (reset_m_fst ds (mkZCall [] 0 z) CKs) as Efst.
  pose proof (reset_m_ret ds (mkZCall [] 0 z) CKs) as Eret.
  (* the invariant and the configuration of the reset state, at either gzhead *)
  assert (KEY : dinvR 3 0 true (lm_init (fst (deflateResetKeep (set_strm ds (cstrm_of_call (mkZCall [] 0 z))))))
                /\ dcfg (set_gzhead (lm_init (fst (deflateResetKeep (set_strm ds (cstrm_of_call (mkZCall [] 0 z)))))) 0)).
  { apply (rs_key ds (cstrm_of_call (mkZCall [] 0 z)) CK U).
    destruct (Z.eq_dec (ds_gzhead ds) 0) as [G0 | G1]; [left; exact (D0 G0) | right; exact (proj1 (DG G1))]. }
  destruct KEY as (DIR & CR).
  pose proof (rs_eqs _ CKs) as EQS. cbv zeta in EQS.
  destruct EQS as (GR & WR & SR & PR & BV & BB & SS & LA & ML & PL & MA).
  assert (EA : zs_adler (zr_strm (snd (DeflateApi2.deflateReset_m ds (mkZCall [] 0 z))))
               = (if rk_wrap (ds_wrap ds) =? 2 then DeflateLz.crc32_init else DeflateLz.adler32_init))
    by (rewrite Eret; exact (rk_adler ds z CK)).
  rewrite Efst.
  (* the reset state under one name; from here it is a variable, read through its equations only *)
  set (R := lm_init (fst (deflateResetKeep (set_strm ds (cstrm_of_call (mkZCall [] 0 z)))))) in *.
  assert (GR' : ds_gzhead R = ds_gzhead ds) by (rewrite GR; dsr; reflexivity).
  assert (WR' : ds_wrap R = rk_wrap (ds_wrap ds)) by (rewrite WR; dsr; reflexivity).
  clear GR WR Efst Eret CKs. clearbody R.
  exact (rs_asm ds R _ (fun G1 => proj2 (proj2 (DG G1))) DIR CR GR' WR' SR PR BV BB SS LA ML PL MA EA).
Qed.
