(** * W5V.U.Zgs_distG — U G copy of                  at every deflateInit2 geometry (                  ,                     mmap-port's porter rules + the U kit map; statement pins dropped).  NEW. *)

(* W5V (        rule; mmap-port 1.4 carry, r2): copy of                  md5                                  *)
(*                   (u5/gfix30):             's generator output          (ho-dist3-walkc) with ILI_of_stripG at G
   (forall WS HS, concluding ILIG WS HS), slow_distG's statement at the window (`sdist_ok WS X`, lookahead `<= 2 * WS`;
   the generator kept the base's 32768 / 65536), the geometry ranges posed, and WS HS LB on the 4 stage calls. *)
(* w5u-carry (       ): U/Zgs_dist.v, source md5                                 , mover md5                                  *)
                                                  
(* [comment removed for export] *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* reloc_lits: moved to the unpatched link (ubsan) *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_slow_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_tr_rod.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_fast_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_fw_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_fast_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_fw_modelG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_slow_frameG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zgs_dist1G.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zgs_dist2G.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_ifaceG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_kitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk FillWinModel LmatchModel
  RefDeflFast1 RefDeflFastM RefDeflFast6 RefDeflSlow2 RefDeflSlow3 RefDeflSlow6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees Require KReplay.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
(* kr_t_Zgs_dist: the encoded 1.3.1 proofs, dropped with them *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(*                   (u5/gfix30): the generator stated this over free WS / HS and concluded the 32768-mask ILI; at G it
   concludes ILIG WS HS (Z_slow_modelG), which slow_insG now takes, with HS's range from the geometry. *)
Lemma ILI_of_stripG : forall WS HS X, strip_inv X -> ds_hash_size X = HS -> ds_w_size X = WS -> 1 <= HS <= 65536 -> ILIG WS HS X.
Proof.
  intros WS HS X SS HSh WSh RH. unfold ILIG.
  pose proof (si_str X SS) as I0. pose proof (si_ih X SS) as I1. pose proof (si_hs X SS) as I2.
  pose proof (si_hm X SS) as I3. pose proof (si_wm X SS) as I4.
  refine (conj I0 (conj I1 (conj _ (conj _ (conj I2 (conj _ (conj _ RH))))))).
  - lia.
  - lia.
  - intros j Hj. apply (si_wb X SS j). lia.
  - intros j Hj. apply (si_hb X SS j). lia.
Qed.

Lemma s1_ssG : forall X, ds_strstart (sdist1 X) = ds_strstart X. Proof. reflexivity. Qed.
Lemma s1_laG : forall X, ds_lookahead (sdist1 X) = ds_lookahead X. Proof. reflexivity. Qed.
Lemma s1_plG : forall X, ds_prev_length (sdist1 X) = ds_prev_length X. Proof. reflexivity. Qed.
Lemma s1_seG : forall X, ds_sym_end (sdist1 X) = ds_sym_end X. Proof. reflexivity. Qed.
Lemma s1_snG : forall X, ds_sym_next (sdist1 X) = ds_sym_next X + 3. Proof. reflexivity. Qed.

Lemma sf_snG : forall s t n v, ds_sym_next (set_Freq s t n v) = ds_sym_next s.
Proof. intros. unfold set_Freq, set_tree_fc. destruct t; reflexivity. Qed.
Lemma sf_seG : forall s t n v, ds_sym_end (set_Freq s t n v) = ds_sym_end s.
Proof. intros. unfold set_Freq, set_tree_fc. destruct t; reflexivity. Qed.
Lemma sb_snG : forall s i v, ds_sym_next (sym_buf_set s i v) = ds_sym_next s.
Proof. intros. unfold sym_buf_set. reflexivity. Qed.
Lemma sb_seG : forall s i v, ds_sym_end (sym_buf_set s i v) = ds_sym_end s.
Proof. intros. unfold sym_buf_set. reflexivity. Qed.
Lemma ss_snG : forall s v, ds_sym_next (set_sym_next s v) = v.
Proof. intros. reflexivity. Qed.
Lemma ss_seG : forall s v, ds_sym_end (set_sym_next s v) = ds_sym_end s.
Proof. intros. reflexivity. Qed.

Lemma set_strstart_mlG : forall s a b, set_strstart (set_match_length s b) a = set_match_length (set_strstart s a) b.
Proof. reflexivity. Qed.
Lemma dl_eqG : forall X, ds_lookahead X + 1 - ds_prev_length X = ds_lookahead X - (ds_prev_length X - 1).
Proof. intros. lia. Qed.

Lemma d2_ssG : forall S dc, ds_strstart (dist2_st (sdist2 S dc)) = ds_strstart S. Proof. reflexivity. Qed.

Lemma s2_laG : forall S dc, ds_lookahead (sdist2 S dc) = ds_lookahead S. Proof. reflexivity. Qed.
Lemma s2_plG : forall S dc, ds_prev_length (sdist2 S dc) = ds_prev_length S. Proof. reflexivity. Qed.

Lemma tally_sndG : forall X, snd (tr_tally_dist X (wrap32 (ds_strstart X - 1 - ds_prev_match X)) (ds_prev_length X - 3)) = Z.eqb (ds_sym_next X + 3) (ds_sym_end X).
Proof.
  intros X. unfold tr_tally_dist. cbn zeta. cbn [snd].
  repeat (rewrite sf_snG || rewrite sf_seG || rewrite sb_snG || rewrite sb_seG || rewrite ss_snG || rewrite ss_seG).
  f_equal. lia.
Qed.

Lemma swap_pb_snG : forall s v n, set_pending_buf (set_sym_next s n) v = set_sym_next (set_pending_buf s v) n.
Proof. intros s v n. destruct s; reflexivity. Qed.

Ltac mleaf2G := first [ reflexivity | lia | progress f_equal; mleaf2G | match goal with |- ?G => fail 0 "LEAF" G end ].
Ltac mpeel2G :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [mpeel2G | mleaf2G]
  | |- @eq deflate_state (set_pending_buf (set_sym_next _ _) _) (set_sym_next _ _) =>
      etransitivity; [apply swap_pb_snG|]; mpeel2G
  | |- @eq deflate_state (set_sym_next (set_pending_buf _ _) _) (set_pending_buf _ _) =>
      etransitivity; [symmetry; apply swap_pb_snG|]; mpeel2G
  | |- @eq deflate_state ?a ?b => fail 0 "SUB" a "VS" b
  end.

Lemma E1G : forall X, wrap16 (wrap16 (wrap32 (ds_strstart X - 1 - ds_prev_match X)) - 1) = sdist_D X.
Proof.
  intros X. unfold sdist_D. rewrite !wrap16_mod, wrap32_mod.
  assert (M : (ds_strstart X - 1 - ds_prev_match X) mod 2^32 mod 2^16 = (ds_strstart X - 1 - ds_prev_match X) mod 2^16).
  { apply Z.mod_mod_divide. exists (2^16). reflexivity. }
  rewrite M, Zminus_mod_idemp_l. f_equal. lia.
Qed.

Lemma tally_fstG : forall X, fst (tr_tally_dist X (wrap32 (ds_strstart X - 1 - ds_prev_match X)) (ds_prev_length X - 3)) = sdist2 (sdist1 X) (d_code (sdist_D X)).
Proof.
  intros X. unfold tr_tally_dist, sdist2, sdist1, sdist, sdist_D, sym_buf_set, set_Freq, set_tree_fc, tree_fc.
  cbn zeta. cbn [fst]. dsred.
  rewrite E1G.
  unfold LITERALS.
  repeat rewrite <- swap_pb_snG.
  repeat (first [reflexivity | lia | f_equal]).
  all: match goal with |- ?G => fail 0 "REM" G end.
Qed.

Lemma st_sdist_eqG : forall X, 3 <= ds_prev_length X -> ds_prev_length X - 1 <= ds_lookahead X -> 0 <= ds_lookahead X < 2^31 -> 0 <= ds_strstart X + ds_lookahead X - 3 < 2^32 ->
  st_sdist X = (exit_st (deflate_slow_insert (Z.to_nat (ds_prev_length X - 2)) (dist2_st (sdist2 (sdist1 X) (d_code (sdist_D X)))) (ds_strstart X + ds_lookahead X - 3)), Z.eqb (ds_sym_next X + 3) (ds_sym_end X)).
Proof.
  intros X H0 H1 H2 H3.
  unfold st_sdist. cbn zeta.
  rewrite (surjective_pairing (tr_tally_dist X (wrap32 (ds_strstart X - 1 - ds_prev_match X)) (ds_prev_length X - 3))).
  rewrite tally_fstG, tally_sndG. cbn iota beta.
  assert (W1 : wrap32 (ds_lookahead (sdist2 (sdist1 X) (d_code (sdist_D X))) - (ds_prev_length (sdist2 (sdist1 X) (d_code (sdist_D X))) - 1)) = ds_lookahead X - (ds_prev_length X - 1)) by (rewrite s2_laG, s2_plG; apply wrap32_id; split; lia).
  assert (W2 : wrap32 (ds_strstart X + ds_lookahead X - 3) = ds_strstart X + ds_lookahead X - 3) by (apply wrap32_id; split; lia).
  rewrite W1, W2.
  unfold dist2_st, exit_st.
  rewrite s2_laG, s2_plG, s1_laG, s1_plG. rewrite dl_eqG. rewrite set_strstart_mlG. reflexivity.
Qed.

Section DIST.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.
Hypothesis HFL : 0 <= flush <= 5.

Lemma slow_distG : forall (Q : machine_state -> Prop) (X : deflate_state)
    (y1 y5 y6 y7 y11 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m : mem),
  SINVG L WS HS LB flush rest0 lo r fj me X m ->
  strip_inv X -> dist_cond X = true -> sdist_ok WS X -> 1 <= ds_lookahead X <= 2 * WS -> ds_w_size X = WS -> ds_hash_size X = HS -> ds_lit_bufsize X = LB -> (snd (st_sdist X) = false -> SKG L WS HS LB flush rest0 lo r fj F fc me Q Z_SLOW_HEAD (fst (st_sdist X))) ->
  (snd (st_sdist X) = true -> KAG L WS HS LB flush rest0 lo r fj F fc me Q (fst (st_sdist X))) ->
  evt usegs Q (MS (slowR L flush r y1 y5 y6 y7 (wz (ds_match_length X)) y11 (wz (ds_prev_length X)) y13 y14 y15 y16 y17 y28 y29 y30 y31) F (wz (symaddr (Symbols.Ubsan.s_deflate_slow + 0x23c)%Z)) fc None m (seg_rom usegs)).
Proof using HFL CTX inp.
  intros Q X y1 y5 y6 y7 y11 y13 y14 y15 y16 y17 y28 y29 y30 y31 m SI SS DC SO LA WSh HSh LBh K0 K1.
  (*        gfix30: the geometry's ranges (WS <= 32768, 1 <= HS <= 65536) for the G bounds below *)
  pose proof SI as (DRg & _). pose proof (geoG_ranges _ (stg_geo _ _ _ _ (proj2 DRg))) as (Rgw0 & Rgh0 & Rgl0).
  assert (SLW : ds_strstart X + ds_lookahead X <= 2 * WS) by (pose proof (si_sl X SS); lia).
  assert (PL3 : 3 <= ds_prev_length X) by (unfold dist_cond in DC; apply Bool.andb_true_iff in DC; destruct DC as [D1 _]; apply Z.leb_le in D1; lia).
  assert (PLM : ds_prev_length X <= 258) by (pose proof (si_pl X SS); lia).
  assert (SL : ds_strstart X + ds_lookahead X <= 65536) by (pose proof (si_sl X SS); lia).
  assert (SST : 0 <= ds_strstart X) by exact (si_str X SS).
  pose proof (proj1 (si_sn X SS)) as SNB1. pose proof (proj2 (si_sn X SS)) as SNB2.
  pose proof (proj1 (si_se X SS)) as SEB1. pose proof (proj2 (si_se X SS)) as SEB2.
  pose proof (proj1 LA) as LA1. pose proof (proj2 LA) as LA2.
  unfold sdist_ok in SO. destruct SO as (SO1 & SO2 & SO3 & SO4 & SO5).
  assert (DD0 : 0 <= sdist_D X) by (unfold sdist_D; apply Z.mod_pos_bound; lia).
  assert (HILI : ILIG WS HS X) by exact (ILI_of_stripG WS HS X SS HSh WSh ltac:(lia)).
  assert (MI0 : 0 <= ds_strstart X + ds_lookahead X - 3) by lia.
  assert (MI2 : ds_strstart X + ds_lookahead X - 3 + 2 < 65536) by lia.
  assert (STE : st_sdist X = (exit_st (deflate_slow_insert (Z.to_nat (ds_prev_length X - 2)) (dist2_st (sdist2 (sdist1 X) (d_code (sdist_D X)))) (ds_strstart X + ds_lookahead X - 3)), Z.eqb (ds_sym_next X + 3) (ds_sym_end X))) by (apply st_sdist_eqG; [lia | lia | split; lia | split; lia]).
  rewrite STE in K0, K1. cbn [fst snd] in K0, K1.
  assert (KH0 : ds_sym_next (sdist1 X) <> ds_sym_end (sdist1 X) -> SKG L WS HS LB flush rest0 lo r fj F fc me Q Z_SLOW_HEAD (exit_st (deflate_slow_insert (Z.to_nat (ds_prev_length X - 2)) (dist2_st (sdist2 (sdist1 X) (d_code (sdist_D X)))) (ds_strstart X + ds_lookahead X - 3)))).
  { intros NE. apply K0. exact (proj2 (Z.eqb_neq _ _) NE). }
  assert (KA0 : ds_sym_next (sdist1 X) = ds_sym_end (sdist1 X) -> KAG L WS HS LB flush rest0 lo r fj F fc me Q (exit_st (deflate_slow_insert (Z.to_nat (ds_prev_length X - 2)) (dist2_st (sdist2 (sdist1 X) (d_code (sdist_D X)))) (ds_strstart X + ds_lookahead X - 3)))).
  { intros EQ. apply K1. exact (proj2 (Z.eqb_eq _ _) EQ). }
  assert (KI : KINSG L WS HS LB flush rest0 lo r fj F fc me Q (dist2_st (sdist2 (sdist1 X) (d_code (sdist_D X)))) (ds_strstart (sdist1 X) + ds_lookahead (sdist1 X) - 3) (wz (ds_sym_next (sdist1 X))) (wz (ds_sym_end (sdist1 X)))).
  { apply (slow_insG L WS HS LB flush inp rest0 lo r fj F fc me CTX HFL (Z.to_nat (ds_prev_length X - 2)) Q (dist2_st (sdist2 (sdist1 X) (d_code (sdist_D X)))) (ds_strstart (sdist1 X) + ds_lookahead (sdist1 X) - 3) (wz (ds_sym_next (sdist1 X))) (wz (ds_sym_end (sdist1 X)))).
    - exact HILI.
    - pose proof (Z2Nat.id (ds_prev_length X - 2) ltac:(lia)). cbn. lia.
    - pose proof (Z2Nat.id (ds_prev_length X - 2) ltac:(lia)). lia.
    - pose proof (Z2Nat.id (ds_prev_length X - 2) ltac:(lia)). lia.
    - pose proof (Z2Nat.id (ds_prev_length X - 2) ltac:(lia)). rewrite d2_ssG, s1_ssG. lia.
    - rewrite s1_ssG, s1_laG. lia.
    - rewrite s1_ssG, s1_laG. lia.
    - intros w1 w5 w6 w7 w13 w14 w15 w16 w17 w28 w29 w30 w31 m2 SI2.
      apply (slow_dexitG L WS HS LB flush inp rest0 lo r fj F fc me CTX Q (deflate_slow_insert (Z.to_nat (ds_prev_length X - 2)) (dist2_st (sdist2 (sdist1 X) (d_code (sdist_D X)))) (ds_strstart X + ds_lookahead X - 3)) (ds_sym_next (sdist1 X)) (ds_sym_end (sdist1 X)) w1 w5 w6 w7 w13 w14 w15 w16 w17 w28 w29 w30 w31 m2 SI2).
      + rewrite s1_snG. split; lia.
      + rewrite s1_seG. split; lia.
      + exact KH0.
      + exact KA0. }
  assert (KT : KT1G L WS HS LB flush rest0 lo r fj F fc me Q X).
  { unfold KT1G. intros z1 z5 z6 z7 z15 z16 z17 z28 z29 z30 z31 m' SI1.
    apply (slow_tdist2G L WS HS LB flush inp rest0 lo r fj F fc me CTX Q (sdist1 X) (sdist_D X) z1 z5 z6 z7 z15 z16 z17 z28 z29 z30 z31 m' SI1).
    - split; [exact DD0 | exact SO3].
    - repeat split; rewrite ?s1_ssG; lia.
    - repeat split; rewrite ?s1_laG; lia.
    - repeat split; rewrite ?s1_plG; lia.
    - rewrite ?s1_plG; rewrite ?s1_laG; lia.
    - repeat split; rewrite ?s1_ssG; rewrite ?s1_laG; lia.
    - repeat split; rewrite ?s1_snG; lia.
    - repeat split; rewrite ?s1_seG; lia.
    - intros i Hi. exact (si_dfc X SS i Hi).
    - exact KI. }
  apply (slow_tdist1G L WS HS LB flush inp rest0 lo r fj F fc me CTX Q X y1 y5 y6 y7 y11 y13 y14 y15 y16 y17 y28 y29 y30 y31 m SI SS PL3 LA WSh LBh KT).
Qed.
End DIST.
