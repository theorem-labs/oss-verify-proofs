(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import FillWinMem.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import TrSmallModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import AdlerModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZChkAdl.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Trees.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflFastM.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflFast1.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflFast6.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflStored1.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflStored2.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflStored3.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflStored4.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflStored5.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflStored6.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.UnpW.Z Require Import RefDeflStored7.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RefDeflSafeS () := KReplay.lz_vm "#$3|I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00I:!t[q4UnpW1Z>RefDeflStored76so_inv00C56Stdlib6ZArith6BinInt1Z2leC!v6~ate9ds_w_sizeK!v0?2!sD=8positive!sKI3!w@,4Init5Logic3and00!tQ@1!v$~tate:cs_next_in!t8~tate7ds_strmC!y|~!y|-vi_str!uJ~tate;!uJ%start!{5<3mul!uk~!uk-5vi_bs!uj~tate>ds_block_!um%!x=~!x=1wsz!|T82eq00!uk~!uk'windo!#3<$!uk~!uk2ins!#5b~!#5b%inse!x9~!x94mat!#5-~ate:ds_matches!#9^=!}k>pow!#8#F1!~8~!~82ni!t:~!t:-8!z5$len!v;=add!#6X~ate;cs_avail!#:7w6ZIface7arr_le!#;@~tate8cs_input!yB~!yB2ai!x'<8eqb_spec!#6K19Datatypes7reflect!#C%=3eqb!sf<4bool00C!sF<negb!w:~tate?set!#:E/!u@<le!tZ~!tZ$:set!#6a&!t8~ate<set!#?w+!uL~!uL'!#;Z$!~j~!~j$set!#7s'!~j~r_upd!#<\~!#<\%!vS{!u@&9arr_slice!{[=sub!{x>tb!tk|8arr_bli!z\v:!w-&Blk3MIN!u9|6wrap32!#@O~!#@O%pending!t8~!#FZ&!t8&_ou!#3=~!#MI&bi_vali!|z~!|z+bi_buf!v`~!v`'lit_bufsiz!#Wc~tateC!wv-buf_!tA~!tA'<!#Bl'!y7~!y7&<cs_tota!t:$!#?J<list!#O]~!};%cs_out_rev!#3U{3arr!#a=~ate5cstrm!#\X-!#\s21K!#S`:!s@3!#Cm21C!s{8no!#BQ<8le!#EXA8BoolSpec00!#GZy<!#GZ&afeSAslice!#Hr$_byt!#PB=>pow_pos_nonneg!#W774True!#Gc=:pow!sf&K!{FA2I4!sj&9micromega:ZM!s1';!t#%!v4$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!sr76VarMap1t03!sD@!w67!sD,!w$75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!#5R<uni!t\?4ki!~1%!t|D4K!t|L!su77EnvRing5PExpr!ylF3Op203K!uOA!xO=6option!t78!uQ37!t[I!uMF!vgG5!smE4!x]<8B!sm&!sH6!{l-CZ!sT$Checker_sound!sXA=!sX0!sR6!{B&4f!z,5!#4y$5False!z&8!{~,!v?G3!v?E3!to+5Lists4List2I!#[E~rr_ge!#Fp~t!#]a%!#@_$!#pr~!#pr'wrap!t5~t!#]g%adle!#pm~tate=ds_high_waterK!#z=~!#z=31!#3FC!#;@%5!sOK7!{iE5!#4cH!#3tE7!#yL=N02!#B4~!#B4&=!#YH%!#B0%!t@~!t@'B!#CN$!#q_%!#CO@8lt!#E[$!#ek~!#ek'1<!#XF&!#\Rx!#5$%4parr!uG~!uG,5:ins_add_eq!{gK4!zu>3Pol!#>8-!$%A53!uO~!uO-7!uO&!#LF78eq_ind_r!#M+A2!tz~!tz,67st_wupd!|k~!|k+9bits_same".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Record st_entry (s : deflate_state) : Prop := {
  se_inv : so_inv s;
  se_pend : ds_pending s = 0;
  se_pout : ds_pending_out s = 0;
  se_bibuf : 0 <= ds_bi_buf s < 2 ^ 16;
  se_pbs : ds_pending_buf_size s = ds_lit_bufsize s * 4;
  se_ao : 0 <= cs_avail_out (ds_strm s) < 2 ^ 32 }.

(* [comment removed for export] *)
Definition TI (s : deflate_state) : Prop := st_entry s.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma arr_upd_bytes : forall (w : arr) ofs (l : list Z) (N : Z),
  (forall j, 0 <= j < N -> 0 <= arr_get w j < 256) ->
  (forall b, In b l -> 0 <= b < 256) ->
  forall j, 0 <= j < N -> 0 <= arr_get (arr_upd w ofs l) j < 256.
Proof.
  intros w ofs l N Hw Hl j Hj. rewrite (arr_get_upd l w ofs j 0).
  destruct (_ && _) eqn:E; [| apply Hw; exact Hj].
  apply Bool.andb_true_iff in E. destruct E as [E _]. apply Bool.andb_true_iff in E. destruct E as [E1 E2].
  apply Z.leb_le in E1. apply Z.ltb_lt in E2.
  apply Hl. apply nth_In. unfold zlength in E2. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma sb_hdr_eq' : forall s, 0 <= ds_bi_valid s <= 16 -> tsb_hP s + 4 = ds_pending s + sb_hdr s.
Proof.
  intros s H. unfold tsb_hP, sb_hdr. rewrite Z.shiftr_div_pow2 by lia.
  destruct (Z.leb_spec (ds_bi_valid s) 5); [| destruct (Z.leb_spec (ds_bi_valid s) 13)];
    (Z.to_euclidean_division_equations; lia).
Qed.

(* [comment removed for export] *)
Lemma tsb_none_facts : forall s last, 0 <= ds_bi_valid s <= 16 -> 0 <= ds_bi_buf s < 2 ^ 16 ->
  let s1 := tr_stored_block s None 0 last in
  ds_pending s1 = ds_pending s + sb_hdr s /\ ds_bi_valid s1 = 0 /\ ds_bi_buf s1 = 0
  /\ ds_pending_out s1 = ds_pending_out s /\ ds_strm s1 = ds_strm s /\ ds_window s1 = ds_window s
  /\ ds_lit_bufsize s1 = ds_lit_bufsize s /\ ds_pending_buf_size s1 = ds_pending_buf_size s
  /\ ds_w_size s1 = ds_w_size s /\ ds_strstart s1 = ds_strstart s /\ ds_block_start s1 = ds_block_start s
  /\ ds_insert s1 = ds_insert s /\ ds_matches s1 = ds_matches s /\ ds_high_water s1 = ds_high_water s
  /\ ds_window_size s1 = ds_window_size s /\ ds_wrap s1 = ds_wrap s /\ ds_hash_size s1 = ds_hash_size s.
Proof.
  intros s last Hbv Hbb s1. subst s1. rewrite (tr_stored_block_eq s None 0 last Hbv Hbb).
  pose proof (sb_hdr_eq' s Hbv) as E.
  unfold tsb_tail, upd4. cbn [negb Z.eqb]. dsred. repeat split; try reflexivity. lia.
Qed.

(* [comment removed for export] *)
Lemma sb_patch_facts : forall s len,
  let s1 := sb_patch s len in
  ds_pending s1 = ds_pending s /\ ds_bi_valid s1 = ds_bi_valid s /\ ds_bi_buf s1 = ds_bi_buf s
  /\ ds_pending_out s1 = ds_pending_out s /\ ds_strm s1 = ds_strm s /\ ds_window s1 = ds_window s
  /\ ds_lit_bufsize s1 = ds_lit_bufsize s /\ ds_pending_buf_size s1 = ds_pending_buf_size s
  /\ ds_w_size s1 = ds_w_size s /\ ds_strstart s1 = ds_strstart s /\ ds_block_start s1 = ds_block_start s
  /\ ds_insert s1 = ds_insert s /\ ds_matches s1 = ds_matches s /\ ds_high_water s1 = ds_high_water s
  /\ ds_window_size s1 = ds_window_size s /\ ds_wrap s1 = ds_wrap s /\ ds_hash_size s1 = ds_hash_size s.
Proof. intros s len s1. subst s1. unfold sb_patch. dsred. repeat split; reflexivity. Qed.

(* [comment removed for export] *)
Lemma tr_flush_bits_0 : forall s, ds_bi_valid s = 0 -> tr_flush_bits s = s.
Proof.
  intros s H. unfold tr_flush_bits, bi_flush. rewrite H. reflexivity.
Qed.

Lemma fp_len_all : forall s, 0 <= ds_pending s <= cs_avail_out (ds_strm s) -> ds_pending s < 2 ^ 32 -> fp_len s = ds_pending s.
Proof.
  intros s H H2. unfold fp_len. rewrite wrap32_mod, Z.mod_small by lia.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm s)) (ds_pending s)); lia.
Qed.

(* [comment removed for export] *)
Lemma fp_tail_facts : forall s len, len = ds_pending s ->
  let s1 := fp_tail s len in
  ds_pending s1 = 0 /\ ds_pending_out s1 = 0 /\ ds_bi_valid s1 = ds_bi_valid s /\ ds_bi_buf s1 = ds_bi_buf s
  /\ cs_avail_out (ds_strm s1) = cs_avail_out (ds_strm s) - len
  /\ cs_avail_in (ds_strm s1) = cs_avail_in (ds_strm s) /\ cs_next_in (ds_strm s1) = cs_next_in (ds_strm s)
  /\ cs_input (ds_strm s1) = cs_input (ds_strm s) /\ cs_total_in (ds_strm s1) = cs_total_in (ds_strm s)
  /\ cs_total_out (ds_strm s1) = wrap64 (cs_total_out (ds_strm s) + len) /\ cs_adler (ds_strm s1) = cs_adler (ds_strm s)
  /\ Z.of_nat (length (cs_out_rev (ds_strm s1))) = Z.of_nat (length (cs_out_rev (ds_strm s))) + Z.max 0 len
  /\ ds_window s1 = ds_window s
  /\ ds_lit_bufsize s1 = ds_lit_bufsize s /\ ds_pending_buf_size s1 = ds_pending_buf_size s
  /\ ds_w_size s1 = ds_w_size s /\ ds_strstart s1 = ds_strstart s /\ ds_block_start s1 = ds_block_start s
  /\ ds_insert s1 = ds_insert s /\ ds_matches s1 = ds_matches s /\ ds_high_water s1 = ds_high_water s
  /\ ds_window_size s1 = ds_window_size s /\ ds_wrap s1 = ds_wrap s /\ ds_hash_size s1 = ds_hash_size s.
Proof.
  intros s len Hl s1. subst s1. unfold fp_tail. rewrite <- Hl, Z.sub_diag. cbn [Z.eqb]. unfold cs_emit. dsred.
  repeat split; try reflexivity; try lia.
  rewrite List.rev_append_rev, List.length_app, List.length_rev. unfold arr_slice. rewrite arr_slice_nat_length. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition lz_same (a b : deflate_state) : Prop :=
  ds_window b = ds_window a /\ ds_lit_bufsize b = ds_lit_bufsize a /\ ds_pending_buf_size b = ds_pending_buf_size a
  /\ ds_w_size b = ds_w_size a /\ ds_strstart b = ds_strstart a /\ ds_block_start b = ds_block_start a
  /\ ds_insert b = ds_insert a /\ ds_matches b = ds_matches a /\ ds_high_water b = ds_high_water a
  /\ ds_window_size b = ds_window_size a /\ ds_wrap b = ds_wrap a /\ ds_hash_size b = ds_hash_size a.

Definition in_same (a b : cstrm) : Prop :=
  cs_avail_in b = cs_avail_in a /\ cs_next_in b = cs_next_in a /\ cs_input b = cs_input a
  /\ cs_total_in b = cs_total_in a /\ cs_adler b = cs_adler a.

Lemma in_same_refl : forall a, in_same a a.
Proof. intros a. repeat split; reflexivity. Qed.

Lemma lz_same_trans : forall a b c, lz_same a b -> lz_same b c -> lz_same a c.
Proof.
  intros a b c (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12) (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12).
  unfold lz_same. rewrite B1, B2, B3, B4, B5, B6, B7, B8, B9, B10, B11, B12. repeat split; assumption.
Qed.

Lemma so_inv_transport : forall a b, so_inv a -> lz_same a b -> in_same (ds_strm a) (ds_strm b) ->
  0 <= cs_total_out (ds_strm b) < 2 ^ 64 -> 0 <= ds_bi_valid b <= 16 -> so_inv b.
Proof.
  intros a b HV (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12) (B1 & B2 & B3 & B4 & B5) Hto Hbv.
  destruct HV. constructor; rewrite ?A1, ?A2, ?A3, ?A4, ?A5, ?A6, ?A7, ?A8, ?A9, ?A10, ?A11, ?A12, ?B1, ?B2, ?B3, ?B4, ?B5; try assumption.
Qed.

Lemma tsb_none_same : forall s last, 0 <= ds_bi_valid s <= 16 -> 0 <= ds_bi_buf s < 2 ^ 16 ->
  lz_same s (tr_stored_block s None 0 last) /\ ds_strm (tr_stored_block s None 0 last) = ds_strm s.
Proof.
  intros s last Hbv Hbb. pose proof (tsb_none_facts s last Hbv Hbb) as F. cbv zeta in F.
  destruct F as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17).
  split; [| exact F5]. unfold lz_same. repeat split; assumption.
Qed.

Lemma sb_patch_same : forall s len, lz_same s (sb_patch s len) /\ ds_strm (sb_patch s len) = ds_strm s.
Proof. intros s len. unfold lz_same, sb_patch. dsred. repeat split; reflexivity. Qed.

Lemma fp_tail_same : forall s len, lz_same s (fp_tail s len) /\ in_same (ds_strm s) (ds_strm (fp_tail s len)).
Proof. intros s len. unfold lz_same, in_same, fp_tail. destruct (_ =? 0); dsred; repeat split; reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma st_emit1_eq' : forall s flush,
  st_emit1 s flush
  = (let X3 := tr_flush_bits (sb_patch (tr_stored_block s None 0 (sb_lastv s flush)) (sb_len s)) in
     if fp_len X3 =? 0 then X3 else fp_tail X3 (fp_len X3)).
Proof. intros. unfold st_emit1. rewrite flush_pending_eq. reflexivity. Qed.

Lemma emit1_facts : forall s flush, TI s -> sb_hdr s <= cs_avail_out (ds_strm s) ->
  let s4 := st_emit1 s flush in
  lz_same s s4 /\ in_same (ds_strm s) (ds_strm s4)
  /\ ds_pending s4 = 0 /\ ds_pending_out s4 = 0 /\ ds_bi_valid s4 = 0 /\ ds_bi_buf s4 = 0
  /\ cs_avail_out (ds_strm s4) = cs_avail_out (ds_strm s) - sb_hdr s
  /\ 0 <= cs_total_out (ds_strm s4) < 2 ^ 64
  /\ Z.of_nat (length (cs_out_rev (ds_strm s4))) = Z.of_nat (length (cs_out_rev (ds_strm s))) + sb_hdr s
  /\ 5 <= sb_hdr s <= 7.
Proof.
  intros s flush [HV Hp Hpo Hbb Hpbs Hao] Hh s4. subst s4. rewrite st_emit1_eq'. cbv zeta.
  pose proof (vi_bv _ HV) as Hbv. pose proof (sb_hdr_eq s Hbv) as [Eh Hhr]. rewrite <- Eh in Hhr.
  pose proof (tsb_none_facts s (sb_lastv s flush) Hbv Hbb) as F. cbv zeta in F.
  destruct F as (F1 & F2 & F3 & F4 & F5 & _).
  pose proof (tsb_none_same s (sb_lastv s flush) Hbv Hbb) as [S1 _].
  revert F1 F2 F3 F4 F5 S1. generalize (tr_stored_block s None 0 (sb_lastv s flush)). intros X1 F1 F2 F3 F4 F5 S1.
  pose proof (sb_patch_facts X1 (sb_len s)) as G. cbv zeta in G. destruct G as (G1 & G2 & G3 & G4 & G5 & _).
  pose proof (sb_patch_same X1 (sb_len s)) as [S2 _].
  revert G1 G2 G3 G4 G5 S2. generalize (sb_patch X1 (sb_len s)). intros X2 G1 G2 G3 G4 G5 S2.
  rewrite (tr_flush_bits_0 X2) by (rewrite G2; exact F2).
  assert (EP : ds_pending X2 = sb_hdr s) by (rewrite G1, F1, Hp; lia).
  rewrite (fp_len_all X2) by (rewrite ?EP, ?G5, ?F5; lia).
  replace (ds_pending X2 =? 0) with false by (symmetry; apply Z.eqb_neq; rewrite EP; lia).
  pose proof (fp_tail_facts X2 (ds_pending X2) eq_refl) as K. cbv zeta in K.
  destruct K as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11 & K12 & _).
  pose proof (fp_tail_same X2 (ds_pending X2)) as [S3 S3'].
  split; [exact (lz_same_trans _ _ _ (lz_same_trans _ _ _ S1 S2) S3)|].
  split; [rewrite <- F5, <- G5; exact S3'|].
  split; [exact K1|]. split; [exact K2|]. split; [rewrite K3, G2; exact F2|]. split; [rewrite K4, G3; exact F3|].
  split; [rewrite K5, G5, F5, EP; reflexivity|].
  split; [rewrite K10; apply wrap64_range|].
  split; [rewrite K12, G5, F5, EP; lia | exact Hhr].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma lcopy_facts : forall s len, 0 <= len ->
  let s5 := st_lcopy s len in
  in_same (ds_strm s) (ds_strm s5)
  /\ ds_pending s5 = ds_pending s /\ ds_pending_out s5 = ds_pending_out s /\ ds_bi_valid s5 = ds_bi_valid s /\ ds_bi_buf s5 = ds_bi_buf s
  /\ cs_avail_out (ds_strm s5) = cs_avail_out (ds_strm s) - len
  /\ 0 <= cs_total_out (ds_strm s5) < 2 ^ 64
  /\ Z.of_nat (length (cs_out_rev (ds_strm s5))) = Z.of_nat (length (cs_out_rev (ds_strm s))) + len
  /\ ds_block_start s5 = ds_block_start s + len
  /\ ds_window s5 = ds_window s /\ ds_lit_bufsize s5 = ds_lit_bufsize s /\ ds_pending_buf_size s5 = ds_pending_buf_size s
  /\ ds_w_size s5 = ds_w_size s /\ ds_strstart s5 = ds_strstart s
  /\ ds_insert s5 = ds_insert s /\ ds_matches s5 = ds_matches s /\ ds_high_water s5 = ds_high_water s
  /\ ds_window_size s5 = ds_window_size s /\ ds_wrap s5 = ds_wrap s /\ ds_hash_size s5 = ds_hash_size s.
Proof.
  intros s len Hlen s5. subst s5. unfold st_lcopy, in_same, cs_emit. dsred.
  repeat split; try reflexivity; try lia; try apply wrap64_range.
  rewrite List.rev_append_rev, List.length_app, List.length_rev. unfold arr_slice. rewrite arr_slice_nat_length. lia.
Qed.

Lemma lcopy_so_inv : forall s len, so_inv s -> 0 <= len -> ds_block_start s + len <= ds_strstart s -> so_inv (st_lcopy s len).
Proof.
  intros s len HV Hlen Hbs. destruct HV. unfold st_lcopy, cs_emit. constructor; dsred; try assumption; try lia.
  apply wrap64_range.
Qed.

Lemma rdo_facts : forall s n, 0 < n <= cs_avail_in (ds_strm s) ->
  let s6 := st_rdo s n in
  lz_same s s6
  /\ ds_pending s6 = ds_pending s /\ ds_pending_out s6 = ds_pending_out s /\ ds_bi_valid s6 = ds_bi_valid s /\ ds_bi_buf s6 = ds_bi_buf s
  /\ cs_avail_out (ds_strm s6) = cs_avail_out (ds_strm s) - n
  /\ cs_avail_in (ds_strm s6) = cs_avail_in (ds_strm s) - n /\ cs_next_in (ds_strm s6) = cs_next_in (ds_strm s) + n
  /\ cs_input (ds_strm s6) = cs_input (ds_strm s)
  /\ 0 <= cs_total_in (ds_strm s6) < 2 ^ 64 /\ 0 <= cs_total_out (ds_strm s6) < 2 ^ 64
  /\ Z.of_nat (length (cs_out_rev (ds_strm s6))) = Z.of_nat (length (cs_out_rev (ds_strm s))) + n
  /\ cs_adler (ds_strm s6) = (if ds_wrap s =? 1 then adler32_upd (cs_adler (ds_strm s)) (arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) n)
                             else if ds_wrap s =? 2 then crc32_upd (cs_adler (ds_strm s)) (arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) n)
                             else cs_adler (ds_strm s)).
Proof.
  intros s n Hn s6. subst s6. rewrite (st_rdo_eq s n Hn). unfold st_rbfin, rb_mid, lz_same, cs_emit. cbv zeta.
  destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]; dsred;
    (repeat split; try reflexivity; try lia; try apply wrap64_range;
     rewrite List.rev_append_rev, List.length_app, List.length_rev; unfold arr_slice; rewrite arr_slice_nat_length; lia).
Qed.

Lemma adler_range_upd : forall s n,
  so_inv s -> 0 < n <= cs_avail_in (ds_strm s) ->
  1 <= ds_wrap s ->
  0 <= (if ds_wrap s =? 1 then adler32_upd (cs_adler (ds_strm s)) (arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) n)
        else if ds_wrap s =? 2 then crc32_upd (cs_adler (ds_strm s)) (arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) n)
        else cs_adler (ds_strm s)) < 2 ^ 64.
Proof.
  intros s n HV Hn Hw. pose proof (vi_ib _ HV) as Vib. pose proof (vi_ni _ HV) as Vni. pose proof (vi_inlen _ HV) as Vinlen.
  assert (Hb : forall b, In b (arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) n) -> 0 <= b < 256).
  { intros b Hb. eapply arr_slice_In; [| exact Hb]. intros i Hi. apply Vib. lia. }
  destruct (Z.eqb_spec (ds_wrap s) 1); [apply adler32_upd_range; exact Hb|].
  destruct (Z.eqb_spec (ds_wrap s) 2); [pose proof (crc32_upd_range (cs_adler (ds_strm s)) _ Hb); lia|].
  apply (vi_ad _ HV). exact Hw.
Qed.

Lemma rdo_so_inv : forall s n, so_inv s -> 0 < n <= cs_avail_in (ds_strm s) -> so_inv (st_rdo s n).
Proof.
  intros s n HV Hn. pose proof (rdo_facts s n Hn) as F. cbv zeta in F.
  destruct F as (S1 & _ & _ & F3 & _ & _ & F6 & F7 & F8 & F9 & F10 & _ & F12).
  pose proof (adler_range_upd s n HV Hn) as Had. rewrite <- F12 in Had.
  destruct S1 as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12).
  pose proof HV as HV'. destruct HV.
  constructor; rewrite ?A1, ?A2, ?A3, ?A4, ?A5, ?A6, ?A7, ?A8, ?A9, ?A10, ?A11, ?A12, ?F3, ?F6, ?F7, ?F8; try assumption; try lia.
Qed.

Lemma st_rdo_0' : forall s, st_rdo s 0 = s.
Proof. reflexivity. Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma sb_left_eq : forall s, so_inv s -> ds_w_size s <= 32768 -> sb_left s = ds_strstart s - ds_block_start s.
Proof.
  intros s HV Hws. pose proof (vi_str _ HV). pose proof (vi_bs _ HV).
  unfold sb_left. rewrite wrap32_mod. apply Z.mod_small. lia.
Qed.

(* [comment removed for export] *)
Lemma copy_facts : forall s4 left len, so_inv s4 -> 0 <= left -> left = ds_strstart s4 - ds_block_start s4 -> 0 <= len ->
  let s5 := fst (st_copy s4 left len) in
  let n2 := snd (st_copy s4 left len) in
  so_inv s5 /\ in_same (ds_strm s4) (ds_strm s5)
  /\ ds_pending s5 = ds_pending s4 /\ ds_pending_out s5 = ds_pending_out s4 /\ ds_bi_valid s5 = ds_bi_valid s4 /\ ds_bi_buf s5 = ds_bi_buf s4
  /\ cs_avail_out (ds_strm s5) = cs_avail_out (ds_strm s4) - (len - n2)
  /\ Z.of_nat (length (cs_out_rev (ds_strm s5))) = Z.of_nat (length (cs_out_rev (ds_strm s4))) + (len - n2)
  /\ 0 <= n2 <= len /\ (left = 0 -> n2 = len) /\ (left <> 0 -> n2 = len - lc_len left len /\ (n2 <> 0 -> n2 = len - left))
  /\ ds_block_start s4 <= ds_block_start s5 <= ds_strstart s5
  /\ ds_window s5 = ds_window s4 /\ ds_lit_bufsize s5 = ds_lit_bufsize s4 /\ ds_pending_buf_size s5 = ds_pending_buf_size s4
  /\ ds_w_size s5 = ds_w_size s4 /\ ds_strstart s5 = ds_strstart s4
  /\ ds_insert s5 = ds_insert s4 /\ ds_matches s5 = ds_matches s4 /\ ds_high_water s5 = ds_high_water s4
  /\ ds_window_size s5 = ds_window_size s4 /\ ds_wrap s5 = ds_wrap s4 /\ ds_hash_size s5 = ds_hash_size s4.
Proof.
  intros s4 left len HV Hl0 Hleft Hlen s5 n2. subst s5 n2. unfold st_copy.
  pose proof (vi_bs _ HV) as Vbs.
  destruct (Z.eqb_spec left 0) as [Hz|Hnz]; cbn [negb fst snd].
  - split; [exact HV|]. split; [apply in_same_refl|]. repeat split; try reflexivity; try lia.
  - assert (Hlc : 0 <= lc_len left len <= len /\ lc_len left len <= left /\ (len - lc_len left len <> 0 -> lc_len left len = left)).
    { unfold lc_len. destruct (Z.ltb_spec len left); lia. }
    pose proof (lcopy_facts s4 (lc_len left len) ltac:(lia)) as F. cbv zeta in F.
    destruct F as (F0 & F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12 & F13 & F14 & F15 & F16 & F17 & F18 & F19).
    split; [apply lcopy_so_inv; [exact HV | lia | lia]|].
    split; [exact F0|].
    rewrite F1, F2, F3, F4, F5, F7, F8, F13. repeat split; try reflexivity; try assumption; try lia.
Qed.

(* [comment removed for export] *)
Lemma trip_facts : forall s flush, TI s -> ds_w_size s <= 32768 -> sb_hdr s <= cs_avail_out (ds_strm s) ->
  let s' := st_trip s flush in
  TI s' /\ lz_same s (set_block_start s' (ds_block_start s))
  /\ ds_block_start s <= ds_block_start s' <= ds_strstart s'
  /\ cs_input (ds_strm s') = cs_input (ds_strm s)
  /\ cs_avail_in (ds_strm s') + cs_next_in (ds_strm s') = cs_avail_in (ds_strm s) + cs_next_in (ds_strm s)
  /\ 0 <= cs_avail_in (ds_strm s') <= cs_avail_in (ds_strm s)
  /\ 0 <= cs_avail_out (ds_strm s') <= cs_avail_out (ds_strm s) - 5
  /\ Z.of_nat (length (cs_out_rev (ds_strm s'))) + cs_avail_out (ds_strm s')
     = Z.of_nat (length (cs_out_rev (ds_strm s))) + cs_avail_out (ds_strm s)
  /\ ds_bi_valid s' = 0.
Proof.
  intros s flush HT Hws Hh s'. pose proof HT as [HV Hp Hpo Hbb Hpbs Hao].
  pose proof (vi_ai _ HV) as Vai. pose proof (vi_bs _ HV) as Vbs. pose proof (vi_str _ HV) as Vstr.
  pose proof (sb_left_eq s HV Hws) as Eleft. pose proof (sb_left_range s) as Hleft.
  pose proof (sb_len_range s ltac:(lia) Hh) as (Hlen & Hlen2 & Hlen3).
  pose proof (sb_len1_eq s ltac:(lia)) as (_ & _ & Hlen1).
  pose proof (emit1_facts s flush HT Hh) as E. cbv zeta in E.
  destruct E as (S4 & I4 & P4 & PO4 & BV4 & BB4 & AO4 & TO4 & OL4 & Hhr).
  subst s'. unfold st_trip. cbv zeta.
  revert S4 I4 P4 PO4 BV4 BB4 AO4 TO4 OL4. generalize (st_emit1 s flush). intros s4 S4 I4 P4 PO4 BV4 BB4 AO4 TO4 OL4.
  pose proof S4 as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12).
  pose proof I4 as (B1 & B2 & B3 & B4 & B5).
  assert (HV4 : so_inv s4) by (apply (so_inv_transport s s4 HV S4 I4 TO4); rewrite BV4; lia).
  pose proof (copy_facts s4 (sb_left s) (sb_len s) HV4 ltac:(lia) ltac:(rewrite A5, A6; exact Eleft) ltac:(lia)) as C. cbv zeta in C.
  revert C. generalize (snd (st_copy s4 (sb_left s) (sb_len s))) as n2. generalize (fst (st_copy s4 (sb_left s) (sb_len s))) as s5.
  intros s5 n2 (HV5 & I5 & P5 & PO5 & BV5 & BB5 & AO5 & OL5 & Hn2 & Hz & Hnz & Hbs5 & C1 & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11).
  pose proof I5 as (D1 & D2 & D3 & D4 & D5).
  assert (Hn2ai : n2 <= cs_avail_in (ds_strm s5)).
  { rewrite D1, B1. destruct (Z.eq_dec (sb_left s) 0) as [Hl|Hl]; [rewrite (Hz Hl); lia|].
    destruct (Hnz Hl) as [E1 E2]. destruct (Z.eq_dec n2 0); [lia|]. pose proof (E2 ltac:(assumption)). lia. }
  destruct (Z.eq_dec n2 0) as [En|En].
  - rewrite En, st_rdo_0'.
    split. { constructor; [exact HV5 | rewrite P5; exact P4 | rewrite PO5; exact PO4 | rewrite BB5, BB4; lia | rewrite C3, C2, A2, A3; exact Hpbs | rewrite AO5, AO4; lia]. }
    split. { unfold lz_same. dsred. rewrite C1, C2, C3, C4, C5, C6, C7, C8, C9, C10, C11, A1, A2, A3, A4, A5, A7, A8, A9, A10, A11, A12. repeat split; reflexivity. }
    split; [lia|].
    split; [rewrite D3, B3; reflexivity|]. split; [rewrite D1, D2, B1, B2; reflexivity|]. split; [rewrite D1, B1; lia|].
    split; [rewrite AO5, AO4; lia|]. split; [rewrite OL5, AO5, OL4, AO4; lia | rewrite BV5; exact BV4].
  - pose proof (rdo_facts s5 n2 ltac:(lia)) as R. cbv zeta in R.
    destruct R as (S6 & P6 & PO6 & BV6 & BB6 & AO6 & AI6 & NI6 & IN6 & TI6 & TO6 & OL6 & AD6).
    pose proof (rdo_so_inv s5 n2 HV5 ltac:(lia)) as HV6.
    revert S6 P6 PO6 BV6 BB6 AO6 AI6 NI6 IN6 TI6 TO6 OL6 AD6 HV6. generalize (st_rdo s5 n2). intros s6 S6 P6 PO6 BV6 BB6 AO6 AI6 NI6 IN6 TI6 TO6 OL6 AD6 HV6.
    pose proof S6 as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12).
    split. { constructor; [exact HV6 | rewrite P6, P5; exact P4 | rewrite PO6, PO5; exact PO4 | rewrite BB6, BB5, BB4; lia | rewrite G3, G2, C3, C2, A2, A3; exact Hpbs | rewrite AO6, AO5, AO4; lia]. }
    split. { unfold lz_same. dsred. rewrite G1, G2, G3, G4, G5, G7, G8, G9, G10, G11, G12, C1, C2, C3, C4, C5, C6, C7, C8, C9, C10, C11, A1, A2, A3, A4, A5, A7, A8, A9, A10, A11, A12. repeat split; reflexivity. }
    split; [lia|].
    split; [rewrite IN6, D3, B3; reflexivity|]. split; [rewrite AI6, NI6, D1, D2, B1, B2; lia|]. split; [rewrite AI6, D1, B1; lia|].
    split; [rewrite AO6, AO5, AO4; lia|]. split; [rewrite OL6, AO6, OL5, AO5, OL4, AO4; lia | rewrite BV6, BV5; exact BV4].
Qed.

Lemma so_trip_ok_TI : forall s flush mb, TI s -> ds_w_size s <= 32768 -> so_trip_ok s flush mb.
Proof.
  intros s flush mb HT Hws. pose proof HT as [HV Hp Hpo Hbb Hpbs Hao].
  pose proof (vi_ai _ HV) as Vai. pose proof (vi_bs _ HV) as Vbs. pose proof (vi_str _ HV) as Vstr. pose proof (vi_bv _ HV) as Vbv.
  pose proof (vi_pbs _ HV) as Vpbs. pose proof (vi_to _ HV) as Vto.
  split; [exact HV|]. intros Hb.
  assert (Hh : sb_hdr s <= cs_avail_out (ds_strm s)).
  { unfold sb_broke in Hb. apply Bool.orb_false_elim in Hb. destruct Hb as [Hb _]. apply Z.ltb_ge in Hb. exact Hb. }
  pose proof (sb_left_eq s HV Hws) as Eleft. pose proof (sb_left_range s) as Hleft.
  pose proof (sb_len_range s ltac:(lia) Hh) as (Hlen & Hlen2 & Hlen3).
  pose proof (sb_len1_eq s ltac:(lia)) as (_ & _ & Hlen1).
  pose proof (sb_hdr_eq s Vbv) as [Eh Hhr]. rewrite <- Eh in Hhr.
  split.
  { (* [comment removed for export] *)
    unfold so_emit_ok, so_fp_ok. cbv zeta.
    pose proof (tsb_none_facts s (sb_lastv s flush) Vbv Hbb) as F. cbv zeta in F. destruct F as (F1 & F2 & F3 & F4 & F5 & _).
    revert F1 F2 F3 F4 F5. generalize (tr_stored_block s None 0 (sb_lastv s flush)). intros X1 F1 F2 F3 F4 F5.
    pose proof (sb_patch_facts X1 (sb_len s)) as G. cbv zeta in G. destruct G as (G1 & G2 & G3 & G4 & G5 & _).
    revert G1 G2 G3 G4 G5. generalize (sb_patch X1 (sb_len s)). intros X2 G1 G2 G3 G4 G5.
    rewrite (tr_flush_bits_0 X2) by (rewrite G2; exact F2).
    assert (EP : ds_pending X2 = sb_hdr s) by (rewrite G1, F1, Hp; lia).
    pose proof (fp_len_eq X2 ltac:(rewrite EP; lia) ltac:(rewrite G5, F5; lia)) as (_ & Hfl & _).
    unfold BINV. rewrite ?EP, ?G2, ?G3, ?G4, ?G5, ?F1, ?F2, ?F3, ?F4, ?F5, ?Hpo, ?Hp. repeat split; lia. }
  pose proof (emit1_facts s flush HT Hh) as E. cbv zeta in E.
  destruct E as (S4 & I4 & P4 & PO4 & BV4 & BB4 & AO4 & TO4 & OL4 & _).
  unfold so_copy_ok, so_rdo_ok, st_trip. cbv zeta.
  revert S4 I4 P4 PO4 BV4 BB4 AO4 TO4 OL4. generalize (st_emit1 s flush). intros s4 S4 I4 P4 PO4 BV4 BB4 AO4 TO4 OL4.
  pose proof S4 as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12).
  pose proof I4 as (B1 & B2 & B3 & B4 & B5).
  assert (HV4 : so_inv s4) by (apply (so_inv_transport s s4 HV S4 I4 TO4); rewrite BV4; lia).
  split.
  { intros Hl0. assert (Hlc : 0 <= lc_len (sb_left s) (sb_len s) <= sb_len s /\ lc_len (sb_left s) (sb_len s) <= sb_left s).
    { unfold lc_len. destruct (Z.ltb_spec (sb_len s) (sb_left s)); lia. }
    rewrite A6, A4, AO4. repeat split; lia. }
  pose proof (copy_facts s4 (sb_left s) (sb_len s) HV4 ltac:(lia) ltac:(rewrite A5, A6; exact Eleft) ltac:(lia)) as C. cbv zeta in C.
  revert C. generalize (snd (st_copy s4 (sb_left s) (sb_len s))) as n2. generalize (fst (st_copy s4 (sb_left s) (sb_len s))) as s5.
  intros s5 n2 (HV5 & I5 & P5 & PO5 & BV5 & BB5 & AO5 & OL5 & Hn2 & Hz & Hnz & Hbs5 & _).
  pose proof I5 as (D1 & D2 & D3 & D4 & D5).
  assert (Hn2ai : n2 <= cs_avail_in (ds_strm s5)).
  { rewrite D1, B1. destruct (Z.eq_dec (sb_left s) 0) as [Hl|Hl]; [rewrite (Hz Hl); lia|].
    destruct (Hnz Hl) as [E1 E2]. destruct (Z.eq_dec n2 0); [lia|]. pose proof (E2 ltac:(assumption)). lia. }
  split. { split; [exact HV5|]. intros En. rewrite AO5, AO4. lia. }
  destruct (Z.eq_dec n2 0) as [En|En]; [rewrite En, st_rdo_0'; exact HV5|].
  apply rdo_so_inv; [exact HV5 | lia].
Qed.

(* [comment removed for export] *)
Lemma loop_TI : forall fuel s flush mb, TI s -> ds_w_size s <= 32768 -> cs_avail_out (ds_strm s) + 1 <= Z.of_nat fuel ->
  so_loop_ok fuel s flush mb
  /\ let sL := fst (deflate_stored_loop fuel s flush mb) in
     let last := snd (deflate_stored_loop fuel s flush mb) in
     TI sL /\ lz_same s (set_block_start sL (ds_block_start s))
     /\ ds_block_start s <= ds_block_start sL <= ds_strstart sL
     /\ cs_input (ds_strm sL) = cs_input (ds_strm s)
     /\ cs_avail_in (ds_strm sL) + cs_next_in (ds_strm sL) = cs_avail_in (ds_strm s) + cs_next_in (ds_strm s)
     /\ 0 <= cs_avail_in (ds_strm sL) <= cs_avail_in (ds_strm s)
     /\ 0 <= cs_avail_out (ds_strm sL) <= cs_avail_out (ds_strm s)
     /\ Z.of_nat (length (cs_out_rev (ds_strm sL))) + cs_avail_out (ds_strm sL)
        = Z.of_nat (length (cs_out_rev (ds_strm s))) + cs_avail_out (ds_strm s)
     /\ 0 <= last <= 1 /\ (0 <= ds_bi_valid sL <= 16).
Proof.
  induction fuel as [|f IH]; intros s flush mb HT Hws Hfuel.
  { pose proof (se_ao _ HT). lia. }
  pose proof HT as [HV Hp Hpo Hbb Hpbs Hao]. pose proof (vi_ai _ HV) as Vai. pose proof (vi_bs _ HV) as Vbs. pose proof (vi_bv _ HV) as Vbv.
  assert (BASE : TI s /\ lz_same s (set_block_start s (ds_block_start s)) /\ ds_block_start s <= ds_block_start s <= ds_strstart s
                 /\ cs_input (ds_strm s) = cs_input (ds_strm s)
                 /\ cs_avail_in (ds_strm s) + cs_next_in (ds_strm s) = cs_avail_in (ds_strm s) + cs_next_in (ds_strm s)
                 /\ 0 <= cs_avail_in (ds_strm s) <= cs_avail_in (ds_strm s)
                 /\ 0 <= cs_avail_out (ds_strm s) <= cs_avail_out (ds_strm s)
                 /\ Z.of_nat (length (cs_out_rev (ds_strm s))) + cs_avail_out (ds_strm s) = Z.of_nat (length (cs_out_rev (ds_strm s))) + cs_avail_out (ds_strm s)).
  { split; [exact HT|]. split; [unfold lz_same; dsred; repeat split; reflexivity|]. repeat split; lia. }
  rewrite so_loop_ok_S, sloop_S'. cbv zeta.
  split.
  { split; [apply so_trip_ok_TI; assumption|]. intros Hb Hl.
    assert (Hh : sb_hdr s <= cs_avail_out (ds_strm s)).
    { unfold sb_broke in Hb. apply Bool.orb_false_elim in Hb. destruct Hb as [Hb _]. apply Z.ltb_ge in Hb. exact Hb. }
    pose proof (trip_facts s flush HT Hws Hh) as T. cbv zeta in T. destruct T as (HT' & S' & _ & _ & _ & _ & AO' & _).
    pose proof S' as (_ & _ & _ & W' & _). dsred in W'.
    apply (proj1 (IH _ flush mb HT' ltac:(rewrite W'; exact Hws) ltac:(lia))). }
  destruct (sb_broke s flush mb) eqn:Hb.
  { cbn [fst snd]. destruct BASE as (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8). repeat (split; [assumption|]). split; lia. }
  assert (Hh : sb_hdr s <= cs_avail_out (ds_strm s)).
  { unfold sb_broke in Hb. apply Bool.orb_false_elim in Hb. destruct Hb as [Hb' _]. apply Z.ltb_ge in Hb'. exact Hb'. }
  pose proof (trip_facts s flush HT Hws Hh) as T. cbv zeta in T. destruct T as (HT' & S' & BS' & IN' & AN' & AI' & AO' & OL' & BV').
  pose proof (sb_lastv_range s flush) as Hlr.
  destruct (Z.eqb_spec (sb_lastv s flush) 0) as [Hl|Hl].
  2: { cbn [fst snd]. split; [exact HT'|]. split; [exact S'|]. repeat (split; [first [assumption | lia]|]). lia. }
  pose proof S' as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10 & W11 & W12). dsred in W4. dsred in W5.
  destruct (IH (st_trip s flush) flush mb HT' ltac:(rewrite W4; exact Hws) ltac:(lia)) as [_ R]. cbv zeta in R.
  destruct R as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10).
  split; [exact R1|].
  split. { revert S' R2. generalize (fst (deflate_stored_loop f (st_trip s flush) flush mb)). generalize (st_trip s flush).
           intros a b Sa Sb. unfold lz_same in Sa, Sb |- *. dsred in Sa. dsred in Sb. dsred.
           destruct Sa as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7 & Y8 & Y9 & Y10 & Y11 & Y12).
           destruct Sb as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12).
           rewrite Q1, Q2, Q3, Q4, Q5, Q7, Q8, Q9, Q10, Q11, Q12. repeat split; first [assumption | reflexivity]. }
  split; [lia|]. split; [rewrite R4; exact IN'|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. exact (conj R9 R10).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma slice_input_bytes : forall s ofs n, so_inv s -> 0 <= ofs -> ofs + n <= arr_len (cs_input (ds_strm s)) ->
  forall b, In b (arr_slice (cs_input (ds_strm s)) ofs n) -> 0 <= b < 256.
Proof. intros s ofs n HV Ho Hn b Hb. eapply arr_slice_In; [| exact Hb]. intros i Hi. apply (vi_ib _ HV). lia. Qed.

Lemma slice_window_bytes : forall s ofs n, so_inv s -> 0 <= ofs -> ofs + n <= 2 * ds_w_size s ->
  forall b, In b (arr_slice (ds_window s) ofs n) -> 0 <= b < 256.
Proof. intros s ofs n HV Ho Hn b Hb. eapply arr_slice_In; [| exact Hb]. intros i Hi. apply (vi_wb _ HV). lia. Qed.

(* [comment removed for export] *)
Definition bits_same (a b : deflate_state) : Prop :=
  ds_pending b = ds_pending a /\ ds_pending_out b = ds_pending_out a /\ ds_bi_valid b = ds_bi_valid a /\ ds_bi_buf b = ds_bi_buf a
  /\ ds_lit_bufsize b = ds_lit_bufsize a /\ ds_pending_buf_size b = ds_pending_buf_size a /\ ds_w_size b = ds_w_size a
  /\ cs_avail_out (ds_strm b) = cs_avail_out (ds_strm a) /\ cs_total_out (ds_strm b) = cs_total_out (ds_strm a)
  /\ cs_out_rev (ds_strm b) = cs_out_rev (ds_strm a) /\ cs_input (ds_strm b) = cs_input (ds_strm a).

Lemma hw_st_so_inv : forall s, so_inv s -> ds_w_size s <= 32768 ->
  so_inv (hw_st s) /\ bits_same s (hw_st s) /\ ds_strm (hw_st s) = ds_strm s
  /\ ds_strstart (hw_st s) = ds_strstart s /\ ds_block_start (hw_st s) = ds_block_start s /\ ds_window_size (hw_st s) = ds_window_size s
  /\ ds_w_size (hw_st s) = ds_w_size s.
Proof.
  intros s HV Hws. pose proof (vi_str _ HV). pose proof (vi_bs _ HV). unfold hw_st, bits_same.
  destruct (Z.ltb_spec (ds_high_water s) (ds_strstart s)); [| split; [exact HV|]; repeat split; reflexivity].
  split; [| dsred; repeat split; reflexivity].
  destruct HV; constructor; dsred; try assumption. lia.
Qed.

(* [comment removed for export] *)
Lemma wupd_so_inv : forall s used, so_inv s -> ds_w_size s <= 32768 -> 0 <= used <= cs_next_in (ds_strm s) ->
  so_inv (st_wupd s used) /\ bits_same s (st_wupd s used) /\ ds_strm (st_wupd s used) = ds_strm s
  /\ ds_w_size (st_wupd s used) = ds_w_size s.
Proof.
  ltac2:(KReplay.run1z (kr_t_RefDeflSafeS ()) [] "#,5up%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2g0000S10g001_S11g002=S12f1O1g003lS13g004HS14f2!s:$61S15g006OS16Q!s%Lg0074S17O1O1S18O1S19O1S1:O1S1;O1S1<!sA%=O1!s$1S1>O2g007YS1?Q!t^$84S1@f2O2S1AQ13f2g008RS1Bg00:<S1Cf3!sb$2!s_$;cf4f2O2!sb%=PS1Df4!uB$?;S1EQ15!tq$!ti&FQ14f4!sc+?Xf5f3O2Q!tJ$Q1@g00ADS1Gf5O1!sz$Q!s2%Q1D!s9%!s]$C2f6f4!s1$D_S1HQ!vz$E9S1If6O1Q1EQ!t8%6!sY$3g00Fgf7f5!t81HTS1Jf7!t8+!s2$Q14!s9%!t,$J=f8f6!s]1KjS1Kf8O1!sH$MTS1LQ!s7%g00N0S1M!tL$5g00NMS1NQ!s%,!u|&O!s,%PO1S1QO2S1R!t=&O2f9f7!t]&@Q1BQ1Cf9!w4%g00P^f:f8!w2'RMS1S!sJ&:O!yj%RjS1T!s7+!s[$TUS1U!v@%V6S1V!sD-!sF$W^f;f9!uY-Q!sh%;!ts%WO2Q1LQ1WQ!uN'Q!yh%XO2S1Y!sk&YJf;Q1@!s2%lS1ZQ!w\$!s;%3g00ZOS1[!sJ&O2Q1[f<!sV'ZlS1\Q!sY+=!sY$!t\$2Q1\Q!|N$[LS1]!|F&[jS1^!s@+]YS1_Q14f@O1f?O2S1`g00^6S1ag00_`S1bg00aLS1cg00c6S1df@Q1FO2S1eg00daS1f!v=%fBS1gQ1eO1!xW%gkS1hQ11Q!vS$!s?$S1i!tR$iNS1j!wB$i!yI$!sC&kO2Q1kO4O4O2S1l!s?$lO1O2S1mQ1DQ1m!z'%aQ1bQ1c!u;%Q1_Q1jQ1If@!{O%@O1O2f?O!uu,ikS1n!sg$!sW%nQ1K!sf$bf@!sb$!s[$!u|&O!}q$og00jHS1p!u7$gQ1oO1S1q!xN$q!tg$o!t<$!s-$O6O2S1rO1S1s!v:$Q1dQ1rQ1SQ1s!xa$!{y&Q1rn010!s#$20101S1tO1S1uQ1JQ1t!uT+tQ1uO2Q1t!sT1f@!s600S1vQ!wD$!tp$v!t_&!s-$!w?/vO1S1wO1Q!w:&w!xY%f?!w0'x!tx$DQ1x!s@%O2S1y!s:$JQ1yO1S1zg00kjS1{f?g00mKS1|!st$4!sF$Q1zO2!uX%O2!uW3}!t$$}!x5%~!u9420O1!zl$?Q!#48&nkS21Q!s?$21!wY$3!sE-10US22!sE&2!sE52CS23!sE&3!sE53nS24!sE&4!sE55WS25!sE&5!sE57ES26!sE&6!sE2Q1!s~&!y^&3S27!sb/98S28Q1C!sK$S29O1Q!s6$!sS$1S2:!t91:dS2;Q!sM%;!sM-<!sM'g01<PS2=Q1!~7$1=0S2>!sW&>!sW-?O3!sT%>ZS2@Q1V!sJ%!#4y$!sJ&AO3!x+%!s$1!t7+@7S2BQ29!sY'3Q27!sI%f1!#4#%>Q1@O3S2Cg01A^S2DQ1!wd$!xK/!x>&!xE+S2E!sB-!sU%!xB'S2F!sB-!x8$!x?+S2G!sB-!w5$!x<+S2H!sB-!x2$!x9+S2I!sB-!x/$!x6+S2J!x9/f@!x80K!s^-:Q2:O3S2L!s:-<Q2<O3S2M!s:&!w]&Q2?Q2?O3S2N!s<$@Q2AQ2AO3S2OO2S2PO2S2QO2S2RO2S2SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2Y!t&'B!wM&!wT+S2ZQ2KO2S2[O2f>Q2DQ2YQ2[!s/$EQ2Xg01B9S2\!wJ,O2!sC$FQ2WQ!s>&2!s>-GQ2V!s>'3!s>-HQ2U!s>'4!s>-IQ2T!s>'5!s>-JQ2S!s>'6!s>-KQ2R!s>&!#6u&S2]!sA$LQ2Q!sY':!sU&MQ2P!s:'<!s:&NQ2OQ2\!w1-O2!s6$@Q2AO2O4!s$5!s^$Z!tL$\!ve,O2Q2]!sG&1!#;~+Q1]g01BSS2^O1Q!#4i6_!{D4Q!s:$!#4d3Q22!s@&!#4_2Q23!s@&!#4Z2Q24!s@&!#4U2Q25!s@&!#4P2Q26!s@&!#4K7_!{90`!s]-!#4F$_O1S2aO!w>$!s{/;Q!s<%!#4%'!w:,>!sA&!#3k$Q!#3f%!s9$!#3Z?Q2BQ2a!#3U,`!sD%ei202HzpB0120f0O1g01C3Q2C!s0%LS2b!#@<,g01CnS2cQ13!s<-Q1Lf?!ym+Q1`O3Q!#@s$AO1f@!#>W$!s[+BO1fA!s[%A!s6&!ts&2Q!#A_&f1!#?[,dfD!#A7$2d!#<l+2dO1Q1@!#<g/2dO1S2e!#<g'!s1%4!s>&fO2Q2f!#<q%2g!s?$g!{n%hQ1DQ2h!s3%i!#@~;DO1Q1DfD!sN%jfCO2S2k!#@s,!#A#6D!#A#%!sc$4!sc%O2S2lQ!#@z'2lO1S2mQ1@Q2m!tf$l!t8$!s-$O6O2S2nO1S2o!#@z'2nQ1SQ2o!#@z/2n!#>I12pO1S2qQ1JQ2p!w+%aQ2pQ2qO2Q2p!#@z1D!||3r!w4-r!t_&!s-$!w9/rO1S2s!w9,sO1fCO2fC!w/'t!#@z%2t!s@%O2S2u!#@z%2uO1S2vQ1{fCQ!#@p'2uO1Q2v!#@p+S2w!uP3x!sy$x!wP%y!~u6y!~u%D!~u5!s@$2!s@43!s@&3!s@44!s@&4!s@45!s@&5!s@46!s@&6!s@31!st&!xy&3S2z!~u4yO1S2{O!#@=&D!#>q$|!#3%2!sH$;!sH-}!#357!sM$>!sM-~!#3A/{O!#@%&!sE%30!#3MC{!sT'3Q2z!sD%f1!~<&CO1fB!#9#$!~-&!|['!}t-!{s%!}s'30!#GO&!tR&!|6+S3!s2+!yd$!s?+!s/5!xq4!t2$!xp'S32!xs/!sB%!xr&S3!xu0!sB%!xt&S34!xw/!sB%!x$'35!xy/!sB%!xx&S36!x{/!sB%!xz&S37!x}/f!~w-3S38!s^-|Q2|O3S39!s:-}Q2}O3S3:!xX3~Q2~O3S3;!xJ&30Q30O3S3<O2S3=O2S3>O2S3?O2S3@O2S3AO2S3BO2S3CO2S3DO2S3EO2S3F!xZ,!wY%!x^+S3GQ38O2S3HO2g01DRS3IfDQ!wn+fBg01FHS3JQ1FQ1XO2S3KQ1L!x\$FO2S3L!#Td&XO2!s?'YO2pB1000!s+%S3M!sK'!sY$Ng01G0S3Og01GLS3P!t&%f1O3pB0000i212HapB0121S3QQ3NQ3O!si'!t'/!sF$RQ!tl&QO2S3SQ!ta,Q!ta,R!ta3T!s|&!tL&Q!tL,!tF'U!tF1R!tF3V!x_$1!#K4$H0S3Wg01HPS3Xg01I<S3Yg01IhS3Z!sI%JQS3[!s1%K:S3\Q!s%'g01KYS3]!}f%^O1S3_O1S3`O2S3aQ!sf$Q!sa$!sV$]!|7$!s6&]O2S3bO3O3g01L8S3c!x7$LdS3dQ3X!~3%=!s0$g01MDS3e!tQ%MbS3fQ11f2O2S3gf1Q!s5%3O2S3hO4S3ig01N@S3j!#M7&N^S3kg01OBS3l!s;'OmS3mg01PLS3nQ3ng01PlS3og01QLS3pQ!sQ&Q3mQ!sG$Q!sB$R0S3q!tX%R[S3r!vg$!#`7%2S3sg01S>S3tQ!sA&N!sA+uO4g01SeS3vO7g01TES3wQ3nO1Q3k!t<:TgS3x!sB7Q!to9Q!tj$Q3ug01UKS3yg01V2S3z!tZ$!||${O4Q3vO7O6S3|Q!tPDVUS3}!tPV{Q3tQ3u!t;&S3~!u$CQ!vR,7O2S40!tv'7!ts,!t@Dg01W9S4!{E$40Q3sO3S42!tS'43O8O8O8g01W\!sq,oO2S44g01X>f0f2Q2\Q1\Q2^O2Q1HQ1\g01Y0f0f2O2Q2^O3dg01Y!#L0$@f1O3O4S45i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!}j$5i264__x2!s4$6i274__x3!s4$7!}c+Q13f!{\%46!#7+$f3!#a]%1Z;S47!#3$%4!#7a$3Q1@f4O2S49Q13!#h;$O!#dP'jf3f4O2!#3c0!#3,,5!s+$6!s+$7f0fHQ14fIO1!#;e%I!~Q$4:f5f9fEO6i287__arith!uV$8i296__sat0!s6$9i2:!s6%1!s6$:i2;!s6%2!s6$;i2<!s6%3!s6$<Q3KQ3MQ3QQ3RQ3SQ3TQ3UQ3Vp-0p-0!v2-!s%$3WQ3XQ3Y!#3y0_O2S4;!s:1^O2S4<Q3bO3S4=O3S4>Q3cO2Q!#3|'S4?!#4#&Q3e!s[$!s+%fQ11!vo%@f2!s;05O2f5g01ZXS4A!yk$O4S4BO4f1Q3hO4Q!#49%!|t:Q!~AX!|9%8O2S4CQ3yQ!~7-!~4BQ!~/^!#5F'N!#n],4!#A[$4E!|w+Fg01[6S4G!sx7f7O6S4H!~7/k!t_Tg01[ZS4IQ!~H%4EO3!#3x04J!u}}4C!t4&Q!uX:8O6!#4fJ!u9&2Q3s!u94K!#4^$O8Q44Q45!#3b$!#3V$!#3M$!#3E$!#3=$!#35$i2=4__x!s@%=i2>4__x!sH%>i2?4__p!#3{$?i2@4__p!#3{$@!|g9!#3R-5O2S4Lf6O2S4!#AN$Sf2f6O2f4O!#ol+!sF%Nf9O2S4!#?j$SQ1jf4!sf%P!|;$!sJ$Q!#4%7!#4/7!s+$=!s+$>!s+$?!s+$@f0Q13fHQ4:!#Ag%T!#4K,RQ1YO2Q4RfHQ1U!uG$V!sE-S!#I'$IO1Q4:f9f=f>fEO;!#4m$!#4c$!#4Y$!#4O$!#4E$O6!z9%\=S4TQ11f0!#Q<-fE!#JT$!#Jc&!s5&4!s/$2!s/'4!#M4%!vL$!|F$UQ1Lf1Q15Q1=O1S4VO2O2S4W!v,%i2A1b!uf$AQ12fE!#L>21dfF!#T?%!#LE&FO!#W:2fF!ti1!s5&4!s/$2!s/'!#LK'!s<0!s/,O1fC!u2+Q23fV!sE%3!s2&!u9$:O1S4X!#Ni'!#uq,W!w@%Y!ws%4Y!wg$O!#w\0X!sJ%Z!s=&!#wO&Y!s=%[!sp&!s5$O2!xF0!sI&\!sy%1!w&,0O2S4]Q1Lf0!sW0[!sk%!tx0g01\TS4^!sL,\O1O1f1O3S4_!u/&_Q!wi%!wf'B1i!wf$B!sm/^5S4`!t5+S4a!sc&a!#x_,<O1S4bO2S4c!vN1!#SU$!tI$S4d!s`&dQ!sM2g01_`S4ef]!wM'!s2%!x|$!v_&!#Z6$Q4ef^O1!sb1aGS4fQ1Cf_!t6%g!t6&g!t6&!uU%!sU$Df_O!#~^,_!vV%!xN-Gf`!tR'!s2%Q1D!s9%O2!#Pq&Ifa!sk/a!sD$!{r,Q1Jfb!sk+!s2$Q14!s9%!t:0Kfc!sM%L!s2&Q!#~G$!uR/boS4hfd!sN'!s2%!v^25Q1OO1S4iQ26fe!sQ'!s2%!wk-6Q1P!v?%jO2S4k!yv-!yl+!uJ'g!yg4Q!yb&gfh!y]'l!tb&l!y]2C1j!y]$Cg01d\S4m!~E3g!~E2g!~E5g!~E1!s5&!tg&!s/'!~E+!s<0!s/,S4nf@!~F/Q4nO1S4o!wb%4oQ!~>%ef[!~A2!sO&pO1S4q!u]&q!~E&ef]!sQ'BQ!sI%rO2ef\!s<$SQ4rQ!sZ%!}Y'4p!vl%ef<!w63!}|,!vB3h!vB2h!vB5h!vB1!s5&4!s/$2!s/'!vB+!s<0!s/,S4sO1S4t!x_<!tk7i!tk2i!tk5i!tk1!s5&4!s/$2!s/'4S4u!tn'!s?0!s/,S4v!#4g+w!wQ&w!z00!#4b$ef;!u2-`!w`&x!sX&x!|B&ef:!#4L/!sL%y!sL&y!sL+9!sr-e!x|&zO!yM%z!#4F%ef8!}6'7O1Q!sF%!s\+fQ4tO1S4{!t&&{!#4</e!#J70JQ1FQ!}N%|!#Y6+4jO!#Y6&4k!#Y614}!#Y6/4j!#Y634~!#Y6/!sh0121S50!#KW-!tR'bO2S51!tR-b!tR,c!tR252!tR1b!tR453!tR1c!tR34!#C32!#Lq2!#Yu&!#Lo'4<g01fK!#@N$g4!s]$FO2Q!#Y{$O3O3!#Lw255!#Lw7!#LQ%f4!s<'gf4!s;'O4!#Lc$!#MN-!s[%@!sK/S56!s517!st,h!st1O4S58!#MW}NQ19!|>$59!#M\1S5:!#M_~!tL&!#MR%5;!#Jp&!sc@5;Q3tQ!#N#'O7S5<!#M\^Q4E!#Y+$g]S5=!tm$z!y0'S5>Q40O3S5?!#KW&5@!v0}59!t4+A!#Mm:6O6S5BO7S5C!#MsI0!t%$!u7'!#MeT!#M]$!#MG$!}%3!#M3-3O2S5DQ13f3!#Y_$S5E!s4$!#>Z$!s:'FQ1?Q4Nf7O2S5GQ13f4!sG&4O2S5H!#Z-9!#M'B?!#Lw$o!#9'%pO1O1S5IO2foQ1Gfp!#Bm$!s,$4fpO1f`fjfkflO9S5J!#L`@i2D!#Z7$4!s6$Di2E!s6%!v]%Ei2F!s6%6!s6$Fi2G!s6%7!s6$G!v>$D!#8X$5K!#A`'!s7&LO2S5MO2!#7}04|Q4}Q4~Q!#6i151Q52Q53Q!#5U4!#4Z,!#35D!~7E!|dE!{qE!zb/!#Vh\!#d5&S5N!{QG!#de,!{St5EQ5FQ5G!{&$!#b3%!#az<!zrDQ!z9C!z/%!y}%!ys%!yi%S5O!#EM,G!ya&P!#?L$5PQ5K!#?L$`!#K?'!sI$Q5MO3eQ!sc0J!sc&Q!sc&QQ5L!sc$!zNS!#;}&!zD+!#:a%!zI,!#5o\>!#8iH>g01h@S5Rg01hgS5S!s<+iJS5T!#L4$3S5U!y8+!y0;Q1?Q3NQ1L!}b$RO2O2f0!wrY!w2-K!w2&V!#AO$5V!t%&ef!#D,-h!sL&!$Ln%5W!#E1'!#U$&4iQ26!sL&!#wb%5XQ!#NV$e!x^$!#NW5!#I&$5!$MN%1ihS5Z!#HP,4u!sQ,iO1O2f2fTf1f0O8i2H2Hj!{{$H!s+$C!t2:Q4s!#J';gQ4v!#H[%5[!u&&[!#H[4CeOBi2I5vi_wb!t;$Ii2J6vi_pbs!s6$Ji2K5vi_hw!s5$Ki2L6vi_mat!s6$Li2M6vi_in!sU%Mi2N6vi_ws!$5p$Ni2O5vi_!st&Oi2P6vi_str!s6$Pi2Q5vi_ad!s5$Qi2R7vi_wrap!s7$Ri2S5vi_to!s5$Si2T!s5$i!s5$Ti2U5vi_i!u1%Ui2V8!tZ$len!s8$Vi2W5vi_n!sV%Wi2X!t<$!s5%Xi2Y!tj$v!s5$Yf@f?f>f=f<f;f:f9f8f7f6f5f4f3f2!wc$An1!$0^&1A112Y12X12W12V12U12T12S12R12Q12P12O12N12M12L12K12J!v|$Z2Hb!zi$ZQ2DQ3FQ3H!s/$2Q3E!$>w&!$'C$2!s>$3Q3D!$A-+!s>,4Q3C!$A-+!s>,5Q3B!$A-+!s>,6Q3A!$A-+!s>,7Q3@!$A-+!s>,8Q3?!$A-+!#Dc%\!sA$9Q3>!sY'|!sU&:Q3=!s:'}!s:&;Q3<!$A-/~!$A-'30!$A-<3GQ38!$A-+!ta%5\O!$A-/^Q2iQ1DQ2!#Q3$5]O!$4y3!s:$!$4y7!s@%!$4y6!s@%!$4y6!s@%!$4y6!s@%!$4y6!s@%!$4y6!t~%!$-{&5^!s]-8Q1C!sF$S5_O!w$$!$4m0!s<%!$4a7!sA%!$4U/!s9$!$4ID5_!w1'3Q5^!sD%ei2[4Hsu!}A%[f0O1Q1LfBQ!$4\$O2Q2bQ!$=d$!$@3%!s3&1LfCQ2jO2Q2kO3!$>E+E!#DE$EO1O2fDO!$@l-!sF$F!sF%F!x@%`fE!sr%EQ5`!tz&!#hW1!$A$&!$?-?H!$?-%H!w8%H!t+%aO2S5b!$?1+5bO1S5cQ1@Q5c!wh$b!t\$!s-$O6O2S5dO1S5e!$?1'5dQ1SQ5e!$?1/5d!$<_15fO1S5gQ1JQ5f!vS$1aQ5fQ5gO2Q5f!sT3hfH!$?415i!$?4+5i!tb&!s-$!$?4,5iO1S5j!#Zg'5jO1fGO2fG!#\F$S5k!$?4%5k!s@%O2S5l!$?4%5lO1S5mQ1{fG!$?4+5lO1Q5m!$?4,5!w$$5n!v`%o!}$6o!}$%H!}$5!s@$2!s@43!s@&3!s@44!s@&4!s@45!s@&5!s@46!s@&6!s@31!st&!xn&3S5p!}$4oO1S5qO!$>{&H!#LB$r!}43!sH$;!sH-s!}@8!sM$>!sM-t!}L0qO!#_f&!sE&u!}XDq!sT'3Q5p!sD%!$>{%!|K$G!|K%G!wc%vfFO2g01kZ!$&$$HO1Q5afF!$$u=Q!#HF%!$#t3gf1!#Y1-w!#XkC!#E9?sQ5R!#JT+!#U5C!#Y_Vs!#YO3x!#YO}s!#MG'y!#VE:4O6S5z!ud-5N!#MAQ!#M5-Lf1f0O!#oL%f2!$je$!$0\'5{Q1?Q5D!#U7$|Q5D!#M>E!#T~%L!#T~%M!zR%}O2S5~fLQ14fMO1f9f=fIO6!#Hg@!yx;!u4&!#K}2!yee!#Yf-!$%8O0Q!$6v$3sQ40!#bn$!#ZY/!wcG!wZ'3f!#so%f0O!#u`&Sf1Q1jf2f!#sV%!sE$!s2$!wL5f0Q1DfM!#4Q$MO1fHO3!w-AO!tJ$!#~S1g!$5I$!$5P%jQ1D!s7-O2O4O3Q!#}}&!tG$AQ3IfIQ1jQ4:fHO2S60fHfG!#3,D!x6V!|q95z!xPG!$<L643!|OOS61!|R-?f2!$:=$!wu,@Q1j!$:N$!wg7!|5%S62!|8$Q1@fMO2fM!|?&N!|?$63fJO4!w}-!#Qb5!$8vM!$7~9!#j,&2Q56!$7XK!#5X[4FQ5B!#7ND!$4k[5yQ!$6X/!$3IV!s+$!#\5&B012@S64!$2~6HQ11f1!#6/165Q1?Q49!$~t$!$3+%5!$3++49f8O2Q!$2]Y!$2W%S6!~A$3fMQ63O2S67Q!$2]'!yS&8!$2]$68!$+b/!sC&9!z'$63f>fBfCfJO:!y}A!~|8!sw$J!#x>0!s5$fIO2fI!~|6g01mQS6:Q1KfJO!#qw%2c!u2$!s8-13Q1F!s8&O2!#HL$!sD+O3!s7&K!sU+\!sj,L!sj4L!sj%!#Id8!#I\-f1Q1d!#I[%N!#5D%N!#5D$NO1O2S6;O2!#IX'!sA%@!s0+!sK$Q6;O6O2S6<Q1SQ1K!sA%!#IF+S6=Q6<!#H`,!yG$>O1S6?Q1JQ6>!#II&6>Q6?O2Q6>!#II16@!#I6+6!$~7$!s-$S6A!#I9/!s:%BO1S6C!we&6BO1!#3m$!#~\&SQ6AfMO2S6D!s5%1J!s_&EQ1{fM!#I4+!s<%FQ6E!#I7+Q6D!$[65!td%21!vS$!#I+0!s@%2!s@43!s@&3!s@4!tG%Q24!s@45!s@&5!s@46!s@&6!s@36F!x:'3S6!$vF-8!v9$!#Hw%!|0&H!#Hw1!sH%;!sH-I!#Hw6!sM%>!sM-J!#Hw'6CQ69!#HfB6!#8O'3Q6GO!#Hf'!{D$M!{D'6:Q6;Q1J!zX'K!{h&!s;-!{h$J!zT'!|T$!sD-O3S6L!{d$!{N$O!{%%O!s_%J!s/%S6M!|j-!sN$P!sN%P!sE%NQ1J!s2'!#~%$!s5$Q6NO2S6P!}';!$mk%!|z'R!t&&R!t&%R!sv%Q!|z/R!|z+!sK,Q6QO6S6RO2S6S!|}&R!|}3TQ6QO2S6UQ6T!},3V!|W-V!|W&VO1S6W!|W1!s:$XO1S6Y!|W'XO1fQO2fQ!|W-Wf!t8$Z!|W,!s_$[Q1{fQ!|W-!s<$\Q6[!|W/Z!|W8V!|W%R!|W5!s@$2!s@43!s@&3!s@4!tG%Q24!s@45!s@&5!s@46!s@&6!s@36\!wo'3S6]!|W1X!|W+R!{f%^!|W3X!|W+!sH&_!|W8X!|W+!sM&`!|W,Y!#9s%!s@&a!|cDX!sT'3Q6]!|c0!z9$Q!yl%Q!z9%bQ1J!s2'c!$j_56U!yP&6RQ6Q!yC&6a!#;K+!te$!y7,S6d!y:&Q!y:%e!s5'!y21!{<'!y-&S6fO2Q6e!$jr6R!y0-S6g!y3/!sB%!y2&S6h!y5/!sB%!y4&S6i!y7/!sB%!xE+j!y9/!sB%!y8&S6k!y;/!sB%!y:&S6l!sB,!uH&!yA,m!yY-^Q6^O3S6n!s:-_Q6_O3S6o!x}26`Q6`O3S6p!xo'aQ6aO3S6qO2S6rO2S6sO2S6tO2S6uO2S6vO2S6wO2S6xO2S6yO2S6zO2S6{!y+,!wp%!y0+S6|Q6mO2S6}O2S6~g01n3!#4+>5S70!%2D$ofS71!tz&R!$:}+!s_'h!s6/!se+4O4O3S72g021DS7!#Yo$DfS!sK%S!z>$74fR!s4&!#MZD!s%%!$[R8!$i$$`O1S75O1S76O2!sG075O2S77!s:%g0235S78!s1&^!s-%4?!$fI&79Q4;O3!$69'!$671!#K,A4@!$[_L!#S}?!ue%!$Z0-!$Z,$7:O2S7;Q40!$VO1!$30_3uQ5R!#Z=,7!$4#D|!t?`7;Q3yQ!$4D$5>!$fJ$7=!uAg!$&I$!sr+S7>!#]fZ~Q5BO7S7?!$+YB43!taB2!#^;/!$+++!$+0l13!$fu$0O2S7!%Pw$7AQ1L!$4`$S7B!#45$f4!#O717C!s?&6Q5HO3S7D!$4f-!|F$EO!#{y+f7O2!%LF1jf6f7O2S7!#K_%7Ff7O!$,N@!#OtI!#Ok$WQ4ZO2S7GQ1IfXO1fWQ14fXO1Q1D!s6$@fDfHfQfSfT!$[$/!$%,5!#_V>!#ZC2!$f|$!~p$H!~%a!zO$!$<i%>O2!#_eP0Q5RQ!$+]&Q5TQ1;O1O3!#__IS7I!y4%f0!tJ$!$\z%!$zL05S7Jf0!vt&fUO2!vcAS7K!#7UA!vi3!v_F!#X?9N!#gL:3!$eZ/5N!|VH?S7L!|G'?Q4]f1O2Q4U!zJ4?S7Mf0Q7GfWfT!#b:/!v,8NO6S7O!#>%'g024]S7PQ!#:~,O3S7QQ1SQ74Q1!#~f$n!#J:%!#;F$74O2S7RO2fRQ7R!#ID0!$Y?,74Q7!$4}%7Q!#<8'O!~A$S!#?S+7P!#<^%T!#<^$T!#:x$TfS!s4'3S7U!t^$T!t^,S!t^&TO1Q7TO2S7VO2fSQ7V!t^5S7W!ta'TQ7U!ta&U!t;+O2S7X!#M73!#M/,U!tp&U!tp%U!tp%Y!#M/-U!#@%'!sK,Q7YO6S7!~p$[!#M/%!sD$!#M/,7\Q!so%f!v&$ZQ7Y!#Zt/U!#Zt0!s5$fTO2fTO4O4S7]!#F@$7Yf!u{$^!s5'Q1{fT!#FO+!t\&!#FO&7_O2Q7^O2O1f0!wN3V!u7%V!u\%`fU!s4'3!t%$`!wK,!v6%!sC$Q7`O2S7aO2fUQ7a!wK7b!#7/&!t4$W!t4%W!t4%cQ7PQ7cfV!s:'3S7d!wo&d!sN+O2S7eQ12f!wt@!#P'$DfY!t0%Y!t0%f!wt/Y!wt+!sK,Q7fO6S7gO2S7h!wt&Y!wt3iQ!so%!wt%gQ7f!wt&4\Q1jQ4[fXO2fX!wb%j!wS&ffXO2S7k!s5'Q1{fX!wb,!tJ&!wb+lO2Q7k!wb$V!#:Z+23!$YN&3!s2&!$^:%S7m!#;$,TQ1Cfj!#B\$nO2Q1LQ7n!$^6%S7o!sM'!yc$kO1!v:%p!s=$!$iX&l!z1%T!s2+O!$iU0!s:&O2S7q!#4M'!$iK4nO!$iK4!$]%-foO!$[]&7r!tx&r!$[]5S7s!sf-`!t%+S7t!s\&t!$=0%S7u!vN-;!t2+S7v!sP&v!sP+w!sz-ef!%CR%3!s2&!$[e%S7x!sI$!$i0+qO1!uD0fQ1Cfr!t2%!$\q%7y!$[m/S7z!sS$DfrO!$hA,r!w?%{O2S7|!x,-Gfs!tY'!s2%Q1D!s9%O2S7}!#O6&Ift!st/!$a2$3S7~!sq-Jfu!sq+!s2$Q14!s9%O2S80!sP-Kfv!sP%L!s2&!$AF%S8!$nz+Q4hfw!sL'!s2%!vj'8!v0'!$i6$x!sL'!s2%!$AF%S83!yB3!u4'z!y=<gf{!y8&84!sz%84!$@:5S85Q!$hr2!~n-z!~n&z!uy%!t=$S86O!~n-z!~n+!sK,Q86O6S87O2S88!~n&z!~n289Q!so%!~n$87Q86!#7d/z!#7d0!s5$fyO2fyO4O4S8:O!~q$86fyO2S8;!s5'Q1{fy!#3$+!t\&!#3$&8<O2Q8;O2S8=!$j=18=O1S8>!xe%8>!$j='n!#3%1!sO&?O1S8@!vy&@!$j='p!sQ'BQ!sI%AO2ef!#3C$SQ8AQ!sZ%!~K'8?!tg%!$j=M!we-{!we&{!w@%{!we%B!we/{!we+!sK,Q8BO6S8CO2S8D!we&{!we3EQ!so%!we%CQ8B!we0{!we1!s5$fzO2fz!we%F!wV&BfzO2S8G!s5'Q1{fz!we,!t\&!we+HO2Q8GO2S8IO1S8JO!#5]>!v6<!t+%Df|!ui%|!v6%K!v6/|!v6+!sK,Q8KO6S8LO2S8M!v6&|!v63NQ!so%!v6%LQ8K!v60|!v61!s5$f{O2f{O4S8OO4S8P!v&&Kf{O2S8Q!s5'Q1{f{!v9,!t_&!v9+RO2Q8QO2S8S!#8L'8T!z?&T!$m'E!zN%U!sX&U!$m'9!sL%!$OF%8V!$m'9!{j%W!|;&W!$m'8!sF%!#8@,8JO1S8!$OV%8X!$m'=!$\+H!#[}A!#[Q&Q3aQ4=O3S8Y!#[-R!$jL24@O4S8Z!#[C'S8[!#PC`2Q5R!#[F,!#nr$8\!#XpI!#Z^g!#NR9B!u0A8\!#X;1!#Yu\4HO7S8]!#S0I!%6%'uO3S8^!#[L08_!#YhcB!%5`:LQ1jf0f!wg$`f3O2Q7BQ7CQ1?f7Q13!&&5$O2Q!%5H-5f6O2f7O2S8a!#Yc%6O2S8b!#Y/E!$%wCf0Q13p+01C!#3t$p+01D!#Eo%8c!#:#&J!s='2!s2,!s[&4!s5&Q1D!s0&fafofsf{p+01@!#Y]B!s+$Gi2\!$gS$!sN%\i2]!s6%!$6_$]i2^7!%C|$!$\m$^S8d!tj$D!#3L%e!$Yt+!s7%fO2S8g!$gwe!~n>!$vW178!s+$9Q4<!#g:%S8h!#g?Gg!$v%'8Zf3!$uL-S8i!#gBlNQ7:!xG%j!$r/$8k!#g=O!#fh~!~n%jQ3y!}@/l!taD!#eGC!$DYE8^!t?+m!toB^!sV0O7S8n!#eur7A!~r&7DQ!$s'$8O2S8o!#;L+8a!#;z%a!s1$!~eaf0Q8cQ1I!~4Dk!~4$|!~4%:!~4G!~&%!}x%!}m'p!#G0,G!}b&q!uE&qQ8e!#>A$s!#N$'!sI$Q8gO3!~$d1!#rr<76O1!#rg'!~A/!}wJ!#>08Bf5!%%F=!sU'5!#rg$!~U0!#d2Y!#mpE!zz+!{OG!#rC+8r!#pya!#3q%!#tS-8!#9]&s!#r&f8s!#tE/!srDx!t1X!$Qw18t!t6C!#4qD!#4f]!uc+!#A4$u!#5bB8mQ8r!#sYe>!#4h81!#WV&8`Q1SQ8`f2O2S8v!~=&v!$N/&3!%O-$1O2!$Cb$Lf6!&Ds$HQ11f7!#s}0!s<+7E!#iQ'1@f9O2f:!#J9-1SQ7F!#6%$w!t?&w!#sdi>!#6$,!#5v%!#6,&Q1{!s8&!#N1%!s>+j!#69+!s=,O2!#NJ$!#6_7[!#6a0<!#6aZx!v3-J!#6a%y!v1&yQ8fO2!#AMX!$Ps<!#5#0!#5=0!#@q'2!#57+!s2;O!$%?a!#uW$>!~aJ!%7=[5AQ!$[|/!sdR!#tW;5O6S8!t#0!~y\!$YA'!#yB%!#V|'3S8{!#8PH{!vk$!$~c+!#38S!#Lu7Lf0!$BX$5{Q5|Q!$^Q$6!~#1f4!u#,S8|!#UA%|!#dE%!}yL!#LP,LQ1K!}#+RO2!~#,!s='fefs!}-$f<O8!}0[}!u<-K!}0&~!u5&~!%$t9!sL$90!sL%90!%$t9!sL%!#fX%91!%$tB{!#^2'5Z!#\O%8O!sE,|!#42$!sb9}!sb'g026KQ!$76&!$73'~O!$730!s6$4!s,%jQ1D!s7-O2S92O4S93O4!so,!#_l/f0f2O3S9!#h/%9!#h/&i2_1!$u7$_Q!%'$$!tF&93!ty,!t1$f4fe!%'$$!#`$+!tr'!tl092O6f[O6i2`3Hj'!t'$`i2a2!s2&afb!sn%!s4$!%'j%S95!vG:Q8IO!#jX;Q8S!#_E%96!uP&6!%'m8!t5$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$!%%zO1!%%z[b3Hi!&$D$bi2c2_!vb%c!$`]$n20!t-+2!s/$00i2d2H!%r$$di2e2EB!s2$eQ2DQ6{Q6}!s/$gQ6z!%&a+R!z{$2DQ6hQ6y!%&a+!s>,iQ6x!%&a+!s>,jQ6w!%&a+!s>,kQ6v!%&a+!s>,lQ6u!%&a+!s>,mQ6t!%&a+!s>$S97!sA$nQ6s!sA&6^!sU&oQ6r!s:'_!s:&pQ6q!%&a-6`!%&a'6a!%&a<6|Q6m!%&a+!ta%97O4O4S98!%&d-!$H341gQ6UO!$N]$UO1S99!$N]0!s:$:O1S9;!#hJ%9:!$N]499fQO2S9<O!$N]'!s_$=!$N]2!s<$>Q9=!$N],9<!$N]7UO!$N]:UO!$N]:UO!$N]:UO!$N]:UO!$N]:UO!$N]69>!xN'3S9!u&/8!v9$Q!$NQ3!s<%!$NE7!sA%!$N9+9;Q!$N,D9:!xT'3Q9?!sD%ei2f2H!%U6$f!%+&$3!$M~%Q6bO2S9@!$N%6TQ6d!$Lt%!w~%fRO1!$MM5!s?%!#mH'9A!$MQ+6~Q70Q72Q7!t?$SO1!$GzCQ!#D^8!$nS\!%F:G!#gw,S9B!#B+'9B!#@KHS9!%=0$!#8D'3!#f0$!w`%4UQ46!$nH6S9D!$:x'Q1JfXO1fP!$7xBQ7KQ7NO6S9!&W-,7P!v~3O3S9F!w~&SO1!$7~8!sB%O2S9GO2fRQ9G!$8&;!sm&9!$A~%9FQ!$8-/9H!t[3TO1!$7w-9I!t[&T!t[/!$7{-!sB%O2S9JO2fSQ9J!$3Z59K!t^,TO1Q9I!t^&IQ!$8',9L!{437\Q7]!$5Y%!tW&U!{4%!$621!s?%!{4,M!$668JfVO1!$6#1!s;%!$6'8!sB%O2S9NO2fUQ9N!uS7!%J>'JfWO!t7'W!$2u$!$5|&9!%K4%9PQ!$5|,9Q!$5|77iQ7j!$3d%!tq&Y!um%!$4=1!s?%!um,R!$4A-7mQ7oQ7pQ7qQ7sQ7uQ7wQ7xQ7zQ7|Q7}Q7~Q80Q81Q82Q83Q!$'d489Q8:!$%:%!tV&z!tV%!$%k1!s?%!tV,S!$%o&9T!$%o19TO1S9!$=r%9U!$%o<!sO%VO1S9!%IP%9W!$%o6!sI%X!$%o-9XQ!sZ%!$%L&9!x3$!$%oN8EQ8F!$#E%!up&{!up%!$#v1!s?%!up,Y!$#z&9ZO1S9[!|y'!uU,!$#z:8NQ8P!#}M%!tA&|!tA%!#}~1!s?%!tA,\!#~&&9]!#~&'9^!vR&^!#~&E!va%!%zJ%9_!#~&9!sL%`!sL&`!#~&9!w}%!#i-%9a!#~&8!sF%!s\+fQ9[O1S9!%iw%9b!#~&c!#7}&!#g/,8Y!%h|29c!#W~+!#q3C!#oyf!$V4^!#V,/!#zW+!#`dQ!#`X1L!%/B$Q48Q13f!%/H&3!zn$!&1$&Q4Pf6O2S9dQ7E!#TCM7!#_24!#^I5ofsf~!#^E$!#T;Z9e!tw$D!z9&f!#Nv+!s7%gO2S9h!#^Hb!yd2!$+Y+>!%om49i!yo+!$'xa!$%n$42!#ibJ|!#hR}!$,='!%,eF!$'#,!#v7+!$&Br3f3Q8`!z~%4MQ1?Q4L!'&T$!#3a&9!$Kb%9d!s1$!z}T!$%x2!$%_%J!#fn5S9j!$%iH!$%g'!#vYY!#;o,G!{I&k!u\&kQ9!#fs$!#vV-9TO1Q9h!#vVX!$%[D4=!#v3R57!$iEL!#uUV0!#dF0sO3S9l!#d9G9l!$%]/S9m!{PFt!#gE\!|XHu!#gLe!uv+S9nQ9m!%lYc!}I$S9o!}L7?!$aP%S!$4m%9p!z\&p!&Ow%7!&=h$Af6O2Q!$$}-1S!&C;%9!#~g%9qf6!}lcS9r!}o%9j!}L4!#r1:!$4t+O!$4x/f[!}tdS9!$S+,1J!}w&t!uf&tQ9g!}w$Q!#h11!sM%u!#AW%u!#h19!sL%!$SK%9v!#h19!sL%!&1X%9w!#h1'!#d/<9Z!#FE;gQ9]!#EJ&!&1y%9x!#d/~!#d/~!#d/J!t8$!%i&$!#cz=!x_$d!s+$eQ!#`C:T!#`C,TO!#`C$!wf$y!#`C0!s:$zO1S9{!#`C&z!#`C5y!#`C$|O!#`C'!s_$}!#`C2!s<$~Q9}!#`C-|!#`C7T!#`C;T!#`C;T!#`C;T!#`C;T!#`C;T!#`C8~Q!#`C':0!sX-8!v9$!#`C5z!#`C<z!#`C1{!#`CFz!#`C+:0!sD%e!y'$ff0O1n200212A!y+%211000!s'$i2g2b!y4%g!s+$A!y/6!%Ac-6=O1S:1!x=$=!#4@$aQ6=Q:1O2Q6=!%bN1:!&>,+Q:!x?$D!s-$S:3!yi0!s:%4O1S:5!yi&:4!%@>4:3fMO2S:6!yi+!s_%7!%@>1!s<%8Q:7!yi-:6!yi7!td$!%@>7!s@%!%@>6!s@%!%@>6!s@%!%@>6!s@%!%@>6!s@%!%@>3:8Q!%@>':!&t&-8!v9$Q!%@23!s<%!%?~7!sA%!%?r+:5!%?rE:4Q!%?r':9!yi&i2h1!#po$h!#g,'F!%@'%O2Q6KQ6LQ!%>x'6OQ!%>GB6S!%=;$::Q6S!%=;1:;!yT-;!yT&;O1S:<!yT1!s:$!zW$>!yT'=!#4?4:<f!t8$?!yT,!s_$@!#4?1!s<%AQ:@!yT/?!yT8;!#4?:!s@%!#4?6!s@%!#4?6!s@%!#4?6!s@%!#4?6!s@%!#4?3:A!#4?,B!yT1=!#4?6!s<%!#4?7!sA%!#4?+:>!#4?E:=!#4?,B!sD%f1Q!%<A7::!#m>,!%;>-!#lk+OQ!$xM$7WQ!$vu77[!$ui$!#ex+!$t]07bQ!$rd<7h!$qX$!#cn+!$p^0!#cCd1aQ88!$fu$!#cK+!$ei+:C!#bx1:CO1S:D!#Bh$:D!#bx<!sO%EO1S:F!#A$$:F!#bx6!sI%G!#bx-:GQ!sZ%!#bU&:E!#bxR1aQ8D!$d]$!#c$+!$cQ+:HO1S:I!#bUL1aQ8M!$bE$!#b]+!$a6+:J!#b2':K!ud&K!#b2E!us%L!sX&L!#b29!sL%M!sL&M!#b29!w7%N!w`&N!#b28!sF%!#b2,:IO1S:O!t&&O!#b21!$Um'!t'%P!#Fk+!s7%!ur$RO2eQ!$KP1!sE%S!t[&SQ:PO!#Sx2:CO1Q:RO3eQ!$<R1!sc%T!sc&TQ:Q!sc%q!sL-K!sL&!$dj%:U!#Ic9!sL%!$dj%:V!#Ic9!sL%!#j`%:W!#IcE:H!#Ic=:J!x{'!$e/%:X!#Ic~!#Ic~!#Ic~!#Ic8::!#<J,:!#<J%:O1S:!%+z/!s:&ZO1S:[!#<J&Z!#<J5Y!#<J$\O!#<J'!s_$]!#<J2!s<$^Q:]!#<J-\!#<J7:!#<J;:!#<J;:!#<J;:!#<J;:!#<J;:!#<J8^!#<J,_!sX-8!v9$!#<J5Z!#<J<Z!#<J1[!#<JFZ!#<J,_!sD%!#Ic,Q!$&k8S!#<S,!$&@79EQ!#|r$9KQ!#{E5[!#<K,!#zr09OQ!#y3:h!#<C,!#x`s8!#<;,!#x5+:`!#<;2`O1S:!#re%:a!#<;=!sO$bO1S:c!#3X%c!#<;7!sI$d!#<;/dQ!sZ%!#<;'b!#<;R8D!#<3,!#wb+:eO1S:f!#<3L8M!#<',!#w7+:g!#<'+h!uT&h!#<'F!uc$i!sX&i!#<':!sL$!&bX%:j!#<':!w#$!#gH%:k!#<'9kO!#<'1fO1S:!&mN%:l!#<'1!#q%'!t'%m!#93,!s7$nO2S:o!#<'6!sE$!#aG%:pQ:mO!#<'3`O1Q:oO3eQ!#^i1!sc%!#aQ%:qQ:nO!#<'6!sL$!%3o%:r!#<':!sL$s!sL&s!#<':!sL$!%4,%:t!#<'Fe!#<'>g!x{'!#`W%:u!#^h~!#^h~!#^h~!#^h9S!#^h,S!#^h%SO1S:v!#^h0!s:$wO1S:x!#<'&w!#<'5v!#<'$yO!#^h'!s_$z!#^h2!s<${Q:!'mN,Q:y!#^h7S!#<':!s@%!#^h7S!#<':!s@%!#^h7S!#<':!s@%!#<'4{!#<',|!sX-8!v9$!#<'5w!#<'<w!#<'1x!#<'Fw!#<',|O!#<'2!#^h;!#^bN<O1S:}!x7$<!#^b'<Q:}O2!%xP0100S:~!#Bh,~!#Bh%~O1S;!%|Z/!s:&1O1S;2!yc&;1!#^b4;0fMO2S;3!yc+!s_%4!#^b2!s<$5Q;4!yc-;3!#Bh7~O!#^b:!s@$!#^b7!s@$!#^b7!s@$!#^b7!s@$!#^b7!s@$!#^b3;5!#^b+;!'TZ-8!v9$!#^b4!s<%!#^b7!sA%!#^b+;2!#^bE;1!#^b+;6!yc/h!ycLi2i3Hb!#uH$ii2j3Hb!$Pk$j!y}65h!yC,5h!yC%!s-%!y@-5hO1S;7O!%6M&;7!&HO1;!%?B$DQ;8!&HO';9!yE&;9O1S;:Q!&HO0;9O1Q;:!yB,S;;!sh$;O1O2S;<!yM5!s:$!&HO7!s@%!&HO6!s@%!&HO6!s@%!&HO6!s@%!&HO6!s@%!&HO6!t~%!&HO&;=!yR01C!sF$S;>O1Q!&HC3!s<%!&H77!sA%!&H'/!s9%!&GwC;!&Hl'3Q;=!y_&i2k3Hsl!yf$k!&RP&FQ5v!$T>$!y11fH!$^++H!y/$!s,%!y-$5u!xy&!&IZ&fGO2S;?!y$,@!y$%fH!sB'A!#3F&!sm%!x{/!s8%!s?$!#3B-A!#3B5!sQ$!xr'S;!#bh-!xm$!xt+S;C!xw/!sB%!xv&S;D!xy/!sB%!x&+!'{R-!xs$!xz+S;!'{R-!xu$!x|+S;!&+2,!uI'!sz+!$Ji,5r!xq$S;!'{J,5s!xo$S;J!xr25t!xm$S;K!xp&5u!xk$S;LO2S;MO2S;NO2S;OO2S;PO2S;QO2S;RO2S;SO2S;TO2S;UO2S;V!y4,!w|%!y8+S;WQ;HO2S;XO2Q3IfHQ;?fG!&Mg<Q61Q!&>k,LO2fLQ5}fI!&>_/!&GfN64Q66f0Q5~Q!&91'!&Hw$;!'@#$Q;Y!%TH/!sC$!tF'=fAfBfI!$$F/!&E+I4SQ60fH!&Dk6!$U8$IO1!'Sv+!u5;9CQ!$RW&N!{2%NO1fF!$RWC!sv;7IQ!%gI&NO1fKO2!so[LQ7Mf0Q67fMfJ!t^CO!#;:,!$Nh$!ut/O3S;Z!}z&IO!$O|,!&\s$!&Hf%!sB$O2S;[O2fHQ;[!$T->IO1Q;!'E4%;Z!t6'!#4z-!tX+JO1fIQ14fJ!tX%\!tX&J!tX/I!tX&!s;$!sB$O2S;]O2fIQ;]!tX?JO1Q;\!tX&\!t6'!tV$!#5m0K!#5m+K!#5m$KO!#;u/fK!%K@0!s5$fJO2fJ!#B4+!s]%fJO2S;!$Tn+!sp${fJ!#5p+!s8$!s?$!#5p-!$Tk6LO1fKQ14fL!#:;$S!s;&!v;,K!sz&!s;$!sB$O2S;_O2fKQ;_!v;?M!$Th'MO1!&S9'O3S;`!vP&`!s:'!vP%fN!vU3O!vU,O!vU%O!vU2O!vU1!s5$fNO2fN!vU0O!s<%S;a!vU+!sp${fN!vU,!s8$!&9/%!vU,a!vU$L!uN'@Q23!'Gc$Q!%bn$_!%bn'!sI,!#49$`!#49$!$NC%;b!'MB6a!#4@$!s:$!%be&b!uJ%T!s2+O!%be0!s:&O!$t63!sJ-dO!%bbAe!#Z#';!#\U%;c!#Z#5!sc-`!s~+S;!'L>%;!'L>3!%b\%!t+$S;e!sM&e!sM44ef!&fz%3!s2&!#Y~%!sF$!%bV+!'FT%!#Z#,!'Cu&S;f!t+&f!#Z'/!sP$DfhO1Q5Y!w[0G!%gn+!s2%Q1D!s9%O!'LO,jO!%b>,j!sD$3!sk-Jfk!sk+!s2$Q14!s9%!t:0Kfl!sM%L!s2&!'LO2Q4hf!+FQ%L!s2&!vC1!%b2$n!sI'!s2%Q!'L&@p!xb<gfq!x]'!'P2%;g!#Ya5!#cd1fp!}7,!'40-!}7-p!}7'5IfoO2fo!}-0pO1foO2S;h!s9&J!sg%{fo!}-,!s8$J!u3&!}-+hO2S;i!#dt1;iO1S;j!wF%;j!#dt'd!}22!sO&kO1S;!#`B%;l!#dt'f!sQ'BQ!sI%mO2ef!#`Q$SQ;mQ!sZ%!|]';!xM&!#dtKfq!vU,q!vU%q!vU2q!#4f0!s5$fpO2fp!v^0q!s<%S;n!v^+!sp${fp!v^,!s8$!s?$!v^/nO2S;oO1S;!y+=!u/4!+0v+!%k|$!%l'%!u/-r!u/1!s5$fqO2fqO4S;q!u2-r!s?%S;r!u2+!ss${fq!u2,!s8$!s?$!u2/rO2S;s!#4P+!#bO%;t!#gQE!x@%!#b-%;u!#gQ9!sL%!$C_%;v!#gQ9!y\%!%:s%;w!#gQ8!sF%!#4P,;pO1S;!$CB%;x!$_bm11Q!$_J,!%QWa!&n6$8k!%7ZJ!&^nD!$Yo?j!&8Y0uO3S;y!$Y}J!$OW9y!$OW1!$QAD!tA+O!%PHo1Lf1Q7@!%6[$1HQ11f5Q5!#[?%4!+]/'9qQ!%\&A!%P=@13fx!}/&y!#=w$S;zQ1If!+7m%yO1fxQ1D!s/$afifrfuO9!#I5@!s+$!$Xd73Q1D!{i&{!#l?+!s7%|O2S;}!%['b!$`f,!%@G4!$X-&3Q3h!%@G1!&v|,!&fe{!$U[E!%Mj'!%Z{%;~!$XcG;~Q!&l-9!{eT!%@BF9n!|#G!$Ww'!|%'!$j#_!&gh$!'Md&!#AS'5D!+go/Q1S!+$R$S<0!|/%<0Q<0O!$WG:!$j-:;zQ1G!{c1ifsfuO7!{a[!#Db+!{V%<!#Cy%<1Q;{!#8R$i!#Da'!sI$Q;}!$aGUQ9oQ9r!u9&3Q1J!~$-O2fx!s1&Q1{fx!#;{+!s8$!sQ$O!$YF&!uk$[fifqfu!$d6eJ!um&!#H_%<2Q;|!um%g!sL-K!sL&3!#;1$<3!#yR9!sL%!%?N%<4!#yR9!sL%!%QM$Q<5!%BGBq!#>m'!%@3$!#@>,;qQ7{f2fY!%?;4!st:Q;o!#Ga<Q;s!#?o%<!%?8%<6!#zE~!#zE~!#zEu!+2M$iQ2DQ;VQ;X!s/$BQ;!+[r'!#eO$2!s>$CQ;!+[r'2!s>-DQ;!+[r'3!s>-EQ;R!%>w+!s>,FQ;!+[o'5!s>-GQ;!+[s'6!s>-HQ;O!%>w+!s>$S<7!sA$IQ;N!sA&5r!sU&JQ;M!s:'s!s:&KQ;L!%>w-5t!%>w'5u!%>w<;WQ;H!%>w+!ta%<7!sG&1!#pk0!#ix&Q;@!#oz'<!#p6$JQ<8O1S<9!#oz1<8O1Q<9!#oz,<:Q1DQ<!#:2$<;O!#oz3<;!#oz:!s@%!#oz6!s@%!#oz6!s@%!#oz6!s@%!#oz6!s@%!#oz6!t~%!#iz&<<!s]-8Q1C!sF$S<=!#oz6!s<%!#oz7!sA%!#oz/!s9%!#ozC<=!w|'3Q<<!sD%!#v[$k!#}@U2wQ1DQ2w!wa%>!wa6>!wa%!'H04!s@%!'H06!s@%!'H06!s@%!'H06!s@%!'H06!s@%!'H06!t~%!'H0&<?!wa4>O1S<@O!'H05!s<%!'H07!sA%!'H0/!s9$!'H0D<@Q!'H0'<?!wa/[!waT!+fs'26iO!+fp7<A!wt6A!wt%!+fp4!s@%!+fp6!s@%!+fp6!s@%!+fp6!s@%!+fp6!s@%!+fp6!t~%!+fp&<B!wt4AO1S<CO!+fp5!s<%!+fp7!sA%!+fp/!s9%!+fpC<CQ!+fp'<!$YB%ei2l3Hn!'X#$lf0O1i2m1ri2n1ei2o1nn1!x1$12m!x1%12n1112o!x'%!s+$!&I:$2g027If<f;O2S<D!wq$g0297f<Q<D!tV/1CQ!sF%Cf<!vS%!vP+!+XM%!s=$!to+p3Vai!t8$pi2q6V!'XZ%212qi2r3Vn!sC%ri2s4Vma!+IS$si2t4Vins!s4$ti2u4Vwsz!s4$ui2v3Vb!sA%vi2w4Vstr!s4$wi2x2Hu!v,$xi2y3Hw!'[+$yi2z2H!#>J$zi2{4use!'[#${i2|1!sK%|o").
Qed.

(* [comment removed for export] *)
Lemma slide3_so_inv : forall s have, so_inv s -> ds_w_size s <= 32768 -> have = 2 * ds_w_size s - ds_strstart s ->
  let s3 := fst (st_slide3 s have) in
  let have' := snd (st_slide3 s have) in
  so_inv s3 /\ bits_same s s3 /\ ds_strm s3 = ds_strm s /\ ds_w_size s3 = ds_w_size s
  /\ have' = 2 * ds_w_size s3 - ds_strstart s3 /\ 0 <= have'.
Proof.
  intros s have HV Hws Eh s3 have'. subst s3 have'.
  pose proof (vi_str _ HV) as Vstr. pose proof (vi_bs _ HV) as Vbs. pose proof (vi_ins _ HV) as Vins. pose proof (vi_mat _ HV) as Vmat.
  destruct ((have <? cs_avail_in (ds_strm s)) && (ds_w_size s <=? ds_block_start s)) eqn:Ec.
  - rewrite (st_slide3_true s have Ec). cbv zeta. cbn [fst snd].
    apply Bool.andb_true_iff in Ec. destruct Ec as [_ Ec]. apply Z.leb_le in Ec.
    pose proof (slice_window_bytes s (ds_w_size s) (ds_strstart s - ds_w_size s) HV ltac:(lia) ltac:(lia)) as Hb1.
    unfold sl_fix, bits_same. dsred.
    rewrite wrap32_mod, Z.mod_small by lia.
    destruct (Z.ltb_spec (ds_matches s) 2); dsred; destruct (Z.ltb_spec (ds_strstart s - ds_w_size s) (ds_insert s)); dsred;
      (split; [| repeat split; try reflexivity; lia]);
      (destruct HV; constructor; dsred; try assumption; try lia;
       intros j Hj; apply (arr_upd_bytes _ _ _ (2 * ds_w_size s)); [exact vi_wb | exact Hb1 | exact Hj]).
  - rewrite (st_slide3_false s have Ec). cbn [fst snd]. split; [exact HV|]. unfold bits_same. repeat split; try reflexivity; lia.
Qed.

(* [comment removed for export] *)
Lemma rbw_mid_adler : forall s off n, so_inv s -> 0 < n <= cs_avail_in (ds_strm s) -> 1 <= ds_wrap s ->
  0 <= cs_adler (ds_strm (rbw_mid s off n)) < 2 ^ 64.
Proof.
  intros s off n HV Hn Hw. pose proof (adler_range_upd s n HV Hn Hw) as H.
  unfold rbw_mid. destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]; dsred; exact H.
Qed.

Lemma fillw_so_inv : forall s n, so_inv s -> ds_w_size s <= 32768 -> 0 <= n <= cs_avail_in (ds_strm s) ->
  ds_strstart s + n <= 2 * ds_w_size s ->
  let s4 := st_fillw s n in
  so_inv s4 /\ bits_same s s4 /\ ds_w_size s4 = ds_w_size s.
Proof.
  intros s n HV Hws Hn Hroom s4. subst s4.
  destruct (Z.eq_dec n 0) as [Hz|Hnz].
  { subst n. rewrite st_fillw_0. split; [exact HV|]. unfold bits_same. repeat split; reflexivity. }
  rewrite (st_fillw_eq s s n eq_refl ltac:(lia)).
  pose proof (vi_str _ HV) as Vstr. pose proof (vi_bs _ HV) as Vbs. pose proof (vi_ins _ HV) as Vins.
  pose proof (vi_ni _ HV) as Vni. pose proof (vi_inlen _ HV) as Vinlen. pose proof (vi_wrap _ HV) as Vwr.
  pose proof (slice_input_bytes s (cs_next_in (ds_strm s)) n HV ltac:(lia) ltac:(lia)) as Hb.
  pose proof (ins_add_eq (ds_insert s) n (ds_w_size s) ltac:(lia) ltac:(lia) ltac:(lia)) as [_ Hia].
  pose proof (rbw_mid_adler s (ds_strstart s) n HV ltac:(lia)) as Had.
  revert Had. unfold st_rbw, rbw_mid, bits_same.
  destruct (ds_wrap s =? 1); [| destruct (ds_wrap s =? 2)]; dsred; intros Had;
    (split; [| repeat split; reflexivity]);
    (destruct HV; constructor; dsred; try assumption; try lia; try apply wrap64_range;
     intros j Hj; apply (arr_upd_bytes _ _ _ (2 * ds_w_size s)); [exact vi_wb | exact Hb | exact Hj]).
Qed.

(* [comment removed for export] *)
Lemma tsb_facts : forall s buf len last, 0 <= ds_bi_valid s <= 16 -> 0 <= ds_bi_buf s < 2 ^ 16 ->
  let s1 := tr_stored_block s buf len last in
  ds_pending s1 = ds_pending s + sb_hdr s + len /\ ds_bi_valid s1 = 0 /\ ds_bi_buf s1 = 0
  /\ ds_pending_out s1 = ds_pending_out s /\ ds_strm s1 = ds_strm s /\ ds_lit_bufsize s1 = ds_lit_bufsize s
  /\ ds_block_start s1 = ds_block_start s.
Proof.
  intros s buf len last Hbv Hbb s1. subst s1. rewrite (tr_stored_block_eq s buf len last Hbv Hbb).
  pose proof (sb_hdr_eq' s Hbv) as E.
  unfold tsb_tail, upd4. dsred. repeat split; try reflexivity. lia.
Qed.

(* [comment removed for export] *)
Lemma final_ok_intro : forall s flush, so_inv s -> ds_lit_bufsize s < 2 ^ 16 ->
  ds_pending s = 0 -> ds_pending_out s = 0 -> 0 <= ds_bi_buf s < 2 ^ 16 -> ds_pending_buf_size s = ds_lit_bufsize s * 4 ->
  0 <= cs_avail_out (ds_strm s) ->
  so_final_ok s flush.
Proof.
  intros s flush HV Hlbs Hp Hpo Hbb Hpbs Hao. unfold so_final_ok, so_fp_ok. cbv zeta. intros Hc.
  pose proof (vi_bv _ HV) as Vbv. pose proof (vi_pbs _ HV) as Vpbs. pose proof (vi_to _ HV) as Vto.
  pose proof (sb_hdr_eq s Vbv) as [Eh Hhr].
  destruct (t_have_eq s Vbv ltac:(lia)) as (Eth & Hth & _). rewrite <- Eh in Eth.
  assert (Hfl : 0 <= fin_len s <= t_have s).
  { unfold fin_len, MIN. pose proof (wrap32_range (ds_strstart s - ds_block_start s)). destruct (Z.ltb_spec (t_have s) (wrap32 (ds_strstart s - ds_block_start s))); lia. }
  assert (Hfl2 : sb_hdr s + fin_len s <= ds_pending_buf_size s).
  { rewrite Eth in Hfl. destruct (Z.ltb_spec (ds_pending_buf_size s - sb_hdr s) 65536); lia. }
  pose proof (tsb_facts s (Some (ds_block_start s)) (fin_len s) (fin_last s flush) Vbv Hbb) as F. cbv zeta in F.
  destruct F as (F1 & F2 & F3 & F4 & F5 & F6 & F7).
  revert F1 F2 F3 F4 F5 F6 F7. generalize (tr_stored_block s (Some (ds_block_start s)) (fin_len s) (fin_last s flush)). intros s5 F1 F2 F3 F4 F5 F6 F7.
  rewrite (tr_flush_bits_0 (set_block_start s5 (ds_block_start s5 + fin_len s))) by (dsred; exact F2).
  pose proof (fp_len_eq (set_block_start s5 (ds_block_start s5 + fin_len s)) ltac:(dsred; rewrite F1, Hp; lia) ltac:(dsred; rewrite F5; exact Hao)) as (_ & Hfle & _).
  revert Hfle. unfold BINV. dsred. intros Hfle. rewrite ?F1, ?F2, ?F3, ?F4, ?F5, ?Hp, ?Hpo in Hfle. rewrite ?F1, ?F2, ?F3, ?F4, ?F5, ?Hp, ?Hpo. rewrite Hpbs in Hfl2.
  repeat split; lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Theorem stored_safe_intro : forall s flush, st_entry s -> DWF s -> stored_safe s flush.
Proof.
  intros s flush HE HWF. pose proof HE as [HV Hp Hpo Hbb Hpbs Hao].
  pose proof (wf_wsz _ HWF) as Wws. pose proof (wf_lbs _ HWF) as Wlbs.
  pose proof (vi_ni _ HV) as Vni. pose proof (vi_ai _ HV) as Vai.
  unfold stored_safe. cbv zeta. split; [exact HWF|].
  destruct (loop_TI (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s))) HE ltac:(lia) ltac:(lia))
    as [HLO R]. cbv zeta in R.
  split; [exact HLO|].
  revert R. generalize (snd (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s))))) as last.
  generalize (fst (deflate_stored_loop (Z.to_nat (cs_avail_out (ds_strm s) + 1)) s flush (wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s))))) as sL.
  intros sL last (HTL & SL & BSL & INL & ANL & AIL & AOL & OLL & Hlast & BVL).
  pose proof HTL as [HVL HpL HpoL HbbL HpbsL HaoL].
  pose proof SL as (W1 & W2 & W3 & W4 & _). dsred in W4.
  unfold so_tail_ok. cbv zeta.
  split; [lia|]. split; [exact HVL|]. split; [lia|].
  (* [comment removed for export] *)
  destruct (wupd_so_inv sL (cs_avail_in (ds_strm s) - cs_avail_in (ds_strm sL)) HVL ltac:(rewrite W4; lia) ltac:(lia)) as (HV1 & B1 & ST1 & WS1).
  destruct (hw_st_so_inv (st_wupd sL (cs_avail_in (ds_strm s) - cs_avail_in (ds_strm sL))) HV1 ltac:(rewrite WS1, W4; lia))
    as (HV2 & B2 & ST2 & STR2 & BS2 & WSZ2 & WS2).
  revert HV1 B1 ST1 WS1 HV2 B2 ST2 STR2 BS2 WSZ2 WS2.
  generalize (st_wupd sL (cs_avail_in (ds_strm s) - cs_avail_in (ds_strm sL))). intros s1 HV1 B1 ST1 WS1.
  generalize (hw_st s1). intros s2 HV2 B2 ST2 STR2 BS2 WSZ2 WS2.
  split; [exact HV2|]. intros Hl0.
  pose proof (vi_str _ HV2) as Vstr2. pose proof (vi_bs _ HV2) as Vbs2. pose proof (vi_wsz _ HV2) as Vwsz2.
  assert (Hws2 : ds_w_size s2 <= 32768) by (rewrite WS2, WS1, W4; lia).
  assert (Ehave : wrap32 (ds_window_size s2 - ds_strstart s2) = 2 * ds_w_size s2 - ds_strstart s2).
  { rewrite Vwsz2, wrap32_mod. apply Z.mod_small. lia. }
  rewrite Ehave.
  (* [comment removed for export] *)
  destruct (slide3_so_inv s2 (2 * ds_w_size s2 - ds_strstart s2) HV2 Hws2 eq_refl) as (HV3 & B3 & ST3 & WS3 & Eh3 & Hh3).
  revert HV3 B3 ST3 WS3 Eh3 Hh3.
  generalize (snd (st_slide3 s2 (2 * ds_w_size s2 - ds_strstart s2))) as have'. generalize (fst (st_slide3 s2 (2 * ds_w_size s2 - ds_strstart s2))) as s3.
  intros s3 have' HV3 B3 ST3 WS3 Eh3 Hh3.
  split; [exact HV3|].
  pose proof (vi_ai _ HV3) as Vai3.
  assert (Hfm : 0 <= fmin have' (cs_avail_in (ds_strm s3)) <= have' /\ fmin have' (cs_avail_in (ds_strm s3)) <= cs_avail_in (ds_strm s3)).
  { unfold fmin. destruct (Z.ltb_spec (cs_avail_in (ds_strm s3)) have'); lia. }
  (* [comment removed for export] *)
  destruct (fillw_so_inv s3 (fmin have' (cs_avail_in (ds_strm s3))) HV3 ltac:(rewrite WS3; exact Hws2) ltac:(lia) ltac:(lia)) as (HV4 & B4 & WS4).
  destruct (hw_st_so_inv (st_fillw s3 (fmin have' (cs_avail_in (ds_strm s3)))) HV4 ltac:(rewrite WS4, WS3; exact Hws2))
    as (HV5 & B5 & ST5 & _).
  revert HV4 B4 WS4 HV5 B5 ST5.
  generalize (st_fillw s3 (fmin have' (cs_avail_in (ds_strm s3)))). intros s4 HV4 B4 WS4.
  generalize (hw_st s4). intros s5 HV5 B5 ST5.
  split; [exact HV5|].
  (* [comment removed for export] *)
  destruct B1 as (P1 & PO1 & BV1 & BB1 & LB1 & PBS1 & _ & AO1 & _).
  destruct B2 as (P2 & PO2 & BV2 & BB2 & LB2 & PBS2 & _ & AO2 & _).
  destruct B3 as (P3 & PO3 & BV3 & BB3 & LB3 & PBS3 & _ & AO3 & _).
  destruct B4 as (P4 & PO4 & BV4 & BB4 & LB4 & PBS4 & _ & AO4 & _).
  destruct B5 as (P5 & PO5 & BV5 & BB5 & LB5 & PBS5 & _ & AO5 & _).
  pose proof SL as (_ & LBL & PBSL & _).  dsred in LBL. dsred in PBSL.
  apply final_ok_intro; [exact HV5 | | | | | | ].
  - rewrite LB5, LB4, LB3, LB2, LB1, LBL. lia.
  - rewrite P5, P4, P3, P2, P1. exact HpL.
  - rewrite PO5, PO4, PO3, PO2, PO1. exact HpoL.
  - rewrite BB5, BB4, BB3, BB2, BB1. exact HbbL.
  - rewrite PBS5, PBS4, PBS3, PBS2, PBS1, LB5, LB4, LB3, LB2, LB1. exact HpbsL.
  - rewrite AO5, AO4, AO3, AO2, AO1. lia.
Qed.
