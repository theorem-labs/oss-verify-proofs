(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflSafeE5.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import CompressModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ScanModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import TrSmallModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import GenBitlenModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeZ.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefCompressBlk1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefSendTree3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefSendTree4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefFlushBlk12.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefFlushBlk13.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflFastM.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflFast6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeB5.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import DeflateOverlay.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeFB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeE1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeE2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeE3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeE4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefDeflSafeE5 () := KReplay.lz_vm "#$EAI47Corelib4Init5Logic2eq00!s@,7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit1Z?FlushBlockModel:tfb_branch!t,g>DeflateOverlay5ov_X6!t#v6fb_buf!t$zlenK!wP?2!sD=8positive!sKI3C:!u8e=RefDeflSafeE55!xP$3X6n!y~83and!yai6ZIface3arr!sug<!wN&State>ds_pending!xVk!t-0:!t-,!xX@1!tHt9ds_bi!uKx;!t%%valid!wXxlit_bufsize!u3xsym_nextC56Stdlib6ZArith6BinInt1Z3mul!|eG1!zO~g_out!t-t8ds_level!vwytrategy!v5xblock_start!u3{!t'y9ds_window!t%y_!|7k=Ref!#=N%k136sto_okI!#90y4EMIT!#?Sx8tfb_emi!x9h!#?Q5mb!#<={FEn!#4D;2l!xTh!#<>%7arr_le!t=?!#5w=pow!sC=sub!zMhCompress!xC$3PBB!w={8stat_va!#5lt=ds_static!w2@3ad!#<9h!uS-Z4zsum!{iwscos!y2=6to_nat!#4?j!wr,7N_range!xt{2OP!vLv4nsym!v'sFB7fe_diff!t$u6fe_str!t#u5fe_ws!s~zb!#5qrget!syn9wrap64_idK!#TD:1!|`<>pow_pos_nonneg!#N-74True00!sj<:pow!sf&!tP29Datatypes4list01I4!sj&9micromega:ZM!s1';!t#%!v,$!#VH-!sr80K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp24!sIE2K!vaA!t[J5!t8E7!#T7=N!tV>6option02!xz<8B!v|&!sH6!|O-CZ!sT$Checker_sou!yW?bool00K!sFA1!t@A=!t@0!sR6!|G&4find!#=Nt:!#a-$2_le!t't36tp_op!#?Tt3=tp_stat!#?Z%!#6r68eq_ind_r!#C^<div!sa83notI!z%C!#7t<8leb_spec!sj<8BoolSpec!sl>3leb!{VD1!#;Lm6wrap3!|P79SatDivModCZ_div!#:I%!s,&!va89False_ind!sE86eq_sym!#E}<leb_le!sb<!{qj!#>>-32!#>>4!#;x2!#;<6!#<l:2!#5kC5Psatz06!sOK5!sOK7!sOK!#6O<3nat!sEC1!v+N!#<4F!#:KE5!yH<7div_mod!yi=modulo!sF<=mod_pos_bound!sMAneg!sM25!t|$8PreOmega1Z;div_0_r_!#cQ-!sL5mod!sL'!w{K!#=G>3Pol01!#iD?3!wPF7!#=gH!#@6E3!#G675!~|$00I!#U$t!s3%_state!#]Wh5Trees?tr_stored!#cr$!#UggTrSmall!#^V%sb_tail!t$t6tsb_hA!s~zP!s~t<!s~%!#=r$!#NP73and!#lNi!tG/@!wI'!#lT&!t0tB!y\2_eqK!#fA~!vCi9Send!u6$4upd4!#<hm4parrC!#<c;negb!#AW<eq!#VVn8arr_bl!#hfh!~85lenA!#Jg<prod!#5eu5cstrm!#5]h!yz017nb_view!t$u<upd4_!t,&!#?HM3!tYu=!tY$!#|<n!ua7!#3rm!#cd2ov_W!u,u;!v5'!$$Ni!#`g-s!#`go5wrap8!#3H;4la!#Jfo6wrap16!#EY<shift!#QG<4lno!#4,t:!#>=$_len!ubn;!#tP%!wx$!#5-;and!#fzsin!syh:Bit!#tk$25sb_!s{i!$'U0Buf!#~=k!w='!{8$!#XE%!x<rget!x<$!#W8<t!#<|=max!xv<9andb_prop!#UH=tb_!#zs=8max!#YK6!#ki%or!#g}G6!#`:A2!vrn<!vr'!#?;j!s~/len!s~l!#8+0@!#:3-_buf".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma static_ltree_dl_hi : forall c, 256 <= c -> 0 <= arr_get static_ltree_dl c <= 8.
Proof.
  intros c Hc. destruct (Z_lt_le_dec c 288) as [Hc'|Hc'].
  - assert (R : forallb (fun k => (0 <=? arr_get static_ltree_dl (256 + Z.of_nat k)) && (arr_get static_ltree_dl (256 + Z.of_nat k) <=? 8)) (seq 0 32) = true) by (vm_compute; reflexivity).
    rewrite forallb_forall in R. specialize (R (Z.to_nat (c - 256)) ltac:(apply in_seq; lia)).
    replace (256 + Z.of_nat (Z.to_nat (c - 256))) with c in R by lia.
    apply andb_prop in R. destruct R as [R1 R2]. apply Z.leb_le in R1. apply Z.leb_le in R2. lia.
  - pose proof (static_ltree_dl_bound c). rewrite arr_get_oob in * by (change (arr_len static_ltree_dl) with 288; lia).
    change (arr_dflt static_ltree_dl c) with 0 in *. lia.
Qed.

Lemma stree_Len_TL_END : stree_Len TL END_BLOCK = 7.
Proof. reflexivity. Qed.
Lemma xbits_TL_lit : forall c, c <= 256 -> xbits TL c = 0.
Proof. intros c Hc. unfold xbits. cbn [sd_extra_base]. unfold LITERALS. replace (256 + 1 <=? c) with false by (symmetry; apply Z.leb_gt; lia). reflexivity. Qed.
Lemma xbits_TL_END : xbits TL END_BLOCK = 0.
Proof. apply xbits_TL_lit. unfold END_BLOCK. lia. Qed.
Lemma xbits_TL_len : forall lc, xbits TL (arr_get length_code_a lc + LITERALS + 1) = arr_get extra_lbits_a (arr_get length_code_a lc).
Proof.
  intros lc. unfold xbits. cbn [sd_extra_base sd_extra_bits]. pose proof (length_code_bound lc).
  replace (LITERALS + 1 <=? arr_get length_code_a lc + LITERALS + 1) with true by (symmetry; apply Z.leb_le; lia).
  f_equal. lia.
Qed.
Lemma xbits_TD : forall d, 0 <= d -> xbits TD d = arr_get extra_dbits_a d.
Proof. intros d Hd. unfold xbits. cbn [sd_extra_base sd_extra_bits]. replace (0 <=? d) with true by (symmetry; apply Z.leb_le; lia). rewrite Z.sub_0_r. reflexivity. Qed.

Section Syms.
Variable s : deflate_state.
Hypothesis OP : overlay_pre s.
Let N := nsym s.
Let FL := ds_dyn_ltree_fc s.
Let FD := ds_dyn_dtree_fc s.

Lemma N_range : 0 <= N <= ds_lit_bufsize s - 1.
Proof. exact (op_nsym _ OP). Qed.

Lemma sym_codes : forall j, 0 <= j < N ->
  0 <= sym_lcode s j < L_CODES /\ 0 <= sym_lc s (3 * j) < 256 /\ 0 <= sym_dist s (3 * j) <= 32768
  /\ (sym_isdist s j = false -> sym_lcode s j < 256)
  /\ (sym_isdist s j = true -> 256 < sym_lcode s j /\ 0 <= sym_dcode s j < D_CODES /\ 1 <= sym_dist s (3 * j)).
Proof.
  intros j Hj. pose proof (op_syms _ OP j Hj) as [A B]. unfold sym_lcode, sym_isdist, sym_dcode, L_CODES, D_CODES, LITERALS.
  pose proof (length_code_bound (sym_lc s (3 * j))). pose proof (dist_code_bound (sym_dist s (3 * j) - 1)). pose proof (dist_code_bound (256 + Z.shiftr (sym_dist s (3 * j) - 1) 7)).
  destruct (Z.eqb_spec (sym_dist s (3 * j)) 0); cbn [negb].
  - split; [lia|]. split; [lia|]. split; [lia|]. split; [intros _; lia | intros X; discriminate X].
  - split; [lia|]. split; [lia|]. split; [lia|]. split; [intros X; discriminate X|]. intros _. split; [lia|]. split; [|lia].
    unfold d_code. destruct (_ <? 256); lia.
Qed.

Lemma fubini_L : forall g : Z -> Z,
  zsum (fun c => arr_get FL c * g c) 0 (Z.to_nat L_CODES) = zsum (fun j => g (sym_lcode s j)) 0 (Z.to_nat N) + g END_BLOCK.
Proof.
  intros g. destruct (op_hist _ OP) as (HL & _ & _). pose proof N_range as RN.
  transitivity (zsum (fun c => zsum (fun j => zind (sym_lcode s j =? c) * g c) 0 (Z.to_nat N) + zind (c =? END_BLOCK) * g c) 0 (Z.to_nat L_CODES)).
  - apply zsum_ext. intros c Hc. subst FL. rewrite (HL c ltac:(lia)). fold N. rewrite Z.mul_add_distr_r. f_equal. rewrite Z.mul_comm, <- zsum_scale. apply zsum_ext. intros; lia.
  - rewrite zsum_add. rewrite (zsum_swap (fun c j => zind (sym_lcode s j =? c) * g c)). f_equal.
    + apply zsum_ext. intros j Hj. pose proof (sym_codes j ltac:(lia)) as (A & _).
      rewrite (zsum_single (fun c => zind (sym_lcode s j =? c) * g c) 0 (Z.to_nat L_CODES) (sym_lcode s j)); [| lia |].
      * rewrite Z.eqb_refl. cbn [zind]. lia.
      * intros i Hi Ni. replace (sym_lcode s j =? i) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
    + rewrite (zsum_single (fun c => zind (c =? END_BLOCK) * g c) 0 (Z.to_nat L_CODES) END_BLOCK); [| unfold END_BLOCK, L_CODES; lia |].
      * rewrite Z.eqb_refl. cbn [zind]. lia.
      * intros i Hi Ni. replace (i =? END_BLOCK) with false by (symmetry; apply Z.eqb_neq; exact Ni). reflexivity.
Qed.

Lemma fubini_D : forall h : Z -> Z,
  zsum (fun d => arr_get FD d * h d) 0 (Z.to_nat D_CODES) = zsum (fun j => zind (sym_isdist s j) * h (sym_dcode s j)) 0 (Z.to_nat N).
Proof.
  intros h. destruct (op_hist _ OP) as (_ & HD & _). pose proof N_range as RN.
  transitivity (zsum (fun d => zsum (fun j => zind (sym_isdist s j && (sym_dcode s j =? d)) * h d) 0 (Z.to_nat N)) 0 (Z.to_nat D_CODES)).
  - apply zsum_ext. intros d Hd. subst FD. rewrite (HD d ltac:(lia)). fold N. rewrite Z.mul_comm, <- zsum_scale. apply zsum_ext. intros; lia.
  - rewrite (zsum_swap (fun d j => zind (sym_isdist s j && (sym_dcode s j =? d)) * h d)).
    apply zsum_ext. intros j Hj. pose proof (sym_codes j ltac:(lia)) as (_ & _ & _ & _ & M).
    destruct (sym_isdist s j); cbn [andb zind].
    + destruct (M eq_refl) as (_ & Rd & _).
      rewrite (zsum_single (fun d => zind (sym_dcode s j =? d) * h d) 0 (Z.to_nat D_CODES) (sym_dcode s j)); [| lia |].
      * rewrite Z.eqb_refl. cbn [zind]. lia.
      * intros i Hi Ni. replace (sym_dcode s j =? i) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
    + rewrite zsum_0 by (intros; lia). lia.
Qed.

Lemma data_by_syms : forall (LD DD : Z -> Z),
  zsum (fun c => arr_get FL c * (LD c + xbits TL c)) 0 (Z.to_nat L_CODES)
  + zsum (fun d => arr_get FD d * (DD d + xbits TD d)) 0 (Z.to_nat D_CODES)
  = zsum (fun j => if sym_isdist s j then LD (sym_lcode s j) + sym_xl s j + DD (sym_dcode s j) + sym_xd s j else LD (sym_lcode s j)) 0 (Z.to_nat N)
    + LD END_BLOCK.
Proof.
  intros LD DD. rewrite (fubini_L (fun c => LD c + xbits TL c)), (fubini_D (fun d => DD d + xbits TD d)), xbits_TL_END.
  rewrite Z.add_0_r. rewrite <- Z.add_assoc, (Z.add_comm (LD END_BLOCK)), Z.add_assoc. f_equal.
  rewrite <- zsum_add. apply zsum_ext. intros j Hj. pose proof (sym_codes j ltac:(pose proof N_range; lia)) as (A & B & C & Lit & M).
  destruct (sym_isdist s j) eqn:ISD; cbn [zind].
  - destruct (M eq_refl) as (Rl & Rd & Rdist). unfold sym_xl, sym_xd. rewrite xbits_TD by lia.
    unfold sym_lcode in *. unfold sym_isdist in ISD. destruct (sym_dist s (3 * j) =? 0); [discriminate|]. rewrite xbits_TL_len. lia.
  - rewrite xbits_TL_lit by (pose proof (Lit eq_refl); lia). lia.
Qed.

Corollary data_dyn : forall (LDa DDa : arr),
  zsum (fun c => arr_get FL c * (arr_get LDa c + xbits TL c)) 0 (Z.to_nat L_CODES)
  + zsum (fun d => arr_get FD d * (arr_get DDa d + xbits TD d)) 0 (Z.to_nat D_CODES)
  = zsum (dcost LDa DDa s) 0 (Z.to_nat N) + arr_get LDa END_BLOCK.
Proof. intros. rewrite (data_by_syms (arr_get LDa) (arr_get DDa)). reflexivity. Qed.

Lemma scost_bound : forall j, 0 <= j < N -> 0 <= scost s j <= 31.
Proof.
  intros j Hj. pose proof (sym_codes j Hj) as (A & B & C & Lit & M). unfold scost, dcost, sym_xl, sym_xd.
  destruct (sym_isdist s j) eqn:ISD.
  - destruct (M eq_refl) as (Rl & Rd & Rdist). pose proof (static_ltree_dl_hi (sym_lcode s j) ltac:(lia)).
    pose proof (static_dtree_dl_bound (sym_dcode s j)). pose proof (extra_lbits_bound (arr_get length_code_a (sym_lc s (3 * j)))).
    pose proof (extra_dbits_bound (sym_dcode s j)). lia.
  - pose proof (static_ltree_dl_bound (sym_lcode s j)). lia.
Qed.

Lemma scost_sum_bound : 0 <= zsum (scost s) 0 (Z.to_nat N) <= 31 * N.
Proof.
  pose proof N_range. pose proof (zsum_bound (scost s) 0 (Z.to_nat N) 31 ltac:(lia) ltac:(intros; apply scost_bound; lia)). lia.
Qed.

Lemma static_by_syms :
  zsum (fun c => arr_get FL c * (stree_Len TL c + xbits TL c)) 0 (Z.to_nat L_CODES)
  + zsum (fun d => arr_get FD d * (stree_Len TD d + xbits TD d)) 0 (Z.to_nat D_CODES)
  = zsum (scost s) 0 (Z.to_nat N) + 7.
Proof.
  rewrite (data_by_syms (stree_Len TL) (stree_Len TD)), stree_Len_TL_END. f_equal.
Qed.
End Syms.

Lemma ov_mb_eq : forall s, ov_mb s = tfb_mb (ov_X5 s).
Proof. reflexivity. Qed.

Lemma branch1_lt : forall X6 buf len,
  0 <= ds_opt_len X6 < 2 ^ 40 -> 0 <= ds_static_len X6 < 2 ^ 40 ->
  tfb_branch X6 buf len = 1 -> ds_opt_len X6 < ds_static_len X6.
Proof.
  intros X6 buf len HO HS. unfold tfb_branch. rewrite (wrap64_id (ds_opt_len X6 + 3 + 7)), (wrap64_id (ds_static_len X6 + 3 + 7)) by lia.
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  destruct (Z.leb_spec ((ds_static_len X6 + 3 + 7) / 8) ((ds_opt_len X6 + 3 + 7) / 8)); cbn [orb].
  - destruct (_ && _); [discriminate|]. rewrite Z.eqb_refl. discriminate.
  - destruct (ds_strategy X6 =? Z_FIXED); [destruct (_ && _); [discriminate|]; rewrite Z.eqb_refl; discriminate|].
    destruct (_ && _); [discriminate|]. intros _. Z.to_euclidean_division_equations; lia.
Qed.

Lemma branch2_le : forall X6 buf len,
  0 <= ds_opt_len X6 < 2 ^ 40 -> 0 <= ds_static_len X6 < 2 ^ 40 -> 0 <= len < 2 ^ 40 ->
  tfb_branch X6 buf len = 2 -> len + 4 <= (ds_static_len X6 + 10) / 8 /\ buf <> None.
Proof.
  intros X6 buf len HO HS HL. unfold tfb_branch. rewrite (wrap64_id (ds_opt_len X6 + 3 + 7)), (wrap64_id (ds_static_len X6 + 3 + 7)), (wrap64_id (len + 4)) by lia.
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  replace (ds_static_len X6 + 3 + 7) with (ds_static_len X6 + 10) by lia. replace (ds_opt_len X6 + 3 + 7) with (ds_opt_len X6 + 10) by lia.
  set (ol' := if ((ds_static_len X6 + 10) / 8 <=? (ds_opt_len X6 + 10) / 8) || (ds_strategy X6 =? Z_FIXED) then (ds_static_len X6 + 10) / 8 else (ds_opt_len X6 + 10) / 8).
  assert (ol' <= (ds_static_len X6 + 10) / 8).
  { subst ol'. destruct (Z.leb_spec ((ds_static_len X6 + 10) / 8) ((ds_opt_len X6 + 10) / 8)); cbn [orb]; [lia|]. destruct (_ =? _); lia. }
  destruct (Z.leb_spec (len + 4) ol'); cbn [andb].
  - destruct buf as [bz|]; cbn [is_some].
    + intros _. split; [lia|]. intros X. discriminate X.
    + destruct ((ds_static_len X6 + 10) / 8 =? ol'); intros X; discriminate X.
  - destruct ((ds_static_len X6 + 10) / 8 =? ol'); intros X; discriminate X.
Qed.

Lemma branch_cases : forall X6 buf len, tfb_branch X6 buf len = 0 \/ tfb_branch X6 buf len = 1 \/ tfb_branch X6 buf len = 2.
Proof. intros. unfold tfb_branch. cbv zeta. destruct (_ && _); [lia|]. match goal with |- context [if ?c then 0 else 1] => destruct c end; lia. Qed.

Lemma hi_ok_ov : forall P s buf len last,
  hi_ok P s buf len last <->
  (bt_safe (ov_X0 s) TL /\ bt_safe (ov_X1 s) TD
   /\ (0 <= ds_l_max_code (ov_X2 s) /\ ds_l_max_code (ov_X2 s) + 1 < 573) /\ (forall i, 0 <= i <= ds_l_max_code (ov_X2 s) -> 0 <= Len (ov_X2 s) TL i <= 15)
   /\ (forall i, 0 <= i < 573 -> 0 <= arr_get (tree_dl (ov_X2 s) TL) i < 65536)
   /\ (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc (ov_X2 s)) i < 65536)
   /\ (0 <= ds_d_max_code (ov_X3 s) /\ ds_d_max_code (ov_X3 s) + 1 < 61) /\ (forall i, 0 <= i <= ds_d_max_code (ov_X3 s) -> 0 <= Len (ov_X3 s) TD i <= 15)
   /\ (forall i, 0 <= i < 61 -> 0 <= arr_get (tree_dl (ov_X3 s) TD) i < 65536)
   /\ (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc (ov_X3 s)) i < 65536)
   /\ bt_safe (ov_X4 s) TB
   /\ ((forall i, 0 <= i < 19 -> 0 <= arr_get (ds_bl_tree_dl (ov_X5 s)) i < 16)
       /\ (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_dl (ov_X5 s)) i < 65536))
   /\ 0 <= ds_opt_len (ov_X5 s) < 2 ^ 63 /\ 0 <= ds_static_len (ov_X5 s) < 2 ^ 63 /\ 0 <= ds_strategy (ov_X5 s) <= 4
   /\ match tfb_branch (ov_X6 s) buf len with
      | 0 => stat_ok P last (ov_X6 s)
      | 1 => RefFlushBlk12.dyn_ok P last (ov_X6 s) (ov_mb s)
      | _ => sto_ok P (ov_X6 s) buf len last
      end).
Proof.
  intros P s buf len last. unfold hi_ok, ov_X6, ov_mb, ov_X5, ov_X4, ov_X3, ov_X2, ov_X1, ov_X0. cbv zeta.
  split; intros H; exact H.
Qed.

Lemma tfb_pre_ov : forall s buf len last, 0 < ds_level s ->
  tfb_pre s buf len last = tfb_emit (tfb_branch (ov_X6 s) buf len) (ov_X6 s) (ov_mb s) buf len last.
Proof.
  intros s buf len last HL. unfold tfb_pre. replace (0 <? ds_level s) with true by (symmetry; apply Z.ltb_lt; exact HL).
  cbv zeta. rewrite <- ov_X6_tfb, <- ov_X5_tfb, <- ov_mb_eq. reflexivity.
Qed.

Lemma clen_bl_calls : forall X r n, clen (bl_calls X r n) = 3 * Z.of_nat n.
Proof. intros X r n. revert r. induction n as [|n IH]; intros r; cbn [bl_calls clen]; [lia|]. rewrite IH. lia. Qed.
Lemma bl_calls_lens : forall X r n, Forall (fun c => 0 <= snd c <= 16) (bl_calls X r n).
Proof. intros X r n. revert r. induction n as [|n IH]; intros r; cbn [bl_calls]; constructor; [cbn; lia | apply IH]. Qed.

Section Header.
Variable X6 : deflate_state.
Variable last : Z.
Variable mb : Z.
Variable PBL : Z.
Let lmax := ds_l_max_code X6.
Let dmax := ds_d_max_code X6.
Hypothesis Hmb : 0 <= mb <= 18.
Hypothesis Hlast : 0 <= last <= 1.
Hypothesis Hp0 : ds_pending X6 = 0.
Hypothesis Hbv : 0 <= ds_bi_valid X6 <= 16.
Hypothesis Hbb : 0 <= ds_bi_buf X6 < 2 ^ 16.
Hypothesis Hpbl : arr_len (ds_pending_buf X6) = PBL.
Hypothesis Hpbb : PBB X6.
Hypothesis HLD : forall i, 0 <= i <= lmax -> 0 <= Len X6 TL i <= 15.
Hypothesis HDD : forall i, 0 <= i <= dmax -> 0 <= Len X6 TD i <= 15.
Hypothesis HBD : forall x, 0 <= x < 19 -> 0 <= Len X6 TB x <= 7.
Hypothesis Hlmax : 0 <= lmax.
Hypothesis Hdmax : 0 <= dmax.

Definition hX11 : deflate_state := sbs_run X6 (hd_calls last X6 mb).
Definition hX12 : deflate_state := send_tree hX11 TL lmax.
Definition hX13 : deflate_state := send_tree hX12 TD dmax.

Definition hcost : Z := 17 + 3 * (mb + 1) + TDcost (fun x => Len X6 TB x) (fun i => Len X6 TL i) lmax + TDcost (fun x => Len X6 TB x) (fun i => Len X6 TD i) dmax.

Lemma hd_calls_clen : clen (hd_calls last X6 mb) = 17 + 3 * (mb + 1) /\ Forall (fun c => 0 <= snd c <= 16) (hd_calls last X6 mb).
Proof.
  unfold hd_calls. cbn [clen]. rewrite clen_bl_calls. split; [lia|].
  repeat (constructor; [cbn; lia|]). apply bl_calls_lens.
Qed.

Record HDR (y : deflate_state) (w : Z) : Prop := {
  hd_nb : nb_view y = nb_view X6;
  hd_W : ov_W y = ds_bi_valid X6 + w;
  hd_bv : 0 <= ds_bi_valid y <= 16;
  hd_bb : 0 <= ds_bi_buf y < 2 ^ 16;
  hd_pbl : arr_len (ds_pending_buf y) = PBL;
  hd_pend : 0 <= ds_pending y;
  hd_pbb : PBB y;
  hd_prist : forall i, ds_pending y <= i -> arr_get (ds_pending_buf y) i = arr_get (ds_pending_buf X6) i }.

Lemma HDR_X6 : HDR X6 0.
Proof.
  constructor.
  - reflexivity.
  - unfold ov_W. rewrite Hp0. lia.
  - exact Hbv.
  - exact Hbb.
  - exact Hpbl.
  - rewrite Hp0. lia.
  - exact Hpbb.
  - intros; reflexivity.
Qed.

Lemma TDcost_nonneg_L : 0 <= TDcost (fun x => Len X6 TB x) (fun i => Len X6 TL i) lmax.
Proof.
  rewrite TDcost_cnt by apply HLD. apply zsum_nonneg. intros x Hx.
  pose proof (TDcnt_nonneg (fun i => Len X6 TL i) lmax x). pose proof (HBD x Hx). pose proof (extra_blbits_bound x). nia.
Qed.
Lemma TDcost_nonneg_D : 0 <= TDcost (fun x => Len X6 TB x) (fun i => Len X6 TD i) dmax.
Proof.
  rewrite TDcost_cnt by apply HDD. apply zsum_nonneg. intros x Hx.
  pose proof (TDcnt_nonneg (fun i => Len X6 TD i) dmax x). pose proof (HBD x Hx). pose proof (extra_blbits_bound x). nia.
Qed.

Lemma HDR_X11 : HDR hX11 (17 + 3 * (mb + 1)) /\ (ds_bi_valid X6 + hcost <= 8 * PBL -> sbs_ok PBL X6 (hd_calls last X6 mb)).
Proof.
  destruct HDR_X6 as [NB W BV BB PL PE PB PR]. destruct hd_calls_clen as [CL LL]. pose proof TDcost_nonneg_L. pose proof TDcost_nonneg_D.
  unfold hX11. split.
  - constructor.
    + rewrite sbs_nb_view. exact NB.
    + rewrite sbs_W, W, CL. lia.
    + apply sbs_biv; assumption.
    + apply sbs_bib; assumption.
    + rewrite sbs_pbl. exact PL.
    + pose proof (sbs_pending_mono (hd_calls last X6 mb) X6). lia.
    + apply sbs_PBB. exact PB.
    + intros i Hi. rewrite sbs_frame by lia. apply PR. pose proof (sbs_pending_mono (hd_calls last X6 mb) X6). lia.
  - intros HW. apply sbs_ok_of_bound; [exact BV | exact LL |]. rewrite W, CL. unfold hcost in HW. lia.
Qed.

Lemma HDR_X13 : HDR hX13 hcost /\ HDR hX12 (17 + 3 * (mb + 1) + TDcost (fun x => Len X6 TB x) (fun i => Len X6 TL i) lmax)
  /\ (ds_bi_valid X6 + hcost <= 8 * PBL -> send_tree_safe PBL hX11 TL lmax /\ send_tree_safe PBL hX12 TD dmax).
Proof.
  destruct HDR_X11 as [[NB W BV BB PL PE PB PR] _]. pose proof TDcost_nonneg_L. pose proof TDcost_nonneg_D.
  pose proof (nb_view_facts _ _ NB) as (_ & _ & _ & _ & _ & _ & Vfc & Vdl & _).
  assert (EL11 : forall t i, Len hX11 t i = Len X6 t i) by (intros; unfold Len; rewrite Vdl; reflexivity).
  pose proof (send_tree_facts (fun i => Len X6 TL i) (fun x => Len X6 TB x) hX11 TL lmax
                (fun i => EL11 TL i) (fun x => EL11 TB x) HLD ltac:(intros x Hx; pose proof (HBD x Hx); lia) BV) as F12.
  cbv zeta in F12. fold hX12 in F12. destruct F12 as (W12 & NB12 & BV12 & PL12 & PM12 & FR12 & PB12 & BB12 & OK12).
  pose proof (nb_view_facts _ _ NB12) as (_ & _ & _ & _ & _ & _ & Vfc12 & Vdl12 & _).
  assert (EL12 : forall t i, Len hX12 t i = Len X6 t i) by (intros; unfold Len; rewrite Vdl12, Vdl; reflexivity).
  pose proof (send_tree_facts (fun i => Len X6 TD i) (fun x => Len X6 TB x) hX12 TD dmax
                (fun i => EL12 TD i) (fun x => EL12 TB x) HDD ltac:(intros x Hx; pose proof (HBD x Hx); lia) BV12) as F13.
  cbv zeta in F13. fold hX13 in F13. destruct F13 as (W13 & NB13 & BV13 & PL13 & PM13 & FR13 & PB13 & BB13 & OK13).
  split; [| split].
  - constructor.
    + rewrite NB13, NB12. exact NB.
    + rewrite W13, W12, W. unfold hcost. lia.
    + exact BV13.
    + apply BB13. apply BB12. exact BB.
    + rewrite PL13, PL12. exact PL.
    + lia.
    + apply PB13. apply PB12. exact PB.
    + intros i Hi. rewrite FR13 by lia. rewrite FR12 by lia. apply PR. lia.
  - constructor.
    + rewrite NB12. exact NB.
    + rewrite W12, W. lia.
    + exact BV12.
    + apply BB12. exact BB.
    + rewrite PL12. exact PL.
    + lia.
    + apply PB12. exact PB.
    + intros i Hi. rewrite FR12 by lia. apply PR. lia.
  - intros HW. unfold hcost in HW. split.
    + unfold send_tree_safe, RefSendTree4.OK, RefSendTree3.cnts0. replace (lmax + 1 - 0) with (lmax + 1) by lia.
      pose proof (OK12 PBL ltac:(lia)) as OK. unfold cnts0 in OK. exact OK.
    + unfold send_tree_safe, RefSendTree4.OK, RefSendTree3.cnts0. replace (dmax + 1 - 0) with (dmax + 1) by lia.
      pose proof (OK13 PBL ltac:(lia)) as OK. unfold cnts0 in OK. exact OK.
Qed.

Lemma emit1_eq : forall bf ln, tfb_emit 1 X6 mb bf ln last
  = compress_block hX13 (ds_dyn_ltree_fc hX13) (ds_dyn_ltree_dl hX13) (ds_dyn_dtree_fc hX13) (ds_dyn_dtree_dl hX13).
Proof.
  intros bf ln. unfold tfb_emit. cbn [Z.eqb Pos.eqb]. cbv zeta.
  rewrite send_all_trees_eq by lia. unfold hX13, hX12, hX11, hd_calls, sat_calls.
  set (s7 := send_bits X6 (Z.shiftl DYN_TREES 1 + last) 3).
  pose proof (nb_view_facts _ _ (send_bits_nb_view X6 (Z.shiftl DYN_TREES 1 + last) 3)) as (_ & _ & _ & _ & _ & _ & Vfc & Vdl & VL & VD & _).
  fold s7 in Vfc, Vdl, VL, VD. rewrite VL, VD. subst lmax dmax.
  replace (ds_l_max_code X6 + 1 - 257) with (ds_l_max_code X6 - 256) by lia.
  replace (ds_d_max_code X6 + 1 - 1) with (ds_d_max_code X6) by lia.
  replace (ds_l_max_code X6 + 1 - 1) with (ds_l_max_code X6) by lia.
  replace (mb + 1 - 4) with (mb - 3) by lia.
  rewrite (bl_calls_ext X6 s7) by (intros; unfold Len; rewrite Vdl; reflexivity).
  change (Z.shiftl DYN_TREES 1 + last) with (4 + last) in s7. subst s7. cbn [sbs_run app]. reflexivity.
Qed.

Lemma dyn_ok_intro :
  BINV PBL X6 -> sbs_ok PBL X6 (hd_calls last X6 mb) ->
  (0 <= lmax /\ lmax + 1 < 573) -> (0 <= dmax /\ dmax + 1 < 61) ->
  ((forall i, 0 <= i < 19 -> 0 <= arr_get (ds_bl_tree_dl X6) i < 16) /\ (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_dl X6) i < 65536)) ->
  (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc X6) i < 65536) ->
  (forall i, 0 <= i <= lmax -> 0 <= Len X6 TL i <= 15) ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_dl X6) i < 65536) ->
  (forall i, 0 <= i <= dmax -> 0 <= Len X6 TD i <= 15) ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_dl X6) i < 65536) ->
  send_tree_safe PBL hX11 TL lmax -> send_tree_safe PBL hX12 TD dmax ->
  compress_block_ok PBL hX13 (ds_dyn_ltree_fc X6) (ds_dyn_ltree_dl X6) (ds_dyn_dtree_fc X6) (ds_dyn_dtree_dl X6) ->
  (forall i, 0 <= i < 286 -> 0 <= arr_get (ds_dyn_ltree_fc X6) i < 65536) ->
  (forall i, 0 <= i < 30 -> 0 <= arr_get (ds_dyn_dtree_fc X6) i < 65536) ->
  compress_lens_ok hX13 (ds_dyn_ltree_fc X6) (ds_dyn_ltree_dl X6) (ds_dyn_dtree_fc X6) (ds_dyn_dtree_dl X6) ->
  (0 <= ds_sym_next X6 /\ ds_sym_next X6 + 3 < 2 ^ 31) -> 0 <= ds_lit_bufsize X6 < 2 ^ 32 ->
  RefFlushBlk12.dyn_ok PBL last X6 mb.
Proof.
  intros. unfold RefFlushBlk12.dyn_ok, hX13, hX12, hX11 in *. subst lmax dmax. cbv zeta.
  repeat (split; [assumption|]). assumption.
Qed.
End Header.

Lemma init_block_eq : forall y,
  init_block y =
  set_matches (set_sym_next (set_static_len (set_opt_len
    (set_tree_fc (set_bl_tree_fc (set_dyn_dtree_fc (set_dyn_ltree_fc y (arr_fill (ds_dyn_ltree_fc y) 0 L_CODES 0))
                                                    (arr_fill (ds_dyn_dtree_fc y) 0 D_CODES 0))
                                  (arr_fill (ds_bl_tree_fc y) 0 BL_CODES 0))
       TL (arr_set (arr_fill (ds_dyn_ltree_fc y) 0 L_CODES 0) END_BLOCK (wrap16 1))) 0) 0) 0) 0.
Proof. intros y. unfold init_block, set_Freq, Freq. destruct y; reflexivity. Qed.

Record IB (y y' : deflate_state) : Prop := {
  ib_pb : ds_pending_buf y' = ds_pending_buf y;
  ib_pend : ds_pending y' = ds_pending y;
  ib_bb : ds_bi_buf y' = ds_bi_buf y;
  ib_bv : ds_bi_valid y' = ds_bi_valid y;
  ib_lbs : ds_lit_bufsize y' = ds_lit_bufsize y;
  ib_po : ds_pending_out y' = ds_pending_out y;
  ib_strm : ds_strm y' = ds_strm y;
  ib_nt : nt_view y' = nt_view (set_matches (set_sym_next y 0) 0);
  ib_sn : ds_sym_next y' = 0;
  ib_matches : ds_matches y' = 0;
  ib_ol : ds_opt_len y' = 0;
  ib_sl : ds_static_len y' = 0;
  ib_L : tree_lens y -> forall c, 0 <= c < L_CODES -> arr_get (ds_dyn_ltree_fc y') c = zind (c =? END_BLOCK);
  ib_D : tree_lens y -> forall d, 0 <= d < D_CODES -> arr_get (ds_dyn_dtree_fc y') d = 0;
  ib_B : tree_lens y -> forall b, 0 <= b < BL_CODES -> arr_get (ds_bl_tree_fc y') b = 0;
  ib_fcT : (forall t i, 0 <= arr_get (tree_fc y t) i < 65536) -> forall t i, 0 <= arr_get (tree_fc y' t) i < 65536;
  ib_dl : forall t, tree_dl y' t = tree_dl y t;
  ib_depth : ds_depth y' = ds_depth y;
  ib_blc : ds_bl_count y' = ds_bl_count y;
  ib_tl : tree_lens y -> tree_lens y' }.

Lemma fill0_get : forall (a : arr) n i, 0 <= i < n -> n <= arr_len a -> arr_get (arr_fill a 0 n 0) i = 0.
Proof.
  intros a n i Hi Hn. rewrite arr_get_fill. unfold arr_inb.
  replace ((0 <=? i) && (i <? 0 + Z.max 0 n) && ((0 <=? i) && (i <? arr_len a))) with true; [reflexivity|].
  symmetry. rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt. lia.
Qed.
Lemma fill0_typed : forall (a : arr) n i, (forall j, 0 <= arr_get a j < 65536) -> 0 <= arr_get (arr_fill a 0 n 0) i < 65536.
Proof. intros a n i H. rewrite arr_get_fill. destruct (_ && _); [lia | apply H]. Qed.

Lemma init_block_facts : forall y, IB y (init_block y).
Proof.
  intros y. rewrite init_block_eq. unfold set_tree_fc.
  constructor; unfold nt_view, tree_lens; dsred.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - intros (L1 & _) c Hc.
    rewrite arr_get_set. unfold arr_inb. rewrite arr_len_fill, L1.
    destruct (Z.eqb_spec END_BLOCK c) as [<-|N]; cbn [andb].
    + rewrite Z.eqb_refl. reflexivity.
    + replace (c =? END_BLOCK) with false by (symmetry; apply Z.eqb_neq; congruence). cbn [zind].
      apply fill0_get; [exact Hc | rewrite L1; unfold L_CODES; lia].
  - intros (_ & _ & L3 & _) d Hd. apply fill0_get; [exact Hd | rewrite L3; unfold D_CODES; lia].
  - intros (_ & _ & _ & _ & L5 & _) b Hb. apply fill0_get; [exact Hb | rewrite L5; unfold BL_CODES; lia].
  - intros T t i. destruct t; cbn [tree_fc]; dsred; [| apply fill0_typed; exact (T TD) | apply fill0_typed; exact (T TB)].
    rewrite arr_get_set. destruct (_ && _); [rewrite wrap16_id by lia; lia | apply fill0_typed; exact (T TL)].
  - intros t; destruct t; cbn [tree_dl]; dsred; reflexivity.
  - reflexivity.
  - reflexivity.
  - intros TLn. rewrite arr_len_set, !arr_len_fill. exact TLn.
Qed.

Section Flush.
Variable s : deflate_state.
Variable last : Z.
Hypothesis FE : fb_entry s last.
Hypothesis HOV : OVERLAY_CORE.

Let lbs := ds_lit_bufsize s.
Let N := nsym s.
Let PBL := ds_lit_bufsize s * 4.

Lemma OP : overlay_pre s.
Proof. destruct FE. constructor; assumption. Qed.

Let TP : TPF s := tree_phase s OP.

Lemma FEn : 2048 <= lbs <= 32768 /\ arr_len (ds_pending_buf s) = PBL /\ ds_pending s = 0 /\ 0 <= ds_bi_valid s <= 7
  /\ 0 <= ds_bi_buf s < 2 ^ 16 /\ ds_sym_next s = 3 * N /\ 0 <= N <= lbs - 1 /\ ds_pending_out s = 0 /\ 1 <= ds_level s <= 9
  /\ 0 <= ds_strategy s <= 4 /\ 0 <= last <= 1 /\ PBB s.
Proof.
  pose proof FE as F. destruct F. subst lbs N PBL.
  split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
  split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|]. split; [assumption|].
  unfold PBB. assumption.
Qed.

Lemma X6n : ds_pending_buf (ov_X6 s) = ds_pending_buf s /\ ds_pending (ov_X6 s) = 0 /\ ds_bi_buf (ov_X6 s) = ds_bi_buf s
  /\ ds_bi_valid (ov_X6 s) = ds_bi_valid s /\ ds_lit_bufsize (ov_X6 s) = lbs /\ ds_sym_next (ov_X6 s) = 3 * N
  /\ ds_pending_out (ov_X6 s) = 0 /\ ds_level (ov_X6 s) = ds_level s /\ ds_strategy (ov_X6 s) = ds_strategy s
  /\ ds_block_start (ov_X6 s) = ds_block_start s /\ ds_strstart (ov_X6 s) = ds_strstart s
  /\ ds_window (ov_X6 s) = ds_window s /\ ds_w_size (ov_X6 s) = ds_w_size s.
Proof.
  pose proof (nt_view_facts _ _ (tp_nt6 _ TP)) as V. pose proof FEn as (_ & _ & F3 & _ & _ & F6 & _ & F8 & _).
  destruct V as (V1 & V2 & V3 & V4 & V5 & V6 & V7 & V8 & V9 & V10 & V11 & V12 & V13 & V14 & V15 & V16).
  rewrite V2, V6, V7. subst lbs N. repeat split; try assumption.
Qed.

Lemma used_L : forall j, 0 <= j < N -> 1 <= Len (ov_X6 s) TL (sym_lcode s j) <= 15.
Proof.
  intros j Hj. pose proof (sym_codes s OP j Hj) as (A & _). destruct (op_hist _ OP) as (HL & _ & _). pose proof (N_range s OP).
  assert (NZ : arr_get (ds_dyn_ltree_fc s) (sym_lcode s j) <> 0).
  { rewrite (HL _ A). pose proof (zsum_ind_ge1 (fun i => sym_lcode s i =? sym_lcode s j) 0 (Z.to_nat (nsym s)) j ltac:(subst N; lia) (Z.eqb_refl _)).
    pose proof (zind_le1 (sym_lcode s j =? END_BLOCK)). lia. }
  exact (proj1 (tp_LDu _ TP _ A NZ)).
Qed.
Lemma used_E : 1 <= Len (ov_X6 s) TL END_BLOCK <= 15.
Proof.
  destruct (op_hist _ OP) as (HL & _ & _).
  assert (NZ : arr_get (ds_dyn_ltree_fc s) END_BLOCK <> 0).
  { rewrite (HL END_BLOCK ltac:(unfold END_BLOCK, L_CODES; lia)). rewrite Z.eqb_refl. cbn [zind].
    pose proof (zsum_nonneg (fun i => zind (sym_lcode s i =? END_BLOCK)) 0 (Z.to_nat (nsym s)) ltac:(intros; apply zind_le1)). lia. }
  exact (proj1 (tp_LDu _ TP END_BLOCK ltac:(unfold END_BLOCK, L_CODES; lia) NZ)).
Qed.
Lemma used_D : forall j, 0 <= j < N -> sym_isdist s j = true -> 1 <= Len (ov_X6 s) TD (sym_dcode s j) <= 15.
Proof.
  intros j Hj Hd. pose proof (sym_codes s OP j Hj) as (_ & _ & _ & _ & M). destruct (M Hd) as (_ & Rd & _).
  destruct (op_hist _ OP) as (_ & HD & _). pose proof (N_range s OP).
  assert (NZ : arr_get (ds_dyn_dtree_fc s) (sym_dcode s j) <> 0).
  { rewrite (HD _ Rd). pose proof (zsum_ind_ge1 (fun i => sym_isdist s i && (sym_dcode s i =? sym_dcode s j)) 0 (Z.to_nat (nsym s)) j ltac:(subst N; lia) ltac:(cbv beta; rewrite Hd, Z.eqb_refl; reflexivity)). lia. }
  exact (proj1 (tp_DDu _ TP _ Rd NZ)).
Qed.

Let X11 := hX11 (ov_X6 s) last (ov_mb s).
Let X12 := hX12 (ov_X6 s) last (ov_mb s).
Let X13 := hX13 (ov_X6 s) last (ov_mb s).

Lemma hcost_eq : hcost (ov_X6 s) (ov_mb s) = ov_hdr s.
Proof.
  unfold hcost, ov_hdr. rewrite !TDcost_cnt by (first [apply (tp_LD _ TP) | apply (tp_DD _ TP)]).
  rewrite <- Z.add_assoc, <- zsum_add. replace (3 + (5 + 5 + 4) + 3 * (ov_mb s + 1)) with (17 + 3 * (ov_mb s + 1)) by lia. f_equal.
  apply zsum_ext. intros x Hx. rewrite (tp_BC _ TP x) by lia. unfold ov_BD. rewrite <- (tree_dl_TB (ov_X6 s)), <- Len_eq. lia.
Qed.

Lemma stat_val : ds_static_len (ov_X6 s) = zsum (scost s) 0 (Z.to_nat N) + 7 /\ 0 <= zsum (scost s) 0 (Z.to_nat N) <= 31 * N.
Proof. split; [rewrite (tp_stat _ TP); apply (static_by_syms s OP) | apply (scost_sum_bound s OP)]. Qed.

Lemma dyn_total : ov_hdr s + zsum (dcost (ds_dyn_ltree_dl (ov_X6 s)) (ds_dyn_dtree_dl (ov_X6 s)) s) 0 (Z.to_nat N)
                  + arr_get (ds_dyn_ltree_dl (ov_X6 s)) END_BLOCK <= 3 + ds_opt_len (ov_X6 s).
Proof.
  pose proof (tp_opt_ge _ TP) as G. pose proof (data_dyn s OP (ds_dyn_ltree_dl (ov_X6 s)) (ds_dyn_dtree_dl (ov_X6 s))) as D. fold N in D.
  rewrite (zsum_ext (fun c => arr_get (ds_dyn_ltree_fc s) c * (Len (ov_X6 s) TL c + xbits TL c))
                    (fun c => arr_get (ds_dyn_ltree_fc s) c * (arr_get (ds_dyn_ltree_dl (ov_X6 s)) c + xbits TL c))) in G
    by (intros; rewrite Len_eq, tree_dl_TL; reflexivity).
  rewrite (zsum_ext (fun d => arr_get (ds_dyn_dtree_fc s) d * (Len (ov_X6 s) TD d + xbits TD d))
                    (fun d => arr_get (ds_dyn_dtree_fc s) d * (arr_get (ds_dyn_dtree_dl (ov_X6 s)) d + xbits TD d))) in G
    by (intros; rewrite Len_eq, tree_dl_TD; reflexivity).
  rewrite (zsum_ext (fun x => arr_get (ov_BC s) x * (Len (ov_X6 s) TB x + arr_get extra_blbits_a x))
                    (fun x => arr_get (ov_BC s) x * (arr_get (ds_bl_tree_dl (ov_X6 s)) x + arr_get extra_blbits_a x))) in G
    by (intros; rewrite Len_eq, tree_dl_TB; reflexivity).
  unfold ov_hdr, ov_BD.
  match goal with |- context [zsum ?f 0 19] => set (A := zsum f 0 19) in * end.
  match type of D with context [zsum ?f 0 (Z.to_nat L_CODES)] => set (B := zsum f 0 (Z.to_nat L_CODES)) in * end.
  match type of D with context [zsum ?f 0 (Z.to_nat D_CODES)] => set (C := zsum f 0 (Z.to_nat D_CODES)) in * end.
  match goal with |- context [zsum ?f 0 (Z.to_nat N)] => set (Dd := zsum f 0 (Z.to_nat N)) in * end.
  clearbody A B C Dd. lia.
Qed.

Record EMIT (y : deflate_state) : Prop := {
  em_nb : nb_view y = nb_view (ov_X6 s);
  em_W : ov_W y <= 32 * lbs - 16;
  em_bv : 0 <= ds_bi_valid y <= 16;
  em_bb : 0 <= ds_bi_buf y < 2 ^ 16;
  em_pbb : PBB y;
  em_pbl : arr_len (ds_pending_buf y) = PBL;
  em_pend : 0 <= ds_pending y;
  em_pendW : 8 * ds_pending y <= ov_W y + 7 }.

Lemma HDRs : HDR (ov_X6 s) PBL X13 (ov_hdr s)
  /\ (ds_bi_valid s + ov_hdr s <= 8 * PBL ->
      sbs_ok PBL (ov_X6 s) (hd_calls last (ov_X6 s) (ov_mb s))
      /\ send_tree_safe PBL X11 TL (ds_l_max_code (ov_X6 s)) /\ send_tree_safe PBL X12 TD (ds_d_max_code (ov_X6 s))).
Proof.
  pose proof X6n as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & _). pose proof FEn as (F1 & F2 & F3 & F4 & F5 & _).
  pose proof (tp_mb _ TP) as Rmb. pose proof (tp_lmax _ TP) as RL. pose proof (tp_dmax _ TP) as RD.
  assert (Hbv : 0 <= ds_bi_valid (ov_X6 s) <= 16) by (rewrite P4; lia).
  assert (Hbb : 0 <= ds_bi_buf (ov_X6 s) < 2 ^ 16) by (rewrite P3; exact F5).
  assert (Hpbl : arr_len (ds_pending_buf (ov_X6 s)) = PBL) by (rewrite P1; exact F2).
  assert (Hpbb : PBB (ov_X6 s)) by (unfold PBB; rewrite P1; apply FEn).
  pose proof (HDR_X13 (ov_X6 s) last (ov_mb s) PBL ltac:(lia) P2 Hbv Hbb Hpbl Hpbb (tp_LD _ TP) (tp_DD _ TP) (tp_BD _ TP)) as (H13 & _ & OKs).
  pose proof (HDR_X11 (ov_X6 s) last (ov_mb s) PBL ltac:(lia) P2 Hbv Hbb Hpbl Hpbb (tp_LD _ TP) (tp_DD _ TP) (tp_BD _ TP)) as (_ & OK11).
  rewrite hcost_eq in H13, OKs, OK11. fold X13 in H13. fold X11 X12 in OKs.
  split; [exact H13|]. intros HW. rewrite P4 in OKs, OK11.
  specialize (OKs HW). split; [apply OK11; exact HW | exact OKs].
Qed.

Lemma dyn_branch : tfb_branch (ov_X6 s) (fb_buf s) (fb_len s) = 1 ->
  RefFlushBlk12.dyn_ok PBL last (ov_X6 s) (ov_mb s)
  /\ EMIT (tfb_emit 1 (ov_X6 s) (ov_mb s) (fb_buf s) (fb_len s) last).
Proof.
  intros HB.
  pose proof X6n as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & _). pose proof FEn as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12).
  pose proof (tp_mb _ TP) as Rmb. pose proof (tp_lmax _ TP) as RL. pose proof (tp_dmax _ TP) as RD.
  pose proof (branch1_lt _ _ _ (tp_opt _ TP) (tp_stat_range _ TP) HB) as LT.
  destruct stat_val as [SV SB]. pose proof dyn_total as DT.
  destruct HDRs as [[NB13 W13 BV13 BB13 PL13 PE13 PB13 PR13] OKs].

  set (W0 := ds_bi_valid s + ov_hdr s).
  set (cost := dcost (ds_dyn_ltree_dl (ov_X6 s)) (ds_dyn_dtree_dl (ov_X6 s)) s).
  assert (TOTALE : W0 + zsum cost 0 (Z.to_nat N) + arr_get (ds_dyn_ltree_dl (ov_X6 s)) END_BLOCK <= 8 * arr_len (ds_pending_buf s)).
  { rewrite F2. subst PBL lbs W0 cost. lia. }
  assert (HE : 0 <= arr_get (ds_dyn_ltree_dl (ov_X6 s)) END_BLOCK <= 15).
  { pose proof used_E as X. rewrite Len_eq, tree_dl_TL in X. lia. }
  assert (TOTAL : W0 + zsum cost 0 (Z.to_nat N) <= 8 * arr_len (ds_pending_buf s)) by lia.
  assert (PREFIX : forall k, 0 <= k < N -> W0 + zsum cost 0 (Z.to_nat k) <= 8 * (ds_lit_bufsize s + 3 * k)).
  { intros k Hk. pose proof (HOV s OP HB k ltac:(subst N; exact Hk)) as X. unfold ov_wpos, ov_rpos, ov_LD, ov_DD in X. subst W0 cost. lia. }
  assert (HlenL : forall j, 0 <= j < N -> 0 <= arr_get (ds_dyn_ltree_dl (ov_X6 s)) (sym_lcode s j) <= 15).
  { intros j Hj. pose proof (used_L j Hj) as X. rewrite Len_eq, tree_dl_TL in X. lia. }
  assert (HlenD : forall j, 0 <= j < N -> sym_isdist s j = true -> 0 <= arr_get (ds_dyn_dtree_dl (ov_X6 s)) (sym_dcode s j) <= 15).
  { intros j Hj Hd. pose proof (used_D j Hj Hd) as X. rewrite Len_eq, tree_dl_TD in X. lia. }
  assert (Hroom : ds_lit_bufsize s + 3 * N + 3 <= arr_len (ds_pending_buf s)) by (rewrite F2; subst PBL lbs; lia).

  pose proof (nb_view_facts _ _ NB13) as (V1 & V2 & V3 & V4 & V5 & V6 & Vfc & Vdl & _).
  assert (CB0 : CBI s (ds_dyn_ltree_dl (ov_X6 s)) (ds_dyn_dtree_dl (ov_X6 s)) N W0 0 X13).
  { constructor.
    - pose proof (N_range s OP). subst N. lia.
    - rewrite V1. exact P5.
    - rewrite PL13. subst PBL. symmetry. exact F2.
    - rewrite V2. exact P6.
    - rewrite W13. change (zsum _ 0 (Z.to_nat 0)) with 0. subst W0. lia.
    - exact BV13.
    - exact PB13.
    - exact PE13.
    - intros i Hi. rewrite (PR13 i Hi). rewrite P1. reflexivity. }
  pose proof (compress_block_facts s (ds_dyn_ltree_fc (ov_X6 s)) (ds_dyn_ltree_dl (ov_X6 s)) (ds_dyn_dtree_fc (ov_X6 s)) (ds_dyn_dtree_dl (ov_X6 s)) N W0
                (proj1 (N_range s OP)) F2 Hroom (op_syms _ OP) HlenL HlenD PREFIX TOTAL HE TOTALE X13 CB0 BB13) as CBF.
  cbv zeta in CBF. destruct CBF as (WF & CBOK & CLOK & NBF & BVF & BBF & PBF & PLF & PMF & PWF & FRF).

  assert (EM : tfb_emit 1 (ov_X6 s) (ov_mb s) (fb_buf s) (fb_len s) last
               = compress_block X13 (ds_dyn_ltree_fc (ov_X6 s)) (ds_dyn_ltree_dl (ov_X6 s)) (ds_dyn_dtree_fc (ov_X6 s)) (ds_dyn_dtree_dl (ov_X6 s))).
  { rewrite (emit1_eq (ov_X6 s) last (ov_mb s) ltac:(lia)). fold X13.
    rewrite <- !tree_fc_TL, <- !tree_fc_TD, <- !tree_dl_TL, <- !tree_dl_TD, !Vfc, !Vdl. reflexivity. }
  split.
  -
    assert (HW : ds_bi_valid s + ov_hdr s <= 8 * PBL).
    { subst W0. pose proof (zsum_nonneg cost 0 (Z.to_nat N) ltac:(intros j Hj; subst cost; pose proof (cost_nonneg s (ds_dyn_ltree_fc (ov_X6 s)) (ds_dyn_ltree_dl (ov_X6 s)) (ds_dyn_dtree_fc (ov_X6 s)) (ds_dyn_dtree_dl (ov_X6 s)) N HlenL HlenD j ltac:(lia)); exact H)).
      rewrite F2 in TOTAL. lia. }
    destruct (OKs HW) as (OK11 & OK12 & OK13').
    apply dyn_ok_intro.
    + unfold BINV. rewrite P4, P3, P2. subst PBL lbs. lia.
    + exact OK11.
    + unfold L_CODES in RL. lia.
    + unfold D_CODES in RD. lia.
    + split; intros i Hi; rewrite <- tree_dl_TB; [pose proof (tp_BD _ TP i Hi) as X; rewrite Len_eq in X; lia | apply (tp_dl6 _ TP)].
    + intros i Hi. rewrite <- tree_fc_TB. apply (tp_fc6 _ TP).
    + exact (tp_LD _ TP).
    + intros i Hi. rewrite <- tree_dl_TL. apply (tp_dl6 _ TP).
    + exact (tp_DD _ TP).
    + intros i Hi. rewrite <- tree_dl_TD. apply (tp_dl6 _ TP).
    + exact OK12.
    + exact OK13'.
    + rewrite F2 in CBOK. exact CBOK.
    + intros i Hi. rewrite <- tree_fc_TL. apply (tp_fc6 _ TP).
    + intros i Hi. rewrite <- tree_fc_TD. apply (tp_fc6 _ TP).
    + exact CLOK.
    + rewrite P6. pose proof (N_range s OP). subst N lbs. lia.
    + rewrite P5. subst lbs. lia.
  -
    rewrite EM. constructor.
    + rewrite NBF. exact NB13.
    + rewrite WF. rewrite F2 in TOTALE. subst PBL lbs W0. lia.
    + exact BVF.
    + exact BBF.
    + exact PBF.
    + rewrite PLF. subst PBL. exact F2.
    + lia.
    + lia.
Qed.

Lemma stat_branch : tfb_branch (ov_X6 s) (fb_buf s) (fb_len s) = 0 ->
  stat_ok PBL last (ov_X6 s)
  /\ EMIT (tfb_emit 0 (ov_X6 s) (ov_mb s) (fb_buf s) (fb_len s) last).
Proof.
  intros HB.
  pose proof X6n as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & _). pose proof FEn as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12).
  destruct stat_val as [SV SB]. pose proof (N_range s OP) as RN. fold N in RN.
  set (y0 := send_bits (ov_X6 s) (Z.shiftl STATIC_TREES 1 + last) 3).
  set (W0 := ds_bi_valid s + 3).
  set (cost := dcost static_ltree_dl static_dtree_dl s).
  assert (Ecost : forall j, cost j = scost s j) by (intros; reflexivity).
  assert (Esum : forall n, zsum cost 0 n = zsum (scost s) 0 n) by (intros; apply zsum_ext; intros; apply Ecost).
  assert (HE : 0 <= arr_get static_ltree_dl END_BLOCK <= 15) by (pose proof (static_ltree_dl_bound END_BLOCK); lia).
  assert (EEND : arr_get static_ltree_dl END_BLOCK = 7) by reflexivity.
  assert (TOTALE : W0 + zsum cost 0 (Z.to_nat N) + arr_get static_ltree_dl END_BLOCK <= 8 * arr_len (ds_pending_buf s)).
  { rewrite F2, Esum, EEND. subst PBL lbs W0. lia. }
  assert (TOTAL : W0 + zsum cost 0 (Z.to_nat N) <= 8 * arr_len (ds_pending_buf s)) by lia.
  assert (PREFIX : forall k, 0 <= k < N -> W0 + zsum cost 0 (Z.to_nat k) <= 8 * (ds_lit_bufsize s + 3 * k)).
  { intros k Hk. rewrite Esum. pose proof (zsum_bound (scost s) 0 (Z.to_nat k) 31 ltac:(lia) ltac:(intros; apply (scost_bound s OP); fold N; lia)). subst W0 lbs. lia. }
  assert (HlenL : forall j, 0 <= j < N -> 0 <= arr_get static_ltree_dl (sym_lcode s j) <= 15).
  { intros j Hj. pose proof (static_ltree_dl_bound (sym_lcode s j)). lia. }
  assert (HlenD : forall j, 0 <= j < N -> sym_isdist s j = true -> 0 <= arr_get static_dtree_dl (sym_dcode s j) <= 15).
  { intros j Hj _. pose proof (static_dtree_dl_bound (sym_dcode s j)). lia. }
  assert (Hroom : ds_lit_bufsize s + 3 * N + 3 <= arr_len (ds_pending_buf s)) by (rewrite F2; subst PBL lbs; lia).
  assert (Hbv6 : 0 <= ds_bi_valid (ov_X6 s) <= 16) by (rewrite P4; lia).
  assert (CL3 : Forall (fun c => 0 <= snd c <= 16) [(Z.shiftl STATIC_TREES 1 + last, 3)]) by (repeat constructor; cbn; lia).
  pose proof (nb_view_facts _ _ (send_bits_nb_view (ov_X6 s) (Z.shiftl STATIC_TREES 1 + last) 3)) as (V1 & V2 & V3 & V4 & V5 & V6 & Vfc & Vdl & _). fold y0 in V1, V2, V3, V4, V5, V6, Vfc, Vdl.
  assert (CB0 : CBI s static_ltree_dl static_dtree_dl N W0 0 y0).
  { constructor.
    - lia.
    - rewrite V1. exact P5.
    - subst y0. rewrite sb_pbl, P1. reflexivity.
    - rewrite V2. exact P6.
    - subst y0 W0. rewrite send_bits_W. change (zsum _ 0 (Z.to_nat 0)) with 0. unfold ov_W. rewrite P2, P4. lia.
    - subst y0. apply send_bits_biv; [exact Hbv6 | lia].
    - subst y0. apply send_bits_PBB. unfold PBB. rewrite P1. exact F12.
    - subst y0. pose proof (send_bits_pending_mono (ov_X6 s) (Z.shiftl STATIC_TREES 1 + last) 3). rewrite P2 in *. lia.
    - intros i Hi. subst y0. rewrite send_bits_frame by lia. rewrite P1. reflexivity. }
  assert (BB0 : 0 <= ds_bi_buf y0 < 2 ^ 16) by (subst y0; apply send_bits_bib; lia).
  pose proof (compress_block_facts s static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl N W0
                (proj1 RN) F2 Hroom (op_syms _ OP) HlenL HlenD PREFIX TOTAL HE TOTALE y0 CB0 BB0) as CBF.
  cbv zeta in CBF. destruct CBF as (WF & CBOK & CLOK & NBF & BVF & BBF & PBF & PLF & PMF & PWF & FRF).
  assert (EM : tfb_emit 0 (ov_X6 s) (ov_mb s) (fb_buf s) (fb_len s) last = compress_block y0 static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl) by reflexivity.
  split.
  - unfold stat_ok. split; [unfold sb_room; rewrite P2; subst PBL lbs; lia|]. split; [rewrite F2 in CBOK; exact CBOK|].
    split; [rewrite P6; subst N lbs; lia | rewrite P5; subst lbs; lia].
  - rewrite EM. constructor.
    + rewrite NBF. apply send_bits_nb_view.
    + rewrite WF, Esum, EEND. subst W0 lbs. lia.
    + exact BVF.
    + exact BBF.
    + exact PBF.
    + rewrite PLF. subst PBL. exact F2.
    + pose proof (ci_pend _ _ _ _ _ _ _ CB0). lia.
    + lia.
Qed.

Lemma sto_branch : tfb_branch (ov_X6 s) (fb_buf s) (fb_len s) = 2 ->
  sto_ok PBL (ov_X6 s) (fb_buf s) (fb_len s) last
  /\ EMIT (tfb_emit 2 (ov_X6 s) (ov_mb s) (fb_buf s) (fb_len s) last).
Proof.
  ltac2:(KReplay.run1z (kr_t_RefDeflSafeE5 ()) [] "#&eip%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000S10g000JS11g000hS12g002GS13p,1sO1g003`S14!s4+5:S15!s4%O3g006TS16g0072S17g007WS18O1O1S19!sG$8<g009XS1:Q!t;$:3S1;g00;BS1<Q!t6'O1S1=Q1<!t$'S1>Q!sX$Q!th$<bS1?!sS0@g00>>S1AO3S1B!sR/>\S1C!sR0DQ1C!t#,E!sS/@7S1F!sS0GQ1F!sS,H!sS/ATS1I!sS-p,3lbsO3S1J!sM/C4S1K!sM-g00DQS1LQ!vG$DnS1MQ!vB'Np,1NO2S1OO3S1P!sm/ESS1Q!sm-Q!ub%R!sJ/G3S1S!sJ0S!u2,T!sP/HMS1U!sP0U!sP,V!sP/IjS1W!sP0W!sP,X!sP/KJS1Y!sP0Y!sP,Z!sP';g00LgS1[!w,0\Q1[!sS,]!sz+NBS1^!sz0^!sM,_O2S1`O2S1aO2S1bO2S1cO2S1dO2S1eO2S1fO2S1gO2S1hO2S1iO2S1jO2!t[$>Q1jQ1:g00O]p,3PBL!t7+Q!{I'Q!{D'p,4lastO5S1kg00Q6S1lg00RUS1mQ19Q!|0-T2S1n!snC6S1oO1O2S1pf0!tZ+Q1BQ1iQ!s:%!s1%:Q1EQ1h!s:&!s1%:Q1HQ1g!s:&!s1%:Q1JQ1f!s:&!s1%:Q1PQ1e!s:&!s1%:Q1RQ1d!s:&!s1%:Q1TQ1c!s:&!s1%:Q1VQ1b!s:&!s1%:Q1XQ1a!s:&!s1%:Q1ZQ1`!s:&!s1%:Q1]Q1_!s:&]Q1_g00UK!s?$:g00VgS1qQ16Q17!s%C!|#&rO1S1sO1S1tO1S1uO1S1v!sA%wO1!s/%xO1S1y!}<&2Q1q!s1%!t64x!sW%!s[%zO2O2S1{!{//WCS1|Q11!#4/+2S1}!y9%O3S1~!sS+Q1?!xN'AO3S20!uY%Q1qQ1A!#3@+2!s7$!s4&!t^$MQ!~T,2!s'$2!tW$23!sh1!#4W&2g00XVS24!s9+g00Y2S25!z;$6Q!v6$26O2S27!sp%8!tt-K!tI'OO3S29!t2/!#3x%2:!vO$1Ng00YOS2;!v[-8O1O!tm&<!s{-Q!uq0=!s{-!sZ%!#4++!uv%S!uv1rO1S2>!t%%S2?!un1U!s`0U!s`-!s]$@!s[%A!u?1!|h%!xh%!s2$!u4/S2Bg00YlS2!vr+S2DO2S2EO2S2FO2S2GO2S2HO2S2IO2S2JO2S2KO2S2LO2S2M!#3>%{Q2M!{A&!s1%:Q1~Q2L!s:&!s1%:Q20Q2K!s:%!s1&:Q23Q2J!s:&!s1%:Q28Q2I!s:&!s1%:Q29Q2H!s:&!s1%:Q2<Q2G!s:&!s1%:Q2=Q2F!s:&!s1%:Q2?Q2E!s:&!s1%:Q2AQ2D!s:&!s1%:Q2BQ!v%'!s@&!s7,g00[!#<4/\c!#7U-2Ng00^BS2Og00^_g00`5!x{+g00a!#:f$1O3S2PQ2!wD$QO3S2R!xQ,2PO2S2SQ1qQ2PQ1L!{},!{v%TO1S2UO1S2V!za'WO2S2XO2S2Y!wQ%2RQ2Y!u3&RQ2Yg00anp,1sg00cH!wu&q!tb%dcS2Z!yl/!s4'Q2;Q1I!yx-!{U+g00f;p,1s!ye&p,2FEO3!u:-;!#;&'!#;]+2S2[O2Q24Q2[Q!}V,uO1S2\O2S2]O2S2^!t,$gU!t,?!#<-'2S2_!s:$!t;+L!s}$^!sF,`!u#&hn!sx=6Q1wO1S2a!s`0b!sB$!s7&Q!#5g$g00jF!so71!tl+f0O2S2cQ24f0Q!tM%!w5/k^S2d!sV$!#=n%f!x|$e!v8&eQ2aO2O2pB1000i201jpB1120g00m1Q2[g00nFS2f!si$L!wg,2@O2S2gO2!zY%!#=N%2gO3S2heS2iQ2hQ!s]%!x]/!sR%1N!s;,3S2jeS2kQ2j!sV&!t2'!t&-lbs!s=,3S2leS2mQ2lg00n`S2nQ19Q!xC%oQ24!wz$9O2S2p!y7'\!uf%1AQ2]!ud'!s+%S2q!xU'!sY$rg00oHS2sg00odS2t!t&%f1O3pB0!vC$12HapB0121S2uQ2rQ2s!t6'!t'/!sF$vQ!tl%16Q1vO1S2wO2Q!tf,w!tf,!z`$2wO2S2x!tq1!t1&!tY&w!tY,!tS%!tP1x!tP1!tM&!#:0$y!tH-!s7$z!tK'7O2S2{!v61|!tF16!tF3S2}!tI17!us3~!x=$1g010HS30g010hS31O1g011TS32Q!s3&24S33!sP%2RS34Q11f2O2S35f1g0130S36Q11O1O4S37g013NS38!s8$g013lS39g014PS3:!s;'5;S3;g015ZS3<Q3<g016:S3=g016ZS3>Q!sQ&Q3;Q!sG$Q!sB$7>S3?!sB;bS3@!tt%8MS3A!uT$AO2S3Bg0190S3Cg019WS3D!sL%::S3E!sL$8O2S3FQ!s4&!#B-%2S3GO3S3HO4g01:]S3IO7S3JQ!tP9Q!tK$Q3Hg01;=S3Kg01;dS3L!s<$!t\%9O2S3Mg01<GS3NQ1u!|>$3OO4Q3IO7O7S3Pg01<eS3QQ3<O1Q!v$9Q!tTEQ3KQ!tJ&MQ3N!{E$O3!t7+O8g01=G!si,=O2S3Rg01=if0f2Q2fg01>[S3Sg01?;S3T!~O%!s6%[f0f2O2Q3TO3dg01@G!w4%f!t2$S3Ui224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!zy$5i264__x2!s4$6!zd%!#9E-f0f!we$V!}U%3V!~8$O2S3W!sM0!zd&XO2S3Y!sP$X!}8$!{o05!s+$6f0!#::'!#97'f=O3i277__arith!ty$7i287__sat14!s7$8i29!s7&5!s7$9i2:!s7&6!s7$:i2;!s7&7!s7$;i2<!s7&8!s7$<i2=!s7&9!s7$=i2>7heq_lbs!s7$>i2?5heq_N!s5$?i2@!sF$PBL!s7$@!#75&!#MY'Q2[O3S3ZeQ3Zg01@f!#Nu=g01BC!#:g$2TPO2g01C\!s61E<S3[Q11Q2[!wT&!#:t'!#=S'!#JZ'M!#K[,3\O1S3]!s2%^O1S3_O2S3`O2O2i2A1z!xT$AQ!#:2%!#9`$mQ2lQ2oQ2qQ2uQ!#7M'3_!#7E-!s4%4!s1$`!#7:=3_!#7:?!sb0!sC$yQ2|Q2}Q!#5x&Q30Q3!|4$!#5i$Q37Q!#56%Q39!}=9PQ!}yt3^!}y2Q3RQ3U!|q%!|e%!|\%!|T%!|L0!|$%!{l+!wE%!{lJ>O!s~%!z{%!zp%!ze%:!{5%!{&%!zw%!zl%!zc%!zX%!y|+f0O6p+01ZO7!}]&2O!zm-@O2S3ag01EZS3bQ2OQ2NQ16Q3]O1S3cO2S3d!y}$sO1S3eO2S3fO2S3gg01F7S3hQ10g01FPS3i!vs%!{N+3Q!#:=$3O1S3!#X#%3gQ3j!#G<$!s1$g01G2Q1A!#Ey,g01GTS3k!#?h&!#F:+3l!z7$!vI+AO2S3mg01H8S3n!sS3oO3Q3oQ3SQ3kQ3lQ3mQ!t|$Q!tw'3S!s1'f1g01HUS3p!#:B$I7!sp,1S3qO2S3r!uF'n010!s#$20000!u\/Q3li2B2NB!xE$Bf1!tE$!tB1r!sW0!}54g01JIQ3dQ!w1%!|<+d!#P|%A!s?$!s1'f!#C=13t!}u1!|a1!|^44Q11!#7z$u!|hD!|C@BQ3CQ3F!|3&S3v!}=,v!|?CQ11Q2c!uH%!t[%w!|0/!|&-f:O2!{yL!{s0S3x!t;$Bi2C1H!s1$Cf0O1!y&6Q!s-0!zz%yg01K:Q3lf0Q2f!sR3O2O1O!#;|$B!t%,i2D1bn200212D!yF&1100!yS%f2O1i2E2b0!to$E!s+$DQ3lg01KY!zX$oQ3T!#<s,0!s;$nf1f0!#>@%Q1qf2!vP%z!xn'{Q1q!sI&!sX+!sJ$!sX$S3|!sO'}Q3z!sI,3!#?='!sF%g01L5!sn%S3~f0n2!u-&001!{\$000i2F1m!uf$Fi2G1n!s1$G!#5O&}!x+$F!s+$Gf0!}R/Q3x!#51%CO4!tR'TQ3oO3g01LUS4!s9+S!}e:0Q!}E=p!tQ$!~f,4!#9|$!v}$[!sB/!s2$!t,-pQ1!uh%42Q!s[+A!x_/4!vg$qg01M!sm-!#<143sQ!}@=p-0!s%%!xK'1g01NFS43Q3!s1$fS44g01ORS45!sD%P;S46!s1&dS47Q!#FT%g01QMS48!sA%R6S49Q!s%$g01RUS4:O1O1S4;O1S4<O2S4=O3Q!s{$Q!s[$Q4;O2S4>!s:19Q!s_$2S4?!s9':O2S4@O3S4AO3S4B!wp$S4S4CO2!#3]&O3!#3_+3!xr$!#Kd$f!s6+!s<03!s6'4Q11f3O2S4Df3!sE'O4O4!sI,!s+%5!sE/!sQ1O4!#4nC!#4A,!sH:!#Ll:S`S4E!sB7f5O6!#5oA!#LI$MQ3]!vp%FQ3C!#K]&zO2!#?<'!tkYQ!tf:6O6S4G!tiJ!#cm$S4HQ3Cg01TDS4I!sG$MQ4F!#A/,!tqZ!#9/FD!y{$HQ3!t>,!uQ;7O6S4J!t\/>!x^<!tH@FQ3KQ!#Oj,O8!s$%!#CdFi2H4__x!#3$$Hi2I4__p!#M\$Ii2J4__p!#8^$Ji2K4__p!sP%K!~Y5Q2cQ1:f4Q1qf3!#]v%Q1:f6!s7&LQ19f4!#a$$!#M{/4!|A%KO2f8!sA-f4O2Q24f4!#NZ%!#>\-!s+2!#ET'!s+$H!s+$I!s+$J!s+$Kf0Q2^Q2_Q2b!#_i,!#b12f:fBfCfDO:!#=1XO2O6Q3of0O!#Nu$C!#7:-!#Dy'41O3S4LeQ4L!#7l&F!#7l,:!#?$$f0Q26!um%012AS4M!#7CRQ!#A]6!#ASD!zB]!~l'22O2S4N!||6!t&f6O2S4O!#L1K!vq3!z<+3wQ1qf1!w'+!#C+0!wW&fh!#C+ZQ1Gp+01QO6!#h5,G!#Fl%G!tD&!xm'C!xm3!#Rt$7!xm/Pf\Q1Dp+01V!sz0D!#Qx%D!sV&Q4!}H$2N!st$qQ3aQ3bQ2Of0Q3cO2Q3e!s|,f5Q2Qf@O6!sO/Q2Q!sP$S4Q!#I/$4RO2g01TgQ!s8&!#E=%11Q3e!#tC$4SO1!s9&4QQ2OQ1LQ3eQ!s`&UH!s`'S4TO2!#Bw,Uh!sz+!#T4%!sK$U!uV,4T!sB%4T!u0+!sb&VO!sb/!tX%!#nk$!s4$!s_$1qQ4T!s?$!s_-W6!s_+4S!u+'R!u?$!sJ,\!sJ6TQ4Q!sJ'!sX$!s:$11!}I%!#5d2!s%%43Q31Q44!#?}3<O1S4VO2S4WQ!#AR&XBS4X!s1&k!s-%YL!#b%&4YQ!#A&-6!s+$7!wL%O2S4ZQ4>O3Q4AO3O3O3Q!#@^@!#@N/2!#@H%5O2S4[O4!#@u+!s=$4O2S4\!#@40!#3MC!#N9YK!~F&!uJ%]!#<0&!#3HB!#=/E!#ep'!#~N'4^O2S4_!#=<'J!#3U$!#>YA!s=8g01Yj!tiU4]g01ZNS4`Q3B!#5&&6!tQ,!sb>g01[5S4a!sm$!s+$!#A<'!yG'bQ4NO3!vo'cO2O3Q4`!sT&!#AO$4]!s]&3\O2S4cO3Q4_!#A_+!v+E!uT@!te%F!#7a&@O2S4dO3S4eQ3CQ4c!xL4!#D_f8O6S4f!thBb!tO$!#DJ$!tk%!}A$gQ3GO3S4h!#:Z5!sv@!vk'4eO3!t%$!w&%h!#GF&!#|a$!#Yy$4iO2S4j!w+-!#C4L!#C+&L4__x!s@%Li2M4__x!sH%M!#C@$!#C8$!#4A9!#6]+f5O2f6!#5r&Q4Sg01[X!s4&!#5L$2OQ2Of4Q22O2!#98$!#8,&!sc'!#5i'1qQ2Of2!xW&kf5!#D-$9Q1qf5Q1LQ2V!#3R$l!#<s$q!#8u%!t-%@!s;$!t'%2V!sc$4i!#C~UL!s+$M!#D2-f0Q2SQ24f!#;E$f2f3Q2Pp,1N!#b8+7f8f9fIO;!#>-,?i2N1r!s1$Ni2O1q!s1$Oi2P2H!wc%Pi2Q2H!wu%Qi2R2H1!s2$Ri2S2H!#X_$S!s+$Ci2T2L!#Xk$T!ur,3a!uk%2W!ud&!#pE$\5S4mg01]VS4n!$;4E4S4o!#Xv$4mQ1oQ4oO3Q3[Q4mQ4o!s:$:Q1kQ1lf0O1O2i2U1d!y:$US4p!sO%g01_0!$;e,1`J!s4+!$1i'S4qg01ab!$,{-4r!tf5O5S4sQ4pg01c:!$>U/!#f4'@!$+2+S4tQ4r!#=F%r!sD'N!#JI%!#@_$1!|w$!se'f0!sd/u!sd1f0!sc+!#@v%0Q1Ap+01^!#Aq'2OQ1A!sj/v!sj$S4w!tS-A!sn$S4xO2S4yO2g01dXS4z!vi%Q4sO1S4{Q4z!x>$?Q4oO!$%_%!#A[-!#hn'1AO3O1S4|Q3j!|A&!wi&s!wi$qQ1?f0!si,!wg%!#DS%!}>$!s%,4r!u3/}!s3/~!s3-5!vF/5!wf-2S52!tk$qf0!t>0A!#K#%!#[>QQ!#@z5!#@1$ZQ4W!#@E+=!#@N52VO2S53!#@N%!sE%?!se-@O3S54!#@e$!#@gI!#@m/4Q4\O!~[$!#Yh'1Q4DO4S55!#L}Y!#W8CF!#8T+3B!#8T&NO2!#W',S56!#<M`!#9k'!t5%GQ4d!v?$!#9v+!sH%g!#A3+4^!xj%7O3Q!#9y,S58!#<sZ!#t2A57!#Xd,b!#;U,!zQ&9!v/0:!#Z7w!tB%yO2!v8$b!#Cv'fO7S5;!#=xIa!s+?3FQ59O3!s'33GO3S5<!#?R+4b!wj%!#>7Z!#>/$!#=y/B!#Z'911!#Z''0Q4xO2O2S5=!#9o+4k!#9o$4l!#9o%S5>Q1:f7!#=D$2;f4!$<S0S5?!#>v&yf5O2f9O2S5@!#6K%!s%-!s_/!s0AS5Af5O2S5BQ1Lf6!#>B%!#>-W!#[421q!$>j,zO2S5CQ2:Q4w!#>4$I!#:N1Q4rf7f:fIfx!#>@/!#UH@?Q1?Q4!#;t$e3!#==+4qQ!#;[8O6Q4og01fUS5D!#=mDf5f4O6O6Q4|f9i2V2_!xp%VO4Q1keg01h9g01iX!sq,3Sg01jkS5E!{0$g01l;S5Fg01lYS5G!#:'/2O1S5H!#]7$Q!sW&!tZ+g01m6S5I!#K1$nJS5J!uN'!uE'3S5KQ51Q1\f0!s<,6S5LQ5Ki2W3bufi2X3offn10112W00021012X00S5MQ5K!#oW,100S5NQ5!#|0$AO5S5OQ3[g01odS5PQ!s%8!{O$O2!s'$S5Qg020D!s5&!s'%!sV3;Q1;O2!s'$S5R!s3,!s'$!sV0Q!sl-11!sC2!s%%R!sD&;!tA0!sS%S5Sg021]S5T!#Ac-5UQ5SQ10Q5Sf0Q5UO3i2Y1p!xE$YQ2fQ5SQ5UO2Q5TQ5OO1g0237!xM,!v?0O6!#>Z%!#=a&Q!#Hi'0O2S5VQ1F!sk$S5WO2S5XQ2;Q1LQ2\!$T&'26O2S5Y!#>:'!#]#%A!sv2Q5!uH$Z!s~%[Q!sX-!#bs-!#>rZg024VQ4@!#>z+5!#?'4!#Y0'VO1S5\O2S5]!#>n+W!sV053!#Xz%>!#>t/!#>v7!#>BD!#=>D!#<,D!#:yD!#:$Q!#>;&5<O3S5^Q3BO3S5_!#<\,!#R<-\O2Q4bO3Q4O!#9u~!#9u/5=Q5>Q5?Q!#8s'!yb&BO2!#`;$!zM'f6!zI&!#8Ki!#8:D8f;fJfy!#8:N!s+$@Q5Wg025B!}I:S5`O6Q1?!},&ag026b!sR<bO6Q1qg028A!sW&c!|i$e!}>,!#leU!#lb3!#Ft$!{L,!#_&\!#]:&S5d!sVG!#kn,!y{;!#i@,AO2S5eQ2zO2f0!w^L!#k<05WQ!wH$!v^,P!v^~!v^0!v1G!$G71t!$<</!vA?5eQ2{!v6^1C!#9D&9Y!#9D@;Q5NQ1;!v]$!#nJ+1|!$5u%O!#wc0dQ11f2f1O3S5f!#kP$5f!$V11Z1i!}P$Zi2[1!$Rv$[Q3[!$,`,!#uz+!tC5Q3S!#@&'!#@;2f1Q5LQ5K!#?D4!#?A3!u08!t&@2!t&L!uu%g!uu&g!uu0!up'\1o!up$\Q!$FB/!ufBFQ5Gf!#C2&Q5I!tn$!#Bf%!tD%h!#B_$!#za+1O6Q5h!$2g0!usE!t7$2!t7:2O3S5i!t732O6Q5i!t71!tb%j!v$&j!v$6!#?N0|Q11g02;7S5k!tA$!s+-!tJ$g02<JS5lg02=[S5mg02>9S5nQ2[O1S5o!#e0&!$bn$U!$mE'5pO2S5qO1S5rO4S5sQ4}Q!sm$?KS5tQ5nQ5oO!#m}%5uO1S5vO4S5wQ4~Q5lQ5mQ5ng02?kS5x!t;$O1S5yQ!s~%zO1S5{O4S5|O2S5}!uB$0Q11!#YB'!$6/%S5~!ua/Q5wO2S60Q!s=3sO2S61!s=34qO2S62!s=31=O2S63!s=';!$od'!s2$0!sO+f0O2!t]0[S64fmQ1=p+01cO6Q62g02@I!#`u565O6Q61g02AeS66!wV+Q5rO4O6Q60Q!s<%!vx&v!s<$5}!s<'!vf%{!s<$!uZ&!xI%|Q50!w#$!wJ%y!wJ'67O1S68O4O2!sj'!sQ$!s9$6!uM/!zV+!$Pm$69O2S6:!$rS'6;eQ6!#4m1!#]w&O2S6<!vj&3S!z:%C<S6=Q5GQ50f1O2g02CZS6>Q!zL2!s+%3SQ1;Q3nQ1GQ16Q3\O1O2S6?!sE&1=Q1@!y}%Dm!vt7@O1S6AO4S6B!sr31M!#Z;$!sw$C!tD0!s}'Q5mQ6@!zB%6DO1S6EO4S6FQ4t!vq,6@!vq+GO1S6HO4S6I!sp&6IQ2OQ4!$p~,S6J!sb+!tw'1Q2;g02FBQ1G!vS%KO1S6LO4S6M!#5Q/1S6N!~`01S6O!y='S6P!y2'S6Q!y#'S6RQ50O3S6SO2S6TQ68!#4>%6Rf1O3S6U!sx1!x91!#3Y'!|m$6V!x</Q!x7%4~f1O2Q!x2%!tG$O3S6WO2Q5{!t9'Q!t9%X!t98!#5{$!sy/5!$\Z$!u%%YQ68f0!#5O0S6Z!#5K$6Z!tp0!tm7}!tm/PQ4}O3S6[O2Q5v!tm'P!tm%\!tmEYQ68!ut3!ty$WO2S6]Q5{!ty3!wv3^!u/&^!u/Dr!u//OQ4rO3S6_O2Q5r!u/'Of1O3!u+Q]Q5{!v?3!u8$!v1%!u5A!uC3`!uC&`!uC16TQ3S!t3$!tW0f0!v\63!v\&!te63!te&S6aQ5v!v;3!sD$!v,33!v,3!s4MS6b!uD&b!uD&f0g02G\S6cQ67O!vZ$!uM:!u254!vq,!u/34!u/&S6d!u204!u2OS6!$0X%6!$s9&f0Q6cQ5zO1Q6a!tw<!t\45!ve75!tYAS6!#ES%6f!tK1uO1Q6d!tK<!t0-6!t03S6!#CX%6g!sz1qO1Q6?!sz3!#B2'1;f0Q6BQ!#5p2f7O3S6h!sz&h!sz,!|x51@f6!|x+1=Q1@O3S6iO2S6jQ6!t:'1=!u'40Q6VQ6j!uf;!sa/8!sa3S6k!tj&k!uf0!#9G$!#?O4!#Iz00f8O3S6l!si&l!}6/[fQf7!u]%!%6}&!~q,f8O2S6mQ24f8f0!}j,f6Q1}fvO6O2!#@@%lO6n0112D01!vp%pB212D!x1'Bf6O3g02I3S6n!vW+f6Q6!#LK$6C!wyBIQ!#:|2!uJ%o!uJ&o!wy?4tf7!#5s+FQ4tO3S6pO2S6qQ6H!ts'F!xt%r!wA3sQ!#:i71@!s|%iO2Q6E!x',7!x'5tQ!#:[:4tf8O2Q!t[%uQ6H!#:[4v!uY&v!#651q!y`<H!tv39!tv&S6w!ty09!ty5x!s73y!tM&y!z71GO1S6z!t1,8!v%'!tc;!tE-:O3S6{!t73|!t7&|!t71DO1S6}!{KG!s}$~!sl&~!{K1Sf9!{K<:!sY$f:!{H08Q1}fx!{H-n!{H9!{\86rQ!{M/7Q6EO5S70O6!z&'I!z&$71!sN&!zS$f7Q6HO5S72!#Xs'!x6/6J!{+/IQ6JO3S73O2S74Q6LQ7!#6v1!zt,6s!z><6J!x$$!sm%5Q6L!z>476!vp%76!#?j6!{A8!so$Q6v!#7Z177!sp&7!sp174!yK<L!|;39!|;&Q6HQ!zj3!t=38!t=&8!yg1KO1Q6u!|KM:!~C-!zt3!vJ39!tA&9!tA-zQ6w!{|G;!}C47!zX%Q7:!su-!{qH;O3S7;!sd&;!{q1Tf:!{q<!sY%f;!{q09Q1}fy!{q-o!{qM!|,;!{r$71Q!{R$!{z&Mf7O3!{w'I!{V$Q6LO5!t<01!t$61!tPS!txM\!t^'OQ4rf1Q5r!#:N$X!s>'PQ4}f1Q5v!s>%U!s>'QQ4~f1Q5{!s>$!uX%!#ON%R!#SB&f1!uf,RQ50f1Q68!sV$!#;M169f1O3S7<!x@&<!x@&S7=ei2]2Hi!wq$]!s+$Z!sX$<Q7=!#Zz-!#\5$Q2[!#\6&!zP&!#]{?f!#\]&69!#\P1Q2[O6S7>Q69!#=,/!#]eCf2Q!s\6!uU%?!uU&?!zo+!u6,f!$QJ$!#3{$:!u-&3wQ24!$lm%7@O2S7A!tH37>f2O3S7B!t&&B!t&2012AS7C!{x07CQ!#W10Q6=Q6=Q3nQ51!#W/%JJS7Df1Q2OQ51g02Jg!tB$[O2S7EO2S7F!wg%G!#7W&!x1$O2!~N'\Q2O!vl-;f1Q5!#fA$3Q7<!~g1Q6VQ7GQ3SQ2fQ3S!$pD,!tc+2O2Q7Df2Q!tF%f0O3!u1$!sL14O2S7HQ7Df4!sO$S7I!sR&!#8k3f1!u/,5!u/@5!u/,!zl+5!#4z4J!wG&J!wG&i2^2EC!xK$^f1!tx33!uF%3!uF&S7KQ3TO3g02KDQ7HQ7I!u,+!s_$7H!$sq%!s4%I!s4$!zF&!$sC%Q51f5!$tA'!sN%Df5!t0$!s;&!u{2!uv'6!uQ+!ut56!ut6!#Ip3S7L!ut&L!#7p+!tf/7!tf48!tf/!#TV&3{Q3}Q3|Q1q!$ua$!$?P&~f1!$uQ6!{E$F!s+$!$uG'{!w9$!$uG+51f:f2O3Q1q!s2$O2!t>,!t\+!$ws,24!$wO$!tI%S7MQ7@!sO,!$wj,7N!tl&7NQ24!t~/g02Kg!sz%!u-L7M!u-1f<Q7Ff3!t_%<!vK%!ww+=!{d%!#<`6!x6;?!x6&S7O!x9/?!x95P!x9&P!#K90;!%H3'!#=$6Q7OO3S7Q!sb&Q!#=%0P!t\3>!t\&!#uv$g02LG!#3e&g02LiS7RQ!$^L$!#3{'!$]`&7EQ2[!{b+q!#8@&S7T!sG,1AO3!t,$7EQ11!#vk-!#~l'!$Pj51!$^0<5!#eC$7U!$+Q&]Q4B!$CW+!s]3W!$D`,@O3S7V!sP&S7W!sS&!s/+!s\+!t'0!se%>!se$!$Dg5!s;&!$Dm64\!$D[1!s=&[f3!$^Q%6O2S7X!$^GEg02MC!$@YN!$WaB!$CQ$2!vi$YQ4`!$+\&cQ3FO3S7Z!#z-,!$Y-O9O6S7[!tKA!t@&!$]A'!$vIF!uC@GQ3K!$B:A4b!$B:6S7\Q7Y!$va+!tT_7\Q3CQ3G!srKv!$]Gp:O6S7]!$2SAc!$]G,M!$IF&rO2O3S7^!$]D5!$GemBQ3CQ!yn+!u<;;O6!$e~g!$ak+D!y8&7\O3O3S7!$f#'!x;A_Q3KQ!v2-!$5=&!$5A[Mi2_4__x!s@%_!s+$!$5U/i2`4__p!sl%`!#5uA7R!${Z%0Q11!$H7%f0O2!#75%f7!s@+!#7$'24f2!$H223!$H2Jf!$sp$1qQ5Af!t2$qQ1!s0&:f<Q1qf8!$}2%7O!$}249f5O2O2f>!s>0Of6Q2;f7!ta08!taK!#<2$!#lY%7`!tL&9!s?%!$8O=!$8[H!#>C$_!s+$!$8g/!s+$`!$~H'7TQ7Sf3!$~D,!$~V&4rfD!$%^+4f7f9fOfXfYO@!yE$7i2a6__sat!%N>$ai2b!s6%!%N=$bi2c2z!yq%c!s+$P!s+$@O2Q1\p+01IO6f@f>f=O2!#QZ/!$2=$Di2d3EC!z`%d!s+$Ci2e3EC!#Q&$e!s9%!z,$!$`T$e!#A`$!#A^'1012!#?x%!sR$^!#I34Q3T!#AC+4O3S7a!#I7=4!#FA'S7b!#A1+!s^$c!#A42d!xH&d!#@P%e!tr$^!#D0&Kg02MgS7eO3f6!%+'$!tm67eQ!t`$7bQ!t05!#mD%7f!t01!#UF0f0O!vN%^!vt%!#OT+1O3g02NGQ!#Qm9f1O7O!~M%]Q6:f3!$%<'7>O2g02O_S7g!sd;O6!sb&ZQ!#QE&!#Y=+!#Q4469!#Q4$!#mp%7h!#Q45f2f0O1!tY&!t&%!#X&6i2f2BA!s2$fi2g2L!s2%g!$i\+=O6!$OH'f6O6Q1<!$?`$7ig02Q!$K0:S7jO6Q2!$9;$!$@+$;Q5NQ64Q5H!#Gm&!$'i,!#Tz,0Q!$OO5!$-W+f0!%M:,!%?d&i!sp$!sv%2!ta+!$Ps-3Q19O3!%F-0f!%F$/!s?/!%@R$Q!$j<%!%~E/Q!%~@&f3!$js36Q!$kB,!sF64!sz%!ul,!$96/4!$96:!us,i2h2E!#4^$hi2i4Ebuf!s4$!$;w$Bi2j2H!%MW$j!#X'$!v34Q42!v4A!%CR%1O2!v<:!sG&2O!vDG!sS&3O2S7k!vOAQ!sG64!$nT$!vP+5KO2S7l!$5f3!$8[8!$7?'!uh,1S7mQ5pO2O1S7nO4S7o!$88$!$/t%7mO!$/t$O1S7pO4S7q!$80-Q5x!sr-O1S7r!st+sO4S7tO2S7u!tn37qO2S7v!s=4oO2S7w!s=,!$7b-!$7W764fu!#d_%kO6Q62Q65O6Q7wQ!$6r-!uO%xO6Q7v!s?&!u]%!uH%yO6Q7u!s?'!uV$!u3%z!$6{17t!$6{/7r!v:-{O4O2S7|!sm'!sQ$7{O4S7}!$6~'7l!$6e'7~e!t&'!$>k$!$[P&4!$[P,O2Q!#5}$!sD9!#4x$h!s+$!#b|$!%PB$j!#5K%0O!{W7!%QL&!{\4y!{;0!sL&!{9G!sw2!{49!sL;!{9,!y>/!y3/!y$Ss!y$&i!y$1!xo'!x^'!xM$7|Q!wf$7~e!vk;!#4/$\01021112A01!t'$f:f8f4O!#@P$\!u9rn!u9&d!u9Q!#:r6Q7iQ7j!$^%12c!y9%!%P~d!s%,!#VI1!#V@+X!s+$Y!$tu$7V!%5sU!s606!s644[!%Nv$!%P+96!#W<+6!%Oz/6!#W[0D!sE/!t56!#WV$!%6{G!#N|U!$uB'!$o`$!%^A,Q4f!#U}d!#X7+FQ4HO3S80!#T]J!#QA[!t1,7[!t6~!#Zq&UO2S81!tA+]!vSc!#Uz$7Q2TO1O2!%7`+81Q4N!#Y05!twE5<!#S\&!#SXa!s+$!#SP5!}V?!#G]$4vf0!#R3$!#S-%2Q4K!#k^-2;f5!%P4$f9!#Jw$6mf;!sU+8Q2Of9!%I>$3!#R,'!#Q~/5!#SaP!#Qavf0Q2XQ2^Q4yQ2PQ2N!%Pz4!$cU/9fFfJfLfMO!$[=$!$^wUaQ5b!$mg45VQ2OQ5c!%NR$8!$'a2!sN,Z!sN$X!%M7%!sK0!$md'!sK&[!sK1!%QLU1!%uf@!{/?5^!#\S+5_!{o1!%tyK1!%9p+!s%,4u!yDB!#mR$83!sV&83!$i{%!#XE&!%uY/!xK,O!%PPZ!$d:&!xI'!wH%82O2e!s:'O9Q1l!#O;%4{eO4i2k3HPR!sh$k!s+%Q4oQ!$zKG3f2O6O6Q1!%Wg+hi2l4LENB!s4$li2m4Hbb!sB%mi2n4Hbv!s4%n!s+$ii2o3H!&#W%!$^o$!#@T$T!#X/10!#X/1Ci2p4Ele!sm%pi2q3Fwb!s3$qi2r2Fw!s2$ri2s2F!t,%si2t2F!#YU$ti2u2R!&$g$ui2v2S!tE%vi2w2SV!s2$w!tQB[i2x3F1!{=%xi2y3F1!%^F$y!s`?0!u3$z3F1!s3%z!sSE{2F9!s2${!sRE|2F8!s2$|!sR+1!sR;}2F7!s2$}!sRE~2F!#7~$~!sRD302F!|N$30!sRE12F!}$$31!sRE22F3!sR$2!sRE32F!w`$33!sRE42F!x#$3!$+f%n21!sR6!z4$353P1!tS%5i363P!xn%36!w`D373P!y6%37!sSE83P!y6%38!sSE92P!y6$39!sRE:2P!y6$3:!sRE;2P!y6$3;!vbE<2P!y6$3<!sRE=2P!y6%=!sRE>2P!y6%>!sRE?2P!wa%?!sRE@2P!x$%@!sREA2P!x#%A!sR?!#ey'jo").
Qed.

Lemma emit_facts :
  let d := tfb_branch (ov_X6 s) (fb_buf s) (fb_len s) in
  EMIT (tfb_emit d (ov_X6 s) (ov_mb s) (fb_buf s) (fb_len s) last)
  /\ match d with
     | 0 => stat_ok PBL last (ov_X6 s)
     | 1 => RefFlushBlk12.dyn_ok PBL last (ov_X6 s) (ov_mb s)
     | _ => sto_ok PBL (ov_X6 s) (fb_buf s) (fb_len s) last
     end.
Proof.
  cbv zeta. destruct (branch_cases (ov_X6 s) (fb_buf s) (fb_len s)) as [E|[E|E]]; rewrite E.
  - destruct (stat_branch E) as [A B]. split; [exact B | exact A].
  - destruct (dyn_branch E) as [A B]. split; [exact B | exact A].
  - destruct (sto_branch E) as [A B]. split; [exact B | exact A].
Qed.

Record FIN (y s8 : deflate_state) : Prop := {
  fi_nb : nb_view s8 = nb_view (init_block y);
  fi_pend : 0 <= ds_pending s8 /\ 8 * ds_pending s8 <= ov_W y + 7;
  fi_W : ov_W s8 <= ov_W y + 7;
  fi_bv : 0 <= ds_bi_valid s8 <= 16;
  fi_bv_last : last <> 0 -> ds_bi_valid s8 = 0;
  fi_bb : 0 <= ds_bi_buf s8 < 2 ^ 16;
  fi_pbl : arr_len (ds_pending_buf s8) = arr_len (ds_pending_buf y);
  fi_pbb : PBB s8 }.

Lemma fin_facts : forall y, EMIT y -> FIN y (tfb_fin last y).
Proof.
  intros y [NB WY BV BB PB PL PE PW]. unfold tfb_fin. cbv zeta.
  pose proof (init_block_facts y) as IBy. pose proof (ib_strm _ _ IBy) as Estrm. pose proof (ib_po _ _ IBy) as Epo. pose proof (ib_lbs _ _ IBy) as Elbs.
  pose proof (ib_bv _ _ IBy) as Ebv. pose proof (ib_bb _ _ IBy) as Ebb. pose proof (ib_pend _ _ IBy) as Epend. pose proof (ib_pb _ _ IBy) as Epb.
  assert (WI : ov_W (init_block y) = ov_W y) by (unfold ov_W; rewrite Epend, Ebv; reflexivity).
  assert (PBI : PBB (init_block y)) by (unfold PBB; rewrite Epb; exact PB).
  destruct (Z.eqb_spec last 0) as [L0|L0]; cbn [negb].
  - constructor.
    + reflexivity.
    + rewrite Epend. unfold ov_W in *. lia.
    + rewrite WI. lia.
    + rewrite Ebv. exact BV.
    + intros X. exfalso. exact (X L0).
    + rewrite Ebb. exact BB.
    + rewrite Epb. reflexivity.
    + exact PBI.
  - pose proof (bi_windup_facts (init_block y) ltac:(rewrite Ebv; exact BV)) as (Wnb & Wbv & Wbb & Wp1 & Wp2 & Wlen & Wfr & Wpbb).
    constructor.
    + exact Wnb.
    + rewrite WI in Wp2. rewrite Epend in Wp1. lia.
    + unfold ov_W at 1. rewrite Wbv. rewrite WI in Wp2. lia.
    + rewrite Wbv. lia.
    + intros _. exact Wbv.
    + rewrite Wbb. lia.
    + rewrite Wlen, Epb. reflexivity.
    + apply Wpbb. exact PBI.
Qed.

Lemma total_out_cset_data_type : forall c dt, cs_total_out (cset_data_type c dt) = cs_total_out c.
Proof. intros c dt; destruct c; reflexivity. Qed.

Lemma tree_lens_nb : forall a b, nb_view b = nb_view a -> tree_lens a -> tree_lens b.
Proof.
  intros a b E T. pose proof (nb_view_facts _ _ E) as (_ & _ & _ & _ & _ & _ & Vfc & Vdl & _ & _ & _ & _ & _ & _ & Vbc & Vhp & Vdp & _).
  unfold tree_lens in *. rewrite <- !tree_fc_TL, <- !tree_fc_TD, <- !tree_fc_TB, <- !tree_dl_TL, <- !tree_dl_TD, <- !tree_dl_TB in *.
  rewrite !Vfc, !Vdl, Vbc, Vhp, Vdp. exact T.
Qed.

Lemma set_block_start_facts : forall x v,
  ds_bi_valid (set_block_start x v) = ds_bi_valid x /\ ds_bi_buf (set_block_start x v) = ds_bi_buf x /\ ds_pending (set_block_start x v) = ds_pending x
  /\ ds_pending_out (set_block_start x v) = ds_pending_out x /\ ds_strm (set_block_start x v) = ds_strm x /\ ov_W (set_block_start x v) = ov_W x.
Proof. intros x v. unfold ov_W. destruct x; repeat split; reflexivity. Qed.

Theorem flush_facts : flush_ok s last /\ fb_post s last (tr_flush_block s (fb_buf s) (fb_len s) last).
Proof.
  pose proof X6n as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13). pose proof FEn as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12).
  assert (EPBL : PBL = ds_lit_bufsize s * 4) by reflexivity. assert (Elbs : lbs = ds_lit_bufsize s) by reflexivity.
  pose proof emit_facts as EF. cbv zeta in EF. destruct EF as [EMy BRANCH].
  assert (EPRE : tfb_pre s (fb_buf s) (fb_len s) last = tfb_emit (tfb_branch (ov_X6 s) (fb_buf s) (fb_len s)) (ov_X6 s) (ov_mb s) (fb_buf s) (fb_len s) last) by (apply tfb_pre_ov; lia).
  remember (tfb_branch (ov_X6 s) (fb_buf s) (fb_len s)) as d eqn:Ed.
  remember (tfb_emit d (ov_X6 s) (ov_mb s) (fb_buf s) (fb_len s) last) as y eqn:Ey.
  assert (E8 : tr_flush_block s (fb_buf s) (fb_len s) last = tfb_fin last y) by (rewrite tr_flush_block_eq, EPRE; reflexivity).
  pose proof (fin_facts y EMy) as FI8.
  set (s8 := tfb_fin last y) in *.
  pose proof EMy as [NBy Wy BVy BBy PBy PLy PEy PWy]. destruct FI8 as [NB8 PE8 W8 BV8 BVL8 BB8 PL8 PB8].
  pose proof (init_block_facts y) as IBy.
  pose proof (nb_view_facts _ _ NBy) as (Vlbs & Vsn & Vpo & Vstrm & Vlev & Vstr & Vfc & Vdl & Vlm & Vdm & Vol & Vsl & Vbs & Vss & Vbc & Vhp & Vdp & Vmat & _).
  pose proof (nb_view_facts _ _ NB8) as (Wlbs & Wsn & Wpo & Wstrm & Wlev & Wstr & Wfc & Wdl & Wlm & Wdm & Wol & Wsl & Wbs & Wss & Wbc & Whp & Wdp & Wmat & _).
  pose proof (ib_strm _ _ IBy) as Istrm. pose proof (ib_po _ _ IBy) as Ipo. pose proof (ib_lbs _ _ IBy) as Ilbs.
  pose proof (ib_bv _ _ IBy) as Ibv. pose proof (ib_bb _ _ IBy) as Ibb. pose proof (ib_pend _ _ IBy) as Ipend. pose proof (ib_pb _ _ IBy) as Ipb.
  assert (TLy : tree_lens y) by (apply (tree_lens_nb (ov_X6 s)); [exact NBy | exact (tp_tl6 _ TP)]).
  assert (PP8 : 0 <= ds_pending s8 /\ ds_pending s8 + 2 <= PBL) by (lia).

  assert (SAFE : fb_safe s (fb_buf s) (fb_len s) last).
  { unfold fb_safe. cbv zeta. rewrite F2.
    split; [lia|]. split; [exact (fe_dt _ _ FE)|]. split; [lia|].
    split; [intros i Hi; rewrite <- tree_fc_TL; apply (fe_fc _ _ FE)|].
    split.
    - rewrite EPRE. unfold post_ok. split.
      + unfold BINV. lia.
      + intros HL. pose proof (bi_windup_facts (init_block y) ltac:(rewrite Ibv; exact BVy)) as (_ & _ & _ & _ & Wp2 & _).
        unfold ov_W in Wp2, Wy. rewrite Ipend, Ibv in Wp2. lia.
    - replace (0 <? ds_level s) with true by (symmetry; apply Z.ltb_lt; lia).
      apply (proj2 (hi_ok_ov _ _ _ _ _)).
      split; [exact (tp_h1 _ TP)|]. split; [exact (tp_h2 _ TP)|].
      split; [rewrite (tp_h3 _ TP); pose proof (tp_lmax _ TP); unfold L_CODES in *; lia|]. split; [exact (tp_h4 _ TP)|].
      split; [intros i _; apply (tp_h5 _ TP)|]. split; [intros i _; apply (tp_h6 _ TP)|].
      split; [rewrite (tp_h7 _ TP); pose proof (tp_dmax _ TP); unfold D_CODES in *; lia|]. split; [exact (tp_h8 _ TP)|].
      split; [intros i _; apply (tp_h9 _ TP)|]. split; [intros i _; apply (tp_h10 _ TP)|].
      split; [exact (tp_h11 _ TP)|]. split; [split; [exact (tp_h12 _ TP) | intros i _; apply (tp_h12' _ TP)]|].
      split; [exact (proj1 (tp_h13 _ TP))|]. split; [exact (proj2 (tp_h13 _ TP))|]. split; [rewrite (tp_h14 _ TP); lia|].
      rewrite <- Ed. exact BRANCH. }
  split.
  -
    unfold flush_ok. cbv zeta.
    change (if 0 <=? ds_block_start s then Some (wrap32 (ds_block_start s)) else None) with (fb_buf s).
    change (wrap64 (ds_strstart s - ds_block_start s)) with (fb_len s). rewrite E8. fold s8.
    split; [exact SAFE|]. split; [unfold BINV; lia|].
    split; [exact (fe_diff _ _ FE)|]. split; [exact (fe_bs _ _ FE)|]. split; [exact (fe_str _ _ FE)|]. split; [exact (fe_look _ _ FE)|]. split; [exact (fe_wb _ _ FE)|].
    destruct (set_block_start_facts s8 (ds_strstart s8)) as (B1 & B2 & B3 & B4 & B5 & B6).
    pose proof (bi_flush_facts (set_block_start s8 (ds_strstart s8)) ltac:(rewrite B1; exact BV8) ltac:(rewrite B2; exact BB8)) as (Fnb & Fbv & Fbb & Fp1 & Fp2 & FW & Flen & Ffr & Fpbb).
    pose proof (nb_view_facts _ _ Fnb) as (_ & _ & Fpo & Fstrm & _).
    unfold tr_flush_bits.
    split; [unfold BINV; rewrite B1, B2, B3; lia|].
    split; [rewrite B6 in Fp2; lia|].
    split; [rewrite B6 in Fp2; rewrite B3 in Fp1; lia|].
    split; [rewrite Fpo, B4, Wpo, Ipo, Vpo, P7; lia|].
    split.
    + unfold fp_len. rewrite Fpo, B4, Wpo, Ipo, Vpo, P7. rewrite wrap32_id by (rewrite B6 in Fp2; lia).
      rewrite B6 in Fp2. destruct (Z.ltb_spec (cs_avail_out (ds_strm (bi_flush (set_block_start s8 (ds_strstart s8))))) (ds_pending (bi_flush (set_block_start s8 (ds_strstart s8))))); lia.
    + rewrite Fstrm, B5, Wstrm, Istrm, Vstrm, (tp_strm6 _ TP). destruct (tp_X0 _ TP) as (dt & EX0 & _). rewrite EX0, strm_set_strm, total_out_cset_data_type. exact (fe_tout _ _ FE).
  -
    rewrite E8. fold s8.
    constructor.
    + subst s8. rewrite <- E8. apply tfb_lz_view.
    + intros A g K. subst s8. rewrite <- E8. apply (k_tr_flush_block g K).
    + destruct (tp_X0 _ TP) as (dt & EX0 & Rdt). exists dt. rewrite Wstrm, Istrm, Vstrm, (tp_strm6 _ TP), EX0, strm_set_strm. split; [reflexivity|].
      destruct Rdt as [->|R]; [exact (fe_dt _ _ FE) | lia].
    + rewrite Wsn. apply (ib_sn _ _ IBy).
    + rewrite Wmat. apply (ib_matches _ _ IBy).
    + rewrite Wol. apply (ib_ol _ _ IBy).
    + rewrite Wsl. apply (ib_sl _ _ IBy).
    + intros c Hc. rewrite <- tree_fc_TL, Wfc, tree_fc_TL. apply (ib_L _ _ IBy TLy c Hc).
    + intros dd Hd. rewrite <- tree_fc_TD, Wfc, tree_fc_TD. apply (ib_D _ _ IBy TLy dd Hd).
    + intros bb Hb. rewrite <- tree_fc_TB, Wfc, tree_fc_TB. apply (ib_B _ _ IBy TLy bb Hb).
    + apply (tree_lens_nb (init_block y)); [exact NB8 | apply (ib_tl _ _ IBy); exact TLy].
    + intros t i. rewrite Wfc. apply (ib_fcT _ _ IBy). intros t' i'. rewrite Vfc. apply (tp_fc6 _ TP).
    + intros t i. rewrite Wdl, (ib_dl _ _ IBy), Vdl. apply (tp_dl6 _ TP).
    + intros i. rewrite Wdp, (ib_depth _ _ IBy), Vdp. apply (tp_depth6 _ TP).
    + intros i Hi. rewrite Wbc, (ib_blc _ _ IBy), Vbc. apply (tp_blc6 _ TP). exact Hi.
    + lia.
    + rewrite Wpo, Ipo, Vpo. exact P7.
    + exact BV8.
    + intros HL. rewrite (BVL8 HL). lia.
    + exact BB8.
    + rewrite PL8, PLy. reflexivity.
    + exact PB8.
Qed.

Lemma stat_W : tfb_branch (ov_X6 s) (fb_buf s) (fb_len s) = 0 ->
  ov_W (tfb_emit 0 (ov_X6 s) (ov_mb s) (fb_buf s) (fb_len s) last) = ds_bi_valid s + 3 + ds_static_len (ov_X6 s).
Proof.
  intros HB.
  pose proof X6n as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & _). pose proof FEn as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12).
  destruct stat_val as [SV SB]. pose proof (N_range s OP) as RN. fold N in RN.
  set (y0 := send_bits (ov_X6 s) (Z.shiftl STATIC_TREES 1 + last) 3).
  set (W0 := ds_bi_valid s + 3).
  set (cost := dcost static_ltree_dl static_dtree_dl s).
  assert (Ecost : forall j, cost j = scost s j) by (intros; reflexivity).
  assert (Esum : forall n, zsum cost 0 n = zsum (scost s) 0 n) by (intros; apply zsum_ext; intros; apply Ecost).
  assert (HE : 0 <= arr_get static_ltree_dl END_BLOCK <= 15) by (pose proof (static_ltree_dl_bound END_BLOCK); lia).
  assert (EEND : arr_get static_ltree_dl END_BLOCK = 7) by reflexivity.
  assert (TOTALE : W0 + zsum cost 0 (Z.to_nat N) + arr_get static_ltree_dl END_BLOCK <= 8 * arr_len (ds_pending_buf s)).
  { rewrite F2, Esum, EEND. subst PBL lbs W0. lia. }
  assert (TOTAL : W0 + zsum cost 0 (Z.to_nat N) <= 8 * arr_len (ds_pending_buf s)) by lia.
  assert (PREFIX : forall k, 0 <= k < N -> W0 + zsum cost 0 (Z.to_nat k) <= 8 * (ds_lit_bufsize s + 3 * k)).
  { intros k Hk. rewrite Esum. pose proof (zsum_bound (scost s) 0 (Z.to_nat k) 31 ltac:(lia) ltac:(intros; apply (scost_bound s OP); fold N; lia)). subst W0 lbs. lia. }
  assert (HlenL : forall j, 0 <= j < N -> 0 <= arr_get static_ltree_dl (sym_lcode s j) <= 15).
  { intros j Hj. pose proof (static_ltree_dl_bound (sym_lcode s j)). lia. }
  assert (HlenD : forall j, 0 <= j < N -> sym_isdist s j = true -> 0 <= arr_get static_dtree_dl (sym_dcode s j) <= 15).
  { intros j Hj _. pose proof (static_dtree_dl_bound (sym_dcode s j)). lia. }
  assert (Hroom : ds_lit_bufsize s + 3 * N + 3 <= arr_len (ds_pending_buf s)) by (rewrite F2; subst PBL lbs; lia).
  assert (Hbv6 : 0 <= ds_bi_valid (ov_X6 s) <= 16) by (rewrite P4; lia).
  pose proof (nb_view_facts _ _ (send_bits_nb_view (ov_X6 s) (Z.shiftl STATIC_TREES 1 + last) 3)) as (V1 & V2 & V3 & V4 & V5 & V6 & Vfc & Vdl & _). fold y0 in V1, V2, V3, V4, V5, V6, Vfc, Vdl.
  assert (CB0 : CBI s static_ltree_dl static_dtree_dl N W0 0 y0).
  { constructor.
    - lia.
    - rewrite V1. exact P5.
    - subst y0. rewrite sb_pbl, P1. reflexivity.
    - rewrite V2. exact P6.
    - subst y0 W0. rewrite send_bits_W. change (zsum _ 0 (Z.to_nat 0)) with 0. unfold ov_W. rewrite P2, P4. lia.
    - subst y0. apply send_bits_biv; [exact Hbv6 | lia].
    - subst y0. apply send_bits_PBB. unfold PBB. rewrite P1. exact F12.
    - subst y0. pose proof (send_bits_pending_mono (ov_X6 s) (Z.shiftl STATIC_TREES 1 + last) 3). rewrite P2 in *. lia.
    - intros i Hi. subst y0. rewrite send_bits_frame by lia. rewrite P1. reflexivity. }
  assert (BB0 : 0 <= ds_bi_buf y0 < 2 ^ 16) by (subst y0; apply send_bits_bib; lia).
  pose proof (compress_block_facts s static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl N W0
                (proj1 RN) F2 Hroom (op_syms _ OP) HlenL HlenD PREFIX TOTAL HE TOTALE y0 CB0 BB0) as CBF.
  cbv zeta in CBF. destruct CBF as (WF & _).
  assert (EM : tfb_emit 0 (ov_X6 s) (ov_mb s) (fb_buf s) (fb_len s) last = compress_block y0 static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl) by reflexivity.
  rewrite EM, WF, Esum, EEND, SV. subst W0. lia.
Qed.

Lemma dyn_W : tfb_branch (ov_X6 s) (fb_buf s) (fb_len s) = 1 ->
  ov_W (tfb_emit 1 (ov_X6 s) (ov_mb s) (fb_buf s) (fb_len s) last) <= ds_bi_valid s + 3 + ds_opt_len (ov_X6 s)
  /\ ds_opt_len (ov_X6 s) < ds_static_len (ov_X6 s).
Proof.
  intros HB.
  pose proof X6n as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & _). pose proof FEn as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12).
  pose proof (tp_mb _ TP) as Rmb. pose proof (tp_lmax _ TP) as RL. pose proof (tp_dmax _ TP) as RD.
  pose proof (branch1_lt _ _ _ (tp_opt _ TP) (tp_stat_range _ TP) HB) as LT.
  destruct stat_val as [SV SB]. pose proof dyn_total as DT.
  destruct HDRs as [[NB13 W13 BV13 BB13 PL13 PE13 PB13 PR13] OKs].
  set (W0 := ds_bi_valid s + ov_hdr s).
  set (cost := dcost (ds_dyn_ltree_dl (ov_X6 s)) (ds_dyn_dtree_dl (ov_X6 s)) s).
  assert (TOTALE : W0 + zsum cost 0 (Z.to_nat N) + arr_get (ds_dyn_ltree_dl (ov_X6 s)) END_BLOCK <= 8 * arr_len (ds_pending_buf s)).
  { rewrite F2. subst PBL lbs W0 cost. lia. }
  assert (HE : 0 <= arr_get (ds_dyn_ltree_dl (ov_X6 s)) END_BLOCK <= 15).
  { pose proof used_E as X. rewrite Len_eq, tree_dl_TL in X. lia. }
  assert (TOTAL : W0 + zsum cost 0 (Z.to_nat N) <= 8 * arr_len (ds_pending_buf s)) by lia.
  assert (PREFIX : forall k, 0 <= k < N -> W0 + zsum cost 0 (Z.to_nat k) <= 8 * (ds_lit_bufsize s + 3 * k)).
  { intros k Hk. pose proof (HOV s OP HB k ltac:(subst N; exact Hk)) as X. unfold ov_wpos, ov_rpos, ov_LD, ov_DD in X. subst W0 cost. lia. }
  assert (HlenL : forall j, 0 <= j < N -> 0 <= arr_get (ds_dyn_ltree_dl (ov_X6 s)) (sym_lcode s j) <= 15).
  { intros j Hj. pose proof (used_L j Hj) as X. rewrite Len_eq, tree_dl_TL in X. lia. }
  assert (HlenD : forall j, 0 <= j < N -> sym_isdist s j = true -> 0 <= arr_get (ds_dyn_dtree_dl (ov_X6 s)) (sym_dcode s j) <= 15).
  { intros j Hj Hd. pose proof (used_D j Hj Hd) as X. rewrite Len_eq, tree_dl_TD in X. lia. }
  assert (Hroom : ds_lit_bufsize s + 3 * N + 3 <= arr_len (ds_pending_buf s)) by (rewrite F2; subst PBL lbs; lia).
  pose proof (nb_view_facts _ _ NB13) as (V1 & V2 & V3 & V4 & V5 & V6 & Vfc & Vdl & _).
  assert (CB0 : CBI s (ds_dyn_ltree_dl (ov_X6 s)) (ds_dyn_dtree_dl (ov_X6 s)) N W0 0 X13).
  { constructor.
    - pose proof (N_range s OP). subst N. lia.
    - rewrite V1. exact P5.
    - rewrite PL13. subst PBL. symmetry. exact F2.
    - rewrite V2. exact P6.
    - rewrite W13. change (zsum _ 0 (Z.to_nat 0)) with 0. subst W0. lia.
    - exact BV13.
    - exact PB13.
    - exact PE13.
    - intros i Hi. rewrite (PR13 i Hi). rewrite P1. reflexivity. }
  pose proof (compress_block_facts s (ds_dyn_ltree_fc (ov_X6 s)) (ds_dyn_ltree_dl (ov_X6 s)) (ds_dyn_dtree_fc (ov_X6 s)) (ds_dyn_dtree_dl (ov_X6 s)) N W0
                (proj1 (N_range s OP)) F2 Hroom (op_syms _ OP) HlenL HlenD PREFIX TOTAL HE TOTALE X13 CB0 BB13) as CBF.
  cbv zeta in CBF. destruct CBF as (WF & _).
  assert (EM : tfb_emit 1 (ov_X6 s) (ov_mb s) (fb_buf s) (fb_len s) last
               = compress_block X13 (ds_dyn_ltree_fc (ov_X6 s)) (ds_dyn_ltree_dl (ov_X6 s)) (ds_dyn_dtree_fc (ov_X6 s)) (ds_dyn_dtree_dl (ov_X6 s))).
  { rewrite (emit1_eq (ov_X6 s) last (ov_mb s) ltac:(lia)). fold X13.
    rewrite <- !tree_fc_TL, <- !tree_fc_TD, <- !tree_dl_TL, <- !tree_dl_TD, !Vfc, !Vdl. reflexivity. }
  split; [| exact LT]. rewrite EM, WF. subst W0 cost. lia.
Qed.

Lemma sto_W : tfb_branch (ov_X6 s) (fb_buf s) (fb_len s) = 2 ->
  ov_W (tfb_emit 2 (ov_X6 s) (ov_mb s) (fb_buf s) (fb_len s) last) = 8 * (tsb_hP (ov_X6 s) + 4 + fb_len s)
  /\ fb_buf s <> None.
Proof.
  intros HB.
  pose proof X6n as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13). pose proof FEn as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11 & F12).
  pose proof (fe_diff _ _ FE) as Fd.
  assert (Elen : fb_len s = ds_strstart s - ds_block_start s) by (unfold fb_len; apply wrap64_id; lia).
  pose proof (branch2_le (ov_X6 s) (fb_buf s) (fb_len s) (tp_opt _ TP) (tp_stat_range _ TP) ltac:(rewrite Elen; lia) HB) as [LE NB].
  assert (Hbv6 : 0 <= ds_bi_valid (ov_X6 s) <= 16) by (rewrite P4; lia).
  assert (Hbb6 : 0 <= ds_bi_buf (ov_X6 s) < 2 ^ 16) by (rewrite P3; exact F5).
  assert (EM : tfb_emit 2 (ov_X6 s) (ov_mb s) (fb_buf s) (fb_len s) last = tr_stored_block (ov_X6 s) (fb_buf s) (fb_len s) last) by reflexivity.
  split; [| exact NB].
  rewrite EM. rewrite (tr_stored_block_eq (ov_X6 s) (fb_buf s) (fb_len s) last Hbv6 Hbb6).
  unfold tsb_tail. cbv zeta. unfold ov_W. rewrite upd4_pending, upd4_bi_valid. lia.
Qed.

End Flush.

Theorem FB_CALL_intro : OVERLAY_CORE -> FB_CALL.
Proof. intros HOV s last FE. exact (flush_facts s last FE HOV). Qed.
