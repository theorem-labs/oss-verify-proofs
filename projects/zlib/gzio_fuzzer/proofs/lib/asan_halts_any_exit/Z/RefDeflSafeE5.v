(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflSafeE5.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 3 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import BitsModel2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import CompressModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ScanModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import TrSmallModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import GenBitlenModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeZ.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefCompressBlk1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefSendTree3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefSendTree4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefFlushBlk12.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefFlushBlk13.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFastM.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflFast6.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeB5.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import DeflateOverlay.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeFB.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeE1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeE2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeE3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import RefDeflSafeE4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefDeflSafeE5 () := KReplay.lz_vm "#%L{I47Corelib4Init5Logic2eq00!s@,7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit1Z?FlushBlockModel:tfb_branch!t#a>DeflateOverlay5ov_X6!syp6fb_buf!sztlenK!w8?2!sD=8positive03C:!te_=RefDeflSafeE55!wk$3X6n!y;83and!xvc6ZIface3arr!soa<!vo&State>ds_pending!wqe!t$0:!t$,!ws@1!tBn9ds_bi!u?r;!s{%valid!w@rlit_bufsize!u#rsym_nextC56Stdlib6ZArith6BinInt1Z3mul!|5G1!z'zout!t$n8ds_level!vestrategy!u{rblock_start!u#u!s}s9ds_window!s{s_!{_e=Ref!#;g%k126dyn_ok!#9go5ov_mbI!#8{s4EMIT!#>[r8tfb_emit!#:{uFEn!#3T;2le!#3SF2!uda!#;I%7arr_le!t\?!#5N=pow!sC=sub!zNbCompress!wU$3PBB!{Fe!wP+35tp_mb!sxo7tp_lmax!~9n=ds_l_max_cod!#:vn7L_CODES!uvsd!uvud!uvxD!uvt5:!#Jh$1_lt!vuo6tp_op!syp=tp_stat_rang!vuo:ds_opt_len!xtrstatic!t#$!#75s8!v&$val!#4{<ad!#F-b!tF-Z4zsum!sva!#<H2scos!#7P<6to_na!#:hu9dyn_total!uEp6ov_hdr!vAqd!vA$!zUm?ds_dyn_ltree_dl!t%vd!t%h!#>&-ge!#FNoEND_BLOCK!yqu4HDRsI!#7Fm3HDR!#DSb9SendModel6sbs!#GFc!#HA08hd_calls!#3qdSendTree4>send_!y]$safeK!xjm7!s{$id01!s{w2!#[C19Datatypes4prod00I!tCm5cstrm!y1c!z'017nb_view!#4qo4ov_WC!#^T68eq_ind_rK!#e/:1!tXqnsym!#9e;>pow_pos_nonneg!#`V74True00!sj<:pow!sf&K!xy<list02I4!sj&9micromega:ZM!s1';!t#%!uh$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!t5K5!sOK7!v+N1!wLB1I!sFA!w@76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!vOC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!xR8!t|34K!t|L!su77EnvRing5PExpr!w@8!sI2!{oE3Op2!spG!y[>!v=$!sF=6option!tZ8!v?35!sJF!t{F5!umI1!sMI5!t?E4!yr<8B!u-&!sH6!}g-CZ!sT$Checker_sou!zO?bool00K!sFA1!t@A=!t@0!sR6!}?&4find!#DRt6used_E!#FPm3Len!#<P76!#<P$C!#@zr!#ISb!#V'1Len_eq!syo:!tu&_TL!x/u2OP!#?~o7ov_wpos!s{trpos!z~{L!t|p9sym_l!#^nd!s}2:sym_isdist!u~{D!u~ud!u~e!{t;DK!#5p?!#As/3!#Jyn=!#Jy%_facts!#4?n!#uK$mI!#5:ri!$'8c!s{6fc!syn;ds_bl_count!vprheap!syn8ds_depth!szn:ds_matche!yeo<ds_lookahea!#;~n?!t|'_lengthK!|jm43CBI!#S1b!#5707N!#k+%!#?;:sym!#DpC!#Nn%4!#Dr=3Pol!#Gf-!$2=53I!vHs!#Y%n4Dc!#x>%!$'Z%!#55r!#f-0!#3Eo!#f-0fc!x[85proj!#Y}p7op_sym!vDb5Trees>!wE1!#8Sm=d!s3%_state!yKd!#~U/A!yK2!#ehb?Ref!t/'Blk1@!t-+len!#foh!~z,4hX1!#>Yn!#@+%fc_TD!s}yL!uuo8emit1_eq!#c;73and!$;9c!t>-Z;zsum!#b1%!#v$<of_na!#|\n4;cost!tF'!#7g4;ZifyClasses7rew_iff!$>i=ax!sjB9and_morph!sOB6eq!t:$!sLA5mkrel!#hC8iff_refl!t7Cmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#dx?0!t6?@!xp%_!#{y$_eq!wS<8max_spec!$QD8or!#b[G6!|ao<!$<d$_intro!#\`D7!#>n=N!$8qb!#v&+4BINV!#<]m=!#H|$!#NI%!#t,v!#7<o5tp_B!#77udl_T!$:ro6tp_dl6!sysfc6!xkz!#CKb!#;,:!$>hsLD!sxsDDK!$G-y!#Lme!$$b'37stat!#Amc!#Ex$9send_bits!#=U<shift!$0Yn<STATIC_TRE!$>,b!#JQ0!$:0&!#g+g!t%8!$2\h!#Az/8zsum_ex!#AWa8!x>$TabE!u|2_bou!#k'b!~32!u$$!s}s5;scost!s~g!v&4d!v&0!#=8+5Lists7ListDef6Forall02C!#@y;s!sd/!#r<2prod!#V--!t+9!#}l,!sG9!$/[oA!~?+_!$/eg!$6l/_pb!#pyn1;!t{,W!s~o=!s~,biv!t$z!$Rkp1F!t$,!$b3&mono!t1o?!t1,frame!w9|b!#83{!#\ap!#34/!t%c!|8,7sb_room!tyn8Buf!$b>i!wz+47ci!z&$!sze!#@;+6sto!#[%oFB7fe_diff!szo6fe_str!syo5fe_ws!sxt!|Zb!$K?%9wrap64_i!#=Xo!$Ye%2_le!#Ye<div!#XI73not!#Vb;!$3r&!$@'<8leb!#V86!sj,8BoolSpec!sl>3leb!$5GC1!wIh6wrap3!#Za69SatDivModCZ_div!#^#%!#^-'!v[69False_ind!#I><leb_le!yUm32_i!t==7div_mo!t^>modulo!sF<=mod_pos!#D?%!sM@neg!sM25!#\p$PreOmega1Z;div_0_r_!$y,-!sL5mod!sL'!#\WE7!#]=75!wS$!#CNb!#N_$?tr_stored!#kT$!#9:aTrSmall!$p\%sb_tail!szn6tsb_hA!sxtP!sxn<!sx%!$e@g!s~/@!vn'!#C7&!t&nB!xu2!$9Gc!#b$,upd4!~th4parr!#MR;4negb!#6w<eq!#:xh8arr_blit!|8slenA!#;sm1<upd4!#NSh!#HI1!t#$!%1Jh!u%7!{Dh!#O_1!u%'!%4Jc!$e/-s!$e/b!ss&5wrap8!zy<4la!#GZb!#>Q-16!#_qAr!tX>no!{^o:!#7t$!$sBd!uV&;!%$i%!w`$!#3-;andb!xsmin!ssb:Bit!$%O$25sb_n!tji;!yj$!#9zf!vz/get!vz$!#F]<tb!w?<9andb_prop!#Dr=tb_lt!$QWA!%/-h<!uG'!#7sd!sx/len!sxf!#4m0@!#5n-_buf".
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
  ltac2:(KReplay.run1z (kr_t_RefDeflSafeE5 ()) [] "#&u\p%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10g000JS11g000hg002AS12p,1sO1g003TS13!s4+4hS14!s4%O3g006<S15g006ZS16!s:&7?g008US17Q!t'$90S18g00:9S19Q!t%'O1S1:Q19!ss'S1;Q!sX$Q!tX$;SS1<!sS0=g00<iS1>O3S1?!sR/=GS1@!sR0AQ1@!t#,B!sS/>\S1C!sS0DQ1C!sS,E!sS/@3S1F!sS0Gp,3lbsO3S1H!sP/AMS1I!sP0Jg00BdS1KQ!v@$CAS1LQ!vC$1S1Mp,1NO2S1NO3S1O!sp/CfS1P!sp0QQ!uk%R!sM/E@S1S!sM0TQ1S!u>,U!sS/FTS1V!sS0WQ1V!sS,X!sS/GkS1Y!sS0ZQ1Y!sS'!sP/IES1[!sP0\Q1[!sP38g00J\S1]!sP0^Q1]!sP,!sw&L1S1_!sM0`Q1_!sM'O2O2O2S1aO2S1bO2S1cO2S1dO2S1eO2S1fO2S1gO2S1hO2S1iO2!tR$;Q1iQ17g00MFp,3PBLp,4lastQ!{N-NYS1j!t8&4S1kg00OlS1lg00QEQ15!x%$!sW+Q!sR'Q!|''Q!{~'!t&&O6S1mO1S1nO2S1of0!tV+Q1?Q1hQ!s:%!s1%7Q1BQ1g!s:&!s1%7Q1EQ1f!s:&!s1%7Q1HQ1e!s:&!s1%7Q1OQ1d!s:&!s1%7Q1RQ1c!s:&!s1%7Q1UQ1b!s:&!s1%7Q1XQ1a!s:&XQ1ag00R\!s?$7g00T2S1p!z~%TNS1qQ!s%B!{D&rO1S1sO1S1tO1S1uO1!s$,S1vO1S1w!|V&2Q1p!s1%!w&$!ss/v!sY,xO1S1y!xl%z!z@/U3S1{Q11!#3O+2S1|!xS%O3S1}!sS+Q1<!wo'!|[$~!u[%Q1pQ1>!~`,2S20!s:$!s7&!td$LQ!}q,2!s'$!zH%23!sk1!#3z&2g00V@S24!s9+g00V\S25!u['!sr&6!s6$tO1S27O2S28!s}%9!u+-I!tV'NO3S2:!t?/!#3J%2;!vb$1Ng00W9S2<!vn-6!uI%=!s~%>!s~-P!v+/2?!s~-!{Q'!#3S&2!s<$S!v-1rO1S2@O1!t#%A!u~1V!s`0V!s`-!s]$B!s[%C!uB1!|D%!x~%!}T&!u7'O2S2Dg00WVS2E!wo,FO2S2GO2S2HO2S2IO2S2JO2S2KO2S2LO2S2MO2S2!vC$O!~k&zQ2O!{V&!s1%7Q1}Q2N!s:&!s1%7Q1~Q2M!s:&!s1%7Q23Q2L!s:%!s1&7Q29Q2K!s:&!s1%7Q2:Q2J!s:&!s1%7Q2>Q2I!s:&!s1%7Q2?Q2H!s:&!s1%7Q2AQ2G!s:&!s1%7Q2CQ2F!s:&!s1%7Q2DQ!v%'!s@&!s7,g00Xfp,1sp,2TP!un&pQ26!#4d'!w`&j!w`-qQ!x=$1S2PO2!{$$Z8!sj51>g00[LS2Q!#7L-2RO2Q24Q2Rg00\e!sf&^!sf;_LS2!#:Y/2T!sf&Tg00`!sf'b8!#6m,!#6d2g00cO!t--g00db!s6-p+01FO6Q24g00f<S2U!t?0Vg00gRS2W!s<0X!sn$hkQ!|5+2Xg00jFS2Yg00jcS2Zg00l3S2!#;+%!uG%mFS2\!}D$1O3S2]Q!~~$3S2^!um+Q2]O2S2_!wO$]Q1K!#3_+!#3X$`O1S2aO1S2b!~6%!{]%c!vY%2^Q2!#7u%!s1$g00mf!sr$YQ!tj$oBS2d!tb&2Zg010VS2eg011iS2f!u\0gg013DS2h!s<0i!s1$3S2j!t|$!uE-kO2g014_S2l!v1$gg015lS2mO3S2nO2Q2YQ1MQ2V!w~%17AQ17g018XS2o!t2+!#<g&3X13Q!ty'O4S2p!u=&!#6p'!sC+2S2q!vH'sO1S2r!#8#%2S2sO2S2t!t7%9j!s>%!#=e,1;9!#=z2!{c,3O3S2u!sb%<NS2v!tj-1g01=hS2wQ2RO4S2xQ!sE02g01?=S2yQ2TO4S2zO2S2{O2S2|pB1000S2}!wx&pQ2}!wx&pQ!v#C!sR%!si%f0Q10g01@RS2~Q!s%811Q1!}{$1O2S30g01A2S3!s8'!s'%!sY38Q18O2!s'$S32!s3,!s'$!sV/30!sl-11!sC1!sI&!sD'8!tA0!sS%S33g01BES34!u\%O1Q34!z'/35!#Cz+1CYS36!sO+2YQ1D!xq/37!#Dx%!#=>'!sP%O!#4q$!s6+Q27!tx$1!#<|-!sQ+!#<y%!sQ'!uh%!#;P%!#>~'!sT'S38!#?$&!sr'<!sr/E!so+11!sG$!sD+f0O2S39!#3C&l!t$1f1O3S3:!s>':!s6%;O3!xf%i201ipB1120Q2}Q2q!sj$j!x[%i211j!sC$1g01DkS3<Q1!yb&!tU&!~i$f2Q2Zf1!}z1O2Q!}_$1KQ2r!tr%=O2i221zpB0122g01EIS3>!wX%EcS3?!wG,@!uE%p,1NQ!s>+3S3AeS3BQ3Ag01G5S3CQ26!wK$S3D!w6$>Q26O2S3E!#5X&7!wO&>!wG$!uk%!|D&3F!sK'!sY$Gg01G]S3Hg01H9S3I!t&%f1O3pB0!vJ$32Ha!u3$3S3JQ3GQ3H!si'!t'/!sF$Kp-0!s%+!vn%!s%8g01H]S3Lg01I=S3Mg01IiS3Ng01JUS3O!sI%K>S3P!s1&gS3QQ!s%4g01LFS3R!{S%SO1S3TO1S3UO1S3VO1S3WO1S3XO2S3YQ!s~$Q!sy$Q3WO2S3Z!s:1VO2S3[!s:1UO2S3\Q!tb'LeS3]!s1%MNS3^Q11Q2bO2S3_!sX'TO2S3`O3!sn1SO2S3a!s:1QQ!u1$2S3b!s9'RO2S3cO3S3dO3S3eO3!s$'g01N7S3fO2g01NcS3gQ3M!#U`$1OCS3h!s5$g01OcS3i!ss$i!tw%PAS3jQ11f4O2S3kf2!s@,_S3lQ11O1f9!s;%Q!s6-!sZ$8O2S3mO4O4O4f!sz&!sQ25!s626!sa&!za$n!s_$3!t+5!t<89O2S3o!t<%O4g01Q=S3p!sJ$g01Q[S3qg01R?S3r!s;'RjS3sg01SIS3tQ3tg01SiS3ug01TIS3vQ!sQ&Q3sQ!sG$Q!sB%mS3w!u|%UXS3x!t\$x!s7%V;S3yQ11!#J`'2S3zQ!s9&L!s9+{O3!s;'rO2S3|!wR$V^S3}!sq+WES3!#9=$MO2S40!sl-qQ2!#N6$2S41O3!ue$WhS42O7S43g01XHS44Q3tO1Q3q!u=:XjS45!sB:YNS46!sB7f;O6Q!v89Q!v3$!tt&2aO2S47Q3}g01Z2S48!sB$!uF$!{[$49!uF0!#N{+4:!uN%;O3O4Q!uI%<O7Q!uFA!tbG1qQ2`O1S4=O2S4>g01ZUS4?!w7%Q47!tm'2O2S4@!tM-A!tK`41g01[<S4BQ4>!sz+C!szC!wb9Q!w]:<O6S4D!tWB;!wU%[cS4E!v5-L!#RM+O2S4F!u~&!#QR+4G!v'+!wOE!u-Q=!yeI16O2S4HQ3}Q4@!vb+IO7S4J!t_Z!tDA!ux%wO2S4K!tD$F!tD&!u?;>O6O7S4L!t\,!t-@x!s+34HQ3zO3S4MQ3{O3S4NQ3|O3S4O!tM$!|M/rO2S4P!s:&!wu+2BO2S4QO3S4R!wu,8!s$/g01\F!td,uO2S4Sg01\hS4Tf0f2Q3>g01]ZS4Ug01^:S4VO2S4WQ10Q!s9%Zf0f2O2Q4VO3dg01_F!vG$>f1O3S4XO4S4Yi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x2!s4$8i294__x3!s4$9i2:4__x4!s4$:i2;4__x5!s4$;i2<4__x6!s4$<i2=4__x7!s4$=i2>4__x8!s4$>i2?4__x9!s4$?i2@4__p!tL%@i2A4__p!tL%Ai2B4__p!tL%Bi2C4__p!tL%C!#@=I!#C{+1f2O2S4Zf3O2S4[!#NP$f6!#G7%f:Q1pf9Q1KQ2b!s<%!#F|&f9Q2Yf:!#Qg%Q24f9f:!s[%>!s[%2<f8!#Z$-!sC%@Q1pf5!s]%2S4\!#HE&wf:O2fB!#Hk$!tj$Q2Yf7f8O2f9O2!t&%KQ2rQ1Kf;!yn$O2!#D:0!s+D127!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$Cf!#`z$F!#P0&yO2S4]Q20Q2;Q2_Q2]Q2XQ2Vp,1N!sM,2nQ2k!#Ny+!#Qo&fKfLfMfQfffrf~ODi2D7__arith!zK$Di2E7__sat14!s7$Ei2F!s7&5!s7$Fi2G5heq_N!s5$GQ1|fvO6!xV-Q2Zf0!#IS=Q1|O2S4^O2g01_eQ!#`a/g01a>S4!#k#+Q2wQ2mO3S4`!wx%4`Q15!#:g%a!#T}%bMS4b!~l$`!z2$!sx/f0!s^$f0Q!sU%S4c!#Jo$S4df0!#LW$g01biS4e!tD/O2S4f!tI&gg01d<S4h!te4O6!t<1Q4g!tu&g!t>&Q4bQ18Q4fQ18!sR2!tJ$f0!t3&i!s_&i!s_&i2H1!#J]$Hf0!#Wy$eOS4j!#Q\-4k!tO4!w/%pQ2n!sn$S4lO2Q3>Q11Q2qO2S4m!|e&5Q2qO3S4neQ4n!sH&1K!yY-BO2S4oO2S4p!#Mu&3PBLQ4oO3S4qeS4rQ4qQ3BQ3A!sf'F!#NR'4s!s[+lbs!s@,3S4teS4uQ4tQ3DQ3FQ3JQ3KQ11Q!#Hf%Q!#H_%!#FW%!ss$vQ!#FJ%!#;+n4GQ3}Q4H!#:y&!sSAHQ3}!#9b%!wg$!#<t&w!#>R,!#<Z]>O2S4x!t_0S4yQ4wO7O8Q4SQ4Y!#9G$!#9;$!#92$!#9&$S4z!td$c!#VX'!vS%{Q1pf!t|&!#P}-7S4|f0Q2nf7O2!~V%!~K%!~@'I7heq_lbs!s7$I!~H%i2J!s=$PBL!s7$Ji2K6heq_W0!s6$Ki2L1X!s1$L!s+/!#b>,nO2Q!zN$!zC+3!zC&}eQ4}Q!yg/!y84!#9_23LQ3MQ3NQ3eQ3fO2!yU'O3S4~!yZ,!#N452!s<1!s+%kf4!sG'O4!s2/S50!s5/!#O2$!zX$3O2S51O4!zZx!xy$!#Mb+L!#b>$52!|k$53!#BmA6O6S54!#JUb!#Bx$MQ53O3!#Be+4P!#C%$55!tS+!#CzF4MQ3}Q!s[+S56O8!{@C!#A<$!#A4$!#A+$!#@6$!#?[3!{^'!wY$7f4!#=t'4Z!s3%KQ2rf3!#>Z$pQ2Yf2!sR%8!sA&4!|2,S59!#=_E@f0Q4lQ2nQ1|Q2Zf9!#;90f:f7f8O7!|m5!|b/!|W%!|M%!tf&3Q2Zf2!#<-34^O2!u`00O2S5:Q24f0!#kS&S5;p,3HOVp,1sg01ffS5<p+01if1f0O5Q1pg01h;p,1sf1O2g01iP!s3'O2!}5A!w61!#7S5!|[12!|O/=!#XM+!|G$5O2S5>f3!|d/!|SC!yrAN!z]1!#Jw$|!s8'0Q4F!#[S%!z;'?!zs+5?!zDZ;!v13!#A:'0f1O2f2!#A$'!xE$1KQ1M!y~%!zE'4[!sG,4!sG&!v:$@O2S5A!#7]2!zH:;f0f8!#=N,ZQ!#p/&f8O1O3!#D556O6!zWLLi2M2Hk!ui$Mi2N1!s1%NQ11Q5;!zt&6Q2Zf5!tD&1!zr&!uR'!#F<,!uY$1O2S5!#G}2!sx+g01jef!#C>%!#B:0!#DE/g01l>S5C!{#'S5DO3S5E!vy%5E!#B^-!sb3Q!s]&!|C$FO3Q!#D:+Q4fQ5FO3S5GQ!#Cw15F!#Cw55G!t?&G!#CwL!tL&4O2O3S5H!sg&H!#=@'!#Cz'Q!#Cg6!tt$2g!sl'3!sl%I!sl&I!tU+!#<R&:!#<R$5JeQ5J!~CB4zQ!#>Z$!t32;O2O3!#>m8!yM:K!yS%!s+/i2O2Hj!uU$O!s+$1!yZ'!#>`'!tE+!x:$K!uJ&K!#@R4!sa+!#TH%mU!xv'Q4VO3S5Lg01nmf2!y`$3!y`?yg020FS5M!y%,NO3S5O!tL&O!y`>yQ!s]&3O2S5P!y`2!#Jo-yO2S5QQ5PO3S5R!yq1y!s=$!yq5R!tP&R!yq15Q!yq>!t]%5!y'%S!sg&S!yq4ig021]S5T!#Jm-5U!z+;i!t#'!zr&V!t#&V!z+4<!z+&WeQ5W!z+Q!t3+<!z+iP2Hd!uh$P!z265L!z54iQ!xg%X!uS&X!z53!z;,!#u19!#5@,NO2!#i0$5Yf0!w@&!vE-7!vE&ZeQ5Z!#MZ&!#Fk63LQ3Mg0234S5[Q3cQ3N!#oq&cQ3aO3Q3f!wH$!#F}+5\!#=+2jQ1!#Yv$5]f1!#=0-^!#F:Y!#EM94!#cUCzQ3}Q!#eU$4HQ!#e09!#aqJ4H!#=x+3zO3O3Q40!#F%/HQ4Q!#aD,!#=~K!#E8-7f2!#M_$2<f0!#\V2!#XE+!#:z$!s=&MO2Q1Kf!#SL%5_!#=_;@f0Q2;!#Z[/fmO4!{_:!{Y%KQ1|f|!#Yk$5YQ1|O2g023`!$'F-X13fA!$FI,!t+$!#~Q&GO3S5`!sB-I!sB,JO3S5a!sB-P!sB,QO3S5!$B2$0Q31g025:S5c!sG+5c!#3T,O3S5d!sn-S!sn,TO3S5e!sB-V!sB,WO3S5fQ17g026MS5g!sJ$8g027bS5h!uQ&0O2Q5!#6A+f0O2O3i2Q1t!vt$QS5iQ17Q!sd'Q4e!s_-!#7>,!s_%!sZ'j!ta,2Q!$&i+R!vf/2!u>,2T!s?0U!s?,V!s?0W!s?,X!wY0Y!um,Z!s?0[!s?,\!$K+/295S5k!w7,k!w70!sO/:LS5l!sO,l!sO<;_S5m!sO,m!sO81g02=3S5n!sO,n!sx9Q1]!u3,^!uL0_!s?,`!t%1>IS5o!t%,o!t%2!sL&?aS5p!sL,p!sL0!}G%!s$7S5qO2S5rO2S5sO2S5tO2S5uO2S5vO2S5wO2S5x!#ED$5`Q5x!$5%$!s1&7Q5aQ5w!s:&!s1%7Q5bQ5v!s:&!s1%7Q5dQ5u!s:&!s1%7Q5eQ5t!s:&!s1%7Q5fQ5s!s:&!s1%7Q5iQ5r!s:&!s1%7Q5jQ5q!s:&jQ5qg02A<p,1sQ2gQ2ip,1NfYQ1>!v0%g02BN!sD$5<O2S5y!v~$pQ1>!$/8+2S5zQ1p!s7+Q2<!#:P,!#5/+S5{O2S5|!#:M+Z!#:M%}eQ5!#ZF&!#Z@:!#P$2!#`K[4y!#9^:3O6!#_\a!#_Q%x!#Ow'~Q4y!#8qI!#8k'7Q5:f1O!$78->O2S60Q4{!#8@5@!#l:$!wD,=O2!s4+p+01RO3!#8G9!#A$$!#@z%i2R1H!s1$R!#?o$Q1G!s+$!wq$0!#eB,!#?\$p+028!#8O,fMO6!#@P3!sb'|!s\'g02Cb!sA$|Q4op+01_O4Q38f^!sd'Q1J!sa0N!t?/4!#9L,fI!sY+37!sY/2YfZ!#Qg-Q1>!~&&!sp&!#W:J!#aC+!$34$2D!$87$2Dg!s-%EH!{D&Q3bO3Q3c!#Ao%!#Am+!#Aj15]f1Q51O4S61!#WB`HQ4?Q3{!#^kR!$&x'!s+&{Q3zO3Q4x!#@^V9!vI,!wB&f2!#6X&Q4Z!#@S%3!#WZ$>!#;Z%!#Vw7f0!$FE4Q1Dp+02B!#@F;!#I#/Q!$AB+faO6f`f\f]!uY$9!y;';!y;0l!s4$!$XL%f2O3S6!y7,3<Q18!sD+!s2$!uK$!#M#%!sU%3Q!sX+H!#os&!s|1!#WX%:p+02JO6Q3:f]!#W'$O6i2S2Hi!sd$S!s+$0O@g02Ef!#73;O7g02G8p,1sg02HYS6!$DK/65Q2gg02J4S66!s?07!sr'Zg02KOQ5zQ5{Q5yO3p+01`fRg02Kj!#85'fTfSfUfVfWfX!tH%f0f`ODg02M?S68!s:%Q!t>$Q!t'$O5S69g02NRS6:!#=2+36f0O1!xu&[Q2k!#wY%S6;O3!#Bk$OmS6<Q1|!sz66S6=!sK%QK!tA9!$Z5&33Q34!t9$!$G`+!#>I%!#6A'Cf0O!$Fz'!te%!$Fv+!sL+@!sL&24!s2&!$Fq'7Q2E!s7$!#?`+!$F~%!t#'|O!#Ug'!$FV'Q1<!sE'!s@%!#zJ$!s;'!v?%O2!yQ$4f0!$GV/S6?!z4/Q19f2!yj%Q3:!|Y00!#@/6i2T2y'!|'$T!wY/Q69O1S6@Q!wK&Q!w+$Q!vk1!sK&A!vo0S6B!vr2!sM&C!vv%6C!vr&S6D!vu2!sO&E!vy%6E!vu&S6!$Z2$E!sF&G!v|5!s@&HO2S6I!w'$S6J!w-7!sO&KO2S6L!w506KO2Q6@O2S6MQ11Q!vv26H!vr8S6NO2S6OO2S6PO2S6QO2S6RO2S6SO2S6TO2S6UO2S6VO2S6W!#B2$!t#%6@!{[&]!{[,O3Q6W!w6&6V!sT%!s1&!wD$6U!s:&!s1%7Q6BQ6T!s:&!s1%7Q6DQ6S!s:&!s1%7Q6FQ6R!s:&!s1%7Q6GQ6Q!s:&!s1%7Q6JQ6P!s:&!s1%7Q6LQ6!$`d%!s1&7Q6MQ6!$`d%!s1%3<Q6:Q68g02R!#~g+!$U}'!$Ut'S6XQ64Q6XO1Q2f!s-%66!s6&h!s-$O5S6YQ6:Q10Q6:f0Q69O3i2U1!#YI$U!#\z&!#NP%!$%h$6Z!#7#%!tT$!#4@&Q2f!xl+6!$Rf,h!zo+5!t+$!#7F%!t#'!#^_,!t&$[!t&5Q6Z!t'H!tY-!#4C'!t>4!u?'yO2S6\!t;Cf0!t29Q6[!t3?!#a+-O2S6]!uKE\!t7?f0!t67!#RM&!vX&^!t38f0!t&BQ6]!t'8f!u&96^!sv?f0!su;e!w?0_!t'>f0!tr24f!s{:!#dQ%!tr:6_!sn7f0O5S6`!#>f+<Q18Q!z57f0!so@Q5QO5S6a!sp3!xZ8[Q6^f0!sp&!sY3!w19!vj&!sY9!up0`!sF0>!s:$aO2Q6_f[Q2yO1O6Q6^f[Q2w!s2%\f_!s>+Zf_!s>'2iQ5UO6!xK-Q5T!xV+6!#nh'!zu-4j!sF-67g02T;S6b!#@|/cO6!}j/6b!sY/5g02URS6d!sY0eO6Q6!$_[+6d!sY-!uk&YQ69O3eQ1mg02Vi!#5];!#R<'p+01DQ2qO3Q4pQ4qQ3@Q3AQ4s!$3jE!$3`x!$Ei%6O2S6f!$3kY2P!$3k+6g!#S5D4yQ6g!#Js'!$FN$4WQ4X!#IL%!#K#5Q1!$#w&26!$;n+!$pl$Q17Q!$3H&!s8%!#Jp-f0!wM+p+01j!#lYN!$p84O6!xl+1m!xl$g02X>S6hQ1kQ1ng02XY!xT%!$&6,!u4&!$%{%Q2YQ1>g02Z0S6i!$&[+1S6jO2S6kO2O2g02ZPp,1s!#F^-p,1Np+01Ap+01@f1!#Qj4g02[h!#@w&>f4O2S6lQ24f4Q6kO2S6m!vN%!s;'!tY'\OS6n!${L+6o!#D^$S6pg02\lQ6lQ6m!s\1Q11f0i2V1x!wi$VQ11Q!sj$!#nC'VS6q!uR%S6rO1S6sO2S6t!uS$]U!sz$lQ3>p-0Q6lO2Q10!s1%Q6lO3e!vy$^!$%1&24!t>$!t9&!s4$!#Su$^`Q24!#MV%1i2W1y!sJ$W!sP%f4f4!#NE$f4O2Q6kQ6tg02_!$>B$!s%12Y!t1/!s19!sJ$Q11!sz%g02_d!tX+`G!$J\$0O2O4O2i2X1m!s]$Xi2Y1n!s1$!vW%>!$?k&>O2Q6jQ6sg02`kS6ug02aPS6v!td,6iQ6i!t\:6v!so&6i!#JR$!tt'!z6'6rQ6u!sG$!sx'2\!sg0iQ6qg02ao!yq$,1N!sw%!$1^%<O<OBO<O6f3O4Q!xz$b\!y<+g02c>S6wQ17!$hX$!yS'x!#5C$Q6!s|$!#RM$7!%&5%!#]N%y!sI+Q1>!#e%$!s2$1!#`t1!$6=/!#Yq0Q3`!s/'aQ3bO3!#Y^'!sM5d!#Yz3!#Y|8!$<l03!$<l6!sB+51!$cz$!#u9&!$3'0!$3,Cg02cX!#c&O!#c#85O6S6z!#83A!$\,'LQ1qQ4:O1!$\2%6{Q4?Q3z!#uq,!tL954!t1A!so%!#cl'!$\n^y!#]|DB!#w=&xQ6{!#x#6!t&a!v,,!$>7U@!s+$A!z{3!|6$f!#^G%f2!#[M&7f4!s9'!{p,!#:o$24f!#4C$>!$>M$!#V/+>f2O2S6|Q24!$>\$!#~x5!$7&4!$Ta%f0Q6yQ6xf3p,1Nf:f4f5!$></Fi2Z!$SP%!$6z$Zi2[3z!$Sn%[i2\3H!s3&\i2]3Hj!$G}$]!#<54O:!#UD%2e!#]T'sf1O4O2f!s[%R!vL$!$%g%O4!sU'Z!#<23O3S6}!$/A'1|!s+$!#{Z$q!sV&FQ!$?r23=!$%F&p+01B!$~l%+02K!$U_+!sd'E!t<3~O2Q2s!$?TO!$IEJ!s6&4Q50!$Hv%!$HlF!$HUQ2@O1S70!~F$71!#C#&72!$H8h71!$%5$!$H&4!$GUX!vf057Q!$FYBf0!w~&L!w~1!#n#%!$?047!$?2Ji2^5TOTA!$1T$^!ze%Q2tp+01G!#a6$|Q17Q2uQ2{Q1kf0!s1'7Q2xQ2z!s:&xQ2zg02d<!#J6;!tz&!#oI%!%@s'!#Fi$7Q5:!#Fe%!#bs5A!#bo%A!#bk,!sA&=!#_`$1=!%1W&O2S7!#3'%!#i?'1!%AD'!t>,!%BK1!#`F%74!t],!#F=$!t?%!sy7!#@d$7Q!sZ%!%Aq$!u<&!t[,!s]-!#M--O!#xG$75eS76Q75!$3q>11Q!$3A,!#pED!$R6]z!#L}G3zQ4Bg02eUS77Q11Q6fg02f8S78Q1tO1!#:B,S79!#;`\4IO7S7:!$pXv!$pM$!#sD+6z!#<>E!#<U[!#PK+7O2S7;!#?gC79!#@%;~!#|oG!$qO${!$6e/7!#=z&!#=|U!$U//!#=G,8O!#QJ2!#=R/wf4O2f5!~-+57Q1pf3!~C1!#N#'!ss+60!~='Kf5!$lY'O!$l]:!#>>7f0Q4]!$&e,@!#5y1p+02Mp+02Qp+02]!$Ui;!$8&'=p+039O6Q1Ap+035O6!#wF$31O6g02fV!%>I1O2ef5Q!~<%!#<CC!$'cn!#C{F!$|9'q!#GP&LQ52!#GP%1S7<O1S7=!#X8'!#ECd!$>X+GO3S7>!tT1LQ7<!tG%?!tB-!zfC!zK&!#7Q&!t~$2S7@!z`+!$>@%!$0P&S7AQ!t/$!#Y&22Rp+024!#X|O!xG~!xGg4=O1S7B!x0n!wz54=!wz%C!wz^!%T@$7D!wz,7AQ!sx$!wk4Tp+023!wkP6h!t>215Q!#DS$O2S7E!#4U&!$K1%g02g!$Aa-S7Ff1O3S7GO2S7H!tk$G!#4j%!#v#-!t251L!t5%!t7&IQ17Q!sg+!},&x!t1%J!st77E!#l4'!t^+g02i<S7KO2S7LQ!$Px+>Q63O2S7MQ24Q6!#6Z&!w4$Hg02jQp!%QR&f1f0O4!s^,!$S9-7K!ua%N!#B-$7N!#7p&!$Sd47K!$-c$!uk'!#C=$!#_%$7!#LK$2!$,6'7Lf2O3S7P!$Sa/!si%!$R4+>Q7P!tG&P!tG+!#Ae,S!#Ae%QeQ7Q!}'w!#?L,!}6`!#=r,!{pG7OQ!#<<-7!{]7!ve':!$T&^Q7Fg02k!{D1RO!tY%!$0L%!t6$I!z7&!yy+!yn+!zh'012HS7Sg02m:S7T!yt+!yY%4Q7FQ!t$3O4!t&0!#wU-7KO2Q!st$nMS7U!st3g02o!$MW+O1g03!%r$/!t61g032Pp!%[A-!#3s0?!{8+8Q4fQ7SQ!u6/2w!u6$!#q'%!s~23b!s~>C!s~-5Q!s~4y!s~%!#rK$!s~/f1f0!#U:/6<f0!#t=&!$2#-!|c&\!#U&+TO6Q6<!%U$/!sX0f0i2_4CBO!xu%_!wG$@!tr&6[!tr$U!ur465Q6e!y+6D!s_']!s_4!uS%67Q6c!uS2X!#M?&N!vN/Q2Yf0!$T8$25Q26!%An$7V!ys+2Q5yQ!$Fc,p+01P!~^&WeQ7!$]T'C!sd'Q!%OO+b!%OO'7V!#D\0!%Ng%!%O7%b!%O7+!tC$3!%O-/!sb0!sC$!${6<1!#f%&!$[M2!$<&$^!sJ$MO2S7XQ3cO3S7!%N6'!s/+Z!#f<,!s]$7XQ3a!%LX+!$\:'!t7>_!$As%!s:%[Q3\!s`0!#g1;!s+551f5!#fh,!s2;!s[2=!%Ld35Q5>O4!s\1!#[>a!#[8$52O2S7ZQ4?!#LW&!%Hk$@O2S7[!#Lb-!#[De!s+%7[!$tc,HO3S7\!$]l,!#\w%tO2S7]!tIJ!#TT\41!#TTG41!$_W,9!u+$!#D:4!v6W7]Q4?Q7Z!u_a!#lP97!$c1B7[!#SU+1yO2S7^!#FaK!v{F7\!#XQH!y+%\!xq%4BQ!#XW&Q78Q2a!#XR/!%F$+!$znX!s+$@!%Bo60Q11f3Q5_O3Q!%_m,5BO!$cr$f3!#je-6O2Q1pf6!%Bl%!#SX%!sl&5f6O3Q17f9!%B>$!%{:$!#B~+5@!#6X$2YQ5@!#7e$!#7Z&!#T@5!#TLB!%Ak-!$T,%1w!%9],Q2ZQ!%oO,Q2\!$X|+!#c}+1|!#U6+!sE'f5p+01Op+01np+02\p+02`O;!#Am9Zi2`!#lm%!#UW$`!#Ax3RQ1Jp+02i!$TL,lbsQ!#>B0!#:j$15Q1uO1S7_O2S7`!#:r,!#P=4!#:^$7_!#:^-!s4$!#:^%`!#:^=7_!#:^@`!#:^<!z|$!$0<~!$0<'!%Pq%!$01N!~&N!#H^I!}M-1u!}M2!#Q`G!#]]$!$0T'!{~,!#I+&!xU'!#I+/!zV'!z<%!#I':Z!z1-!$0Z1Gp+02mO6OFi2a5OK13'!te$ai2b4OK1!yn%b!$&`$n20010!s#$12!s/&!sF$Ri2c4OK1!%On$c!sT?212Hi2d2HW!s2$d!$F3&9Q6:Q1lf0O!sk%Ug0354Q69Q3<!$LY$!$8D'33Q10Q33f0Q35O3i2e1p!sZ$ep+01NQ6AfJ!$\`'2YQ2Y!#t9$!$IX'!w9$pf0Q2<Q1KQ7_!&0y'!#R3,!#ul7!sp$FQ!#tu$n!#uc3C!#G_+J!%LD,!tM%6}!s['2sO2!#kP7!%RoE!$'84!#Bv'!%iR'XO1O2!#C'+!#Cq'Y!s:6Z!s:6[!s:6\!s:6`!s:23_!$z1%!sN2bO3Q7Y!#E>+!#ED,!$_g;!s+&k!#x-3:!s65o!%jDRm!%j:0!s+%nf:!#EM,!t56jQ11f:O2!%jD&!#E9`!$zg-F!#C|,;!$zg/!#Cy$70O2S7a!#A@J3!#AbZDQ!%gSF!%fPD!%evEJ!#DJ`aQ4?Q4R!v0K!%b7I!%ae%!%$-$!%ak,7_O2Q4FO3Q7;!%aT9!#BT_<!s+$=!s+$>!s+$?i2f5__x1!#6_$f!s+$!$/+&B012B!#35J!#43$5A!#C0$!#B{$!s8$8f4O!&-Y%f!#oy&f<Q1pf;!#CA%7!#CA/;Q2Yf<!%_/,;f<O2Q4\!sF&<Q1Kf:!#pU$!$_G'wf;O2fC!tD+!#Dj$8!%^i&f;O2!#7+'!su$!#]31!s+M!#D-B!%^s:f!#DL$!s+$!%^y%!#r2$20!%^_-Q1|p!%^bF!$/:$+01`p+01ap+01bp+01fp+02Gp+02Op+02SOE!#=C9Gi2g6TOTAL!s<%gQ6@fVO6fFfBf>!#X:&!#:3$!w>$!#~D&3!#9~'2JQ6If:O6!#X'/E!#X'%beS7cQ7b!$0QG!$0KQ!%Rz05]!%I?-!s2/!#7U&!s6'!#6I_71!#D/0!~kB!$0{,4y!}oK!|[+!%E1%6|Q6|!z@;!$gF/Q6Kf=p+01P!$p-H!s+$KQ!wiM!#H42!%7<D!#5Z@!%Lu&!#V~$d!$'70!#6EG!s[&!#;$$zQ!%x\,!w3RQ3=f!$lz&KQ2r!s3$!&1y$2!#G42!wA+6@Q6Kf9O3!w4MO9Q1mf0O6O4i2h2EM!s=$hi2i3FRF!tc$ii2j3PW!s3%j!#G6Dk3PM!sS%k!sS+1!sS;l3PL!sS%l!sSEm3PB!sS%m!sSEn3B!sS&n!sS'1!sS<o3BV!sS%o!sSEp3N!t$&p!sSEq4CLOK!s4$q!u'C!s+$_!uQEr2!wT&r!sR=i2s3CB!xf%si2t3CB!#KJ$ti2u2_H!sf$ui2v3Vdl!s3$v!tGEw3Vf!%lt$w!sSEx2V!{B%x!sREy2V!%w6$y!sREz2V!%vJ$z!sRE{2V!#8k${!sRE|2V!#L?$|!sRE}2V!#Nk$}!sR?2!sR$~5Hroom!s5$~i305Hlen!}S$30i31!s5$L!s5$1i326PREFIX!s6$!#R4$^i332H!}~$3!~8%gi344cost!s:$4i352!%gr$35i363OKspB0136i374PR1!ux$37i384PB!s4&8i394PE!s4&9i3:4PL!s4&:i3;4B!sP';i3<4BV!s4&<i3=3W!s3&=i3>4N!sO'>f7f6f5f4f3!%PL%8i3?5hd_nbi3@4hd_Wi3A5hd_bvi3B!s/$bi3C6hd_pbli3D7hd_pendi3E!s;%bi3F8hd_pristn4!v~$!s'%18113?13@13A13B13C13D13E13!|%%R!w_+!#T9:3G2DT!vT$Gi3H2SB!u<$Hi3I2SV!s2$I!sjEJ2L!sj%Ji3K2R!xE%Ki3L2R!xB%Li3M3Rmb!s3$Mi3N3F!#VY$3Ni3O3F!#V8$3O!t9?!z2$3P3F!#G:$3P!sSEQ2F9!sR$Q!sRER2F8!sR$R!{_D3S2F7!sR$S!sRET2F!~_$3T!sREU2F!~_$3U!sREV2F!~_$3V!sREW2F!z\%W!sREX2F!w`%X!sREY2F!x#%!$_I%!#8Q8!$P`'ui3Z2P!wX%Z!wXE[2P!wX%[!sRE\2P!wX%\!u+E]2P!wX%]!sRE^2P!wX%^!sRE_2P!wX%!#:[D3`2P!wX%`!sREa2P!wX%a!sREb2P!wX%b!sR?2!sR$c2H!~L%co").
Qed.

Lemma stat_branch : tfb_branch (ov_X6 s) (fb_buf s) (fb_len s) = 0 ->
  stat_ok PBL last (ov_X6 s)
  /\ EMIT (tfb_emit 0 (ov_X6 s) (ov_mb s) (fb_buf s) (fb_len s) last).
Proof.
  ltac2:(KReplay.run1z (kr_t_RefDeflSafeE5 ()) [] "#'7Cp%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10g000JS11g000hg002AS12p,1sO1g003TS13!s4+4hS14!s4%O3g00<iS15!s0$7?g008US16Q!sy$90S17g00:9S18Q!sw'O1S19Q18!si'S1:Q!sX$Q!tN$;SS1;!sS0<Q15O3S1=!sM/=GS1>!sM-Q1>!sw,?!sP/>\S1@!sw0AQ1@!sS,B!sS/@3S1C!sS0Dp,3lbsO3S1E!sP/AMS1F!sP0Gg00BdS1Hg006<S1Ig00CAS1Jg006ZS1K!sM%Lp,1NO2S1MO3S1N!sz/CfS1O!sz0P!ur&Q!sM/E@S1R!sM0SQ1R!uH,T!sS/FTS1U!sS0VQ1U!sS,W!sS/GkS1X!sS0YQ1X!sS'!sP/IES1Z!sP0[Q1Z!sP37g00J\S1\!sP0]Q1\!sP,!sw&L1S1^!sM0_Q1^!sM'O2O2O2S1`O2S1aO2S1bO2S1cO2S1dO2S1eO2S1fO2S1gO2S1hO2!tR$:Q1hQ16g036Mp,3PBLp,4last!t8,3S1ig00OlS1jg00QEQ15Q!{d-NY!s1%Q!{j'Q!{e'!sq&O6S1kO1S1lO2S1mf0!tE+Q1=Q1gQ!s:%!s1%6Q1?Q1f!s:&!s1%6Q1BQ1e!s:&!s1%6Q1EQ1d!s:&!s1%6Q1NQ1c!s:&!s1%6Q1QQ1b!s:&!s1%6Q1TQ1a!s:&!s1%6Q1WQ1`!s:&WQ1`g00R\!s?$6g00T2S1nQ!zr$TNS1oQ!s%B!{3&pO1S1qO1S1rO1S!x$%O1S1t!s/'uO1S1v!|R&2Q1n!s1%Q1I!sv1u!sW%!s[%w!x[%x!z//U3S1yQ11!#3@+2S1z!xB%O3S1{!sS+Q1;!wo'!|J$|!u[%Q1n!xH$@!se,}!s:$!s7&!ta$J!s%$!uS&~O1S20!tZ$21!sk1!#3s&2g00V@S22!s9+g00V\S23!uX'!sr%24!s6$rO1S25O2S26!s}%7!u+-F!tV'MO3S28!t?/!#39%29!v_$1Ng00W9S2:!vk-KO1!sy%;O2S2<!s~-O!v+/2=!s~-!s]%!#3B+2!s<$R!v-1pO1S2>!t+'?!u~1U!s`0U!s`-!s]$@!s[%A!uB1!|D%!x{%!}C&!u7/Bg00WVS2C!wo+2DO2S2EO2S2FO2S2GO2S2HO2S2IO2S2JO2S2KO2S2LO2S2M!~Z&xQ2M!{V&!s1%6Q1{Q2L!s:&!s1%6Q1|Q2K!s:&!s1%6Q21Q2J!s:%!s1&6Q27Q2I!s:&!s1%6Q28Q2H!s:&!s1%6Q2<Q2G!s:&!s1%6Q2=Q2F!s:&!s1%6Q2?Q2E!s:&!s1%6Q2AQ2D!s:&!s1%6Q2BQ!v%'!s@&!s7,g00hkQ1!|4,gRS2N!#6D-2Og00jFS2Pg00jcS2Qg00l3S2!xT+5g00mFS2S!y{$1O3S2TQ!{]$3S2U!xZ,2TO2S2VQ1nQ2TQ1H!|>-!|7$WO1S2XO1S2Y!zm%!x<%Z!wT%2UQ2Z!u6&UQ2Zg02BNp,1sg01ffS2[!w{&n!t_$1EcS2\!yr/!s4'Q2:Q1C!y~-!yM$S2]O2O2g037aS2!#9=+Q2Pg038og039O!sU,!zA+S2_Q1LO3S2`g02NRS2aQ2P!~q-!yg$b!vz$10Vg03:gS2cg03<BS2d!sL$3S2e!|v$1i201jpB112!wT%1EIS2fQ11Q!w4%f0O2S2gO2pB0!sJ%!w~%f1f0O1Q2gO3!sd%g02aPS2hg03=]f2Q!ws-f!s]%!vH&!sx%iQ22f0!u/$5g02Z0S2jf1!|]%O2f3f1O1pB0000i211i!tL$1O5i221n!s3$2Q2h!#34%2Qf2!t#%3Q2Q!tH1O3!to&2g03?1S2kg015lS2lO1!x'/4_S2m!ss$cQ2lO3S2nO2S2oQ22Q2n!#5o&J!#5u-pO1S2qO1S2rO2O2Q!vU&bO2S2s!vD&4Q2bO3S2teQ2t!sH&1H!x|,2@O2S2uO2!sV%!#8i$Q2uO3S2veS2wQ2v!t#'!yr-!sR%1N!s;,3S2xeS2yQ2x!t5'C!sV3!#6v$C!sX,zeS2{Q2zg01G5S2|Q24Q!#89$}Q22!|O$4O2S2~!|]'5O2!s?'6O2pB1000!s+%S30!sK'4O2S31g01G]S32g01H9S33!t&%f1O3!xE'32Ha!x9$3S34Q31Q32!si'!t'/!sF$5!z[%NcS36g01I=S37O1g01OCS38Q!s3&PAS39!z[$O2S3:g01Q=S3;Q11!sE$Q[S3<g01R?S3=!s;'RjS3>g01SIS3?Q3?g01SiS3@g01XjS3AQ!sQ&Q3>Q!sG$Q!sB$TIS3B!sB;mS3C!u#%WES3D!wT$5O2S3Eg01V^S3Fg01V;S3G!sA$KO2S3HO4g01WhS3IO7S3JQ!t,9Q!t$$Q3Hg01[<S3KQ!t-%!zB$4Q3IO7O7g01XHS3LQ3?O1Q!u:9Q!t1EQ3F!t+&1IQ2WO1S3M!t4-S3NO8g01\F!sl,@O2S3Og01\hf0f2Q2fg01]ZS3Pg01^:S3Q!zM%!s6%Zf0f2O2Q3QO3dg01_F!vI%f1O3O4S3Ri244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!yl$7S3S!#3~%!#3t'!}_%!#48'!y=$TQ1nf1Q!uQ$2S3U!z7-7S3Vf0Q2nf7O2i287__arith!t<$8i297__sat14!s7$9i2:!s7&5!s7$:i2;7heq_lbs!s7$;i2<5heq_N!s5$<i2=!sF$PBL!s7$=i2>6heq_W0!s6$>i2?1H!s1$?!u>$oQ1nQ2n!t{&!~w'0!~A'Q2nQ20O3g01DkS3W!#3X+11!s`$PQ2Pf6Q2Qf5!|v$!#<-'O2S3XQ2nO2!#;l&qO1S3Yf0O2S3ZO2i2@1z!vv$@Q!t#$Q2T!s|1f0O2!sh+3Y!#Fd%2S3[!#93%!s_+0!t]3TO2!sd$!sQ-!#4x%}Q30Q34Q35p-0!s%+!sf$!s%&g01H]S3\Q37g01IiS3]g01JUS3^!sD%LeS3_!s1%MNS3`!tQ$YO2S3ag01K>S3!#;r%KgS3cQ!s%'g01LFS3dO1O1S3eO1S3fO1S3gO2S3hO3Q!t-$Q!sc$Q3fO2S3i!s:1eO2S3j!s:1cQ!sx$2S3k!s9'dO2S3lO3S3mO3S3nO3S3o!x2$N7S3pO2Q36Q37O1O3Q!#5A+OcS3q!sf$9Q11f!zy$rf1Q!s;$g01P_S3s!}K$f3Q!sP/4O2S3tf4Q!sE&O4O4O4Q!#5|%Q3<!~q9!#5^:YNS3u!sB7f6O6S3v!#3jA!#5W$JQ2pO1S3wO2S3xQ3Fg01[cS3y!sJ0!#Am%3z!#4C+!s9'{O3S3|!#4H'Q!#5Q'!uDOQ!u?:7O6S3}!u?Ho!t`+~!u<%Z2S4!zm$!#7L%YO2S41Q3xO3!t|&S42!u#s8O6S43!#8+L20O2S44!t_+5!t_]!tA@!w|%vO2S46!tL$z!tA+7!uB;9O6S48!t_/!t1>g01UXS49Q11Q!s+/3H!tK'LO2S4:O3S4;Q3~O3S4<Q44O3S4=Q3FQ!wr/3!wr$>!s:'!z4'2@O2S4?O3S4@!x3+O8!s$%Q3OQ3R!#:L$!#:@$!#:7$!#:/$i2A4__x!#59$Ai2B4__x3!s4$Bi2C4__x4!s4$Ci2D4__p!#:g$Di2E4__p!s^%Ei2F4__p!s^%Fi2G4__p!s^%G!#5{:Q16f4Q1nf3Q2:f2!#Qr-O2Q16f6Q1nf2Q1HQ2Yf4!s>,8!s>%!#VP$!#<#&vf5O2f:!#LS%P!#7n%4!v|$f5O!sU%!#8T$Q1Hf6!vR$O2!#D_0!s+2127!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$Gf!#EB$!#Mi'wO2S4AQ1}Q2VQ29p,1N!#H1,T!#M2'f;f<f^fjO<!#=X$!#=M$!#=B$!#=$$Q2nf0O6Q2Qf4!#;h0S4Bf2!s6,1O6Q1zfbO6!#:h+5Q4B!#;J/Q1zO2S4CO2Q!#J0'6!#J0$4DeQ4DQ!#IW%!#;3${Q2z!#;9-!x003\Q37Q3]!#9F&!#9O%g02D>!s-&g!s-%EH!xK&Q3kO3Q3lO3O3Q!#9@8!#8i&!#91'Q!#9+3!s<04Q3tO4S4E!#97S!~x?!}b3!}O$F!#8H,J!#N<&!#N9$4G!wH$2S4HO3!}n,4>Q3zO3S4I!}M&!#4tC!tc@Hg01ZUS4JQ!#5r'!#44GQ4F!tb$I!~{-!~wA!~o%!~g%!~_%!xi0!yw+0f1O2f3!yu'f!}]&!#Px&0O3!sR%f!sK/4!}06!||8f0Q2nQ1zQ2Qf<!{c1f=f7f8O6!|E:;!|K%!s+$=!s+$>Q1nQ3XQ!{b$1!#HS-!#Y^&S4K!#D>&!#Ta/Q2Sf1!}#%!#F5+f:f!#3Y+2P!~Y-HQ1Lf!su$M!#3j&012@g03@N!s}6Q2Y!}A,9!}A&NeQ4N!}AB!|H&!|F,!{c%!{],!#;@?E!y#$1!y\+!x{9!#R\&YO2S4Of0!w4O!#LV0P!sn$jQ2Sf2O!#YL'g03Aep,1sQ2[f1!u~,;!u~&PeS4QQ4P!v%5g02[hS4R!#MQ+5O2S4SQ22f5!t=07!}W%TO2S4UO2S4V!#9-$!sR0g02\OS4WQ15f7!tj%O2S4Xg02\lS4YQ4SQ4V!sZ1Q11f0i2H1x!xP$H!|w$W!#\>%!s9%S4Zf7O1S4[O1S4\O2S4]O2g02]US4^!s{$SQ2fp-0Q4S!|G$!s1%Q4SO3eO3g02^;S4_!},&22!tB$!t=&!s4$!#6_$^`S4`Q22f1f0O2O1i2I1y!sM$I!sS%f5f5!#N[$f5O2Q4UQ4]g02_>S4a!~81!t7%P!t7/!s19!sJ$!sS$f!tS%_dS4b!ta+`GS4cQ2P!ta&4O2i2J1m!sc$J!s+$2!vb$!te&Q1!tf$TQ4\g02`kS4dQ2h!t`-jQ2j!tX;h!#Q-&jf0O1!wC,e!xn&Q4[Q4d!sH$!sy'2S!sh0jQ4Zg02aoS4ff7f7!vJ&7O2O<O<OBO<O6f4O4Q!y%$b\S4gQ15f8!x;$c>S4h!{T$2!s;&!#R[%!x|%8O2S4if8O3!#@?&f8!ue%!sL&iQ15!#wC$!sX&9!#4Q$!#Pz3Q!wj/!#<m2!#O5'gO1S4jO2S4kQ3o!#<W'!sU14k!s^'iQ3m!#<~5!#=$?!#<p2!s639Q11f3O2S4lO4O4!sI64E!#=<Gg02cXS4m!#IiO!#OIG2XO2S4nQ4J!#=l,oQ1~!#=_&o!#N{,!t7:!#NAA!t+&E!so+!#L4\!#^XEK!#@=&EQ4n!#I~+!#MOx!#95$!vA'!u}BoQ3KQ3~!t`6!ud_!sw-!#LYF!s+$!#@`/!s+$D!s+$E!|n6!~1$f4!#:0%3f2!}v&f5!s9'!}m,16Q3TQ22f!#69$5!#Kw,!#:<%4O2Q22f4f3!s>13!s>%3!#AK7!#KOIf0Q1nf=!#3Z$!#42$=O2f3f=p,1Nf;f4f5f<O9!#=T,:i2K!#aP%!#Ay$Ki2L3z!#an%Li2M3H!s3&Mi2N2H!#>9$N!#>,<!ux-!#m,'O2eO4!#j{$!w,$1O!#{<,4LO2Q1nQ4LQ1H!#=B%1O1O!#W:$!vD$!#>4-!#>%,!#B~54!#B~$pO2S4q!s|$p!s|,4!#>@$r!#@V%sO2S4t!#>C%!sS-!#6z$!wo$!tO&S4uQ4YQ4qQ4t!sQ0!#91,4Zf4O1S4vO1S4w!t1&xO2Q4^!s_$q!#=v&q!#=v+qQ4qO3eO3Q!#=q'1n!#:{/n!zC'`Q1n!#<1$S4yO!#T,$!#=j%Q4pQ4p!#;A%4pO2Q4sQ4xQ!#=h71H!#=hD!sJ$Q!#=h&Q!#=c&Q4cQ1H!#=^+!sT$!#=Y&4rQ4wQ!#=CM!#='$4O1Q4v!#='EQ4ff4f4!#<~%4!#<~$Q2Y!s%$!#>3$YO2!#=7%2O4Q4uQ!#=2$5O2Q!#=,-5!#=,15O2S4zf5!#=,,5!#=,/z!#=,26!#=,9!#X2<!s%$!#=?2!xa$3a!#=H,cQ4jO1S4{!#9p$|O3S4}!#=n/4{O2S4~!si1`!t/$!$1y&4GO1S50!#:]$Q4k!#g7+j!s]63Y!#T<0!s$%!#>i8!tY'!tN820O2S51Q!#hP-!sE$51Q3iO3Q3n!t+2!#?H<!#?C89Q!#F4$S52O4f2!#U<+!#?v96!s65!si$6O2S53O4O4f3!#V%-!#V#B!#?dP!#cmB4o!#?Y,pO2S54!#?OC48!szH!#?Of!#cz8:O6S55!#=+A~!#XF,oQ41!#?j~!#?j'!v\+!sSA54Q3K!w<&5!zp$6!tkd!vI9;O6!tYB!#h8$!#m2z<O6Q!#jN]!#in<=O6!#\]K<!#^A/!#En%z!s8':Q54!~r&!#\~+!#i#H!s+$!#CL/i2O4__x5!s4$Oi2P4__x!sT%P!s+$!#Ch&B012F!s+$Gi2Q4__p!sZ%Qi2R4__p!sZ%R!#7yG!#DJ$!$8?%f5f3!#DJ&7!s9'!#DJ-f9!#iB&f6!#@k+!#W%+f6!sO'<Q1nf7Q2:f5!#j04>Q1n!#_;$!#ip/7O2S57f@O!#is+f6!#ip$!sA$8!#];'f8!#]4%9!s{%!#iu?!#EXHO!s+$P!#Ed-!s+$!#j5%!s+$Q!s+$Rf0Q!#j0%9!#CM;:O1O3S59!uB$f:!#FP-:O2f3p,1Nf!$9q,59!#jh+4f5f9fDfgfsOB!#Fi-!#F^$!#FW$!#FP$!#FJ,!#FD-?Q2Qf8!#a$/5:f6!#Eo'O6i2S2Hk!y?$Si2T1!s1%T!y%$K!#aO%9Q5:O!#aP<1O2S5;!wE2!sj,2kg01l>S5<p,1s!sT%=!$8#,Q!$7z'5=O3S5>O2S5?Q22Q5>!$+|&!#^q9!#at0SQ!$+x$!su+!t?%9O2O3f7O2!v`-!#`yA!vZ%i2U2Hj!v-$U!s+$0!v4'6Q5?Q1nQ5>!$+T%!um-!sK+!$0O%mU!um'Q3QO3S5@g03C=g020FS5A!sC$2O2S5B!v26dQ5BO3S5CO2S5D!v2$CQ1I!#AP%E!v:$!#bA'=!#bA$5FeQ5F!#o\D!#eD3:!$$/X!#R;JDQ11Q!u&$!#8u4N!#5|BQ1!#eS/!uq&!$2g0!xj,dQ!vw&:!xj]V2_H!tJ$V!xp65@!xs$D!xs$C!xs3!xy,!$2=9!|P-MO2!#{x$5G!#e;'@!xB,:!xB&HeQ5H!$1#7Q!#Ha,g0234S5IQ3l!#Hl,lQ3j!#F%%!#F'-S5J!#^N7!#Du&S5K!y#[!#<]84O6S5L!#BQF!$,k%HQ3{!#BQ7!#=@?!#u>0!#=7'3~O3O3Q4:!#t|-3HQ4?O3S5M!#=N'!#=DKD!#<7,6f2!$:@$2:f0!#;-2!#:a&1Q4!x\'Q1Hf!$$u%5N!#3E/!#:5-Df0!#|X2fAO4!{2:!{+%>Q1zfg!#{x$5GQ1zO2!#ra%!$KC+!|Y'1nf0!$Dz$5O!z9+!#6iF!#3Dq!#Cc0!#3k\!$0:'!uI$P!xA&S5Q!xFE!v33!#?x'!$?a&!sz%R!wr1f0!#=C+g!#3kNQ1Ap+01F!#\+-1AO2S5S!s4$A!t>$O2g03DZg01@RS5!$=a$1O2S5UQ5!$SG+g03E;S5V!sE%f0O3S5W!z6%5W!sn&i2W1c!u`$WS5Xg03EX!zy&!$Q_$4S5YQ36Q5UO1S5Zg02X>S5[!th&!t&'Q5YO3S5\O2S5]!t-$\!v6&^!#4`+<!#4`%_eS5`Q5_!#xB~!#xB%:!xX+a!#xEA!#6h$b!#xEO5]eQ!u@~!u@%4:Q3FQ!zr-c!u@@L!w>&d!u@Q^eO4g03F8Q5UQ5XO2O6g03FY!s5%Q3\!s/$YQ5ZO3O3g023`!$XA,`g03G:!s7-!$X2%5e!$l1,Q1CQ2`O1Q1DO3S5f!s?-F!s?&GO3S5g!s?-O!s?&PO3S5!$iV$0g01A2S5ig025:S5j!sI%5j!$\r,O3S5!$];+Q1R!sm&SO3S5l!s?-U!s?&VO3S5mQ16g026MS5n!sG$7g027bS5oQ2`f0O2Q5o!t3+f0O2O3i2X1t!~P$XS5pQ16Q!sa,1biS5q!sa+q!sa2!s\'r!t]+g00[LS5s!uG&s!uG0!sL/_LS5t!sL&t!sL<f<S5u!sL&u!sL9Q2N!sG%2O!wo0X!v5&Y!s<0Z!s<&[!$p|/295S5v!t6&v!t687g02:LS5w!sL&w!sL<;_S5x!sL&x!uP;2=3S5y!sL&y!sr9Q1\!t|&]!u:0^!s<&_!sx1>IS5z!sx&z!sx2!sI&?aS5{!sI&{!sI0!#Po&!s$5S5|O2S5}O2S5~O2S60O2S61O2S62O2S63O2S64!#9E$5fQ64!$c5$!s1&6Q5gQ63!s:&!s1%6Q5hQ62!s:&!s1%6Q5kQ6!$f%%!s1&6Q5lQ60!s:&!s1%6Q5mQ5~!s:&!s1%6Q5pQ5}!s:&!s1%6Q5rQ5|!s:&rQ5|g02A<p,1sQ2cQ2dp,1Nf^Q15f_!#8++^!#8+$65eS66Q65!#5j@!#AX%!#K0o!#E283O6S67O7S68!#?0C!#9HD!#bV'Q3J!#DBI!#D<'6Q2if!xk$9!z:$!#9n$5O2Q3T!#Cp5Df0Q2;!w2$~O3!#7sM!#C[%!$GY$!wb$0!$an,!#CS$p+01eQ1Cf_O1fMO6!s['!$uF$!$&r%!sc+z!s]'!sM$7!$ug'!s2$0!s_+!$84$zO3i2Y1!$aS$!#nw&1zO2Q19p+025O6!t6'8!|^$S6:O2g03HX!#983!tg,G!t_0M!u>/aQ1F!u>$I!sU+2Pg01CYS6!%'^-!#=z$6<!sp/2PQ2bQ2QQ2e!#XZ$Q15!~2&!ui/1!$4q$!uc&!#Nh$3ZQ1A!#I+&!sn%15O2S6=!sa3!#H,-!sg-!$E;%5!$Y5%!tl%>Q!sf-!#H:_!#LyJ!$B\+EO3Q3H!#Ly&4J!sG';!sA$!{_+!#GTC!sw$6>!#LK%0!uP&?!ua$!#;?%!#GG-O1!{CG!#G?%iO6Q1<p+0!#|O$!t9%<!vS$eQ6;!yg$g03Ig!yb6g03K?!s>2fRQ!#4]E!#CID!#3X85aQ5c!vR=Q16Q5bQ5dO2!#C5NO5g03LY!u@2!}R7!#Xi/!}Z%!#e;+!#\?-f2f1O3S6@!#bb$6@Q1IQ1t!#Qa$!#4I,!#}'$Yff!~'-2!%4,-!#Dv$N3!wE4!t?'<Q1!wl%S6!|L$nQ6A!{t$<Q2!$+x%g01bMS6B!u6$!}e%6!#N<$!sY0f0!sX+!|>%f0Q15p+022!#MT-!t52!$oI%6CO2S6D!#^d-`!#:`%EeS6FQ6E!#:`y!#9~-J!#98O69Q3T!#8v76DQ6Af7!#8uN!s+$?!s+%!w%$nQ1;f`!#Eu$!#6E&m!s@$9f1O3Q!#64-!s>%!z$&f2O3S6G!#8rC!z#%0f2O3Q!sU+!$$h'!sy11!#m{$!yz$7O6!sE&6:f1O3g03OV!}}31Q!wzM!w}7!#|4/1Q3rO!$Rs`3zQ3FQ3H!#Nu&6H!xd+!#|R95LQ6H!#\VZ4yQ4hf3Q1n!~$$2S6I!#\'@2f8Q1<O2Q6Af8f7!#\&;!#4,7O6i2Z2H!$}n$Z!s+$1O@g02Efp!#DT6O7g03Q2!#4_2!}0+_!}0&JeQ6J!#Dg~!#Dg467Q5Q!#\S,5Q!#C[Qf1Q5OO2Q5R!}P85SQ1AfZ!}POO4!#DM,>f`O1!#rw%!s2$Q!%7/$g02G!|;$g03RLS6KQ2cg03SgS6L!wC'`g02KOQ!%7&'Q2]O2fbO3p+01NfUg02Kj!ww%[O2fWfVfXfYf\fZfaf1f0ODg02M?S6MfaQ!t0$Q!t'$O5Q2!%=7$!#4E$;!%+{$PQ2Pfa!#B'-!$_d'6N!$_@%S6!#Px$g02OmS6PQ1zfb!t&06S6Q!sG%QKS6R!sD25S6S!tH&5T!s%7UQ1!{e$TQ5iO2!s3$!s'%!sO217Q17O2!s'$S6U!s3,!s'$!sV/6T!sl-11!sC1!sI&!tD%!sf&!sS2S6Vg01BES6W!vF$6Wfb!#Qb'!xV+@!$NL$!s5$!s2$!#`-%!sL1>!sL&!x|%0!x|+Q16Q2C!s7$!#RJ+!#H2%!t#'z!#<r+;fbO1Q1;!sA'!s<%!#Ee$!s;'6!sD+1!#>}%;fcO!vz$X!#7w-Q18f2!#7X$!s7,d!s7%S6YO3!#>|-O!#S'5i2[2y'!{a$[!yk/Q6M!xk5ZO1S6[Q!y\&Q!yA$Q!y%+6VQ6WQ6Z!w+=!sC$S6\!w0%6\!w+9!sL&]!#AC%]!w+0!t-%!w,4!s=$!w-:!sv&^!w22!s7$6[!w&%!vt4Q6Mfd!uv3_!w0&!vwE!#Tm$!vk,_!}Y+cQ!}E+!vd&!}=$e!}=1!s?$R!s<25!w/1M!sE3S6`!wB%e!wB8`O1S6a!wB&a!wB;!sL$b!wB&b!wB2`!wB9`!wB6e!wB&!sv$c!wB3c!{J$!s`+!{K,f!s7%!wR4g!ua1!{Y3g!#@D%!w]D!w6'f!w68f!w6A!sE2S6d!w6%f!w68dO1S6e!w6&e!w6;!sL$f!w6&f!w62d!w69d!w66f!w6&!sv$g!w63g!w6&d!w63g!w6:h!w6Ah!w6G!{k%!w6%h!w68i!w6A!sE2S6h!w6%i!w68hO1S6i!w6&i!w6;!sL$j!w6&j!w62h!w69h!w66i!w6&!sv$k!w63k!w6&h!w63j!w6:k!w6Ak!w6I!vs$j!vsA!sE2S6l!vs%j!vs8lO1S6m!vs&m!vs;!sL$n!vs&n!vs2l!vs9l!vs6j!vs&!sv$o!vs3o!vs&l!vs3k!vs:l!vsAl!vsE!{%&R!sq3!vs3m!vs3p!vs%m!vs8pO1S6q!vs&q!vs;!sL$r!vs&r!vs2p!vs9p!vs6m!vs&!sv$s!vs3s!vs&p!vs3n!vs:o!vsAo!vsG!v[1n!v[3t!v[%n!v[8tO1S6u!v[&u!v[;!sL$v!v[&v!v[2t!v[9t!v[6n!v[&!sv$w!v[3w!v[&t!v[3o!v[:p!ua3x!v^3p!v^C!#?A'!v^&x!vK%p!vK8Mfq!t@3yO1S6z!v^&z!v^;!sL${!v^&{!v^2y!v^9y!v^6q!v^&!sv$|!v^3|!v^&y!v^3r!v^:s!z;As!v[E!v?4r!v?3}O1S6~!v?&~!v?;}O1S70!v?%70!v?2}!v?9}!v?6r!v?&!sv$1!v?2!s7$6;!s`+!v?,s!v?:t!uD27!#J<3t!vBA!yu&!vB-72O1S73!v/%73!v/;Mfu!tJ34O1S7!$G?%75!vB174!vB874!vB6u!vB%!sv%6!vB36!vB%!s`'!vB,v!vB:w!y[Aw!v?C!uo4v!uo37O1S78!uo&8!uo27!uo97!uo6v!uo&!sv$9!uo39!uo&7!uo3w!uo:x!tv3:!ur3x!ur?!y13>Q7:O1S7;!u_&;!{l2Mfy!t?3<!ur9<!ur6y!ur&<O1S7=!ur3=!ur&<!ur3z!ur:{!xcA{!uoA!uG'z!uG3>!uG9>!uG6z!uG&>O1S7?!uG3?!uG&>!uG3{!uG:|!tY3@!uJ3|!uJ=!%e0%CQ7@!#4Y8Mf}!t-3A!uJ6}!uJ&AO1S7B!uJ3B!uJ&A!uJ3~!uJ9p+01@!wn@!sH$!uM?!u@7~!u@3C!u@6~!u@&CO1S7D!u@3D!u@&C!u@2!t^&!uC;A!uC3S7E!uF4A!uF;!#VC-!uF%7E!u-3p+01B!#99%!tA$B!uc3FO1S7G!uG3G!uG&F!uG6C!uG=D!wdDD!uD=!u%-C!u%/C!u%3HO1S7I!u%3I!u%&H!u%6D!u%=E!t+3J!u+6E!u+9!wH&!u+'E!y:&J!t<%!tk-!uB+F!t<3!%D<$6;Q!s0&!u-1G!u-=H!w1DH!u';!tg7G!tg3L!tg+L!tg6H!tg=I!sp3M!tj6I!tj7!vm,!tj'7M!tT+M!tT6K!tT=L!tT3NO1S7O!tW4L!tW82fQ2a!sp&K!sp3P!tB%2aQ1kQ7PO3Q5[Q1iQ1lQ5[g03UB!$UQ&!#p`&1LO3S7!#d=$P!%m_&!%s]/Q24!%zg,LO3!tC06S7!$~s$!#<J'G!#<B$2PQ1G!$-c%!%l5$YO2S7SO2O2S7T!sW-D!#hg%D!sO&1IQ1sO1S7UO2S7V!sW%WO2S7X!$PI+5!w6%Q2:g03VR!$Qz%AO2S7YQ!$a[$1Q24O2!%b0&!vc'012@Q7!%CV+!wX%2bO3S7ZeS7[Q7Z!$W};!$WG-!$9%[!$0/?6!#xM07\Q6!$VgQ3E!$Q'&4O2S7]!$V\$!$VNP!$92,1nQ1vf0O2S7^f!{:$nQ6CQ!$U{7D!$hN%!$8C%p+02BO!#tp:!$Ut%!%-9$!$0j%]O6Q7QeQ5[Q7RQ7XQ!$'S%zQ11Q6Pf0p+01M!z?1!$'J%R!&4c%+028O!{3,!}#56f0i2\4CBO!$h~$\!t<$TQ7W!yr'M!uq&2iQ22Q6?Q!zt%!yR&!yO/K!yO&_eS7`Q7!$NO'|!{W'Q2~Q4O!{E$5!sm$!vR+000!%tl%!%u<%Yf!%u<'!t8$3!%u3/!sb0123!$$,8!s%+!%#E$!$_^2!%$a-LO2S7aQ3lO3S7b!%#d&|!%#m3i!s]&7aQ3jO!%$T0!%$V'!t79!t+%!sx'kQ3h!s`0!%$2H!s+$4lf5!%#z,!s2;!sg8t!%$]/!sa2!$'E/!s6'52!sM/!%WPe!%@K+qO1O2S7cQ4J!$a#&!%@x$>O2S7dQ4?!$;7,!$ySA!$<WJ7d!$bR,HO3S7e!$bU,!tj&rO2S7f!tIK!$FF\!v$'3w!v$%g!tA+!sc?7g!${3,1!u<$O!$}qK!t#@fQ4JQ7c!uob!%E;A7d!$aA+1wO2S7h!u56!vs\7e!vcH!x|&e!xi&Kg02eUS7i!s<$]g02f8S7jQ2X!}K$!tn'!$~t\!s+$O!$382!s%,0Q11f3Q5NO!%\o%Q2Pf2Q5;!#?N$!%\|%!#>e%!%8#$nf6Q!%h<$!#R>'!sl$5f6O3!$~D'5!w'$!sc-Q!$xe$5O2S7k!#@,'7k!#>t$!#8+&!#7?+!s+8!$}7BD!#DO%v!&/j-!$|m3!%BX+1O3!#Bk&z!%hF,!sE&f5p+01Gp+01Up+02?p+02CO;!#<;9Ki2]!%DZ%7!s7$]!s+$!$f['Gp+02!$N-'!&1K&!#;++f0Q!#BH$!#AW&!#:l-!#AC$|Q24Q7U!#:r$!#:3%U!#CA%5!sd$!#:z;7U!#:z@V!#:z<!{L$!$6sj7\!$kyF!}SO!$y_G!|q'Q7jQ!xi$!|l/!$ltG7^!$E^$!{>,!%I?&!w|'!zc,f0!#B_/D!$lt;K!y?-!$lz1Dp+02QO6!#;B%1ieQ3WQ2aQ7NQ2aQ1jf0O1i2^1d!tu$^g0354Q7NQ3W!#lK$!#L-%Q6VQ10Q6Vf0Q6W!$]T/i2_1p!sd$_Q5eQ6WQ7NO1fJ!$SR,Q2P!#LT%!$,N&!v,$nf0Q2:Q1HQ7U!&ME'2!~;$lO!&+c1!&,D/!tc$f!&,G'!sT50!sT4!&,<+!sT-!{}0!%E?5Q!#5@2!%E6<4~!%Bp13a!%DE/!#BY'h!s:6i!sb5!$|F$!sN2kO3Q7b!#CB+O!%r6B!#AL/2!s<053f6!#Ay,!s2-!#B^952!sW;!%s3+t!sn1!#BLhoQ!&NJ$S7mQ4JQ4@!#B6r!%;s-3xO!$}b-!#?7b43Q!&'g]48!%?DH!#@A?cQ4JQ7m!u>b7Q55!#QuK=!%&H+!&&1-7UO2Q3zO3Q5P!%?ug!#@#,!%?e6!}}>!#?T%Q1Hf2!&$-$!#@I,3!#?M%4!#7J$!&$e&!&%F&3!#@H%5!#@H&6f:!s>%!$}r&!t'$8f9!#dS$57f=!#Su$2PQ58!&%U$!#5N&f8!#5J%!#@GE!#@MH!%>^5!%>L+V!#@8'!&%\<4p+01Ep+01Sp+025p+02=p+02AO?!#9x9!$_I&2np!%#b%2Qp+01JQ!$I=/p+01H!&%{06;!#8}$VO6fFfBf!$hL'z!wm,0!&^1&!#7]$p+028!#h\&OO2f:O6g03W!$PI1!#9h$15!#8{$[O8!#Dq&;!#:r%O2Q!#[k%!$dTB1!#8F-n!#6rG!#6~>r!#R#-!%Sl1!%Sx1!s2'!#6F`!#Np-oQ1oQ2q!wE$2S7n!#6Kf7n!#^'/!sr,J!~4K!w+'TQ6I!#JF%!&$E=!#es'T!#l2-T!#h|37f>!$W>N!s+$?!#GY6!y';!#FN1!%:5E!#66?!#9{$>!#U3%o!vs$~!vs4!wP@!s[$!#:u%~Q44!#6f,!wNN1nQ3Z!#a[&1HQ3Y!s3$2P!&7s'!w[86!wQ'S!#iF2p!#nu%pO1f9O!$WrN9Q1kf0O6O4i2`2E!%Jm$`i2a3FR!%Pp$ai2b3PW!s3%b!%di$n20010!s#$12!s/&!sF$?i2c3PM!sS%c!sS+1!sS;d3PL!sS%d!sSEe3PB!sS%e!sSEf3B!sS&f!sSEg3BV!sS%g!sSEh3N!t$&h!sS'1!sS<i4CLOK!s4$i!t%C!s+$\!tOEj2!wT&j!sR=i2k3CBF!x=$ki2l3BB!$o$$li2m3C!s3&!&$Q$Vi2n3Vdl!s3$n!tNEo3Vf!%9J$o!sSEp2V!{i%p!sREq2V!%Wn$q!sREr2V!&B5$r!sREs2V!#:{$s!sREt2V!#L-$t!sREu2V!$q#$u!sR?!%Jt$v3CL!}O%vi2w4Hbv!%t[$wi2x5Hroom!s5$xi2y5HlenD!s5$yi2z!s5$!%UD$zi2{6PREFIX!s6${i2|5TOTA!sE%|i2}6!s5$E!s6$}i2~4EEN!sr%~i302H!s@$30i314Esu!tC$31i325Ecost!s5$2i334!s4+3i342!&XA$34i352y!s2%5i362RN!s2$6i372SBpB0137i382SV!s2$8!v6+0!v68Yi393F1!w7$39i3:3F1!vp$3:!s`?!wD$3;3F1!s3$3;!sSE<2F9!sR$<!sRE=2F8!sR$=!xqD3>2F7!sR$>!sRE?2F!{q$3?!sRE@2F!{q$3@!sREA2F!{q$3A!sREB2F!{q$3B!sREC2F!w`%C!sRED2F!x#%D!sR'1!{q:!sX$Vi3E2P!wX%E!wXEF2P!wX%F!sREG2P!wX%G!u+EH2P!wX%H!sREI2P!wX%I!sREJ2P!wX%J!sREK2P!wX%K!sREL2P!wX%L!sREM2P!wX%M!sR?2!sR$N2H!}s%No").
Qed.

Lemma sto_branch : tfb_branch (ov_X6 s) (fb_buf s) (fb_len s) = 2 ->
  sto_ok PBL (ov_X6 s) (fb_buf s) (fb_len s) last
  /\ EMIT (tfb_emit 2 (ov_X6 s) (ov_mb s) (fb_buf s) (fb_len s) last).
Proof.
  ltac2:(KReplay.run1z (kr_t_RefDeflSafeE5 ()) [] "#&eip%1p%2p%3p%4p%5p%6p%7p%8p'2p'3g0000S10g000JS11g000hS12g002AS13p,1sO1g003TS14!s4+4hS15!s4%O3g006<S16g00TNS17g006ZS18O1O1S19!sG$7?g008US1:Q!t;$90S1;g00:9S1<Q!t6'O1S1=Q1<!t$'S1>Q!sX$Q!th$;SS1?!sS0@g00<iS1AO3S1B!sR/=GS1C!sR0DQ1C!t#,E!sS/>\S1F!sS0GQ1F!sS,H!sS/@3S1I!sS-p,3lbsO3S1J!sM/AMS1K!sM-g00BdS1LQ!vG$CAS1MQ!vB'Np,1NO2S1OO3S1P!sm/CfS1Q!sm-Q!ub%R!sJ/E@S1S!sJ0S!u2,T!sP/FTS1U!sP0U!sP,V!sP/GkS1W!sP0W!sP,X!sP/IES1Y!sP0Y!sP,Z!sP';g00J\S1[!w,0\Q1[!sS,]!sz+L1S1^!sz0^!sM,_O2S1`O2S1aO2S1bO2S1cO2S1dO2S1eO2S1fO2S1gO2S1hO2S1iO2S1jO2!t[$>Q1jQ1:g03Y:p,3PBL!t7+Q!{I'Q!{D'p,4lastO5S1kg00OlS1lg00QES1mQ19Q!|0-NYS1n!snC6S1oO1O2S1pf0!tZ+Q1BQ1iQ!s:%!s1%:Q1EQ1h!s:&!s1%:Q1HQ1g!s:&!s1%:Q1JQ1f!s:&!s1%:Q1PQ1e!s:&!s1%:Q1RQ1d!s:&!s1%:Q1TQ1c!s:&!s1%:Q1VQ1b!s:&!s1%:Q1XQ1a!s:&!s1%:Q1ZQ1`!s:&!s1%:Q1]Q1_!s:&]Q1_g00R\!s?$:g00T2S1qQ16Q17!s%C!|#&rO1S1sO1S1tO1S1uO1S1v!sA%wO1!s/%xO1S1y!}<&2Q1q!s1%!t64x!sW%!s[%zO2O2S1{!{//U3S1|Q11!#4/+2S1}!y9%O3S1~!sS+Q1?!xN'AO3S20!uY%Q1qQ1A!#3@+2!s7$!s4&!t^$MQ!~T,2!s'$2!tW$23!sh1!#4W&2g00V@S24!s9+g00V\S25!z;$6Q!v6$26O2S27!sp%8!tt-K!tI'OO3S29!t2/!#3x%2:!vO$1Ng00W9S2;!v[-8O1O!tm&<!s{-Q!uq0=!s{-!sZ%!#4++!uv%S!uv1rO1S2>!t%%S2?!un1U!s`0U!s`-!s]$@!s[%A!u?1!|h%!xh%!s2$!u4/S2Bg00WVS2!vr+S2DO2S2EO2S2FO2S2GO2S2HO2S2IO2S2JO2S2KO2S2LO2S2M!#3>%{Q2M!{A&!s1%:Q1~Q2L!s:&!s1%:Q20Q2K!s:%!s1&:Q23Q2J!s:&!s1%:Q28Q2I!s:&!s1%:Q29Q2H!s:&!s1%:Q2<Q2G!s:&!s1%:Q2=Q2F!s:&!s1%:Q2?Q2E!s:&!s1%:Q2AQ2D!s:&!s1%:Q2BQ!v%'!s@&!s7,g00hkQ1!{y,gR!#7U-2Ng00jFS2Og00jcg00l!#67'Ag00mF!yl$1O3S2PQ2!wD$QO3S2R!xQ,2PO2S2SQ1qQ2PQ1L!{},!{v%TO1S2UO1S2V!za'WO2S2XO2S2Y!wQ%2RQ2Y!u3&RQ2Yg02BNp,1sg01ff!wu&q!tb$1EcS2Z!yl/!s4'Q2;Q1I!yx-!{U+g03ZMp,1s!ye&p,2FEO3!u:-;!#;&'!#;]+2S2[O2Q24Q2[Q!}V,uO1S2\O2S2]O2S2^!t,$[a!t,?!#<-'2S2_!s:$!t;+L!s}$^!sF,`!u#&]4!sx=6Q1wO1S2a!s`0b!sB$!s7&Q!#5g$g03^F!so71!tl+f0O2S2cQ24f0Q!tM%!w5/4_S2d!sV$!#=n%f!x|$e!v8&eQ2aO2O2pB1000i201jpB1120g03_XQ2[g01EIS2f!si$L!wg,2@O2S2gO2!zY%!#=N%2gO3S2heS2iQ2hQ!s]%!x]/!sR%1N!s;,3S2jeS2kQ2j!sV&!t2'!t&-lbs!s=,3S2leS2mQ2lg01G5S2nQ19Q!xC%oQ24!wz$9O2S2p!y7'\!uf%1AQ2]!ud'!s+%S2q!xU'!sY$rg01G]S2sg01H9S2t!t&%f1O3pB0!vC$12HapB0121S2uQ2rQ2s!t6'!t'/!sF$vQ!tl%16Q1vO1S2wO2Q!tf,w!tf,!z`$2wO2S2x!tq1!t1&!tY&w!tY,!tS%!tP1x!tP1!tM&!#:0$y!tH-!s7$z!tK'7O2S2{!v61|!tF16!tF3S2}!tI17!us3~!x=$1g01NcS30g01I=S31O1g01OCS32Q!s3'cS33!sP%PAS34Q11f2O2S35f!s:$_S36Q11O1O4S37g01Q=S38!s8$g01Q[S39g01R?S3:!s;'RjS3;g01SIS3<Q3<g01SiS3=g01XjS3>Q!sQ&Q3;Q!sG$Q!sB$TIS3?!sB;mS3@!tt%WES3A!uT$AO2S3Bg01V^S3Cg01[cS3D!sL%V;S3E!sL$8O2S3FQ!s4&!#B-%2S3GO3S3HO4g01WhS3IO7S3JQ!tP9Q!tK$Q3Hg01[<S3Kg02eUS3L!s<$!t\%9O2S3Mg02f8S3NQ1u!|>$3OO4Q3IO7O7S3Pg01XHS3QQ3<O1Q!v$9Q!tTEQ3KQ!tJ&MQ3N!{E$O3!t7+O8g01\F!si,=O2S3Rg01\hf0f2Q2fg01]ZS3Sg01^:S3T!~O%!s6%Zf0f2O2Q3TO3dg01_F!w4%f!t2$S3Ui224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!zy$5i264__x2!s4$6!zd%!#9E-f0f!we$V!}U%3V!~8$O2S3W!sM0!zd&XO2S3Y!sP$X!}8$!{o05!s+$6f0!#::'!#97'f=O3i277__arith!ty$7i287__sat14!s7$8i29!s7&5!s7$9i2:!s7&6!s7$:i2;!s7&7!s7$;i2<!s7&8!s7$<i2=!s7&9!s7$=i2>7heq_lbs!s7$>i2?5heq_N!s5$?i2@!sF$PBL!s7$@!#75&!#MY'Q2[O3S3ZeQ3Zg03`g!#Nu=g00cO!#:g$2TPO2g00db!s601DkS3[Q11Q2[!wT&!#:t'!#=S'!#JZ'M!#K[,3\O1S3]!s2%^O1S3_O2S3`O2O2i2A1z!xT$AQ!#:2%!#9`$mQ2lQ2oQ2qQ2uQ!#7M'3_!#7E-!s4%4!s1$`!#7:=3_!#7:?!sb0!sC$yQ2|Q2}Q!#5x&Q30Q3!|4$!#5i$Q37Q!#56%Q39!}=9PQ!}yt3^!}y2Q3RQ3U!|q%!|e%!|\%!|T%!|L0!|$%!{l+!wE%!{lJ>O!s~%!z{%!zp%!ze%:!{5%!{&%!zw%!zl%!zc%!zX%!y|+f0O6p+01ZO7!}]&2O!zm-@O2S3ag03b>S3bQ2OQ2NQ16Q3]O1S3cO2S3d!y}$sO1S3eO2S3fO2S3gg03b[S3hQ10g03c4S3i!vs%!{N+3Q!#:=$3O1S3!#X#%3gQ3j!#G<$!s1$g03cVQ1A!#Ey,g03d8S3k!#?h&!#F:+3l!z7$!vI+AO2S3mg03d\S3n!sS3oO3Q3oQ3SQ3kQ3lQ3mQ!t|$Q!tw'3S!s1'f1g03e9S3pQ1!s1$[!sp,1S3qO2S3r!uF'n010!s#$20000!u\/Q3li2B2NB!xE$Bf1!tE$!tB1r!sW0!}54g03fgQ3dQ!w1%!|<+d!#P|%A!s?$!s1'f!#C=13t!}u1!|a1!|^44Q11!#7z$u!|hD!|C@BQ3CQ3F!|3&S3v!}=,v!|?CQ11Q2c!uH%!t[%w!|0/!|&-f:O2!{yL!{s0S3x!t;$Bi2C1H!s1$Cf0O1!y&6Q!s-0!zz%yg03gXQ3lf0Q2f!sR3O2O1O!#;|$B!t%,i2D1bn200212D!yF&1100!yS%f2O1i2E2b0!to$E!s+$DQ3lg02Cb!zX$oQ3T!#<s,0!s;$nf1f0!#>@%Q1qf2!vP%z!xn'{Q1q!sI&!sX+!sJ$!sX$S3|!sO'}Q3z!sI,3!#?='!sF%g03h7!sn%S3~f0n2!u-&001!{\$000i2F1m!uf$Fi2G1n!s1$G!#5O&}!x+$F!s+$Gf0!}R/Q3x!#51%CO4!tR'TQ3oO3g01bMS4!s9+S!}e:0Q!}E=p!tQ$!~f,4!#9|$!v}$[!sB/!s2$!t,-pQ1!uh%42Q!s[+A!x_/4!vg$qg03hW!sm,!#<143sQ!}@=p-0!s%%!xK'1g01H]S43Q31g01IiS44g01JUS45!sD%LeS46!s1%MNS47Q!#FT%g01K>S48!sA%KgS49Q!s%$g01LFS4:O1O1S4;O1S4<O2S4=O3Q!s{$Q!s[$Q4;O2S4>!s:19Q!s_$2S4?!s9':O2S4@O3S4AO3S4B!wp$N7S4CO2!#3]&O3!#3_+3!xr$!#Kd$f!s6+!s<03!s6'4Q11f3O2S4Df3!sE'O4O4!sI,!s+%5!sE/!sQ1O4!#4nC!#4A,!sH:!#Ll:YNS4E!sB7f5O6!#5oA!#LI$MQ3]!vp%FQ3C!#K]&zO2!#?<'!tkYQ!tf:6O6S4G!tiJ!#cm$S4HQ3Cg01Z2S4I!sG$MQ4F!#A/,!tqZ!#9/FD!y{$HQ3!t>,!uQ;7O6S4J!t\/>!x^<!tH@FQ3KQ!#Oj,O8!s$%!#CdFi2H4__x!#3$$Hi2I4__p!#M\$Ii2J4__p!#8^$Ji2K4__p!sP%K!~Y5Q2cQ1:f4Q1qf3!#]v%Q1:f6!s7&LQ19f4!#a$$!#M{/4!|A%KO2f8!sA-f4O2Q24f4!#NZ%!#>\-!s+2!#ET'!s+$H!s+$I!s+$J!s+$Kf0Q2^Q2_Q2b!#_i,!#b12f:fBfCfDO:!#=1XO2O6Q3of0O!#Nu$C!#7:-!#Dy'41O3S4LeQ4L!#7l&F!#7l,:!#?$$f0Q26!um%012AS4M!#7CRQ!#A]6!#ASD!zB]!~l'22O2S4N!||6!t&f6O2S4O!#L1K!vq3!z<+3wQ1qf1!w'+!#C+0!wW&fh!#C+ZQ1Gp+01QO6!#h5,G!#Fl%G!tD&!xm'C!xm3!#Rt$7!xm/Pf\Q1Dp+01V!sz0D!#Qx%D!sV&Q4!}H$2N!st$qQ3aQ3bQ2Of0Q3cO2Q3e!s|,f5Q2Qf@O6!sO/Q2Q!sP$S4Q!#I/$4RO2g03ifQ!s8&!#E=%11Q3e!#tC$4SO1!s9&4QQ2OQ1LQ3eQ!s`&jG!s`'S4TO2!#Bw,jg!sz+!#T4%!sK$U!uV,4T!sB%4T!u0+!sb&kN!sb/!tX%!#nk$!s4$!s_$1qQ4T!s?$!s_-l5!s_+4S!u+'R!u?$!sJ,[!sJ6TQ4Q!sJ'!sX$!s:$11!}I%!#5d2!s%%43Q31Q44!#?}3<O1S4VO2S4W!sB%g02D>S4X!s1&g!s-%EH!#b%&4YQ!#A&-6!s+$7!wL%O2S4ZQ4>O3Q4AO3O3O3Q!#@^@!#@N/2!#@H%5O2S4[O4!#@u+!s=$4O2S4\!#@40!#3MC!#N9YK!~F&!uJ%]!#<0&!#3HB!#=/E!#ep'!#~N'4^O2S4_!#=<'J!#3U$!#>YA!s=8g03mA!tiU4]g01ZUS4`Q3B!#5&&6!tQ,!sb>g01UXS4a!sm$!s+$!#A<'!yG'bQ4NO3!vo'cO2O3Q4`!sT&!#AO$4]!s]&3\O2S4cO3Q4_!#A_+!v+E!uT@!te%F!#7a&@O2S4dO3S4eQ3CQ4c!xL4!#D_f8O6S4f!thBb!tO$!#DJ$!tk%!}A$gQ3GO3S4h!#:Z5!sv@!vk'4eO3!t%$!w&%h!#GF&!#|a$!#Yy$4iO2S4j!w+-!#C4L!#C+&L4__x!s@%Li2M4__x!sH%M!#C@$!#C8$!#4A9!#6]+f5O2f6!#5r&Q4Sg03me!s4&!#5L$2OQ2Of4Q22O2!#98$!#8,&!sc'!#5i'1qQ2Of2!xW&kf5!#D-$9Q1qf5Q1LQ2V!#3R$l!#<s$q!#8u%!t-%@!s;$!t'%2V!sc$4i!#C~UL!s+$M!#D2-f0Q2SQ24f!#;E$f2f3Q2Pp,1N!#b8+7f8f9fIO;!#>-,?i2N1r!s1$Ni2O1q!s1$Oi2P2H!wc%Pi2Q2H!wu%Qi2R2H1!s2$Ri2S2H!#X_$S!s+$Ci2T2L!#Xk$T!ur,3a!uk%2W!ud&Q2fg02NRS4mg03nBS4n!$;4E4S4o!#Xv$4mQ1oQ4oO3Q3[Q4mQ4o!s:$:Q1kQ1lf0O1O2i2U1d!y:$US4p!sO%g03oV!$;e,40j!s4+!$1i'S4qg042!$D//4r!tf5O5S4sQ4pg043N!$>U/!#f4'@!$+2+S4tQ4r!#=F%r!sD'N!#JI%!#@_$1!|w$!se'f0!sd/u!sd1f0!sc+!#@v%0Q1Ap+01^!#Aq'2OQ1A!sj/v!sj$S4w!tS-A!sn$S4xO2S4yO2g02X>S4z!vi%Q4sO1S4{Q4z!x>$?Q4oO!$%_%!#A[-!#hn'1AO3O1S4|Q3j!|A&!wi&s!wi$qQ1?f0!si,!wg%!#DS%!}>$!s%,4r!u3/}!s3/~!s3-5!vF/5!wf-2S52!tk$qf0!t>0A!#K#%!#[>QQ!#@z5!#@1$ZQ4W!#@E+=!#@N52VO2S53!#@N%!sE%?!se-@O3S54!#@e$!#@gI!#@m/4Q4\O!~[$!#Yh'1Q4DO4S55!#L}Y!#W8CF!#8T+3B!#8T&NO2!#W',S56!#<M`!#9k'!t5%GQ4d!v?$!#9v+!sH%g!#A3+4^!xj%7O3Q!#9y,S58!#<sZ!#t2A57!#Xd,b!#;U,!zQ&9!v/0:!#Z7w!tB%yO2!v8$b!#Cv'fO7S5;!#=xIa!s+?3FQ59O3!s'33GO3S5<!#?R+4b!wj%!#>7Z!#>/$!#=y/B!#Z'911!#Z''0Q4xO2O2S5=!#9o+4k!#9o$4l!#9o%S5>Q1:f7!#=D$2;f4!$<S0S5?!#>v&yf5O2f9O2S5@!#6K%!s%-!s_/!s0AS5Af5O2S5BQ1Lf6!#>B%!#>-W!#[421q!$>j,zO2S5CQ2:Q4w!#>4$I!#:N1Q4rf7f:fIfx!#>@/!#UH@?Q1?Q4!#;t$4f!#==+4qQ!#;[8O6Q4og046BS5D!#=mDf5f4O6O6Q4|f9i2V2_!xp%VO4Q1keg0354g047`!sq,3Sg048mS5E!{0$g04:7S5Fg04:US5G!#:'/2O1S5H!#]7$Q!sW&!tZ+g04;2S5IQ11g04<@S5J!uN'!$\6'S5KQ51Q1\f0!s<,6S5LQ5Ki2W3bufi2X3offn10112W00021012X00S5MQ5K!#oW,100S5NQ52Q1AQ1AO5S5OQ3[g01@RS5PQ!s%8!{O$O2!s'$S5Qg01A2!s5&!s'%!sV3;Q1;O2!s'$S5R!s3,!s'$!sV0Q!sl-11!sC2!s%%R!sD&;!tA0!sS%S5Sg01BES5T!#Ac-5UQ5SQ10Q5Sf0Q5UO3i2Y1p!xE$YQ2fQ5SQ5UO2Q5TQ5O!wM$=!sg,Q!v?0O6!#>Z%!#=a&Q!#Hi'0O2S5VQ1F!sk$S5WO2S5XQ2;Q1LQ2\!$T&'26O2S5Y!#>:'!#]#%A!sv2Q5!uH$Z!s~%[Q!sX-!#bs-!#>rZg0234Q4@!#>z+5!#?'4!#Y0'VO1S5\O2S5]!#>n+W!sV053!#Xz%>!#>t/!#>v7!#>BD!#=>D!#<,D!#:yD!#:$Q!#>;&5<O3S5^Q3BO3S5_!#<\,!#R<-\O2Q4bO3Q4O!#9u~!#9u/5=Q5>Q5?Q!#8s'!yb&BO2!#`;$!zM'f6!zI&!#8Ki!#8:D8f;fJfy!#8:N!s+$@Q5Wg04>m!}I:S5`O6Q1?!},&ag04@G!sR<bO6Q1qg01CY!sW&c!|i$e!}>,!#leU!#lb3!#Ft$!{L,!#_&\!#]:&S5d!sVG!#kn,!y{;!#i@,AO2S5eQ2zO2f0!w^L!#k<05WQ!wH$!v^,P!v^~!v^0!v1G!$G71t!$<</!vA?5eQ2{!v6^1C!#9D&A`!#9D@;Q5NQ1;!v]$!#nJ+1|!$5u%O!#wc0dQ11f2f1O3S5f!#kP$5f!$V11Z1i!}P$Zi2[1!$Rv$[Q3[!$,`,!#uz+!tC5Q3S!#@&'!#@;2f1Q5LQ5K!#?D4!#?A3!u08!t&@2!t&L!uu%g!uu&g!uu0!up'\1o!up$\Q!$FB/!ufBFQ5Gf!#C2&Q5I!tn$!#Bf%!tD%h!#B_$!#za+1O6Q5h!$2g0!usE!t7$2!t7:2O3S5i!t732O6Q5i!t71!tb%j!v$&j!v$6!#?N0|!#E4$C8S5k!tA$!s+-!tJ$g04DES5lg04EPS5mg04EnS5nQ2[O1S5o!#e0&!$bn$U!$mE'5pO2S5qO1S5rO4S5sQ4}Q!sm$G:S5tQ5nQ5oO!#m}%5uO1S5vO4S5wQ4~Q5lQ5mQ5ng04GZS5x!t;$O1S5yQ!s~%zO1S5{O4S5|O2S5}!uB$0Q11!#YB'!$6/%S5~!ua/Q5wO2S60Q!s=3sO2S61!s=34qO2S62!s=31=O2S63!s=';!$od'!s2$0!sO+f0O2!t]0[S64fmQ1=p+01cO6Q62g04H8!#`u565O6Q61g04INS66!wV+Q5rO4O6Q60Q!s<%!vx&v!s<$5}!s<'!vf%{!s<$!uZ&!xI%|Q50!w#$!wJ%y!wJ'67O1S68O4O2!sj'!sQ$!s9$6!uM/!zV+!$Pm$69O2S6:!$rS'6;eQ6!#4m1!#]w&O2S6<!vj&3S!z:%J_S6=Q5GQ50f1O2g04K=S6>Q!zL2!s+%3SQ1;Q3nQ1GQ16Q3\O1O2S6?!sE&1=Q1@!y}%LJ!vt7@O1S6AO4S6B!sr31M!#Z;$!sw$C!tD0!s}'Q5mQ6@!zB%6DO1S6EO4S6FQ4t!vq,6@!vq+GO1S6HO4S6I!sp&6IQ2OQ4!$p~,S6J!sb+!tw'1Q2;g03VRQ1G!vS%KO1S6LO4S6M!#5Q/1S6N!~`01S6O!y='S6P!y2'S6Q!y#'S6RQ50O3S6SO2S6TQ68!#4>%6Rf1O3S6U!sx1!x91!#3Y'!|m$6V!x</Q!x7%4~f1O2Q!x2%!tG$O3S6WO2Q5{!t9'Q!t9%X!t98!#5{$!sy/5!$\Z$!u%%YQ68f0!#5O0S6Z!#5K$6Z!tp0!tm7}!tm/PQ4}O3S6[O2Q5v!tm'P!tm%\!tmEYQ68!ut3!ty$WO2S6]Q5{!ty3!wv3^!u/&^!u/Dr!u//OQ4rO3S6_O2Q5r!u/'Of1O3!u+Q]Q5{!v?3!u8$!v1%!u5A!uC3`!uC&`!uC16TQ3S!t3$!tW0f0!v\63!v\&!te63!te&S6aQ5v!v;3!sD$!v,33!v,3!s4MS6b!uD&b!uD&f0g04MYS6cQ67O!vZ$!uM:!u254!vq,!u/34!u/&S6d!u204!u2OS6!$0X%6!$s9&f0Q6cQ5zO1Q6a!tw<!t\45!ve75!tYAS6!#ES%6f!tK1uO1Q6d!tK<!t0-6!t03S6!#CX%6g!sz1qO1Q6?!sz3!#B2'1;f0Q6BQ!#5p2f7O3S6h!sz&h!sz,!|x51@f6!|x+1=Q1@O3S6iO2S6jQ6!t:'1=!u'40Q6VQ6j!uf;!sa/8!sa3S6k!tj&k!uf0!#9G$!#?O4!#Iz00f8O3S6l!si&l!}6/[fQf7!u]%!%6}&!~q,f8O2S6mQ24f8f0!}j,f6Q1}fvO6O2!#@@%lO6n0112D01!vp%pB212D!x1'Bf6O3g04NjS6n!vW+f6Q6!#LK$6C!wyBIQ!#:|2!uJ%o!uJ&o!wy?4tf7!#5s+FQ4tO3S6pO2S6qQ6H!ts'F!xt%r!wA3sQ!#:i71@!s|%iO2Q6E!x',7!x'5tQ!#:[:4tf8O2Q!t[%uQ6H!#:[4v!uY&v!#651q!y`<H!tv39!tv&S6w!ty09!ty5x!s73y!tM&y!z71GO1S6z!t1,8!v%'!tc;!tE-:O3S6{!t73|!t7&|!t71DO1S6}!{KG!s}$~!sl&~!{K1Sf9!{K<:!sY$f:!{H08Q1}fx!{H-n!{H9!{\86rQ!{M/7Q6EO5S70O6!z&'I!z&$71!sN&!zS$f7Q6HO5S72!#Xs'!x6/6J!{+/IQ6JO3S73O2S74Q6LQ7!#6v1!zt,6s!z><6J!x$$!sm%5Q6L!z>476!vp%76!#?j6!{A8!so$Q6v!#7Z177!sp&7!sp174!yK<L!|;39!|;&Q6HQ!zj3!t=38!t=&8!yg1KO1Q6u!|KM:!~C-!zt3!vJ39!tA&9!tA-zQ6w!{|G;!}C47!zX%Q7:!su-!{qH;O3S7;!sd&;!{q1Tf:!{q<!sY%f;!{q09Q1}fy!{q-o!{qM!|,;!{r$71Q!{R$!{z&Mf7O3!{w'I!{V$Q6LO5!t<01!t$61!tPS!txM\!t^'OQ4rf1Q5r!#:N$X!s>'PQ4}f1Q5v!s>%U!s>'QQ4~f1Q5{!s>$!uX%!#ON%R!#SB&f1!uf,RQ50f1Q68!sV$!#;M169f1O3S7<!x@&<!x@&S7=ei2]2Hi!wq$]!s+$Z!sX$<Q7=!#Zz-!#\5$Q2[!#\6&!zP&!#]{?f!#\]&69!#\P1Q2[O6S7>Q69!#=,/!#]eCf2Q!s\6!uU%?!uU&?!zo+!u6,f!$QJ$!#3{$:!u-&3wQ24!$lm%7@O2S7A!tH37>f2O3S7B!t&&B!t&2012AS7C!{x07CQ!#W10Q6=Q6=Q3nQ51!#W/%P;S7Df1Q2OQ51g02\O!tB$[O2S7EO2S7F!wg%G!#7W&!x1$O2!~N'\Q2O!vl-;f1Q5!#fA$3Q7<!~g1Q6VQ7GQ3SQ2fQ3S!$pD,!tc+2O2Q7Df2Q!tF%f0O3!u1$!sL14O2S7HQ7Df4!sO$S7I!sR&!#8k3f1!u/,5!u/@5!u/,!zl+5!#4z4J!wG&J!wG&i2^2EC!xK$^f1!tx33!uF%3!uF&S7KQ3TO3g04PXQ7HQ7I!u,+!s_$7H!$sq%!s4%I!s4$!zF&!$sC%Q51f5!$tA'!sN%Df5!t0$!s;&!u{2!uv'6!uQ+!ut56!ut6!#Ip3S7L!ut&L!#7p+!tf/7!tf48!tf/!#TV&3{Q3}Q3|Q1q!$ua$!$?P&~f1!$uQ6!{E$F!s+$!$uG'{!w9$!$uG+51f:f2O3Q1q!s2$O2!t>,!t\+!$ws,24!$wO$!tI%S7MQ7@!sO,!$wj,7N!tl&7NQ24!t~/g04Q;!sz%!u-L7M!u-1f<Q7Ff3!t_%<!vK%!ww+=!{d%!#<`6!x6;?!x6&S7O!x9/?!x95P!x9&P!#K90;!%H3'!#=$6Q7OO3S7Q!sb&Q!#=%0P!t\3>!t\&!#uv$g02b\!#3e&g02c>S7RQ!$^L$!#3{'!$]`&7EQ2[!{b+q!#8@&S7T!sG,1AO3!t,$7EQ11!#vk-!#~l'!$Pj51!$^0<5!#eC$7U!$+Q&]Q4B!$CW+!s]3W!$D`,@O3S7V!sP&S7W!sS&!s/+!s\+!t'0!se%>!se$!$Dg5!s;&!$Dm64\!$D[1!s=&[f3!$^Q%6O2S7X!$^GEg02cX!$@YN!$WaB!$CQ$2!vi$YQ4`!$+\&cQ3FO3S7Z!#z-,!$Y-O9O6S7[!tKA!t@&!$]A'!$vIF!uC@GQ3K!$B:A4b!$B:6S7\Q7Y!$va+!tT_7\Q3CQ3G!srKv!$]Gp:O6S7]!$2SAc!$]G,M!$IF&rO2O3S7^!$]D5!$GemBQ3CQ!yn+!u<;;O6!$e~g!$ak+D!y8&7\O3O3S7!$f#'!x;A_Q3KQ!v2-!$5=&!$5A[Mi2_4__x!s@%_!s+$!$5U/i2`4__p!sl%`!#5uA7R!${Z%0Q11!$H7%f0O2!#75%f7!s@+!#7$'24f2!$H223!$H2Jf!$sp$1qQ5Af!t2$qQ1!s0&:f<Q1qf8!$}2%7O!$}249f5O2O2f>!s>0Of6Q2;f7!ta08!taK!#<2$!#lY%7`!tL&9!s?%!$8O=!$8[H!#>C$_!s+$!$8g/!s+$`!$~H'7TQ7Sf3!$~D,!$~V&4rfD!$%^+4f7f9fOfXfYO@!yE$7i2a6__sat!%N>$ai2b!s6%!%N=$bi2c2z!yq%c!s+$P!s+$@O2Q1\p+01IO6f@f>f=O2!#QZ/!$2=$Di2d3EC!z`%d!s+$Ci2e3EC!#Q&$e!s9%!z,$!$`T$e!#A`$!#A^'1012!#?x%!sR$^!#I34Q3T!#AC+4O3S7a!#I7=4!#FA'S7b!#A1+!s^$c!#A42d!xH&d!#@P%e!tr$^!#D0&Kg04Q[S7eO3f6!%+'$!tm67eQ!t`$7bQ!t05!#mD%7f!t01!#UF0f0O!vN%^!vt%!#OT+1O3g04R;Q!#Qm9f1O7O!~M%]Q6:f3!$%<'7>O2g04SMS7g!sd;O6!sb&ZQ!#QE&!#Y=+!#Q4469!#Q4$!#mp%7h!#Q45f2f0O1!tY&!t&%!#X&6i2f2BA!s2$fi2g2L!s2%g!$i\+=O6!$OH'f6O6Q1<!$?`$7ig04T_!$@9:7jO6Q2!$9;$!$@+$;Q5NQ64Q5H!#Gm&!$'i,!#Tz,0Q!$OO5!$-W+f0!%M:,!%?d&i!sp$!sv%2!ta+!$Ps-3Q19O3!%F-0f!%F$/!s?/!%@R$Q!$j<%!%~E/Q!%~@&f3!$js36Q!$kB,!sF64!sz%!ul,!$96/4!$96:!us,i2h2E!#4^$hi2i4Ebuf!s4$!$;w$Bi2j2H!%MW$j!#X'$!v34Q42!v4A!%CR%1O2!v<:!sG&2O!vDG!sS&3O2S7k!vOAQ!sG64!$nT$!vP+5KO2S7l!$5f3!$8[8!$7?'!uh,1S7mQ5pO2O1S7nO4S7o!$88$!$/t%7mO!$/t$O1S7pO4S7q!$80-Q5x!sr-O1S7r!st+sO4S7tO2S7u!tn37qO2S7v!s=4oO2S7w!s=,!$7b-!$7W764fu!#d_%kO6Q62Q65O6Q7wQ!$6r-!uO%xO6Q7v!s?&!u]%!uH%yO6Q7u!s?'!uV$!u3%z!$6{17t!$6{/7r!v:-{O4O2S7|!sm'!sQ$7{O4S7}!$6~'7l!$6e'7~e!t&'!$>k$!$[P&4!$[P,O2Q!#5}$!sD9!#4x$h!s+$!#b|$!%PB$j!#5K%0O!{W7!%QL&!{\4y!{;0!sL&!{9G!sw2!{49!sL;!{9,!y>/!y3/!y$Ss!y$&i!y$1!xo'!x^'!xM$7|Q!wf$7~e!vk;!#4/$\01021112A01!t'$f:f8f4O!#@P$\!u9rn!u9&d!u9Q!#:r6Q7iQ7j!$^%12c!y9%!%P~d!s%,!#VI1!#V@+X!s+$Y!$tu$7V!%5sU!s606!s644[!%Nv$!%P+96!#W<+6!%Oz/6!#W[0D!sE/!t56!#WV$!%6{G!#N|U!$uB'!$o`$!%^A,Q4f!#U}d!#X7+FQ4HO3S80!#T]J!#QA[!t1,7[!t6~!#Zq&UO2S81!tA+]!vSc!#Uz$7Q2TO1O2!%7`+81Q4N!#Y05!twE5<!#S\&!#SXa!s+$!#SP5!}V?!#G]$4vf0!#R3$!#S-%2Q4K!#k^-2;f5!%P4$f9!#Jw$6mf;!sU+8Q2Of9!%I>$3!#R,'!#Q~/5!#SaP!#Qavf0Q2XQ2^Q4yQ2PQ2N!%Pz4!$cU/9fFfJfLfMO!$[=$!$^wUaQ5b!$mg45VQ2OQ5c!%NR$8!$'a2!sN,Z!sN$X!%M7%!sK0!$md'!sK&[!sK1!%QLU1!%uf@!{/?5^!#\S+5_!{o1!%tyK1!%9p+!s%,4u!yDB!#mR$83!sV&83!$i{%!#XE&!%uY/!xK,O!%PPZ!$d:&!xI'!wH%82O2e!s:'O9Q1l!#O;%4{eO4i2k3HPR!sh$k!s+%Q4oQ!$zKG3f2O6O6Q1!%Wg+hi2l4LENB!s4$li2m4Hbb!sB%mi2n4Hbv!s4%n!s+$ii2o3H!&#W%!$^o$!#@T$T!#X/10!#X/1Ci2p4Ele!sm%pi2q3Fwb!s3$qi2r2Fw!s2$ri2s2F!t,%si2t2F!#YU$ti2u2R!&$g$ui2v2S!tE%vi2w2SV!s2$w!tQB[i2x3F1!{=%xi2y3F1!%^F$y!s`?0!u3$z3F1!s3%z!sSE{2F9!s2${!sRE|2F8!s2$|!sR+1!sR;}2F7!s2$}!sRE~2F!#7~$~!sRD302F!|N$30!sRE12F!}$$31!sRE22F3!sR$2!sRE32F!w`$33!sRE42F!x#$3!$+f%n21!sR6!z4$353P1!tS%5i363P!xn%36!w`D373P!y6%37!sSE83P!y6%38!sSE92P!y6$39!sRE:2P!y6$3:!sRE;2P!y6$3;!vbE<2P!y6$3<!sRE=2P!y6%=!sRE>2P!y6%>!sRE?2P!wa%?!sRE@2P!x$%@!sREA2P!x#%A!sR?!#ey'jo").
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
