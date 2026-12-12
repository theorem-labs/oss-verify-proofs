(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflFast6.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and numbers changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import LmatchModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import BitsModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import SendModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import FlushBlockModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import TreesTab.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import DeflateLz.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import DeflateBlk.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefFlushBlk13.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflFastM.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflFast1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflFast2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflFast3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RefDeflFast6 () := KReplay.lz_vm "##X@I99OSSVerify6Proofs4zlib;gzio_fuzzer3libMasan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3ltbC!tnw<ds_lookahead!t0x=MIN_LOOKAHEAD!uv,4Init9Datatypes4bool!v>/!sF$5Logic2eq!s@4!s`-prod00!x,k:!u3&Blk8loop_out!tL>6option00C!tn<and!x'l9!tl&Lz;fill_window!yN=eq!tIl6ZIface:Z_NO_FLUSHK!wYA1K!vSC1K!w{~03K!w;ublock!~'&!uV-!~'6!uR~ut02!vzD2!#3S=e!#3Sx9MIN_MATCH!{Uu=insert_string!u5x;ds_strstart!t/x3NIL!t#x?ds_match_length!#4:<neg!~os6wrap3!z,>su!z,zds_w_size!z,vlongest!vu%!u5x@set!w|1!t4j5Trees=tr_tally_dis!{6y>!z5+!|B}=set!#@0~ateA!u=$x_lazy!x^~<set!#3fs!#8k,C!#EA&fast_!#6,$!}K<6to_nat!#:`?2!sD=8positive03!~V=ad!wvy9se!uV$_h!#4xq7arr_get!#4\|!#C4$!#4\s;update_has!zzy8ds!w8q!#4R$<!#4R'litI!v5u!#C4-0!}%v;flush_!t5$!#Cu~01!xDlRefDeflFast67st!yIq!t'/8st!xJ%!t+|!#7Qp!t+/9st_b!xJ$K!#QF:1!yevA!#7h/body!xe|body".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition st_fill (s : deflate_state) (flush : Z) : deflate_state * option loop_out :=
  if Z.ltb (ds_lookahead s) MIN_LOOKAHEAD then
    let s := fill_window s in
    if Z.ltb (ds_lookahead s) MIN_LOOKAHEAD && Z.eqb flush Z_NO_FLUSH then (s, Some (LRet need_more))
    else if Z.eqb (ds_lookahead s) 0 then (s, Some LBreak)
    else (s, None)
  else (s, None).

Definition st_hash (s : deflate_state) : deflate_state * Z :=
  if Z.leb MIN_MATCH (ds_lookahead s) then insert_string s (ds_strstart s) else (s, NIL).

Definition lm_cond (s : deflate_state) (hash_head : Z) : bool :=
  negb (Z.eqb hash_head NIL) && Z.leb (wrap32 (ds_strstart s - hash_head)) (ds_w_size s - MIN_LOOKAHEAD).

Definition st_match (s : deflate_state) (hash_head : Z) : deflate_state :=
  if lm_cond s hash_head then let '(s, ml) := longest_match s hash_head in set_match_length s ml else s.

Definition ins_cond (s : deflate_state) : bool :=
  Z.leb (ds_match_length s) (ds_max_lazy_match s) && Z.leb MIN_MATCH (ds_lookahead s).

Definition st_noins (s : deflate_state) : deflate_state :=
  let s := set_strstart s (ds_strstart s + ds_match_length s) in
  let s := set_match_length s 0 in
  let s := set_ins_h s (arr_get (ds_window s) (ds_strstart s)) in
  set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (ds_strstart s + 1))).

Definition st_ins (s : deflate_state) : deflate_state :=
  let s := set_match_length s (ds_match_length s - 1) in
  let s := deflate_fast_insert (Z.to_nat (ds_match_length s)) s in
  set_strstart s (ds_strstart s + 1).

Definition st_dist (s : deflate_state) : deflate_state * bool :=
  let '(s, bflush) := tr_tally_dist s (wrap32 (ds_strstart s - ds_match_start s)) (ds_match_length s - MIN_MATCH) in
  let s := set_lookahead s (ds_lookahead s - ds_match_length s) in
  let s := if ins_cond s then st_ins s else st_noins s in
  (s, bflush).

Definition st_lit (s : deflate_state) : deflate_state * bool :=
  let '(s, bflush) := tr_tally_lit s (arr_get (ds_window s) (ds_strstart s)) in
  let s := set_lookahead s (ds_lookahead s - 1) in
  let s := set_strstart s (ds_strstart s + 1) in
  (s, bflush).

Definition st_tally (s : deflate_state) : deflate_state * bool :=
  if Z.leb MIN_MATCH (ds_match_length s) then st_dist s else st_lit s.

Definition st_bflush (s : deflate_state) (bflush : bool) : deflate_state * loop_out :=
  if bflush then
    let '(s, r) := flush_block s 0 in
    match r with Some bs => (s, LRet bs) | None => (s, LCont) end
  else (s, LCont).

Definition st_body (s : deflate_state) (flush : Z) : deflate_state * loop_out :=
  let '(s1, early) := st_fill s flush in
  match early with
  | Some o => (s1, o)
  | None =>
      let '(s2, hh) := st_hash s1 in
      let s3 := st_match s2 hh in
      let '(s7, bflush) := st_tally s3 in
      st_bflush s7 bflush
  end.

Lemma deflate_fast_body_eq : forall s flush, deflate_fast_body s flush = st_body s flush.
Proof.
  ltac2:(KReplay.run1z (kr_t_RefDeflFast6 ()) [] "#$,Tp%1p%2p'2g0000S10g001US11g0023S12g002PS13f1O1g0042S14O2g005US15Q15g0065S16g006OS17Q!sj$6oS18O2S19Q!s9'8MS1:Q18O1Q19Q15!s?%Q!s:&O2S1;f0!s>$;g008oS1<Q12Q13g009MS1=f3O1O1S1>Q!tQ&:kS1?f2g00;HS1@O2!s<$<bS1A!t$-Q!s`%g00=BS1BQ18g00=dS1Cg00?BS1D!tL%EO4!tL%Q1?Q1>g00@bS1FO2S1GQ!sx7Q!ss'A@S1HO2S1IO4Q!tJ:B^S1J!u`%4n010!s#$20000!s41!sf1f3Q!s\7100S1K!sK%Q19f!s\+8f2f0O4S1L!v|'!w32!u`$Mg00C@S1Ng00C]S1OQ!xN%!v]$E<S1Pf1g00F\S1Q!s>%!t-'1!s?$H=S1R!u=3!t0'5!t?15O2S1SQ1NQ1Og00IVS1T!sE$0Q1<g00K;S1UQ1?f0Q1RO2O1Q!te$KYS1Vg00LoS1WQ!tU%f0!sF%Wg00MLS1Xf1O1!xz$O2O2S1Y!uj-0g00NkS1Zf!s]$g00PKS1[!s4%S1\i201xi211si222mln20011!u?$120121122f1!uX1S1]O1S1^O2!ub-Sg00R1S1_Q1]Q1VQ!t|$Q!sP%`g00SMS1a!s6$!u3&Q1^Q1OO2O3!vs'5!v-+!vE$Tg00U1S1bf!sU%!wa$Q1T!wP%O2S1cO1S1dg00VTQ1c!wf%NQ!x5$!s6&!uh$X;S1eg00Y]g00[DQ1TQ1[Q1c!s|$dg00[dS1fg00\BS1g!t''hO!t=$hO2S1ig00\gS1j!uJ$iO1Q1fQ!sQ'g00]DS1kQ1k!s~$e!t%$!sQ%cO1Q1dO2O2Q!|P%lg00^cS1mQ11g00`:S1nQ1lO1!sU$lO1O3O2S1og00aYQ!s-$c7Q1oO1Q!sZ$Q1n!s4&!t/%o!tZ03O3O2!|-01S1p!{p%qi236bflush!xS01!s%$3!x92dUS1r!x9$!tD+]O1Q1`O3!{l,5!uc$!wf2!v7,S1s!tu's!s@3t!tc%u!z-63!u71!|X%f!|f+:g00f0S1vO1Q19g00gPS1wf1!w#$!~i$v!~i3Q1Cf0O1!#4C+8!}u$hoS1xO4S1yi241ri252bsn10112400021012500S1z!tt64Q1yn01123!{},{!uD7S1|i269hash_head!wC66i275earlyi281o!tQ%7!tQ'801S1}!s]67!#900Q19Q!#5c1!#5T/g00jMS1~!wm%!#4S+g00kjS20g00mHS21!~z%O1g00nf!#3/%22i292s7!uW39123S23i2:2s2i2;2hh!sI3:12;!uH40S24i2<2s1!sU3<127O3f!~d%2!~$$=f2O!#58&Q1?f1Q!#;&$!#38&6Q!#<L&Q!#<G1;f0!#9~44O1Q!#;'13!s>&O1S25!y_&!s]8!#:w7!s@$!#:rFS26Q!x8K26Q24!v;;g010ES27!u^$!{9&!#<{'CQ1DO1O!vK$G!vBZ5!uc<5!uc=S28!uUM8!uU>Q!uP5!w&$H!uK%NQ1OQ25O2S29!uV7!uQ+Mf0Q1PQ1=f6O!#6_$!s0$O1S2:!#=b,!sG+!#=b3S2;Q1|!}h7!t:02;Q23!{^7!{/%P!vV+Q!s0&O1S2<O2Q1M!sn-!u93f0!tJFf0!tI@!sL%Y!vD7!#@-'!#?{%Q!#?v&!#6i+1!s+$Zf3f!||$\!#5552f3!vQ3=O1S2>!#>[0Q1_Q2=!#>V+!sK%?Q1a!s1$!#>Q&2>!#>Q'q!up6!#:C/Q1r!sy$!#:>&2=O1Q2?!#:>$!#9NG!#7U7!v=020!s}&2!#5O6!w%%Zf2f1!x:?!w/8!w#,f0!vx:S2@O1S2A!vh6@!vh-!sK$B!vh$@!vh-A!vhR@!vh-@O1Q2B!vht@!vhB!v/%!vA+\O1S2CO2S2D!z~Af0!v?31[!zr%S2E!vH-EO1S2F!vH$E!#E],T!s5$!vMRE!vM-EO1Q2F!vMLS2G!vPH!sL7!vK,!u[$!z8$S2H!u[-HO1S2I!u[$H!u[1H!u[-S!t9-!vs5!ub,f0!v/:S2J!u;HJ!u;@!sM$!#8;%!#Cl1Q!#Cg%Q1wQ1p!#=&%!#Bg9!#8v'pQ1xO4!#Bu,101O2i2=1bpB012=i2>2s4!s2$>!#@i$i2?1pi2@1!#Bw&?01!t#%@12=S2KpB212?!xc$H!xc-HO1Q2I!xc%!vlO!y78S2L!vlHL!vlht!vlJt!vl50O2!vg%!va/!vW9M!vW%!se$=01!wS%!s:$=!#5v;2D!~$4\!#P[,!~p$NQ1a!s1$!#5A'C!}rQ1\!#LC,\O1Q2N!#5Ar!s}%!#5A9e!vZ$2i2A2s3!s2$A!zI'B!wZ+!vk/B!zA'!#5q%f2O!~U$O!t?$!#5mLf4!vj+!#B-$af4!#3%-!s;%!vi$S2P!vlIf4!vk+!se%!t%$O3O2S2Q!vqG0S2R!vtHR!#5e@f3!uS,3!uS%3!uS03!uS-S!z'$!~9,f3!u<,!sN$!sj$!u<%T!sR$!{4XO!wG32!tr,!tg$a!x9%!tr+2!#9~Qf2!u-,!sb$!s~$!{4K0!{4I!t$$!{3<!v0?|Q!{V,;!s+$:!#38;BS2U!{N2!#GS,VO2S2W!{VRQ1=f7O1!#3G,!s6$O1S2XQ1a!s5+!#;k,!s9'!#3XQ!t6&!#3\'!sl'2X!wRLS2Y!wUHY!#>TB!#L:%!uj$2:!u^&6!u^56!u^0!{u0!sk+!uG-!sU%2:!#;8&!{xYW!wi65!t},<!t}&5!t}/2V!wTT5!u32!sv$Q2<!|$r!t%-!|,;!#N2IQ1<Q1UQ1?Q1R!#f~%S2Z!sK$!v8+R!x-+X!tG,!#ft&!t0'!#Nq%!u{+R!#Nw;!sI&!#N|2[O1S2\!#K:5[!#E;,!sK$]Q1a!s1$!wo+\!#GkQ[!#B-,[O1Q2]!#<wbS2^!wj3!t$%!wfB!s]61!vb/!#5XZ!w[+!#W7%Q29!#Uf%!#;s$!s0&O!#mq-!sD+!#mq5!#W2D1~!sz+!#Up;!u%/0!u%'!s:7!#jm'!#?Y&_!u=$!#Yf@f4!#>D&!#p=,4!#YT7`!#YTG`!#YT@f3!#=F&2!w$$!#9=2!sA%S2a!u27!#Ae>5!#=D+!xv$a!}&$!#=D+5O!#=DQ5!#=D+!#[U$!sw$!#8pLb!#4EGb!#8p>2P!#8:/2Q!#7r\a!uU02S!u{G2T!#@#n3!#6xi!#6h-!#Dm&!#6l,!s7%!#6g8f3!#6b>!#^[4cO1S2d!#6]5c!#6],!sK$eQ1a!s1$!#6]'d!#6]Qc!#6],cO1Q2e!#6]df!wJ2!t$&!#6]B!s]51!vX&!#6Xl_Q1Pf2!#G&&!#4&,2!#6I[!#Fy$!#6DE!tm2g010_!#|`&12D!#pa%3ei2C5flushpB012C!s+$1o").
Qed.

Lemma swap_pb_sn : forall s v a, set_pending_buf (set_sym_next s v) a = set_sym_next (set_pending_buf s a) v.
Proof. intros s v a. destruct s; reflexivity. Qed.

Ltac mleaf := first [ reflexivity | lia | rewrite distm1_eq; mleaf | progress f_equal; mleaf ].
Ltac mpeel :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [mpeel | mleaf]
  | |- @eq deflate_state (set_pending_buf (set_sym_next _ _) _) (set_sym_next _ _) =>
      etransitivity; [apply swap_pb_sn|]; mpeel
  | |- @eq deflate_state (set_sym_next (set_pending_buf _ _) _) (set_pending_buf _ _) =>
      etransitivity; [symmetry; apply swap_pb_sn|]; mpeel
  end.

Lemma tally_dist_eq : forall X,
  fst (st_dist X) = (let X5 := tdist2 (tdist1 X) (d_code (tdist_D X)) in if ins_cond X5 then st_ins X5 else st_noins X5)
  /\ snd (st_dist X) = Z.eqb (ds_sym_next X + 3) (ds_sym_end X).
Proof.
  intros X. unfold st_dist, tr_tally_dist, MIN_MATCH, LITERALS. cbv zeta.
  unfold set_Freq, Freq, sym_buf_set. cbn [tree_fc set_tree_fc fst snd].
  set (X5 := tdist2 (tdist1 X) (d_code (tdist_D X))).
  match goal with |- context [ins_cond ?t] => lazymatch t with X5 => fail | _ => set (X5' := t) end end.
  assert (E : X5' = X5).
  { subst X5 X5'. unfold tdist2, tdist1, tdist_D. cbv zeta. dsred. symmetry. mpeel. }
  rewrite E. split; [reflexivity|]. subst X5'. dsred. f_equal. lia.
Qed.

Lemma tally_lit_eq : forall X, st_lit X = (tlit1 X, Z.eqb (ds_sym_next X + 3) (ds_sym_end X)).
Proof.
  intros X. unfold st_lit, tr_tally_lit. cbv zeta. unfold set_Freq, Freq, sym_buf_set. cbn [tree_fc set_tree_fc].
  unfold tlit1. cbv zeta. dsred.
  match goal with |- (?a, ?b) = (?c, ?d) => assert (E1 : a = c); [symmetry; mpeel | rewrite E1; f_equal; f_equal; lia] end.
Qed.

Lemma noins_eq : forall X, st_noins X = noins_st X.
Proof. intros X. unfold st_noins, noins_st. dsred. reflexivity. Qed.

Lemma insl_eq : forall X, insl_st X =
  set_match_length (fst (insert_string (set_strstart X (ds_strstart X + 1)) (ds_strstart X + 1))) (ds_match_length X - 1).
Proof. intros X. unfold insl_st. rewrite ins_str_eq. cbn [fst]. dsred. reflexivity. Qed.

Lemma deflate_fast_insert_step : forall n s,
  deflate_fast_insert (S n) s = (let s' := insl_st s in if negb (ds_match_length s' =? 0) then deflate_fast_insert n s' else s').
Proof.
  intros n s. cbn [deflate_fast_insert]. rewrite insl_eq. rewrite ins_str_eq. cbn [fst]. unfold ins_str. dsred. reflexivity.
Qed.

Definition lz_view (s : deflate_state) :=
  (ds_strstart s, ds_lookahead s, ds_block_start s, ds_match_length s, ds_window s, ds_w_size s).
Lemma keeps_lz_view : keeps lz_view true true.
Proof. constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end; match goal with ss : deflate_state |- _ => destruct ss; reflexivity end. Qed.
Lemma tfb_lz_view : forall s buf len last, lz_view (tr_flush_block s buf len last) = lz_view s.
Proof. intros. rewrite (k_tr_flush_block lz_view keeps_lz_view). unfold tfb_X0. destruct (_ && _); [destruct s|]; reflexivity. Qed.

Record trip_inv (s : deflate_state) : Prop := {
  ti_str : 0 <= ds_strstart s;
  ti_sl : ds_strstart s + ds_lookahead s <= 2 * ds_w_size s;
  ti_look : 0 <= ds_lookahead s;
  ti_ih : 0 <= ds_ins_h s < 2 ^ 31;
  ti_hm : ds_hash_mask s = ds_hash_size s - 1;
  ti_wm : ds_w_mask s = ds_w_size s - 1;
  ti_hs : 0 <= ds_hash_shift s < 32;
  ti_ml : 0 <= ds_match_length s <= 258;
  ti_ms : 0 <= ds_match_start s < 2 ^ 32;
  ti_lazy : 0 <= ds_max_lazy_match s < 2 ^ 31;
  ti_sn : 0 <= ds_sym_next s /\ ds_sym_next s + 3 <= 3 * ds_lit_bufsize s;
  ti_se : 0 <= ds_sym_end s < 2 ^ 18;
  ti_wb : forall j, 0 <= j < 2 * ds_w_size s -> 0 <= arr_get (ds_window s) j < 256;
  ti_hb : forall j, 0 <= j < ds_hash_size s -> 0 <= arr_get (ds_head s) j < 65536;
  ti_pb : forall j, 0 <= j < ds_w_size s -> 0 <= arr_get (ds_prev s) j < 65536;
  ti_lfc : forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc s) i < 65536;
  ti_dfc : forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc s) i < 65536 }.

Definition lm_ok (s : deflate_state) (cur : Z) : Prop :=
  (forall i, 0 <= i < 2 * ds_w_size s -> 0 <= arr_get (ds_window s) i < 256)
  /\ (forall i, 0 <= i < ds_w_size s -> 0 <= arr_get (ds_prev s) i < 65536)
  /\ 0 <= ds_strstart s /\ ds_strstart s + 258 < 2 * ds_w_size s /\ ds_w_mask s = ds_w_size s - 1
  /\ 0 <= ds_prev_length s <= 258 /\ 0 <= ds_nice_match s <= 258 /\ 0 <= ds_lookahead s < 2 ^ 31
  /\ 0 <= ds_good_match s < 2 ^ 31 /\ 0 <= ds_max_chain_length s < 2 ^ 31
  /\ 1 <= (if ds_good_match s <=? ds_prev_length s then Z.shiftr (ds_max_chain_length s) 2 else ds_max_chain_length s)
  /\ 1 <= cur < 2 ^ 32 /\ Forall (fun c => 0 <= c < ds_strstart s) (lm_visited s cur)
  /\ 0 <= snd (longest_match s cur) <= 258.

Definition dist_ok (s : deflate_state) : Prop :=
  ds_match_length s <= ds_lookahead s /\ tdist_D s < 32768
  /\ ds_strstart s + ds_match_length s + 2 <= 2 * ds_w_size s.

Definition flush_ok (s : deflate_state) (last : Z) : Prop :=
  let PBL := ds_lit_bufsize s * 4 in
  let buf := if Z.leb 0 (ds_block_start s) then Some (wrap32 (ds_block_start s)) else None in
  let len := wrap64 (ds_strstart s - ds_block_start s) in
  fb_safe s buf len last /\ BINV PBL s /\ 0 <= ds_strstart s - ds_block_start s < 2 ^ 32
  /\ - 2 ^ 63 <= ds_block_start s /\ 0 <= ds_strstart s <= 2 * ds_w_size s /\ 0 <= ds_lookahead s <= 2 * ds_w_size s
  /\ (forall j, 0 <= j < 2 * ds_w_size s -> 0 <= arr_get (ds_window s) j < 256)
  /\ let s8 := tr_flush_block s buf len last in
     let s9 := set_block_start s8 (ds_strstart s8) in
     BINV PBL s9 /\ ds_pending (tr_flush_bits s9) <= PBL
     /\ let s10 := tr_flush_bits s9 in
        0 <= ds_pending s10 < 2 ^ 31 /\ 0 <= ds_pending_out s10 /\ ds_pending_out s10 + fp_len s10 <= PBL
        /\ 0 <= cs_total_out (ds_strm s10) < 2 ^ 64.

Definition tally_ok (ws : Z) (s3 : deflate_state) : Prop :=
  trip_inv s3 /\ 1 <= ds_lookahead s3 <= 2 * ws /\ (MIN_MATCH <= ds_match_length s3 -> dist_ok s3)
  /\ 0 <= ds_lookahead (fst (st_tally s3)) <= 2 * ws
  /\ (snd (st_tally s3) = true -> flush_ok (fst (st_tally s3)) 0).

Definition hash_ok (ws : Z) (s1 : deflate_state) : Prop :=
  trip_inv s1 /\ 1 <= ds_lookahead s1 <= 2 * ws
  /\ (lm_cond (fst (st_hash s1)) (snd (st_hash s1)) = true -> lm_ok (fst (st_hash s1)) (snd (st_hash s1)))
  /\ tally_ok ws (st_match (fst (st_hash s1)) (snd (st_hash s1))).

Definition trip_ok (ws hs : Z) (s : deflate_state) (flush : Z) : Prop :=
  0 <= ds_lookahead s <= 2 * ws /\ (ds_lookahead s < MIN_LOOKAHEAD -> fw_wf ws hs s)
  /\ 0 <= ds_lookahead (fst (st_fill s flush)) <= 2 * ws
  /\ (snd (st_fill s flush) = None -> hash_ok ws (fst (st_fill s flush))).

Fixpoint loop_ok (ws hs : Z) (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
  match fuel with
  | O => False
  | S f => trip_ok ws hs s flush
           /\ match snd (st_body s flush) with
              | LCont => loop_ok ws hs f (fst (st_body s flush)) flush
              | _ => True
              end
  end.

Lemma loop_ok_S : forall ws hs f s flush,
  loop_ok ws hs (S f) s flush
  = (trip_ok ws hs s flush /\ match snd (st_body s flush) with LCont => loop_ok ws hs f (fst (st_body s flush)) flush | _ => True end).
Proof. reflexivity. Qed.

Definition tail_st (s : deflate_state) : deflate_state :=
  set_insert s (if Z.ltb (ds_strstart s) (MIN_MATCH - 1) then ds_strstart s else MIN_MATCH - 1).

Definition tail_ok (ws : Z) (s : deflate_state) (flush : Z) : Prop :=
  0 <= ds_strstart s <= 2 * ws /\ 0 <= ds_sym_next s < 2 ^ 31
  /\ (flush = Z_FINISH -> flush_ok (tail_st s) 1)
  /\ (flush <> Z_FINISH -> ds_sym_next s <> 0 -> flush_ok (tail_st s) 0).

Definition fast_safe (ds : deflate_state) (flush : Z) : Prop :=
  DWF ds /\ loop_ok (ds_w_size ds) (ds_hash_size ds) (lz_fuel ds) ds flush
  /\ match snd (deflate_fast_loop (lz_fuel ds) ds flush) with
     | Some _ => True
     | None => tail_ok (ds_w_size ds) (fst (deflate_fast_loop (lz_fuel ds) ds flush)) flush
     end.

Definition st_rest (s1 : deflate_state) : deflate_state * loop_out :=
  st_bflush (fst (st_tally (st_match (fst (st_hash s1)) (snd (st_hash s1)))))
            (snd (st_tally (st_match (fst (st_hash s1)) (snd (st_hash s1))))).

Lemma st_body_eq2 : forall s flush,
  st_body s flush = match snd (st_fill s flush) with
                    | Some o => (fst (st_fill s flush), o)
                    | None => st_rest (fst (st_fill s flush))
                    end.
Proof.
  intros s flush. unfold st_body, st_rest. destruct (st_fill s flush) as [s1 e]. cbn [fst snd].
  destruct e as [o|]; [reflexivity|]. destruct (st_hash s1) as [s2 hh]. cbn [fst snd].
  destruct (st_tally (st_match s2 hh)) as [s7 b]. reflexivity.
Qed.

Lemma MIN_LOOKAHEAD_eq : MIN_LOOKAHEAD = 262.
Proof. reflexivity. Qed.

Definition fill_out (s1 : deflate_state) (flush : Z) : option loop_out :=
  if Z.ltb (ds_lookahead s1) 262 && Z.eqb flush 0 then Some (LRet need_more)
  else if Z.eqb (ds_lookahead s1) 0 then Some LBreak else None.

Definition hash_hh (s1 : deflate_state) : Z :=
  arr_get (ds_head s1) (update_hash s1 (ds_ins_h s1) (arr_get (ds_window s1) (ds_strstart s1 + 2))).

Lemma st_hash_hi : forall s1, 3 <= ds_lookahead s1 -> st_hash s1 = (ins_str s1 (ds_strstart s1), hash_hh s1).
Proof.
  intros s1 H. unfold st_hash, MIN_MATCH, hash_hh. destruct (Z.leb_spec 3 (ds_lookahead s1)); [| lia].
  rewrite ins_str_eq. reflexivity.
Qed.

Lemma st_hash_lo : forall s1, ds_lookahead s1 < 3 -> st_hash s1 = (s1, NIL).
Proof. intros s1 H. unfold st_hash, MIN_MATCH. destruct (Z.leb_spec 3 (ds_lookahead s1)); [lia | reflexivity]. Qed.

Lemma st_match_nil : forall s, st_match s NIL = s.
Proof. intros s. unfold st_match, lm_cond. cbn [NIL Z.eqb negb andb]. reflexivity. Qed.

Lemma st_match_false : forall s hh, lm_cond s hh = false -> st_match s hh = s.
Proof. intros s hh H. unfold st_match. rewrite H. reflexivity. Qed.

Lemma st_match_true : forall s hh, lm_cond s hh = true ->
  st_match s hh = set_match_length (fst (longest_match s hh)) (snd (longest_match s hh)).
Proof. intros s hh H. unfold st_match. rewrite H. destruct (longest_match s hh); reflexivity. Qed.

Lemma lm_cond_eq : forall s hh,
  lm_cond s hh = (negb (hh =? 0) && (wrap32 (ds_strstart s - hh) <=? ds_w_size s - 262))%bool.
Proof. intros s hh. unfold lm_cond, NIL. rewrite MIN_LOOKAHEAD_eq. reflexivity. Qed.

Lemma st_rest_hi : forall s1, 3 <= ds_lookahead s1 ->
  st_rest s1 = st_bflush (fst (st_tally (st_match (ins_str s1 (ds_strstart s1)) (hash_hh s1))))
                         (snd (st_tally (st_match (ins_str s1 (ds_strstart s1)) (hash_hh s1)))).
Proof. intros s1 H. unfold st_rest. rewrite (st_hash_hi s1 H). reflexivity. Qed.

Lemma st_rest_lo : forall s1, ds_lookahead s1 < 3 ->
  st_rest s1 = st_bflush (fst (st_tally s1)) (snd (st_tally s1)).
Proof. intros s1 H. unfold st_rest. rewrite (st_hash_lo s1 H). cbn [fst snd]. rewrite st_match_nil. reflexivity. Qed.

Lemma hash_ok_hi : forall ws s1, hash_ok ws s1 -> 3 <= ds_lookahead s1 ->
  trip_inv s1 /\ 1 <= ds_lookahead s1 <= 2 * ws
  /\ (lm_cond (ins_str s1 (ds_strstart s1)) (hash_hh s1) = true -> lm_ok (ins_str s1 (ds_strstart s1)) (hash_hh s1))
  /\ tally_ok ws (st_match (ins_str s1 (ds_strstart s1)) (hash_hh s1)).
Proof. intros ws s1 H Hl. unfold hash_ok in H. rewrite (st_hash_hi s1 Hl) in H. exact H. Qed.

Lemma hash_ok_lo : forall ws s1, hash_ok ws s1 -> ds_lookahead s1 < 3 ->
  trip_inv s1 /\ 1 <= ds_lookahead s1 <= 2 * ws /\ tally_ok ws s1.
Proof.
  intros ws s1 (A & B & _ & D) Hl. rewrite (st_hash_lo s1 Hl) in D. cbn [fst snd] in D. rewrite st_match_nil in D.
  exact (conj A (conj B D)).
Qed.

Lemma st_bflush_false : forall s, st_bflush s false = (s, LCont).
Proof. reflexivity. Qed.

Lemma st_bflush_true : forall s,
  st_bflush s true = (fst (flush_block s 0), match snd (flush_block s 0) with Some bs => LRet bs | None => LCont end).
Proof. intros s. unfold st_bflush. destruct (flush_block s 0) as [s' [bs|]]; reflexivity. Qed.

Lemma loop_step : forall f s flush,
  deflate_fast_loop (S f) s flush
  = match snd (st_body s flush) with
    | LCont => deflate_fast_loop f (fst (st_body s flush)) flush
    | LBreak => (fst (st_body s flush), None)
    | LRet bs => (fst (st_body s flush), Some bs)
    end.
Proof.
  intros f s flush. cbn [deflate_fast_loop]. rewrite deflate_fast_body_eq.
  destruct (st_body s flush) as [s' o]. reflexivity.
Qed.

Lemma deflate_fast_eq : forall s flush,
  deflate_fast s flush
  = match snd (deflate_fast_loop (lz_fuel s) s flush) with
    | Some bs => (fst (deflate_fast_loop (lz_fuel s) s flush), bs)
    | None => deflate_tail (tail_st (fst (deflate_fast_loop (lz_fuel s) s flush))) flush
    end.
Proof.
  intros s flush. unfold deflate_fast, tail_st. destruct (deflate_fast_loop _ _ _) as [s' [bs|]]; reflexivity.
Qed.

