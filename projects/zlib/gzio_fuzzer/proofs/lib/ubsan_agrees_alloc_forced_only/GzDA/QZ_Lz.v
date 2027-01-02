(* SPDX-License-Identifier: MIT *)
(** * GzDA.QZ_Lz: deflate_fast and deflate_slow keep [QZ] (K3's fast and slow arms)

    [fast_QZ : QZ_ARM 3 deflate_fast], [slow_QZ : QZ_ARM 4 deflate_slow].  The mode and last_flush do not move
    ([GzDA.AI_Lv], [AI_Sg], [AI_Lf]), so only qz_pq (and in slow mode qz_sl) need work.  PQ is a loop invariant:
    fill_window keeps strstart - block_start and sym_next, a tally moves strstart on by at least one past
    block_start, and a block flush clears sym_next.  In slow mode an empty lookahead leaves prev_length below
    MIN_MATCH: a match leaves it 0, and a literal or a deferred match with prev_length >= MIN_MATCH has a longer new
    match, which the kit's DX ([dx_slow]) bounds by the lookahead plus one. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  DeflateSafe FillWinModel FlushBlockModel RefDeflateRel RefDeflFastM RefDeflFast6 RefDeflSlow2 RefDeflSlow3
  RefDeflSlow6 RefDeflSafeF RefDeflSafeI1 RefDeflSafeI2 RefDeflSafeI4 RefDeflSafeI6 RefDeflSafeL1 RefDeflSafeL2
  RefDeflSafeL5 RefDeflSafeLF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzDA Require Import Br_qzd QZ_Arm AI_Gen AI_Lf AI_Lv AI_Sg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_QZ_Lz () := KReplay.lz_vm "#%,NI99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00K!sD+4Init5Logic3and01I!sA72eq00C!u/x;ds_strstartI!te<!tKz>ds_block_!tN$C56Stdlib6ZArith6BinInt1Z3add!uu~ym_nextK!wz?2!sD=8positive03!sKG1K!xQ;!s@39Datatypes4list01I4!v?&9micromega:ZM!s1';!vT%!v:$!z@/!sr80K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!y#?!uq$1!vX<8B!uJ&C!yI@CZ!sT$Checker_sou!w5?bool!#4k3!sF31!t@A=!t@0C!y}<4find!}H@1!~py@set_dyn_dtree_fc!t5~dyn_l!t5~te<set!#57'!t1y?set_pending_buf!t4l6ZIface7arr_set!#9y|!u3w!t34lit_bufsize!v@s5wrap8!s|s6wrap16!#=';6shiftr!#;9F2!vuy7!|I&K!t+~id!#3om!{8/g!{8{=length_code_a!t2y8LITERALS!t,y4Freq!xD~_id!zR{6d!w?$!#FI<subC!#<0:3fst!#<M<prod!#;<z;set_!#:$&!u2<eqb!tMy:!#HU%en!#I^l5Trees=tr_tally_dis!}$m?FlushBlockModel:k_bi_flushI!x/A!#Maj4GzDA5QZ_Lz2FZ!s{u8keeps_!t%l!wW'8!vF'!y}=lt!y}z<cs_avail_ou!#6|y7!#SV$m!#<|w32!}5}!#A;%!#3e}!t0~te8set!w?q!t,0!#Fc/!yS|!#Ec-!t3}cset!{m~!{m$!t3%tota!|z~7cs_emit!|zs9arr_slice!}|x64!#54|!w8~tateBds_match!yV%able!|~z!t7+!#FL$!|~~rev!t3~te<ds_lookahea!#@lvflush_bits!t'l9!u6&Lz=!t+%!#4C%!#@i;3nat00!#FV;7nat_ind!#PZ<of_na!zsm:!u7&BlkC!#k`'low_inse!#h7=2leK!uZ@!#]t6;ZifyClasses7rew_iff!sMB5mkrelC!#g/68iff_refl!siEapp!#gXA!#bi6!#gX:2!#brC5Psatz06!sOK4!#d7=3Pol!#cf-!#`o53!t6K2!wzA!u{O1!#iQE8!t=<6option!viF3Op203!#G%=e!#G%z!#A^%!#q#$!yT<negb!#B$~!#6su!#4c,!~D%_string!w'<8eqb_spec!#5,;7reflect!#uVz8set_!#8eo!t,5prev!t,y9set_ins_!x2w;update_has!#=-y8ds!u4r!v<1ds_window!t-zMIN_MATCH!t-y7!#AR%!|M<4land!vZ~_mask!uR}!},$!uR24Znat5Nat2Z8inj_succ!sJ>9is_nonneg!#x@D4!#>'73notK!#uZ;1t!#;J7!sD,1!#w2A!#V,j!#[],<sb!#_6%l!#N7m!#FL$<!#`:'litI!#D:u8loop_ou!#7w{=set!#Icu!#5m+@!#Id%lock!sC$K!vE~t03K!#8$u!$1h'te01!u6~ut01!}+87f_equa!#HN86eq_i!#5/k!|H-9fbo_fac!#Nfm<RefDeflSlow67st_s!}Ko=!t+'afeL53STII!v3n6Br_qzd2QZ!}C|ds_last!#h=%!v5wI12DC!#5\lZProg3blkI!#K$B0!uEy22KV!vGz5dmode!#>n|status!t-y<FINISH_STATE!w@z5OUTLEI!#6n~te!yNn!#6n,<!#YY-!#z{<snd!#9E~at!$,?n!~D3DI!t$zSV00!t&tateRel3dwf!t'v!v1'X!#44u!u/%7df_look!x<z6sv_ain!#32x;!#yZ'in!#bF=!$Ks=pow!sC<>pow_po!#K>&!$N074True00!sj<:pow!sf&!#?ptafeF7lz_meas!#B>75proj!$-Dj!#?0-5qz_sl!t#o!#C>$3SLJC:!s|s4Slow;slow_q_loop!#7?v7lz_fuel!xUy<!t+&!xZ%!x?ypq!t#v2PQ!w4wA!#n$/!xBn!u2%AI_Gen<nm!t-,!#hWC!#Ln88!#LQ$_r!y-ulow69break1_st!#?S~_tai!{?uFast67tail_s!$]f85False!$_j9!#6y$!w<99!s_$_!$W74!$Z_%or!s{:2or!$?TzCset!#}g~!#}g0!$Qe/!#TG7and_ind!#TG8or_!$U&/!vA2!$@hy:!#i\%ert!#9Rt8pq!{-$!#`7u7pl!|1o!t$/bd!}3ySlow6?!#6D/eq!xDy8ds_lev!#;an!#D3/!$=\$ategy!t0l!$2b%>Z_HUFFMAN_ONLY!t,s5Z_RLE!yLpAI_Sg7sg!#P-$!t$rLv7lv!t$o!#^72<!zG$bf_spec!t2xI6:FB_CALL_ok!#Nmx25C0OK'!#_Qn!#>1/!vB$safe!v?y46BFPOST!{Ss8Z_!#Zy$!#W?~ate!#jg~!#jg$4!w?y17dx!|kq!#5~/>!$=='!$,f$!t3x!#yD$!$dgo!#h60MIN_LOOKAHEADK!#56m!#jB,!#@lz!wG'es!#6=x15CHAIN!%$^<!$fd+!$wn+!#WX%:!s,%_dec;Z_lt_le_d!$0}36Specif7sum!$sg&!$7%C3C!wlu3PRI!#:{sf7lf!}6$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** ** A block flush clears sym_next *)

Lemma sn_tr_flush_block : forall s buf len last, ds_sym_next (tr_flush_block s buf len last) = 0.
Proof.
  intros s buf len last. unfold tr_flush_block.
  remember (if cs_data_type (ds_strm s) =? Z_UNKNOWN then set_strm s (cset_data_type (ds_strm s) (detect_data_type s)) else s)
    as s0 eqn:E0.
  cbv zeta.
  destruct (build_bl_tree (build_tree (build_tree s0 TL) TD)) as [s5 mb] eqn:E5.
  destruct (0 <? ds_level s); cbn [andb]; cbv beta iota;
    match goal with |- context [init_block ?x] => generalize x end; intros X;
    (destruct (negb (last =? 0)); [rewrite (k_bi_windup ds_sym_next true false keeps_sym_next eq_refl) |]; reflexivity).
Qed.

Lemma sn_flush_pending : forall s, ds_sym_next (flush_pending s) = ds_sym_next s.
Proof.
  intros s. unfold flush_pending. cbv zeta. unfold tr_flush_bits.
  pose proof (k_bi_flush ds_sym_next true false keeps_sym_next eq_refl s) as K.
  set (b := bi_flush s) in *. clearbody b.
  destruct (_ =? 0); [exact K|]. dsred. destruct (_ =? 0); dsred; exact K.
Qed.

Lemma sn_flush_block_only : forall s last, ds_sym_next (flush_block_only s last) = 0.
Proof.
  intros s last. rewrite flush_block_only_eq', sn_flush_pending.
  match goal with |- context [tr_flush_block ?a ?b ?c ?d] => pose proof (sn_tr_flush_block a b c d) as E; generalize dependent (tr_flush_block a b c d) end.
  intros X E. dsred. exact E.
Qed.

(** ** strstart, block_start and sym_next across the loop steps (on any state) *)

Definition PQF (s : deflate_state) : Prop := ds_sym_next s = 0 \/ 1 <= ds_strstart s - ds_block_start s.

Lemma sb_insert_string : forall s x,
  ds_strstart (fst (insert_string s x)) = ds_strstart s /\ ds_block_start (fst (insert_string s x)) = ds_block_start s
  /\ ds_sym_next (fst (insert_string s x)) = ds_sym_next s.
Proof. intros s x. unfold insert_string. cbn [fst]. dsred. repeat split; reflexivity. Qed.

Lemma sb_longest_match : forall s c,
  ds_strstart (fst (longest_match s c)) = ds_strstart s /\ ds_block_start (fst (longest_match s c)) = ds_block_start s
  /\ ds_sym_next (fst (longest_match s c)) = ds_sym_next s.
Proof. intros s c. destruct (longest_match_ms s c) as [ms E]. rewrite E. dsred. repeat split; reflexivity. Qed.

Lemma sb_tally_lit : forall s c,
  ds_strstart (fst (tr_tally_lit s c)) = ds_strstart s /\ ds_block_start (fst (tr_tally_lit s c)) = ds_block_start s
  /\ ds_sym_next (fst (tr_tally_lit s c)) = ds_sym_next s + 3.
Proof. intros s c. unfold tr_tally_lit, set_Freq, sym_buf_set. cbn [fst set_tree_fc]. dsred. repeat split; lia. Qed.

Lemma sb_tally_dist : forall s d l,
  ds_strstart (fst (tr_tally_dist s d l)) = ds_strstart s /\ ds_block_start (fst (tr_tally_dist s d l)) = ds_block_start s
  /\ ds_sym_next (fst (tr_tally_dist s d l)) = ds_sym_next s + 3.
Proof. ltac2:(KReplay.run1z (kr_t_QZ_Lz ()) [] "##:Ep%1p'2g0000S10g001VS11Q11g0024S12g002OS13!s9&iS14f2O1Q!s,%O3g004KS15Q!sI'4fS16!sI%!s,$O3S17!sD+6KS18Q!s%$g006hS19f2O1g008JS1:g008hS1;O1O2Q1:Q!s058Q!sX%Q!sS$9M!s?%1S1<O2S1=O3S1>O2g00:2S1?Q1!tx+2Q12Q17Q1>Q!s>&6!s>'1g00:Lg00:lS1@!t\$;XQ!s0&<8Q11f1!sz$<VQ11!s<$=4g00=XS1A!s8'>Cg00>bS1BQ1Bg00?BS1Cg00?b!t/%@MS1D!tF$!s+,g00A0!s4$;O2S1Eg00ASS1F!s9$!uj'S1GO3Q!s'+g00B6!sk'EQ!sS&<O2O3O4g00B]O7g00C=Q!tj&Q1C!u3$C_f0f2Q1?g00DQS1Hg00E1S1IO2!we$!s6$Qf0f2O2Q1IO3dg00F=!tu%F\f1O3O4i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123!tx$!s+%!xr&f0!xT9!x^-f0!uT&pB1123f0Q19f3O1O1i247__arith!t<$4O4O4Q!zI'Q14g00G:g00Hag00JHS1Jg00KkS1KQ1JQ!s+'f2g00MQS1L!ua%NiS1M!yy%8g00PNS1N!s5%!z7$!vj$R3S1Og00SIS1Pf1O1O1O4O2S1Q!z`%Q1QO!x1-O2S1RQ!t/$Q1MQ1R!t'$Q1N!s1&9!s-$O2Q!s{$T`Q!s{%!{J%U@S1SQ!s%&!{S$!s$$2!tA'T!tA'T!tA3U!tA-U!tA,U!tA&U!tA&Q1Of0!u9,V!sv'V!sv3WQ!vB'UeS1XQ1Wg00WCS1Y!}P&8g00Xc!sI%Z;!s~'3g00[_!xE/S1ZQ1P!sV%]>S1[Q1WQ1YQ1ZO3!tA-1O4S1\O2S1]!u@'XQ1]g00^YS1^!wP$`9Q1Pg00aV!vS,!sf,1S1_!t8%Q1[Q1]Q1^Q1_!t33O2S1`!#5&,!yZ-6Q!s@%!#4y%!s='9!s=&=O3O2O2e!z42b3S1aQ10!|c%bP!s1+c0S1bQ1b!uf'\O3S1c!td$!uV+cQ1^O2Q!u/0c!u/:3S1dg00dR!ta$dO1g00do!s0$O2!sF%e!uO<e!uO9e!uO;Q!uJ-fPf2f1f0O3O3S1f!t2<f!t29f!t2/i251lpB0125i261d!s1$6i271s!s1$7o").
Qed.

Lemma sb_fast_insert : forall n s,
  ds_strstart s <= ds_strstart (deflate_fast_insert n s) /\ ds_block_start (deflate_fast_insert n s) = ds_block_start s
  /\ ds_sym_next (deflate_fast_insert n s) = ds_sym_next s.
Proof.
  induction n as [|n IH]; intros s; [cbn [deflate_fast_insert]; repeat split; lia|]. cbn [deflate_fast_insert].
  match goal with |- context [insert_string ?a ?b] => pose proof (sb_insert_string a b) as (E1 & E2 & E3); destruct (insert_string a b) as [s1 x] end.
  cbn [fst] in E1, E2, E3. dsred. dsred in E1. dsred in E2. dsred in E3.
  destruct (negb _).
  - destruct (IH (set_match_length s1 (ds_match_length s1 - 1))) as (F1 & F2 & F3). dsred in F1. dsred in F2. dsred in F3.
    split; [lia|]. split; [rewrite F2; exact E2 | rewrite F3; exact E3].
  - dsred. split; [lia|]. split; [exact E2 | exact E3].
Qed.

Lemma sb_st_hash : forall s,
  ds_strstart (fst (st_hash s)) = ds_strstart s /\ ds_block_start (fst (st_hash s)) = ds_block_start s
  /\ ds_sym_next (fst (st_hash s)) = ds_sym_next s.
Proof. intros s. unfold st_hash. destruct (_ <=? _); [apply sb_insert_string | repeat split; reflexivity]. Qed.

Lemma sb_st_match : forall s hh,
  ds_strstart (st_match s hh) = ds_strstart s /\ ds_block_start (st_match s hh) = ds_block_start s
  /\ ds_sym_next (st_match s hh) = ds_sym_next s.
Proof.
  intros s hh. unfold st_match. destruct (lm_cond s hh); [| repeat split; reflexivity].
  pose proof (sb_longest_match s hh) as E. destruct (longest_match s hh) as [s' ml]. cbn [fst] in E. dsred. exact E.
Qed.

Lemma sb_st_tally : forall s,
  ds_strstart s + 1 <= ds_strstart (fst (st_tally s)) /\ ds_block_start (fst (st_tally s)) = ds_block_start s
  /\ ds_sym_next (fst (st_tally s)) = ds_sym_next s + 3.
Proof.
  intros s. unfold st_tally, st_dist, st_lit. destruct (Z.leb_spec MIN_MATCH (ds_match_length s)) as [Big|Small].
  - match goal with |- context [tr_tally_dist ?a ?b ?c] =>
      pose proof (sb_tally_dist a b c) as (E1 & E2 & E3); destruct (tr_tally_dist a b c) as [s1 b1] eqn:Et end.
    cbn [fst] in E1, E2, E3 |- *.
    assert (Em : ds_match_length s1 = ds_match_length s).
    { apply (f_equal fst) in Et. cbn [fst] in Et. rewrite <- Et. unfold tr_tally_dist, set_Freq, sym_buf_set. cbn [fst set_tree_fc].
      dsred. reflexivity. }
    destruct (ins_cond _); unfold st_ins, st_noins; dsred.
    + match goal with |- context [deflate_fast_insert ?n ?x] => pose proof (sb_fast_insert n x) as (F1 & F2 & F3) end.
      dsred in F1. dsred in F2. dsred in F3. split; [lia|]. split; [rewrite F2; exact E2 | rewrite F3; exact E3].
    + split; [unfold MIN_MATCH in Big; lia|]. split; [exact E2 | exact E3].
  - match goal with |- context [tr_tally_lit ?a ?b] =>
      pose proof (sb_tally_lit a b) as (E1 & E2 & E3); destruct (tr_tally_lit a b) as [s1 b1] end.
    cbn [fst] in E1, E2, E3 |- *. dsred. split; [lia|]. split; [exact E2 | exact E3].
Qed.

Lemma pq_st_bflush : forall s b, (b = false -> PQF s) -> PQF (fst (st_bflush s b)).
Proof.
  intros s b H. unfold st_bflush. destruct b; [| exact (H eq_refl)].
  rewrite flush_block_eq'. left.
  match goal with |- context [flush_block_only ?a ?b] => pose proof (sn_flush_block_only a b) as E; generalize dependent (flush_block_only a b) end.
  intros X E. destruct (cs_avail_out (ds_strm X) =? 0); cbn [fst]; exact E.
Qed.

Lemma pq_tail : forall s flush, PQF s -> PQF (fst (deflate_tail s flush)).
Proof.
  intros s flush H. unfold deflate_tail. destruct (flush =? Z_FINISH).
  - rewrite flush_block_eq'. left.
    match goal with |- context [flush_block_only ?a ?b] => pose proof (sn_flush_block_only a b) as E; generalize dependent (flush_block_only a b) end.
    intros X E. destruct (cs_avail_out (ds_strm X) =? 0); cbn [fst]; exact E.
  - destruct (negb _); [| exact H].
    rewrite flush_block_eq'. left.
    match goal with |- context [flush_block_only ?a ?b] => pose proof (sn_flush_block_only a b) as E; generalize dependent (flush_block_only a b) end.
    intros X E. destruct (cs_avail_out (ds_strm X) =? 0); cbn [fst]; exact E.
Qed.

Lemma bd_tail : forall s flush, snd (deflate_tail s flush) = block_done -> ds_sym_next (fst (deflate_tail s flush)) = 0.
Proof.
  intros s flush. unfold deflate_tail. destruct (flush =? Z_FINISH).
  - rewrite flush_block_eq'. destruct (_ =? 0); cbn [fst snd negb Z.eqb]; intros H; discriminate H.
  - destruct (negb (ds_sym_next s =? 0)) eqn:En.
    + rewrite flush_block_eq'.
      match goal with |- context [flush_block_only ?a ?b] => pose proof (sn_flush_block_only a b) as E; generalize dependent (flush_block_only a b) end.
      intros X E. destruct (cs_avail_out (ds_strm X) =? 0); cbn [fst snd negb Z.eqb]; intros H; [discriminate H | exact E].
    + cbn [fst snd]. intros _. apply negb_false_iff, Z.eqb_eq in En. exact En.
Qed.

(** ** deflate_fast *)

Section Fast.
  Variables (c0 : cstrm) (s0 : deflate_state) (flush : Z).
  Hypothesis HC0 : C0OK' c0.
  Hypothesis Hfl : 0 <= flush <= 5.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.

  (** the fill step keeps strstart - block_start, sym_next, match_available and prev_length, and does not lower
      the lookahead *)
  Lemma fill_sb : forall s, DC c0 s -> dmode s <> 0 -> ds_status s <> FINISH_STATE ->
    ds_strstart (fst (st_fill s flush)) - ds_block_start (fst (st_fill s flush)) = ds_strstart s - ds_block_start s
    /\ ds_sym_next (fst (st_fill s flush)) = ds_sym_next s
    /\ ds_match_available (fst (st_fill s flush)) = ds_match_available s
    /\ ds_prev_length (fst (st_fill s flush)) = ds_prev_length s
    /\ ds_lookahead s <= ds_lookahead (fst (st_fill s flush)).
  Proof.
    intros s HDC Hm Hst. unfold st_fill.
    destruct (Z.ltb_spec (ds_lookahead s) MIN_LOOKAHEAD) as [Hlt|Hge]; [| cbn [fst]; repeat split; lia].
    pose proof (DC_fill_window c0 s HC0w HDC Hm Hst Hlt) as FW. cbv zeta in FW |- *.
    destruct FW as (_ & _ & _ & R & Eext & HL & _).
    pose proof (fw_rest_fields _ _ R) as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ema & Epl)
                                          & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Esn & _) & _).
    set (X := fill_window s) in *. clearbody X.
    destruct (_ && _); [| destruct (_ =? 0)]; cbn [fst]; repeat split; lia.
  Qed.

  Lemma fast_pq_step : forall s, FTI c0 s0 s -> PQF s -> PQF (fst (st_body s flush)).
  Proof.
    intros s HF HP.
    pose proof (fill_stage c0 s0 flush HC0 s HF) as FS. cbv zeta in FS. destruct FS as (HF1 & _).
    pose proof HF as (HDC & _ & _ & Hm & Hst & _).
    pose proof (fill_sb s HDC ltac:(rewrite Hm; lia) Hst) as (D1 & S1 & _).
    assert (HP1 : PQF (fst (st_fill s flush))) by (unfold PQF in *; lia).
    pose proof (FTI_facts c0 s0 _ HF1) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hext1).
    rewrite st_body_eq2. destruct (snd (st_fill s flush)) as [o|]; cbn [fst]; [exact HP1|].
    unfold st_rest. set (s1 := fst (st_fill s flush)) in *. clearbody s1.
    pose proof (sb_st_hash s1) as (H1 & H2 & H3).
    pose proof (sb_st_match (fst (st_hash s1)) (snd (st_hash s1))) as (M1 & M2 & M3).
    pose proof (sb_st_tally (st_match (fst (st_hash s1)) (snd (st_hash s1)))) as (T1 & T2 & T3).
    apply pq_st_bflush. intros _. right. lia.
  Qed.

  Lemma fast_pq_loop : forall fuel s, FTI c0 s0 s -> lz_meas s < Z.of_nat fuel -> PQF s ->
    PQF (fst (deflate_fast_loop fuel s flush)).
  Proof.
    induction fuel as [|f IH]; intros s HI Hmz HP; [exact HP|].
    rewrite loop_step. pose proof (fast_step c0 s0 flush HC0 FB_CALL_ok s HI) as [_ HC].
    pose proof (fast_pq_step s HI HP) as HP'.
    destruct (snd (st_body s flush)); cbn [fst]; [destruct HC as [HI' Hm']; exact (IH _ HI' ltac:(lia) HP') | exact HP' | exact HP'].
  Qed.

  Theorem fast_QZ_at : FTI c0 s0 s0 -> QZ s0 -> ds_last_flush s0 <> -2 ->
    QZ (fst (deflate_fast s0 flush)) /\ (snd (deflate_fast s0 flush) = block_done -> ds_sym_next (fst (deflate_fast s0 flush)) = 0).
  Proof.
    intros HF HQ Hlf. pose proof HF as (HDC & _ & Hp & Hm & Hst & _). pose proof HDC as [[D X] V].
    assert (Hmz : 0 <= lz_meas s0) by (unfold lz_meas; pose proof (df_look _ D); pose proof (sv_ain _ _ V); lia).
    assert (HP0 : PQF s0) by (destruct (qz_pq _ HQ) as [[_ E]|E]; [left; exact E | right; exact E]).
    pose proof (fast_pq_loop (lz_fuel s0) s0 HF (lz_fuel_meas s0 Hmz) HP0) as LP.
    pose proof (nm_fast_loop (lz_fuel s0) s0 flush) as NM.
    assert (Hfin : PQF (fst (deflate_fast s0 flush)) /\ (snd (deflate_fast s0 flush) = block_done -> ds_sym_next (fst (deflate_fast s0 flush)) = 0)).
    { rewrite deflate_fast_eq. destruct (deflate_fast_loop (lz_fuel s0) s0 flush) as [L [bs|]]; cbn [fst snd] in LP, NM |- *.
      - split; [exact LP|]. rewrite (NM bs eq_refl). intros H; discriminate H.
      - split; [apply pq_tail; unfold tail_st, PQF in *; dsred; exact LP | apply bd_tail]. }
    destruct Hfin as [HPf Hbd]. split; [| exact Hbd].
    assert (Ed : dmode (fst (deflate_fast s0 flush)) = 3) by (unfold dmode in *; rewrite lv_fast, sg_fast; exact Hm).
    destruct (fast_bf_spec FB_CALL_ok c0 s0 flush (conj HC0 (conj HDC (conj Hp (conj Hst Hfl)))) Hm) as [_ POST].
    unfold BFPOST in POST. cbv zeta in POST. destruct POST as (DCr & _). pose proof DCr as [[Dr Xr] Vr].
    pose proof (dx_notslow _ Xr ltac:(rewrite Ed; lia)) as Hma.
    constructor.
    - intros E. rewrite Ed in E. discriminate E.
    - intros [E|E]; rewrite Ed in E; discriminate E.
    - intros E. rewrite Ed in E. discriminate E.
    - destruct HPf as [E|E]; [left; split; [exact Hma | exact E] | right; exact E].
    - intros E. exfalso. rewrite lf_fast in E. exact (Hlf E).
  Qed.
End Fast.

Theorem fast_QZ : QZ_ARM 3 deflate_fast.
Proof.
  intros c0 s flush (HC0 & HDC & Hp & Hst & Hfl) Hm HQ Hlf _ _ _.
  apply (fast_QZ_at c0 s flush HC0 Hfl); [| exact HQ | exact Hlf].
  split; [exact HDC|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact Hm|]. split; [exact Hst | apply OUTLE_refl].
Qed.

(** ** deflate_slow *)

(** what a block flush keeps (any state) *)
Definition FZ (s : deflate_state) : Z * Z * Z * Z * Z * Z :=
  (ds_strstart s, ds_block_start s, ds_match_available s, ds_match_length s, ds_prev_length s, ds_lookahead s).

Lemma keeps_FZ : keeps FZ true true.
Proof.
  constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end;
    match goal with ss : deflate_state |- _ => destruct ss; reflexivity end.
Qed.

Lemma FZ_flush_pending : forall s, FZ (flush_pending s) = FZ s.
Proof.
  ltac2:(KReplay.run1z (kr_t_QZ_Lz ()) [] "##F}p%1p%2p'2g0000S10g00gmg00iQS11Q!s%-g001VS12Q12O2S13!s-&4!s-&5!s-&6!s-&7g00j1S18g00E1S19Q19g00kFg00:2g00DQS1:Q19O2f0O7g002OS1;Q17Q!sZ$laS1<f0O1O1Q18!s/$3Q1<f!s6$0g00dRS1=Q1:Q12g00n9S1>g00nVS1?g0109S1@!se%S1Ag011WS1Bg012nS1C!s?'DO2Q1AQ1Dn010!s#$2!u}%Eg00F\S1FO2S1G!t4$:Q!tl$g00bPS1HQ!u`$Q1HQ!uq$!s/$4!s/'3!s/'2!tl%2iS1I!si$0f0f2!s0%Q1=Q1Cg014OS1Jg0161S1Kg017PS1Lf2g006KS1Mg0196S1Nf2O1!uf%Q1>Q1?Q1@f2!u>%OQ1BQ1C!s5'PO2Q1OQ1P!uM3QO!wb$Rg01:[S1Sg01<@S1Tg01=eS1U!sy&g01?CS1V!u3%NiS1W!tK%!tR&QO4O2S1Xg01@]S1YQ!ts$B4S1ZQ1X!sH%2O1O2S1[g00aVS1\!u#$[!sB'!tU$]Q1\Q1CQ1]!s=+S1^O1Q1FO2Q1LQ1^!s1&^!u?-101!uM01S1_O1g004fS1`Q1_O1O4g01CWS1a!s5,E@S1b!s5,FfS1c!s5,HKS1d!s5&Q!xKOQ1If4O1Q1`f4!sc%a!s/'b!s/'c!s/'d!s/%S1eO3!xv%=!uy%!{<%!xI11!x:%f!xI&!s5&gO2Q1fQ1g!xI3hO2!vK&!zj,!u@S!z`'!wB$JQ1KQ1Lf3Q1MQ1Nf3!tq53!tb%i!tq&!s5&jO2Q1iQ1j!tq3kO2O2Q1SQ1TQ!z&%!sz$V!sz$W!s3%!t6&k!yx%lQ!ys$Q1ZQ1l!s>%!yn$Q!yf&!s:+2!s:&C!se'!yb$m!v0&m!yU1S1n!wx$Q1n!wy&!s0+b!s0+c!s0+d!s0+!y-R5!y-%5!y-'!s/&b!s/'c!s/'d!s/%!y'$3!x%[!wy+R!w%$[!vB'X!}&-!vB&2!|~-o!vB$S1p!v1&p!v1+p!v1+p!v1+p!v1+!s0&eO3e!u&]o!tC&o!tC+o!tC+o!tC+o!tC+o!tC,i201bn0112001!xF%i212b0pB2121!{g_!#7?$!{h,1!{h&!}[$h!{'41!{'/!s3$!sQ+!{'$q!{'-q!si'1O2S1r!wj'r!t$+O2S1s!#5n&s!s=+S1tO!#5n,t!s1&t!{?3u!vo&u!vo+u!vo+u!vo+u!vo+!s0&!{?R!|r$`!~N$!{?$!s/&b!s/'c!s/'d!s/%O3e!wp-001!wj18!w='Gf0!wH90!wH&0O1Q1E!wH40!wH/!s3$!sQ+!wH$v!wH-v!si'!wH$w!wH'w!t$+O2S1x!wH'x!s=+S1y!wH/y!s1&y!#:8>O1Q18f2O1O3e!ui$0i221K!s1$2!ut4=!#6]1g01InS1z!#@;&{O1S1|!#6j$Q!s='O1S1}O2Q1|Q1}!#6o2~!ts&!sR$!vx8!sB+MQ1N!s{+S20Q1~!w,2{!w%+!sN+Q!sN%4O2S21!w&,2!uo$~!w&&2!#7T&22!s='2O2S23!w&&23!s=+S24!w&-24!s1%24!w&E0O1O3S25eQ25e!vx+g01KK!#Dr1ei231spB0123o").
Qed.

Lemma fbo_facts : forall s last,
  ds_strstart (flush_block_only s last) = ds_strstart s /\ ds_block_start (flush_block_only s last) = ds_strstart s
  /\ ds_sym_next (flush_block_only s last) = 0 /\ ds_match_available (flush_block_only s last) = ds_match_available s
  /\ ds_match_length (flush_block_only s last) = ds_match_length s /\ ds_prev_length (flush_block_only s last) = ds_prev_length s
  /\ ds_lookahead (flush_block_only s last) = ds_lookahead s.
Proof.
  intros s last. pose proof (sn_flush_block_only s last) as Sn.
  rewrite flush_block_only_eq' in Sn |- *.
  match goal with |- context [tr_flush_block ?a ?b ?c ?d] =>
    pose proof (k_tr_flush_block FZ keeps_FZ a b c d) as KT; generalize dependent (tr_flush_block a b c d) end.
  intros T Sn KT.
  assert (KX : FZ (tfb_X0 s) = FZ s) by (unfold tfb_X0; destruct (_ && _); reflexivity).
  rewrite KX in KT.
  pose proof (FZ_flush_pending (set_block_start T (ds_strstart T))) as KF.
  generalize dependent (flush_pending (set_block_start T (ds_strstart T))). intros F Sn KF.
  unfold FZ in KF, KT. dsred in KF.
  injection KF as F1 F2 F3 F4 F5 F6. injection KT as T1 T2 T3 T4 T5 T6.
  split; [rewrite F1; exact T1|]. split; [rewrite F2; exact T1|]. split; [exact Sn|].
  split; [rewrite F3; exact T3|]. split; [rewrite F4; exact T4|]. split; [rewrite F5; exact T5 | rewrite F6; exact T6].
Qed.

Lemma sl_st_hash : forall s,
  ds_match_available (fst (st_hash s)) = ds_match_available s /\ ds_match_length (fst (st_hash s)) = ds_match_length s.
Proof. intros s. unfold st_hash. destruct (_ <=? _); [unfold insert_string; cbn [fst]; dsred|]; split; reflexivity. Qed.

Lemma sl_prev_st : forall s,
  ds_strstart (prev_st s) = ds_strstart s /\ ds_block_start (prev_st s) = ds_block_start s /\ ds_sym_next (prev_st s) = ds_sym_next s
  /\ ds_match_available (prev_st s) = ds_match_available s /\ ds_prev_length (prev_st s) = ds_match_length s.
Proof. intros s. unfold prev_st. dsred. repeat split; reflexivity. Qed.

Lemma sl_st_lm : forall s hh,
  ds_strstart (st_lm s hh) = ds_strstart s /\ ds_block_start (st_lm s hh) = ds_block_start s /\ ds_sym_next (st_lm s hh) = ds_sym_next s
  /\ ds_match_available (st_lm s hh) = ds_match_available s /\ ds_prev_length (st_lm s hh) = ds_prev_length s.
Proof.
  intros s hh. unfold st_lm. destruct (sl_lm_cond s hh); [| repeat split; reflexivity]. cbv zeta.
  destruct (longest_match_ms s hh) as [ms E]. rewrite E.
  destruct (sl_filter _); dsred; repeat split; reflexivity.
Qed.

Lemma sl_slow_insert : forall n s mi, ds_prev_length s = Z.of_nat n ->
  ds_prev_length (deflate_slow_insert n s mi) = 0 /\ ds_strstart s <= ds_strstart (deflate_slow_insert n s mi)
  /\ ds_block_start (deflate_slow_insert n s mi) = ds_block_start s /\ ds_sym_next (deflate_slow_insert n s mi) = ds_sym_next s
  /\ ds_match_available (deflate_slow_insert n s mi) = ds_match_available s.
Proof.
  ltac2:(KReplay.run1z (kr_t_QZ_Lz ()) [] "#%+Yp%1p%2p%3p%4p'2g01LlS10g01MKQ10g0000S11g001VS12g002OS13Q12g01FfS14f1O1g01MlS15f2O1O3g004KS16Q!sN$Q14g01NLS17f3f2f1O3S18O1g00F\S19O3Q16g01P4S1:g002iS1;f2O1Q1;Q18O1O2Q!sr'g004fS1<!s>$Q1<!t>%!sE/6hS1=!sE&=!sE'!t}&CWS1>!sB&>!sB%O2!s$%pB1000i202mipB1120i211s!s1$1S1?i221npB0122Q11!uL$!uR&f1O1Q15g01PPS1@!uv&24S1A!sJ,!uD$9O3S1B!t{$:Q!uY+!tV$2S1C!u<+!uN&!uU+S1D!sB-!uK$!uR+S1E!s?'!uH$!uO+S1FO2S1GO2S1HO2g01PoS1I!ta25Q!u$%Q1Bg01QVS1J!sE$!uU&O1Q12f0i231x!us$3!s>-!vr%R;!s9%f1f0O3O1i241y!sR$4!sX%S1K!t=+!s,$g00:2S1L!tV,O2!tX'!t=$!t8'9!yn$RYS1MQ10!tf'!sR%5!sP0!s1-0Q!t$&5f0O1O2!tS'NQ1@Q19!sD'9O2O<O<f0O4S1OQ1B!uD%S>g00:lS1Pg01S^g01TJ!s@%U!yZ&U\!s-%V=g008hS1QO1!v}$V[S1R!sB%WDS1S!vx%2O3Q!s=$Q1@O2O3g01WcO2g00:LS1TQ1P!ws%Ug00;XS1V!s8$g00<8S1W!vv$O2S1Xg00<VS1Y!wC$g01XOS1Zg00=XS1[!s;&0>CS1\g00>bS1]Q1]g00?BS1^g00=4S1_Q!sQ&Q1\Q!sG$Q!sB$?bS1`!|L%A0S1a!t|$QO2S1bg00B6S1cg00ASS1d!vZ'S1eO4g00B]S1fO7S1gg01Y3S1hQ1]O1Q1gO8g00C=!tA,^O2S1ig00C_f0f2Q1Lg00DQS1jg00E1S1kO!z4%!s6$Qf0f2O2Q1kO3dg00F=!tI%f1O3O4S1li254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1!x}$8S1m!{J+f0!}P$!{+'!s3$!~l%!~[$8S1nf0Q14f4O1f1O2i297__arith!t%$9i2:4Hpl0!s4$:Q1AQ1CQ1HQ!ym'Q!xU&Q!xK&Q1XQ!x7&Q!wZ9Q!wU$Q1bg01YUS1oQ1bO4Q1fO7Q1iQ1l!uk%!u_%!uV%!uN%!s\$:f0f0O2!u4%f0Q1;f4O1O1!t|%!tt-DQ1G!{v'<!}>'AQ1EQ1F!s>'=!s>'!s5%!#3c$2O4!s$%!#4E,4Q17Q1@!#8-&pO!vh%!#5D2Q1p!#7w/Q1<!s9$!#7r4Q1=!s@&!#7m/Q1>!s=&!#7h1ei2;3Hpl!v$$;!s+$!~s%1!~s$?!#7]8Q1Sf3O1!#7\$1Z<Q1;g01ZYS1qf2g006KS1r!u5&g008JS1sQ!~R%O2S1tO1S1u!}Z%vQ1j!s%$!v2/jQ11g01\<S1wg00dRS1x!#;W$\ZS1y!sG%f0g00b3S1z!ts%g01^@S1{Q1qf4Q!tN%4O1Q!tI0|!vl$|!#3j&|n010!s#$2!#=I$}g00aVS1~!tV$}!se220!wg%!w\$7f6Q20f3O3Q20!sn-101S21!x84!tY$;Q21!x84!sS%<!z-$!x81!s@%=!s@'!x8'!s=%>!s=%!x8'f0g01_aQ!u1$f3!u0/S2!#4-%23g01`CS24!ss&!s?%3Q1x!s1&!u\$5Q1x!sn&!v_0!sk&6Q1jQ!si+!sN%5!sN33S27!xC5Q1w!yY%7f9Q1yg01`fS28g01bES29g01cdS2:Q1qf7!x1&7!u@1;O2S2<g01eDS2=Q!s1$fcS2>f7!z&$XcS2?!x|%hBS2@!sf%rQ2;Q1~g01ib!st/AO2O3O3S2BO2g00MQS2C!sc%kBS2D!sz%1l`S2EQ2;g01m>S2Ff7!u\$!t6'n^S2G!t6$2BO3O4O2Q!sl$Q!s<+g00SIS2HQ2;O1!sG$!vT%!uR2IO2S2Jf6O3S2KQ2J!yk3L!yk47!yk&L!yk5!sS$<!ty$!yk2!s@$=!s@'!yk+!s=$!ve$!yk-1!xT06!xT6MQ!#C9'2I!tm6!wx%N!#C-/7!tj-S2O!#C-/7!tl-S2P!to+!s?%!tn&S2QO2S2RO2S2SO2Q!#C%-!sN$5Q1Sf9O1O1S2T!u],!sD&rQ15f9!uC/O3S2UQ!#CN7!#CI2K!sm+!s,&L!t%,O2Q2T!#BC0Q1rf0!xT/V!#B;%2W!tT&O1S2XO1Q!#C7NN!uV&Q2X!s^'!sa+S!sa&2Wg020<S2Yf9!ug+!#Cm&9!ul$<O<O<f5O4S2ZQ2Ug020`S2[f:O1!x1$!s^$:!u-%\!s`$U!#=#7Z!#=#8!#=>=g021E!sx$bQ!#AX%!vA,]O3S2^Q1cQ1e!#=Y%S2_Q!#A^&2_O8!#=iE!zw&!wD/!#@C,Q1~f!}40`!#@S3!#@P$:O1f3O2!#@E&<4cstr!s4$<!#>U+2NQ2SQ!vc$Q!v^&!vO&!#@U[Q1og00@MS2!#E2$bQ!v6%!#@cPQ2V!#@d0:!#@d1!u;/OQ2R!#@j+!{6%1AQ2PQ2Q!#@j+!s>&!#@j&!s5$!#@j&S2c!#8D/2JO1S2d!#4e9!sC$e!#4h2!s<$f!#4k9!sC$g!#4n6!s@$h!#4q3e!#9|7Q1kO1Q!#6d7iO!#6d:i!#6d4!sS$!tw8!s@$!tt5!s=$!tq3i2=2Z!~:%=f0O1g021hQ2MO1S2jf8Q2Jf6!ys8!}G/g022A!s9$WQ12f2O2f!s:$_!yy$O4S2k!}g_!zP$cQ!zK&a!#Lh$U@!|M+l!z]$!zZ+!#LA&!sx?!~A%2l!s[&!~3Ci2>4__x!#QS$>!uv'!#5n$Q1r!~+/!w9+2`f2!~31!s+$>f0Q15f<O1!~@'!sL$!{{3S2m!sn'd!#63&3e!xX04Q2K!yG12e!yC$K!yC5KO1Q2f!y?3!s<$g!y;0!s9$h!y7,!{%17f:Q1yQ28Q29Q!#Ac$8!#Ac%8O!#5%/nO2S2oQ2=Q2oQ2>!sE$2?!uF$@!sR%rQ2nQ!#A=+p!#@J+D!sT%E!sG$Ff!#\@$!sc&G!sB%p!#@|2!s<%Q2HQ2n!#@w/!tf2qO2S2rf7O3S2s!|}3Q2r!|~&s!va5!sT$<!sI$!vf3!sA$=!sA+!vk+!s>$>!s>&!vn9;!vn39!vn&!#>b/S2tO2S2u!vn$uQ2>!#<o$!vn'9!vn&t!vn-v!vn/9!vn&tQ2F!#<n$!vn,!sB$v!vn3!s<%!vn$t!vn0!tf2wO2f8O3S2x!vk3!sP%;Q2x!vj5!sS$<!{;%!vi1!s@$=!s@'!vh+!s=$!ul$!#K=-!vh0<!vh3:!vh&:!u$1yO2S2z!vh$zQ2>!#5&$!vh':!vh&y!vh-{!vh/:!vh&yQ2F!#@,$!vh,!sB${!vh3!s<%!vh$y!vh0!tf2|O2f9O3!zR4!uL2;!uL&;!sd1}O2S2~!uL$~Q2>!sE$!uL+;!uL&}!uL,30!uL/;!uL&}Q2Ff;!uL1;O1Q30!uL3!s<%!uL$}!uL0!tf13!s'$!#VI&7f=Q32f:O3S33!y+43!ur$<Q3!#VV4!sA%=!sA+!y-'!s>%>!s>&!|p-!vX7<!vX&<!tp14O2S35Q2=Q35Q2>!sE$!vX+!sR$rQ34!vX-6!vX/!sT$E!sG$Ff<!vX1<O1Q36!vX3!s<%Q2HQ34!vX0!tf27O2S38!vX+>Q38f;O3S39!vX59!vX&8!vX59!vX&8!vX29!vX&8!vX'!#4H2?!v^3=!v^&=!tv1:O2S3;!v^$;Q2>!sE$!v^+=!v^&:!v^-<!v^/=!v^&:Q2Ff=!v^1=O1Q3<!v^3!s<%!v^$:!v^0!tf2=O2f<O3S3>O!#4H2!sP$;Q3>!vh5!sS$<!tX$!vg2!s@$=!s@'!vf+!s=$!ul$!#4H0!z@7>!v`&>!tx1?O2S3@!v`$@Q2>!sE$!v`+>!v`&?!v`-A!v`/>!v`&?Q2Ff>!v`1>O1Q3A!v`3!s<%!v`$?!v`0!tf2BO2S3C!z@+@Q3Cf=O!}o517fA!ua3?!ua&?!sy1DO2S3E!ua$EQ2>!sE$!ua+?!ua&D!ua-F!ua/?!ua&DQ2Ff?!ua1?O1Q3F!ua3!s<%!ua$D!ua0!tf2GO2S3Hf>O3S3I!xq$Q3H!xr5!sA$=!sA+!xs+!s>$>!s>&!|[2!v>$B!v>3@!v>&@!tV1JO2S3K!v>$KQ2>!sE$!v>+@!v>&J!v>-L!v>/@!v>&JQ2Ff@!v>1@O1Q3L!v>3!s<%!v>$J!v>0!tf2MO2S3Nf?O3S3O!v>&N!v>5O!v>&N!v>2O!v>&!s>$!#3q4C!v<3A!v<&A!tT1PO2S3Q!v<$QQ2>!sE$!v<+A!v<&P!v<-R!v</A!v<&PQ2FfA!v<1AO1Q3R!v<3!s<%!v<$P!v<0!tf2SO2f@O3S3TO!#3q2!sP$;Q3T!#3q4!sS$<!tX$!ve2!s@$=!s@'!vd+!s=$!ul$!#A;6!y~$D!vh3B!vh&B!u$1UO2S3V!vh$VQ2>!sE$!vh+B!vh&U!vh-W!vh/B!vh&UQ2FfB!vh1BO1Q3W!vh3!s<%!vh$U!vh0!tf2XO2S3YfAO!#>J&Y!v<417fE!u\3C!u\&C!st1ZO2S3[!u\$[Q2>!sE$!u\+C!u\&Z!u\-\!u\/C!u\&ZQ2FfC!u\1CO1Q3\!u\3!s<%!u\$Z!u\0!tf2]O2S3^fBO3S3_!xZ$Q3^!x[2!s>$>!s>&!yQ0!uy$F!uy3D!uy&D!t91`O2S3a!uy$aQ2>!sE$!uy+D!uy&`!uy-b!uy/D!uy&`Q2FfD!uy1DO1Q3b!uy3!s<%!uy$`!uy0!tf2cO2S3dfCO3S3e!uy&d!uy2e!uy&d!xr24Q17fG!uw3E!uw&E!t71fO2S3g!uw$gQ2>!sE$!uw+E!uw&f!uw-h!uw/E!uw&fQ2FfE!uw1EO1Q3h!uw3!s<%!uw$f!uw0!tf2iO2fDO3S3jO!#3:2!sP$;Q3j!#3:4!sS$<!tX$!#3:1!s@$=!s@'!vb+!s=$!ul$!#3:6!ya$H!vh3F!vh&F!u$1kO2S3l!vh$lQ2>!sE$!vh+F!vh&k!vh-m!vh/F!vh&kQ2FfF!vh1FO1Q3m!vh3!s<%!vh$k!vh0!tf2nO2S3ofEO!#JC&o!uz117fI!uY3G!uY&G!sq1pO2S3q!uY$qQ2>!sE$!uY+G!uY&p!uY-r!uY/G!uY&pQ2FfG!uY1GO1Q3r!uY3!s<%!uY$p!uY0!tf2sO2S3tfFO!#L^&t!uY%A!{y0J!u\3H!u\&H!st1uO2S3v!u\$vQ2>!sE$!u\+H!u\&u!u\-w!u\/H!u\&uQ2FfH!u\1HO1Q3w!u\3!s<%!u\$u!u\0!tf2xO2fGO3S3y!{y4H!{y&y!sP%z!{|1!sV$<!t[$3S3{!|#1!sC$=!sC'|!|&-!s@$>!s@'}O2S3~O2S40O!#r50!tK$5Q1SfJO1O1S4!yu-!sD&rQ15fJ!uE/O3S42!#r5M!sm$!s,&L!t%,O2Q4!s\0!#qr$!tW&!x}$!#qrRJO1Q43!#qr=Q2YfJ!uG+!#qm&JO!#qm+FO4S44Q42Q2[fKO!#qh,K!wg$45Q1mQ!$0W%Q17fM!zY3K!zY&K!xq046O2S47Q2=Q47Q2>!sE$!zY+!sR$rQ46!zY,48!zY/!sT$E!sG$F!tX%!zY,KO1Q48!zY3!s<%Q2HQ46!zY0!tf29O2fJO3S4:O1f@!#qI&!#o+23zQ40Q!v7045!v~'!#qD1!#j1a2bQ1o!#i7+!#ilH1!s[1!#ilB!#id$S4;!u9':Q2Vf1O2Q1:f1f!$A|'!#iT-S4<f0Q1;Q4:O1!xO&f<!#iX6!vO${Q3~!vO;U!vJk!#mU%!um'S4=!vM+4=!u{K!#ld1f!~b+f1!#lV8S4?f0Q1<!ya%<!v/$f8!v$<|Q3}!v$44>Q!sl%=!sl%=!sl%4!sl8!sc<!|U%1>!sc%3!sc7!#vC&i2?2A5!uj$?i2@2A!$C[$@f1f0O2n211100001012!#ti%i2A1H!sK$Ai2B2A3!s2$B!sW=!sR'C2A!#p^$C!sRED2A!$=`$D!tW?E1a!uD$E!#DZ0!#vv%g023=S4@O!#v{84AO!#v{94!#P:$!#9h-!sS%!#v{6!s@%!#v{3!s=%!#v{2!uI$=f0O1i2F1bi2G1ri2H1en10212F12G01021112H1112!#3}$F!s+$G!u[8Q1x!s5$!#6k03!#6k%!$6Y/O2S4BQ2=Q4BQ2>Q4!#Oi-!s4%!s[$!s1$S4C!#6r,DO2S4E!#6u'Q4!#GL%4CQ2F!s4$!#6w,!sD%4DO3S4FO4O2S4G!#6~'Q4G!sC$Q2HQ4C!#7#$S4H!#7&$Q4H!t~3IO!$:c-5Q4If2O3Q4I!x;3J!x;43!x;&J!x;5!sS$<f3!x;5!s@$=!s@'!x;+!s=$>!s=%!x;+!wVB!$>&+0bP!$@&%4HQ!v2$3S4K!uj'K!uj3L!uj3L!uj%L!uj3M!uj<M!uj5M!uj<M!uj9M!uj^Q1{Q4BQ4C!#AM$N!ub'N!ub3O!ub3O!ub%O!ub3P!ub<P!ub5P!ub<P!ub9P!ub823Q25Q!$?&'!$>cEQ2<Q2IO2S4Qf6O3S4RQ4Q!$C>14SO!#3~:S!uA5!sS$!#3~7!s@$!#3~4!s=$!$;a42MQ!$/U14QO1S4T!tY:!sC$U!t\3!s<$V!t_:!sC$W!tb7!s@$X!$/UO!vX8Y!vX<Y!vX5Y!vX<Y!vX9YO!#7X?Q2jf8Q4Qf6Q!$'1'4T!$'1;4R!t{14U!tw$R!tw5RO1Q4V!ts3!s<$W!to0!s9$XO!$'1AoQ2qO2S4Zf7O3S4[!vR3Q4Z!vS&[!tZ5!sT$<!sI$!t_3!sA$=!sA+!td+!s>$>!s>&!tg9!#o~$uQ!#~{'4\!x84!#~{%4\!tc5!sS$!#~{6!s@%!#~{3!s=%!#~{FzQ!#|t?~Q31O2S4]O!#oy&=Q4]f:O3S4^!tv5^!v[&]!tw5^!v[&]!tx2^!v[&]!v[2!tQ'35Q37O2S4_!tQ+>Q4_f;O3S4`!tQ5`!tQ&_!tQ5`!tQ&_!tQ2`!tQ&_O!#o14!#xf+3;Q!#v_'4a!x+4!#v_%4a!ta5!sS$!#v_6!s@%!#v_3!s=%!#v_=3@Q3BO2S4b!v2+@Q4b!#tX?3EQ3GO2S4cf>O3S4d!vF&c!td5d!vF&c!te2d!vF&c!vF6!#rQ+3KQ3MO2S4ef?O3S4f!t7&e!t75f!t7&e!t72f!t7&!s>$!wU5C!t5$QQ!#nC'4g!wU4!#nC%4g!wU5!sS$!#nC6!s@%!#nC3!s=%!#nCE3VQ3XO2S4h!#l<+4h!t54!#l<&3[Q3]O2S4ifBO3S4!#cU$Q4i!tM2!#cV$!s>&!uC0!#j5+3aQ3cO2S4kfCO3S4l!sr&k!sr2l!sr&k!td2!#h-+3gQ!#f#'4m!vv4!#f#%4m!vv5!sS$!#f#6!s@%!#f#3!s=%!#f#E3lQ3nO2S4n!#cx+4n!ss1!#cx&3qQ3sO2S4o!#aq+4!#dL%!#aq53vQ!#_j'4!$`_4!#_j%4pO1O2S4q!ug1!$`b%!#_3$4r!uj1!$`e%!sC&s!um-!$`h%!s@&tO2S4uO2S4vO2!#Un4!#\A447Q!#Z:+w!#Z:>4qQ4v!#S&4;Q!#WW'w!uV$!#WW@4rQ4u!#Sp<!#UC+w!#UC>4sQ4t!#UCFw!#UC^w!#UCB!#U=$!#U7000!#T28!#U+001!sL>C!sLHD!sL?!#Ts;Q4@!#D<:!$?#4!#D<&!$?#4!sS%!#D<7!$?#%!#D<2!$?#%!#D<:!#T_e4B!#M,&!#{Z/O2S4!#j-%!#M,+y!#M,$y!uz3zO!#M,:z!uz5!sS$!#M,7!s@$!#M,4!s=$!#M,2n0112F01!#NX$!uf%!u`B!s8&v!#P-/1tQ1uO2O3Q1t!uM3{!v8'{!v83|!v804Q4|f1O3Q4|!#P?2}!v84!$?;%4}!v85!sS$!$n^6!s@%!$n^3!s=%!$n^2!u|17Q1Sf4O1!$p?%4~!t_<~!t_5~!t_<~!t_9~!t_7!zm$!$p8/i2I2I!#`L$I!s+$2f0!~v&2o").
Qed.

Lemma sl_st_sdist : forall s, 3 <= ds_prev_length s ->
  ds_strstart s + 1 <= ds_strstart (fst (st_sdist s)) /\ ds_block_start (fst (st_sdist s)) = ds_block_start s
  /\ ds_sym_next (fst (st_sdist s)) = ds_sym_next s + 3 /\ ds_match_available (fst (st_sdist s)) = 0
  /\ ds_prev_length (fst (st_sdist s)) = 0.
Proof.
  intros s H3. unfold st_sdist. cbv zeta.
  match goal with |- context [tr_tally_dist ?a ?b ?c] =>
    pose proof (sb_tally_dist a b c) as (E1 & E2 & E3); destruct (tr_tally_dist a b c) as [s1 b1] eqn:Et end.
  cbn [fst] in E1, E2, E3 |- *.
  assert (Ep : ds_prev_length s1 = ds_prev_length s).
  { apply (f_equal fst) in Et. cbn [fst] in Et. rewrite <- Et. unfold tr_tally_dist, set_Freq, sym_buf_set. cbn [fst set_tree_fc].
    dsred. reflexivity. }
  match goal with |- context [deflate_slow_insert ?n ?x ?mi] =>
    destruct (sl_slow_insert n x mi ltac:(dsred; rewrite Z2Nat.id by lia; reflexivity)) as (A1 & A2 & A3 & A4 & A5) end.
  dsred in A1. dsred in A2. dsred in A3. dsred in A4. dsred in A5. dsred. repeat split; lia.
Qed.

Lemma sl_st_slit : forall s, 0 <= ds_strstart s - ds_block_start s ->
  1 <= ds_strstart (fst (st_slit s)) - ds_block_start (fst (st_slit s))
  /\ ds_match_available (fst (st_slit s)) = ds_match_available s /\ ds_match_length (fst (st_slit s)) = ds_match_length s
  /\ ds_prev_length (fst (st_slit s)) = ds_prev_length s.
Proof.
  ltac2:(KReplay.run1z (kr_t_QZ_Lz ()) [] "#$bjp%1p%2p%3p'2g0000S10g01P4S11g00F\S12g00aVS13g002iS14f0O1g004fS15f0O1O2O2g023]f1g00XcS16g001VS17g01hBS18f1O1Q13Q14f1!sc$8JS19g008hS1:!si$3S1;O2g004KS1<g002OS1=Q17Q14g00b3S1>Q10g00DQS1?g025<S1@f1Q1;!se%AO1!t/&O3Q1<Q!sd&5Q!s@%5!s@'=Q17g006hS1B!sB$g006KS1CQ1B!tw%9g009MS1DQ!tk$1S1EO2O3O2O2!t#-4Q!t`$Q1?Q1@f2Q16!s=$8f2!uc+!s0$9Q!uY'!tv%F!tv%2!tv5!s@$5!s@'!s=%B!s=&!tl$!sv$!tZ&!sa$!t,+!t?%!t`%g026XS1Gg00iQS1H!ts'!s/%GO2S1IQ1@f3!u%,3!u%+3!u%3g00bPS1J!sc%g0287S1Kg01ZYS1L!t#$0f0g029[S1Mf1Q12O2f1i201bn01120000!s'$S1N!u>$4Q1N!t402Q13g01HKS1O!sB4S1P!t3$Gg00dRS1Qg00nVS1Rg0109S1SQ1PO!w}$!zF%;?S1Tg02<^S1UO1g02>?S1Vn0100!tY+O4S1Wi211xi222s1n2001121000121122120O3S1X!wX$Q1X!tv'!wu&g01CWS1Y!s@$Q1Yf3!x<0g01E@S1Z!sE&Z!sE'!sB&FfS1[!sB&[!sB%O2O2O2f0!ys94!wp,4!wp+4!ys5!yp%4!yp5!sr-5!sr,5!sr+5!sr5S1\!us$f5!zM2!s=$!zM$!s\$!zM/!t>76!t>,6!t>+6!t>7]!t>%6!t>2]!t>+6!t>+!{c=Q1GQ!{Y,!{N$7!tP,7!tP+7!tP3Q1W!xt;^!tg$Q1^!xt2Q1Y!s;$Q1Yf7!w;2Z!s@&Z!s@'!s=%[!s=&[!s=%!xe3!vY18!u/,8!u/+8O!xe85f8!vV2!so-9!so,9!so+9!so9!w0$9!w0-@f:!se,!w4+!s0%!v_1!w=&O2S1_g00:2S1`Q1_f0O2!tf$_Q1@f;!ss,;!ss+;!ss3f0O3!x6-!sc'=!sc,=!sc+=!sc9!|W3f1!|/'>!vH/!w9,f!vi+?!vi9f3!vA-@O!zKTf4!y{>a!tI$Q1a!y{7!sC$YfA!y{5!s@$Z!s@'!y{+!s=$[!s=%!y{%i232E3pB1123i242E2!s2$4i252E1!s2$5i262Et!s2$6f1!wC3@!wC,@!wC+@!xu5J!w6'f0O4!wP7!sI,2f1O4!w]'A!w]9!sT,3f2!sT'5fB!{U;!sT'4f3!sT'!ww$C!ww+g02?^!uK$0!s^+O2Q1@fD!uY,D!uY+D!uY3S1b!t5,5f4O4S1cf3O6!t]$!sz,Q1bO3!s4-cO3!tK$@;!sL1@fE!tF,E!tF+E!tF1S1d!s,%e!s^$!y5,f0!y4%F!y43!s?%Z!s?'!y3&!s<%[!s<%O2O2pB0122g0024S1f!s},!tN$!s,$!s}2!s?$!s,$O3S1g!t$,!s?$[!s?'hO2Q1`!ss,O2Q1fQ1gQ1h!s>'Z!s>'`!sh,O2O4O4!uW/g00Hag00JHS1ig00KkS1jQ1iQ!s+'fEg00MQS1k!#Cb$NiS1l!t\%Cg00PNS1m!s5%B!t0%g00R3S1nQ12O1O4O2S1o!y=%Q1oO!#?f1pQ!s~$Q1lQ1p!ye&m!s1&B!s-$O2Q!sr0q!sr'q!sr3r!sr-r!sr,r!sr&r!sr+nQ1dO1S1s!sz't!sz't!sz3uQ!un'UeQ1ug00WCS1vO2Q1sg00SI!u|%]>Q1uQ1vQ1sO3!sh-1O4S1wO2S1x!x_:Q!s@%!x`&!#3l,x!x^-O2O2e!#4d0!}I3g00c0!tS'wO3S1yQ1Q!uK$yO1g00do!s0$!xp$3S1z!t^<z!t^9z!t^Ae!sv<e!sv9e!sv3f6f0O6pB2126!}905!t%%D!|:4!s?$Z!s?'!|7'!s<$[!s<%!#8<2!#@u$!}-76!tt7!s<%!ts+!#:'8KQ!#Hy'6Q1Mf7!#Ht$7!#Ho2{!#Ho&{O!y{0!sn$O!s=4S1|O!#:T$|O!#:T5!sC$!#4F5!s@&!#4G2!s=&!#4H,!#AQ-Y!#A0$YfG!v649!st%H!v61!s<$[!s<%!th0Z!#@J$ZfI!sW1!s<$[!s<'!veB:Q1Mf;!ve%;!ve3}!ve'}!ve9!s=2S1~!ve&~!ve7!sC$YfJ!ve5!s@$Z!s@'!ve+!s=$[!s=%!ve3Zf<!s[%K!us1=!sZ%L!s<%!#>4,N!#:9+N!v$'f!#Nb0!#>4/?!#>4&!v_B1Q1Mf@!v_$S20f@!vb22!#5r$4Q21!vb8!s=3S22!vb%22!vb6!sC%YfO!vb4!s@%Z!s@'!vb'!s=%[!s=%!vb%!#AM%=!v9,M!v9,M!v9+M!v93S23!v<,>g00E1S24O4!#>I$Wf?!uz$!tc-4Q1M!s<&S25O1Q14!#Eh&!sJ+5Q!s@;B!s@&2!s<0Y!s<&Y!sV4Z!s@&Z!s@4[!s@&[!#G60O!s=&O!s=%!v;%!s$%!u;020!to%@!u15!s@:B!s@&!u14!#@o%@!u15!#@p%@!u15!#@t%@!u12!s=$O!s=%!u/2!zl:MfA!wR&6!zQ'!#Qu0!zQ+!s=2S27O!zQ%7!zQ7!sC$YfP!uK5!s@$Z!s@'!uH+!s=$[!s=%O!#V-4MfB!tv$!vz%B!w<41MfC!u?&8!sJ%C!wF58!wF8!#6x%C!ty5!s@$Z!s@4[!s@&[!s@'!wF+!s=$O!s=%!yO8!tw$D!tw&9!tw%D!tw59!tw8!s<$!#<u5!s@&Z!s@4[!s@&[!#=80O!s=&O!#=9+!y=EE!u'&:!y='!#S%0!y=+!s=2S2;O!y=%;!y=7!sC$YfT!uI5!s@$Z!s@'!uF+!s=$[!s=%!y=3!v{$F!y=-!#=22BQ1MfG!u?&<!w&8!s<$!#<u5!s@&Z!s@4[!s@&[!s@'!w&+!s=$O!s=%!xy6!t[$H!t[&=!t[8!s<$Y!#>9&!t[/!s@$Z!s@4[!s@&[!#>m0O!s=&O!#>n&!x]EI!tg&>!x]'>O!x]8!s=2S2?O!x]%?!x]7!sC$YfX!uG5!s@$Z!s@'!uD+!s=$[!s=%!x]3!v_$J!x]+!v\31MfK!u;&@!tE%K!tE5!s@$Z!s@4[!s@&[!#?/0O!s=&O!s=%!xA4!tC$L!tC&A!tC%L!tC5!s@$Z!s@4[!s@&!#@6'!tC+!s=$O!s=%!x%EM!tO&B!x%'B!x%9!s=2S2C!x%&C!x%7!sC$Yf\!uE5!s@$Z!s@'!uB+!s=$[!s=%!x%3!vG$N!x%+YfN!s}41MfO!u?&DO!#@S-!vN/!s@$[!#@m0O!s=&O!#@m+!t#3P!t#&!#UA%P!t#5!#UB%P!t#2!s=$O!#:C&!wMAQ!t3&F!wM'F!wM9!s=2S2G!wM&G!wM7!sC$Yf`!wM5!s@$Z!s@'!u@+!s=$[!s=%!wM3!v'$R!wM+ZfR!v$41MfS!u?&H!sp%S!v22!s=$O!s=%!t|0!sc$T!sc&IO!#7^+!sc-!s=$O!#8N,!vm<U!so&J!vm'J!vm9!s=2S2K!vm&K!vm7!sC$Yfd!vm5!s@$Z!s@'!vm+!s=$[!s=%!vm3!ug$V!vm+[fV!ud11MfW!sD+OfW!sD%!#@t+!#]R$4fY!s]/5!#w\$4fZ!s</Y!#v+$Yf[!s</Z!#u7$!}B3!#p[$[f]!s<%QQ1RQ1S!vy%f5!vn%!#p31!vm&!s<3!#t9'Q1?!s%$!wx;f7!s}&7!s}8!s<2S2LO!wk%L!wk7!sC$Yfo!wk5!s@$Z!s@'!wk+!s=$[!s=%!wk,f!tz3!to$!#FU/S2M!#q[&!tT2!#W^&nO1O3S2N!tV/!#Wa&!sB&O!w?,!#Wd%!s?&PO2S2QO2!sC$7!#v+$S>S2Rg00:lS2Sg01S^S2Tg01TJS2U!sI%V[S2V!s1%WDS2WQ2Wg01PPS2XO1O1S2YO2S2ZQ!sV'U3S2[!s1&\!si&=!uW+\Q!ss$Q2WQ!sf$2S2]O3!s;'XO2S2^O3S2_O3g01WcS2`O2g00:LS2aQ2!~E$g00;XS2b!s5$g022AS2c!#`3$<8S2dQ17f!xE$ef1Q!s@$Q!s;%3O2S2ff3g022_S2gQ17O1O4S2hO4g00<VS2i!s:$g01XOS2jg00=XS2k!s;&0>CS2lg00>bS2mQ2mg00?BS2ng00=4S2oQ!sQ&Q2lQ!sG$Q!sB$?bS2p!to%A0S2q!#b/%@S2r!v7+sg00B6S2tQ!sF$Q1DQ!sD'1S2uO2S2v!tt$B]S2wO7g01Y3S2xQ2mO1Q2j!tI7Q!t`9Q!t[$!t6':O2S2yQ2tQ2vO4Q2wO7Q!s}+!sf>g00ASS2z!sk$!{$,{g01YUS2|g021ES2}!sQ%@M!tA$yQ2{O3Q2sO3!t:&S2~O8O8g00C=!t;,nO2S30g00C_f0f!#i:$?Q24O!#uC$?g00EQf0f2O2Q24O3dg00F!{]%2f1O3O4S31i274__ffpB2127i288__varmap!s8$8i295__wit!s5$9i2:4__x1pB012:i2;4__x!#l/$;i2<4__x3!s4$<!|P+!|y%f1f2O3S32!s5+3O3S33!~O4f2!vH,f!~y$pB1000!s++12:!s+$;!s+$<f0Q14f`O1Q15!#4c$4f7O1f5f6O5i2=7__arith!u6$=Q1fQ2NQ2Q!tm,2RQ2SQ2T!}S%Q!}N$Q2\Q2ZO3S34Q2_O3Q2`O2!sP4!~-&Q2]Q!}G$35!sP+!}='O3S36Q!}=&!|v'!}%-hf3Q!|r+O4Q!|j&!zjY!z_%!|$-!|',37!z8$38!z|4!t7V38!t7$s!{pO!tl'!s['S39O8O8Q30Q31!z;%!z/%!y~%!yv%!yn%!yf90f2!#9G&f3!s2-2f3O3!yIAS3:f0!#C%%!#:T%Q!$%x$f4fWO5!yA-OQ2P!tH,!x9@!x4%f3Q2h!x9tu!x+%;!x+h;!x+9!wWT!vd%Z!vd%Z!vd%Z!vd$3fS!vd,!v[H!va3fO4!|$~rQ!$;a'!vw%<!vwh<!vwp[!vw%[!vw%[!vw$2fR!vw'O4!#zD'!#Ce86Q2M!#CT'!#aP23=O1Q15Q3=!#CT5!sC%!#B#%!#CT/!s@%!#A}%!#CT+!s=%!#A{%!#CT$S3>eQ3>eS3?Q3?!#jz%102010!u{%0i2>2F6!ui$>i2?2F5!s2$?i2@2F4!s2$@i2A2F!#9U$Ai2B2F!#9o$Bi2C1X!s1$CQ1MfXQ12O2fEfAf9f5f1O6i2D3_H0!sI$D!t2%f1f0O2n!tU$00010!$/&$000i2E1H!sK$E!tQ%!sQ=!sL-@!sLCi2F2_!s~%F!sxHA!sL+1!sL>B!sL=i2G1a!v|$G!sQ$!$+>$_Q!#lo123=!#p0$!#K,0?!#H=%?O!#J-6!s<2!#K,LA!s}&A!s}8!s<2S3@!zW&@!zW7!#[l%!#i%4!s@%!#i%3!s=%!#i%3!#K,8!$2h/S3AQ15f!tT6!sN%!#r%%S3B!#K,/!tU&!sB&C!#K,+!tW&!s?&DO2S3E!#K,,Q!#?o5!#Iz'YO1O2!s<&34Q35O3!#?O3!#6Z2!#IH,4O2f2!#6J+f1Q2f!#6Obs!#6O+37O2S3F!#6@f!#7N1!wP'G!t&h!#HS$2O2Q2|Q2}!u1$GQ3F!#H4'!t,,~O8!#7YPi2H4__x!#4d$H!xD033Q!#Fd%2Q13f4f5!yg%!#Fu2!$/8,f4!#Fu5!#@X7!s+$Hf0Q15fPO1Q14!s,%5!|f%!}'$f=f>fOO7!#@d+3BQ3EQ!z33_!yhBef1!y[,!yTC39!#;E/!vhGS3!vW+!#Cg%1O3Q32!ur5S3I!#CF$!ub$Y!u[$8O3!uW-CQ3DQ3HQ!sO%!~u$Q!$?K$f4!sO+!sF+!~~$Q!$?T$!#Dl$!#<OG@Q3A!#4v'!$?,02S3J!wN$Q3J!#4v6J!#3I,!#4v0J!#3G,!#4v,J!#3E,!#<O&KeQ3KeS3LQ3L!#<O6!#8Q$!s@1f<O1i2I2O!#Nd$Ii2J!$</&J!#:nDK2O!#<o$K!sR=!vO=!$&V%5Q1Mf6!#=H$6!$&S13M!#aq%3!$$T0!#aq&!s=3S3N!w,&N!w,7!sC$!$6-6!s@%!$6-3!s=%!$6-,!$7$&!uF4!$GC'!$VU%Q3N!uU$G!#<C+!ta$!#;j&TQ1UO1Q!$Tu4O3S3O!u:&O!u:7O!u:<O!u:9O!u:5i2L2Eo!y+$L!x-$!xl%!#4]$!#BU$6i2M2b!xL%M!s+$2!xR%i2N1pi2O1d!$Io%N!x\%12O120f0f!#N=$4!t+$!$9P$N!t2/!#A0G5!#A0>212E!wL@g02B3!$^\$S3!#5V$Q3P!vk7!#37%1!vk5!#3$%1!vk2!~w&1!vk0P2!#E0%Pi2Q1s!s1$Qo").
Qed.

Lemma pq_st_bflush2 : forall s b, ds_match_available s = 0 -> (b = false -> PQ s) -> PQ (fst (st_bflush s b)).
Proof.
  intros s b Hma H. unfold st_bflush. destruct b; [| exact (H eq_refl)].
  rewrite flush_block_eq'. left.
  destruct (fbo_facts s 0) as (_ & _ & Sn & Ma & _).
  generalize dependent (flush_block_only s 0). intros X Sn Ma.
  destruct (cs_avail_out (ds_strm X) =? 0); cbn [fst]; split; lia.
Qed.

Lemma pq_tail2 : forall s flush, ds_match_available s = 0 -> PQ s -> PQ (fst (deflate_tail s flush)).
Proof.
  intros s flush Hma H. unfold deflate_tail. destruct (flush =? Z_FINISH).
  - rewrite flush_block_eq'. left. destruct (fbo_facts s 1) as (_ & _ & Sn & Ma & _).
    generalize dependent (flush_block_only s 1). intros X Sn Ma.
    destruct (cs_avail_out (ds_strm X) =? 0); cbn [fst]; split; lia.
  - destruct (negb _); [| exact H].
    rewrite flush_block_eq'. left. destruct (fbo_facts s 0) as (_ & _ & Sn & Ma & _).
    generalize dependent (flush_block_only s 0). intros X Sn Ma.
    destruct (cs_avail_out (ds_strm X) =? 0); cbn [fst]; split; lia.
Qed.

Lemma pl_tail : forall s flush,
  ds_prev_length (fst (deflate_tail s flush)) = ds_prev_length s /\ ds_lookahead (fst (deflate_tail s flush)) = ds_lookahead s.
Proof.
  intros s flush. unfold deflate_tail. destruct (flush =? Z_FINISH).
  - rewrite flush_block_eq'. destruct (fbo_facts s 1) as (_ & _ & _ & _ & _ & P & L).
    generalize dependent (flush_block_only s 1). intros X P L.
    destruct (cs_avail_out (ds_strm X) =? 0); cbn [fst]; split; assumption.
  - destruct (negb _); [| split; reflexivity].
    rewrite flush_block_eq'. destruct (fbo_facts s 0) as (_ & _ & _ & _ & _ & P & L).
    generalize dependent (flush_block_only s 0). intros X P L.
    destruct (cs_avail_out (ds_strm X) =? 0); cbn [fst]; split; assumption.
Qed.

Definition SLJ (s : deflate_state) : Prop := ds_lookahead s = 0 -> ds_prev_length s < MIN_MATCH.

Section Slow.
  Variables (c0 : cstrm) (s0 : deflate_state) (flush : Z).
  Hypothesis HC0 : C0OK' c0.
  Hypothesis Hfl : 0 <= flush <= 5.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.

  Lemma slow_q_step : forall s, STI c0 s0 s -> PQ s -> SLJ s -> PQ (fst (st_sbody s flush)) /\ SLJ (fst (st_sbody s flush)).
  Proof.
    intros s HS HP HJ. pose proof HS as (HDC & HK & Hp & Hm & Hst & Ho).
    pose proof (STI_facts c0 s0 s HS) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hstr & Hlook & _ & Hext & _).
    pose proof (sfill_stage c0 s0 flush HC0 s HS) as FS. cbv zeta in FS. destruct FS as (HS1 & _).
    pose proof (fill_sb c0 flush HC0 s HDC ltac:(rewrite Hm; lia) Hst) as (D1 & S1 & M1 & P1 & L1).
    pose proof (STI_facts c0 s0 _ HS1) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hlook1 & _ & Hext1 & _).
    pose proof (sstep c0 s0 flush HC0 FB_CALL_ok s HS) as [_ HC].
    assert (DCr : DC c0 (fst (st_sbody s flush))).
    { destruct (snd (st_sbody s flush)); [exact (proj1 (proj1 HC)) | exact (proj1 (proj1 HC)) | exact (proj1 HC)]. }
    assert (Edm : dmode (fst (st_sbody s flush)) = 4) by (unfold dmode in *; rewrite lv_st_sbody, sg_st_sbody; exact Hm).
    destruct DCr as [[_ Xr] _]. destruct (dx_slow _ Xr Edm) as (_ & _ & X3).
    clear HC. revert X3. unfold st_sbody.
    destruct (snd (st_fill s flush)) as [o|]; cbn [fst]; intros X3.
    - split.
      + unfold PQ in *. destruct HP as [[A B]|A]; [left; split; lia | right; lia].
      + intros E. rewrite P1. apply HJ. lia.
    - unfold st_srest in *. set (s1 := fst (st_fill s flush)) in *. clearbody s1.
      pose proof (sb_st_hash s1) as (H1 & H2 & H3). pose proof (sl_st_hash s1) as (H4 & H5).
      set (h := fst (st_hash s1)) in *. set (hh := snd (st_hash s1)) in *. clearbody h hh.
      pose proof (sl_prev_st h) as (R1 & R2 & R3 & R4 & R5).
      pose proof (sl_st_lm (prev_st h) hh) as (L1' & L2' & L3' & L4' & L5').
      set (s4 := st_lm (prev_st h) hh) in *. clearbody s4.
      assert (Hd4 : 0 <= ds_strstart s4 - ds_block_start s4) by lia.
      unfold st_decide in *.
      destruct (dist_cond s4) eqn:Ed.
      + unfold dist_cond in Ed. apply andb_prop in Ed as [Ed1 Ed2]. apply Z.leb_le in Ed1.
        destruct (sl_st_sdist s4 Ed1) as (Q1 & Q2 & Q3 & Q4 & Q5). clear X3.
        destruct (st_sdist s4) as [t b]. cbn [fst snd] in Q1, Q2, Q3, Q4, Q5 |- *.
        split.
        * apply pq_st_bflush2; [exact Q4|]. intros _. right. lia.
        * intros _. unfold st_bflush. destruct b.
          -- rewrite flush_block_eq'. destruct (fbo_facts t 0) as (_ & _ & _ & _ & _ & P & _).
             generalize dependent (flush_block_only t 0). intros X P.
             destruct (cs_avail_out (ds_strm X) =? 0); cbn [fst]; rewrite P, Q5; unfold MIN_MATCH; lia.
          -- cbn [fst]. rewrite Q5. unfold MIN_MATCH. lia.
      + destruct (negb (ds_match_available s4 =? 0)) eqn:Ema.
        * destruct (sl_st_slit s4 Hd4) as (T1 & T2 & T3 & T4).
          split; [right; exact T1|].
          intros E. rewrite T4. destruct (Z_lt_le_dec (ds_prev_length s4) MIN_MATCH) as [Lt|Ge]; [exact Lt|]. exfalso.
          unfold dist_cond in Ed. apply andb_false_iff in Ed. destruct Ed as [Ed|Ed]; [apply Z.leb_gt in Ed; unfold MIN_MATCH in Ge; lia|].
          apply Z.leb_gt in Ed. rewrite T3 in X3. destruct (X3 ltac:(unfold MIN_MATCH in *; lia)) as [X4 _].
          unfold MIN_MATCH in *. lia.
        * unfold st_avail in X3 |- *. unfold PQ, SLJ. cbn [fst] in X3 |- *. dsred. dsred in X3.
          split; [right; lia|].
          intros E. destruct (Z_lt_le_dec (ds_prev_length s4) MIN_MATCH) as [Lt|Ge]; [exact Lt|]. exfalso.
          unfold dist_cond in Ed. apply andb_false_iff in Ed. destruct Ed as [Ed|Ed]; [apply Z.leb_gt in Ed; unfold MIN_MATCH in Ge; lia|].
          apply Z.leb_gt in Ed. destruct (X3 ltac:(unfold MIN_MATCH in *; lia)) as [X4 _].
          unfold MIN_MATCH in *. lia.
  Qed.

  Lemma slow_q_loop : forall fuel s, STI c0 s0 s -> lz_meas s < Z.of_nat fuel -> PQ s -> SLJ s ->
    PQ (fst (deflate_slow_loop fuel s flush)) /\ SLJ (fst (deflate_slow_loop fuel s flush)).
  Proof.
    induction fuel as [|f IH]; intros s HI Hmz HP HJ; [split; [exact HP | exact HJ]|].
    rewrite sloop_step'. pose proof (sstep c0 s0 flush HC0 FB_CALL_ok s HI) as [_ HC].
    pose proof (slow_q_step s HI HP HJ) as [HP' HJ'].
    destruct (snd (st_sbody s flush)); cbn [fst];
      [destruct HC as [HI' Hm']; exact (IH _ HI' ltac:(lia) HP' HJ') | split; assumption | split; assumption].
  Qed.

  Theorem slow_QZ_at : STI c0 s0 s0 -> QZ s0 -> ds_last_flush s0 <> -2 ->
    QZ (fst (deflate_slow s0 flush)) /\ (snd (deflate_slow s0 flush) = block_done -> ds_sym_next (fst (deflate_slow s0 flush)) = 0).
  Proof.
    ltac2:(KReplay.run1z (kr_t_QZ_Lz ()) [] "#%&{p%1p%2p%3p%4p%5p'2g02CQp,2c0p,2s!s'%O3S10g02DlS11!s8%1g021hS12g002OS13g001VS14g02FDS15!sM+1V=g00U@S16g008hS17O1O1S18O3S19O1f2Q10g004KS1:g02GhS1;!tP,O2S1<Q1:Q!t2$iQS1=Q!s%&4Q14O2!s'&!s<+=g02IBS1>g02JUS1?Q1>O1O2Q!s0@O2S1@g02K7S1A!u3&Q!s0+O3S1B!tS%Q14g012nS1C!uZ+0F\S1DO3S1E!sK-2LQS1F!sK,8JS1GQ16!s%$!u{&HO1S1IO3S1J!s`$2!sc+Mn!w0,ONO3O1S1Kg02Q1S1L!wb-2S1MO2S1NO2S1OO2S1PO2S1Q!su$1g00b3S1Rg0000S1Sg02RNS1Tg02So!sl&5flushO2S1UO3S1VO1S1W!tV$Tg02UPS1XQ1SQ1TQ!sG%Yg02UmS1ZO3S1[!u#'06hS1\Q1VO1Q1DO3pB1!tA$]O2S1^f0Q1<Q!td&BQ1PQ!s:%!s1%:Q1EQ1O!s:&!s1%:Q1JQ1N!s:&!s1%:Q1KQ1M!s:&KQ1MfA!s~$:g02WNS1_!vR,XhS1`!y]1a!s_&!sL'!s^%ZDS1b!s^,[aS1c!sG+aQ1^!u@%f0Q!sM+Q!sH/g02]=!s5$f2O2g01P4S1dQ1Dg01HKS1e!yZ'2g02^\!ta,f1O3!uJ$!sS%2`:g0109!sU'1S1fO2S1gg02a\S1hQ1fg02b8Q!y\&!yY&iQ!yl,6Q1HO1!s$%S1jO2S1kO2S1l!tK$bUQ1iQ1jO2Q1hQ1DQ1iO2!tM%!s<0kO2!uj%!s+%!sH'iO2S1mg02c=S1ng02cY!sv%f1O3pB0000i202HapB0120Q1mQ1n!sc'!sz/!sC$:Q1gQ1l!ut'06KS1oQ!vL+Q1fO2O2f2!sM'4!}/%S>g00:lS1pg01S^g01TJS1q!sC%V[S1r!s1%WDS1sQ1sg01PPS1t!v2$2Q!sP$Q!sK$Q1sQ!s>$2!s6'tO2O3O3g01WcO2g00:LQ1p!~\%ug00;XS1v!s8$g022AS1w!{`%<8Q14f2O2S1xf!sB$_S1yQ14O1O!sF$VS1z!s5$g01XOS1{g00=XS1|!s;&0>CS1}g00>bS1~Q1~g00?BS20g00=4S21Q!sQ&Q1}Q!sG$Q!sB$?bS22!tR%ASS23!u<$DO2S24g01YUS25g00A0S26!sA$!yK&2S27!tg$B]S28O7g01Y3S29Q1~O1Q1{!t<7Q!tS9Q!tN$Q24Q25Q!t4&7O2S2:O4Q28O7Q!s}'!sfEg00@MS2;!s7$:Q27O3!sk&O8O8g00C=!si+20O2S2<g00C_f0f!ws$2S2=g00DQS2>g00E1S2?O2Q13Q!s6%Qf!}X$Q2?O3dg00F!#99$Df1O3O4S2@i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!{U$4i254__x2!s4$5!zn%!{C%f!w8$AQ2A!{s'of2f3O2!|u1!|#$4!s+$5f0Q1f!{s,f2f8O4i267__arith!tO$6i272H!tM%7i282H0!s2$8f1f0O2n20010!s#$12!s/&i296__sat1!sh$9i2:!s6%2!s6$:!s+$8i2;1H!s1$;!#4K'd=!#4u'S2BeQ2B!#8G$!}h/DO3g02e[Q1hg01FfS2!#;i+1ibS2DO2!sB%E@S2E!s^'2DO2g02f6!#5l$Qf@f0O4O3i2<1E!uH$<g02gOS2!#<;&eQ!s1+g02heg02jHS2G!s:&!sn%Rg02kd!#6h&2g02m!sG%fQO2f0O6!#8M$n`S2HQ1RQ1SQ1?Q1TO1g0306Q!su1!#;m'3S2IO3S2JO1S2KQ2FQ!s1%LO2Q1:Q2KQ2L!#9^$!s1$g031\!sr<Q1T!ve$!tF%Q!#<W%!s4&!t6%Mg033<S2NQ1Tf!{\$OO3!#=4$f1g02<^S2PO3S2Q!y]%i2=2bs!y]$=g033^S2RQ1=!#=X$O2S2!t/&Q2SQ2Mg00bPS2T!#=w%2Jf0O4Q2JQ1SQ2>Q1Sg01\<S2Ug00dRS2Vg01CWS2Wf!x`&2!vM$4<S2Xf0O1f0n!z3'20000!sh$35\S2Yg037=S2Zf!u}$!#?[&i2>2s!z<%>S2[i2?2s!z[%?i2@1xn10112@00021012=00Q2S!w/$!w{+Tf0O3S2\O1!s>$FQ!s1%!v{%X!sI,Q1Z!vX&4Q1\!sd,1O3!#@B/O2O2i2A1p!z:$AQ2I!v^'!w_%!#ED%!wo-!yV2f0!sx$2F!s=2!t7&!xa=f3O3S2]Q!xQ$!x?'!x9%!ui2!x2-]Q!x,+!t=14O3S2^!x?$!s?13O3!xN$[!w-%!w%5S2_O3S2`!vp,`!vp4Q2_!vq<!tl,!uU14O3!t{;5O3!z9%^!tiA!wr8B2NM!vE$Bi2C2LJ!s2$Ci2D2LP!s2$Df0!ww/!tm&!w}2!ti'!t`&2!#44$!x76!sO23f1!sO&!~+@!sZ05f3O4S2aO3S2b!x^Qb!va:!t026f4O4S2cO3S2d!xs5Q2a!xtEeO3S2f!xt,f!xt6e!xtSQ2c!xu<!u:27f5O4!y/'dQ!y/S!y%%!x{%!xu,!xgD3Q2O!xhI4Q!#7=$1O2!xpT6!sb&3O2S2gO4S2hO3S2i!x{7g0024S2jQ2Hf6!wU'!s0%3!sj$!wH1f7!v%&S2k!#NE%2lO2f2Q2j!s_'2lf1Q2R!v,$P!u,'Tf0!sp28!sp+m!t_'0!z\$3!s`'ZO3g02@;S2n!ss-Tp-0f0Q1ng038[S2oQ!s%$i2E1bn0112E0004!#8w$00i2F1e!t$$Fg0398S2pQ1Zf0O6Q2og039TS2qQ2mf0O!#8y$8!sS$;f3f0f3Q2=!w&,gO2O2O6O4O4!|Q=i!z=J!wi&4O2O4S2rO3S2s!|Y7h!|YEtO3S2u!|Y,u!|Y6t!|YUr!|YK8!uB&5!zi%!|a%sQ!|aS!wl%B!s+$C!s+$D!y$%f0O1!|gC1Q29!s0$!|lI2!sU2!|jM4!s`,S2vO3S2w!|e91_aQ2Wf4!u^%2g01`CS2x!wG&!s@,3S2yQ2V!sR/S2zO2!s:&5!s:+{Q2>Q!sg/6!sg+|Q!#[a&Q2W!#B;$Q2Uf1O1Q2Xf8O1f8!#Ar0S2}!sc&!{0&!s6$2F!s-$O2O2f1!t6,!~Q,~Q2j!s>,!}w+30!sl%!s8$2Ff8O1O2f0!~q$!s;/f6f5!|L'!t|4Q2?!t}=31!t}1!s6$2F!s-$!yR$i2G2M!#3H$G!#Dn$2Q2~O1!u#,1D!t{&2Q1:g03:3S3!su$3!#^W%Q1o!#4E'Gg009MS34!#XY&35O2S36!si$O2S37Q1dQ1G!sE$g00aVS38g002iS39f8!s:$4fS3:!v&%O2S3;O2S3<!t9'e!v\-=Q1hQ2Cf9O!#Kw$S3>!#6Y%3?O2Q2!#PZ%O2Q2jQ3<Q3?g03:MS3@Q37Q3;Q!u>&0Q2mO2S3AQ3;!tm-Q38Q39!t+$3:f9!t^'Bf6!wN/!sF$!w$%!#7G&!s8'!#KD$!sO+:!sO4!s8,!tC3;!tC%;!yk&0!sl,<!sl4=!s8'2q!so5>!so%!#d~%f6f!xg$i2H2_H!xd$Hi2I1A!s1$I!#Q[5!#8\%!#8&%0O1Q3Bf!s5%If0O1!sS-2110!s3&O3!zo5g03:gS3Cg00HaS3Dg00KkS3Eg00JHS3FQ3EQ!s+'f8!yk0!#Xq%O2g00MQS3G!#YV$NiS3!|5%1og00PNS3I!s5%!s_$O2S3Jg00R3S3KQ1DO1O4O2S3L!t&/iO2O2Q!sx$Q3HQ3L!st$Q3J!tE,Q!sd0MQ36!sX0M!sX,i!sS%3Kg00XcS3N!#^6$hBS3O!t=$!wZ%!uK13O1S3P!t,%!s}%g03<QS3Q!sY%Pg00SIS3R!t4$N!tE$!sA'O3!so-!sh%1!{o$S!|3+T!{I$!{O%T!yK+Q!sH+!#bL%!yK/!sC%3:!s-$O2!v@$!}5'!s_,!}3%Q3CQ3D!x&/!x0&9!w+&9!x01!vW+!s?%oQ3I!s0%!sP$O2S3U!w61V!sn/!wt3V!sj&U!wt;W!sd-35!sd2W!sd,!x$+!w$'O!sY%!~`+!wv2X!wv/Q3Q!sT%XQ!wl2!s<%!wl:!#4d%!#=_,!wk'!#7Q$S!#7Q%!wK&S3YeQ3Ye!#8S0X!{P$!#:10!s:'2F!s2+!t,+!#953g023=!#97=Z!t'1!s6$2F!s-$O!#?c'Gf0O1i2J1ri2K1nn10212E12J!~u%12F1112KpB212E!s+$J!#:^,z!tM%4O1f4!tM3[Q1S!#6D/!#]l&S3\!ta%!#@t$Ff0!t_%!#W]%3]eQ3]!uh8Q2{!t?%5O1f5!t?3^!uf2^!uf&^!ys$!#F=12YQ2Z!t#-V!#?E,!xN$Xf6O1f6!t31!#Yb-S3_O3S3!#U,+3!#U,53!#U,=!tQ87!tQ07O1f7!u^3a!tT/!#E+5!#9j,Q3a!yx2!t<18!t<0!y\8b!vd&b!vd-!sl29!sl09O1f9!sl3c!sl&c!vL&!wPC:!sy0:O1f:!wP?dO3S3e!wP,e!wP6d!wPR;!tQ0;O1f;!uL3f!wPE2HQ3f!~0&!t-1<!t-0<O1f<!uY3!sY3=!sY0=O1f=!#aW6>7S3g!#h:$!vC/hQ1d!s6'Q1GQ3!#o&+1!#7g$iQ1:Q!}T%!#9n%\!#@;+!}u'!#9m5!#?D$:!~#'!#9k,!s\+!#Cw%1O!#692Q3hQ3ig03>TS3j!#37/@!sb+!tR'!s8'O2S3k!tU5@!tU%@!#6u&l!su02!sc&S3m!uX-m!t+,2!uX>2!t%%2!uX52!uX13!uX6kQ3g!tV,A!tV+n!tJ,!s;'!u$0!yh'S3o!u$-o!s\,3!v--p!u'53!u'%3!v-'q!u-/3!u-14!u-4S3rQ!tq/B!sW'!wm25!tt+s!sS,!s;,tO2S3u!tk55!tk%5!tk'v!uS$s!u_&3uQ3v!t}/5!t}16!w,6uQ3gQ2|!tS,!#P='3w!~x$|!vd,2|Q3wO2S3x!th56!th%6!th'yO2S3z!tY,!s},{!t\&7!t\&S3|!#L6&}O2S3~O2Q2|Q2kQ2jQ!#PB$33Q3AQ3;O2S40Q3?O2f1Q2jQ!s3$g03?0S41!sI%!s[&2mf1!#dl$Q3=f!|t$Q3>f0i2L2H6pB212LpB0127O4O4i2M2H5!s6$Mi2N2H4!s2$Nf0O!s<%7Q3vQ2j!ux$~f<!t3$zQ3}Q3@Q3xQ3yf0O3Q3{f8!t8%|f0!t2$MS4!#w5$NO4O!s{%7f7O6i2O2H3!s6$Oi2P2H!sL%P!t?/lQ3jQ3pQ3qQ3r!s/$gQ2y!wo,!#Uo'4!wc%y!wo-yQ43O2S44!wo54!wo%4!wo&45O2S46!wo,!s},7!wo&5!wo'48!wo&49O2S4:O2Q2yQ3t!v8,1!v8,41!v8%!sC'w!wW,{Q!v4&P!v4+N!v&%!uv+PQ3q!s`$yQ4:f:!x[$6Q49Q3@Q44Q45!w7$47f6!w7$48!w7&!sn&!s~+Pf5O6!w>&>!s0&!#`I%p,3HflO5Q!#Nt0?JS4;f0Q2>!#N5$n9S4<!#7V'8Q2D!#F]+S4=O2!sB'4!#9N1O2S4>!vk+?!wd,4?!x3+Q!sH+!#K_6!sC$3:!s-$!#6@1!s_,!#K_%4;f!#;A$4Q!t}%1!ta$!tm%1!tm8O!#H`7!v%'Q!#u~$!#6a,2H!s:,2F!s2+!y]%@eQ4@!sf31!sf61!sf-!#<3%Q!#@l6f2!#@=/4AO3S4BO!#@=&!s1%!#@=04A!#@=Af3!#D5M!sU%!u644!u6-4!u602Zf5!sC-!s2%!uQ86!uQ1CO3S4D!uQ,D!uQ6C!uQC7!#B6G!sO%!tr+!#MP%j!tr69!tr1EO3S4F!tr,FO1S4G!tu4E!tuC:!tu1S4H!tx0S4IO2g03@k!tR2f5f1O4!~f$GQ4Ig03BF!tu4!z>-C!tq$Q2C!sK&O1!tc,e!sB%1e!sB-!sc3H!sc+:!sc4H!sc+!sB'!#gn+!u^';!wU3!yq,C!sR3<!x%4!tH%<!tH3!s^2=!xa5e!s>&!td%R!t>&2Zf>!zL%4!ss<?!yV8Q1hf!#3,-i2Q1zpB012Q!t,&!tA%!t,1f0!#5L%J!#4L%2Zf@O!#FF0!sk%f5!tY6>!y:3KO1!#qA$CQ!s2$1O6!zC$KO1ei2R2Ll!st$Ri2S2P!s2%S!$3I>T1apB212Tg03C`!y]4!#>Q$U2Jt!sq$Ui2V2P!s2%V!s}=!#9L$i2W2M!sR%W!tQ?X3Ets!tS$X!#Tr$i2Y2J!#;]$Yi2Z2P!s2%Z!sk21!t?5[2M!sR%[!sR=i2\2E!#V+$\!#4B7Q3[!~O1LO3S4M!~O,M!#4C5L!~LBQ3^!#4DAe!t[3!#uy+w!#s]H5!#px,4NO3S4O!#uw6vO!#uwB4PO3S4Q!uh,Q!uh6PO!#uwR4N!#uwJ6!#st-!u:$4OQ!#uuei2]1o!sc%]01!#]8$E0!$<d$]i2^1!#G0$^!yT%i2_1d!yY$12A!yY%12_12]f3f2!$GN$212AQ1Ug03E:!$8]02O6!x?'VO1S4R!vj&!s4%SQ1]O2S4T!#6k$4RQ4T!$9_$!s1&:Q!sJ$!s:&!s1$2jQ1W!s/$R!#gR$F`S4U!$=G'!#4~&!#A0$2V!#4$$2Q1D!s9+g03H?S4V!tS&Wg03IaS4XO2!#BM'!sQ'Q!sD$K@S4YO2Q1i!#D3&1Z<S4Zf0Q35O2Q35Q1I!#B'0!s4MQ1IO!#Io$!#6?&4V!uD<Q!u`-!uL2f0Q!u98f0Q!u30Q4Z!sl-!u6pfO!vN%LV!xs54U!w5$g03N0!y96!|K%!y-'[!s{$S4\eQ4\g03OJg03Pn!$Zb-!sc%Q2jg03RP!s@$!}_%!$YP%!$W\$KQ1:!#Xj$O2S4!z&$^O2S4_O2p,3HC0!ye$<Q4_f\!s1$EQ4^fT!s1$KQ4]fL!#J3%4!s$%fP!$BB%3!$Vi44`g03UO!ts61UO4S4a!{K&`Q4aQ1Wf0!s1':Q!$[c%Q1VO2S4b!#?_&@Q1A!$V|%!$ZT+!sC$!$X|$!sV$!s6$[!sY'4Q1C!$WW+S4c!s?$!#JE%!t_'g03Vm!#31$!yt%W!w>&d!#K@%!#=%&Q!#Ki%!#5J$Yg03XFO!s60YgO3S4e!#KO-!sq%f!tO&g!sp&4eQ4c!#4D+!#JB$h!u~&bQ4hf1Q!up&_!si&iQ!$X<%!v6&j!sT&i!sL$b!sL&kQ1c!s1&lQ!sJ$!t4%f0Q4kQ!s:$g03[HQ1Vf1fB!v_&d!|I$E!s_&mO2S4n!vb,4!#N7'O!#z;09!sW&oO2S4p!#Ex&qQ1dQ2DQ!sn%r!t/&4mQ1oQ4f!#oc,2S4s!xr$p!tS'ig011WQ38Q4og03\g!t/$O2O1S4t!#Oi$4tQ1oQ38g03^L!tN&ug03_l!~L,!vq,vO2S4w!th'xO2S4y!z7&nQ4y!va&!s1%:Q4qQ4x!s:&qQ4xg03aPQ1V!u~'[!#Cz$2n!s4'4Q4J!~K&0Q1IfL!}s,I!sR/1I!s+$4!$62$2oQ1nQ2on0112Q0003!#?w'!#@E&FQ2pQ1D!$5w%Q2q!v@$hQ2!{5&!#Vn$z!s<&4m!s7&{!w{+g03bh!v=&|!tY$g03dIS4}Q1V!w#%!#TV-~Q4~!#;m&!ud'|!xd-!s]+1oQ4oQ4u!w3/S50Q50!#<T-O2!$7o';!s+$<!uL$<!|M'!v\%!t+'S51!s<-iO3S52O2Q33Q51Q5!wt%zQ4{O2S53f0Q51!wI0!sa$f0!sv,!wX/N!wX0!uF+!w]9g03efS5!wm7A0003!wk,00S55!x1412A!s'$!x1-!t@%!x6-53f0O2S56!v<5f0O!uf$!uS8i!uN?i!z$=!uD-!u$,!uD&!t~'00!uAGi!u<'!u2;!$++41!#HU'Q4\Q4gQ2j!x9%fOf0O1g03fK!z|'g03g2S57Q4{Q4rO2Q!s1'Q4{f0!s'$i2`2L!#J[$`!#\B$rf5!s/%w!y<$sQ4v!sU&sQ4vf:f5!sC$p-0!v5%Q1uQ!$`p%Q1w!s7$!s+/!$`a$f2Q1xO4f2!s7'O4f1!s2,Q!$`y%!$_-X:Q25Q!$^A%!$`B'6Q!$5:'!|_%8Q!$`z%!#5#'3!$_U2!tLX!s{$35O2!tT$:!szg58g00B6Q24!st2g03gR!s_7f4O6O8O8O8Q2<Q2@!y^$!$Ui$!#3:$!{P%!#c$$5i2a4__p!#H^$a!x8-df0Q1of!$,#01dQ35f1!#<p&f3Q1DO3f5!#S[&1!$_t7!s+$a!y|$Q4fQ4mf3f7f:O!{O%6i2b2X!#IO$b!tU$Hi2c2X!to%c!#Pd'1!{c&!#Q8,212Ti2d2G!#K>$df0O1i2e1si2f1l!#Je%e!#Ky&f1112!$b{$e!#ew%!|m%HfQ!~L'5!#7{$59Q18O3Q2qg03h6!#8d%!~a$59Q!#3?-8!#3?-!$w\+3iM!#EO59f}f0O!wR%<O!#S=$<!#g>%!uq&!ue?!#Sw$g4Hml!s4%g!v;Eh2Vr!sR$hi2i2X!s2%ii2j2D!s2%j!#VRB!sF?!#4V$!wy%k3DC!sy%k!te=i2l4POST!sN$l!ui20!u;;m2Ed!s2$mf0O4i2n3Hbd!sc$ni2o3HJf!s3$o!#XmDp3HP!sS%p!#Xn>q4Hfin!tA$q!s+$!#R1/!v0Ci2r3HJ!s3%ri2s3Hmz!s3$si2t1V!sk$ti2u1X!s1$ui2v1!$I}$v!wSci2w3_!$i>%wi2x3Hs!#7x$x!v:Ey2Hm!s2$y!sREz2H!$`m$z!sRC!s+$H!sxE{3HD!v~%{!{<B;i2|3Hl!x5%|i2}2HQ!s2$}i2~2HS!s2$~o").
Qed.
End Slow.

Theorem slow_QZ : QZ_ARM 4 deflate_slow.
Proof.
  intros c0 s flush (HC0 & HDC & Hp & Hst & Hfl) Hm HQ Hlf _ _ _.
  apply (slow_QZ_at c0 s flush HC0 Hfl); [| exact HQ | exact Hlf].
  split; [exact HDC|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact Hm|]. split; [exact Hst | apply OUTLE_refl].
Qed.
