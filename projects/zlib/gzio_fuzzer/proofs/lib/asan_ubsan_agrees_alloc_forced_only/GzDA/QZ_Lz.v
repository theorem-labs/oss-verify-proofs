(* SPDX-License-Identifier: MIT *)
(** * GzDA.QZ_Lz: deflate_fast and deflate_slow keep [QZ] (K3's fast and slow arms)

    [fast_QZ : QZ_ARM 3 deflate_fast], [slow_QZ : QZ_ARM 4 deflate_slow].  The mode and last_flush do not move
    ([GzDA.AI_Lv], [AI_Sg], [AI_Lf]), so only qz_pq (and in slow mode qz_sl) need work.  PQ is a loop invariant:
    fill_window keeps strstart - block_start and sym_next, a tally moves strstart on by at least one past
    block_start, and a block flush clears sym_next.  In slow mode an empty lookahead leaves prev_length below
    MIN_MATCH: a match leaves it 0, and a literal or a deferred match with prev_length >= MIN_MATCH has a longer new
    match, which the kit's DX ([dx_slow]) bounds by the lookahead plus one. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  DeflateSafe FillWinModel FlushBlockModel RefDeflateRel RefDeflFastM RefDeflFast6 RefDeflSlow2 RefDeflSlow3
  RefDeflSlow6 RefDeflSafeF RefDeflSafeI1 RefDeflSafeI2 RefDeflSafeI4 RefDeflSafeI6 RefDeflSafeL1 RefDeflSafeL2
  RefDeflSafeL5 RefDeflSafeLF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import Br_qzd QZ_Arm AI_Gen AI_Lf AI_Lv AI_Sg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_QZ_Lz () := KReplay.lz_vm "##mCI99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00K!sD+4Init5Logic3and01I!sA72eq00C!u4};ds_strstartI!tj<!tP~e>ds_block_!tS$C56Stdlib6ZArith6BinInt1Z3add!v#~!v#$ym_nextK!x1?2!sD=8positive03!sKG1K!x`;!s@39Datatypes4list01I4!vD&9micromega:ZM!s1';!vY%!v?$!zO/!sr80K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!y#?!uq$1!vX<8B!uJ&C!yI@CZ!sT$Checker_sou!w5?bool!#4z3!sF31!t@A=!t@0C!y}<4find!}H@1!~u~@set_dyn_dtree_fc!t:~!t:+l!t:~!t:&<set!#5F'!t6~?set_pending_buf!t9q6ZIface7arr_set!#:D~ds!u=}!t84lit_bufsize!vOx5wrap8!t%x6wrap16!#=];6shiftr!#;fF2!w+~7!|q&K!t1~!t1$id!#4Nr!{[/g!{[~te=length_code_a!t7~8LITERALS!t2~4Freq!x]~!x]+!zu~e6d!wS$!#GK<subC!#=,:3fst!#=J<prod!#<9~e;set_!#:x&!u7<eqb!tR~:!#I\%en!#Jjq5Trees=tr_tally_dis!}Pr?FlushBlockModel:k_bi_flushI!xCA!#N|o4GzDA5QZ_Lz2FZ!t$z8keeps_!t-q!wk'8!vU'!zC=lt!zC~e<cs_avail_ou!#7e~7!#U2$m!#=~|32!}b~:!#BQ+!#4D~!#Ew,!#;$~set!wSv!t20!#H:/!yq~!#G51!t8~ate>cset!|=~!|=,!t8%tota!}O~!}O%cs_emit!}Ox9arr_slice!~V}64!#5u~cs!wL~!wL,Bds_match!yt%able!}S~?!t<+!#G{$!}S~!}S$rev!t8~!t8&<ds_lookahea!#B/{flush_bits!t0q9!u@&Lz=!t1%!#5#%".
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
Proof. ltac2:(KReplay.run1z (kr_t_QZ_Lz ()) [] "##:Ep%1p'2g0000S10g001[S11Q11g0029S12g002TS13!s9&nS14f2O1Q!s,%O3g004US15Q!sI'50S16!sI%!s,$O3S17!sD+6ZS18Q!s%$g0077S19f2O1g008^S1:g009<S1;O1O2Q1:Q!s058Q!sX%Q!sS%a!s?%1S1<O2S1=O3S1>O2g00:FS1?Q1!tx+2Q12Q17Q1>Q!s>&6!s>'1g00:`g00;@S1@!t\$;lQ!s0&<LQ11f1!sz$<jQ11!s<$=Hg00=lS1A!s8'>Wg00?6S1BQ1Bg00?VS1Cg00@6!t/%@aS1D!tF$!s+,g00A!s4%;O2S1Eg00AgS1F!s9$!uj'S1GO3Q!s'+g00BJ!sk'EQ!sS&<O2O3O4g00C1O7g00CQQ!tj&Q1C!u3$D3f0f2Q1?g00DeS1Hg00EES1IO2!we$!s6$ef0f2O2Q1IO3dg00FQ!tu%G0f1O3O4i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123!tx$!s+%!xr&f0!xT9!x^-f0!uT&pB1123f0Q19f3O1O1i247__arith!t<$4O4O4Q!zI'Q14g00GNg00I:g00JfS1Jg00LNS1KQ1JQ!s+'f2g00N9S1L!ua%OVS1M!yy%8g00Q@S1N!s5%!z7$!vj$RjS1Og00TES1Pf1O1O1O4O2S1Q!z`%Q1QO!x1-O2S1RQ!t/$Q1MQ1R!t'$Q1N!s1&9!s-$O2Q!s{$UaQ!s{%!{J%VAS1SQ!s%&!{S$!s$$2!tA'T!tA'T!tA3U!tA-U!tA,U!tA&U!tA&Q1Of0!u9,V!sv'V!sv3WQ!vB'VfS1XQ1Wg00XIS1Y!}P&8g00Yn!sI%[K!s~'3g00]4!xE/S1ZQ1P!sV%^XS1[Q1WQ1YQ1ZO3!tA-1O4S1\O2S1]!u@'XQ1]g00`8S1^!wP$a]Q1Pg00c?!vS,!sf,1S1_!t8%Q1[Q1]Q1^Q1_!t33O2S1`!#5&,!yZ-6Q!s@%!#4y%!s='9!s=&=O3O2O2e!z42c\S1aQ10!|c%d9!s1,YS1bQ1b!uf'\O3S1c!td$!uV+cQ1^O2Q!u/0c!u/:3S1dg00f@!ta$dO1g00f]!s0$O2!sF%e!uO<e!uO9e!uO;Q!uJ-hCf2f1f0O3O3S1f!t2<f!t29f!t2/i251lpB0125i261d!s1$6i271s!s1$7o").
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
  ltac2:(KReplay.run1z (kr_t_QZ_Lz ()) [] "##F}p%1p%2p'2g0000S10g00ieg00kNS11Q!s%-g001[S12Q12O2S13!s-&4!s-&5!s-&6!s-&7g00knS18g00EES19Q19g00mHg00:Fg00DeS1:Q19O2f0O7g002TS1;Q17Q!sZ$nhS1<f0O1O1Q18!s/$3Q1<f!s6$0g00f@S1=Q1:Q12g010ES1>g010bS1?g012JS1@!se%S1Ag013mS1Bg015IS1C!s?'DO2Q1AQ1Dn010!s#$2!u}%Eg00G0S1FO2S1G!t4$:Q!tl$g00d9S1HQ!u`$Q1HQ!uq$!s/$4!s/'3!s/'2!tl$02nS1I!si$0f0f2!s0%Q1=Q1Cg016oS1Jg018VS1Kg01::S1Lf2g006ZS1Mg01;eS1Nf2O1!uf%Q1>Q1?Q1@f2!u>%OQ1BQ1C!s5'PO2Q1OQ1P!uM3QO!wb$Rg01=OS1Sg01?9S1Tg01@cS1U!sy&g01BFS1V!u3%OVS1W!tK%!tR&QO4O2S1Xg01CeS1YQ!ts$EAS1ZQ1X!sH%2O1O2S1[g00c?S1\!u#$[!sB'!tU$]Q1\Q1CQ1]!s=+S1^O1Q1FO2Q1LQ1^!s1&^!u?-101!uM01S1_O1g0050S1`Q1_O1O4g01FiS1a!s5,HWS1b!s5,JBS1c!s5,KlS1d!s5&Q!xKOQ1If4O1Q1`f4!sc%a!s/'b!s/'c!s/'d!s/%S1eO3!xv%=!uy%!{<%!xI11!x:%f!xI&!s5&gO2Q1fQ1g!xI3hO2!vK&!zj,!u@S!z`'!wB$JQ1KQ1Lf3Q1MQ1Nf3!tq53!tb%i!tq&!s5&jO2Q1iQ1j!tq3kO2O2Q1SQ1TQ!z&%!sz$V!sz$W!s3%!t6&k!yx%lQ!ys$Q1ZQ1l!s>%!yn$Q!yf&!s:+2!s:&C!se'!yb$m!v0&m!yU1S1n!wx$Q1n!wy&!s0+b!s0+c!s0+d!s0+!y-R5!y-%5!y-'!s/&b!s/'c!s/'d!s/%!y'$3!x%[!wy+R!w%$[!vB'X!}&-!vB&2!|~-o!vB$S1p!v1&p!v1+p!v1+p!v1+p!v1+!s0&eO3e!u&]o!tC&o!tC+o!tC+o!tC+o!tC+o!tC,i201bn0112001!xF%i212b0pB2121!{g_!#7?$!{h,1!{h&!}[$h!{'41!{'/!s3$!sQ+!{'$q!{'-q!si'1O2S1r!wj'r!t$+O2S1s!#5n&s!s=+S1tO!#5n,t!s1&t!{?3u!vo&u!vo+u!vo+u!vo+u!vo+!s0&!{?R!|r$`!~N$!{?$!s/&b!s/'c!s/'d!s/%O3e!wp-001!wj18!w='Gf0!wH90!wH&0O1Q1E!wH40!wH/!s3$!sQ+!wH$v!wH-v!si'!wH$w!wH'w!t$+O2S1x!wH'x!s=+S1y!wH/y!s1&y!#:8>O1Q18f2O1O3e!ui$0i221K!s1$2!ut4=!#6]1g01MTS1z!#@;&{O1S1|!#6j$Q!s='O1S1}O2Q1|Q1}!#6o2~!ts&!sR$!vx8!sB+MQ1N!s{+S20Q1~!w,2{!w%+!sN+Q!sN%4O2S21!w&,2!uo$~!w&&2!#7T&22!s='2O2S23!w&&23!s=+S24!w&-24!s1%24!w&E0O1O3S25eQ25e!vx+g01O6!#Dr1ei231spB0123o").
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
  induction n as [|n IH]; intros s mi Hpl.
  - cbn [deflate_slow_insert]. cbn [Z.of_nat] in Hpl. repeat split; lia.
  - cbn [deflate_slow_insert]. cbv zeta.
    destruct (_ <=? mi); [unfold insert_string; cbn [fst] |]; dsred;
      (destruct (Z.eqb_spec (ds_prev_length s - 1) 0) as [Z0|Z0]; cbn [negb];
       [ dsred; repeat split; lia
       | match goal with |- context [deflate_slow_insert n ?x mi] =>
           destruct (IH x mi ltac:(dsred; lia)) as (A1 & A2 & A3 & A4 & A5) end;
         dsred in A2; dsred in A3; dsred in A4; dsred in A5; repeat split; lia ]).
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
  intros s H0. unfold st_slit.
  match goal with |- context [tr_tally_lit ?a ?b] =>
    pose proof (sb_tally_lit a b) as (E1 & E2 & E3); destruct (tr_tally_lit a b) as [s1 b1] eqn:Et end.
  assert (Eo : ds_match_available s1 = ds_match_available s /\ ds_match_length s1 = ds_match_length s
               /\ ds_prev_length s1 = ds_prev_length s).
  { apply (f_equal fst) in Et. cbn [fst] in Et. rewrite <- Et. unfold tr_tally_lit, set_Freq, sym_buf_set. cbn [fst set_tree_fc].
    dsred. repeat split; reflexivity. }
  cbn [fst] in E1, E2, E3 |- *. cbv zeta. destruct Eo as (O1 & O2 & O3).
  destruct b1.
  - destruct (fbo_facts s1 0) as (F1 & F2 & _ & F4 & F5 & F6 & _).
    generalize dependent (flush_block_only s1 0). intros X F1 F2 F4 F5 F6.
    destruct (cs_avail_out (ds_strm (set_lookahead (set_strstart X (ds_strstart X + 1)) (ds_lookahead X - 1))) =? 0);
      cbn [fst]; dsred; repeat split; lia.
  - destruct (cs_avail_out (ds_strm (set_lookahead (set_strstart s1 (ds_strstart s1 + 1)) (ds_lookahead s1 - 1))) =? 0);
      cbn [fst]; dsred; repeat split; lia.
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
    intros HS HQ Hlf. pose proof HS as (HDC & _ & Hp & Hm & Hst & _). pose proof HDC as [[D X] V].
    assert (Hmz : 0 <= lz_meas s0) by (unfold lz_meas; pose proof (df_look _ D); pose proof (sv_ain _ _ V); lia).
    assert (HJ0 : SLJ s0) by (intros E; exact (proj1 (qz_sl _ HQ Hm E))).
    pose proof (slow_q_loop (lz_fuel s0) s0 HS (lz_fuel_meas s0 Hmz) (qz_pq _ HQ) HJ0) as [LP LJ].
    pose proof (nm_slow_loop (lz_fuel s0) s0 flush) as NM.
    assert (Hfin : PQ (fst (deflate_slow s0 flush)) /\ SLJ (fst (deflate_slow s0 flush))
                   /\ (snd (deflate_slow s0 flush) = block_done -> ds_sym_next (fst (deflate_slow s0 flush)) = 0)).
    { rewrite deflate_slow_eq. destruct (deflate_slow_loop (lz_fuel s0) s0 flush) as [L [bs|]]; cbn [fst snd] in LP, LJ, NM |- *.
      - split; [exact LP|]. split; [exact LJ|]. rewrite (NM bs eq_refl). intros H; discriminate H.
      - cbv zeta.
        assert (E2 : let s2 := if negb (ds_match_available L =? 0) then break1_st L else L in
                     ds_match_available s2 = 0 /\ PQ s2 /\ SLJ s2).
        { cbv zeta. destruct (Z.eqb_spec (ds_match_available L) 0) as [M0|M0]; cbn [negb].
          - split; [exact M0|]. split; [exact LP | exact LJ].
          - unfold break1_st, slit1. cbv zeta. unfold PQ, SLJ in *. dsred.
            split; [reflexivity|]. split; [right; destruct LP as [[A _]|A]; [exfalso; exact (M0 A) | exact A] | exact LJ]. }
        cbv zeta in E2. destruct E2 as (M2 & P2 & J2).
        set (s2 := if negb (ds_match_available L =? 0) then break1_st L else L) in *. clearbody s2.
        assert (Ets : ds_match_available (tail_st s2) = 0 /\ PQ (tail_st s2) /\ SLJ (tail_st s2)) by (unfold tail_st, PQ, SLJ in *; dsred; tauto).
        destruct Ets as (Mt & Pt & Jt).
        split; [exact (pq_tail2 _ flush Mt Pt)|].
        split; [| apply bd_tail].
        destruct (pl_tail (tail_st s2) flush) as [Pl Ll]. unfold SLJ in *. rewrite Pl, Ll. exact Jt. }
    destruct Hfin as (HPf & HJf & Hbd). split; [| exact Hbd].
    assert (Ed : dmode (fst (deflate_slow s0 flush)) = 4) by (unfold dmode in *; rewrite lv_slow, sg_slow; exact Hm).
    destruct (slow_bf_spec FB_CALL_ok c0 s0 flush (conj HC0 (conj HDC (conj Hp (conj Hst Hfl)))) Hm) as [_ POST].
    unfold BFPOST in POST. cbv zeta in POST. destruct POST as (DCr & _). pose proof DCr as [[Dr Xr] Vr].
    destruct (dx_slow _ Xr Ed) as (Hml0 & _ & X3).
    constructor.
    - intros E. rewrite Ed in E. discriminate E.
    - intros [E|E]; rewrite Ed in E; discriminate E.
    - intros _ E. split; [exact (HJf E)|]. destruct (Z_lt_le_dec (ds_match_length (fst (deflate_slow s0 flush))) MIN_MATCH) as [Lt|Ge];
        [exact Lt | destruct (X3 Ge) as [X4 _]; unfold MIN_MATCH in Ge; lia].
    - exact HPf.
    - intros E. exfalso. rewrite lf_slow in E. exact (Hlf E).
  Qed.
End Slow.

Theorem slow_QZ : QZ_ARM 4 deflate_slow.
Proof.
  intros c0 s flush (HC0 & HDC & Hp & Hst & Hfl) Hm HQ Hlf _ _ _.
  apply (slow_QZ_at c0 s flush HC0 Hfl); [| exact HQ | exact Hlf].
  split; [exact HDC|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact Hm|]. split; [exact Hst | apply OUTLE_refl].
Qed.
