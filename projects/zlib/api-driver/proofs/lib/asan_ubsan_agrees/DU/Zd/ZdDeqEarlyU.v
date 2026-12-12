(*         (E1b(2) S6.2,           ): deflate() on a state whose window the driver's 14x guard calls bad
   (DslSpec.ZArmsD.dslp_window_bad), when the guard lets the call through (dslp_deflate_bad = false), returns before
   any compressor.
   - deflate_core_g in phases: deflate_core_g_front (front_spec_g: efl's RefDeflateHdr5.front_spec with the header
     record's states, f3g_spec);
   - the byte accounting of the header states (phi: the room the output has beyond pending and the bit buffer;
     f3g_acc: a header pass that completes had room for every byte it wrote);
   - the guard's soundness: bad_window_refused / guard_no_blocks (no FrontBlocks).
   Single-state premises at entry: acc (counter ranges) and gzp (the header record agrees with the header progress;
   vacuous under srep_def's di_live). Proof style: conversions of big model terms are done on the goal (on_hyp) and
   projections by rewriting (projdb), since the kernel re-checks hypothesis conversions over put_byte chains slowly. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz Deflate DeflateInvHash DeflateSetters DeflateParams DeflateApi2 DeflateGz.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import RefDeflateEnd1 RefDeflateHdr1 RefDeflateHdr2 RefDeflateHdr5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdDeqEarlyU () := KReplay.lz_vm "#$JZI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t4[2DU2Zd;ZdDeqEarlyU3accI47Corelib4Init5Logic2eq00!s@,7Numbers7BinNums1Z!tU^!uc@:ds_pendingK!tM?1!u,29Datatypes4prod!u3/!sF26option!u7n7!u7&C!wo'zlib_headerK!tuA1K!tuC2C!wf78eq_ind_r!wLy;ds_strstart!t0y8put_byteC56Stdlib6ZArith6BinInt1Z6shiftr!sF<3add!xs=bool00C!sF<negb!t%=eq!sC>lor!u'Bl!vRl6ZIface:Z_DEFLATED!tf=sub!wry9ds_w_bits!}I@2!sD=8positive!sKI3!w~<3or!w`?eb!w@s>Z_HUFFMAN_ONLY!|}~trategy!uT>t!xNz8ds_level!wbG1!uyzPRESET_DICT!|l=modulo!tPl9!tP&Lz=flush!#9p&!#:yyset_status!x6z!t/%rm!v_<4land!|1s6wrap32!uJzcs_adle!#;/y7!}0%m!x`zcset!u5r!zr,<!t#$32_ini!#=<y:BUSY_STATE!t/y>set_last_!}7$!#9V?3!#AbC1!{As4Z_OK!#GG73and00!|w<2le!tZ\!#Hu5phi!sun2hk!x<y9!|\$atus!v7<8eqb_spec!#CA;7reflect00K!#Cd@1!#N,x5cstrm!#LNz;ds_bi_valid!t0yC!#MX+_buf_size!t8y<cs_avail_out!{q>!sB=3pow!xT=list02I4!sc&9micromega:ZM!s1';!sx%!uJ$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB!#R{=!sF$!vF76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKin!#P+=uni!t\?4kind!wX8!t|34K!t|L!su77EnvRing5PExpr!zRF3Op2!spG!y8>!ur$!uRG5!t\I3!sqF3!u$E3!t<I5!spE7!#?+=N02!yK<8B!t}&!sH6!}@-CZ!sT$Checker_soundK!#>a62eq01!srA=!sr0!sR6!|J&4fi!#I-]!#>@4Gpj!#7`+_!#E|e!t15:pb!#Mec!s|55pb_b!#ABn7pb!#;h`!sy5?pj!#<o'!#Jz_!t%5<pj!sy$!s~s@pj!#?|'!t&sH!v,-!#?v&!t2sA!w90!#Sh_!t'5>!w;,!t$rB!w=1!t+rJ!w?9!t4r!|O$!x<q7fin_accC9!syZ7DslSpec6ZArmsD>dslp_bi!#h?$!#Ysy;!#G3'in!#H=yds_lookahea!#9h83a!#@E9!#;h14!wsnF!#9A'in!#9@x7pb!un$!#36q!vi+!#6Kv!|u%!||uC!u/2!t,$!xy8not!#SFA2!tfn;!~d%!#s7p!#vV3gzip!#vV%!t3l!#_6+:crc!#_4~e7OS_CODE!w>n=pj!#l%$!{'y!#nQ$!t&s8pb!u'%!z?u!t~$!#[^k8GzH!z+$9gz!z6&!#[^z9ds_gzhead!{@tGzE!|O6_!#oLy;set_gzindexC!wOt8gzh_hcrc!vDv;crc!#r`s!yY/h_extra!v4ztext!t%zname!t%u;gzh_commen!u/{ti!u/w6gzh_os!t#u=!y:+_le!#Dty;EXTRA!#r2~:ds!~_+!#@%67f_equal!sC86!$4G$!#8hmF!#Lu,!~@g!t05G!#O,-!t1yH!#C~/!t2yO!#P>6!uE}!#\n,!w\|!#K_+!t1xB!vP-!#;9b!t+5?!#Vv&!t%uC!zp/!t,uBpj!s|'!t+vD!{r0!t-uK!{n7!t5uA!vC-!#O/=5proj2!#v@;7eqb_neq".
Local Open Scope Z_scope.

(** bi_flush moves [dslp_bit_bytes bi_valid] whole bytes of the bit buffer into pending *)
Lemma bi_flush_counts : forall s, 0 <= ds_bi_valid s <= 16 ->
  ds_pending (bi_flush s) = ds_pending s + dslp_bit_bytes (ds_bi_valid s)
  /\ 0 <= ds_bi_valid (bi_flush s) < 8
  /\ cs_avail_out (ds_strm (bi_flush s)) = cs_avail_out (ds_strm s)
  /\ cs_avail_in (ds_strm (bi_flush s)) = cs_avail_in (ds_strm s)
  /\ ds_status (bi_flush s) = ds_status s /\ ds_lookahead (bi_flush s) = ds_lookahead s.
Proof.
  intros s Hb. unfold bi_flush, dslp_bit_bytes.
  destruct (Z.eqb_spec (ds_bi_valid s) 16) as [E16 | N16].
  - unfold put_short, put_byte. cbn. rewrite E16. cbn. repeat split; lia.
  - destruct (Z.leb_spec 8 (ds_bi_valid s)) as [L8 | L8].
    + unfold put_byte. cbn. destruct (Z.leb_spec 16 (ds_bi_valid s)); [lia |].
      destruct (Z.leb_spec 8 (ds_bi_valid s)); [| lia]. repeat split; lia.
    + destruct (Z.leb_spec 16 (ds_bi_valid s)); [lia |]. destruct (Z.leb_spec 8 (ds_bi_valid s)); [lia |].
      repeat split; lia.
Qed.

(** flush_pending emits [min avail_out (pending + bit bytes)] bytes; the stream's input, the status and the
    lookahead stay *)
Lemma flush_pending_counts : forall s, 0 <= ds_bi_valid s <= 16 -> 0 <= ds_pending s ->
  0 <= cs_avail_out (ds_strm s) -> ds_pending s + 2 < 2 ^ 32 ->
  let n := Z.min (cs_avail_out (ds_strm s)) (ds_pending s + dslp_bit_bytes (ds_bi_valid s)) in
  ds_pending (flush_pending s) = ds_pending s + dslp_bit_bytes (ds_bi_valid s) - n
  /\ cs_avail_out (ds_strm (flush_pending s)) = cs_avail_out (ds_strm s) - n
  /\ cs_avail_in (ds_strm (flush_pending s)) = cs_avail_in (ds_strm s)
  /\ ds_status (flush_pending s) = ds_status s /\ ds_lookahead (flush_pending s) = ds_lookahead s
  /\ 0 <= ds_bi_valid (flush_pending s) < 8.
Proof.
  intros s Hb Hp Ho Hw n.
  pose proof (bi_flush_counts s Hb) as (P1 & B1 & O1 & I1 & S1 & L1).
  assert (BB : 0 <= dslp_bit_bytes (ds_bi_valid s) <= 2) by (unfold dslp_bit_bytes; repeat destruct (_ <=? _); lia).
  unfold flush_pending, tr_flush_bits. set (t := bi_flush s) in *.
  assert (W : wrap32 (ds_pending t) = ds_pending t)
    by (unfold wrap32; change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; rewrite Z.mod_small; lia).
  rewrite W. subst n.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm t)) (ds_pending t)) as [LT | GE].
  - destruct (Z.eqb_spec (cs_avail_out (ds_strm t)) 0) as [Z0 | NZ].
    + repeat split; lia.
    + unfold cs_emit. cbn. destruct (Z.eqb_spec (ds_pending t - cs_avail_out (ds_strm t)) 0); cbn; repeat split; lia.
  - destruct (Z.eqb_spec (ds_pending t) 0) as [Z0 | NZ].
    + repeat split; lia.
    + unfold cs_emit. cbn. destruct (Z.eqb_spec (ds_pending t - ds_pending t) 0); [| lia]. cbn. repeat split; lia.
Qed.

(* ===================================================================== *)
(** ** deflate_core_g in phases *)
(* ===================================================================== *)

(** the header states of one call (deflate_core_g between the pending flush and deflate_blocks) *)
(** the COMMENT, NAME and EXTRA states onward (each passes a state it does not own through unchanged) *)
Definition from_comment (gzh : gz_header) (s : deflate_state) : deflate_state * option Z :=
  let '(s, r) := deflate_comment_state gzh s in
  match r with Some rc => (s, Some rc) | None => deflate_hcrc_state gzh s end.
Definition from_name (gzh : gz_header) (s : deflate_state) : deflate_state * option Z :=
  let '(s, r) := deflate_name_state gzh s in
  match r with Some rc => (s, Some rc) | None => from_comment gzh s end.
Definition from_extra (gzh : gz_header) (s : deflate_state) : deflate_state * option Z :=
  let '(s, r) := deflate_extra_state gzh s in
  match r with Some rc => (s, Some rc) | None => from_name gzh s end.

Definition f3g_spec (gzh : gz_header) (s : deflate_state) : deflate_state * option Z :=
  let s := if Z.eqb (ds_status s) INIT_STATE && Z.eqb (ds_wrap s) 0 then set_status s BUSY_STATE else s in
  let '(s, r) := if Z.eqb (ds_status s) INIT_STATE then deflate_zlib_header s else (s, None) in
  match r with Some rc => (s, Some rc) | None =>
  let '(s, r) := if Z.eqb (ds_status s) GZIP_STATE then deflate_gzip_header_g gzh s else (s, None) in
  match r with Some rc => (s, Some rc) | None =>
  from_extra gzh s
  end end.

(** efl's front_spec with [f3g_spec] for the header *)
Definition front_spec_g (gzh : gz_header) (s : deflate_state) (flush : Z) : front_out :=
  match f1_spec s flush with
  | Some (s', rc) => FrontRet s' rc
  | None =>
    match f2_spec s flush with
    | F2Ret s' rc => FrontRet s' rc
    | F2Fin s' => blocks_or_idle s' flush
    | F2Hdr s' =>
      match f3g_spec gzh s' with
      | (s'', Some rc) => FrontRet s'' rc
      | (s'', None) => blocks_or_idle s'' flush
      end
    end
  end.

Lemma extra_other : forall gzh s, ds_status s <> EXTRA_STATE -> deflate_extra_state gzh s = (s, None).
Proof. intros gzh s H. unfold deflate_extra_state. destruct (Z.eqb_spec (ds_status s) EXTRA_STATE); [contradiction | reflexivity]. Qed.
Lemma name_other : forall gzh s, ds_status s <> NAME_STATE -> deflate_name_state gzh s = (s, None).
Proof. intros gzh s H. unfold deflate_name_state. destruct (Z.eqb_spec (ds_status s) NAME_STATE); [contradiction | reflexivity]. Qed.
Lemma comment_other : forall gzh s, ds_status s <> COMMENT_STATE -> deflate_comment_state gzh s = (s, None).
Proof. intros gzh s H. unfold deflate_comment_state. destruct (Z.eqb_spec (ds_status s) COMMENT_STATE); [contradiction | reflexivity]. Qed.
Lemma hcrc_other : forall gzh s, ds_status s <> HCRC_STATE -> deflate_hcrc_state gzh s = (s, None).
Proof. intros gzh s H. unfold deflate_hcrc_state. destruct (Z.eqb_spec (ds_status s) HCRC_STATE); [contradiction | reflexivity]. Qed.

(** a status none of the header states own passes f3g_spec unchanged *)
Lemma f3g_other : forall gzh s, ds_status s <> INIT_STATE -> ds_status s <> GZIP_STATE -> ds_status s <> EXTRA_STATE ->
  ds_status s <> NAME_STATE -> ds_status s <> COMMENT_STATE -> ds_status s <> HCRC_STATE -> f3g_spec gzh s = (s, None).
Proof.
  intros gzh s H1 H2 H3 H4 H5 H6. unfold f3g_spec, from_extra, from_name, from_comment.
  rewrite (proj2 (Z.eqb_neq _ _) H1). cbv beta iota zeta delta [andb].
  rewrite (proj2 (Z.eqb_neq _ _) H1). cbv beta iota zeta.
  rewrite (proj2 (Z.eqb_neq _ _) H2). cbv beta iota zeta.
  rewrite (extra_other gzh s H3), (name_other gzh s H4), (comment_other gzh s H5), (hcrc_other gzh s H6). reflexivity.
Qed.

Local Ltac tail_g flush s2 :=
  unfold blocks_or_idle, core_tail; rewrite (deflate_blocks_eq s2 flush);
  destruct (blocks_cond s2 flush); [destruct (blocks_body s2 flush) as [s3 [rc|]]; reflexivity|];
  unfold Z_NO_FLUSH, Z_FINISH; destruct (Z.eqb_spec flush 0) as [->|NZ]; reflexivity.

(* each step reduces the matches its destruct left on constructors before looking for the next scrutinee; a stage's
   option result is split before any pair, so the two sides' copies of a stage reduce together *)
Local Ltac stages_g flush :=
  repeat (cbv beta iota zeta; match goal with
  | |- context [match ?x with Some _ => _ | None => _ end] => is_var x; destruct x
  | |- context [match ?x with (_, _) => _ end] =>
      lazymatch x with
      | deflate_blocks _ _ => fail
      | (_, _) => fail
      | _ => let a := fresh "a" in let b := fresh "b" in destruct x as [a b]
      end
  | |- context [if ?b then _ else _] =>
      lazymatch b with context [flush] => fail | true => fail | false => fail | _ => destruct b end
  end).

Theorem deflate_core_g_front : forall gzh s flush,
  deflate_core_g gzh s flush =
    match front_spec_g gzh s flush with
    | FrontRet s' rc => (s', rc)
    | FrontBlocks s' => let '(s2, r) := blocks_body s' flush in
                        match r with Some rc => (s2, rc) | None => core_tail s2 flush end
    | FrontIdle s' => core_tail s' flush
    end.
Proof.
  intros gzh s flush. unfold deflate_core_g, front_spec_g, f1_spec, f2_spec.
  destruct (deflateStateCheck s || (Z_BLOCK <? flush) || (flush <? 0)); [reflexivity|].
  destruct ((ds_status s =? FINISH_STATE) && negb (flush =? Z_FINISH)); [reflexivity|].
  destruct (cs_avail_out (ds_strm s) =? 0); [reflexivity|].
  cbv beta iota zeta.
  Local Ltac fin_ne E6 :=
    rewrite E6; unfold FINISH_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE; lia.
  Local Ltac cont_g flush s0 :=
    destruct ((ds_status s0 =? FINISH_STATE) && negb (cs_avail_in (ds_strm s0) =? 0)); [unfold err_return; reflexivity|];
    cbv beta iota zeta;
    destruct (Z.eqb_spec (ds_status s0) FINISH_STATE) as [E6|E6];
    [ assert (I0 : (ds_status s0 =? INIT_STATE) = false) by (rewrite E6; reflexivity);
      assert (G0 : (ds_status s0 =? GZIP_STATE) = false) by (rewrite E6; reflexivity);
      assert (F0 : (ds_status s0 =? FINISH_STATE) = true) by (rewrite E6; reflexivity);
      rewrite ?F0, ?I0; cbv beta iota zeta delta [andb]; rewrite ?I0, ?G0; cbv beta iota zeta;
      rewrite ?G0; cbv beta iota zeta;
      rewrite (extra_other _ s0) by fin_ne E6; cbv beta iota zeta;
      rewrite (name_other _ s0) by fin_ne E6; cbv beta iota zeta;
      rewrite (comment_other _ s0) by fin_ne E6; cbv beta iota zeta;
      rewrite (hcrc_other _ s0) by fin_ne E6; cbv beta iota zeta;
      tail_g flush s0
    | unfold f3g_spec, from_extra, from_name, from_comment; cbv beta iota zeta; stages_g flush; cbv beta iota zeta;
      first [reflexivity | match goal with |- context [deflate_blocks ?x flush] => tail_g flush x end] ].
  destruct (negb (ds_pending (set_last_flush s flush) =? 0)).
  - destruct (cs_avail_out (ds_strm (flush_pending (set_last_flush s flush))) =? 0); [reflexivity|].
    cbv beta iota zeta.
    set (s0 := flush_pending (set_last_flush s flush)). clearbody s0. cont_g flush s0.
  - destruct ((cs_avail_in (ds_strm (set_last_flush s flush)) =? 0) && (RANK flush <=? RANK (ds_last_flush s)) && negb (flush =? Z_FINISH));
      [unfold err_return; reflexivity|].
    cbv beta iota zeta.
    set (s0 := set_last_flush s flush). clearbody s0. cont_g flush s0.
Qed.

(* ===================================================================== *)
(** ** The header states' byte accounting *)
(* ===================================================================== *)

(** the room the output has beyond what pending and the bit buffer hold *)
Definition phi (s : deflate_state) : Z := cs_avail_out (ds_strm s) - ds_pending s - dslp_bit_bytes (ds_bi_valid s).

(** the ranges the accounting keeps *)
Definition acc (s : deflate_state) : Prop :=
  0 <= ds_bi_valid s <= 16 /\ 0 <= ds_pending s <= ds_pending_buf_size s /\ 0 <= cs_avail_out (ds_strm s)
  /\ 16 <= ds_pending_buf_size s /\ ds_pending_buf_size s + 4 < 2 ^ 32.

(** what a header state ends with besides the counts: the input count, the lookahead *)
Definition hk (s : deflate_state) : Z * Z := (cs_avail_in (ds_strm s), ds_lookahead s).

(** put_byte, by projection (rewrite lemmas: unfolding put_byte copies its state) *)
Lemma pb_pending : forall s c, ds_pending (put_byte s c) = ds_pending s + 1. Proof. intros; reflexivity. Qed.
Lemma pb_strm : forall s c, ds_strm (put_byte s c) = ds_strm s. Proof. intros; reflexivity. Qed.
Lemma pb_bi : forall s c, ds_bi_valid (put_byte s c) = ds_bi_valid s. Proof. intros; reflexivity. Qed.
Lemma pb_status : forall s c, ds_status (put_byte s c) = ds_status s. Proof. intros; reflexivity. Qed.
Lemma pb_gzindex : forall s c, ds_gzindex (put_byte s c) = ds_gzindex s. Proof. intros; reflexivity. Qed.
Lemma pb_strstart : forall s c, ds_strstart (put_byte s c) = ds_strstart s. Proof. intros; reflexivity. Qed.
Lemma pb_gzhead : forall s c, ds_gzhead (put_byte s c) = ds_gzhead s. Proof. intros; reflexivity. Qed.
Lemma pb_wrap : forall s c, ds_wrap (put_byte s c) = ds_wrap s. Proof. intros; reflexivity. Qed.
Lemma pb_look : forall s c, ds_lookahead (put_byte s c) = ds_lookahead s. Proof. intros; reflexivity. Qed.
Lemma pb_size : forall s c, ds_pending_buf_size (put_byte s c) = ds_pending_buf_size s. Proof. intros; reflexivity. Qed.
Lemma pb_level : forall s c, ds_level (put_byte s c) = ds_level s. Proof. intros; reflexivity. Qed.
Lemma pb_strategy : forall s c, ds_strategy (put_byte s c) = ds_strategy s. Proof. intros; reflexivity. Qed.

(** projections through the setters by cbn: only for goals over a plain variable state (the kernel re-checks a cbn step
    as a conversion, and over a put_byte chain that conversion compares whole records: minutes at Qed) *)
Ltac proj_cbn :=
  repeat progress (
    cbn [ds_pending ds_strm ds_bi_valid ds_status ds_gzindex ds_strstart ds_gzhead ds_wrap ds_lookahead
         ds_pending_buf_size ds_level ds_strategy cs_avail_out cs_avail_in
         set_status set_gzindex set_last_flush set_pending set_pending_buf set_strm cset_adler crc_pending copy_extra];
    rewrite ?pb_pending, ?pb_strm, ?pb_bi, ?pb_status, ?pb_gzindex, ?pb_strstart, ?pb_gzhead, ?pb_wrap, ?pb_look,
      ?pb_size, ?pb_level, ?pb_strategy).

(** projections through the setters and header helpers, as rewrite lemmas (projdb) *)
Lemma pj_pending_status : forall s v, ds_pending (set_status s v) = ds_pending s. Proof. intros; reflexivity. Qed.
Lemma pj_strm_status : forall s v, ds_strm (set_status s v) = ds_strm s. Proof. intros; reflexivity. Qed.
Lemma pj_bi_valid_status : forall s v, ds_bi_valid (set_status s v) = ds_bi_valid s. Proof. intros; reflexivity. Qed.
Lemma pj_status_status : forall s v, ds_status (set_status s v) = v. Proof. intros; reflexivity. Qed.
Lemma pj_gzindex_status : forall s v, ds_gzindex (set_status s v) = ds_gzindex s. Proof. intros; reflexivity. Qed.
Lemma pj_strstart_status : forall s v, ds_strstart (set_status s v) = ds_strstart s. Proof. intros; reflexivity. Qed.
Lemma pj_gzhead_status : forall s v, ds_gzhead (set_status s v) = ds_gzhead s. Proof. intros; reflexivity. Qed.
Lemma pj_wrap_status : forall s v, ds_wrap (set_status s v) = ds_wrap s. Proof. intros; reflexivity. Qed.
Lemma pj_lookahead_status : forall s v, ds_lookahead (set_status s v) = ds_lookahead s. Proof. intros; reflexivity. Qed.
Lemma pj_pending_buf_size_status : forall s v, ds_pending_buf_size (set_status s v) = ds_pending_buf_size s. Proof. intros; reflexivity. Qed.
Lemma pj_level_status : forall s v, ds_level (set_status s v) = ds_level s. Proof. intros; reflexivity. Qed.
Lemma pj_strategy_status : forall s v, ds_strategy (set_status s v) = ds_strategy s. Proof. intros; reflexivity. Qed.
Lemma pj_pending_gzindex : forall s v, ds_pending (set_gzindex s v) = ds_pending s. Proof. intros; reflexivity. Qed.
Lemma pj_strm_gzindex : forall s v, ds_strm (set_gzindex s v) = ds_strm s. Proof. intros; reflexivity. Qed.
Lemma pj_bi_valid_gzindex : forall s v, ds_bi_valid (set_gzindex s v) = ds_bi_valid s. Proof. intros; reflexivity. Qed.
Lemma pj_status_gzindex : forall s v, ds_status (set_gzindex s v) = ds_status s. Proof. intros; reflexivity. Qed.
Lemma pj_gzindex_gzindex : forall s v, ds_gzindex (set_gzindex s v) = v. Proof. intros; reflexivity. Qed.
Lemma pj_strstart_gzindex : forall s v, ds_strstart (set_gzindex s v) = ds_strstart s. Proof. intros; reflexivity. Qed.
Lemma pj_gzhead_gzindex : forall s v, ds_gzhead (set_gzindex s v) = ds_gzhead s. Proof. intros; reflexivity. Qed.
Lemma pj_wrap_gzindex : forall s v, ds_wrap (set_gzindex s v) = ds_wrap s. Proof. intros; reflexivity. Qed.
Lemma pj_lookahead_gzindex : forall s v, ds_lookahead (set_gzindex s v) = ds_lookahead s. Proof. intros; reflexivity. Qed.
Lemma pj_pending_buf_size_gzindex : forall s v, ds_pending_buf_size (set_gzindex s v) = ds_pending_buf_size s. Proof. intros; reflexivity. Qed.
Lemma pj_level_gzindex : forall s v, ds_level (set_gzindex s v) = ds_level s. Proof. intros; reflexivity. Qed.
Lemma pj_strategy_gzindex : forall s v, ds_strategy (set_gzindex s v) = ds_strategy s. Proof. intros; reflexivity. Qed.
Lemma pj_pending_last_flush : forall s v, ds_pending (set_last_flush s v) = ds_pending s. Proof. intros; reflexivity. Qed.
Lemma pj_strm_last_flush : forall s v, ds_strm (set_last_flush s v) = ds_strm s. Proof. intros; reflexivity. Qed.
Lemma pj_bi_valid_last_flush : forall s v, ds_bi_valid (set_last_flush s v) = ds_bi_valid s. Proof. intros; reflexivity. Qed.
Lemma pj_status_last_flush : forall s v, ds_status (set_last_flush s v) = ds_status s. Proof. intros; reflexivity. Qed.
Lemma pj_gzindex_last_flush : forall s v, ds_gzindex (set_last_flush s v) = ds_gzindex s. Proof. intros; reflexivity. Qed.
Lemma pj_strstart_last_flush : forall s v, ds_strstart (set_last_flush s v) = ds_strstart s. Proof. intros; reflexivity. Qed.
Lemma pj_gzhead_last_flush : forall s v, ds_gzhead (set_last_flush s v) = ds_gzhead s. Proof. intros; reflexivity. Qed.
Lemma pj_wrap_last_flush : forall s v, ds_wrap (set_last_flush s v) = ds_wrap s. Proof. intros; reflexivity. Qed.
Lemma pj_lookahead_last_flush : forall s v, ds_lookahead (set_last_flush s v) = ds_lookahead s. Proof. intros; reflexivity. Qed.
Lemma pj_pending_buf_size_last_flush : forall s v, ds_pending_buf_size (set_last_flush s v) = ds_pending_buf_size s. Proof. intros; reflexivity. Qed.
Lemma pj_level_last_flush : forall s v, ds_level (set_last_flush s v) = ds_level s. Proof. intros; reflexivity. Qed.
Lemma pj_strategy_last_flush : forall s v, ds_strategy (set_last_flush s v) = ds_strategy s. Proof. intros; reflexivity. Qed.
Lemma pj_pending_pending : forall s v, ds_pending (set_pending s v) = v. Proof. intros; reflexivity. Qed.
Lemma pj_strm_pending : forall s v, ds_strm (set_pending s v) = ds_strm s. Proof. intros; reflexivity. Qed.
Lemma pj_bi_valid_pending : forall s v, ds_bi_valid (set_pending s v) = ds_bi_valid s. Proof. intros; reflexivity. Qed.
Lemma pj_status_pending : forall s v, ds_status (set_pending s v) = ds_status s. Proof. intros; reflexivity. Qed.
Lemma pj_gzindex_pending : forall s v, ds_gzindex (set_pending s v) = ds_gzindex s. Proof. intros; reflexivity. Qed.
Lemma pj_strstart_pending : forall s v, ds_strstart (set_pending s v) = ds_strstart s. Proof. intros; reflexivity. Qed.
Lemma pj_gzhead_pending : forall s v, ds_gzhead (set_pending s v) = ds_gzhead s. Proof. intros; reflexivity. Qed.
Lemma pj_wrap_pending : forall s v, ds_wrap (set_pending s v) = ds_wrap s. Proof. intros; reflexivity. Qed.
Lemma pj_lookahead_pending : forall s v, ds_lookahead (set_pending s v) = ds_lookahead s. Proof. intros; reflexivity. Qed.
Lemma pj_pending_buf_size_pending : forall s v, ds_pending_buf_size (set_pending s v) = ds_pending_buf_size s. Proof. intros; reflexivity. Qed.
Lemma pj_level_pending : forall s v, ds_level (set_pending s v) = ds_level s. Proof. intros; reflexivity. Qed.
Lemma pj_strategy_pending : forall s v, ds_strategy (set_pending s v) = ds_strategy s. Proof. intros; reflexivity. Qed.
Lemma pj_pending_pending_buf : forall s v, ds_pending (set_pending_buf s v) = ds_pending s. Proof. intros; reflexivity. Qed.
Lemma pj_strm_pending_buf : forall s v, ds_strm (set_pending_buf s v) = ds_strm s. Proof. intros; reflexivity. Qed.
Lemma pj_bi_valid_pending_buf : forall s v, ds_bi_valid (set_pending_buf s v) = ds_bi_valid s. Proof. intros; reflexivity. Qed.
Lemma pj_status_pending_buf : forall s v, ds_status (set_pending_buf s v) = ds_status s. Proof. intros; reflexivity. Qed.
Lemma pj_gzindex_pending_buf : forall s v, ds_gzindex (set_pending_buf s v) = ds_gzindex s. Proof. intros; reflexivity. Qed.
Lemma pj_strstart_pending_buf : forall s v, ds_strstart (set_pending_buf s v) = ds_strstart s. Proof. intros; reflexivity. Qed.
Lemma pj_gzhead_pending_buf : forall s v, ds_gzhead (set_pending_buf s v) = ds_gzhead s. Proof. intros; reflexivity. Qed.
Lemma pj_wrap_pending_buf : forall s v, ds_wrap (set_pending_buf s v) = ds_wrap s. Proof. intros; reflexivity. Qed.
Lemma pj_lookahead_pending_buf : forall s v, ds_lookahead (set_pending_buf s v) = ds_lookahead s. Proof. intros; reflexivity. Qed.
Lemma pj_pending_buf_size_pending_buf : forall s v, ds_pending_buf_size (set_pending_buf s v) = ds_pending_buf_size s. Proof. intros; reflexivity. Qed.
Lemma pj_level_pending_buf : forall s v, ds_level (set_pending_buf s v) = ds_level s. Proof. intros; reflexivity. Qed.
Lemma pj_strategy_pending_buf : forall s v, ds_strategy (set_pending_buf s v) = ds_strategy s. Proof. intros; reflexivity. Qed.
Lemma pj_pending_strm : forall s v, ds_pending (set_strm s v) = ds_pending s. Proof. intros; reflexivity. Qed.
Lemma pj_strm_strm : forall s v, ds_strm (set_strm s v) = v. Proof. intros; reflexivity. Qed.
Lemma pj_bi_valid_strm : forall s v, ds_bi_valid (set_strm s v) = ds_bi_valid s. Proof. intros; reflexivity. Qed.
Lemma pj_status_strm : forall s v, ds_status (set_strm s v) = ds_status s. Proof. intros; reflexivity. Qed.
Lemma pj_gzindex_strm : forall s v, ds_gzindex (set_strm s v) = ds_gzindex s. Proof. intros; reflexivity. Qed.
Lemma pj_strstart_strm : forall s v, ds_strstart (set_strm s v) = ds_strstart s. Proof. intros; reflexivity. Qed.
Lemma pj_gzhead_strm : forall s v, ds_gzhead (set_strm s v) = ds_gzhead s. Proof. intros; reflexivity. Qed.
Lemma pj_wrap_strm : forall s v, ds_wrap (set_strm s v) = ds_wrap s. Proof. intros; reflexivity. Qed.
Lemma pj_lookahead_strm : forall s v, ds_lookahead (set_strm s v) = ds_lookahead s. Proof. intros; reflexivity. Qed.
Lemma pj_pending_buf_size_strm : forall s v, ds_pending_buf_size (set_strm s v) = ds_pending_buf_size s. Proof. intros; reflexivity. Qed.
Lemma pj_level_strm : forall s v, ds_level (set_strm s v) = ds_level s. Proof. intros; reflexivity. Qed.
Lemma pj_strategy_strm : forall s v, ds_strategy (set_strm s v) = ds_strategy s. Proof. intros; reflexivity. Qed.
Lemma pj_pending_copy_extra : forall gzh s k, ds_pending (copy_extra gzh s k) = ds_pending s. Proof. intros; reflexivity. Qed.
Lemma pj_pending_crc_pending : forall s b, ds_pending (crc_pending s b) = ds_pending s. Proof. intros; reflexivity. Qed.
Lemma pj_strm_copy_extra : forall gzh s k, ds_strm (copy_extra gzh s k) = ds_strm s. Proof. intros; reflexivity. Qed.
Lemma pj_bi_valid_copy_extra : forall gzh s k, ds_bi_valid (copy_extra gzh s k) = ds_bi_valid s. Proof. intros; reflexivity. Qed.
Lemma pj_bi_valid_crc_pending : forall s b, ds_bi_valid (crc_pending s b) = ds_bi_valid s. Proof. intros; reflexivity. Qed.
Lemma pj_status_copy_extra : forall gzh s k, ds_status (copy_extra gzh s k) = ds_status s. Proof. intros; reflexivity. Qed.
Lemma pj_status_crc_pending : forall s b, ds_status (crc_pending s b) = ds_status s. Proof. intros; reflexivity. Qed.
Lemma pj_gzindex_copy_extra : forall gzh s k, ds_gzindex (copy_extra gzh s k) = ds_gzindex s. Proof. intros; reflexivity. Qed.
Lemma pj_gzindex_crc_pending : forall s b, ds_gzindex (crc_pending s b) = ds_gzindex s. Proof. intros; reflexivity. Qed.
Lemma pj_strstart_copy_extra : forall gzh s k, ds_strstart (copy_extra gzh s k) = ds_strstart s. Proof. intros; reflexivity. Qed.
Lemma pj_strstart_crc_pending : forall s b, ds_strstart (crc_pending s b) = ds_strstart s. Proof. intros; reflexivity. Qed.
Lemma pj_gzhead_copy_extra : forall gzh s k, ds_gzhead (copy_extra gzh s k) = ds_gzhead s. Proof. intros; reflexivity. Qed.
Lemma pj_gzhead_crc_pending : forall s b, ds_gzhead (crc_pending s b) = ds_gzhead s. Proof. intros; reflexivity. Qed.
Lemma pj_wrap_copy_extra : forall gzh s k, ds_wrap (copy_extra gzh s k) = ds_wrap s. Proof. intros; reflexivity. Qed.
Lemma pj_wrap_crc_pending : forall s b, ds_wrap (crc_pending s b) = ds_wrap s. Proof. intros; reflexivity. Qed.
Lemma pj_lookahead_copy_extra : forall gzh s k, ds_lookahead (copy_extra gzh s k) = ds_lookahead s. Proof. intros; reflexivity. Qed.
Lemma pj_lookahead_crc_pending : forall s b, ds_lookahead (crc_pending s b) = ds_lookahead s. Proof. intros; reflexivity. Qed.
Lemma pj_pending_buf_size_copy_extra : forall gzh s k, ds_pending_buf_size (copy_extra gzh s k) = ds_pending_buf_size s. Proof. intros; reflexivity. Qed.
Lemma pj_pending_buf_size_crc_pending : forall s b, ds_pending_buf_size (crc_pending s b) = ds_pending_buf_size s. Proof. intros; reflexivity. Qed.
Lemma pj_level_copy_extra : forall gzh s k, ds_level (copy_extra gzh s k) = ds_level s. Proof. intros; reflexivity. Qed.
Lemma pj_level_crc_pending : forall s b, ds_level (crc_pending s b) = ds_level s. Proof. intros; reflexivity. Qed.
Lemma pj_strategy_copy_extra : forall gzh s k, ds_strategy (copy_extra gzh s k) = ds_strategy s. Proof. intros; reflexivity. Qed.
Lemma pj_strategy_crc_pending : forall s b, ds_strategy (crc_pending s b) = ds_strategy s. Proof. intros; reflexivity. Qed.
Lemma pj_avail_out_cset_adler : forall st a, cs_avail_out (cset_adler st a) = cs_avail_out st. Proof. intros; reflexivity. Qed.
Lemma pj_avail_out_crc_pending : forall s b, cs_avail_out (ds_strm (crc_pending s b)) = cs_avail_out (ds_strm s). Proof. intros; reflexivity. Qed.
Lemma pj_avail_in_cset_adler : forall st a, cs_avail_in (cset_adler st a) = cs_avail_in st. Proof. intros; reflexivity. Qed.
Lemma pj_avail_in_crc_pending : forall s b, cs_avail_in (ds_strm (crc_pending s b)) = cs_avail_in (ds_strm s). Proof. intros; reflexivity. Qed.
Create HintDb projdb.
#[local] Hint Rewrite pj_pending_status pj_strm_status pj_bi_valid_status pj_status_status pj_gzindex_status pj_strstart_status pj_gzhead_status pj_wrap_status pj_lookahead_status pj_pending_buf_size_status pj_level_status pj_strategy_status pj_pending_gzindex pj_strm_gzindex pj_bi_valid_gzindex pj_status_gzindex pj_gzindex_gzindex pj_strstart_gzindex pj_gzhead_gzindex pj_wrap_gzindex pj_lookahead_gzindex pj_pending_buf_size_gzindex pj_level_gzindex pj_strategy_gzindex pj_pending_last_flush pj_strm_last_flush pj_bi_valid_last_flush pj_status_last_flush pj_gzindex_last_flush pj_strstart_last_flush pj_gzhead_last_flush pj_wrap_last_flush pj_lookahead_last_flush pj_pending_buf_size_last_flush pj_level_last_flush pj_strategy_last_flush pj_pending_pending pj_strm_pending pj_bi_valid_pending pj_status_pending pj_gzindex_pending pj_strstart_pending pj_gzhead_pending pj_wrap_pending pj_lookahead_pending pj_pending_buf_size_pending pj_level_pending pj_strategy_pending pj_pending_pending_buf pj_strm_pending_buf pj_bi_valid_pending_buf pj_status_pending_buf pj_gzindex_pending_buf pj_strstart_pending_buf pj_gzhead_pending_buf pj_wrap_pending_buf pj_lookahead_pending_buf pj_pending_buf_size_pending_buf pj_level_pending_buf pj_strategy_pending_buf pj_pending_strm pj_strm_strm pj_bi_valid_strm pj_status_strm pj_gzindex_strm pj_strstart_strm pj_gzhead_strm pj_wrap_strm pj_lookahead_strm pj_pending_buf_size_strm pj_level_strm pj_strategy_strm pj_pending_copy_extra pj_pending_crc_pending pj_strm_copy_extra pj_bi_valid_copy_extra pj_bi_valid_crc_pending pj_status_copy_extra pj_status_crc_pending pj_gzindex_copy_extra pj_gzindex_crc_pending pj_strstart_copy_extra pj_strstart_crc_pending pj_gzhead_copy_extra pj_gzhead_crc_pending pj_wrap_copy_extra pj_wrap_crc_pending pj_lookahead_copy_extra pj_lookahead_crc_pending pj_pending_buf_size_copy_extra pj_pending_buf_size_crc_pending pj_level_copy_extra pj_level_crc_pending pj_strategy_copy_extra pj_strategy_crc_pending pj_avail_out_cset_adler pj_avail_out_crc_pending pj_avail_in_cset_adler pj_avail_in_crc_pending pb_pending pb_strm pb_bi pb_status pb_gzindex pb_strstart pb_gzhead pb_wrap pb_look pb_size pb_level pb_strategy : projdb.

(** projections by rewriting only: what the kernel re-checks is a chain of eq_ind steps *)
Ltac proj_simp := autorewrite with projdb.
(*           (G09 speed,     ): the bytes a put_byte chain stores never reach the projections projdb rewrites (pending,
   status, strm, ...): abstract them first (a stronger goal), so autorewrite walks a much smaller term *)
Ltac pb_gen :=
  repeat match goal with |- context [put_byte _ ?c] =>
    lazymatch c with ?f _ => generalize c; let b := fresh "b" in intros b end end.

Lemma hcrc_update_proj : forall gzh s beg,
  ds_pending (hcrc_update gzh s beg) = ds_pending s /\ cs_avail_out (ds_strm (hcrc_update gzh s beg)) = cs_avail_out (ds_strm s)
  /\ cs_avail_in (ds_strm (hcrc_update gzh s beg)) = cs_avail_in (ds_strm s) /\ ds_bi_valid (hcrc_update gzh s beg) = ds_bi_valid s
  /\ ds_status (hcrc_update gzh s beg) = ds_status s /\ ds_gzindex (hcrc_update gzh s beg) = ds_gzindex s
  /\ ds_lookahead (hcrc_update gzh s beg) = ds_lookahead s
  /\ ds_pending_buf_size (hcrc_update gzh s beg) = ds_pending_buf_size s.
Proof. intros gzh s beg. unfold hcrc_update. destruct (_ && _); proj_cbn; repeat split; reflexivity. Qed.

Ltac hcrc_simp :=
  repeat match goal with
  | |- context [hcrc_update ?g ?t ?b] =>
      let H := fresh in pose proof (hcrc_update_proj g t b) as H;
      destruct H as (?Hp & ?Ho & ?Hi & ?Hb & ?Hs & ?Hg & ?Hl & ?Hz);
      rewrite ?Hp, ?Ho, ?Hi, ?Hb, ?Hs, ?Hg, ?Hl, ?Hz; clear Hp Ho Hi Hb Hs Hg Hl Hz
  end.

Lemma bb_small : forall b, b < 8 -> dslp_bit_bytes b = 0.
Proof. intros b H. unfold dslp_bit_bytes. destruct (Z.leb_spec 16 b); [lia|]. destruct (Z.leb_spec 8 b); [lia|]. reflexivity. Qed.

Lemma bf_keep : forall s, ds_gzindex (bi_flush s) = ds_gzindex s /\ ds_pending_buf_size (bi_flush s) = ds_pending_buf_size s
  /\ ds_strstart (bi_flush s) = ds_strstart s /\ ds_gzhead (bi_flush s) = ds_gzhead s /\ ds_wrap (bi_flush s) = ds_wrap s.
Proof.
  intros s. unfold bi_flush, put_short. destruct (_ =? 16); [|destruct (8 <=? _)]; cbv zeta; proj_cbn; repeat split; reflexivity.
Qed.

Lemma fp_keep : forall s, ds_gzindex (flush_pending s) = ds_gzindex s /\ ds_pending_buf_size (flush_pending s) = ds_pending_buf_size s
  /\ ds_strstart (flush_pending s) = ds_strstart s /\ ds_gzhead (flush_pending s) = ds_gzhead s /\ ds_wrap (flush_pending s) = ds_wrap s.
Proof.
  intros s. pose proof (bf_keep s) as (G & Z1 & T & H & W).
  unfold flush_pending, tr_flush_bits. set (t := bi_flush s) in *. clearbody t. cbv zeta.
  destruct (_ =? 0); [repeat split; assumption|].
  destruct (_ =? 0); proj_cbn; repeat split; assumption.
Qed.

(** flush_pending keeps phi; when it drains, phi was the room the output had left *)
Lemma fp_acc : forall s, acc s ->
  phi (flush_pending s) = phi s /\ hk (flush_pending s) = hk s /\ ds_status (flush_pending s) = ds_status s
  /\ ds_gzindex (flush_pending s) = ds_gzindex s /\ ds_pending_buf_size (flush_pending s) = ds_pending_buf_size s
  /\ (ds_pending (flush_pending s) = 0 -> acc (flush_pending s) /\ 0 <= phi s).
Proof.
  intros s A. destruct A as (Ab & Ap & Ao & As & Aw).
  pose proof (flush_pending_counts s Ab ltac:(lia) Ao ltac:(lia)) as (P & O & I & S & L & B). cbv zeta in P, O.
  pose proof (fp_keep s) as (G & Z1 & _ & _ & _).
  assert (BB : 0 <= dslp_bit_bytes (ds_bi_valid s) <= 2) by (unfold dslp_bit_bytes; repeat destruct (_ <=? _); lia).
  assert (B0 : dslp_bit_bytes (ds_bi_valid (flush_pending s)) = 0) by (apply bb_small; lia).
  unfold phi, hk. rewrite P, O, I, L, S, G, Z1, B0.
  split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  intros P0. split; [unfold acc; rewrite O, Z1; lia | lia].
Qed.

(** the final [flush_pending; if (s->pending != 0) return Z_OK] of a header state *)
Lemma fin_acc : forall s t, acc s ->
  (if negb (ds_pending (flush_pending s) =? 0) then (set_last_flush (flush_pending s) (-1), Some Z_OK)
   else (flush_pending s, None)) = (t, None) ->
  acc t /\ 0 <= phi s /\ phi t = phi s /\ hk t = hk s /\ ds_status t = ds_status s /\ ds_pending t = 0.
Proof.
  intros s t A E. pose proof (fp_acc s A) as (Ph & H & S & _ & _ & D).
  destruct (Z.eqb_spec (ds_pending (flush_pending s)) 0) as [P0 | P0]; cbn in E; [| discriminate].
  injection E as <-. destruct (D P0) as [A' F]. tauto.
Qed.

(** *** the NAME / COMMENT loop *)

Lemma zstrlen_nth : forall (str : list Z) n,
  (nth n str 0 = 0 -> zstrlen (skipn n str) = O)
  /\ (nth n str 0 <> 0 -> zstrlen (skipn n str) = S (zstrlen (skipn (S n) str))).
Proof.
  induction str as [|c r IH]; intros n.
  - split; intros H; destruct n; cbn in *; try reflexivity; contradiction.
  - destruct n as [|m].
    + cbn. split; intros H.
      * rewrite H. reflexivity.
      * destruct (Z.eqb_spec c 0); [contradiction | reflexivity].
    + cbn. apply IH.
Qed.

(** one trip's room check: a full buffer is flushed, and a flush that cannot drain stops the loop *)
Definition str_room (gzh : gz_header) (s : deflate_state) (beg : Z) : deflate_state * Z * bool :=
  if ds_pending s =? ds_pending_buf_size s then
    let x := flush_pending (hcrc_update gzh s beg) in
    if negb (ds_pending x =? 0) then (set_last_flush x (-1), beg, true) else (x, 0, false)
  else (s, beg, false).

Lemma str_loop_S : forall f gzh str s beg, str_loop (S f) gzh str s beg =
  let '(s1, beg1, stop) := str_room gzh s beg in
  if stop then inr s1
  else
    let val := buf_get str (ds_gzindex s1) in
    let s2 := put_byte (set_gzindex s1 (ds_gzindex s1 + 1)) val in
    if val =? 0 then inl (s2, beg1) else str_loop f gzh str s2 beg1.
Proof. reflexivity. Qed.

Lemma hcrc_acc : forall gzh s beg, acc s -> acc (hcrc_update gzh s beg) /\ phi (hcrc_update gzh s beg) = phi s
  /\ hk (hcrc_update gzh s beg) = hk s.
Proof. intros gzh s beg A. unfold acc, phi, hk in *. hcrc_simp. tauto. Qed.

Lemma str_room_acc : forall gzh s beg s1 beg1, acc s -> str_room gzh s beg = (s1, beg1, false) ->
  acc s1 /\ ds_pending s1 < ds_pending_buf_size s1 /\ phi s1 = phi s /\ hk s1 = hk s /\ ds_status s1 = ds_status s
  /\ ds_gzindex s1 = ds_gzindex s.
Proof.
  intros gzh s beg s1 beg1 A E. unfold str_room in E.
  destruct (Z.eqb_spec (ds_pending s) (ds_pending_buf_size s)) as [Q | Q].
  - cbv zeta in E. pose proof (hcrc_acc gzh s beg A) as (A1 & Ph1 & H1).
    pose proof (hcrc_update_proj gzh s beg) as (_ & _ & _ & _ & S1 & G1 & _ & Z1).
    pose proof (fp_acc _ A1) as (Ph & H & S & G & Z2 & D).
    destruct (Z.eqb_spec (ds_pending (flush_pending (hcrc_update gzh s beg))) 0) as [P0 | P0];
      cbv beta iota delta [negb] in E; [| discriminate].
    injection E as <- <-. destruct (D P0) as [A2 _]. rewrite P0, Z2, Z1.
    destruct A as (_ & _ & _ & As & _). split; [assumption|]. repeat split; try assumption; try lia; congruence.
  - injection E as <- <-. destruct A as (Ab & Ap & Ao & As & Aw). repeat split; try lia.
Qed.

Lemma str_loop_acc : forall f gzh str s beg s2 beg2, acc s -> 0 <= ds_gzindex s ->
  (zstrlen (skipn (Z.to_nat (ds_gzindex s)) str) < f)%nat ->
  str_loop f gzh str s beg = inl (s2, beg2) ->
  acc s2 /\ phi s2 = phi s - (Z.of_nat (zstrlen (skipn (Z.to_nat (ds_gzindex s)) str)) + 1)
  /\ hk s2 = hk s /\ ds_status s2 = ds_status s.
Proof.
  induction f as [|f IH]; intros gzh str s beg s2 beg2 A G0 F E; [lia|].
  rewrite str_loop_S in E.
  destruct (str_room gzh s beg) as [[s1 beg1] stop] eqn:R. destruct stop; [discriminate|].
  destruct (str_room_acc gzh s beg s1 beg1 A R) as (A1 & L1 & Ph1 & H1 & S1 & G1).
  cbv zeta in E.
  set (i := ds_gzindex s1) in *. set (val := buf_get str i) in *.
  set (s3 := put_byte (set_gzindex s1 (i + 1)) val) in *.
  assert (A3 : acc s3) by (unfold acc, s3 in *; proj_simp; lia).
  assert (Ph3 : phi s3 = phi s1 - 1) by (unfold phi, s3; proj_simp; lia).
  assert (H3 : hk s3 = hk s1) by (unfold hk, s3; proj_simp; reflexivity).
  assert (S3 : ds_status s3 = ds_status s1) by (unfold s3; proj_simp; reflexivity).
  assert (G3 : ds_gzindex s3 = i + 1) by (unfold s3; proj_simp; reflexivity).
  pose proof (zstrlen_nth str (Z.to_nat i)) as [Z0 ZS].
  assert (VN : val = nth (Z.to_nat i) str 0) by reflexivity.
  rewrite <- G1 in F, G0 |- *.
  destruct (Z.eqb_spec val 0) as [V0 | V0].
  - injection E as <- <-. rewrite (Z0 ltac:(congruence)). cbn [Z.of_nat]. split; [assumption|]. repeat split; try assumption; try lia; congruence.
  - assert (Zs : zstrlen (skipn (Z.to_nat i) str) = S (zstrlen (skipn (S (Z.to_nat i)) str))) by (apply ZS; congruence).
    assert (Ti : Z.to_nat (ds_gzindex s3) = S (Z.to_nat i)) by (rewrite G3; rewrite Z2Nat.inj_add by lia; cbn; lia).
    rewrite Zs in F |- *.
    destruct (IH gzh str s3 beg1 s2 beg2 A3 ltac:(lia) ltac:(rewrite Ti; lia) E) as (A2 & Ph2 & H2 & S2).
    rewrite Ti in Ph2. rewrite Nat2Z.inj_succ. split; [assumption|]. repeat split; try assumption; try lia; congruence.
Qed.

(** *** the EXTRA loop *)

Definition ex_fill (gzh : gz_header) (s : deflate_state) (beg copy : Z) : deflate_state :=
  let s := copy_extra gzh s copy in
  let s := set_pending s (ds_pending_buf_size s) in
  let s := hcrc_update gzh s beg in
  set_gzindex s (ds_gzindex s + copy).

Lemma extra_loop_S : forall f gzh s beg lft, extra_loop (S f) gzh s beg lft =
  if ds_pending_buf_size s <? ds_pending s + lft then
    let copy := wrap32 (ds_pending_buf_size s - ds_pending s) in
    let x := flush_pending (ex_fill gzh s beg copy) in
    if negb (ds_pending x =? 0) then inr (set_last_flush x (-1)) else extra_loop f gzh x 0 (wrap32 (lft - copy))
  else inl (s, beg, lft).
Proof. reflexivity. Qed.

Lemma wrap32_id : forall z, 0 <= z < 2 ^ 32 -> wrap32 z = z.
Proof. intros z H. unfold wrap32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

Lemma ex_fill_acc : forall gzh s beg, acc s ->
  let copy := ds_pending_buf_size s - ds_pending s in
  acc (ex_fill gzh s beg copy) /\ ds_pending (ex_fill gzh s beg copy) = ds_pending_buf_size s
  /\ phi (ex_fill gzh s beg copy) = phi s - copy /\ hk (ex_fill gzh s beg copy) = hk s
  /\ ds_status (ex_fill gzh s beg copy) = ds_status s /\ ds_pending_buf_size (ex_fill gzh s beg copy) = ds_pending_buf_size s.
Proof.
  intros gzh s beg A. cbv zeta. unfold ex_fill. cbv zeta.
  set (c := ds_pending_buf_size s - ds_pending s).
  set (t := set_pending (copy_extra gzh s c) (ds_pending_buf_size (copy_extra gzh s c))).
  assert (T : ds_pending t = ds_pending_buf_size s /\ cs_avail_out (ds_strm t) = cs_avail_out (ds_strm s)
              /\ cs_avail_in (ds_strm t) = cs_avail_in (ds_strm s) /\ ds_bi_valid t = ds_bi_valid s
              /\ ds_status t = ds_status s /\ ds_lookahead t = ds_lookahead s
              /\ ds_pending_buf_size t = ds_pending_buf_size s) by (unfold t; proj_simp; repeat split; reflexivity).
  pose proof (hcrc_update_proj gzh t beg) as (Hp & Ho & Hi & Hb & Hs & Hg & Hl & Hz).
  clearbody t. destruct T as (Tp & To & Ti & Tb & Ts & Tl & Tz).
  unfold acc, phi, hk. proj_simp. rewrite Hp, Ho, Hi, Hb, Hs, Hl, Hz, Tp, To, Ti, Tb, Ts, Tl, Tz.
  unfold acc in A. unfold c. split; [lia|]. repeat split; try lia; reflexivity.
Qed.

Lemma extra_loop_acc : forall f gzh s beg lft s1 beg1 lft1, acc s -> 0 <= lft < 2 ^ 32 ->
  ds_pending s + lft < ds_pending_buf_size s + Z.of_nat f * ds_pending_buf_size s ->
  extra_loop f gzh s beg lft = inl (s1, beg1, lft1) ->
  acc s1 /\ phi s1 - lft1 = phi s - lft /\ 0 <= lft1 /\ ds_pending s1 + lft1 <= ds_pending_buf_size s1
  /\ hk s1 = hk s /\ ds_status s1 = ds_status s.
Proof.
  induction f as [|f IH]; intros gzh s beg lft s1 beg1 lft1 A L Q E.
  - cbn in E. injection E as <- <- <-. cbn [Z.of_nat] in Q. destruct A as (Ab & Ap & Ao & As & Aw).
    repeat split; try lia.
  - rewrite extra_loop_S in E.
    destruct (Z.ltb_spec (ds_pending_buf_size s) (ds_pending s + lft)) as [LT | GE]; cbv zeta in E.
    + pose proof A as (Ab & Ap & Ao & As & Aw).
      rewrite (wrap32_id (ds_pending_buf_size s - ds_pending s)) in E by lia.
      rewrite (wrap32_id (lft - (ds_pending_buf_size s - ds_pending s))) in E by lia.
      destruct (ex_fill_acc gzh s beg A) as (Af & Pf & Phf & Hf & Sf & Zf). cbv zeta in Af, Pf, Phf, Hf, Sf, Zf.
      set (x0 := ex_fill gzh s beg (ds_pending_buf_size s - ds_pending s)) in *.
      pose proof (fp_acc x0 Af) as (Ph & H & S & _ & Z2 & D).
      destruct (Z.eqb_spec (ds_pending (flush_pending x0)) 0) as [P0 | P0]; cbv beta iota delta [negb] in E; [| discriminate].
      destruct (D P0) as [A2 _].
      rewrite Nat2Z.inj_succ in Q.
      destruct (IH gzh (flush_pending x0) 0 (lft - (ds_pending_buf_size s - ds_pending s)) s1 beg1 lft1 A2 ltac:(lia) ltac:(rewrite P0, Z2, Zf; nia) E)
        as (A1 & Ph1 & L1 & Q1 & H1 & S1).
      split; [assumption|]. repeat split; try assumption; try lia; congruence.
    + injection E as <- <- <-. destruct A as (Ab & Ap & Ao & As & Aw). repeat split; try lia.
Qed.

(** *** the header states, one by one *)

(** convert hypothesis E by converting the goal it is reverted into: a conversion [... in E] on a big model term,
    followed by a use of E, cost minutes of kernel time at Qed (the kernel re-checks E's old type against the new one
    the slow way round); the same conversion on the goal checks in milliseconds *)
Ltac on_hyp E tac := revert E; tac; intros E.

(** a header state's last [flush_pending; if (s->pending != 0) return] in E, on the state [X] it flushes *)
Ltac fin_step E t :=
  lazymatch type of E with
  | context [flush_pending ?X] =>
      let AX := fresh "AX" in
      assert (AX : acc X) by (unfold acc in *; pb_gen; proj_simp; lia);
      let F := fresh "F" in
      pose proof (fin_acc X t AX E) as F; clear E;
      destruct F as (?At & ?Pf & _ & ?Ht & ?St & ?Pz);
      revert Pf Ht St; unfold phi, hk; pb_gen; proj_simp; intros Pf Ht St
  end.

Lemma zlib_acc : forall s t, acc s -> ds_pending s = 0 -> deflate_zlib_header s = (t, None) ->
  acc t /\ 0 <= phi s - (2 + (if ds_strstart s =? 0 then 0 else 4)) /\ hk t = hk s /\ ds_status t = BUSY_STATE
  /\ ds_pending t = 0.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdDeqEarlyU ()) [] "#'[_p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2g0000S10Q10g001VS11f1O1g002eS12g003?S13g003]S14f2!sB$5>S15O3Q!sG$5\S16!sf%6<S17Q13O1O2S18g006^S19f3!s\$8CS1:Q10Q!sJ&f2g008cS1;!sY%4O3g009ES1<Q!tA$9cS1=g00;ES1>f4g00<dS1?g00=DS1@g00=aS1A!sS%>AS1Bg00>_S1CQ1=f4O1Q15O2O1S1Dg00?<S1EQ1Eg00?YS1FQ!sh$@9S1GQ1Fg00ATS1Hg00B1S1If4!u&$CQS1Jg00CoS1KQ!s%$g00DTS1LO1O1S1MO1S1NO1S1OO2Q1JQ!s8%PO2O2Q!s:%FQ!tr'E9S1Qg00EVS1Rg00F3S1Sg00GRS1Tf4O1O2g00I4S1Ug00IQS1V!u=%J!tI$!tA&W!t&%5!s}%Q1UQ!sM/g00K0S1X!sU&O1S1Y!th&LO1!sZ'C!sZ+!sC$W!sF$!sZ'S1Zn010!s#$20000!s4?!sh$O2S1[g00KUS1\O2Q1[!sK-101S1]Q1H!t3'!s%+!tp&O1S1^O1S1_g00M7S1`Q1]Q1_O2!t$%a!vg$S1bO2S1cO1S1d!u;$2Q18!uG$8Q1B!uJ$4g00MWS1eg00O8S1fg00PYS1g!sM$0!sM%f0!y-&Q1>!s%2f5Q1?Q1@!vE'!s|%=f5!yb&S1hO1Q!y]$!xF$@Q!yS$!uR$I!sL%!xa$!xm6Q1QQ1RQ1SQ1Tf5O1O2!x$&!s\$!xB85!wf+!x'65!x'/!wvWiQ!wq%i!wq3j!uE$_Q1`Q1j!wM-k!uG$!za$R8S1lQ1k!x@1^!x;'mO1S1n!s\%oQ!}h$RVS1p!s1%SmS1qg00ULS1rQ1o!sZ%s!{L'!|[$tO1S1u!}s%v!tF&Q1lQ1vQ!t#%!wn$lQ!s]&X!s%:m!yw'!s$,S1wO2S1x!s{/x!s{+o!v'3yg00VjS1zQ1rQ1y!~s$XKS1{!v$&YkS1|!tv%}!#3w'Q!#5>/g00[LS1~Q1}g00]1S20!{a%2g00]O!~y%^1O2S21O4!sb1Q1}Q!#5v'!tj1!sO1f4Q!#6F0_FS22Q11!y?$22g00_aS23!yz$Hg00`=S24f6O1!{+$W!yr-=!s<%5O2S25!sV$P!yY1!y#%Q22!}9$6!s^$3O2S26g00aLS27!tC%7f6O1O3!sO'3g00bZS28!zz%|O!}y%3Q14!|o'3!t%%O2i201EpB1120i211zpB0121S29Q1<!sY$!#8-$29!~d8Q1eQ1fQ!~U,D!~I4c!xg$a!xg$S2:O2S2;!yj$p!s+$qQ1rQ2;!yG$2<Q!zI&2=!yL-2=!zI12<Q!yq$2>!sK/>!sK&S2?Q2;!yt22@Q!yo%2@O1Q!yj%Q!ye&2A!ye:Q1~Q2AQ!y[+Q!yL62A!yLJ3!sN,S2B!yO$d:!#5H-g00d\S2C!wq'!s@+3Q1hO2Q25Q1AQ!sF/7!sF+!w`GBf1O!#7/69!#7/1!sM%!#6w99O!#6wJ9!#6w,!s\$!#6w7!s@$!#6w:!sC,!#6wX2DQ1\O2S2EQ2D!y#3F!#6z+2F!#6z+2G!yj/G!yj+H!zq4H!zq%I!zq+J!s`/J!zq2I!zq&K!sK/K!sK'2H!tm3L!zn'L!zn5M!zn?M!znBM!znJ8!zn/N!#3b%1!wZ$22Q!#55&Q24f:O!#50/f2!#4xC26Q27!sq%7f:!#4h/Q28!xf%!#4c/9O!#4c0!#4^$f1!{r,8!sH&S2O!{uJg00e?S2P!{{HQ!sN$!y_8Q!y_-Q!y_-R!xX/R!y_+S!y_4S!y_%T!y_+U!s`/U!y_2T!y_&V!sK/V!y_+S!tm3W!y_'W!y_5X!y_?X!y_BX!y_<!yE$!wKB!w+$:!w+'!#3q6!ym$!#3qG:!#3q,!s\$!#3q7:O!#3q=!sC,!#3qYY!xt-Y!xt-Z!wm/Z!xt+[!w\'[!w\5\!w\?\!w\B\!~=J9!~=/]O3!#?A$Q1<g00e_S2^Q1rQ1>f=f0O2S2_O1S2`Q2^!~[$!~^&g00g=S2a!xB0>f1O2f!u[$bQ1zf0!uU$S2c!uX&S2dO1S2eO!sk$2e!{\%2!s~/Q14Q!sL%f!sL&fg00h_S2g!s>&h!sY+!tV&jIS2i!vo$dO1!v;%!sC%uQ2hO2g00klS2jQ1@Q2h!yh$g00lH!#NN&KQ1tO1S2kO1O2S2l!x+%O2O2i221cpB0122S2mQ1<Q!v9$f=O1Q!s6%13Q2g!uv&2_f!sg$n!xM%!sL$!uu%oO2S2pO1S2q!sX$!ud-!v_+!vO$Q1rf>!s]+rO2S2s!vW&!tq$u!v1&u!vW;!sL$vO2S2w!sO$vf0!vL0Q!vG&t!vG%S2x!vJ+f0O2Q!vD$f0!vC$Q!v%%S2y!v+%!#DK$!ul'aQ!uH%z!uH2!yI%{Q23f0!tt&S2|!sH'!td&Q2gQ2sO1S2}!sG%~!sD$!t[,Q2}!t\'Q2}!t]030!t]3!zn%!t]$31!ze2!tw$sO1S3!u}$3Q32!td'3!u-%~!v;/f0!v5$34Q!t502!#G6&4!t5&5!ul&3!ur+!uh&!uG%!w64s!w6&36Q!u65!y[%2nO1S37!t#4!xJ+!u<$8O2S39!u?$8!xJ,36Q!wl<!s}$:!wl'!wP'!sj'!tH$bO1S3;!v3%<!sv'!wP'3;!wP+3;!wP1=!wP62o!wH7!t0$>!wH&>!wH+?!t;$!tA%4Q!sv0!w9/!u9$@!v8'?Q!w91!u0%!t>-iQ2r!w4%AQ!tr5!w4&_O1S3B!sz4!w4+!u$$CO2S3D!u'$C!w4-A!w42S3E!t$+!~U$!s6,a!t8&F!wG4!s}&Q2gf>O1!t&/!{j+!s@&!{n'!s5$!wH1GO2S3H!tX/I!tH+!tX%!s6'1@!uM$!t[$J!#;M&O2Q!#4>3!tB'3!s2&!ws+K!w>2!u/-!tQ/!t>/!#5Z$!t:2!so,!w3%@f0!sJ,S3LO2S3M!v;$L!t2B!|k$f=O1O1!t&;!tV&>!tV1!t<,N!zR&N!wN22{Q3G!xR/p-0Q1!#;p'3g00leg00mES3Og00n1g00n]S3P!sC%oFS3Q!s1&oS3RQ!s%4g010NS3!#D/$3T!#Y3,2Q!sl$Q!sg$Q3TO2!s1'SO2O3O3g010mO2g011YS3UQ3OO1O3S3Vg0129S3W!s8$g012YS3X!s`$X!tZ$137S3YQ13f4O2f2g013U!#>G%f1Q!s@%3O2S3ZO4S3[g0143S3\!sI$g014QS3]g0155S3^!s;'5`S3_g016?S3`Q3`g016_S3ag017?S3bQ!sQ&Q3_Q!sG$Q!sB%cS3c!tc%8NS3!#bI$K!w^+eg0191g019XS3f!sC$5O2S3gO4g01:;S3hO7S3iQ1;Q3`O1Q3]!t7::[S3j!sB7Q!s=;!u%8Q!t|$Q3gg01;?S3kQ!u&&!zn$lO4Q3hO7!scBlQ3kQ!uE&uO2S3m!s^&O7S3nQ!tvp!t9$e!t-&g01;f!sU7f6O6O7!t1_!u|%MO2!uy+!srWm!sr-X!xt+o!vuGg01<JS3p!sn$o!v}'PO2S3q!|:$<mg01=T!sF$!sC%WO2S3rg01>7Q2kO1O3!wN+O7S3s!s,%t!ys,!uI:!wyw!u>%!s+%e!u#'!#4_+uO3Q3uO3S3v!z2Iv!s|$!vh'O7Q!uU%O8O8g01>U!sb,aO2S3wg01?7f0!~|$?iQ1AQ2PO!#TO$Ag01@Cf0f2O2Q2PO3dg01@o!tp$5f!vd$S3xi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x!#6s$7i284__x3!s4$8i294__x4!s4$9i2:4__p!s^%:!#7E1!#Ur$f!#Um%3y!#8d-f!#:}$f1!#Gk5f2O2S3zf5!#?7,f4!s3,uf3!#<~&f3!#<y-!s$%S3{!st&3zQ23f!#EB+|!#:64f3!#:18}!#:1%}f4O!#@g-!tc/u!tc%!tV$4!tV1S3~!#:T$1000!s++126!s+$7!s+$8!s+$9!s+$:f0!sy$!#;k$!#?Z+i!#KS%!s;+!sI+af>O1f;f<O7i2;7__arith!x<$;Q2iQ2oO1g01ANS40!#Lw-O6Q3Jg01C1S41!#Pk$O6Q3@Q41!#MS%O6Q3Fg01DGS42!sH,:Q42!sH-Bg01EXS43!sH,7Q43!sH-5g01FkS44Q2nQ2o!s;%1g01HFS45!s;-2zg01I^S46!s;/qg01K:S47!s;-14Q1fQ2p!#NM$48!uY$L^S49!s;'O6Q1rQ!s@&N;S4:!s@-2a!s@'OUS4;!s@/g!s@'Q3S4<!s@/`g01RYS4=!u_+1rQ2nO1Q4=!ud+i2<2b0!{l$<!#YI><O!#YIJ<O!#YI+!s\$!#YI7<O!#YI=!sC,!#YIX4>!#YI+4>!#YI+4?!u-$S4@O1i2=1b!un$=Q1l!un<;!unL;!un-;!un<;!un?;!uncA!un-A!un-B!#pQ$4CO1Q11!#Yk/;Q1?Q4B!#\Z&4CO2S4D!#\R%4DO!#\R24EeQ4Eg01SlS4F!sq0<Q4@O2Q1lQ4?!#]E&4G!sq'G!sq1S4Hf;f0f1O4Q!#gF$;!#gF-24Q4HO1S4I!#4e$!#f`%4!sL$4I!#fu'!#g6$!sa$7!sX$!#g71!s@$8!s@'!#g<'!w0$5O3S4JO!#6~'!tV&<!tV2!uY/=!|2?=!yBL=!yB-=!yB<=!yB?=!yBcK!yB-K!yB-L!#bU,4L!x6+M!x6'M!x63NO1S4O!wm2<O1Q4O!wm2<!wm&N!wm4<!wm&N!wm1<!wm+P!wk2=!#mc4>O!#mc'5O2S4Q!sU+!tN'!s[$7f>!tM4!vk$!#mM/=O!#mM+S4RO2O2f0Q11!#:b$!y4:@!y4?@!y4L@!y4-@!y4<@!y4?@!y4cS!y4-S!y4-T!y4/T!y4+U!y4'U!y43VO1S4W!y42?O1Q4W!y42?!y4&V!we4?!y4&V!y41?!y4+X!y4/!wa8A!wa?A!waLA!wa-A!wa<A!wa?A!wac!#mF,4!#mF,4!#mF-4!#mF'4!#mF&4!#mF1S4\O1S4]!wa2@O1Q4]!wa2@!wa&\!wa4@!wa&\!wa1@!wa+^O!}m/A!}m5BO1Q!}b6!sP$7fB!t@4A!}b4A!}b0!v-$!#El%!xu4C!xu?C!xuLC!xu-C!xu<C!xu?C!xuc`!xu-`!xu-a!xu/a!xu+!#m7%Q4b!xu1!#H}$!xo-CO1!vT3D!vT?D!vTLD!vT-D!vT<D!vT?D!vTcc!vT-c!vT-d!vT/d!vT+e!vT'e!|K3f!zW-!zp%C!|3&f!zq4C!|3&f!|31C!|3+gO!|3,!wN'D!wN5E!wN?E!wNLE!wN-E!wN<E!wN?E!wNch!wN-h!wN-i!wN/i!wN+j!wN'j!wN3k!wN4D!wN&k!wN4D!wN&k!wN1D!wN+l!wL+1!uY$!#4Y1F!#4Y8!sP$7fF!t>4!vD$!#4Y/EO!#4Y-mO!#?=%!xb'F!xb5G!xb?G!xbLG!xb-G!xb<G!xb?G!xbcn!xb-n!xb-o!xb/o!xb+p!xb'pO!#4`2!x_1G!x_%!vT/H!vT?H!vTLH!vT-H!vT<H!vT?H!vTcq!vT-q!vT-r!vT/r!vT+s!vT's!|83t!z^4G!{v&t!{v1G!{v+!#]x'!w2+H!w25I!w2?I!w2LI!w2-I!w2<I!w2?I!w2cv!w2-v!w2-w!w2/w!w2+x!w2'x!w23y!w24H!w2&y!w21H!w2+z!#4$'I!#4$4J!#4$8!sP$7fJ!t<4!v$$!#4$/IO!#4$-!tz$!#4$$!sp%J!xF5K!xF?K!xFLK!xF-K!xF<K!xF?K!xFc|!xF-|!xF-}!xF/}!xF+~!xF'~O!#4$:!w,%K!xC%!vT/L!vT?L!vTLL!vT-L!vT<L!vT?L!vTb50!vT,50!vT,51!vT-51!vT'52!vT&52!vT6!zF+K!{W'53!#A#/8!t~$!vk2M!vk?M!vkLM!vk-M!vk<M!vk?M!vkc4!vk-4!vk-5!vk/5!vk+6!vk'6!vk?L!vk+7!#3B%M!#3B4N!#3B8!sP$7f!#Z&4!ua$!#3B/!$Il%!#3B$58O!#@D/8!t/$!x#2O!x#?O!x#LO!x#-O!x#<O!x#?O!x#c9!x#-9!x#-:!x#/:!x#+;!x#';!x#?O!x#+!$-m$3!$9@+1>fSf0O2S5=O1S5>Q2^!x=,1H!$7z%!w3/T!$A-'5?Q!$@|+5@!$-Y$4Q!s0$2g01U?S5AQ2a!s8%!$-,$!y#%1:!tV%g01VVS5BQ1rfTO1O1g01X8S5C!s4$4S5D!sQ+Q!sL$!tX0Uf2O2f3O2S5EQ1zf!ux%S5F!tb+G!tb$5CQ!s0$4!v2+28fU!y]5Vf3O2f4O2S5HQ1zf2!sv&IO!#7711fV!{_2!vK-fWO1O1S5JQ14!s2$2Q!u|$!s>'KO2!|/4!u[1fV!u,&!s/$4S5L!sG3!sq&MQ5C!s2$4S5N!|f2V!|f4V!|f-!yT%Oi2>2StpB112>i2?2H!s2%?i2@2Pf!s2$@!$:@$S5P!yK+fSO1Q!s6%13Q5C!v`&5=f1O2S5Q!$Cc%S!zQ&S5RO2S5SO1S5T!tl$!yv:5?!s`&T!s`+UO2S5V!x<&W!yx+WO1S5XO2S5Y!v{%!s9$!yy%S5Z!vt&!yT;!yD$Q1rf!#au&S5[O2S5\!xT'1S5]f!yF?!y6$!wp&!},45O!vo%!vi%!vc-!$8}'|!t`$!tu8]!zl$\O1S5^O4O3S5_!tR0f2!t0G2aQ!w6%`!w60!vL$!$C}$O2Q!t$2!yD$S5a!t++S5b!t/9!#3@$!t/%c!#374f0O1Q5X!{^'Q5!{5$S5d!~_-!wa1f!{U$!uf$Q!tC6!$AU,!tC%e!y\9!t7'ff0O2Q!t>>!sS$\!sS%g!tG>1!{I,5QO1S5h!tG35f!td$VO1S5iO2S5j!tF>g!yj&!t8>2a!t8&k!x#1j!x#/!t%7!tr$EO1S5l!t2@2^Q5R!wz;i!wz,?!v<%m!wzBl!wzG!uG$n!wz65UO1S5o!#9v$pQ!t<>Q5[O1S5qQ!uUB!ws&=O1S5r!ws4o!t]$?O1O2S5s!t>>q!wp>S5t!t8+!#5`$t!x'-!tH$u!x'1s!x'BqQ5CfUO!tA1S5v!tD1w!t4+!tD%!s6'1@!uL$!tG$x!$0j+!tQ1p!#9z%T!xE%y!~_%v!v]6!su$!#7b$!sq'S5z!vi63LO2Q!sp?!#:I$!$Cz$5{!wS7!$F0&TO!$F085|!t1,!vV4f1!vU7!|b7i!tV-}!tV2f0Q!t4@!u<&U!#=$&!t>$S5~!tA;!uY0}Q1@Q5z!uH,!#>J'SO!#AG8Q5{!ym&O4Q5D!#9w-T!#7I%g01Y[S60Q11!#:3$!#?m9!#?'$!#>6$!tF+!s;$!#?g'S61!#?j+5~Q5LO3S62Q22Q5aQ!#>w'U!#Dm&63O2S64O2S65O2S66fFQ60Q61Q65!u6&13Q!$Hs%Q!$Hi%!$H^$!$H?%2O2f1Q3ZO4S67Q!$H<%!$FN9!$?$Eg01Z6S68Q13Q!s+%3lQ3vO3Q3o!$@v'!$@h+!$?xD!sq/!sw,e!sw&S69!$@<&rQ3gO3!$B&+8Q3wQ3x!$>F$!$>:$!$>1$!y-$6!s+$7!s+$8!vH,!zF1!{u$f!{p96:!#HB$O!x[3f1!#G''6;!xE&!$;O:f0Q5K!#El%Q5Jf3O!tr%;!x3$2Q64f1Q60Q5aQ63f0f5O4!s$%!#Fs%UO1Q66O2e!u>$>!s+$?!s+$@Q2iQ5RO1Q!$;L$!#D%&O6Q5B!s?$g01ZYS6<!sD3xQ41!#KH$O6Q5nQ41!#Dv%O6Q5uQ42!sC,kQ42!sC-rg01\;S6=!sH,hQ6=!sH-eQ44Q5QQ5R!s6%cQ45!s6/`Q46!s6/Tg01]NS6>!s;-!$;Q$5S!#EY$6?O1Q49!s6'!$:C$!s;%:!s;-2a!s;&;!s;/8!s;$g01^kS6@!s@-5C!s@'`GS6A!s@/>Q4!uV,1rQ5Q!$;W$!u['!wD$!$;Q?RO!#R]JRO!#R]+!s\$!#R]7!s@$!#R]:!sC,!#R]X6B!u+$_Q1`Q6B!#R]+6C!u-$S6DO!$G&$!$;L?Q!uiLQ!ui-Q!ui<Q!ui?Q!uicE!ui-E!ui-F!$;L$6GO!#9L&!#qb1QQ1?Q6F!#Uo&6GO2S6!#K_%Q6HO!#K`2!#87&27!u'$!#eV1RQ6DO2Q1lQ6C!#V]&6I!st'IO!#V]:28!xd$!#SQ1S!zQ?S!wfLS!wf-S!wf<S!wf?S!wfcJ!wf-J!wf-!%$o-6!%$o&S6!%$^&6LO!#fL81!ta$!#^t1T!#^t8!sP$7fT!#^t3!uL$!#U4/!s8$!#^t&6MO!$~{&!#P3/ef=f5f1O3i2A2P!%4q$A!#7t$f1f0O2n21!u|'12!s/&i2B1H!sK$B!#8A$!sQ+1!sQ3!sL%i2C2_!sX%C!sRC!#95$!sxED2At!s2$D!sR'0!sR4i2E1FpB212Ei2F2AX!s2$F!s]$!#aw$!%%cDQ!%%^9!$}X'!yq%!sN'EQ2Y!%0J$6NQ2Y!yY-101S6O!yR-O!yR-P!yR/P!yR+!~0$!%%i-6QO1O1S6R!%%i&6S!s`/S!s`&!sW$lQ6R!%%i$6!$;=-6!$;=&Q6Q!tm3!$;N&6!$;N1O1S6!#[t%!$}376V!$}3@6V!%%i<!$7S&1f:!{m5;!{m9!sP$7f;!{m4:!{m4:!{m0W!{m+0ef0!#92%0i2G2S!yp%Gf0O1g01afQ2OO1!y;Jg01b?S6XO!%/xG!sN$!%/x66!$;b,6!$;b,6!$;b-6!$;b'6[!y54[!y5%\!y5+]!s`/]!y52\!y5&^!sK/^!y5+!%M726_!y5'_!y55`!y5?`!y5B`!%/xc!}R86N!vn-N!vn-!$9[-6!$9['6b!vn4b!vn%c!vn+!$6g-6d!vn2c!vn&e!sK/e!t,+f!v]'f!v]5g!v]?g!v]Bg!|lA1!s%5!#l\+!vW0Af0O2S6hf1O2S6if!u,$j!#Jk$kf4O2S6lO1S6m!${,5!wS;B!#m5&!#jk&f5O2f6O2S6n!#mE,6oO1S6p!#L>$6p!%'j9!sL%q!sL&qQ2g!s9&r!sT+!t^%i!w/$oO!%/916rO!$yH&6rQ1!$cI2!~a$2S6s!v@,6kO1S6tQ!s:0jO1S6u!s:1iO1S6v!s:1hO1S6w!s:/fAO1!s6&1!%/e,6lf5O2S6!$'Y%!$DB${O2S6yO2S6zO1S6!#Y$$!w;76!%0D&B!s]+!vq$}!vy&~O1S70!vS%70!vy;!sL$1O2S7!sO%1f!%/e76~!vs%S73!%&V;!u#$74!u#'!$f~&!t#'!w}$}O1S75!|$$76!sD$3!wn,75!wn+75!wn/S77!tA3!w2&!tA$8!zW6!t8%9!uu&9!$hd&7:!tC$!tI$34Q!s~0!#c3,!s~%;!uA&!s[%2!$~F+!u8%!vB4}!vB'<Q!u#5!xg%6xO1S7=!t#4!wV+!u,$>O2S7?!u0$>!wV,7<!wA=!s}$@!wA4!sj&!tH$nO1S7A!u|%B!sv'!wA+A!wA,A!wA1C!wA66y!w97!t0$D!w9&D!w9+E!t;$!tA$34Q!sv0!w9/!u9$!%+c&!s[%!w9/A!w946|!w4%GQ!tr5!w4&lO1S7H!sz4!w4+!u$$IO2S7J!u'$I!w4-G!%-q27K!t$-kO1S7LQ!s:0jO1S7M!s:1iO1S7N!s:1hO1S7O!s:/!~Y$!s6,a!u0&P!x?4!tu&Q2gfBO1!tz/!x8'!s@'!%/i+!~~$!x@/QO2S7R!uP/S!tH-!uP$TQ!s:0!uP$U!s:1!uP$V!s:1!uP$W!s:/!uP%!s6'!#ht$!uS%X!#ht1!yc0!u:'3!s2&!yc+Y!y-2!v#-!uI/!t>1!uI$Z!t>4!ss+!%0K-!stE!v'$[!st=!yu&@Q3L!#`J,7\!|#&\!t4I!v}$]!t4F7\!t4/^!t4&^!t4I!ww$_!t4G^!t4/`!t4&`!t4G!#:v$!t0E`!t0/a!t0&a!t0B!#i\$AO!%5#+!t$5!s%3!$Z^$!#e75!s0KS7b!tm&b!}@22{Q7QO!#3<,!$}<23V!#j0+[!#iqC!%1cBQ!%'8~!%'8I!s+/vQ!%'4'!s',S7c!%'>G7c!%'><!#jvL!s+$9!s+$!%%Y33yQ!%$=$!%$'6!s%&3}!xtMd!xt&d!%$F%!%#n[BO1!#7_,i!#C\%!s;+!sI+afBO1f?f@O7!%#c+6y!#k8'!#Dp&O6Q7_Q41!#IR$O6Q7]Q41Q!#IZ$O6Q7[!s5$if2!s5%Z!s5$jf3!s5%X!s5$k!uL$6Q7F!s5$lf5!s5%WQ42!t#,VQ42!t#-U!s5$!t#+T!s5$!t#+P!s5$!t#+@!s5$!t#+OQ43!t#,NQ43!t#-M!s5$!t#+L!s5$!t#+H!s5$!t#+=!s5$!t#+;Q44Q6xQ6y!s6%8Q45!s6/4Q46!s6-6{Q47!s6-!#ll$6z!#H#$7e!#ll$!s6&!#kX$!s;%:!s;-2a!s;&;!s;/g!s;&<!s;-6wQ4=!un+6vQ4=!un,6u!s5$!un'6t!s5$!un'6m!s5$!un'1rQ6x!#m1$!us'i2H2b!%2^$!$V^,4S!#]E$7f!#S2+7f!#S2+7g!#k0$7hO1i2I2b!%3V$I!#k6,!#fQ6?O!#fQJ?!|Y%UQ1V!s\%!#fQ7!s@$!#fQ:!sC,!#fQW!uw&i!uw-i!uw+!#Tl$1i2J2b!#7o$J!#U|2!#RF$>!#iX,!v07>!v0L>!v0->!v0<>!v0?>!v0h!%|T,7!%|T,7k!#X-,7k!#X-%!#<f$u!#Wi$O!vR%K2b!#_I$K!yE$!vR4!%#v,4K!tC&l!tC-l!tC-m!tC/m!#YK&7nO1O1S7o!#Z@&7p!#p5$7q!#`l%!#uc$l!tF0!#uw,4>!tF&r!tF-r!tF-s!tF/s!tF+t!tF%u!#[9$7!%~?$S7w!#t>/!tD1;!tD-A!tD&x!tD-x!tD-y!tD/y!tD+z!tD%{!tD&|!ub&}O!%/?2!s%&7z!zk,7{!vB+~!t+/~!#]\,7|!s@'7}O2S80!#]I%80O!#]I281eQ81Q!%/k0!tE't!tE-!%_V%1S82!tE-8!|h&2Q7w!tW&!&%n&S83!tE'3!tE1S84!%0DA84O1S8!%>'%!#g=%!#gm$85!$eN1!%0D%84!#gl3!%0D%!s@&!%02P!ux'n!ur$p!vm+qO!#a]&7o!x+%86!v,/6!us+7!us'7!us38O1S89!uR2<O1Q89!uR2!%-%%88!uR4!%-%%!s@&!%,oQPO2S8:!sU$!%,'I!s%/f@Q7h!xZ&g!ue+!&$a38!&$a$8!&$a'8!&$a-8!&$a18!&$a%8!&$a-8!&$a'8!$Iy%Q8?!vl3@O1S8A!vl2?O1Q8A!vl2!%'a%8@!vl4!%'a%!s@&!%'OD!v,0!%'[,4!#s;%8!$$~,8!$$~,8C!uT/!#|~'8D!v[4D!v[%E!v[+F!s`/F!v[2E!v[&!%}R-8!%}R'8!#~{&8!#~{1S8IO1S8J!v[2@O1Q8J!v[2!%&[%8I!v[4!%&[%!s@&!%&IH!z<'!v7$!%%]9!w'0!%%i,4`!w'&!%8J,8!%8J,8!%8J-8!%8J'8M!w'4M!w'%N!w'+O!s`/O!w'2N!w'&!#x3-8!#x3'8!$R=%Q8QO!$'$4!v}/!%$i4!u`0!%$u,4c!u`&R!u`-R!u`-!#y+-8!#y+&S8T!u`4!$Cf$8U!u`+!%|+-8V!u`2U!u`&W!sK/W!t,+X!u`'X!ye3Y!y3-!%#u/!s@0!yM%!%#u%!s@&!%#cI!vH0!%#o,4h!vH&Z!vH-Z!vH-[!uA/[!uA+\!vH4!$Oe$8]!vH+!#vT-8^!vH2]!vH&_!sK/_!t,+`!vH'`!vH3a!vH4!$~o%!s@0!vH%!$~o%!s@&!$~]F!|m'!$}qE!vp0!$}},4n!vp&b!vp-b!vp-c!ui/c!ui+d!vp4d!vp%e!vp+f!s`/f!vp2e!vp&g!sK/!#9]+h!vp'hO!$0U8!vm'!$|}4!u`0!#MQ-q!u`&!#JX,8!#JX+S8j!tY/j!tY+k!u`4k!u`%l!u`+!#Fk-8m!u`2l!u`&n!sK/n!t,+o!u`'o!yR3p!y84!$|1%!s@&!${wG!v+0!$|',4v!v+&!$~0,8!$~0,8!$~0-8!$~0'8s!v+4s!v+%t!v++u!s`/u!v+2t!v+&!&Gi-8!#Dy+w!v+'w!v+3x!v+4!${'%!s@&!$zqD!|<'!s|$!$z,@!vT0!$z9,4|!vT&y!vT-y!vT-z!uM/z!uM+{!vT4{!vT%|!vT+!$xl-8}!vT2|!vT&!#J$-8!#J$&S9!#In&90!|<<!vQ%!$y94!u`0!$yE,50!u`%91!u`,91!u`,9!#J<-9!#J<&S93!u`393!u`$94!u`'9!$t3-95!u`194!u`%9!#H<-9!#H<'9!#H<&97!u`6!$x3E!ue0!$x?,54!ue&8!ue-8!ue-9!t^/9!t^+:!ue4:!ue%;!ue+<!s`/<!ue2;!ue&!#GZ-9!#GZ&S9>!ue'>!ue7!$w,A!{V&!$vAF!v50!$vM,59!v5&?!v5-?!v5-@!u-/@!u-+A!v54A!v5%B!v5+!#GI-9C!v52B!v5&D!sK/D!t,+!$l/%Q9E!v57!#o#$!$/iHWf0O2S9Ff1O2S9Gf!t,$Hf3O2S9If4O2S9JO1S9KQ!$uoB!s}0X!$/l;9L!$/l,9M!#Y}$4Q!s0$!$eT&!s=%!uL%!$[e1BQ1rfXO!$\|%XO1O4S9N!sG2!te<Y!ta7f7O2S9OQ!$v6+9P!t/&Q!s0$!$on/Y!yRAZ!t+7f8O2S9QQ!$vH6ZO!$]Y<!$:}$9RQ14!s2$!$]\&!s>&SO2!{J'2!vH:Z!vH'Z!vH%T!sG3[!sG'[!u_&!#3E-ZO!$?E2!s8$!$vB-9U!$H44pB0122S9V!z4,9IO1S9WQ!s:0HO1S9X!s:1GO1S9Y!s:1FO1S9Z!s:/fWO1!s6&1!$w$,9Jf5O2S9!%SK%f!&FH&S9!}z$]O1S9^!uR$!{/:9!$L+%f!#Ih&S9_O2S9`!y-&a!zm+aO1S9bO2S9c!zs'a!zs'S9d!wT&!zX;9O!t6&Y!t6+eO2S9f!y4'1S9gf!z8?9!$y\&Z!~`6!w[<!#z|'|Q13Q!tu89g!{^$fO1S9hO4O3S9i!tR0f2!t0G2aQ!w6%j!w60!vL$!$lz'!t$2!z&$S9k!t++S9l!t/9!y/&!t/$mQ!$r+89b!#3V+`!vq%n!#3Y,!wa1f1O1Q!uf%Q!tC6!$1d,!tC%o!y\9!t7'pf0O2Q!t>>!sS$f!sS%q!tG>1!{I,9[O1S9!$r339p!td$`O1S9sO2S9t!tF=9!$r6&!t8>2a!t8&!$q{09t!$q{4!t%1!tr$OO1S9v!t2@2^Q9\!wz;s!wz,L!v<%w!wzBv!wzG!uG$x!wz69_O1S9y!#;K$zQ!t<>Q9eO1S9{Q!uUB!ws&JO1S9|!ws4y!t]$!#|s$9}!t>=9{!wp>S9~!t8-IO1S:0Q!s:0HO1S:1!s:1GO1S:2!s:1FO1S:3!s:/!#6X$~!x{-JO1S:4!u@09}!x{B{Q5CfYO!u91S:5!u<0:6!t4-!u<$7Q!s:0!u<$8!s:1!u<$9!s:1!u<$:!s:/!u<$!s6+1@!w<$!u?$;!$1F1!uI+z!#<J%X!z5$:<!uQ$!u$1!su1!u$$=!su:!xZ%3LO2Q!sqF!u_$>!sq@7\!sqI!v>$?!sqA^!sqI!vu$@!sqA`!sqG!#<v$!$,S':A!sp7a!spB5M!s\61!$596XO!$59`:B!tY,!{B4!$|d$!{A3!t~7J!t~2f0Q!t$@!#Bo%Y!#Bo&!t2$S:C!t5;!v%/5J!u~3:A!upUO2Q5K!tk-5NQ9N!#?h-X!#D>&!$|l$Y!#F9=!#EO$!#D`$!#F6'!s;$!#F3'S:D!#F6+:CQ9TO3S:EQ22Q9kQ!#EI'Y!#EI%S:FO2S:GO2S:HO2S:IfJQ60Q:DQ:H!va&!$|l5!$|Uf!${W27c!$|Pc!$|7-q!$|7v!s%&6:!xlM!$|O26;!wp&!$|?=9S!#Kc%Q9R!$|?0:EQ:G!$|?$9kQ:Ff0f9!$|?1YO1Q:I!$|?;9\!$8,'!&hb'6Q5B!s?%!$|:$!s?-:@Q41!#R/$O6Q:?Q41Q!#R7$O6Q:>!s5$G!$3T%:=!s5$H!$3T%:;!s5$I!$3T%9x!s5$J!$6D%::Q42!t#,9Q42!t#-8!s5$!t#+7!s5$!t#+4!s5$!t#+u!s5$!t#+3Q6=!t#,2Q6=!t#-1!s5$!t#+0!s5$!t#'9|!s5$!t#+r!s5$!t#'9oQ44Q9[Q9\!s6%mQ45!s6/jQ46!s6/^Q6>!s6-!$8F$9]!#Le$:J!$8F$!s6&!$6m$!s;%:!s;-2a!s;&;!s;/8!s;%6@!s;-5C!s;&A!s;-9ZQ4!v',9YQ4!v'-9X!s5$!v''9W!s5$!v'+K!s5$I!$8[+9[!$8[$!v0'!yk$!%h5-!$4a6VO!$4aJ!%2q$!$4G$!s\$!$4a7!s@$!$4a:!sC,!$4a]:!#xi,:!#xi+!#[{$!$1P$!$:XBU!ukLU!uk-U!uk<U!uk?U!ukhL!uk-L!uk-n!uk+!$:R9T!xoBT!v&LT!v&-T!v&<T!v&?T!v&hM!v&-M!#bv+:N!#ao,:N!#ao%O!$:R3!vL$!$:L9!%$R,6J!t=&!$ww,:!$ww,:!#~j-:!#~j':!$we$:!$we':!#}R$S:T!$:L=R!tF-B!tF&U!tF-U!tF-!#}u-:!#}u&S:!%U6$:X!#dt$:Y!sL$S:Z!$:L=Q!tD-E!tD&[!tD-[!tD-\!tD/\!tD+]!tD%^!tD&!#{e$S:`O!%-?8!s%&:]!zk,:^!vH+!$qj-:a!#gE,:!#|r':`O2S:!&+Y&:!&+Y6!#B;$!%-p7!tM'W!tM-X!tM+!#{<-:!#{<&Q:Z!s8&Y!uk+d!tM'd!tM4!%/I?!tM'!w>$:!$'g':TO!#i{&:!$}e%:!$sf-:!$sf':!$sf&:fO!#rS8!%,@;!#dc%!%+TC!yC$!%+NC!sF$!%+II!s+$!%+Ci!s+$!%+==!%+8$!%+2V!$}p9!%+23!sN$!%+#6:g!|H-g!|H-h!x9/h!x9+i!#7V2:i!|Z%j!zO+!$HS-:k!#p=0:j!y@&l!sK/l!zt+!'G62:m!yQ'm!yQ3S:nO!$z9<:n!$z9@:n!%+#]!zT'!%';8!s+$Gf0O1i2L1ri2M1ei2N1nn10212=12L01021112M1112Nf2O1!xk$=!s+$L!xq'dg01b_S:of4Q1b!#Ag$=Q2;O1S:pQ:oQ1cQ2:!s>%!yEI1CQ:p!vR'!'AK6:q!w6'q!w65r!w6?r!w6Br!w6=B!w6+4!w655O!'GK1h!sB$!'9BD!sr$7f5!$#@34O!#p:2!'WT%!#p:+:s!xD&!vw'9!su%BO3Q!sB+!%0u-O2P!xf%Oi2P1!#47$Pi2Q1!%7q$Qi2R1s!s1$Ro").
Qed.

Lemma gzip0_acc : forall s t, acc s -> ds_pending s = 0 -> deflate_gzip_header s = (t, None) ->
  acc t /\ 0 <= phi s - 10 /\ hk t = hk s /\ ds_status t = BUSY_STATE /\ ds_pending t = 0.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdDeqEarlyU ()) [] "#&,\p%1p%2p%3p%4p%5p%6p'2g0000S10Q10g001VS11f1O1g002eS12g003?S13g003]S14f2!sB$5>S15O3Q!sG$5\S16!sf%6<S17Q13O1O2S18g01d6S19f3!s\$8CS1:Q10Q!sJ&f2g008cS1;!sY%4!sx$Q18g00=aS1<!s1%>Ag00>_S1=Q14g00MWg00O8S1>g00;ES1?Q!s%=g00PYS1@f4g00VjS1Ag00ULS1Bf4O1g01e[S1CO2O2g00CQS1Dg00K0S1EQ!s%'g00DTS1FO1!s$'S1GO2Q1D!sF+CoS1H!s4$H!s%'!sU$S1IO1S1J!sa/K!sa&JO1S1LO2Q15!s'9S1MQ1<Q13Q1=g00IQS1NQ1MO1S1O!tK'I!sz%P!sz&!tF,Q!sa%g00E9S1Rg00EVS1Sg00F3S1Tg00GRS1U!sv$!ur$I4S1VQ1OQ1QO2!su&!u3$WQ15n010!s#$20000!s40!sd$1g9S1X!sn$YkS1YO2O1S1ZO1!u?$O1Q!xf0g00[LQ1Zg00]1!u$%2g00]O!u#%^1O2O4!sY1Q1ZQ!y=+!tN-10!t&2f3!sN,S1[O3S1\!va$3!t'%9ES1]!s4$U!yI:@f8Q1AQ1Bf8O1Q1CO2S1^O2S1_f0O2S1`f!{C$af2O2S1b!wq&c!s-&d!s-&e!s-&fO1S1g!tJ%_FS1hQ1hg00_aS1iQ15g00g=S1jQ1>Q!{-@Q1@f9!tf&9!tf+kO2S1lf1O2f2O2f3!yd@m!yd+Q1NQ1mO1S1nQ!yR%!yE&Q1RQ1SQ1T!ua%oQ1VQ1n!y%+!xyB0O2Q1XO2Q1YO2S1pO1S1qO2Q1iQ1q!z^'!{]$rO1S1s!s{%h!s%$iQ15Q14Q!s\%t!s\&tg00h_S1u!s>&v!sY+!v[&jIS1wQ1B!sF$O1!sC,sQ1v!yl$klS1xg00=DS1yQ1vQ1W!s>$lH!ul$!tc%!t^$z!#4d${O2!s$'i201zpB0120S1|Q!yO,eO1S1}Q!s:0dO1S1~!s:1cO1S20!s:1bO1S21!s:1aO1S22!s:1`O1S23!s:1_O1S24!s:-NQ!yx$25!s4$!vi/!yi/!xh,f0!x_$S26!xb5!t0$l!vc%Vf0!xd$S27!xgT28O1S29!x1%29Q!xW9!sL%:!sL&:Q1u!s9&;!xR0Q!xM%28!xM32;O2Q1xQ1yQ2;!xC$Q!x%/!w|&2<!vH-eO1S2=Q!s:0dO1S2>!s:1!w|$?!s:1!w|$@!s:1!w|$A!s:1!w|$B!s:1!w|$C!s:-U!#3a$!wxH!sh$lO1S2D!}b6!}X$2D!}XY2EO1S2F!wI&F!wo;!sL$G!sL&G!wo$!s9$H!wo8E!wo4H!wo,H!wo;!vL+!v8L!{$:f9!}|$2IQ!zxWJO1S2K!ua&K!v/;!sL$L!sL&L!v/$!s9$M!v/8J!v/4M!v/,M!v/Cu!#8P,f!#7o$2N!y3/!vO%!#7k7!z#&O2Q1V!sP+!y?JS2OO2S2P!v<$S2QO1S2R!zqM!#:B$!td32I!tX&9!tXN!wh&S2S!wk&TO1S2U!wE&U!wk;!sL$VO2S2W!sO$Vf0!we8T!we%S2X!wh+f0!wg'f0!wf/S2Y!wi7jQ!v=%Z!v=2f0O2S2[Q1if0!tt&S2\!sH&!td'!yT$SO1S2]!sG%^!sD$!t[,Q2]!yE,]!t]1_!t]2g00e_S2`!uO$!tb$aQ2`!wy3!t=%b!v_&b!ti+c!tH$^!v@/f0!v:%dQ!t:'i211c!t?$1!uv'4!t:&e!uv&!so%1hQ!ur'!uQ%!w@4S!w@'fQ!u@4!{b&2PO1S2g!t#3!xT,!uA$hO2S2i!uD$h!xT,2fQ!wv1S2j!t$-NO1S2kQ!s:/!#<9$l!s:1eO1S2m!s:1dO1S2n!s:1cO1S2o!s:1bO1S2p!s:1aO1S2q!s:1`O1S2r!s:1_O1S2s!s:-j!v+&t!v+'!ya+!uq&!s]$lO1S2u!x?%v!u}&!ya,u!ya,u!ya1w!vH1x!tD-!vH$yQ!s:/!vH%z!s:1!vH${!s:1!vH$|!s:1!vH$}!s:1!vH$~!s:1aO1S30!s:1`O1S31!s:1_O1S32!s:&!{c&PO1S33!{c6!v?$34!{c%34!{c'35!vJ$!vP%dQ!v,01S36!t%-NO1S37Q!s:/!v,$38!s:1eO1S39!s:1dO1S3:!s:1cO1S3;!s:1bO1S3<!s:1!v,$=!s:1!v,$>!s:1!v,$?!s:&13Q1y!|8$!v0$@Q1D!#N/%!y\&!uo%!}c/u!}c71l!}c&3A!v;$S3B!}f5!t7%!v>$C!t7=!s}&yf0!sJ,S3D!wX&D!tO'!t/<!w3%E!t/EQ3D!t0/!#@v%3F!t0E!x%$G!t0GF!t0/H!t0&H!t0E!xw$I!t0GH!t0/J!t0&J!t0E!ym$K!t0GJ!t0/!#@e%3L!t0E!zc$M!t0GL!t0/N!t0&N!t0E!{Y$O!t0GN!t0/P!t0&P!t0E!|O$Q!t0GP!t0/R!t0&R!t0E!}E$S!t0GR!t0/T!t0&T!t0?u!#GT,!sw5!s%?4!~0$!td/!s0{S3UO2S3V!uD$U!#=5+3AQ!#B,9!uK-!#;&'!sf'Q1u!#IX$O2S3W!sn&!uk&s!sC+!#;&%!s5%!#;-/3X!tA32`Q1^!#8w4!so'i!s2&!#8w'Y!tC$!tI$2dQ!sv0!#AH+!w^/Y!xW4T!v</Z!xW&Z!uQ-!sU-wQ1k!tX$!u0513!#7C$f8O1!t=>!xu@!uQ%!xt~!xt+[!u^&[!u^22[!uQ2p-0!uB$!#`B+leg00mES3\g00n1g00n]S3]!sC%oFS3^!s1&oS3_Q!s%4g010NS3`O1O1S3a!#eb+O2Q!sl$Q!sg$Q3aO2!s1'`O2O3O3g010mO2g011YS3bQ3\O1!s<$29S3c!s5$g012YS3d!s]$d!tW$137S3eQ13f4O2f2g013U!#bq%f1Q!s@%3O2S3fO4g0143S3g!#dG%14QS3hg0155S3i!s;'5`S3jg016?S3kQ3kg016_S3lg017?S3mQ!sQ&Q3jQ!sG$Q!sB%cS3n!t`%8NS3o!vo$H!wX+pg0191g019XS3q!sC$5O2S3r!td$:;S3sO7Q1;Q3kO1Q3h!t4::[S3t!sB7Q!s=;!t~8Q!ty$Q3rg01;?S3uQ!u#&FO2S3vO4Q!t]$!scAvQ3uQ!uB&sO2S3w!s^&O7S3xQ!tvp!t9$p!t-&g01;f!sU7f6O6O7!t1_!u|%IO2!uy+!srWw!sr-E!xq+y!vuGg01<JS3z!sn$y!v}'WO2!{p$<mg01=T!sC$!s@%Q!|?$>7Q1zO1O3!wH+O7S3{O7!yj/!u@:!wpw!u5%!s+Yp!uQ'!#4}+|O3Q!s'OS3}!{%I}!t|$!w_'O7Q!vR%O8O8g01>U!sb,lO2S3~g01?7f0f2g01?iQ1<g00e?S40O2Q12!s6$1@Cf0f2O2Q40O3dg01@!xw%5f!wf$S41i224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x!#7f$6i274__x3!s4$7i284__x4!s4$8i294__p!s^%9!#881!t}$3f1Q!#yQ$!#:d+f!#<x$f1!#[25f2O2S42f5!#;|,f4!s3,s!#o{$xQ1yf3!#_S4!sq&4!t-$2!#\:7!#<0>f3!#<'~!#<''4!u:$iQ43f4!#>^/!um/s!um%!u`$4!#b561000!s++125!s+$6!s+$7!s+$8!s+$9f0!sv$!#>Z%!#B1'w!#t%%!s;+!sI+jf9O1f6f7O7i2:7__arith!y@$:!s^$^O1g01ANS44!#vV-O6Q3Sg01FkS45f8Q1^!s:%?g01HFS46!s:-2g01I^S47!s:,2sg01K:!sK-Qg01C1S48Q!#wS$O6Q3OQ48Q!#w[$O6Q3M!s5$af2!s5%K!s5$!#wk$O6Q3I!s6$c!s6+G!s6$d!s6+E!s6$e!s6+C!s6$f!s6+@Q48Q2NQ2O!tq%e!s6$!#dt$O6Q3>g01RYS49!tp-=Q49!tp-<!s5$!tp+;!s5$!tp,:!s6$!tp,9!s6$!tp,8!s6$!tp,7!s6$!tp,3Q49!tp/a!s6$!tp,1g01DGS4:!tp-0Q4:!tp,2~!s5$!tp'2}!s5$!tp+2|!s6$!tp+2{!s6$!tp+2z!s6$!tp+2y!s6$!tp+2tQ4:!tp/Z!s6$!tp+2rg01EXS4;!tp,2qQ4;!tp-p!s5$!tp+o!s5$!tp,n!s6$!tp,m!s6$!tp,l!s6$!tp,k!s6$!tp,gQ4;!tp/R!s6$!tp+14Q1>Q2Q!#h~$4<!{d$L^S4=!s;'O6Q1BQ!s@&N;S4>!s@/j!s@'OUS4?!s@/u!s@'Q3!s=-2Cg01hWS4@!|'-4g01j0S4A!s:-Bg01kLS4B!vX-AQ4B!vX-@!s5$!vX+?!s5$!vX,>!s6$!vX,=!s6$!vX,5!s6$!vX+1NQ2NO1!s;$!v],3g01l`S4C!tU-2Q4C!tU-1!s5$!tU+0!s5$!tU+1~!s6$!tU+1}!s6$!tU+1g!s6$!tU,U!tU&C!tU,i2;2b!#:#$;Q1GO1i2<2b0!s7$<Q1KO1i2=1b!s6$=Q1LO1Q11!$',G5!$',%5!#5=&2Q!$2N$KO2Q!$1h@4D!#xF/4DO1S4E!#r=<!sH$O2Q1VQ4E!#p`J!sW$!#uJ&O1S4FeQ4Fg01Sl!uVH6!uV&6!uVVG!uV1GO1S4H!uV?G!uV+H!uVXS4If5f0f1O4Q1hQ11!w]%!#<-%g00`=S4JQ4IO1S4!u7$h!#?n$Q4J!sQ$4K!#?s%2Q16!#@7$O2S4Lg00aLS4M!sK%M!sh$!sP,3g00bZS4N!sE%N!sE+!#[F$4!tT%5O3!#?q11!vt%!#?c&4J!wXH7!wX&7!wXVO!wX1OO1S4P!wX?O!wX+P!wXZQO1S4R!w226O1Q4R!v`+4LQ4M!s;%MQ4Q!vz0Q4N!s@%N!s@+!vu'6!vu2!vs&7!xb1ATS4SQ4J!#?p$!$1y$E!$;D+O1O1S4T!sf+!t\'7!t\$f8!t[4!t,$Y!tV/7!tV2f0Q11!t=%!xJR:!xJ&:!xJVU!xJ1UO1S4V!xJ?U!xJ+V!xJZWO1S4X!xJ29O1Q4X!xJ29!xJ&W!vm49!xJ&W!xJ19!xJ7!viO;!vi&;!viVY!vi1YO1S4Z!vi?Y!vi+Z!viZ[O1S4\!vi2:O1Q4\!vi2:!vi&[!vi4:!vi&[!vi1:!vi0!|3&;!z\0!|-$<O1Q!{o6;!{o%<!t=4;!{o4;!{o6!wzO=!wz&=!wzV]!wz1]O1S4^!wz?]!wz+^!#<;Y!wt2=O1!u_K>!u_&>!u_V_!u_1_O1S4`!u_?_!u_+`!z[Za!xj-!y'%=!zC&a!y+4=!zC&a!zC1=!zC5!vV'>!vVM?!vV&?!vVVb!vV1bO1S4c!vV?b!vV+c!vVZd!vV4>!vV&d!vV4>!vV&d!vV1>!vV-!}q&?!}q5@!}q9?!}q%@!t;4?!}q4?!}q6!wg'@!wgMA!wg&A!wgVe!wg1eO1S4f!wg?e!wg+f!}x[!wd1A!wd%!u_GB!u_&B!u_Vg!u_1gO1S4h!u_?g!u_+h!zHZi!xq4A!z-&i!z-1A!z-3!v:'B!v:MC!v:&C!v:Vj!v:1jO1S4k!v:?j!v:+k!v:Zl!v:4B!v:&l!v:1B!v:+!}@&C!}@5D!}@9C!}@%D!t94C!}@4C!}@8!sm%D!wKME!wK&E!wKV!$Jo04mO1S4n!wK?m!wK+n!}@c!v5%E!wH%!u_GF!u_&F!u_Vo!u_1oO1S4p!u_?o!u_+p!u_^!xY'E!yg1!us'F!usMG!us&G!usVq!us1qO1S4r!us?q!us+r!usfFO!#lk,1!u8%!|Z1H!|Z9G!|Z%H!yK4G!|Z4G!#:t;N!t+%!w+II!w+&I!w+Vs!w+1sO1S4t!w+?s!w++t!w+fI!w++!s%+!$+{$!$cX<N!ud&N!ud&S4uO2S4vf0O2S4wf1O2S4x!#qB$y!u\&z!s-&{!s-&|!s-&}O1S4~!t?$!xG+S!$>e&!w@FO!tZ&O!tZ'50O2S51!$cLH52!wC052O1S53!wC6oQ1VQ53!w6K!$U_054!#p6$4Q!s0$2g01U?S55Q1j!s8%!$-}%!z~$1:!wM%g01VVS56!uS&O1g01X8S57!s4$4S58!sQ+Q!sL$!vMHP!vM&P!vM+9O2S5:!vI'!#s<$!vM<;!vM1;O1S5<!zj:!xu$5=!vW$<!vWZ>!vW$57Q!s0$!$r0&!}T$P!}TMQ!uk&Q!}T+S5?!ud'f5!uh@@!uh1@O1S5A!uh;!t$$B!uh$A!uhX!#4`'1!t{%!#5E-!|#,fRO1O1S5CQ14!s2$2Q!yc$!s>'DO2!#5m3!yB1fQ!vw&!s/$4S5E!sG3R!sG'R!w?'!#6F,Q!#6F3Q!#6F1S5Fi2>2StpB112>i2?2H!s2%?i2@2Pf!s2$@!$7J$S5G!#3{+4|O1S5HQ!s:0{O1S5I!s:1zO1S5J!s:1yO1S5K!s:1xO1S5L!s:1wO1S5M!s:1vO1S5N!s:-NQ4}O1S5O!s4$!#4L<!#3K'!$i}:5!$8l$!$ayU5P!#3@'P!xV,!s3%!#3;-!~k>!}j-f!$_'$S5Q!tv::!#9P%f!$_6$S5R!u$US!}i+S!}iC!|k-f2!ti&T!ti:?!ti'2!ti&U!|jX5F!zO%!zI%!zC1V!xg-!zC$WQ!s:0!zC$X!s:1!zC$Y!s:1!zC$Z!s:1!zC$[!s:1!zC$\!s:1!zC$]!s:-U!#<T$!z?I!#4S%!~c$^!#:d;^!#73Y_!zJ+_!zJ/_!zJX!tw$:O1S5!#]15!#9+%`!twZa!zA+a!zAN!t`$?O1S5b!t`6!#7|$b!#7|\!z8=!xm+!xYO!$no:OO1O2S5c!#3tWd!xP+d!xP/d!xPV!#3j9fP!tn%eQ!#3bVf!xG+f!xGL!#3X9fQ!tW%gQ!#3Ps!x>&57Q!#?k'4}!#?5%h!z,/!x^%!#I_:fN!#I^&!sP'!z9JS5iO2S5j!u#$S5kO1S5lQ!#3IN!#Gt$!{j4c!t[&OO!$p~T5m!x2&n!yz+nO1S5oO2S5p!z$'n!z$'S5q!#3UR!#FR$!u'4e!u'&P!u'Wr!x^'1S5sf!#3RO!#AI$!t]4g!t]&Q!t]U!#3RNY!vM$!vb8s!|O$rO1S5tO4O3S5u!uJ0f2!t0HjQ!yp%v!yp0!x9$!$rF$O2Q!t$2Q1YO3S5w!t++S5x!t/9!$hK$!t/%y!s4$!zy0f0O1Q5o!#4P+m!wi%z!#4S;f1O1Q!uf%Q!tC6!$t+,!tC%{Q!|>8!t7'|f0O2Q!t>>!sS$r!sS%}!tG>!#33,5jO1S5!#Ri35|!td$mO1S60O2S61!tF>}!zb&!t87S62!t;-hO1S63Q!s:/4}O1S64!s:1|O1S65!s:1{O1S66!s:1zO1S67!s:1yO1S68!s:1xO1S69!s:1wO1S6:!s:1vO1S6;!s:,1j!v?%6<!v?061!z-/!v07!ud$:O1S6=!v9>>!t5-!v9$?Q!s:/!v9%@!s:1!v9$A!s:1!v9$B!s:1!v9$C!s:1!v9$D!s:1!v9$E!s:1!v9$F!s:1!v9$G!s:&!|8&!v9$H!|8:60!|8,!$-M$6I!|8A!vJ=1S6J!tF-!vJ$KQ!s:/!vJ%L!s:1!vJ$M!s:1!vJ$N!s:1!vJ$O!s:1!vJ$P!s:1!vJ$Q!s:1!vJ$R!s:1!vJ$S!s:&1!$je&!vM%!$dg,Q1!~L8!vK&U!~L$!vR>!sS$:!sS%V!v[3S6W!#6>6!tW%!v^$X!tW=6UQ3D!tK,!sq>!w=%Y!sqAF!sqI!wt$Z!sqAH!sqI!xS$[!sqAJ!sqI!y2$\!sqAL!sqI!yi$]!sqAN!sqI!zH$^!sqAP!sqI!{#$_!sqAR!sqI!{^$`!sqAT!sqB57!#KW66U!$Wb7!s%-4!|G$!$W?T!s0US6aO2S6b!}R=6V!#;X=!vQ'j!u^46b!#9M@6VQ57fPO!t&A2`Q4u!#7::a!#`D'O!#3?$c!#79@!t>A!$s3,!#PS850O1S6dQ3ZO2Q!t:>Q59!t;D!y7+6!#lt%O1S6e!y?4d!y?D!#Jh$!y>~!y>+f!ul>f!ufK!#eS$!uf&g!uf2f0Q!t4@!vL&!#`_$!t>'S6h!tA<!vi/g!viEN!vi~!vi-!zt+NO!#nv8Q6e!#3@%O4Q58!#MG-O!#Iy%g01Y[S6iQ11!#J5$!#i]9!#hs$!#h+$!tF+!s;$!#iW'S6j!#iZ+6hQ5EO3S6kQ1hQ5wQ!#hm'!t4$5O3S6lO2S6mO2S6nO2S6ofGQ6iQ6jQ6n!u6&13Q!$wB%Q!$w;%!$w0$!$vi%2O2f1Q3fO4Q!$vf%!$t{9!$m^Eg01Z6S6p!vU$!s+$3vQ3}O3Q3y!$oQ'!$oF+!$nVD!sq/!sw,p!sw&!$n6%!vX$!$pW'8Q3~Q41!$kq$!$ke$!$k\$!zF$5!s+$6!s+$7!v?,!{^1!zZ@f!zU~!zU/f!$>6%!y_0f1!#xR'!yF%!$i$:f0Q5D!#p]%Q5Cf3O4!$h@%6iQ6kQ6mf1Q6iQ5wQ6lf0f6O4!s$%!#qd%PO1Q6oO2e!vH$>!s+$?!s+$@Q1wQ4uO1Q!$h}$!#{{&O6Q56!s?$g01ZY!sA26`Q45fNQ4u!s5%SQ46!s5-GQ47!s5-;g01]N!s7-_Q48Q!#}#$O6Q6^!s5$w!$^M%6]!s5$x!$^M%6\!s5$!#}?$O6Q6[!s6$z!s6+Z!s6${!s6+Y!s6$|!s6+X!s6$}!s6+TQ48Q5hQ5i!u\%{!s6$!#\}$O6Q6RQ49!tk-Q!s5$!tk+P!s5$!tk+O!s5$!tk,N!s6$!tk,M!s6$!tk,L!s6$!tk,K!s6$!tk,HQ49!tk/y!s6$!tk,FQ4:!tk-E!s5$!tk+D!s5$!tk+C!s5$!tk,B!s6$!tk,A!s6$!tk,@!s6$!tk,?!s6$!tk,<Q4:!tk/v!s6$!tk,:g01\;S6q!tp-9Q6q!tp-8!s5$!tp+7!s5$!tp,6!s6$!tp,5!s6$!tp,4!s6$!tp,3!s6$!tp+5~Q6q!tp/l!s6$!tp+!$hz$5k!#`z$6rO1Q4=!s6'!$hu$!s;%>!s;/j!s;&?!s;-4N!s;$g01^k!s=-57!s='`G!s=/]Q4@!{f,5NQ4A!s5-\Q4B!vQ,5[!s5$!vQ'5Z!s5$!vQ'5Y!s5$!vQ+5X!s6$!vQ+5W!s6$!vQ+5O!s6$!vQ+1NQ5hO1!s;$!vV,MQ4C!tP-L!s5$!tP+K!s5$!tP+J!s5$!tP,I!s6$!tP,H!s6$!tP+4~!s6$!tP,U!tP&C!tP,pB!$hh'!s1$!$hb$!s1$!$h]&!#67$!$HTHK!$&0%KO!$4^S6!$4^06sO1S6!$4^>6!$4^'6!$4^[!#@3&4M!u%$!$@pIL!u\&L!u\Vu!u\1uO1S6v!u\?u!u\+v!$7<b4N!u%$!$/DIM!u\&M!u\Vw!u\1wO1S6x!u\?w!u\+x!u\^hQ11!t~%!$=f0N!$=f8M!$=f$N!$=f3MO!$-F2MO!$-F0pB!#i|2ef=f5f1O3i2A2P!%qF$A!#>4$f1f0O2n21!u5'12!s/&i2B1H!sK$B!#>Y$!sQ+1!sQ3!sL%i2C2_!sX%C!sRC!#?M$!sxED2At!s2$D!sR'0!sR4i2E1FpB212Ei2F2AX!s2$Fi2G1E!sb$GQ1!%G+$1f4!wG55!wG94!wG%5!wG44!wG44!wG2S6y!w>$Ge!sJ$8Q19!sJ%[O3Q!sB+f0!#4{%Gi2H2P!ui%Hi2I1!wa%Ii2J1!us%Ji2K1s!s1$Ko").
Qed.

(*           (G09 speed,     ): pb_gen for gzipg_acc's chain, wider. The level byte is an `if` over the 8-byte state
   (three copies of the chain, which `?f _` does not match), so every stored byte that is not a literal or a variable
   is abstracted; and so is the adler value set_strm stores. acc / phi / hk, status and gzindex read neither, so the
   goal stays provable and projdb walks a much smaller term (proj_simp 1.8 s u at load 123) *)
Local Ltac gz_gen :=
  repeat match goal with
  | |- context [put_byte _ ?c] =>
      lazymatch c with
      | Zpos _ => fail | Zneg _ => fail | Z0 => fail
      | _ => tryif is_var c then fail else (generalize c; let b := fresh "b" in intros b)
      end
  | |- context [cset_adler _ ?v] =>
      tryif is_var v then fail else (generalize v; let a := fresh "a" in intros a)
  end.

Lemma gzipg_acc : forall gzh s t, acc s -> ds_pending s = 0 -> ds_gzhead s <> 0 -> deflate_gzip_header_g gzh s = (t, None) ->
  acc t /\ phi t = phi s - (10 + match gzh_extra gzh with Some _ => 2 | None => 0 end) /\ hk t = hk s
  /\ ds_status t = EXTRA_STATE /\ ds_gzindex t = 0.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdDeqEarlyU ()) [] "#'dkp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2g01n7g0000S10Q10g001VS11f1O1g002eS12g003?S13g003]S14f2!sB$5>S15O3g01afS16Q12Q13g01oUS17f3O1Q15O!s,$2g005\S18!t/%6<S19Q13O1O2S1:g0215S1;f5f4O2g008CS1<Q10Q!sL&f3g008cS1=!s[%4O3g009ES1>g00=aS1?g01b?S1@Q1?!tV$:!s/$:f0g01d6f6O1Q!sy0g00O8S1Ag022^S1B!sU$0g00>AS1Cg00>_S1Dg024@S1Ef7!uC%2O1S1Fg025[S1GQ19g0129S1H!sz$!sg$27:S1If7!t1$;ES1JQ!s%Cg00PYS1Kf7g00VjS1Lg00ULS1M!sm%1e[S1NO2!v:$CQS1Og00K0S1PQ!s%'g00DTS1QO1!s$%S1RO1S1SO2Q1O!sI+CoS1T!s4$T!s%'!sX$S1UO1S1V!sd'O1S1W!sa&VO1S1X!tI$=DS1YQ!s%,?Q13Q1CQ!vF$8VS1Zf8!vF+!sc$Q!s5$n010!s#$20000!s^/Q1E!sY-S1[!s\$!te,\!sd4O2!x0$!w7'3Q1I!sh%OQ!u;%]Q15i201xi211ln1011!s_$210121!sg5g02:1S1^!sl%XQ15!sZH;LS1_!tH+T!vF&`O1S1a!sj:!vb$R8S1bg02<jS1c!sf+!x7+R!wG,dO2O2Q1bg00<dS1eQ!sV'XO2Q!sD+Q!s?-a!s?;O!x_-PQ!y<,O1S1f!s[+S1g!wb'Dg00IQS1hQ1gO1S1i!tt'U!s[%jO2Q1\!sT%g00E9S1kg00EVS1lg00F3S1mg00GRS1n!si$!ur$I4S1oQ1iQ1\!ts%]!xM4!s401!uv&2>ES1p!uA%dO2S1q!s?'?^S1r!s?-s!uq,r!vK1S1tO2!}@CKf6Q1LQ1M!#36$!}%$Q!|S%!{u$!ss$!{h9Q1Z!#3',!{cDFQ!{BJ!sz$]!zTHQ1^!sU%!{'IQ1_!sU%!zn=!vj$c!sL%!yn27O!zH:!sy%!s?;!z+/u!z++Q1hQ1uO1S1vQ!yr0Q1kQ1lQ1mQ1n!sH$O2Q1oQ1v!yYQQ1p!u;+S1wO2S1x!uh/112101S1y!x,$Q1y!sj-10!xC%g02A>S1zO2Q!#9}'S1{!t<1!#9Z0f5!sQ/|O3g00_FS1}Q11!yx%}!#;z&0`=S1~f6O1g00ATS20Q1~!u&%Y!}v'P!#5p+!}<$21!#5a9\!x?<O3!tB'8!sW$3O2S22g00aLS23!tb$23f7O1!sO,3g00bZS24!u$%zO3!s='2B`S25!s=%5O3!t-$2O2i221EpB1122i231bpB0123!#='&!v>/Q1AQ!#<h&!#8^+!sv&2O1S26Q1G!u[00Q1I!sH%!}h%x!xL$r!za6r!za5!~[C5!~[&5O!~[V!u,,!~[C26!~[K!sz$!~[M!sU$!~[M!sU$!~[D6!vx4!s:&!~[7!sy%!s?;!~[-27!~[027O1S28!~[>27!~['28!~[U!u;,!~U629!~U%29!~U6Q!~P1!~?24!~?-2:O3S2;g02DA!{Q$0!s+$8!{W00f0f1i241pi251di261on2001124000120125126i271e!|H$7Q1{Q1|f0O!#H/$0!|D1F!|08!{a$!{C/g!w5/!sE%!w1;f!w0+!sP'!w4I!yz$qO2S2<Q!#<w$!#<`,!#8:/!wU%!tN<6!tN-6!tNRw!xP9=!xP&=!xP;f5!#5-%!v}2[!v}88!v}3!#3Z<8!#3Z%!sY$!#3ZR9O!#GtS!sY,S2>!#3nJ!s[$!#3nL!sU$!#3nL!sU$!#3nC!sL$!#3<1!t7%O2!s?9a!s?;!#3n+!z40!wI$!z4<8!z4-!#<4$!z4MbQ1p!u7-S2?!#:5%!uK5r!uK42<!zp7@!zp&@!zp<6O3g02D^!zr32>!zr8!tE$!zrI9!zr&!sY$!zrS:O!zrT!sY,S2A!zrK!s[$!zrM!sU$!zrM!sU$!zrD:!xM4!s:&!zr7!sy%!s?;!zr:!wI$!zr<9!zr-!sP$!zrS!u72r!uH6r!uH42?!zo7B!zo&B!#<3<0Q!#Fy$0O!#Fy+Q1~!s6$!#Fo$!u;$YQ!#FX6!tT$!#FXE22Q23!sy%3!v?$!#FH+Q24!tJ%!#FC'Q25!s8%!#F>/81tpB0128!|F+!t[+!s30!uE%!#FD8;O!{:,C!}G4f0!}BK;!}B&!sv$!}B7S2D!}E?<O!}EDS2E!}H3!s\,S2!#QaGf!}CP!t,$!}C9S2G!sX5_!sX%!}F9S2H!}I-!sO$dO2S2I!{&,!s=&!#Ub'2J!sB4!}O'S2K!sB4!}R'S2LO!}U1!w\$!}U<;!}U-!sP$!}UJS2M!tR&p!uF-N!s:&r!s:+!tw,r!uW1O!#L[E:!yo&!|f$!yo9O!yo?!{G,!yo>P!s\&2C!y[H0!y[O!tO$!y[;Q!sX5_!sX%!y[;R!y[-;!w;+S!w&,!s=&!y[,T!sB4!y[,U!sB4!y[,VO!y[1!wH$!y[<:!y[-!#5Z$!y[KW!tR&p!uF-X!#GF8Y!#7c%Y!#7c:S2ZO!#7[/Q!s7$!#7\$!te$!#7\4f0!#7WL!su&3!ue$!#7X/!s@%!#7Y/!s9&!#7Z,f0!tF+2F!vc$?!#7C4f0Q1G!|#C!|,'=!|,&=O!#A:U>O!#A:I!vA+!x%2[!xP$O!{\6!t%$!#@VL!sU$!#@VC>O!#@V4!t7%O2!s?9!{P,\!sB4!#@Y9!vh$!{M<=!{M-!sP$!#@YR!u:2r!s7+S2]!tq,r!uN3S2^!{b&^!{b=_O!{b2_!{b+!tz$!{b%\O2S2`!{@5!sS$3!uX$!{@2!s~$!{@1!s9$!{@23!s%@>!#`2$h_S2a!{R$!{JLF!{J&FO1f0O2S2bO2S2c!{O$S2d!{R$S2e!#8\%ff1O2S2gf!vT$hf3O2S2if4O2S2jf5O2S2kf6O2S2lf7O2S2mf8O2S2nf9O2S2o!vo$S2p!s-&qO1S2r!u8$}!s%%g00_aS2sQ15g00g=S2t!}u'!uILG!uI&GO1!t}%uO2S2v!}r2f2O2f3O2f4O2f5O2f6O2f7O2f8O2f9O2f:O2S2w!tx&x!s-&y!x|&zO1S2{O2Q2sQ2{!{r$O2S2|!u?&!u7$Q14Q!sO%}O2S2~!sR$}f!}'&!sK&g00jIS30Q1M!sS%31O1S32O2S33!sL'af0O2g00klS34Q1Yf0!~x$g00lH!|Y$!#gC$`O1S35O1O2S36!t_$37!yX%!z1-0Q20Q32Q!tc$38g01U?S39Q2{!}4$!sF%20Q!ta$fGO!t]$:Q14!s2$2Q39Q2t!s>';O2Q2`O2S3<O3S3=!{[,1<!zZ%g01VVS3>Q!uN%?g01X8S3@!uc$!#_2%!{&$3>!t>+Q3@!s/$4S3A!|=3z!|=&S3B!|@-z!|@+S3C!ui%i291zpB0129!|-%Q3@Q!z0$3D!z0,!wx,!we&Q2aQ2yO1S3E!v`%FQ1}Q!wQ-Q3EO2Q!wM$Q3E!#7H$!w4'G!s,%HO2S3I!s^$!v06Q3?f0O4Q!uR$!t|'!tw025!tw&J!tw&!ss@!uN$!u$$K!s|&S3L!sV$!v@&f0!v:$S3M!#3W&!t<01z!t46!sh%!se+!w7$N!w7-y!w7&S3O!s{82t!u9&P!w2,!{Y'f0O2S3QQ2sf0!|H'3RQ3H!zf238Q39f0!z4%<!xw%!tf-!u/$!tg$SQ3OO2S3T!tW2g00e_S3U!|j$!t\$VQ3U!t\2!ty$!v]$W!~,%3W!tc+X!tA$F!sR,30!t^%S3YQ!x\%!|j6!sJ$!|n$Q39Q3WO1S3Z!u:-!x03>!sV$!x++Q!u>'i2:1c!uC$:!wq'4!u>&[!vt,!ts%1}Q!vp'!zw%!u&/!uv$!uY$\O1S3]O2S3^!u6=]f0O2Q!u%AQ!sq%_!u,2S3`!xy5aQ2pO1S3a!u'6!#6#+!tn$bO2S3c!wL$b!#6#+3^Q!#4w;]Q!s[%d!u#,S3eQ!tV63@!tV&f!v[7!tC&!t|$xO1S3g!xq%h!tO&!~],g!~],g!~]1i!s,%jO2S3k!s^$e!v[7_!~]-!zq3!sJ$5!to&!sk@!uF$!tx$l!~U+m!sV$SQ3MO2S3nO!}N9!u{$o!u{-RQ3j!}23d!}26!t,'!}5&5!~`&pO2S3q!t;3!},&!t;$r!},:!u5$s!},&s!},+t!t6$!w@%YQ!vu%!|v<3b!|v&sO1S3u!|vE!vM'Q!u&0!|q/!u&$v!v?-t!s/'!|q'gO!|q7!uE$wO1S3xO2!u-$S3y!u18x!|q%!t|@Q3w!t}=!{;+>!tH$oO1S3zO1!u&6!|p,!tm${O2S3|!w7${!u>&S3}Q!tv;Q3{!twAf0!tqD0Q!ti73!vp'!xN:f0!tJD!ut'!w9$~O1S4!t[3S41O!#4>6oO1S42!xP7!v9&!#C+1!u;$!t0$3O2S44Q37O2S45!vS743!u/$S46!u2,S47Q!tY63@!tY&8!tY>!u#$wO1S49!t='44!th'aQ49!#4>'49!#4>/4:O2S4;O2S4<!s^&7!vc640!#4>,!vR$=O!#3=6!tw$>!tw-RQ!s~'!uu+46!#3=4!t=4!um$!uG$?!tF1@!tF414!tF&A!tF,!#3H/!sm$B!#3H$4B!#3H&4C!tr'!}g&!vY&4;!ww9!}D%9Q4BO1S4D!u3'!t_/S4E!yV-nO1S4F!tb,!t?+!||,!th$GO2S4H!tk$G!yi&!yK<!sS%IQ!tN+S4J!tQ2K!tQ-mO1S4LQ!s:0lO1S4M!s:1kO1S4N!s:1jO1S4O!s:1iO1S4P!s:1hO1S4Q!s:1gO1S4R!s:1fO1S4S!s:1eO1S4T!s:1dO1S4U!s:1cO1S4V!s:,3@!v}&W!v}6!vj'!s`$vO1S4X!x_%YQ!{}3X!{},X!{}1Z!s,%[!{z&JQ!{W/S4\!tW-!w'$]Q!s:0!w'$^!s:1!w'$_!s:1!w'$`!s:1!w'$a!s:1!w'$b!s:1!w'$c!s:1!w'$d!s:1!w'$e!s:1!w'$f!s:1!w'$g!s:,2t!w'&hQ!~-0[!~-3I!~-K!wS$i!#8W8S4j!tF-!vr$kQ!s:0!vr$l!s:1!vr$m!s:1!vr$n!s:1!vr$o!s:1!vr$p!s:1!vr$q!s:1!vr$r!s:1!vr$s!s:1!vr$t!s:1!vr$u!s:&!#@|%!vr$v!#@|9!vA$w!#4Z%w!#4Z'x!zD$!{#$3YQ!z\%!#@|;4G!#4X%wO1S4yO!#@|B!wY::S4z!u,-!wY${Q!s:0!wY$|!s:1!wY$}!s:1!wY$~!s:1iO1S50!s:1hO1S51!s:1gO1S52!s:1fO1S53!s:1eO1S54!s:1dO1S55!s:1cO1S56!s:&13Q1YQ14!w\%57!#e]&O!#>6,!wC%!#8w-XO!#C`6vO1S58O1S59O2S5:!wm$S5!#9E759f0O2Q!wcAQ!st%<!wg2S5!#<j4!u;&mO1S5>!u;@!#9s%Yf0!sM,S5?O2S5@Q2sQ5?!uV'!u0;Q5?!u10!t]=lO1S5A!t]HQ5?!t^/BO2S5C!t^$B!t^EB!t^JkO1S5D!t^JB!t^/EO2S5F!t^$E!t^EE!t^JjO1S5G!t^JE!t^/HO2S5I!t^$H!t^EH!t^J!}I$J!t^JH!t^/KO2S5L!t^$K!t^EK!t^J!~m$M!t^JK!t^/NO2S5O!t^$N!t^EN!t^JgO1S5P!t^JN!t^/QO2S5R!t^$Q!t^EQ!t^JfO1S5S!t^JQ!t^/TO2S5U!t^$T!t^ET!t^JeO1S5V!t^JT!t^/WO2S5X!t^$W!t^EW!t^JdO1S5Y!t^JW!t^/ZO2S5[!t^$Z!t^EZ!t^JcO1S5\!t^JZ!t^/]!#>P$5]!t[E]!t[C2afF!#Sq-!tJ5!s%E4Q2vO1!u@/!s0~!s04S5^O2S5_!v1$^!#T5+5:!#a:;59Q!s[%`!v;,S5a!v>73@!v>:!t?'Q2a!#oN$O2S5b!tG&!#Js'!sC'!#Jw%!s5%!#J{/5c!s,%d!u+&a!t{&!#><-5<!#Sw0!x45t!tt13RQ!sw'!un+5`!#HhC5<!#pW'!t;;3UQ2b!#F,7!u_&2s!s2&!#F,&5e!uN$!v9$3YQ!uf%!wZ5!#F,%5^O2Q3;O!#E}B!tv>!#`#+!v31!tW%!|e0]!y]/f!|e&f!xA-Q!#C^-2uO1S5gO2!u;$S5h!yr8gQ!sp$!u:A!sr$!w3D1!#u;&FO1O1S5i!uC?!}^F!w]%!}]~!}]@j!v~&j!|A0kQ!vf=j!vfAf0!v`H0!v`-l!v`35!#jP$Q!zV;f0!tU<3A!tD7g01Y[S5mQ!|+2F!|+-F!|++!x3WF!x3~!x3Dn!x3&n!#90%!|315l!s4,a!sH+!#5S+F!#5S0!w88Q5lQ!t5$!#~v$!x#&o!$#P-5l!u~&O2Q!s@%`O2O3S5p!y;5Q5i!#7k%O4S5qQ5qO3S5r!#MS%sO2p-!$/S/g00leg00mES5tg00n1g00n]S5u!sC%oFS5v!s1&oS5wQ!s%4g010NS5x!u/%y!$uM+O2Q!sl$Q!sg$Q5yO2!s1'xO2O3O3g010mO2g011YS5zQ5tO1O3S5{Q1H!s3$g012YS5|!s[$|!$%d$37S5}Q13f4O2f2g013U!$JT$4f1Q!s@%3O2S5~O4S60g0143S61!sI$g014QS62g0155S63!s;'5`S64g016?S65Q65g016_S66g017?S67Q!sQ&Q64Q!sG$Q!sB%cS68!tc%8NS69!vp$!$mT%2S6:g0191S6;g019XS6!wh%5O2S6=O4g01:;S6>O7S6?Q1=Q65O1Q62!t:::[S6@!sB7Q!s=;!u+8Q!u#$Q6=g01;?S6AQ!u,&QO2S6BO4Q6>O7!scBBQ6AQ!uE&aO2S6C!s^&O7S6DQ!tvp!t9$:!t-&g01;f!sU7f6O6O7!t1_!u|%UO2!uy+!srWC!sr-P!xw+E!vuGg01<JS6F!sn$E!v}']O2!|5$<mg01=T!sC$!s@%\O2S6Gg01>7Q35O1O3!wK+O7S6H!s,%I!yp,!uF:!wvw!u;%!s+e:!uc'!#77'6JO3Q!s'OS6K!s3/L!{HIL!u=$!w~'O7Q!vn%O8O8g01>U!sb,6O2S6Mg01?7f0f2g01?iS6NQ1?g00e?S6OO2Q12!s6$1@Cf0f2O2Q6OO3dg01@!$#L$5f!x,$S6Pi2;4__ffpB212;i2<8__varmap!s8$<i2=5__wit!s5$=i2>4__x1pB012>i2?4__x!#=0$?i2@4__x3!s4$@i2A4__x4!s4$Ai2B4__p!s^%B!#8a1!#:<$f!$4-%6Q!#=K-f!#=l$f!#=g6f2O2S6Rf5!#;i,f4!#;h,f3!#;c&f3!#;^4S6S!st&6RQ2sf2!#Gx&6T!#>uRf3!#>\~!#>\'6U!s=9V!#>s$6Vf4!#>n/!v8/a!v8$!v'%4!v'1S6W!#B>$1000!s++12>!s+$?!s+$@!s+$A!s+$Bf0!sy$!#Fn$!#NA+:!#N>'!s@&tfGO1fDfEO7i2C7__arith!y`$CQ5mQ5pQ5s!xu,!#=#%!#<z&!#<o$!#<P%2O2f1Q!#<R$XQ!#<M%!#56BZ6S6Y!|n$!s+%BQ6LO3Q6EO3Q6;Q!sB0!sH+:!sH&S6Z!~u'!~r$2!w1$[Q6GO3!#5R'Q6MQ6P!|K%!|?%!|6%!|-%!{~%!{v%!{T2!#F|'!ytG!#Ef~!#Ef'S6\!s=7!$G~$!#DJ'f0f1!s9%S6]!#DF%!yC5f0Q3;!xu'3:O3!xb-rQ3qQ6NQ22Q5qO2Q5mQ3SQ3pQ6N!v<$zO2!s1'5O2O4S6^O4O4O4Q30Q2bO1g01ANS6_!$LS,O6Q3>!sC'ZYS6`!sC15\g01FkS6afFQ2b!s:%6g01HFS6b!s:,4ug01I^S6c!s:-gg01]NS6d!s:-Vg01K:S6e!sv-Yg01C1S6fQ!$N+%O6Q5VQ6fQ!$N4%O6Q5S!s6$!$N<$O6Q5P!s6$ff1!s5%M!s5$gf2!s5%J!s5$hf3!s5%G!s5$i!~D$6Q5D!s5$jf5!s5%A!s5$kf6!s5%>!s5$lf7!s5%7!s5$mf8!u7%!sS%nf9!sD%5g01RYS6g!u2/4Q6g!u2/3!s6$!u2,2!s6$!u2+1!s5$!u2+0!s5$!u2'4~!s5$!u2'4}!s5$!u2'4|!s5$!u2'4{!s5$!u2'4v!s5$!u2'3z!s5$!u2'4tg01DGS6h!u2-4sQ6h!u2-4r!s6$!u2+4q!s6$!u2'4p!s5$!u2'4o!s5$!u2+n!s5$!u2+m!s5$!u2+l!s5$!u2+k!s5$!u2+h!s5$!w>+>!s5$!u2+fg01\;S6i!u2/eQ6i!u2/d!s6$!u2,c!s6$!u2+b!s5$!u2+a!s5$!u2+`!s5$!u2+_!s5$!u2+^!s5$!u2+]!s5$!u2+W!s5$!u2+8!s5$!u2+Ug01EXS6j!u2/TQ6j!u2/S!s6$!u2,R!s6$!u2+Q!s5$!u2+P!s5$!u2+O!s5$!u2+N!s5$!u2+M!s5$!u2+L!s5$!u2+F!s5$!u2+2!s5$!u2&S6kQ3vg02E:S6lQ!$Wl%O6Q3og02F\S6m!s;/fg02H?S6n!s;/ag02IcS6o!s;/0Q3rO1g02KNS6p!s@/>!s@'M2S6q!s@/[g02NUS6rQ!$Y<%O6Q3Vg02P3S6s!s;/Pg02QNS6t!s;/Jg02RmS6u!s;/Dg02TKS6v!s;-2rg02UkS6w!s;-14Q1AQ2q!$XS$6xO1g01L^S6y!s;'O6Q1MQ!s@&N;S6z!s@-2t!s@'OUS6{!s@/4!s@'^kS6|!s@/5!s@&2WRS6}!s@-3@!sZ'`GS6~!sZ/a!s@'Q3S70!s@,i2D1apB012DQ1NO1i2E2b7!s7$E!#<40!$fJ0EO!$oND7!$a4$!$f19!sh$!$ng972!sX5_!sX%!$ng973O2O1i2F2b6!u4$F!$fC%DO!$cv%74O1i2G2b5!sF$G!$eu+CO!$o#-75O1i2H2b!#HH$H!sN,BO!$fa-76O1i2I2b!#H~$I!sN,AO!$o?-77O1i2J2b!#I\$J!$f|/?O!$f|>?!#?0$o!sP+!$oKJ78O1i2K2b!#JN$K!$g3%?!v&+9O1i2L2b0!sF$LQ2]O!sQ%3!$g9+=!v51:O!$}p1!$b\K<!$b\%<O!$vR:7;!z&?!tW$!z&C<!z&?!uA%!yP:=!z&7!sX$!z&;>!u:%!yv$=!vr+?O!$la,!v[2@!sB4!y^,A!sB4!yR,BO!$mD0!va$!yF<<!yF-!sP$!yFLC!tR&p!uF-D!s:&r!s:-EO2Q7:O2!wV$!s'&zO2S7FO!$lz0!s7$!$lz$<O1!$d@$7G!#hl-23!sK&3!u-$3!se,24!s@%!$lr0!s9%!$lr,eQ13!s%@!#y6%Q1B!#8}&S7HO1S7I!sE$!#r~2!{>&!$iW&7J!uQ&KO1S7L!#P0$7L!#RB&7M!#RB04Q!sO%NO2S7O!sR$N!$MI51M!sN&PO1S7QO2S7R!#xU;7QQ!sv%SQ39Q7L!#P4$<O3S7TQ1!#ql6!s}%UQ3@!t5$!#n6&!vy0K!vy&S7V!v|-K!v|+S7WO!#mF,!#y^'Q!v[%X!v[,!uz+!ug'Q2aQ7JO1S7Y!vC%Z!sD$R!uy'aQ7Y!#k5'7Y!#y^/7[!s,%\O2S7]!s^$!u[77U!#ya+!tw825!tw&^!tw&!ss@!uN$!u$$_!s|&S7`!sV$VQ!$gDB!t#/!s[%!$g7-7J!vp&S7a!sn82t!tw&b!vp,3RQ7\!xw2!xl$!#{^1!t=&SQ7aO2S7c!t,3!$><$!t,%d!$B[8!ul%e!{>&e!{>+f!t-$!x#$3YQ!w\%!zY5!#{T%7N!#on$7eO1S7gO!#{\B!w++Q!u&0!$\Y,!u&%!$HS,!t_%!$?w,!yr%Q!|d3!uE$iO1S7jO2S7k!u1<7jf0O2Q!t|AQ!sq%l!u$2S7m!x64!$Y+-!t{+!~t,!tf$nO2S7o!w0$n!~t,7k!~Y=jQ!s[%p!tw,S7qQ!tN78!tN6!t;'!$U>%S7r!t?&4:!s6%sO2S7t!s;$q!ux67l!|u-!yu41!$ei,!sk@Q!$Ww'S7uQ!$eV7!$Y717s!{e3p!{e6u!$+$83z!{R,!$S$$!un%3Y!un&!{/=nO2!$Vf+Q!{#<!$Z?0O!{#34AQ4EQ6kQ7hQ6r!#Kl,7dQ6s!s6/bQ6t!s6/^Q6u!s6/XQ6v!s6/IQ6w!s6-!#K>$7H!#:B%vO1Q6y!s6'!#K9$!s;%z!s;-2t!s;&{!s;/4!s;&|!s;/5!s;&}!s;-3@!s;&~!sP/a!s;%70!s;,!v1$!#Jn$!s1$!#Jh07!%+s&]O2Q72O2Q!#I3$!sQ$FQ74!s1&GQ75!s1&HQ76!s1&IQ77!s1&JQ78!s1&KQ79!s1&!#FK/!#F44!#F$<!#E[17<!tu/=O2Q!#C~%7?O2Q7@O2Q7AO2Q7BO2Q7CO2Q7DO2Q!#AY2!we$w!#AT2wO1Q!#AE4w!#AE;w!#AE4w!#AE2n0112301!%0w$pB212!#Ka$!%J9$2A!%7hU!%G+12EQ!%6C$5O2Q2GO2Q!%DT%2IO2Q2JO2Q2KO2Q2LO2Q2MO2Q2NO2S7!%+Z$Q7x!%2k;7y!vA3y!#Do';O!%2k'5O2S7z!%2k3!sS%3f;!vX5y!vX5yO!%2kL!#Dr,!#L_DKfB!#LY%B!%2Z%7{O2S7|!%2Z$7}!%2Z$7~!#Ld$80f1O2S81f2O2S82f3O2S83f4O2S84f5O2S85f6O2S86f7O2S87!ux%88!s-&9O1S8:Q!#6>'!#FL4!u'GC!u'&C!%2<%8;O2S8<!%2<MS8!%aA$S8>!s-&?!xE%8@O1S8A!#?K$8A!#?K&8B!t|014Q!sO%CO2S8D!sR$C!#Gc8!sN%EO1S8FO2S8G!#<0;8FQ!sv%HQ39Q8AO1O!%1B3CO1O1S8IQ14!s2$!$1J&!s>&JO2Q7!u=$KO3S8L!#8e7Q!t\%MQ3@!tl$!%184C!%18&CO1O4S8N!zb28@!#H`&8O!ze,!s<%!#H`$8PO!#<#43@Q!xo%Q!xo,!vw+!vd'Q2aQ8?O1S8R!w@%S!sD$G!vv'aQ8R!#H`'8R!#H`/8T!s,%UO2S8V!s^$!uy78Mf0O4Q!uM$!tw825!tw&!$i6&!ss@!uN$!u$$X!s|&S8Y!sV$O!#H`C!t#/!s[%!#H`-8?!#H`&8Z!sn82t!tw&!%+{-RQ8U!yt2!yi$!#?y%8K!x<%!t=&SQ8ZO2S8\O!#@+41M!t,&]!#H`8!ul%^!|;&^!|;+_!t-$!x#$3YQ!w\%!#@W;8C!{+%8^O1S8`!tp-!#@_8!w++Q!u&0!#H`,!u&%!%-%,!t_%!#H`,!yr%Q!}a3!uE$bO1S8cO2S8d!u1<8cf0O2Q!t|AQ!sq%e!u$2S8f!x65aQ88O1S8g!u'6!#3y+!tn$hO2S8i!w8$h!#3y+8d!#3^<cQ!s[%j!u#,S8kQ!tV63@!tV&l!tV6!tC'!t|$>O1S8m!x]%n!tO&!}X,m!}X,m!}X1o!s,%pO2S8q!s^$k!v[68e!}X-!zX41!#IC,!sk@!uF$!tx$r!}P+sQ!%/{:!up%tQ!|X0p!|X3j!|X6s!#IS81M!sz&u!|M:!ti$v!|M&v!|M+w!s{$!vt$3YQ!vQ%!|M=h!|M&vO1S8x!|ME!v%'!$Na:!u&&y!xp-w!v/'!|M'mO!|M7!uE$zO1S8{O2!u-$S8|!u178{!|M%!t|@Q8z!t}=!zo+>!tH$7O1S8}O1!u&6!|L,!tm$~O2S90!w7$~!u>&S91Q!tv;Q8~!twAf0!tqD0Q!ti791!vp&!xN:f0!tJD!ut'=O1S92O1S93!t[2S94O!#3r67O1S95!vL6!v9'!#@Z5!t0%6O2S97!%/b$98!vS796!u/$S99!u2,S9:Q!tY63@!tY&;!tY>!u#$!uY$<!t='97!th'aQ9<!#3r'9<!#3r/9=O2S9>O2S9?!s^&:!vc693!#3r+!vR%!%-B42t!tw&!%-B,3RQ!s~'!uu+99!~|5!t=4!um$!uG$B!tF1C!tF414!tF&!%Ku,!#3H/!sm$E!#3H$9E!#3H&9F!tr'!}g&!vY&9>!ww9!%/b&9EO1S9G!u3'!t_/S9H!yV-6O1S9!#hc,!t?+!||,!th$JO2S9K!tk$J!yi&!yK<!sS%LQ!tN+S9M!tQ2N!tQ-5O1S9OQ!s:04O1S9P!s:13O1S9Q!s:1!{0$R!s:11O1S9S!s:10O1S9T!s:07~O1S9U!s:1}O1S9V!s:1|O1S9W!s:,3@!vU&X!vU6!vB'!tD$<O1S9!#h]$9ZQ!{U3!#h]+9!#h]09!#h]$9!#ed%9MQ!{//S9]!tW-!v[$^Q!s:0!v[$_!s:1!v[$`!s:1!v[$a!s:1!v[$b!s:1!v[$c!s:0!v[%d!s:1!v[$e!s:1!v[$f!s:,2t!v[&!#AV,3RQ9!#hH29L!}6K!w'$h!#7_8S9i!tF-!vJ$jQ!s:0!vJ$k!s:1!vJ$l!s:1!vJ$m!s:1!vJ$n!s:1!vJ$o!s:0!vJ%p!s:1!vJ$q!s:1!vJ$r!s:&!#?\%!vJ$s!#?\9!uq$t!#3:%t!#3:'u!yL$!#je&9!#je@9J!#38%tO1S9v!#?\C!w1::S9w!u,-!w1$xQ!s:0!w1$y!s:1!w1$z!s:1!w1${!s:1!w1$|!s:1!w1$}!s:0!w1%~!s:1}O1S:0!s:1|O1S:1!s:&1!$s>&!w4$:!$AX/!~?+uQ!#7/1!#ly7!wY$:3O1S:4O2S:5!wE$S:6!wH7:4f0O2Q!w;AQ!st%7!w?2S:8O!#9Z3!u;%5O1S:9!u;@!%,X'!u<&!tn;!%,X$!to,!tC=4O1S::!tCA!%,=&!tCDB!tCJ!v8$;!tCA!%+z&!tCDE!tCJ2O1S:<!tCA!%+_&!tCDH!tCJ1O1S:=!tCA!%+D&!tCDK!tCJ0O1S:>!tCA!%+%&!tCDN!tCI!}x$:?!tCA!%'f&!tCDQ!tCJ}O1S:@!tCA!%'K&!tCDT!tCJ|O1S:A!tCA!%'0&!tCDW!tCC2a!$8S$!t24!#Co%Y!s%@4Q8<O!$QA~!$QA+:BO2S:CQ2sQ:B!#L++:5!#Xe;:4Q!s[%D!uy,S:E!u|73@!u|:!t?'Q2a!#ee$O2S:F!tG&!#C:'!sC'!$q++CO!%#Y0:!%mL$:!%iu%:E!t{&!#7{-:7!#Kn0!wr5t!tt13RQ:!%jn2:D!#AWC:7!#fx'!t;;3UQ7{!#?D7!u_&!$vS$!u\$!#?D$:I!uN$!%pW$YQ:!%jV@:BO2Q8J!#?<C!tv>!%#Y,!v30!tW%1}Q!%2]'!x%,Q!#=,-8;O1S:JO2!t{$S:K!yZ8J!%2|$!tzA!sr$!vsD1!#kD&BO1O1S:L!u'6!}+I!w?%!}'~!}'+M!xZ%:M!{g0NQ!vL<!sX$!vL>!%##$!vFD0!vF-O!vF3:NQ!#BP$!y|:f0!tU<8N!tD8!$~z4B!{M-!$GL&!t7&!wlLB!wl~!wl0P!wl&P!#7u%!{R1:O!s4,a!sH+!#4Z+BO!$~`E:OQ!t5$!#t<$!w`&Q!#tn-:O!uj&O2Q!s@$!#{\$S:R!xt5Q:L!#6r%O4S:SQ:SO3S:T!#FA%U!$~`3Q!$|}+Q60!$fj+!$zH7Q!$zjCQ!$tB~!$tB=K!$rXHK!$rX<!$h'L!s+$A!s+$!$pk36QQ!$oO$!$o=16U!y_%6U!$mL%!$lt[C!$lt$!#8{$8I!#;Y'!s@&tfCO1f@fAO7!$g,+:RQ:U!xa-!$li1!$lRI!$l'3K!$lM4!$l4'[Q6=!$l%o6\!$j;+6]!{i&!$j'78J!v+'8I!$j'-!{l$!$j'%:SO2Q!$ib-7{O1Q!$i]$B!$i]-!s>%`!s>1:AQ6afBQ7{!s5%1Q6b!s5,9rQ6c!s5-fQ6d!s5-WQ6e!sb-@Q6fQ!$+d%O6Q:?!s6$}!$`b&:>!s6$~!$`b&:=Q6fQ!$+|$O6Q:<!s5$1!$`b%:;!s5$2!$`b%::!s5$3!$`b%:9!s5$4!$`b%:2!s5$5!$`b%9D!s5$6!$`b%:0Q6g!tg-9~!s6$!tg+9}!s6$!tg+9|Q6g!tg,9{!s5$!tg'9z!s5$!tg'9y!s5$!tg'9x!s5$!tg'9s!s5$!tg'8!t8$!tg+9qQ6h!tg/p!s6$!tg,o!s6$!tg,nQ6h!tg-m!s5$!tg+l!s5$!tg+k!s5$!tg+j!s5$!tg+g!s5$!vP+A!s5$!tg+eQ6i!tg/d!s6$!tg,c!s6$!tg,bQ6i!tg-a!s5$!tg+`!s5$!tg+_!s5$!tg+^!s5$!tg+X!s5$!tg+;!s5$!tg+VQ6j!tg/U!s6$!tg,T!s6$!tg,SQ6j!tg-R!s5$!tg+Q!s5$!tg+P!s5$!tg+O!s5$!tg+I!s5$!tg+5!s5$!tg&S:VQ8yQ6lQ!$4[%O6Q8tQ6m!s6/lQ6n!s6/gQ6o!s6-30Q8uO1Q6p!s;/>!s;&q!s`/aQ6rQ!$5e%O6Q8]Q6s!s6/[Q6t!s6/WQ6u!s6/QQ6v!s6/:Q6w!s6-!$BD$89!$4{$:WO1Q6y!s6'!$BD$!s;%z!s;-2t!s;&{!s;/4!s;&|!s;/5!s;&}!s;-3@!s;&~!sP/a!s;%70!s;,pB!$BD0G!#B00!$_&0AO!$_&D:X!$_&%5O!$_&5!sh$!$_&9:Y!sX5_!sX%!$_&9:Z!$Cy'!$e8$cf@O!$\T%:[!$Cr'!$^V'?O!$_6-:\!$D1'2\!$D1+B!$D1+M!$D1'2XO!$c?H!&Z712P!v+-2QO2Q!&Ws%2SO2Q2TO2Q2UO2Q2VO2Q2WO2Q2XO!$^W3:]O!$@f0!s7$!&U7+7!sK$^!#HD-23!sK&!&Te6!sv%!$@^/!s9%!$^WH!#Wl%Q1B!|T'S:_O1S:`!sE$!#Qv2!vP&!$=t&:a!uK&bO1S:c!#Gn%c!#R4'd!#Ih04Q!sO%eO2S:f!sR$e!$=l8!sN%gO1S:hO2S:i!#WM<hQ!sv%jQ39Q:c!#Ai$KO3S:!$-s63>Q!s}%l!|f$b!#M`+!vs0b!vs&S:m!vv-b!vv+S:!$/K63@Q!v[%!&8H,!uz+!ug'!}q$aO1S:p!vC%q!sD$i!uy'aQ:p!#J~':p!#XV0r!s,%sO2S:t!s^$!u[7:l!#XY+!tw825!tw&u!tw&!ss@!uN$!u$$v!s|&S:w!sV$m!$<oC!t#/!s[%!$<o-:a!vp&S:x!sn82t!tw&!$0=,3RQ:!$Uj2:!$3=5!t=&SQ:xO2S:z!t,3!#ns$!t,%!#ZL8!ul&|!{>&|!{>+!x?%!x#$3YQ!w\%O!#ZL;e!#O_$:|O1S:~!#ZTC!w++Q!u&0!$3H,!u&$;0!v1,:!u0'!#pV&!yr%Q!|d3aO1S;1O1S;2O2S;3!u1<;2f0O2Q!t|AQ!sq%4!u$2S;5!x64!$/s-:!w,114!tf&6O2S;7Q2sQ;6!~t,;3!~Y<;2Q!s[%8!tw,S;9Q!tN7;!tN6!t;'!$+,%S;:!t?&9=!s6%;O2S;<!s;$9!ux6;4!|u-!yu41!$<4,!sk@Q!$-f'S;=!$<+8!$/~1;;!v'2;8!{e5;=!#bx88}!{R,!$&?$!un%3Y!un&!{/<;6O2!$,U+Q!{#<!$1-0O!{#39DQ9HQ:VQ;0Q6r!#CC,:{Q6s!s6/yQ6t!s6/uQ6u!s6/oQ6v!s6/`Q6w!s6-!#C3$:_!#:B$;>!#C3$!s6&!#C3$!s;%z!s;-2t!s;&{!s;/4!s;&|!s;/5!s;&}!s;-3@!s;&~!sP/a!s;%70!s;,!v1$!#C3;:X!#>v,:YO2Q!#AV/!#AG,!#A0`!#A,I5!#A,Z!w?$?!#A$1!s7$!#@q3!s<$!#@q7!sg%!#@q/;?O!$^'E!#E=$601!&q9'!s>$6f7f0O6i2M1H!v8$Mf0O!sA%M!s6$2Q2;!vF%!'E:$!u2,!s6$!#C3$6O!'%z;!'<|$Q!'%zI!sy$3f6!'%z35!um3!s8%!ul-S;!#\-$2eQ1DQ17!sG'2S;Ag02Xo!sa$?Q;AQ1@O3Q!'a3&Q17!'G/&3O1!#]1$!sC0!t7+1!sh&!t,%!'Gc&!st$!s]%g02YJ!tI/f1O4!'A:%:Q1;f6f!yO$:O3Q!t|+!w6%0122i2N1G!s1$Ni2O2P!%,V$Oi2P1!#_d$P!s+$8i2Q1s!s1$Qi2R3gzh!s3$Ro").
Qed.

Lemma land16 : forall x, 0 <= Z.land x 65535 < 65536.
Proof. intros x. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. apply Z.mod_pos_bound. lia. Qed.

Lemma extra_acc : forall gzh s t, acc s -> ds_status s = EXTRA_STATE -> 0 <= ds_gzindex s ->
  (gzh_extra gzh <> None -> ds_gzindex s <= Z.land (gzh_extra_len gzh) 65535) ->
  deflate_extra_state gzh s = (t, None) ->
  acc t /\ phi t = phi s - match gzh_extra gzh with Some _ => Z.land (gzh_extra_len gzh) 65535 - ds_gzindex s | None => 0 end
  /\ hk t = hk s /\ ds_status t = NAME_STATE
  /\ ds_gzindex t = match gzh_extra gzh with Some _ => 0 | None => ds_gzindex s end.
Proof.
  intros gzh s t A Hst G0 GL E. on_hyp E ltac:(unfold deflate_extra_state; rewrite Hst, Z.eqb_refl; cbn [negb]).
  destruct (gzh_extra gzh) as [l|] eqn:EX.
  - specialize (GL ltac:(discriminate)). pose proof (land16 (gzh_extra_len gzh)) as L16.
    rewrite (wrap32_id (Z.land (gzh_extra_len gzh) 65535 - ds_gzindex s)) in E by lia.
    set (lft := Z.land (gzh_extra_len gzh) 65535 - ds_gzindex s) in *.
    destruct (extra_loop (S (S (Z.to_nat lft))) gzh s (ds_pending s) lft) as [[[s1 beg1] lft1] | s1] eqn:EL; [| discriminate].
    pose proof A as (Ab & Ap & Ao & As & Aw).
    destruct (extra_loop_acc (S (S (Z.to_nat lft))) gzh s (ds_pending s) lft s1 beg1 lft1 A ltac:(lia)
                ltac:(rewrite !Nat2Z.inj_succ, Z2Nat.id by lia; nia) EL) as (A1 & Ph1 & L1 & Q1 & H1 & S1).
    on_hyp E ltac:(cbv zeta). injection E as <-.
    set (u := set_pending (copy_extra gzh s1 lft1) _).
    assert (T : ds_pending u = ds_pending s1 + lft1 /\ cs_avail_out (ds_strm u) = cs_avail_out (ds_strm s1)
                /\ cs_avail_in (ds_strm u) = cs_avail_in (ds_strm s1) /\ ds_bi_valid u = ds_bi_valid s1
                /\ ds_status u = ds_status s1 /\ ds_lookahead u = ds_lookahead s1
                /\ ds_pending_buf_size u = ds_pending_buf_size s1) by (unfold u; proj_simp; repeat split; reflexivity).
    pose proof (hcrc_update_proj gzh u beg1) as (Hp & Ho & Hi & Hb & Hs & Hg & Hl & Hz).
    clearbody u. destruct T as (Tp & To & Ti & Tb & Ts & Tl & Tz).
    revert A1 Ph1 H1. unfold acc, phi, hk. proj_simp. rewrite Hp, Ho, Hi, Hb, Hl, Hz, Tp, To, Ti, Tb, Tl, Tz.
    intros A1 Ph1 H1. split; [lia|]. split; [lia|]. repeat split; congruence.
  - on_hyp E ltac:(cbv zeta). injection E as <-. unfold acc, phi, hk in *. proj_simp. split; [lia|]. split; [lia|]. repeat split; reflexivity.
Qed.

Lemma zstrlen_cons : forall c r, zstrlen (c :: r) = if c =? 0 then O else S (zstrlen r).
Proof. reflexivity. Qed.

Lemma zstrlen_skipn_le : forall (l : list Z) n, (zstrlen (skipn n l) <= length l)%nat.
Proof.
  induction l as [|c r IH]; intros n.
  - destruct n; cbn; lia.
  - destruct n as [|m]; cbn [skipn length].
    + rewrite zstrlen_cons. destruct (c =? 0); [lia|]. pose proof (IH O) as H. change (skipn 0 r) with r in H. lia.
    + pose proof (IH m) as H. lia.
Qed.

Lemma name_acc : forall gzh s t, acc s -> ds_status s = NAME_STATE -> 0 <= ds_gzindex s ->
  deflate_name_state gzh s = (t, None) ->
  acc t /\ phi t = phi s - match gzh_name gzh with
                           | Some l => Z.of_nat (zstrlen (skipn (Z.to_nat (ds_gzindex s)) l)) + 1 | None => 0 end
  /\ hk t = hk s /\ ds_status t = COMMENT_STATE
  /\ ds_gzindex t = match gzh_name gzh with Some _ => 0 | None => ds_gzindex s end.
Proof.
  intros gzh s t A Hst G0 E. on_hyp E ltac:(unfold deflate_name_state; rewrite Hst, Z.eqb_refl; cbn [negb]).
  destruct (gzh_name gzh) as [l|] eqn:EN.
  - on_hyp E ltac:(cbn [gz_str]).
    destruct (str_loop (S (length l)) gzh l s (ds_pending s)) as [[s1 beg1] | s1] eqn:EL; [| discriminate].
    destruct (str_loop_acc (S (length l)) gzh l s (ds_pending s) s1 beg1 A G0 ltac:(pose proof (zstrlen_skipn_le l (Z.to_nat (ds_gzindex s))); lia) EL)
      as (A1 & Ph1 & H1 & S1).
    on_hyp E ltac:(cbv zeta). injection E as <-.
    pose proof (hcrc_update_proj gzh s1 beg1) as (Hp & Ho & Hi & Hb & Hs & Hg & Hl & Hz).
    revert A1 Ph1 H1. unfold acc, phi, hk. proj_simp. rewrite Hp, Ho, Hi, Hb, Hl, Hz.
    intros A1 Ph1 H1. split; [lia|]. split; [lia|]. repeat split; congruence.
  - injection E as <-. unfold acc, phi, hk in *. proj_simp. split; [lia|]. split; [lia|]. repeat split; reflexivity.
Qed.

Lemma comment_acc : forall gzh s t, acc s -> ds_status s = COMMENT_STATE -> 0 <= ds_gzindex s ->
  deflate_comment_state gzh s = (t, None) ->
  acc t /\ phi t = phi s - match gzh_comment gzh with
                           | Some l => Z.of_nat (zstrlen (skipn (Z.to_nat (ds_gzindex s)) l)) + 1 | None => 0 end
  /\ hk t = hk s /\ ds_status t = HCRC_STATE.
Proof.
  intros gzh s t A Hst G0 E. on_hyp E ltac:(unfold deflate_comment_state; rewrite Hst, Z.eqb_refl; cbn [negb]).
  destruct (gzh_comment gzh) as [l|] eqn:EN.
  - on_hyp E ltac:(cbn [gz_str]).
    destruct (str_loop (S (length l)) gzh l s (ds_pending s)) as [[s1 beg1] | s1] eqn:EL; [| discriminate].
    destruct (str_loop_acc (S (length l)) gzh l s (ds_pending s) s1 beg1 A G0 ltac:(pose proof (zstrlen_skipn_le l (Z.to_nat (ds_gzindex s))); lia) EL)
      as (A1 & Ph1 & H1 & S1).
    on_hyp E ltac:(cbv zeta). injection E as <-.
    pose proof (hcrc_update_proj gzh s1 beg1) as (Hp & Ho & Hi & Hb & Hs & Hg & Hl & Hz).
    revert A1 Ph1 H1. unfold acc, phi, hk. proj_simp. rewrite Hp, Ho, Hi, Hb, Hl, Hz.
    intros A1 Ph1 H1. split; [lia|]. split; [lia|]. repeat split; congruence.
  - injection E as <-. unfold acc, phi, hk in *. proj_simp. split; [lia|]. split; [lia|]. repeat split; reflexivity.
Qed.

Lemma hcrcst_acc : forall gzh s t, acc s -> ds_status s = HCRC_STATE -> deflate_hcrc_state gzh s = (t, None) ->
  acc t /\ 0 <= phi s - (if gzh_hcrc gzh =? 0 then 0 else 2) /\ hk t = hk s /\ ds_status t = BUSY_STATE
  /\ ds_pending t = 0.
Proof.
  intros gzh s t A Hst E. on_hyp E ltac:(unfold deflate_hcrc_state, need_room; rewrite Hst, Z.eqb_refl; cbn [negb]).
  destruct (Z.eqb_spec (gzh_hcrc gzh) 0) as [H0 | H0]; on_hyp E ltac:(cbn [negb]).
  - on_hyp E ltac:(cbv zeta). fin_step E t. unfold phi, hk.
    refine (conj _ (conj _ (conj _ (conj _ _)))); try assumption; lia.
  - pose proof A as (Ab & Ap & Ao & As & Aw).
    destruct (Z.ltb_spec (ds_pending_buf_size s) (ds_pending s + 2)) as [LT | GE]; on_hyp E ltac:(cbv beta iota zeta).
    + pose proof (fp_acc s A) as (Ph & H & S1 & _ & Z2 & D).
      destruct (Z.eqb_spec (ds_pending (flush_pending s)) 0) as [P0 | P0]; on_hyp E ltac:(cbn [negb]); [| discriminate].
      destruct (D P0) as [A2 F0]. set (x := flush_pending s) in *. clearbody x.
      revert Ph H S1 Z2 A2. unfold acc, phi, hk. intros Ph H S1 Z2 A2.
      fin_step E t. unfold phi, hk. refine (conj _ (conj _ (conj _ (conj _ _)))); try assumption; try lia; congruence.
    + fin_step E t. unfold phi, hk. refine (conj _ (conj _ (conj _ (conj _ _)))); try assumption; try lia; congruence.
Qed.

(** *** the header states of one call, chained *)

(** the bytes each state still writes: the extra field from index [i], a string's rest from [i] and its NUL, the CRC *)
Definition d_extra (gzh : gz_header) (i : Z) : Z :=
  match gzh_extra gzh with Some _ => Z.land (gzh_extra_len gzh) 65535 - i | None => 0 end.
Definition d_str (o : option (list Z)) (i : Z) : Z :=
  match o with Some l => Z.of_nat (zstrlen (skipn (Z.to_nat i) l)) + 1 | None => 0 end.
Definition d_hcrc (gzh : gz_header) : Z := if gzh_hcrc gzh =? 0 then 0 else 2.

Local Ltac sne := unfold INIT_STATE, GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE, BUSY_STATE,
  FINISH_STATE in *; lia.

Lemma comment_chain : forall gzh s t, acc s -> ds_status s = COMMENT_STATE -> 0 <= ds_gzindex s ->
  from_comment gzh s = (t, None) ->
  hk t = hk s /\ ds_status t = BUSY_STATE /\ d_str (gzh_comment gzh) (ds_gzindex s) + d_hcrc gzh <= phi s
  /\ ds_pending t = 0.
Proof.
  intros gzh s t A Hst G0 E. on_hyp E ltac:(unfold from_comment).
  destruct (deflate_comment_state gzh s) as [s1 [rc|]] eqn:E1; on_hyp E ltac:(cbv beta iota); [discriminate|].
  destruct (comment_acc gzh s s1 A Hst G0 E1) as (A1 & Ph1 & H1 & S1).
  destruct (hcrcst_acc gzh s1 t A1 S1 E) as (_ & R & H2 & S2 & P2).
  unfold d_str, d_hcrc. split; [congruence|]. split; [assumption|]. split; [lia | assumption].
Qed.

Lemma name_chain : forall gzh s t, acc s -> ds_status s = NAME_STATE -> 0 <= ds_gzindex s ->
  (gzh_name gzh = None -> ds_gzindex s = 0) -> from_name gzh s = (t, None) ->
  hk t = hk s /\ ds_status t = BUSY_STATE
  /\ d_str (gzh_name gzh) (ds_gzindex s) + d_str (gzh_comment gzh) 0 + d_hcrc gzh <= phi s
  /\ ds_pending t = 0.
Proof.
  intros gzh s t A Hst G0 GN E. on_hyp E ltac:(unfold from_name).
  destruct (deflate_name_state gzh s) as [s1 [rc|]] eqn:E1; on_hyp E ltac:(cbv beta iota); [discriminate|].
  destruct (name_acc gzh s s1 A Hst G0 E1) as (A1 & Ph1 & H1 & S1 & G1).
  assert (G1' : ds_gzindex s1 = 0) by (rewrite G1; destruct (gzh_name gzh); [reflexivity | apply GN; reflexivity]).
  destruct (comment_chain gzh s1 t A1 S1 ltac:(lia) E) as (H2 & S2 & R & P2).
  rewrite G1' in R. unfold d_str in *. split; [congruence|]. split; [assumption|]. split; [lia | assumption].
Qed.

Lemma extra_chain : forall gzh s t, acc s -> ds_status s = EXTRA_STATE -> 0 <= ds_gzindex s ->
  (gzh_extra gzh <> None -> ds_gzindex s <= Z.land (gzh_extra_len gzh) 65535) ->
  (gzh_extra gzh = None -> ds_gzindex s = 0) -> from_extra gzh s = (t, None) ->
  hk t = hk s /\ ds_status t = BUSY_STATE
  /\ d_extra gzh (ds_gzindex s) + d_str (gzh_name gzh) 0 + d_str (gzh_comment gzh) 0 + d_hcrc gzh <= phi s
  /\ ds_pending t = 0.
Proof.
  intros gzh s t A Hst G0 GL GE E. on_hyp E ltac:(unfold from_extra).
  destruct (deflate_extra_state gzh s) as [s1 [rc|]] eqn:E1; on_hyp E ltac:(cbv beta iota); [discriminate|].
  destruct (extra_acc gzh s s1 A Hst G0 GL E1) as (A1 & Ph1 & H1 & S1 & G1).
  assert (G1' : ds_gzindex s1 = 0) by (rewrite G1; destruct (gzh_extra gzh); [reflexivity | apply GE; reflexivity]).
  destruct (name_chain gzh s1 t A1 S1 ltac:(lia) ltac:(intros; exact G1') E) as (H2 & S2 & R & P2).
  rewrite G1' in R. unfold d_extra, d_str in *. split; [congruence|]. split; [assumption|]. split; [lia | assumption].
Qed.

Lemma from_extra_busy : forall gzh s, ds_status s = BUSY_STATE -> from_extra gzh s = (s, None).
Proof.
  intros gzh s Hst. unfold from_extra.
  rewrite (extra_other gzh s) by (rewrite Hst; sne). cbv beta iota.
  unfold from_name. rewrite (name_other gzh s) by (rewrite Hst; sne). cbv beta iota.
  unfold from_comment. rewrite (comment_other gzh s) by (rewrite Hst; sne). cbv beta iota.
  apply hcrc_other. rewrite Hst. sne.
Qed.

(** the header progress the record must agree with (a multi-call fact: the driver re-runs deflateReset before a
    deflateSetHeader on a used stream) *)
Definition gzp (gzh : gz_header) (s : deflate_state) : Prop :=
  (ds_status s = EXTRA_STATE \/ ds_status s = NAME_STATE \/ ds_status s = COMMENT_STATE -> 0 <= ds_gzindex s)
  /\ (ds_status s = EXTRA_STATE -> gzh_extra gzh <> None -> ds_gzindex s <= Z.land (gzh_extra_len gzh) 65535)
  /\ (ds_status s = EXTRA_STATE -> gzh_extra gzh = None -> ds_gzindex s = 0)
  /\ (ds_status s = NAME_STATE -> gzh_name gzh = None -> ds_gzindex s = 0).

(** the header bytes one call writes from the state's status to BUSY_STATE *)
Definition hdr_room (gzh : gz_header) (s : deflate_state) : Z :=
  let st := ds_status s in
  if st =? INIT_STATE then 2 + (if ds_strstart s =? 0 then 0 else 4)
  else if st =? GZIP_STATE then
    (if ds_gzhead s =? 0 then 10
     else 10 + match gzh_extra gzh with Some _ => 2 | None => 0 end + d_extra gzh 0 + d_str (gzh_name gzh) 0
          + d_str (gzh_comment gzh) 0 + d_hcrc gzh)
  else if st =? EXTRA_STATE then d_extra gzh (ds_gzindex s) + d_str (gzh_name gzh) 0 + d_str (gzh_comment gzh) 0 + d_hcrc gzh
  else if st =? NAME_STATE then d_str (gzh_name gzh) (ds_gzindex s) + d_str (gzh_comment gzh) 0 + d_hcrc gzh
  else if st =? COMMENT_STATE then d_str (gzh_comment gzh) (ds_gzindex s) + d_hcrc gzh
  else if st =? HCRC_STATE then d_hcrc gzh
  else 0.

(** rewrite every [ds_status x =? c] by its value under [HS : ds_status x = K] *)
Local Ltac st_rw x HS :=
  lazymatch type of HS with
  | ds_status x = ?K =>
      repeat match goal with
      | |- context [ds_status x =? ?c] =>
          let v := eval vm_compute in (K =? c) in
          let b := fresh "b" in
          assert (b : (ds_status x =? c) = v) by (rewrite HS; reflexivity);
          rewrite b; clear b
      end
  end.

(** a header pass that ends without returning leaves BUSY_STATE, the input count and lookahead, and had room for every
    header byte it wrote *)
Lemma f3g_acc : forall gzh s t, acc s -> ds_pending s = 0 -> gzp gzh s -> dstatus_ok (ds_status s) ->
  ds_status s <> FINISH_STATE -> f3g_spec gzh s = (t, None) ->
  hk t = hk s /\ ds_status t = BUSY_STATE
  /\ (ds_status s <> BUSY_STATE -> ((ds_status s =? INIT_STATE) && (ds_wrap s =? 0)) = false -> hdr_room gzh s <= phi s)
  /\ ds_pending t = 0.
Proof.
  intros gzh s t A P0 (G0 & GL & GE & GN) DS NF E. on_hyp E ltac:(unfold f3g_spec; cbv zeta).
  destruct ((ds_status s =? INIT_STATE) && (ds_wrap s =? 0)) eqn:IW.
  - (* INIT_STATE with wrap 0: BUSY_STATE, no header *)
    assert (SB : ds_status (set_status s BUSY_STATE) = BUSY_STATE) by reflexivity.
    on_hyp E ltac:(cbv beta iota; st_rw (set_status s BUSY_STATE) SB; cbv beta iota).
    rewrite (from_extra_busy gzh _ SB) in E. injection E as <-.
    unfold hk. proj_simp. split; [reflexivity|]. split; [reflexivity|]. split; [intros _ C; congruence | exact P0].
  - on_hyp E ltac:(cbv beta iota).
    unfold dstatus_ok in DS. destruct DS as [S|[S|[S|[S|[S|[S|[S|S]]]]]]];
      [| | | | | | | exfalso; apply NF; rewrite S; reflexivity].
    + (* INIT_STATE: the zlib header *)
      on_hyp E ltac:(st_rw s S; cbv beta iota).
      destruct (deflate_zlib_header s) as [s1 [rc|]] eqn:E1; on_hyp E ltac:(cbv beta iota); [discriminate|].
      destruct (zlib_acc s s1 A P0 E1) as (A1 & R & H1 & S1 & P1).
      on_hyp E ltac:(st_rw s1 S1; cbv beta iota). rewrite (from_extra_busy gzh s1 S1) in E. injection E as <-.
      split; [assumption|]. split; [assumption|].
      split; [intros _ _; unfold hdr_room; st_rw s S; cbv beta iota; lia | exact P1].
    + (* GZIP_STATE *)
      on_hyp E ltac:(st_rw s S; cbv beta iota).
      destruct (Z.eqb_spec (ds_gzhead s) 0) as [H0 | H0].
      * on_hyp E ltac:(rewrite (deflate_gzip_header_g_null gzh s H0)).
        destruct (deflate_gzip_header s) as [s1 [rc|]] eqn:E1; on_hyp E ltac:(cbv beta iota); [discriminate|].
        destruct (gzip0_acc s s1 A P0 E1) as (A1 & R & H1 & S1 & P1).
        on_hyp E ltac:(st_rw s1 S1; cbv beta iota). rewrite (from_extra_busy gzh s1 S1) in E. injection E as <-.
        split; [assumption|]. split; [assumption|].
        split; [intros _ _; unfold hdr_room; st_rw s S; cbv beta iota; rewrite (proj2 (Z.eqb_eq _ _) H0); lia
               | exact P1].
      * destruct (deflate_gzip_header_g gzh s) as [s1 [rc|]] eqn:E1; on_hyp E ltac:(cbv beta iota); [discriminate|].
        destruct (gzipg_acc gzh s s1 A P0 H0 E1) as (A1 & Ph1 & H1 & S1 & G1).
        on_hyp E ltac:(st_rw s1 S1; cbv beta iota).
        pose proof (land16 (gzh_extra_len gzh)) as L16.
        destruct (extra_chain gzh s1 t A1 S1 ltac:(lia) ltac:(intros; lia) ltac:(intros; exact G1) E)
          as (H2 & S2 & R & P2).
        rewrite G1 in R. split; [congruence|]. split; [assumption|].
        split; [intros _ _; unfold hdr_room; st_rw s S; cbv beta iota; rewrite (proj2 (Z.eqb_neq _ _) H0); lia
               | exact P2].
    + (* EXTRA_STATE *)
      on_hyp E ltac:(st_rw s S; cbv beta iota).
      destruct (extra_chain gzh s t A S (G0 ltac:(rewrite S; sne)) (GL S) (GE S) E) as (H2 & S2 & R & P2).
      split; [assumption|]. split; [assumption|].
      split; [intros _ _; unfold hdr_room; st_rw s S; cbv beta iota; lia | exact P2].
    + (* NAME_STATE *)
      on_hyp E ltac:(st_rw s S; cbv beta iota; unfold from_extra; rewrite (extra_other gzh s) by (rewrite S; sne);
                     cbv beta iota).
      destruct (name_chain gzh s t A S (G0 ltac:(rewrite S; sne)) (GN S) E) as (H2 & S2 & R & P2).
      split; [assumption|]. split; [assumption|].
      split; [intros _ _; unfold hdr_room; st_rw s S; cbv beta iota; lia | exact P2].
    + (* COMMENT_STATE *)
      on_hyp E ltac:(st_rw s S; cbv beta iota; unfold from_extra; rewrite (extra_other gzh s) by (rewrite S; sne);
                     cbv beta iota; unfold from_name; rewrite (name_other gzh s) by (rewrite S; sne); cbv beta iota).
      destruct (comment_chain gzh s t A S (G0 ltac:(rewrite S; sne)) E) as (H2 & S2 & R & P2).
      split; [assumption|]. split; [assumption|].
      split; [intros _ _; unfold hdr_room; st_rw s S; cbv beta iota; lia | exact P2].
    + (* HCRC_STATE *)
      on_hyp E ltac:(st_rw s S; cbv beta iota; unfold from_extra; rewrite (extra_other gzh s) by (rewrite S; sne);
                     cbv beta iota; unfold from_name; rewrite (name_other gzh s) by (rewrite S; sne); cbv beta iota;
                     unfold from_comment; rewrite (comment_other gzh s) by (rewrite S; sne); cbv beta iota).
      destruct (hcrcst_acc gzh s t A S E) as (_ & R & H2 & S2 & P2).
      split; [assumption|]. split; [assumption|].
      split; [intros _ _; unfold hdr_room, d_hcrc; st_rw s S; cbv beta iota; lia | exact P2].
    + (* BUSY_STATE *)
      on_hyp E ltac:(st_rw s S; cbv beta iota). rewrite (from_extra_busy gzh s S) in E. injection E as <-.
      split; [reflexivity|]. split; [assumption|]. split; [intros C; contradiction | exact P0].
Qed.

(* ===================================================================== *)
(** ** The guard's arithmetic against the header bytes *)
(* ===================================================================== *)

Lemma w64_le : forall x, 0 <= x -> 0 <= wrap64 x <= x.
Proof.
  intros x H. unfold wrap64. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  split; [apply Z.mod_pos_bound; lia | apply Z.mod_le; lia].
Qed.

Lemma w64_id : forall x, 0 <= x < 2 ^ 64 -> wrap64 x = x.
Proof.
  intros x H. unfold wrap64. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  apply Z.mod_small. lia.
Qed.

(** name each innermost [wrap64 x] as a variable bounded by [0 <= w <= x] *)
Local Ltac w64_tac :=
  repeat match goal with
  | |- context [wrap64 ?x] =>
      lazymatch x with
      | context [wrap64 _] => fail
      | _ => let W := fresh "W" in assert (W : 0 <= wrap64 x <= x) by (apply w64_le; lia);
             let w := fresh "w" in set (w := wrap64 x) in *; clearbody w
      end
  end.

(** drop the header-record premises a case does not use, and fire the ones it does *)
Local Ltac gz_clean s :=
  repeat match goal with
  | H : ?a = ?a -> _ |- _ => specialize (H eq_refl)
  | H : Some _ <> None -> _ |- _ => specialize (H ltac:(discriminate))
  | H : Some _ = None -> _ |- _ => clear H
  | H : None <> None -> _ |- _ => clear H
  | H : ds_status s = ?K -> _, S : ds_status s = ?K |- _ => specialize (H S)
  | H : ds_status s = ?K -> _, S : ds_status s = ?K' |- _ => clear H
  end.

(** what the guard counts for the gzip header states is at most what they write (the record agreeing with the progress) *)
Lemma gz_left_room : forall gzh s, gzp gzh s ->
  ds_status s = GZIP_STATE \/ ds_status s = EXTRA_STATE \/ ds_status s = NAME_STATE \/ ds_status s = COMMENT_STATE
  \/ ds_status s = HCRC_STATE ->
  0 <= dslp_gz_left gzh s (ds_status s) <= hdr_room gzh s.
Proof.
  intros gzh s (G0 & GL & GE & GN) HS. pose proof (land16 (gzh_extra_len gzh)) as L16.
  destruct HS as [S|[S|[S|[S|S]]]];
    unfold dslp_gz_left, hdr_room, d_extra, d_str, d_hcrc; cbv zeta; st_rw s S; cbv beta iota;
    destruct (Z.eqb_spec (ds_gzhead s) 0) as [H0|H0];
    destruct (gzh_extra gzh) as [ex|] eqn:EX; destruct (gzh_name gzh) as [nm|] eqn:EN;
    destruct (gzh_comment gzh) as [cm|] eqn:EC; destruct (Z.eqb_spec (gzh_hcrc gzh) 0) as [HC|HC];
    cbv beta iota delta [orb andb negb DslZlib.is_some gz_str]; gz_clean s; w64_tac; lia.
Qed.

(* ===================================================================== *)
(** ** The guard's soundness: a call with a bad window that the guard lets through reaches no compressor *)
(* ===================================================================== *)

Lemma hdr_room_eq : forall gzh s t, ds_status t = ds_status s -> ds_strstart t = ds_strstart s ->
  ds_gzhead t = ds_gzhead s -> ds_gzindex t = ds_gzindex s -> hdr_room gzh t = hdr_room gzh s.
Proof. intros gzh s t A B C D. unfold hdr_room. rewrite A, B, C, D. reflexivity. Qed.

Lemma bb_range : forall b, 0 <= dslp_bit_bytes b <= 2.
Proof. intros b. unfold dslp_bit_bytes. destruct (16 <=? b); [lia|]. destruct (8 <=? b); lia. Qed.

(** the guard after its first checks, as a function of the room [out] and the bit count [bits] left by the pending flush *)
Definition g_tail (gzh : gz_header) (s : deflate_state) (ai flush out bits : Z) : bool :=
  let st := if (ds_status s =? INIT_STATE) && (ds_wrap s =? 0) then BUSY_STATE else ds_status s in
  let need := if st =? INIT_STATE then 2 + (if negb (ds_strstart s =? 0) then 4 else 0)
              else if (st =? GZIP_STATE) || (st =? EXTRA_STATE) || (st =? NAME_STATE) || (st =? COMMENT_STATE)
                      || (st =? HCRC_STATE)
              then dslp_gz_left gzh s st
              else if negb (ds_pending s =? 0) then wrap64 (ds_pending s + dslp_bit_bytes (ds_bi_valid s)) else 0 in
  let hdr := negb (st =? BUSY_STATE) && negb (st =? FINISH_STATE) in
  if hdr && (out <? wrap64 (need + dslp_bit_bytes bits)) then false
  else
    let st := if hdr then BUSY_STATE else st in
    negb (ai =? 0) || negb (ds_lookahead s =? 0) || (negb (flush =? Z_NO_FLUSH) && negb (st =? FINISH_STATE)).

Lemma guard_split : forall gzh s ai ao flush,
  dslp_deflate_bad gzh s ai ao flush =
  if negb (dslp_window_bad s) then false
  else if (flush <? 0) || (Z_BLOCK <? flush) || (ao =? 0) then false
  else if (ds_status s =? FINISH_STATE) && negb (flush =? Z_FINISH) then false
  else
    let pend := negb (ds_pending s =? 0) in
    let need0 := wrap64 (ds_pending s + dslp_bit_bytes (ds_bi_valid s)) in
    if pend && (ao <=? need0) then false
    else if negb pend && (ai =? 0) && (RANK flush <=? RANK (ds_last_flush s)) && negb (flush =? Z_FINISH) then false
    else if (ds_status s =? FINISH_STATE) && negb (ai =? 0) then false
    else g_tail gzh s ai flush (if pend then ao - need0 else ao)
           (if pend then (if 16 <=? ds_bi_valid s then 0 else if 8 <=? ds_bi_valid s then ds_bi_valid s - 8
                          else ds_bi_valid s)
            else ds_bi_valid s).
Proof. reflexivity. Qed.

(** close a goal [b = true] against [BC : b' = true] when both are boolean combinations of the same tests *)
Local Ltac bool_close BC :=
  revert BC; repeat match goal with |- context [?x =? ?y] => destruct (x =? y) end; cbn;
  intros; first [reflexivity | discriminate | congruence].

(** evaluate the goal's [a =? b] tests between closed constants (state codes) *)
Local Ltac const_eqb :=
  repeat match goal with
  | |- context [?a =? ?b] =>
      let v := eval vm_compute in (a =? b) in
      lazymatch v with true => idtac | false => idtac end;
      let e := fresh "e" in assert (e : (a =? b) = v) by reflexivity; rewrite e; clear e
  end.

(** a FINISH_STATE stream reaches the compressor exactly when the guard's last test holds *)
Lemma g_tail_fin : forall gzh s s1 flush out bits, ds_status s = FINISH_STATE ->
  cs_avail_in (ds_strm s1) = cs_avail_in (ds_strm s) -> ds_lookahead s1 = ds_lookahead s -> ds_status s1 = ds_status s ->
  blocks_cond s1 flush = true -> g_tail gzh s (cs_avail_in (ds_strm s)) flush out bits = true.
Proof.
  intros gzh s s1 flush out bits FI I1 L1 S1 BC. unfold blocks_cond in BC. rewrite I1, L1, S1 in BC.
  revert BC. st_rw s FI. intros BC. unfold g_tail. cbv zeta.
  do 3 (st_rw s FI; cbv beta iota delta [andb orb negb]). bool_close BC.
Qed.

(** a header pass that completes: the guard counted at most the room the header used, so its last test decides *)
Lemma g_tail_hdr : forall gzh s s1 s2 flush out bits,
  dstatus_ok (ds_status s) -> ds_status s <> FINISH_STATE -> gzp gzh s ->
  acc s1 -> ds_pending s1 = 0 -> ds_status s1 = ds_status s -> cs_avail_in (ds_strm s1) = cs_avail_in (ds_strm s) ->
  ds_lookahead s1 = ds_lookahead s -> ds_gzindex s1 = ds_gzindex s -> ds_strstart s1 = ds_strstart s ->
  ds_gzhead s1 = ds_gzhead s -> ds_wrap s1 = ds_wrap s ->
  phi s1 = out - dslp_bit_bytes bits ->
  f3g_spec gzh s1 = (s2, None) -> blocks_cond s2 flush = true ->
  g_tail gzh s (cs_avail_in (ds_strm s)) flush out bits = true.
Proof.
  intros gzh s s1 s2 flush out bits DS NF GP A1 P1 S1 I1 L1 G1 T1 H1 W1 Ph F3 BC.
  assert (GP1 : gzp gzh s1) by (unfold gzp in *; rewrite S1, G1; exact GP).
  assert (DS1 : dstatus_ok (ds_status s1)) by (rewrite S1; exact DS).
  destruct (f3g_acc gzh s1 s2 A1 P1 GP1 DS1 ltac:(rewrite S1; exact NF) F3) as (H2 & S2 & R2 & _).
  unfold hk in H2. injection H2 as I2 L2.
  unfold blocks_cond in BC. rewrite I2, L2, I1, L1, S2 in BC. revert BC. const_eqb. intros BC.
  rewrite (hdr_room_eq gzh s s1 S1 T1 H1 G1), S1, W1 in R2.
  pose proof (bb_range bits) as BBr.
  unfold g_tail. cbv zeta.
  destruct ((ds_status s =? INIT_STATE) && (ds_wrap s =? 0)) eqn:IW.
  - cbv beta iota. const_eqb. cbv beta iota delta [negb andb orb]. bool_close BC.
  - cbv beta iota. assert (R3 : ds_status s <> BUSY_STATE -> hdr_room gzh s <= phi s1) by (intros X; exact (R2 X eq_refl)).
    clear R2.
    unfold dstatus_ok in DS. destruct DS as [S|[S|[S|[S|[S|[S|[S|S]]]]]]];
      [| | | | | | | exfalso; apply NF; exact S].
    7: { do 3 (st_rw s S; cbv beta iota delta [andb orb negb]). bool_close BC. }
    all: specialize (R3 ltac:(rewrite S; sne)).
    all: do 3 (st_rw s S; cbv beta iota delta [andb orb negb]).
    all: match goal with |- context [?o <? wrap64 (?nd + dslp_bit_bytes ?b)] =>
           assert (LT : (o <? wrap64 (nd + dslp_bit_bytes b)) = false) end.
    all: try apply Z.ltb_ge.
    1: { revert R3. unfold hdr_room. st_rw s S. cbv beta iota. intros R3.
         destruct (Z.eqb_spec (ds_strstart s) 0); cbv beta iota delta [negb] in *;
         match goal with |- wrap64 ?x <= _ => pose proof (w64_le x ltac:(lia)) end; lia. }
    all: try (pose proof (gz_left_room gzh s GP ltac:(rewrite S; unfold GZIP_STATE, EXTRA_STATE, NAME_STATE, COMMENT_STATE, HCRC_STATE; lia)) as GZ;
              pose proof (w64_le (dslp_gz_left gzh s (ds_status s) + dslp_bit_bytes bits) ltac:(lia)); lia).
    all: rewrite LT; cbv beta iota delta [andb]; const_eqb; cbv beta iota delta [negb andb orb]; bool_close BC.
Qed.

(** after the pending flush: the FINISH_STATE and header cases of f2_spec, given the state [s1] the flush left *)
Lemma refused_after_flush : forall gzh s s1 s' flush out bits,
  dstatus_ok (ds_status s) -> gzp gzh s ->
  acc s1 -> ds_pending s1 = 0 -> ds_status s1 = ds_status s -> cs_avail_in (ds_strm s1) = cs_avail_in (ds_strm s) ->
  ds_lookahead s1 = ds_lookahead s -> ds_gzindex s1 = ds_gzindex s -> ds_strstart s1 = ds_strstart s ->
  ds_gzhead s1 = ds_gzhead s -> ds_wrap s1 = ds_wrap s -> phi s1 = out - dslp_bit_bytes bits ->
  match (if ds_status s =? FINISH_STATE then F2Fin s1 else F2Hdr s1) with
  | F2Ret s'' rc => FrontRet s'' rc
  | F2Fin s'' => blocks_or_idle s'' flush
  | F2Hdr s'' => match f3g_spec gzh s'' with (s3, Some rc) => FrontRet s3 rc | (s3, None) => blocks_or_idle s3 flush end
  end = FrontBlocks s' ->
  g_tail gzh s (cs_avail_in (ds_strm s)) flush out bits = true.
Proof.
  intros gzh s s1 s' flush out bits DS GP A1 P1 S1 I1 L1 G1 T1 H1 W1 Ph F.
  destruct (Z.eqb_spec (ds_status s) FINISH_STATE) as [FI | FI]; on_hyp F ltac:(cbv beta iota).
  - on_hyp F ltac:(unfold blocks_or_idle).
    destruct (blocks_cond s1 flush) eqn:BC; [| destruct (flush =? Z_NO_FLUSH); discriminate].
    exact (g_tail_fin gzh s s1 flush out bits FI I1 L1 S1 BC).
  - destruct (f3g_spec gzh s1) as [s2 [rc|]] eqn:F3; [discriminate|].
    on_hyp F ltac:(unfold blocks_or_idle).
    destruct (blocks_cond s2 flush) eqn:BC; [| destruct (flush =? Z_NO_FLUSH); discriminate].
    exact (g_tail_hdr gzh s s1 s2 flush out bits DS FI GP A1 P1 S1 I1 L1 G1 T1 H1 W1 Ph F3 BC).
Qed.

(** THE GUARD'S SOUNDNESS: with a bad window, a deflate call that would reach the compressor (deflate_blocks' body)
    is one the 14x guard refuses.  Single-state premises: the counter ranges ([acc]) and the header record agreeing
    with the header progress ([gzp]). *)
Theorem bad_window_refused : forall gzh s flush s',
  acc s -> gzp gzh s -> dslp_window_bad s = true ->
  front_spec_g gzh s flush = FrontBlocks s' ->
  dslp_deflate_bad gzh s (cs_avail_in (ds_strm s)) (cs_avail_out (ds_strm s)) flush = true.
Proof.
  intros gzh s flush s' A GP W F.
  pose proof A as (Ab & Ap & Ao & As & Aw).
  on_hyp F ltac:(unfold front_spec_g, f1_spec).
  destruct (deflateStateCheck s || (Z_BLOCK <? flush) || (flush <? 0)) eqn:C1; [discriminate|].
  destruct ((ds_status s =? FINISH_STATE) && negb (flush =? Z_FINISH)) eqn:C2; [discriminate|].
  destruct (cs_avail_out (ds_strm s) =? 0) eqn:C3; [discriminate|].
  apply orb_false_iff in C1 as [C1 C1c]. apply orb_false_iff in C1 as [C1a C1b].
  assert (DS : dstatus_ok (ds_status s)) by (apply deflateStateCheck_ok; exact C1a).
  assert (O1 : cs_avail_out (ds_strm s) <> 0) by (apply Z.eqb_neq; exact C3).
  rewrite guard_split, W, C1c, C1b, C3, C2. cbn [negb andb orb].
  on_hyp F ltac:(cbn [negb andb orb]; unfold f2_spec; cbv zeta).
  set (s0 := set_last_flush s flush) in F.
  assert (K0 : ds_pending s0 = ds_pending s /\ ds_strm s0 = ds_strm s /\ ds_bi_valid s0 = ds_bi_valid s
               /\ ds_status s0 = ds_status s /\ ds_lookahead s0 = ds_lookahead s /\ ds_gzindex s0 = ds_gzindex s
               /\ ds_wrap s0 = ds_wrap s /\ ds_strstart s0 = ds_strstart s /\ ds_gzhead s0 = ds_gzhead s
               /\ ds_pending_buf_size s0 = ds_pending_buf_size s) by (unfold s0; proj_simp; repeat split; reflexivity).
  clearbody s0. destruct K0 as (K0p & K0s & K0b & K0st & K0l & K0g & K0w & K0t & K0h & K0z).
  assert (A0 : acc s0) by (unfold acc in *; rewrite K0p, K0s, K0b, K0z; exact A).
  on_hyp F ltac:(rewrite ?K0p, ?K0s, ?K0st).
  pose proof (bb_range (ds_bi_valid s)) as BBs.
  destruct (Z.eqb_spec (ds_pending s) 0) as [P0 | P0].
  - (* nothing pending: no flush *)
    cbn [negb andb orb]. on_hyp F ltac:(cbn [negb andb orb]).
    destruct ((cs_avail_in (ds_strm s) =? 0) && (RANK flush <=? RANK (ds_last_flush s)) && negb (flush =? Z_FINISH)) eqn:C5;
      [on_hyp F ltac:(unfold err_return; cbv beta iota zeta); discriminate|].
    cbn [negb andb orb]. on_hyp F ltac:(cbn [negb andb orb]; rewrite ?K0st, ?K0s).
    destruct ((ds_status s =? FINISH_STATE) && negb (cs_avail_in (ds_strm s) =? 0)) eqn:C4;
      [on_hyp F ltac:(unfold err_return; cbv beta iota zeta); discriminate|].
    cbn [negb andb orb]. on_hyp F ltac:(cbn [negb andb orb]).
    apply (refused_after_flush gzh s s0 s' flush (cs_avail_out (ds_strm s)) (ds_bi_valid s) DS GP A0
             ltac:(rewrite K0p; exact P0) K0st ltac:(rewrite K0s; reflexivity) K0l K0g K0t K0h K0w
             ltac:(unfold phi; rewrite K0s, K0p, K0b, P0; lia) F).
  - (* pending bytes: the flush, which must leave room *)
    cbn [negb andb orb]. on_hyp F ltac:(cbn [negb andb orb]; cbv zeta).
    pose proof A0 as (Ab0 & Ap0 & Ao0 & As0 & Aw0).
    pose proof (flush_pending_counts s0 Ab0 ltac:(lia) Ao0 ltac:(lia)) as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6).
    cbv zeta in Q1, Q2. rewrite K0p, K0s, K0b in Q1, Q2. rewrite K0s in Q3. rewrite K0st in Q4. rewrite K0l in Q5.
    pose proof (fp_keep s0) as (Kg & Kz & Kt & Kh & Kw).
    set (s1 := flush_pending s0) in *. clearbody s1.
    destruct (Z.eqb_spec (cs_avail_out (ds_strm s1)) 0) as [O0 | O0];
      [on_hyp F ltac:(cbn [negb andb orb]); discriminate|].
    on_hyp F ltac:(cbn [negb andb orb]; rewrite Q4, Q3).
    assert (P1 : ds_pending s1 = 0) by lia.
    assert (OS : cs_avail_out (ds_strm s1) = cs_avail_out (ds_strm s) - (ds_pending s + dslp_bit_bytes (ds_bi_valid s)))
      by lia.
    rewrite (w64_id (ds_pending s + dslp_bit_bytes (ds_bi_valid s))) by lia.
    rewrite (proj2 (Z.leb_gt (cs_avail_out (ds_strm s)) (ds_pending s + dslp_bit_bytes (ds_bi_valid s))) ltac:(lia)).
    cbn [negb andb orb].
    destruct ((ds_status s =? FINISH_STATE) && negb (cs_avail_in (ds_strm s) =? 0)) eqn:C4;
      [on_hyp F ltac:(unfold err_return; cbv beta iota zeta); discriminate|].
    cbn [negb andb orb]. on_hyp F ltac:(cbn [negb andb orb]).
    assert (BB0 : dslp_bit_bytes (if 16 <=? ds_bi_valid s then 0 else if 8 <=? ds_bi_valid s then ds_bi_valid s - 8
                                  else ds_bi_valid s) = 0)
      by (apply bb_small; destruct (Z.leb_spec 16 (ds_bi_valid s)); [lia|]; destruct (Z.leb_spec 8 (ds_bi_valid s)); lia).
    assert (A1 : acc s1) by (unfold acc in *; rewrite P1, Kz, K0z; lia).
    apply (refused_after_flush gzh s s1 s' flush
             (cs_avail_out (ds_strm s) - (ds_pending s + dslp_bit_bytes (ds_bi_valid s)))
             (if 16 <=? ds_bi_valid s then 0 else if 8 <=? ds_bi_valid s then ds_bi_valid s - 8 else ds_bi_valid s)
             DS GP A1 P1 ltac:(rewrite Q4; reflexivity) Q3 Q5
             ltac:(rewrite Kg; exact K0g) ltac:(rewrite Kt; exact K0t) ltac:(rewrite Kh; exact K0h)
             ltac:(rewrite Kw; exact K0w)
             ltac:(unfold phi; rewrite BB0, P1, (bb_small (ds_bi_valid s1)) by lia; lia) F).
Qed.

(** the form the bridge uses: a call the guard lets through with a bad window ends in FrontRet or FrontIdle *)
Corollary guard_no_blocks : forall gzh s flush s', acc s -> gzp gzh s -> dslp_window_bad s = true ->
  dslp_deflate_bad gzh s (cs_avail_in (ds_strm s)) (cs_avail_out (ds_strm s)) flush = false ->
  front_spec_g gzh s flush <> FrontBlocks s'.
Proof. intros gzh s flush s' A G W B F. rewrite (bad_window_refused gzh s flush s' A G W F) in B. discriminate. Qed.
