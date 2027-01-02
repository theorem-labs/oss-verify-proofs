(* SPDX-License-Identifier: MIT *)
(** * GzDAA.DAA_HfModel: deflate_huff's model, unrolled the way the machine runs it, for gzio's ASan proofs

    The ASan twin of the plain [GzDA.Hf_model], over [DAA_Model]: the loop's result [huff_res] with the tail
    [huff_tailres] (insert = 0, then [deflate_tail]), the body split at the fill test ([huff_body_eq]), and the
    frame facts along the loop over the ASan tree's [P.Zg_slow_frame.SCFGg].
    [SNE_hu_fill]: the fill keeps sym_next and sym_end, for the runtime ledger. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_slow_model Z_slow_frame Zg_slow_frame Zg_fast_model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk DeflateOverlay FlushBlockModel FillWinModel
  SendModel RefFlushBlk13 RefDeflFast1 RefDeflFastM RefDeflFast2 RefDeflFast3 RefDeflFast6 RefDeflSafeW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDAA Require Import DAA_Model.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_DAA_HfModel () := KReplay.lz_vm "##F>I99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3eqbC!tt}<ds_lookaheadK!tq?1!u7,4Init9Datatypes4bool!uW/!sF$5Logic2eq!s@4!s`-prod00!wLq:!uV&Blk8loop_out!tR>6option00!w+q9!tT&Lz;fill_window!t2q6ZIface:Z_NO_FLUSHK!w0A1K!u|C1K!wR~!wR&3K!w0{block!}#&!u@~!u@+2!vnD2!x`q5Trees<tr_tally_lit!~{~@set_match_length!z}x7arr_ge!u?~e9ds!}7x!t30;ds_strstartI!{H~!{H+!#4`q!{H-;flush_!t;$!#9s~set!vQ+!t6~=set!#;++!#<Y<sub!#;I?2!sD=8positive03!t-=add!#4C~!#4C%1C!#4C:3snd!sC=fstK!#=Y:1!z%|A!#A]&huff_body!t9o5GzDAA9DAA_Model7hu_fill!z'rRefDeflFast69st_b!|N$!t3~6st_lit".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** pair projections as rewrites: [cbn [fst snd]] leaves the kernel to compare [fst (a, b)] with [a], and it may
    unfold [a] (a symbolic flush_block_only, say) first *)
Lemma hf_fst : forall {A B} (a : A) (b : B), fst (a, b) = a. Proof. reflexivity. Qed.
Lemma hf_snd : forall {A B} (a : A) (b : B), snd (a, b) = b. Proof. reflexivity. Qed.

Lemma hf_bflush_true : forall s,
  st_bflush s true = (flush_block_only s 0, if cs_avail_out (ds_strm (flush_block_only s 0)) =? 0 then LRet need_more else LCont).
Proof. intros s. unfold st_bflush, flush_block. cbv zeta. destruct (_ =? 0); reflexivity. Qed.

Lemma hf_tail_finish_eq : forall t,
  deflate_tail t Z_FINISH = (flush_block_only t 1, if cs_avail_out (ds_strm (flush_block_only t 1)) =? 0 then finish_started else finish_done).
Proof. intros t. unfold deflate_tail, flush_block. change (Z_FINISH =? Z_FINISH) with true. cbv iota zeta. destruct (_ =? 0); reflexivity. Qed.

Definition huff_tailres (s : deflate_state) (flush : Z) : deflate_state * block_state :=
  deflate_tail (set_insert s 0) flush.

Definition huff_res (flush : Z) (f : nat) (X : deflate_state) : deflate_state * block_state :=
  match snd (deflate_huff_loop f X flush) with
  | Some bs => (fst (deflate_huff_loop f X flush), bs)
  | None => huff_tailres (fst (deflate_huff_loop f X flush)) flush
  end.

Lemma deflate_huff_res : forall s flush, deflate_huff s flush = huff_res flush (lz_fuel s) s.
Proof.
  intros s flush. unfold deflate_huff, huff_res, huff_tailres.
  destruct (deflate_huff_loop (lz_fuel s) s flush) as [s' [bs|]]; reflexivity.
Qed.

Lemma hf_loop_step : forall f s flush,
  deflate_huff_loop (S f) s flush
  = match snd (deflate_huff_body s flush) with
    | LCont => deflate_huff_loop f (fst (deflate_huff_body s flush)) flush
    | LBreak => (fst (deflate_huff_body s flush), None)
    | LRet bs => (fst (deflate_huff_body s flush), Some bs)
    end.
Proof.
  intros f s flush. cbn [deflate_huff_loop].
  destruct (deflate_huff_body s flush) as [s' o]. cbn [fst snd]. destruct o; reflexivity.
Qed.

Lemma huff_res_S : forall flush f X,
  huff_res flush (S f) X = match snd (deflate_huff_body X flush) with
                           | LCont => huff_res flush f (fst (deflate_huff_body X flush))
                           | LBreak => huff_tailres (fst (deflate_huff_body X flush)) flush
                           | LRet bs => (fst (deflate_huff_body X flush), bs)
                           end.
Proof. intros flush f X. unfold huff_res. rewrite hf_loop_step. destruct (snd (deflate_huff_body X flush)); reflexivity. Qed.

Definition htail_safe (flush : Z) (f : nat) (X : deflate_state) : Prop :=
  match snd (deflate_huff_loop f X flush) with Some _ => True | None => hr_tail_ok 32768 (fst (deflate_huff_loop f X flush)) flush end.

Lemma htail_safe_S : forall flush f X,
  htail_safe flush (S f) X = match snd (deflate_huff_body X flush) with
                             | LCont => htail_safe flush f (fst (deflate_huff_body X flush))
                             | LBreak => hr_tail_ok 32768 (fst (deflate_huff_body X flush)) flush
                             | LRet bs => True
                             end.
Proof. intros flush f X. unfold htail_safe. rewrite hf_loop_step. destruct (snd (deflate_huff_body X flush)); reflexivity. Qed.

Lemma huff_loop_ok_S : forall ws hs f s flush,
  huff_loop_ok ws hs (S f) s flush
  = (huff_trip_ok ws hs s flush /\ match snd (deflate_huff_body s flush) with LCont => huff_loop_ok ws hs f (fst (deflate_huff_body s flush)) flush | _ => True end).
Proof. reflexivity. Qed.

Lemma huff_safe_open : forall d flush, huff_safe d flush -> ds_w_size d = 32768 -> ds_hash_size d = 32768 ->
  RefDeflFast1.DWF d /\ huff_loop_ok 32768 32768 (lz_fuel d) d flush /\ htail_safe flush (lz_fuel d) d.
Proof. intros d flush (W & LK & T) E1 E2. rewrite E1, E2 in LK. rewrite E1 in T. split; [exact W|]. split; [exact LK| exact T]. Qed.

(** the body, split at the fill test as the machine runs it *)
Lemma huff_body_eq : forall s flush,
  deflate_huff_body s flush =
  match snd (hu_fill s flush) with
  | Some o => (fst (hu_fill s flush), o)
  | None => st_bflush (fst (st_lit (set_match_length (fst (hu_fill s flush)) 0)))
                      (snd (st_lit (set_match_length (fst (hu_fill s flush)) 0)))
  end.
Proof.
  ltac2:(KReplay.run1z (kr_t_DAA_HfModel ()) [] "##azp%1p%2p'2g0000S10g001[S11g0029S12g002VS13f1O1g004>S14O2S15g004\S16Q16g005<S17g005VS18Q!sm$66S19O2S1:Q!s9'7ZS1;Q19O1Q1:Q16!s?%Q!s:&O2S1<f0!s>$<Q12Q13g008<S1=f3O1O1Q14O2!sE+f2g009`S1>O2S1?g00;@S1@!sw-Q!s_%g00;`S1AQ19g00<BS1Bg00=f!t@%CO4Q!s\7Q!sW'?LO2S1DO4n010!s#$20000Q!t9:A0S1E!uF%4S1F!s[?f3Q!sQ-G!sQ-100S1H!sN%Q1:f!s_+9f2f0O4!vW'6Q1:g00ARS1Ig00C3S1Jf!vF%S1Kg00D_S1LQ!x=$F<S1MQ1K!tt$GaS1N!s3$O3!vr&!t4$!wV&g00IHS1O!wo$g00JnS1Pg00LSg00N;f1g00OdQ!y,+PAS1Qg00P_S1RO1O2O2S1Sg00QDQ1NQ1SO1Q1QQ!sB,T!x:&;Q1O!uW3Q1Bf0O1!w^,9!t>$QaS1UO4i201ri212bsn1011!vv$21012!vS$Vi221xi231sn200112200012012312!t5,Q1TQ!su%46bflushn01124!wE,W!sf01!sf$4i255earlyi261o!tO%5!tO'601S1X!s]65!x8+g00SES1Y!yQ0HO3!tf+g00SbS1Z!sG06Q1<f1!|#/Q1=f4!{z63Q1>O2!zZ54O1Q1CO4S1[!sC:DO4S1\!zm1S1]!sT:!zu,^!{H@4!sQ,!{E1O3!{-%6!~h$Y!{4'8!s/2O2S1_Q1IQ1JQ!v32!vT$!{O$`Q!{J$Q1MQ1`O1!z0$`!{@'@!sx'Tf0O4S1a!y,64S1bO3!#4<,!{_%Q1P!tC'6Q1bO3S1c!w6&V!ysBc!ys$!yi01!yD%2!yD$1!yD$O3f0!x>,2!x>+S1d!tA$6Q17Q!#6>&!up,!#69$<f0Q1]Q!wG3S1eQ!zCBQ!z>2e!z>-Q!z9Af4!yw:5!yw+f!sC:!yw$g!#6CB5!yt/!sS1!yIC!y>:e!y>+h!y>-h!y>&h!y>'!y-:i!y-DiO3S1j!y-Jj!y-N?!xrJfQ!vu3S1k!xrSk!xrF!wr36!xb&!s@:D!x/jk!x/+l!x/-l!x/&l!x/Bm!x/DmO3S1n!x/Jn!x/B0!x/+g00T?S1o!t>$!w<:[!w<>f!vMZ[!vM+p!vM-p!vM&p!vMBq!vMDqO3S1r!vMJr!vMI2Q!vFA\!vF>g!vFZ\!vF+s!vF-s!vF&s!vFBt!vFDtO3S1u!vFJu!vFJi271b!sM$701!sM%pB2127!uZ'!#F:%!uN$v!uN-v!uN&v!uN%S1w!v7$!vC+!#3j-!#D;&!#A87!w->f0!vM<x!vMDxO3S1y!vMJy!vM50!#63$!ss%o!#5w&!tw/a!tRDaO3S1z!tRJz!tR72pB0127i282s!s2%8f1f0O2i291pi2:1d!s}&901!vs%:127S1{!x5$9!wO5Q1w!wP<!|<:F!|<>^!|<ZF!|<+|!yl-|!yl&|!|<B}!wAD}O3S1~!wAJ~!#7'Ie!|8=f2!uE%20!uE,20!uE%20!|3&21!v-$!wb=21!wbS!#;p-f2!#Go,22!w|>G!w|Y!sz%!u]$3!u]-3!u]&3!w|A24!w|C24O3S25!w|I25!w|a!#A<=Q15!s/'!#Gs&1!#M350!#F:9!sP$!#@V7!s@$!#UQE!sN$!#F48!xa21!#M#:S26!#C:Q26O!#C:@!v+%f2!v#2d!v0,1!v0:2!v0<2!v0J2!v0>22!#OrP!{C:6!{C+7!{C-7O!{C%7!{CB8!{CD8O3S29!{CJ9!#IOIe!{/%g00TY!#8h$!xM:g00VDS2:!sK%S2;!x[=2:f2f1O2!vf%g00Wh!u=+g00YM!v[6;!v[&O1S2<O3!w=,2<O3O2!}N40O3ei2;5flushpB012;!s+$3o").
Qed.

Lemma SNE_hu_fill : forall X fl, ds_sym_next (fst (hu_fill X fl)) = ds_sym_next X /\ ds_sym_end (fst (hu_fill X fl)) = ds_sym_end X.
Proof.
  intros X fl. unfold hu_fill. pose proof (fill_window_keep X) as K. unfold fw_keep in K.
  destruct (_ =? 0); [| split; reflexivity].
  cbv zeta. destruct (_ =? 0); [destruct (_ =? _)|]; cbn [fst]; decompose [and] K; split; assumption.
Qed.

Lemma SCFGg_set_insert : forall inp s v, SCFGg inp s -> SCFGg inp (set_insert s v).
Proof. intros inp s v [H1 H2 H3 H6 H7 H8]. constructor; assumption. Qed.

Lemma SCFGg_set_ml : forall inp s v, SCFGg inp s -> SCFGg inp (set_match_length s v).
Proof. intros inp s v [H1 H2 H3 H6 H7 H8]. constructor; assumption. Qed.

Lemma OUT_set_insert : forall s v, OUT (set_insert s v) = OUT s. Proof. reflexivity. Qed.
Lemma OUT_set_ml : forall s v, OUT (set_match_length s v) = OUT s. Proof. reflexivity. Qed.

Lemma hu_fill_frameg : forall inp X flush, SCFGg inp X -> (ds_lookahead X = 0 -> fw_wf 32768 32768 X) ->
  SCFGg inp (fst (hu_fill X flush)) /\ OUT (fst (hu_fill X flush)) = OUT X.
Proof.
  intros inp X flush C FW. unfold hu_fill.
  destruct (Z.eqb_spec (ds_lookahead X) 0) as [E|NE]; [|split; [exact C| reflexivity]].
  destruct (SCFGg_fill inp X C (proj1 (wf_ai _ _ _ (FW E)))) as [C' O']. cbv zeta.
  destruct (_ =? 0); [destruct (_ =? _)|]; split; assumption.
Qed.

Lemma hbody_frameg : forall inp X flush, SCFGg inp X -> huff_trip_ok 32768 32768 X flush ->
  SCFGg inp (fst (deflate_huff_body X flush)) /\ (OUT X <= OUT (fst (deflate_huff_body X flush)))%nat.
Proof.
  intros inp X flush C (_ & FW & _ & HOK). destruct (hu_fill_frameg inp X flush C FW) as [C1 O1]. rewrite huff_body_eq.
  destruct (snd (hu_fill X flush)) as [o|] eqn:EO; cbn [fst]; [split; [exact C1| rewrite O1; apply le_n]|].
  specialize (HOK eq_refl). rewrite <- O1. set (X1 := fst (hu_fill X flush)) in *. clearbody X1.
  cbv zeta in HOK. destruct HOK as (_ & _ & FOK).
  pose proof (SCFGg_set_ml inp X1 0 C1) as C2. pose proof (OUT_set_ml X1 0) as O2.
  pose proof (SF_st_lit (set_match_length X1 0)) as E7.
  set (X7 := fst (st_lit (set_match_length X1 0))) in *. clearbody X7.
  pose proof (SCFGg_SF _ _ _ E7 C2) as C7. pose proof (OUT_SF _ _ E7) as O7.
  rewrite st_bflush_fst. destruct (snd (st_lit (set_match_length X1 0))).
  - split; [apply SCFGg_fbo; [exact C7| exact (FOK eq_refl)]|]. rewrite <- O2, <- O7. apply fbo_out_mono.
  - split; [exact C7| rewrite O7, O2; apply le_n].
Qed.

Lemma OUT_htailres : forall s1 flush, (OUT s1 <= OUT (fst (huff_tailres s1 flush)))%nat.
Proof.
  intros s1 flush. unfold huff_tailres. rewrite <- (OUT_set_insert s1 0). generalize (set_insert s1 0). intros t. unfold deflate_tail.
  destruct (flush =? Z_FINISH).
  - pose proof (fbo_out_mono t 1) as M. rewrite <- flush_block_fst' in M. destruct (flush_block t 1) as [s' [bs|]]; exact M.
  - destruct (negb (ds_sym_next t =? 0)); [|apply le_n].
    pose proof (fbo_out_mono t 0) as M. rewrite <- flush_block_fst' in M. destruct (flush_block t 0) as [s' [bs|]]; exact M.
Qed.

Lemma OUT_hres : forall inp flush f X, SCFGg inp X -> huff_loop_ok 32768 32768 f X flush ->
  (OUT X <= OUT (fst (huff_res flush f X)))%nat.
Proof.
  intros inp flush. induction f as [|f IH]; intros X C LOK; [destruct LOK|].
  rewrite huff_loop_ok_S in LOK. destruct LOK as [TOK LOK]. rewrite huff_res_S.
  destruct (hbody_frameg inp X flush C TOK) as [C' O'].
  destruct (snd (deflate_huff_body X flush)) as [| |bs].
  - eapply Nat.le_trans; [exact O'| apply IH; assumption].
  - eapply Nat.le_trans; [exact O'| apply OUT_htailres].
  - exact O'.
Qed.
