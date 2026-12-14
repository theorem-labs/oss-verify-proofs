(*                SPEED edition (             ,           ) of D17b/D6U/DeflFast6u_M.v md5                                  (     's): proof-only: in fdist_tally_eq and flit_tally_eq, the 6.8 s `destruct X; cbv -[..]` sentence is replaced by a whitelist `cbv beta iota zeta delta [..]` of the deflate_state setters and projections only (and tree_fc): each `ds_f (set_g X v)` reduces by unfolding + iota without destructing X, Z arithmetic and the arrays stay folded as before, so the lemma's later sentences see the same forms; statements unchanged. *)
(*         (Part D, unit E, E3 route (iii),           ): deflate_fast on the dsl image (D6U), the model side.
   The states the binary leaves, in its store order: [fdist_st] (the match tally, then lookahead -= match_length),
   [fml0_st] (a match with no inserts: match_length := 0, strstart += match_length, ins_h from two window bytes),
   [fins_st] (a match with inserts, DeflFastModel's deflate_fast_insert) and [flit_st] (the literal step).
   [dispatch_spec_eq6u] splits DeflFastModel.dispatch_spec into them, [f_body_eq] splits deflate_fast_body at the
   binary's block boundaries (D6S's fill and hash steps are the same as deflate_slow's), and
   [deflate_fast_run6u] is the lz contract instance. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr FillWinMem TreeMem BitsModel BitsModel2 FlushBlockModel DeflM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflFastModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DeflSlow6_2_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import FillWin6uA DeflBlkApi6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflFast6u_M () := KReplay.lz_vm "##<xI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C!sD+4Init5Logic8eq_ind_rI!sD19Datatypes4prod00!u8l:!u8&Blk8loop_out!u1/!tM3bool00C56Stdlib6ZArith6BinInt1Z3ltbC!v|x<ds_lookahead!t1y=MIN_LOOKAHEAD!t2l9!t2&Lz;fill_windowC!w%<andb!w#=eq!w#m6ZIface:Z_NO_FLUSHK!z6A1K!z6~t03K!w:vblock!}J&1K!}J?!uT~out02!w~l=DeflFastModel7p1_specI!#3X62eq00C;!tGZ4D17b3D6U<!t@'6u_M3FXG6f_body!#3/;6option!#5>3!sH,3sndK!seC1!sHD2!t/=fst!upyrestK!w4;1!tBv5p1_eqC!z]vA!#:S&fast!xA$!zdzD!t74_eq".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* deflate_fast's own frame is 112 bytes (ra and s0 .. s11); its deepest callee (_tr_flush_block) needs
   TFB_FRAME6u = 336 below it. *)
Definition DFAST_FRAME6u : Z := 448.
Definition DFAST_FR6u : Z := 112.

Definition A6U_DEFLATE_FAST : Z := AddrU.f_deflate_fast.

Definition deflate_fast_run6u (ROM : (word -> option byte) -> Prop) (SAFE : deflate_state -> Z -> Prop) : Prop :=
  lz_contract6u ROM A6U_DEFLATE_FAST DFAST_FRAME6u deflate_fast SAFE.

(* ------------------------------------------------------------------ *)
(* The match tally, in store order                                     *)
(* ------------------------------------------------------------------ *)

(* the distance as _tr_tally_dist stores it, and the (distance - 1) its d_code reads *)
Definition fdist (X : deflate_state) : Z := wrap16 (wrap32 (ds_strstart X - ds_match_start X)).
Definition fdist_D (X : deflate_state) : Z := (ds_strstart X - ds_match_start X + -1) mod 2 ^ 16.

(* the three sym_buf bytes with sym_next stepped before each, dyn_ltree[len code].Freq++, dyn_dtree[d_code].Freq++,
   then lookahead -= match_length *)
Definition fdist_st (X : deflate_state) : deflate_state :=
  let sn := ds_sym_next X in
  let lb := ds_lit_bufsize X in
  let dist := fdist X in
  let len := wrap8 (ds_match_length X - 3) in
  let X1 := set_sym_next X (sn + 1) in
  let X2 := set_pending_buf X1 (arr_set (ds_pending_buf X) (lb + sn) (wrap8 dist)) in
  let X3 := set_sym_next X2 (sn + 2) in
  let X4 := set_pending_buf X3 (arr_set (ds_pending_buf X2) (lb + sn + 1) (wrap8 (Z.shiftr dist 8))) in
  let X5 := set_sym_next X4 (sn + 3) in
  let X6 := set_pending_buf X5 (arr_set (ds_pending_buf X4) (lb + sn + 2) (wrap8 len)) in
  let code := arr_get length_code_a len + 257 in
  let X7 := set_dyn_ltree_fc X6 (arr_set (ds_dyn_ltree_fc X) code (wrap16 (arr_get (ds_dyn_ltree_fc X) code + 1))) in
  let dc := d_code (fdist_D X) in
  let X8 := set_dyn_dtree_fc X7 (arr_set (ds_dyn_dtree_fc X) dc (wrap16 (arr_get (ds_dyn_dtree_fc X) dc + 1))) in
  set_lookahead X8 (ds_lookahead X - ds_match_length X).

(* a match with no inserts: match_length := 0, strstart := strstart + match_length, ins_h := window[strstart], then
   ins_h := UPDATE_HASH(ins_h, window[strstart + 1]) *)
Definition fml0_st (T : deflate_state) : deflate_state :=
  let str' := ds_strstart T + ds_match_length T in
  let c0 := arr_get (ds_window T) str' in
  let T1 := set_strstart (set_match_length T 0) str' in
  let T2 := set_ins_h T1 c0 in
  set_ins_h T2 (update_hash T2 c0 (arr_get (ds_window T) (str' + 1))).

(* a match with inserts: match_length - 1 more INSERT_STRINGs, then strstart++ *)
Definition fins_st (T : deflate_state) : deflate_state :=
  let U := deflate_fast_insert (Z.to_nat (ds_match_length T - 1)) (set_match_length T (ds_match_length T - 1)) in
  set_strstart U (ds_strstart U + 1).

Definition ins_cond (T : deflate_state) : bool :=
  (ds_match_length T <=? ds_max_lazy_match T) && (3 <=? ds_lookahead T).

Definition fmatch_st (X : deflate_state) : deflate_state :=
  if ins_cond (fdist_st X) then fins_st (fdist_st X) else fml0_st (fdist_st X).

(* ------------------------------------------------------------------ *)
(* The literal step, in store order                                    *)
(* ------------------------------------------------------------------ *)

(* the three sym_buf bytes (0, 0, c) with sym_next stepped before each, dyn_ltree[c].Freq++, then strstart++ and
   lookahead--, in that order *)
Definition flit_st (X : deflate_state) : deflate_state :=
  let sn := ds_sym_next X in
  let lb := ds_lit_bufsize X in
  let c := arr_get (ds_window X) (ds_strstart X) in
  let X1 := set_sym_next X (sn + 1) in
  let X2 := set_pending_buf X1 (arr_set (ds_pending_buf X) (lb + sn) (wrap8 0)) in
  let X3 := set_sym_next X2 (sn + 2) in
  let X4 := set_pending_buf X3 (arr_set (ds_pending_buf X2) (lb + sn + 1) (wrap8 0)) in
  let X5 := set_sym_next X4 (sn + 3) in
  let X6 := set_pending_buf X5 (arr_set (ds_pending_buf X4) (lb + sn + 2) (wrap8 (wrap8 c))) in
  let X7 := set_dyn_ltree_fc X6 (arr_set (ds_dyn_ltree_fc X) (wrap8 c) (wrap16 (arr_get (ds_dyn_ltree_fc X) (wrap8 c) + 1))) in
  set_lookahead (set_strstart X7 (ds_strstart X + 1)) (ds_lookahead X - 1).

(* the dispatch: the new state and bflush (both tallies step sym_next by 3) *)
Definition fdisp (X : deflate_state) : deflate_state * bool :=
  (if 3 <=? ds_match_length X then fmatch_st X else flit_st X, ds_sym_next X + 3 =? ds_sym_end X).

(* ------------------------------------------------------------------ *)
(* The equalities with DeflFastModel                                   *)
(* ------------------------------------------------------------------ *)

Lemma fdist_tally_eq : forall X,
  (let s := fst (tr_tally_dist X (wrap32 (ds_strstart X - ds_match_start X)) (ds_match_length X - 3)) in
   set_lookahead s (ds_lookahead s - ds_match_length s)) = fdist_st X
  /\ snd (tr_tally_dist X (wrap32 (ds_strstart X - ds_match_start X)) (ds_match_length X - 3))
     = (ds_sym_next X + 3 =? ds_sym_end X).
Proof.
  intros X. unfold tr_tally_dist, LITERALS, fdist_st, fdist, fdist_D, set_Freq, Freq, sym_buf_set. cbv zeta.
  cbn [tree_fc set_tree_fc fst snd].
  rewrite DeflFastModel.wrap16_wrap16_wrap32_pred.
  replace ((ds_strstart X - ds_match_start X + -1) mod 2 ^ 16) with ((ds_strstart X - ds_match_start X - 1) mod 65536)
    by (f_equal; lia).
  cbv beta iota zeta delta [tree_fc set_status set_pending_buf set_pending_buf_size set_pending_out set_pending set_wrap set_gzhead set_gzindex set_method set_last_flush set_w_size set_w_bits set_w_mask set_window set_window_size set_prev set_head set_ins_h set_hash_size set_hash_bits set_hash_mask set_hash_shift set_block_start set_match_length set_prev_match set_match_available set_strstart set_match_start set_lookahead set_prev_length set_max_chain_length set_max_lazy_match set_level set_strategy set_good_match set_nice_match set_dyn_ltree_fc set_dyn_ltree_dl set_dyn_dtree_fc set_dyn_dtree_dl set_bl_tree_fc set_bl_tree_dl set_l_max_code set_d_max_code set_bl_max_code set_bl_count set_heap set_heap_len set_heap_max set_depth set_lit_bufsize set_sym_next set_sym_end set_opt_len set_static_len set_matches set_insert set_bi_buf set_bi_valid set_high_water set_self_blk set_window_blk set_prev_blk set_head_blk set_pending_buf_blk set_strm set_slid set_tree_fc set_tree_dl set_Freq set_Dad set_max_code ds_status ds_pending_buf ds_pending_buf_size ds_pending_out ds_pending ds_wrap ds_gzhead ds_gzindex ds_method ds_last_flush ds_w_size ds_w_bits ds_w_mask ds_window ds_window_size ds_prev ds_head ds_ins_h ds_hash_size ds_hash_bits ds_hash_mask ds_hash_shift ds_block_start ds_match_length ds_prev_match ds_match_available ds_strstart ds_match_start ds_lookahead ds_prev_length ds_max_chain_length ds_max_lazy_match ds_level ds_strategy ds_good_match ds_nice_match ds_dyn_ltree_fc ds_dyn_ltree_dl ds_dyn_dtree_fc ds_dyn_dtree_dl ds_bl_tree_fc ds_bl_tree_dl ds_l_max_code ds_d_max_code ds_bl_max_code ds_bl_count ds_heap ds_heap_len ds_heap_max ds_depth ds_lit_bufsize ds_sym_next ds_sym_end ds_opt_len ds_static_len ds_matches ds_insert ds_bi_buf ds_bi_valid ds_high_water ds_self_blk ds_window_blk ds_prev_blk ds_head_blk ds_pending_buf_blk ds_strm ds_slid].
  split; [| f_equal; lia].
  match goal with |- context [arr_get length_code_a ?l + 256 + 1] =>
    replace (arr_get length_code_a l + 256 + 1) with (arr_get length_code_a l + 257) by lia end.
  match goal with |- context [?lb + (?n + 1 + 1)] =>
    replace (lb + (n + 1 + 1)) with (lb + n + 2) by lia;
    replace (lb + (n + 1)) with (lb + n + 1) by lia;
    replace (n + 1 + 1 + 1) with (n + 3) by lia;
    replace (n + 1 + 1) with (n + 2) by lia end.
  reflexivity.
Qed.

Lemma flit_tally_eq : forall X,
  (let '(s, b) := tr_tally_lit X (arr_get (ds_window X) (ds_strstart X)) in
   let s := set_lookahead s (ds_lookahead s - 1) in
   (set_strstart s (ds_strstart s + 1), b))
  = (flit_st X, ds_sym_next X + 3 =? ds_sym_end X).
Proof.
  intros X. unfold tr_tally_lit, flit_st, set_Freq, Freq, sym_buf_set. cbv zeta.
  cbn [tree_fc set_tree_fc fst snd].
  cbv beta iota zeta delta [tree_fc set_status set_pending_buf set_pending_buf_size set_pending_out set_pending set_wrap set_gzhead set_gzindex set_method set_last_flush set_w_size set_w_bits set_w_mask set_window set_window_size set_prev set_head set_ins_h set_hash_size set_hash_bits set_hash_mask set_hash_shift set_block_start set_match_length set_prev_match set_match_available set_strstart set_match_start set_lookahead set_prev_length set_max_chain_length set_max_lazy_match set_level set_strategy set_good_match set_nice_match set_dyn_ltree_fc set_dyn_ltree_dl set_dyn_dtree_fc set_dyn_dtree_dl set_bl_tree_fc set_bl_tree_dl set_l_max_code set_d_max_code set_bl_max_code set_bl_count set_heap set_heap_len set_heap_max set_depth set_lit_bufsize set_sym_next set_sym_end set_opt_len set_static_len set_matches set_insert set_bi_buf set_bi_valid set_high_water set_self_blk set_window_blk set_prev_blk set_head_blk set_pending_buf_blk set_strm set_slid set_tree_fc set_tree_dl set_Freq set_Dad set_max_code ds_status ds_pending_buf ds_pending_buf_size ds_pending_out ds_pending ds_wrap ds_gzhead ds_gzindex ds_method ds_last_flush ds_w_size ds_w_bits ds_w_mask ds_window ds_window_size ds_prev ds_head ds_ins_h ds_hash_size ds_hash_bits ds_hash_mask ds_hash_shift ds_block_start ds_match_length ds_prev_match ds_match_available ds_strstart ds_match_start ds_lookahead ds_prev_length ds_max_chain_length ds_max_lazy_match ds_level ds_strategy ds_good_match ds_nice_match ds_dyn_ltree_fc ds_dyn_ltree_dl ds_dyn_dtree_fc ds_dyn_dtree_dl ds_bl_tree_fc ds_bl_tree_dl ds_l_max_code ds_d_max_code ds_bl_max_code ds_bl_count ds_heap ds_heap_len ds_heap_max ds_depth ds_lit_bufsize ds_sym_next ds_sym_end ds_opt_len ds_static_len ds_matches ds_insert ds_bi_buf ds_bi_valid ds_high_water ds_self_blk ds_window_blk ds_prev_blk ds_head_blk ds_pending_buf_blk ds_strm ds_slid].
  match goal with |- context [?lb + (?n + 1 + 1)] =>
    replace (lb + (n + 1 + 1)) with (lb + n + 2) by lia;
    replace (lb + (n + 1)) with (lb + n + 1) by lia;
    replace (n + 1 + 1 + 1) with (n + 3) by lia;
    replace (n + 1 + 1) with (n + 2) by lia end.
  reflexivity.
Qed.

Lemma fml0_eq : forall T,
  (let s := set_strstart T (ds_strstart T + ds_match_length T) in
   let s := set_match_length s 0 in
   let s := set_ins_h s (arr_get (ds_window s) (ds_strstart s)) in
   set_ins_h s (update_hash s (ds_ins_h s) (arr_get (ds_window s) (ds_strstart s + 1))))
  = fml0_st T.
Proof. intros T. destruct T. reflexivity. Qed.

Lemma dispatch_spec_eq6u : forall X,
  DeflFastModel.dispatch_spec X = st_bflush (fst (fdisp X)) (snd (fdisp X)).
Proof.
  intros X. unfold DeflFastModel.dispatch_spec, fdisp, MIN_MATCH. cbn [fst snd].
  destruct (3 <=? ds_match_length X).
  - destruct (fdist_tally_eq X) as [E1 E2]. cbv zeta in E1.
    destruct (tr_tally_dist X _ _) as [s1 b] eqn:ET. cbn [fst snd] in E1, E2 |- *. subst b. rewrite E1.
    unfold fmatch_st, ins_cond, fins_st. cbv zeta.
    destruct ((ds_match_length (fdist_st X) <=? ds_max_lazy_match (fdist_st X)) && (3 <=? ds_lookahead (fdist_st X))).
    + unfold DeflFastModel.after_tally, st_bflush. reflexivity.
    + rewrite fml0_eq. unfold DeflFastModel.after_tally, st_bflush. reflexivity.
  - pose proof (flit_tally_eq X) as E. cbv zeta in E |- *. rewrite E.
    unfold DeflFastModel.after_tally, st_bflush. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The body, split at the binary's block boundaries                    *)
(* ------------------------------------------------------------------ *)

(* longest_match runs when hash_head <> NIL and strstart - hash_head <= MAX_DIST *)
Definition fl_cond (s : deflate_state) (hh : Z) : bool :=
  negb (hh =? 0) && (wrap32 (ds_strstart s - hh) <=? ds_w_size s - 262).

Definition st_lmf (s : deflate_state) (hh : Z) : deflate_state :=
  if fl_cond s hh then set_match_length (fst (longest_match s hh)) (snd (longest_match s hh)) else s.

(* after the fill: the hash insert, longest_match, the dispatch and the flush *)
Definition f_rest (s1 : deflate_state) : deflate_state * loop_out :=
  let X := st_lmf (fst (st_hash s1)) (snd (st_hash s1)) in
  st_bflush (fst (fdisp X)) (snd (fdisp X)).

Definition f_body (s : deflate_state) (flush : Z) : deflate_state * loop_out :=
  match snd (st_fill s flush) with Some o => (fst (st_fill s flush), o) | None => f_rest (fst (st_fill s flush)) end.

Lemma p1_eq : forall s1, DeflFastModel.p1_spec s1 = f_rest s1.
Proof.
  intros s1. unfold DeflFastModel.p1_spec, f_rest, st_hash, st_lmf, fl_cond, NIL. rewrite MIN_LOOKAHEAD_eq.
  destruct (if MIN_MATCH <=? ds_lookahead s1 then insert_string s1 (ds_strstart s1) else (s1, 0)) as [s2 hh].
  cbn [fst snd].
  destruct (negb (hh =? 0) && (wrap32 (ds_strstart s2 - hh) <=? ds_w_size s2 - 262)).
  - destruct (longest_match s2 hh) as [s3 ml]. cbn [fst snd]. apply dispatch_spec_eq6u.
  - apply dispatch_spec_eq6u.
Qed.

Lemma f_body_eq : forall s flush, deflate_fast_body s flush = f_body s flush.
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflFast6u_M ()) [] "##C]p%1p'2g0000S10g001Vg0024g002RS11Q!s;$32S12O2S13g004QS14Q!s1$51S15g005NS16f1O1g0071S17O2S18g008US19f1O1Q10Q!s\':4S1:Q15Q16f0O1Q17O2g00:RS1;f1g00:oS1<O2S1=!s?$<JS1>!sg$2f0g00<jS1?g00>IS1@O1O4!t$%Q1;!sx&g00?jS1AO2Q!s_0@HS1BO4g00AgS1Cf0O1n010!s#$20000!s41i202s1pB2120Q1Cf1!sU3S1D!uH%CFS1EQ13!t4$C`S1Ff2f1O2O3i211ppB0121Q18!tw$4Q!sR$!u'%f!v5&Q!v0'Q19f3O1O1S1G!v8$Q1;f2Q1<O!wG$H!uH+!sO&Q1?Q!u|4GQ1AO2S1I!sT5BO4Q1C!t4+!uv?Q1Cf3!sI3g00E:S1J!sz$3g00E\S1K!t3$JQ12O1!tU$1!s7-O2S1L!u^&LQ!u8,!sU'!tX$g00F9S1M!s}$!uH&2S1NO4S1O!sa'I!sa8Q!s\&BO2S1PO4!t-<[S1Q!t`%4!umA!sf/f3Q!s\+S1R!sQ-100S1SO3!w&+g00G=S1T!v'3Lf!s-&!xS04!xS%U!xS+3!xS&!u654O1Q!v%%V!so';Q1U!xS&W!sW:PO4S1X!sC:!uI,Y!{:3Z!v,@4Q!vc7100O3f0!|j$GZS1[Q!u}2SO3O1i221xi231on10112200021112301O!{q$!v>-2O1!~z&Q1=O2!|I9!{D-4!{r7W!sI5!{g,!wH&\!x{A!{P&Q!{K5!{;$VQ!vO3S1]!y'-Q!x~:!w\35!xR&!xO-6!s>&O1Q!#4z-!sZ2!xU$^!sC:!xU,_!u\?!x&%Q!w}5]O3O1!ws9g00I4S1`!v:$!vC:O!v#>V!tC<O!tC3012300O2!~`$!xuB5!xR15!#5;4!xAD^Q!vL3S1a!xAV6!we&!s@:!#4:8!v4<a!v4:!uw$!wL@X!u2>^!t><X!wL;g00INS1b!|Q+!wT'\!tP<Y!tP>_!tP<Y!uh;ei241bn011240102010!#==$4!s:7Q1bf2!tt,C!s3%!tx:!#5B/2!|O/c!u:>R!u:<c!u:<!ty9!tr%DQ1Ff1f0O2O3eg00Jg!s4%g00LM!s?&6i255flushpB0125i261s!s1$6o").
Qed.

Lemma floop_step : forall f s flush,
  deflate_fast_loop (S f) s flush
  = match snd (f_body s flush) with
    | LCont => deflate_fast_loop f (fst (f_body s flush)) flush
    | LBreak => (fst (f_body s flush), None)
    | LRet bs => (fst (f_body s flush), Some bs)
    end.
Proof.
  intros f s flush. rewrite DeflFastModel.deflate_fast_loop_step, f_body_eq.
  destruct (f_body s flush) as [s' o]. reflexivity.
Qed.

Lemma deflate_fast_eq : forall s flush,
  deflate_fast s flush
  = match snd (deflate_fast_loop (lz_fuel s) s flush) with
    | Some bs => (fst (deflate_fast_loop (lz_fuel s) s flush), bs)
    | None => deflate_tail (tail_st (fst (deflate_fast_loop (lz_fuel s) s flush))) flush
    end.
Proof. intros s flush. unfold deflate_fast, tail_st. destruct (deflate_fast_loop _ _ _) as [s1 [bs|]]; reflexivity. Qed.

(* the insert loop's step, on the binary's per-iteration state *)
Lemma fins_step : forall n s,
  deflate_fast_insert (S n) s
  = (let s' := DeflFastModel.istep s in if negb (ds_match_length s' =? 0) then deflate_fast_insert n s' else s').
Proof. intros n s. apply DeflFastModel.deflate_fast_insert_step. Qed.

(* istep in store order: strstart := strstart + 1, then INSERT_STRING at it (ins_h, prev, head), then match_length-- *)
Definition istep_st (Y : deflate_state) : deflate_state :=
  set_match_length (ins_str (set_strstart Y (ds_strstart Y + 1)) (ds_strstart Y + 1)) (ds_match_length Y - 1).

Lemma istep_eq : forall Y, DeflFastModel.istep Y = istep_st Y.
Proof.
  intros Y. unfold DeflFastModel.istep, istep_st. rewrite ins_str_eq. reflexivity.
Qed.

End FXG.
