(*            (P deflate_huff,           ): deflate_huff on the dsl PLAIN image (D6P), the model side; the P twin of
            's D6U/DeflHuff6u_M, by                   [hlit_st] is the state the literal step leaves, in the binary's
   store order (P's is U's); [h_body] splits [deflate_huff_body] into the fill and the literal step; [huff_safe6p] is
   the per-iteration safety the walk needs (as [slow_safe6p] for deflate_slow; the fill asks fw_wf and rb_wrap, as
   P's strip_ok); [deflate_huff_run6p] is the lz contract instance. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr FillWinMem TreeMem BitsModel BitsModel2 FlushBlockModel DeflM.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import DeflSlow6_Mp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import FillWin6Ap DeflBlkApi6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflHuff6p_M () := KReplay.lz_vm "##CpI:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3eqbC!tox<ds_lookaheadK!tl?1!u2,4Init9Datatypes4bool!uR/!sF$5Logic2eq!s@4!s`-prod00!wBl:!uQ&Blk8loop_out!tM>6option00!vzl9!tO&Lz;fill_windowK!uvA1K!toC1K!v@~t03K!uvvblock!{^&!u6~out02!v_D2!xPl5Trees<tr_tally_lit!}Py@set_match_length!t5l6ZIface7arr_ge!u5z9ds!{d&!t-y;ds_strstartI!z}~ate!~~n!z}-;flush_!t6$!#8&yset!vB+!t1y=set!#96+!#:^<sub!#9S?2!sD=8positive03!t-=add!#3i~t01C!#3i:3snd!sC=fstC;!tgZ4D17b3D6P!w9$Huff6p_M3FXG5h_litK!#<_:1!tAv8!tA$_eq!{rwA!#A]&huff_body!u8v6h!t$$".
(*         (E16 raw deflate,           ): hstep_ok's fill conjunct asks rb_wrap (wrap 0 or 1), not wrap 1. *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* deflate_huff's own frame is 80 bytes on P; its deepest callee (_tr_flush_block) needs TFB_FRAME = 208 below it. *)
Definition DHUFF_FRAME6p : Z := 288.
Definition DHUFF_FR6p : Z := 80.

Definition A6P_DEFLATE_HUFF : Z := AddrP.f_deflate_huff.

Definition deflate_huff_run6p (ROM : (word -> option byte) -> Prop) (SAFE : deflate_state -> Z -> Prop) : Prop :=
  lz_contract6p ROM A6P_DEFLATE_HUFF DHUFF_FRAME6p deflate_huff SAFE.

(* ------------------------------------------------------------------ *)
(* The literal step, in store order                                    *)
(* ------------------------------------------------------------------ *)

(* match_length := 0; the three sym_buf bytes (0, 0, c) with sym_next stepped before each; dyn_ltree[c].Freq++. *)
Definition hlit0 (X : deflate_state) : deflate_state :=
  let sn := ds_sym_next X in
  let lb := ds_lit_bufsize X in
  let c := arr_get (ds_window X) (ds_strstart X) in
  let X0 := set_match_length X 0 in
  let X1 := set_sym_next X0 (sn + 1) in
  let X2 := set_pending_buf X1 (arr_set (ds_pending_buf X) (lb + sn) (wrap8 0)) in
  let X3 := set_sym_next X2 (sn + 2) in
  let X4 := set_pending_buf X3 (arr_set (ds_pending_buf X2) (lb + sn + 1) (wrap8 0)) in
  let X5 := set_sym_next X4 (sn + 3) in
  let X6 := set_pending_buf X5 (arr_set (ds_pending_buf X4) (lb + sn + 2) (wrap8 (wrap8 c))) in
  set_dyn_ltree_fc X6 (arr_set (ds_dyn_ltree_fc X) (wrap8 c) (wrap16 (arr_get (ds_dyn_ltree_fc X) (wrap8 c) + 1))).

(* then strstart++ and lookahead--, in that order. *)
Definition hlit_st (X : deflate_state) : deflate_state :=
  set_lookahead (set_strstart (hlit0 X) (ds_strstart X + 1)) (ds_lookahead X - 1).

Lemma hlit0_eq : forall X,
  tr_tally_lit (set_match_length X 0) (arr_get (ds_window X) (ds_strstart X))
  = (hlit0 X, Z.eqb (ds_sym_next X + 3) (ds_sym_end X)).
Proof.
  intros X. unfold tr_tally_lit. cbv zeta. unfold set_Freq, Freq, sym_buf_set. cbn [tree_fc set_tree_fc fst snd].
  f_equal; [| dsred; f_equal; lia].
  unfold hlit0. cbv zeta. dsred.
  replace (ds_sym_next X + 1 + 1) with (ds_sym_next X + 2) by lia.
  replace (ds_sym_next X + 2 + 1) with (ds_sym_next X + 3) by lia.
  replace (ds_lit_bufsize X + (ds_sym_next X + 1)) with (ds_lit_bufsize X + ds_sym_next X + 1) by lia.
  replace (ds_lit_bufsize X + (ds_sym_next X + 2)) with (ds_lit_bufsize X + ds_sym_next X + 2) by lia.
  reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The body, split at the binary's block boundaries                    *)
(* ------------------------------------------------------------------ *)

Definition h_fill (s : deflate_state) (flush : Z) : deflate_state * option loop_out :=
  if ds_lookahead s =? 0 then
    let s1 := fill_window s in
    if ds_lookahead s1 =? 0 then (s1, Some (if flush =? 0 then LRet need_more else LBreak)) else (s1, None)
  else (s, None).

Definition h_lit (s : deflate_state) : deflate_state * loop_out :=
  if ds_sym_next s + 3 =? ds_sym_end s then
    match snd (flush_block (hlit_st s) 0) with
    | Some bs => (fst (flush_block (hlit_st s) 0), LRet bs)
    | None => (fst (flush_block (hlit_st s) 0), LCont)
    end
  else (hlit_st s, LCont).

Definition h_body (s : deflate_state) (flush : Z) : deflate_state * loop_out :=
  match snd (h_fill s flush) with Some o => (fst (h_fill s flush), o) | None => h_lit (fst (h_fill s flush)) end.

Lemma h_lit_eq : forall s1,
  (let s := set_match_length s1 0 in
   let '(s, bflush) := tr_tally_lit s (arr_get (ds_window s) (ds_strstart s)) in
   let s := set_lookahead s (ds_lookahead s - 1) in
   let s := set_strstart s (ds_strstart s + 1) in
   if bflush then
     let '(s, r) := flush_block s 0 in
     match r with Some bs => (s, LRet bs) | None => (s, LCont) end
   else (s, LCont)) = h_lit s1.
Proof.
  intros s1. cbv zeta.
  change (ds_window (set_match_length s1 0)) with (ds_window s1).
  change (ds_strstart (set_match_length s1 0)) with (ds_strstart s1).
  rewrite hlit0_eq. unfold h_lit.
  assert (E : set_strstart (set_lookahead (hlit0 s1) (ds_lookahead (hlit0 s1) - 1)) (ds_strstart (set_lookahead (hlit0 s1) (ds_lookahead (hlit0 s1) - 1)) + 1)
              = hlit_st s1) by reflexivity.
  rewrite E.
  destruct (ds_sym_next s1 + 3 =? ds_sym_end s1); [| reflexivity].
  destruct (flush_block (hlit_st s1) 0) as [s' [bs|]]; reflexivity.
Qed.

Lemma h_body_eq : forall s flush, deflate_huff_body s flush = h_body s flush.
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflHuff6p_M ()) [] "##G[p%1p'2g0000S10g001VS11g0024S12g002QS13f1O1g0044S14O2g004RS15Q15g0052S16g005LS17Q!sj$5lS18O2S19Q!s9'7KS1:Q18O1Q19Q15!s?%Q!s:&O2S1;f0!s>$;Q12Q13g007mS1<f3O1O1Q14O2S1=!sH+f2!s9&>g009LS1?!su-Q!s]%g009lS1@Q18g00:NS1Ag00;mS1B!tA%CO4Q!s_7Q!sZ'=NS1DO2S1EO4n010!s#$20000Q!t?:>mS1F!uJ%4S1G!s[?f3Q!sQ-H!sQ-10!sK&Q19f!s\+8f2f0O4!vX'5Q19g00?OS1Ig00@kS1Jf!vG'Kg00BRS1LQ!x;$CjS1MQ1K!tq$EJS1N!s3$O3O2!so%f0!wW+g00FlS1O!wp$g00HMg00Img00KPf1g00M4Q!y$+MQS1Pg00MoS1QO1O2O2S1Rg00NTQ1NQ1RO1Q1PQ!sB,S!to$!uT$O!uT3Q1Af0O1!w[,8!t>$O1S1TO4i201ri212bsn1011!vp$21012100i221xi231sn200112200012012312!t2,Q1SQ!sr%46bflushn01124!w<'S1U!sf01!sf$4i255earlyi261o!tL%5!tL'601S1V!s]65!x2+g00PPS1W!yH05Q!{Y/=!zG>!sJ$8Q1>Q1AQ1BO1Q1D!yo1O2O4Q!z+5H!s71S1XO3!v&+g00PmS1Y!tc51!}>/Q1<f4!}9+!tt54!tt32f3!zC&Z!t~@S1[!st:!{{,\!|N@4!sQ,!t,23f0O4g00QJS1]Q!uZ2XO3O1!x3%2!x3$1!x3$O3f0!ui,2!ui-5!s%$6Q!#4}&Q!#4x1!x5-Z!uI:CO4S1^!sC:EO4S1_!ua3!ur4!yzAQ!yu:[!sp4S1`!xu-Q!xp:!tx35!xV54!v>&!zS@!sn8!w}?Q!wx5`!wx3!},$!sV$!{|$!wgH!tW8!w^$a!sC:!w^$b!wMa!veBf0!|2Bc!wq>!t&36!t&21!t&@!w4<c!w4=g00RcS1d!u_$!uh:^!u$>a!tC<^!tC:2Q!t<A_!t<>b!t<<_!t<;i27!x`$12701020101pB2127g00S=S1eQ!#?x+!z-/5!s2$IQ1J!#7`'4O2S1fQ1LQ11Q1MQ1fO1Q1N!s-$!#<g$!#9b7!u`<G!u`>\!u`<G!x;;e!u\7Q1ef2!uR=!#BS'g!uM-g!uM&g!uMY!#7x/2!#8K-h!ug>H!ug<h!ugR6!#=6$TYf1f0O2g00V?!s1%O3ei285flushpB0128!s+$3o").
Qed.

Lemma hloop_step : forall f s flush,
  deflate_huff_loop (S f) s flush
  = match snd (h_body s flush) with
    | LCont => deflate_huff_loop f (fst (h_body s flush)) flush
    | LBreak => (fst (h_body s flush), None)
    | LRet bs => (fst (h_body s flush), Some bs)
    end.
Proof. intros f s flush. cbn [deflate_huff_loop]. rewrite h_body_eq. destruct (h_body s flush) as [s' o]. reflexivity. Qed.

Lemma deflate_huff_eq : forall s flush,
  deflate_huff s flush
  = match snd (deflate_huff_loop (lz_fuel s) s flush) with
    | Some bs => (fst (deflate_huff_loop (lz_fuel s) s flush), bs)
    | None => deflate_tail (set_insert (fst (deflate_huff_loop (lz_fuel s) s flush)) 0) flush
    end.
Proof. intros s flush. unfold deflate_huff. destruct (deflate_huff_loop _ _ _) as [s1 [bs|]]; reflexivity. Qed.

Lemma h_fill_nz : forall s flush, ds_lookahead s <> 0 -> h_fill s flush = (s, None).
Proof. intros s flush H. unfold h_fill. destruct (Z.eqb_spec (ds_lookahead s) 0); [lia | reflexivity]. Qed.

Lemma h_fill_z : forall s flush, ds_lookahead s = 0 ->
  h_fill s flush = (fill_window s, if ds_lookahead (fill_window s) =? 0 then Some (if flush =? 0 then LRet need_more else LBreak) else None).
Proof.
  intros s flush H. unfold h_fill. rewrite H. cbn [Z.eqb].
  destruct (ds_lookahead (fill_window s) =? 0); reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Safety: what each iteration and the tail need                       *)
(* ------------------------------------------------------------------ *)

Section P.
  Variable FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop.
  Variables (ws hs : Z).
  Local Abbreviation flush_ok := (flush_ok6p FBSAFE).

  (* the literal step at a state with lookahead > 0 (after the fill) *)
  Definition hlit_ok (s : deflate_state) : Prop :=
    0 <= ds_strstart s /\ 1 <= ds_lookahead s /\ ds_strstart s + ds_lookahead s <= 2 * ws
    /\ 0 <= ds_sym_next s /\ ds_sym_next s + 3 <= 3 * ds_lit_bufsize s /\ 0 <= ds_sym_end s < 2 ^ 18
    /\ (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window s) j < 256)
    /\ (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc s) i < 65536)
    /\ (ds_sym_next s + 3 = ds_sym_end s -> flush_ok (hlit_st s) 0).

  Definition hstep_ok (s : deflate_state) (flush : Z) : Prop :=
    0 <= ds_lookahead s <= 2 * ws
    /\ (ds_lookahead s = 0 -> fw_wf ws hs s /\ rb_wrap (ds_wrap s))
    /\ 0 <= ds_lookahead (fst (h_fill s flush)) <= 2 * ws
    /\ (snd (h_fill s flush) = None -> hlit_ok (fst (h_fill s flush))).

  Fixpoint hloop_ok (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
    match fuel with
    | O => False
    | S f => hstep_ok s flush
             /\ match snd (h_body s flush) with
                | LCont => hloop_ok f (fst (h_body s flush)) flush
                | _ => True
                end
    end.

  Lemma hloop_ok_S : forall f s flush,
    hloop_ok (S f) s flush
    = (hstep_ok s flush /\ match snd (h_body s flush) with LCont => hloop_ok f (fst (h_body s flush)) flush | _ => True end).
  Proof. reflexivity. Qed.

  (* the tail after the loop broke (flush <> Z_NO_FLUSH): insert := 0, then the last flush *)
  Definition htail_ok (s : deflate_state) (flush : Z) : Prop :=
    let s2 := set_insert s 0 in
    0 <= ds_strstart s2 < 2 ^ 31 /\ - 2 ^ 62 <= ds_block_start s2 < 2 ^ 62 /\ 0 <= ds_sym_next s2 < 2 ^ 31
    /\ (flush = Z_FINISH -> flush_ok s2 1)
    /\ (flush <> Z_FINISH -> ds_sym_next s2 <> 0 -> flush_ok s2 0).
End P.

Definition huff_safe6p (FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop) (ds : deflate_state) (flush : Z) : Prop :=
  hloop_ok FBSAFE (ds_w_size ds) (ds_hash_size ds) (lz_fuel ds) ds flush
  /\ match snd (deflate_huff_loop (lz_fuel ds) ds flush) with
     | Some _ => True
     | None => htail_ok FBSAFE (fst (deflate_huff_loop (lz_fuel ds) ds flush)) flush
     end.

End FXG.
