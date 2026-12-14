(*            (P deflate_rle,           ): deflate_rle on the dsl PLAIN image (D6P), the model side; the P twin of
            's D6U/DeflRle6u_M, by                  The run-length the scan finds ([r_ml]), the literal and the
   distance-1 tally states in the binary's store order (P's is U's) ([rlit_st], [rdist_st]), the body split
   ([r_body], [r_body_eq]), the per-iteration safety ([rle_safe6p]; the fill asks fw_wf and rb_wrap, as P's strip_ok)
   and the lz contract instance [deflate_rle_run6p] (frame 336: own frame 128 + _tr_flush_block's 208). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import SymEx2Expr FillWinMem TreeMem BitsModel BitsModel2 FlushBlockModel DeflM.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import DeflSlow6_Mp.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import FillWin6Ap DeflBlkApi6p DeflHuff6p_M.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_DeflRle6p_M () := KReplay.lz_vm "##JVI:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z3lebC!tjs<ds_lookahead!t+t9MAX_MATCH!uj,4Init9Datatypes4bool!v2/!sF$5Logic2eq!s@4!s`-prod00!wug:!u'&Blk8loop_out!tH>6option00C!tj<and!wsh9!th&Lz;fill_window!y:=eqbK!yu?1K!vmA!sF=!uk'1K!w7{3K!vOqblock!}'&!u+}2!vPD2!|fvIN!|f%!t%t?ds_match_length!t/t@set!t01!#5G<t!#5Gt;ds_strstartC!y&rrle_cmpk!y$<3na!yG?!sE$1!yDuds!#3>&!t%f6ZIface7arr_get!x+=su!#49@2!sD=8positive03!t-=add!x/r<!x/&_loop!t&g5Trees=tr_tally_dist!#=Ytset!{9p!#@K0set!#>`p!v3%<!v3+litI!#8G|0!y:r;flush_!t1$!#9J{1!#??;3snd!sC=fstC;!tbU4D17b3D6P;DeflRle6p_M3FXG6r_restK!#B{:1!t<p9!t<%_eq!wzr@!#HO&rle_body!vCsbody".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
(*         (E16 raw deflate,           ): the step's fill conjunct asks rb_wrap (wrap 0 or 1), not wrap 1. *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

Definition DRLE_FRAME6p : Z := 336.
Definition DRLE_FR6p : Z := 128.

Definition A6P_DEFLATE_RLE : Z := AddrP.f_deflate_rle.

Definition deflate_rle_run6p (ROM : (word -> option byte) -> Prop) (SAFE : deflate_state -> Z -> Prop) : Prop :=
  lz_contract6p ROM A6P_DEFLATE_RLE DRLE_FRAME6p deflate_rle SAFE.

(* ------------------------------------------------------------------ *)
(* The scan                                                            *)
(* ------------------------------------------------------------------ *)

(* the first three bytes after prev = window[strstart - 1] all equal prev *)
Definition r_ok3 (s : deflate_state) : bool :=
  snd (rle_cmpk 3%nat (ds_window s) (arr_get (ds_window s) (ds_strstart s - 1)) (ds_strstart s - 1)).

(* the run the full scan finds, MAX_MATCH - (strend - scan) *)
Definition r_scanv (s : deflate_state) : Z :=
  let w := ds_window s in
  let prev := arr_get w (ds_strstart s - 1) in
  let strend := ds_strstart s + MAX_MATCH in
  MAX_MATCH - (strend - rle_cmp_loop 33%nat w prev (fst (rle_cmpk 3%nat w prev (ds_strstart s - 1))) strend).

(* match_length after the scan, capped by lookahead; 0 when no scan or no run *)
Definition r_ml (s : deflate_state) : Z :=
  if (MIN_MATCH <=? ds_lookahead s) && (0 <? ds_strstart s) && r_ok3 s then
    (if ds_lookahead s <? r_scanv s then ds_lookahead s else r_scanv s)
  else 0.

(* the state the scan leaves (match_length := 0, then the run's length stored), from the state after the fill *)
Definition r_scan_st (s1 : deflate_state) : deflate_state :=
  set_match_length (set_match_length s1 0) (r_ml (set_match_length s1 0)).

(* the model's scan, from the state with match_length := 0 *)
Lemma r_scan_eq : forall s1,
  (let s := set_match_length s1 0 in
   if Z.leb MIN_MATCH (ds_lookahead s) && Z.ltb 0 (ds_strstart s) then
     let w := ds_window s in
     let scan := ds_strstart s - 1 in
     let prev := arr_get w scan in
     let '(scan, ok) := rle_cmpk 3%nat w prev scan in
     if ok then
       let strend := ds_strstart s + MAX_MATCH in
       let scan := rle_cmp_loop 33%nat w prev scan strend in
       let s := set_match_length s (MAX_MATCH - (strend - scan)) in
       if Z.ltb (ds_lookahead s) (ds_match_length s) then set_match_length s (ds_lookahead s) else s
     else s
   else s) = r_scan_st s1.
Proof using .
  intros s1. cbv zeta. unfold r_scan_st, r_ml, r_ok3, r_scanv. dsred.
  destruct (MIN_MATCH <=? ds_lookahead s1); cbn [andb]; [| reflexivity].
  destruct (0 <? ds_strstart s1); cbn [andb]; [| reflexivity].
  destruct (rle_cmpk 3 (ds_window s1) (arr_get (ds_window s1) (ds_strstart s1 - 1)) (ds_strstart s1 - 1)) as [scan ok].
  cbn [fst snd]. destruct ok; [| reflexivity]. dsred.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The two tallies, in store order                                     *)
(* ------------------------------------------------------------------ *)

(* the literal window[strstart]: the three sym_buf bytes (0, 0, c), dyn_ltree[c].Freq++ (match_length untouched) *)
Definition rlit0 (X : deflate_state) : deflate_state :=
  let sn := ds_sym_next X in
  let lb := ds_lit_bufsize X in
  let c := arr_get (ds_window X) (ds_strstart X) in
  let X1 := set_sym_next X (sn + 1) in
  let X2 := set_pending_buf X1 (arr_set (ds_pending_buf X) (lb + sn) (wrap8 0)) in
  let X3 := set_sym_next X2 (sn + 2) in
  let X4 := set_pending_buf X3 (arr_set (ds_pending_buf X2) (lb + sn + 1) (wrap8 0)) in
  let X5 := set_sym_next X4 (sn + 3) in
  let X6 := set_pending_buf X5 (arr_set (ds_pending_buf X4) (lb + sn + 2) (wrap8 (wrap8 c))) in
  set_dyn_ltree_fc X6 (arr_set (ds_dyn_ltree_fc X) (wrap8 c) (wrap16 (arr_get (ds_dyn_ltree_fc X) (wrap8 c) + 1))).

(* then strstart++ and lookahead--, in that store order *)
Definition rlit_st (X : deflate_state) : deflate_state :=
  set_lookahead (set_strstart (rlit0 X) (ds_strstart X + 1)) (ds_lookahead X - 1).

Lemma rlit0_eq : forall X,
  tr_tally_lit X (arr_get (ds_window X) (ds_strstart X)) = (rlit0 X, Z.eqb (ds_sym_next X + 3) (ds_sym_end X)).
Proof using .
  intros X. unfold tr_tally_lit. cbv zeta. unfold set_Freq, Freq, sym_buf_set. cbn [tree_fc set_tree_fc fst snd].
  f_equal; [| dsred; f_equal; lia].
  unfold rlit0. cbv zeta. dsred.
  replace (ds_sym_next X + 1 + 1) with (ds_sym_next X + 2) by lia.
  replace (ds_sym_next X + 2 + 1) with (ds_sym_next X + 3) by lia.
  replace (ds_lit_bufsize X + (ds_sym_next X + 1)) with (ds_lit_bufsize X + ds_sym_next X + 1) by lia.
  replace (ds_lit_bufsize X + (ds_sym_next X + 2)) with (ds_lit_bufsize X + ds_sym_next X + 2) by lia.
  reflexivity.
Qed.

(* the model's literal arm, as one equation *)
Lemma rlit_body_eq : forall X,
  (let '(s, bflush) := tr_tally_lit X (arr_get (ds_window X) (ds_strstart X)) in
   let s := set_lookahead s (ds_lookahead s - 1) in
   let s := set_strstart s (ds_strstart s + 1) in
   (s, bflush)) = (rlit_st X, Z.eqb (ds_sym_next X + 3) (ds_sym_end X)).
Proof using .
  intros X. rewrite rlit0_eq. cbv beta iota zeta.
  assert (E1 : ds_lookahead (rlit0 X) = ds_lookahead X) by (unfold rlit0; dsred; reflexivity).
  assert (E3 : ds_strstart (rlit0 X) = ds_strstart X) by (unfold rlit0; dsred; reflexivity).
  dsred. rewrite E1, E3. unfold rlit_st.
  (* only setters on an opaque state are left: a plain unfolding, never rlit0's body *)
  generalize (rlit0 X). intros Y. reflexivity.
Qed.

(* the match (distance 1, length match_length): sym_buf (1, 0, ml - 3), dyn_ltree[length_code[ml - 3] + 257].Freq++,
   dyn_dtree[d_code 0].Freq++ *)
Definition rdist0 (X : deflate_state) : deflate_state :=
  let sn := ds_sym_next X in
  let lb := ds_lit_bufsize X in
  let len := wrap8 (ds_match_length X - 3) in
  let X1 := set_sym_next X (sn + 1) in
  let X2 := set_pending_buf X1 (arr_set (ds_pending_buf X) (lb + sn) (wrap8 1)) in
  let X3 := set_sym_next X2 (sn + 2) in
  let X4 := set_pending_buf X3 (arr_set (ds_pending_buf X2) (lb + sn + 1) (wrap8 0)) in
  let X5 := set_sym_next X4 (sn + 3) in
  let X6 := set_pending_buf X5 (arr_set (ds_pending_buf X4) (lb + sn + 2) (wrap8 len)) in
  let code := arr_get length_code_a len + 257 in
  let X7 := set_dyn_ltree_fc X6 (arr_set (ds_dyn_ltree_fc X) code (wrap16 (arr_get (ds_dyn_ltree_fc X) code + 1))) in
  let dc := d_code 0 in
  set_dyn_dtree_fc X7 (arr_set (ds_dyn_dtree_fc X) dc (wrap16 (arr_get (ds_dyn_dtree_fc X) dc + 1))).

(* then match_length := 0, strstart += ml, lookahead -= ml, in that store order *)
Definition rdist_st (X : deflate_state) : deflate_state :=
  set_lookahead (set_strstart (set_match_length (rdist0 X) 0) (ds_strstart X + ds_match_length X))
                (ds_lookahead X - ds_match_length X).

Lemma rdist0_eq : forall X,
  tr_tally_dist X 1 (ds_match_length X - MIN_MATCH) = (rdist0 X, Z.eqb (ds_sym_next X + 3) (ds_sym_end X)).
Proof using .
  intros X. unfold tr_tally_dist, MIN_MATCH, LITERALS. cbv zeta. unfold set_Freq, Freq, sym_buf_set.
  cbn [tree_fc set_tree_fc fst snd].
  f_equal; [| dsred; f_equal; lia].
  unfold rdist0. cbv zeta. dsred.
  replace (ds_sym_next X + 1 + 1) with (ds_sym_next X + 2) by lia.
  replace (ds_sym_next X + 2 + 1) with (ds_sym_next X + 3) by lia.
  replace (ds_lit_bufsize X + (ds_sym_next X + 1)) with (ds_lit_bufsize X + ds_sym_next X + 1) by lia.
  replace (ds_lit_bufsize X + (ds_sym_next X + 2)) with (ds_lit_bufsize X + ds_sym_next X + 2) by lia.
  replace (arr_get length_code_a (wrap8 (ds_match_length X - 3)) + 256 + 1)
    with (arr_get length_code_a (wrap8 (ds_match_length X - 3)) + 257) by lia.
  reflexivity.
Qed.

(* projections through the setters rdist0 uses, each on an opaque state *)
Lemma la_sdt : forall Y a, ds_lookahead (set_dyn_dtree_fc Y a) = ds_lookahead Y. Proof using . reflexivity. Qed.
Lemma la_slt : forall Y a, ds_lookahead (set_dyn_ltree_fc Y a) = ds_lookahead Y. Proof using . reflexivity. Qed.
Lemma la_spb : forall Y a, ds_lookahead (set_pending_buf Y a) = ds_lookahead Y. Proof using . reflexivity. Qed.
Lemma la_ssn : forall Y a, ds_lookahead (set_sym_next Y a) = ds_lookahead Y. Proof using . reflexivity. Qed.
Lemma ml_sdt : forall Y a, ds_match_length (set_dyn_dtree_fc Y a) = ds_match_length Y. Proof using . reflexivity. Qed.
Lemma ml_slt : forall Y a, ds_match_length (set_dyn_ltree_fc Y a) = ds_match_length Y. Proof using . reflexivity. Qed.
Lemma ml_spb : forall Y a, ds_match_length (set_pending_buf Y a) = ds_match_length Y. Proof using . reflexivity. Qed.
Lemma ml_ssn : forall Y a, ds_match_length (set_sym_next Y a) = ds_match_length Y. Proof using . reflexivity. Qed.
Lemma str_sdt : forall Y a, ds_strstart (set_dyn_dtree_fc Y a) = ds_strstart Y. Proof using . reflexivity. Qed.
Lemma str_slt : forall Y a, ds_strstart (set_dyn_ltree_fc Y a) = ds_strstart Y. Proof using . reflexivity. Qed.
Lemma str_spb : forall Y a, ds_strstart (set_pending_buf Y a) = ds_strstart Y. Proof using . reflexivity. Qed.
Lemma str_ssn : forall Y a, ds_strstart (set_sym_next Y a) = ds_strstart Y. Proof using . reflexivity. Qed.
Lemma pr_str_sla : forall Y a, ds_strstart (set_lookahead Y a) = ds_strstart Y. Proof using . reflexivity. Qed.
Lemma pr_ml_sla : forall Y a, ds_match_length (set_lookahead Y a) = ds_match_length Y. Proof using . reflexivity. Qed.

Lemma set3_comm : forall Y a b,
  set_match_length (set_strstart (set_lookahead Y a) b) 0 = set_lookahead (set_strstart (set_match_length Y 0) b) a.
Proof using . reflexivity. Qed.

Lemma rdist0_la : forall X, ds_lookahead (rdist0 X) = ds_lookahead X.
Proof using . intros X. unfold rdist0. cbv zeta. repeat first [rewrite la_sdt | rewrite la_slt | rewrite la_spb | rewrite la_ssn]. reflexivity. Qed.
Lemma rdist0_ml : forall X, ds_match_length (rdist0 X) = ds_match_length X.
Proof using . intros X. unfold rdist0. cbv zeta. repeat first [rewrite ml_sdt | rewrite ml_slt | rewrite ml_spb | rewrite ml_ssn]. reflexivity. Qed.
Lemma rdist0_str : forall X, ds_strstart (rdist0 X) = ds_strstart X.
Proof using . intros X. unfold rdist0. cbv zeta. repeat first [rewrite str_sdt | rewrite str_slt | rewrite str_spb | rewrite str_ssn]. reflexivity. Qed.

(* the model's match arm, as one equation *)
Lemma rdist_body_eq : forall X,
  (let '(s, bflush) := tr_tally_dist X 1 (ds_match_length X - MIN_MATCH) in
   let s := set_lookahead s (ds_lookahead s - ds_match_length s) in
   let s := set_strstart s (ds_strstart s + ds_match_length s) in
   let s := set_match_length s 0 in
   (s, bflush)) = (rdist_st X, Z.eqb (ds_sym_next X + 3) (ds_sym_end X)).
Proof using .
  (* no conversion may meet rdist0's body: a reflexivity / cbn over projections of rdist0 X makes the kernel compare
     records field by field through the table lookups, for minutes. Rewrite with the projection lemmas instead. *)
  intros X. rewrite rdist0_eq. cbv beta iota zeta.
  rewrite pr_str_sla, pr_ml_sla, (rdist0_la X), (rdist0_ml X), (rdist0_str X). unfold rdist_st.
  (* the setter reorder as a separate lemma: after `generalize (rdist0 X); reflexivity` the kernel still checks
     (fun Y => eq_refl) (rdist0 X) with rdist0 X substituted *)
  rewrite set3_comm. reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* The body, split at the binary's block boundaries                    *)
(* ------------------------------------------------------------------ *)

Definition r_fill (s : deflate_state) (flush : Z) : deflate_state * option loop_out :=
  if ds_lookahead s <=? MAX_MATCH then
    let s1 := fill_window s in
    if (ds_lookahead s1 <=? MAX_MATCH) && (flush =? 0) then (s1, Some (LRet need_more))
    else if ds_lookahead s1 =? 0 then (s1, Some LBreak) else (s1, None)
  else (s, None).

(* flush after a tally when the symbol buffer filled *)
Definition r_bf (s : deflate_state) (bflush : bool) : deflate_state * loop_out :=
  if bflush then
    match snd (flush_block s 0) with
    | Some bs => (fst (flush_block s 0), LRet bs)
    | None => (fst (flush_block s 0), LCont)
    end
  else (s, LCont).

Definition r_rest (s1 : deflate_state) : deflate_state * loop_out :=
  let s2 := r_scan_st s1 in
  if MIN_MATCH <=? ds_match_length s2 then r_bf (rdist_st s2) (ds_sym_next s2 + 3 =? ds_sym_end s2)
  else r_bf (rlit_st s2) (ds_sym_next s2 + 3 =? ds_sym_end s2).

Definition r_body (s : deflate_state) (flush : Z) : deflate_state * loop_out :=
  match snd (r_fill s flush) with Some o => (fst (r_fill s flush), o) | None => r_rest (fst (r_fill s flush)) end.

Lemma r_bf_eq : forall s (b : bool),
  (if b then let '(s, r) := flush_block s 0 in match r with Some bs => (s, LRet bs) | None => (s, LCont) end
   else (s, LCont)) = r_bf s b.
Proof using . intros s [|]; unfold r_bf; [| reflexivity]. destruct (flush_block s 0) as [s' [bs|]]; reflexivity. Qed.

Lemma r_rest_eq : forall s1,
  (let s := set_match_length s1 0 in
   let s :=
     if Z.leb MIN_MATCH (ds_lookahead s) && Z.ltb 0 (ds_strstart s) then
       let w := ds_window s in
       let scan := ds_strstart s - 1 in
       let prev := arr_get w scan in
       let '(scan, ok) := rle_cmpk 3%nat w prev scan in
       if ok then
         let strend := ds_strstart s + MAX_MATCH in
         let scan := rle_cmp_loop 33%nat w prev scan strend in
         let s := set_match_length s (MAX_MATCH - (strend - scan)) in
         if Z.ltb (ds_lookahead s) (ds_match_length s) then set_match_length s (ds_lookahead s) else s
       else s
     else s in
   let '(s, bflush) :=
     if Z.leb MIN_MATCH (ds_match_length s) then
       let '(s, bflush) := tr_tally_dist s 1 (ds_match_length s - MIN_MATCH) in
       let s := set_lookahead s (ds_lookahead s - ds_match_length s) in
       let s := set_strstart s (ds_strstart s + ds_match_length s) in
       let s := set_match_length s 0 in
       (s, bflush)
     else
       let '(s, bflush) := tr_tally_lit s (arr_get (ds_window s) (ds_strstart s)) in
       let s := set_lookahead s (ds_lookahead s - 1) in
       let s := set_strstart s (ds_strstart s + 1) in
       (s, bflush) in
   if bflush then
     let '(s, r) := flush_block s 0 in
     match r with Some bs => (s, LRet bs) | None => (s, LCont) end
   else (s, LCont)) = r_rest s1.
Proof using .
  intros s1. pose proof (r_scan_eq s1) as E. cbv zeta in E |- *. rewrite E. unfold r_rest.
  generalize (r_scan_st s1). intros s2.
  destruct (MIN_MATCH <=? ds_match_length s2).
  - pose proof (rdist_body_eq s2) as E2. cbv zeta in E2. rewrite E2. exact (r_bf_eq _ _).
  - pose proof (rlit_body_eq s2) as E2. cbv zeta in E2. rewrite E2. exact (r_bf_eq _ _).
Qed.

Lemma r_body_eq : forall s flush, deflate_rle_body s flush = r_body s flush.
Proof using .
  ltac2:(KReplay.run1z (kr_t_DeflRle6p_M ()) [] "##Xtp%1p%2p'2g0000S10g001QS11g001oS12g002LS13f1O1g003jS14O2g005ES15Q15g005eS16g006?S17Q!sj$6_S18O2S19Q!s9'89S1:Q18O1Q19Q15!s?%Q!s:&O2S1;f0!s>$;g008[S1<Q12Q13g0099S1=f3O1O1S1>Q!tQ&:SS1?f2g00;0S1@O2!s<$;NS1A!t$-Q!s`%g00;nS1BQ18g00<PS1Cg00=j!tI%DO4S1E!tL%Q1?Q1>Q1@O2S1FQ!ss7Q!sn'?FO2S1GO4Q!tB:@`S1H!uX%4n010!s#$20000!s41!sf1f3Q!s\+S1I!sQ-100S1J!sN%Q19f!s_+8f2f0O4!vt'5!w'15O2S1KQ!x>$ABS1Lg00B]S1M!sJ$0Q!w2&L!w5%D>S1Nf1!uy&OO1!vw$E`S1PQ1@g00F=S1QQ1OO1S1RO2O2!t6$1!ss%g00GZS1Sg00I2S1TQ!s%$g00IQO1!x1%Ug00J0S1V!sj&Wg00KKS1X!sk$Wg00L^S1YQ1Rg00M;S1Zg00MYS1[!wu%\O3Q1\O4!t?%!yM&0Q1PQ13Q1NQ1Nf3!u4&]Q1YQ14Q1Yg00N>S1^Q1QQ1]O1S1_!y`$S1`g00N[S1aQ!t|'!s%vU!us%!s$YS1bQ1V!u,&cQ!vG&c!uR$_Q1ZQ!v8%O3f1Q1`O5O2O2O2S1dO1S1eQ1MQ1dO1O2!v;$dQ1eO2Q1d!yn01Q1]i202okn0112!z,+i211xi224scann2001121000121122120Q1O!z_3fO1S1g!y,&!wd%Kg00P7S1hQ1f!u#'!u5$gQ1LO2O3!{/'5Q1Ng00QOS1ig00RmS1jf!sQ%3f1O1Q1Mf1!uc$2S1kQ!x>&k!s?$!s-$!zN%@O!{v$S1li231si246bflush!u900123124!tv2TLS1m!tv$!w-%VQ1fO1!t6$fO1O3O2!t{-iQ!tn3!wT+2S1n!to'n!s@1!tj%o!t[7!w\35!~F&!#6,%g00UcS1pO1Q19g00W?!}`&!~s$p!~s3Q1Cf0O1!#4P+8f1g00XZO4S1qi251ri262bsn10112500021012600!tk65Q1q!y5$4!#4g&S1r!u;7i275earlyi281o!t&%7!t&'801S1s!yb33127!#5/'g00Z4S1t!#6S/J!y<,8g00ZQS1u!sG05Q1;f!s-&!#5&&3Q1=f4!|S%v!~O$Q1?!~}&!x7,!#7^+4O1Q!#8^$w!#8^,v!w%&!sT8GO4S1x!sC:!#7n+y!#8A0S1z!#8R?4Q!#906100O3f0O4g00ZnS1{Q!uz2JO3O1!w7%1!w7$1!w7$O3f0!v102O!zk$!v-&1!v-+5!s%$6Q!#=Q&Q!#=L1;f0Q1wQ!u33S1|Q!xBBQ!x=2|!x=-Q!x8:!vq35!wd&!wa-3!s>&O1!wj:5!wj+}!sC:!wj,~!#=;>!w?%Q!w:5|!w:=g00\BS20!uv$!v#:E!v#>w!tC<E!tC3!|h$0O2Q1F!x5J}Q!ug3S21!x5R21!x5V6!wY&!s@:!#Ah8!v$;21!v$:3f0Q!w@Ax!u2>}!w@<x!w@;g00\\S22!#3y'!wH1!#Bs'K!#BL&!#B^5Q1N!#3B'@O2S23!#=O$PQ1@Q1QQ23O1S24!#BT2Q1SQ1UQ1V!sG&5!#:[%25Q1YQ24!#9s+S26O3Q26!#Au>!wP+!tP$7!#Az'!#:l%27O1S28!#Au$29Q1aQ!#@/$!s?%:!tJ':!tJ$8!#@/129!#@/'2;O1S2<Q1MQ2;!#@/&2;Q2<O2Q2;!#;Q127!#@%0!#?t723!#?t12=O1S2>!#?t0Q1hQ2=!#?o-2>!#?o'l!#>bBQ1m!sd$!#>]&2=O1!v6$=!#>]&!#=pG!#<$7!zj<y!zj>~!zj<y!|&;ei291b!vo$901!ta%pB2129!s:7Q22f2!{6[f!#Bn$S2?!{12?O1S2@!{1>!sG$A!ye'A!wn$@!{1/BO3Q2B!#J$?4!tK&C!{+4CO1S2D!{+&E!{+-!s?$F!tE'F!tE$D!{+3E!{+,GO1S2H!{+$G!{++GQ2HO2Q2G!{+3C!{+G?!{+3IO1S2J!{+6I!{+0J!{+RI!{+-I!{+&I!{+~!#@q/2!#<i,2K!{F>I!#8J;K!{F<!{,8!z~$g00^3f1f!#7X$_S!s1%!{y$:5flushpB012:!s+$3o").
Qed.

Lemma rloop_step : forall f s flush,
  deflate_rle_loop (S f) s flush
  = match snd (r_body s flush) with
    | LCont => deflate_rle_loop f (fst (r_body s flush)) flush
    | LBreak => (fst (r_body s flush), None)
    | LRet bs => (fst (r_body s flush), Some bs)
    end.
Proof using . intros f s flush. cbn [deflate_rle_loop]. rewrite r_body_eq. destruct (r_body s flush) as [s' o]. reflexivity. Qed.

Lemma deflate_rle_eq : forall s flush,
  deflate_rle s flush
  = match snd (deflate_rle_loop (lz_fuel s) s flush) with
    | Some bs => (fst (deflate_rle_loop (lz_fuel s) s flush), bs)
    | None => deflate_tail (set_insert (fst (deflate_rle_loop (lz_fuel s) s flush)) 0) flush
    end.
Proof using . intros s flush. unfold deflate_rle. destruct (deflate_rle_loop _ _ _) as [s1 [bs|]]; reflexivity. Qed.

Lemma r_fill_hi : forall s flush, MAX_MATCH < ds_lookahead s -> r_fill s flush = (s, None).
Proof using . intros s flush H. unfold r_fill. destruct (Z.leb_spec (ds_lookahead s) MAX_MATCH); [lia | reflexivity]. Qed.

Lemma r_fill_lo : forall s flush, ds_lookahead s <= MAX_MATCH ->
  r_fill s flush = (fill_window s,
                    if (ds_lookahead (fill_window s) <=? MAX_MATCH) && (flush =? 0) then Some (LRet need_more)
                    else if ds_lookahead (fill_window s) =? 0 then Some LBreak else None).
Proof using .
  intros s flush H. unfold r_fill. destruct (Z.leb_spec (ds_lookahead s) MAX_MATCH); [| lia].
  destruct (_ && _); [reflexivity|]. destruct (_ =? 0); reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Safety                                                              *)
(* ------------------------------------------------------------------ *)

Section P.
  Variable FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop.
  Variables (ws hs : Z).
  Local Abbreviation flush_ok := (flush_ok6p FBSAFE).

  (* after the fill (lookahead > 0); when the scan runs it reads window[strstart - 1 .. strstart + 258] *)
  Definition rrest_ok (s1 : deflate_state) : Prop :=
    0 <= ds_strstart s1 /\ 1 <= ds_lookahead s1 /\ ds_strstart s1 + ds_lookahead s1 <= 2 * ws
    /\ (MIN_MATCH <= ds_lookahead s1 -> 0 < ds_strstart s1 -> ds_strstart s1 + MAX_MATCH < 2 * ws)
    /\ 0 <= ds_sym_next s1 /\ ds_sym_next s1 + 3 <= 3 * ds_lit_bufsize s1 /\ 0 <= ds_sym_end s1 < 2 ^ 18
    /\ (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window s1) j < 256)
    /\ (forall i, 0 <= i < 573 -> 0 <= arr_get (ds_dyn_ltree_fc s1) i < 65536)
    /\ (forall i, 0 <= i < 61 -> 0 <= arr_get (ds_dyn_dtree_fc s1) i < 65536)
    /\ let s2 := r_scan_st s1 in
       (ds_sym_next s2 + 3 = ds_sym_end s2 ->
        flush_ok (if MIN_MATCH <=? ds_match_length s2 then rdist_st s2 else rlit_st s2) 0).

  Definition rstep_ok (s : deflate_state) (flush : Z) : Prop :=
    0 <= ds_lookahead s <= 2 * ws
    /\ (ds_lookahead s <= MAX_MATCH -> fw_wf ws hs s /\ rb_wrap (ds_wrap s))
    /\ 0 <= ds_lookahead (fst (r_fill s flush)) <= 2 * ws /\ 0 <= ds_strstart (fst (r_fill s flush)) <= 2 * ws
    /\ (snd (r_fill s flush) = None -> rrest_ok (fst (r_fill s flush))).

  Fixpoint rloop_ok (fuel : nat) (s : deflate_state) (flush : Z) : Prop :=
    match fuel with
    | O => False
    | S f => rstep_ok s flush
             /\ match snd (r_body s flush) with
                | LCont => rloop_ok f (fst (r_body s flush)) flush
                | _ => True
                end
    end.

  Lemma rloop_ok_S : forall f s flush,
    rloop_ok (S f) s flush
    = (rstep_ok s flush /\ match snd (r_body s flush) with LCont => rloop_ok f (fst (r_body s flush)) flush | _ => True end).
  Proof using . reflexivity. Qed.
End P.

(* the tail is deflate_huff's (insert := 0, then the last flush): htail_ok of DeflHuff6p_M *)
Definition rle_safe6p (FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop) (ds : deflate_state) (flush : Z) : Prop :=
  rloop_ok FBSAFE (ds_w_size ds) (ds_hash_size ds) (lz_fuel ds) ds flush
  /\ match snd (deflate_rle_loop (lz_fuel ds) ds flush) with
     | Some _ => True
     | None => htail_ok FBSAFE (fst (deflate_rle_loop (lz_fuel ds) ds flush)) flush
     end.

End FXG.
