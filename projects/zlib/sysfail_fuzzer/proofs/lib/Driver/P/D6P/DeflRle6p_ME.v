(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate DeflRle6p_ME to the zlib scripted driver library from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/DeflateBlk.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr FillWinMem TreeMem BitsModel BitsModel2 FlushBlockModel DeflM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import DeflSlow6_MpE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import FillWin6ApE DeflBlkApi6p DeflHuff6p_ME.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import DeflBlkApi6pE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.    
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.    
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.    
 
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Definition DRLE_FRAME6p : Z := 336.
Definition DRLE_FR6p : Z := 128.

Definition A6P_DEFLATE_RLE : Z := AddrPS.f_deflate_rle.

Definition deflate_rle_run6p (ROM : (word -> option byte) -> Prop) (SAFE : deflate_state -> Z -> Prop) : Prop :=
  lz_contract6pE ROM A6P_DEFLATE_RLE DRLE_FRAME6p deflate_rle SAFE.

 
 
 

 
Definition r_ok3 (s : deflate_state) : bool :=
  snd (rle_cmpk 3%nat (ds_window s) (arr_get (ds_window s) (ds_strstart s - 1)) (ds_strstart s - 1)).

 
Definition r_scanv (s : deflate_state) : Z :=
  let w := ds_window s in
  let prev := arr_get w (ds_strstart s - 1) in
  let strend := ds_strstart s + MAX_MATCH in
  MAX_MATCH - (strend - rle_cmp_loop 33%nat w prev (fst (rle_cmpk 3%nat w prev (ds_strstart s - 1))) strend).

 
Definition r_ml (s : deflate_state) : Z :=
  if (MIN_MATCH <=? ds_lookahead s) && (0 <? ds_strstart s) && r_ok3 s then
    (if ds_lookahead s <? r_scanv s then ds_lookahead s else r_scanv s)
  else 0.

 
Definition r_scan_st (s1 : deflate_state) : deflate_state :=
  set_match_length (set_match_length s1 0) (r_ml (set_match_length s1 0)).

 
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

 
Lemma rlit_body_eq : forall X,
  (let '(s, bflush) := tr_tally_lit X (arr_get (ds_window X) (ds_strstart X)) in
   let s := set_lookahead s (ds_lookahead s - 1) in
   let s := set_strstart s (ds_strstart s + 1) in
   (s, bflush)) = (rlit_st X, Z.eqb (ds_sym_next X + 3) (ds_sym_end X)).
Proof using .
  intros X. rewrite rlit0_eq. cbv beta iota zeta. unfold rlit_st.
  

  assert (P : forall Y u, ds_strstart (set_lookahead Y u) = ds_strstart Y) by (intros Y u; destruct Y; reflexivity).
  assert (SW : forall Y u v, set_strstart (set_lookahead Y u) v = set_lookahead (set_strstart Y v) u)
    by (intros Y u v; destruct Y; reflexivity).
  assert (E1 : ds_lookahead (rlit0 X) = ds_lookahead X) by (unfold rlit0; dsred; reflexivity).
  assert (E3 : ds_strstart (rlit0 X) = ds_strstart X) by (unfold rlit0; dsred; reflexivity).
  rewrite P, SW, E1, E3. reflexivity.
Qed.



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

 
Lemma rdist_body_eq : forall X,
  (let '(s, bflush) := tr_tally_dist X 1 (ds_match_length X - MIN_MATCH) in
   let s := set_lookahead s (ds_lookahead s - ds_match_length s) in
   let s := set_strstart s (ds_strstart s + ds_match_length s) in
   let s := set_match_length s 0 in
   (s, bflush)) = (rdist_st X, Z.eqb (ds_sym_next X + 3) (ds_sym_end X)).
Proof using .
  

  intros X. rewrite rdist0_eq. cbv beta iota zeta.
  rewrite pr_str_sla, pr_ml_sla, (rdist0_la X), (rdist0_ml X), (rdist0_str X). unfold rdist_st.
  

  rewrite set3_comm. reflexivity.
Qed.

 
 
 

Definition r_fill (s : deflate_state) (flush : Z) : deflate_state * option loop_out :=
  if ds_lookahead s <=? MAX_MATCH then
    let s1 := fill_window s in
    if (ds_lookahead s1 <=? MAX_MATCH) && (flush =? 0) then (s1, Some (LRet need_more))
    else if ds_lookahead s1 =? 0 then (s1, Some LBreak) else (s1, None)
  else (s, None).

 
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
  intros s flush. unfold deflate_rle_body, r_body, r_fill, Z_NO_FLUSH.
  destruct (ds_lookahead s <=? MAX_MATCH).
  - destruct ((ds_lookahead (fill_window s) <=? MAX_MATCH) && (flush =? 0)); [reflexivity|].
    destruct (ds_lookahead (fill_window s) =? 0); [reflexivity|].
    cbn [fst snd]. apply r_rest_eq.
  - cbn [fst snd]. apply r_rest_eq.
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

 
 
 

Section P.
  Variable FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop.
  Variables (ws hs : Z).
  Local Abbreviation flush_ok := (flush_ok6p FBSAFE).

   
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

 
Definition rle_safe6p (FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop) (ds : deflate_state) (flush : Z) : Prop :=
  rloop_ok FBSAFE (ds_w_size ds) (ds_hash_size ds) (lz_fuel ds) ds flush
  /\ match snd (deflate_rle_loop (lz_fuel ds) ds flush) with
     | Some _ => True
     | None => htail_ok FBSAFE (fst (deflate_rle_loop (lz_fuel ds) ds flush)) flush
     end.

End FXG.
