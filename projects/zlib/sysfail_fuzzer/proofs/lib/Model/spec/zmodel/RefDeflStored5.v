(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate RefDeflStored5 to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/zspec/zmodel/RefDeflStored5.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk
  TreeModel FillWinModel SendModel BitsModel AdlerModel ZChkAdl SymEx2Expr RefFlushPend1 RefDeflStored2 RefDeflStored3 RefDeflStored4.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require KReplay.
Ltac2 kr_t_RefDeflStored5 () := KReplay.lz_vm "##k&C:9OSSVerify6Proofs4zlib>sysfail_fuzzer3lib5Model4spec6zm!s2#6ZIface3arrC47Corelib4Init5Logic8eq_ind_r!t4`<DeflateState>ds_block_start!t#m;ds_str!s|%56Stdlib6ZArith6BinInt1Z2leI!u_73and00K!sA+7Numbers7BinNums8positive02!sK=1Z02!tH<3pow!te>!v#a>Ref!v&#Stored24hdrb!vxm7!vx%m!sxm<cs_av!sY#out!wW29Datatypes4prod00!vq=ltb!sC=sub!|&g6wrap32!zfn!ur+in!u4=add!sC=eqbC!vS<neg!sD>and!sD=3orbK!sC;6option0!v%n:ds_pending!wqg5!wq#8!}{G1!vz<4lno!}Ba9!uX&Lz8read_buf!~:pslen!swo5sleft!#5l72eq!#5k-!s@21C4!vc&4Bool!s'$<!yv#_false_r!w'<8eqb_refl!sH<>pow_pos_nonneg!sN<:!sN#!sJ%!zw<3nat02K!t{'9micromega=RingM!s4'5Psatz!sOM6!sO6:Z!sL+;!tx%!wc$!#9'-!}G3list01!sFB2I!sFA0!tZ66VarMap1!ur9!sD,1!sD@3I!sD?0I!vKC7Formula!tq87Env!sT#5PExpr!tv8!sI21!#<l=N!sgG7K!u$L1!stE4C!sI55Tauto8B!sm&C!y<@=Z!sT$CheckerC!w2<4find!sqAC!sq0_sound!#6Tf9!#;G$_i!#:/<6ltb_ge!#Dq75proj2!#Cmpbi_val!t_?shiftr!#5}n:hdrb_!s@$!s}`:!uC&BlkCd!s1%_s!t1$_body!u%n45sbrkBc!sxm55tripB!trqlastK!#D1@1!t@`5Trees?tr!w-+lock!zPm>!#@T+!#>'c!}&&7arr_se!#M4m?set!ttl!#@q+=flush!#CKg!t}09ds_window!#4qg!vm$lice!tpm7cs_emi!win>c!wj#!#M,'!t#m<cs_tota!s}e!#M&-64!uqs!tri!t#08!s~#!#Qrp!|X$!#Wh,K!#>A;G!#?0&4!sJF5!sJF8!#Vz?1I!uZl=!#:8+ate00I!tF?0!#Es<bool!#J`3!sF31!wbm:MAX_STORED!tCB2!#C@;5eKind!uJ=uni!#H?8!se%4kind!#IG>!sf$1!#E]C3Op203!#R'F3!~1g8Z_FINISH!ssg:Z_NO_FLUSHK!#9^h6rb_d!#Lw5!#E:$4True!#KS7!#NO:0!#P<@1!#OBM!x9J5!#Sh8or!#Sh:or!#PE3!s@,!#Wg<8ltb_!vb#!{$<8BoolSpec00!x[`!#CP039body_brkA!#EHn8!s|$eq!#EK`!#HC=loopI!x{@0".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

 
Definition tripB (s : deflate_state) : deflate_state :=
  let len := slen s in
  let left := sleft s in
  let s1 := tr_stored_block s None 0 (slast s) in
  let s2 := hdr4 s1 len in
  let s3 := flush_pending s2 in
  let '(s4, len') := if negb (left =? 0) then (awpost s3 (sL s), len - sL s) else (s3, len) in
  if negb (len' =? 0) then rbpost s4 len' else s4.

Lemma body_eqB : forall mb s,
  0 <= ds_block_start s <= ds_strstart s -> ds_strstart s < 2 ^ 32 ->
  hdrb s <= cs_avail_out (ds_strm s) ->
  deflate_stored_body s Z_FINISH mb = if sbrkB mb s then (s, 0, true) else (tripB s, slast s, false).
Proof.
  intros mb s Hbs Hss Hh.
  unfold deflate_stored_body, sbrkB, slast, sall, tripB, sL, slen, sL1, sleft, rbpost, awpost, hdr4, slast, sall.
  rewrite hdrb_model.
  rewrite (proj2 (Z.ltb_ge _ _) Hh).
  rewrite (wrap32_id (ds_strstart s - ds_block_start s)) by lia.
  rewrite Z.eqb_refl. change (Z_FINISH =? Z_NO_FLUSH) with false. cbn [negb]. rewrite Bool.andb_false_r. cbn [andb orb].
  match goal with |- (if ?c then _ else _) = _ => destruct c end; [reflexivity|].
  destruct (negb (ds_strstart s - ds_block_start s =? 0)); reflexivity.
Qed.

Lemma slast_range : forall s, slast s = 0 \/ slast s = 1.
Proof.
  intros s. unfold slast. destruct (sall s); [right | left]; reflexivity.
Qed.


Section LoopB.
Variables (ws hs PBL ILEN OCAP : Z).
Variables (flush mb : Z).
Hypothesis Hflush : 0 <= flush <= 5.
Hypothesis Hmb : 0 <= mb < 2 ^ 18.
Hypothesis Hf4 : flush = Z_FINISH.
Local Notation outlen st := (Z.of_nat (length (cs_out_rev st))).

Definition tripB_ok (s : deflate_state) : Prop :=
  let len := slen s in
  let left := sleft s in
  let s1 := tr_stored_block s None 0 (slast s) in
  let s2 := hdr4 s1 len in
  let s3 := flush_pending s2 in
  let L := sL s in
  let s4 := (if negb (left =? 0) then awpost s3 L else s3) in
  let len' := (if negb (left =? 0) then len - L else len) in
  tripA_wf s /\ BINV PBL s /\ 4 <= ds_pending s1 <= PBL /\ fp_ok PBL OCAP s2
  /\ (left <> 0 -> winA_ok ws OCAP s3 L) /\ rdA_ok ILEN OCAP s4 len'.

Fixpoint loopB_ok (fuel : nat) (s : deflate_state) : Prop :=
  match fuel with
  | O => tripA_wf s /\ cs_avail_out (ds_strm s) < hdrb s
  | Datatypes.S f => tripA_wf s /\ (hdrb s <= cs_avail_out (ds_strm s) ->
      tripB_ok s /\ (sbrkB mb s = false -> slast s = 0 -> loopB_ok f (tripB s)))
  end.

Lemma loopB_model : forall fuel s,
  0 <= ds_block_start s <= ds_strstart s -> ds_strstart s < 2 ^ 32 ->
  deflate_stored_loop (Datatypes.S fuel) s Z_FINISH mb =
    (if cs_avail_out (ds_strm s) <? hdrb s then (s, 0)
     else if sbrkB mb s then (s, 0)
     else if slast s =? 0 then deflate_stored_loop fuel (tripB s) Z_FINISH mb else (tripB s, slast s)).
Proof.
  intros fuel s Hbs Hss. cbn [deflate_stored_loop].
  destruct (Z.ltb_spec (cs_avail_out (ds_strm s)) (hdrb s)) as [C|C].
  - rewrite (body_brkA Z_FINISH mb s C). reflexivity.
  - rewrite (body_eqB mb s Hbs Hss C). destruct (sbrkB mb s); reflexivity.
Qed.

End LoopB.
