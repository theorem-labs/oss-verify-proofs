(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk
  TreeModel FillWinModel SendModel BitsModel AdlerModel ZChkAdl SymEx2Expr RefFlushPend1 RefDeflStored2 RefDeflStored3 RefDeflStored4.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_RefDeflStored5 () := KReplay.lz_vm "##nHC:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel6ZIface3arrC47Corelib4Init5Logic8eq_ind_r!t;g<DeflateState>ds_block_start!t-t;ds_str!t'%56Stdlib6ZArith6BinInt1Z2leI!um73and00K!sA+7Numbers7BinNums8positive02!sK=1Z02!tH<3pow!te>!v-h>Ref!v1#Stored24hdrb!w-t7!w-%m!t#t<cs_avail_out!wl29Datatypes4prod00!w-=ltb!sC=sub!|Tn6wrap32!{1u!v$+in!uB=add!sC=eqbC!va<neg!sD>and!sD=3orbK!sC;6option0!v0u:ds_pending!x-n5!x-#8!~TG1!w0<4lno!}sh9!uf&Lz8read_buf!~rwslen!s~v5sleft!#6Z72eq!#6Y-!s@21C4!vx&4Bool!s'$<!zA#_false_r!w@<8eqb_refl!sH<>pow_pos_nonneg!sN<:!sN#!sJ%!{B<3nat02K!t{'9micromega=RingM!s4'5Psatz!sOM6!sO6:Z!sL+;!tx%!wj$!#9q-!}j3list01!sFB2I!sFA0!tZ66VarMap1!ur9!sD,1!sD@3I!sD?0I!vKC7Formula!tq87Env!sT#5PExpr!tv8!sI21!#=Z=N!sgG7K!u$L1!stE4C!sI55Tauto8B!sm&C!y<@=Z!sT$CheckerC!w2<4find!sqAC!sq0_sound!#6pm9!#;x$_i!#:Y<6ltb_ge!#Et75proj2!#Diwbi_val!tf?shiftr!#6:u:hdrb_!s@$!t+g:!uQ&BlkCd!s1%_s!t8$_body!u7u45sbrkBc!t#t55tripB!u$xlastK!#E;@1!tGg5T!s<#?tr!wJ+lock!{%t>!#AW+!#>xj!}i&7arr_se!#Not?set!u&s!#A{+=flush!#Dcn!u309ds_window!#5tn!w1$lice!t~t7cs_emi!x4u>c!x5#!#Nv'!t-t<cs_tota!t+l!#Nz-64!v-z!u$p!t-08!t,#!#T-w!}F$!#Z@,K!#?|;G!#@k&4!sJF5!sJF8!#YK?1I!uas=!#;^+ate00I!tM?0!#G]<bool!#LJ3!sF31!wpt:MAX_STORED!tJB2!#E1;5eKind!uQ=uni!#J08!se%4kind!#K8>!sf$1!#GNC3Op203!#T1F3!~[n8Z_FINISH!szn:Z_NO_FLUSHK!#:ho6rb_d!#N}5!#G9$4True!#MY7!#PU:0!#RB@1!#QHM!xNJ5!#Un8or!#Un:or!#RK3!s@,!#Z&<8ltb_spec!{=<8Bool!w+#00!xig!#E+039body_brkA!#G2u8!t'$eq!#G5g!#JB=loopI!y8@0".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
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
