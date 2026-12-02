(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk
  TreeModel FillWinModel SendModel BitsModel AdlerModel ZChkAdl SymEx2Expr RefFlushPend1 RefDeflStored2 RefDeflStored3 RefDeflStored4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_RefDeflStored5 () := KReplay.lz_vm "##pjC:9OSSVerify6Proofs4zlib:api_driver3libAasan_ub!s+#agrees8ZlibSpec6zmodel6ZIface3arrC47Corelib4Init5Logic8eq_ind_r!t@l<DeflateState>ds_block_start!t3y;ds_str!t0%56Stdlib6ZArith6BinInt1Z2leI!uw73and00K!sA+7Numbers7BinNums8positive02!sK=1Z02!tH<3pow!te>!v3m>Ref!v6#Stored24hdrb!w8y7!w8%m!t+y<cs_avail_out!w{29Datatypes4prod00!w==ltb!sC=sub!|rs6wrap32!{Jz!v2+in!uL=add!sC=eqbC!vk<neg!sD>and!sD=3orbK!sC;6option0!v5z:ds_pending!x=s5!x=#8!~wG1!w:<4lno!~>m9!up&Lz8read_buf!#3B{slen!t'{5sleft!#7472eq!#73-!s@21C4!w/&4Bool!s'$<!zZ#_false_r!wO<8eqb_refl!sH<>pow_pos_nonneg!sN<:!sN#!sJ%!{[<3nat02K!t{'9micromega=RingM!s4'5Psatz!sOM6!sO6:Z!sL+;!tx%!wo$!#:K-!~'3list01!sFB2I!sFA0!tZ66VarMap1!ur9!sD,1!sD@3I!sD?0I!vKC7Formula!tq87Env!sT#5PExpr!tv8!sI21!#>4=N!sgG7K!u$L1!stE4C!sI55Tauto8B!sm&C!y<@=Z!sT$CheckerC!w2<4find!sqAC!sq0_sound!#7+r9!#<C$_i!#:w<6ltb_ge!#F]75proj2!#EM|bi_val!tk?shiftr!#6Iz:hdrb_!s@$!t1l:!u[&BlkCd!s1%_s!t=$_body!uAz45sbrkBc!t+y55tripB!u2}lastK!#F%@1!tLl5T!s<#?tr!w^+lock!{Ly>!#B@+!#?Wo!~>&7arr_se!#P$y?set!u4x!#Bi+=flush!#E[s!u=09ds_window!#6]s!wE$lice!u0y7cs_emi!xMz>c!xN#!#P9'!t3y<cs_tota!t1q!#PB-64!#&=~!u2u!t308!t2#!#Ub|!}x$!#\0,K!#A5;G!#A|&4!sJF5!sJF8!#[6?1I!ufx=!#<`+ate00I!tR?0!#Hs<bool!#M`3!sF31!wzy:MAX_STORED!tOB2!#FL;5eKind!uV=uni!#KK8!se%4kind!#LS>!sf$1!#HiC3Op203!#U[F3!~ys8Z_FINISH!t#s:Z_NO_FLUSHK!#;Vt6rb_d!#PO5!#H^$4True!#O'7!#R#:0!#Sl@1!#RrM!x]J5!#W@8or!#W@:or!#Su3!s@,!#[c<8ltb_spec!{L<8Bool!w+#00!xsl!#F8039body_brkA!#HHz8!t0$eq!#HKl!#Kg=loopI!yG@0".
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
