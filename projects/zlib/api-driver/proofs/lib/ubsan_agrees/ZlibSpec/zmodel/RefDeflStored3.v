(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk
  TreeModel FillWinModel SendModel BitsModel AdlerModel ZChkAdl SymEx2Expr RefFlushPend1 RefDeflStored2.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_RefDeflStored3 () := KReplay.lz_vm "##kGC:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel6ZIface3arrC47Corelib4Init5Logic8eq_ind_r!t;g<DeflateState7ds_strm!t#t<cs_avail_out!t+g>Ref!t/#Stored24hdrbC56Stdlib6ZArith6BinInt1Z2ltI!vg19Datatypes4prod00!sb<3ltbK!scA1!sc=sub!vjt;!wk%start!t't>ds_block_!t-l!{5&6wrap32!v,u!yq+in!wO=add!sC=eqbC!xQ<neg!sD>and!sD=3or!yR=6option02!sH,7Numbers7BinNums1Z0!vNh5T!s<#?tr_s!|=$!xP%!yRxpending_buf!t-t:!t-,!vR=8positive!vw?!sK,!}r=6shiftr!sF<4lno!}6u?set!vcs9!t/&Lz=flush!t-'!u3t9ds_window!#3>m9arr_slice!#;5tcs_emi!#6Duc!x5#!#;7o!#<=3tota!t+l!#7J-64!v-z!u$p!t-08!t,#!#@Gw!}F$!#;Wq!}F,8read!~E#I!#Cn62eq00K!s@;!#4h=ltb_lt!#Dj75proj!#<suds_bi_valid!t'g!#Ce1:hdrb_!s@$!t+g:!u1&BlkCd!s1%!#;`'ody!|_n5!|_#8!swn7!#5d#etI!x0s=!v#,ate00I!#?|>0!#@B?1!#H;<bool!{:4!sF31!z]t:MAX_STORED!wRn8Z_FINISH!szn:Z_NO_FLUSH!#@MF3K!#4>o6rb_dst!#Aq-!wh82!#3b73not!#NB=e!#5;73an!#N=?pow!sC<7eqb_neq!t\86eq_sym!sB<in!#J0<>pow_pos_nonneg!sN<:!sN#!sJ%!vP<3na!vo$!si&9micromega=RingM!s4'5Psatz!sOM6!sO6:Z!sL+;!tx%!y$$!x=?list01!sFB2I!sFA0!tZ66VarMap1!ur9!sD,1!sD@3I!sD?0I!vKC7Formula!tq87Env!sT#5PExpr!tv8!sI21!#5N=N!sgG7K!u$L1!stE4C!sI55Tauto8B!sm&C!y<@=Z!sT$CheckerC!w2<4f!|<#!sq@C!sq0_sound!#5nm9!#V<$_id!#A,@ge!#?eu4sbrkc!s~t35tripAK!x3<G!xz'4!sJF5!sJF8!yG<5eKind!~F=uni!~F9!se%4kind!#3N>!sf$1!{dD3Op2!~S#!#7Z54True!~Q8!#5M:0!#7:@1!#6@M!u0J5!z[<8!z[#spec!w%<8Bool!yB#00!#Fb~ed_loop!{4v9body_brkA!t'v8!t'$eqAI!xB@0".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
Definition rbpost (s : deflate_state) (len : Z) : deflate_state :=
  let '(s, _) := read_buf s RB_next_out len in
  let st := ds_strm s in
  let st := cset_avail_out st (cs_avail_out st - len) in
  let st := cset_total_out st (wrap64 (cs_total_out st + len)) in
  set_strm s st.

(* [comment removed for export] *)
Definition sL (s : deflate_state) : Z := if slen s <? sleft s then slen s else sleft s.

(* [comment removed for export] *)
Definition tripA (s : deflate_state) : deflate_state :=
  let len := slen s in
  let left := sleft s in
  let s1 := tr_stored_block s None 0 0 in
  let s2 := hdr4 s1 len in
  let s3 := flush_pending s2 in
  let '(s4, len') := if negb (left =? 0) then (awpost s3 (sL s), len - sL s) else (s3, len) in
  if negb (len' =? 0) then rbpost s4 len' else s4.

Lemma body_brkA : forall flush mb s,
  cs_avail_out (ds_strm s) < hdrb s -> deflate_stored_body s flush mb = (s, 0, true).
Proof.
  intros flush mb s H. unfold deflate_stored_body. rewrite hdrb_model.
  rewrite (proj2 (Z.ltb_lt _ _) H). reflexivity.
Qed.

Lemma body_eqA : forall flush mb s,
  flush <> Z_FINISH -> 0 <= ds_block_start s <= ds_strstart s -> ds_strstart s < 2 ^ 32 ->
  hdrb s <= cs_avail_out (ds_strm s) ->
  deflate_stored_body s flush mb = if sbrk flush mb s then (s, 0, true) else (tripA s, 0, false).
Proof.
  intros flush mb s Hf Hbs Hss Hh.
  unfold deflate_stored_body, sbrk, sall, tripA, sL, slen, sL1, sleft, rbpost, awpost, hdr4. rewrite hdrb_model.
  rewrite (proj2 (Z.ltb_ge _ _) Hh).
  rewrite (wrap32_id (ds_strstart s - ds_block_start s)) by lia.
  replace (flush =? Z_FINISH) with false by (symmetry; apply Z.eqb_neq; exact Hf).
  cbn [andb].
  match goal with |- (if ?c then _ else _) = _ => destruct c end; [reflexivity|].
  destruct (negb (ds_strstart s - ds_block_start s =? 0)); reflexivity.
Qed.


Section LoopA.
Variables (ws hs PBL ILEN OCAP : Z).
Variables (flush mb : Z).
Hypothesis Hflush : 0 <= flush <= 5.
Hypothesis Hmb : 0 <= mb < 2 ^ 18.

Local Notation outlen st := (Z.of_nat (length (cs_out_rev st))).

(* [comment removed for export] *)
Definition winA_ok (s3 : deflate_state) (L : Z) : Prop :=
  0 <= ds_block_start s3 /\ ds_block_start s3 + L <= 2 * ws
  /\ (forall j, 0 <= j < 2 * ws -> 0 <= arr_get (ds_window s3) j < 256)
  /\ outlen (ds_strm s3) + L <= OCAP
  /\ 0 <= cs_avail_out (ds_strm s3) < 2 ^ 32 /\ 0 <= cs_total_out (ds_strm s3) < 2 ^ 64.

Definition ckv (s : deflate_state) (bytes : list Z) : Z :=
  if ds_wrap s =? 1 then adler32_upd (cs_adler (ds_strm s)) bytes
  else if ds_wrap s =? 2 then crc32_upd (cs_adler (ds_strm s)) bytes
  else cs_adler (ds_strm s).

Definition ckpost (s : deflate_state) (bytes : list Z) : deflate_state :=
  set_strm s (cset_adler (ds_strm s) (ckv s bytes)).

(* [comment removed for export] *)
Definition rdA_ok (s4 : deflate_state) (len : Z) : Prop :=
  0 <= cs_avail_in (ds_strm s4) < 2 ^ 32 /\ 0 <= ds_bi_valid s4 <= 16 /\ 0 <= cs_avail_out (ds_strm s4) < 2 ^ 32
  /\ (len <> 0 ->
      len <= cs_avail_in (ds_strm s4) /\ 0 <= cs_next_in (ds_strm s4) /\ cs_next_in (ds_strm s4) + len <= ILEN
      /\ outlen (ds_strm s4) + len <= OCAP
      /\ (forall j, 0 <= j < ILEN -> 0 <= arr_get (cs_input (ds_strm s4)) j < 256)
      /\ 0 <= ds_wrap s4 <= 2 /\ (ds_wrap s4 = 1 -> adler_canon (cs_adler (ds_strm s4)))
      /\ (ds_wrap s4 = 2 -> 0 <= cs_adler (ds_strm s4) < 2 ^ 64)
      /\ 0 <= cs_total_in (ds_strm s4) < 2 ^ 64 /\ 0 <= cs_total_out (ds_strm s4) < 2 ^ 64
      /\ len <= cs_avail_out (ds_strm s4)).

(* [comment removed for export] *)
Definition tripA_ok (s : deflate_state) : Prop :=
  let len := slen s in
  let left := sleft s in
  let s1 := tr_stored_block s None 0 0 in
  let s2 := hdr4 s1 len in
  let s3 := flush_pending s2 in
  let L := sL s in
  let s4 := (if negb (left =? 0) then awpost s3 L else s3) in
  let len' := (if negb (left =? 0) then len - L else len) in
  tripA_wf s /\ BINV PBL s /\ 4 <= ds_pending s1 <= PBL /\ fp_ok PBL OCAP s2
  /\ (left <> 0 -> winA_ok s3 L) /\ rdA_ok s4 len'.

(* [comment removed for export] *)
Fixpoint loopA_ok (fuel : nat) (s : deflate_state) : Prop :=
  match fuel with
  | O => cs_avail_out (ds_strm s) < hdrb s
  | Datatypes.S f => hdrb s <= cs_avail_out (ds_strm s) -> tripA_ok s /\ (sbrk flush mb s = false -> loopA_ok f (tripA s))
  end.

Lemma loopA_model : forall fuel s,
  flush <> Z_FINISH -> 0 <= ds_block_start s <= ds_strstart s -> ds_strstart s < 2 ^ 32 ->
  deflate_stored_loop (Datatypes.S fuel) s flush mb =
    (if cs_avail_out (ds_strm s) <? hdrb s then (s, 0)
     else if sbrk flush mb s then (s, 0) else deflate_stored_loop fuel (tripA s) flush mb).
Proof.
  intros fuel s Hf4 Hbs Hss. cbn [deflate_stored_loop].
  destruct (Z.ltb_spec (cs_avail_out (ds_strm s)) (hdrb s)) as [C|C].
  - rewrite (body_brkA flush mb s C). reflexivity.
  - rewrite (body_eqA flush mb s Hf4 Hbs Hss C). destruct (sbrk flush mb s); reflexivity.
Qed.

End LoopA.
