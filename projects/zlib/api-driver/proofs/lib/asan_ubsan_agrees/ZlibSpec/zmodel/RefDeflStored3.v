(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz DeflateBlk
  TreeModel FillWinModel SendModel BitsModel AdlerModel ZChkAdl SymEx2Expr RefFlushPend1 RefDeflStored2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_RefDeflStored3 () := KReplay.lz_vm "##mZC:9OSSVerify6Proofs4zlib:api_driver3libAasan_ub!s+#agrees8ZlibSpec6zmodel6ZIface3arrC47Corelib4Init5Logic8eq_ind_r!t@l<DeflateState7ds_strm!t+y<cs_avail_out!t1l>Ref!t4#Stored24hdrbC56Stdlib6ZArith6BinInt1Z2ltI!vv19Datatypes4prod00!sb<3ltbK!scA1!sc=sub!vty;!wz%start!t0y>ds_block_!t3q!{S&6wrap32!v<z!z2+in!wc=add!sC=eqbC!xe<neg!sD>and!sD=3or!yf=6option02!sH,7Numbers7BinNums1Z0!vSm5T!s<#?tr_s!|V$!x_%!yf}pending_buf!t3y:!t3,!va=8positive!w-?!sK,!~==6shiftr!sF<4lno!}Tz?set!vmx9!t4&Lz=flush!t3'!u=y9ds_window!#3fr9arr_slice!#;{ycs_emi!#6{zc!xN#!#;}t!#=03tota!t1q!#8--64!#&=~!u2u!t308!t2#!#AN|!}x$!#<Ov!}x,8read!~|#I!#E+62eq00K!s@;!#5L=ltb_lt!#F$75proj!#=kzds_bi_valid!t0l!#Dv1:hdrb_!s@$!t1l:!u;&BlkCd!s1%!#<]'ody!}/s5!}/#8!s|s7!#6M#etI!xIx=!v6,ate00I!#A5>0!#AS?1!#I`<bool!{X4!sF31!z{y:MAX_STORED!was8Z_FINISH!t#s:Z_NO_FLUSH!#A^F3K!#4pt6rb_dst!#C/-!w|82!#4<73not!#O{=e!#5m73an!#Ov?pow!sC<7eqb_neq!t\86eq_sym!sB<in!#KU<>pow_pos_nonneg!sN<:!sN#!sJ%!vP<3na!vo$!si&9micromega=RingM!s4'5Psatz!sOM6!sO6:Z!sL+;!tx%!y,$!x=?list01!sFB2I!sFA0!tZ66VarMap1!ur9!sD,1!sD@3I!sD?0I!vKC7Formula!tq87Env!sT#5PExpr!tv8!sI21!#5b=N!sgG7K!u$L1!stE4C!sI55Tauto8B!sm&C!y<@=Z!sT$CheckerC!w2<4f!|<#!sq@C!sq0_sound!#5xr9!#Wk$_id!#Ad@ge!#@?z4sbrkc!t'y35tripAK!xB<G!y1'4!sJF5!sJF8!yV<5eKind!~U=uni!~U9!se%4kind!#3]>!sf$1!{sD3Op2!~b#!#7i54True!~`8!#5\:0!#7I@1!#6OM!u0J5!ze<8!ze#spec!w%<8Bool!yB#00!#GA~!#GA&loop!{>{9body_brkA!t0{8!t0$eqAI!xQ@0".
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
