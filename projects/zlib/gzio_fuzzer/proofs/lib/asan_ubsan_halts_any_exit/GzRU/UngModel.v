(* SPDX-License-Identifier: MIT *)
(** * GzRU.UngModel: gzungetc's model split at the code's join points, and the handle after a push

    [un_notread]: a handle not reading answers -1 at once.  [un_unfold] splits [GzRead.gzungetc] on a read handle:
    the optional gz_look, then [un_j1] (1.4's entry test [un_refused] at [GUN_J1] (projects/zlib/gzio_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/GzRU/RUngetc.v), else the stall clear
    [read_unstall] and [un_j2]: the pending skip and [un_k] after it, the push [un_push]).  [un_unstall0]: with no
    stall the clear is [ret].  [un_push_e], [un_push_full] / [un_push_keep] (1.4 keeps a pending serious error),
    [un_push_i] and [un_push_s] (the slide [ug_sl], then the push) are the push's arms; under the empty-read
    invariant the slide never runs, since x.next = 0 with bytes pending means x.have = 2 size (the no-room arm).
    [ug_e] / [ug_i] are the handle after a push at the end of out / before x.next; [ug_*_ok], [ug_*_er] and
    [ug_*_fields] carry [gz_ok] (given the lower room, see below), [gz_er] and [gz_fields] to it, and
    [ug_rel_push] rebuilds [GzRel.gz_rel] after writes in the head and in out.

    x.pos: gzungetc does [state->x.pos--] at every push; [GzContracts.gz_ok] asks [- POS_MAX <= x_pos],
    so the lemmas here take gzungetc_stmt's lower room [- POS_MAX < x_pos]. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Mem Cells Step Arr Frame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzR Require Import GzReadContracts.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_UngModel () := KReplay.lz_vm "##J^I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlib;gzio_fuzzer3libIasan_ubsan_halts_any_exit2Gz6GzDefs4gzst00C!t?+4Init5Logic3notI!s?72eq00C!tTn6x_have!syo3g_xK!ve?1C56Stdlib6ZArith6BinInt1Z3mul!uTpg_size!t\@2!sD=8positive!sKI3!w_rnext!y586eq_sym!y829Datatypes4bool00!w,=eqbK!scA2!z=83and!s~>7eqb_neq!u'<ind!u'=prod00!sF<6option!{ej5GzOps4gretK!t`A1K!t`C1!xfo8set_past!s{o7!s{$os!y$=sub!t?o5x!t=$!v6sout!tuqlset!x,p6b_data!tspg_out!x%<4land!#4MF!u^p9set_xnext!xSt!#:-k!~B%5gbindC!}{;3or!yiqg_err!sxo4Z_OK!swo;Z_BUF_ERROR!w/n8gz_erro!usp<Z_DATA!t{%!#92<list!#AOp;msg_no_room!#>~?!#>4o4lpu!|`p4lsub!#8E<addC:!t<c4GzRU8UngModel5!s+$4ug_i!t%y5ug_sl!#?J78!#?J$_rK!sD72eq01!tby7un_push".
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* The model                                                                 *)
(* ------------------------------------------------------------------------- *)

Section Model.
Context {M : Type -> Type} {ptr DS IS : Type}.
Variable ops : gz_ops M ptr DS IS.
Variable gfuel : nat.
Local Notation G := (gzst ptr DS IS).
Local Notation ret := (gret ops).

(** The push (gzread.c 1.4, from the test of x.have on; with no room 1.4 keeps a pending serious error). *)
Definition un_push (c : Z) (g1 : G) : M (option G * Z)%type :=
  let cap := g_size g1 * 2 in
  let b := Z.land c 255 in
  if x_have (g_x g1) =? 0 then
    let g2 := set_past 0 (set_pos (x_pos (g_x g1) - 1)
                (set_outb (lset1 (b_data (g_out g1)) (cap - 1) b) (set_xnext (cap - 1) (set_have 1 g1)))) in
    ret (Some g2, c)
  else if x_have (g_x g1) =? cap then
    gbind ops (if (g_err g1 =? Z_OK) || (g_err g1 =? Z_BUF_ERROR)
               then gz_error ops g1 Z_DATA_ERROR (Some msg_no_room) else ret g1) (fun g' => ret (Some g', -1))
  else
    let have := x_have (g_x g1) in
    let g2 := if x_next (g_x g1) =? 0 then
                let ob := b_data (g_out g1) in
                set_xnext (cap - have) (set_outb (lput ob (cap - have) (lsub ob 0 have)) g1)
              else g1 in
    let nx := x_next (g_x g2) - 1 in
    let g3 := set_past 0 (set_pos (x_pos (g_x g2) - 1)
                (set_outb (lset1 (b_data (g_out g2)) nx b) (set_xnext nx (set_have (have + 1) g2)))) in
    ret (Some g3, c).

(** After the pending skip: -1 for its failure or c < 0, else the push. *)
Definition un_k (c : Z) (r : G * Z) : M (option G * Z)%type :=
  match r with
  | (g1, r1) => if r1 =? -1 then ret (Some g1, -1) else if c <? 0 then ret (Some g1, -1) else un_push c g1
  end.

Lemma un_k_ok : forall c g, un_k c (g, 0) = if c <? 0 then ret (Some g, -1) else un_push c g.
Proof. reflexivity. Qed.

Lemma un_k_err : forall c g, un_k c (g, -1) = ret (Some g, -1).
Proof. reflexivity. Qed.

(** After the stall clear: the pending skip, then [un_k]. *)
Definition un_j2 (c : Z) (g0 : G) : M (option G * Z)%type := gbind ops (gz_skip_pending ops gfuel g0) (un_k c).

(** 1.4's entry test after the look: a serious error with no stall and no output buffer. *)
Definition un_refused (g : G) : bool :=
  negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)) && (g_again g =? 0) && (g_size g =? 0).

(** From the entry test on. *)
Definition un_j1 (c : Z) (g0 : G) : M (option G * Z)%type :=
  if un_refused g0 then ret (Some g0, -1) else gbind ops (read_unstall ops g0) (un_j2 c).

Lemma un_notread : forall c g, g_mode g <> GZ_READ -> gzungetc ops gfuel c (Some g) = ret (Some g, -1).
Proof.
  intros c g Hm. unfold gzungetc.
  replace (g_mode g =? GZ_READ) with false by (symmetry; apply Z.eqb_neq; exact Hm). reflexivity.
Qed.

Lemma un_unfold : forall c g, g_mode g = GZ_READ ->
  gzungetc ops gfuel c (Some g) =
  gbind ops (if (g_how g =? LOOK) && (x_have (g_x g) =? 0)
             then gbind ops (gz_look ops gfuel g) (fun x => match x with (g', _) => ret g' end) else ret g)
    (un_j1 c).
Proof. intros c g Hm. unfold gzungetc. rewrite Hm, Z.eqb_refl. reflexivity. Qed.

Lemma un_j1_refused : forall c g, un_refused g = true -> un_j1 c g = ret (Some g, -1).
Proof. intros c g H. unfold un_j1. rewrite H. reflexivity. Qed.

Lemma un_j1_go : forall c g, un_refused g = false -> un_j1 c g = gbind ops (read_unstall ops g) (un_j2 c).
Proof. intros c g H. unfold un_j1. rewrite H. reflexivity. Qed.

(** No stall (again = 0, er_api's slot 16 once (R) lands): the clear is [ret]. *)
Lemma un_unstall0 : forall g, g_again g = 0 -> read_unstall ops g = ret g.
Proof. intros g H. unfold read_unstall. rewrite H. reflexivity. Qed.

(** The handle after a push at the end of out, and before x.next. *)
Definition ug_e (c : Z) (g : G) : G :=
  set_past 0 (set_pos (x_pos (g_x g) - 1)
    (set_outb (lset1 (b_data (g_out g)) (g_size g * 2 - 1) (Z.land c 255)) (set_xnext (g_size g * 2 - 1) (set_have 1 g)))).

Definition ug_i (c : Z) (g : G) : G :=
  set_past 0 (set_pos (x_pos (g_x g) - 1)
    (set_outb (lset1 (b_data (g_out g)) (x_next (g_x g) - 1) (Z.land c 255))
       (set_xnext (x_next (g_x g) - 1) (set_have (x_have (g_x g) + 1) g)))).

Lemma un_push_e : forall c g, x_have (g_x g) = 0 -> un_push c g = ret (Some (ug_e c g), c).
Proof. intros c g H. unfold un_push. rewrite H. reflexivity. Qed.

Lemma un_push_full : forall c g, x_have (g_x g) <> 0 -> x_have (g_x g) = g_size g * 2 ->
  (g_err g = Z_OK \/ g_err g = Z_BUF_ERROR) ->
  un_push c g = gbind ops (gz_error ops g Z_DATA_ERROR (Some msg_no_room)) (fun g' => ret (Some g', -1)).
Proof.
  intros c g H1 H2 H3. unfold un_push. cbv zeta.
  replace (x_have (g_x g) =? 0) with false by (symmetry; apply Z.eqb_neq; exact H1).
  rewrite H2, Z.eqb_refl.
  replace ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)) with true
    by (destruct H3 as [E|E]; rewrite E; reflexivity).
  reflexivity.
Qed.

(** No room with a serious error pending: -1, the error kept. *)
Lemma un_push_keep : forall c g, x_have (g_x g) <> 0 -> x_have (g_x g) = g_size g * 2 ->
  g_err g <> Z_OK -> g_err g <> Z_BUF_ERROR ->
  un_push c g = gbind ops (ret g) (fun g' => ret (Some g', -1)).
Proof.
  intros c g H1 H2 H3 H4. unfold un_push. cbv zeta.
  replace (x_have (g_x g) =? 0) with false by (symmetry; apply Z.eqb_neq; exact H1).
  rewrite H2, Z.eqb_refl.
  replace ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)) with false
    by (symmetry; apply orb_false_iff; split; apply Z.eqb_neq; assumption).
  reflexivity.
Qed.

Lemma un_push_i : forall c g, x_have (g_x g) <> 0 -> x_have (g_x g) <> g_size g * 2 -> x_next (g_x g) <> 0 ->
  un_push c g = ret (Some (ug_i c g), c).
Proof.
  intros c g H1 H2 H3. unfold un_push. cbv zeta.
  replace (x_have (g_x g) =? 0) with false by (symmetry; apply Z.eqb_neq; exact H1).
  replace (x_have (g_x g) =? g_size g * 2) with false by (symmetry; apply Z.eqb_neq; exact H2).
  replace (x_next (g_x g) =? 0) with false by (symmetry; apply Z.eqb_neq; exact H3).
  reflexivity.
Qed.

(** The slide (room, bytes pending, x.next at out): the bytes move to the end of out. *)
Definition ug_sl (g : G) : G :=
  let cap := g_size g * 2 in
  let have := x_have (g_x g) in
  let ob := b_data (g_out g) in
  set_xnext (cap - have) (set_outb (lput ob (cap - have) (lsub ob 0 have)) g).

Lemma un_push_s : forall c g, x_have (g_x g) <> 0 -> x_have (g_x g) <> g_size g * 2 -> x_next (g_x g) = 0 ->
  un_push c g = ret (Some (ug_i c (ug_sl g)), c).
Proof.
  ltac2:(KReplay.run1z (kr_t_UngModel ()) [] "##Z,p%1p%2p'2g0000S10g000Np,3ptrp,2DSp,2ISO3S11g001aS12g002:S13Q!sS$2TS14g003gS15!s^3f0O4O1g0057S16O3O1Q12Q!sa$Q14Q!sW61!sW'US17g0062S18!sL7g007ES19g007cg008HS1:O1O1S1;O2!t9%!tq&8mS1<!t;72O4O1Q16O3g00:@S1=g00:\S1>g00;<S1?!tt:3O4S1@O1S1AQ16O2S1Bg00;YS1C!uQ$0g00<9!tO$>Q1?f1f0O2Q1CO3!uv+f2f1O3O1S1DpB1000!s@,1f0!u6+!se$2f1!se&!sQ%S1EQ1D!sF,3f2!sF0g00<T!tC%f0n20010!s#$12!s-%0i201ypB0120i211x!s1$1S1F!u4%Q1EpB1120!s+$1S1Gf!wv;4O4O1S1HQ16f3O3i221HpB2122O4!to'CQ1B!w%$=5S1I!s9'>Q13p,1Mg00=Qg00>1Q1!x,$JQ10O2S1KO1S1L!sO$Lf0g00>SS1Mp,1M!tT3p,3opsQ1Kg00?cS1NQ!sk$g00@CS1OQ!zz$@eS1P!s`3Q16g00B:S1Q!sA3g00CNS1Rg00CkS1S!ut75O4S1TO1Q19Q!z<$2g00E=S1U!st6FRS1Vg00GdS1W!sF%g00I7S1X!t#7O2S1YQ1RQ17Q!{i65O4Q1;O2S1Z!tL,S1[g00JIS1\f6Q!|'$JgS1]Q!s%6!|;$!s$/S1^O2S1_!wq$KLS1`!vL5[g00LbS1a!sA5!tR%f5O!s$,2f6O4O7!x1%Q!|\&TO1S1bQ1ZO2S1cg00N7S1d!xE?1Q1KQ1>p,1M!y9&eg00OHS1fQ1?g00OeS1g!wc9hg00Q7S1iO2!tO$hg00RHS1jO2!ws$S`S1k!tK=f5g00U4S1lQ1Og00VMQ10O1g00VmO2S1mO8Q!zRA1f5O7n!}8'!}7$!uH$!{/AQ!{&'Q!z}$f0!t{$XE!w}%4O7i232g'!}n$3S1nO9!sxRQ!{r8Q!{m5!z@$!{c7!xD$1!vs$<!xD&oQ16O2Q!yO7RQ1ZQ1bO2S1pQ!|,8XcS1qQ1YQ1pg00Z4S1r!s4$6Q1bO3O3!yp%f5!vj-100S1sO4S1t!}:/!t-6Q1VQ!}''Q!|~5Q1sO4O2!tu$<Q!st1S1uQ1_O3!uM8uQ!{q5g00[ES1vQ1b!tb/s!|#5!uA01!s41!x>Rg00[bS1wf6g00]=S1xf5O1O2!t9'S1yO3i241b!yJ$4Q1=!#93$Q1H!#3h94!#3h%O2S1zQ1CQ1FQ!#8X$bQ1Zf3O3!#875zO3Q!#820Q!#7j+Q!~FHQ1eQ!~8$Q!~366O4S1{Q!~-+{Q!~%%Q!}|@6Q1lQ!}cH6!}c5!|k~!|kJ5!u}9|!#@K$!}#<!xD86!xD&Q14Q1|O1S1}O2S1~!|C8q!|C?!yo$2S20Q1~Q1rQ20!u[$}!}c$6O5O5S21f6!}f222O4S23!}fb22!}f-!st1S24Q1\f7Q1^O2S25!}p924!}p6Q1vQ1}!sq/6Q22!}n07!}n5!y3Twf7Q1xf6!}V&!sy$S27O3!}Q%g00^Y!sU$6!s+$!|P%!z?~!z?@f0!yz%!x978O4S29!x9c8!x9/!st0S2:Q!x/<:!x/726Q28!ww5Q27O3i251z!w%$5g00_7!vu$yO2Q1of2O6Q1cf0O6!#5&$!#5o&6O2!s;/!#4{+Q1B!wZ~!wZ$@!vwaf3!}U%;!~j=3!#Dr&2<!w;/=Q1\f4!|N&>!wE:=Q!#D3=3!wI04!#D31AQ2<O2!#8[e3O4S2?!#8['2?!#8[G3!#8[K3!#8[~!#8[Z@!#8D@2<Q1AO2S2@!#7x92;Q2@Q1rQ2;!tV$AO3O3!wx%f3!~@3AO4S2B!~@cA!~@/!st0S2CQ!yy<C!#7I:A!t]-2A!z&5!#B6mQ1wf4Q1xf3!#7T%!t/$S2DO3e!~n%g00_Qf4f3O2Q!s=$i262H!#7r$6i272H2!s2$7i282H1!s2$8i291g!s1$9i2:1c!s1$:o").
Qed.

End Model.

(* ------------------------------------------------------------------------- *)
(* Bytes                                                                     *)
(* ------------------------------------------------------------------------- *)

Lemma zlen_lset1 : forall (l : list Z) i b, 0 <= i < zlen l -> zlen (lset1 l i b) = zlen l.
Proof.
  intros l i b H. unfold lset1, lput, zlen in *. rewrite !length_app, length_firstn, length_skipn. cbn [length]. lia.
Qed.

Lemma ug_upd_mid : forall {X} (pre post : list X) y v, upd (pre ++ y :: post) (length pre) v = pre ++ v :: post.
Proof. induction pre as [|z pre IH]; intros post y v; cbn; [reflexivity| rewrite IH; reflexivity]. Qed.

Lemma gz_bytes_lset1 : forall (l : list Z) i b, 0 <= i < zlen l ->
  gz_bytes (lset1 l i b) = upd (gz_bytes l) (Z.to_nat i) (Z_to_bv 8 b).
Proof.
  intros l i b H. unfold zlen in H.
  destruct (nth_error_split l (Z.to_nat i) (nth (Z.to_nat i) l 0)) as (pre & post & E & Hl).
  { apply nth_error_nth'. lia. }
  unfold lset1, lput, gz_bytes. rewrite E. rewrite <- Hl.
  rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r.
  cbn [length]. rewrite skipn_app, skipn_all2 by lia.
  replace (length pre + 1 - length pre)%nat with 1%nat by lia. cbn [skipn app].
  rewrite !map_app. cbn [map].
  replace (length pre) with (length (map (Z_to_bv 8) pre)) by apply length_map.
  rewrite ug_upd_mid. reflexivity.
Qed.

Lemma byte_land255 : forall c, Z_to_bv 8 (Z.land c 255) = Z_to_bv 8 c.
Proof.
  intros c. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with 256.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2 ^ 8) with 256. apply Z.mod_mod. lia.
Qed.

Lemma ug_land255_range : forall c, 0 <= Z.land c 255 < 256.
Proof. intros c. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. change (2 ^ 8) with 256. apply Z.mod_pos_bound. lia. Qed.

(** out's bytes stay bytes (er_api's last conjunct) when one is set to a byte. *)
Lemma ug_forall_lset1 : forall (P : Z -> Prop) (l : list Z) i b, Forall P l -> P b -> Forall P (lset1 l i b).
Proof.
  intros P l i b H Hb. unfold lset1, lput. apply Forall_app. split.
  - rewrite <- (firstn_skipn (Z.to_nat i) l) in H. apply Forall_app in H. exact (proj1 H).
  - apply Forall_app. split; [constructor; [exact Hb| constructor]|].
    rewrite <- (firstn_skipn (Z.to_nat i + length [b]) l) in H. apply Forall_app in H. exact (proj2 H).
Qed.

(* ------------------------------------------------------------------------- *)
(* The handle after a push                                                   *)
(* ------------------------------------------------------------------------- *)

Section Rec.
Context {ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Variable addr : ptr -> Z.

Ltac ug_rec g :=
  destruct g as [gself [gh gn gp] gmode gfd gpath gsize gwant gin [gop god] gdirect gjunk ghow gagain gstart geof
                 gpast glevel gstrategy greset gskip gseek gerr gmsg [gsrc gain gnout gaout gz]];
  cbn [ug_e ug_i set_pos set_have set_xnext set_x set_outb set_out set_past b_ptr b_data g_self g_x g_mode g_fd
       g_path g_size g_want g_in g_out g_direct g_junk g_how g_again g_start g_eof g_past g_level g_strategy g_reset
       g_skip g_seek g_err g_msg g_strm s_src s_ain s_nout s_aout s_z x_have x_next x_pos msg_ok] in *.

Lemma ug_e_ok : forall c (g : G), gz_ok g -> g_mode g = GZ_READ -> g_size g <> 0 -> - POS_MAX < x_pos (g_x g) ->
  gz_ok (ug_e c g).
Proof.
  intros c g H Hm Hs Hp. unfold gz_ok, out_live in *. ug_rec g.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & Hag).
  refine (conj _ (conj _ (conj _ (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj _ (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj H21
         (conj H22 (conj _ (conj H24 (conj H25 Hag))))))))))))))))))))))))); [lia| lia| unfold POS_MAX in *; lia| unfold in_int; lia|].
  intros Hol. specialize (H23 Hol).
  assert (E2 : (if gmode =? GZ_READ then 2 else 1) = 2) by (rewrite Hm; reflexivity). rewrite E2 in H23 |- *.
  rewrite zlen_lset1 by lia. exact H23.
Qed.

Lemma ug_i_ok : forall c (g : G), gz_ok g -> gz_er (Some g) -> g_mode g = GZ_READ ->
  0 < x_have (g_x g) < g_size g * 2 -> - POS_MAX < x_pos (g_x g) -> gz_ok (ug_i c g).
Proof.
  intros c g H Her Hm Hh Hp. destruct (Her g eq_refl Hm) as (_ & _ & _ & _ & E5 & E6 & E7 & _).
  unfold gz_ok, out_live in *. ug_rec g.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 &
                 H19 & H20 & H21 & H22 & H23 & H24 & H25 & Hag).
  specialize (E5 ltac:(lia)).
  refine (conj _ (conj _ (conj _ (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
         (conj _ (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj H20 (conj H21
         (conj H22 (conj _ (conj H24 (conj H25 Hag))))))))))))))))))))))))); [lia| lia| unfold POS_MAX in *; lia| unfold in_int; lia|].
  intros Hol. specialize (H23 Hol).
  assert (E2 : (if gmode =? GZ_READ then 2 else 1) = 2) by (rewrite Hm; reflexivity). rewrite E2 in H23 |- *.
  rewrite zlen_lset1 by lia. exact H23.
Qed.

Lemma ug_e_er : forall c (g : G), gz_er (Some g) -> g_mode g = GZ_READ -> g_size g <> 0 -> gz_er (Some (ug_e c g)).
Proof.
  intros c g H Hm Hs g1 E _. injection E as <-.
  destruct (H g eq_refl Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14).
  clear H. ug_rec g.
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj _ (conj H6 (conj H7 (conj H8 (conj H9
         (conj H10 (conj H11 (conj H12 (conj _ H14))))))))))))); [intros _; lia|].
  apply ug_forall_lset1; [exact H13| apply ug_land255_range].
Qed.

Lemma ug_i_er : forall c (g : G), gz_er (Some g) -> g_mode g = GZ_READ -> x_have (g_x g) <> 0 ->
  gz_er (Some (ug_i c g)).
Proof.
  intros c g H Hm Hh g1 E _. injection E as <-.
  destruct (H g eq_refl Hm) as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14).
  clear H. ug_rec g.
  specialize (H5 Hh).
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj _ (conj H6 (conj H7 (conj H8 (conj H9
         (conj H10 (conj H11 (conj H12 (conj _ H14))))))))))))); [intros _; lia|].
  apply ug_forall_lset1; [exact H13| apply ug_land255_range].
Qed.

Lemma ug_e_fields : forall c (g : G) inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ ->
  gz_fields addr (ug_e c g) inp outp (outp + (g_size g * 2 - 1)) start skip ni no how eof 0 rst ao.
Proof.
  intros c g inp outp nxt start skip ni no how eof past rst ao H Hm.
  unfold gz_fields, out_live, comp_live in *. ug_rec g.
  destruct H as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  refine (conj F1 (conj F2 (conj _ (conj _ (conj (fun Hn => False_ind _ (Hn Hm)) (conj F6 (conj F7 F8))))))).
  - intros _ _. reflexivity.
  - intros Hm'. destruct (F4 Hm') as (E1 & E2 & E3 & _). exact (conj E1 (conj E2 (conj E3 eq_refl))).
Qed.

Lemma ug_i_fields : forall c (g : G) inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao -> g_mode g = GZ_READ -> g_size g <> 0 ->
  x_have (g_x g) <> 0 ->
  gz_fields addr (ug_i c g) inp outp (nxt - 1) start skip ni no how eof 0 rst ao.
Proof.
  intros c g inp outp nxt start skip ni no how eof past rst ao H Hm Hs Hh.
  unfold gz_fields, out_live, comp_live in *. ug_rec g.
  destruct H as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  refine (conj F1 (conj F2 (conj _ (conj _ (conj (fun Hn => False_ind _ (Hn Hm)) (conj F6 (conj F7 F8))))))).
  - intros _ _. rewrite (F3 (conj Hs (or_introl Hm)) (fun _ => Hh)). lia.
  - intros Hm'. destruct (F4 Hm') as (E1 & E2 & E3 & _). exact (conj E1 (conj E2 (conj E3 eq_refl))).
Qed.

Lemma ug_e_mode : forall c (g : G), g_mode (ug_e c g) = g_mode g.
Proof. reflexivity. Qed.

Lemma ug_i_mode : forall c (g : G), g_mode (ug_i c g) = g_mode g.
Proof. reflexivity. Qed.

End Rec.

(* ------------------------------------------------------------------------- *)
(* The relation after writes in the head and in out                          *)
(* ------------------------------------------------------------------------- *)

Lemma ug_forall_perm : forall {T} (P : T -> Prop) l l', Permutation l l' -> Forall P l -> Forall P l'.
Proof.
  intros T P l l' Hp H. rewrite Forall_forall in H |- *. intros x Hx. apply H.
  eapply Permutation_in; [apply Permutation_sym; exact Hp| exact Hx].
Qed.

Lemma ug_disj_perm : forall l l', Permutation l l' -> ivs_disjoint l -> ivs_disjoint l'.
Proof.
  intros l l' Hp. induction Hp as [| x l l' Hp IH | x y l | l l' l'' H1 IH1 H2 IH2]; cbn [ivs_disjoint].
  - tauto.
  - intros [Hx Hl]. split; [eapply ug_forall_perm; [exact Hp| exact Hx]| exact (IH Hl)].
  - intros [Hy [Hx Hl]]. inversion Hy as [|y' l0 Hyx Hyl]; subst. cbv beta in Hyx.
    split; [constructor; [cbv beta; lia| exact Hx]|]. split; [exact Hyl| exact Hl].
  - intros H. exact (IH2 (IH1 H)).
Qed.

Section URel.
Variable segs : list Segment.
Context {ptr DS IS : Type}.
Variable addr : ptr -> Z.
Variable zrd : bool -> (word -> option byte) -> Z -> DS -> Prop.
Variable zri : (word -> option byte) -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Local Notation G := (gzst ptr DS IS).
Local Notation mem := (word -> option byte).
Local Notation fp := (fp_of addr).
Local Notation gzfp := (gz_fp addr dblocks iblocks).

Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono segs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono segs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp (iblocks i)) ->
  zri m' S i.

(** What a read handle owns besides its state block and out. *)
Definition ug_rest (g : G) : list (ptr * Z) :=
  buf_allocs (g_in g) ++ (fst (g_path g), zlen (snd (g_path g)) + 1) :: msg_allocs g ++ z_allocs dblocks iblocks g.

Lemma ug_owned_perm : forall (g : G) op, g_size g <> 0 -> b_ptr (g_out g) = Some op ->
  Permutation (gz_owned dblocks iblocks g) ((op, zlen (b_data (g_out g))) :: ug_rest g).
Proof.
  intros g op Hs Ho. unfold gz_owned, ug_rest, msg_allocs.
  replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hs).
  assert (Eb : buf_allocs (g_out g) = [(op, zlen (b_data (g_out g)))]) by (unfold buf_allocs; rewrite Ho; reflexivity).
  rewrite Eb. rewrite <- app_assoc. cbn [app]. apply Permutation_sym. apply Permutation_middle.
Qed.

Lemma ug_fp_perm : forall (g : G) op, g_size g <> 0 -> b_ptr (g_out g) = Some op ->
  Permutation (gzfp g) ((addr (g_self g), addr (g_self g) + GZ_STATE_SIZE)
                        :: (addr op, addr op + zlen (b_data (g_out g))) :: fp (ug_rest g)).
Proof.
  intros g op Hs Ho. unfold gz_fp, gz_allocs, fp_of. cbn [map fst snd]. apply perm_skip.
  pose proof (Permutation_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) (ug_owned_perm g op Hs Ho)) as P.
  cbn [map fst snd] in P. exact P.
Qed.

(** The head and out miss each other and everything else the handle owns. *)
Lemma ug_push_sep : forall (g : G) op, g_size g <> 0 -> b_ptr (g_out g) = Some op -> ivs_disjoint (gzfp g) ->
  (addr (g_self g) + GZ_STATE_SIZE <= addr op \/ addr op + zlen (b_data (g_out g)) <= addr (g_self g))
  /\ forall iv, In iv (fp (ug_rest g)) ->
       disjoint_from [(addr (g_self g), addr (g_self g) + 136); (addr op, addr op + zlen (b_data (g_out g)))]
         (fst iv) (snd iv - fst iv).
Proof.
  intros g op Hs Ho Hd. pose proof (ug_disj_perm _ _ (ug_fp_perm g op Hs Ho) Hd) as D.
  cbn [ivs_disjoint] in D. destruct D as (D1 & D2 & _).
  rewrite Forall_forall in D1, D2. split.
  - specialize (D1 _ (or_introl eq_refl)). cbv beta in D1. cbn [fst snd] in D1. lia.
  - intros iv Hin. specialize (D1 iv (or_intror Hin)). specialize (D2 iv Hin).
    cbv beta in D1, D2. cbn [fst snd] in D1, D2. cbn [disjoint_from]. unfold GZ_STATE_SIZE in D1.
    split; [lia| split; [lia| exact I]].
Qed.

Lemma ug_in_rest_in : forall (g : G) p, b_ptr (g_in g) = Some p -> In (p, zlen (b_data (g_in g))) (ug_rest g).
Proof. intros g p E. unfold ug_rest, buf_allocs. rewrite E. left. reflexivity. Qed.

Lemma ug_in_rest_path : forall g : G, In (fst (g_path g), zlen (snd (g_path g)) + 1) (ug_rest g).
Proof. intros g. unfold ug_rest. apply in_or_app. right. left. reflexivity. Qed.

Lemma ug_in_rest_msg : forall (g : G) p bs, g_msg g = Some (p, bs) -> In (p, zlen bs + 1) (ug_rest g).
Proof.
  intros g p bs E. unfold ug_rest, msg_allocs. apply in_or_app. right. right. apply in_or_app. left. rewrite E.
  left. reflexivity.
Qed.

Lemma ug_in_rest_z : forall (g : G) pn, In pn (z_allocs dblocks iblocks g) -> In pn (ug_rest g).
Proof. intros g pn H. unfold ug_rest. apply in_or_app. right. right. apply in_or_app. right. exact H. Qed.

(** After writes in the head and in out, the handle is the model's [g'] if the new head cells are [g']'s, out
    holds [g']'s bytes, and [g'] differs from [g] only in fields the head holds and in out's bytes. *)
Lemma ug_rel_push : forall (m m' : mem) (g g' : G) nxt' inp outp start skip ni no ti to how eof past' rst ao
                           pad0 pad1 p1 p2 nxt past op,
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem segs addr dblocks iblocks m g inp outp ni ->
  rw_cells segs m (addr (g_self g) + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2) ->
  gz_zstate segs zrd zri d_tin d_tout i_tin i_tout m (addr (g_self g) + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gzfp g) -> Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gzfp g) ->
  g_size g <> 0 -> b_ptr (g_out g) = Some op -> outp = addr op ->
  munch [(addr (g_self g), addr (g_self g) + 136); (outp, outp + zlen (b_data (g_out g)))] m m' ->
  wmono segs m m' ->
  rw_cells segs m' (addr (g_self g))
    (gz_head (x_have (g_x g')) nxt' (x_pos (g_x g')) (g_mode g') (g_fd g') (addr (fst (g_path g')))
             (g_size g') (g_want g') inp outp (g_direct g') how start eof past'
             (g_level g') (g_strategy g') rst skip (g_seek g') (g_err g') (msg_addr addr g') (pad0_14 g' pad0) pad1) ->
  u8arr segs m' outp (gz_bytes (b_data (g_out g'))) ->
  gz_fields addr g' inp outp nxt' start skip ni no how eof past' rst ao ->
  s_ain (g_strm g) = 0 ->
  g_self g' = g_self g -> g_in g' = g_in g -> b_ptr (g_out g') = b_ptr (g_out g) ->
  zlen (b_data (g_out g')) = zlen (b_data (g_out g)) -> g_path g' = g_path g -> g_msg g' = g_msg g ->
  g_strm g' = g_strm g -> g_size g' = g_size g -> g_mode g' = g_mode g ->
  gz_rel segs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks m' (addr (g_self g)) g'.
Proof.
  intros m m' g g' nxt' inp outp start skip ni no ti to how eof past' rst ao pad0 pad1 p1 p2 nxt past op
         Hf Hmem Hzs Hz Hdisj Hrng Hs Ho Eop MU WM GH' Hout' Hf' Eain Eself Ein Eout Elen Epath Emsg Estrm Esize Emode.
  assert (Efp : gzfp g' = gzfp g).
  { unfold gz_fp, gz_allocs, gz_owned, z_allocs, buf_allocs.
    rewrite Eself, Ein, Eout, Elen, Epath, Emsg, Estrm, Esize. reflexivity. }
  destruct (ug_push_sep g op Hs Ho Hdisj) as [DO DR]. rewrite <- Eop in DO, DR.
  set (W := [(addr (g_self g), addr (g_self g) + 136); (outp, outp + zlen (b_data (g_out g)))]) in *.
  assert (DRp : forall pn, In pn (ug_rest g) -> disjoint_from W (addr (fst pn)) (snd pn)).
  { intros pn Hpn. pose proof (DR _ (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn)) _ _ Hpn)) as D.
    cbn [fst snd] in D. replace (addr (fst pn) + snd pn - addr (fst pn)) with (snd pn) in D by lia. exact D. }
  assert (DS0 : forall x n, addr (g_self g) + GZ_OFF_STRM <= x -> x + n <= addr (g_self g) + GZ_STATE_SIZE ->
            disjoint_from W x n).
  { intros x n H1 H2. unfold W. cbn [disjoint_from]. unfold GZ_STATE_SIZE, GZ_OFF_STRM in *.
    split; [lia| split; [lia| exact I]]. }
  exists nxt', inp, outp, start, skip, ni, no, ti, to, how, eof, past', rst, ao, pad0, pad1, p1, p2.
  split; [exact GH'|].
  split.
  { rewrite Estrm. eapply rw_cells_transport; [exact Hzs| exact MU| exact WM|].
    change (Z.of_nat (cells_size (zs_head ni (s_ain (g_strm g)) ti no ao to p1 p2))) with 48.
    apply DS0; unfold GZ_OFF_STRM, GZ_STATE_SIZE; lia. }
  split; [exact Hf'|].
  split.
  { destruct Hmem as (Hin & _ & _ & Hpath & Hmsg). destruct Hf as (Hfi & _).
    split; [|split; [intros _; exact Hout'| split; [|split]]].
    - intros Hs'. rewrite Esize in Hs'. rewrite Ein. destruct (Hfi Hs') as (p & Ep & ->).
      eapply u8arr_transport; [exact (Hin Hs')| exact MU| exact WM|].
      unfold gz_bytes. rewrite length_map. exact (DRp _ (ug_in_rest_in g p Ep)).
    - rewrite Estrm, Eain. intros Hc. exfalso. apply Hc. reflexivity.
    - rewrite Epath. eapply u8arr_transport; [exact Hpath| exact MU| exact WM|].
      unfold gz_bytes. rewrite length_map. pose proof (DRp _ (ug_in_rest_path g)) as D. cbn [fst snd] in D.
      rewrite length_app. cbn [length]. unfold zlen in D. replace (Z.of_nat (length (snd (g_path g)) + 1))
        with (Z.of_nat (length (snd (g_path g))) + 1) by lia. exact D.
    - intros p bs Em. rewrite Emsg in Em. eapply u8arr_transport; [exact (Hmsg p bs Em)| exact MU| exact WM|].
      unfold gz_bytes. rewrite length_map. pose proof (DRp _ (ug_in_rest_msg g p bs Em)) as D. cbn [fst snd] in D.
      rewrite length_app. cbn [length]. unfold zlen in D. replace (Z.of_nat (length bs + 1))
        with (Z.of_nat (length bs) + 1) by lia. exact D. }
  split.
  { unfold gz_zstate in Hz |- *. rewrite Estrm.
    assert (Hzsep : forall l, (forall pn, In pn l -> In pn (z_allocs dblocks iblocks g)) ->
              Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp l)).
    { intros l Hl. apply Forall_forall. intros iv Hiv. apply DR.
      unfold fp_of in Hiv |- *. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
      apply (in_map (fun pn => (addr (fst pn), addr (fst pn) + snd pn))). apply ug_in_rest_z. apply Hl. exact Hpn. }
    destruct (s_z (g_strm g)) as [|d|i] eqn:Ezz.
    - destruct Hz as [j Hj]. exists j. eapply rw_cells_transport; [exact Hj| exact MU| exact WM|].
      change (Z.of_nat (cells_size [CB 64 j])) with 64.
      apply DS0; unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB; lia.
    - destruct Hz as (Hd & Eti & Eto). split; [|split; assumption].
      (* zrd's flag: both heads hold one reset word, the mode is kept *)
      assert (El : gz_live g' = gz_live g) by (eapply gz_live_fields; [exact Hf| exact Hf'| exact Emode]).
      rewrite El.
      eapply zrd_frame; [exact Hd| exact MU| exact WM| |].
      + apply DS0; unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB, ZSTREAM_SIZE; lia.
      + apply Hzsep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn.
    - destruct Hz as (Hi & Eti & Eto). split; [|split; assumption].
      eapply zri_frame; [exact Hi| exact MU| exact WM| |].
      + apply DS0; unfold GZ_OFF_STRM, GZ_STATE_SIZE, ZSTREAM_PUB, ZSTREAM_SIZE; lia.
      + apply Hzsep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn. }
  rewrite Efp. split; [exact Hdisj| exact Hrng].
Qed.

End URel.
