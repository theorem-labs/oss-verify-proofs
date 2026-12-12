(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflSafeB1.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import BuildTreeModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RefDeflSafeB1 () := KReplay.lz_vm "##_kI47Corelib4Init9Datatypes3nat00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z6ZIface3arr!tF,7Numbers7BinNums1Z00C!td15Logic8eq_ind_rI!tcp<DeflateState=d!s3%_state!uvs>BuildTreeModel6bt_upd!w&x7arr_set!t'x6wrap16K!x2?1I!x272eq00!z2<4prod!sF?bool00C56Stdlib6ZArith6BinInt1Z3ltbC!y3}8sd_elemsC!to<negb!tm=eq!tm~e4Freq!t-q5Trees@build_tree_loop1!t3w9depth!zqu!t+%8heap!t'u!wF0<set_!t6$len!xs=add!tS~;ds!tR+!}V@2!sD=8positive03K!}aA1!#4j|g!#4jy5wrap8K!#4K:1!#8@~l<bt_!{Nz!t82;b!zJ&!t7~!t71len!t7~el7bt_!#58t!t32?bt_!}}0!}`}7set_L!vS~odel:!uF&L!~l/!#Cp62!#:r;7nat_in!#@5x4p!#D:/!}C-3and!#>%=2le!#4oF!#5<G1!t4>t!#58|!yut=RefDeflSafeB17zone_ok!#Bf9x!#F[r!#>j83!#IA73not!#7%9x01!zhA1K!yE<!x7=8leb_spec!#E2;8BoolSpec!#E6?eb!vSw:pqdownheap!tJ=sub!yE~1?!tR,_zone!#5P~!#@2%!#8}~l7!#:6%!#@P<list01I4!w7&9micromega:ZM!s1';!wL%!tk$!#K_>!sr$0K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!wg8!sp22K!urA!#4i<6option!xV8!ut35!sJF3!wk<8B!sJ&!sH6!{@-CZ!sT$Checker_sound!uT=bool01!sxA=!sx0C!zp<4f!#?4s!#TU1!#CG%!#9q76!#\4$!xZE4!#G]~l;!#E?,".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition live (hl hm i : Z) : Prop := (1 <= i <= hl) \/ (hm <= i < 573).

Definition zone_ok (HP : arr) (hl hm : Z) (V : Z -> Prop) : Prop :=
  exists pos : Z -> Z,
    (forall i, live hl hm i -> V (arr_get HP i) /\ pos (arr_get HP i) = i)
    /\ (forall u, V u -> live hl hm (pos u) /\ arr_get HP (pos u) = u).

Definition zone_hole (HP : arr) (hl hm : Z) (V : Z -> Prop) (k v : Z) : Prop :=
  exists pos : Z -> Z,
    1 <= k <= hl /\ V v
    /\ (forall i, live hl hm i -> i <> k -> V (arr_get HP i) /\ pos (arr_get HP i) = i /\ arr_get HP i <> v)
    /\ (forall u, V u -> u <> v -> live hl hm (pos u) /\ pos u <> k /\ arr_get HP (pos u) = u).

Lemma zone_ok_inj : forall HP hl hm V i j,
  zone_ok HP hl hm V -> live hl hm i -> live hl hm j -> arr_get HP i = arr_get HP j -> i = j.
Proof.
  intros HP hl hm V i j [pos [A B]] Hi Hj E.
  destruct (A i Hi) as [_ Pi]. destruct (A j Hj) as [_ Pj]. rewrite E in Pi. congruence.
Qed.

Lemma zone_ok_mem : forall HP hl hm V i, zone_ok HP hl hm V -> live hl hm i -> V (arr_get HP i).
Proof. intros HP hl hm V i [pos [A B]] Hi. exact (proj1 (A i Hi)). Qed.

Local Ltac inb_true k HP :=
  replace ((0 <=? k) && (k <? arr_len HP)) with true
    by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).

Lemma zone_open : forall HP hl hm V k,
  zone_ok HP hl hm V -> 1 <= k <= hl -> zone_hole HP hl hm V k (arr_get HP k).
Proof.
  intros HP hl hm V k [pos [A B]] Hk. exists pos.
  assert (Lk : live hl hm k) by (left; lia).
  destruct (A k Lk) as [Vk Pk].
  split; [exact Hk|]. split; [exact Vk|]. split.
  - intros i Hi Nik. destruct (A i Hi) as [Vi Pi]. split; [exact Vi|]. split; [exact Pi|].
    intros E. rewrite E, Pk in Pi. exact (Nik (eq_sym Pi)).
  - intros u Hu Nu. destruct (B u Hu) as [L E]. split; [exact L|]. split; [|exact E].
    intros Ek. apply Nu. rewrite <- E, Ek. reflexivity.
Qed.

Lemma zone_move : forall HP hl hm V k v j,
  zone_hole HP hl hm V k v -> 1 <= j <= hl -> j <> k -> 0 <= k < arr_len HP ->
  zone_hole (arr_set HP k (arr_get HP j)) hl hm V j v.
Proof.
  intros HP hl hm V k v j [pos (Hk & Hv & A & B)] Hj Njk HkL.
  assert (Lj : live hl hm j) by (left; lia).
  destruct (A j Lj Njk) as (Vj & Pj & Nvj).
  exists (fun u => if Z.eq_dec u (arr_get HP j) then k else pos u).
  split; [exact Hj|]. split; [exact Hv|]. split.
  - intros i Hi Nij. rewrite arr_get_set. unfold arr_inb.
    destruct (Z.eqb_spec k i) as [<-|Nki].
    + inb_true k HP. cbn [andb]. split; [exact Vj|]. split; [|exact Nvj]. destruct (Z.eq_dec _ _); [reflexivity | congruence].
    + cbn [andb]. destruct (A i Hi ltac:(lia)) as (Vi & Pi & Nvi). split; [exact Vi|]. split; [|exact Nvi].
      destruct (Z.eq_dec (arr_get HP i) (arr_get HP j)) as [E|NE]; [|exact Pi].
      exfalso. rewrite E, Pj in Pi. exact (Nij (eq_sym Pi)).
  - intros u Hu Nu. destruct (B u Hu Nu) as (Lu & Nuk & Eu).
    destruct (Z.eq_dec u (arr_get HP j)) as [E|NE].
    + split; [left; lia|]. split; [congruence|]. rewrite arr_get_set. unfold arr_inb. rewrite Z.eqb_refl.
      inb_true k HP. symmetry. exact E.
    + split; [exact Lu|]. split.
      * intros Ej. apply NE. rewrite <- Eu, Ej. reflexivity.
      * rewrite arr_get_set. unfold arr_inb. destruct (Z.eqb_spec k (pos u)) as [Ek|Nk]; [exfalso; exact (Nuk (eq_sym Ek))|]. cbn [andb]. exact Eu.
Qed.

Lemma zone_close : forall HP hl hm V k v,
  zone_hole HP hl hm V k v -> 0 <= k < arr_len HP -> zone_ok (arr_set HP k v) hl hm V.
Proof.
  intros HP hl hm V k v [pos (Hk & Hv & A & B)] HkL.
  exists (fun u => if Z.eq_dec u v then k else pos u). split.
  - intros i Hi. rewrite arr_get_set. unfold arr_inb.
    destruct (Z.eqb_spec k i) as [<-|Nki].
    + inb_true k HP. cbn [andb]. split; [exact Hv|]. destruct (Z.eq_dec v v); [reflexivity | congruence].
    + cbn [andb]. destruct (A i Hi ltac:(lia)) as (Vi & Pi & Nvi). split; [exact Vi|].
      destruct (Z.eq_dec (arr_get HP i) v) as [E|NE]; [exfalso; exact (Nvi E) | exact Pi].
  - intros u Hu. destruct (Z.eq_dec u v) as [->|NE].
    + split; [left; lia|]. rewrite arr_get_set. unfold arr_inb. rewrite Z.eqb_refl. inb_true k HP. reflexivity.
    + destruct (B u Hu NE) as (Lu & Nuk & Eu).
      split; [exact Lu|]. rewrite arr_get_set. unfold arr_inb.
      destruct (Z.eqb_spec k (pos u)) as [Ek|Nk]; [exfalso; exact (Nuk (eq_sym Ek))|]. cbn [andb]. exact Eu.
Qed.

Lemma ds_heap_heap_set : forall s i v, ds_heap (heap_set s i v) = arr_set (ds_heap s) i v.
Proof. intros s i v. rewrite heap_set_shape, ds_heap_set_heap. reflexivity. Qed.
Lemma ds_heap_len_heap_set : forall s i v, ds_heap_len (heap_set s i v) = ds_heap_len s.
Proof. intros s i v. rewrite heap_set_shape, sh_heap_len. reflexivity. Qed.

Lemma pqdownheap_loop_zone : forall f s t v k j s' k' hm V,
  pqdownheap_loop f s t v k j = (s', k') ->
  zone_hole (ds_heap s) (ds_heap_len s) hm V k v -> j = 2 * k ->
  arr_len (ds_heap s) = 573 -> ds_heap_len s <= 572 ->
  zone_hole (ds_heap s') (ds_heap_len s) hm V k' v /\ 1 <= k' <= ds_heap_len s
  /\ (forall i, ~ (1 <= i <= ds_heap_len s) -> arr_get (ds_heap s') i = arr_get (ds_heap s) i)
  /\ ds_heap_len s' = ds_heap_len s /\ arr_len (ds_heap s') = 573.
Proof.
  induction f as [|f IH]; intros s t v k j s' k' hm V H HZ Hj HL Hhl.
  - rewrite pqdownheap_loop_0 in H. injection H as <- <-.
    pose proof HZ as [pos (Hk & _)]. split; [exact HZ|]. split; [exact Hk|]. split; [intros; reflexivity|]. split; [reflexivity | exact HL].
  - rewrite pqdownheap_loop_S in H. pose proof HZ as [pos (Hk & _)].
    destruct (Z.leb_spec j (ds_heap_len s)) as [Cj|Cj]; [| injection H as <- <-; split; [exact HZ|]; split; [exact Hk|]; split; [intros; reflexivity|]; split; [reflexivity | exact HL]].
    cbv zeta in H.
    set (j' := if (j <? ds_heap_len s) && smaller s t (heap_get s (j + 1)) (heap_get s j) then j + 1 else j) in H.
    assert (Hj' : j <= j' <= ds_heap_len s /\ j' <= j + 1).
    { subst j'. destruct (Z.ltb_spec j (ds_heap_len s)); cbn [andb]; [destruct (smaller s t (heap_get s (j + 1)) (heap_get s j))|]; lia. }
    destruct (smaller s t v (heap_get s j')).
    + injection H as <- <-. split; [exact HZ|]. split; [exact Hk|]. split; [intros; reflexivity|]. split; [reflexivity | exact HL].
    + assert (HZ1 : zone_hole (ds_heap (heap_set s k (heap_get s j'))) (ds_heap_len s) hm V j' v).
      { rewrite ds_heap_heap_set. unfold heap_get. apply (zone_move _ _ _ _ _ _ _ HZ); lia. }
      assert (L1 : arr_len (ds_heap (heap_set s k (heap_get s j'))) = 573) by (rewrite ds_heap_heap_set, arr_len_set; exact HL).
      pose proof (IH (heap_set s k (heap_get s j')) t v j' (Z.shiftl j' 1) s' k' hm V H) as IH'.
      rewrite ds_heap_len_heap_set in IH'.
      destruct (IH' HZ1 ltac:(rewrite Z.shiftl_mul_pow2 by lia; lia) L1 Hhl) as (Z1 & K1 & O1 & E1 & L2).
      split; [exact Z1|]. split; [lia|]. split; [| split; [exact E1 | exact L2]].
      intros i Hi. rewrite (O1 i Hi). rewrite ds_heap_heap_set. rewrite arr_get_set.
      destruct (Z.eqb_spec k i) as [<-|Nki]; [exfalso; lia|]. reflexivity.
Qed.

Lemma pqdownheap_zone : forall s t k hm V,
  zone_ok (ds_heap s) (ds_heap_len s) hm V -> 1 <= k <= ds_heap_len s ->
  arr_len (ds_heap s) = 573 -> ds_heap_len s <= 572 ->
  zone_ok (ds_heap (pqdownheap s t k)) (ds_heap_len s) hm V
  /\ (forall i, ~ (1 <= i <= ds_heap_len s) -> arr_get (ds_heap (pqdownheap s t k)) i = arr_get (ds_heap s) i)
  /\ ds_heap_len (pqdownheap s t k) = ds_heap_len s /\ arr_len (ds_heap (pqdownheap s t k)) = 573
  /\ pqdownheap s t k = set_heap s (ds_heap (pqdownheap s t k)).
Proof.
  intros s t k hm V HZ Hk HL Hhl. unfold pqdownheap.
  destruct (pqdownheap_loop 32 s t (heap_get s k) k (Z.shiftl k 1)) as [s' k'] eqn:E.
  pose proof (zone_open _ _ _ _ _ HZ Hk) as HZ0. unfold heap_get in E.
  destruct (pqdownheap_loop_zone 32 s t _ k _ s' k' hm V E HZ0 ltac:(rewrite Z.shiftl_mul_pow2 by lia; lia) HL Hhl)
    as (Z1 & K1 & O1 & E1 & L1).
  rewrite ds_heap_heap_set, ds_heap_len_heap_set.
  split; [apply (zone_close _ _ _ _ _ _ Z1); lia|].
  split.
  { intros i Hi. rewrite arr_get_set. destruct (Z.eqb_spec k' i) as [<-|N]; [exfalso; lia|]. cbn [andb]. apply O1. exact Hi. }
  split; [exact E1|]. split; [rewrite arr_len_set; exact L1|].
  rewrite (pqdownheap_loop_shape _ _ _ _ _ _ _ _ E) at 1. rewrite heap_set_shape, set_heap_twice, ds_heap_set_heap. reflexivity.
Qed.

Lemma zone_ok_ext : forall HP hl hm (V V' : Z -> Prop),
  (forall u, V u <-> V' u) -> zone_ok HP hl hm V -> zone_ok HP hl hm V'.
Proof.
  intros HP hl hm V V' HE [pos [A B]]. exists pos. split.
  - intros i Hi. destruct (A i Hi) as [Vi Pi]. split; [apply HE; exact Vi | exact Pi].
  - intros u Hu. apply B. apply HE. exact Hu.
Qed.

Lemma zone_ok_empty : forall HP, zone_ok HP 0 573 (fun _ => False).
Proof.
  intros HP. exists (fun _ => 0). split; [| intros u Hu; destruct Hu].
  intros i Hi. exfalso. unfold live in Hi. lia.
Qed.

Lemma zone_push : forall HP hl hm V x,
  zone_ok HP hl hm V -> 0 <= hl -> hl + 1 < hm -> ~ V x -> hl + 1 < arr_len HP ->
  zone_ok (arr_set HP (hl + 1) x) (hl + 1) hm (fun u => V u \/ u = x).
Proof.
  intros HP hl hm V x [pos [A B]] H0 Hh Nx HL.
  exists (fun u => if Z.eq_dec u x then hl + 1 else pos u). split.
  - intros i Hi. rewrite arr_get_set. unfold arr_inb.
    destruct (Z.eqb_spec (hl + 1) i) as [<-|Ni].
    + inb_true (hl + 1) HP. cbn [andb]. split; [right; reflexivity|]. destruct (Z.eq_dec x x); [reflexivity | congruence].
    + cbn [andb]. assert (Li : live hl hm i) by (unfold live in *; lia).
      destruct (A i Li) as [Vi Pi]. split; [left; exact Vi|].
      destruct (Z.eq_dec (arr_get HP i) x) as [E|NE]; [exfalso; apply Nx; rewrite <- E; exact Vi | exact Pi].
  - intros u [Hu | ->].
    + destruct (Z.eq_dec u x) as [->|NE]; [exfalso; exact (Nx Hu)|].
      destruct (B u Hu) as [Lu Eu]. split; [unfold live in *; lia|].
      rewrite arr_get_set. unfold arr_inb. destruct (Z.eqb_spec (hl + 1) (pos u)) as [E|N]; [exfalso; unfold live in Lu; lia|]. cbn [andb]. exact Eu.
    + destruct (Z.eq_dec x x); [|congruence]. split; [left; lia|].
      rewrite arr_get_set. unfold arr_inb. rewrite Z.eqb_refl. inb_true (hl + 1) HP. reflexivity.
Qed.

Lemma zone_ok_single : forall HP hm V u, zone_ok HP 1 hm V -> 573 <= hm -> V u -> u = arr_get HP 1.
Proof.
  intros HP hm V u [pos [A B]] Hhm Hu. destruct (B u Hu) as [Lu Eu]. unfold live in Lu.
  assert (pos u = 1) by lia. rewrite H in Eu. symmetry. exact Eu.
Qed.

Section Loops123.
Variable s : deflate_state.
Variable t : tree_id.
Local Notation U := (bt_upd s t).
Local Notation E := (sd_elems t).

Lemma elems_range : 19 <= E <= 286 /\ 2 * E + 1 <= 573 /\ 2 * E + 1 = tsize t.
Proof. destruct t; cbn; unfold L_CODES, D_CODES, BL_CODES; lia. Qed.

Definition Vscan (FC : arr) (n : Z) : Z -> Prop := fun u => 0 <= u < n /\ arr_get FC u <> 0.

Lemma loop1_step : forall f FC DL HP HL HM DP BC OL SL MC n mc,
  build_tree_loop1 (S f) (U FC DL HP HL HM DP BC OL SL MC) t E n mc =
  if n <? E then
    if negb (arr_get FC n =? 0) then
      build_tree_loop1 f (U FC DL (arr_set HP (HL + 1) n) (HL + 1) HM (arr_set DP n (wrap8 0)) BC OL SL MC) t E (n + 1) n
    else
      build_tree_loop1 f (U FC (arr_set DL n (wrap16 0)) HP HL HM DP BC OL SL MC) t E (n + 1) mc
  else (U FC DL HP HL HM DP BC OL SL MC, mc).
Proof.
  ltac2:(KReplay.run1z (kr_t_RefDeflSafeB1 ()) [] "##EGp%1p'2g0000g000OS10Q!s%$g001hS11Q11!s7%Q!s2&!s%&g002FS12g002dS13g004OS14p,1sp,1tf;g0063S15Q11f:f1g007PS16g008lS17O1O4f9f8f7f6f5f4f3f2O<S18Q!ss$9JS19g009dQ13Q11O2S1:g00:DS1;Q!s1%dS1<f2g00;AS1=p,1tO!sN$>Q!sI'<eS1?g00=CS1@g00=`S1AQ!tt-<f;f:!tU1O<S1B!sC$2O3Q17O2O1S1Cg00?@S1Df=g00@eS1Eg00BCS1Fg00C`S1GQ1Bg00EHS1Hg00EeS1IQ1BO1g00GLS1Jg00GjS1K!ts%LO2S1MQ1IQ1MO1f2O3f2Q17O3p,1tQ!uE'Q1Hf2Q1JQ!s]'Nf2O6Q1Df=f0!sP2Nf1O6n010!s#$201!xB$HOS1O!vb%Q1Bf1O4S1P!sL1!vM%Q!vV'Q1?Q!vL$HoS1QQ11f<!v%0R!tM$!vd2Q!xW&Q1Hf9!u#/Sf2O4Q1Sf8!sI&7!wy$JLS1TQ!xu&!w@+!uH4!uc'!t<0!so&;f2Q16!sj'!x44!v<7S1U!uq-000Q!v&3S1VO3i201dpB0120Q12!v[$!{?-f:f9Q1H!x%$!s=2!{55WO1S1X!v//Y!sI1!t+$9!w=$!wL2C!up&EQ1Ff0Q1If0!y??!vK&!uWCQ1VO3!uR-1Q!xR%;f1O3S1Z!s8$!t^8?Q1@f0!xu&!tj-!|^4Q1L!|_3[!vL$[!u6R1!u6;i211z!u;$1!u;%f8!u-=R!tzAHf0!we,!u-3\!u-$\!w>p!u%&Q1Hf8!y//]!u9\S!u,1f0!t|t!{h3!}9&9Q1]!#3Y$^Q1]!{b3_!{B=!uG+f0!{4p!tv5!tg%!t~&6f1Q!#3}+!ty-`!tyC!#6l5!toSg00Kg!t0-<f1!sv+O2!|t/Q1Z!|u-<Q1`!tK2Hf1!yP/af1!#5~$<Q18!sQ2af0!#8d/!ts$!#8_'Wf0O4!#5X2bO2!z%$_f1!wa$g00LA!vt7!x],!sP%>O6!z_2!#6'%!y14c!yO%3g00Mk!sT@!sO%!t$$IQ1cO1g00OTS1d!t2BO6Q1XQ!sM3!#7G2O6Q1AQ1W!sH$!t^%Q=!sY?f1O=O6Q1GQ1WQ1YO2g00Rb!sX?Q1YO=O6g00TO!t8+Q17O4g00V2!t;A!vt+!zY%Dg00WZf<O1!sp&!xW+f1f0O6Q1bO3ei222mc!z3$2i231n!s1$3i242MC!s2$4i252SL!s2$5i262O!s2%6i272B!sJ%7i282DP!s2$8i292HM!s2$9i2:2H!sV%:i2;2H!sJ%;i2<2D!s>%<i2=2F!sn%=i2>1f!s1$>o").
Qed.

Lemma loop1_spec : forall f n mc FC DL HP HL DP BC OL SL MC,
  Z.of_nat f = E - n -> 0 <= n <= E -> 0 <= HL <= n -> arr_len HP = 573 -> arr_len DL = tsize t ->
  zone_ok HP HL 573 (Vscan FC n) ->
  -1 <= mc < n -> (forall i, 0 <= i < n -> arr_get FC i <> 0 -> i <= mc) -> (0 <= mc -> arr_get FC mc <> 0) ->
  (0 < HL <-> 0 <= mc) ->
  exists HP' HL' DL' DP' mc',
    build_tree_loop1 f (U FC DL HP HL 573 DP BC OL SL MC) t E n mc = (U FC DL' HP' HL' 573 DP' BC OL SL MC, mc')
    /\ HL <= HL' <= E /\ HL' <= HL + (E - n) /\ arr_len HP' = 573 /\ arr_len DL' = tsize t
    /\ zone_ok HP' HL' 573 (Vscan FC E)
    /\ -1 <= mc' < E /\ (forall i, 0 <= i < E -> arr_get FC i <> 0 -> i <= mc') /\ (0 <= mc' -> arr_get FC mc' <> 0)
    /\ (0 < HL' <-> 0 <= mc')
    /\ (forall i, arr_get DL' i = if (n <=? i) && (i <? E) && (arr_get FC i =? 0) then 0 else arr_get DL i)
    /\ (forall i, ~ (HL < i <= HL') -> arr_get HP' i = arr_get HP i)
    /\ (forall i, 0 <= arr_get DP i < 256 -> 0 <= arr_get DP' i < 256) /\ arr_len DP' = arr_len DP.
Proof.
  induction f as [|f IH]; intros n mc FC DL HP HL DP BC OL SL MC Hf Hn HHL LHP LDL HZ Hmc Hmax Hmcz Hiff.
  - exists HP, HL, DL, DP, mc. cbn [build_tree_loop1].
    assert (n = E) by lia. subst n.
    split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [exact LHP|]. split; [exact LDL|]. split; [exact HZ|].
    split; [lia|]. split; [exact Hmax|]. split; [exact Hmcz|]. split; [exact Hiff|].
    split; [| split; [intros; reflexivity | split; [intros i Hi; exact Hi | reflexivity]]].
    intros i. destruct (Z.leb_spec E i); destruct (Z.ltb_spec i E); cbn [andb]; try reflexivity. lia.
  - rewrite loop1_step. pose proof elems_range as HE.
    replace (n <? E) with true by (symmetry; apply Z.ltb_lt; lia).
    destruct (Z.eqb_spec (arr_get FC n) 0) as [Z0|NZ]; cbn [negb].
    +
      destruct (IH (n + 1) mc FC (arr_set DL n (wrap16 0)) HP HL DP BC OL SL MC ltac:(lia) ltac:(lia) ltac:(lia) LHP
                   ltac:(rewrite arr_len_set; exact LDL)) as (HP' & HL' & DL' & DP' & mc' & EQ & REST).
      { apply (zone_ok_ext _ _ _ (Vscan FC n)); [|exact HZ]. intros u. unfold Vscan. split; [intros [A B]; split; [lia | exact B]|].
        intros [A B]. split; [|exact B]. destruct (Z.eq_dec u n) as [->|]; [exfalso; exact (B Z0) | lia]. }
      { lia. } { intros i Hi Hz. destruct (Z.eq_dec i n) as [->|]; [exfalso; exact (Hz Z0)|]. apply Hmax; [lia | exact Hz]. }
      { exact Hmcz. } { exact Hiff. }
      exists HP', HL', DL', DP', mc'. split; [exact EQ|].
      destruct REST as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12).
      split; [lia|]. split; [lia|]. split; [exact A3|]. split; [exact A4|]. split; [exact A5|].
      split; [exact A6|]. split; [exact A7|]. split; [exact A8|]. split; [exact A9|].
      split.
      { intros i. rewrite A10. rewrite arr_get_set. unfold arr_inb. rewrite LDL.
        destruct (Z.eqb_spec n i) as [<-|Nni].
        - rewrite Z0, Z.eqb_refl. replace (n <=? n) with true by (symmetry; apply Z.leb_le; lia).
          replace (n <? E) with true by (symmetry; apply Z.ltb_lt; lia).
          destruct (n + 1 <=? n) eqn:En; [apply Z.leb_le in En; lia|]. cbn [andb].
          destruct (Z.leb_spec 0 n); destruct (Z.ltb_spec n (tsize t)); cbn [andb]; try reflexivity; try lia.
          all: rewrite ?wrap16_id by lia; first [reflexivity | lia].
        - cbn [andb]. destruct (Z.leb_spec (n + 1) i); destruct (Z.leb_spec n i); cbn [andb]; try reflexivity; lia. }
      split; [exact A11 | exact A12].
    +
      assert (HLn : HL + 1 <= n + 1) by lia.
      destruct (IH (n + 1) n FC DL (arr_set HP (HL + 1) n) (HL + 1) (arr_set DP n (wrap8 0)) BC OL SL MC
                   ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite arr_len_set; exact LHP) LDL) as (HP' & HL' & DL' & DP' & mc' & EQ & REST).
      { apply (zone_ok_ext _ _ _ (fun u => Vscan FC n u \/ u = n)).
        - intros u. unfold Vscan. split.
          + intros [[A B] | ->]; [split; [lia | exact B] | split; [lia | exact NZ]].
          + intros [A B]. destruct (Z.eq_dec u n) as [->|]; [right; reflexivity | left; split; [lia | exact B]].
        - apply zone_push; [exact HZ | lia | lia | unfold Vscan; lia | lia]. }
      { lia. } { intros i Hi Hz. destruct (Z.eq_dec i n) as [->|]; [lia|]. pose proof (Hmax i ltac:(lia) Hz). lia. }
      { intros _. exact NZ. } { lia. }
      exists HP', HL', DL', DP', mc'. split; [exact EQ|].
      destruct REST as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12).
      split; [lia|]. split; [lia|]. split; [exact A3|]. split; [exact A4|]. split; [exact A5|].
      split; [exact A6|]. split; [exact A7|]. split; [exact A8|]. split; [exact A9|].
      split.
      { intros i. rewrite A10. destruct (Z.leb_spec (n + 1) i); destruct (Z.leb_spec n i); cbn [andb]; try reflexivity; try lia.
        assert (i = n) by lia. subst i. replace (n <? E) with true by (symmetry; apply Z.ltb_lt; lia).
        replace (arr_get FC n =? 0) with false by (symmetry; apply Z.eqb_neq; exact NZ). reflexivity. }
      split.
      { intros i Hi. rewrite A11 by lia. rewrite arr_get_set. destruct (Z.eqb_spec (HL + 1) i); [lia | reflexivity]. }
      destruct A12 as [A12 A13]. split; [| rewrite A13, arr_len_set; reflexivity].
      intros i Hi. apply A12. rewrite arr_get_set. destruct (_ && _); [rewrite wrap8_id; lia | exact Hi].
Qed.

Lemma loop2_step : forall f FC DL HP HL HM DP BC OL SL MC mc,
  build_tree_loop2 (S f) (U FC DL HP HL HM DP BC OL SL MC) t mc =
  if HL <? 2 then
    let node := if mc <? 2 then mc + 1 else 0 in
    let mc' := if mc <? 2 then mc + 1 else mc in
    build_tree_loop2 f
      (U (arr_set FC node (wrap16 1)) DL (arr_set HP (HL + 1) node) (HL + 1) HM (arr_set DP node (wrap8 0)) BC
         (wrap64 (OL - 1)) (if stree_has t then wrap64 (SL - stree_Len t node) else SL) MC) t mc'
  else (U FC DL HP HL HM DP BC OL SL MC, mc).
Proof.
  intros. cbn [build_tree_loop2]. autorewrite with btupd.
  destruct (HL <? 2); [|reflexivity]. destruct (mc <? 2); autorewrite with btupd; destruct (stree_has t); autorewrite with btupd; reflexivity.
Qed.

Definition ol_forced (Fl : list Z) (OL : Z) : Z := fold_left (fun acc _ => wrap64 (acc - 1)) Fl OL.
Definition sl_forced (Fl : list Z) (SL : Z) : Z :=
  if stree_has t then fold_left (fun acc f => wrap64 (acc - stree_Len t f)) Fl SL else SL.
Definition fc_forced (Fl : list Z) (FC : arr) : arr := fold_left (fun a f => arr_set a f 1) Fl FC.

Lemma loop2_spec : forall FC DL HP HL DP BC OL SL MC mc,
  0 <= HL <= E -> arr_len HP = 573 -> arr_len FC = tsize t ->
  zone_ok HP HL 573 (Vscan FC E) ->
  -1 <= mc < E -> (forall i, 0 <= i < E -> arr_get FC i <> 0 -> i <= mc) -> (0 <= mc -> arr_get FC mc <> 0) ->
  (0 < HL <-> 0 <= mc) ->
  exists Fl HP2 HL2 DP2 mc2,
    build_tree_loop2 2%nat (U FC DL HP HL 573 DP BC OL SL MC) t mc
    = (U (fc_forced Fl FC) DL HP2 HL2 573 DP2 BC (ol_forced Fl OL) (sl_forced Fl SL) MC, mc2)
    /\ 2 <= HL2 <= E /\ HL <= HL2 /\ HL2 = HL + Z.of_nat (length Fl) /\ (length Fl <= 2)%nat /\ NoDup Fl
    /\ (forall f, In f Fl -> 0 <= f < E /\ arr_get FC f = 0 /\ f <= 2)
    /\ arr_len HP2 = 573 /\ arr_len (fc_forced Fl FC) = tsize t
    /\ zone_ok HP2 HL2 573 (Vscan (fc_forced Fl FC) E)
    /\ 0 <= mc2 < E /\ (forall i, 0 <= i < E -> arr_get (fc_forced Fl FC) i <> 0 -> i <= mc2)
    /\ arr_get (fc_forced Fl FC) mc2 <> 0
    /\ (forall i, arr_get (fc_forced Fl FC) i = if existsb (Z.eqb i) Fl then 1 else arr_get FC i)
    /\ (forall i, ~ (HL < i <= HL2) -> arr_get HP2 i = arr_get HP i)
    /\ (forall i, 0 <= arr_get DP i < 256 -> 0 <= arr_get DP2 i < 256) /\ arr_len DP2 = arr_len DP.
Proof.
  intros FC DL HP HL DP BC OL SL MC mc HHL LHP LFC HZ Hmc Hmax Hmcz Hiff.
  pose proof elems_range as HE.
  assert (PUSH : forall FC0 HP0 HL0 node,
            0 <= HL0 -> HL0 + 1 <= E -> arr_len HP0 = 573 -> arr_len FC0 = tsize t ->
            zone_ok HP0 HL0 573 (Vscan FC0 E) -> 0 <= node < E -> arr_get FC0 node = 0 ->
            zone_ok (arr_set HP0 (HL0 + 1) node) (HL0 + 1) 573 (Vscan (arr_set FC0 node (wrap16 1)) E)
            /\ (forall i, arr_get (arr_set FC0 node (wrap16 1)) i = if i =? node then 1 else arr_get FC0 i)).
  { intros FC0 HP0 HL0 node H0 H1 L0 LF0 HZ0 Hnode Fz.
    assert (EG : forall i, arr_get (arr_set FC0 node (wrap16 1)) i = if i =? node then 1 else arr_get FC0 i).
    { intros i. rewrite arr_get_set. unfold arr_inb. rewrite LF0. rewrite (Z.eqb_sym node i).
      destruct (Z.eqb_spec i node) as [->|]; cbn [andb]; [|reflexivity].
      replace ((0 <=? node) && (node <? tsize t)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
      reflexivity. }
    split; [|exact EG].
    apply (zone_ok_ext _ _ _ (fun u => Vscan FC0 E u \/ u = node)).
    - intros u. unfold Vscan. rewrite EG. split.
      + intros [[A B] | ->]; [| rewrite Z.eqb_refl; split; lia]. destruct (Z.eqb_spec u node) as [->|]; [split; lia|]. split; [lia | exact B].
      + intros [A B]. destruct (Z.eqb_spec u node) as [->|]; [right; reflexivity | left]. split; [lia | exact B].
    - apply zone_push; [exact HZ0 | lia | lia | unfold Vscan; intros [A B]; exact (B Fz) | lia]. }
  rewrite loop2_step. destruct (Z.ltb_spec HL 2) as [C1|C1].
  2: {
    exists [], HP, HL, DP, mc. unfold sl_forced, ol_forced, fc_forced. cbn [fold_left length Z.of_nat existsb].
    replace (if stree_has t then SL else SL) with SL by (destruct (stree_has t); reflexivity).
    split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [constructor|].
    split; [intros f Hf; destruct Hf|]. split; [exact LHP|]. split; [exact LFC|]. split; [exact HZ|].
    split; [lia|]. split; [exact Hmax|]. split; [apply Hmcz; lia|]. split; [intros; reflexivity|].
    split; [intros; reflexivity|]. split; [intros i Hi; exact Hi | reflexivity]. }
  cbv zeta.
  set (node1 := if mc <? 2 then mc + 1 else 0). set (mc1 := if mc <? 2 then mc + 1 else mc).
  assert (Hn1 : 0 <= node1 < E /\ node1 <= 2 /\ arr_get FC node1 = 0 /\ 0 <= mc1 < E /\ node1 <= mc1
                /\ (forall i, 0 <= i < E -> arr_get FC i <> 0 -> i <= mc1) /\ (mc1 = node1 \/ arr_get FC mc1 <> 0)).
  { subst node1 mc1. destruct (Z.ltb_spec mc 2) as [Cm|Cm].
    - assert (Fz : arr_get FC (mc + 1) = 0).
      { destruct (Z.eq_dec (arr_get FC (mc + 1)) 0) as [|NZ]; [assumption|]. exfalso. pose proof (Hmax (mc + 1) ltac:(lia) NZ). lia. }
      repeat split; try lia; try (left; reflexivity). all: intros i Hi Hz; pose proof (Hmax i Hi Hz); lia.
    -
      assert (Fz : arr_get FC 0 = 0).
      { destruct (Z.eq_dec (arr_get FC 0) 0) as [|NZ]; [assumption|]. exfalso.
        assert (HL1 : HL = 1) by lia.
        assert (V0 : Vscan FC E 0) by (split; [lia | exact NZ]).
        assert (Vm : Vscan FC E mc) by (split; [lia | apply Hmcz; lia]).
        rewrite HL1 in HZ. pose proof (zone_ok_single _ _ _ _ HZ ltac:(lia) V0). pose proof (zone_ok_single _ _ _ _ HZ ltac:(lia) Vm). lia. }
      repeat split; try lia; try exact Hmax. all: right; apply Hmcz; lia. }
  destruct Hn1 as (N1a & N1b & N1c & M1a & M1b & M1c & M1d).
  destruct (PUSH FC HP HL node1 ltac:(lia) ltac:(lia) LHP LFC HZ ltac:(lia) N1c) as [HZ1 EG1].
  rewrite loop2_step. destruct (Z.ltb_spec (HL + 1) 2) as [C2|C2].
  2: {
    exists [node1], (arr_set HP (HL + 1) node1), (HL + 1), (arr_set DP node1 (wrap8 0)), mc1.
    unfold sl_forced, ol_forced, fc_forced. cbn [fold_left length Z.of_nat existsb].
    rewrite wrap16_id by lia.
    split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    split; [constructor; [intros [] | constructor]|].
    split; [intros f [<-|[]]; split; [lia | split; [exact N1c | lia]]|].
    split; [rewrite arr_len_set; exact LHP|]. split; [rewrite arr_len_set; exact LFC|].
    rewrite <- (wrap16_id 1) by lia. split; [exact HZ1|]. rewrite (wrap16_id 1) in EG1 |- * by lia.
    split; [lia|]. split.
    { intros i Hi Hz. rewrite EG1 in Hz. destruct (Z.eqb_spec i node1) as [->|]; [lia|]. exact (M1c i Hi Hz). }
    split. { rewrite EG1. destruct (Z.eqb_spec mc1 node1); [lia|]. destruct M1d as [|H]; [congruence | exact H]. }
    split. { intros i. rewrite EG1. rewrite Bool.orb_false_r. reflexivity. }
    split. { intros i Hi. rewrite arr_get_set. destruct (Z.eqb_spec (HL + 1) i); [lia | reflexivity]. }
    split; [| rewrite arr_len_set; reflexivity].
    intros i Hi. rewrite arr_get_set. destruct (_ && _); [rewrite wrap8_id; lia | exact Hi]. }

  assert (HL0 : HL = 0) by lia. assert (Hmc0 : mc = -1) by (destruct (Z_lt_le_dec mc 0); [lia | exfalso; lia]).
  assert (En1 : node1 = 0) by (subst node1; rewrite Hmc0; reflexivity).
  assert (Em1 : mc1 = 0) by (subst mc1; rewrite Hmc0; reflexivity).
  rewrite Em1. cbv zeta. cbn [Z.ltb Z.compare Z.add Pos.add].
  change (0 + 1) with 1. rewrite En1 in *.
  assert (Fz1 : arr_get (arr_set FC 0 (wrap16 1)) 1 = 0).
  { rewrite EG1. cbn [Z.eqb]. destruct (Z.eq_dec (arr_get FC 1) 0) as [|NZ]; [assumption|]. exfalso. pose proof (Hmax 1 ltac:(lia) NZ). lia. }
  destruct (PUSH (arr_set FC 0 (wrap16 1)) (arr_set HP (HL + 1) 0) (HL + 1) 1 ltac:(lia) ltac:(lia)
              ltac:(rewrite arr_len_set; exact LHP) ltac:(rewrite arr_len_set; exact LFC) HZ1 ltac:(lia) Fz1) as [HZ2 EG2].
  cbn [build_tree_loop2].
  exists [0; 1], (arr_set (arr_set HP (HL + 1) 0) (HL + 1 + 1) 1), (HL + 1 + 1), (arr_set (arr_set DP 0 (wrap8 0)) 1 (wrap8 0)), 1.
  unfold sl_forced, ol_forced, fc_forced. cbn [fold_left length Z.of_nat existsb].
  rewrite (wrap16_id 1) in HZ2, EG2, EG1, Fz1 |- * by lia.
  split. { destruct (stree_has t); reflexivity. }
  split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  split. { constructor; [intros [H|[]]; lia | constructor; [intros [] | constructor]]. }
  split. { intros f [<-|[<-|[]]]; (split; [lia | split; [| lia]]); [exact N1c|]. rewrite EG1 in Fz1. cbn in Fz1. exact Fz1. }
  split; [rewrite !arr_len_set; exact LHP|]. split; [rewrite !arr_len_set; exact LFC|].
  split; [exact HZ2|].
  split; [lia|]. split.
  { intros i Hi Hz. rewrite EG2, EG1 in Hz. destruct (Z.eqb_spec i 1); [lia|]. destruct (Z.eqb_spec i 0); [lia|]. pose proof (Hmax i Hi Hz). lia. }
  split. { rewrite EG2. cbn. lia. }
  split. { intros i. rewrite EG2, EG1. destruct (Z.eqb_spec i 0) as [E0|N0]; destruct (Z.eqb_spec i 1) as [E1|N1]; cbn [orb]; try reflexivity; lia. }
  split. { intros i Hi. rewrite !arr_get_set. destruct (Z.eqb_spec (HL + 1 + 1) i); [lia|]. destruct (Z.eqb_spec (HL + 1) i); [lia|]. reflexivity. }
  split; [| rewrite !arr_len_set; reflexivity].
  intros i Hi. rewrite !arr_get_set. destruct (_ && _); [rewrite wrap8_id; lia|]. destruct (_ && _); [rewrite wrap8_id; lia | exact Hi].
Qed.

Lemma loop3_spec : forall f n FC DL HP HL HM DP BC OL SL MC V,
  0 <= n <= HL -> HL <= 572 -> HL < HM -> arr_len HP = 573 ->
  zone_ok HP HL HM V ->
  exists HP3,
    build_tree_loop3 f (U FC DL HP HL HM DP BC OL SL MC) t n = U FC DL HP3 HL HM DP BC OL SL MC
    /\ zone_ok HP3 HL HM V /\ arr_len HP3 = 573
    /\ (forall i, ~ (1 <= i <= HL) -> arr_get HP3 i = arr_get HP i).
Proof.
  ltac2:(KReplay.run1z (kr_t_RefDeflSafeB1 ()) [] "#$C}p%1p%2p'2g0000S10g00X9Q!s-$1hS11g000OS12Q12g00XZS13Q11O1Q1!s%%2!s%$!s5+1p-0pB1000g00Z4S14g00ZOS15g008lS16f;O2Q15f;f7O2O2S17Q15f8g00GLS18g00ZkS19Q19g00[PS1:Q!s%,9Q!s@'GjS1;O1!s$1S1<!s,%=O2S1>g00\5S1?f9f8O2S1@g009JS1AQ!uN$\QS1BQ11!t`%8!t/$!sf&CO3S1Dg00]nS1Ef<f;f:f4O4S1Fg00_RS1G!uq'4Q1Ag002dS1Hg00_lS1IfBg004OS1Jp,1sp,1tf@f?f>f=!sq&9f8f7O<S1K!sC$AO4Q!sR20!sR5LO3!t=$E!sC&6O4!tM%!w@$!u@$0O2Q!u3%M!uZ%aQS1N!sL$5!uY$;O!sK$S1OQ15f0f>O2O2O1Q!v2'HoS1PQ11f2f1O3S1QQ!s5%@f1O3O3!xI%i201ipB1120!x1%RO2i213HP3pB0121O2!sO%!s+;i221V!sg$2i232MC!s2$3i242SL!s2$4i252O!s2%5i262B!sJ%6i272DP!s2$7i282HM!s2$8i292H!sV%9i2:2H!sJ%:i2;2D!s>%;i2<2F!sn%<i2=1n!s1$=S1Si2>1f!u2$>!{<-!{PJQ17Q1>Q1@Q1DQ!y7$ajS1T!y7/Q1HQ1Ig00bDS1UQ!xe/!xD$RO2!vX%f=g00bcS1V!s\'!y,,!yW4f6O<S1WQ1W!y0+!sF%5O4S1X!y33=!y3+Y!s;$!y-%!xw&=!xw%S1Z!sZ'!xf$?!xu%[Q1[!xl'!xg%S1\O2S1]O2S1^g00KgS1_!u#$WO2Q1VQ1XQ1]f0!s1$YQ1\f!vU%ZQ1_!s/$[!ui$!sv$0120O4O4!{6,HQ1IQ1UQ1W!{w%O4!u[&^O2eO4i2?2HZ!s_$?i2@3LHP!s3$@i2A3Hlm!s3$Ai2B3HHL!s3$Bi2C2Hn!s2$C!s+$!w7%!zo%4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=Q10Q1S!yGgc>!}T+@O2g00c`S1`!}k/@O2Q1?f@!s7'!sL$dDS1a!sI/O3Q!s7-A!sK$:DS1bQ!st1B!st%B!st,Q!#5$0!wI$bQ1Hf2Q1IfGg00daS1c!zN/DfCfBfA!#51-O<S1d!sC$EO3p,1tg00f@S1efE!t9,O4Q1dn010!s#$20!v0$!s}10!s}5f!#5T,Af@f:!yD&M!{25B!#5'-Q!#4r'D!#4r-!#4m-g!}4'O2f1!vE/CO2!th/!ue4f:O<S1hQ1Hg00f]f0!uq%f@f:g002FS1iQ11f!tU%Eg00hIS1j!sy/E!vd5O<O1!uZ$;O4i2D1z!tj$DQ1iQ12fB!wi$Ef0!s[$!sI$E1a!sI$Ef5Q1jQ1dO1S1kg00ilS1l!wuCmO6g00EeS1n!sa&og00OTS1p!saCqO6Q!uX/!#9\/F!#=}$Ff!w'$!u:%p-0!{q%g00kQS1rg00l1S1sO1g00l]S1tQ!s3&m=!sM%m[Q11f2O2f1g00n9!|p$O4S1ug00nWS1v!s8$g00o5S1wg00oYS1x!s;&10DS1yg010cS1zQ1zg011CS1{g011cS1|Q!sQ&Q1yQ!sG$Q!sB$2GS1}!tO$132S1~!u+$!z~'S20g013US21g014<S2!~E%;O2S23O4g014_S24O7S25g015?S26Q1zO1Q1w!t?:5aS27!sB:6E!s?7f4O6Q!u79Q!u2$Q23Q21Q!tk&9!u3+8O4Q!tk%9O7S2:Q!tk'!tO9Q25Q29O7O8O8g016i!sK,{O2S2;g017Kf0f2Q1_Q1bg018=S2<O2!}6$!s6$]f0f2O2Q2<O3dg019I!tb$6!}G$4S2=i2F4__ffpB212Fi2G8__varmap!s8$Gi2H5__wit!s5$Hi2I4__x1!yl$Ii2J4__x!yz%Ji2K4__p!sB%K!z0+!~{$4f3Q15f!yf$O2S2>!zr22!zr%2f3!zr%!#@F/12I!s+$J!s+$Kf0!s`$6fFO2fBfFf2f:O5i2L7__arith!ty$LQ1oQ!|7+!}u'M!}f&6Q1kQ1m!|U25f0Q1=!|B'f8!si'O9!#5W$!~C$c!#3s&O3S2?O1S2@Q1nf0O1!#5r,!#5o1Q1nf1O1!#5t0P!s+$!sx$2!sx$GO3O1f1O3!sB+f2!s7%!#6:0!#?E,nQ2?O1!tN&!#7N%!#?_+Q2@!#?`%!#9O%2?g019hS2Af0!sC$O!w6$O!wE$!uX-1!t^$FO3S2BO1S2C!u7&!#5O$!uX;2!uX>3!sx$HO3S2DO1S2E!u^13!u^EB!u^%1!u^8C!u^2BQ2Af!s>%!uY'!#<V6IfJQ2Dp,1tQ1efH!#;p0!#8z+GfFf0!#720O<!#;\,DfCf=!#;\<E!#;\8G!#;\8!#;Y,0Q1EQ2EQ1n!v?$!t3,!wC65!wC>6!u<$K!yu56!w=D1cf4!sd$IO3S2F!wJ%4!wJ71jQ2FO1S2G!wR2FQ2Af4Q2G!wR/!u;96!u;>7!tU$LO3S2H!u>37!u>G5!sg$JO3S2I!u>%5!u>;IO1S2J!u>2IQ2Af5Q2J!u>'!yh9NQ2H!yh'L!yh;KfJf0fH!yp$!#?p%!yh0HfG!#Kk$!yh9I!yh9K!yhG!w=68!w=>9!t~$NO3S2KO1S2L!w@19!w@G8!sj$MO3S2M!w@%8!w@;MO1S2N!w@2MQ2Af8Q2N!w@,!~x/K!sz%9!~x8L!sr2KQ2Af9!s>$O3!x2;RQ1cf;!u+$PO3S2O!x?'P!x?;OfNf0fL!xG$I!xG%!x?0LfKfE!x?=M!x?9O!x?G!u~+O!u~%;!vz:1cf<!tz$QO3S2PO1S2Q!v;2PQ2Af<Q2Q!v;'!sk7=!sk$RO3S2RO1S2S!sk2RQ2Af=Q2S!#M+$!v~7VQ1cf?!sn$TO3S2T!v~'T!v~;SfRf0fP!w-$M!w-%!v~0PfOfI!v~=Q!v~9S!v~M!z`+T!#Ns$!ug,1cf@!tr$UO3S2UQ2Af@!sP$U!u=$3Q1i!v6$A!uF/UfT!uJ$Q!uJ,O<S2V!w&%Q2V!sL$VO3S2WO1S2XO2S2Y!t=$!vo7Z!#=I$Q1efX!va;WfVf0!tE1!va0TfSfM!va=U!va9W!vaCi2M1d!s3$MS2Z!v'&!v$1Q2X!v%3Q2ZQ2XQ12g01;LS2[!{K&!s_-V!vc5O<O!#UL'!u30!#565f3f1O3S2\!#5E,!t',YfX!vO$!t1-O<S2]!#5E6!#D]%:fSQ!#Ny,!tm96!tj5T!vw8!t^2!t\4fOO<S2^!#6}7!vL7!se4!xl$!vI%Ef2!xn$NO!#Z-$Df?fT!uB/!sc96Q1Ef1!yN+!tD+2^!s~&!#8Q+Q2]!so$ZO3O1f0O3!#H1&fU!t6/!u\8O6!sp1^!wg%!sp$UO3f[Q1efZ!{\,!x&$3!sn3!#KV,rQ1sO1Q!#RQ%Q1uQ!#R&%!#P49Q25Q!#PV@Q!#O3D!#P??!#RF%6O2Q21g01;hQ!#PU%0O3S2_!#PG%!#Q+A_Q21Q!#Pt'!#PG$Q2;Q2=!#OD$!#O8$!#O/$!#O#$!#Nw$!#No5!#N_+6Q1ef2!#T2-`O2Q15Q2`!#NkO[O2fWf[fGfOO5!#N`$fMfLf5f1OA!#5'8]!z~/ZfYf4!y51O<!#5J&[!#5J:ZfYf0!s\3!#5J,WfVfP!#5J<X!#5J86!#3@$a!#5M>!uI9^!tk/[fZf5!{Z1!uI,\!uI;[fZf0!s\3!uI-XfWfQ!uI=Y!uI97!uI%b!uI=!uG9_!ti/\f[f6!#690!uG,]!uG;\f[f0!s\3!uG-YfXfR!uG=Z!uG9\!#=qF!uB1`!td/]f\f7!yV$!tf+!uB,^!uB;]f\f0!s\3!uB-ZfYfS!uB=[!uB99!uB;!u50a!tW/^f]f8!yB$!tY+!u5,_!u5;^f]f1!s\3!u5+!s@%TO!#uS3!#AG+!uG3\!uG0!#<Z&f:!z+%c!uJ5!y|9!#it/`f_f:!w0$!tw+!uQ,a!uQ/S2d!s_30!s_3!wc-]f\fV!wc=^!wc9`!#DrIHQ!t\53!t\<4!wR$W!w254!w2<_!w21a!tn&=!tn9!t6&5f_f^fX!t655!t6<`!t61b!t6&>!xB%e!t93!x@9g!v%/dfcf>fa!v1$^!v1%!x@,e!zk;dfcf0!s\3!x=-af`fZ!x==b!x=9d!x=GEf7!t,0!vV-8!vV<c!vV1c!t?&A!t?7!s|39!s|<d!u=1!sy$;f!#TR'fB!#DN5!wX8k!vz/hfgfBfe!w&$b!w&%!wX,i!wX;hfgf0!s\3!wX-efdf^!wX=f!wX9h!wXGD!su5g!w61e!su&E!v/7!#~r5f!#Ge/kfjfE!uW$f!uW'!v/,l!v/;kfjf0!s\3!v/-hfgfa!v/=i!v/9k!v/Af=Q!$$S+Ifm!t_/jfifD!t]/fa!u=,k!u=;jfif=!s\3!u=+!s@%`O4S2f!s9$!$$s5h!u@%S2g!uC'[!uC&j!#3=$h!uF1S2iO2S2jO2f9Q1VQ2fQ2jf5!$$b%2i!$$b$2g!#l,$!sq&F!sq%k!s8$AQ11f0!vP+2O3S2l!#K>&S2m!s`/!#N&1l!w~$i!w~/O<O1S2n!|f$!sb&2fj!yH$!}--0f2O3Q!t5+E!$&P%2hO2Q2nQ!#xa,!t196Q2kfEf1f0O2O6Q1[f2!s3'i2N2Hi!s}$N!s+$!$'>%O4i2O2!t?&Oi2P2L!s2%P!s`%n20!#~-$1012!s/$00i2Q1!#Iw$Qi2R2Z!sW%R!sW=!sR'S2EQ!s2$S!sR+1!sR9!zH&!sL$i2T1x!sQ112T!tV$U1epB212Ui2V2L1!s2$Vi2W2Z!s2%Wi2X2O!s2%Xi2Y3HP!s3%YQ2Yg01<K!vp+!#YG5Q2XO=O6Q2Wf0O6i2Z2S!#tK$Zi2[2A!s2%[!umC!s+$V!sLHX!v5HW!sL?212Ei2\2s!s2%\i2]1!$/]$]f0O1Q1?fC!}],!#4g6dQ!$'8$!$&:'fA!~n-hQ1h!}p+!#o2$9O4S2o!#9h2A!#9h%S2p!~,5A!~,'q!{f0C!}7%rQ2r!~,3sO2S2tO!#zI$HQ1hO2!~6$oQ2tf4!s1$pQ2sf5!|?$q!|H'r!u;$!v^'!{Z+!v/,i2^1bn200212^!vl%2!vu$!s'$i2_2b!vh%_!s+$^!#;B7g00WZfCO1!$8-=O2e!s/$?!s+$@!s+$A!s+$B!s+$!$4Jki2`2I!}U%`!s+$>f0!uh&>o").
Qed.

End Loops123.
