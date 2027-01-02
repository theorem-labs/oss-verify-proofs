(** * Bridge.DEmit.BrBuildTree3 — pair D27: [gen_bitlen], S5 vs RT.

    Three passes on both sides:
    - pass 1 (S5 [gen_bitlen_loop1], RT [gb_pass1]): walk the heap array
      top-down, a node's length is its parent's plus one, capped at
      [max_length] (counting the overflows);
    - pass 2 (S5 [gen_bitlen_loop2], RT [gb_adjust]): move overflowed
      leaves down; both search [bl_count] for the deepest populated length
      below [max_length] (S5 in 15 steps, RT in 16), and S5's own
      [gb2_ok] says the search succeeds, so both find the same length;
    - pass 3 (S5's nested [gen_bitlen_loop3]/[loop3i], RT's one flattened
      [gb_pass2]): reassign lengths in heap order, S5's inner loop matched
      by a run of RT steps ([pass3i_rel]).

    S5's per-step safety facts come from [GenBitlenModel.bt_safe]
    ([gb1_ok], [gb2_ok], [gb3_ok]); they keep every array index inside the
    related ranges. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z Require DeflateState Trees TreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z Require Import BuildTreeModel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Base Trees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge Require Import IRelArr IRelDefl.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge Require BrBits.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge.DEmit Require Import DEmitDefs DTreeDefs BrBuildTree0 BrBuildTree1.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Bridge.DEmit Require BrTally.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_BrBuildTree3 () := KReplay.lz_vm "##lHI47Corelib4Init9Datatypes3nat00C!sE;7nat_indI99OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit1Z<DeflateState=d!s3%_state00I:!t-b6Bridge8IRelDefl2DS7tree_id00C!u4e6ZIface3arr!vj,7Numbers7BinNums1Z!u@wRT4Tree00C!t%c4Spec8PngModel4Base4zarr!u&k5DEmit<BrBuild!u'$4brel00!z>25Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!w1?3!sD=8positive03!t,>tC!z4v8sd_elemsC!vs|33bcr!v9@2!v9G1!si@1!siG2!xF3Peano2le!xE>6to_natC!s`9!s>33Nat3addC;!vl}GBM6gb3_ok!#3/e>!t#+!|s$6bt_upd!{f82ex!|$:2eq00!uiq9!s+$Defs2DT@gen_bitlen_loop3!#8O;3fs!|5vRT8gb_pass2!tH=sndK!sC<nat01C4!yz&9micromega;ZifyClasses7rew_iff!zI<!yo$!sC<max!{'=of!{'%!tO@5mkrel!sk34Znat5Nat2Z6inj_l!smC6mkapp2!sn+5!sm$8!|@$Na!|1,!t6=7inj_add!t~Eapp!sK68ZifyInst@!un%_!}z%_eqK!z};1!umDe!sH>9is_nonneg!wI<8max_spec!|P9or00!yU<4list02I!u`5:ZM!v8,!t?$!{W$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK!sxL4!sO67EnvRing3Pol!#7}-!|a72!u]N1!v}B1I!sFA!vq76VarMap1t03!sD@1!sD@!xG7!sD,!tF75Tauto8GFormula08I!w7C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!u`8!t|36!sJF5!sJF4K!ulL1!z#>5PExpr!sI8!st13Op2!tg8!sp22K!vbA!t8J!sMJ3!vHF3!t`<6option02!y,<8B!sl&!sH6!|z-CZ!sT$Checker_sou!yb?bool!#5G>!sF$1!t@A=!t@0!sR6!|R&4findC!#6t68eq_ind_r!#=l;4negb!#<b<eqb!uZ=pro!#O3h5TreesA!#A;2i!t%l<bl_count_get!s|l!#C<4!vf<sub!wg86eq_sym!y>B!zz,4Bool!s'$=negb_true_iff!t'83not!ta<7eqb_neq!#>3=8inj_succ!}7F7!#>475False!#Wv3!ur,in!#Jh~3GBM7gb3i_ok!tn84True!#W6n7arr!yzj!#L#1?bt_!{+0!#R,|:pass3i_rel!#EwA;!#IH%_rev!#M5}!~x5K!#4C@1!#Ql6!}:;7iff_sym!#H~B!#L$-!#Ii6sub!si>;!|[%b_max!#<PD4!sIE!#3t=le!#7y=ltb!#POv5t_len!#QQwt_set!t'z3u64!vJ=mul!tCw6t_fr!#6y4!#Ma+leb!#Ma6!{M,8BoolSpec!#?J3!#Wq+1!s@83and01!#6s~GBM8GL3_done!uY=eqb_refl!#4v|0;brel_bc_get!ug~!ug+step".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Module GBM := OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Z.GenBitlenModel.

(* ------------------------------------------------------------------------- *)
(* 1.  Tables and constants                                                  *)
(* ------------------------------------------------------------------------- *)

Lemma ml_agree : forall t, RT.sd_max_length (tk_of t) = DS.sd_max_length t.
Proof. intros []; reflexivity. Qed.
Lemma base_agree : forall t, RT.sd_extra_base (tk_of t) = DS.sd_extra_base t.
Proof. intros []; reflexivity. Qed.
Lemma ml_range : forall t, 7 <= DS.sd_max_length t <= 15.
Proof. intros []; cbn; unfold DS.MAX_BITS, DS.MAX_BL_BITS; lia. Qed.
Lemma base_range : forall t, 0 <= DS.sd_extra_base t.
Proof. intros []; cbn; unfold DS.LITERALS; lia. Qed.

Lemma xbits_agree : forall t n, 0 <= n ->
  GBM.xbits t n = (if DS.sd_extra_base t <=? n then RT.sd_extra (tk_of t) (n - DS.sd_extra_base t) else 0).
Proof.
  intros t n Hn. unfold GBM.xbits. destruct (Z.leb_spec (DS.sd_extra_base t) n); [|reflexivity].
  destruct t; cbn [DS.sd_extra_bits RT.sd_extra tk_of]; cbn [RT.TK_L RT.TK_D RT.TK_BL Z.eqb];
    unfold DS.extra_lbits_a, DS.extra_dbits_a, DS.extra_blbits_a, RT.extra_lbits, RT.extra_dbits, RT.extra_blbits;
    rewrite BrTally.arr_of_list_zlist by lia; reflexivity.
Qed.

Lemma stree_agree_n : forall t node, 0 <= node ->
  match RT.sd_stree (tk_of t) with
  | None => DS.stree_has t = false
  | Some st => DS.stree_has t = true /\ DS.stree_Len t node = RT.t_len st node
  end.
Proof.
  intros [] node Hn; cbn [RT.sd_stree tk_of DS.stree_has DS.stree_Len]; try reflexivity;
    (split; [reflexivity|]); unfold RT.t_len; cbn [RT.tr_dl RT.static_ltree RT.static_dtree];
    unfold DS.static_ltree_dl, DS.static_dtree_dl; rewrite BrTally.arr_of_list_zlist by lia; reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  Pass 1                                                                *)
(* ------------------------------------------------------------------------- *)

Definition dlr (t : DS.tree_id) (DL : arr) : Prop := forall i, 0 <= i < TM.tsize t -> 0 <= arr_get DL i < 65536.
Definition bcr (BC : arr) : Prop := forall i, 0 <= i < 16 -> 0 <= arr_get BC i < 65536.

Lemma dlr_set : forall t DL i v, dlr t DL -> dlr t (arr_set DL i (wrap16 v)).
Proof.
  intros t DL i v H j Hj. rewrite arr_get_set. destruct (_ && _); [pose proof (wrap16_range v); lia | apply H; exact Hj].
Qed.
Lemma bcr_set : forall BC i v, bcr BC -> bcr (arr_set BC i (wrap16 v)).
Proof.
  intros BC i v H j Hj. rewrite arr_get_set. destruct (_ && _); [pose proof (wrap16_range v); lia | apply H; exact Hj].
Qed.

Ltac csplit := repeat match goal with |- _ /\ _ => split end.

Ltac p1_close IH :=
  match goal with |- context [RT.gb_pass1 ?a ?b ?c ?d ?e ?f ?g ?h ?i ?j ?k ?l ?m ?n] =>
    destruct (RT.gb_pass1 a b c d e f g h i j k l m n) as [[[[?T' ?blc'] ?ol'] ?sl'] ?ov'] end;
  let DL' := fresh "DL'" in let BC' := fresh "BC'" in let OL' := fresh "OL'" in let SL' := fresh "SL'" in
  destruct IH as (DL' & BC' & OL' & SL' & ? & ? & ? & ? & ? & ? & ? & ?);
  exists DL', BC', OL', SL'; csplit; first [assumption | lia].

Lemma pass1_rel : forall f g s0 t FC DL HP HL HM DP BC OL SL MC T hp dep blc h ovf,
  brel t FC DL HP DP BC T hp dep blc -> 0 <= h <= 573 -> -1 <= MC < DS.sd_elems t ->
  (forall h', h <= h' < 573 -> 0 <= arr_get HP h' < TM.tsize t) ->
  dlr t DL -> bcr BC -> 0 <= ovf ->
  GBM.gb1_ok t MC f (bt_upd s0 t FC DL HP HL HM DP BC OL SL MC) h ovf ->
  (Z.to_nat (573 - h) <= f)%nat -> (Z.to_nat (573 - h) < g)%nat ->
  let r := DT.gen_bitlen_loop1 f (bt_upd s0 t FC DL HP HL HM DP BC OL SL MC) t MC
             (DS.sd_extra_base t) (DS.sd_max_length t) h ovf in
  match RT.gb_pass1 g (tk_of t) hp MC (DS.sd_max_length t) (DS.sd_extra_base t)
                    (RT.sd_extra (tk_of t)) (RT.sd_stree (tk_of t)) h T blc OL SL ovf with
  | (T', blc', ol', sl', ov') =>
    exists DL' BC' OL' SL', fst r = bt_upd s0 t FC DL' HP HL HM DP BC' OL' SL' MC /\ snd r = ov'
      /\ brel t FC DL' HP DP BC' T' hp dep blc' /\ OL' = ol' /\ SL' = sl' /\ ovf <= ov' <= ovf + (573 - h)
      /\ dlr t DL' /\ bcr BC'
  end.
Proof.
  induction f as [|f IH]; intros g s0 t FC DL HP HL HM DP BC OL SL MC T hp dep blc h ovf
    H Hh HMC Hhp Hdl Hbc Hov Hok Hf Hg r; subst r;
    pose proof (tsize_le t) as Ht; pose proof (ml_range t) as Hml; destruct (elems_range t) as [HE Hts].
  - assert (h = 573) by lia. subst h.
    destruct g as [|g]; [lia|]. cbn [DT.gen_bitlen_loop1 RT.gb_pass1 fst snd]. change RT.HEAP_SIZE with 573.
    rewrite Z.leb_refl. exists DL, BC, OL, SL. csplit; first [assumption | reflexivity | lia].
  - destruct g as [|g]; [lia|].
    rewrite GBM.GL1_step. cbn [RT.gb_pass1]. change RT.HEAP_SIZE with 573. change DS.HEAP_SIZE with 573.
    destruct (Z.ltb_spec h 573) as [Hlt|Hge].
    2:{ assert (h = 573) by lia. subst h. rewrite Z.leb_refl. cbn [fst snd].
        exists DL, BC, OL, SL. csplit; first [assumption | reflexivity | lia]. }
    replace (573 <=? h) with false by (symmetry; apply Z.leb_gt; lia).
    cbn [GBM.gb1_ok] in Hok. change DS.HEAP_SIZE with 573 in Hok.
    replace (h <? 573) with true in Hok by (symmetry; apply Z.ltb_lt; lia).
    autorewrite with btupd in Hok.
    rewrite GBM.GB1_flat in Hok |- *. cbv zeta in Hok |- *.
    destruct Hok as [Hd Hok].
    rewrite <- (brel_hp_get _ _ _ _ _ _ _ _ _ _ h H) by lia.
    assert (Hn : 0 <= arr_get HP h < TM.tsize t) by (apply Hhp; lia).
    set (n := arr_get HP h) in *.
    unfold RT.t_dad, RT.t_len.
    rewrite <- (brel_dl_get _ _ _ _ _ _ _ _ _ _ n H) by lia.
    rewrite <- (brel_dl_get _ _ _ _ _ _ _ _ _ _ (arr_get DL n) H) by lia.
    assert (Hb0 : 1 <= arr_get DL (arr_get DL n) + 1) by (pose proof (Hdl (arr_get DL n) Hd); lia).
    set (bits0 := arr_get DL (arr_get DL n) + 1) in *.
    set (bits := if DS.sd_max_length t <? bits0 then DS.sd_max_length t else bits0) in *.
    set (ovf' := if DS.sd_max_length t <? bits0 then ovf + 1 else ovf) in *.
    assert (Hbits : 1 <= bits <= 15 /\ ovf <= ovf' <= ovf + 1)
      by (subst bits ovf'; destruct (Z.ltb_spec (DS.sd_max_length t) bits0); lia).
    assert (B1 : brel t FC (arr_set DL n (wrap16 bits)) HP DP BC (RT.t_setlen T n bits) hp dep blc)
      by (apply brel_dl_set; [exact H | lia]).
    destruct (Z.ltb_spec MC n) as [Cm|Cm].
    + specialize (IH g s0 t FC (arr_set DL n (wrap16 bits)) HP HL HM DP BC OL SL MC (RT.t_setlen T n bits) hp dep blc
                    (h + 1) ovf' B1 ltac:(lia) HMC ltac:(intros; apply Hhp; lia) (dlr_set _ _ _ _ Hdl) Hbc ltac:(lia) Hok
                    ltac:(lia) ltac:(lia)).
      cbv zeta in IH. p1_close IH.
    + unfold RT.t_freq. cbn [RT.tr_fc RT.t_setlen].
      rewrite <- (brel_fc_get _ _ _ _ _ _ _ _ _ _ n H) by lia.
      rewrite <- (brel_bc_get _ _ _ _ _ _ _ _ _ _ bits H) by lia.
      rewrite xbits_agree in Hok |- * by lia.
      set (xb := if DS.sd_extra_base t <=? n then RT.sd_extra (tk_of t) (n - DS.sd_extra_base t) else 0) in *.
      pose proof (stree_agree_n t n ltac:(lia)) as ST.
      set (SL' := if DS.stree_has t then wrap64 (SL + arr_get FC n * (DS.stree_Len t n + xb)) else SL) in *.
      set (sl' := match RT.sd_stree (tk_of t) with
                  | Some st => RT.u64 (SL + arr_get FC n * (RT.tr_dl st n + xb)) | None => SL end).
      assert (ESL : SL' = sl').
      { subst SL' sl'. destruct (RT.sd_stree (tk_of t)) as [st|];
          [destruct ST as [-> ->]; apply wrap64_u64 | rewrite ST; reflexivity]. }
      rewrite <- ESL. rewrite <- wrap64_u64.
      assert (B2 : brel t FC (arr_set DL n (wrap16 bits)) HP DP (arr_set BC bits (wrap16 (arr_get BC bits + 1)))
                     (RT.t_setlen T n bits) hp dep (Base.zset blc bits (Base.u16 (arr_get BC bits + 1))))
        by (apply brel_bc_set; [exact B1 | lia]).
      specialize (IH g s0 t FC (arr_set DL n (wrap16 bits)) HP HL HM DP (arr_set BC bits (wrap16 (arr_get BC bits + 1)))
                    (wrap64 (OL + arr_get FC n * (bits + xb))) SL' MC (RT.t_setlen T n bits) hp dep
                    (Base.zset blc bits (Base.u16 (arr_get BC bits + 1))) (h + 1) ovf' B2 ltac:(lia) HMC
                    ltac:(intros; apply Hhp; lia) (dlr_set _ _ _ _ Hdl) (bcr_set _ _ _ Hbc) ltac:(lia) Hok
                    ltac:(lia) ltac:(lia)).
      cbv zeta in IH. p1_close IH.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  Pass 2: the overflow adjustment                                       *)
(* ------------------------------------------------------------------------- *)

Lemma findbits_at : forall F (blc : Base.zarr) b r,
  r <= b -> (forall j, r < j <= b -> blc j = 0) -> blc r <> 0 -> (Z.to_nat (b - r) < F)%nat ->
  RT.gb_findbits F blc b = r.
Proof.
  induction F as [|F IH]; intros blc b r Hr Hz Hnz HF; [lia|].
  cbn [RT.gb_findbits]. destruct (Z.eq_dec b r) as [->|Ne].
  - replace (blc r =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hnz). reflexivity.
  - rewrite (Hz b) by lia. rewrite Z.eqb_refl. apply IH; [lia | intros; apply Hz; lia | exact Hnz | lia].
Qed.

(** S5's search ([gen_bitlen_find], [max_length] steps) and RT's
    ([gb_findbits], 16 steps) agree once S5's succeeds. *)
Lemma find_agree : forall s0 t FC DL HP HL HM DP BC OL SL MC T hp dep blc ML,
  brel t FC DL HP DP BC T hp dep blc -> 1 <= ML <= 15 ->
  0 <= DT.gen_bitlen_find (Z.to_nat ML) (bt_upd s0 t FC DL HP HL HM DP BC OL SL MC) (ML - 1) ->
  RT.gb_findbits (Z.to_nat RT.MAX_BITS + 1) blc (ML - 1)
  = DT.gen_bitlen_find (Z.to_nat ML) (bt_upd s0 t FC DL HP HL HM DP BC OL SL MC) (ML - 1)
  /\ 0 <= DT.gen_bitlen_find (Z.to_nat ML) (bt_upd s0 t FC DL HP HL HM DP BC OL SL MC) (ML - 1) <= ML - 1.
Proof.
  intros s0 t FC DL HP HL HM DP BC OL SL MC T hp dep blc ML H HML Hr.
  destruct (GBM.find_spec _ _ _ Hr) as (A & B & C).
  set (r := DT.gen_bitlen_find (Z.to_nat ML) (bt_upd s0 t FC DL HP HL HM DP BC OL SL MC) (ML - 1)) in *.
  assert (Cr : DT.bl_count_get (bt_upd s0 t FC DL HP HL HM DP BC OL SL MC) r <> 0) by (destruct C; [lia | exact H0]).
  autorewrite with btupd in B, Cr.
  split; [|lia].
  apply findbits_at; [lia | | | change RT.MAX_BITS with 15; lia].
  - intros j Hj. rewrite <- (brel_bc_get _ _ _ _ _ _ _ _ _ _ j H) by lia.
    pose proof (B j Hj) as Bj. autorewrite with btupd in Bj. exact Bj.
  - rewrite <- (brel_bc_get _ _ _ _ _ _ _ _ _ _ r H) by lia. exact Cr.
Qed.

Lemma pass2_rel : forall f g s0 t FC DL HP HL HM DP BC OL SL MC T hp dep blc ovf,
  brel t FC DL HP DP BC T hp dep blc -> bcr BC -> 1 <= ovf -> ovf <= 2 * Z.of_nat f ->
  (Z.to_nat ovf < g)%nat ->
  GBM.gb2_ok (DS.sd_max_length t) f (bt_upd s0 t FC DL HP HL HM DP BC OL SL MC) ovf ->
  exists BC', DT.gen_bitlen_loop2 f (bt_upd s0 t FC DL HP HL HM DP BC OL SL MC) (DS.sd_max_length t) ovf
              = bt_upd s0 t FC DL HP HL HM DP BC' OL SL MC
    /\ brel t FC DL HP DP BC' T hp dep (RT.gb_adjust g (DS.sd_max_length t) blc ovf) /\ bcr BC'.
Proof.
  induction f as [|f IH]; intros g s0 t FC DL HP HL HM DP BC OL SL MC T hp dep blc ovf H Hbc Hov1 Hov2 Hg Hok; [lia|].
  destruct g as [|g]; [lia|].
  pose proof (ml_range t) as Hml.
  destruct (GBM.gb2_ok_step t (DS.sd_max_length t) f s0 FC DL HP HL HM DP BC OL SL MC ovf Hok) as [Hr Hnext].
  cbv zeta in Hr, Hnext.
  destruct (find_agree s0 t FC DL HP HL HM DP BC OL SL MC T hp dep blc (DS.sd_max_length t) H ltac:(lia) Hr)
    as [Ef Rr].
  rewrite GBM.GL2_step. cbn [RT.gb_adjust]. cbv zeta. rewrite Ef.
  set (r := DT.gen_bitlen_find (Z.to_nat (DS.sd_max_length t)) (bt_upd s0 t FC DL HP HL HM DP BC OL SL MC)
                               (DS.sd_max_length t - 1)) in *.
  set (ML := DS.sd_max_length t) in *.
  unfold GBM.bl_adj. cbv zeta.
  rewrite <- (brel_bc_get _ _ _ _ _ _ _ _ _ _ r H) by lia.
  set (BC1 := arr_set BC r (wrap16 (arr_get BC r - 1))).
  assert (B1 : brel t FC DL HP DP BC1 T hp dep (Base.zset blc r (Base.u16 (arr_get BC r - 1))))
    by (apply brel_bc_set; [exact H | lia]).
  rewrite <- (brel_bc_get _ _ _ _ _ _ _ _ _ _ (r + 1) B1) by lia.
  set (BC2 := arr_set BC1 (r + 1) (wrap16 (arr_get BC1 (r + 1) + 2))).
  assert (B2 : brel t FC DL HP DP BC2 T hp dep
                 (Base.zset (Base.zset blc r (Base.u16 (arr_get BC r - 1))) (r + 1) (Base.u16 (arr_get BC1 (r + 1) + 2))))
    by (apply brel_bc_set; [exact B1 | lia]).
  rewrite <- (brel_bc_get _ _ _ _ _ _ _ _ _ _ ML B2) by lia.
  set (BC3 := arr_set BC2 ML (wrap16 (arr_get BC2 ML - 1))).
  assert (B3 : brel t FC DL HP DP BC3 T hp dep
                 (Base.zset (Base.zset (Base.zset blc r (Base.u16 (arr_get BC r - 1))) (r + 1)
                                       (Base.u16 (arr_get BC1 (r + 1) + 2))) ML (Base.u16 (arr_get BC2 ML - 1))))
    by (apply brel_bc_set; [exact B2 | lia]).
  assert (R3 : bcr BC3) by (subst BC3 BC2 BC1; apply bcr_set, bcr_set, bcr_set, Hbc).
  destruct (Z.ltb_spec 0 (ovf - 2)) as [C|C].
  - replace (2 <? ovf) with true by (symmetry; apply Z.ltb_lt; lia).
    destruct (IH g s0 t FC DL HP HL HM DP BC3 OL SL MC T hp dep _ (ovf - 2) B3 R3 ltac:(lia) ltac:(lia) ltac:(lia)
                (Hnext C)) as (BC' & E1 & E2 & E3).
    exists BC'. split; [exact E1|]. split; [exact E2 | exact E3].
  - replace (2 <? ovf) with false by (symmetry; apply Z.ltb_ge; lia).
    exists BC3. split; [reflexivity|]. split; [exact B3 | exact R3].
Qed.

(* ------------------------------------------------------------------------- *)
(* 4.  Pass 3: S5's inner loop is a run of RT steps                          *)
(* ------------------------------------------------------------------------- *)

Lemma pass3i_rel : forall fi s0 t FC DL HP HL HM DP BC OL SL MC T hp dep blc bits n h,
  brel t FC DL HP DP BC T hp dep blc -> -1 <= MC < DS.sd_elems t -> 1 <= bits <= 15 ->
  0 <= n -> 0 <= h <= 573 -> (Z.to_nat h < fi)%nat ->
  GBM.gb3i_ok t MC fi (bt_upd s0 t FC DL HP HL HM DP BC OL SL MC) bits n h ->
  exists DL' OL' h' T',
    DT.gen_bitlen_loop3i fi (bt_upd s0 t FC DL HP HL HM DP BC OL SL MC) t MC bits n h
      = (bt_upd s0 t FC DL' HP HL HM DP BC OL' SL MC, h')
    /\ 0 <= h' <= h
    /\ (forall F, RT.gb_pass2 (Z.to_nat (h - h') + F) hp MC T blc bits n h OL
                  = RT.gb_pass2 F hp MC T' blc bits 0 h' OL')
    /\ brel t FC DL' HP DP BC T' hp dep blc.
Proof.
  induction fi as [|fi IH]; intros s0 t FC DL HP HL HM DP BC OL SL MC T hp dep blc bits n h H HMC Hb Hn Hh Hf Hok; [lia|].
  pose proof (tsize_le t) as Ht. destruct (elems_range t) as [HE Hts].
  rewrite GBM.GL3i_step.
  destruct (Z.eqb_spec n 0) as [E0|E0].
  - subst n. cbn [negb]. exists DL, OL, h, T. split; [reflexivity|]. split; [lia|]. split; [|exact H].
    intros F. replace (h - h) with 0 by lia. reflexivity.
  - cbn [negb]. cbn [GBM.gb3i_ok] in Hok.
    replace (negb (n =? 0)) with true in Hok by (symmetry; apply negb_true_iff, Z.eqb_neq; exact E0).
    destruct Hok as (Hh1 & Hm & Hok). autorewrite with btupd in Hm.
    rewrite GBM.GB3i_flat in Hok |- *. cbv zeta in Hok |- *.
    set (m := arr_get HP (h - 1)) in *.
    assert (Hstep : forall F, RT.gb_pass2 (S F) hp MC T blc bits n h OL
                    = if MC <? m then RT.gb_pass2 F hp MC T blc bits n (h - 1) OL
                      else if RT.t_len T m =? bits then RT.gb_pass2 F hp MC T blc bits (n - 1) (h - 1) OL
                      else RT.gb_pass2 F hp MC (RT.t_setlen T m bits) blc bits (n - 1) (h - 1)
                                       (RT.u64 (OL + (bits - RT.t_len T m) * RT.t_freq T m))).
    { intros F. cbn [RT.gb_pass2]. replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; exact E0).
      cbv zeta. rewrite <- (brel_hp_get _ _ _ _ _ _ _ _ _ _ (h - 1) H) by lia. reflexivity. }
    destruct (Z.ltb_spec MC m) as [Cm|Cm].
    + destruct (IH s0 t FC DL HP HL HM DP BC OL SL MC T hp dep blc bits n (h - 1) H HMC Hb Hn ltac:(lia) ltac:(lia) Hok)
        as (DL' & OL' & h' & T' & E1 & E2 & E3 & E4).
      exists DL', OL', h', T'. split; [exact E1|]. split; [lia|]. split; [|exact E4].
      intros F. replace (Z.to_nat (h - h') + F)%nat with (S (Z.to_nat (h - 1 - h') + F)) by lia.
      rewrite Hstep. replace (MC <? m) with true by (symmetry; apply Z.ltb_lt; lia). apply E3.
    + destruct (Z.eqb_spec (arr_get DL m) bits) as [Cb|Cb].
      * destruct (IH s0 t FC DL HP HL HM DP BC OL SL MC T hp dep blc bits (n - 1) (h - 1) H HMC Hb ltac:(lia) ltac:(lia) ltac:(lia) Hok)
          as (DL' & OL' & h' & T' & E1 & E2 & E3 & E4).
        exists DL', OL', h', T'. split; [exact E1|]. split; [lia|]. split; [|exact E4].
        intros F. replace (Z.to_nat (h - h') + F)%nat with (S (Z.to_nat (h - 1 - h') + F)) by lia.
        rewrite Hstep. replace (MC <? m) with false by (symmetry; apply Z.ltb_ge; lia).
        unfold RT.t_len. rewrite <- (brel_dl_get _ _ _ _ _ _ _ _ _ _ m H) by lia. rewrite Cb, Z.eqb_refl. apply E3.
      * rewrite wrap64_u64 in Hok |- *.
        assert (B1 : brel t FC (arr_set DL m (wrap16 bits)) HP DP BC (RT.t_setlen T m bits) hp dep blc)
          by (apply brel_dl_set; [exact H | lia]).
        destruct (IH s0 t FC (arr_set DL m (wrap16 bits)) HP HL HM DP BC (RT.u64 (OL + (bits - arr_get DL m) * arr_get FC m))
                     SL MC (RT.t_setlen T m bits) hp dep blc bits (n - 1) (h - 1) B1 HMC Hb ltac:(lia) ltac:(lia) ltac:(lia) Hok)
          as (DL' & OL' & h' & T' & E1 & E2 & E3 & E4).
        exists DL', OL', h', T'. split; [exact E1|]. split; [lia|]. split; [|exact E4].
        intros F. replace (Z.to_nat (h - h') + F)%nat with (S (Z.to_nat (h - 1 - h') + F)) by lia.
        rewrite Hstep. replace (MC <? m) with false by (symmetry; apply Z.ltb_ge; lia).
        unfold RT.t_len, RT.t_freq. rewrite <- (brel_dl_get _ _ _ _ _ _ _ _ _ _ m H) by lia.
        rewrite <- (brel_fc_get _ _ _ _ _ _ _ _ _ _ m H) by lia.
        replace (arr_get DL m =? bits) with false by (symmetry; apply Z.eqb_neq; exact Cb). apply E3.
Qed.

Lemma pass3_rel : forall f g s0 t FC DL HP HL HM DP BC OL SL MC T hp dep blc bits h,
  brel t FC DL HP DP BC T hp dep blc -> -1 <= MC < DS.sd_elems t -> bcr BC -> 1 <= bits <= 15 -> 0 <= h <= 573 ->
  (Z.to_nat bits <= f)%nat -> (Z.to_nat h + Z.to_nat bits < g)%nat ->
  GBM.gb3_ok t MC f (bt_upd s0 t FC DL HP HL HM DP BC OL SL MC) bits h ->
  exists DL' OL',
    DT.gen_bitlen_loop3 f (bt_upd s0 t FC DL HP HL HM DP BC OL SL MC) t MC bits h
      = bt_upd s0 t FC DL' HP HL HM DP BC OL' SL MC
    /\ brel t FC DL' HP DP BC (fst (RT.gb_pass2 g hp MC T blc bits (blc bits) h OL)) hp dep blc
    /\ OL' = snd (RT.gb_pass2 g hp MC T blc bits (blc bits) h OL).
Proof.
  ltac2:(KReplay.run1z (kr_t_BrBuildTree3 ()) [] "#+p'p%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10g000OQ10Q!s1$10S11g002PS12g003nS13Q!s%$g005<S14Q14!s7%Q!s2&4g005ZS15g0075S16Q!s%&!sB&8NS17f@f?f>f=f:f9f5f4f3f2O:S18g00:0S19g00:KS1:g00:gS1;g00;ES1<O1f7O2g00;jS1=f7g00<FfAO1O2O2S1>g00=cS1?f;O1Q19Q!sh$?BS1@Q!sc$4O2Q1:f4Q1@g00?`S1AQ!s%&<O1O1S1BO1S1CO1S1D!sz%E!sn+@ES1Ff4O2S1G!sl'Q1Ag00@cS1HQ!sr,AQ1H!s%'!s~&IO1S1JO1!s$%S1K!s/'L!t5%Mg00AHS1Ng00AbS1Of6O1fH!uc$BBS1Pg00BZS1QQ!sA%Q1Of7O1O2fHO2S1Rg00C1S1SfGf=fJg00DWS1TfHfGfFfEfDfCfBfA!w?'O<S1Uf8f7O6g00F0S1V!x5'V!x8'9g00FJS1WQ!xs$FdS1XfMQ1TfKfJfI!t%5O<S1YfJf@f;f:O6!sP,1!sP-0!sP%O3!vu$7!sF+DfCg00HPS1ZQ15!yB%HmS1[fLf>!u,$<f;f<f;O1f:fBO9S1\O3!y[$<O:Q1WQ14f0g00JJS1]!si%Q1\O3O3O2O2i203OL'pB0120O2i213D!s5&1O2pB1000!s+Mi221hpB1122i234bits!s4$3i243blc!s3$4i253dep!s3$5i262h!s2%6i271T!s1$7i282MC!s2$8i292SL!s2$9i2:2O!s2%:i2;2B!sJ%;i2<2DP!s2$<i2=2HM!s2$=i2>2H!sV%>i2?2H!sJ%?i2@2D!s>%@i2A2F!sn%Ai2B1t!s1$Bi2C2s0!s2$Ci2D1g!s1$DS1^i2E1f!vB$E!~r$1Q12!y='!~O+!~[0!w>$!~Q0Q18Q1>Q!}I'EQ1MQ1N!{'&g00JgS1_O2Q1RQ!z{%Q1_Q!zZ-KFS1`Q1PQ!{`%8!{`%9O1O2S1afJO2Q1=g00KmS1bg00LJS1cQ1Ff8O2Q!s0%9O2!|U$LgS1dfJ!sa%eg00MGS1f!uP$4!t0$d!sq%MlS1gQ1aQ1b!s@$!sk$!yK$F1x!v,$FS1hf8O1S1iQ1hf9O1S1j!t2$NNS1k!#6?$!t#'!#5O%O4S1l!t2$!s%%bg00OTS1m!uM+ig00P7S1n!sZ$!sc+O!{@$!tF%!s`$hg00P\S1of8f8g00QIS1pQ14f8O2O<!v=&Q1jQ!spEQ1of9f9Q!sf%9O2O<OBfJQ!vF%!s=%!s3&O2O<f1O4Q1eQ1`!x2&:O1Q!x,%:!vF&:O2S1qQ1FO2S1rQ!v~,N!t@$:g00QcS1s!sd+hf:O1S1t!t|J:f:!t|&:O2O<S1u!yG$F!tz'F!tv$3O4Q1rg00RES1vfLO1!tp$FQ1dfLO1!wq$RjS1wQ1Ff<!s5$SLS1xQ19Q1=!s;&!#3[$!uN&<O2S1yf<O3O2!#8`$f<!t<$!sL'yQ1F!#3r$!sX&=O2S1z!sB$w!s6&Q!t0/=!sb,zf=!s~-=!s~0z!s~3>O2Q14p-0!s%%!vM%g00SfS1{g00TFS1|g00U2S1}g00U^S1~!sI%VGS2!sW%_O2S21Q!s?'W0S22!s1&Y!sG$;!#:X$2S23Q!sZ$g00X:S24Q2!se$1O1S25O2S26O!sH&!s@+2S27O3O3g00XYS28!v~$YES29Q1|O1!s?$YeS2:!s5$g00ZES2;!sh$;!t8%ZcS2<Q14O1f2g00[AS2=Q14f2O2S2>O4f2Q!s7%!t;$?O4g00[_S2@!sZ$g00\=S2Ag00\aS2B!s;']LS2Cg00]kS2DQ2Dg00^KS2Eg00^kS2FQ!sQ&Q2CQ!sG$Q!sB$_OS2G!sB:`3S2H!sB;WS2I!uF%aBS2J!z^'S2Kg00aeS2Lg00bLS2M!sA$A!w9+N!uG$boS2OO7Q!t/9Q!t&$Q!sb&H!#@R,2PO2S2Qg00cOS2RQ2NO4Q2OO7O7Q!u?9!t1BNg00d6S2SQ2K!sq&g00d]S2T!s]7f4O6O7!sJ$eAS2UQ2DO1Q2A!tHVQQ!tC/S2VQ!suC!uVW!w`%@!wE+W!tD$!vT'Q!u\:5O6S2XO7!ta,!sN96O6S2YO8O8O8g00ec!sL,EO2S2Zg00fEf0f2Q1pg00g7S2[g00gWS2\!~f%!s6$h7f0f2O2Q2\O3dg00hc!yh%f1O3O4S2]i2G4__ffpB212Gi2H8__varmap!s8$Hi2I5__wit!s5$Ii2J4__x1pB012Ji2K4__x2!s4$Ki2L4__p!sB%Li2M4__p!sB%Mi2N4__p3!s4$N!#471!#59/0!#4u&f1f0O3S2^!#5;'0!{q$f2!#5/$:f2!|%&_!sF%!wU'f2O2f5O2f7!#Bj712J!s+$K!s+$!#@v$!#AH$Nf0Q!#FS6!t^$1Q1XQ1_Q1TfSfRfQfPfOfNfMfL!#FZ&O<fRfHfCfB!#FG$!sM%1!sM-0!sM%!#FG'!sF'LfKQ!#FB&Q1[fTfFfH!#F_$fDfCO1fBfJO9S2`O3!#G<$!#F=+Q!#F8'2`!#F8&!#F1&!#F&&Q1:fAQ1D!vy+3Q1FO3S2af3fAf4f6f<O8i2O7__arith!x[$Oi2P2z2!s2$Pi2Q2H!s2%Qi2R2z1!s2$Ri2S2H!s2%Si2T4cstr!s4$Ti2U3Hf0!s3$Ui2V3Hg!s3%Vi2W3Hok!tl$Wi2X2Hg!s2$Xi2Y2H!#Dl$Yi2Z2Hh!s2$Zi2[2Hb!s2$[i2\3Hbc!s3$\i2]3HMC!s3$]i2^1H!s1$^!s+$!uu%!z1%4!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$!tK%DQ10Q1^!#FqxQ24fIO!x6$!#Fp'24fKO1!#Ft-iBS2bQ11Q2[!#N<$i`S2cg00j>S2df9!#@v$1S2eg00j[S2f!ty$4!sS%k;S2gQ!#=A$!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%l5O1S2hO1S2iO1S2jO1S2kO1S2lO1S2mO1S2nO1S2oO1S2pO1S2qO1S2rO1S2sO1S2tO1S2uO1S2v!#eC&!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$1S2wQ1T!#oj6f?f>O<S2xfHf>f9g00lVS2yQ2xf9O2f8O7g00mlS2zfNf1fJf@g00oFS2{f;!#W%-|f0O6i2_2X'i2`2h'n200112F00012012_12`Q2xn010!s#$2010!#Kv$!#RS;f2Q1T!#RA%1!u1-0fBfA!#R$,!sF'EfD!#R$/Mf?!uY$=f<f=f<O1f;fCO9S2}O3!#s]%!#R$6}!#R$:i2a1d!s3$ag00ocQ2[Q2eQ2\Q2[!u'&2[Q2cf0O1Q2\O3!s8%f1g010?S2~O3S3!#Ub%!sA&0Q2~!sN'Q2cf1!s`&!sK%S31Q30!sD,2!sD0g010_f0O1f0!w3$!vv%12!s-%0i2b1!#Qm$bQ2[Q31pB112bf0Q2df:!#Wd$32!w902[Q2df1f0O2!tf$g011@S33!vC&2f1O3O1S34!u:&33Q2^O1!sa,2f1!sa&!u7'5Q34!sF,3!#[V$~!u9-1Y!t?%!u;;c1y!u;$!#S{$F!t~&35!uD$!#tg$Ff0f;Q1FQ!#q/-:!#q/$;!z]$36fLO2Q1=Q1bQ1q!#hg%;!#Zj$!#k$%S37Q!#pl3Q1gQ36!s\$tQ1hf;O1S38O2Q!#pC6Q!#p>0Q!#p9$!tW$tQ1u!t]&Q38!#mQI;f;!#mQ%;!#oO%L!t|&!#oO+L!#oO%3O4Q37!#oO+<!#Th$O!#Th$:Q1y!t`$dfOO1!}n,O2S39!#oZ4Q!#oU$<!#oU$!s,$!u#H<f<!u#&<O2O<!tO&!sW$bf0!tE,!s^%S3:!t_&!t/&!vk-24!ve&3:g012:S3;fO!u5+!us'!uT$O<O<f5O4Q39Q1vfP!#pI-P!uu%v!s]%!s<'!v3&wQ1Ff?O!#oK0?O!#pU0?O2S3<f?!#oU,?!#oU-3<!#oU2@O2S3=!sh$w!s6&!t00@!sb,=f@!s~-@!s~0=!s~3AO2S3>!#pX$!vA$!#n[$Q!#nT%Q2?Q!#me%!#h:o!#h&$!#k{$<O2S3?!#iS&3@!#gh:3O6S3AO7S3B!#h;&g012^!tMU3?Q2R!#jo,3CO6O8Q2ZQ2]!#g\$!#gP$!#gG$!yn$J!s+$L!#f_&!#es/0O2S3Df1!w,'f1!w+$g013B!#f$9Lf0Q1:fDQ1DO2fDf?O3!#c#$!#by$!#bs$!#bm$!#bg&d5cstr!#bN$d!#bn$!#bg$!#b`$O3i2e2H!sF%eO!#c^$eO!#5}'\Q2e!tb%_S3E!s9'[!#gD>2[!#;u$!#_=,Q2gQ!#>4$!#gL,!#><-O<S3FfLfBf=Q2yQ3!#xO$3Gf<O7Q2zfRf1fNfDQ2{f?!}q,f0O6!#=q73F!#=q2!tH'1!tH-0!tH%!#=Q'!sF'FfE!#=Q/Nf@fBfAf>f=f>f=O1f<fDO9S3HO3!#@C%!#=Q53H!#=Q:!#;N&b!#<8$Q32O1S3I!s4$[p-0f0Q19g014;S3JfJf@!vZ$Yf;Q2y!s-$O2S3Kf:O7S3L!w,+p-0!w,'!$2f%Q!sK%Q1S!vx$Pf1Q2{f=!v^ES3MO2g015b!ve1!u/%f1Q2\f0O6Q19Q3JfIf?!xK&!$4G7f?O<S3Nf:!xG$Nf:O2S3Of9O7!u163NfIf?f:Q!sH&1SfKfAfO!u1%<!u1E!#4o$3LQ3M!zb@!zZ7N!z\9O<S3PfMfCf>!u9$Pf>O2f=O7S3QQ2zfSf1fOfEQ2{f@!#E\,3R!z]<!t:+1!t:-0!t:%!zL+!sF'GfF!zL0OfA!vy$?f>!z9$1f=fEO9S3SO3!w6&!zL7S!zL;f0Q3JfLfB!wF$Ff=Q!},'!wd-3QQ1SfOfEfSf1Q!uQ>2bQ14g016>S3TQ14fGf?O3S3U!u4$!wWR!#sc7fGO<fQfGfBf2fA!~}%Wf1fSfIQ2{fD!~}F!t%+1!t%-0!t%%!wF+!sF'KfJ!wF0SfE!wv$CfBfCfBO1fAfIO9S3VO3!yG&!wF7V!#I?<f1z!s3$fQ3EQ14!~D$T!um5!#uF%<S3W!#>H$X!t#$J!z;%!vO$P!s\9O<S3Yf@f0f?O!#rL$ff1Q3Ug017PS3Z!t:;f?O=S3[O6Q3J!#6}$wQ3Wf?Q3Uf>O7!t},3Y!#?0$4!#4<6T!x49fFO<fPfFfAf0f@!~J%RfHfV!~J%C!x6E!u@,!z$$Hf@O3S3\Q3Z!v#;f@O=O6!#3~6Y!{C$@Q3\f?!tZ%QfGfU!tZ%B!tZEf=fA!#Ii/@!#Ii$A!~j%]fRO!#Ii&3=Q3>O2Q1dfR!sD%^!#Ib9]Q1bQ1hf@O1S3_Q1hfAO1S3`O!#IiN@O1Q3_!#G[I@f@!#G[%@!$:m&AO1Q3`!sfJAfA!sf&AO2O<S3aOBfR!ua&!#GR+R!#JG%9O4Q3^!#JG+B!#JG$U!#JG'cQ1FfBO2S3b!#JQ%U!#JQ2c!#JQ;B!#JQ$BO1S3d!u7JBfB!u7&B!u7%e!t_&Q!#J?$U!#J?AQ3;fU!tv+!uf'U!#J:';O4Q3cQ1vfV!#I|-V!xw%fQ1v!s`%!s?'U!#J=,EO2S3g!#I6/EO!#J@0!sI$hfE!#I@,E!#I@/h!#I@'S3i!s[&FO2S3j!sk$w!s6+k!t60!sh-jfF!t+-F!t+0j!t+-l!t+&GO2S3m!vH'!#JFj3@!#HzDS!$3c&DO2S3n!#I,'o!$3=-!#KMVKQ2SQ!#KB,p!tZEL!$5?,HQ1JO1S3qO1S3rO2!$8o'!#JkBS3s!sj$9Q3D!$1}%!$S-$3t!#Jz&Ff!y_$uQ1=f1Q!t+$2!#Je-S3vf0fJfE!#Ia%!#JX;!#JO;2!t9+!#6v%IfAO3S3wO2S3xQ1=Q3w!u]'!s%C3q!#a]=3y!#Q#$!#6S,A!#6S$B!|<%zfS!#6S+>Q3b!#6S$S!sD%{!#6S9z!sU$`Q3d!#6EO!#5]%3a!#3`&3dQ3eOBfS!tB&!~L,S!#54%:O4S3|Q3{!#57+C!#57$V!#570CO2!#54%V!#542}!#54;C!#54$CO!#X_JCfC!#51%C!#X_&V!#5-'V!#5-EV!tp+!u`'V!#5-'<O4S3~Q3}Q1vfW!#4p-W!wU$40!#5J&3fQ3kQ3lQ!~s&w!#3'%!#3v/G!#3Z+mfG!#3v,G!#3v/m!#W>2HO2S4!#Dv$!zc1RfJO3S4!sP$=Q42Q3y!wH&!sH'SfKO3S43O2f8!s?0TfLO3S44!sa%!s:%UfMO3S45!sm&!#5/V3p!#43'3p!~XC!uH$!~=$0O2S46Q3u!~4/f0!tf&WfOO3S47f2!~>'i2g2H!$7a$!$8j$e!#ci$!#cg/!s/&!~jS!s+$eQ3xg0192Q2w!#I$:!#Ox+!tv&JfB!#Kt&f=f0f<g01:XS48!}b$!||%2w!w8&>!#3U&AQ!$`H'49O2!~?9!}b'>Q3aQ2wQ4!$Sg%Q49!{]$!}H%!zj0!z[1gQ3iQ!#;V-H!z[2H!z?+41fH!z[-H!z[/41!z[3IO!$PJ/!$C<,4Q1{Q1|Q1}!$O{$!$O9&hO2S4:!s:'6Q21O3S4;O3Q28O2!z3'O3S4<!z8,!$O2+Q2>f3Q!$O2%O4f!sC+=Q14f3O2S4=!sG/O4S4>!#=#CF!#`^OX!#_:G!$NB'!$f2'4?O2S4@!$MSDYQ3C!sG%!$KcX!#al87O6S4A!u2A4@!#?J,LO2S4B!#>Q&4C!t_]!#d0KI!#>y'S4D!u?;8O6S4E!t\/!#@9J!|>$!wE&8O8!#cpGKi2h4__x!#3w$!$EK$L!s+$M!s+$Ni2i4__p!$Dt$i!{r:xQ19f!#rG&0f2!|q&f4!#S^+!|h+9f6Q1:f3!wH&F!}C'!#e='!{M$G!$bp$=f3!uM$!$L=Eh!$LC4!s+$i!#eY$K!$I{%:Q1F!$d6$:fJ!~]&=!s:&fJfKf3f4fEfFO:!#75$!#6aRO4f2OK!#Y06!s//5!s%$!#v5$!#R:%O2S4Hg01;CS4I!#T6%VfUf!$N35O<S4JfUfKf!#;9&NfFO3S4KfEO7g01=0S4L!#Z>&!sm'3!sm-2!sm%f1O4!#Y6%9Q3uQ1:f1fE!wn&Q10!tn'5!tn&MQ1[!#C`$Q2{fFf2O2!#j6$fJfLfKfHfG!t_&OfGO3S4NfFfNO9Q1[f0!sJ$1!sJ$1Ff2f3O9O3i2j1F!wn$jQ17!tv+OfN!$PA$fGO:O2O2O2i2k2T!$nB$k!#Z'%`!#Z;4!w?N4HQ!w/+W!w19O<fVfLfGQ4NfFO7Q!vs/!sY%3!sY-2!sY&!vs7F!vs1!vh2G!vh-K!xR$IfH!vh&PfHO3fGfO!ve'KfM!#j4$!ve-!v`,!tc'PfO!w9$IfH!v`'!vZA!#`{P!z>+!z2%Q2zf[f1fWfMQ2{fH!#`bH!w:%1!w:-0!zV%!#`b'!sF'OfN!#`b/WfIfK!#eB$fGfFO1fEfMO9S4OO3!yM'!#`b44O!#e&=!yISYfX!yM7O<fXfNfI!x+&QfIO3fH!yR2!sb%3!sb-2!sb&!yR7H!yR@I!yR-M!vc$KfJQ42fIfQ!yI'MfOf1!#dG$!yI6!tZ'RfQ!wG%fJ!yIC!vIQZ!vK9O<S4PfYfO!t~&!vC2!s\%4!s\-2!s\%!vC8I!vC@J!vC-N!wo$LfKQ43fJfR!vC'NfPf1!s>$!vC7!tZ'SfR!vo$LfK!vCA!|^R!v#22zf_f1f[fQQ2{fL!|^I!vP%1!vP-0!vP%!|^+!sF'SfR!|^0[!yQ,!xm$1!yT%S4QO3!uc'!|^6Q!|^?!y2I\f[!y67O<f[fQfLQ44fK!y/2!sY%6!sY-2!sY&!y/7K!y/@L!y/-P!zW$NfMQ45fLfT!y/'P!#zl%M!y/8!tZ'UfTf0!#9/$!y/;!v/H]!v19O<f\fR!tj&!v/2!sY%7!sY-3!sY&!v/7L!v/@M!v/-Q!wR$OfN!#4{%VfNO3S4RfMfU!v;'Q!#vM%N!v;%4!v;1!tf'VfU!zJ%fN!v;9!|<Q1Tf^!vG9O<f]fSfNQ4RfM!|V%cf1f_fUQ2{fP!|VI!t&%1!t&-0!t&%!|V+!sF'WfV!|V0_!vR,!ub$1!vI%S4SO3!#5K%!|V7S!|VE!yD:_!v#9O<f^fTfOQ47fN!yD2!sY%9!sY-5!sY&!yD7N!yD@O!yD-S!wH$QfP!yD&XfPO3S4TfOfW!yD'SfUf1!sJ$!yD$6!yD1!tf'XfWf0!#8t$!yD3!v&?`!v+9O<f_fUfPQ4TfO!v&2!sY%:!sY-6!sY&2!v&-!#JS$!u~$:f2fO!v1@Pf3!v1+!#@q$RfQ!v1&YfQO3fPfX!v-'TfV!#A6$Q1Ff3f7!v-1!tj'YfX!vZ$RfQ!v-1!|DTbfa!vE7O<S4UfafWfR!tx&ZfRO3S4VfQ!|S%gf1fcfYQ2{fT!|SI!t9%1!t9-0!t9%!|S+!sF'[fZ!|S0cfU!x$$SfRfSfRO1fQfYO9S4WO!#Ai%!|S8W!|S?!yF4!uf+!uZ&!y+/!u1%<!u1-8!u1%f4!y+/!%?}$fQ!x}@Rf5!x}+V!zQ$TfS!w'&[fSO3S4XfRfZ!y$'VfXf1!sJ$1Ff5f9!y$1!tf'!vm%!v&&!y$%!{w6c!x^9O<fbfXfSQ4XfR!uq2!sY%=!sY-9!sY&5!{w45!{w%5fR!ux@Sf6!ux+W!z-$UfT!ux&\fTO3fSf[!uu'WfYf2!sG$1Ff6f:!uu1!tj'\f[!#@u&!uu%!{oTffefd!v?5O<fef[fV!tm&^fVO3fU!{i%kf1fgf]Q2{fX!{iI!t3%1!t3-0!t3%!{i+!sF'_f^!{i0gfY!wt$WfVfWfVO1fUf]O9S4YO3!}i&!{i7Y!{i?!y21!uu8fZO<fdfZfU!uw&]fUO3fT!y;2!sb%?!sb-;!sb&7!y;48!y;%8fU!y;@Vf9!y;+Z!tY$XfW!tS&_fWO3fVf^!y;'Zf\f5!sG$1Ff9f=!y;1efdf@!vr%f4!vK'!tK+!tf'9!tf%9fV!tf@Wf:!tf+[!vC$YfX!tf&`fXO3fWf_!tf'[f]f6!sG$1Ff:f>!tf1ffefAfc!vR$5!}@&:!zyVjfifhfg!{%3O<fif_fZ!tk&bfZO3fY!zy%of1fkfaQ2{f\!zyI!t3%1!t3-0!t3%!zy+!sF'cfb!zy0kf]!wA$[fZ!y'$1fYfaO9S4ZO3!|s&!zy7Z!zy?!w{';O2S4[Q1:f;fX!w~@Zf=!w~+^!w9$\f[!v9&cf[O3fZfb!w~'^f`f9!sG$1Ff=fA!w~1ifhfD!u_%f8!u8'!tI>[f>!tI+_!wb$]f\!tI&df\O3f[fc!tI'_faf:!sG$1Ff>fB!tI1jfifEfg!wH$9!}[%O:!yGTnfmflfk!yO3O<fmfcf^!ti&ff^O3S4\f]!yJ%sf1fofeQ2{f`!yJI!t6%1!t6-0!t6%!yJ+!sF'gff!yJ0ofa!v}$_f^f_f^O1f]feO9S4]O3!{D&!yJ7]!yJ?!wa7]f@!wa+!t@+Q4\!t=%!wX%afcf<!#77$Ff@fD!wX1mflfH!u8%f<!ti+2bQ4H!#5y/o!v+$I!w<-EfefdO<S4^fAO4S4_Q4H!x9Jf2Q2zfwf1fsfiQ2{fd!wW,S4`!wZ?rfqfpf1!xr-0fhfg!wZ-!sF'kfj!wZ0sfe!u\$cfbfcfbO1fafiO9S4aO3!yW&!wZ7a!$A,<l1p!s3$lQ3E!#:&/o!za9O<fnfdf_!z_&gf_O3f^O7S4!w5$!$=k,f0Q1Sfqfgfu!$=W$b!$?3IlfNQ4_f9O6Q1S!t<$rQ4^Q2{f_!sh-AO6!$A1%!tX%hf`O!%4A$!x,>zfvQ1Tfs!wI$M!uZ-IfifhO<frfhQ2{fc!t7-E!%;E$!sZ%1!sZ-0!sZ%O3S4c!w~&!sI'lfk!w~0tff!va$dfcf2fbfjO9S4dO3!vr&!wz7d!$Qo?fQ48!s[$0!|W,_fBO2S4eO1S4fQ24g01=PS4gQ4gfqQ4fO2S4hQ!%Kh+4iO1S4jO2S4kfqO3S4l!tV%Q1b!#|[$Q4eO2S4m!s7,2{!s/-dfqO1Q4mO2O2S4n!$0B/4o!{u/pO2S4q!sX&O3!$#Z,WQ10O1Q1d!tI%O1!s?$0g01=g!t\'df1!sI$f0!sc%WQ10!%B,$g01>D!$&i$O!#v+$!$g;&4kQ4q!$3`J4fQ4m!$1wHQ4eQ4e!$%C&eO2O<S4rQ4jQ4p!$1p@Q4iQ4o!ta8g01>gS4s!tf-!s@%!w1&!uX&2i2m1m!t_$mi2n1n!s1$nS4tg01?GS4uQ4hQ4n!um9!t,/4tQ4uf!wW'!$3Q+q!wu%v!v0&4rOB!yG'!x='!sS'!xK,wOBO<OB!su,4vO<!$9$/!se$Of`!sV%xfqO!$k@'cQ1Ff_O!$'d&`!#?#$!tX+y!$,u84x!$Hc%_O1S4zQ1hf`O1S4{O!$9DN_O1Q4z!$7_I_f_!$7_%_!$Hc&`O1Q4{!sfJ`f`!sf&`!$l%%!vN0fXO4S4|Q4y!$:F+aO1Q24ftO!$:F/aO!$:F&t!$:F14!$:F<a!$:F$a!$:FKafa!t}&a!$:F&t!$:F't!$:FEt!tp+!ys'!u>$O<O<fZO4S4~Q4}Q1vfu!$:F-u!xe$50Q1v!sc%!s?'!sc$S51!$2l$Q2{fcfFO2S5!yF$!$2v+Q!s7%!#3?$c!s7'S53Q52!$3'+Q52!$3+-53!$3+1Q2{fdfGO2S54O2S5!#7n$w!#5O+w!$ga%56!tM36!tM36O2S57Q56!tM/6!tM07!tM5Q1dfxO1f!xH$!tL/f!$pD,S58O2S59!tP18!tP3!sK$:Q58!tP/8!tP0:!$JR+5;!#3~,!yv05<!tW+fjO2S5=!$78/j!tF1!sI%>fj!tD,fj!tC0>!tC-?!s[&kO2S5@!t6,!s6$A!t60k!sh,@fk!t+-k!t+0@!t+-B!t+&lO2S5C!$8N1!$/]0!s%5!$8c7!sp$D!s:1!ug$E!$8n$5F!$8n%S5G!si4!$@;$3Q5DO3S5H!s=4EO3S5I!so$O3S5J!so&K!so&!s/,!t%=!ta&pO2S5LO3S5M!sH'7!sQ:nO2S5NO3S5O!sH&!uV3iO2S5P!s:&4:!u_&QO3S5RO3!s$%!ty&S!vU:mO2S5TQ5J!sP+U!uB'U!sY3!tM3!xy$V!tD&W!sg+X!t9:qO2S5Y!sr'!uu4!u\,V!s/'!uQ/6!uG'!wI%Z!t=+[!t~'[!t~4HQ!te-\!sN'!v%4!tcS4:!tZ/!$?[$!t&&\!s/31}Q5Z!sI0X!v~3!s/,!sA+!y]'!yx8!$@n'!s$Q!$AA8!%iH&!$A:/7O2S5]f4!$A:-f!s_2!sO$6O2S5^f9!s5&9O2S5_O4f3!sL0!wE$`f5!su/O4!$B0q!$WABL!$>^&BO2S5a!%dw'!%i?G4?!#8+$bQ2RQ!sc+O!%i2X5a!%gh/!sSBb!$|L/O7O7S5c!$A{C!vZtQ!vOOA!vO+d!u4$!sc'S5e!vR>V!$C3:;!%l&$!uk~!uk8g01?nS5f!uO02P!uO%gQ2WO3S5h!y_Q!#>e&i!y_$h!y_bh!y_Oi!y_4!y\~!y\9!vj&NQ3?O3S5j!u/Ig!vJ$j!vJbj!vJOg!vJ~!vJ$!{O9<O6!$KODR!ve&5a!$P/,I!ym%kO3S5l!vHE!tM9=O6S5m!$PGJ!tv>g01@QS5n!tu$bQ5dO3S5oQ2L!%tp-!$OmuKQ2SQ5k!#3t'p!u`;>O6S5qO!$QC~!#5J+r!tT;?O6S5sO!$Q;I!vm%3?!s/&5i!#40%tO3Q!%|@/8!s$1!$QVF!s+$hi2o4__x!$Q<$oi2p4__x!%o:$pi2q4__x!%oB$qi2r4__x!${|$ri2s4__x!%oR$si2t4__x!%oZ$t!s+$!$RJ/!s+$ii2u4__p!t+%u!#ItN!#K?,4O2S5u!#J~$f6f4!#KA,!&$e%5v!sD'!#KC,w!sk&!sa+8f4O3S5x!sd%5vf!#u`%!#O',2{f:!#ON-y!#LF&f3Q5y!#O--y!#Lc$2a!sj75f3O2S5z!sd+;Q5z!sd/z!#MI,f;!#Q=,xQ19f>!s?&4Q2{f8f9O!$U['?!s@+!sY,=Q1bf;f<O2S5{f7!t3%4[fB!t=+!uG&f:O2f!%wd'Q1bf8Q1bf9!#P{-f:O3!$Uw7!s+A!$V=6o!s+$!&>w$q!s+$r!s+$!&?W$!&=Y$!$Va5!s+$uf0Q1:fo!$Vg&fQfn!s/$Q2{fnfQO2S5|Q!$Vp+Q5|!wS$f7f3f1fQfnfoQ1dp+01AO1f5f9f2f4f6f8f:f>fEfjOF!$W:$i2v2z9!s2$vi2w2H!s2%wi2x2z8!s2$xi2y2H!s2%yi2z2z7!s2$zi2{2H!s2%{i2|2z6!s2$|i2}2H!s2%}i2~2z5!s2$~i302H!s2$3!%?:<4Q4lQ3!&@E$!#h1&`fCO2O1S5}Q24Q!#h%$rQ5}O2!#g~+O1S5~O2S6!#[b$!#kT?wQ1TftfsfrfNfp!#jz'JfjfiO<fsfiQ4`fF!#kH$!sN%1!sN-0!sN%O3S6!&Kr$7!sI+mfl!#kH/2fgfifhfefd!#mG%lfdO3fcfkO9S62O3!#oH$!#kR662O3O!#kR<DQ2b!#u'%5~fdfff?fbfaQ1FfCfGO9!sB$!u}7!u'@f!ta?f!t`Al!%?}&!%Cl<!vOA2[Q4Mf2!s-%g01A4S63!#u8-Q4L!tX&BfJO4Q1[!x|&uQ1OQ52!sJ$!#n%+64!wE$BfeQ4`!s'$O1fFfJO9!%@&,000!t?,QfifgQ2{fF!#5],65O1S66O2Q1[Q!sz,fdQ1FQ65fJO9!sh%Q2dg01AnfBQ66O2S67fd!s\62{Q1!t-08!sl'!sP+g01CH!sm$!yE$efdQ!sL$g01DeQ1bfJg01F=!#xO$67O2g01FZ!tF&!s$$1!u[21!s4?S69!zH@9!xf@bg01H5fa!uI,g01HWS6:Q1:!s=/Q1!%Do'faO2Q63!sD/O3Q63!#wU-Q2[Q!sj%c!sj9cO!$/Y@zfzQ1TfwfvfufQ!#vJ%pfofMfmflO<S6;fvflQ2{fg!wV/<fI!~Z%!s`%1!s`-0!s`'=!#{|'!sI'pfo!{133!zo,EfM!zo/x!#51%ffIO!zu2fjflfEfhQ6<!s'$O1fIfMO9S6>!zu1S6?O3!#{n$!w|8?!w|;f1Q1:!|f0!#pE-d!#pE$e!v&%@fvO!#pE0dO2S6A!s3&eO2S6BO2Q1dfv!sX%C!#pK86@!#pK%dO1S6DQ1hfeO1S6EO!#pKNdO1Q6D!#mdIdfd!#md%d!#pK&eO1Q6E!sfJef!#vq%fe!#pK%v!u^&!#mu+!uk&FO<f]O4S6GQ6C!#pZ+fO1Q24fyO!#pZ/fO2S6H!#p]%y!#p]16I!#p];f!#p]$f!#p]Kfff!u7&f!#p]&y!#p]'y!#p]Ey!tp+!uf'!uA$O<O<f_O4S6JQ6IQ1vfz!#pD-z!v2%KQ1v!sc%!s?'!sc$S6L!#k+%iO2S6M!#Fk/iO!#l<0!sI$Nfi!#Fs,i!#k6-6N!#Fq+6OQ5>Q14Q5=Q5?Q5@!%\R_!#QXBSQ2W!#OMI!%\++!#RWF!s}+!#LFI!%[h':!#q[-!#Fz11!&C9$!#3+%2!sN+3!%[t@n!%;G$6Pfnf9fiO4!tL$!$tx$|!#Ch$!#Cb$!#C\@!tE&e!tE,!%OS$!s6'!us$t!|B&1!|B%{!u<%!#4D&h!#4D$2O1O2fzO2Q3Jfyfo!$2U%zfyfx!#7U%t!#7U+O<f3!#BV%rf3O3fi!%Hn$zfpf~Q1Tf{!s`$U!s`-QfqfpO<S6QQ2{f!$#X,fMO6!{0&!sx%tf5!zT%!$G40}f|!s}&!t_0O<f|frf6!sc&uf6O3fl!$G41!sb%W!sb-S!sb%S6RfO!$G7$!$:'35|!$9}%r!t8$pf8!t2&wf8O3fnfv!$:-&rftfM!sG$1FfQfU!$:--:f8!yS/!#<D>p+01FQ1Tp+01Cp+01Bp+01Af\f~!ut+XfxfwO<!sD$fwQ2|fTO6!sZ61!sZ-0!sZ%S6S!#<J&!sO2{fz!#<P+!#<H'PfXO4S6TO3!w2%!#;R7T!#;R$S6U!$9E5312C1pB1131i322E!v3$32i332E!s>%3i342Hn!s2$4!vQ$Wi352Hi!s8$!%qz$X!s+$Y!s+$[!t&$3!};1!#?I-V!s>0D!#R%$NQ1O!sK+1S6WQ24!#6K$!{n,gO1Q6WO2fy!{j%xfn!z7&!{h8fnO!%^8'!y,&q!}<,fh!{v%yfof}!|V,T!sl-P!|V%S6XQ2{!u@5fL!{|2s!t+,!|&5!|$8fqO<f{!te,!|m'!tu-k!|62!sn%V!sn-R!sn&N!|3:2{fmfPO2O1S6Y!|<$q!tJ$o!tD2v!tD-mfu!|H'qfsfL!sS-1FfPfT!|N-6VQ!&In$!{I%@!{=$Y!ue-UfuftO<S6Z!sL$!|n<f2Q!{f$!zg7!s-$ag01I;S6[!}X<!tQ%!|F%!t[%[!#4D,WfwfvO<S6\!sO61!sO-0!sO']O3S6^!}H,!sR-zfyfO!#57%!},+fW!#EM6fYQ6[!ty9!sw&~fZ!y8-VfvfuO<S6_!sL?0!sL%!#37-!sI'yfxfN!yw&!tj,V!tj/fUg01IUS6`!t^&6ZQ6Z!#IP'!x2'xfwfM!|`%O:S6a!ss&UfUO3S6bO2Q1p!sd%O2Q6`Q6aQ6b!%X\'UO2!#xZ$O!$Cl9!vz=!#5D5OfWO4S6cO3!w=3!#5D,c!#Ip:e!#7e%CQ6Zf~ftQ1FfQO6g01J0f~ft!sB+QO5O6pB0131!s+$!sh$33!s+$!#di$W!s2$!#ca$X!s+$Y!s+$[fff0faf_f^fVf6fTf@f8f1O?pB212e!sz%f0O1!#O0-dO2fw!#M1%vQ1OQ54O1S6dO2S6e!#U$-f!#3<%O!#55&fmfKfkfjfC!$Id$Q2{!#?N,2S6gfGf6fbfaQ!#Hj$!#F1/!#Ez+6LQ6MQ!#Dq~!#Dq02WQ2L!%U_+!#kjY3AQ!%W9dWQ2S!#p}%3?!#k6$6!#x@H6hQ2SQ!%Xm'!#F1T!xp,0O2Q19f2Q1:f!#;X+!#<,/2{!#F7,2S6i!#Mj$6i!sU&!#FI?!t7+nO2!#FKa!y^]!#ld/!%HF,!%G`E!xn:!%\,ESQ!%G1/!#rjXXQ!%Em]4DQ2Y!zdE!uCJB!z+0!#rYN!z:&B012M!#q:39Q46Q1:!&kq$!zK%4Q!%DB&4Gf6!zN,Ff3O2!sB$!%D;Rf0Q6P!sj&mO2fmfnfPfDfhfiO8!zMZ48!#Dh%6gO1S6jfxO!#Vj+Q6gO2S6k!$Bw%O2!#V[86jQ6k!$PYI6gQ6g!#Ug%6gO2O<S6lfx!t0&!#V$+!t=$O<!|=D!$DQ'i!~;/mO!#s]0!s7%!#Up+!s7$S6nQ6m!#s`,6m!#Us/nQ!$GG4j!t4/oO2Q14Q5AQ5BQ5C!t+$w!$BQ%!#W>/l!s{+5Cfl!#W4,l!$CD/C!t?2f!u+$!$C>@!$<U1IQ5R!%TS3!$:5M4O2!$:294=!s?1!$9RqY!#}pAbQ2RQ!%TDF!sl?!%S>%!$-`'4A!$-6t4E!$,vL4@!#;w%p!uNa6p!$101!$&'89!$83I!wOCSQ5t!#?`J!#@TD!xC+!$,@|!t1-!v89:O6!$,:J!#9>$5i!$+y3!#9@Qo!#9F/B!$'}+!s+$!$'u@x!%W:-3!%WM'Q2_f5O!$%A+7!sH&1Q2{f3!#4h-q!#5L-!'6u$f8!s`%:f5Q1b!sU/O!#pE/5O!#aT26O2!'5N$:f5f6O2!$%#]!$$aAp!&{G-5Q1FO3!$+f+p!uW/rO2Q2a!#6}%pO2f3fp!$$b%DO1f5f4f6f9f;fkO>!#<$,z!s+${!#<4RO4Q!%gg%QQ1OfGO1Q6jO2S6sQ6fO!%s0'mQ6kO2S6t!$X@,!$XI,vO1Q5!x-$S6u!wE/S6vO!%hB96sQ6t!#ohMGO1Q3!$fuIfGfG!#Q<%G!#<z$jQ6kQ6lOBQ6fQ6v!$eJIQ6eQ6u!$ewJ!#p3'6FQ6dQ55!#??I54Q54!#>~%54!#q$$!$fF3!$f6$!#?;LhfKO2S6w!#=f0Q!s7%!#?5-wO2S6xQ6w!|g/w!#?5/x!#?55ifLO2S6!%r%%!$_S-!#em%S6z!tJ3z!tJ3zO2S6{Q6!$5;-6!$5;-Q6{Q!$_S7}!$_S-59Q5;Q!$^-,Q2{f!$o8-6|!tY3|!tY3|O2S6}Q6|!tY/|!tY0}!tY3!}b$!tB'!%|G$!#Aq,S!t11fSO2S6~fS!#A{,S!t-0~!#A{2T!t,/s!t,2s!t,2sO2S70fs!t,-s!t,/70!t,3tO2S71!t0,t!t02t!sb,1ft!s~-t!s~0!%qj3uO!#D&5!#8^9!s%8!#DH0!$[g%vO2!s71!ug$2Q5DO!$]_'73!sc:uO2S74!s:'!$_11!u~$5O3S76!sH372O3S77!$[Q2!s_&oO2S78!sZ35TO3S79!$\U+!$[j2EQ4;!$Yv2S7:!$[s0!u8+7!$a8:rO2S7;O3S7<!$\l+!s/&T!tL65EO3S7=!t>'>!s,%?!tC9!vJ'7;!w#/!sM&!w,5!vX+!vJ,!tZ-!tC%S7@!s,%A!u^A7<Q!sP'B!tkB!tD>N!uo,!s/&E!$`%%S7C!s,%!uN$S7E!w?;5!th6!t5;79Q!s}%O3S7F!s,%G!t#;!sm'!yI,YO3Q!wX'H!v=D!tJ&!zL'!zA+!z385FO3S7IO!z'0J!vwA5D!vJ&!sM9!w=47;!s_'L!s/'O!tb4!wO-5QO!{f2!wH;7J!sB;2Q7H!sB47G!s73E!t$<B!t$;4Q7A!sB:!~w,4O3S7K!v0,7D!vNH!y2%!tb<?!uH5:!sS9K!t'4!wJ@!xo1!sy%!$gQo!#TH/;Q5_!'Qj$!s=$!$gT$=Q!'Wj%!$gV45^f;!&&R,!$gG&!$g=$!s^$;!#mc&!#TkB!$d,r5mQ!$bvA5q!$^m~!$^m<k!#hyG!#Tc%k!#TUC5s!$ZzJ!$a/yQ!#VP$7L!uNH!$c8$!sS+!#V}Y7L!#V}G@!$h2~!$h2<Q!$h,/CO2S7M!vC&N!vCH2N!vC$!'X]a7N!vCHA!vCx!t:9B!$d:B7M!#]B+!$j~'!$ke%7O!$k9,!&FV$7PO3S7Q!vFbQ!$glM!to%!$k8~!$k8El!tyIP!vj$!$g`[C!wsDP!v&U!~z@oQ2LQ7O!uT+!#`xc!$u8,!#`xW5!#rAA5kQ2S!$y20!t6Y!$gu;D!#a^L!$gr+iO3!$k^/!$gd2!#au]!%KN$q!s+$r!s+$s!s+$ti365__x10pB0136i37!s5$!$&m$!$gz$!#bY;i384__p!$'G$8i394__p!sZ$39i3:4__p8!s4$:!#QT\!$gG&f<Q!$g:,=!#cC+!#SD%7O!#`}&2f7O!$e_12Q!$f:0!#aB+6!#W],7R!sj+4Q7R!#W@,7R!#d$$A!si7>!si/!#W+'f6Q7!#Vz,Q7!#V{$fC!#eM,E!sQ&?Q2{f=f>O2S7T!sZ/T!#UP,!'%>$3S7U!tS7:f;O2S7V!sT-7V!u}'GQ!s['=Q1b!t8%!'&X$!#f++;!tD+!'ra&:f>!w-'!#fD/=O2!'1T&5{f=O!+$lS!#fiQ!$hj?36!s+$7!#g;@!sJ$8!s+$9!s+$:!#gM$x!&@q'2{fwfZO2S7WQ!$i#,2{!#g2%J!uo%!v}+9!wS$!s3&!%?H$Q1:fZ!sc%!#gw'xO2f;f=!sk-3f1fZfwfxf9f7f5!$ig,<f>fBfCfNfsON!#h9$i3;3z11pB213;i3<3H!s3&<i3=3z10!s3$=i3>3H!s3&!#hs$v!s+$w!s+$x!s+$y!s+$!#i,[f5!&C%8!$;h'XfzQ!$]>%!$]/%!$\jB6>!$[]?>O3O!$8k7!tUB{Q1T!$BP%R!$E9,NfnfmO<fwfmQ2{fh!}k/XfJ!$_/$!s]%1!s]-0!s]%!u@+!sF'qfp!$j`-!$8b%y!$CJ%gfJ!$^m3kfmfFfiQ7X!s'$O1fJfNO9S7YO3!%[N$!u}77!%oG9!$b/A|!$H8+S!$H8,O!$H8$fxfnQ6mfK!ul%!sN%1!sN-0!sN%!ul+!sF'rfq!ul6zQ1OQ6w!uf2lfnfGfjQ6m!s'$O1fKfOO9S7ZO3!%^8$!uf8!%j4?!xa:}Q6XfyfoQ6o!$I_$!$J@&1!$I5,0!$J@$!uJ+!sF'sfr!uJ6{!uJ$y!uJ2mfofHfkQ6o!s'$O1fLfPO9S7[O3!%]N$!uJ8[!uJ3!u=9~Q6QfzfpQ2{fk!z^/\!$U'$!$U^&2!$K],0!$U^$!uL+!sF'tfs!uL6|!z^&jfM!z^4nfpfIflQ7\!s'$O1fMfQO9S7]O3!$sX$!uR8!%h`1!$TADAQ6Rf|frQ2{fm!u\/^fO!u\%!$IR$1!$N?,0!$V]$!u\+!sF'vfu!u\6~!u\&lfO!u\4pfrfKfnQ7^!s'$O1fOfSO9S7_O3S7`!$QB%!u_7_O3O3S7a!zZ;!x:0!u_0!uP34!uPB4!uP&!t]-!tE%!t03BQ1T!$W?%X!$Qg,TftfsO<f}fsQ2{f!%aq,S7bfP!tY%!s]%5!s]-1!s]%!tY+!sF'wfv!w'5p+01@Q6Y!v{0!$Q5&7b!s'$O1!$Q4$S7cO3!$^$%!vx'1!vx-!$I}%!yQEEQ6\!vx$fvQ2!$T9,O2S7dfSO6Q6]!$My-!$Kl:!u;/C!yC&pfS!yC4tfvfOfrQ7d!s'$O1fSfWO9S7eO3S7f!$LH<!sG%g!#4w<!x3-DQ6_!tv%uQ6rfR!$\n'!$PW'7!$PW,3!$PW4!sN&8!u\&!tf44Q!tX%!sX,!$]B%9!$]B2!v6/D!v6&qfT!v64ufwfP!ys%r!wJ/hfsQ7hO1fTfXO9S7i!$^&35!vB-iO3O3!xcEI!v,&F!xp$!ti$f_p!$Ug1~f}f[f{fz!$`Z$EfzQ2{f!$%R,S7jfW!vy+!sr/1!sr70!sr%!w,/!sU0f~f}!vV9G!vV&tfW!vV4xfzfSfvQ7j!s'$O1fWf[O9S7kO3!};%!yc8kO3S7l!yc=!tm$Dp+01Cf;!u?$f}f|!tm9F!tm&sfV!tm4wfyfRfu!u4$!vX/mfuQ7mO1fVfZO9O3!#4i$!ty+8Q7lO3Q!$[0=!x7%L!wC&Ip+01H!vJ$fb!vx,p!$eI1^f~f}!x=%Hf}Q2{fx!tc/nfZ!x=+!sx/1!sx=0!sx%!xC/!s[4!sQ%!vZ9JQ1OQ7W!vT2{f}fVfyQ7n!s'$O1fZf^O9S7oO3!}m%!xC8o!#@v8f=!$\m5!v^%K!ud&!u&%p+01Ffa!u_7p!{,$]f}f|!v^%Gf|Q2{fw!v^/pfY!v^+!sx/>!sx=0!sx%!v^/!s[4!sQ%!v^9I!z:&vfY!z:4zf|fUfxQ7p!s'$O1fYf]O9S7qO3!#5Q$!vd8q!vd1f9Q!$^b'!vS%J!uY&!tw%p!~z$`!uT8~f\f|f{!vP%Ff{!tx$!vP/rfX!vP+!su/=!su:9!su%!vM/!sX4@f~!vJ9H!vJ&ufX!vJ4yf{fTfwQ7r!s'$O1fXf\O9S7sO3!#=d$O:S7t!vM&9!vM-s!#@R$uO2f5Q6`Q7tQ7uf1f0!$a0&i3?2F!$^}$?i3@2F!vw$3@!&|?110!&|?,012ei3A2F!#[z$A!sR+1!sR;B3OL!t#%B!sS7!&$E$!sS'C3D!sS&C!sS=i3D1epB213Dp!$`H'n200212b!sR%2!s[$!s'$i3E2b!#S5$EpB212bQ2dQ1!'7O$g01KXQ1FO1O6!#:<8!&#wBQ!%=T't!x4&bfE!x43O1fffhfAfdfcQ1FfEfIO9S7v!&$E>7v!#M3:eQ1[Q60fd!sc$bfa!$m>%ifaO3f`fhO9f3Q5~O1O6frf0O!%@F$efaf`O1g01L:!%>6'ifh!&;l,^Q!%v6$!%sX/!%sI+!%s:&!%8P$!#_v,d!#Xy&Q6Afd!#]k+fd!$4<-6A!#`$+6B!v]$!st$e!st2e!sX,Bfe!st-e!st0B!st-HQ14Q3sQ3vf0fifdO!'7t-!#XJN=!vK&WQ4bf9O6i3F2E4!y}$F!s+$2!|+EG2E!{&%G!sRC!sL$3!sL'1!|R<H2T!|~%H!|QEI2h!sR%I!sREJ3OL!sS%J!sSEK3D!sS&K!sS?!}M%213!$cQ$W!s2$5Q3XQ3[!$l,$!$km&!un?!wI$3I!z{,Q2zQ24fLO1Q!'uf&f8O6g01Ma!s5$LQ2x!s:%!t4/!$lu/Z!s+$!${N$\!s+$]!s+$!+C\~!+C\9i3L2IHpB013!#k8$Ef0O!tD%Eo").
Qed.

(* ------------------------------------------------------------------------- *)
(* 5.  [gen_bitlen]                                                          *)
(* ------------------------------------------------------------------------- *)

Lemma brel_bc_replace : forall t FC DL HP DP BC BC' T hp dep blc blc',
  brel t FC DL HP DP BC T hp dep blc -> arr_rel BC' blc' 0 16 -> arr_len BC' = 16 ->
  brel t FC DL HP DP BC' T hp dep blc'.
Proof. intros t FC DL HP DP BC BC' T hp dep blc blc' H R L. destruct H. constructor; assumption. Qed.

Lemma fill_zero : forall BC (blc : Base.zarr), arr_len BC = 16 ->
  arr_rel (arr_fill BC 0 (DS.MAX_BITS + 1) 0) (RT.arr_zero (Z.to_nat RT.MAX_BITS + 1) 0 blc) 0 16
  /\ bcr (arr_fill BC 0 (DS.MAX_BITS + 1) 0) /\ arr_len (arr_fill BC 0 (DS.MAX_BITS + 1) 0) = 16.
Proof.
  intros BC blc HL. change (DS.MAX_BITS + 1) with 16. change (Z.to_nat RT.MAX_BITS + 1)%nat with 16%nat.
  assert (F : forall i, 0 <= i < 16 -> arr_get (arr_fill BC 0 16 0) i = 0).
  { intros i Hi. rewrite arr_get_fill. unfold arr_inb. rewrite HL.
    replace ((0 <=? i) && (i <? 0 + Z.max 0 16) && ((0 <=? i) && (i <? 16))) with true
      by (symmetry; rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt; lia). reflexivity. }
  split; [|split; [|rewrite arr_len_fill; exact HL]].
  - intros i Hi. rewrite F by exact Hi. rewrite RT.arr_zero_hit by (cbn; lia). reflexivity.
  - intros i Hi. rewrite F by exact Hi. lia.
Qed.

Lemma rt_gb_install : forall k T blc ol sl (ts : RT.TSt),
  let ts' := RT.set_statlen sl (RT.set_optlen ol (RT.set_blcount blc (RT.set_tree k T ts))) in
  RT.ts_trees ts' k = T /\ RT.ts_blcount ts' = blc /\ RT.ts_optlen ts' = ol /\ RT.ts_statlen ts' = sl
  /\ RT.ts_heap ts' = RT.ts_heap ts /\ RT.ts_depth ts' = RT.ts_depth ts
  /\ RT.ts_heaplen ts' = RT.ts_heaplen ts /\ RT.ts_heapmax ts' = RT.ts_heapmax ts
  /\ RT.ts_maxcode ts' = RT.ts_maxcode ts
  /\ (forall j, j <> k -> RT.ts_trees ts' j = RT.ts_trees ts j)
  /\ RT.ts_symbuf ts' = RT.ts_symbuf ts /\ RT.ts_symnext ts' = RT.ts_symnext ts
  /\ RT.ts_matches ts' = RT.ts_matches ts /\ RT.ts_bw ts' = RT.ts_bw ts.
Proof.
  intros k T blc ol sl ts ts'. subst ts'. cbn.
  rewrite Z.eqb_refl. csplit; try reflexivity.
  intros j Hj. replace (j =? k) with false by (symmetry; apply Z.eqb_neq; exact Hj). reflexivity.
Qed.

Lemma gen_bitlen_rel : forall s0 t FC DL HP HL HM DP BC OL SL MC (ts : RT.TSt),
  brel t FC DL HP DP BC (RT.ts_trees ts (tk_of t)) (RT.ts_heap ts) (RT.ts_depth ts) (RT.ts_blcount ts) ->
  HM = RT.ts_heapmax ts -> MC = RT.ts_maxcode ts (tk_of t) -> OL = RT.ts_optlen ts -> SL = RT.ts_statlen ts ->
  0 <= HM < 573 -> -1 <= MC < DS.sd_elems t ->
  0 <= arr_get HP HM < TM.tsize t ->
  (forall h, HM + 1 <= h < 573 -> 0 <= arr_get HP h < TM.tsize t) ->
  dlr t DL ->
  GBM.gb1_ok t MC 573 (bt_upd s0 t FC (arr_set DL (arr_get HP HM) (wrap16 0)) HP HL HM DP
                         (arr_fill BC 0 (DS.MAX_BITS + 1) 0) OL SL MC) (HM + 1) 0 ->
  (let '(X10, ovf) := DT.gen_bitlen_loop1 573 (bt_upd s0 t FC (arr_set DL (arr_get HP HM) (wrap16 0)) HP HL HM DP
                                                 (arr_fill BC 0 (DS.MAX_BITS + 1) 0) OL SL MC)
                         t MC (DS.sd_extra_base t) (DS.sd_max_length t) (HM + 1) 0 in
   ovf <> 0 -> GBM.gb2_ok (DS.sd_max_length t) 573 X10 ovf
               /\ GBM.gb3_ok t MC (Z.to_nat (DS.sd_max_length t)) (DT.gen_bitlen_loop2 573 X10 (DS.sd_max_length t) ovf)
                     (DS.sd_max_length t) DS.HEAP_SIZE) ->
  exists DL' BC' OL' SL',
    DT.gen_bitlen (bt_upd s0 t FC DL HP HL HM DP BC OL SL MC) t = bt_upd s0 t FC DL' HP HL HM DP BC' OL' SL' MC
    /\ brel t FC DL' HP DP BC' (RT.ts_trees (RT.gen_bitlen (tk_of t) ts) (tk_of t))
            (RT.ts_heap (RT.gen_bitlen (tk_of t) ts)) (RT.ts_depth (RT.gen_bitlen (tk_of t) ts))
            (RT.ts_blcount (RT.gen_bitlen (tk_of t) ts))
    /\ OL' = RT.ts_optlen (RT.gen_bitlen (tk_of t) ts) /\ SL' = RT.ts_statlen (RT.gen_bitlen (tk_of t) ts)
    /\ RT.ts_heap (RT.gen_bitlen (tk_of t) ts) = RT.ts_heap ts /\ RT.ts_depth (RT.gen_bitlen (tk_of t) ts) = RT.ts_depth ts
    /\ RT.ts_heaplen (RT.gen_bitlen (tk_of t) ts) = RT.ts_heaplen ts
    /\ RT.ts_heapmax (RT.gen_bitlen (tk_of t) ts) = RT.ts_heapmax ts
    /\ RT.ts_maxcode (RT.gen_bitlen (tk_of t) ts) = RT.ts_maxcode ts
    /\ (forall j, j <> tk_of t -> RT.ts_trees (RT.gen_bitlen (tk_of t) ts) j = RT.ts_trees ts j)
    /\ RT.ts_symbuf (RT.gen_bitlen (tk_of t) ts) = RT.ts_symbuf ts
    /\ RT.ts_symnext (RT.gen_bitlen (tk_of t) ts) = RT.ts_symnext ts
    /\ RT.ts_matches (RT.gen_bitlen (tk_of t) ts) = RT.ts_matches ts
    /\ RT.ts_bw (RT.gen_bitlen (tk_of t) ts) = RT.ts_bw ts.
Proof.
  intros s0 t FC DL HP HL HM DP BC OL SL MC ts H EHM EMC EOL ESL HHM HMC Hroot Htop Hdl Hg1 Hg2.
  pose proof (ml_range t) as Hml. pose proof (tsize_le t) as Ht.
  unfold DT.gen_bitlen. cbv zeta. autorewrite with btupd.
  unfold RT.gen_bitlen. cbv zeta. rewrite <- EHM, <- EMC, <- EOL, <- ESL, ml_agree, base_agree.
  rewrite <- (brel_hp_get _ _ _ _ _ _ _ _ _ _ HM H) by lia.
  destruct (fill_zero BC (RT.ts_blcount ts) (b_lbc _ _ _ _ _ _ _ _ _ _ H)) as (FZ1 & FZ2 & FZ3).
  assert (B9 : brel t FC (arr_set DL (arr_get HP HM) (wrap16 0)) HP DP (arr_fill BC 0 (DS.MAX_BITS + 1) 0)
                 (RT.t_setlen (RT.ts_trees ts (tk_of t)) (arr_get HP HM) 0) (RT.ts_heap ts) (RT.ts_depth ts)
                 (RT.arr_zero (Z.to_nat RT.MAX_BITS + 1) 0 (RT.ts_blcount ts))).
  { apply brel_bc_replace with (BC := arr_fill BC 0 (DS.MAX_BITS + 1) 0)
      (blc := RT.arr_zero (Z.to_nat RT.MAX_BITS + 1) 0 (RT.ts_blcount ts)); [|exact FZ1 | exact FZ3].
    apply brel_dl_set; [|lia]. apply brel_bc_replace with (BC := BC) (blc := RT.ts_blcount ts); [exact H | exact FZ1 | exact FZ3]. }
  pose proof (pass1_rel 573 (Z.to_nat RT.HEAP_SIZE + 1) s0 t FC (arr_set DL (arr_get HP HM) (wrap16 0)) HP HL HM DP
                (arr_fill BC 0 (DS.MAX_BITS + 1) 0) OL SL MC _ _ _ _ (HM + 1) 0 B9 ltac:(lia) HMC
                ltac:(intros; apply Htop; lia) (dlr_set _ _ _ _ Hdl) FZ2 ltac:(lia) Hg1 ltac:(lia)
                ltac:(change RT.HEAP_SIZE with 573; lia)) as P1.
  cbv zeta in P1.
  destruct (DT.gen_bitlen_loop1 573 _ t MC (DS.sd_extra_base t) (DS.sd_max_length t) (HM + 1) 0) as [X10 ovf] eqn:EL1.
  match goal with |- context [RT.gb_pass1 ?a ?b ?c ?d ?e ?f ?g ?h ?i ?j ?k ?l ?m ?n] =>
    destruct (RT.gb_pass1 a b c d e f g h i j k l m n) as [[[[T2 blc1] ol1] sl1] ov] end.
  destruct P1 as (DL10 & BC10 & OL10 & SL10 & E1 & E2 & B10 & EO & ES & Hov & Hdl10 & Hbc10).
  cbn [fst snd] in E1, E2. subst X10 ovf.
  try rewrite EL1 in Hg2. cbv beta iota in Hg2 |- *.
  destruct (Z.eqb_spec ov 0) as [Z0|Z0].
  - subst ov.
    destruct (rt_gb_install (tk_of t) T2 blc1 ol1 sl1 ts) as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10 & I11 & I12 & I13 & I14).
    exists DL10, BC10, OL10, SL10. rewrite I1, I2, I3, I4, I5, I6.
    csplit; first [reflexivity | assumption | rewrite I8; symmetry; exact EHM].
  -
    destruct (Hg2 Z0) as [G2 G3].
    destruct (pass2_rel 573 (Z.to_nat ov + 1) s0 t FC DL10 HP HL HM DP BC10 OL10 SL10 MC T2 (RT.ts_heap ts) (RT.ts_depth ts)
                blc1 ov B10 Hbc10 ltac:(lia) ltac:(lia) ltac:(lia) G2) as (BC11 & E11 & B11 & Hbc11).
    rewrite E11 in G3 |- *.
    change DS.HEAP_SIZE with 573 in G3 |- *.
    destruct (pass3_rel (Z.to_nat (DS.sd_max_length t)) (2 * Z.to_nat RT.HEAP_SIZE + Z.to_nat RT.MAX_BITS + 4)
                s0 t FC DL10 HP HL HM DP BC11 OL10 SL10 MC T2 (RT.ts_heap ts) (RT.ts_depth ts)
                (RT.gb_adjust (Z.to_nat ov + 1) (DS.sd_max_length t) blc1 ov) (DS.sd_max_length t) 573
                B11 HMC Hbc11 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(change RT.HEAP_SIZE with 573; change RT.MAX_BITS with 15; lia) G3)
      as (DL12 & OL12 & E12 & B12 & EO12).
    rewrite E12. change RT.HEAP_SIZE with 573. rewrite <- EO.
    destruct (RT.gb_pass2 _ (RT.ts_heap ts) MC T2 _ (DS.sd_max_length t) _ 573 OL10) as [T3 ol2] eqn:EP.
    cbn [fst snd] in B12, EO12.
    destruct (rt_gb_install (tk_of t) T3 (RT.gb_adjust (Z.to_nat ov + 1) (DS.sd_max_length t) blc1 ov) ol2 sl1 ts)
      as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10 & I11 & I12 & I13 & I14).
    exists DL12, BC11, OL12, SL10. rewrite I1, I2, I3, I4, I5, I6.
    csplit; first [reflexivity | assumption | rewrite I8; symmetry; exact EHM].
Qed.
