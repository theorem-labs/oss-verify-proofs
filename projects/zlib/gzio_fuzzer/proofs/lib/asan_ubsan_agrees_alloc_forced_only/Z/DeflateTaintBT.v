(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/DeflateTaintBT.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import BuildTreeModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import GenBitlenModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeZ.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeB1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeB2.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_DeflateTaintBT () := KReplay.lz_vm "#$W-I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z6ZIface3arr!t#x4parr!uG,4Init5Logic2eq!uCz7arr_lenK!vf?2!sD=8positive01!sKG!spH3!u`q>DeflateTaintBT2AG!w&9or00!s@83and00C56Stdlib6ZArith6BinInt1Z2le!v\@1!s`>t!uaq<!ua&State8sd_elems!t2q9TreeModel5tsize!t+q=RefDeflSafeB14live!{^}get!z%~BT6AG!|j$:!{5~2BT3HR201!u@rBuild!xY+6bt_upd!t2~el<bt_tree_lensK!}?19Datatypes4list02I4!|b&9micromega:ZM!s1';!|w%!tp$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!t5K4!sO67EnvRing3Pol!#7E>1Z03!vBN1!wbB1I!sFA!wV76VarMap1t!tX8!sD,2!sD@1I!sD?!tF75Tauto8GFormula08I!w6C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!xh8!t|34K!t|L1!y6>5PExpr!{bF3Op2!xm?!uO$!sF=6option02!vX<8B!t~&C!zM@CZ!sT$Checker_soundK!#=j7eq!zM?bool00K!sFA1!tZA=!tZ0C!z?<4find!wKE1C!u>78eq_ind_r!#>m}7tree_fc!#82~l:!#82&!t6s!uA6dl!uA~!uA-!t6s!#CK0ds_depth!uB~el8bt!t4w!u@0;ds_heap_len!uC~el;bt!t7z!uF9max!uF~!uF-!t7t5Trees8!t'$!#G2s!}H1!vK&!vG~el7!vG&!u>~:ds_opt!{&~!{&%:bt!t6y!uD0=ds_static!uG~!uG%=bt!t9/!#M$~2BT4h_l!#M#q!#RU+9!#Kk'!u=~!u=+2!u={<!u=+!#<{s!t38dl!#@i76!#@i$I!#4&}!tR$id00I!#T7~!#T7&0!}g~?ds_dyn_l!#Az~!#Az$!t91!#@r~!t9+d!uL~!uL2d!uL~!uL&=ds_bl!#Fl~!#Fl%!t7/!uH~!#A$$bl_countK!}f~!}f'1K!#ed;!#M=87and_ind!tk~=d!s3%_state!#_\r!t909!#=4%us!t3~>ds_pending_buf!t8~C!t81_!#gbt!uO<ou!#FZ~:!t8,!t4~7ds_wr!#F[~!z/$gzhead!vL~:!t3$index!uA~9ds_method!#6w~ds_last_flush!uD~9ds_w!|?~!|?$!t3%bits!t3~!t3%mask!t3~!t3$indow!#3f~!t3+!w_~!w_$7ds_prev!t1~!#TM%!|;~e8ds_ins_!|6~e<ds_hash!wX~!wX$!t6+!|<~!t60!|?~!#4w&!vV%hift!|C~>ds_block_star!t8~e?ds_match_leng!#c_~!v\$prev!t>%!t7~B!uJ+availabl!{K~e;ds_str!wo~!wo$>!uK+!t8~!t8$<ds_looka!#5@~!#EP&rev!z8~!z8&C!vZ$x_chain!t=~!t=&A!t=&lazy!{S~!{S%8ds_level!{I~!{I&ategy!#3#~ds_good!vR~!vR%=ds_nice!t7~!t7,d!z9%od!#O+~!#9#$!t8~!t80lit_buf!#>|~!z4'ym_nex!#QM~:!t5&en!#O5~:!#7e&e!#JU~9!#Dk$e!#8n~!t3$bi!#XT~!#_&&i_vali!#QQ~=ds_high_water!{3~!{3$elf_bl!#Ex~=!#N++!t7~!uF&prev!t5~!t5'head!t5~t!#D`%!#_Z-!t<~!#PT%strm!#gB~!#gB&2!z'~=ds_!#9j+!uD~!uD+3".
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition AG (P : Z -> Prop) (a b : arr) : Prop :=
  arr_len a = arr_len b /\ forall i, P i -> arr_get a i = arr_get b i.

Lemma AG_len P a b : AG P a b -> arr_len a = arr_len b.
Proof. intros [L _]; exact L. Qed.
Lemma AG_get P a b i : AG P a b -> P i -> arr_get a i = arr_get b i.
Proof. intros [_ H]; apply H. Qed.
Lemma AG_mono (P Q : Z -> Prop) a b : AG P a b -> (forall i, Q i -> P i) -> AG Q a b.
Proof. intros [L H] PQ. split; [exact L|]. intros i Qi. apply H, PQ, Qi. Qed.

Lemma AG_set P a b i v : AG P a b -> AG P (arr_set a i v) (arr_set b i v).
Proof.
  intros [L H]. split; [rewrite !arr_len_set; exact L|].
  intros j Pj. rewrite !arr_get_set. unfold arr_inb. rewrite <- L.
  destruct ((i =? j) && _); [reflexivity | apply H; exact Pj].
Qed.

Lemma AG_set_ext P a b i v : AG P a b -> 0 <= i < arr_len a -> AG (fun j => P j \/ j = i) (arr_set a i v) (arr_set b i v).
Proof.
  intros [L H] Hi. split; [rewrite !arr_len_set; exact L|].
  intros j Pj. rewrite !arr_get_set. unfold arr_inb. rewrite <- L.
  destruct (Z.eqb_spec i j) as [<-|NE]; cbn [andb].
  - replace ((0 <=? i) && (i <? arr_len a)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia). reflexivity.
  - apply H. destruct Pj as [Pj| ->]; [exact Pj | congruence].
Qed.

From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import DeflateTaintRel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section BT.
Variable t : tree_id.
Local Notation E := (sd_elems t).
Local Notation TS := (tsize t).

Lemma E_TS : 19 <= E <= 286 /\ TS = 2 * E + 1 /\ TS <= 573.
Proof. destruct t; cbn; unfold L_CODES, D_CODES, BL_CODES, LITERALS, LENGTH_CODES; lia. Qed.

Record HR2 (V D : Z -> Prop) (x1 x2 : deflate_state) : Prop := {
  h_l1 : tree_lens x1;
  h_l2 : tree_lens x2;
  h_fc : AG (fun i => 0 <= i < E \/ V i) (tree_fc x1 t) (tree_fc x2 t);
  h_dl : AG D (tree_dl x1 t) (tree_dl x2 t);
  h_dp : AG V (ds_depth x1) (ds_depth x2);
  h_hl : ds_heap_len x2 = ds_heap_len x1;
  h_hm : ds_heap_max x2 = ds_heap_max x1;
  h_hp : forall j, live (ds_heap_len x1) (ds_heap_max x1) j -> heap_get x2 j = heap_get x1 j /\ V (heap_get x1 j);
  h_V : forall u, V u -> 0 <= u < TS;
  h_ol : ds_opt_len x2 = ds_opt_len x1;
  h_sl : ds_static_len x2 = ds_static_len x1 }.

Section Facts.
  Variable V : Z -> Prop.
Variable D : Z -> Prop.
Variable x1 : deflate_state.
Variable x2 : deflate_state.
  Hypothesis R : HR2 V D x1 x2.

  Lemma hr_Freq u : (0 <= u < E \/ V u) -> Freq x2 t u = Freq x1 t u.
  Proof. intros Hu. unfold Freq. symmetry. exact (AG_get _ _ _ u (h_fc _ _ _ _ R) Hu). Qed.
  Lemma hr_depth u : V u -> depth_get x2 u = depth_get x1 u.
  Proof. intros Hu. unfold depth_get. symmetry. exact (AG_get _ _ _ u (h_dp _ _ _ _ R) Hu). Qed.

  Lemma hr_heap j : live (ds_heap_len x1) (ds_heap_max x1) j -> heap_get x2 j = heap_get x1 j.
  Proof. intros Hj. exact (proj1 (h_hp _ _ _ _ R j Hj)). Qed.
  Lemma hr_heapV j : live (ds_heap_len x1) (ds_heap_max x1) j -> V (heap_get x1 j).
  Proof. intros Hj. exact (proj2 (h_hp _ _ _ _ R j Hj)). Qed.
  Lemma hr_smaller n m : V n -> V m -> smaller x2 t n m = smaller x1 t n m.
  Proof. intros Hn Hm. unfold smaller. rewrite !hr_Freq, !hr_depth by (first [right; assumption | assumption]). reflexivity. Qed.
  Lemma hr_hpl : arr_len (ds_heap x1) = 573 /\ arr_len (ds_heap x2) = 573.
  Proof.
    pose proof (h_l1 _ _ _ _ R) as L1. pose proof (h_l2 _ _ _ _ R) as L2. unfold tree_lens in L1, L2.
    split; [apply L1 | apply L2].
  Qed.
End Facts.

Lemma hs_opt_len s i v : ds_opt_len (heap_set s i v) = ds_opt_len s. Proof. reflexivity. Qed.
Lemma hs_static_len s i v : ds_static_len (heap_set s i v) = ds_static_len s. Proof. reflexivity. Qed.
Lemma hs_heap_len s i v : ds_heap_len (heap_set s i v) = ds_heap_len s. Proof. reflexivity. Qed.
Lemma hs_heap_max s i v : ds_heap_max (heap_set s i v) = ds_heap_max s. Proof. reflexivity. Qed.
Lemma hs_tree_fc s i v : tree_fc (heap_set s i v) t = tree_fc s t. Proof. destruct t; reflexivity. Qed.
Lemma hs_tree_dl s i v : tree_dl (heap_set s i v) t = tree_dl s t. Proof. destruct t; reflexivity. Qed.
Lemma hs_depth s i v : ds_depth (heap_set s i v) = ds_depth s. Proof. reflexivity. Qed.

Lemma HR2_heap_set V D x1 x2 j w :
  HR2 V D x1 x2 -> 0 <= j < 573 -> V w -> HR2 V D (heap_set x1 j w) (heap_set x2 j w).
Proof.
  intros R Hj Hw. pose proof (hr_hpl _ _ _ _ R) as [L1 L2].
  destruct R as [T1 T2 F DL DP HL HM HP HV OL SL].
  constructor.
  - apply tree_lens_heap_set, T1.
  - apply tree_lens_heap_set, T2.
  - rewrite !hs_tree_fc. exact F.
  - rewrite !hs_tree_dl. exact DL.
  - rewrite !hs_depth. exact DP.
  - rewrite !hs_heap_len. exact HL.
  - rewrite !hs_heap_max. exact HM.
  - intros i Hi. rewrite !hs_heap_len, !hs_heap_max in Hi. rewrite !heap_get_heap_set by lia.
    destruct (Z.eqb_spec j i) as [<-|NE]; [split; [reflexivity | exact Hw] | exact (HP i Hi)].
  - exact HV.
  - rewrite !hs_opt_len. exact OL.
  - rewrite !hs_static_len. exact SL.
Qed.

Lemma pqdownheap_loop_rel : forall f V D x1 x2 v k j,
  HR2 V D x1 x2 -> V v -> 1 <= k -> j = 2 * k -> ds_heap_len x1 <= 572 ->
  snd (pqdownheap_loop f x2 t v k j) = snd (pqdownheap_loop f x1 t v k j)
  /\ HR2 V D (fst (pqdownheap_loop f x1 t v k j)) (fst (pqdownheap_loop f x2 t v k j))
  /\ 1 <= snd (pqdownheap_loop f x1 t v k j) <= Z.max k (ds_heap_len x1)
  /\ ds_heap_len (fst (pqdownheap_loop f x1 t v k j)) = ds_heap_len x1
  /\ ds_heap_max (fst (pqdownheap_loop f x1 t v k j)) = ds_heap_max x1.
Proof.
  induction f as [|f IH]; intros V D x1 x2 v k j R Hv Hk Hj Hhl.
  - cbn [pqdownheap_loop fst snd]. split; [reflexivity|]. split; [exact R|]. split; [lia|]. split; reflexivity.
  - rewrite !pqdownheap_loop_S. rewrite (h_hl _ _ _ _ R).
    destruct (Z.leb_spec j (ds_heap_len x1)) as [Cj|Cj].
    2:{ cbn [fst snd]. split; [reflexivity|]. split; [exact R|]. split; [lia|]. split; reflexivity. }
    cbv zeta.
    assert (Lj : live (ds_heap_len x1) (ds_heap_max x1) j) by (unfold live; lia).
    assert (Lj1 : j < ds_heap_len x1 -> live (ds_heap_len x1) (ds_heap_max x1) (j + 1)) by (unfold live; lia).
    rewrite (hr_heap _ _ _ _ R j Lj).
    set (j1 := if (j <? ds_heap_len x1) && smaller x1 t (heap_get x1 (j + 1)) (heap_get x1 j) then j + 1 else j).
    set (j2 := if (j <? ds_heap_len x1) && smaller x2 t (heap_get x2 (j + 1)) (heap_get x1 j) then j + 1 else j).
    assert (Ej : j2 = j1).
    { subst j1 j2. destruct (Z.ltb_spec j (ds_heap_len x1)) as [C|C]; cbn [andb]; [|reflexivity].
      rewrite (hr_heap _ _ _ _ R (j + 1) (Lj1 C)).
      rewrite (hr_smaller _ _ _ _ R) by (apply (hr_heapV _ _ _ _ R); auto). reflexivity. }
    rewrite Ej. clear j2 Ej.
    assert (Hj1 : j <= j1 <= ds_heap_len x1 /\ j1 <= j + 1 /\ live (ds_heap_len x1) (ds_heap_max x1) j1).
    { subst j1. destruct (Z.ltb_spec j (ds_heap_len x1)); cbn [andb]; [destruct (smaller _ _ _ _)|]; unfold live; lia. }
    clearbody j1. destruct Hj1 as (Hj1 & Hj1' & Lj').
    rewrite (hr_heap _ _ _ _ R j1 Lj').
    rewrite (hr_smaller _ _ _ _ R) by (first [exact Hv | apply (hr_heapV _ _ _ _ R); exact Lj']).
    destruct (smaller x1 t v (heap_get x1 j1)).
    { cbn [fst snd]. split; [reflexivity|]. split; [exact R|]. split; [lia|]. split; reflexivity. }
    pose proof (HR2_heap_set V D x1 x2 k (heap_get x1 j1) R ltac:(lia) (hr_heapV _ _ _ _ R j1 Lj')) as R1.
    specialize (IH V D (heap_set x1 k (heap_get x1 j1)) (heap_set x2 k (heap_get x1 j1)) v j1 (Z.shiftl j1 1) R1 Hv
                   ltac:(lia) ltac:(rewrite Z.shiftl_mul_pow2 by lia; lia)).
    rewrite !hs_heap_len, !hs_heap_max in IH. specialize (IH Hhl).
    destruct IH as (I1 & I2 & I3 & I4 & I5).
    split; [exact I1|]. split; [exact I2|].
    split; [lia|]. split; [exact I4 | exact I5].
Qed.

Lemma pqdownheap_rel V D x1 x2 k :
  HR2 V D x1 x2 -> 1 <= k <= ds_heap_len x1 -> ds_heap_len x1 <= 572 ->
  HR2 V D (pqdownheap x1 t k) (pqdownheap x2 t k)
  /\ ds_heap_len (pqdownheap x1 t k) = ds_heap_len x1 /\ ds_heap_max (pqdownheap x1 t k) = ds_heap_max x1.
Proof.
  intros R Hk Hhl. unfold pqdownheap.
  assert (Lk : live (ds_heap_len x1) (ds_heap_max x1) k) by (unfold live; lia).
  rewrite (hr_heap _ _ _ _ R k Lk).
  pose proof (pqdownheap_loop_rel 32 V D x1 x2 (heap_get x1 k) k (Z.shiftl k 1) R (hr_heapV _ _ _ _ R k Lk)
                ltac:(lia) ltac:(rewrite Z.shiftl_mul_pow2 by lia; lia) Hhl) as (I1 & I2 & I3 & I4 & I5).
  destruct (pqdownheap_loop 32 x1 t (heap_get x1 k) k (Z.shiftl k 1)) as [y1 k1].
  destruct (pqdownheap_loop 32 x2 t (heap_get x1 k) k (Z.shiftl k 1)) as [y2 k2].
  cbn [fst snd] in I1, I2, I3, I4, I5. subst k2.
  split; [| unfold heap_set; dsred; split; [exact I4 | exact I5]].
  apply HR2_heap_set; [exact I2 | lia | exact (hr_heapV _ _ _ _ R k Lk)].
Qed.

Lemma pqdownheap_loop_out_cells : forall f x v k j,
  1 <= k -> j = 2 * k ->
  (forall i, ~ (1 <= i <= ds_heap_len x) -> heap_get (fst (pqdownheap_loop f x t v k j)) i = heap_get x i)
  /\ 1 <= snd (pqdownheap_loop f x t v k j) <= Z.max k (ds_heap_len x).
Proof.
  induction f as [|f IH]; intros x v k j Hk Hj; [cbn [pqdownheap_loop fst snd]; split; [intros; reflexivity | lia]|].
  rewrite pqdownheap_loop_S. destruct (Z.leb_spec j (ds_heap_len x)) as [Cj|Cj]; [| cbn [fst snd]; split; [intros; reflexivity | lia]]. cbv zeta.
  set (j1 := if _ && _ then j + 1 else j).
  assert (Hj1 : j <= j1 <= j + 1 /\ j1 <= ds_heap_len x) by (subst j1; destruct (Z.ltb_spec j (ds_heap_len x)); cbn [andb]; [destruct (smaller _ _ _ _)|]; lia). clearbody j1.
  destruct (smaller x t v (heap_get x j1)); [cbn [fst snd]; split; [intros; reflexivity | lia]|].
  destruct (IH (heap_set x k (heap_get x j1)) v j1 (Z.shiftl j1 1) ltac:(lia) ltac:(rewrite Z.shiftl_mul_pow2 by lia; lia)) as [O K].
  rewrite hs_heap_len in O, K. split; [| lia].
  intros i Hi. rewrite (O i Hi).
  unfold heap_get, heap_set. dsred. rewrite arr_get_set. destruct (Z.eqb_spec k i) as [<-|N]; [exfalso; lia|]. reflexivity.
Qed.
Lemma pqdownheap_out_cells : forall x k i,
  1 <= k <= ds_heap_len x -> ~ (1 <= i <= ds_heap_len x) -> arr_get (ds_heap (pqdownheap x t k)) i = arr_get (ds_heap x) i.
Proof.
  intros x k i Hk Hi. unfold pqdownheap.
  destruct (pqdownheap_loop_out_cells 32 x (heap_get x k) k (Z.shiftl k 1) ltac:(lia) ltac:(rewrite Z.shiftl_mul_pow2 by lia; lia)) as [O K].
  destruct (pqdownheap_loop 32 x t (heap_get x k) k (Z.shiftl k 1)) as [y k'] eqn:EL. cbn [fst snd] in O, K.
  unfold heap_get in O |- *. unfold heap_set. dsred. rewrite arr_get_set. destruct (Z.eqb_spec k' i) as [<-|N]; [exfalso; lia | exact (O i Hi)].
Qed.

Section Flat.
Variable s1 : deflate_state.
Variable s2 : deflate_state.
Hypothesis TL1 : tree_lens s1.
Hypothesis TL2 : tree_lens s2.
Local Notation U1 := (bt_upd s1 t).
Local Notation U2 := (bt_upd s2 t).

Lemma HR2_U V D FC1 DL1 HP1 DP1 BC1 FC2 DL2 HP2 DP2 BC2 HL HM OL SL MC1 MC2 :
  arr_len HP1 = 573 -> arr_len HP2 = 573 -> arr_len DP1 = 573 -> arr_len BC1 = 16 -> arr_len BC2 = 16 ->
  AG (fun i => 0 <= i < E \/ V i) FC1 FC2 -> arr_len FC1 = TS -> AG D DL1 DL2 -> arr_len DL1 = TS -> AG V DP1 DP2 ->
  (forall j, live HL HM j -> arr_get HP2 j = arr_get HP1 j /\ V (arr_get HP1 j)) ->
  (forall u, V u -> 0 <= u < TS) ->
  HR2 V D (U1 FC1 DL1 HP1 HL HM DP1 BC1 OL SL MC1) (U2 FC2 DL2 HP2 HL HM DP2 BC2 OL SL MC2).
Proof.
  ltac2:(KReplay.run1z (kr_t_DeflateTaintBT ()) [] "##`3p%1p%2p'2g0000S10p-0i201xpB1120Q!s7$pB1000g000NS11Q11g001gS12Q10O1Q!s-4!s%%!s4-!s1'0!s%2g003AS13!s1&[S14Q10f=O2g0058S15g005VS16g006;S17Q16!s%-7!s%%g006`S18O1O1S19O1S1:O1!s$/S1;O3Q!t7$Q!t2%9O2Q!s;4>O2S1<!s>0<Q15!t4$!sx$S1=!sY2:O2Q1=O3g007ES1>!uA%8eS1?g009?S1@g009ZS1Ag00:6S1Bf0!uV$:TS1Cf0g00;0p,1tO1O2O2S1DfGf0O1O2i211ipB0121fDf?!tG2EO2S1Eg00<TS1F!sg&3Q1>fGfEf@!sT2FO2S1GQ!sO1J!sO'0g00>2S1Hf@f?f0O3Q1@Q!w]'?SS1IQ10fDf!s^$!s2$If1O3S1JO3fMQ1JO1O2!y<%i221j!yS$2Q10fMf!xg$@Q1AQ1Bf1O2Q1Cf1!tW,2!s_,31u!s_$3g00A0S1K!u5$?Q1DfN!v0%!v'&KfFf6O4!uW0KO2Q1GO3S1LQ1KfM!sK$5O4Q!s6%O!uc$4!s[2JO2S1MQ1E!x-$BTfPfOg00D:S1Np,2s1p,1tfNfMfLfDfCfKfJfBfAf@O<S1OQ!sK%2!sK$IfHfG!sK$FfE!sK$?O<S1Pg00E^S1Q!su@p,3TL1f8f6f>f<f;OBQ!sX%!t&<!sX$2!|W/GHS1Rg00GhS1Sg00HTS1Tg00I@S1U!sI%IiS1V!s1%JRS1WQ1Wg00K1S1X!|5$2S1YQ!sS'KPS1Z!s1%L9!s-&ZQ!|s$2S1[Q!sp$Q1WQ!sc$2S1\O3!s;'XO2S1]O3!vu$M8S1^O2Q1RQ1SQ1T!t0%Q!t'$Q1[Q1YO3!s:'\Q!s]%Q1^!|2$MdQ1SO1O3O3S1_g00NDS1`!s:$g00NdS1a!s^$!s+,g00OBS1bQ10f3O2f3g00O`S1cQ10O1O4S1df2Q!s5+f1!s2,g00P>S1e!s5$g00P\S1fg00Q@S1g!s;'QkS1hg00RJS1iQ1ig00RjS1jg00SJS1kQ!sQ&Q1hQ!sG$Q!sB%nS1l!tm%TYS1m!t~$:O2S1ng00U<S1oQ!s<&8O2S1p!t]$UcS1qO7g00VCS1rQ1iO1Q1f!t27Q!tI9Q!tD$Q1nQ!t/,7!x4+sO4Q1qO7Q!t&+!sk@p!sk$!s['S1tO8O8g00Ve!s\,jO2S1ug00WGf0f2g00X9S1vg00XSS1wg00Y3S1xO2!}?$!s6$Sf0f2O2Q1xO3dg00Z?!t<$Bf1O3O4S1yi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x!#3B$8i294__x3!s4$9!|N+!~t%f2!#5R$!s2$3f2!s2+2f3O3!#4U$!s++127!s+$8!s+$9S1zf!#3]&OO2!#57'Q1Mf3f9O5i2:7__arith!tu$:!tK-_Q!{;&!{0'!z}$2O2S1{f!s;+df3!zk,O4Q!zh&!y#Y!xy%6Q19!xy%|!xJ$p!y#4!t&W|!y>0!sr,!yF$Q1uQ1y!x9%!x,%!w|%!wt%!wl%!wd'!vq,N!vq0!s9$IO2f2f7O!sf%:f=!vl<!s+%{!~V;!vgg9O2S1}!vbn}Q1og00Z^!s4$;O2S1~!}dW!s['!wAK!vc'!{^$1!{v-!#Ae$S20Q20!{q;!wu+LO2!s0&GO2f1f=O!t?%:f:OBg00[AS21Q11fNQ11Q1>!tA$?Q1DfR!#>$-S22f0g00[_S23!#<]/JfIfHfEfDfGfFfCfBf@O<S24!y8$2O3i2;1a!sk$;Q!t8%I!t8&22fOf0O!~`%;f9Q23Q1P!s^%g00]BS25!#=mAO6!s[$O!s[%Q!sV%!#>j=O6!tR&M!tR%fP!uL$^jS26Q!u&,!t}0H!sQ+N!t|-7Q26!t|/`MS27!t|F6!t|-7!t|KK!tQ&Q!t|$b5S28Q24O1!tx2F!sM+L!tx-5Q28Q1PO1g00cYS29!ttF8Q1OO1Q!sR%!tpE0fD!zi,0g00e?S2:Q!#CA-O!sg$EfDfLfK!y=$AO<S2;O1O3i2<1z!t|$<!su5E!uA+<Q1v!sC$O2Q2:!tp$S2<g00ffS2=!#DTB2>O6!s]$PO1Q!sU%!u{B!tX$C!uO1hOS2?Q!u,%!u$0!sN-D!u$4CO2Q2?!u$&@g00j6S2A!u$DBO6!s]$!u$$A!u$Q0Q1HQ!wJ2P!wL$FfE!t=+BO<S2CO1!#3f&!#K2+k_S2D!~G0L!tk$GfF!~O+BO<f1O2Q!sO+!t5%Q!t7$GfF!xa+CO<S2Ef1O2S2FO3fSQ2FO!s4$G!#4i,2!xq60Q1Hf1!xs%Q!sT8!sI%E!w<%!#3h/!uC&!#M>%0f2O3S2H!s5%g00m<S2IQ2EO1!s@%J!tg%J!#5K'!|e'N!st6Jf2O3Q2H!sZ%H!sZ,f6!vj$2Q2IQ2C!}'$n_S2K!wLBO6Q2I!w50KfJfI!sM$!x['!|?$LO1Q!st%!sM>O6!t~,2DQ2L!wm'2C!wK%MO3fRQ2MO1O2ei2=2Hj!u5$=!s+$2Q2<Q!|>%@Q2BO6f!vw%0fB!{t010DS2N!{t7!sN-C!{t4BO2Q2N!{t$g011jS2O!#3mEN!{n&O!{nKA!tz13RS2P!tz7!sN-B!tz4AO2Q2P!tz'5;S2Q!tzFP!tz&Q!tzDO?i2>4LDP2pB212>i2?4LDL!s4%?i2@4LFC!s4%@i2A2HV!tm$Ai2B2HH!s2$Bi2C3ADP!s3$Ci2D3LDL!s3$Di2E3A!s3&Ei2F3LFC!s3$Fi2G3A!s3&Gi2H4LBC!{$%Hi2I4LBC!#I'$Ii2J4LDP!s4%Ji2K4LHP!sP%Ki2L4LH!sB&Li2M3M!sk&Mi2N3M!sj&Ni2O2S!tT%Oi2P2O!s2%Pi2Q2HM!s2$Qi2R2H!s>%Ri2S3!t]'Si2T3D!t@&Ti2U3!tM'Ui2V3!vI$012Vi2W3F!sZ&Wi2X3!u8'Xi2Y3!u7'Yi2Z3!u$'Zi2[3DL!s3%[i2\3F!sZ&\i2]1D!s1$]i2^1!w;%^o").
Qed.

Lemma HR2_ext V V' D D' x1 x2 :
  HR2 V D x1 x2 -> (forall u, V u <-> V' u) -> (forall u, D u <-> D' u) -> HR2 V' D' x1 x2.
Proof.
  intros R HV HD. destruct R as [T1 T2 F DL DP HL HM HP RV OL SL]. constructor; try assumption.
  - eapply AG_mono; [exact F|]. intros i [Hi|Hi]; [left; exact Hi | right; apply HV; exact Hi].
  - eapply AG_mono; [exact DL|]. intros i Hi; apply HD; exact Hi.
  - eapply AG_mono; [exact DP|]. intros i Hi; apply HV; exact Hi.
  - intros j Hj. destruct (HP j Hj) as [A B]. split; [exact A | apply HV; exact B].
  - intros u Hu. apply RV. apply HV. exact Hu.
Qed.

Section UFacts.
  Variable V : Z -> Prop.
Variable D : Z -> Prop.
Variable FC1 : arr.
Variable DL1 : arr.
Variable HP1 : arr.
Variable DP1 : arr.
Variable BC1 : arr.
Variable FC2 : arr.
Variable DL2 : arr.
Variable HP2 : arr.
Variable DP2 : arr.
Variable BC2 : arr.
Variable HL : Z.
Variable HM : Z.
Variable OL : Z.
Variable SL : Z.
Variable MC1 : Z.
Variable MC2 : Z.
  Hypothesis R : HR2 V D (U1 FC1 DL1 HP1 HL HM DP1 BC1 OL SL MC1) (U2 FC2 DL2 HP2 HL HM DP2 BC2 OL SL MC2).
  Lemma hu_fc : AG (fun i => 0 <= i < E \/ V i) FC1 FC2.
  Proof. pose proof (h_fc _ _ _ _ R) as X. autorewrite with btupd in X. exact X. Qed.
  Lemma hu_dl : AG D DL1 DL2.
  Proof. pose proof (h_dl _ _ _ _ R) as X. autorewrite with btupd in X. exact X. Qed.
  Lemma hu_dp : AG V DP1 DP2.
  Proof. pose proof (h_dp _ _ _ _ R) as X. autorewrite with btupd in X. exact X. Qed.
  Lemma hu_hp : forall j, live HL HM j -> arr_get HP2 j = arr_get HP1 j /\ V (arr_get HP1 j).
  Proof. pose proof (h_hp _ _ _ _ R) as X. unfold heap_get in X. autorewrite with btupd in X. exact X. Qed.
  Lemma hu_V : forall u, V u -> 0 <= u < TS.
  Proof. exact (h_V _ _ _ _ R). Qed.
  Lemma hu_lens : arr_len FC1 = TS /\ arr_len FC2 = TS /\ arr_len DL1 = TS /\ arr_len DL2 = TS
                  /\ arr_len HP1 = 573 /\ arr_len HP2 = 573 /\ arr_len DP1 = 573 /\ arr_len DP2 = 573
                  /\ arr_len BC1 = 16 /\ arr_len BC2 = 16.
  Proof.
    ltac2:(KReplay.run1z (kr_t_DeflateTaintBT ()) [] "#%lHp%1p%2p%3p%4p'2g016fp,1Vp,1Dg00D:S10p,2s1p,1tp,3FC1p,3DL1p,3HP1p,2HLp,2HMp,3DP1p,3BC1p,2OLp,2SLp,3MC1O<S11Q!so%2!so+2!so$2!so$2!so22!so$2!so22O<S12p,1RO5g018KS13Q11O1g019m!u,'Q11Q!sL'Q13Q12!sG$;RS14Q1!u?$f1O3g003AS15g0000S16g003[S17Q!s1$[_S18!sT&O2S19O2g00<TS1:!s9$!sg$1=7S1;!sz'2O3Q15Q16Q!sk'^jS1<!sk-=O2Q!sf,Q14!tv%!sa4Q18!s@&O2S1>!s\2;!s\'3!s\3<!s\-?!s\0g01>\S1@g000NS1AQ19Q1A!sd/f0!sW0i201apB0120S1Bf3!xi%g00]BS1C!y$fO6!tL/!sn%O2S1D!ub0@!tt$=Q!tQ&DL1g00`MS1E!tQwDL!tQ$F!tQ6>!tQ'FC2Q!uw%!{0b!uw62O2S1G!tL6?!uw,2Q!ur%!tLsDL!tL$H!tL-p,1tg01?8S1IQ1Ig01@]S1J!|v,!~x%f0!wI]!~s'!sj&!uAY4g009?S1K!}511BCS1L!tt+1!#4l^MO1!~_$58S1Ng005VS1Og006;S1PQ1O!s%-P!s%%g006`S1QO1O1S1RO1S1SO1!s$/S1TO3Q!u+4CnS1UQ!t@%Q!sI9EYS1V!sI+N!tE'!tQ+Q!t51W!sj7GDS1X!sj+!sI8HoS1Y!t52!s%%R!t',Z!s`7JXS1[!s`+!sI8LAS1\!t'/PQ!v?%S1]!sV60m<S1^!v51!sF0b5S1_!sF/O2!s$1!sy2Q!y1+2f2!#:-^`!wo;Q1UQ!sD?V!sD+!wD5Q1X!sD@Y!sD+!v{5Q1[!sD@\!sD+!w/5Q1^!u&1!sA/_!sA/!v}5!sQ%DQ1:f3!#4k$!s8%FQ1:f4!s8/GQ1:f5!s8/HQ1:f6!s8%K!sq07!s;2G!s;7F!s;7H!s;77!#5D$HP!u>'S1a!sE72!sE+b!sE5D!sd-c!sE7!sd,d!sE5BC!wC'S1e!sB42!sB+fO2S1gO2S1hO2S1iO2S1jO2S1k!w:'i212B2pB1121i222B1!s2$2i232A!s>%3i242A!s>%4i251B!s1$5i261A!s1$6i271R!s1$7f0Q!#8-4g01MhS1l!#6>^m!|z'Q!sn&!|{ZnO4!zp4LQ1m!}:@m!}:@m!}:@m!}:@m!}:@m!}:@m!}:@m!}:=m!}:>!v95n!v9@n!v9@n!v9@n!v9@n!v9@n!v9@n!v9@n!v9=n!v9>!sQ%DQ1:Q1lO1O3S1o!s<'F!s</p!s<'G!s</q!s<'H!s</rg01OMS1sQ1o!tz$q!s+$p!s+$rQ1kO2S!#H^$uO2S1vf3Q1s!sL$uf1!s1$pQ1tf2!s1$rQ1kf0!s1$aQ1jg01OhS1w!xA2g01PES1xg01R0S1y!}Z$O1g01SUS1z!s5,U?S1{!s5,VnS1|!s5,XXS1}!s5,Z>S1~!s5,[aS20!s5,]FS21!s5,^lS22!s5,`QS23!s5,b:S24!s5,c_S25!s5,eDS26!s5,fiS27!s5,hNS28!s5,j8S29!s5,k[S2:!s5,m>S2;!s5,nbS2<!s5+20JS2=!s5,22S2>!s5,3ZS2?!s5,5CS2@!s5,6mS2A!s5,8XS2B!s5,:AS2C!s5,;oS2D!s5,=VS2E!s5,?@S2F!s5,@hS2G!s5,BRS2H!s5,DAS2I!s5,EnS2J!s5,GRS2K!s5,I9S2L!s5,JbS2M!s5&!#7Q-Q1V!s<&Q1X!s0+Y!s0+[!sZ,MC1g02LKS2N!s~,N4S2O!sJ,BC!#8K9g02O^S2P!s`,QHS2Q!s5,RoS2R!so+!#8&&g02TUS2S!sN,V;S2T!s5,W`S2U!s5,YES2V!s5,ZlS2W!s5,\US2X!s5,^<S2Y!s5,_eS2Z!s5,aLS2[!s5,c3S2\!s5,daS2]!s5&OrS2^!#3b'S2_!#6J5!sG0`!#6M5!sG'WO3S2a!#6P5!sG0b!#6S5!sG'ZO3S2c!#6V5!sG0d!#6Y5!sG']O3S2e!#6\5!u<0f!#6_2!sD0gO2S2hO2S2iO2S2jO2S2kO2S2lO2S2mO2S2nQ1aQ2_Q2nQ!#4v3Q1xQ!#4l$2O1Q!#4g$!s0${!s0+|!s0+}!s0+~!s0'!#4N$!s0$1!s0+2!s0+3!s0+4!s0+5!s0+6!s0+7!s0+8!s0+9!s0+:!s0+;!s0+<!s0+=!s0+>!s0+?!s0+@!s0+A!s0+B!s0+C!s0+D!s0+E!s0+F!s0+G!s0+H!s0+I!s0+J!s0+K!s0+L!s0+M!s0&!#BP-!~m&2!~m+2!~m+2!~m+!sZ%MC2Q!~h%!st$O!s@,BC!#C@9Q!~^%!sV$Q!s0+R!s`+!~T'Q!~O%!sD$T!s0+U!s0+!tr+!~;%!s0$!t|+2!t|+!~+%!s0$!u-'Q!}z%!s0$]!s0&OrS2o!zx-p!}u7!sG/q!}u7o!}T-r!}u7!sG/s!}u7o!}T-t!}u7!sG/u!}u7o!}u-v!}u7!u</w!}u4!sD/xO2S2yO2S2zO2S2{O2S2|O2S2}O2S2~O2S30!}u$pQ30Q1wQ2`Q2m!s8$!s/%wQ2qQ2~!s8$!s/%wQ2aQ2l!s8$!s/%wQ2rQ2}!s8$!s/%wQ2bQ2k!s8$!s/%wQ2sQ2|!s8$!s/%wQ2cQ2j!s8$!s/%wQ2tQ2{!s8$!s/%wQ2dQ2i!s8$!s/%wQ2uQ2z!s8$!s/%wQ2eQ2h!s8$!s/%wQ2vQ2y!s8$!s/%wQ2fQ2g!s8$!s/%wQ2wQ2x!s8$wQ2xf3i283H17pB0128i293H14!s3$9f2O5i2:3H16!s7$:i2;3H13!s3$;!sD%<3H15!s7$<i2=3H12!s3$=f2O!s=%9i2>3H11!s3$>!s=+;i2?3H10!s3$?!s=+=i2@2H9!s2$@!s<+>i2A2H8!s2$A!s<+?i2B2H!u/%B!s<+@i2C2H!u#%C!s<+Ai2D2H!s2%D!s<+Bi2E2H!ud%E!s<+Ci2F2H!u>%F!s<+Di2G2H!t~%G!s<+Ei2H2H!v0%H!s<+Fi2I2H!ui%If6!s<&Gi2J1H!s1$Jf5O5Q1sQ1bQ1!xL%!#9>$b!#9G+!zY&b!zb4b!zb4b!zb4b!zb4b!zb4b!zb4b!zb4b!zb4b!zb4b!zb4b!zb4b!zb4b!zb4b!zb4b!zb&!vh%!xn%9!w++:!s+$;!s6+<!s+$!z8-!s+$!z1-!s+$!z&-!s+$!y|-!s+$!yv-!s+$!yp-!s+$!yj-!s+$!yd-!s+$!y^-!s+$!yX-!s+$!yR-!s+$!yL-!s+$!yF-!s+$!yA,cQ1h!yA-c!yA4c!yA4c!yA4c!yA4c!yA4c!yA4c!yA4c!yA4c!yA4c!yA4c!yA4c!yA4c!yA4c!yA4c!yA4c!yA&!}m%!yA~!yA~!yAmdQ1g!yA-d!yA4d!yA4d!yA4d!yA4d!yA4d!yA4d!yA4d!yA4d!yA4d!yA4d!yA4d!yA4d!yA4d!yA4d!yA4d!yA&!#7r$!yA~!yA~!yAmeQ1f!yA-e!yA4e!yA4e!yA4e!yA4e!yA4e!yA4e!yA4e!yA4e!yA4e!yA4e!yA4e!yA4e!yA4e!yA4e!yA4e!yA&!#AT%!s+$!yA~!yA~!yAd!y8+f!y84f!y84f!y84f!y84f!y84f!y84f!y84f!y84f!y84f!y84f!y84f!y84f!y84f!y84f!y84f!y8&!vP%!y8~!y8~!y8hO4!s$3Q1KQ1oQ1vO2e!sN$!#CM$!#=8$!#GY$!#HI$!sr%!#I%$7!#qZ72fDS3!$$r^32!#qZ'31!#qZ]33!#qZ732!#Q2'!#T+5!sD?V!sD+!#nG8!sD?Y!sD+!#nG8!sD?\!sD+!#nG8!u&0!#So0!sA-!#qZE33!v9@3!v9@3!v9@3!v9@3!v9@3!v9@3!v9@3!v9=3!v9>!sQ%DQ1:Q31O1O3S34!s<'F!s</5!s<'G!s</!$4B'H!s</7Q1sQ3!zR$36!s+$5!s+$7!#qU$38O2S39O2S3:!#qU$36Q39!#qU$35Q38!#qU$!sV$!#qU,Q!#cX=1!#cX'1!#cX'1!#cX'1!#cX'1!#cX'1O!#cX&!s0$!#p{&Q!#pv'Q!#pq'Q!#pl'Q!#pg'Q!#pb'Q!#p]'Q!#pX'Q!#pS'Q!#pN'Q!#pI'Q!#pD'Q!#p?'Q!#p:'Q!#p5'Q!#p0'Q!#p''Q!#o~'Q!#oy'Q!#ot'Q!#oo'Q!#oj'Q!#oe'Q!#o`'Q!#o['Q!#oV'Q!#oQ'Q!#oL'Q!#oG'Q1!s:+1!#m3&!#o[0!#oG4g02giS3;!sU,MC!#c]&!#oBAQ!#o='Q!#o8'Q!#o35Q!#o-'Q!#o%'Q!#n|'Q!#nw'Q!#nr'Q!#nm'Q!#nh'Q!#nc'Q!#n^'Q!#nY'Q!#nT-3<!|\+S3=!#3D6!sG/>!#3G6<!#3%'S3?!#3J6!sG/@!#3M6<!#3/'S3A!#3P6!sG/B!#3S6<!#3S'S3C!#3V6!u</D!#3Y3!sD/EO2S3FO2S3GO2S3HO2S3IO2S3JO2S3KO2S3LQ1aQ3=Q3LQ!#nT~!#nT~!#nT~!#nT~!#nT-!}z&2!}z+!#nh3!#nT4Q3;!sP,MC2!#nT~!#nT~!#nT%3!$?U+S3N!}u7!sG/O!}u7!$B_+S3P!}u7!sG/Q!}u7!$BD+S3R!}u7!sG/S!}u7M!}u-T!}u7!u</U!}u4!sD/VO2S3WO2S3XO2S3YO2S3ZO2S3[O2S3\O2S3]!}u$NQ3]Q1wQ3>Q3K!s8$!s/%wQ3OQ3\!s8$!s/%wQ3?Q3J!s8$!s/%wQ3PQ3[!s8$!s/%wQ3@Q3I!s8$!s/%wQ3QQ3Z!s8$!s/%wQ3AQ3H!s8$!s/%wQ3RQ3Y!s8$!s/%wQ3BQ3G!s8$!s/%wQ3SQ3X!s8$!s/%wQ3CQ3F!s8$!s/%wQ3TQ3W!s8$!s/%wQ3DQ3E!s8$!s/%wQ3UQ3V!s8$UQ3Vf!#J=$!#Z:~!#Z:~!#Z:j!#m3&!#7u%b!#7~+!y8&b!yA4b!yA4b!yA4b!yA4b!yA4b!yA4b!yA4b!yA4b!yA4b!yA4b!yA4b!yA4b!yA4b!yA4b!yA&!#m3~!#m3~!#m3x!y8&c!yA4c!yA4c!yA4c!yA4c!yA4c!yA4c!yA4c!yA4c!yA4c!yA4c!yA4c!yA4c!yA4c!yA4c!yA4c!yA&!#m3~!#m3~!#m3x!y8&d!yA4d!yA4d!yA4d!yA4d!yA4d!yA4d!yA4d!yA4d!yA4d!yA4d!yA4d!yA4d!yA4d!yA4d!yA4d!yA&!#m3~!#m3~!#m3x!y8&e!yA4e!yA4e!yA4e!yA4e!yA4e!yA4e!yA4e!yA4e!yA4e!yA4e!yA4e!yA4e!yA4e!yA4e!yA4e!yA&!#m3~!#m3~!#m3o!y/&f!y84f!y84f!y84f!y84f!y84f!y84f!y84f!y84f!y84f!y84f!y84f!y84f!y84f!y84f!y84f!y8&!vP%!#m3~!#m3~!#m3{34Q3:!#m3eiRS3^!#m3^_!#m3+^!#m3^`!#m38_!#Oi'!#Rc6!sD>V!sD+!#ix9!sD>Y!sD+!#ix9!sD>\!sD+!#ix9!u&/!#RN1!sA,!#m3F!$m6?!sD?V!sD+!v9:!$m6?3!$m6?!sD?\!sD+!v9:!$m6<3!$m6HQ3^!#lI$a!s<'F!s</b!s<'G!s</c!s<'H!s</dQ1sQ3aQ1KQ3c!s+$b!s+$d!#m3%eO2S3fO2S3g!#m3%cQ3f!#m3%bQ3e!#m3%d!#m3~!#m3~!#m3~!#m3~!#m3Q!$]\6!#mG/!#m-'Q!$]S'!#5T$!#m-~!#m-|h!|W+S3i!#3?6!sG/j!#3B6h!~|+S3k!#3E6!sG/l!#3H6h!#3&'S3m!#3K6!sG/n!#3N6h!#3N'S3o!#3Q6!u</p!#3T3!sD/qO2S3rO2S3sO2S3tO2S3uO2S3vO2S3wO2S3xQ1aQ3iQ3xQ!#m-~!#m-~!#m-~!#m-~!#m-B!$\d6!#mB/!#m-'!$\`+!#?[$!#m-~!#m-|y!zx-z!}u7!sG/{!}u7y!}T-|!}u7!sG/}!}u7y!}T-~!}u7!sG-40!}u7y!}u,41!}u7!u<-42!}u4!sD/3O2S44O2S45O2S46O2S47O2S48O2S49O2S4:!}u$zQ4:Q1wQ3jQ3w!s8$!s/%wQ3{Q49!s8$!s/%wQ3kQ3v!s8$!s/%wQ3|Q48!s8$!s/%wQ3lQ3u!s8$!s/%wQ3}Q47!s8$!s/%wQ3mQ3t!s8$!s/%wQ3~Q46!s8$!s/%wQ3nQ3s!s8$!s/%wQ40Q45Q1a!s/'wQ3oQ3r!sJ$!s/%wQ41Q44!sJ$!s/%wQ3pQ3q!sJ$!s/%wQ42Q43!sJ$2Q43!#m-~!#m-~!#m-z!#7u$b!#7~+!y8&b!yA4b!yA4b!yA4b!yA4b!yA4b!yA4b!yA4b!yA4b!yA4b!yA4b!yA4b!yA4b!yA4b!yA4b!yA&!#m-~!#m-~!#m-y!y8%c!yA4c!yA4c!yA4c!yA4c!yA4c!yA4c!yA4c!yA4c!yA4c!yA4c!yA4c!yA4c!yA4c!yA4c!yA4c!yA&!#m-~!#m-~!#m-y!y8%d!yA4d!yA4d!yA4d!yA4d!yA4d!yA4d!yA4d!yA4d!yA4d!yA4d!yA4d!yA4d!yA4d!yA4d!yA4d!yA&!#m-~!#m-~!#m-y!y8%e!yA4e!yA4e!yA4e!yA4e!yA4e!yA4e!yA4e!yA4e!yA4e!yA4e!yA4e!yA4e!yA4e!yA4e!yA4e!yA&!#m-~!#m-~!#m-p!y/%f!y84f!y84f!y84f!y84f!y84f!y84f!y84f!y84f!y84f!y84f!y84f!y84f!y84f!y84f!y84f!y8&!vP%!#m-~!#m-~!#m-|aQ3g!#m-Oi2K1tn0112K0103010101p,1Rf:f9f4f3f2f1O7i2L2t0pB212L!s+$1!s+$2!s+$3!s+$4!s>@5!s+$6o").
Qed.
End UFacts.

Lemma HR2_U_mc V D FC1 DL1 HP1 DP1 BC1 FC2 DL2 HP2 DP2 BC2 HL HM OL SL MC1 MC2 MC1' MC2' :
  HR2 V D (U1 FC1 DL1 HP1 HL HM DP1 BC1 OL SL MC1) (U2 FC2 DL2 HP2 HL HM DP2 BC2 OL SL MC2) ->
  HR2 V D (U1 FC1 DL1 HP1 HL HM DP1 BC1 OL SL MC1') (U2 FC2 DL2 HP2 HL HM DP2 BC2 OL SL MC2').
Proof.
  intros R. pose proof (hu_lens _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as (LFC1 & LFC2 & LDL1 & LDL2 & LHP1 & LHP2 & LDP1 & LDP2 & LBC1 & LBC2).
  apply HR2_U; try assumption.
  - exact (hu_fc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R).
  - exact (hu_dl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R).
  - exact (hu_dp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R).
  - exact (hu_hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R).
  - exact (hu_V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R).
Qed.

Lemma pqdownheap_relU V D FC1 DL1 HP1 DP1 BC1 FC2 DL2 HP2 DP2 BC2 HL HM OL SL MC1 MC2 k :
  HR2 V D (U1 FC1 DL1 HP1 HL HM DP1 BC1 OL SL MC1) (U2 FC2 DL2 HP2 HL HM DP2 BC2 OL SL MC2) ->
  1 <= k <= HL -> HL <= 572 ->
  exists HP1' HP2',
    pqdownheap (U1 FC1 DL1 HP1 HL HM DP1 BC1 OL SL MC1) t k = U1 FC1 DL1 HP1' HL HM DP1 BC1 OL SL MC1
    /\ pqdownheap (U2 FC2 DL2 HP2 HL HM DP2 BC2 OL SL MC2) t k = U2 FC2 DL2 HP2' HL HM DP2 BC2 OL SL MC2
    /\ HR2 V D (U1 FC1 DL1 HP1' HL HM DP1 BC1 OL SL MC1) (U2 FC2 DL2 HP2' HL HM DP2 BC2 OL SL MC2)
    /\ (forall i, ~ (1 <= i <= HL) -> arr_get HP1' i = arr_get HP1 i)
    /\ arr_len HP1' = 573.
Proof.
  intros R Hk Hhl.
  set (X1 := U1 FC1 DL1 HP1 HL HM DP1 BC1 OL SL MC1) in *. set (X2 := U2 FC2 DL2 HP2 HL HM DP2 BC2 OL SL MC2) in *.
  assert (EL1 : ds_heap_len X1 = HL) by (subst X1; apply bt_heap_len).
  assert (EH1 : ds_heap X1 = HP1) by (subst X1; apply bt_heap).
  destruct (pqdownheap_rel V D X1 X2 k R ltac:(rewrite EL1; exact Hk) ltac:(rewrite EL1; exact Hhl)) as (R' & _ & _).
  pose proof (pqdownheap_out_cells X1 k) as O. rewrite EL1, EH1 in O.
  pose proof (pqdownheap_len X1 t k) as L. rewrite EH1 in L.
  assert (E1 : pqdownheap X1 t k = U1 FC1 DL1 (ds_heap (pqdownheap X1 t k)) HL HM DP1 BC1 OL SL MC1).
  { rewrite (pqdownheap_shape X1 t k) at 1. subst X1. rewrite bt_set_heap. reflexivity. }
  assert (E2 : pqdownheap X2 t k = U2 FC2 DL2 (ds_heap (pqdownheap X2 t k)) HL HM DP2 BC2 OL SL MC2).
  { rewrite (pqdownheap_shape X2 t k) at 1. subst X2. rewrite bt_set_heap. reflexivity. }
  exists (ds_heap (pqdownheap X1 t k)), (ds_heap (pqdownheap X2 t k)).
  split; [exact E1|]. split; [exact E2|].
  split; [rewrite <- E1, <- E2; exact R'|].
  split; [intros i Hi; apply O; [exact Hk | exact Hi]|].
  rewrite L. subst X1 X2. exact (proj1 (proj2 (proj2 (proj2 (proj2 (hu_lens _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R)))))).
Qed.

Lemma loop3_relU : forall f n V D FC1 DL1 HP1 DP1 BC1 FC2 DL2 HP2 DP2 BC2 HL HM OL SL MC1 MC2,
  HR2 V D (U1 FC1 DL1 HP1 HL HM DP1 BC1 OL SL MC1) (U2 FC2 DL2 HP2 HL HM DP2 BC2 OL SL MC2) ->
  0 <= n <= HL -> HL <= 572 ->
  exists HP1' HP2',
    build_tree_loop3 f (U1 FC1 DL1 HP1 HL HM DP1 BC1 OL SL MC1) t n = U1 FC1 DL1 HP1' HL HM DP1 BC1 OL SL MC1
    /\ build_tree_loop3 f (U2 FC2 DL2 HP2 HL HM DP2 BC2 OL SL MC2) t n = U2 FC2 DL2 HP2' HL HM DP2 BC2 OL SL MC2
    /\ HR2 V D (U1 FC1 DL1 HP1' HL HM DP1 BC1 OL SL MC1) (U2 FC2 DL2 HP2' HL HM DP2 BC2 OL SL MC2)
    /\ (forall i, ~ (1 <= i <= HL) -> arr_get HP1' i = arr_get HP1 i).
Proof.
  induction f as [|f IH]; intros n V D FC1 DL1 HP1 DP1 BC1 FC2 DL2 HP2 DP2 BC2 HL HM OL SL MC1 MC2 R Hn Hhl.
  - exists HP1, HP2. cbn [build_tree_loop3]. split; [reflexivity|]. split; [reflexivity|]. split; [exact R|]. intros; reflexivity.
  - cbn [build_tree_loop3]. destruct (Z.leb_spec 1 n) as [C|C].
    + destruct (pqdownheap_relU V D FC1 DL1 HP1 DP1 BC1 FC2 DL2 HP2 DP2 BC2 HL HM OL SL MC1 MC2 n R ltac:(lia) Hhl)
        as (HP1a & HP2a & E1 & E2 & Ra & Oa & La).
      rewrite E1, E2.
      destruct (IH (n - 1) V D FC1 DL1 HP1a DP1 BC1 FC2 DL2 HP2a DP2 BC2 HL HM OL SL MC1 MC2 Ra ltac:(lia) Hhl)
        as (HP1b & HP2b & E1b & E2b & Rb & Ob).
      exists HP1b, HP2b. split; [exact E1b|]. split; [exact E2b|]. split; [exact Rb|].
      intros i Hi. rewrite (Ob i Hi). apply Oa. exact Hi.
    + exists HP1, HP2. split; [reflexivity|]. split; [reflexivity|]. split; [exact R|]. intros; reflexivity.
Qed.

Lemma loop1_relU : forall f n mc V D FC1 DL1 HP1 DP1 BC1 FC2 DL2 HP2 DP2 BC2 HL OL SL MC1 MC2,
  HR2 V D (U1 FC1 DL1 HP1 HL 573 DP1 BC1 OL SL MC1) (U2 FC2 DL2 HP2 HL 573 DP2 BC2 OL SL MC2) ->
  Z.of_nat f = E - n -> 0 <= n <= E -> 0 <= HL <= n -> -1 <= mc < E ->
  exists DL1' HP1' DP1' DL2' HP2' DP2' HL' mc',
    build_tree_loop1 f (U1 FC1 DL1 HP1 HL 573 DP1 BC1 OL SL MC1) t E n mc = (U1 FC1 DL1' HP1' HL' 573 DP1' BC1 OL SL MC1, mc')
    /\ build_tree_loop1 f (U2 FC2 DL2 HP2 HL 573 DP2 BC2 OL SL MC2) t E n mc = (U2 FC2 DL2' HP2' HL' 573 DP2' BC2 OL SL MC2, mc')
    /\ HR2 (fun u => V u \/ (n <= u < E /\ arr_get FC1 u <> 0)) (fun u => D u \/ (n <= u < E /\ arr_get FC1 u = 0))
           (U1 FC1 DL1' HP1' HL' 573 DP1' BC1 OL SL MC1) (U2 FC2 DL2' HP2' HL' 573 DP2' BC2 OL SL MC2)
    /\ HL <= HL' <= HL + (E - n) /\ -1 <= mc' < E.
Proof.
  induction f as [|f IH]; intros n mc V D FC1 DL1 HP1 DP1 BC1 FC2 DL2 HP2 DP2 BC2 HL OL SL MC1 MC2 R Hf Hn HHL Hmc.
  - exists DL1, HP1, DP1, DL2, HP2, DP2, HL, mc. cbn [build_tree_loop1].
    split; [reflexivity|]. split; [reflexivity|]. split; [| lia].
    apply (HR2_ext _ _ _ _ _ _ R); intros u; split; intros X;
      first [left; exact X | destruct X as [X|[X1 X2]]; [exact X | exfalso; lia]].
  - pose proof (hu_lens _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as (LFC1 & LFC2 & LDL1 & LDL2 & LHP1 & LHP2 & LDP1 & LDP2 & LBC1 & LBC2).
    pose proof E_TS as HE.
    rewrite !loop1_step. destruct (Z.ltb_spec n E) as [Cn|Cn]; [|lia].
    rewrite <- (AG_get _ _ _ n (hu_fc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R)) by (left; lia).
    destruct (Z.eqb_spec (arr_get FC1 n) 0) as [Z0|Z0]; cbn [negb].
    +
      assert (R1 : HR2 V (fun u => D u \/ u = n)
                     (U1 FC1 (arr_set DL1 n (wrap16 0)) HP1 HL 573 DP1 BC1 OL SL MC1)
                     (U2 FC2 (arr_set DL2 n (wrap16 0)) HP2 HL 573 DP2 BC2 OL SL MC2)).
      { apply HR2_U; try assumption; try (rewrite arr_len_set; assumption).
        - exact (hu_fc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R).
        - apply AG_set_ext; [exact (hu_dl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) | lia].
        - exact (hu_dp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R).
        - exact (hu_hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R).
        - exact (hu_V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R). }
      destruct (IH (n + 1) mc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
        as (DL1' & HP1' & DP1' & DL2' & HP2' & DP2' & HL' & mc' & E1 & E2 & R' & B').
      exists DL1', HP1', DP1', DL2', HP2', DP2', HL', mc'. split; [exact E1|]. split; [exact E2|]. split; [| lia].
      apply (HR2_ext _ _ _ _ _ _ R'); intros u; split; intros X.
      * destruct X as [X|[X1 X2]]; [left; exact X | right; split; [lia | exact X2]].
      * destruct X as [X|[X1 X2]]; [left; exact X|]. right. destruct (Z.eq_dec u n) as [->|N]; [exfalso; exact (X2 Z0) | split; [lia | exact X2]].
      * destruct X as [[X| ->]|[X1 X2]]; [left; exact X | right; split; [lia | exact Z0] | right; split; [lia | exact X2]].
      * destruct X as [X|[X1 X2]]; [left; left; exact X|]. destruct (Z.eq_dec u n) as [->|N]; [left; right; reflexivity | right; split; [lia | exact X2]].
    +
      assert (R1 : HR2 (fun u => V u \/ u = n) D
                     (U1 FC1 DL1 (arr_set HP1 (HL + 1) n) (HL + 1) 573 (arr_set DP1 n (wrap8 0)) BC1 OL SL MC1)
                     (U2 FC2 DL2 (arr_set HP2 (HL + 1) n) (HL + 1) 573 (arr_set DP2 n (wrap8 0)) BC2 OL SL MC2)).
      { apply HR2_U; try assumption; try (rewrite arr_len_set; assumption).
        - eapply AG_mono; [exact (hu_fc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R)|]. intros i [X|[X| ->]]; [left; exact X | right; exact X | left; lia].
        - exact (hu_dl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R).
        - apply AG_set_ext; [exact (hu_dp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) | lia].
        - intros j Hj. rewrite !arr_get_set. unfold arr_inb. rewrite LHP1, LHP2.
          destruct (Z.eqb_spec (HL + 1) j) as [<-|N]; cbn [andb].
          + replace ((0 <=? HL + 1) && (HL + 1 <? 573)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
            split; [reflexivity | right; reflexivity].
          + destruct (hu_hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R j ltac:(unfold live in *; lia)) as [A B]. split; [exact A | left; exact B].
        - intros u [X| ->]; [exact (hu_V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R u X) | lia]. }
      destruct (IH (n + 1) n _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
        as (DL1' & HP1' & DP1' & DL2' & HP2' & DP2' & HL' & mc' & E1 & E2 & R' & B').
      exists DL1', HP1', DP1', DL2', HP2', DP2', HL', mc'. split; [exact E1|]. split; [exact E2|]. split; [| lia].
      apply (HR2_ext _ _ _ _ _ _ R'); intros u; split; intros X.
      * destruct X as [[X| ->]|[X1 X2]]; [left; exact X | right; split; [lia | exact Z0] | right; split; [lia | exact X2]].
      * destruct X as [X|[X1 X2]]; [left; left; exact X|]. destruct (Z.eq_dec u n) as [->|N]; [left; right; reflexivity | right; split; [lia | exact X2]].
      * destruct X as [X|[X1 X2]]; [left; exact X | right; split; [lia | exact X2]].
      * destruct X as [X|[X1 X2]]; [left; exact X|]. right. destruct (Z.eq_dec u n) as [->|N]; [exfalso; exact (Z0 X2) | split; [lia | exact X2]].
Qed.

Lemma loop2_relU : forall f mc V D FC1 DL1 HP1 DP1 BC1 FC2 DL2 HP2 DP2 BC2 HL OL SL MC1 MC2,
  HR2 V D (U1 FC1 DL1 HP1 HL 573 DP1 BC1 OL SL MC1) (U2 FC2 DL2 HP2 HL 573 DP2 BC2 OL SL MC2) ->
  0 <= HL <= E -> -1 <= mc < E ->
  exists FC1' HP1' DP1' FC2' HP2' DP2' HL' OL' SL' mc' (V' : Z -> Prop),
    build_tree_loop2 f (U1 FC1 DL1 HP1 HL 573 DP1 BC1 OL SL MC1) t mc = (U1 FC1' DL1 HP1' HL' 573 DP1' BC1 OL' SL' MC1, mc')
    /\ build_tree_loop2 f (U2 FC2 DL2 HP2 HL 573 DP2 BC2 OL SL MC2) t mc = (U2 FC2' DL2 HP2' HL' 573 DP2' BC2 OL' SL' MC2, mc')
    /\ HR2 V' D (U1 FC1' DL1 HP1' HL' 573 DP1' BC1 OL' SL' MC1) (U2 FC2' DL2 HP2' HL' 573 DP2' BC2 OL' SL' MC2)
    /\ (forall u, V u -> V' u) /\ (forall u, V' u -> V u \/ 0 <= u < E)
    /\ HL <= HL' <= HL + Z.of_nat f /\ (forall i, E <= i -> arr_get FC1' i = arr_get FC1 i).
Proof.
  induction f as [|f IH]; intros mc V D FC1 DL1 HP1 DP1 BC1 FC2 DL2 HP2 DP2 BC2 HL OL SL MC1 MC2 R HHL Hmc.
  - exists FC1, HP1, DP1, FC2, HP2, DP2, HL, OL, SL, mc, V. cbn [build_tree_loop2].
    split; [reflexivity|]. split; [reflexivity|]. split; [exact R|]. split; [intros u Hu; exact Hu|]. split; [intros u Hu; left; exact Hu|].
    split; [lia|]. intros; reflexivity.
  - pose proof (hu_lens _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as (LFC1 & LFC2 & LDL1 & LDL2 & LHP1 & LHP2 & LDP1 & LDP2 & LBC1 & LBC2).
    pose proof E_TS as HE.
    rewrite !loop2_step. destruct (Z.ltb_spec HL 2) as [C|C].
    2:{ exists FC1, HP1, DP1, FC2, HP2, DP2, HL, OL, SL, mc, V.
        split; [reflexivity|]. split; [reflexivity|]. split; [exact R|]. split; [intros u Hu; exact Hu|]. split; [intros u Hu; left; exact Hu|].
        split; [lia|]. intros; reflexivity. }
    cbv zeta.
    set (node := if mc <? 2 then mc + 1 else 0). set (mc' := if mc <? 2 then mc + 1 else mc).
    assert (Hnode : 0 <= node < E /\ -1 <= mc' < E /\ node <= 2) by (subst node mc'; destruct (Z.ltb_spec mc 2); lia).
    clearbody node mc'.
    set (SL' := if stree_has t then wrap64 (SL - stree_Len t node) else SL). clearbody SL'.
    assert (R1 : HR2 (fun u => V u \/ u = node) D
                   (U1 (arr_set FC1 node (wrap16 1)) DL1 (arr_set HP1 (HL + 1) node) (HL + 1) 573 (arr_set DP1 node (wrap8 0)) BC1 (wrap64 (OL - 1)) SL' MC1)
                   (U2 (arr_set FC2 node (wrap16 1)) DL2 (arr_set HP2 (HL + 1) node) (HL + 1) 573 (arr_set DP2 node (wrap8 0)) BC2 (wrap64 (OL - 1)) SL' MC2)).
    { apply HR2_U; try assumption; try (rewrite arr_len_set; assumption).
      - eapply AG_mono; [apply AG_set; exact (hu_fc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R)|]. intros i [X|[X| ->]]; [left; exact X | right; exact X | left; lia].
      - exact (hu_dl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R).
      - apply AG_set_ext; [exact (hu_dp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) | lia].
      - intros j Hj. rewrite !arr_get_set. unfold arr_inb. rewrite LHP1, LHP2.
        destruct (Z.eqb_spec (HL + 1) j) as [<-|N]; cbn [andb].
        + replace ((0 <=? HL + 1) && (HL + 1 <? 573)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
          split; [reflexivity | right; reflexivity].
        + destruct (hu_hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R j ltac:(unfold live in *; lia)) as [A B]. split; [exact A | left; exact B].
      - intros u [X| ->]; [exact (hu_V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R u X) | lia]. }
    destruct (IH mc' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R1 ltac:(lia) ltac:(lia))
      as (FC1' & HP1' & DP1' & FC2' & HP2' & DP2' & HL' & OL' & SL'' & mc'' & V' & E1 & E2 & R' & V1 & V2 & B' & FE).
    exists FC1', HP1', DP1', FC2', HP2', DP2', HL', OL', SL'', mc'', V'.
    split; [exact E1|]. split; [exact E2|]. split; [exact R'|].
    split; [intros u Hu; apply V1; left; exact Hu|].
    split; [intros u Hu; destruct (V2 u Hu) as [[X| ->]|X]; [left; exact X | right; lia | right; exact X]|].
    split; [lia|].
    intros i Hi. rewrite (FE i Hi). rewrite arr_get_set. destruct (Z.eqb_spec node i); [lia | reflexivity].
Qed.

Lemma loop4_step_relU V D FC1 DL1 HP1 DP1 BC1 FC2 DL2 HP2 DP2 BC2 HL HM OL SL MC1 MC2 node :
  HR2 V D (U1 FC1 DL1 HP1 HL HM DP1 BC1 OL SL MC1) (U2 FC2 DL2 HP2 HL HM DP2 BC2 OL SL MC2) ->
  2 <= HL -> HL + 2 <= HM -> HM <= 573 -> E <= node -> node + 1 < TS ->
  (forall i, HM <= i < 573 -> D (arr_get HP1 i)) ->
  exists FC1' DL1' HP1' DP1' FC2' DL2' HP2' DP2' n m,
    V n /\ V m
    /\ (forall f, build_tree_loop4 (S f) (U1 FC1 DL1 HP1 HL HM DP1 BC1 OL SL MC1) t node
         = let s4 := U1 FC1' DL1' HP1' (HL - 1) (HM - 2) DP1' BC1 OL SL MC1 in
           if 2 <=? HL - 1 then build_tree_loop4 f s4 t (node + 1) else s4)
    /\ (forall f, build_tree_loop4 (S f) (U2 FC2 DL2 HP2 HL HM DP2 BC2 OL SL MC2) t node
         = let s4 := U2 FC2' DL2' HP2' (HL - 1) (HM - 2) DP2' BC2 OL SL MC2 in
           if 2 <=? HL - 1 then build_tree_loop4 f s4 t (node + 1) else s4)
    /\ HR2 (fun u => V u \/ u = node) (fun u => D u \/ u = m \/ u = n)
           (U1 FC1' DL1' HP1' (HL - 1) (HM - 2) DP1' BC1 OL SL MC1) (U2 FC2' DL2' HP2' (HL - 1) (HM - 2) DP2' BC2 OL SL MC2)
    /\ (forall i, HM - 2 <= i < 573 -> D (arr_get HP1' i) \/ arr_get HP1' i = m \/ arr_get HP1' i = n)
    /\ (forall i, 0 <= i < E -> arr_get FC1' i = arr_get FC1 i).
Proof.
  intros R HHL HHM H573 Hn1 Hn2 TD.
  pose proof (hu_lens _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as (LFC1 & LFC2 & LDL1 & LDL2 & LHP1 & LHP2 & LDP1 & LDP2 & LBC1 & LBC2).
  pose proof E_TS as HE.
  pose proof (hu_fc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as AFC. pose proof (hu_dl _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as ADL.
  pose proof (hu_dp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as ADP. pose proof (hu_hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as AHP.
  pose proof (hu_V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) as HV.

  set (n := arr_get HP1 1).
  destruct (AHP 1 ltac:(unfold live; lia)) as [E2n Vn]. fold n in E2n, Vn.
  destruct (AHP HL ltac:(unfold live; lia)) as [E2l Vl].
  set (HPa1 := arr_set HP1 1 (arr_get HP1 HL)). set (HPa2 := arr_set HP2 1 (arr_get HP1 HL)).
  assert (Ra : HR2 V D (U1 FC1 DL1 HPa1 (HL - 1) HM DP1 BC1 OL SL MC1) (U2 FC2 DL2 HPa2 (HL - 1) HM DP2 BC2 OL SL MC2)).
  { apply HR2_U; try assumption; try (subst HPa1 HPa2; rewrite arr_len_set; assumption).
    intros j Hj. subst HPa1 HPa2. rewrite !arr_get_set. unfold arr_inb. rewrite LHP1, LHP2.
    destruct (Z.eqb_spec 1 j) as [<-|N]; cbn [andb]; [split; [reflexivity | exact Vl]|].
    apply AHP. unfold live in *; lia. }
  destruct (pqdownheap_relU V D FC1 DL1 HPa1 DP1 BC1 FC2 DL2 HPa2 DP2 BC2 (HL - 1) HM OL SL MC1 MC2 1 Ra ltac:(lia) ltac:(lia))
    as (HPb1 & HPb2 & Eb1 & Eb2 & Rb & Ob & Lb).
  pose proof (hu_hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rb) as AHPb.
  set (m := arr_get HPb1 1).
  destruct (AHPb 1 ltac:(unfold live; lia)) as [E2m Vm]. fold m in E2m, Vm.
  pose proof (hu_lens _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rb) as (_ & _ & _ & _ & _ & LHPb2 & _).

  set (fq := arr_get FC1 n + arr_get FC1 m).
  set (dq := (if arr_get DP1 m <=? arr_get DP1 n then arr_get DP1 n else arr_get DP1 m) + 1).
  assert (Efq : arr_get FC2 n + arr_get FC2 m = fq) by (subst fq; rewrite <- !(AG_get _ _ _ _ AFC) by (right; assumption); reflexivity).
  assert (Edq : (if arr_get DP2 m <=? arr_get DP2 n then arr_get DP2 n else arr_get DP2 m) + 1 = dq)
    by (subst dq; rewrite <- !(AG_get _ _ _ _ ADP) by assumption; reflexivity).
  set (FC1' := arr_set FC1 node (wrap16 fq)). set (FC2' := arr_set FC2 node (wrap16 fq)).
  set (DL1' := arr_set (arr_set DL1 m (wrap16 node)) n (wrap16 node)). set (DL2' := arr_set (arr_set DL2 m (wrap16 node)) n (wrap16 node)).
  set (DP1' := arr_set DP1 node (wrap8 dq)). set (DP2' := arr_set DP2 node (wrap8 dq)).
  set (HPc1 := arr_set (arr_set (arr_set HPb1 (HM - 1) n) (HM - 2) m) 1 node).
  set (HPc2 := arr_set (arr_set (arr_set HPb2 (HM - 1) n) (HM - 2) m) 1 node).
  pose proof (HV n Vn) as Rn. pose proof (HV m Vm) as Rm.
  assert (Rc : HR2 (fun u => V u \/ u = node) (fun u => D u \/ u = m \/ u = n)
                 (U1 FC1' DL1' HPc1 (HL - 1) (HM - 2) DP1' BC1 OL SL MC1) (U2 FC2' DL2' HPc2 (HL - 1) (HM - 2) DP2' BC2 OL SL MC2)).
  { apply HR2_U; try assumption; try (subst FC1' FC2' DL1' DL2' DP1' DP2' HPc1 HPc2; rewrite !arr_len_set; first [assumption | lia]).
    - subst FC1' FC2'. eapply AG_mono; [apply AG_set_ext; [exact AFC | lia]|].
      intros i [X|[X| ->]]; [left; left; exact X | left; right; exact X | right; reflexivity].
    - subst DL1' DL2'. eapply AG_mono; [apply AG_set_ext; [apply AG_set_ext; [exact ADL | lia] | rewrite arr_len_set; lia]|].
      intros i [X|[-> | ->]]; [left; left; exact X | left; right; reflexivity | right; reflexivity].
    - subst DP1' DP2'. apply AG_set_ext; [exact ADP | lia].
    - intros j Hj. subst HPc1 HPc2. rewrite !arr_get_set. unfold arr_inb. rewrite !arr_len_set, Lb, LHPb2.
      destruct (Z.eqb_spec 1 j) as [<-|N1]; cbn [andb].
      { replace ((0 <=? 1) && (1 <? 573)) with true by reflexivity. split; [reflexivity | right; reflexivity]. }
      destruct (Z.eqb_spec (HM - 2) j) as [<-|N2]; cbn [andb].
      { replace ((0 <=? HM - 2) && (HM - 2 <? 573)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
        split; [reflexivity | left; exact Vm]. }
      destruct (Z.eqb_spec (HM - 1) j) as [<-|N3]; cbn [andb].
      { replace ((0 <=? HM - 1) && (HM - 1 <? 573)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
        split; [reflexivity | left; exact Vn]. }
      destruct (AHPb j ltac:(unfold live in *; lia)) as [A B]. split; [exact A | left; exact B].
    - intros u [X| ->]; [exact (HV u X) | lia]. }
  assert (LHPc1 : arr_len HPc1 = 573) by (subst HPc1; rewrite !arr_len_set; exact Lb).
  destruct (pqdownheap_relU _ _ FC1' DL1' HPc1 DP1' BC1 FC2' DL2' HPc2 DP2' BC2 (HL - 1) (HM - 2) OL SL MC1 MC2 1 Rc ltac:(lia) ltac:(lia))
    as (HPd1 & HPd2 & Ed1 & Ed2 & Rd & Od & Ld).
  exists FC1', DL1', HPd1, DP1', FC2', DL2', HPd2, DP2', n, m.
  split; [exact Vn|]. split; [exact Vm|].
  split.
  { intros f. rewrite loop4_unfold. unfold SMALLEST. cbv zeta. autorewrite with btupd.
    fold n. fold HPa1. rewrite Eb1. autorewrite with btupd. fold m.
    replace (HM - 1 - 1) with (HM - 2) by lia.
    fold fq. fold FC1'. fold dq. fold DP1'. fold DL1'. fold HPc1.
    rewrite Ed1. autorewrite with btupd. reflexivity. }
  split.
  { intros f. rewrite loop4_unfold. unfold SMALLEST. cbv zeta. autorewrite with btupd.
    rewrite E2n, E2l. fold HPa2. rewrite Eb2. autorewrite with btupd. rewrite E2m.
    replace (HM - 1 - 1) with (HM - 2) by lia.
    rewrite Efq, Edq. fold FC2'. fold DP2'. fold DL2'. fold HPc2.
    rewrite Ed2. autorewrite with btupd. reflexivity. }
  split; [exact Rd|].
  split.
  { intros i Hi. rewrite (Od i) by lia. subst HPc1. rewrite !arr_get_set. unfold arr_inb. rewrite !arr_len_set, Lb.
    destruct (Z.eqb_spec 1 i) as [<-|N1]; [exfalso; lia|]. cbn [andb].
    destruct (Z.eqb_spec (HM - 2) i) as [<-|N2]; cbn [andb].
    { replace ((0 <=? HM - 2) && (HM - 2 <? 573)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia). right; left; reflexivity. }
    destruct (Z.eqb_spec (HM - 1) i) as [<-|N3]; cbn [andb].
    { replace ((0 <=? HM - 1) && (HM - 1 <? 573)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia). right; right; reflexivity. }
    left. rewrite (Ob i) by lia. subst HPa1. rewrite arr_get_set. destruct (Z.eqb_spec 1 i); [exfalso; lia|]. cbn [andb]. apply TD. lia. }
  intros i Hi. subst FC1'. rewrite arr_get_set. destruct (Z.eqb_spec node i); [exfalso; lia | reflexivity].
Qed.

Lemma loop4_relU : forall f j L V D FC1 DL1 HP1 DP1 BC1 FC2 DL2 HP2 DP2 BC2 OL SL MC1 MC2,
  HR2 V D (U1 FC1 DL1 HP1 (L - j) (573 - 2 * j) DP1 BC1 OL SL MC1) (U2 FC2 DL2 HP2 (L - j) (573 - 2 * j) DP2 BC2 OL SL MC2) ->
  2 <= L <= E -> 0 <= j <= L - 2 -> (Z.of_nat f >= L - j - 1) ->
  (forall i, 573 - 2 * j <= i < 573 -> D (arr_get HP1 i)) ->
  exists FC1' DL1' HP1' DP1' FC2' DL2' HP2' DP2' (V' D' : Z -> Prop),
    build_tree_loop4 f (U1 FC1 DL1 HP1 (L - j) (573 - 2 * j) DP1 BC1 OL SL MC1) t (E + j) = U1 FC1' DL1' HP1' 1 (573 - 2 * (L - 1)) DP1' BC1 OL SL MC1
    /\ build_tree_loop4 f (U2 FC2 DL2 HP2 (L - j) (573 - 2 * j) DP2 BC2 OL SL MC2) t (E + j) = U2 FC2' DL2' HP2' 1 (573 - 2 * (L - 1)) DP2' BC2 OL SL MC2
    /\ HR2 V' D' (U1 FC1' DL1' HP1' 1 (573 - 2 * (L - 1)) DP1' BC1 OL SL MC1) (U2 FC2' DL2' HP2' 1 (573 - 2 * (L - 1)) DP2' BC2 OL SL MC2)
    /\ (forall i, 573 - 2 * (L - 1) <= i < 573 -> D' (arr_get HP1' i))
    /\ (forall u, V u -> V' u) /\ (forall u, D u -> D' u) /\ (forall u, V' u -> V u \/ E <= u)
    /\ (forall i, 0 <= i < E -> arr_get FC1' i = arr_get FC1 i).
Proof.
  induction f as [|f IH]; intros j L V D FC1 DL1 HP1 DP1 BC1 FC2 DL2 HP2 DP2 BC2 OL SL MC1 MC2 R HL Hj Hf TD; [lia|].
  pose proof E_TS as HE.
  destruct (loop4_step_relU V D FC1 DL1 HP1 DP1 BC1 FC2 DL2 HP2 DP2 BC2 (L - j) (573 - 2 * j) OL SL MC1 MC2 (E + j) R
              ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) TD)
    as (FC1a & DL1a & HP1a & DP1a & FC2a & DL2a & HP2a & DP2a & n & m & Vn & Vm & EQ1 & EQ2 & Ra & TDa & FE).
  rewrite (EQ1 f), (EQ2 f). cbv zeta.
  destruct (Z.leb_spec 2 (L - j - 1)) as [C|C].
  - replace (L - j - 1) with (L - (j + 1)) in Ra |- * by lia.
    replace (573 - 2 * j - 2) with (573 - 2 * (j + 1)) in Ra, TDa |- * by lia.
    replace (E + j + 1) with (E + (j + 1)) by lia.
    destruct (IH (j + 1) L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(intros i Hi; exact (TDa i Hi)))
      as (FC1' & DL1' & HP1' & DP1' & FC2' & DL2' & HP2' & DP2' & V' & D' & E1 & E2 & R' & TD' & HV1 & HD1 & HV2 & FE').
    exists FC1', DL1', HP1', DP1', FC2', DL2', HP2', DP2', V', D'.
    split; [exact E1|]. split; [exact E2|]. split; [exact R'|]. split; [exact TD'|].
    split; [intros u Hu; apply HV1; left; exact Hu|].
    split; [intros u Hu; apply HD1; left; exact Hu|].
    split; [intros u Hu; destruct (HV2 u Hu) as [[X| ->]|X]; [left; exact X | right; lia | right; exact X]|].
    intros i Hi. rewrite (FE' i Hi). apply FE. exact Hi.
  - exists FC1a, DL1a, HP1a, DP1a, FC2a, DL2a, HP2a, DP2a, (fun u => V u \/ u = E + j), (fun u => D u \/ u = m \/ u = n).
    replace (L - j - 1) with 1 in Ra |- * by lia.
    replace (573 - 2 * j - 2) with (573 - 2 * (L - 1)) in Ra, TDa |- * by lia.
    split; [reflexivity|]. split; [reflexivity|]. split; [exact Ra|]. split; [exact TDa|].
    split; [intros u Hu; left; exact Hu|]. split; [intros u Hu; left; exact Hu|].
    split; [intros u [X| ->]; [left; exact X | right; lia]|].
    exact FE.
Qed.

End Flat.
End BT.
