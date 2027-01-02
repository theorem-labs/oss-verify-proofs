(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflSafeB3.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import Trees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import BuildTreeModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import GenBitlenModel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefDeflSafeZ.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefDeflSafeB1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit.Z Require Import RefDeflSafeB2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefDeflSafeB3 () := KReplay.lz_vm "#$:TI99OSSVerify6Proofs4zlib;gzio_fuzzer3libDubsan_halts_any_exit1Z<DeflateState=d!s3%_state00C!t&a6ZIface3arrI47Corelib7Numbers7BinNums1Z00I:!t6`=RefDeflSafeB34Tail3L1I00C56Stdlib6ZArith6BinInt1Z2ltK!t`?2!sD=8positive01!sKG!spH3!v=,4Init5Logic3and!u:>3addC!s^19Datatypes3fst!x+b>GenBitlenModel3GB1!t==snd!w3>e!w3@1C!{%n3Dad!svb5Trees8heap_ge!vec9Tree!v`$5tsizeC!{Rt2HM!yV82ex00!s@:q!~;d>Build!uS+6bt_upd!#38h7arr!wA$!vJt5dl_at!ttnlen!z}c!tt-Z4zsum!umvw_cnt!}X<6to_na!sF=3sub!vRi6wrap64!uXxoptI!#4O:4bool!{Zd!#3p/9stree_has!uDu6w_stat!vEyvfC!~s78eq_ind_r!tDu8HM_rang!#5Su8ML!t%&!#A>nsd_max_length!t$o8sd_elems!|z=pow!vEu7E!vDh!t$01;!u@$!t#&!uF<mul!tDo25hr_mc!syp4hr_L!u8<>pow_pos_nonneg!#<@74True!#C3=:pow!sf&K!#4R;list01I4!sj&9micromega:ZM!s1';!t#%!uh$!#=t3!sr30K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!vz8!st13Op205!spE1K!urA!sF=6option!tZ8!ut3!tWF3!uII3!t<F3!x]<8B!sJ&!sH6!|2-CZ!sT$Checker_soundK!#G-:!v`>bool01!t:A=!t:0!sR6!{|&4find!#7~t4tail!#<Dupar_spec!t%u3pa!#?Hu2!v{w5dadi!s~v6tid_!u#w3t!t}w5posof!#UR;4andb!#>=<ltb!tau1C!#FA76eq_sym!~0B2!#=<<ltb_irrefl!t-<!}}x8dad_cell!#Na<ltb_l!#J0u6C_step!#CF=in!#EfuC!#De$!#7=73and01!#=l<prod00K!sFA1!#U;mset!#R]m16!#Yqb!#`$05xbits!#R9uLen!y,<8ltb_spec!wm<8BoolSpec!#G==8min!sl7!#=5%or!xU?lis!#E}8!#GU:!#BUD5Psatz06!sOK4!#AO=3Pol!#gJ>1Z!#AkE!t6&2!u|<3nat!sEC1!vBN!#G3F6!#CrH1!#3Z<eq!#9$<8eq!ypB7reflect00!#7L73not!u<F7!z285Fals!#oak7arr_in!#;e>eb!#<H;?andb_true_intro!#8k=eb_l!#YTvnd_cases!#IwD!#JBE!#a,u8tid!v@$!wvi9!#7F$_id!uDE7!~9>N02!t_i;!#j$%_set!#J{5;ZifyClasses;rew_iff_revI!~n@!#sZ=max!t5B5mkre!#@6=of_nat!}O87iff_sym!sc34Znat5Nat2Z7inj_iff!tSEapp!sK68ZifyInst@!tV%_!#iP$_eq!tC>8inj_succ!#:F=ax!#L~$!uN78!w<%fl!u+B6!u+$2!sLB3inj!uP?7Inj_Z_Z!smB7!x}&!#E$@!#eiv7leaf_m!vJ93iff!#7CE9!#L5uleafbK!#N3tL1I!#VD3!#w$+1!~gnlen!#Ebe!#sw1ind!swo9zsum_sno!|\=7add_0_r!sG=mul_0_!#g^tf!#Wwu5C_po!#rbu9cnt_bound!~HB9and_morph!#4-Beq!#6Z$!#4r6eq_transC5!#:t'!#:l%6IntDef!$,H%!sE=!#y<'!sg=sub!sE?mu!#S~87f_equa!x~c!$$A1<!#z&$_add!z%d!#NQ18GB1_fl!$#Pc!#NT/7tree_d!u|r:bt_!t#i!t{1ds_heap!t{q7bt!s|$".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section Tail.
Variable t : tree_id.
Variable FC2 : arr.
Variable DL2 : arr.
Variable L : Z.
Variable mc : Z.
Variable FCf : arr.
Variable DLf : arr.
Variable HPf : arr.
Variable DPf : arr.
Local Notation E := (sd_elems t).
Local Notation ML := (sd_max_length t).
Hypothesis HR : heap_result t FC2 DL2 L mc FCf DLf HPf DPf.

Definition HM : Z := 574 - 2 * L.

Definition tail (i : Z) : Prop := HM <= i < 573.

Definition nd (i : Z) : Z := arr_get HPf i.
Definition leafb (i : Z) : bool := nd i <? E.

Lemma ML_range : 7 <= ML <= 15 /\ E <= 2 ^ ML.
Proof. destruct t; cbn -[Z.pow]; unfold L_CODES, D_CODES, BL_CODES, MAX_BITS, MAX_BL_BITS; cbn; lia. Qed.

Lemma E_range : 19 <= E <= 286.
Proof. pose proof (elems_range t). lia. Qed.

Lemma HM_range : 2 <= HM <= 570.
Proof. unfold HM. pose proof (hr_L _ _ _ _ _ _ _ _ _ HR). pose proof E_range. lia. Qed.

Fixpoint find_pos (k : nat) (u : Z) : Z :=
  match k with
  | O => HM
  | S k' => let i := 572 - Z.of_nat k' in if arr_get HPf i =? u then

              match k' with O => i | _ => let j := find_pos k' u in if (arr_get HPf j =? u) && (j <? i) then j else i end
            else find_pos k' u
  end.

Fixpoint scan_pos (k : nat) (u : Z) : Z :=
  match k with
  | O => HM
  | S k' => if arr_get HPf (HM + Z.of_nat k') =? u then HM + Z.of_nat k' else scan_pos k' u
  end.
Definition posof (u : Z) : Z := scan_pos (Z.to_nat (573 - HM)) u.

Lemma scan_pos_spec : forall k u, (exists i, HM <= i < HM + Z.of_nat k /\ nd i = u) ->
  HM <= scan_pos k u < HM + Z.of_nat k /\ nd (scan_pos k u) = u.
Proof.
  induction k as [|k IH]; intros u Hex; cbn [scan_pos].
  - destruct Hex as (i & Hi & _). lia.
  - unfold nd in *. destruct (Z.eqb_spec (arr_get HPf (HM + Z.of_nat k)) u) as [Eq|Ne].
    + split; [lia | exact Eq].
    + destruct Hex as (i & Hi & Ei).
      destruct (IH u) as [A B]; [| split; [lia | exact B]].
      exists i. split; [|exact Ei]. destruct (Z.eq_dec i (HM + Z.of_nat k)) as [->|]; [congruence | lia].
Qed.

Lemma posof_spec : forall u, Vj t FC2 (L - 1) u -> tail (posof u) /\ nd (posof u) = u.
Proof.
  intros u Hu. unfold posof, tail. pose proof HM_range as R.
  destruct (hr_cov _ _ _ _ _ _ _ _ _ HR u Hu) as (i & Hi & Ei).
  destruct (scan_pos_spec (Z.to_nat (573 - HM)) u) as [A B].
  { exists i. unfold HM in *. split; [lia | exact Ei]. }
  unfold HM in *. split; [lia | exact B].
Qed.

Lemma posof_nd : forall i, tail i -> posof (nd i) = i.
Proof.
  intros i Hi.
  assert (Vi : Vj t FC2 (L - 1) (nd i)).
  { destruct (Z.eq_dec i HM) as [->|N].
    - unfold nd, HM. rewrite (hr_root _ _ _ _ _ _ _ _ _ HR). unfold Vj. right. pose proof (hr_L _ _ _ _ _ _ _ _ _ HR). lia.
    - apply (hr_tail _ _ _ _ _ _ _ _ _ HR). unfold tail, HM in *. lia. }
  destruct (posof_spec (nd i) Vi) as [A B].
  apply (hr_inj _ _ _ _ _ _ _ _ _ HR); unfold tail, HM in *; [lia | lia | exact B].
Qed.

Lemma nd_cases : forall i, tail i ->
  (0 <= nd i < E /\ arr_get FC2 (nd i) <> 0) \/ (E <= nd i < E + L - 1).
Proof.
  intros i Hi. pose proof (hr_L _ _ _ _ _ _ _ _ _ HR).
  destruct (Z.eq_dec i HM) as [->|N].
  - unfold nd, HM. rewrite (hr_root _ _ _ _ _ _ _ _ _ HR). right. lia.
  - pose proof (hr_tail _ _ _ _ _ _ _ _ _ HR i ltac:(unfold tail, HM in *; lia)) as V. unfold Vj, V0, Vscan in V. unfold nd. lia.
Qed.

Definition dadid (i : Z) : Z := E + (572 - i) / 2.
Definition par (i : Z) : Z := posof (dadid i).

Lemma dadid_range : forall i, HM < i < 573 -> E <= dadid i < E + L - 1 /\ 2 * (dadid i - E) <= 572 - i <= 2 * (dadid i - E) + 1.
Proof.
  intros i Hi. unfold dadid, HM in *. pose proof (hr_L _ _ _ _ _ _ _ _ _ HR).
  assert ((572 - i) / 2 < L - 1) by (apply Z.div_lt_upper_bound; lia).
  assert (0 <= (572 - i) / 2) by (apply Z.div_pos; lia).
  pose proof (Z.div_mod (572 - i) 2 ltac:(lia)). pose proof (Z.mod_pos_bound (572 - i) 2 ltac:(lia)). lia.
Qed.

Lemma par_spec : forall i, HM < i < 573 -> tail (par i) /\ par i < i /\ nd (par i) = dadid i /\ E <= nd (par i).
Proof.
  intros i Hi. pose proof (dadid_range i Hi) as [D1 D2]. pose proof (hr_L _ _ _ _ _ _ _ _ _ HR).
  destruct (posof_spec (dadid i)) as [A B]; [unfold Vj; right; lia|].
  unfold par. split; [exact A|]. split; [| split; [exact B | rewrite B; lia]].

  destruct (Z.eq_dec (posof (dadid i)) HM) as [->|N]; [unfold tail, HM in *; lia|].
  pose proof (hr_old _ _ _ _ _ _ _ _ _ HR (posof (dadid i)) ltac:(unfold tail, HM in *; lia)) as O.
  unfold nd in B. rewrite B in O. specialize (O ltac:(lia)).
  set (d := dadid i) in *. assert (Ed : d = E + (572 - i) / 2) by reflexivity.
  destruct (Z_lt_le_dec (posof d) i) as [|C]; [assumption|]. exfalso.
  assert ((572 - posof d) / 2 <= (572 - i) / 2) by (apply Z.div_le_mono; lia). lia.
Qed.

Lemma dad_cell : forall i, HM < i < 573 -> arr_get DLf (nd i) = nd (par i).
Proof.
  intros i Hi. destruct (par_spec i Hi) as (_ & _ & B & _). rewrite B. unfold nd, dadid.
  apply (hr_dad _ _ _ _ _ _ _ _ _ HR). unfold HM in Hi. lia.
Qed.

Lemma par_of_child : forall i p, HM < i < 573 -> tail p -> par i = p <-> nd p = dadid i.
Proof.
  intros i p Hi Hp. destruct (par_spec i Hi) as (A & _ & B & _). split.
  - intros <-. exact B.
  - intros Ep. apply (hr_inj _ _ _ _ _ _ _ _ _ HR); unfold tail, HM in *; [lia | lia |]. unfold nd in *. rewrite B, Ep. reflexivity.
Qed.

Lemma children_leaf : forall p i, tail p -> nd p < E -> HM < i < 573 -> par i <> p.
Proof.
  intros p i Hp Hl Hi E1. pose proof (proj1 (par_of_child i p Hi Hp) E1). pose proof (dadid_range i Hi). lia.
Qed.

Lemma children_internal : forall p i, tail p -> E <= nd p -> HM < i < 573 ->
  (par i = p <-> (i = 572 - 2 * (nd p - E) \/ i = 571 - 2 * (nd p - E))).
Proof.
  intros p i Hp Hint Hi. rewrite (par_of_child i p Hi Hp). unfold dadid.
  pose proof (Z.div_mod (572 - i) 2 ltac:(lia)). pose proof (Z.mod_pos_bound (572 - i) 2 ltac:(lia)).
  split; [intros Ep | intros [-> | ->]]; [lia | |].
  - replace (572 - (572 - 2 * (nd p - E))) with ((nd p - E) * 2) by lia. rewrite Z.div_mul by lia. lia.
  - replace (572 - (571 - 2 * (nd p - E))) with (1 + (nd p - E) * 2) by lia. rewrite Z.div_add by lia. change (1 / 2) with 0. lia.
Qed.

Lemma children_pos : forall p, tail p -> E <= nd p ->
  HM < 571 - 2 * (nd p - E) /\ 572 - 2 * (nd p - E) < 573 /\ p < 571 - 2 * (nd p - E).
Proof.
  intros p Hp Hint. pose proof (nd_cases p Hp) as C. pose proof (hr_L _ _ _ _ _ _ _ _ _ HR).
  destruct C as [[A0 B0]|C]; [lia|].
  assert (HMlt : HM < 571 - 2 * (nd p - E)) by (unfold HM; lia).
  split; [exact HMlt|]. split; [lia|].
  destruct (par_spec (571 - 2 * (nd p - E)) ltac:(lia)) as (A & B & _).
  pose proof (proj2 (children_internal p (571 - 2 * (nd p - E)) Hp Hint ltac:(lia)) (or_intror eq_refl)) as P.
  rewrite P in B. exact B.
Qed.

Fixpoint Cf (f : nat) (i : Z) : Z :=
  match f with
  | O => 0
  | S f' => if i <=? HM then 0 else Z.min (Cf f' (par i) + 1) ML
  end.
Definition C (i : Z) : Z := Cf 573 i.

Lemma Cf_stable : forall f g i, tail i -> (Z.to_nat (i - HM) < f)%nat -> (Z.to_nat (i - HM) < g)%nat -> Cf f i = Cf g i.
Proof.
  induction f as [|f IH]; intros g i Hi Hf Hg; [lia|].
  destruct g as [|g]; [lia|]. cbn [Cf].
  destruct (Z.leb_spec i HM) as [Le|Gt]; [reflexivity|].
  destruct (par_spec i ltac:(unfold tail in Hi; lia)) as (A & B & _). pose proof HM_range.
  rewrite (IH g (par i) A); [reflexivity | unfold tail in *; lia | unfold tail in *; lia].
Qed.

Lemma Cf_S : forall f i, Cf (S f) i = if i <=? HM then 0 else Z.min (Cf f (par i) + 1) ML.
Proof. reflexivity. Qed.

Lemma C_root : C HM = 0.
Proof. unfold C. change 573%nat with (S 572). rewrite Cf_S. rewrite Z.leb_refl. reflexivity. Qed.

Lemma C_step : forall i, HM < i < 573 -> C i = Z.min (C (par i) + 1) ML.
Proof.
  intros i Hi. unfold C. change 573%nat with (S 572). rewrite Cf_S.
  replace (i <=? HM) with false by (symmetry; apply Z.leb_gt; lia).
  destruct (par_spec i Hi) as (A & B & _). pose proof HM_range.
  rewrite (Cf_stable 572 573 (par i) A); [reflexivity | unfold tail in *; lia | unfold tail in *; lia].
Qed.

Lemma C_range : forall i, tail i -> 0 <= C i <= ML.
Proof.
  intros i Hi. pose proof ML_range. destruct (Z.eq_dec i HM) as [->|N]; [rewrite C_root; lia|].
  rewrite C_step by (unfold tail in Hi; lia).
  assert (GEN : forall f z, 0 <= Cf f z).
  { induction f as [|f IH]; intros z; [cbn; lia|]. rewrite Cf_S.
    destruct (z <=? HM); [lia|]. pose proof (IH (par z)). lia. }
  pose proof (GEN 573%nat (par i)). unfold C in *. lia.
Qed.

Lemma C_pos : forall i, HM < i < 573 -> 1 <= C i.
Proof.
  intros i Hi. rewrite C_step by exact Hi. destruct (par_spec i Hi) as (A & _). pose proof (C_range _ A). pose proof ML_range. lia.
Qed.

Definition tid (u : Z) : bool := arr_get HPf (posof u) =? u.

Lemma posof_range : forall u, HM <= posof u < 573.
Proof.
  intros u. unfold posof. pose proof HM_range.
  assert (G : forall k, HM <= scan_pos k u <= HM + Z.of_nat k /\ (0 < Z.of_nat k -> scan_pos k u < HM + Z.of_nat k)).
  { induction k as [|k IH]; cbn [scan_pos]; [lia|]. destruct (_ =? _); [lia|]. destruct IH. lia. }
  destruct (G (Z.to_nat (573 - HM))) as [A B]. rewrite Z2Nat.id in A, B by lia. lia.
Qed.

Lemma tid_true : forall u, tid u = true <-> (tail (posof u) /\ nd (posof u) = u).
Proof.
  intros u. unfold tid, nd, tail. rewrite Z.eqb_eq. pose proof (posof_range u). tauto.
Qed.

Lemma tid_nd : forall i, tail i -> tid (nd i) = true /\ posof (nd i) = i.
Proof. intros i Hi. rewrite (posof_nd i Hi). split; [| reflexivity]. unfold tid. rewrite (posof_nd i Hi). apply Z.eqb_refl. Qed.

Definition dl_at (h : Z) (u : Z) : Z := if tid u && (posof u <? h) then C (posof u) else arr_get DLf u.

Lemma leaf_mc : forall i, tail i -> (nd i < E <-> nd i <= mc).
Proof.
  intros i Hi. pose proof (hr_mc _ _ _ _ _ _ _ _ _ HR). destruct (nd_cases i Hi) as [[A B]|A]; [|lia].
  split; [intros _ | lia]. apply (hr_mc_max _ _ _ _ _ _ _ _ _ HR); assumption.
Qed.

Definition w_opt (i : Z) : Z := zind (leafb i) * (arr_get FC2 (nd i) * (C i + xbits t (nd i))).
Definition w_stat (i : Z) : Z := zind (leafb i) * (arr_get FC2 (nd i) * (stree_Len t (nd i) + xbits t (nd i))).
Definition w_cnt (b : Z) (i : Z) : Z := zind (leafb i && (C i =? b)).
Definition w_ovf (i : Z) : Z := zind (C (par i) =? ML).

Record L1I (s : deflate_state) (BC0 : arr) (OL SL : Z) (h : Z) (X : deflate_state) (ovf : Z) : Prop := {
  l1_h : HM + 1 <= h <= 573;
  l1_X : exists DL BC OL' SL',
           X = bt_upd s t FCf DL HPf 1 HM DPf BC OL' SL' mc
           /\ (forall u, arr_get DL u = dl_at h u) /\ arr_len DL = tsize t
           /\ (forall b, 0 <= b < 16 -> arr_get BC b = zsum (w_cnt b) (HM + 1) (Z.to_nat (h - HM - 1))) /\ arr_len BC = 16
           /\ OL' = wrap64 (OL + zsum w_opt (HM + 1) (Z.to_nat (h - HM - 1)))
           /\ SL' = (if stree_has t then wrap64 (SL + zsum w_stat (HM + 1) (Z.to_nat (h - HM - 1))) else SL);
  l1_ovf : ovf = zsum w_ovf (HM + 1) (Z.to_nat (h - HM - 1)) }.

Lemma cnt_bound : forall b lo n, 0 <= zsum (w_cnt b) lo n <= Z.of_nat n.
Proof.
  intros b lo n. induction n as [|n IH]; [cbn; lia|]. rewrite zsum_snoc. unfold w_cnt at 2. pose proof (zind_le1 (leafb (lo + Z.of_nat n) && (C (lo + Z.of_nat n) =? b))). unfold w_cnt in IH |- *. lia.
Qed.

Lemma L1_step : forall s BC0 OL SL h X ovf,
  L1I s BC0 OL SL h X ovf -> h < 573 ->
  L1I s BC0 OL SL (h + 1) (fst (GB1 t mc X h ovf)) (snd (GB1 t mc X h ovf))
  /\ 0 <= Dad X t (heap_get X h) < tsize t.
Proof.
  ltac2:(KReplay.run1z (kr_t_RefDeflSafeB3 ()) [] "#17Yp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000S10g001LS11g002VS12Q!s%&0Q12g0034S13f6f5f4f3f2f1f0O7Q13f7!s;/g004LS14f4g004hS15g005FS16g005kS17Q16!s%-7!s%%g006PS18O1O1S19O1S1:O1S1;O1S1<O1S1=!sA%>!s,%?O2g0075S1@Q13f9f8f7f6g007PS1Af5Q15Q!st$2S1Bg007mS1C!uA+8JS1Dp,1tp,2mcf4f5f3O5S1EO3g009\S1F!sR%Q1EO3O7Q1@g00:9S1Gg00:US1Hg00;3S1If4p,1tg00<CS1Jf4f5O2O3S1KO2Q14Q1Kg00=QS1Lp,1tO1O2O2O2pB1000f0Q1@Q1GQ1Ag00>`S1M!u,/Nf6O2Q1Gf6Q1?O2!ug$@5S1OQ11!s%$!s//!wp%!s/+@g00@OS1PQ10f:g00@iS1Qf?!uj%3FCff3p,3HPf!t@'Q1Mp,3DPf!xH%!v7$O<O3!tq$2Q1P!vX%B>S1RQ12f4f0O3S1Sg00CLS1Tf<f0O2O3i201upB112!uT%!s^&DdS1UQ12f3O2S1VQ!v-+3S1W!t2'!v'%Hf0O2S1XQ14f0!tm$7Q!x{%YO1S1ZO2S1[O2S1\!t+%Q!t_'!ss$]g00F2S1^g00GCS1_f1O1Q1Ng00H[S1`g00I;S1aQ1af=Q1MO2!w:,O1S1bO3O3!wf%i211b!uA$1!uA+Q!u<%2O2Q1ZO3S1c!sA+!{b$IXS1dQ1Af=Q!tQ$JeS1eQ1NQ1`Q!tC%;!tC6fO3O2O1O3!sp&0g00L=S1g!v[%L]S1h!vN%Q!t+%<!t+%N3S1i!t+$!sh&f<n010!s#$20000!s<$!s$+i223SL'pB012!s5$33O!s5&3O2i242BC!s4$4O2i252DL!s4$5O2Q!z4I!u5$0f;Q1Qf@!z&aQ1SQ1Tf=!yl%!yg-!yD+!xm+]Q1^Q!xW+!w0,>!w06j!xM,!xH-!x3/!w$&>!s{$!x%1<!sw6k!x%3Q!w|$Q!ww2=!su$!wr%!sY&f=!wr?!wk'!wd'!w^'!wX%!t;&7!xu%OLS1l!tx09!tx4O3O3Q14f:Q1?O!wr%3f?f>f=f<Q1Af;!sS,Q!#6$&Q!#5{-:f;f9O5S1mO3Q!#5v+m!#5v%!}q%Q1If:p,1tQ1Jf:f;!#5b$n!#5b%nQ!#5]6i266l1_ovf!wX$6f0!y~K=Q1QfB!y~h?!y~^@!w38!y{G@!y{-j!y_I?!y_-!sY&f?!y_W!w$H>Q1QfC!w$-4!w$WRQ12f5f0O3Q1Tf@!w14!#6W,!tg$!#8j'!wILA!}P6o!wLKA!~I6?!sw6p!whI@!wh-!sY&f@!whU!t3&;!st$!~<%b!}{'>!}{/CfBf!tD$!y3$!}{A>f?f=O5S1q!}{0q!}{4>!}{'>f?!}{%r!}{&r!}{8!}q3!yf:@Q1QfE!yf-6!yf\7!yf'B!yf?6O2S1s!yiWC!~4\C!yf-o!yJIB!yJ-!sY&fB!yJO!w;?AQ1QfF!w;-7!w;;3!w;C8!w;'C!w;?7!}{A!~m&!sA$!wA8D!}36t!wD8!sw%VQ1Z!t6&!wO0D!~76B!t&6u!wkIC!wk-!sY&fC!wkM!t'&?!~/-o!~/'B!~//GfFfEfD!tA&!~/ABfCfAO5S1v!~/0v!~/4B!~/'BfC!~/%w!~/&w!~/B!yi7CQ1QfH!yi-9!yi;5!yiC:!yi'E!yi?9O2S1x!ylD7!yl>F!~/I!tC-5O2!yp:F!yp-t!yTIE!yT-!sY&fE!yTG!wE6DQ1QfI!wE-:!wE;6f2!wEA;!wE'F!wE?:!~0F8!wB>G!}+6y!wE>s!w>22!vc&G!~06E!t&6z!wZIF!wZ-!sY&fF!wZE!s{&C!~$-z!~$'F!~$/KfJfIfH!u0&!~$AFfGfEO5S1{!~$0{!~$4F!~$'FfG!~$%|!~$&|!~$E!yX'FQ1QfK!yX-<!yX;8f4!yXA=!yX'H!yX?<O2S1}!y[D:!y[>I!xW6~!}zC8!}z44!xk&I!yb-y!yFIH!yF-!sY&fH!yF?!w7,GQ1QfL!w7-=!w7;9f5f1!w7?>!w7'I!w7?=O2S20!w7D;!w7>J!#60Nx!w,25!vR&J!}i6H!x8521!wI21!wI9I!wI,!sY'fI!wI=!ss&G!}a-~!}a'J!}a/OfNfMfLQ1AfK!}aCJfKfIO5S22!}a/22!}a4J!}a'JfK!}a$!#C1$4Q23!}aB!yJ$IQ1QfN!yJ-?!yJ;;f7f3!yJ+g00PdS24!tg$QfO!sh-@!sh;<f8f4!sh&!s^$!z54B!z5'M!z5/S25!z83AO2S26!z8D?!z8>N!z8N20!z829!yA&N!z86L!z867!z825!z89M!z8-!sY&fM!z8;S28!z;+K!z;-!tV'M!tV69O3O3S2:Q14fN!zZ$S2;!z]&SfRfQfPQ1AfO!s\,S2<!z`93fOfMO5S2=!z`0=!z`43!z`'3fO!z`%>!z`&>!z`>!#ZW&71XpB0127!yE6A!yE'L!#4T>@O2S2?!yBD>!yB5!vM%!#4;9}!y%28!x20!y%1K!wQ6@!y%24!y%9L!y%-!sY&fL!#4;>@Q25Q28Q2:Q!xI4!x::Q1QfS!}x-D!}x;@f<f8!}x&S2A!xp'B!xp0B!xp3Q2A!xq&Q2A!xr'C!xr&C!#?7D!wk-D!x`'O!x`?DO2S2D!x`DB!~|>Q!wx6E!#3#=?!x|2<!x,&Q!x|6O!t&6F!x|28!x|9P!x|-!sY&fP!x|;!v53EO2S2G!v5DC!v5>R!#63N6!v22=!u;&R!v26P!v26H!v229!v29Q!v2-!sY&fQ!v29!so&O!#6++!xC%Q14fR!#=A-WfVfUfTQ1AfS!#=AAQ1QfW!|K-H!|K;Df@f<!|K+IfSfQO5S2J!|K0J!|K5I!|K+IfS!|K%!#xH%2K!#=yD!xk'GO!#MuDF!xh>U!wg6L!xk>D!xk2@!wt&U!xk6S!t&6M!xk2<!xk9T!xk-!sY&fT!xk;!uj7G!uj>V!{TOG!ug2A!tp&V!ug6T!ug6N!ug2=!ug9U!ug-!sY&fU!ug7!sm&S!{R-L!{R'V!{R/[fZfYfXQ1AfW!{RF[!{R-L!{R;HfDf@!{R+OfWfUO5S2P!{R0P!{R5O!{R+OfW!{R%Q!{R&Q!#8wD!xH1I!xH>X!wG6R!#ONBHO!#ON2D!w[&Y!xR6W!t16S!xR2@!xR9X!xR-!sY&fX!xR9!tp1I!tp4E!sy&Z!tp,!u_$!tT/A!tT9Y!tT-!sY&fY!tT5!sk&W!y~,!uy+Y!|N8Q14fZ!z?/_f^f]f\Q1Af[!z?F_!z?-P!z?;LfHfD!z?+Tf[fYO5S2U!z?0U!z?5T!z?+Tf[!z?%V!z?&V!#6kLK!wN4H!vs&]!y@6[!y@6W!wj2D!wj9\!wj-!sY&f\!wj7!tV'I!s_&^!tV6\!tV6X!tV2E!tV9]!tV-!sY&f]!tV3!si&[!y@6]!y@<^!y@/cfbfaf`Q1Af_!y@Fc!y@-T!y@;PfLfH!y@+Yf_f]O5S2Z!y@0Z!y@5Y!y@+Yf_!y@%[!y@&[!y@FfK!vY&`!wP6^!v,7!wM/H!wM9`!wM,!sr+_!sr:f`!wf:^!wf6`!wf<aQ!$;/%QB!v>'!$5e$8O1O1S2!yk'GQ!$91%7!$<B&=O1!s$&2S2]!sj$R]!sj$!sm+!$<n$!sp&^O1S2_g00T8S2`!v~'Q1GQ!s4'!sZ&2^!sW%aO2S2b!sI$g00URS2!y#$O1g00VgS2dQ2\!sb+O2S2eO2S2f!tX$WD!tU49O1S2g!t%%hQ!sr'!tP&c!tP->!st%iO2S2jg00X^!sC'@Q2j!s~'Ag00Z7S2k!tT$!st-!w&'S2l!#TP%m!#3c%2l!#CI,O2S2n!tz$ZT!{N+2p,3DL2p,1L!{9$!{c%!s;$f!{g%!{\%p,2HRO:!{8+!{f%2S2oQ1!#ZA$!ta-!t3$[g!t3b2\p,1LO2S2pQ1Gp,1L!t13]9S2q!wZ3rQ14Q1HQ2\O2S2s!}7&!xn/!sE%e!|u-000S2t!sQ'!s_$ug00]aS2vg00^=S2w!t6/f1O3pB0000i282HapB0128S2xQ2uQ2v!so'!t1/!sF$yp-!#3}$2g00^aS2zg00_AS2{!yz$_mS2|Q!s3&`MS2}!sP%`kS2~Q!$=9$S30f1g00aIS31Q12O1O4S32g00agS33!s8$g00bES34g00biS35!s;'cTS36g00d3S37Q37g00dSS38g00e3S39Q!sQ&Q36Q!sG$Q!sB%WS3:!tX%fBS3;!u8$!}g&2S3<g00feS3=g00gLS3>!sF$?O2S3?O4g00goS3@O7S3Ag00hOS3BQ37O1Q34!t?:i1S3C!sB7Q!tr9Q!tm'iUS3DQ12Q!ts&8O2S3EQ!ta&!|6+3FO3S3Gg00j8S3HQ3<O4Q3@O7g00j_S3I!t37f4O6S3JO7S3KQ!u9+!tuUQ3EQ!tB/S3LQ3AO7O8O8g00k!sx-!u5$Mg00kef0f2g00lWS3NQ1gg00m1S3OO!#B+$!s6$Qf0f2O2Q3OO3dg00n=!ul$Hf1O3O4S3Pi294__ffpB2129i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1!{C$<i2=4__x!#st$=i2>4__p!sB%>!{<+Q14f1!xj&Q!#4f'f1!wB/Rf2O!$GY$3S!sI%f!s5&TQ14f3!se&U!}U1!|P$<!s+$=!s+$>f0Q1Gfk!sU$fkQ1Mf9fdO5i2?7__arith!u=$?i2@6__sat3!s6$@i2A!s6%4!s6$Ag00n\S3VfhO1eQ!s-%g0103fiQ2rQ2tQ2xQ!}p-Q2z!}Y$Q!}a&Q32Q!}-&!{8:Q3AQ!{ZAQ!yif=!yi/W!yi+Q3MQ3P!xa%!xU%!xL%!xD%!x<%!x4%S3X!u[,3QQ!we&4!we'YQ!w[ES3Z!w^%!#:$$flQ1Mf:feO5!wS%!wI%!w?%!#C'$3Vg011NS3[fiO1!#;:$14Q!s5%fiO!#Ea+g012dS3\!sB&O1S3]g0149S3^!s7$3!#<G/3]O!#]m,3VQ3[fj!t01jO1fj!t0-Q!t'%!sL$S3_Q3^!s2$!s~2_!#Ut,3fofnfmflQ1Afk!#E8Eo!#;['ff`!#E8:\fXfT!#E8&3`fkfiO5S3a!#E8-3a!#E833`p!#E8%3`fkO2O3S3b!#;7$3b!#E81f0!v1&l!v11mO1fm!v15m!v1%cQ3^!s2$!v12c!v1-!sm$nO1fn!sm5n!sm%dQ3^!s2$!sm2d!vv-sfrfqfpQ1Afo!vvFs!vv-d!vv;`f\fX!vv+efofmO5S3f!vv0f!vv5e!vv+efo!vv%g!vv&g!vv5!ux%pO1fp!ux5q!ux%hQ3^!s2$!ux2hO2!sZ5r!sZ%iQ3^!s2$!sZ2!|2'3fwfvfuftQ1Afs!vRFw!vR-h!vR;df`f\!vR+jfsfqO5S3k!vR0k!vR5j!vR+jfs!vR%l!vR&l!vR6!ue-t!zP$3^!s/$!ub2!sG$u!#Iz$g015QS3mfvf=!vS,gg016jS3nQ3\fv!sq%O!#Kq&g018@S3o!sB+fv!#RL-gQ!s]%w!s]2Q!sX%!s=$fwO!#TT$3f|f{fzfyQ1Afx!w5F|!w5-m!w5;ifefa!w5+pfxfvO5S3!$FY/3!$FY3Q3p!w5+pfx!w5%!$F[%3r!w59!uc'y!uc9z!uc$zO3Q3mQ3[f{O1f>!vI4!s@&O1S3s!sl5!s9$!sG%3!sa8|!sa%t!sa5!s9$!sG%!w5&p+01Bp+01Ap+01@f~Q1Af}!w>E!s^%!wA,r!wA;nfjff!wA+uf}f{O5S3!$?k/3!$?k3Q3u!wA+uf}!wA%!$?m%3w!wA@Q3[f~!{2$!wF5Q3[!u]$!sE'!s4+3Q3N!|:%!v&$!up%!s^$1RQ12!#Me%!sA$3!sK-3Q24!sK$T!v-$!s@&B!#Bq$x!s@$PQ12f0!tJ,C!wc%yO3i2B1zpB012B!sm$gQ3OQ1g!tF'g!|h%9XS3zf0g01:6S3{!u>%!so-|!s2%2!}p$:SS3}Q3|O1!u-+DLf!sW-3S3~!#Vn0Q3yO3!tT$1!uC%!u@%!u1'!#X/%3zQ3OQ3{f0!t=+Q3}f0O1Q!sw=Bg01;gS40!uR${p!z%'BO2S41g01<CS42g01<c!vU'!$R&$gQ42Q41O3g01=GS43!s9&!v;1!tc%f0O2S44Q3}p+01D!up8DO1O3!tt3!wW'D!vf$45!u|'g01=!t^$C!#F#-Q3XQ!#Bd%p+01!$=R$!s0&MfSf~!#Bj:!vc44!vZ%!wX&!v]9e!vM&C!w4&f0O6i2C1H!s~$C!xs,BO1O1f6O6!{b%!s9,7O6!{_'x!ub,!sB$S46O3e!#kd%v!s\-3S47fb!sm/!sk+47Q46!{U2CQ3yO2S48!{N0}!vu19!xz'!{I;Q3zf0Q!{?%45O1S4:!se%!vE%Q4:!xA245O3S4;!vT2!t7+!{+&!||,!{1AD!{1/!s|=BQ!{+'!t#,!wb&S4<!uL$!$HF-gQ3{f1!zY%=!#44%4f2f1O2S4>!#I]$Q14!sI'?!s[,!sJ&@!s[$!#Y:%4AQ4>!sI,3f2O2S4B!sI-g01?>!st%f0n20!u<'1!u=$000i2D1m!u@$Di2E1n!s1$ES4C!u-&4ApB112D!s+$ES4Df0!x6,!s,$!{s01!#NqZW!#NO+W!#M\H!vw'4f0!v9%E!vW%!uz$F!#MH4!xE%G!u4&GO1fEO3!}Q6!s:%C!#3x'3OQ4<O3Q!#3s$!ze544!{B,E!{B%G!#3q1!sD/!#3v34G!z_+!#9a$49O2!yf,!w,'!~J%!~E-yO1f2!~>&yO1f3!}J,8!t`,!#8[$4H!~7,wQ3yO3S4Ifc!s_$!s],IQ4HO3g01?^!xH5!#5=0G!#5='GQ1Mf!~U$@!#5@?!#7,'g01A7S4JQ1AQ49!#?7,!#aj+!tS$ATS4K!vX,!$%W$!#>G&4!s4$GQ4G!s]/2Q4Kp+01FfL!sS/!tI%F!#=R$G!s5,!sa0g01BnS4L!#A1%!sn$Jp+01Ip+01HQ!#A>$!$NA,S4M!#A:>!$M/-{!#A::wfsfo!#A:&4N!t0$!uf%5S4O!#A@-4O!#A@34N!#A@&!s`&O2O3S4P!#AC$4P!#AC/S4QQ24g01CI!sx%O2S4RQ1gQ4RQ3{!u0&!#@a0GO3S4S!v9$CiS4T!ub'!uV3g01DIS4UQ12f{Q4Sg01EWS4V!#6V&{!#lo,A!zD&{!s-+4S!#ni$!vv,WO2S4X!s[,4W!|A1S4YO1O4S4Z!vvG!}]'X!x1&E!t9,!s5$!t&3[O4Q!ub=Q!tC<Q!uw%wQ4YQ4V!u`,wQ4Y!uV/!#@[$d!#PD$2k!w;+!t'$SO3S4\!|%$Yg01FdS4]!xT$4SO2S4^!#FV$O!$LG9oQ2kQ!se$g01H8S4_!sb+Q!sb,fo!ui1!vF'4[O4!s@-101S4`Q4R!{x&L!{}2!vm&H!x$/a!{x+!$=^$F!s3,O7i2F1ppB012F!#<y&\!y}%!#<y$!t49!sz-!zl1f0O2!wo3L!wo/!wU$|f0Q!zHA|!s-'f0O3S4b!zJ1cO2S4d!zJ-c!yF3e!zJ%f!zJ;xftfp!zJ2d!v[&F!t9/g!s8$!t,3h!zM5!u\0f!zMAxQ4e!zM0xQ4e!zM:t!zM2!v/%i!zL$eQ!zG%!#?~$j!zFAp!zF$!s_%_!s\'Q!s\,fp!z@:h!z@5!#XH/4kO3O7!#Df,2!#<L+G!#;0$l!ybW!zH&H!wO%m!ymF!sX,!yu<4b!xL/nO2S4o!y_-n!xX3p!y_%q!y_OoQ!yM:r!yMBq!yMDp!yM3p!yMJ!vk-3S4s!v%$p!yU&!w/1t!y]Gs!y],!sd/Q!sd,!ye3S4u!yh+r!yh5!#V`/4v!yh5}!yh1w!yhP!yTjf0!yS/xO2S4y!yS-x!uh3z!yS%{!ySOy!yS;|!ySB{!ySDz!yS3z!yS?!xR&z!xB-Q!x2-|!x25}!x20}!x24!#E5%w!vc/~!$#|/!#Ob1!}q1!xq+HO1O!#vM-50O2S5!#Dh+Q50!v[252f0!#X5,INS53!x#-~O2g01J0S54Q14!s?1Q1GQ!tt1!te/4~O2S55O3Q5!|>$!sg2!u+/I!u+3!%CL$Q56!uy0!uv,f1!so9K!so37!ud1Q4JQ57!s{-S58O3f1!th<J!sw39O2S5:g01JTS5;!ss3<g01K6S5=Q1@Q14!sE1!u7&58Q57!#cw'!$33,57!sJ/!s^+3O2O2S5>!y:&!ti+L!ti3?!tY0@Q12!#z?1!s%+!vf$!$,=$1KPS5AQ2{g01L0S5Bg01L\S5C!sD%MES5D!s1&n!s-%NO!t@+Eg01NmS5F!s@%OVS5GQ!s%$g01P5S5!zM$S5IO1S5JO2S5KO3S5LQ!sX$Q5HO2S5MO3S5Ng01PTS5OO!#T<'O3S5P!#TA'2}!{]$0f!s1+!$-\$f3!s6&!s<4~Q!%Ga%5QO4S5Rf3Q!$/8+5SO4O4!#U<Ag01Q@S5T!#UX8!#|vV!$,S-!%O2'!$9H'5UO1S5V!vz%WQ3FO3S5XQ3=Q3E!#}Q%Q!$,S95O6S5YO7!te<!s]96O6S5Z!u'B<g01QdS5[!tU,O7O7!$$BC!$#xD5X!uM+!srBC!wJm>!yD$_O2S5\Q3H!vzE7O6S5]!sF=8O6S5^!u;/!upB5[!$&j+O8!$&dJi2G4__x!#7Q$G!s+$>i2H4__p!$0D$Hi2I4__p!sH%Ii2J4__p4!s4$J!~]8Q!#4W'1Af!$4p-5_f0!$0T$Q1@f!%<F&1f0O3S5`O2O!$1A&Af!#KD-5a!#5+%!#5/$_f2O2f7O!$z0%!sj$3f4!$R3,!$+Y<G!$+_$!s+$H!s+$I!s+$Jf0Q2fQ2b!#69/!#5n-P!|Z%!#FK-5cO2S5d!tQ'Q5cO3Q5bf!#;/+f4f5f[O:!#[W,Ai2K!$2$$!#[m$Ki2L2z!#_T$Li2M2H!s2%M!w#$Cf0O1Q1GQ59!#7,/eQ5<Q5>Q!#76<!wT-AQ2{Q5BQ5C!s5$!#5{$GQ5JO1S5fO2S5g!sB'KQ!#67$hO3Q5OO!sc5L!sl1IO2S5i!s[&j!s[+PO3O3!#6c1!#6H02Q5RO4f1!#6;+!#dJB!#6/P5Y!#4,B!|>$G!#4$'!~TY!$?<&2^O1S5kO2S5l!~\$!t#'!tTG5l!#5VkGQ3H!sv,!#5V~!#5V1!#5K$!tH+S5mQ5ZO7Q!#58$!#4pGG!#4pY!#4h-!#4`$!#4X$!#4G:f!$Oh&1Q4x!#Ah+f2Q4x!#3W'1f2!#AY$Q1GQ3R!#4b%!#41+4O2S5nf6!#48$!#B>&a!#45\!#4/+4Q5c!~K0!#S5+f3Q5b!#3[%9!#3[-!#3Q$!#3K$!#3E2n200212!#F/&11000!s'$i2N2b0!sU$N!s+$1!#g;%G!#jr%!#J9-55!#HR-!#F~1!s]+!#uY'!s8%HO!#]j,Mp!#PI0!#[C%I!#6P+!#W=@I!sI$!#NO1Mp!#Pd2}!sU,Q4Vf0!#Bw$p!#Ox:yfufq!#Ox0!#K5-56O2S5qQ4!u4$G!#LT2!#V^5!t`/!tE<!tz&y!#_}%!#P0&y!#af$!#P/5u!#V\8I!#FO$s!#S1$!#V[/!vM$S5!#V[AqQ2kQ5!#V[4!w3%!sd,fq!#]B85!#VX0001S5u!#QL-5u!#QL,!#Oj-50O2!#N|2!s:$1GQ50!#LO-51O3Q5q!#OT%5:Q5e!#Nt:5?!zX8LO!$\B'!sZ&2!z<&!%3h,S5v!s8$!sh2!sN+g!#KU$RKS5w!#>V+M!#>V$x!}h0y!x_,Hn01!}3%!su$O2O3i2O5Ebits!~X$O!#P61!#Nn,!s:+!u<-g01RhS5zQ!tA2{g01SJS5|!#4:&!sE-3Q5yO2S5}Q!u0/N!u0%!#Sp-S60!w+$!sk'!sR+O!sR$6!#s2,3S6!#SB'!v@$!%/s-63!s;,!wi&!v/=S64!#S3$!u-%b!t205Q5;!#Bf/Q!tX%6!t</!#S4/68!#EV+6!#S/54J!s=1S69Q6!#S@767O2S6:!s^&6!#B`,!#SC$6;!#SC2R!#SC16<!t70=Q!#C30Q!#~c5!#Po$!sU$>!#AI+!#<#E!#?X+!#;y>!wv$!u~%xQ4xO!%,1$<!#~T$TO1!#9K@i2P1e!so$Pf0O1g01SmS6?Q65O1S6@Q68Q6;Q!u^4!#<r/!ug4!#DL,!#St230O4S6Af3Q5S!#D\Og01TFS6B!#CY]!#S8%6C!v|$!s<+U!s<%D!#@w&6EO6!#C:_6DQ3=!#Tr%6C!#TM$6F!#CH`!#F|B6CQ3HQ!u;+!#C%Q!#Vm$!$]7'HO2S6GO3S6H!#CB`!y</!#Bd$2f!#5H$TjS6I!$25+2Q!#Oy%f5Q1Gf4f!$~H,Q5a!#PN%H!%5P%!#BkIf0!$%^'!~+&V!#3q$JO2Q6J!~#+!|7$f5f:f@O7!|=A!uN$Ef0O1i2Q1rn10212112Q!#Bf$12P1112E!sS$!}0%Q!sY$O!#CC+Q1G!#`}8?!#:y/5{Q5}Q!#7d'!#7A&!#7%$!#6^%65!}V>!#GS51!#PL7g!#Op3i!#Pa,!#o8$6KO3O3!#PQ:gQ5L!sB'!#_{'!#P=9!~o15!#PS3!#6+$5O2S6LO4O4!sI+!s_35Q!sC$!#3F'O4!#a%3!sa;!t2%4O2S6MO4S6N!sn1!#Qpr!}oAFQ3=!}o,!#Mu%!~c:^!#5@Jk!w|%OQ5[!~s/!#4,D6E!#5Q`FQ5[Q5W!#5CJ!#Q7?W!u4$O!#RY~!#RY>!wZ,!#`^99O6S6P!sF=:O6S6Q!#`~QG!#6p/!#6tPi2R4__x!#`X$Ri2S4__x5!s4$S!#78%B!#ST,B!#`~<1!#a+05_!#@N$R!%f5$@f!#PX%!&27$!#7Q+f3f2O3S6S!#Dv'f4!#As-Tf5!#I+&f6f7O3!#T0/!~S$Uf;O!%]h$6V!sP&5Q1B!#8F9!#8RBR!s+$S!#TK4!s+$!#aZ;6J!u+/W!uU,Q6WO3f3!#7P%VO1!#9>44f5f9fAfaO>!#9BEPf0O1Q!#BG<Q!#B>5!#DuK!yh$!#=Z'!y^AS6XQ!#=<'0!#}?%!#<_&!sF$Y!#E%I!#;j+!#;eV!#X&;f2!tG&!#X$&!yy&!#Wr$1!#~18!$3U+lp!$&?&O3S6ZeQ6Z!$NZ&!$@O&!sI$!#S,$1!#X1&Np!#X60!sT&!y60[!#X4@JO!#X45!%\h,!#V8%~!sU,Q4V!yx&J!#@?$\O4S6]!#X?:zfvfr!#Tm%f0!#Wf4!t:/!sl<!tT&z!tG,!#Wn/!s>-!#Wv9v!#Wv8!sW$S6^!#Ml$!t%+!#W~-!v?$S6_!#W~@rQ2kQ!sn%!#W~/!v}%!sd,fr!#W~7f0!#W}36`!#W}-6`!#W},12!y3'!#\-$zQ5w!t>,f0O2S6ag01UGS6b!x+2O3O2Q6\!vW&~f0!$LH2S6c!|y0TQ5v!#6^$d!$UR/!%K~+!sU+!t^6KO1!sc%eQ3zg01VUS6fQ1H!sE,O2S6!$T7$!sW+0!vL%!z#,!$%G%R!#E9%@f!w|$h!|\2!to4!x@,!tp5!t_$Q!tH2!$bg4!t3?5z!w;1!#Wn,!s=-3Q6aO2Q6e!#X80!sH$LO1f2!#[p0Q3zf1!ti$!vE-N!vE%i!t{,N!t{0S6jO2S6k!$\x'N!vM/Cf4O3S6l!#4'2T!#35%N!#35-m!#EP$n!#Xq,!t@%MO1f3O3S6oQ43!s=,N!v|83O!u93OO!$0$%!s5+!$LW06p!u3+O!u3/D!z`5Q1TQ63!%\X&0120!$Zl%6kQ3Og01W2S6qQ6iQ6jQ4L!tj$gQ6i!$ge+gQ6j!s4&!#6L$!$[,&6f!$Yl$!sC&G!$Z^%6r!#Os&G!$[&%6s!sX,!sJ$!$[#-6tQ6r!sF,3!%,G'!sF%g01W[!$Z|>!uK$D!#:H$S6u!ts&6tpB!$Zr,6vf0!v}0g01X;S6w!s5$fUO2S6x!#A[&!$SZ'!wR-14!wR-!%8B-Q6?!x>'!#6/'2!sa-3Q1HO3!sj%!#AT$!$t$+!t,:1aQ1A!sN+!%9h$!z4/y!}#%S6z!u$9P!sy1P!u$NP!u$0S6{!u'9!t06!td%S6|!tY0Q!sm%}f!%cf$@Q6}!s],Q!tg0S6~!tjAQO1O3S70!tm,71Q5;Q!#`V07!#Fj,!s@0!s~&6=Q6<!#b/7<!sJ/!#b+173!#b+2S!#b+0!tQ04Q!#Tq6Q!#D-A!#Lz~!#O8$G!$-z/S75!#L]:3O6S76O7S77Q3J!#Le,75!#L3G!#Kc&!#KQ+!zc%Xf!v>$8!&U/$G!%8X$2S79!#Ip3!#IX%f0!y$?W!y$%:!y$&S7;!ys,W!ys0!s;,f5O4!#FsE!#Z~%!{c7Q!{c1Q!{c,7<Q72Q73Q!xp:!$+-EKQ5jO3S7=!#Yy1!$'6?3!$'6&!s=%6A!$:V-!#XQD!#S^Wl!yb2>Q!$9B$!$7;~!$7;6hO2S7?!$$n07@!$$n6!#Vj~!#Vj,!#ZX$5VO2S7A!t`+BQ5^O7Q6PO7S7C!|^0!$&%cB012Ji2T4__p!#Uy$T!z-<!{8$f2!$7Q,!{K'hf3O2f5O2!&d>$!#T{,3!$74$f9!}k+3!%<c30!$76N!s+$T!#T`'2nQ2i!}p16yO2!}-,!#7J'!}|-f`fbO;!~$K!#>w,!$&B/U1o!sQ$U!$oy&Q4CQ!$r_$!#<}+!#I0&6xQ!#<a$6{Q6|!~`1!#B}+f0Q71!~fJ!#ZG2!#ed47=!#ed3S7D!$6|A!s614Q6MO4S7E!#3%,!sH35QO4f4!#3;+S7F!#3>\!#cx9!$DbB!$Ce$!}{,G!}xx7@!}@%!sE:6P!ttB!$LH%YVS7HQ!#45+\O2S7IQ5lO3Q3FO3!$5E/S7JO7O7S7K!uBrBQ!#bs$!#=\8;O6S7LO7S7M!tF,W!#3wWR!#3}:!#3u$i2V4__p6!s4$V!{KB1@!$DO%4f0!#r{$!#bi%!#48+4O2S7N!$6{$@f8!#>?&AQ2kQ2\!&]T$!#BX&!$7r+!sg$5nf:O2f;O2Q14f3f4!#4YMR!#4_@!s+$V!#4e+mQ2iQ7;!#Fo/W!#D;$!#4h3!#3K'!#4q2=!#4qJQ!#?DK!#f}5!#39C6N!~|4!#?3%L!#p`-S7O!#qf7S7P!#34Y5]!~uFg01Z9S7QQ!}8'Q5l!#p1&;O2S7R!},&!}#+S!#}5\!#qPA7R!#?S1T!t9\6P!s@<QQ!#3:$!#37s7L!#37<<O6S7U!tC/W!#nxT!#36,S!#3<@!#34H!$#1&4f0!#Rx$!~3%S7V!#cB,2S7W!#33$7Q1Gf5!sH%X!s9%9Q1@f:!#3K25!#3K/3O3S7Y!#3N,6Uf<O2!%I=$4!'#V$S7Z!#nrp!#3];jQ2p!#K@5WO1O2!%hD/!#3gA^f`fbO?!#3iJ!#A\8!sL$!#AW'O4!|t$1!%2V&6k!%2VBp!#Ux%!#]<'E!tr&PO1!#]D6!#_N$P!#X@,7[!sX-!#]^&1!%;[5!t;-!#aU&!%;e&!sg,1S7\Q7[O!%;j%7\O!%A,6!tk$S7!%xO3!tJ-!$'H%12!tL<!%;s&!t=,!#7p$!s|9!%;n+!t#%63O2S7^Q3O!#El&!v7%7[Q5;!$Jf17_!#XE%5o!t\&4J!sI3`Q5c!#XH&!$X$&Q7`!#X:3aQ69Q!#tjo3=!$:aO4f0Q4xO2!|d%!um%U!#tZBO!%:357^!z[8!wo%Q!wo+!ze+Q!xy8Q!zf5O!%:,0!x^0OO2S7b!x|-!x]42!xQ&P!y-$!%:R1!#K>&O1fC!%Eq-!s9%D!%Eq+!#f}+TQ63!sL-2S7cO3!$Gm/Q!t_+!#gV0!s\-!}@3!sj%6p!tm,f4!s2%!#{2+?Q6oO1!%FW/N!#6y$dQ1!#o}/63!'6p$!{O&3nf4!wE%3NQ1gf0O2!w|'nf5!#ly%!wv&!s:$7!s:'!uJ-!#lk${Q3of8!#}I$R!~3'!s9%O1S7e!x?/f8O3S7f!#3z2!st6!#44%R!#44-g!t+$7eQ!sh3O3i2W2T!'6N$W!#ly%!u,$6O1!#jY+!%Vj+!v\$!s>%!%g-$of!%S[$!xI&\!s8+!$&s$!#jI%7h!sV,0!sV4!s8$f!&4>+!t7$!%Tw&S7i!#k\%7i!sk,2!sk4!s8$!#Gy$!#kF'Z\f0O1f1!#kD;0!yx$h!uu$0f0f8f!#ie%!t4%8!t44!s8$f8!#4;&!sM%9!sM4!s8$f9!xe3!wj$:!$''%!x^+:!x^%j!x^0:O3S7k!x^9!sm'!xY&T!xY/lO2Q7jQ!sa3O3!%hs%of;!t|4<!t|$<!t|+3of=!ts%WO3S7mf:!#rj'Q3of>!sg%!#93'!}?$Y!x0%!vt&!#9['X!sN6Q3!w]$!|a,!%Yz,X!#cz$!t3$f0O6f>f1O6O1i2X2E!%9V$XQ6?Q7mO1S7neQ7nQ53!sW&!sg%!$Tm&!s:1!%BY$X!u6'!vd'!sH,O3!s9&?!s9%YO!w}$!sr+@!s=%Z!sr+Z!s<&O!#um/f1!xD&!%S{$7o!xD0BO3S7p!xD>B!xD+\!xD/qO2S7rQ7oQ!sd3!$}g&3ofA!tp%[O2!v1&BO1Q!sa%s!u>,!s;'Q1GQ7q!tx'2Q7rO3S7t!tV&C!tV+]!tV/uO2S7v!v60D!sP+^!sP/wO2S7x!t3$w!sM&O2S7y!x{'!vB$F!vB%z!vY+7z!vM0FO3S7{!ug1S7|!uj-E!tL+!&9I,S7}O2S7~!yp&7zO2i2Y2H!%|P$Y!$F?&7}!sh&O2S80!$U$2`O!$S;08!%Jp-S8!#qc,!s@0!uV&4J!s=1S83Q81!#qt68!s[,83!#@`284!#qt2a!te35!t406Q12!%|XH!#S74!#SZ&!#Sp10f!sA+O4!s2/!s41!s2/S87!#S[C!#]BC!#S,&9O2S88!$Q8$89!#hw+!'O@$!&7z$O2S8:!$C6f8:Q3=Q88!srJ!$TyV8:Q5[!t1,!$TV-JO8S8;!#QlO!$QV-GQ4xf1O2Q4>Q6SQ!$QR&f5!#<t%8<!#O`?>!%sB+!|$$K!}T$8=!}I0KO3S8>O3!sG&p+01ef5f9f=!#BK%!#Nl@Y!$;e60!#No/!$;a%i2Z2H!#=<$Z!}h&p+01[!#5@%O2Q7sQ7tQ!#4='7xQ!#3e'7{Q!#3,%7~Q82Q84Q!|%N!z|b!yZ&9!zNh8Q3HQ!{B5!y<^4!$sh$2!$-d$2O2S8?Q!y1L8>Q8=!xmaQ80!#7@&{O2!y,=10!#C<%!y,/!y#,!$BC;!sU1212Ci2[2Eu!sa$[!s+$W!$0f$!#DF/!s/&!sX$W!s^%!#CD0!#Rs%Q3of7!uq%QO2S8@!#CO'7!|?%A!|?07O3S8B!#I/9!sx0!#:g%Q!#8+-CO2S8DO2Q8AQ!sl3O3!$c{$W!tu$!#I+'42!%u-'8BO!$6r342Q!u%$!sw6!sK1!tDC!$jO,101f0!#RE%!vY%!#E7&7dQ6nO3eQ6lfnf4!%bo,!t:/!$:11!$9z3!si$i2\2N!x3%\f!$HgIQ6\g01\7S8E!$=},5;!%-718F!$P5,9!#=d7!sW2GQ59!#=d659!#=d+G!#=d3HQ58Q12Q!&GO$1ZO2S8IQ!&G>'!#E3$!&G8$d!sH,J!&GC18K!&FX%!&G-$1Z!&G$+!v<$8S8L!&Fz/!sh0!sF$M!%0kA1!%0n=fO1S8NO2S8O!$+&,!s/$6!%0w$O3O3S8P!$_N8!sn'8NO1S8!|P$RQ8P!$_aX4Q7E!#xN0!#xw;30!sO$7F!$^Z~!$^Z5!%?z$!$&/'!$4WAOQ5[!%>$+!#x<<!#z2B!so%!tD+!#kW]75!#zjH!#_/A!$^D|7B!#o]AAQ3H!#{4&aO2!vz,!%?n0!uu<!#rDG]G!t:$Ig01]jQ1YO1O3S8S!wF,8!#z]k!}e9=Q1@Q6R!#4'$f3Q5_O!%?x13!$]~+@Q79!$/T$!s@$2!$]i$!#y}%Q1Gf4!vI%!$/a%!$BD%f4O2S8TQ14f4Q8JO2!#z@9!#?$6!#zF;!#mU$!%qp'QO!#Md/6:f5Q6!%R8+!sL,f6f:f<f\!$/q6i2]!%?s$!#?z$]i2^!s6%!$p$$^!s+$!#eT&2O6!&fw%~O2ff!#:?'6cQ1TQ6[f0O2S8U!%vb'Q6]f0O3S8Vg01^HS8W!$SB1f0Q6\O5!#bO%!wm%!#8`$VQ8UO!'%,%g01_ZS8XQ1Pg01`ES8Y!&`@'Q6!&g|2S8ZO1S8[Q5G!sL+!t=$!sN4\O1S8]O1S8^O3S8_!tJ%g01`dS8`Q1HQ8ZO2S8aQ1AQ!s7&\O2S8!%D2-8cO3g01aAS8dQ8Y!u9&8YO1g01afS8!#ez%O1Q8YQ8Yg01bF!u\'ef1O1Q8e!#['$!s_%!%G5$g01bc!#BY$O3i2_1y!vA$_i2`1x!s1$`S8fQ8[Q8ag01cFS8g!sy$Y!{O'`Q12f!#;,$`Q8e!sC$`!'r1%!sg'hg01ckS8iQ8ZQ8Z!#AB&ZO2O<Q8^Q8cQ8g!u-%!|K'GQ8e!su&4!tW+jg01dXS8kQ8]Q8bQ!tZC8hQ8iQ8\Q8\!tB'\O2O<O<O<g01e<S8l!w5'!%Jk,!s7&!v[&bQ8\!#??,8\Q1H!sD/1!'%[$!um&!xw,!'3k2S8mO2S8n!s]$l!sQ+!#E:%L!sO,!s^4o!tl3o!tN,`!s7'S8pQ8o!tw/o!tw0p!tw8!tL&M!tL<O!wU%;Q1AQ5~!td/q!~t/!#Yq+q!#Yq8!s=/S8rQ8q!#Yq7q!u#,r!#C31!#Yn%6!$LX8Q1!$FcH!#B%8!$+6$EQ5gO3Q!%K['S8s!$z36NO3S8t!sH&u!sH38OQ8t!$zq96K!t?38O!t?&!#BL5!#BP;6M!$<G35Q!$zv%1Q5Q!#B+~!#B+36GQ3=Q!$/v$!s+%89!%[j,!yC&v!$/{%S8w!#BUG!#@-$!sS+O!%MMX8wQ3HQ6!#x}'5]!#BUF!%OgQ!$|+B<Q5[!v>18Q!v--x!uYbx!uY1!tZF!sS+!$23t5mQ6PO7Q!$z>04!z'l!#be$8v!vZ&yQ3H!#`F+S8z!$3Y%!tG'!yxE!#c^%<!sw&{!v8'!$3q~!#4IA!#87,!#7I$5a!$WJ$!#6y+|!#5|&f0Q8|!#8B-|Q1H!$@S$!#7;&f7!#E%&!&yr%4!$N'$!st,}!sg/}!#9',f2!#9&+1!$NC,6O2S8~f9O!'a\%!#Ec$B!s>$90f!$]S'f4!$|QB!$4W[!&:x'S!'$^$!%R1'!#<p-!':f2S9!s'$!tl'5!uT$S9!#lR+!s['f7f5f6f8f^p+01L!$|a/]!#F/$i2a2z!%_@$ai2b2H!s2%bi2c2z!$Zt$ci2d2H!s2%d!#F_/4Q8_Q8X!#;0%1AQ1NQ8eQ1`Q8mO1S94O1S95O2S96p+01KO3S97!sT1nO2S98!sD&Q8d!yW'!#D2%!#A>,!s9,!#EL$e^S99Q5`O!#`H$_!#B;%9:Q96Q98g01f<S9;!zV3!tI&!s~-!s19A!sS&3N!t=%fb!tH+gEQ1A!#EC%!+-V&!$jL&9<Q1NQ1N!$/+&NO2S9=Q95Q8n!#DK%!tV+!#DH&!tN78Y!#Cp&!#Fl$!#EZ&9>Q94!sr&!#DbFmQ8m!sp'mO2O<S9?O<OBp!%VU&K!sD%!wH%2O<g01giS9@!#H+$!#JW+5v!zD4AO1S9BQ5GQ!xX%C!#}~'!#Bx$9AO!w3$8n!#Bf,3S9DQ!#Ir2Q!#Im-fQ9BQ8hQ9AO1!u]J9AQ9A!u]&9AO2O<Q9CQ8j!sE$!zI$E!sr%!#Hj78jQ8kQ94Q9EQ!v<$!$~f$9D!#F^-!#F[%!uy2F!#FQ1!s7$!uz0FO2S9GQ9F!#4L,9F!#FQ-9G!#HJ;M!#FD7!#HD-6m!tb4H!tb3H!tb3HO2S9IQ9H!tb/H!tb0I!#H5863!t`87_Q!$;%6!#F<G!#Es'8u!#`2=!%yi,!s+/7O!$MK-f5Q6MO4!$f%P!#A]Q!$MrB!#D`'Y!wT%J!#Am3yQ3E!#Am&9K!#Am`9K!#DH1^O!%j2b!u$%!#?%'!#_9s!#B7~!%l?%8v!u3'!#A~MD!sf'<!$\Y$!sk+!#A{~!#A{Ff5!#?m+!#71$_!$=s$!~Q,L!~#/L!#Ar$6!}S%!#>a%5_!#_n'6U!#A%15af5!%>T$!#=2+6T!$i-%!#A,~01U!#A,-93!#D^/!#U%$U!u^/!#5f2S9NO2S9Of5!#A2/Uf7Q1Mf6f9f`p+01N!#A06!#A&$!#@|$!#@v$!#@p4i2e3EN!#w`$eO4Q97Q53!%9t-LO1!$7}&!s=51G!s5,!%5~$2!%:[1!sN$O3!s<2M!sd%g!s~5N!s~1N!s~,!%<>$Tp+01Sp+01Rp+01QQ7!%<+2f1!%:^2!'=|+!%:D%p!$P^0!%4t+PO1O1O4S9!'M5:p+01Af|fx!%m6'!%1V&l!sf'2S9Q!%<24!tR/!t+<!tl,A!$J$,!%<5,!sA2O!%<88|!%<88!$QS$9RQ!t+1!%<8-!u6&SO!%<8?xQ2kQ!sn%!%<8/!%'g$!sd,f!&B'1!vR'9Q!%<939TO!%<9,9TO3O7f1!y22!%-t%!s%%!$G>&4=!#}L$8?!}k%Q1G!&c>$!sF'@!sF$!#xN%9UQ8!&fz&4B!s@-g01hP!%2PC_!#FE'!tu$U!~J$_!s+$`!$r]'!%,x-g01i0!s;$fWO2S9Vg01jJS9WQ6~!{L,Q!{L+O2S9XQ9@Q!#K74!#Ai'!'gq2S9YO1S9ZO1S9[O2S9!sz$R!$G#+!sk%!#AO$YO2S9]!&Z@$RO3S9^!#KYG9:Q9\!sp&!#Eu-hQ!tK%_O1S9`O2Q!#KU^!#Jx'9=Q9[Q9`!#JmN9>Q9ZQ9_!#GvJYQ9!#KG&9Y!#JU$a!#JU&R!w,%!#JU'RO2O<f6O4S9bQ9^Q!#JZ4!~e%!'ih,S9c!wm4dO1S9e!#nE%91O1S9fO1S9g!#Jt2dO!#Jt$!s4%!sb$h!#K#0i!#K#C!u_$9d!#K#LdQ9d!v/'d!#K#$g!#K#%!tz%j!#K#DfQ9j!t>K1Q9!$XX&91!wG%kO<O<f8O4S9lQ9i!#Kc2!'f{2S9mO2S9n!#J&0mO!#J&1!sK$oQ9m!#?%-m!#J&/o!#J&'S9p!#Ki2!'l/2S9qO2S9rQ1!#m56!$h/,S9s!sa4tO2S9u!u$1t!u$3!sK$vQ9t!u$/t!u$0v!u$-w!#m>5!'h_,S9x!tU4yO2S9zQ!#mG'!$Fb'X!$Fb19{!#l}-9|!u0,!s@0!te&4J!s=1S9}Q9{!#mV69{!uB,}!$1c29~!$HI2Y!te2:!%~M-S:1Q1!$bX3!s%%!$HID!s+%5Q!#Mj-!s20!$H7-!%sv,S:2!%syDjcS:3!#I[U<!&Gs1!sSC!$Hg'YO2S:4!#N1,!#M>]:4!'Gt0:5!su,L!#JNP!wW,9WQ4?Q8?O!$|Y%2O2Q3T!#HE@!+@2%!#;t%]!#<N,f;f=!&ut/!#FyM!#Fr$i2f5Epos!#G%$!'Oz$C!%1O'1P!'<8$kGS:6p!#Ai&2O3S:7eQ:7g01l_S:8p+01Up!#Ev0Q8C!#D'%U!#EW6F!#>m,!#EW'!&$Z$:9O4S::!#EZ=Bf}fy!#B-%S:;!~S&O!#E]%!%G#$:<!#?/A!+'12S:=O1S:>O1S:?O2S:@!ss%!#?/6:=O2!#?+$QO3S:A!#?+J:@!#?+7!tH%BO1S:C!#?+m:?Q:C!#?+Q:>Q:B!#:cI:=Q:=!#:c%!v0$<!#?%&!xf$Q!#?%+QO2O<f5O4S:DQ:A!#?%57g!wU4EO1S:FQ5GQ9ZO1S:G!#>g1:EO!v5$9]!#>\/:H!#>\B:F!w;$E!#>\K:EQ:E!u_'EO2O<Q:GQ8jQ9_!#>TDZQ9_Q9aO<O<f7O4S:IQ:H!#<%%9!u_$J!#9M%!#l`&Q9hQ9!$ZQ-91!#;D/h!#;D+:KQ9oQ!#<y'9NO2S:L!sv'O!#<G0!sC$MQ9N!t%/N!t%/:M!t%-NQ9vQ!#;j4W!#:'2O!#:'/P!#;j+!s@0!#;j+!sW2QQ:O!#;j6:O!te,Q!#;j2:RQ9!#:^$!$S]F!'Z:~!'Z:J!#]O${!#:rG8{Q3HQ3?!#{F+!'ZaP:S!v&,!'Za+GQ5_!&+W%GQ5!'q7$!'ZhC:!#Zj+\!'_z$:U!s3&Mfip+01U!#9x`!#9o$g01n7S:V!+|yL!#9S%Y!#9S6J!#9S%U!#9S-U!#X+%:W!#9P=Fp!#9U$!#X/'!t33!+w/\Q9sf0O2S:X!$<w&!sJ$!+w3F9y!#jR$!wl-!%S/$!+ki4!}X$!'xi/9NO1S:Y!|G$!&C<'f!+U]8p!#I9$!'x[&!s\'!s=$!$T;2!#X6$S:Z!s/%!z9$!+g8'!s-&!+}l+::Q!xL0!xC@X!xC7I!xC&T!xC/T!xC'[!xC>Ep!#]N$!xC1!t3/!se<!+qcCQ:W!$|S$TQ9!+PL0:\!wc+!$Cl$Q:[O!+;S-S:]!xjGtO1S:^O3S:_!xpL!+8K5Q7l!#<P3`O1S:a!y0L!+8R,!s\'!s=$!y05S:b!#^E%!y0<!|w$!y&$!xy@W!xy7!%D$&S!xy/S!xy'c!xy>Dp+01@f{!xy1!t3/!seA!x|D[!x|'7l!x|1d!x|4c!x|2e!x|4!#c{&!+AW5:YO3S:f!y$6!t1,!u$$O!+lW9!x?,!y=$9e!x?%S:g!xxF!+A5,!s_'!s=$!xx3S:h!xv,!xx3f}!xm-!xd1V!xd7!#af&R!xd/R!#JQ$iO4S:j!x$>Cf~fz!#JQ'k!t66!seD!xgAc!~e+c!xg1l!xg4jO2S:m!xj0n!xj<Ef!sG$o!xm2aO3!xjDCO2S:p!xm$S:q!xp,~!x73!xp$:F!~gLS!~g-F!xm,S!#8q8!xj/fyQ24Q8YQ5GQ!#N%$rQ8Y!xm,:kQ:k!w#%!vW%!v85!v%2f2O3S:s!v'5!uhDf!z_$t!uj0z!ujF!s^%u!ulME!%x3&0Q:;Q:;!yW9j!#3@'g!yW1v!yW4:O2S:w!yW0x!yW<D!yW%y!yW19gO3S:z!vU1S:{!y]6B!#3I%S:|!vp,}!v83!yZ%rO3S:}!vq%S:~!sS&y!vt<R!y`-rO3S;0!vu'R!#3R3;1O2S;2O2S;3O2S;4O2S;5O!$7%$0Q:;O2Q4LQ:vQ;5f7!s1$xQ;4!%;q&!#Vx'O2!wB+f!+m\-!wr$BS;6fmQ:wg01nQS;7!#WV5:9O4O6!t/${Q;!%9_$\!t5'!w'0fO3S;!'\^/!sF%2!sF%!#j&%mO1S;9O1S;:!~4%!&-B-AQ;8!sy$!#Wl+9fO1S;;O2S;<O2!uE-!t+1;9O3S;=!%53'B!%53+S!sY,;=!t2$=!s_$!z7$2!sV0!'cO0!sT'g01ocS;>!%Ie$5w!#Bm+f!{`%!%JS-!#Y~';<!tK$O!#YI09h!#YA$SO3S;?!#YAJ;<!#YA49jO1S;@!#Y9m;;Q;@!#q?RfQ9jQ9k!#X[&S!w8%!#X['SO2!#Ua$Q;?!#XX+:aQ;:O!#X01`!#X0%o!#X0/;A!#X0CaQ8hQ:`!#X0L`Q:`!#X0&`O2O<Q;:!#of&!z^$B!#X8C;9Q;!#\%J9mQ9!$?^&9!$?^$;CO<O<f9O4Q;A!#Wv&q!$:J2!$Y/+9rQ9!$YS-9q!#Xs/r!$;{;!+YU2S;DO2S;EQ!#Y=+y!tE3y!t#,zQ9y!tE/y!tE0zQ!$\m=X!tC,!tR4FO2S;G!vu$;Q!#lO/!#YG,0!#YG4:1Q:!+N'+!#Y6-0!sJ/!#Y60!#mw2Z!#Zr1;!+@y-S;IQ!#mw16XQ6Y!#4|'<O!+X4/p!%<@$!uV2JO1S;KO3!%Pb/!#V+Y!#3U&8!#5u%;>!$}e%!#47'S!&=,$!#47&eQ!#i6$S!&w//!sf+1_f1!}P'!sT$;<f7O6Q:zg0214S;L!#7{1O6Q:yfk!$IZ%6i2g2Hb!{J$g!#5J%4LQ:|Q;2fe!s1$~Q;!%Nr'!#;~6>O3S;MO2O1S;!{{$!tp$f0!#C08GO3S;O!sT%P!#6e%3!#9#,MQ1eQ:!%Ch%!#8j'!sp69ZO3S;QO2S;RO1S;S!sL-!uQ$!#;],T!#95+Q!s|,!sY0!tK$QQ1!$KY%!sf/!#9B6!sa62kQ;>f0O1!$1;02!#Iq+O3S;UQ!$1;'R!$1;2R!z,%VO2S;WO2S;X!#Bj%!tY'!wN+H!u<@!#;Q%!u712Q;MQ;T!#4g%;NO!w6+HO2g022JS;YQ;MO1O6!u8$HQ2kQ70!t~,Q!t~3!#nl$;ZO2O2S;[!sm%kS;\Q;[!%-3,;N!yO0!tC$!vK$Q42O1Q;[!u\,!{S'Q!%KO$!sg>1e!tP+!sa+@f5O6Q:}Q;L!z[-O6f}faO6!vZ'!#CUE!{9$]!#CU9S;^!{L0!#K/EG!#K/;S;_!wl&2!{k-]Q1i!{k5!t7E!{z%`!t:<a!sk=f0!#J3;!|T'b!|T9!s{>!uC$`Q1i!|c,!t0>!|v7!t'E!},0!|m%!$::/!|c$Q!|c%!+=<%!tVA!|s8!tVD!}&'!uVC2Q;]Q;b!}='^O!x`+HO2Q;YQ;]!}87!uI0!&8a$!}-'dO2Q;\Q;d!}%/^!{N?!t>$!}8/d!v4/!#L+3!}K:!t1E1ip!}Z/!t';!}m%;0!}m$i!}m-yf`O6!&jv$!&j|%!#aH'8!,Tw4S;ef6!sV,Q!#T[$!#TS%!|P%!tl$P!#|Z%!#6l%f!|M$l!#R{&;g!wu&E!}F,!sG'!tf$Q1l!}Q4;f!#Kp6!|3/f!sn0!}^%hQ1l!|#&!sb'!#yY$!#ve$:JQ!#uy':LQ!#u&':PQ!#sI9!$N#81!$vJ=iO3Q5M!$u/3!$u%<!$/k+;i!%8D9!&p4&6O2S;j!$WYR!&:L,!%5K\!$S'+!$T6u!%Rm/6!+f7+O2S;k!tF'!&l+M!&|1'<O3S;l!$oY+8v!s:$!$TY/!$TWXi2h4__x!%0&$h!s+$!$Te/S;m!yU?1!$Sb&!'@1/f1f3!#[U$90!$Sx$!{Q$7VQ1A!%|A$O3!$SaW!%g@$!$Sg/S;nf0Q:U!%{;&!#IW%p!#wt%!|h,!#I?-!+qS2S;oO1S;p!}z$!sG$!sh%Zfgfjp+01UO<!#IWe!#4~%!#3;+rO3Q;L!#3I,O6Q!#4Z%:!$R;%!$3H7!$R;&!$P_':;Q:<O4S;!+G3/;qO3O7ei2i2L!$4t$ii2j4Cint!xL$j!%_a&!$Mb'!$S_&!&?c0!$L+-Q9VQ9XQ!$Fs%lQ9iQ9nQ9pQ!$A3$9uQ9wQ!$?,$9|Q9~Q!$<wM!$<+CQ!$<#:W!~ZD3HQ!$;J'S;r!~_E;r!sH,W!$:x^E!$Q5$2O2O!%U;%3O2Q3Y!$:~H!&'@1]!$:~f!zM%!s+$!$:u1Q!$:p+3OO3S;seQ;sg023!'nR+!%SP$!+npI!yX-!&]z$QfW!#US$71Q7<!#U^+!$y}$H!#By/!&FW'RO!&\$:;UQ!&]m@!sp6!&S'$!tA3S!sO1S!tA2S;tf0Q1@Q;t!&U`>S!#O2$u!td,!$<^4!#dD$vO2S;!v1$T!#aq2o!#aq$TO3S;x!#aqKwQ!#aq3;BO1S;y!#aqnvQ;y!#aqQ!#_%$;C!#aq&T!s'$!#aq+TO2!$OI%;zQ;x!#at,Y!#gs&qO1S;{O1S;|!vK+:M!tk$r!#a|0}!#a|CYQ8hQ9N!$RdLNQ9!$zx&9N!#a|$|!#a|&!tg$~!#a|D{Q;~!t>KqQ9q!t>'q!%@@&f:O4S<0Q;}!#`]%;DO2S<1!#``/;D!#<[';EQ;D!#_$,;D!#``-;E!$:q+<!#b&3!,6+32S<3Q!#b#';FO2S<4!tH1!$xQ+;GQ;!$xF-;!$xF/;!$xF+S<5!#b,5Y!#b,;O2S<6!v{$;Q!#`Z0<7!t[,!s@0!tC'IQ;H!#b,6;!tg-I!$<=2<8!#b02[!#b00!tQ0!$xU5!xV&!$<gU!$seP5Q3WO7S<:!&dR0<:!%haY!&dR%Q4EO!-:Y%@Q79Q4F!$;_,!%h_4!#5l=_O1O3S<;!#5l%!#7J2_O1f;!&d</!#:q[!&d`@!#825!#8[%!#4$$!|n%<1Q<2Q!{X%<4Q<5Q!z5%<7Q<8Q<!$~-A!#N+M!%`@+gQ5K!%D55!$WIC;jf6!#N8,<<!%_b/!#N>26!%DVP!$CXW!$Vw$E!$}1-!#BHN!tXP6PQ:5!$}Cr!uU@!&f_$!$XM'!#O3$!$|]0!tRg5mQ!&Lm$!&M58=O6S<=!tC\8z!t#;>O6!s|/!sK9?O6!$~[&!$~_a!#P~5!s+$!&NU/i2k4__p!'/l$ki2l4__p8!s4$l!}1N1@Q6s!-M8&1!&h%%f9Q14f7!'O@&@Q1@Q7N!'>+&!#5_&GQ2_f8O2f>O2f!,A6&GQ1Af7!#PQ,<>!sJ$AO2S<?fC!#R>7!#RPg!s+$!&Nq/!s+$k!s+$l!#E{$!#FW-_!#5K0_!#Gr2!$L6$_!$L6$<@!&j&/2o!s_16yO2!#K^%!#So,_Q1M!#7z7f?fgfh!#SI$XOD!#8/n!&P1?<!#:$3!&Gi/Q70O3Q!$`0$Vp!#Sk0Q7g!$;MN!$<w+C!#qr-!$}50!sA-O!$}5/S<AO4S<B!#dO$f~!$};8!#r~$<CQ;WO2S<D!s`%!,Is9zQ2kQ<CQ!#iH%1fz!#lY1<F!$>/&<GQ;f!#Tx_:SQ!$Ri,]!yY&H!s3&M!xg%V!#QcfQ!$RdUZp!$Af5K!vs&V!$Af-V!$GL%<I!xUDG!sY,!xU3!sA-!xU3JO4S<K!#i~+C!xX9!s`$S<LQ!#vX'V!#vX2!'af$<M!#k^&!xt9!y`$!sn%!#m6/!sd&NQ!sg,f!'ve1!$I{0!vb-!$U;^x!$=S-!sG$!$U8F;FO!$U8NX!$#3,^O!$C=JW!#w4,^!#w4+W!$C=D!$U,<j!$U,M!$ZJ-!$Y|;!$m9/!$ZW&!z>3!sA-!z>3OO4S<P!uk,B!z>9!s`$S<Q!z>,U!z>3!'hh$<R!z>A}!z>$Q!z>4!sd$Q<RO2S<SO2S<T!zA$}!zA?!v?H!$W9D<If0O3Q!$\W1!sG%!$Do$WO!,k\/!$Zb@Q<!$TVE!$YDG!%96/!$>o&!xJ3!sA-!xJ3UO4S<V!xJ,A!xJ9!s`$S<W!xJ,T!xJ3T!xJ%X!xJA|!xJ$W!xJ4!sd$Q<XO2S<YO2S<Z!xJ$|!xJ?!v?I<V!xK4!$\6$!$[r5!xZ%Kf!x0$!$[b6!x`-<VO!$U^%!$Z8<Q<E!$T?;!$XpG!xM,D!$7,+!xM3!sA-!xM1O4S<[!xJ,@!xJ9!#bT$<\!xJ,S!xJ3S!xJ%]O2S<^O2S<_!yT%`!xS9{!xS$\!xS4!#SH$<]O2O2S<a!xP$!&O82<b!#?H'c!vHP<[Q<`!xW3d!s+$!$[M8Q<Pf!up$dQ!$[<AQ<[!xZ&S<e!sB,<`Q:gO3Q!$Z06Q<F!#~h&GQ!$T=-<cQ<c!tlA<dQ!$T+6!tI2!xE+UQ!$Sx0Q<b!#:N;TQ!$Sl+T!#:CC!$Sl,<GQ<GO!$VD?!vs&V!vs%f!#=#0;:O3S<g!uL1S<h!w04BO2S<i!w3&j!uh-EQ;PO3S<k!s7'FQ;_O3S<lO2S<mO2S<nO2S<oO2S<p!$Qz'<G!$Qz%lQ<pf8!s1$nQ<o!$&e&!#By'O2Q;6fnQ:mQ!$QY'!$^^-:i!$QY&<hQ<n!uq&!$7c-!'Wk%!#5u&f1O2Q6b!#7&6O2Q<UQ:!+qU1S<q!ss$!#?Z&!$Q0/|O3S<r!$1j11Z!sW+!tR6U!$PI$S<s!'S`,!#={'2S<!&[#$!sR+!'Y:&<O!#>U,f2O3S<u!tx1Q!tX,g024_!yq%!#^E]!,#['<@p!#Oz%flp+01X!#IvfO!'=H$!#38%!wN,2!$0Z0!w3,{O3S<v!s8$Q!#q0+{!vT%wO!$Uw0!w>4VO1f3O2S<x!w>3V!tC$!w;+VO1Q1!#>g%Q<J!#J',f3!'_J3<y!$2'6U!tW,<y!u?,3O!#G,'D!#8,$z!s=$!$W47!&s[-!sk%<zQ!$W/&<xO!$Vy05z!yu1!+6I-!s=,3Q<sO2Q<xQ!+6k0p!&}l%4!#te+!v^&!']Y/!sN$Y!vL1Y!vL+S<{!'`y$!#;L-J!s\-!#@s1|!sL-f6O3S<!#Db1!vW,6O!$N73!,{B2S<~O1S=0O3S=1Q;>f1!v>%!'^;+!tV$XO1f5O3S=2!&jO&!u<,!#64-!yU'!'^>/!sQ$[!uv1[!uv,=3!uv5L!s\-3S=4!uy0=5!sO-f!'$?5A!#MV3!uv+!&9u3=6O1S=7O3!y;$O!y4'1!$Ni+1!#\3'!x7-14!x74!&~i&!un1Z!t4%8!uq,Z!sX&S=9O2S=:Q3OQ6qQ=8Q=9!'`=+=8!'`=-=9!s4%6uQ!'^6'!vf+!#|F4=7O1S=;O2S=<!sL%!%9\6=6O2S==!#|Q$[O3S=>!#|QJ=!$_D58hQ!vk%?O1S=!$_Ln=;Q=!$_LR=7Q=?!#y^I=6Q=6!#y^%=6!%9_-!#uB$!#}7+[O2O<f?O4S=AQ=>!%9_6q!yx4BO1S=CQ5GQ;pO1S=DO!$`U0=BO!v5$!s4%;oO2S=!,1e,O3S=F!#}bB=C!wF$B!#}bK=BQ=!&tP&=BO2O<Q=D!#}b%;oO1S=G!#}bDpQ=G!t>J;oQ;o!$H`&oO2O<S=HO<O<fAO4S=IQ=F!%QH2!-&\2S=JO2S=K!#|]/=JO2!vl1!sK$LQ=J!#{,,=J!#|h-=L!#|h+=M!w>'!s^$!tn$!%Q--7}!tT4OO2S=P!tT1O!tT3!sK$QQ=!%9r-=O!tT0Q!tT-R!#~>5`!tC,!#~>4=S!wW$;Q!&p60=T!tf,!s@0!tl'6Q85!#~>685!sJ/!#~>1=U!#~>2b!#~><=VQ!#~>7!'dWT7!#q8+!'c+K!t:%78Q!'b`6f0Q!#bz'fO!&tu/=W!s>,fOO3!#C/e!sj%Z!$>A+!#;@,Q!#3F$!{^%=KQ=MQ!z:%=PQ=RQ!xL%=TQ=UQ!vnm!$%l:6!$>2D=!+Dl&Z!&Vf'S=XO7S=Y!wj+=X!wjP1@f1Q1[O2S=Z!+m^%ZO2S=[!w~;!#;;'f!wx%\!wx-<!wxo!'AG2=:!'AG@!#@K1M!tf&\!#@K$!%J]-1Q=]!#@<9!s[-!#I-$pO3S=^!#?}+S=!$]]&!$Y4'!s^-!$0_%NQ=7O3S=`!sF$!tu$4VQ4xO1Q!se+Bg0267!zM/!s\%!#@x+=`O2Q1GQ=`Q=;O2!#Jz-=!'%C-=a!t5+f!u@4]O!#B^+=JO1S=!,?K/!#I-'!#9z%a!#D4$=aO1Q8EQ=aQ9!$@[,=^O2S=c!tc$^Q8e!#<9%dO2S=e!#4|$!sD+=E!#4c$fg027SQ=cQ=e!sD,!#:;,=GO1S=gO2g028<!sO$cQ3Np-0Q=cO2Q1P!s1%Q=cO3e!&8n/G!#?`/!$E~&99Q6s!&8_0!t_$^!u['^O2Q=dQ=g!$>7RpQ=GQ!#;w$O6f0O4Q=f!#D#6bO1S=hO2S=i!wJ%!#D#0=L!#Ct$]O3S=j!#CtKi!#Ct8!xC$kO1S=l!#CtnhQ=l!#CtRbQ=k!#A0JJQ=J!wW'J!#Ct-]!s'$!#Ct+]O2!#@-$Q=j!#Cq6w!#>Y3mO1S=nQ5GQ;KO1S=o!#Cq2mO2S=p!|W$N!#Ci0q!#CiCn!w;$m!#CiLmQ=!$|3&=m!#Ci$o!#Ci&!x&$r!#CiDKQ=r!#CiJJQ;!vw';!vw'<fCO4Q=q!#Cc2!-CF2S=s!$|C1!s7$!v[0sO2S=tQ=s!#B2-s!#B2/tQ!$}m:!-Cr3!yn%!%my3a!#BT;S=u!tq3u!tq3uO2S=vQ=u!tq/u!tq0vQ!$~A=b!#Cz=Q!%X{4c!$}/1=w!#Cy-!ty+!s=1!#8e%J!s=1S=xQ=w!#DI6=w!u3,x!#DI1!#DF2d!#DF;!vC$IQ8KQ8LQ!&wN9!$>0M!&w]+GQ8QO1S=y!uj%!$eT1!sM$=yO2O3!$>j+7=!+X?-!$>cF!$>7+!s6%<<!$>m-!%o-3!sa9!&>[%!t+56L!st/!s2;!&?4u!&YkA!'78$!&>|2<!&>|&=z!%oq,!$>BU=z!&>|06P!%pdc!u$%!';m/<O2S={!'gr-!$>+Y!&v0FHQ={O!%r~J!'q{-!$Dgl7I!$B80!'f}0!vrWvQ3=!%ae+!u&w!%bp$!$mi+!$Br0!swV!+5/%!&`^IGQ3=Q!&zr5!$Bv~!$Bv+!#5UH=!+Z8-5!#9'%!+ZY$!#8O-!&]]-=!&]]%7!#94$!s`$6Q1B!#Ia,f2O2S=}!++p$!&C9%@Q1@Q8~!$CC/G!'j~%!-0l$4f7!&Ao$<?!#Hq+<!/%6%<>!&|1D0!$CEx!$</'j!&C^%]!&]h&!ur$7Q1HO!&Ck6j!#<d=f7f9!$C&/j!$os&!#LW&jO!#h75j!$|&3O3f8f;f=fufvfw!#=T$C!#Qk4i2m!&}i$8!s6$mi2n!s6%!z:%n!s+$!$hkRYO2!'?m%ZQ=4fs!#Oc,!#W/`!#W2[!#V6,!#7+TJ!~|E75Q!#WF$~!}yJ!+@/3=ZQ!'+}$!|_&=}!+tz$!#l\$!z}:!+@3+=WQ!#WH0fO!#xMh!'>g17bQ=5Q=4!#VU4=`!#o:-eQ=3!'fw'Z!uc$gf6f0f5!+Xf%!'g#'=2O!#V`&=!#r>$!|L$!#pg,7!{V5Z!#GS2>0O1S>1!#pg$4!#vu-B!#Qo6!sT$2O2S>3p+01Y!#np7<~!wA$!sF%S>4!#QwJ>3!#Qw7<~O1S>5O1S>6!#Qwm>2Q>6!#QwR0Q>5!#M~I<~Q<!'Za&!v0$!#Qw'Y!s'$!#Qw+YO2O<f=O4S>7Q>4!&AQ;Z!#Lb<>8O1S>9Q5GQ>1O1S>!%PS2>8O!#n|,>!&Up/O3S>;!#R6B>9Q8hQ>8!#R6K>8Q>8!uv&>8O2O<Q>!%P[&!z4%<!#R6C>1Q><!t>K0Q>!'NW&>0!#R6'?O4S>=Q>;!#PS%=6O2S>>!#P/0!'9A'Q==Q=6!#=3-6!#O|/=!#l{+>?Q=!%P<,!#Vk%u!w`4@O2S>A!t>0>@O!#QG0!sK%BQ>@!tI->@!tI/>B!tI-CQ=pQ!#Pv4_!#Pv1>D!#PH->E!tS,!s@0!t0&4J!s=1S>FQ>D!#Py6>!$q,+>F!#nD2>GQ83Q1!%P9>A!#4G4d!#<w5!%P3g<}fqf6Q!|h%!xw%>>Q!x'+>AQ!vl+>EQ!u38!#<$X~!#k8+~!#:yB!{=$\!#:g$Q=[!$n50f0fAf@O2!v'e!#:43!%S6$<{O2Q<|Q!$,y6=1!#8g-ei2o2N!%RB$o!'Q{11!'Q{3!'Wj$Q!t@3!$8&$!$7p1!$3[,OQ!$7b2S>HQ1AQ<v!%U:%3OQ<s!$2B&!%B2&UO1f4!uV+!sX+1_f!$3|$!t,$3eQ<wf9O6Q<rQ!%U#$2O!$6?'!'~M'!$<Q'EO2fh!s{+<qQ<g!sj$fQ8W!$;l4f1Q<U!'Ap'!%U[,<jQ<m!#=C%:!z&$!sw$f!/NX$!#<]$ffQ<i!$=^+!$_E-<A!$=^'kQ<l!%F|&!%f>,!$FC$0Q!$Fd$!$BG-!$Uy'9g!}W$1S>I!tA&!%V''dQ1AQ;RQ!$_Q%>J!tp/!sU+!%h[-QQ1eQ9\!#3D$!tS0!tG6fO3S>KO2S>L!to&S>M!tr-!%Vb0!$8w+R!t%,!sV0Q1AQ>K!%V_>!#r^-!sa7!%LX0uQ<^O2S>N!z@%O!%Uz2;U!uZ3>LQ2kf0!s^$!w74!t0,Q3OO1Q!s~4B!%8\h!s%%!&N[8!%E%,6L!%De:!%B&D;lQ!+MC$8v!%B$&8Q;kO3O3S>O!+MC%!%BT'!'2|&!+Mv%FQ>O!'=0%!#U5&!#TPVS>P!uj3!wQ&A!{Z$f1O2Q2kf2Q7VO2S>QO2!{r%1Af!%\/$!#9J$Q>Q!wN&3!#R#@S>R!,Td2]!{O$!#v/'!$QH,2!sH-3!{Z,=bO3p+01_!$g2g!uf+;RQ;XO2S>S!$M3'!%^p'!u]'!%^%'!#Hi,>L!zD$!zb5!v:+!zb'3g028bS>T!s`$dg029@S>UQ>Up+!&2p+>UQ!0B&/>Vg029_S>Wg02:AS>XQ>X!tn&!#=m3S>YO2g02:`S>Z!vi6!$ZW$>[Q>U!#6Y+Q!$ZD$S>\O2S>]O1S>^Q>^Q1d!ti+>UQ>YQ>!#GL'Q>\!uK%S>_O1g02;?S>!#|`$!+:?$B!yh+!s5%f0Q!u`+!&;D&>VQ>WQ!uF+U!#@562Q!u>8!$b;$>a!u>,UO1Q!$b$+i2p1!$r?$pQ1dQ1!&ap&!tl,dO2S>bO6Q!u,'!ue$]Q>_f0O6!#9]%C!'i1'!'l^'dQ>S!#4C-!%e-/!#4C$!%d?-eQ<Cf0O6!#<7%RO1f!%XN+>J!sn5!%ah$R!#6{+eQ9\f6O6Q;O!%ah+9ZO3O6!#9T&S!#9T%g02;\S>c!#9f'6f~fb!%b2';!$$:+Q!$ZG70Q!$Y|%!--Z1Q!$V><1!%`c'!#;I%p!$VI6!vk$!sg/g!#9:'f|!t+%!%kP-!&:e,;9O3S>!ws$eO1S>f!sF$!t-3!uK/!$l4&!s41p+!&An/;{O3S>gO2S>h!u&%!&At1S>iQ!$gw$Q>i!v+7!t#;|!#>H&j!s|6O3i2q3HSL!zD$qf!/>1&{!vq9!0H%+!#?3->eQ!$d=$S>k!x?+f0Q>j!#?34>dQ1iQ;w!#?36>h!uX&S>l!uB-!#>p:T!sf,!sV0!sq$g!%dl/!#>p>!sa6!#>p/>aQ<SO2S>mO!#=p0!#>p&>[!u?6!#>p$!%sd$1!t0:!#>p%!s~3B!$WO_>PQ!#:q4!%%\$!$cr/!s9%<;!xL,1`Q=s!tT$+01`!#:jp>e!vi$[Q<YO2S>nO2S>o!#:@/d!#:@/nO!#:u4h!vI$!vg5!s[+!vg'3Q!#:p&!#812i!#812!/Y-6S>p!#84:!${C$>UQ!$y['S>qO2S>rO1S>sQ>sQ!#:B'W!tK$p!#:B/q!tp%S>tO1Q!#:=KX!u29W!#:=;7:Q>U!x]1!+cx$!y'0W!|+&!z:$!#:9/!#9}4rQ>t!#9}Co!#GB4d!{P0n!{P,eQ<Wf2!#9}'T!-a,/>k!sn5!%j3$T!#9}-;wf8!%[x%!#5A$:!%[x%!#7O'!#:0'>f!#4Q%Q>c!#4^'!uB%q!#5I&!t-%3!#`9+U!$h5%q!'~|%1020100fb!ur&1fzfa!%k01:Ff7!%jk4!$k%$!{0&p!%iZ$lp!$nw'>uQ!%j^6;hQ1l!#N73>u!$_N6!#MU-uQ1!%jS-fO3!%jP4!#K[^;mQ;nf0Q<H!%b65]!%b6/!$>^$!ua$]!sF%[fhfkp!|Z$!%alf!#?q%!t?+:G!%al-!#?|%!w[&!%al&!%5+7!%al3<GQ;fO4S>!-M|/>v!%al%r3Hf!tk%r!s+$ii2s5Clea!#Cl$sf!+1l11!+1l:i2t4Epos!s4$ti2u2E!s@%ui2v4HDL'!s4$vQ5r!-uz$w4Eov!#sJ$wQ5!+W?+!$j4%f{Q4lO3!|]%!s7&!~O%G!#54$wf4O6Q4S!%eE$!-gJ8!-g8-4!,HD/4`!uw$Q4Og02=7p,1!-gS$!sm%!%/r$!-gLA+!-gB'>!#D9%1!sW'!$`%,!u2$g02>NS>x!$vh%!-Nz,f|!t3;!-P/-!zV$!$rY%!+]8$H!#R-$yO2Q14Q>y!,BQ/i2x1!/Mj$x!tf%f{!tb5f0!#8h'!-h,%!sz&z!sz&z!sz0!su-2!wO,!}e$!s}'4!/;s%4b!s`5!#Ar&!-[U%@Q!0fJ'!sP56w!#gB%GO1fI!%au44!/5_%4l!%ag9!#;8-4lO!,@d<!sp-!,@7&!%c24!t[&!-Ia$>{!v<&{!tJF>{!tJ>!sp-!%c34!tB&I!tB%|O2S>}!sS$!0=e0f!,@8&!sD+!tcF|!tc/8FQ!+59+!%yE<!'&,>!$9<&!s6530!%Q@%!#Zi'!%Xcp3JQ!,'?$!,7sE7>!sH+5Z!&mlP!s+$!++8:@Q1@f2!%Y=$3O2Q6rf6!$,W?!+&h2!xd5!-%Y$>~O2S?0!xF$~!xd0!xF:~!xF+Q?0!y~-~f5fH!,sgG!%YL7>!0Dx%>|!zf'!yJC!$308!%Xf2RQ!-Cb;!%Y&/j!$AE5!$AG,!+~J[7>Q!+}O^]Q!+|zF!,0SD!$<X,<:O!'SW~!'SW@!xd$!$zX$Q!+z}&6Q!+zt%!y&'hf5!-L[&@f9Q!+zb%6VQ1@Q8TQ7ZO2!$6G]!,<kEmQ2iQ2p!+z5B!{Z$VfXfZ!,j'G!%P{CQ!#?T0>x!-~&%O2g02?b!#>s%!#=j'!/#EGO6g02A;Q4NO1g02BO!slZQ4QeO4i2y3CR!/ZQ$yi2z3CR!/]+$zi2{2C!s?%{i2|4Rle!$7P$|i2}4Rda!#El$}i2~2R!s@%~i303PSppB0130i313TI!s3%1!+NC11!+NC1xi323PSh!sS$2i333TI!s3%3!s`E42!t4&4i353ND!s3%5!s_?012Ci362P!sR%6!sRE72T!sR%7!t_E82T!vW$38i392R!yI$39i3:3Rmc!s3$:i3;3RE2!s3$;i3<2RE!s2$<i3=3RM!sY%=i3>3RHM!s3$>i3?3Hlt!tS$?i3@4Hovf!s4$@!ts$qi3A3HOL!s9$A!uHEB3L!0}9$3B!sS+1!sS;C3H!sS&C!sSED3L!0~,$3D!sSEE3H!sS&E!sSCfJ!+x&'!tTD!s+$2!sL712`!sL13!sLH4!sLH5!sL=i3F5l1_X!sU$3Fi3G2H!{J%G!14p%3i3H4l1_hi3I4l1_Xn7!uI%!x2+3113H13I12!u}&i3J3!xu'!#7W$7i3K1!s~%Ki3L2S!v{%Li3M2!y3&Mi3N3BC!tW%Ni3O1s!s1$Oo").
Qed.

Lemma L1_run : forall f s BC0 OL SL h X ovf,
  L1I s BC0 OL SL h X ovf -> (Z.of_nat f >= 573 - h) ->
  L1I s BC0 OL SL 573 (fst (gen_bitlen_loop1 f X t mc (sd_extra_base t) ML h ovf))
                      (snd (gen_bitlen_loop1 f X t mc (sd_extra_base t) ML h ovf))
  /\ gb1_ok t mc f X h ovf.
Proof.
  induction f as [|f IH]; intros s BC0 OL SL h X ovf HI Hf.
  - cbn [gen_bitlen_loop1 gb1_ok fst snd]. pose proof (l1_h _ _ _ _ _ _ _ HI). replace h with 573 in HI by lia. split; [exact HI | exact I].
  - rewrite GL1_step. cbn [gb1_ok]. unfold HEAP_SIZE. pose proof (l1_h _ _ _ _ _ _ _ HI).
    destruct (Z.ltb_spec h 573) as [Ch|Ch].
    + destruct (L1_step s BC0 OL SL h X ovf HI Ch) as [HI' HD].
      destruct (GB1 t mc X h ovf) as [X' o'] eqn:EG. cbn [fst snd] in HI'.
      destruct (IH s BC0 OL SL (h + 1) X' o' HI' ltac:(lia)) as [A B].
      split; [exact A|]. split; [exact HD | exact B].
    + replace h with 573 in HI by lia. cbn [fst snd]. split; [exact HI | exact I].
Qed.

Lemma L1_init : forall s BC OL SL,
  arr_len BC = 16 -> 0 <= OL < 2 ^ 64 -> 0 <= SL < 2 ^ 64 ->
  L1I s BC OL SL (HM + 1)
      (bt_upd s t FCf (arr_set DLf (arr_get HPf HM) (wrap16 0)) HPf 1 HM DPf (arr_fill BC 0 (MAX_BITS + 1) 0) OL SL mc) 0.
Proof.
  intros s BC OL SL LBC HOL HSL. pose proof HM_range. pose proof (hr_L _ _ _ _ _ _ _ _ _ HR) as RL. pose proof E_range. pose proof (elems_range t).
  assert (Rr : 0 <= arr_get HPf HM < tsize t) by (unfold HM; rewrite (hr_root _ _ _ _ _ _ _ _ _ HR); lia).
  constructor; [lia| |].
  - exists (arr_set DLf (arr_get HPf HM) (wrap16 0)), (arr_fill BC 0 (MAX_BITS + 1) 0), OL, SL.
    replace (Z.to_nat (HM + 1 - HM - 1)) with 0%nat by lia. cbn [zsum]. rewrite !Z.add_0_r.
    split; [reflexivity|]. split.
    { intros u. rewrite arr_get_set. unfold arr_inb. rewrite (hr_ldl _ _ _ _ _ _ _ _ _ HR). change (wrap16 0) with 0.
      pose proof (tid_nd HM ltac:(unfold tail; lia)) as [T1 P1]. unfold nd in T1, P1.
      unfold dl_at. destruct (Z.eqb_spec (arr_get HPf HM) u) as [<-|Nu].
      + rewrite T1, P1. replace (HM <? HM + 1) with true by (symmetry; apply Z.ltb_lt; lia). cbn [andb]. rewrite C_root.
        replace ((0 <=? arr_get HPf HM) && (arr_get HPf HM <? tsize t)) with true
          by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia). reflexivity.
      + cbn [andb]. destruct (tid u) eqn:Tu; cbn [andb]; [|reflexivity].
        apply tid_true in Tu. destruct Tu as [Tu Eu]. unfold tail in Tu.
        destruct (Z.ltb_spec (posof u) (HM + 1)); [|reflexivity].
        exfalso. apply Nu. rewrite <- Eu. unfold nd. f_equal. lia. }
    split; [rewrite arr_len_set; apply (hr_ldl _ _ _ _ _ _ _ _ _ HR)|].
    split. { intros b Hb. unfold MAX_BITS. rewrite arr_get_fill. unfold arr_inb. rewrite LBC.
             replace ((0 <=? b) && (b <? 0 + Z.max 0 (15 + 1)) && ((0 <=? b) && (b <? 16))) with true; [reflexivity|].
             symmetry. rewrite !Bool.andb_true_iff, !Z.leb_le, !Z.ltb_lt. lia. }
    split; [unfold MAX_BITS; rewrite arr_len_fill; exact LBC|].
    split; [symmetry; apply wrap64_id; exact HOL|].
    destruct (stree_has t); [symmetry; apply wrap64_id; exact HSL | reflexivity].
  - replace (Z.to_nat (HM + 1 - HM - 1)) with 0%nat by lia. reflexivity.
Qed.

Definition cc (p h : Z) : Z := zsum (fun i => zind (par i =? p)) (HM + 1) (Z.to_nat (h - HM - 1)).
Definition pw (x : Z) : Z := 2 ^ (ML - Z.min x ML).
Definition psi_term (h p : Z) : Z := if leafb p then 2 ^ (ML - C p) else (2 - cc p h) * pw (C p + 1).
Definition Psi (h : Z) : Z := zsum (psi_term h) HM (Z.to_nat (h - HM)).

Definition NI (h : Z) : Z := zsum (fun i => zind (negb (leafb i) && (C i =? ML))) (HM + 1) (Z.to_nat (h - HM - 1)).

Lemma root_internal : leafb HM = false.
Proof.
  unfold leafb, nd, HM. rewrite (hr_root _ _ _ _ _ _ _ _ _ HR). apply Z.ltb_ge. pose proof (hr_L _ _ _ _ _ _ _ _ _ HR). lia.
Qed.

Lemma cc_none : forall p h, HM <= h <= p + 1 -> h <= 573 -> cc p h = 0.
Proof.
  intros p h Hh H573. unfold cc. apply zsum_0. intros i Hi.
  destruct (Z.eqb_spec (par i) p) as [Ep|Np]; [|reflexivity]. exfalso.
  pose proof HM_range. destruct (par_spec i ltac:(lia)) as (_ & B & _). lia.
Qed.

Lemma Psi_init : Psi (HM + 1) = 2 ^ ML.
Proof.
  unfold Psi. replace (Z.to_nat (HM + 1 - HM)) with 1%nat by lia. cbn [zsum]. rewrite Z.add_0_r.
  unfold psi_term. rewrite root_internal. pose proof HM_range. rewrite cc_none by lia. rewrite C_root. unfold pw.
  pose proof ML_range. replace (Z.min (0 + 1) ML) with 1 by lia.
  replace (2 ^ ML) with (2 ^ (ML - 1 + 1)) by (f_equal; lia). rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2. lia.
Qed.

Lemma Psi_step : forall h, HM + 1 <= h < 573 ->
  Psi (h + 1) = Psi h + zind (negb (leafb h) && (C h =? ML)).
Proof.
  intros h Hh. pose proof HM_range as RHM. pose proof ML_range as RML.
  destruct (par_spec h ltac:(lia)) as (Tp & Pp & NDp & Ip).
  pose proof (C_step h ltac:(lia)) as Ch. pose proof (C_range (par h) Tp) as CRp.
  unfold Psi. replace (Z.to_nat (h + 1 - HM)) with (S (Z.to_nat (h - HM))) by lia. rewrite zsum_snoc.
  replace (HM + Z.of_nat (Z.to_nat (h - HM))) with h by lia.

  assert (D : zsum (psi_term (h + 1)) HM (Z.to_nat (h - HM))
              = zsum (psi_term h) HM (Z.to_nat (h - HM)) + zsum (fun p => - (zind (par h =? p) * pw (C p + 1))) HM (Z.to_nat (h - HM))).
  { rewrite <- zsum_add. apply zsum_ext. intros p Hp. unfold psi_term.
    destruct (leafb p) eqn:Lp.
    - destruct (Z.eqb_spec (par h) p) as [Ep|Np]; [| cbn [zind]; lia].
      exfalso. apply (children_leaf p h); [unfold tail; lia | apply Z.ltb_lt; exact Lp | lia | exact Ep].
    - unfold cc. replace (Z.to_nat (h + 1 - HM - 1)) with (S (Z.to_nat (h - HM - 1))) by lia. rewrite zsum_snoc.
      replace (HM + 1 + Z.of_nat (Z.to_nat (h - HM - 1))) with h by lia. lia. }
  rewrite D. rewrite (zsum_single (fun p => - (zind (par h =? p) * pw (C p + 1))) HM (Z.to_nat (h - HM)) (par h)); [| unfold tail in Tp; lia |].
  2: { intros p Hp Np. replace (par h =? p) with false by (symmetry; apply Z.eqb_neq; congruence). reflexivity. }
  rewrite Z.eqb_refl. change (zind true) with 1. rewrite Z.mul_1_l.
  assert (Epw : pw (C (par h) + 1) = 2 ^ (ML - C h)) by (unfold pw; rewrite Ch; reflexivity).
  rewrite Epw.

  unfold psi_term at 2. rewrite (cc_none h (h + 1)) by lia.
  destruct (leafb h); cbn [negb andb].
  - change (zind false) with 0. lia.
  - unfold pw. destruct (Z.eqb_spec (C h) ML) as [E1|N1].
    + rewrite E1. replace (Z.min (ML + 1) ML) with ML by lia. rewrite Z.sub_diag. change (2 ^ 0) with 1. change (zind true) with 1. lia.
    + pose proof (C_range h ltac:(unfold tail; lia)). replace (Z.min (C h + 1) ML) with (C h + 1) by lia. change (zind false) with 0.
      replace (2 ^ (ML - C h)) with (2 ^ (ML - (C h + 1) + 1)) by (f_equal; lia). rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2. lia.
Qed.

Lemma Psi_run : forall k, (Z.of_nat k <= 572 - HM) ->
  Psi (HM + 1 + Z.of_nat k) = 2 ^ ML + zsum (fun i => zind (negb (leafb i) && (C i =? ML))) (HM + 1) k.
Proof.
  induction k as [|k IH]; intros Hk.
  - cbn [zsum]. rewrite !Z.add_0_r. apply Psi_init.
  - rewrite zsum_snoc. replace (HM + 1 + Z.of_nat (S k)) with (HM + 1 + Z.of_nat k + 1) by lia.
    rewrite Psi_step by lia. rewrite IH by lia. lia.
Qed.

Lemma cc_final : forall p, tail p -> cc p 573 = if leafb p then 0 else 2.
Proof.
  intros p Hp. unfold cc. pose proof HM_range.
  destruct (leafb p) eqn:Lp.
  - apply zsum_0. intros i Hi. destruct (Z.eqb_spec (par i) p) as [Ep|]; [|reflexivity].
    exfalso. apply (children_leaf p i Hp); [apply Z.ltb_lt; exact Lp | lia | exact Ep].
  - assert (Ip : E <= nd p) by (apply Z.ltb_ge in Lp; lia).
    destruct (children_pos p Hp Ip) as (A & B & Cq).
    rewrite (zsum_two _ (HM + 1) (Z.to_nat (573 - HM - 1)) (572 - 2 * (nd p - E)) (571 - 2 * (nd p - E))); try lia.
    + rewrite (proj2 (Z.eqb_eq (par (572 - 2 * (nd p - E))) p)). 2: { apply (proj2 (children_internal p (572 - 2 * (nd p - E)) Hp Ip ltac:(lia))). left; reflexivity. }
      rewrite (proj2 (Z.eqb_eq (par (571 - 2 * (nd p - E))) p)). 2: { apply (proj2 (children_internal p (571 - 2 * (nd p - E)) Hp Ip ltac:(lia))). right; reflexivity. }
      reflexivity.
    + intros i Hi N1 N2. destruct (Z.eqb_spec (par i) p) as [Ep|]; [|reflexivity].
      exfalso. destruct (proj1 (children_internal p i Hp Ip ltac:(lia)) Ep); lia.
Qed.

Lemma Psi_final : Psi 573 = zsum (fun p => zind (leafb p) * 2 ^ (ML - C p)) HM (Z.to_nat (573 - HM)).
Proof.
  unfold Psi. apply zsum_ext. intros p Hp. pose proof HM_range. unfold psi_term. rewrite cc_final by (unfold tail; lia).
  destruct (leafb p); cbn [zind]; lia.
Qed.

Definition cntL (b : Z) : Z := zsum (w_cnt b) (HM + 1) (Z.to_nat (572 - HM)).
Definition KR (BCv : Z -> Z) : Z := zsum (fun b => BCv b * 2 ^ (ML - b)) 0 16.

Lemma kraft_identity : KR cntL = 2 ^ ML + NI 573.
Proof.
  pose proof HM_range. pose proof ML_range.
  unfold KR, cntL, NI.
  transitivity (zsum (fun p => zind (leafb p) * 2 ^ (ML - C p)) (HM + 1) (Z.to_nat (572 - HM))).
  - rewrite (zsum_ext _ (fun b => zsum (fun p => w_cnt b p * 2 ^ (ML - b)) (HM + 1) (Z.to_nat (572 - HM)))).
    2: { intros b Hb. rewrite (Z.mul_comm (zsum (w_cnt b) _ _)). rewrite <- zsum_scale. apply zsum_ext. intros; lia. }
    rewrite (zsum_swap (fun b p => w_cnt b p * 2 ^ (ML - b))).
    apply zsum_ext. intros p Hp. unfold w_cnt.
    destruct (leafb p) eqn:Lp; cbn [andb].
    + pose proof (C_range p ltac:(unfold tail; lia)). pose proof (C_pos p ltac:(lia)).
      rewrite (zsum_single _ 0 16 (C p)); [| lia |].
      * rewrite Z.eqb_refl. cbn [zind]. lia.
      * intros b Hb Nb. replace (C p =? b) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
    + cbn [zind]. rewrite Z.mul_0_l. apply zsum_0. intros; reflexivity.
  - replace (Z.to_nat (573 - HM - 1)) with (Z.to_nat (572 - HM)) by lia.
    pose proof (Psi_run (Z.to_nat (572 - HM)) ltac:(lia)) as R. replace (HM + 1 + Z.of_nat (Z.to_nat (572 - HM))) with 573 in R by lia.
    rewrite Psi_final in R.
    replace (Z.to_nat (573 - HM)) with (S (Z.to_nat (572 - HM))) in R by lia.
    rewrite zsum_shift in R. rewrite root_internal in R. cbn [zind] in R. lia.
Qed.

Lemma ovf_identity : zsum w_ovf (HM + 1) (Z.to_nat (572 - HM)) = 2 * NI 573.
Proof.
  pose proof HM_range. unfold NI. replace (Z.to_nat (573 - HM - 1)) with (Z.to_nat (572 - HM)) by lia.
  transitivity (zsum (fun i => zsum (fun p => zind (par i =? p) * zind (negb (leafb p) && (C p =? ML))) HM (Z.to_nat (573 - HM))) (HM + 1) (Z.to_nat (572 - HM))).
  - apply zsum_ext. intros i Hi. destruct (par_spec i ltac:(lia)) as (Tp & Pp & NDp & Ip).
    rewrite (zsum_single _ HM (Z.to_nat (573 - HM)) (par i)); [| unfold tail in Tp; lia |].
    + rewrite Z.eqb_refl. unfold w_ovf. replace (leafb (par i)) with false by (symmetry; apply Z.ltb_ge; lia). cbn [negb andb zind]. lia.
    + intros p Hp Np. replace (par i =? p) with false by (symmetry; apply Z.eqb_neq; congruence). reflexivity.
  - transitivity (zsum (fun p => zsum (fun i => zind (par i =? p) * zind (negb (leafb p) && (C p =? ML))) (HM + 1) (Z.to_nat (572 - HM))) HM (Z.to_nat (573 - HM))).
    { symmetry. exact (zsum_swap (fun p i => zind (par i =? p) * zind (negb (leafb p) && (C p =? ML))) (HM + 1) (Z.to_nat (572 - HM)) HM (Z.to_nat (573 - HM))). }

    replace (Z.to_nat (573 - HM)) with (S (Z.to_nat (572 - HM))) by lia. rewrite zsum_shift.
    rewrite C_root. pose proof ML_range. replace (0 =? ML) with false by (symmetry; apply Z.eqb_neq; lia). rewrite root_internal. cbn [negb andb].
    rewrite (zsum_ext (fun i => zind (par i =? HM) * zind false) (fun _ => 0)) by (intros; cbn [zind]; lia). rewrite zsum_0 by (intros; reflexivity).
    rewrite Z.add_0_l. rewrite <- zsum_scale. apply zsum_ext. intros p Hp.
    transitivity (zind (negb (leafb p) && (C p =? ML)) * cc p 573).
    + unfold cc. replace (Z.to_nat (573 - HM - 1)) with (Z.to_nat (572 - HM)) by lia. rewrite <- zsum_scale. apply zsum_ext. intros; lia.
    + rewrite cc_final by (unfold tail; lia). destruct (leafb p); cbn [negb andb zind]; lia.
Qed.

Lemma capped_leaf_surplus : 0 < NI 573 -> NI 573 + 1 <= cntL ML.
Proof.
  intros Hpos. pose proof HM_range. pose proof ML_range.
  unfold NI, cntL in *. replace (Z.to_nat (573 - HM - 1)) with (Z.to_nat (572 - HM)) in Hpos |- * by lia.

  destruct (zsum_pos_has (fun i => negb (leafb i) && (C i =? ML)) (HM + 1) (Z.to_nat (572 - HM)) Hpos) as (a & Ha & Pa & Mina).
  apply andb_prop in Pa. destruct Pa as [Ia Ca]. apply Z.eqb_eq in Ca.

  set (capped := fun i => C i =? ML).
  assert (TOT : zsum (fun i => zind (capped i)) (HM + 1) (Z.to_nat (572 - HM))
                = zsum (fun i => zind (negb (leafb i) && (C i =? ML))) (HM + 1) (Z.to_nat (572 - HM)) + zsum (w_cnt ML) (HM + 1) (Z.to_nat (572 - HM))).
  { rewrite <- zsum_add. apply zsum_ext. intros i Hi. unfold w_cnt. subst capped. destruct (leafb i), (C i =? ML); reflexivity. }
  assert (SPLIT : zsum (fun i => zind (capped i)) (HM + 1) (Z.to_nat (572 - HM))
                  = zsum (fun i => zind (capped i && capped (par i))) (HM + 1) (Z.to_nat (572 - HM))
                    + zsum (fun i => zind (capped i && negb (capped (par i)))) (HM + 1) (Z.to_nat (572 - HM))).
  { rewrite <- zsum_add. apply zsum_ext. intros i Hi. destruct (capped i), (capped (par i)); reflexivity. }
  assert (CH : zsum (fun i => zind (capped i && capped (par i))) (HM + 1) (Z.to_nat (572 - HM)) = 2 * zsum (fun i => zind (negb (leafb i) && (C i =? ML))) (HM + 1) (Z.to_nat (572 - HM))).
  { pose proof ovf_identity as OV. unfold NI in OV. replace (Z.to_nat (573 - HM - 1)) with (Z.to_nat (572 - HM)) in OV by lia.
    rewrite <- OV. apply zsum_ext. intros i Hi. unfold w_ovf. subst capped.
    destruct (par_spec i ltac:(lia)) as (Tp & _). pose proof (C_step i ltac:(lia)) as Ci.
    destruct (Z.eqb_spec (C (par i)) ML) as [E1|N1].
    - rewrite Ci, E1. replace (Z.min (ML + 1) ML =? ML) with true by (symmetry; apply Z.eqb_eq; lia). reflexivity.
    - rewrite Bool.andb_false_r. reflexivity. }
  assert (ONE : 1 <= zsum (fun i => zind (capped i && negb (capped (par i)))) (HM + 1) (Z.to_nat (572 - HM))).
  { apply (zsum_ind_ge1 _ _ _ a); [lia|]. subst capped. cbn beta. rewrite Ca, Z.eqb_refl. cbn [andb].
    destruct (par_spec a ltac:(lia)) as (Tp & Pp & _ & Ip).
    destruct (Z.eq_dec (par a) HM) as [Er|Nr]; [rewrite Er, C_root; apply Bool.negb_true_iff; apply Z.eqb_neq; lia|].
    pose proof (Mina (par a) ltac:(unfold tail in Tp; lia)) as M. apply Bool.negb_true_iff.
    replace (leafb (par a)) with false in M by (symmetry; apply Z.ltb_ge; lia). cbn [negb andb] in M. exact M. }
  lia.
Qed.

End Tail.
