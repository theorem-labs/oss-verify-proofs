(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ItDefs.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ItGen.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ItMath.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ItSort.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ItCover () := KReplay.lz_vm "#$-CI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB<3powK!t@?2!sD=8positive!sKI3!to>tC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only1Z6ItDefs4used!uu=sub!tI|2NZ!t&xMath:root_range!wBG1!tW|6GR_pos!yZ@1!w%}GR!uP}NZ_pos!t-|9MAXL_spec!{c}MAXL!#3972eq00!tF|1W!tC:x00C4!}B&5Lists4List2In!sW29Datatypes4prod00K!sFA1!~A=add!u_|;fill_writesC:!t3s7ItCover5!s+$;subtable_of!vc+9micromega;ZifyClasses7rew_iff!vs<3nat00C!sE;6lengthK!se@2!sEA!wX=6of_nat!u:B5mkrelC!y^77iff_sym!t034Znat5Nat2Z7inj_iffK!{c;1!sc>9is_nonneg!u:<>pow_po!sN'!{U84True!#=-=:pow!sf&!{D=list01I!vJ5:ZM!vU,!t#$!z2$!#>a3!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE!|k=!ur%1!sF<6option02!utF5!tWE4!uII5!x9<8B!t<&C!{&@CZ!sT$Checker_sou!xn?bool!#8b>!sF$1!t@A=!t@0C!{^<4fin!#98|8newtable!#>C|noff!t+}curr!#AZ{=!v<'_long!u;|6is!t-|Math7lay_inv!#6y?3!sD@1!{SB2!v;}len_at!#CX8or!#;#=3mul!te|3Pfx!#Jv|TM!#5qD3!uR}rev!t'u5ItGen9rev_bound!#?[A!#976!#?[:2!#8tC5Psatz06!sOK!tLO!#>#F3!#Dx76eq_ind!#;&H1!si88eq_transC5!sD'!#RY&6IntDef!#Y\$!sE?add!sE?sub!#G-8f_equal!}7<9pow_add_!#7H|;group_star!#Zc}A!#Va/!uy-3an!#Oc?div!vY85proj!#W>|3OFF!w9|:!#:L$_i!#=myMath8K0!#\L$!t0|2K0!#<^|Apos_!t/~9!t/$mono!z9<Bdiv_le_upper!#6o&!#9IB5!u$}Pfx!tT%!yJ}pow2_pos!#Gr59SatDivModCZ_div!#RV%!#R]'!#8cH5!sOK7!sOK4!wZ>3Pol!#BV-!#c`53!#9pE!#eR|8in_group!t0|5Anext!u7}!#93$o!#Ke|3lay!#`#~over?!#Kk'unique!#>e;ind_r!#_[;3fst!sC=s!#Q:}4drop!#<2<ltb!#`Z<ltb_l!y8};!#KC$!#jE|Math<!t3&!#;7|!#kS$INL!vG}Apos_decom!x9=6modulo!uY}code!#8LBmod!#8LX!#I9<!#g25!#e<+div!}O&K!#Qy:1!#gM9x!#ti}4her!z'}2hf!#5M~over>In_!#oe-!{@|code!#kV&9!uJ{>in_progression!#JS<2!tR}7fillse!#6Lu!#UQ$7rev_div!wq|7hf_spec".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma fillset : forall c l y s, 0 <= l <= c -> 0 <= y < 2 ^ c -> 0 <= s < 2 ^ l ->
  (y mod 2 ^ l = rev l s <-> rev c y / 2 ^ (c - l) = s).
Proof.
  intros c l y s Hl Hy Hs.
  assert (E0 : rev c y = rev (l + (c - l)) y) by (f_equal; lia). rewrite E0. rewrite rev_split by lia.
  pose proof (rev_bound (c - l) (y / 2 ^ l) ltac:(lia)) as B.
  rewrite Z.div_add_l by (apply Z.pow_nonzero; lia). rewrite (Z.div_small _ _ B). rewrite Z.add_0_r.
  pose proof (Z.mod_pos_bound y (2 ^ l) ltac:(apply pow2_pos; lia)) as M.
  split.
  - intros E. rewrite E. apply rev_rev; lia.
  - intros E. apply (rev_inj l); try lia; [apply rev_bound; lia|]. rewrite rev_rev by lia. exact E.
Qed.

(* [comment removed for export] *)
Lemma in_progression : forall base l e x, 0 <= l -> 0 <= e -> 0 <= base < 2 ^ l ->
  0 <= x < 2 ^ (l + e) -> x mod 2 ^ l = base ->
  exists j, 0 <= j < 2 ^ e /\ x = base + j * 2 ^ l.
Proof.
  intros base l e x Hl He Hb Hx Hm. exists (x / 2 ^ l).
  pose proof (pow2_pos l Hl). pose proof (Z.div_mod x (2 ^ l) ltac:(lia)).
  rewrite Z.pow_add_r in Hx by lia.
  split; [|lia]. split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; [lia|]. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Section Cover.
  Variable wl : list Z.
Variable ll : list Z.
Variable root : Z.
Variable ty : codetype.
Variable table : Z.
  Hypothesis HW : forall l, 0 <= W wl l.
  Hypothesis HL : length wl = 16%nat.
  Hypothesis Hroot : MINL wl <= root <= MAXL wl.
  Hypothesis HM1 : 1 <= MAXL wl.
  Hypothesis HK : TM wl (MAXL wl) <= 2 ^ MAXL wl.
  #[local] Set Default Proof Using "HW HL Hroot HM1 HK".

  Local Notation W := (W wl).
  Local Notation NZ := (NZ wl).
  Local Notation MAXL := (MAXL wl).
  Local Notation TM := (TM wl).
  Local Notation len_at := (len_at wl).
  Local Notation rank_at := (rank_at wl).
  Local Notation Apos := (Apos wl).
  Local Notation Anext := (Anext wl).
  Local Notation code := (code wl).
  Local Notation hf := (hf wl).
  Local Notation GR := (GR wl root).
  Local Notation Pfx := (Pfx wl root).
  Local Notation islong := (islong wl root).
  Local Notation newtable := (newtable wl root).
  Local Notation noff := (noff wl root).
  Local Notation curr := (curr wl root).
  Local Notation used := (used wl root).
  Local Notation drop := (drop wl root).
  Local Notation wsym := (wsym wl ll).
  Local Notation fill_writes := (fill_writes wl ll root ty table).
  Local Notation link_writes := (link_writes wl root ty table).
  Local Notation trip_writes := (trip_writes wl ll root ty table).
  Local Notation trips_writes := (trips_writes wl ll root ty table).

  Lemma In_fill_writes : forall k i v, 0 <= len_at k - drop k <= curr k ->
    In (i, v) (fill_writes k) <->
    v = here wl ll root ty k /\
    exists j, 0 <= j < 2 ^ (curr k - (len_at k - drop k)) /\
              i = table + noff k + hf k / 2 ^ drop k + j * 2 ^ (len_at k - drop k).
  Proof.
    intros k i v Hk. unfold ItDefs.fill_writes. rewrite in_map_iff. split.
    - intros [j [E Hj]]. apply in_rev, in_seq in Hj. injection E; intros <- <-. split; [reflexivity|].
      exists (Z.of_nat j). split; [|reflexivity]. pose proof (Z.pow_nonneg 2 (curr k - (len_at k - drop k))). lia.
    - intros [-> [j [Hj ->]]]. exists (Z.to_nat j). split; [rewrite Z2Nat.id by lia; reflexivity|].
      apply (proj1 (in_rev (seq _ _) _)). apply in_seq. lia.
  Qed.

  Lemma In_link_writes : forall k i v,
    In (i, v) (link_writes k) <->
    k + 1 < NZ /\ newtable (k + 1) = true /\ it_not_enough ty (used (k + 1)) = false /\
    i = table + rev root (Pfx (k + 1)) /\ v = code_pack (curr (k + 1)) root (noff (k + 1)).
  Proof.
    intros k i v. unfold ItDefs.link_writes.
    (* [comment removed for export] *)
    destruct (Z.ltb_spec (k + 1) NZ) as [LT|GE]; destruct (newtable (k + 1)); destruct (it_not_enough ty (used (k + 1)));
      cbn [andb negb]; split.
    all: first [ solve [intros [HH|[]]; injection HH; intros <- <-; repeat split; try reflexivity; lia]
               | solve [intros (H1 & H2 & H3 & -> & ->); first [discriminate H2 | discriminate H3 | lia | (left; reflexivity)]]
               | solve [intros []] ].
  Qed.

  Lemma In_trips_writes : forall n p, 0 <= n ->
    In p (trips_writes n) <-> exists k, 0 <= k < n /\ In p (trip_writes k).
  Proof.
    intros n p Hn. unfold ItDefs.trips_writes. rewrite in_flat_map. split.
    - intros [j [Hj Hp]]. apply in_seq in Hj. exists (Z.of_nat j). split; [lia|exact Hp].
    - intros [k [Hk Hp]]. exists (Z.to_nat k). split; [apply in_seq; lia|]. rewrite Z2Nat.id by lia. exact Hp.
  Qed.

  Lemma In_trip_writes : forall k p,
    In p (trip_writes k) <-> In p (fill_writes k) \/ In p (link_writes k).
  Proof. intros k p. unfold ItDefs.trip_writes. apply in_app_iff. Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma newtable_unique : forall g g', 0 <= g < NZ -> 0 <= g' < NZ ->
    newtable g = true -> newtable g' = true -> Pfx g = Pfx g' -> g = g'.
  Proof.
    intros g g' Hg Hg' N N' E.
    assert (GEN : forall a b, 0 <= a < b -> b < NZ -> newtable a = true -> newtable b = true -> Pfx a = Pfx b -> False).
    { intros a b Hab Hb Na Nb Eab.
      pose proof (newtable_long wl HW HL root Hroot HM1 a Na) as La.
      pose proof (islong_mono wl HW HL root Hroot HM1 a (b - 1) ltac:(lia) ltac:(lia) La) as Lb1.
      pose proof (Pfx_mono wl HW HL root Hroot HM1 a (b - 1) ltac:(lia) ltac:(lia)) as M1.
      pose proof (Pfx_mono wl HW HL root Hroot HM1 (b - 1) b ltac:(lia) ltac:(lia)) as M2.
      unfold ItDefs.newtable in Nb. rewrite Lb1 in Nb. apply Bool.andb_true_iff in Nb as [_ Nb]. cbn [negb orb] in Nb.
      destruct (Z.eqb_spec (Pfx b) (Pfx (b - 1))); [discriminate Nb | lia]. }
    destruct (Z.lt_total g g') as [LT|[EQ|GT]]; [exfalso; apply (GEN g g'); auto; lia | exact EQ | exfalso; apply (GEN g' g); auto; lia].
  Qed.

  (* [comment removed for export] *)
  Lemma subtable_of : forall k x, 0 <= k < NZ -> 2 ^ root <= x < used k ->
    exists g, 0 <= g <= k /\ newtable g = true /\ noff g <= x < noff g + 2 ^ curr g.
  Proof.
    intros k x Hk. remember (Z.to_nat k) as n eqn:Hn. revert k Hk Hn.
    induction n as [|n IH]; intros k Hk Hn Hx.
    - exfalso. replace k with 0 in Hx by lia. unfold ItDefs.used in Hx. rewrite (lay_0 wl HW HL root Hroot HM1) in Hx. cbn [snd] in Hx. lia.
    - destruct (newtable k) eqn:N.
      + pose proof (lay_S_new wl HW HL root Hroot HM1 (k - 1) ltac:(lia)) as LS. replace (k - 1 + 1) with k in LS by lia.
        destruct (LS N) as [En [Ec Eu]].
        pose proof (used_eq wl HW HL root Hroot HM1 (k - 1) ltac:(lia)) as UE.
        destruct (Z.lt_ge_cases x (used (k - 1))) as [LT|GE].
        * destruct (IH (k - 1) ltac:(lia) ltac:(lia) ltac:(lia)) as [g [G1 [G2 G3]]]. exists g. repeat split; try lia; assumption.
        * exists k. rewrite En. repeat split; try lia; try assumption.
      + pose proof (lay_S_same wl HW HL root Hroot HM1 (k - 1) ltac:(lia)) as LS. replace (k - 1 + 1) with k in LS by lia.
        assert (Eu : used k = used (k - 1)) by (unfold ItDefs.used; rewrite (LS N); reflexivity).
        destruct (IH (k - 1) ltac:(lia) ltac:(lia) ltac:(rewrite <- Eu; exact Hx)) as [g [G1 [G2 G3]]].
        exists g. repeat split; try lia; assumption.
  Qed.

  (* [comment removed for export] *)
  Lemma used_enough : it_not_enough ty (2 ^ root) = false ->
    (forall k, 0 <= k < NZ - 1 -> fails_at wl root ty k = false) ->
    forall k, 0 <= k < NZ -> it_not_enough ty (used k) = false.
  Proof.
    intros H0 Hnf k Hk. remember (Z.to_nat k) as n eqn:Hn. revert k Hk Hn.
    induction n as [|n IH]; intros k Hk Hn.
    - replace k with 0 by lia. unfold ItDefs.used. rewrite (lay_0 wl HW HL root Hroot HM1). cbn [snd]. exact H0.
    - destruct (newtable k) eqn:N.
      + specialize (Hnf (k - 1) ltac:(lia)). unfold ItDefs.fails_at in Hnf.
        replace (k - 1 + 1) with k in Hnf by lia. rewrite N in Hnf.
        destruct (Z.ltb_spec k NZ); [|lia]. cbn [andb] in Hnf. exact Hnf.
      + pose proof (lay_S_same wl HW HL root Hroot HM1 (k - 1) ltac:(lia)) as LS. replace (k - 1 + 1) with k in LS by lia.
        unfold ItDefs.used. rewrite (LS N). apply (IH (k - 1)); lia.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)

  Lemma hf_div_bound : forall k, 0 <= k < NZ -> 0 <= hf k / 2 ^ drop k < 2 ^ (len_at k - drop k).
  Proof.
    intros k Hk. rewrite (hf_spec wl HW HL HK k Hk).
    pose proof (curr_range wl HW HL root Hroot HM1 k Hk) as [C1 [C2 C3]].
    pose proof (len_at_spec wl HW HL k Hk) as [L _]. pose proof (code_nonneg wl HW HL k Hk).
    assert (Hd : 0 <= drop k) by (unfold ItDefs.drop; pose proof (root_range wl HW HL root Hroot HM1); destruct (islong k); lia).
    rewrite rev_div by lia. apply rev_bound. lia.
  Qed.

  Lemma fill_writes_range : forall k i v, 0 <= k < NZ -> In (i, v) (fill_writes k) ->
    table + noff k <= i < table + noff k + 2 ^ curr k.
  Proof.
    intros k i v Hk Hin. pose proof (curr_range wl HW HL root Hroot HM1 k Hk) as [C1 [C2 C3]].
    apply (In_fill_writes k i v ltac:(lia)) in Hin as [_ [j [Hj ->]]].
    pose proof (hf_div_bound k Hk) as HB.
    set (l := len_at k - drop k) in *. set (e := curr k - l) in *.
    replace (curr k) with (l + e) by lia. rewrite Z.pow_add_r by lia.
    pose proof (pow2_pos l ltac:(lia)). pose proof (pow2_pos e ltac:(lia)). nia.
  Qed.

  Lemma used_noff_curr : forall k, 0 <= k < NZ -> noff k + 2 ^ curr k = used k.
  Proof. intros k Hk. symmetry. apply (used_eq wl HW HL root Hroot HM1 k Hk). Qed.

  Lemma trips_writes_range : forall n i v, 0 <= n <= NZ -> In (i, v) (trips_writes n) ->
    table <= i < table + used (NZ - 1).
  Proof.
    intros n i v Hn Hin. apply (In_trips_writes n (i, v) ltac:(lia)) in Hin as [k [Hk Hin]].
    pose proof (root_range wl HW HL root Hroot HM1) as RR.
    pose proof (used_mono wl HW HL root Hroot HM1 k (NZ - 1) ltac:(lia) ltac:(lia)) as UM.
    pose proof (used_lower wl HW HL root Hroot HM1 (NZ - 1) ltac:(lia)) as UL.
    apply In_trip_writes in Hin as [Hin|Hin].
    - pose proof (fill_writes_range k i v ltac:(lia) Hin). pose proof (used_noff_curr k ltac:(lia)).
      pose proof (curr_range wl HW HL root Hroot HM1 k ltac:(lia)) as [_ [_ C3]]. lia.
    - apply In_link_writes in Hin as (Hk1 & N & _ & -> & _).
      pose proof (Pfx_bound wl HW HL root Hroot HM1 HK (k + 1) ltac:(lia)). pose proof (Pfx_nonneg wl HW HL root Hroot HM1 (k + 1) ltac:(lia)).
      pose proof (rev_bound root (Pfx (k + 1)) ltac:(lia)). lia.
  Qed.

  (* [comment removed for export] *)
  (* [comment removed for export] *)
  Hypothesis HC : TM MAXL = 2 ^ MAXL.
  Hypothesis Hnf : forall k, 0 <= k < NZ - 1 -> fails_at wl root ty k = false.
  Hypothesis H0 : it_not_enough ty (2 ^ root) = false.
  #[local] Set Default Proof Using "HW HL Hroot HM1 HK HC Hnf H0".

  (* [comment removed for export] *)
  Lemma cover_root_short : forall x, 0 <= x < 2 ^ root -> rev root x * GR < TM root ->
    exists k v, 0 <= k < NZ /\ In (table + x, v) (fill_writes k).
  Proof.
    intros x Hx Hv. pose proof (root_range wl HW HL root Hroot HM1) as RR. pose proof (GR_pos wl HW HL root Hroot HM1) as GP.
    set (v := rev root x) in *. pose proof (rev_bound root x ltac:(lia)) as VB. fold v in VB.
    assert (Ht : 0 <= v * GR < TM MAXL) by (pose proof (TM_mono wl HW HL root MAXL ltac:(lia)); nia).
    destruct (find_code wl HW HL root Hroot HM1 (v * GR) Ht) as [k [Hk [A1 A2]]].
    pose proof (found_short wl HW HL root Hroot HM1 k Hk ltac:(lia)) as HS.
    pose proof (lay_inv wl HW HL root Hroot HM1 k Hk) as [LI _]. destruct (LI HS) as [En [Ec Eu]].
    assert (Ed : drop k = 0) by (unfold ItDefs.drop; rewrite HS; reflexivity).
    pose proof HS as HS'. unfold ItDefs.islong in HS'. apply Z.ltb_ge in HS'.
    pose proof (len_at_spec wl HW HL k Hk) as [L _]. pose proof (len_at_range wl HW HL k Hk) as LR.
    pose proof (code_nonneg wl HW HL k Hk) as CN. pose proof (code_bound wl HW HL HK k Hk) as CB.
    pose proof (code_mul wl HW HL k Hk) as CM. unfold Anext in A2.
    (* [comment removed for export] *)
    assert (E2 : 2 ^ (MAXL - len_at k) = 2 ^ (root - len_at k) * GR).
    { unfold ItDefs.GR. rewrite <- Z.pow_add_r by lia. f_equal. lia. }
    assert (Hq : v / 2 ^ (root - len_at k) = code k).
    { pose proof (pow2_pos (root - len_at k) ltac:(lia)) as PP.
      assert (code k * 2 ^ (root - len_at k) <= v < (code k + 1) * 2 ^ (root - len_at k)) by nia.
      symmetry. apply Z.div_unique with (r := v - code k * 2 ^ (root - len_at k)); [left; lia | lia]. }
    exists k, (here wl ll root ty k). split; [exact Hk|].
    apply (In_fill_writes k); [rewrite Ed, Ec; lia|]. split; [reflexivity|].
    rewrite Ed, En, Ec. rewrite Z.sub_0_r. change (2 ^ 0) with 1. rewrite Z.div_1_r.
    rewrite (hf_spec wl HW HL HK k Hk).
    destruct (in_progression (rev (len_at k) (code k)) (len_at k) (root - len_at k) x) as [j [Hj Ej]]; try lia.
    - apply rev_bound. lia.
    - replace (len_at k + (root - len_at k)) with root by lia. exact Hx.
    - apply (proj2 (fillset root (len_at k) x (code k) ltac:(lia) Hx ltac:(lia))). exact Hq.
    - exists j. split; [exact Hj|]. lia.
  Qed.

  (* [comment removed for export] *)
  Lemma cover_root_link : forall x, 0 <= x < 2 ^ root -> TM root <= rev root x * GR ->
    exists k v, 0 <= k < NZ /\ In (table + x, v) (link_writes k).
  Proof.
    intros x Hx Hv. pose proof (root_range wl HW HL root Hroot HM1) as RR. pose proof (GR_pos wl HW HL root Hroot HM1) as GP.
    set (v := rev root x) in *. pose proof (rev_bound root x ltac:(lia)) as VB. fold v in VB.
    assert (HP : TM root / GR <= v < 2 ^ root).
    { split; [|lia]. apply Z.div_le_upper_bound; [lia|]. nia. }
    destruct (prefix_has_group wl HW HL root Hroot HM1 HC v HP) as [g [Hg [N E]]].
    assert (Hg1 : 1 <= g).
    { destruct (Z.eq_dec g 0) as [->|]; [|lia]. exfalso.
      pose proof (newtable_long wl HW HL root Hroot HM1 0 N) as L0. unfold ItDefs.islong in L0.
      rewrite (len_at_0 wl HW HL HM1) in L0. apply Z.ltb_lt in L0. lia. }
    exists (g - 1), (code_pack (curr g) root (noff g)). split; [lia|].
    apply In_link_writes. replace (g - 1 + 1) with g by lia.
    split; [lia|]. split; [exact N|]. split; [apply used_enough; [exact H0 | exact Hnf | lia]|].
    split; [|reflexivity]. rewrite E. subst v. rewrite rev_rev by lia. reflexivity.
  Qed.

  (* [comment removed for export] *)
  Lemma cover_sub : forall x, 2 ^ root <= x < used (NZ - 1) ->
    exists k v, 0 <= k < NZ /\ In (table + x, v) (fill_writes k).
  Proof.
    ltac2:(KReplay.run1z (kr_t_ItCover ()) [] "#0Uvp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g0000S10g000NS11g000iS12g001ES13g001bS14g002@S15g002eS16O1O1S17p,4rootO2S18f0O2g003JS19f0g003fS1:p,2wl!sM&g005DS1;g005aS1<!sB$O1Q14Q!sx$2S1=O3O2!sn$7=!sa&2HWp,2HL!sk&p,5H!s-%3HM1O6Q11Q12!sj'!t_+Q12!s2&Q!u4$8aS1>Q!s%&!u5&?O1S1@O1S1AO2S1B!tF$9F!tFK9g00:fS1Cg00;D!u_/O2S1D!st$<`!st4!se$4!u&-Q!v$+!sY$>@!sY2O3!uZ$!u]%Cg00?cS1E!sY+S1F!s@$!s8'Q1AO2O2S1G!sZ$0Q19!sC,!wk&AAS1HQ!xe$A[S1I!sD$f1O2Q1CO3pB1000i201lpB1120!t{0!tH,!s=0!sj%!sE/O2!so%O2S1JO2!t\$GQ1Jg00C6S1K!tj$0Q!s/,!u[,f!uN$LQ19f!v=0O2S1Mg00CPS1Ng00CgS1O!se%O2S1Pg00DGS1Q!s9%g00DgS1Rp,5tablef8O2f0O4g00EDS1S!w-'l!w~'p,2ty!sT+1O6S1TO3O2i211vpB0121O2i221k!s3$2O2f0!uJ+FiQ1=f9g00HUQ1Hg00I<S1Ug00I[Q10!u:%2S1Vg00J;S1WQ!s%Og00JZS1X!zx%YO1S1ZO1S1[O1S1\O1S1]O1S1^!sF%_O1S1`O1S1aO1S1bO1S1cO1S1dO1S1eO1S1fO3Q!xr'K9S1gQ1VO1S1h!xA$5!s%-!|<&iO1S1jO1S1kO1S1lO3S1mg00KYQ1U!w7$HQ1UO1Q1g!t#%O1!s?$Ug00L>!s9%Q1gf1!sI$f0O1!tP&Uf1f0O3g00L[!s1$2O3i231y!w'$3i241x!s1$4Q1VQ1hg00M>S1n!sv$hO2Q1fQ1lQ!s7&lO2O<!|F%4S1oQ!tr$MX!uT&p!yv%!s^$S1qg00N=S1rQ!#4y/s!|A$CQ17O2S1t!sY%!#3`,!sC%8!{F'!s+%S1u!t&'!s]$vg00NeS1wg00OAS1x!t2,f1O3pB0!|r$52Ha!uS$5S1yQ1vQ1w!sm'!t//!sF$zQ!tx$!|r/S1{Q1tQ1F!td'3!sG4|!tv3}!t5'x!sR0!td,!t^'~!t^1|!t^22!|r&OeS21g00PES22O1g00Q1S23Q!s3'QS24Q10!~2$25g00QoS26!y7$g00RMS27g00S1S28!s;'S\S29g00T;S2:Q2:g00T[S2;g00U;S2<Q!sQ&Q29Q!sG$Q!sB%_S2=!tc%VJS2>!y#$!#9S'2?g00VmS2@g00WTS2A!sF$6O2S2B!~t$X7S2CO7S2Dg00XWS2EQ2:!t_$Y9S2F!tD7Q!t[9Q!tV$Q!tQ&CO2S2GQ!tG$Y]S2!{q$2BQ2?O3S2IO4Q2CO7!sqBIg00Z@S2JQ2B!sX&O7O8g00Zg!s^,;O2S2Kg00[IS2Lf0f2Q1ng00\;S2Mg00\[S2NO2S2OQ1HQ!s9$];f0f2O2Q2NO3dg00]g!u+%f1O3S2PO4S2Qi264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!ya$9!su$!#8z'f0O2S2R!#8;'Q1;f!#>C-2S!|s%2Sf!#9<,!z3$9f0!#8]+f<O2i2:7__arith!tG$:i2;6__sat2!s6$;i2<!s6%3!s6$<i2=!s6%4!s6$=i2>!s6%5!s6$>i2?4cstr!s4$?i2@3HL0!s3$@f8O4!#:L8!uG$TQ12f0Q1=O2O2S2U!sE$!w%&^FS2V!#9e%!~a%0O3!w6$S2W!sn%g00_hS2X!sL3S2Yf:!v/$f:Q1RQ2Y!~C%g00aFS2Z!sV3!tL%[O2!s$%i2A1g!wL$AO2!u40!tp%!tM'Q2Yf;!t5%;Q!se,!s`%Q!#=C8MQ1NQ1PQ!#<^&Q!#<Y,=!#<Y$Q!#</$!#<&&!#;}-!tS:=!tS%=!tS-!w2'LQ12f1!w$&!v}+Q!vx21!vx+\!s|'X!sG3S2]f>!t7%>!vs$]!#68%!vn21!vn%!tU'!u|TA!u|D!yY'3O2S2^Q12f3!uWC4!uW+_!uW94O3S2`f!x_$9fA!uW$`!uW94!uW1!t@:5!t@+a!t@95O3S2bfB!t@%B!t@$b!t@95!t@,!voVE!voD!u677!u6+c!u698O3S2dfE!u6%E!u6$d!u698!u6,g00bd!sC&!#JL?f9f1O8!~l+dKS2e!s{09!to&g00ekS2f!s{H:Q1oQ1mQ1pQ1q!#>Y%!t{2<O3S2gO2Q!#@T&!sG3=O3O2!#>z/!sG2>O3S2hO2!#?'0!#?$/!sX2?O3S2i!#?42!#?10!t8%iO2S2j!#?<0Q1sQ1uQ1yQ1zQ1{Q1}Q1~Q2!xv%0Q21Q22O1Q!#?E+gLS2k!sA$4Q10f2O2S2lf!s@$jS2mQ10O1O4S2nQ!#?Z%Q27!#<U8!#=vVGQ2@!#<~+S2o!sVBB!sV$!#>>$!#?e$5!#;='p!#>N%q!st+rO7Q!#?j%!tm<!t@FJQ2p!sz+sO7S2tO8Q2KQ2Q!#=e$!#=Y$!#=P$!#=H$i2B4__x!|h%BS2u!}V,!#;/&2SO2S2v!#3=%!#Nj$!wE%wO2S2x!#=M-!s+$BS2y!#=V/Cf?O!#=,$:!#=C$!#=9$!#=/$!#<}&C!#=5$!tr%Ci2D!s6%!t|%D!#==$!#=6$O8!#4o,!|n1:O3S2zg00hHS2{!#SW%!wL%!~g1;O3S2|Q1C!sJ0Z!sJ5}!s4&!#M\&Q!#X90!sK%~Q1!#35%!|E'!tk%z!~K$!#8K&8Q2|!#;'+!#SY,;g00hhS3!#PJ$f;O!#Wy&O2S3!#T-%31Q2}!#7c'2Q2}Q1;!#IK+!sW-!#8/+10Q2~Q1RQ2|!}A'!si$O3g00jHS33!tU$!#VO+R!sm&!sN$S34!tI$g00jbS35Q1Rg00k?S36!ux437!#C^+Q!#Xa%l\S38!sP$Q34!#9s+!vD,!#:#/e!sz59Q!x1@<O3S3:!x13g!wvB!s\$;!wv939!wv23:!wv9Q!wq'<!wq0<!wq&<Q2g!wq/gQ!w[13;Q1RQ3:!w['!sS$O3Q!wV>gO2S3=!t-&5!se$6!uN3!wI2Q!wD+=!wD7!#='UK!#='I!x:1=O3!x7A>O3!x43h!x4B!sY$!}%8e!sN4!}92!tJ1?O3S3>!xTB?!xT0?!wL&?Q2i!xT/i!xT2!u%2?O3!w}$>Q2j!x\CiO2S3@!x\>?!x\>@!x\1S3A!v@%f0f5O1Q3A!v'<@O3S3B!v'B@!v'0C!ts&!#?W3!sr$D!v>-3D!v>A@!v>&B!{|&!sc%!vF@3DO2S3E!vF>@!vF>E!vD/!{tVP!{tD!w&7B!#Bg$!w#>C!w#0F!uT&F!w#3CO3S3G!w#/G!w#A!|p$R!t^3!s<$!w7%G!w7EGO2S3H!w7>!td$I!w:<H!w:1!u|>D!u|0J!tA&J!u|3DO3S3K!u|/K!u|AD!u|8D!u|,K!u|EKO2S3L!u|>D!z5>L!z3`T!#PwI!vo5F!vo0M!u4&M!vo3F!#6S$!sn&!sC2GO3S3N!w#AG!w#8G!w#,N!w#ENO2S3O!w#>G!w#>O!yx2!u<4HO3S3P!u<AH!u<8H!u<,P!u<EPO2S3Q!u<>H!u<>Q!y;^X!#4HE!v22JO3!v/AK!v/8K!v/+!sv2KO3S3R!vBERO2S3S!vB>K!vB>S!xV0!u+7L!u+8L!u+;LO3S3T!u+ETO2S3U!u+>L!u+>U!xF\\!#B^E!uz5N!uz8N!uz;N!#XF%!#@/?!sY1OO3O2S3V!v/>O!v/>V!v/&!s|2PO3!uD$;f^!u33Q!#<3$0!#rj%!s_2RO3S3WO2!v,%f1Q3WO3S3XeQ3X!#YA0!#W%:rQ17f8O!#YE+f9O2S3Y!#Y7-f:O2S3ZO!#X~;f;!#XjDf;O2S3[O!#Xi1!xg%!#XT3Q!#XO%lf1!#XT%!w>$\O4S3]!#XEwp!#XE03^!#W'Eg00n8S3_!sg'!#XM$!$&l%2S3`O3!#o='!#XDC!#Z3EH!tH'pO3S3a!tz+b!sdA3aQ2JQ3`!#pq,!#Xy@!#Xq$i2E4__x3!s4$E!wq,11Q12!#zt$S3cQ19f0Q1R!#Xx$!#:%,!#ol%f2O2S3dO2S3eQ19Q3df!#L:,!#YB-!s+$Ef0Q3[!{l3\O3S3ffifSO4!#YT,C!#Y$$i2F!#Y8$8!s6$Fi2G!s6%9!s6$Gi2H7!s6$1!#o]$Hi2I!s7&1!s7$I!#Yj-i2J5heq_c!s5$JQ!#[f%!u\$!{/$!xI$gO!#d\$n[S3hf2!$,?$0g0108S3if3f2!}h&3hf3!uz%j!}^+0Q3jO3S3keQ3k!#}|&;fb!um3U!#3t$l!s_+3Q3lO3S3meQ3m!~q9VO3S3n!sX+5Q3nO3S3oeQ3o!~qN<!~q/=O2S3p!~q0>O2S3q!~q>?!~qF?O2S3r!~q1p-0!z%-0g011ZS3sQ22g012:S3tg012fS3u!sD%3OS3v!sR$[O2S3wQ!s?$Q!s:&ZO2S3x!s4'XO2S3yO3S3zO3g0148S3{O2!#4'&O3S3|!#402!s+$3\f4Q!#eP'f!sC+!s8%f2!s624!#4b%4O2S3}O4O4O4S3~!#4fw?!#eU3@O2S40Q3`O3S41!#|xG41!#5T/!#4\-!tys!#45'g014dS42!sX7f6O6!tSF!v7F!v1%iO2S4!#72&S44!t$,oO8O8O8S45!#5iF!#5a$i2K4__x4!s4$Ki2L4__p!#~V$L!z}2!#Kk3f3f1O2S46!#?$$46f0!#62-!sN%f2O2f5!sH%!s9'4O2Q2^!|}/!#6@:!s+$K!s+$Lf0Q1B!#M/'`O2!#dv3f?fIfk!$<r%8!#6[4!#6Q$!#6G$!#6<$!#614!#6$$i2M5heq_y!s5$Mi2N!s5$u!s5$!#]0,CQ!#5a$9Q3j!~g&!#t-%!#B%2UO3S47!ve$RQ35f0Q1DO2S48Q35f2!#C[%1;Q3!vL$!#9t&0g015HS4!$'&$!sJ%Rf6!sO&6O2S4:O2S4;!#B7%!#79%!#L\%2!$6j$O1z!x?$O!#7E&!tO$1!#CV%5f!#E%&!sq%<O2O2S4=!#80,4=O3S4>eS4?Q4>!#8[&!uV1XO3S4@!s[+2Q4@O3S4AeS4BQ4A!#98+8f7O2S4C!#7},4CO3S4DeS4EQ4D!#9;+g!#9;2ZO3O2S4F!sb+8Q4FO3S4GeS4HQ4G!#9>8[O3S4I!s[+:Q4IO3S4JeS4KQ4J!#wO5!v~%=O2S4LO2S4M!#wI+!sA%>O2S4NO!#wC0!sA%?O2S4OO!#w:1S4P!$7?0!sR$@O2S4Q!$7B34R!#w754QO2S4S!#9Y0S4T!#;DACO2S4U!#;G+D!u'1fE!tx5V!#;D/F!tm5W!#;G5FO2S4X!tl3Y!#3E+!#G=2!#F{-!#Cy?!#Ej$B!#8h&!s+%p!#8c%ZQ2BO3O3g015dS4[Q4Z!#8u'!#5[J!tr,!#NI%Rf0!wg$d!#5$%3dO3!#Ce6!#Mp&!$<T+F!#v1/!#3~Ai2P!#CB%!$4}$Pi2Q!s7&!sl%!u4%!#4H/!s+$M!s+$Ni2R5heq_P!s5$Ri2S!s5$!$7K$S!uC&4;Q32O3!|d'!}3$\!u_'7Q17O3S4]Q4]!us,9!z\&9O2S4^O2!sg$g016KS4_!#4C$6iS4`Q17g017HS4af:g017gS4bQ4b!#u764cf:!#3`$dO2S4eQ4eQ!sh$Q4cO2g018FS4f!wM%!v}$3!w\+!s5%f0Q4af;Q4bQ4cf;O2O2O1i2T1f!x3$T!st%O1S4gQ4g!ue'!sr'4gO2S4hO6Q!t3'Q4gQ4dQ4cf0O6O6i2U2H!#;?$Ui2V1H!s1$Vf0O!#G~$!s0-Q35!{Z&6O2Q4<O2S4ig018cS4j!s=$Q4:Q!#6&$!#5S$!#5-$!#4P$!#3y44MQ4PQ4RQ!~&>4UQ4VQ4WQ4Y!#=,2!#Cn,!#BvE!$%6J43Q!#OZ,!#?K'45!#N/H!|g%!#?<$!#?492!|s$!#K6$!#>t2Q1;f4f!yE$k!#?D%k!sN7f3O2f6!#?D05O2S4l!#5D%4O2S4m!#?Q7!#?WQg!#?W6FfLfPfr!#?Y%!#Nb$!#?YL!}n%!~CB!s+$R!s+$S!yk}!w^,!#7M>!yjV3`Q2@Q!#U7'!#F++!#UzJ3a!zG/!z<OS4n!z,02Q1;f!$Ko$4o!yJ&!#=f$!#TvAS4pf0fF!#8<4L!#Tq6!s+$!xalO5O6!#7p&iQ1DO3S4qeQ4qg01!$]cHfX!#C~/!#`V&5f4!#@E/7!#EL&S4r!#Aa'1Q4rO3S4seQ4s!#D#8YO3S4t!sX+3Q4tO3S4ueQ4u!#C|+9f8O2S4v!sN+6Q4vO3S4weQ4w!#Cy+h!#Cy2[!#Cy$x!s_+9Q4xO3S4yeQ4y!#Cv8\O3S4z!sX+;Q4zO3S4{eQ4{!#Cs5!#CN$!#Cf&4O!#AW'!#BK/!$;^2!vT%AO2S4|!$;UE4|O2S4}!#aj2!#CA?D!tf-!$@L%!te$X!#WR=G!#WREGO2S4~O2S5!#5^-5Q2uQ!$7j1hfd!#@_N!{IYfPO9!wq%g01:kS51!#6p$X!ze$Q4@!zp$O3g01<IS52Q12g01<dS53!#h]&!#?N+54!#Mo$55f3O2S56Q19f3Q18O2S57g01=AQ!$,K7Y!$,K'2g01=\S5!#i`%!#j_+!#j%'O2S59f!#gl'Q12Q59fYO2S5:!t+9Z!t+&!sW%g01?9!}rHY!}r03!}r+5!}r08!}r+5;!{]+2Q5;O3S5<eQ5<!}r9ZO3S5!#OP+4Q5=O3S5>eS5?Q5!#OP'hf:f9O2S5!#OF+7Q5@O3S5AeS5BQ5A!}x,iQ3fO2S5!#OG+:Q5CO3S5DeS5EQ5D!}k9]O3S5!#O@+<Q5FO3S5GeS5HQ5G!}n7OO2S5I!}q-Q!|2,}!#LC15J!}t6BO2S5K!#LN35L!}w65KO2S5M!#LO15N!}zBEO2S5O!}},F!tq,~!tq3!#P0/fH!tf5Q!~'6HO2S5R!te3S!~'6ife!~'~!~'&S5TO8fOO4Q5:g01@]!{MG!$rF+Cg01B?!~23!#w[%5U!$mD0g01C[!t-G!|S05!|S+7!|S0:!|S,V!{y/VO3S5WeQ5W!|S9\O3S5X!#:w,5XO3S5YeQ5Y!|P,<f;O2S5Z!#:f,5!}5$[eQ5[!|M,k!#;G2^O3O2S5\!|$/!tA$]eQ5]!|Z9_O3S5^!sX+>Q5^O3S5_eQ5_!|W7|!#9_,!{O$!#W}5CO2S5`O2S5a!#;\CDO2S5b!#;\E5bO2S5c!#;\OG!t{-fH!tz1fIO2S5d!#;f=J!#;fEJO2S5eO2S5f!tf/p-0!#L33!#N@$sQ22Q3t!#kv0\O2S5gQ3zO3Q!#ka0!#k^7!s+04!y`$O2S5hf6!#kt,3!sA&5O2S5iO4f2!#l953}!sZ/O4!#Ozf!$R+'5!$|Q,5jO1S5kO2S5l!#IV3!t:W!t4%!sw$m!#lz3>!$t],5nO2S5oQ43O3S5!$R]'5q!#l[Y!#l%98O6!u$A5l!tu$q!#n'b44!tQ;9O6S5r!#mWg5o!vF+s!su,s!#mL$O8!#U/Ti2W4__x5!s4$Wi2X4__x6!s4$X!#UK$i2Y4__p!$-l$Y!|O<12f0f!$Q-$f6!#UR$!$:-&f8!s;+!$,b,!#U`&4l!$j\$!#UT+7O2S5tQ19f5f6!~f1!s+8!#UV<W!s+$X!#Ub$!s+$Y!#Uh$!#4$$kO2fJfk!#Uj3!#:A+Q59fAfPfgfv!#;,%!$XE$!#Uw~19!#;l1eO7!#8T$Q!#G}%Q5UO2Q54O3g01E<!#<,1Q59f\!#;u/6!#;u'8!#8^/;!#;u+u!#9`'5Q5uO3S5veS5wQ5v!#;x8]O3S5!#O8+7Q5xO3S5yeS5zQ5y!#;{+=f<O2S5{O!#Dy,{O3S5|eS5}Q5|!#;~+l!#;~2_!#;~$~!sb+=Q5~O3S60eS61Q6!$3M9`O3S62!s[+?Q62O3S63eS64Q63!#<+55KO2S65!#</,`!#:3'!#:y/000S66!#;u5EO2S67!#Cu368!#;x567O!#WP05S69!#;xAHO2S6:!#;{+I!tn,e!tn3;!#;t/!#GB46<!#;w5!ux$=O2S6>!th1?!~N,!$5+3!$f1[o!#6&:4O6S6@!#6&b!#;7$!#9J'6A!$e{E6AO7S6B!#6CO!#d@-1Q2Tf!z4$2!$3,%6C!#G9'!s?'2!#5k$S6D!#4r?L!$Cq$59!~e/fl!#4<$BO!${P$!#42~!~X%!~%%!}\%!|~%!|O565Q66Q68Q!{%>6:Q6;Q6<Q!ycx6@Q!$kN0s!x0[f2Q2vO2Q2w!w^A1CflO2!#NU,lfh!#a}~!#a}%7!y&$!#8Q&9O2S6E!s6'f\O2O2Q!$#L$6!#ue$2f!#9$'f^O!$~j&Of0Q54f1O6!su$4!sI+]!#NN%F_Q54Q1Df8!#9;/8!#9;'!$d,&4!$Rp%S6!#UJ+7Q6FO3S6GeS6HQ6G!#948_O3S6!#}d+9Q6IO3S6JeS6KQ6J!#94+?f>O2S6L!sQ+<Q6LO3S6MeS6NQ6M!#94+n!#942aO3O2S6O!#8W-OO3S6PeS6QQ6P!#948bO3S6R!s[+AQ6RO3S6SeS6TQ6S!#946bO2S6!#}6+Q67O!#N=6F!vM%!#7S0V!#9C5GO2S6W!#7^4X!#9C6W!#9C4Y!#9CAJO2S6Z!#9C+!#P<1fLO2S6[!tx3\!#9M/M!tm5]!#9M5MO2S6^O2S6_!tr1`!~b85!#LW`GQ!%6;-S6a!~s+6a!~sC!y]$9!%2K%!s0&1!vx09f0Q1DfxO!#~%$!#6~~!|J%!{s%!{N%!zp%!zA56UQ6VQ6XQ!xd>6ZQ6\Q6]Q6`!#I39!s%$!#Rb8!x'$b!s:1]O2S6cQ3yO3!#RxT5hf8!#Rb%8O2S6dO4f8!#Rb,2Q5i!$?|-!#S[37O2S6e!sZ04!#Sg0!#S?x5kO1O2S6f!#S/f6fQ4[g01GKS6g!vy$`!$Lw$6h!#T6m>Q1jO1S6iO2S6j!#T>25jO2S6kQ5o!#~d4!$A`s!tG%5m!t<$S6!#Vl+!vD@lQ2@Q6j!#TKb5s!#EG::O6S6m!#TKg6k!#4#'n!#{kI!yw$!xn%!$4}&6!#U9&!#U'+!$'6YW!s+$Xi2Z4__x7!s4$Zi2[4__x!s`%[!#A:3!s%52f!}$$!#;U%8Q35!$Oh$O3Q12f8Q1;f6!$@>$S6p!$+148f6O2S6qO2Q12Q6qf9!#UO&5t!$NU$!#UO+9O2S6r!#V'$35f7!~~%s!#UYE!#C36!#U_:Z!s+$[!#CW+B!#A9'nO2fM!$+]'nO!$+]5HQ1DQ54f@fEfSfWfy!#Un%!#7~$!$#+~5i2\2A!s@%\!s+%i2]2AK!s2$]i2^2K!sR%^i2_3HK!$Uu$_g01Gn!#Uz1!#k%7p,2HKfYQ5TO9O4!wi$6Q57O2g01IQS6tQ4^Q!#s\$!#s7$!#ri$!#r:45IQ5JQ5LQ!#pi=5OQ5PQ5QQ5Sg01K3S6uQ!#xG&6v!#T5&!#\?$Q1C!#ES$!s<&5!#@%2wQ4nQ4pf0fI!#Za'!$'h'O!#HiZi2`!$<y%!sg%`!s+$!wsB!#D$14^!{U%!#G+6[O3S6!#Y:+5Q6xO3S6yeQ6!#Y7,;f:O2S6!$%B+8Q6zO3S6{eQ6{!#F~+j!#F~2]!#F~$|!s_+;Q6|O3S6}eQ6}!#F{8^O3S6!#Yf-6~O3S70eQ70!#n46QO!$&U-|!us+!#vc/!#mw25`!#l/?!#n[/!#mbDF!tQ-!#mo$!tP%R!#mX=I!tOAd!tO26vQ6w!#d$<!s%7!#B&0g01KdS71!s@$!#B#-fO2!s1'eO2O3S72!sG&!sS&!sB%cO2S73!s4'aO2S74O3Q74O3O3!sQ&72!#Bn/!#CS1!sJ$g01LMS7!$hv$lO2S76Q!tc-g01M6S77!s1&_S78!s1%N@S79!$g,&7:!tV'bO2S7;O3Q3xO!tk+`O2S7<!tV%!u?-!uN+!sM&d!uo,_O2S7=!sX=7;!uO$S7>!sH57<!s\6w!s:3!u\'7>!sC$!sE;!t^&!%ef$fO1O1O2Q73!w&/!sQ'5gQ7>O3!s$3!#G11!#s,K9O2S7?f=!#FP92!sY6;O2S7@!sY05!sG0<O2S7A!sG/O4!#G}?:O2S7B!sx0=!#G}0!sY/!$aR%7!sc&=O2S7CO4f6Q6d!t9%!#HIC!#OHY@!%_[&7O2S7D!#BR&7E!#CIAg01N^!s?7O5S7F!#C7I!tN$5m!#C%,!#DgC!#R#[!uR-G!#Eu`!$p~-!#Iv,1?O2S7HQ6kO3S7I!#xq,>Q1iO1S7JO1S7KO2S7L!#JA5!u9E!$c++7M!vKH!u=F!#LH'>Q5j!}\%S7N!#MKf7NQ4[!yt'lO2!#NGm!vr$5nO1S7O!u$%P!t:$!wT-7OO2S7QQ40!#NLK7M!#Q:`gQ!#NQ$43O3!t]$p!#Om~!x,$!$jO'!sSA3`Q2J!|w-!t`~7P!t`'!#P19?O6S7R!yrcL!t:$I!w#~!#Sn-6j!~4&S!w5H7S!tl$L!w5~0Q40!t3$Q!t`IQQ2J!$a/%40Q5m!%#c7!#6Z[!#r{+7T!ubZ6n!yG;@O6S7U!#VRg7H!yG4!w@V!#V`%!%&I%7V!}?$!vy$7VQ!#\m'43O3O3S7W!wgIWQ2J!sc'!$ev'?O3!t3$!wr+!#Wl-!s$5!#W~^!#Wv$!#Wn$i2a4__x!sX%ai2b5__x1!#IS$bi2c!s5$!$`i$ci2d!s5$!#ou$di2e!s5$!%+G$e!#X`%B!$-k@!s%8!#Ja+f:!#KC2!$mQ,1;f7f6O2f<!#P%$9Q1C!$-f2!sm&>!#NH'?Q1lO3!s3,;f:!#D1$XO3!si&8O2S7Y!sI%Q35f>f9O2f7!$tX$3YQ19f9f?O!%-Q-fCO2!$Pd$2fCQ1;f>f=O!$_p7!tZ$S7Z!#T3$7Zf!%OH,fB!%nH-fBfC!#oO$!tf&=O2S7[!$`C1AO2!#n5$!s9,C!tF+35f?f@O2S7\Q1RQ7\Q35fAfBO2O2S7]!t$%7]!%9g$f?!$2r+f@!#pq4!s+t!#\TTa!s+$b!s+$c!s+$d!s+$e!#\r$!s+$!$3_&9fIQ5eO2Q1hfIfJ!#\{'kO2Q5e!#U:2kO3S7^fx!$415!#t#,JO2O2fGQ1DfEf2f9f:f;f=f@fCfFfHfPfTfbfu!$4Q'!#Wp$!#]aX!#XrG!s+$V!x[,!#[=$f!%ng$f3!xF&4!%>v1O!#z=$OB!#]bJCf5f4f1f0O;!%BI0!%4q,!&90/7!%vm$!$Tk6!%}d'7`!sJ&!#Zn40O3S7af6!$~Z'!#b5&0O2S7b!%%9$9f5g01PdS7c!sC-d!uU%O2O2i2f1jpB012fO!%}f0!tm%!tO/7a!~>'12Q7b!$i}$9f6Q!sw/!sr%!%ELUl!%}xH!te89!te/8!te%8!te0!tM'!w7:!%}{'7e!w7<1O3S7ff:!w741O2f9!tC%9Q!w/'1!tJ/!v'Tp!%T-E2^!$\X%!yl/!uX<4!%c%-!uU74O3S7gf=!uU44!#93$Q19f<!uU+4!vy2!tA75!tAC5O3S7h!%e<$!tA05O2!&'?+!tA'5!vn^t!%gyW7!u7C8O3S7ifA!u748!#8l$Q19f@!u7+8!vP2!sv59O3S7jfB!sv49O2!#;<+!sv'9!v,\x!%OHH37!%\Q$!tY0<O2!%'Y%fD!tY+<!uO-!sQ,=!#>-&9fE!sQ+=!u&Z|!%VlE!tG'?O2!#es%fH!tG+@O!#7y$RC!w:&!$d7@Af=f9O9!#7r62f0!#>]$Q!&33+!#49%!x@3BO3O!%#?$1Q3c!sa%CO2S7k!xu,O!ui$0O2S7lg01SeS7m!sk01O3S7nQ!s<22!t%%!tJ+f!tJ32O3S7oO3Q7eO2O2S7p!#?<$i2g1ipB11!%rp%!vc%!&762!ub%!tv'!u\3I!uL4!#C%$!t2'!t,5!xaUp+01B!#8dH!w_-E!w_IE!w_6F!u9<!t2&!&8A%!sO&11Q!&7z%!wG:F!t2-12f2!$1b$2f0f!%jo+HQ7lQ!xK53!xKC!#gO%!xH$!t~3!w1YF!#9jI2f3fH!uw+_!ts-g!ts3I!uw15!uw,J!uwC6!uwC6!uw@1Q!&8j%!sd%h!sd3J!th16!th,K!thC7!thC7!th<!w_YJ!w_C!&9=%!t]%i!t]3M!ua19!ua,N!uaC:!uaC:!ua>!s\+j!s\3NO3S7q!tc/:!tc,O!tcC;!tc57!tS8!w4YN!#;bJ!uL3P!w-1=!uI,R!uIC>!w-C>!w-:g01UBf=p+01B!$F~/[!$F~']!#N[/`O!#?j%S7!%&S+ZQ7rO3S7seS7tQ7!%&V8p+01CO3S7!$Ys+\Q7uO3S7veS7wQ7!$Ys'hfbfaO2S7!$#U+_Q7xO3S7yeS7zQ7!$#X&1;p+0!%g\3p+01EO3O2S7!$Z$+bQ7{O3S7|eS7}Q7|!$#97!#4v$3S7!$#<+dQ7~O3S80eS81Q80!%Gc;g!v5$82!%G`2h!x+%!$GG3i!vg%!#T^-S83!$GG5jO2S84!$EX38!$n^684!xQ25S86!$#zAmO2S87!$#}+n!t}1fo!tu58!$$//p!tj59!$GD5p!ti5:!$$<D!#~Y16c!s/&5g!$#$%S8;!$BsU7!$Az8!$n^:7!#yF75Q6eO4!sr/!#yAG!$Z4;!#e9@BQ2@Q!#sB'!#il[5r!#s^C!#hA-!t6E!$o'E!#iYD!#k/'S8<!uOZ44Q6mO7S8=!u$D!$me,t!#f`u!#ehF!#EH+6!#8,%f8Q19f7!%kQ$Q12f7Q1;f5!#S2$!#b}%7O2S8>!#8q$!#bj'6O2S8?!$?F28!#9&%2!#f0%Q19f6f7O!#bPL!#arN!$n/5cO2fcfqQ1D!$n2=fNfJf_fwp+01]p+01^!$?Ie!#`fLSQ!#:P$!#9v$!#9Q$!#8m$!#8;482Q83Q85Q!#6P=87Q88Q89Q!#51&!%-U4p+01Sp+01O!%-[_!uZNf5fy!u^~!u^$!$SqM6bQ8;!$7`:7!s+$:Q6bO3S8@!s=4c!$4~+!s:'5gO3!#8Z%!$4CW!#7s%8!#7s$3!s=5dO4!#8h9!#9K1!$TS:8!sI'i!sI/!$T`c6f!$%=P!#9TA4[!%%m0?O1S8AO1O2S8B!t2g8!t2$!$VPijQ2@Q5!urK!#9KD!#9+P!viF!#</'!#y:w!#9^%!#x?>HQ10f6f!&z6&0f1f8!s2+9!s2$6pQ7YQ!$QU$=O2Q6r!sE&7f8!%CB&!#8{u!$QE/!#Kq1cO3fl!#9+9!#Jp4SO3Q7qf?fBfW!#9;5!#5o$!#6_~B!$nk&!vU$!#M`$O3g01W2S8CQ10p+01C!wV$!#>0+TO2O2Q2!%bt&7o!u{3V!#Or04!#Or+XO!#OrA5!#Or37h!#R=mW!#R=?i2h2G4!t-$hi2i2P'!s2$ii2j2N!s2%ji2k3Hg!s3%ki2l2g'!se$l!#@<'!#P9$2Q12!s0$fS!uj%!&j%5p+01D!#k+'!#S_$6!#Oq5S8DQ47!vq-p+01G!vt,W!vtBp+01HO3S8E!#Sn?!sM+F!w88f0fW!#Sl/`!#Sl'b!#P%/!s`$O2O2S8G!#Q?'_Q8GO3S8HeQ8H!sm&8!$t:+aQ8FO3S8IeQ8I!#SP+gffO2S8J!sN+dQ8JO3S8KeQ8K!#SM/W!#SM5JO3O2S8!$tA+gQ8LO3S8MeQ8M!#SJ;KO3S8N!s[+iQ8NO3S8OeQ8O!#SG;l!wK%!#SD0mO!#SD8nO!#SD3!#SA5oO2S8P!%BvE8P!ws2!$T7Br!ty-fs!tq1ft!ti?fu!%BpEu!t]4!#BD1!%#7n6A!$6pD6A!#;;A!&<2$!#PD+!%#}]!}I$1O2S8Q!}L%6CQ12f2f!xa1!%$<9p+01XO2fh!s/$fD!%$:_!#8SN!#3G-!#7:0WO3!#3W5G!#7P0!#8Q1WO3!#3d5!sZ&!#yd6W!#5^%!#4y1!tX1XO3Q!#4s04@Q8F!sz;X!sz+!#8|X!&NaD!ts7Z!vM8J!vM16x!v=6K!v==[!uA-!sj'5X!sj6L!sj=\!#9a'!v'W!&LFI!xv2^!xv8NO3S8R!tv;_!tv'8C!v}5p+01PO3S8SQ7l!tB%g01WPS8T!u,&8T!#yH$f0O3S8UO3Q!sA4!sz6QO3S8VO3S8WO3O3i2m1p!uS$!&@;&!sk58SO3!wX$!xo2`O3f!%lu+!$8T1`O3!#:G5P!#aA$XeQ8X!um&8V!uW0mS8!%rT&!uJ%Y!uJER!#Pc$O3!u?1!s`+W!u47aO3f6!u4,Z!sC4oO3S8ZeQ8ZQ8C!x,$NQ2M!sV'M!w@$!sV&Q1Cn010!s#$2000!s>'O3i2n1b!te$n!te%!s@'2!x|3bO3fZ!t^'g01XJS8[!sH3!s~+S8\eQ8\Q!''<Icf_!&zG=cO3S8]!&o~@dO3S8^!&zB@!sJ$_!tr+!sK&!&UX1!sK$`!&p?88]!&p/18^!~g&!#_0-Q1!&b#+d!&b#-8aO2Q12Q8aQ8_!#6_'2Q8_!&\=18`Q1RQ8^!#?=&!sS$O!&Vc>8_O2S8b!t-%!&VS7dO!&VS;8b!#DX&!#AE-!t_+!wW5!vB$c!wWAeO3S8d!wWA!sJ$e!wWB!sK$f!wW:c!wW3d!wWBe!wW0g!wW&gQ8e!wW/e!wW3f!wW$!'4l&!sS%!wWAeO2S8h!wW>e!wW>h!wW7!#8~XdO!$9'VfO!&y~AgO3!xJAg!~l-!xG9!si$!&z6EgO!&z6AhO3S8i!xgBh!xg0j!xg&j!u,3!sr$k!xz/k!&fj@hO3!y2$i!y2'k!y2EkO2S8l!y2>h!y2>l!y21S8!&0v%f0f`O1Q8m!vF<iO3S8n!vFBi!vF0!&'w%8o!vF3!sr$p!vF/p!vFAi!vF&n!vF'p!vFEpO2S8q!vF>i!vF>q!vD/!|JYi!|JD!w,$7!#8TBl!vr0r!vr&r!vr3lO3S8s!vr/s!vrAlO!&h|6!s<$!w&%s!w&EsO2S8t!w&>l!w&>t!w&1!uy>m!uy0u!uy&u!uy3mO3S8v!uy/v!uyAm!uy8m!uy,v!uyEvO2S8w!uy>m!uy>w!y{cm!$:PE!vr9o!vr0x!vr&x!vr3oO!&zD=pO3S8y!w&Ap!w&8p!w&,y!w&EyO2S8z!w&>p!w&>z!y{2!u<4qO3S8{!u<Aq!u<8q!u<,{!u<E{O2S8|!u<>q!u<>|!y>`21!#4;E!v52sO!&zGAt!v28tO!&uE9tO3S8}!vEE}O2S8~!vE>t!vE>~!xY0!u+7u!u+8u!u+;uO3S90!u+D90O2S91!u+>u!u+=91!xI_5!#U&H!u}2w!u}8w!u};wO!&zJSxO3O2S92!v2>x!v2>!x6'!%^`$!t&2yO!#jf+!#536z!#53-93!tQ%93!&Uq$!v9$Of9p+01HfG!'zO2!sn/y!sn0!%@k%94!s`$O2O2fr!#EL8z!#EL'!x4+HQ2Mg01YhS95!&tl$!sH&9!&Me$!#Bf$S96Q19!sF&!t%%95!&r>%2NO3S97!#Fl%97Q19!%IP$!s8%g01ZE!s`%f1n20!#Tb&12!s-%0i2o1m!us$oi2p1n!s1$p!tq&96pB112o!s+$p!#US+!v$'|O2S98!#wp$9!{\+8O2g01Z!us'!#TV&f}fyO5!um$!vx0!ss'}O2S99!vl&9!'{e%!sR&!&=Y&99O2f}O2Q19f}!s<+1R!sW$!yJ'!~L0!t98~O2S9!%zN%9:!t9::O2f~!t9%~!t90:!t93!}YY>!#=<P!u2&p+01AO2S9;!u5&;!u59!sU-BO2S9<O2!s2&Q1!{K$B!uJ0<!uJ3g01\J!x02p+01Cf~!x3&2g01^0S9!++/$!tp1CO2S9>!tp&>!~w,!tw%;!sQ/!'>h-!#[N$_N!tF3!sF%!$mr1+01E!v+$f|O9!#8$+!$^&%!sE$O2Q1RQ35Q8D!#u$&g01a3S9?g01aSS9@!sS1!#r#'0!s>/S9A!tq+O2S9!vo$!#rU,!#5N+9!+'Z$9!'F{&!z@,CQ9C!wB$Q9CQ9!$^d%!u#$35Q9BQ9DO2Q1D!#B7,!uD3F!uD+!#eM4FO!&E$'Q9?Q!uM-F!uM:FO2S9E!uM0!s9$G!uM8E!sH%H!uM7!%H|%9GQ9F!uM2FQ9H!uM+!|4YE!#:gH!vF-H!xd,F!v3:H!v3:HO2S9I!v3-!sN/!v,-I!|4'!v&3!t40I!t4:IO2S9J!wA0KO2S9L!vg&LQ9K!vg2K!tU8J!tq'!v~&!tX<J!tX:JO2S9M!tX0NO2S9!&S@%9OQ9N!tX2N!tX8M!tX-!xVYI!#5dI!uQ3L!uQ:L!#3],O2S9PO2S9!&Ju%9QQ9P!uN1!si7MO2S9R!sl-!uq8R!uq/!#?~$8R!uV$!zW3!vt$RQ48!zO5OO2Q3ZO2S9S!t37!tc-!'GE,!#ll%Of5p+01Wp+01B!#lM'!tF-N!tF%3!sM%!{y:N!uU'!%`i&!tT@N!tT/Q9SQ10Q!&zz0!$'B%^f;O2S9T!vy$2!s8$O2S9UO2S9VO!&{2+!t>BQO2S9WO!xx$!um'!#o[%!u=1PO2Q3[O2S9!&I?+0Q9XO3S9YeS9ZQ9!&T8';Q9W!#CO,[!sW+<Q9[O3S9\eS9]Q9!&6E/p+01!$\3'p+01!$\6/p+01`O2S9!u\$_!z9%`!t#'p+01ZQ9`O3S9aeS9bQ9a!$\B:2BO3S9c!sa/\Q9cO3S9deS9eQ9d!$/s'p+01bp+01aO2S9f!sZ/_Q9fO3S9geS9hQ9g!$0#-2Q!#t^42DO3S9iO2S9j!sn/bQ9jO3S9keS9lQ9k!$00:2EO3S9m!sa/dQ9mO3S9neS9oQ9n!$06:p+01!$\Z$9p!$0<1p+01!$\]9p!#_;$O!$-W1S9q!$0E4p+01jO2S9r!$Zw39s!$0K59rO!$-l1S9tg01c1S9u!z4/!z/$vQ4XO2S9!sj'9vO2Q50!#4d7]O2Q5RO2S9x!u-3y!v2&!vy41\!#MR$z!v;,!sJ5]O!'xw@p!}8$3!vM5{!vM0!s[5_O3S9!&dN3S9}!vV7|!vV5~!$3~0r!~L?!$ec%S:!%<a1!sR7a!sR%!y/3!sR8!#tC'!uq0:1!y@3!sc8c!ta%2!uy4:3!uy6:2!uy4:4!$6m4p+02!s}$!&?\+p+02!x22p+024!u-5!&?h/p+025!tj57!tj5!#Uu%!tl38!$U-%!$8U$RO2S:9!$8X+S!t`1!$Cp$!t]1:!$8[/U!tZ5;!$8^5UO2S:<O2S:=!t]1>!$\S$!$dmJ8@Q3yO!&$TN!$Re%4Q5h!$Rc95i!$S;3!$d]06e!$eE/!$d]1O!%^zZ!%[ng4!%[/V!%Z4-7JO1S:?O1!%Y8'S:@O!%[Db43!%Y#,p!&$Be5rQ3^!$S-E=!u,`!&{C$!'Qb'5oO3S:A!$WFg!w?$!&YmL!&%PR;!'EKGD!y<I3aQ4[!%P6&!#Ga$!%Q#$!s4&:A!&}y$3!$Uy7!$hUri2q4__p!#D=$q!#36A1tQ4mQ7Y!#4b-!#Cu%4Q1;f!'BL$3Q11f9Q12!&%T%2Q11Q8?!+Ai$!&Wy'8!#9h+f!+#I&!$hn+:O2f?O2Q5t!#FY&;f8!%@W$RQ7XQ!%PK$8f<O!&hy&!$W7P!#5{&!$i:S!s+$q!$i@&fUp+028!uO$Q!#Zc7jO2S:BO2Q:<Q1D!#>J%!s]&Q:B!#;m+f2fHfVf_p+02>p+02cp+02d!$WR%B!xR$!$E}Yi2r!%}T%!&L]$ri2s!s7&!yX%si2t!s7&!yc%ti2u!s7&!'Ip$ui2v!s7&!'1N$vi2w!s7%2!&&;$wi2x!s7&!'8$$x!s+$!$GDGi2y5heq_l!s5$yi2z7heq_sf!sj%z!xr+!#?<8P!#?<$CQ9VO3Q4\Q!'<p/!s[:SO2S:DO2S:E!#N$+af>O2S:F!#Fi+aO2S:G!{<$4!%_h$!'<U$b!s|9TO2S:HO2S:IO2S:JQ:J!sX'aQ4bp+01b!{?$4bQ4c!#B-'S:KO2Q!'=HC!tC:UO2S:LO2O!%Zu$TQ!'=K$!'=73:IQ:K!'=7$!sO$U!s+$!'=+@Q9TO!#R#&9U!tz%MQ4j!sA%Q9UQ!#Ou$!#OJ$!#NL$!#Mo$!#MA$!#LW$!#Kz49pQ9qQ9sQ9tQ9wQ9yQ9zQ9{Q9}Q!#Fe1:0Q:1Q:3Q!#D&1:5Q:6Q:7Q!#BT':9Q::Q:;Q:>!$Rjx!#;k/3b!$Q|NS:N!$R#13cO2Q3e!#4;9LS:O!$-H%!#5i%UO!#3u&f_!$Qme!+Td$s!s+$!'Fb$!'T>$v!s+$w!s+$!}yN!s+$!'U7$z!y%~!y%^!&5/&!va$!#7/%!|^,p+02>!vu~!vuf!':[,!#M6%CO2Q:MO3Q6t!#4o%_f<O2S:P!#Zv7Q!~$'!%M%$S:Q!#Va&f1Q:QO3S:ReQ:R!#Zz+!#3k,R!#wW-:S!s`+=Q:SO3S:TeQ:T!#['2\Q1DO2S:U!s6&!$Fy&:GO2S:V!tT%W!#X7-[Q:WO3S:XeQ:X!#Zv;CO3S:Y!s^/]Q:YO3S:ZeQ:Z!#Zs/!#6d&S:[!sW/`Q:[O3S:\eQ:\!#Zp/!%8@52EO3S:]O2S:^!sk/cQ:^O3S:_eQ:_!#Zm;FO3S:!#]W/eQ:`O3S:aeQ:a!#Zj7p+01h!%JN&!#Tn+p+01ifFO2S:bO!#T_2p+01jf!vy$c!#Pi2!#TM1p+01kfHO2S:d!$d0E:dO2S:e!#RM0!tz&9rO2!#\Y5kO2S:fO!#\\9lO2S:g!tsB!sR&mO2S:h!ttGhO2S:i!tt2!#\T0^O2S:jQ5d!#C:$1CQ:jO2Q5fQ!#\Q6`O2Q6=!tu5!uo%!'+W/!#[44!xP$kO!#\8BaO3S:l!v%@!s[5bO3S:m!v2G!v\$n!x$3!#\53:!z#2!#?P8d!}h%oO!#[rH!%U1$:p!xVC!sc8f!sc%q!u[GqO2S:!'s61!#[o85!u]-p+026O!#[l37!t}?!#<o$!taD!#J5%S:s!tc2!#[f-U!tZ-fV!tW1fW!tT?fX!$m=EXO2S:t!tN2:NQ!#??2XO2fXp+02;fb!#;H~!#;H-i2{!#JK%!&a8${i2|!s7&!%4f$|!s+$!#;jT!zW1:PO2S:uO2Q6tQ9^!#;\7RO!#;\&!+nL$:!'Mm+2Q:vO3S:weQ:!'Mm+Q:D!#;P,!%Je+>Q:xO3S:yeQ:y!#;P2]!#;P%z!s6&_!#5h2!#I~%{!s,%!&K1'p+01\Q:|O3S:}eQ:}!#;Z;DO3S:~!s^/^Q:~O3S;0eQ;0!#;Z/dp!#ec$S;1!sW/aQ;1O3S;2eQ;2!#;Z/S!#;Z5FO3S;3O2S;4!sk/dQ;4O3S;5eQ;5!#;Z;GO3S;6!s^/fQ;6O3S;7eQ;7!#;Z5:bO2S;8!#4S+:c!x\+:!&}P2;9!#;75lfIO2S;:!#e+3;!#e+5Q;:O2S;<!#fa1;=!t]'fO2S;>!t]-g!t],i!t]3?!#:y8nO2S;@!t^5A!t^7@O2S;B!t^3C!#;#1_O2S;DQ5eO2S;E!sh&;DO2Q6>!#;&7aO2S;FQ6[!#3w2S;G!ub'k!#4X,Q:l!u_,n!#:TOcO3S;H!#7wE;HO2!#:QDo!td0p!td,r!#9eU!#v4$;I!tlGI!tl5!#9b66O!#9b0!&tz+:s!#9X@9!#9XH9!tV4!#9U-V!tM-fW!tJ,t!#9N=Y!#9NEY!tD4!#Mp,<!#Mp7B!#Mp~!#Mp3{!s+$!#98b9_!$Fb'!#9C%EO!$&J,!$+J,TO2S;JQ1RQ:zQ35!%6P$!$,1,4!#YD+:FO2S;KQ:VO2S;Lf2!$,B6SO2!ss$UQ35f3Q;!&~[$3!$+K0!{,/:!%ii%!&vu$R!#N'+!$&@+`!#9f2cO!#wn%S;MQ1R!tN/UO2!$H^-p+01C!$1V-p!#]\&S;NO2S;OQ:{O2S;Pf3O6Q19Q:|Q1RQ;JQ;!$2@$5!$K/%f!sj1cf@O2S;QO2S;RO!$'~&!$AQ%`!$K_$f5!$KN,;!%c3%!#=\5UO2S;!$1n%!s}%!w\$UO!#=4&5Q;UO3S;VeS;WQ;V!#RC7!w\$X!#=t+;!#Pr'fAQ;YO3S;ZeS;[Q;Z!#<v;FO3S;\O2S;]!#P|-;\O3S;^eS;_Q;^!#<|/fp!#GR$S;`O2S;a!#Pn-;`O3S;beS;cQ;b!#=&/U!#=&5HO3O2S;dO2S;e!#<J/dO3S;feS;gQ;f!#=,;IO3S;hO2S;i!sd,hQ;hO3S;jeS;kQ;jQ;8Q;9Q;;Q;=Q;>Q;?Q;AQ;CQ;EQ!#9&&fKO2S;l!#4/+L!|g+6^!#9^2m!#42/N!#;V4n!#455!z9$o!#;U2!$ML&!s%5!&`U9cb!s4$8!sL$!$HM+S;q!&_M&!+=|'YO2S;r!%Oo$!&^4,;q!&_<$;s!s=0!+>p'!%PZ'!&`k-WQ1XO1O2S;t!sw43y!so3!%Q<$!%by'w!%#^$!t-1!u8$79!'O>+O2!t@%!&_W%!&c2$7O2Q!tA%O!&_P8!+@58}f2!#}z$1!#~?7!&^n&6d!%Q:0f3Q6eO4O4S;u!#}_Z!&\{BQ!&\`P!'R^-5nO1S;vO1S;w!#}8+;xO8O8S;y!#x@C!u$~!u$-!&L#'!te%z!#{qe!sy+S;{!t{DT!$$;e!#{5$!&Xt%o!&SW$;|!&Md+!&}O'7HO3S;}!#{F,!$#Z`!tF$!t8+3`!t/&~O3S<0!&Rv,3Q!tC$!tAf43Q2@Q<0!$+iO!&PW%`!%U,~[Q!#5q:!#6[$3!#}n/S<1Q<1Q7!+ZO%f!#OJ'f7!#?I$!#|~$S<2!&EN$35f5!'ft'3!#?o'f9f:O2S<3!'#m$;O2S<!sq$R!'%7$6!'RY&Q12f!sZ':f;O!s}$8!&6{+2Q6sf9!#900!s+D!%V6Of0Q;o!#A]12!#8[$<5Q1Dp+01l!#A^-cO2S<6p+01n!#@f-21!&$K$S<7fCf1f4f@fAf?f>p+01S!%hJ/!,16/!s+$!#GB:!#F::!#q%&!#@b$!#@$$!#?H$!#>o$!#>,$!#=MF;lQ;mQ;nQ!#<2QQ!#;p';rQ;tO3S<8!#::'!#;Z2xQ!sC-!#;48x!&s}-3wQ3x!#:F&x!#:QB!#9[D!#7{D!#6^D!#61D!#7$E!&f;,!#6[i!#6M+pQ;~!#6?y2BQ7H!wI$!#69/~!&o9RB!&^03!,=$$!+3d-S<9!#5\~!#5\3!#5G15!#5G0!#5>$5!#4b$!#5>2!#55$5!#4z$!#52$<!%vX&f6!#L8%!,7F,!$4l$!#4s|!#4^,<6Q<7fCp+01n!#4;-O!#3v$!#46qO4i2}2A!#fS$}i2~2D!$,$$~!$7G%!#R0$KO!$W,&!#OT%^!vB&!$s|-;!,#,$2g01dK!$8r$53p+01_Q;O!s=%g!s5'f4!#{G&!#:+$;O!#7$$:g01eK!$]N+<!,U5$Q<:!sI&!sA$9Q;O!sA&2Q<:Q1CO!#Pv:TO2S<;Q3rO2S<<O2S<=!y<&4Q<<O3S<>eS<?Q<>!#gV,L!#P`+<@O2S<A!sZ&@Q<@O3S<BeS<CQ<B!#g\2_!#Tq-a!#Tq2!&UY'S<DO2S<E!#fy-<DO3S<FeS<GQ<F!#8b;!#e>5dO2S<H!#_@+;:O!#rM2p+01mfJO2S<IO2S<J!#O81<K!#eU5nfKO2S<L!#OE3<M!#_K5<LO2S<N!#OF1<O!tt'hO2S<P!tt-@!tt4!vE&oO2S<QO2S<!'471S<S!#em720O2S<T!tv5U!tv7!$ND0!sN$VQ9uQ!#e&%S<W!tp'FO2Q6_!s4&!ym1cO2Q;!&4z,S<X!s/'Y!uh'mO2S<!'V&+Q;!'}E1!#eG5dO3S<!#fW4<\!#f#AeO3S<]!uw5^!uw7]O2S<_!uz3`!#f06qO2S<a!u9-I!w{5!#et7h!{M%b!uA5c!#f\Gi!sf%!$$z3S<e!uI7!{i$f!uI3g!#fe88O2S<h!#fh/9!uM1p+02:!u15i!#fu2!+{43S<j!#fx8;O2S<k!to3l!#f~/XO2S<m!#Yx+Y!tc1fZ!t`5n!#Z#/[!t]5o!#Z#5!{K$p!tZ3q!#<G+!+L3U!&w@VoQ2!+n%,Q<9!%hGD!#V-FHQ!#QY%oO3S<r!#@v'!sa?<rQ!+{_V!#@M$!#?{,!#;y&!'o+$<s!%,S$9f!$p=$R!,l9-!+{k8Q35!'oP'<!,vO%<t!+{oC!#L<->f[!se%ufP!zc%L!#l<~!#l<q3Q!#<{$!#<M$!#;RL<HQ<KQ<MQ<OQ<PQ<SQ<UQ<VQ<WQ<YQ<ZQ<\Q<^Q!#5=1<aQ<cQ<eQ!#321<hQ<iQ<jQ!}Y+<mQ<nQ<oQ!|7K!#GuA!#YZ+o!zq-h!#I}/!z?VH!$qr$1RQ<sQ1;!z7$!+[k&!$S;%!yT4fPQ<u!#4S$!&9:d!y>~!y>06!{:&Vi302P!tP$30i312P!tb$3!%+:'3p!$&p$uO2f1O3g01eeS<v!vO'!$|\MPO2S<w!$|_;p+01RQ!t$,!%#?+p!#s&&9!s0$!&p32!tB?OO2S<x!tB%!-0bA!t4%6!tg,g01f?S<y!s]:+01RO5S<zQ52!ty0R!ty+R!tyONO2Q<z!twJRO6O!w`$N!vM-!#5\%Q:HQ!%hb0p+01TO3S<{O2S<!%I/%<|!#A?5!sL$}!#5V$!#L1$!u%0!{q$!tpIUO!&zl&!|b$2Q!vg?VO5!%'J/!&g''9!#7C,!t}6WO3!#u$1WO2!us6WO3S=0O2S=!%;F,!#L4%1R!s%%!u3'!#sl41!%nX$53g01g]S=2!t<0!tm%=!#{I$2Q!+|L$!s:%!#3='!yi&!$=9$=!$_a%!v;,1!v;@U!v;ZV!v;%;X!v/6VO3S=4O2S=5!v/23!v/GV!v/&Q!v&-V!v&,4!v&65!v&7!yu33f2!yuJV!{g$!#CM$=6Q=3!sq34f3!sqJW!sq,g01i!}p$Uf!,<G$4f0n211100001!%EW+!#DS,!$\2$!--T$0Q<~Q=6!#?O,1!s+$gf0Q<x!xS@SO5S=7Q!&:D$!sB%!~55f!{%$!$dm%=8Q!}`%!tO$OQ!&;#'a!s_5!sx&O2S=!%F'%=9!$%%-!#UQ7SO2S=:Q3qO2S=!+Zx+3Q=;O3S=<eQ=!+Zx&!s|%!sE$?Q=9O3S==eQ==!sE&;MO!$:W,]Q;MO3S=>eQ=>!$#=;EO3S=?!s^/_Q=?O3S=@eQ=@!$#7/!%lP&S=A!sW/bQ=AO3S=BeQ=B!$#1/T!$#15GO3O2S=C!sh/eQ=CO3S=DeQ=D!$#';HO3S=E!s^/gQ=!u6$FeQ=F!#Vr6cO!$71-dO!#Kp&!$<-/!$712<!$6k@!#W</1!$P~':!,}:/:h!t:,B!t:?Q!t:A!+[:1Q6up+01kQ<N!yv%!#;Q$!+v=%!#Y@1ofL!#5_$G!sE+!#?M$m!#HW/0fM!sM%!$:{0000!#Elv!$r%B!s%-!&S,:7!$$2,=!+$1Y!$#>'!+T#-;!s=&7@f;!$#U/!s4-!'`92!sW%?!sI0!s2:!$$u;4!t]'e!sU2!%$1&5i!tj+!t?&B!t3=!%$+~!%$+F!&SV'6iO1O2S=!'Rp3!%#RI!tr~!${#'=IO!%&']5Q15Q;v!']9%=J!#|U,!ts`=IQ4[!+|>6!#W}O!$~t9=!+X>B!&k;$!+VG'!%%;bpQ!+6q-!uBZ!t1A?Q2@Q=!-GkH=I!$%I0!uTb!xw+kO1O2!w}$`!uaa;x!x$;>!,JCc!%-j-5o!'Tv-!w^}!+25'2pO3S=K!wlIK!wlR!&pP[!u8G!&_X'!'a[F!&^q-!tA9!,]VF!us0!$1-0!#z\v!s+$!-W+$!&<O$c!s+$!&r3&B!%0TF!s%/tQ!,e%&f;!#A52t!#b#+4!#{9$Q7[!sI1HQ10f:!%12$3!%12&>!%12$!&sA%9!&s+$!#HP&!$ak%!-/n$f=!&rR$!so&=!&a:$1Q3p!'W&$2!t&%;!+3q+1!%l<-f>f:O2S=!,xV%=L!#|o&!uF$>!tC4<O2!+nb$!s9,?O2S=M!#J=-f=f>O2S=!#C?%=N!'ZH$!un/!s+h!&brT!'Wc4!%2s69p+02;!#mA+>!v1%!%2~820O2S=OO2Q<uQ<pf[!#IE50O3!sy%!s]-_O2!&d30+02>!#Nf&=Of2fCfKf\fbfef}p+02:p+02Dp+02Hp+02ip+02j!%3c%!+5M$!#a\~!#a\3i32!$gU%4pB213!$$?$!%$8T!#Vd4SO3S=Pf`O6!#Ve5!sC$Qf_O6Q5!{[&Q=7Q=7!#WwE<}Q<!%~j,!sb$<w!#WDFT!#WD5TO2S=R!#uF&!&$r$!#WG/!t:+!#WG,!#R<&7O2!#TH4!#Z-SUO3S=S!$%W$f1O2S=T!uU2!#aG0QO2S=U!ugGU!ug6UO2S=VQ!,j>$!#Z$/T!u_5!s-$!#VA%!#Ry5BO3!uiG=SQ<@!uI2!u76f1!t{&V!,5/$=W!wP2@O2S=XO2S=Y!tu=p!#X8'!tdAf1!tcHQ9iO2S=ZQ!t\$!tG?Q3hQ:DQ=:O2!tM>!$Yq$S=[!tA3=ZQ53f1!uq$!un';!z\$\!tB7g01jh!wV&!%u%-!'$C%5!#7m%!t\$!tm+=9Q9?Q<!#5k%Q=9O2S=]!uw%!vODp+01dfA!vQ'S=^!z\8RO2!vc5:]O!%}x$!x=,!sp%S=_!uT:lM!+^l$4O2S=`f?Q;N!xI%!#tvp!#WF$lQ=GO2S=a!#WI+!&Dn%1CQ=!#;q&!#W5&nQ<!$zz3S=b!$mW1bO2Q6^f>O3S=cQ<X!#Ym%;HO2S=d!#?<+<[!#=@&Q!$+l/!s{$e!$,wAfO3S=f!$$-3=g!$'T5=fO!$0p2=h!$,t5;IO2S=i!tp-!%/I+!$+;/!tp$j!$,N<:BO2S=k!tl5l!tl7k!tl5m!$,?8!zu$n!$,?/!$6Y+!$+</!tp$o!$,52<!t`5p!$,58<!tb5q!$,2/YO2S=r!$,2+Z!tV,p!tV3s!$,'/\!tS5t!$,'5\O2S=u!tS3v!#FS%!+bLU!#Js9D!#O&:3!#O&0o!#I9G!&mC'1Q2R!,|i$L!#Cw3!&l{$f\p+02?O2f\ff!#{o~!#{o>!#A-ZS=w!#4>q=aQ=bQ!#37$=dQ=eQ=gQ!}]2=iQ=jQ=lQ!|/2=nQ=oQ=pQ!zc+=rQ=sQ=tQ=v!%-06\O!wE'ff!$-J~!$-J>!#EI[3if?f4Q=w!$-Zs!wJ}1!}l9n!$-]T2pQ3a!$-RO!#=s&H!$-I&f1Q4o!$-;2f0!}G+!si$!x~~!x~r!#r=,1Rf?Q;N!$x;+p+01c!#@i&!#=x&!%-u$!sA&3Q17!$ye%!#?j%!#Dw%Rf@Q;QO2f0O!vy%Vg01n!$yd&9?!sM%3rO2Q=`O!&_r&53Q:[Q;RO2f5!#y;&!sA,9fQ;OO2f4!sV+!sn%bQ;TO2Q3hf@f5O2S=x!#yw,nQ!sI$f!t@%f4Q<=!{[$A!{[$E!{[$]!{[$a!{[$e!{[$i!{[~!{[l!#:IR!'%B/6B!#:1%!/+h$2OQ2PO4S=!y-%!{uD1Q2RQ!'$R&1LQ6C!#<[/!{}+!#5}$!#:B~!#:Byp+01`!yC~!yC~!yCOt!#@2+!-s0%!xpN!#LY$!#T'$zO2Q!-rh6f0Q=ufQfT!xo~!xoxO7f2O4!'zD1!#Q7&!#6/&Q=xQ!#Px2!sW1^!sW,cQ1RQ3hfAf6O2Q!#O%0!#PUFe!'{`$O!#X0:S!#PR6;3!#5q$B!#dY%!#PY,!st'!u2-f!tQBf!+=i&O!$']/!uN%Cf8!t/1C!t/,!sz&!/Hw'!sz-g!'z~$!sz1f!sz&Df9!sz%!sZ&!sR+!#^0A:bO2S={!vJ<W!vJ7!#ZI4JO!v]&F!#gB%!uT$4X!vV7!+2U+!tF/p+01i!uC&Gf<!si%4Q4!&\?$3!$B@2!#X?'<!u1<Z!u1IM!u1'If>!u1,5d!u11f5!$Af-!+:8'Q:e!tN<Y!tNIL!tN'H!+,n%35f5Q5!-[X%f!,_n&9!%KH+=Q9xO3S=|eQ=!,ID+!$?5-^!%`T-=}!s`+IQ=}O3S=~eQ=~!$cL2h!$cL-jQ:!$Z'$>0!wh/gQ>0O3S>1eQ>1!$5[;OO3S>!xH2>2O3S>3eQ>3!$5[/o!$0E%]!v96PO!$Rq$>!%K@/lQ>4O3S>5eQ>!%K@<QO3S>!%K@-20Q>6O3S>7eQ>7!%_t:23f!&F,%!#qM+p+024fQ!s=%!$e7225!'vZ$O!$4C<!sN%6fSO2S>!%VTEQ>!$n60!$5k+!$d%'5!tr3!s>&6!ts6!sA&7!ttD!sO&8O2S>!%EqEQ>!%Eo5u!vK$!v?0!&4p%O!$6_+2!+zD,!sO-8fU!sO/!#^M$26!sJ09f!-^B%!u@2!#^[0jO2Q:<fFO3Q:=!st&!$>d0kO!%Ue&V!st/!w-&!#^H4k!#7C$!w7'!sG5lO!&>LDmO3!wI@!sX5nO3S>:!wRG:!yI5!&>CKo!w='!yf-!sO,=!$q8%!$f~D21O2S>;O!z#D!sc8!s\$S><!udG!#^x3!#`Y8AO!%NY0B!u>1p+02C!tz?p+02D!t^E!sM$!t`4!#`W-a!tW-f!%lA1f!%l4?f!%l#EfdO2S>=!tN1!$$,N!s%'!$>a;=O3!&>3R!$=%/!&=c&7Cf>!$=%/4!$<v0A!sE/!sQ22!t$8>!s6'4Q10f>O2!s\26Q7?!$>j56df5!t8-3!$>M2!tU2!s=%@!t&1!$>X~!$>XO7KO!}0$>!$<iU!,<2'!$?&~!$?&L!uJ%:?O2S>?Q>>!$?5`;w!&B2,!$?,c4Z!#^_+43Q;|!$8<b7U!$7\AJ!xU,7JO2S>@!$<UL!$7E[!y]-!sS?>>!sS$?!t`~!%IC3!+xY$!tm'!#mi9A!$=mc>!$<W,>!tM+jO2S>A!%6nh!zf/8A!+|#L!xC]A!vTBB!-d`i!za+!}gI!+oo+pO!%;+,!s+/2BQ3`O3!&F{$!}'-!$=V~!$=V9d!s+$ei335__x14pB0133!s;$!$=q[!s%+!#>]&<O2Q8>!#>N0!$=z,;!+V}&9Q1Cf@!#>x2!#Q?$;f3!$=d$R!%:j&!#Iu$3Q11fAQ12f?!$>i%11Q=M!s7%!+o0/Cf?!+Xt&2!+pN$=!+q6/?O!$=M2>!$=M4!-:Z'Q1R!%Ie%!#Rp&f:f<!+^a%35f>!$=T$O!&HmV!s+/!$=Df!+n%,3!#n{$!$=V;D!#D-+!+Rm%!$=V99O2S>BO2!#L:/Gfd!s[$>Bfdp!$<f&G!'zT7>=fQQ3hfdfYO2!#S05hO3p+035!$4['2fCfLfefnp+02Cp+02Mp+032p+033!$=g~!$=g@p!#bG>!#bA<4O4i342Em!}#$4i352H!s2%!'1A%!'0=/!s/&!}A$V!s+$o!sL7124000i361e!te$6!#cH7!$5Y/3hf@Q;U!w|$!#cU2e!seGQ<@Q9?Q;SQ=!#^Z$!sn753Q3hQ:HQ<!|?$8O2g0203!$j/+Q<;!#z2~!#z2n!&H0_s!#;VZDQ!,zq/!,y[\=z!#5;11!+vu%!,yFFBQ>;!wx&fcp+02k!,y?_!#{<~!#{<:!$%0~!$%0q!$3sUo!yv,!$3?C!t1$T!$3/1f0!#\B,21O2fMO!$$g~!$$guO5O6i372C!sH$37!$H[-SO2g02!$z'+!'82'2HKp!$CT+6O6!#qMFbQ=!+rM%!#>T'!$M/G2CO!$JF&R!$EV/!$DJ$!#6:0!$O:%!$K34SO3faO6Q!$O>$O4!%2g&!#Tu$i382Hq!ux$8i392E3!s2$9i3:3!&\N%3!xA%~i3;2D3pB013;i3<2D!tL$3<!#:#G~!sL+1!sL52!sL$2120i3=2L!ws$3=i3>2_H!t2$>i3?1L!s1$?!t=?!%57$@3Lj'!sj$@!t&,3@i3A2J!yC$3Ai3B2J5!sw$Bi3C2J!#FP$C!uBCi3D2J!uz%D!uH?!un'3A!sLCi3E2J1!sR$E!sR=i3F1a!u1$Fi3G2LJ!sW$G!v;%!vyCi3H2Ed!sd$Hi3I2Ec!s2$Ii3J2En!s2$J!w,'K2EP!s2$K!v%EL4Elay!sT$L!w\A3F!sZ$h!s+$i!s+$!,-7$kf>f0f:f6f2f1O:i3M3Egg!sY$M!sY/!yzHj!wXG2k!sLHl!sL7!#Ao$!tl$!&aX$}i3N2A!x+%N!vOEO2P!um$3O!sREP2L!sR%P!sREQ2H!sR%Q!vFHf!sL7!uR/i3R2Ht!s2$Ri3S2H!%>b$Si3T2GS!s2$Ti3U2E!wp%Ui3V1!sU%Vi3W1!sT%Wi3X2UB!s2$Xi3Y1u!s1$Yi3Z2Hy!s2$ZpB2123i3[1!zQ%[i3\2N!}N%\i3]2N!}N%]!uzE^2N!}N%^!}$E_2N!#4j$_!sRE`2N!xN%`!|uA3Fi3a2LI!sR$ap!}OJb2L!vb%bi3c1R!s]$ci3d1N!s1$d!unEe2Hg!sR$e!xjHA!{>G3>i3f2M!}8$3f!s~?!u<%g2N!xb%gi3h2G!s2%hi3i2R!#7r$ii3j2Hx!sv$!~W%4o").
Qed.

  (* [comment removed for export] *)
  Theorem coverage : forall i, table <= i < table + used (NZ - 1) ->
    In i (map fst (trips_writes NZ)).
  Proof.
    intros i Hi. pose proof (root_range wl HW HL root Hroot HM1) as RR. pose proof (NZ_pos wl HW HL HM1) as NP.
    set (x := i - table). replace i with (table + x) by lia.
    assert (CASES : (exists k v, 0 <= k < NZ /\ In (table + x, v) (fill_writes k)) \/
                    (exists k v, 0 <= k < NZ /\ In (table + x, v) (link_writes k))).
    { destruct (Z.lt_ge_cases x (2 ^ root)) as [LT|GE].
      - destruct (Z.lt_ge_cases (rev root x * GR) (TM root)).
        + left. apply cover_root_short; lia.
        + right. apply cover_root_link; lia.
      - left. apply cover_sub. lia. }
    destruct CASES as [[k [v [Hk Hin]]]|[k [v [Hk Hin]]]];
      (eapply in_map_fst; apply (In_trips_writes NZ); [lia|]; exists k; split; [exact Hk|]; apply In_trip_writes); [left|right]; exact Hin.
  Qed.

  (* [comment removed for export] *)
  Lemma hf_NZ_complete : hf NZ = 0.
  Proof.
    pose proof (NZ_pos wl HW HL HM1) as NP. rewrite (hf_N wl HW HL) by lia.
    pose proof (Apos_last wl HW HL HM1) as AL. pose proof (code_mul wl HW HL (NZ - 1) ltac:(lia)) as CM.
    rewrite (len_at_last wl HW HL HM1) in *. rewrite Z.sub_diag in *. change (2 ^ 0) with 1 in *.
    destruct (Z.ltb_spec (code (NZ - 1) + 1) (2 ^ MAXL)); [lia|reflexivity].
  Qed.
End Cover.
