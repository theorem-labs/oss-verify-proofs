(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import DeflateState.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Trees.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import FillWinModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import TreeModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import BuildTreeModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import GenBitlenModel.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeZ.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeB1.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeB2.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeB3.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_RefDeflSafeB4 () := KReplay.lz_vm "##]CI47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only1Z6ZIface4parrI:!t+s=RefDeflSafeB45Tail23L2I00!u^,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!v=?1!s`>t!s`@2!sD=8positive!sKI3!uO82eq!x'~7arr_get!t/~rr_len!v~<3sub!tLu<DeflateState=sd_max_lengthC!yU8no!uzv!{&038ML_range!x{G1!v2~tate8sd_elems!w_=powC!~5~!~5,8L2_bound!tZ<>pow_pos_nonneg!|784True!~a>:pow!sf&K!sf19Datatypes4list02I4!sj&9micromega:ZM!s1';!t#%!v,$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!u@<3nat!sEC1!u2N1!vRB1I!sFA!vF76VarMap1t03!sD@1!sD@!wt7!sD,!tF75Tauto8GFormula08I!w5C7!sQ'0C!su;5eKind!u|=uni!t\?4kind!u`8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp2!zO=!v>%!uvG3!sj<6option!|v8!tW24!uII5!x]<8B!t^&!sH6!|R-CZ!sT$Checker_soundK!#=}:!|R>bool00K!sFA1!tZA=!tZ0!sR6!|D&4fi!#71=3add!wlF7!w#I!z<F!#AM85False00!#:@~!#:@+5l2_ml!v2=mu!sC=6eq_dec!u<26Specif7sum!xJ%!#>-t>GenBitlenModel6bl_adj!u;=eqb!#AR78eq_ind_r!#DS{3arr!#EX~r_s!#Fa}6wrap16C!}S<andb!uU~rr_inb!xF=le!sC?t!xc96!xc%!s_<8eqb_sp!{>4!um,7reflect!#Bq=8le!skB8BoolSpec!sl@t!sl%!#5uA!#B]K4!#4C=3Pol!#AC-!#Ox53!xZ|9!z$%_id!#65D7!tr>N02!tr|;!#OW%!}%~!t3&get!t3y!#6719!#67$_eq!yWK5!sOK7!x6E5!uV~!uV1lt!#<;~!#<;+3adj".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).



(* [comment removed for export] *)
Lemma find_ge : forall f X b j, b - Z.of_nat f < j <= b -> bl_count_get X j <> 0 -> j <= gen_bitlen_find f X b.
Proof.
  induction f as [|f IH]; intros X b j Hj Hz; cbn [gen_bitlen_find]; [lia|].
  destruct (Z.eqb_spec (bl_count_get X b) 0) as [E0|N0]; [|lia].
  destruct (Z.eq_dec j b) as [->|N]; [congruence|]. apply IH; [lia | exact Hz].
Qed.

Lemma find_le : forall f X b, gen_bitlen_find f X b <= b.
Proof. induction f as [|f IH]; intros X b; cbn [gen_bitlen_find]; [lia|]. destruct (_ =? 0); [pose proof (IH X (b - 1)); lia | lia]. Qed.

Lemma find_nz : forall f X b, b - Z.of_nat f < gen_bitlen_find f X b -> bl_count_get X (gen_bitlen_find f X b) <> 0.
Proof.
  induction f as [|f IH]; intros X b H; cbn [gen_bitlen_find] in *; [lia|].
  destruct (Z.eqb_spec (bl_count_get X b) 0) as [E0|N0]; [|exact N0]. apply IH. lia.
Qed.

Section Tail2.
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
Local Notation HM := (HM L).
Local Notation C := (C t L HPf).
Local Notation leafb := (leafb t HPf).
Local Notation nd := (nd HPf).
Local Notation cntL := (cntL t L HPf).
Local Notation NI := (NI t L HPf 573).
Hypothesis HR : heap_result t FC2 DL2 L mc FCf DLf HPf DPf.

(* [comment removed for export] *)
Definition nleaf (h : Z) : Z := zsum (fun i => zind (leafb i)) (HM + 1) (Z.to_nat (h - HM - 1)).

Lemma nleaf_bound : forall h, 0 <= nleaf h <= Z.of_nat (Z.to_nat (h - HM - 1)).
Proof.
  intros h. unfold nleaf. induction (Z.to_nat (h - HM - 1)) as [|n IH]; [cbn; lia|].
  rewrite zsum_snoc. pose proof (zind_le1 (leafb (HM + 1 + Z.of_nat n))). lia.
Qed.

(* [comment removed for export] *)
Lemma cnt_total : zsum cntL 0 16 = nleaf 573.
Proof.
  pose proof (HM_range _ _ _ _ _ _ _ _ _ HR). pose proof (ML_range t _ _ _ _ _ _ _ _ HR).
  unfold cntL, nleaf. replace (Z.to_nat (573 - HM - 1)) with (Z.to_nat (572 - HM)) by lia. rewrite (zsum_swap (fun b p => w_cnt t L HPf b p)).
  apply zsum_ext. intros p Hp. unfold w_cnt.
  destruct (leafb p) eqn:Lp; cbn [andb].
  - pose proof (C_range _ _ _ _ _ _ _ _ _ HR p ltac:(unfold tail; lia)). pose proof (C_pos _ _ _ _ _ _ _ _ _ HR p ltac:(lia)).
    rewrite (zsum_single (fun b => zind (C p =? b)) 0 16 (C p)); [rewrite Z.eqb_refl; reflexivity | lia |].
    intros b Hb Nb. replace (C p =? b) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
  - apply zsum_0. intros; reflexivity.
Qed.

Lemma cntL_nonneg : forall b, 0 <= cntL b.
Proof. intros b. unfold cntL. apply zsum_nonneg. intros i Hi. unfold w_cnt. apply (proj1 (zind_le1 _)). Qed.

Lemma cntL_zero : forall b, (b <= 0 \/ ML < b) -> cntL b = 0.
Proof.
  intros b Hb. pose proof (HM_range _ _ _ _ _ _ _ _ _ HR). unfold cntL. apply zsum_0. intros i Hi. unfold w_cnt.
  destruct (leafb i); cbn [andb]; [|reflexivity].
  pose proof (C_range _ _ _ _ _ _ _ _ _ HR i ltac:(unfold tail; lia)). pose proof (C_pos _ _ _ _ _ _ _ _ _ HR i ltac:(lia)).
  replace (C i =? b) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Record L2I (c : Z -> Z) (ovf : Z) : Prop := {
  l2_nn : forall b, 0 <= b < 16 -> 0 <= c b;
  l2_z0 : c 0 = 0;
  l2_hi : forall b, ML < b < 16 -> c b = 0;
  l2_kr : 2 * KR t c = 2 ^ (ML + 1) + ovf;
  l2_tot : zsum c 0 16 = nleaf 573;
  l2_ml : 0 < ovf -> ovf + 2 <= 2 * c ML;
  l2_ovf : 0 <= ovf }.

Lemma L2_init : L2I cntL (2 * NI).
Proof.
  pose proof (ML_range t _ _ _ _ _ _ _ _ HR) as RML.
  constructor.
  - intros b _. apply cntL_nonneg.
  - apply cntL_zero. lia.
  - intros b Hb. apply cntL_zero. lia.
  - pose proof (kraft_identity _ _ _ _ _ _ _ _ _ HR) as K. replace (2 ^ (ML + 1)) with (2 * 2 ^ ML) by (rewrite Z.pow_add_r by lia; change (2 ^ 1) with 2; lia). lia.
  - apply cnt_total.
  - intros P. pose proof (capped_leaf_surplus _ _ _ _ _ _ _ _ _ HR ltac:(lia)). lia.
  - unfold RefDeflSafeB3.NI. pose proof (zsum_nonneg (fun i => zind (negb (leafb i) && (C i =? ML))) (HM + 1) (Z.to_nat (573 - HM - 1)) ltac:(intros; apply (proj1 (zind_le1 _)))). lia.
Qed.

(* [comment removed for export] *)
Lemma L2_bound : forall c ovf b, L2I c ovf -> 0 <= b < 16 -> 0 <= c b <= 572.
Proof.
  intros c ovf b HI Hb. destruct HI as [NN _ _ _ TOT _ _].
  pose proof (nleaf_bound 573) as NB. pose proof (HM_range _ _ _ _ _ _ _ _ _ HR).
  split; [apply NN; exact Hb|].
  pose proof (zsum_ge_point c 0 16 b ltac:(intros; apply NN; lia) ltac:(lia)). lia.
Qed.

(* [comment removed for export] *)
Lemma L2_find : forall c ovf, L2I c ovf -> 0 < ovf -> exists r, 1 <= r <= ML - 1 /\ c r <> 0.
Proof.
  intros c ovf HI Hovf. pose proof (ML_range t _ _ _ _ _ _ _ _ HR) as RML. pose proof (E_range t) as RE.
  destruct (Z_lt_le_dec 0 (zsum (fun b => zind (negb (c b =? 0))) 1 (Z.to_nat (ML - 1)))) as [P|P].
  - destruct (zsum_pos_has _ _ _ P) as (r & Hr & Pr & _). exists r. split; [lia|].
    apply Bool.negb_true_iff in Pr. apply Z.eqb_neq in Pr. exact Pr.
  - exfalso. destruct HI as [NN Z0 HI0 KRE TOT MLc OV].
    (* [comment removed for export] *)
    assert (ALL0 : forall b, 1 <= b <= ML - 1 -> c b = 0).
    { intros b Hb. destruct (Z.eq_dec (c b) 0) as [|Nz]; [assumption|]. exfalso.
      pose proof (zsum_ind_ge1 (fun b => negb (c b =? 0)) 1 (Z.to_nat (ML - 1)) b ltac:(lia)
                    ltac:(apply Bool.negb_true_iff; apply Z.eqb_neq; exact Nz)). lia. }
    assert (KRv : KR t c = c ML).
    { unfold KR. rewrite (zsum_single (fun b => c b * 2 ^ (ML - b)) 0 16 ML); [rewrite Z.sub_diag; change (2 ^ 0) with 1; lia | lia |].
      intros b Hb Nb. destruct (Z_lt_le_dec ML b) as [A|A].
      - rewrite (Z.pow_neg_r 2 (ML - b)) by lia. lia.
      - destruct (Z.eq_dec b 0) as [->|]; [rewrite Z0; lia|]. rewrite ALL0 by lia. lia. }
    pose proof (L2_bound c ovf ML ltac:(constructor; assumption) ltac:(lia)) as [_ CB].
    (* [comment removed for export] *)
    pose proof (nleaf_bound 573) as NB. pose proof (HM_range _ _ _ _ _ _ _ _ _ HR) as RHM. pose proof (hr_L _ _ _ _ _ _ _ _ _ HR) as RL.
    assert (c ML <= nleaf 573).
    { rewrite <- TOT. apply (zsum_ge_point c 0 16 ML); [intros; apply NN; lia | lia]. }
    assert (P2 : 2 ^ (ML + 1) = 2 * 2 ^ ML) by (rewrite Z.pow_add_r by lia; change (2 ^ 1) with 2; lia).
    assert (nleaf 573 < 2 ^ ML); [| lia].
    unfold RefDeflSafeB3.HM in NB, RHM. destruct t; cbn in RE, NB, RL |- *; unfold L_CODES, D_CODES, BL_CODES, MAX_BITS, MAX_BL_BITS in *; cbn; lia.
Qed.

(* [comment removed for export] *)
Definition adj (c : Z -> Z) (r : Z) : Z -> Z :=
  fun b => if b =? ML then (if r + 1 =? ML then c ML + 1 else c ML - 1)
           else if b =? r + 1 then c (r + 1) + 2
           else if b =? r then c r - 1
           else c b.

Lemma L2_step : forall c ovf r, L2I c ovf -> 2 <= ovf -> 1 <= r <= ML - 1 -> c r <> 0 -> L2I (adj c r) (ovf - 2).
Proof.
  intros c ovf r HI Hovf Hr Hcr. pose proof (ML_range t _ _ _ _ _ _ _ _ HR) as RML.
  destruct HI as [NN Z0 HI0 KRE TOT MLc OV].
  pose proof (NN r ltac:(lia)) as Nr. pose proof (NN (r + 1) ltac:(lia)) as Nr1. pose proof (NN ML ltac:(lia)) as NML.
  assert (AML : adj c r ML = (if r + 1 =? ML then c ML + 1 else c ML - 1)) by (unfold adj; rewrite Z.eqb_refl; reflexivity).
  constructor.
  - intros b Hb. unfold adj. destruct (Z.eqb_spec b ML); [destruct (Z.eqb_spec (r + 1) ML); lia|].
    destruct (Z.eqb_spec b (r + 1)); [lia|]. destruct (Z.eqb_spec b r); [lia|]. apply NN. lia.
  - unfold adj. replace (0 =? ML) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (0 =? r + 1) with false by (symmetry; apply Z.eqb_neq; lia). replace (0 =? r) with false by (symmetry; apply Z.eqb_neq; lia). exact Z0.
  - intros b Hb. unfold adj. replace (b =? ML) with false by (symmetry; apply Z.eqb_neq; lia).
    replace (b =? r + 1) with false by (symmetry; apply Z.eqb_neq; lia). replace (b =? r) with false by (symmetry; apply Z.eqb_neq; lia). apply HI0. lia.
  - (* [comment removed for export] *)
    assert (D : KR t (adj c r) = KR t c - 1); [| lia].
    unfold KR. 
    transitivity (zsum (fun b => c b * 2 ^ (ML - b) + (if b =? ML then (if r + 1 =? ML then 1 else -1) * 1 else if b =? r + 1 then 2 * 2 ^ (ML - (r + 1)) else if b =? r then - (2 ^ (ML - r)) else 0)) 0 16).
    + apply zsum_ext. intros b Hb. unfold adj.
      destruct (Z.eqb_spec b ML) as [->|N1]; [rewrite Z.sub_diag; change (2 ^ 0) with 1; destruct (r + 1 =? ML); lia|].
      destruct (Z.eqb_spec b (r + 1)) as [->|N2]; [lia|].
      destruct (Z.eqb_spec b r) as [->|N3]; [lia|]. lia.
    + rewrite zsum_add.
      assert (P2 : 2 ^ (ML - r) = 2 * 2 ^ (ML - (r + 1))).
      { replace (ML - r) with (ML - (r + 1) + 1) by lia. rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2. lia. }
      destruct (Z.eqb_spec (r + 1) ML) as [Er|Nr'].
      * (* [comment removed for export] *)
        rewrite (zsum_two (fun b => if b =? ML then 1 * 1 else if b =? r + 1 then 2 * 2 ^ (ML - (r + 1)) else if b =? r then - 2 ^ (ML - r) else 0) 0 16 ML r); try lia.
        -- rewrite Z.eqb_refl. replace (r =? ML) with false by (symmetry; apply Z.eqb_neq; lia).
           replace (r =? r + 1) with false by (symmetry; apply Z.eqb_neq; lia). rewrite Z.eqb_refl.
           rewrite P2. rewrite <- Er. rewrite Z.sub_diag. change (2 ^ 0) with 1. lia.
        -- intros i Hi N1 N2. replace (i =? ML) with false by (symmetry; apply Z.eqb_neq; lia).
           replace (i =? r + 1) with false by (symmetry; apply Z.eqb_neq; lia). replace (i =? r) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
      * assert (T3 : zsum (fun b => if b =? ML then -1 * 1 else if b =? r + 1 then 2 * 2 ^ (ML - (r + 1)) else if b =? r then - 2 ^ (ML - r) else 0) 0 16 = -1).
        { (* [comment removed for export] *)
          transitivity (zsum (fun b => (if b =? ML then -1 else 0) + (if b =? r + 1 then 2 * 2 ^ (ML - (r + 1)) else if b =? r then - 2 ^ (ML - r) else 0)) 0 16).
          { apply zsum_ext. intros b Hb. destruct (Z.eqb_spec b ML) as [->|]; [|lia].
            replace (ML =? r + 1) with false by (symmetry; apply Z.eqb_neq; lia). replace (ML =? r) with false by (symmetry; apply Z.eqb_neq; lia). lia. }
          rewrite zsum_add. rewrite (zsum_single (fun b => if b =? ML then -1 else 0) 0 16 ML); [| lia | intros i Hi Ni; replace (i =? ML) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity].
          rewrite Z.eqb_refl.
          rewrite (zsum_two (fun b => if b =? r + 1 then 2 * 2 ^ (ML - (r + 1)) else if b =? r then - 2 ^ (ML - r) else 0) 0 16 (r + 1) r); try lia.
          -- rewrite Z.eqb_refl. replace (r =? r + 1) with false by (symmetry; apply Z.eqb_neq; lia). rewrite Z.eqb_refl. lia.
          -- intros i Hi N1 N2. replace (i =? r + 1) with false by (symmetry; apply Z.eqb_neq; lia). replace (i =? r) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. }
        rewrite T3. lia.
  - rewrite <- TOT.
    transitivity (zsum (fun b => c b + (if b =? ML then (if r + 1 =? ML then 1 else -1) else if b =? r + 1 then 2 else if b =? r then -1 else 0)) 0 16).
    + apply zsum_ext. intros b Hb. unfold adj.
      destruct (Z.eqb_spec b ML) as [->|N1]; [destruct (r + 1 =? ML); lia|].
      destruct (Z.eqb_spec b (r + 1)) as [->|N2]; [lia|]. destruct (Z.eqb_spec b r) as [->|N3]; lia.
    + rewrite zsum_add.
      destruct (Z.eqb_spec (r + 1) ML) as [Er|Nr'].
      * rewrite (zsum_two (fun b => if b =? ML then 1 else if b =? r + 1 then 2 else if b =? r then -1 else 0) 0 16 ML r); try lia.
        -- rewrite Z.eqb_refl. replace (r =? ML) with false by (symmetry; apply Z.eqb_neq; lia).
           replace (r =? r + 1) with false by (symmetry; apply Z.eqb_neq; lia). rewrite Z.eqb_refl. lia.
        -- intros i Hi N1 N2. replace (i =? ML) with false by (symmetry; apply Z.eqb_neq; lia).
           replace (i =? r + 1) with false by (symmetry; apply Z.eqb_neq; lia). replace (i =? r) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
      * transitivity (zsum c 0 16 + zsum (fun b => (if b =? ML then -1 else 0) + (if b =? r + 1 then 2 else if b =? r then -1 else 0)) 0 16).
        { f_equal. apply zsum_ext. intros b Hb. destruct (Z.eqb_spec b ML) as [->|]; [|lia].
          replace (ML =? r + 1) with false by (symmetry; apply Z.eqb_neq; lia). replace (ML =? r) with false by (symmetry; apply Z.eqb_neq; lia). lia. }
        rewrite zsum_add. rewrite (zsum_single (fun b => if b =? ML then -1 else 0) 0 16 ML); [| lia | intros i Hi Ni; replace (i =? ML) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity].
        rewrite Z.eqb_refl.
        rewrite (zsum_two (fun b => if b =? r + 1 then 2 else if b =? r then -1 else 0) 0 16 (r + 1) r); try lia.
        -- rewrite Z.eqb_refl. replace (r =? r + 1) with false by (symmetry; apply Z.eqb_neq; lia). rewrite Z.eqb_refl. lia.
        -- intros i Hi N1 N2. replace (i =? r + 1) with false by (symmetry; apply Z.eqb_neq; lia). replace (i =? r) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
  - intros _. specialize (MLc ltac:(lia)). rewrite AML. destruct (r + 1 =? ML); lia.
  - lia.
Qed.

(* [comment removed for export] *)
Local Ltac bool_cases :=
  repeat (first [ match goal with |- context [?x =? ?y] => destruct (Z.eqb_spec x y) end
                | match goal with |- context [?x <=? ?y] => destruct (Z.leb_spec x y) end
                | match goal with |- context [?x <? ?y] => destruct (Z.ltb_spec x y) end ];
          cbn [andb orb negb]); try lia.

Lemma bl_adj_get : forall c ovf BC r, L2I c ovf -> (forall b, 0 <= b < 16 -> arr_get BC b = c b) -> arr_len BC = 16 ->
  1 <= r <= ML - 1 -> c r <> 0 -> 2 <= ovf ->
  forall b, 0 <= b < 16 -> arr_get (bl_adj ML BC r) b = adj c r b.
Proof.
  ltac2:(KReplay.run1z (kr_t_RefDeflSafeB4 ()) [] "#<`@p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap%Bp%Cp%Dp%Ep%Fp%Gp%Hp%Ip'2g0000S10Q10pB1000Q10g000NQ10O1!s3%1lf3f2O2!s4%3XS11g0043S12g004OS13f0O2S14g004mS15f0g005IS16g005gS17Q!s%'g006LS18O1O1S19O1S1:O1S1;O1S1<O2O2S1=g0071S1>!t@%7KS1?Q10f4f1O3f6f1O1O3!t}%i201bpB1120Q!sV'8lS1@Q10f3O2Q1<O3Q11Q12Q16Q18O1f3O2S1AQ12f3g00:MS1Bg00:jS1Cp,1tO1!sP'O2S1DO2O2g00<WS1E!t1%f7f4O1Q13O3O!t#+7Q!uJ'Ff7!vJ$Q!u>$=0p,1tp,3FC2p,3DL2p,1Lp,2mc!s;$f!s;$fp,3HP!s2$Pfp,2HRO:!u+$!t-&g00>YS1GQ1G!t6+HO1S1IQ!u''O2S1J!sT$!u</GQ1H!sU%KO2S1LO2Q!w|$?>S1M!sN%g00@fS1NQ1F!ss0OO2S1P!us$ACS1Qf<f;f9f8g00C2S1R!sV3SQ15Q13Q1FO2S1T!tY$3!sH0U!sH'OO2!x,%!s+%S1V!sT'!sb$Wg00CZS1Xg00D6S1Y!t9/f!xj$0!xj$12HapB0121S1ZQ1WQ1X!so'!t1/!sF$[p-0!w\$0g00DZS1\g00E:S1]g00EfS1^g00FRS1_!sI%G;S1`!s1&dS1aQ!s%$g00HCS1b!vr%cO1S1dO2S1eQ!s^$Q!sY$!sQ$b!uj%f!s9'bO2S1gO3S1hO3g00HbS1i!v|$INS1jQ1]O1!s?$InS1k!s5$g00JNS1l!tT%JlS1m!}M$f1g00KJS1nQ10f!|A$oO4g00KhS1p!sI$g00LFS1qg00LjS1r!s;'MUS1sg00N4S1tQ1tg00NTS1ug00O4S1vQ!sQ&Q1sQ!sG$Q1uQ!s=9g00OXS1w!sB:P<S1x!u0%PgS1y!u{$IO2S1zg00QJS1{g00R1S1|!sA$G!}%+}!uB$RTS1~O7S20Q!t29Q!t,$Q1}Q1{Q!t-&KO2S21O4Q1~O7O7S22g00S4S23!sh7f4O6S24O7g00SXS25Q!|F%q!u|N!tkB!te%!#3U'26!t{$!uh%8O2S27!t{&S28!sqA27Q!vP$T:S29!uo&26O3S2:!uf-;Q!u<+!t}]3O2S2<Q1{Q!tm-=!tmCg00T]S2>!sl'<O2S2?!sf+@O7S2AO8S2BO8g00UD!st,uO2S2Cg00Uff0f2g00VXg00W2S2Dg00WRS2EO2Q1>Q!s6$X2f!{]$Q2EO3dg00X^!u-%f1O3O4S2Fi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1pB0125i264__x2!s4$6i274__p!sB%7!#3K'!#7D,If1O2Q12f1!z?$O2!#;s$!#9j/!sH,Bf2!y#/GO!sS-3!~'$2HQ15f2!v`$!#6#0pB1125!s+$6!s+$7f0Q1P!#5r+<f3f8O5i287__arith!uW$8i296__sat3!s6$9i2:!s6%4!s6$:O5!tQ,<f9O!t}&!s1$!#:}&7Q!#9v%!s%%:O1!s$/S2I!u@%Qf=f<g00Y=S2Jf:!ub/Kf9Q1SQ1VQ1ZQ1[p-0!vm-0Q1\Q1]Q1^!#6I3dO1S2LO2S2MQ1hO3Q1iO2Q!#62'S2NQ!#60%Q1l!s[$!s+%n!#>C%S2Of3Q!#6;%O4S2Pf1Q1oO4S2QQ!#6/%!~To!|J%!~D&9O2S2R!{m+SQ!#4:95O6S2TO7S2UQ!#48X22!t&;6O6S2VO7S2W!t&Bg00YZS2X!ukVRg00Z>S2YQ2<!#4@&6S2Z!uDC!#4ba!w3$g00ZeS2[!#48$!#5n%\!tT&!sfB\Q2>Q!#4W'O7O8!s$%Q2CQ2F!#3H$!#3<$!#33$!#3'$!~{';4__x3!s4$;!#3%$i2<4__p!#3E$<S2]!{N41Q2H!zV%^!#3M/!~[$_Q12f2!#3P&5O2S2`!#EN%4Q13O3g00[HS2a!#Ar%2b!sg$!#FN$Q1Bf4!}%,O2S2cO2S2d!~=+Q2J!sH/S2eO2Q15Q2e!#3v8!#4&<;!#40$!s+$<S2f!#49%2f@f=O1Q2IO!s1'!#4M'=f3f4f8f9O9!#4F$!#4<$!#424=Q2KO1S2gO2Q12Q2gQ!#3e+>f=!sx,:!#3W1!v~$!~w%!~r,!~f$!uc$h!~M[!#<;Vz!#<0/!#=tEQ!#@I'S2iO7!~+;3O6S2jO7!|E+2A!zlH7S2k!vA'!z4-0!#8:$!#At&lO2S2m!#:O$!wU'!vZ$nQ15f1!#=n%o!#H,/!y,%7S2p!#:-15O3!xWA>!#J?+1S2q!x]&q!x]&g00[ef?f>f;!xV/!xS7!xIF!#A0EFO2S2r!w~1!#4K'!#44A2>!s[,!wVC!t;$2Q1F!wD%5!w'&!vq/f0fAf9O2!v^64!vC$Jf>!u#$g00]QS2sQ1Ff?!vm-O2O2f;f=!#<a>!#<$,!#;QD!#:7D!#9UCQ!#8],2B!#6fL!#6^-!#6V$!u@4^Q2`Q2bQ!#5B,f4O2S2tQ15f4!#54_!#51'Cf@!#51&!s1%!{P+@f6f7f;f<!#5172!#7h$Q!#Wn$>f=O3!#5r$O3f<!x9&!#79+u!{S02]Q!#6[,DfA!tP'!s1%!tP+Af7f8f<f=!tPF?Q2uO3fAQ2u!tR$!#6P+!tI1kQ!~149!~18!t,1@!zE,3fB!zR/3f>f9f8!sV2Af9O3fCf9!#Ra%]nQ2JfA!v2/v!#VH,g00^NS2w!sj&!sB/3S2xQ1EQ2xO1O2Q!sJ,JfB!su,!sV0y!sV$yO1!ta/g00^nS2z!un,DfCO3f<O3Q2D!sG%`VS2{f<!tg-!sA%Q2{Q2JfC!u5/|!sL0JfF!#5N/}!ti/BQ!s6/n010!s#$20000!t/+f<Q2|!sq'2|O1!~i$!sE-fC!sr$fFfCO!#]g,fFf<O1!s{1!s4?O3f!#_?%Q!u:/3S2~g00a3S30g00aQS31g00bnS32Q10Q!s+-fEfDg00dOS33Q1B!x`&EfDO3S3!#@:-1S35O4S36Q2JfD!v[-37Q33Q2J!sa'Q37O3S38!ui$O1S39O4S3:!{%,!t7%39!t'1;O4S3<Q3!xV0f0f>!xA'Q2{!#:--!x<1E!t_/=!x<2H!x</3>!x<1!s6/S3?!x?;>Q3=!st'3=O1S3@!#:-$3A!sK-fE!xE%HfE!xE/S3BfHf>!xHAS3C!s73DO3i2=1!#_'$=S3EQ3!#6L$!{I&eoS3FQ2{!{m,=O2S3Gg00fMS3H!xT$!w@,O3O2S3IQ3;!v|%Q3:f=O3S3J!ul21!yk&f0Q!tR%>1z!tR$>S3K!tR/Q!tM%37f=O2Q!t?&6!xp$O2S3L!xT$!t9%6!t9%M!uZ3N!t<+!sy0!uH+>O2S3O!t&'!zw-FfEQ!zr/FfEO3!yj1PO4S3QQ3=!z`0FQ3=O3!z]+RO4!v@2S!za'R!su1Tf!wy2!v<$!v7%!v45fD!v3,!|_%O2Q35!|p+=O3!v&3U!v&4SQ3T!w11=!v0%V!v0'Q!uD$O2Q3R!tm3S3W!t~C1@!wc%O2S3X!wP63OQ3Fg00gnS3Y!#gW13Zg00hKS3[!wt,0O2O2O2S3\!u/03V!s+$!sh$3!zb$]Q3[Q3=!tO'Q!s^%!u=$!vc0E!ue%^!sf+fEO2S3_Q3[fE!sd%fF!sc,P!x{+>O3S3`!v/3a!s73b!s701!v@:!tC%c!v?4!u\8!uQ&!v&,dQ3RQ!tI5e!tID<!t?@d!vJ0!vA&!v7%!tJ'Q3PQ!u{3!tU3f!tUBfGfDO1Q!y2:Q3ZQ!xo-!#KF$3gO2S3hO2S3i!v@>!#C{%O2S3j!uB=!sL-k!}O%f!#f2-3lO1S3m!u]Dn!u]DQ37O1S3o!ua4i!~n'3Q2Jf!#KN%3pO1S3q!#3$-!sV'jQ3q!s2'!u%$3BO1!to4S3r!s73s!y$D!tS&Q3o!tT&tO1S3u!v-/v!u65f0!ti-3Q3AO1Q!tL5w!tL<S3x!tO&3t!v<7l!t,+f0!t#6y!uME!y{'!u=,z!t761BQ3!#EM-3{!uN-!#<v&3kf0!x|D|!ta<g00hh!sn$7Q!#:86f0f>O2!#4=+0O2Q3[f0!ze+Q!td:Q3B!teB!tb2!s_%2{f>!t3$!s5'!#3a%Q2JfHf0!vS/!#?`$!s90!t/1Q!#?I2!wN3!}|+0!#Bd/Ff0O3!t%%!sX'f4Q37f0O6!sO&38Q3oO3!so7!#Bb&FO2Q!#Rf$I!sp$2O!#_k$>f8Q3=f1O6!sR&G!sR-Q3@!vs%!s~5!#PU&J!st%Q12!s1%!#WD%!t&&:!#IF%!yK,}f2O6!se,IQ3}O1S3~!#X+$3~!#]c&!tA82m!s]$!#}3%Q1N!#U|%!t@->!u:&!t@+40f3!t@&!#Zt%Q4!#Zu$Q4!#Zv$!s3%!s|1!sJ$!urA!t0%fIO2S41Q12fIQ3l!tX-D!w@&!tX,2f4!ur,!se&H!vZ%HQ1BQ4!#od,O!#[%$iDS43Q2JfI!so/4fB!sD%fS45!xr&!s;$3Q2{!s0%2S46O2!#Ho%J!sc/7fC!{7%!sa+2JfK!sH,fDO3S48!}32f1!#?'+2JfM!sx/9!}<$Q49!}=&S4:O2S4;Q1BQ2JfPQ49O1S4<!#64$4=!sb/>!t0&4;Q4=!~I0Mf!sT$?!~L,M!~L%M!~L,1BfPfM!#4j/4@!|F&NfF!#Ck34A!~SIFQ49O2S4B!~W,49!s:$Q2JQ4<!~U0!s60!~R2!uS&B!uS,2{fF!u@$4@fPfF!#Q#NS4CO3f1!w|,L!un/DfEO3S4EQ43!vZ'F!xR+!s8$3Q4?O2S4GQ2{fNfGO2S4H!xx/fOfHO3S4I!#?T3!xf'Q!t@/J!xf&J!xf+K!xa&TQ4JO1S4L!xa&!yE0N!v4'KQ4M!yw7fQ!xW%Q!s~+O!xZ%TfQ!xZ1!#EH&RfJO3S4Q!vN3R!x]IJQ4JO2S4S!x]-!s:%!x]$L!x]2L!x]CS!uO,2{fJ!uF$4PfTfJ!x]QT!x],fPfIO3S4UQ43!t~+V!x$,!s9$3Q4SO2S4WQ2{fKQ2Jf!#M[-2S4X!x\0LQ2JfS!sH-3S4Y!xi<U!w?/Z!xi&Z!wi+[!xi&XQ4ZO1S4\!xi&]!s]/^!v@'[Q4]!t22fU!xd%U!sy&Q1BfXfU!x_1_!x_&VfNO3S4!#C\24a!x_?S4b!tB%f!xj,Q4ZQ4ZO2S4c!xZ$\!xZ2\!xZ;S4d!ss+!uB+!|f$UO2S4eQ4_fXfN!x_3S4f!xbAg!xb-M!|Z%!uv-hO3S4iQ43!u-,j!#7o+!s:%3Q4cO2S4k!#8L%V!sg/lQ4lO2S4mQ!#8P1W!sL/nQ4nO3S4o!x|<Y!sU/pO2S4q!y#$p!y#+r!y#&\Q4pO1S4s!y#&t!s`/u!y#'rQ4t!y#3YO2S4vQ3[fY!y&-\fY!y&1w!y&&ZfRO3S4x!vp3y!y&Az!y&,JQ4s!t$/{!xq$!s90|!t+3}!#790X!sS/~Q4~O3S50g00jIS51Q13Q!vL$52g00jkS53!#A?$!s<$Q15!v_$3O2Q4qO3S54!w7,Z!t#-55O2S56Q2DQ!sg+2Jf[!sI/7O2S58Q15Q57!$3}$59!#=j5[Q2Jf!}Z/5:!#PU$5;O2S5<!x3&`Q5:O1S5=!x3%5!#`F-5?!sx&5<Q5>!x33]O2S5@Q3[f]!t#&A!x6%`f]!x605!#\:&^fVO3S5!#_w25D!x6@5EQ2JQ5!#?C-5F!wb%!v>'!~&-S5GO2S5HQ!wZ$!ts%I!vk+f]!wS$f]!wR%5@O3S5J!uG&^O2S5K!wB/f_O2S5LQ15f_!w1&M!w11!w+$a!tM/N!v'&O!w#&dQ5NO1S5P!w#&!#<W-5!#TL&5OQ5Q!x,1fa!so&S!vt%dfa!vt1T!vt&bfZO3S5U!vt3V!vtAW!vt$P!sx/X!vt,f`O2S5Yg00kOS5ZQ!uM+[!v;$5!s7'!sT$<Q5NO2Q5OO3S5\!v3&b!t$/!y8'^!v|'5Q2Jfc!sI/_!sI&`!sy'!wB$a!w5/f1!vr&hQ2Jfe!sd/bO1S5c!w%&d!s@/e!sb+5d!w|+f!$+#$S5fQ1Bfhfe!vy1g!vy&ff^O3S5h!vy3i!#88?5j!vy$!uT0k!vy%!um$!tm0l!tW&mQ!$J;$5bO2S5nQ!$J&'2Jff!sW/o!#3U$13!#L>%2Jfg!sF/pO!#x@1S5q!$I\&Y!sW&h!sW/r!$J;+pB0121S5s!$J50!t6$5r!t#0!sN$!#W]$!$#{=!#~|?9!s+$!$4,'rO3S5u!$45$5vQ2YQ!$4;+!#{t?S5wQ!#Sa+BQ3p!uU,Q!#\I$!ud,xO3!#{=$S5yf0fkQ5rO1S5zO1!#x/4!sy&5eQ5kO3ei2?2H!$@a$?f0O1S5{!zj'lO2S5|Q5Z!yo+}!{M%!s6&!sN%feO2Q5fO3S5~Q3[ff!sR%60!{|+fg!s9&!}=%<fgO2S62!{k4flfi!zq063!zq&jfbO3S64!zR26!z8$lQ2Jfi!s]/6O1S67!s8/8!zh&fh!tY&9!zX&66O2S6:!zX0j!s`/;!zX5k!sF/!$#r3S6=!zX3l!sW/>!zX46?!zX66>O2S6@!z[26A!$993!$592!$A,-of3Q2OO4S6Bf1!$A,,6C!$01`!$@^$7!$W&+O2S6D!{D$!{`%R!{X%6E!$4t&6F!$@YC!$?9@Q2YQ6D!su+G!$APZ=Q2TO7S6H!$-^C!$A0V7Q!$A'16I!$/L+VO8O8S6J!$/Q\S6K!xn4>Q10f!~q$!|I0LO3S6!#=n%f2f3O3S6NQ!$?W$5O2S6O!sB&3Q13O3Q!$?+'6Pf8!$0&XS6Q!$#I'1Bfofl!~+1RQ2JfoQ6>O1S6!#O/,S6TO3Q12!sX&2IO2S6Ufefl!s8%fGfKfbfg!$/46!t=&63Q68O3ei2@2H!#]i$@!#cd$2Q1<fhO2S6VQ6:Q6=Q6?Q!|UQ2h!$JR-f3Q6BO4S6W!|RgHO2S6X!{C$!|:,Y!|:gX!su+Z!|:Z!$LHLG!$c|+O2S6[!tI+\!||&]!||w6[!||4^!||4_!||_`!||;5xO3S6!#CN%f1!|m%b!#gO+3O2S6cf5O2Q2b!|^]df!#j{0mfeO3S6eQ!|@$!|2$!|0%l!|2G4!|2%!|+,n200212!#<A$0211000!s'$i2A2b!#>z$Ai2B2b0!s2$B!#>z&i!#>z$!#>t+!sp/1!sp/!sj%!sd0!#J;+!#JG8Q2EQ5SO2Q5TQ!#Iw36!#W6>1S6gQ5X!~f$C2H!#<N$C!~f%5f`!#L[$6hQ5[Q5\Q!#I-'5`Q!#Ha3!#H00!#GS2!tc3!v-%f1Q5{Q5|Q5nQ5qQ5sQ5tQ6`Q!x54ifaO3S6!#Gx$z!#5_-k!#5_$kfh!#5_'lfa!s6%fhfCfGf^fc!xS>5h!wa%S6m!wdyg00l1S6n!wi>o!wiAp!wi%!wc,!tmU!y;&;O2S6qQ!#U$'6qQ5>Q!#T$A6rQ5F!y9$D1H!tS$D!y8&Q5G!y9&sQ5IQ5JQ!#S?'5LQ!#S''5VQ!#Pc%5YQ5Z!#R1&6t!#Fl%a!#GC-aO2Q5SO3S6uQ3[fb!sR&v!#GC+c!s9&w!sX&cO2S6x!zM3g!zB4S6y!z4'15fd!sl&z!z;1KQ!#=&0!yo%!z/-{Q!z2$!y|$h!y~&!y|Fg!~_3!u3&dO2S6|Q!z;;0!xLB6f!y23Q6h!#PR&NO2S6}!#Hx+5]O2S6~!#Hl/5_!#H]370!#H]/5l!#HN371!#P$6lO2S7!#P'273!~/8ef]O3S74!#Qn$5lO1S75!w,-76O3S77Q12fgfd!~9'78f]!s6%fdf?fCfZf_!#7f>o!|G?0!|GK6n!|G%79!|G,79!|GF7:!|G%!|B,!}oO4zQ4{!},$E2e!#C$$E!yO%EQ50O1S7;Q52Q54Q!#a`'58Q!#a;'5EQ1B!#^n07<!};%H!}c@W!s^$!#[X-7=!}s+!#8V<5j!s^$!#X=-7>!s^%m!|q/!$\W:!#Dm$!$wK&Q2hO4!$S[C!#K7V!$XP$!$r^%7?Q2YQ7!$cG'6!#AD+j!$[^I7@!uH'!u}%xQ5x!#J<,f!$[267A!#3i,!#:r&FO2S7!$N#,S7C!vp$!#;5-7DO3fhf?O3!#3p<eQ7>!#3p/S7EQ5|Q5}Q5~Q!#Vd'61Q!#VP'65Q1BQ!#UW/7!#e2$69!#Iz1!x&>!#Iq&!#S>,!s2/!x<w6E!#J#/!x-XGQ!wU-6R!v$$!#N&-7HO3flfC!w:>63Q7F!#DW/Q!#MS0Q!t42eQ!s|G4!s|3!#4mN5i!xv3!#4'N6gQ7=!#9N3!~]>6!t=%f1Q!z+&!#<C,!us2jQ!{,Gh!u5%S7I!u8Zp!u83!sdPrQ7<!#7a/Q!#@rC!#5}+6tQ6uQ!#@B'6wQ!#@-'6y!vF'!#?`1!vC2{!vCHg!xR3Q6|Q!vP;!#?2E!xb66}Q70Q71Q73!tr274Q1BQ!#=M0JO3fdf;!u&7S7K!t7'o!wa?!tuC7:!wa3!#<DR|O3ei2F1n!si$Ff0O1i2G1ri2H1en1!sr$12G!sr%12H111!#3M%Bi2I2r!s~%!$/k&4bQ4d!sx$J2e!#g>$J!#=>&4iO1S7LQ43!#~v%7M!$&}+NfUO3Q4eO2S7NQ2{fOfVO2S7OQ!$'K-PfWO3S7P!u6,!#Fa&4wf\fR!$#g37Q!$#H,QfXO3S7R!#>hA5B!#>XH5T!#>HH5g!#>88!#e_N1Q2OO4!%#c/7S!#\0_!#eG%!%#7'7T!#Y[Y6FO6S7U!#\c_!#:Y%!#ew'7V!#\c~!vr$7!}]+W!tD+X!#\^$7Y!#\^v7W!#\^27Z!#\^1O8S7[!#\`]7\!#\`9f1O3S7]!s5&3Q2J!%2[/7^!#fA-7_!zz&2Jf!$]=,S7`f4O3S7aQ11Q6cf6O2S7bQ2bf9!#MI0c!#]AS7!#M%+7CQ6{!#Pb2?fCfKf^fcO:!#6J4!|x'e!|x$!#Cr/e!#CrD63!#Cb5!}H7!#wjQ!%+k%7fQ2YQ7f!#w\H7g!w{+Q3lQ3l!#w@'7hf0!#`<$!#w<=63!uE$!#BY>\Q!w2-6eQ6RO3S7iQ!#jP/CfGfOfbfg!w5>64!t:3!#BoQ!ws2!#BoQ5T!#BoQ!#7+%!y%&!#?R-!v11j!z=$S7j!z@Vh!uK%S7k!uN9!#?[Cp!uN3!#C,Q5B!#C,Q!#:b+!#C,@!v\&!#C,2gQ!zV$!vA$!#~l>g!x\3Q6|Q!vD\f!xl7!#By/!xA074Q1B!#Y0%!#4|,lO3S7mQ78f]fd!#Y?%;f?fGfZf_!{_?o!wk?!#C7E!wk2!#C7Rw!sd'!#B7'7RO1S7n!#@e@f`fVO1!#@hGfdfZ!sQ'!#@kAfhf^!sQ'!#@n5!%B5G2LO1S7oO2S7pg00lQS7q!$s<$m:!s-&[!w|+rQ2MO3S7s!%B\3!#7O'!#vYD!#SdWX!#Af1tO6S7u!#AkZYO6S7v!sdC!#v{E!#B5E!#wr'7w!t?D!#viC!#u{,!#Byn6Q1{!v|/xQ2V!%9P-!%9x87O6S7yO8S7z!#At${O8S7|!%2-^i2K4__p!$as$K!{,7>!#B1$0!#Aj/}!s>&3Q6LO3S7~!sB,8!sZ,4O3S8!$G#&7`f5O3S8!%:~,5O2S83!%`F$!sY$6!$&=184!$^Q16O2S85f:O2f<!#BU7!s\$6!#BpR!s+$K!#Bs,fkfaO1O3S87Q12fhQ1BQ5r!#6N+O2S88Q!#su/?fCfG!#;{$fOO=!#8l<e!#3L&S89!#8r-!#CBBflfb!#4'%!#`%3!x#7!#CW1!$45a2?Q1{!$&V,8:!~jZ7TO6S8;!sdC!#MyD!#MLD!$3~D!%ENP2V!#4/C!%D|/8<O7Q7yO7S8=!tzDI!~\C8O6S8>!%M=&!%=[_!~K$i2L4__p!sR%L!y[:2Q1<Q6LO2S8?!~R'f2O3S8@!}]-A!sA&4Q7`!}v0!#p_'e!~[%CQ11Q2tf7O2S8D!$k@$f9Q!$mu$6!#@>,8E!%NI&:O2Q84f=!~G7F!~b;!~MG!s+$L!#f},fofe!}N%G!uo$!$ld&6@O2S8H!s:$I!$>j$8I!#Ja07!#Jc'TfgO>!#B+<3!}|'!#K|<!wM7!~08!#kB/Of2!#X|,8Jf1!%Z,/4O2S8Kf5!s5&5O2S8LO4O4S8M!~vC!~IE!#>WD!#>;D!#=DD!#4N@7Q2YQ!#X++8N!~ZZ6\!}i&O!#3Cp8>Q!~n$!~<:9O6S8P!%Lf-!#?wC8N!~e'S8QO8S8R!~sSi2M4__x!s@%Mi2N4__x!sH%N!#374!zW=2Q1<Q7^O2S8S!~i&5f3O3S8T!~k-U!#=|'2e!#3+/V!#3+&Jf!#gx-8Wf7O3S8X!#3d&!#3J$Y!#?#+8O2S8Zf:O2S8[!#3T%<!#3T%8!sp/\!#3T&=!#?R':!#?R2!#[v&8f9O3S8^!#3b=!#3zNM!s+$N!#?U78HQ!#3P&!$9Q&ofeO1Q6e!#3Y'[!#3[%@!#3[<4!#3[5!#WEP!#?y&!#WH[!#M[&!#WKN!#MdO!#@\2!$D?`2RQ2>!#b|+S8_!#59o!#Hb`!||=5f!%s,%8!%bz&3f1O3S8a!{--b!#<{+!#co/8cQ!#G@]87Q!#Fp27!#[m+!#Fp9!#F_4!#m%=!xV8!#:<E_!#:<~!#:<L!#9gD!#9HD!#P|[7xQ8>!#93,!#8i-dO8S8e!s2%f!zRTM!s+$!#8\0!x$95f2!z[&gQ8UQ8VQ8XQ8YQ8[!zO&9!#6p2h!#OD19O2S8if=O2Q!#6}<S8j!s;7k!#7'Rf0!{74kfaO1Q6j!{@+W!{B&?!#6z;5h!#O4+l!#6<9!#d6D!#6<5!#d9P!#^,&!#d<N!#^60!#d??!#7P,!#dB0!#Q-~!#Q-$6E!#7P1m!|uD!#Pj~!#PjM!#O8,!#ZN%8n!#Nvf!#8g7Q6L!}3&oQ8AQ8BQ8CQ8D!}0&5!}03p!}027O2S8q!#YN:S8r!}D;!#94I!y_&{!#YN+s!}4+!#n2&;!#9EC!zx&g!#@<5Q6!#9Sx!z+,!#6:hS8!tj;5Q7^!x1&uQ!#4}TS8v!#5$>;!#5$E!#4o\f!#D,9!#nd-8tQ!tq$12fdQ1BQ5l!#_50wQ!$Hq/gf]O1Q74f7!#ne%SfZf_fK!#72=6o!#6FA!#nlD!#6F5!#noP!$0e$O3ei2O2n!$Lc$O!sm$!$2z?!s+$!$2t-f!tR'F!scR!$K&$4KQ!%;R9Q2EQ4OO2Q4PQ!%:s38x!$K[>Q4T!uO$P2e!uO%P!xV$1EQ4UO1S8yQ4VQ4WQ!%8Y'!%8@14[Q!%7L14!%O4@8zQ!%4b%4iQ4jQ4kQ!%3c'!%3F14rQ!%2O14x!t&A{Q!%0n%50!#sQ>!$Z5%<Q!%-I1!%,Z2!t,3|Q!%,9%5HQ5ZQ!%/a&8!$w|%!s7'!#SB%5:O2Q5;O3S8~!%%4%^!#Qv,9!&=-%91!tp&!$~E$_!sI/!&9o$S9!%,O$<Q92O2S94!u=/f1!$\W'f1Q5Q!$\=3!u;295!$Ys&!t>%`!t>/6!t>&7!~D05wQ5yf0Q75!#{g>R!$Vx3!u&&6O2S98!sx/!#;4'!#Oua!#h~[6ZO6S99!#J?d!#ssD!#gLE!#[D,!#g1/!#?7_B!#g#B5xO2S9:Q6b!#?&+9;!#64&^f4O3S9<!#fZ%!x2$=!#Z+%8Q12Q2e!#Yu&9!#fK$<!#?5=!#?AO!s+$Lf0Q77!#f1/7!{c$>!#f1%5lO2S9?!#9W03fCfGfZfLf_!#?S>U!zi$S9@!#HjY!$d[+!$dg1!#3F@9A!$[F2Q6s!$`'&:O2S9B!$`'+90O2S9C!$`'/92!$`'39D!$`'/96!$`'39E!$`'596!%1,39F!}Ji!#IBC!}--7|O8S9G!#Gbv5x!#BW$9HQ9;Q9<Q9=Q!#GI35O2S9If9O2f;!zk5S9J!{$Y!$cc1afYO3S9KQ2JfcQ96O1S9!%Oz,O3S9MQ12f`Q1BQ96!#Ay/9NQ12fcf`!$cz&9OfY!s6%f`f3f?fCfVf[fGO<!{V<!$c%+!$c51!zmBP!$c5^8{!$c5$!sd$!$1^$!$c#@8|Q!$bo+8}Q8~Q!#;a'93Q!#;<'95!$S`&!#:E17@Q!$_/375!$_/$9!%AV-9RQ!$QO>!#:o+!$R]298Q!$Qk'5U!sE%S9S!#3KX9A!$VQ69BQ9DQ9EQ9F!$Se19K!y5$!yO0f`f7!$Sb79T!s\'P!$R|^8{!$R|$!sd$!#FqR8z!$Rg$!sc$!#E,$7LQ7MQ7NQ!$R3'!$R#'8{Q!$Q`%!$QT@8|!$QT,!y=A!$=p%!y=1!#58B!$PbD!$P5D!#W2D!#?~:GO6S9!sd,!$Ly$!$L{[9V!ud37]Q!$LJ&f3!#=y$W!#>=,X!#V`%8pf:!#=edS9Y!z|,RQ7lO3!$?R4!#=G$_O;!}??!$@{2!#D}0Q9VQ!t9$!$@Z6!t-FU!t-$S9Z!#PqY9A!$EL6!~$/!to'!~$-!#7z%!#4D,[O3S9\Q9OfYf`!#81%!#S/$CfVf[!u8>9P!$B0^8{!$B0,!}^&!$B$?8|!$B$0!}<@!#bp,!}?7!}B1!$AU07pQ7q!s/$rQ1eO3!$@~^!#mFO9G!#`^u7}Q80Q81!|}+Q!$:2c9R!#YI$O3Q!#Ya2!{a-fK!#G2>R!#[,6!#Nm9!wp-!#6:7!$,M~!$,MN!#E8,!$%v&!#p2gB!$%h?8S!#p1%!#6]$5f7O3S9]!#6],^!|O'Ef8O3S9!#70&5f6O3S9`!$%;+9O2f;O2S9a!#N2%=!$%8%!&B#,S9b!#NA&>!$%8';!#g<19c!s?&9f:O3S9d!#7q:S9e!#8:W!$%A>9>Q!#N`2!#a9'3!za+S!#No%AS9f!zf=U!zf'S9g!#7N[!#pa9!#7Q,!{Olm!{O~!{O8e!{On!{F9u!{F&9^Q9_Q9`Q9aQ8]!#Mi1:O2S9h!zP$!z'?i!z'kf0Q9NQ!#M+/cfYO1Q9Kf3!#<-'O!#M;%@S9j!yz<9P!#gQa8{!#gQ,Q2n!$r\$Q!#G^Uf!#HCZ!#gQC6n!#gQ<9k!#gQD!td$!#i7X!#hw%!y8$lQ!&'Q'9lQ4=Q!&&IA4C!tJ'!&5K%EQ4EO1Q4FQ4GQ!&#}'!&#q'4RQ!%{U%4U!#i9;4a!#hZE4y!#g{-1!%so&9mQ!%l>'Y!%lm$Y!%lm$4vO3S9n!%lm%ZO2S9o!#AQ%!sU%[O2S9pQ15f[!#WJ%q!vF2f1Q5AO2Q5B!#TS3S9rQ!%ng-f\O2S9sQ5Z!%p?&9!%A>&]!%A>-]O2Q5AO3S9uQ3[f^!sR&!%A>,!%jI%9!%A>&_O2S9!%A>3!%EF59y!#gy+f`!sl&z!#N3N!$#6D!%]UD!%]$D!$Q3:VO6S9{!sd+!%[f$!#D-[!ua26MQ6NQ7!$73,9|Q!$r~T!$W-+lQ76!#M_2!#LU+!$ka=T!#kg8f`O2S9}!wuP!#H=C!%Y8D!$`fD!wu;wO6S9~!wu,_!#S&_:!#CT36aQ6bQ9<!wx,:1!#at$!$x40!x1SS:2!#iK$!%EM3!x%=!#hq;0!#hqG!%Ne%!#3Q::3!#h_315f\!#4C$:4!#Qy/:0Q!u6$9M!#<[0!#QV+!z9=!#9s-!t[=5!#bM>!ufC4y!#bM69mQ9nQ!#6}'9pQ!#6i'9r!#bM&9sQ9tQ9uQ!#5c'9wQ!#5O'9y!#bM'z!%4k>l!#b2GT!#b24}Q!#ax:!ujC:3!#ax3:4Q!#a1':5!#a1>!voG!#a1[4a!#a1N4y!#a1,!wyA!#a1%!wyD!#a1&!wy2!$wS%!}2$!#zj>T!#\`4}!#z_T!%3ea!$e4$!$m#+:6!#JOC!#bxe!#;O,!sj;!#8&C!#{:D!%1n,!$cEn!s+$!#{<>f1O2S:7Q8@!$;U%!#82+8Q!$aqi7m!#RW-!#=9&3!$|H'Lf_!$aD7!#b^[:3!#b^3!#7c0!zjh!$MjE!z=~!z=O!ys-!$BC$O8S:9!ytf!ve65f1!#;u%:!yk&:8Q!$AQ&S:;!ybYf0Q9\!#R6'!#g3&!#R,$!#x>&!#`b<:5!#g5>!#8GF!#g54!#7=?!#g5,!#7@B!#g5-z!#g5P1eQ!%%&?!#JbC!$I{f!#K+D!{$-!$IR{7!#b4+Q7_Q9WQ!z$^!#@O&!#gr&S:<!#gu'!#pX5!#gu@T!#gu7}!#guy!#;YE!#_Le!#KqD!#KU,8Q!#:i[!#hAT!#:r$2O2S:=!#`'&]Q9_!#:u,>Q!#fWrQ!#e}7!#el[:3!#el6!#:_6!yFe!$aN~!$aN+!yFQdO8S:?O!#f;~10Q!$_f'9]Q:>Q!#eVlQ!#e#=:5!#e#A!#:&D!#e#'!sg$!#dy20!#KNE!#dy[8x!#cx,!#bT$!$L==4`!#b&Fx!#b&,!$=O$4pO2S:@!%vT,5O2S:A!%vT07!$=O3:B!%vT0G!$=O3:C!%vT6G!$=O3:D!#<jD!#|v'7pO3S:E!%?%$:F!#}#\!#[hD!$H-D!|U-7{!#<Ww6aQ9;Q:1Q!$=ai]fUO3S:G!$Nh$5GO1S:!&qj,!&,S$\Q1BQ5G!$=^/:IQ12f_f\!$=^&:JfU!s6%f\!#oM%RfWfC!$=^=4x!#Xr,!#C`%;Q:@Q:BQ:CQ:D!#Wz1:GQ1BQ!tn1f\f3!#X/=4x!#V4,!}dT`!#V4,H!#V4Cx!#V4,!u;-!{3N!%Gf'7oO1S:KO2S:LO3S:M!{F&N!{F;!$84~!$84+!$7p,!#L-y!$7v$9X!#Dnd!yC$!z_&!$$1+:OO3S:PQ:IQ!zo$\!zq&3!zq0=!yf@w!y%2n!x\5Q!#;41!x_3sQ1g!#JX%S:Q!sE&:Q!xG,!xI-!#?+D!#}Pq!#>;&!#>9z!vh$f4f2O3S:R!#DI,!%0e'!%<P1:T!sZ+6O3S:U!sA-VQ8X!s5-WQ!$vx6!yU@!#}Z8!y7'!#5$&_fUO1Q:G!y@+K!yB&!$fi<4x!#|l,R2n!&-b$R!#43Uf!#4p:!#>qB9k!#>q,!#}QX!#}9%:O2S:X!#{k+:X!#{kO!#}7Ki2S2Hr!s2$Si2T3RML!s3$Ti2U3B!s3&Ui2V3MLc!s3$Vi2W3G!s@&W!'CT-6Q33Q3zO1S:Yg00n9S:ZQ3z!#@w%1<O2S:[!#@w+!#z;$!#@t,!sH%\!#@w2]!#@w/1<!#@w4^!#@w/!sh0!sF$_!'bPe!&W4;!%?$B!+$`'2IO2!#fJ'`O7S:a!#JhC!$x}+!%qd\!%jX+!%pk@fQ2>g00o\!sa$rg010?Q1;!#Ui$b!%q&&7S:c!#4\D!w'$1Q14!'h]$!'5{$S:d!#3_%1!$9\0!$:V'Q2G!y&%2G!x5$O2!#3W4f0fLfIO1f?fD!#?p6i2X!'{V$5!s6$Xi2Y!s6%6!s6$YO2S:eO6Q3uQ:ZQ3tQ:[Q:]Q:^Q!y>1!#6H,!yD2!&8j2!%yY'!%GT,O4S:f!#WeC!xoD!%D~<24O7S:g!yXD^!yXf5u!yXH5uQ2>Q!yA-!#:vQ!+&p,:dQ2^Q6P!y0-Jf!+8b%:h!y:%:h!y:9!#9q67!$y[$!yO$!#Gf%i!y]&LQ44O1f>!yf$6S:!#R,5!y_%!yU,k!#5A%vO1!yZ$v!'Fo0!u%'3l!tw%3l!tw+012>!z/U!y`g!yA~!yA0v!yAIv!yA~1BQ:!&sR-:!wN&:l!yGNQ!xwCQ3uQ:kO6O2O6Q38f5O6Q34f6O6Q3cfAO6Q3Xg010]S:mQ!'Zt$Q35O4S:nO6!'Wq&:O2S:oQ!sH$!'^K$Q39O4S:p!'GS'!#>U%IQ3;!s2'LQ39Q3!$6E2:q!#>M1!sT%2{f=!'d8737!'d%1G!'d%-:!%bx,!vp$!s6-S:!'Q300!t9/37O2Q3t!s9-fDO2Q3zfGf=!'9FO:tO3eQ3Mg012BS:u!vd&f=Q35O5S:vO6Q3JQ!s?$!v[%f=Q39O5S:wO6!#Sx$Q3<f=O3!sK'!'cf+f=Q3;O5O6Q!'m0-!'iB$:xg013g!s=0!'vy4!#PqHfO3!#KC+!#K7+S:y!#?d+!'wUe!%bSQ0!%m2$7y!%UsD2!%pO`!&p`%!+>;':z!#Lg+zO8S:!#ZWx!+0]'2_f5O2f6O2Q2!%L4&3Q!+Oq$!#LS$!s3$!#L3Q!#Rb3PQ1L!'Pc$G!#9X'|!s4&!'NK+@Q10fHO2S:}f=f>fBfD!$5M8!+//C!#F0\8Q!+,G0=!wBH!#6o'!$Nk/0O2f1O2Q2n!vL4!#<`%GQ1DO2fG!&Jx8S:~!|f8!|i?:E!#T{,;0!|a-;!#C%2!%c8$!%cG';2!$0^`\!%aD0;3!|ID!}mr!tm@!+3j$!tm+!~?p!%b\;!#LkE!&73$7WQ26O3!vZ+4!tf-;3O!#v1Z!$1tL>Q10Q5xf!y?$5Q!&<-$4O2S;!'Yc/f3!#33$f7O2!$~-$f:Q12f4Q1B!%b#/;7O2S;!+%4+8Wf6O3S;!$Ci_!#3V$!s+$L!|N$!|x+GO2S;:!#3n%!#3`3fGf3!#3W%!#g#9!+2V7!#3Zj!#3q:jQ!+:Z$!x[/2@!#3vIB!#]h11Q11f1Q2l!+Mk%2o!#3z4!vd%!#76%J!v=,>O4!#4'5;;O7O6i2Z2Er!t=$Zf!u9$EQ2~O1Q30Q31!'y<&!+#y3!#l>$E!#Ai+3S;!'YN,O1S;=O4S;>Q!'|x0Q3IQ;=Q!'|53!'{r'!'{'5S!'zZ0!tB-!t?1?!'yjD!'y,7;?Q!'xLD!'xA5\!s`$!'ulC!'ub7;?Q!'u'Y;?Q!'t6Zi!sc$!'r<BQ!'r57;?Q!'q&D:r!s`63mQ!'p>=!s`'sQ!'pGA?Q!'p'D!'op73?Q!'o&=Q4!'}?+f=O2!'Sl+!s<-3Q3GO2Q3!&Ub/!sG,?!#B+&!tC'Ff1Q3hO2Q1BfK!#Ju-;@!#6B-!'oW'FQ2{Q42fAO2S;B!'Th+42!'ZW%!%E`$O!~W$JfKQ42O!+5>$S;C!sk/fHfA!'q$-H!'ZC$H!se,1BfKfHO!#nd-;D!|i&IfA!'eZ2!#KZ1;E!vg2!#LU'A!#M{742!#M{0Q!uw/Q;!#fN1!st/!uq$!uS+2{fA!uC$;DfKfA!#M^O;!$`}%!wz1@O3S;GQ43!w>+H!'Z8,2fAO3Q;BO2S;IQ46!xf047fCO3S;J!xc1hQ1BfO!x\0!'kn,S;L!y40!xQ+D!xQ&D!wj&S;M!xT%OQ4D!xT+N!xT0LfEO2S;O!xW,L!xW%L!xW0OfL!xW1!'eW&MfE!'k33;!$iE2;R!xZ;E!xZ9D!xZ3!uu-Q;L!xZ;E!uz%!uY+2{fE!uF$;PfOfE!xZQS!$,Z$8Q43!vD'T!&`L+LfEO3Q;OO2S;UQ4?!xE/fNfGO3S;V!xD6S!xD0!'_b-;X!w_,!'[C'!&wT-;Y!xN%;!'^S&S;ZQ2JfSQ;Y!xL+[!y17fP!xB%P!s_+\!xE%SfP!xE1]!xE&QfIO3S;^!v33_!s73`!xH;!+vC/;a!xK,;Y!xK3!u|-Q;X!xK;IQ!uw$!uX+2{fI!uO$;]fSfI!xKQb!xK%IQ43!tx2c!x5,!s?-3Q;aO2S;dQ2{fJ!sW0e!xi0!#7J,3S;f!xp6W!xp0!'TJ-;h!xp34h!~1&h!x$+iQ2JfWQ4h!xa+j!s\2fT!x\%T!sZ&!tC$fT!xW1k!xW&UfMO3S;l!v?3m!s73!#>&1S;o!tE%!'jq/h!v80p!xL$!uX-Q;!'102;q!x<,M!ue$S;rQ!uI+2{fM!uE$;kfWfM!+BiA;!#_31S;t!#7V+fL!w`0uQ43!t~3v!#7?,h!xj0pO2S;w!'mL%!sY/x!xk/Q4l!t20y!xl6[!xl0!&~A-;{!xl4~O2S;|!xo$~!xo+}Q2Jf[Q4~!xo+~!xo3XO2S<0Q3[fX!xr-[fX!xr0<1!xr&YfQO3S<!'oN2<!#7~2<!'V401S<5!xr,JQ!uD0<6Q;{!sf37!#<,,4n!vJ/<8!$wx$!v{/<9Q53Q!,$o%!s=&!$U9$<:Q3ZO3S<;Q3ZQ!$v6%UQ<:!#Ar5gO2S<<Q1Bf_!wA/<!'/f-<!'i32Q5GO2S<?Q3[Q5G!#|>$<@O2S<AQ2JQ:!+/~$S<B!w@3\O2S<CQ3[f\!s\&DO2Q:OQ:G!v'3E!s73F!v|3GQ2JQ!tw1H!v`%U!vL&!tu%IQ53Q5HQ6sQ<?O3S<!'i$%!%W2$<!%yW&!%W&$9!&,{%<L!vK1gQ1Bfc!vA0!'}S-<N!vt0[Q!%bA&<OO2S<PQ2JQ9!'~4%<Q!v53`O2S<RQ3[!$z4&<SO2Q9[Q9K!u|3T!s73U!v53V!v5$!tk0W!v5%!%Yf$2O2S<X!$~`%!tH$Y!v?$YQ6hQ<RO3S<Z!tf&aO2S<[Q!$~R-bO2S<\Q15fb!vG&]!vG6g!vG0!%g4-<_!sO'[Q!'f<&<`Q9!'l,2!'?M%<aO2Q7lQ7!'_x2<b!s73c!v#3d!v#$!tK0e!v#,fcO2S<fQ5!#4`+!tA&g!%#N$!s=3h!$Q|$!}90iQ3gO3S<jQ3g!vE&<hQ<i!v1/f1Q1Bfk!v00!'`g-<l!v0-r!t;&mQ7!|K+[!'b&&<nQ6{Q6j!up3!'G,1S<p!v%3q!v%$!tD0r!v%$<h!#dFE!s%%!#dL1MQ:F!$]{<!&Hm15!'510!#dc$Kf2Q!&HV%<s!$:jCt!#m4_1}!&^]0<!suD!&xFW?!&ao0<uO6S<!$<RC!&H<r!#f=E!tr-w!&6<$!&HNQ!#l{Q!&In8:O6S<x!x$D!#f['!'fl%!u1+y!+p9J!&wA$!'ow'S<z!#g0+S<{O!$^BnB!#gC=!#Yx$R!#BQ%2f5O3S<|Q9|!%G8+6O2S<}f8O2S<~!#gX/6O2S=0f:!%GY%=!#C@&8!%G11=2Q11f>Q12f7Q1B!&J'/=3O2S=4O2S=!#YS'Bf!'@O-=6Q2J!s817O3S=8!#h>C!#hJB!$`7;!#hV6kO2S=9!#uF+nfk!#uF&=:fd!s6&!#6R&fkf!#Af,1S=;fGfKfWfafbff!&J_1!$&<%!uu&<lQ<rO3S=<!$?x$!&W<$<iQ5Z!#75'==!#8a%!s7&!#8X%5rO2Q<mO3S=>Q3[Q6!#>2%=?!#;y&5Q6;!s:&@!s[&6!x&$A!#8p12JQ6S!#>]$=!#8G,!#;g%=CQ6RQ6!#cM00S=!'M]1S=EQ2Jfo!v$0!+JD-=G!#;F$5Q6<!t$&H!#8N:!zw1!$9P8!'i'+!'3y&!$9X&!'4+-=IO4S=J!%#Je!'fn+=K!#7fv!&pS%!t4,LO6S=M!#7DZ!$44D!'4u+=N!'3W$=!#8Zq!&f5C[!&f50=P!&f5&=Q!w%xD!'512=R!#xezR!#90+6[!#90/=S!&JN-PO8S=TO8S=U!#8a%=V!#xpfi2[4__p!sR%[S=W!|n<:7!~n&6Lf2O3S=!$Qr,=YQ!&$&$5O2S=Z!#tO%7!#x{%!%Xf$8O2Q84Q11f;Q12f5Q1Bf!%v^0=[O2S=\!&gq0S=]!#y6d!s+$[S=^!$YY'2Jfr!#47%!#4%+_O1S=`!#59%a!sJ%!#4V-!+4_-=cO3S=d!#8^-oO2S=e!#vn&2frfo!#8^'f!s4&!#8\'of7f[fefffjfk!%-B/!#8J0=BQ=GO3S=gei2\2H!#nh$\!#wD$!#7T$<O2S=hQ5Z!#72'i!#8$$!s6&!sN%flO2Q=CO3S=jQ3[fm!sR&k!#8W'fn!s9&l!sX&nO2S=m!#JG4sfpO!#W,-=n!#W,%qfiO3S=!#Ic2=pQ2Jfs!vj0!+f?,S=!#I_$15fo!tP&s!#8A]=If1Q2PO4S=t!#7wB!#7JD!#6YD!&K0D!#4UD!$QS,!~D%u!~D'v!$+6g!~<&w!~<==!xU&7^f!#C00xQ6O!~//5!,:o$=y!~2&2b!~2+6Q=6O2S=zO2!}{3{!}{m|!$lv+Bfvfs!zI1}Q2Jfv!z%0~!sF->0O3!}j/sO2S>1!}j,!sv%!}j$>!#t]+fs!s?%f;f_fifjfnfo!}j0!$FF&!}j&nQ=rO3ei2]2H!wm%]!}g,foO2S>3!$Y>/=WQ!#4K,!|[%tflO3S>4Q!u&$!ts+>!ts'!tk-!teJo!te%!t_,!$y6N=DQ=G!sd'\!sdS<pQ<!tJ+!&iw310!%MXGgQ!#Z9'!#Z-0Q2EQ!#Y};>5!s736!#Vz1>7Q<e!tk'!&Qe$!'t:$3O2S>8Q<gQ!#Y5B!#Xp'!#Xe$!#XO3>9!s73:Q!#X-:!}L,!#FUBOf4!#W\:!#FZ+>;O4S><!#FZ_1}!&[+/!#4}B!#VND!#Af96\!'6#0!#U;r!#Bk@!,a|$}!u['!#Tj/!#T=$S>=!s,%>!#T<Y7S>?!xQ3::Q=xQ11Q8!#Sa$>@!#A_$Q9IQ=[O2S>!#NI&;7Q8W!$H/<S>B!#6S?!#R<$7S>Cf0Q=:!#QW3Q=;f7fWfaff!'MC1!#?z&!#Q83==Q=>Q!#P\'=@Q!#PF3=B!#O}4>!#3S$f1Q!#OD6!{d=!#NaD!%3]D!#=hD!#LOD!#J/[7xQ=SO7S>E!sg+2VO8S>F!#>/%>!&Ax[S>H!v]38`Q=YQ=Z!&Ad44O2Q;8O2!%_,<S>I!#=8FS>Jf0Q=dQ!#Fa6;f[fefjfk!yc9g!#9C,Q=!#5]/Q>HQ!t$$!#;X-pfhO3S>KQ=cO3S>L!tBV!#L1%e!#G{$>M!#:mY>9!#:m~Q6n!#:m=N!s73O!#:m2P!#:m2!tkYN!#<N0OO2S>QQ<QQ!#r@3>!$2<1S>SQ<W!tQ'!%iW%5Q92!#<A%TQ<YQ<ZQ!#qo'<\Q!#q[4<_Q!#pQ3>UQ!#p0%<f!#=-I!#n:3>V!#<iX!#<2a7?!&p80>!,U++!#9E\!u&38oQ!#8SH!#8P<;!#8PLS>X!#be$!#r]&>YQ53Q69Q6VQ<nO3S>ZQ3[fi!sD&!#wN'5fj!s9&\!#G;%jO2S>]!x+2!#b06>^!}r&_!#PA$k!so&`!#9>O!#P$C!&+cD!#P$f!#O^,!#8P+a!#OY[!#8M2oQ!#N}$6PQ>A!%p@`!#N3-!#6r%!#Mk+b!#78%cQ=f!#72-!sO$f?!#78FR!xD&d!#8b-!y1%kO2S>e!#>eq!xM,!#<`^f!tX39HQ!#;~Jgf0Q!#:b9!vPA!#:T[<o!#m^$>h!#:W90!#:WM!#Mm4i!#M\3!#MRK!#MF4j!#7J&!#3i$!#>Y/fQ!v[$!#>Y-lfdO3S>kQ2JQ=;!zZ/lO3S>m!#5C6!#5@A!zW&!tW%S>n!vRg!#=R3o!#=As6n!#=A%p!#=A8!$u01S>r!#=A2!tQVFQ2E!$6g$>sQ<>Q!$4x3>tQ<H!t4'!%VU$<:Q<IQ<JQ!$4M-!$4B'<UQ!$22%<X!#>l><c!#>O,5Z!$1#'>uQ53Q5mQ5|Q<`O3S>vQ3[Q5!+JS%>w!#:%'Q5!#bT%>x!#v3&oO2S>y!ze27B!#?15z!ze'15Q5!,%7$S>{!#cDW!#t,a6[!#?E1|!#Lw~!#Lw&!$'|s!#u0+>}!$k>+S>!%Pm+!#oh'?0!#dJm?1!#dJ<:!#M\%!$$x-4!$iN$f8O2S?2Q!#ndm?!,gB,JfnQ6<O1S?4!#nU$?5Q>lO3S?6Q!$#a'!#516?!$#?,!#ms<7B!#53$?7!#C[-?8!{n'pO2S?9Q>YQ>ZQ!#CD'>\Q>]Q>_f1Q!#BT6!{QG!#B]C!z|g!#B]D!yl/!#k8&?:!ylo;!v2<8gQ!#jz,!yl&5O2S?<!yo'Q!#jUm?=f0Q>cQ!#tO%L!#C07C!#tAA!#B|0!#Br0Q?1Q!zy$>L!t3/!#@k4!t3D!#@mT!#@_[>6!#@B6>uQ>vQ!#8q'>xQ!#8[6!#@B3?>!|\&?f1Q?8Q?9!v>9m!}qa>neS?@!ufZO!#?V^>R!#U+3!#Ty@<b!#=3/!$Fp&?AQ53Q6zQ6|Q<aO3S?BQ5f!#=#'!,%+&?C!#Iw%fO2S?D!wH2!$DU6?E!wH&Ff1Q6!,|c0?;Q!{j$!#Dd%B!w?'!#DX'?G!#6Y%H!wf/!w`/!sX$!#6YI6{!tY&I!zY-Q62Q!x%\5!zi7!yw7!uX&?Q10fhf`O3S?JQ!,&i$!#ul+?!$gu-?LO3S?M!#aW-gO2S?N!$:;+jfg!#uo&?O!s4&!v9+gf;fSf]f^fbfc!v3'S?P!v66>N!z@?!u{Dq!#F'g6n!#F'$?Q!#F'7?R!#F'2!t4O<5Q<6O3ei2^2e!$'5$^!wu$1EQ<8O1S?SQ<9Q!$W`:<GQ<>!$U:&!#GG>VQ<N!#GGFdQ<_!#^pE<qQ<l!#^T5!&<X&Q=;!&<U=<l!sd$!#?,/T!#m7A=EQ1BQ!$=T/?U!#m';!#Ghg!$'vO=VO8!#>JnV!#E8<7Q=YQ=xQ>@!$&I%8Q=y!'6N%!vK$f7!$G$1?W!'j'$=zO2f>!#>Y-S?X!#>t=!#>zW!&uF+=a!wz$!$4x-?ZO3S?[!#>3&J!#>377fG!#>5,!%ao-!~}1=BQ?UO3S?\!#?P-=hQ=iQ=jQ!$3t'=lQ!$3`'=p!tb$!$2p-?]!y^%s!#Euy!y^Qv!y^q^!y^==Q=xQ9|Q7b!y^+12f6!$1%$?_!'=8&p!yR&4!yR,S?`!s/'a!yUsb!yU,}!wq$!$0`-?c!$-\0!$-V-!$0C&K!$-^,!yR/!$0E3?]!#42&!$0?$!$051?VQ!{2->4Q!tK3!$0%6!tKJo!tK3!#:vN=D!{]$!#FwS!#6{%p!#6{2!#C\O7Q<_!#`FN>:!#8x&!#81C>!uN%!#}~~!#}~F>GO8S?d!#ff[?e!u#3!#|H%xQ!$'3$>A!'03BS?f!|MGS?gf0Q?[!#zy9G!#g?'!'+p-!#6A&!#633!{b0eQ?!#dd+>KQ!#7^$h!t8X!sk%6e!#7S%i!zwZ>9!zw`P!zw3!sdPSQ<N!#L;N>U!#B#H>V!|,1!#Y47!sQ&^!v_&j!#YB9Q!#:B]!#tpO>a!#:B]!|&3o!#9|+!-^E$85Q=zO2S?k!'9Bf!{',b!{'&l!#s~9!{'HR!wJ&m!|K/!#sv}!#46^n!tX39HQ!#3_Jof0Q!~M:!vHC!~?\<o!{r$S?p!~B:!#3$Ci!#:;Rj!}41!#5Y/nQ!u|$!sP&kQ1B!#s30?qO3S?r!#s39C!#s5'!'<m<6!tM%S?s!ug[o!#5'_r!#5'2!sdPtQ<>!#RV/!#q[EN!#q[I!#69'!#_D=>z!x''!#pR{!#h#O?0!#I0pt!#I0<:!#Oh1Q?<f8!#H~%!#O7tu!{l+?5Q!{\%v!#btBC!#^6,!&1p<7B!{g&w!{g-S?xQ!#m^:!#;B;!x]G!#m^p?:!x]qy!u?<!#lk$!#Ng,Q=0!x],!#N?szf0Q?l!#ljB!#TPB!#;h>Q?tQ!yl$?h!#llB!t5D!#9cT!#9U\6!#9U6!#4P=?>!{E&{f1Q!{<%!u|8r!|\c?seS?|!uLZO!#9:_R!#G?Q<b!#8+,?AQ!#l<-?CQ!#l$'?E!vZ&}!#kd5yQ!zd$!sP&G!#4C%~!#kQB!#4CH6{!tH%@0!y>-Q62Q!w$\5!yN7!xx7!uG&JQ1BQ!#k:/@1O3S@2Q!#k''!#ju8?!#jw,!uW6S@!%[4&>N!xc?!uGDq!#>w^?R!#>w2!sdO<5Q;!&R&'!'?5R;oQ;q!sc'!,L3';uO1S@4Q43!%J2&@5Q45Q4iQ;rO2S@6Q2{fN!-4u$@7Q!%N>-OQ4!yB$8!tm,!#sz&!%GN'2{fQfXO2S@9Q<1f[fQ!,6&3@:!s73;!#lD$!t3$P!-5<$@<!#lyBB!#lyIQ!#lyH9Q!#lyH7B!#ly5!#=$6!$b@@!$b/'!,I/-4!%&%$4!%&%+!$bd,S@=O4S@>!$bM`!,4C$:O2S@?!,I=/S@@!#>OB!$~1V!t4&!$4&'@AO6S@B!t9C!$}rB2YQ@!&'4'@C!su`!,kg$!su-D!#APM!t?;!$7M8=NQ2VO7S@E!t1D!$^F[yQ!%$o0>O8S@!$Lq&@GO8S@HO!%zeV!$Rw&B!#C\+S@I!{a:!~&$3!,n@$@JQ:SQ<|Q:UQ:8!$1J&3f7O2S@Kf9O2S@LQ=2Q!#k0&!s+/S@M!#CuQM!#C{4S@N!#9h+qQ?5O3Q=9Q!%8[8!+t<$S!#R2'!#<+<<l!~m$!#IF-@O!#x&D=B!#fw5Q!#375!,8YJ5uQ2Y!&F?,!xF@S@P!wh+Q3pQ3pO!,8K&@Qf0Q=`!#zl/!#t43=!uh+\!uh%R!#t4D2JfsQ2Jf!-2<,O!%YX%@S!#t?>Q!#6ND@=!$qV'2Of4Q8KO4S@TO4S@U!#6&B6!,B`w!,{p%!#5J+VO6S@!/31C!,'Kb[!%Kl0@X!#4u{2=!#4u%!'L/D!$Y}+!#42+ZO8S@[!#42l\!yE97~!#45%4f3O3S@!'h3,@!'h3%f3f5O3S@_Q9`Q;9!sG-`!$s=%9O2S@a!%5v%<Q12f8Q1B!'h0/@bO2S@c!$#T2!#4s0d!#4sfe!#x}-2Jfv!%1t%!|b4f!#wc$>2fl!#y+4KfOfSf[f_fi!#y-D@S!~L'!#y-7@IQ!#6Y,>4Q!tI/!#y&4!tINo!tI3!#I'N=D!#4U2!#HEOp!#7}2!#P4O7Q9Q!#Lp3!#y+@!#E'%!#93C>D!#93&!#6t$!wQ>KQ=aO3Q=eQ=ffh!#Vm4G!wS$W!#iT'!$,P<6e!vk%S@g!vn9!#MYC9!vn`P!vn3!sdPSQ<Q!#TbN>U!#J%H>V!w|1!#t{@!w|&!#`\0Q@\Q!~2->b!wy0!#\w4!wyNR!{f3Q>eQ!x-[<o!x-%S@h!x19!xoDi!{ySj!v{1!{N>kQ?5O3S@i!#CWMS@!'1E<6!tI%S@keS@l!ufZo!zq`r!zq3!sdPtQ<!'LV1!#niD!#S&Gc!|#-!#ni@!x&&!#ni0Q@PQ@Qf0Q?4!$@}=7B!#Gy4mQ?9Q!z:;!v-D6!z:7!#cO@!xo%nf1Q!tJ&!xv[O!xv`R!#4iQ<b!wh-!#bM@!uX%o!#bM4!#4A0?G!|l&p!|l'!#bI4!|l6q!xM<6{!tI&r!xP-Q62!w%]5!xM7!#36<!$No&5pO1S@!-iu%@tO3S@uQ?NQ?Of`!#bL4!'IN$OfSf]!#bN$S@v!uZ<>N!xd?!uGDq!~\_?R!~\3!#A/O5Q;~!sd'!#ai'@<O1S@wQ43!#`i&xQ45Q7RQ@9O2S@yQ2{fRfYO2S@zQ!#ag-SfZO3S@{!t,&!$P4%h!$P%7@|Q!#b'&:O!'%P$!#a]2!-lD,fTf[O3S@~!#a\>!t>%<<!$q|/!%}T$96O2SA0!$r/$A1!$r/7A!&';01SA3Q9[!tR%!%~c&!sn%4Q!%{%&!s7$Q15Q96!'{-$A0O3SA5!%~s&NO2SA!+>,&!-7|$5!-iG$SA7!vE1!%43,3Ff1Q<`O2SA8!%4=/!%|X$dO2SA9!%4G<A!#eG2A;!uP3<Q7!$#E$!u<%5_O2SA=!%}~%!t-$>!uZ+fd!uY$fd!uX&9O3SA?!tZ&eO2SA@!wS'!sU$fO2SAA!$\m%!u`$B!u`4!%Hs0!ul/nO2!$]$7A!'p%2AD!uK3EQ6{!uK,fgO2SAF!${~F?U!tQ'[Q6>!$^r$AGQ=BQ!%jT3AH!tD3IQ6R!#7'$!#gIbo!#gC1@TO4SA!$'OC!%{4D!'6xD!#WTD!+f5D!#W#}7X!#W#$A!$P<C!'cm,!#W#'AL!s,%M!#W%kAN!xM98aQ8!+>Z&5f4O3SAO!#Vc+A!'C+&2ef6O3SAQ!sQ&6f7O3SA!%x9%Q8Ef7!$WH-ASQ11Q<}f:O2SATQ!$WX$=Q12f9Q1B!0#j-O2SAUO2f?!#W@;AV!s/'W!#WIeAX!#<X+ZQ>b!#L=>!#>w+!#L?&!,BH<?U!|d$!#DE-AYQ!%vg$!}X+ZQ!%v5%>!%e4,Q6>O2QAGO3SA[!+s$%m!v?,!sa&\!#4`&5!$xi$!#Z|+A!+2O%A^!sv&A]O2SA_!#391@!/3m&3[f!%$<%A`Q=nQ!%eJ3A!/Qm2AbQ=n!#4V$5Q=!+3#%Ac!#@S/ANQ!vy-@fQ=}!#[%>!#P8+!#Y`&!%zb<@S!tM$!#P:,SA!%j\$<Q=_O2SAeQ5Z!uK+f!vE%!s6&!$m^%pO2QA`O3SAgQ3[fq!sR&h!vt+f!%{S%Ai!sX&rO2SAj!vc21Bfwf!~'$!wE,!&G3&ufmO3SA!&G32AmQA!-P,'s!t3&n!vZ0!'zo&zfwO!'zo0!#\a0Ak!sq$!v#%!%aM-sO2SAo!wV>!tp%xfpO3SApQ1B!t:%!u=/q!%cd0wO2SArQ12!sP&2IO2SAsfp!x:,w!sA%!#^r,cfmfrfs!x:0!u92l!u93!#EQNAa!xx3!sdPH!}Y3!#EQN!#>IBQ2E!#>J=t!s73u!#=+2vQ6{!#JE0!-wX$3O2SAw!#>SO!#>H$!%F}3A!/4R2Ay!#>H&!#4Y$AZQA[Q!#3q'A^Q!#3L6!#364z!~}'AdQAe!zE>>4!~un=o!x{%SA{!x~Zx!x~~!%<<$!x~<!/7w2A}!x~3~!x~3!tkY_!z_1`O2SB0Q9QQ!#HB3B!#L=01SB2Q7l!#U5015Q5!/3s%B3QA>QA?Q!#Gs'AAQ!#G_7!#G/3B4!#Fv&!#FlK!#FU3B5!zz1!#x,@!z^&!#wj0!#6v'!z:$!#yJ>n!#3}2Q>3Q!z5[=D!z5%SB6!z890!z8N!#3_3B7!#3N3!#3DK!#383B8!w'1!~8>KQ>bO3SB9!#B,OSB:!w<-!#B0&7ieSB;!v;f!|t3B<!|ct6n!|c&=!|c9>!|c3?!|c3!tQU>sQ<NQ!#UT3B@Q9[!#YQ/Q<:QA4QA5Q!#U%-!#Tv'A;!#S[&A=!~'?AD!}f-!$+h@!yE&!$+h1!yB1=a!yB&A!#HIh=B!-<k$BB!#HL-BCQ=hQ!|r[Au!|U7!#uO@!tS%Df1Q!tJ&!{%ZA}!zd_B1!#7\3!#7Q@AC!xL-!#s'@!uX%E!#s-4!#6H&!x'$!-B6>R!#M<3BFQ>e!vJ]t!wn7!#4V=kQ?GO3SBG!#gV<!#dz+!#gX&@SBH!uJ<A|!wu?!u7CB>!~ne?Q!~n9I!~n3!t%O@|Q:O!sd'!#eA+~O1SBJ!#c[>A3!+eQ$!#bf&!#4/><!+3t&!#42DE!,Uw&!#>uCAI!,}E&f!&Za>!#^$3!0WS:!s%$:KO1SB!s'$LO1SBMO2SBN!'t32BKO2SBOO3SBP!'JK4BQ!#_,'!$FdD!$Eb\!&Wd'O6SBR!$8NY@@O6SBS!#_%C!$FgC!$F:bE!$F:0B!'w7C!$F\f!$F=D!%WdP>}!'CJ$8>O7SB!'D~C!&Ik\P!$GB0<xO8SBVO8SBW!#b:%BXO8SBYO8SBZ!s9%!#b?f!s+$!$d+%!|s@>!$:3$!->2/B!,lu&4!->2$B\!sB-]Q!,~\'3f6O3SB!+|-&2ef7O3SB!+|-&6f8O3SB`QASQ!+{x&!%R{%9O2SBaf=!+{k%9cQ11fAQ12f:Q1Bf;!#bn/BbO2fC!#bb/B!+f$5SB!$;9%SB!+<I%SBf!#c$d!s+$!$f=%!#c1,frfh!#3K$g!$e</h!$e>8!#Z2$W!$eF,D!#:_;?U!-4M'B!%Rl-!#UiAAbfsfi!#78&c!#6eK!#mg1!#5`D!%;xD!#5<D!#4xf!#4%~!#4%|7yQ=P!#4%'i!t'+!~o,jO8SBkO8SBl!~o~!~o:!&U2&!1+9$!~V-!#Tl%f5!-$:1Bn!~M+4!s>0oQB_Q!~\1!#n1'KO2SBp!~\&Bc!}\;SBq!}w>!}}e@ffvfl!|x%r!%>{/!$Dy57!#^L1!%?,$!}}/!#jE2!}F'SBs!#WR-AeQAfQAgQ!#ie'AiQ!#iQ'Amfwfm!}}'n!}}\U!}}e!+0`f!#xf~!#xfN!$PHD!}B-!sH:!$Pj,!#=Z$t!}V'SB!%hB%!}c~!}c7=Q:SQ!+2w'6f5!}80vQ!-<?'7!#<z$!0ZK&=!s6$!sQ-xQ11Q@Kf;O2SBy!}d/:!}d&z!}d&8h!#=B';Q1Bf<!#=B0{!#=B4|!~==}!~=~0QAqfzfpO1O3QAr!~:&!#pA8;!#pC1nfrfs!~:0!#rX2!}['!~7%!#r[$!#rQ0!}a=!}g8!$kr4!-I6$6O2!/Xu/!'#l$f!&OH,6!+%V/B~!#=V~!#=V~!#=Vx!-J<[=N!#=:$C0!sgZ!#J2=PO7Q<x!&R<D!#K?[!'$Q9;O6SC1!$kv1NO8O8SC2!#4p+SC3O8SC4!#5$_Ni2_4__x!s@%_!#5<;!|5B2Q1<f3O2SC!$={&6!&bu0C!'}i%f7!-K31C!#@Y&8f6!s>0!$yE&8Ef9O3SC9!sN+:O3SC!#HV&8\f9!s^0;QBw!$mc+<!#5g$SC<!#6,%@Q12f<!&oK&A!%`~'>!%`~1C=Q11fDQ12f=Q1B!0nX-O2SC!,Il+<f=O3SC!$0Y/SC@!#62C!#6PZ!'${$_!#6\:f0!#6E0!$$B&!#6K-pO1QAp!#6N1f!#6P'F!#6P<l!#6P5!#bXOa!#BM&!#BJ,!sgPH!#N5&!#N2,!#`0NAv!#^Q&!#d,1!#^Z>y!#^ZAQ!#9&>!#NjD!%YRD!#Nj~!#Nj~!#NjX!#6OD!&Z,,7yO8SCA!#5j&BO8SCCO8SCD!s9'E!#Ct`SC!+jb68`QBmQBnQ!#MY1!,NS$8iQ!$<OACG!~bASCH!~kF!%P{&CIf0QBg!#X&97!#rxI!#WoOz!#Wo;QCFQ!t_%r!#Nd9;!$-2I!#NQ3!}01Q!#:$5!}32!#BGD!}3~!}3~!}3[!#BGD!#B$D!}UP!-RX+O8SCJO8SCKO8SCL!s9'M!#@HZ!s+$!#@@&!x{88gQC6QC7QC8QC9QC:Q!#>\$C<!#=R%=!+Mb8!$<|%!$@W$f<Q1Bf=!#>=0N!#>=';f!+5X@!~%$O!sGCP!~JF!#>7/f0!|i:vflO1Q>4!|r2b!|t&B!|t6!~/%=o!#XX'CQ!#=4Zx!#=4A!sgD~!#=45!#}_O2!#us&!#xk,!#}bAB4!#u|KB5!#>H~!%c=/!#:Ub!t^69HQ!#9LN!#9I>;!#9IVSCR!$9+C!zC,S!%1v9!w%AU!%kmd!#_8~!#_8~!#_8X!#^n,!#A|+T!#7[+!zDt8o!#^N%!#^9$BwQBxQByQ=2Q11Q9hQBbO2SCU!#As>!$WD&CW!#6X@!{MJ!z;&}!#h7'CX!$GR9?!$GTPn!{5,Y!#@Y-!%/V0!#@Yk!#3D,!#<EgSCZ!#<H9uQ!#:RTSC[!#:UD?!#:UK!#:D[=D!#wa'C\!#:GYB7!#PUTB8!#93,!#5a$!#G\/ZQ!v?$!#6o8rfhO1Q>K!#6x1^!#6z%!v?/!$8L1e!ud,]!ud[<!#=,b?!#=,5!sgP@!$56&!sg%!$BHH!$5?LD!#>A0!$BN?!x4-!&A/J!#>JV!%jiD!#K_q!$-Y~!$-Y:::!#SM,!$+7z=a!$+7'C^!$+7B?!#@h1!$+7B=B!|n,_!#@{/`!%L0;!#@j;!yRJU!yRe!#y,~!#y,~!#y,Y!$8L+!#x^&SCaO8SCb!#@vi!{\4SCc!xB?8g!#A<8!$6?-:O2SCd!$6?'!#wJ6SC!$5]&Cf!#AAd!|R5SCgf0QCX!$&V&L!#AN9C!$&VK!#A?A!{h:!{n8!#AHD!#6B~!#6B7!sj;!#Z{~!#Z{o!$BAS8!#u}3!#tS+SChO8SCiO8SCj!|u`!#[40!}%4SCk!yRC5!0ZK$2SCl!#[\<!}3-<O2f@!#s%%!#r,<SCm!},D!}3C!#r0ASCnf0!}61!#Gf=C!#Gf3!}A%F!}A7!#GhT!#GW[Au!#GW9!$Z}?!#<I+of1Q!#<@$!#GZ/kQ!v<$!#=jA!#Gc'?!#Gc3!#=u$!v</!#=u&C]eSCp!udZ}!#GWb1!#]^TAC!#FC0!$\E?!vx,q!$\H4CcQC!&KB,b!#Au+r!w11!w'1o!$Zf'!#AuF8G!ya-Q>eQ!w3\t!yq:!y@8!&+U,!'}I6fdO1Q>k!,eL'!$IH$Z!&%''!y@7!tU&|!xbB!#M|C>!#M;bI!#M;5!sgO@|!%AY$!sg'!,BbR<5Q@:!sc'!,BbR;oQ;s!sc'!-@4YhQ!+SZ';Z!+PG+!$w-$;\O2Q;]Q!+RB3C!+Jd2C!$r?01Q;b!tg'!07v+IO1SCuQ;cQ;dQ!+Oz'!+Og4!+OJ';iQ;jQ!+N73Cv!s73wQ!+L5%;uQ;vQ;wQ!+K<'!+K$4!+Jc';}Q;~Q!+IJ3C!%#g2CyQ!+He%<8!%FfH!+GR&<AQ<B!+FV4Cz!s73{Q!+F5+!%Uz=!$r:+!%Gp&<PQ<Q!+DQ4C!$sZ2C}!'8|-!$vfD!'T#1!%FJ3C~!s72D0!&{P'!+?5ZBP!,Wp$D1!+?8:!+>aD<!/wHZ<tO6SD2!#CtC!'QwB!%rY-D!+}K+<{!#CRc!$8tQ=XQ<|!$6]+D!-c+&7`f6O3SD5Q:8Q@L!#CI/7O2SD6f;O2f<O2SD7!$FV%?Q@cO2SD!$8q&=3Q8\!#wlCD9!#C^W!$6b8!&9<-!%Up4Q?K!#d7%!&9C+!#7P$!#9o6<_!zj$SD:!#;F-<i!%\}8??!&NmM!$\$x!$it:CO6SD;!#MbMBjO8O8SD<!#TksD=!v3?!$Y6'1f4O3SD>!zW-!/pe%Q7^f5O3SD@Q9|Q!+A,&f:Q?_!+@{$Q=2Q=5f!#Jx/SDA!z77B!z7R!#T|<DCf0Q!'?2+J!#A<97!#Ja%!#A'&!z:7!'?&/!&G~2D=Q!t9$!'5R+!t9_!'NJ[C~!'N,p!'d=$!#:=3D!%5>2DE!'677!#:FG!#::3DF!~=&Gf!'cHC!}f5!#9ZD>!#`TC!#9>DD!,76C!+PAO!'vt$!#9Ye!v>58oQD4Q!#8}'!#yk$8qQ=4O2SDHQ!+J3rf0!#81<7!#81'bfc!,kP7!#7y3!$,G}!xI;!#77NCB!#77$I!$-:vD?Q!#6L'?WQ?k!02R=DJ!#62Xf0Q?M!%ku9!wuE!#8H%4!}g&K!#OoY!#4#5p!#4#8!+{^1SDM!';vd!'Zp$!#IK3DN!'ZpQC|!#Hr,5Z!+ge'DO!sP$7Q98Q<OO3SDPQ5O!sg&!%i0%!sN$Q!%V,%5]O2SDR!#6%1!#I=6DS!w@&Tf1Q5`!#wB~!#wBB!#@VPX!|E%U!#@VtV!#@V?:!|c0=1Q!#?g8W!|[Y!s+$!#?g1!%\],tQ?LO3SDY!#G4A!$?q%!#G1F9Q!xo&Z!#66-5a!#@'0VQ!tU$?M!tGg!~D\DD!#>c6!tw7!sV%!%[U$df\O3SD[Q!1Tt$!tz&O1SD!1]I-D]O3SD^!$Ed-cO2SD_!ue&12fffc!%[h&D`f\!s6&!us+c!0$?'YfZf^f_!w<>DL!#3|>!#5DH!'Hi$!#3|4a!'Hi^Cy!'Hi$!sd$!%;U$!'H[@C{!'H[HC}!&vG-!#C^<D0!&eA'!'H38?K!'H3>_!&aY2SDb!#O?<{!#O?~!#O?G!#tQ,D<!#|AuD!#|A?!'G|$!#Cd-!#N2$;Q!+g]$!$f1$<!$u5$D8f!#5A/SD!&G25SD!-HN>!#5VWff0Q!&wb+!#M+<C!#M-1!$7G6!&wZ/!#NA3cQ!t;%r!t;js!#NC]!&oD\DE!&oD7!}%>F!t=$SDgf1Q!|=%!#G[~!#G[8!{o/IO8!#G4v!{Q2=2QDH!0G<6!{0'h!{0_f0Q@2!#G=;?!#G?/!0Fl<74!wa&i!#;yZM!&o\^DN!'/UQC|!#84,DOQ!#F#-DQQ!#Ei'DS!uN&j!#EM~!#EMG!z7/U!#7$vk!#7$?:!zU3D7Q!#6W8l!#6Wrm!#E/-@1O3SDn!#CfD!#e<2!$G-<9Q!xS&o!#E1>kQ!tW$!&xv1!tI\!|8]D!#656!ty7!sV&[Q1BQ!#Dr0pO3SDqQ!#Dc'!#DU:;!#DW1!vb=DL!}v?!uJDa!&zT^Cy!&zT,!#z:RCw!&zT,!#xQ$@4Q@5Q@6Q!&z,'!&yx'CyQ!&y3%!&x~@C{!&x~HC}!&Lz-!#ED?!&H8&!%Y7`BLO2SDrQ:E!,rK&Ds!#tn5!#4_D!$:xD!#S-,!$J^$SDt!$J]~!$J]08b!#R_%:UQ!#4Ar!#4>+1Q@tO3SDu!~sC!%Ok+!#4>D<_!x[$SDv!#4>-!#J;:!&PE,!#J>~!#J>A!x}Ql!x}%w!$P^~!$P^37Q:S!#:`%9]Q@`Q!0VG/f8!0V7-8]!%20$AUO2SDxf!#q^/SDy!yf>!y~q!&\U$!#IZ@!yp'!#I\+C!yr6@k!#I\\!&VS]DE!&VS7!#I\?!{d%z!$pW~!{2l!%+{$SD{!{2aSD|!uT69H!zr6!0Mc38O2!$%,%}!&rp=D~!zaeSE0f0QDu!#JN;!#5=-!';-9Q!#5,3!#@J/|Q!t2$@!t2a!ya%74!ya%E1!#K\]Q!#K\_B!#K\RQ!#K\H!uN%2!#K\3!&c{'@s!#\m=9Q!~13SE3!#Fp1!#98p!#LN,Dt!#L&sE4!#8H?:!#8H:!$2l%8O2SE5f<!#8K$SE6Q!#806SE7!s/'8!|S_!#864SE9!{Y&!#JxB!#?,4!#896!{V]D!#7S6!yu/E4Q!t{$!sV&!#h{%5_O1SE:!&cc$E;O3SE<!#J|D!$J/&!#J~+C!zp<DL!}@?!#J~FB!#J~_~!#JA1wQ@xQ@yQ!&b_'!&bS7!#ik3E=Q!&b4%!&b$R!&aj$!#xv3E>!s73?!&aj,!$oi=!#z$+!$A7&!&`y$!#vx3E@!s73A!&3m,!&vR>:!&-G&!&]/V!&\e~!&\eN!-m%,!&Z^&!#4mfSEB!u~9!&Z`$APQ!-lC$!%%:0f>QBbO2f!$\c<EC!#4I=!#4UUSED!%uL+q!&0{$EE!&0{BK!&0}/A!~4<<l!1Js$EF!#:%/GQ!',l:BD!&:+4EBQ!ts$!&9vDO!%3[/!te7!&9j/!$\A2!t7+9!t7e7i!#H\Y>9!&A&p!&J\$!~T5H!s73I!&9~6!'&1@!xJ%Jf1Q!xA%!vk8G!yce7jeSEK!v090!v0U=!v09!$0`2EM!&D%j!#7k4N!&D%QE@!#7:,!'#R@!w[%O!'%e4!wX'!sP&5!~K&P!~Kk7B!tJ&Q!z{-Q?9Q!x%[EH!zQ7!uI>JQ1B!#B4&!#d;'ERO3SES!&|z&!#BN-!sQ$!$`~'!#K:-ASET!u_<EL!y/?!zOI!&>B$!y/5U!&>B^E=!&>B,!#@W$!&>:@E?!&>:KEA!%/y0!#>W?!$h\,!#cV[BNQ:M!#cK&EV!#cK+SEW!#K_M!$x4ODtO8O8SEX!#]M~!#]M0B[Q!&62$B^!$PY+EY!%/9|?q!$ia$O3SEZ!$j3B!~`3!#\m$DSE[!|+<<l!0ry'E\!~h/!#>2:Co!%5e~1!%ugsDwO!%5A~!%5A67!%5A+!w'$f4f7O3SE!'PP,E!09]'Wf8O3SE!&<U&7f9O3SE`Q!%~C$!%oC$:!$^W%E!&10&>QBzO2f?!%n[+!%X/3fBQB{O2fD!#Eg0b!#EgI!{2q!%74+J!%cAA!&<G2E!zx6!%6}/!#DE1!zG=!zM8!%}6~!%}6p!#ck-!%xY'!%''x!vbBC5!%&v+!z<%6!zs%c!{F-!/-D%Q=7f:O3SEe!sQ&9f;O3SE!$q3&9bf:!%w4-EgQ8^!{_,=!{K%SE!#e;$!&-h%=!&/'$EiO2fB!{i+?!%x#1EjQ11fEQ12f>Q1Bf?!%`h/Ek!s_+=f>O3SE!#tD/SE!%+]ASEn!|@d!%x0D!|CB!%%e'!|L3!%%g+GSEo!|Q7!%J@Z>9!$|'aEI!%%g9!#L'?!#:C+p!#nF~!#nF>!#9lP{!#9le!uN59H!#9Q+E^QE_Q!#8x$EaQ9cQCUf!&#uASEq!ztd!$9`+EZ!#u[;!#KR7SEr!zI6!#?]3!xI1Q!#4/4!#7kT!xLr!#7kgL!#7ko!vG88u!#7P+EdQEeQEfQ!#6a$EhQC=!#th1=O2QC>O2QC?!y]Cs!s/'t!yfd!%oU2!%1fA!yr3Z!yt&CSEu!yt6!#3G$6!#3G,v!#4gZM!%1laEN!%X%TE@!#O-0!#VK?!uZ,w!$Pp~!#sF0EX!#H&~!#H&3:!#5W;!#sI$Cdf>!#G@%!#Fj~!#Fj=!wT&5!#Nv+x!#NvB;!#Nx9E!{7<7B!x[,y!#Z_1!#G4~!%M~~!%M~N!#6G-j!#G4~2LSEz!#G7Bl!#6e>!#zy-=O2SE{fA!#F7%!#E;D|!zid!%K;BE}!%AcU!#6{-!zi%GSE~!zl6!#6l\H!#DU9!#b//zQ!u5$!#}?Ajf`O1Q?J!0\X'!u7'V!#}N'GSF0!|{<EL!#8HA!uCDU!%C6aE=!%C60!/_W2!$G=Cy!%C6,!%CsRCw!%C6,!/_WY!%C6<6n!%C6<F!'`R2F!&|t1!%C6,!%Dw\!-vq+Q2EQ;M!-sm$!-u@3F3!tJ3!+#G'!1Gv+8O1SF4Q;TQ!-sA-!-s54;XQ!-q#2Q!-nx+!%EAF!-l53F5!%D|Q!-g'3F6!%D_T!-cr3F7Q!-cQ1f\O2SF8Q53Q9sQ:4Q<CO3SF9Q5!'`w0^O2SF:Q15f!1SV%F;!u+1!,X^/f1Q!-bH;F<!s73=!${%&5L!%DuPa!'dA7F!#lx2F?!%Duf:N!#j`&F@!-]K57p!'%+3!%E;O!$'%D!-\I[D3!2kN,<{O8SFAO!%Df~!%Df3:RQ<|QD5!#[G+FBQ!%CQ~!%CQ5!#9P$!$y}A!%2H2!'vh7!,Fg6=wQ=|f0Q!,FF+J!+Ys77!#Dp,!$fb6!,F83!t30!-9g%!%=g1!#U95!t3A!%=a[F>!$~X$FC!#>xY!#336Q2E!#34=!%=l2F!%=l45M!#3=8!%=B5Q>?Q>C!%8]$!%8[8!#zU&:!y5G!t$0!-%r%!%4h$!$Gs5!t$@K!voo6n!vo>F!s73G!%4\j!#9e4H!%4\6F8Q!#9V-F:Q!#9B'F<!tZ$SFI!#8\$5Z!-tg&FJQ53Q9zQ9}Q<SO3SFKQ5S!#:A&5!33]&FL!&cM%bO2SFM!#901!#8|7!,M1$SFOf1Q6!%c50!,Qt0ER!%09$FP!#3t-!$%;6S!,NT2!xZ0!st%7l!tF&!$'i/6x!tO1P!y<iF!%/L$SFR!|F2!t;0!,R$%D^!$D~/!$D|5!$Dt+!uV=FF!tA&S!yp:!{@I!,P;%!yp4T!%-P^F6!%-PQF7!%-P,!z~?=!$uB&!#@Y@F?!%-P&!$|J$!#9]8!+l`6^Q?bf0Q!+lR+!#9]:!+lRB!+lD3!t50!,C9%!%%,1!%%'7W!+qHB!#9a\_O3SFU!{Z[!%%&4!#8w;!%$t7!,=S'!$}K$!$}I7!#7z&!,-Z6!$s}[FG!$}7^FH!$}76!#6sANO3SFV!zv%FJQ!#6[-FLQ!#6G'F!+p=$SFW!#6'5!+t;/ER!$y5$FX!#6'B!+qbA!#6,,!tH$Y!#6,1@3!w/^!$x-$SFZ!#5m>!+tB%!$wk1!$wi7!#5o+!u@=FF!tC&[!#5oYFT!$wh^F6!$wh]F5!$whNF6!$whHF7!$wh,!#6\AQ!#6\H!$wh@Q!#Ke/!#k#S!+otD!'OBf!#O39BTO6SF\!sd+!+kw&!$S0gF]!vB9!+kl'FB!$j;1f=Q@c!&p2?F^!#dO]!$S#0F_!$j1%!+Bj@!$Dl-!&]e6!$j4/SF`!#<p;!+G'5!yZJ!+h+e!+g;f!0U6,!+e'&!y>ia!u~97~Q@^Q@_QAQ!#UA,bQ!+3FgFcf0Q!+K4D!$$d-!xl7!+J}3!#8;-F]Q!y{$!+V1D!t5Dk!#A/\9QO3SFd!#A/]Q!#A/Izf1Q!{g%!u|8!|ydE1eSF!#A=]Q!#A=_B!#A=R!w>$f!#A=F!wi%g!#A=4FaQ!zg$!sP%ER!%-4$Fh!$RS<!vhI!sv%7l!tH&i!#A=1F!#A9]!sw$j!#A9=!x~'!$n$$!$mz8!#qs-Yf^f_O@SFk!u?<FF!tF&l!#A<]B!#A<_!$m~X!#QA4m!$m~T!+P^3Fn!$ma,!+hP@!$\k%!+hPC!$m#@!#:c6!$UK3!1g+'2MO3SFo!'k^4Fp!$m\~!$m\X~!sjD!&WTe!+J|D!'hzD!+KF,BVO8SFq!#=7$SFr!s,%s!s6'!%<{~!%<{2!$o{&FbQARQASQAT!$%]%Ba!$}N&!$p1%@!$p1$!%6p%SFu!#CpC!#>Ba!s+$!$1D+!$p+$!$%S+!#>Q4!&D,-!%6p>!$o|/Q!+qi:BEf1Q!'|d$!|bK!$viS!'[2E!|U~!|U~!|U[!'[2+!|-'!{z%v!#FNl!|&K:=Q:R!&`}%:WQ!'Xb{!$uL$!$P'+!{>,!$uR&!'=c2!&N_<!$uT[<o!$mZ$Fw!#?AY>i!$mJ3!+x$:EJ!$O_VA!,zNe!|[~!|[~!|[[!#9h,!'+U'Fx!|d,!%AOaFy!|C7:!|C0!''sfSFz!#8L%!#8C77!#8E1!#Na:!#8C3!#Fr/yQ!t4$BG!t4b7j!|N[o!${;j!#EE4{!${;6!+y5@7lO3SF|f!+y8E!#3>$!#n}5!+:K&!v`$!+:K>{!%&X2SF~!#TZ1!#<ep!$Fz,F!%A'tG0!t|?8g!|01!$su%SG1!#9PpSG2!%+4'!#Ak>;!#Am7D!{Bp5!yf%G!#8m2!yD/G0Q!u$$!$~p$!$1U+!#SI4!$D&&!#SK&!#md$!&~,<>N!tM&4!#Q4Y!#z;+!|l6G5!$~x^Fm!$~xQFn!$~x0!#PM?!$Vp,!#PPB!$~xf:LQ!+<}'SG6!#PH,G7!$~xz!#<P:!#kZe!#k>,BYO8SG8!#E[~!#E[8!%$4-B!1K/,G9Q!+5d'G:!#3@pQ!%#K7!$f[3!#MK7!&nY5!#7aN!+%T~!+%Tp!#kUO!+#l-!#L1~!#L16!'-0&!1KP$8^QC;Q11Q8Zf<O2SG;!%#n'!'~w$KO2SG<!$_^%!%eD$BQCN!%#e3G=!z3>!sG$>!sGA!zZYf0Q!&u#+!#MFBO!%#hE!&u%3!zx:!zu1!z{8!%#h~!%#hp!#5ROC3O8SG?!z~b!%$7lEcQEe!#5`,@Q!$}W&SGA!z2^!$_EAQ!$|lp<o!$fu'GB!#Sz[!$_@6!#S};!$|^z_!{;~!{;|C!#78k!vb5!'s/-E]QE!#=N+Q!$}LlQ!$|q~!$|q@!x_~!x_}K!x_d!'n=QEcQG@Q!$|ErQ!${b7!$kc[>o!${QaF{!${Q9!#V^?!1oc'GC!#VaE!#6$+D!$0q<!#E4g!'M[~!'M[N!#E4O!'L?-!#E4~!#E42!'L>-!#E4-!#E&&!$v$%;O2SGE!$}b'!#DgDF!#5sd!s+$!$}e9G!$}e'G!#XkK!$}eF8s!#6y-!#]U<Q!#3=4!$}T~!$}T~!#7&RiO8SGHO!#Dx~LSGI!#D{Bl!#7K3!$}3%SGJ!#7Nj!zF5SGKQ!$|Hp>5!#6F+L!#_A>IQGKQ!${]=>N!so,M!#^cYG5!${`aFm!${``F6!${`]F5!${`i!'??2!$zv,!$yR$!'>~I!'>r3GN!$xcR!'>U2GO!$xcT!'>83GP!'>#-!$v~EN!$g|4GQ!&sm'!$vaZDr!$vj,L!2ss,!1DG9DrO3SGR!s['OQ7p!2tP5!'=?q!#yeD!'',,!$vd$!$vf~!$vf2=XQ8TQEYQG9!$Nc%E6Q8]QD!28N&@bQ9b!';kB!#6%]!$wC8!&,u@QD\!#nq,!&QvD<N!$r`3<i!#Do[!%c9e!&y\D!#hF-!';4$GS!#al~!#al37!&Mx%!#YZ+TQ!':0l!$mK/J!$DO93!xO2A!xO<9K!$mQ$GU!#:WY!$tC-!#5E4V!$tC6!yU|!'$3f!yU/!'$3$GW!yU~!yU5:QD?QGTQ!'#jl!&|?1`fXO3SGXQ!5Ux$!yL&O1SG!5bV,O3SGZ!%R2-_O2SG[!#3b%12fbf_!&|<&G\fX!s6&!zB+_!3BM%KfUfVfZf[!zB>!$t+-!yY5]!$t+>!#B5CO!$t+,!#xo$!$t+@GP!&{V-!#=7<GQ!&jH'!&{-8D\!&{->N!$p>3!#6U~!#6UD!$5G,GS!#Rf~!#Rf4!&zc'FBQ!&ytr!$ma/!#6'<!&fNL9K!$mg$G^!#I^ZV!$s86!#5h~!#5hA!xh/W!xh~!xh7:!xh-!&bjzGXQ1BQ!#512_Q!#4z'!#4l:7!#4n1!y'=G]!$s'>!#4QE!$s'+!#N7RGN!$s',!#M8$!$s'=GO!$s'HGP!&km-!#5[@!&kEa!#K%'B!|e$`QBOO3SGa!$/+%b!#J|+!{\N!$s;f!#>h,!$-8$SGcO8SGd!|-~!|-2!$rh$!|-%!&Sbr!&Qb+pQE;O3!&QMB!$bQ0!&QMB<N!$j53!#:~~!#:~D!y$r!#DjEk!#gz~!#gz::7QB\Q8U!#QM%!,86{!&Wm+!#<C>!yH5!$>d<9K!$hr$Ge!#<G]B!#<G~!#<G;Gd!#;{~!#;{5!xQ,!$9q/SGf!#;~p2JfbQ9!-\|&O3SGg!#;}F!xg,!#<%&!xe=G]!$mp>!#<%F~!#;D1!$mpH!#K,4h!$mpT!#`$4i!$mp-!#;~<DF!$mp'!#;~Z!,ZV'BMO1SGjO2SGkQ!$mM5!$NVM!&\$~!&\$7!$k;&O8SGl!#vx~!#vx1!&\:,!$O^r!'%:-ERO3!$MdB!&M\2!$MdB<_!$`w3!#<H\!$j@~!$j@q!yK-v!#<H~!#<H;!$h],9^Q!$B={!$T-+J!yH:3!yJ:!#|C67m!#`dc!#5=6m!$]h6!zB|!#<Y-l!$'$~!$'$6!xb/!$&8~!'?7%!#B#&!&Y}'GnO3SGo!#Hm0!#BG-!sW$!#<f1!#BO+!&%/<!$YL-!xP5p!$YL>!#=,Ch!$YL,!#=,$!$YL@Gi!$YL1!#<%>!$YL-!#<+QDs!%&W3O!#;z6!#P{O!$+XOGcO!$Wg~!$Wg9!#DGo@1!%~F$!#:z2!&}-6!#:zB!+qs0<_!$Gw6!#:}<!xP1!s%%!$2%S!&Pe~!&PeY!$OT~!$OTRdQ!$O<~!%rk+J!&,IB3!&,I<!yg<74!$0g+q!#PfZm!$B@9!$9V~!$9V~!$9VN!zS/H!zS~!zSF!&8%0!$8x~!$%{Cfff\O1QD[!#<e3R!#<g'!zS=Gp!$7PA!#<MD!$7P'i2`2n!0;H$`!#g`10!#g`BO!$7V,!$8;RGN!$7V,!#i&R!$7V-!&3_2!$7V,!$8U\!&3N,6n!&3N<G!6|}0!&3N-!3ky^3hO2Q;AQ!20K3;!3ZO'!3k\';GO1Q;HQ!2-4-!2-#';RQ!2%W+!&4w:;`!&4]E;n!$:[E<4!$:>,!6^L%~O2SGsQ!&2x&!s7$Q15Q4~!-mJ$;|O3SGtQ4q!#C1%!31A$55!&3>$Gu!v>2f1Q<@O2SGvQ<B!%Hm4Gw!$:|&58!%Oe>!#Y{%OQ<QQ!&3i3Gx!&3i,!'Ct=!$;i&9QQ!&3L3Gy!&3L&!'hkM\Q1]QF@!#Du+SGz!#nsNA!#7VC!%bfZ@DO6SG!3H9+BXO8SG|!#Yo$}!#EdpSG~!vD?8aQD>Q@!$vJ,H0!$-imSH1f0Q!+/GD!%&Q&!&3#?!+/92!&3#J!uv?!y%/!$X^C@!4pSD!3m/Z@XO6SH!$A6+CaO8SH3!y%$H4!#Sj~!#Sj1@Q81Q8Y!x~-5!/Us%2tf8O2SH!2Qi&D6!1i,&!/HU%>!%iE$!,f8V!#LoX!0W_0!$WX6!%Cn&!+O-?!&8E>G~Q!{%$!0]Z1!%ca5!t9G!&8KU!&8=a!#7;%!&7p2H7!&7p6!#7D7!+?1;!yN0!#qhT!$jVD!#7$D!#6B,CBO8SH!|=$9!#U$`SH:!|#7`Q:RQH0Q!+H#0SH;!{'MSH<!#5d%!'[:;!%cO+!+L|7!+=l>H:QH!+I5A!t-DK!z'g!&;+2H=!&;+d!&@9%@O2SH>!#@;7H?!$Er359!#@D8!&;%&!%hu7!&:'5!{VG!,S=e!#9UD!#8o-TO8SH@O8SHA!#]Xa!{S6oQ@]Q!#8H$H6Q8pQDH!4iZK!{sJf0QFP!#q<;!zhC!&=Q>!#4Mh!wu,!#3WdB!ta69HQ!#3BPC!~:?;!~:w!&@A?HBQ!ta$D^!'^8=!%o8+!x38!&@-`!&H<%!~r$D!~r9E!0iN_4!&@96GsQ!#Mx1!#Mm'Gw!$K3&!#MF@Gx!&@9,!#M%=Gy!&@9&!#LeR!#jo'2M!$aP,M!$`s5SHF!$7@N!$E4,}!#jWrSHG!uP?;!&Wi,HH!&W~%:V!$EA'SHI!#E2jSHJf0Q!+6=D?!#L#3!$E+6!+6/3!&EIJ!v+?!w}/U!w}NH4!w}uK!tw?=YQ@]Q!/l9$!x-,LQ@`Q@!&z;&E5!+zB&!/;{%?!,~<$A!#9cFSHM!xfmN!&IW/L!&/T?!#Id-!xf7!&I]?HGQ!y{$!0<#1!/^eA!+Kdo!&IU[H7!&IU6!#J\8j!#J\~!#J\>!{Z/9O8SHO!#=\bP!u06!0dE$8TQ:VQ!+K$6SHQ!zOMSHR!#3}%!#I69?!#=|/!&UW6!+B{?HPQ!t0$!+L8?!t0D!&IhZH=!&Mq^H?!$Y_3!#IU;!&Mc>!&MU5!zOG!#IUe!zO/AO!%A^uoQ=xQAOQ!#6['84QD}f=!#6CF!#6:Rf0QFX!$;J?!y\A!&PZ3!#I6~!~XdS!ta69HQ!~:QT!}0?;!}0y!&Sd?HSQ!tc$Dq!+LH=!#I:-!x78!&SQZHE!0Gi_4!&SQ];n!&SQN<4!$_L,!#ItAB!#ItIQ!#ItH!&SQ%!+3{$!&M=~!&M=~!&M=@!#Wy,@ZO8SHU!$D9jSHV!v%9!&M@'HLQ!01wgHWQ!/pj7!&L]>!wlJ!$dJ~!$dJ'!#twD!#e?,@GO8SHX!wlmY!v%9!0E4+VQ!0DZgHZQ!0#F7!&P<U!&P-;1!#G`EQ!#G`HE2!~X+!#7[/YQHZQ!/u=7E1eSH[!tg9!#B{FQ!#B{_B!#B{I!&OI>!&O;6HVQHWf0Q!&O,D!#<++!&g$6!&Nu3!vIU!&Ng?!w_$!&NgG!#<?+!tv8l!#<?]B!#<?_!&NTL<F!$_E-!0-C?!$_$%!0-CC!&Mr+!0-C@!&Mr%!'T49Q!#6L>!/qZ~!/qZp!#;\,!/o|%H\!#6pl!&h89!$_-'AQQA!4&J+Q!/nI'H^!#7,f_f0Q!+0=DO!&97B!#lo-SH`!0vm;!&JW8QH]QH_Q!/T7:!t%$!#8_N!&C/[6!&C/6!{h8EOf1Q!u_%!u?6!/Hx67jeS!9,/%!tgUO!&;H^>R!$\A3!05::!&:u?F}f1Q!&9u$!u?U!&57?!vU$!$`/'!#R#>!&aTB!&4w[>q!&4Z^<F!&4Z7!#72>!$Z4,!#75B!&4Z0!#78?!&4Z,!'dIM!%+e1pQD1!#nZ&BQ!$ZO|!#GJ}!,Ee,G|O8SHbO!$iM~!$iM7!&4O1B!#k9-cQB!#L[/SH!#Lje!s+$!$ie,!'eiC!$UJ-!&@o@!'eV3!&59V!z3?GkQGR!&;g&He!sE&He!$ao8!#a8D!5Hm~!5Hm'!#Szf!#?fO!sH:!->Sf!-5AS=PO7SHf!2$p$H!4+C+=!&7x/!},t!yf;8?!%qi/9_Q8!+?d+!%qr/GEQG!/%@%!&7m%A!&7m$!+W-J!s+G!}iP!&7a-!&7^P!-,aG!#HjD!}H7!/\l11aQGjO1SHhO!96\$2SHi!$lX+!5W},SHj!}u'j!}u/SHk!$`5M!4jpD!#9b~!#9bY!sH:G{!}xe!-@]}Hf!38kG!/7@[<x!/6}6!s$,SHlO8SHm!#34a!$d3<!{[>:=!&<,2Ef!#=>,n!'u92E{QEi!-A?%!+<'$DQEkO2QEl!~~MSH!3sy%SHp!#3P]!$eB;!+;['!+;XA3!#3\1!->AC!#3^+!#IlI!&=V[6!&=V9!#NL8!++9:!x\1!$$gu!#42~!#42+!#3h,!$M+$q!#<Eg!#<35!/1>0HcQ!/0h0SHr!zhX!#zG+Ex!#Eb9!&h{K!++8@!~A6!$s%T!//+~!//+p!$S;-JO8SHsO8SH!-Zs&Hu!#6Ig!vt8!/+}4!#64+vQ!/'kCHw!#57R!+;<L!yY%!+;:&!$6_6!&,n\O!&>Sa>R!${96!#Z-:!&>B?!&>1;!{d@!-~R~!-~R{H@O8!#5Iz!-|o3!{-,xQ!-|J'H!,A6D!#5UFGG!&n&I!#5U:!&<9A!}_6!#5UU!$0},!#3HgSHz!#3K9uQ!~gUSH{!~jE;!~j~Q!&9I?HzQ!to$?!+6eH!%0@+!$K9:!&9n[>q!&9na<F!&9n`<4!&9n];n!&9n]Ct!&9TNCv!$}ZECx!$}Z,!$3A=!$Wv$!$|t$!%Wq3H|!$|t,5Z!3pk'H!6S@'G!0_>-5GO2Q<@O3SH~Q5;!t<&!3o+%<O2SI!6L3&90O2SI1!tR/f!,6=8I2!$}Z&93!#gHYGR!+0u+SI3!$W#,I4!$/UN!$m&C!%5:,HbO8SI5O8SI6!$RRqI7!ur?8a!&2R%!$W9mI8!'R8+;QD]!%lRD!#f%+!&8#EQ!$ro394!#4R/I7Q!tQ$!'zA1!tFISI9!tI6!&3ka!$lw$!|>4I:!$lw6!#ONs!$l=D!ziPqO8SI;O8SI<!#@>s9HQ:R!,IP&^Q!,RA6SI=!#@%VZ!%g^;!%g\-Zf[!'qK=!x;&D!x;9>!&2M^Cx!&2M6!#7/=H|!$f@,H}Q!#6A-I0Q!#6''I2!$f@&!#5g[!$ep'GR!$ep8!zKN!#aA,I6!$`nsI?!uM?H!ys1!,Od'I@!#Fv^!#5W6A!#5W/p!%{'sQ!$]l3!#5Y2?Q!tS$!,rrD!tHK!&3>[I:!$X]6!#5;~!#5;8!z8/<!#N%u!-'n$!&Mo$!#\7cG_!%u=IZf[!'g/=I>!&2>^Cx!&2>]Cv!&2>NCx!$QpHH|!$Qp,!#5LAQ!#5L5!,_4'E:!&@s>Q!$Fz3!|n1!#68JGk!s/&:L!&Vw0!#t;6HhO2SIB!&3e2GkO3SIC!so,!#ti%cO2SIDO3!&Wu@!|HF!$#3C!&-A~!&-A+!#so~!#so+!/sXD!#~'-UO8!s$3!#~%~!#3N$!&&E,!#ht$!0ME-BaQBp!'e5%9cQ!'d{]!#:}U!&0N-!&0KN!#9F7e!#9F]B!#G[~!#G[J!{Z,I;!#9Fx:SQ!#FkXg!#FkeI>!&/G^Cx!&/GNCz!$NcHC|!$Nc,!,p^@!$Nc%!%,e9!y4@!&--~!&--Y!$Mj&!$MlgIE!u~9!,c01HxQ!,b[sIF!%r++t!&,}'?!,TUL!zm<9Q!$Ke3!$\~1IEQIFQ!,U=7!&$<[DD!$J\6!tD4f0Q!%|8$!%|28!%|02^!-YyB!%{i]Cz!%{i7!}&?!$H[0!},@!$H[,!%7oREVQEW!$Gu~!$GuBI5!#=xqB!$G&KEYQ!$Fau!|v'!%{|z9Q!$-E6!-#[9!x`1!xf-!#G+'!$;w'!&x2+N!$<$%!#G^9DrQGa!#F|>!#rlE!#F|C!%uF~!%uF7!$89~!$89<8S!%u=/!$6y{!zB%!%|a[FSI!%u76!%|S[DD!$$@9!#yp~!z&~!z&St!z&p!yp9!,Dq3HnQ!,D,'IH!#?Ic!$/o2!%|%U^f_OCSII!#5B;DL!%|&aCz!#yd0`!#YFRx!%{|]Cv!%{|]F2!%{b]F3!%z{,!%yt$!,/C=;_!%yJFm!%yJF3!%yJ2fXO2SIJQ!,,C'XO2Q15fX!%yG$<0O3SIKQ4!6dY'!sK$ZO2SILQ15fZ!%yP$I!9T21Ff1Q!4l5;IN!#{W&9pQ5Z!4le&IO!#{/$!s6&!+sS%\O2Q<DO3SIPQ5A!tT'5!6fB&I!/%Z%f^O2SI!%yB3!+w'5IS!#{R'w!#{R\!$ct'SIT!sE&IT!$Qp/IU!$6>M!%s`f!'L2,!%s?%IV!#C>~!#C>2!%sA%2!$Y8+!%NWl!&]]+n!#|%5!#JZ4!#|%N9[!#|%4x!y0K!xT/!&#9~!&#9'!&hb,G|O8SI!&x3~!&x35!%~o$GT!$%QmQ!$#Cv!%mG%!#42;X!$#K39q!#QY/!%p]&!#{j?!#[y+!/:l<!%c3/!t^<Y!#{n^<3!#{n6IJQ!#7a-ILQ!#7M'IN!#{n&9pQIOQ!#6[-IQQ!#6G'IS!#{n'!%1L1KQHN!}L0p!}LE!%/e-!}LGN!}L?!%Y8'!#wtJ!tFC!#wr\X!#wr3!yb3!%T#%!#toA!yd,!,'b<IY!#tk^<3!#tk=0!#@DA;m!#tkN<3!#tk,!zIBB!zIJQ!#=N>Q!#=H/!$L1S!+m+~!+m+7!%Fh&!#7dg!u{8!%Fg'FbQ!%1rf!~N/!'#K&!~H?!#`H-!#|}<9[!#yN4x!xPV!%GQ~!%GQM!#=7,!%GL&!#hnhZ!u~9!+xn/^Q!+xAmI[Q!+gl7!#tS\X!#tS3!#6#1IZQI[!#qb%[!#6&9!$'qOY!#qe^<3!#qeN<E!#qe,!+oS@!#qe%!+oPC!#qe%!%G81!+I@&jfg!+I@?7l!#lk36!#FW;!|j1!#L^0!$&]+pQ!$&;$!#Li%\!#Li&\!#bG7!#s9D!6cJE!+U{~!+U{M!%&0f!+U{DH!6-gC!+VE,=!0[k/!#9CmB!$&i?:7!+MI/Hx!0Ao/Cd!-;I$=!1:c'@!-;6$B!#4FC!s+G!#J}O!&v~-?!&v{?!#lK0!$&x6!#uc[F!#uc4!%PH0!#:zE!+_T~!+_T~!+_T6!|W-!+^=l!ze7!+^:0!$ecjo!&wXA!#A&HFF!#zL^<E!#zL6!#9i?!#zL,!#9lB!#zL,6!#^`QG6QG7!%;{O!$m,qIV!#5[qB!#X^Cb!$+M&U!#5d%C!'W[/SI]!#4}j!s+$!#^I+ER!#za8!$+bD!#za<:<!#>lE!xg1!s%$!%6e~!%6e~!%6eA!#IB-l!#4Zc!%33fG@QHo!#4xC!ysC!#z%;Q!#y>pF!#y>7!#;E3!um6!#y>U!+A>~!+A>zHs!ylr!vk8!+A>4!#yVrQ!#xs=FF!#xsa<E!#xs@!#]NB<3!#xs];m!#xs]Cs!#xs,!#x6$!$sY=;l!#wiF2!#wi,!#tmX!,8l'GRQBO!$2f;G`!$2o+!++C/!$RoW=L!|GD!$jNNIWO8SI^O8SI_!#>,~!#>,2;5!$ct%FBQ!$ch0SI!4+>&Ia!#=vg!'wD$\fTO3SIbQ!8L0$!#=q%O1SI!9r<,O!2Q;/[O2SId!#>P%12f^f[!'wA&IefT!s6&!#>d'!$+&0QfRfVfW!$dV>2!#n',!#ET$?S!zIQI3QI4!$iX[!x_~!x_5HHQ!x>jIbQ1BQ!w}2!wn+!w`j!#lL+!6rZR;l!#lL,!#4Z$!#lL>2!#lL,!#JBPbQFpO!'l,{I^!#Iv~!#Iv4!#eU$I`!#;~K!y?H!~K$57O!'_Q&!y>u~!xY2!#c^<:G!#c^,!#9hXICQBO!#al'f!~d'f!#alY!$V#~!$V#7!sH;!#X;OrO!#X;jB!$'7Q!$V~'!#QB{GXQ1B!#kq&!#55,!'gE/!#l3-!sQ$!'gEE!#QO'P!zl/BJ!#i=H!zJ-;!s/7;1!$Lv&!#K,K!$D{~!$D{7!sH:!#Jc,!sH:!%Nf-h!#Qs}B!#gT?!s%&>Q10f5f2!-{R/!s;$6!70O0!s<&7!1|S/!sf+!1|=-QC!3NW+QHvQ!0xW~!0xW$f0!'oVBbfXO1QGX!{@2N!{B+F!{B-!1ka0:G!'CM,a2n!wU%a!#LZR2!#LZ,`!#>AUs!#M?ZF!-O[-!+-6Sr!$FO,!72Z^!'BLE!'CSL:YQ!7%d'!6{=%:s!6{=$:s!6zh=!{s@!#NJ1O!$zL&eg015RQ10g016;!s9$FO2Q1g!$z'7!#4`'!5Pm15!2$F&>;O!:7LC!5O\E!3k6?[Q1!5kC$rO3Q1{g016d!s?$rQ27!5j7'!t2D!2<p;:`!sd\6\!96~0!sdQ!%mk:w!10;5!vXXr!5q_/!srC!5SD[C1!5Rr0!74+$!#8Zi!#?tW!&r/$!8Gu$!8aU$!;F$%1!6A%$!5c:%2!75L%Q!3/7$9!s0%!41l$!&rH&12Q1F!4YU$!#y^%@cO!9cS+Q=3O2Q15Q=3!7%0>!#8y`!#AP>4!12O&:!3%S$3!6FM-1SIgO2fK!70d%!#99'IQIgf5f<f=f?f@fCfDfE!$?T6!s+$!70d'O6Q;<f4!7&j<Q:nO6Q:oQ!7&:6;=Q!7%u3!7#e&Q!7#O'!7#<+;>!7#<;;=O5O6Q:xg017!7&1+!7#&;!y53!6~W,!#5%$>;!:3B%!#4zB2X!#4oZ!6qT%Q2Y!5\9+O6!}$Z2S!5^NG!#3~P20!2XV+!t$C!6u#\P!0z'AWQ1{Q!<A[,!#3\+{!#LFu!y8;!527$?2Q84Q=\!#DG&Q!7$b,6Q1<!+dUK!#LcOf0Q!6t5>Q:}!6t8+fD!$HS7!6~26!uV-!#o\1!6}KD!{]:;3!{$E!<$UE!yb[2VQ!6{'/!}<A\Q2>!6}R+!y`Z!$+79HHQ;6!5uI%7Q2c!#8a$2ef5!#8^?!y,7!$+3+;:!6y|;BfC!:][7!6vm&b2N!6vm$bf0O1i2c1sn200112c!#E_5!3DR%!#6v%!76j-BfAO3f:O3g0192fDfAf:O3O3ei2d2Gb!sd$d!s+$Wi2e3Gr!$=}$ei2f2G!,9a$!7t7$V!s+$Ui2g3B!sK&gi2h2B!sK%!<Fv$Ti2i2Hb!u/$i!s+$0i2j4Hovf!s4$ji2k3Hc!uP%!:/}$Si2l3LBC!s3$li2m3H!s3&mi2n2H!:LF$!:I+$Gi2o2!sD&oi2p3!s~'pi2q1c!s1$qo").
Qed.

Lemma L2I_ext : forall c c' ovf, L2I c ovf -> (forall b, 0 <= b < 16 -> c' b = c b) -> L2I c' ovf.
Proof.
  intros c c' ovf [NN Z0 HI0 KRE TOT MLc OV] E. pose proof (ML_range t _ _ _ _ _ _ _ _ HR). constructor.
  - intros b Hb. rewrite E by lia. apply NN. lia.
  - rewrite E by lia. exact Z0.
  - intros b Hb. rewrite E by lia. apply HI0. lia.
  - assert (EK : KR t c' = KR t c).
    { unfold KR. apply zsum_ext. intros i Hi. rewrite E by lia. reflexivity. }
    rewrite EK. exact KRE.
  - assert (ET : zsum c' 0 16 = zsum c 0 16) by (apply zsum_ext; intros; apply E; lia).
    rewrite ET. exact TOT.
  - rewrite E by lia. exact MLc.
  - exact OV.
Qed.

Lemma gb2_ok_intro : forall f s FC DL HP HL HMx DP BC OL SL MC ovf,
  let X := bt_upd s t FC DL HP HL HMx DP BC OL SL MC in
  let r := gen_bitlen_find (Z.to_nat ML) X (ML - 1) in
  0 <= r -> (0 < ovf - 2 -> gb2_ok ML f (bt_upd s t FC DL HP HL HMx DP (bl_adj ML BC r) OL SL MC) (ovf - 2)) ->
  gb2_ok ML (S f) X ovf.
Proof.
  intros f s FC DL HP HL HMx DP BC OL SL MC ovf. cbv zeta. intros Hr Hrest. cbn [gb2_ok]. split; [exact Hr|].
  repeat (first [rewrite bt_bl_count_get | rewrite bt_bl_count_set]). unfold bl_adj in Hrest.
  destruct (Z.ltb_spec 0 (ovf - 2)); [apply Hrest; assumption | exact I].
Qed.

(* [comment removed for export] *)
Lemma loop2_run : forall f k s FC DL HP HL HMx DP BC OL SL MC,
  (Z.of_nat f >= k) -> 1 <= k ->
  L2I (arr_get BC) (2 * k) -> arr_len BC = 16 ->
  let X := bt_upd s t FC DL HP HL HMx DP BC OL SL MC in
  exists BC',
    gen_bitlen_loop2 f X ML (2 * k) = bt_upd s t FC DL HP HL HMx DP BC' OL SL MC
    /\ L2I (arr_get BC') 0 /\ arr_len BC' = 16
    /\ gb2_ok ML f X (2 * k).
Proof.
  induction f as [|f IH]; intros k s FC DL HP HL HMx DP BC OL SL MC Hf Hk HI LBC; [lia|]. cbv zeta.
  pose proof (ML_range t _ _ _ _ _ _ _ _ HR) as RML.
  rewrite (GL2_step t ML). cbv zeta.
  set (r := gen_bitlen_find (Z.to_nat ML) (bt_upd s t FC DL HP HL HMx DP BC OL SL MC) (ML - 1)).
  destruct (L2_find (arr_get BC) (2 * k) HI ltac:(lia)) as (r0 & Hr0 & Cr0).
  assert (Hr : r0 <= r <= ML - 1).
  { split; [| apply find_le]. apply find_ge; [lia|]. rewrite bt_bl_count_get. exact Cr0. }
  assert (Cr : arr_get BC r <> 0).
  { pose proof (find_nz (Z.to_nat ML) (bt_upd s t FC DL HP HL HMx DP BC OL SL MC) (ML - 1) ltac:(subst r; lia)) as X.
    rewrite bt_bl_count_get in X. exact X. }
  pose proof (L2_step (arr_get BC) (2 * k) r HI ltac:(lia) ltac:(lia) Cr) as HI'.
  pose proof (bl_adj_get (arr_get BC) (2 * k) BC r HI ltac:(intros; reflexivity) LBC ltac:(lia) Cr ltac:(lia)) as AG.
  pose proof (L2I_ext _ (arr_get (bl_adj ML BC r)) _ HI' AG) as HI2.
  assert (LBC' : arr_len (bl_adj ML BC r) = 16) by (unfold bl_adj; rewrite !arr_len_set; exact LBC).
  replace (2 * k - 2) with (2 * (k - 1)) in * by lia.
  destruct (Z.ltb_spec 0 (2 * (k - 1))) as [Ck|Ck].
  - destruct (IH (k - 1) s FC DL HP HL HMx DP (bl_adj ML BC r) OL SL MC ltac:(lia) ltac:(lia) HI2 LBC') as (BC' & EQ & HIf & LBCf & GB).
    exists BC'. split; [exact EQ|]. split; [exact HIf|]. split; [exact LBCf|].
    apply gb2_ok_intro; [lia|]. intros _. fold r. replace (2 * k - 2) with (2 * (k - 1)) by lia. exact GB.
  - exists (bl_adj ML BC r). split; [reflexivity|]. replace (2 * (k - 1)) with 0 in HI2 by lia.
    split; [exact HI2|]. split; [exact LBC'|].
    apply gb2_ok_intro; [lia|]. intros X. exfalso. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Record DLI (DL : arr) : Prop := {
  dli_leaf : forall i, HM < i < 573 -> leafb i = true -> 1 <= arr_get DL (nd i) <= ML;
  dli_zero : forall u, 0 <= u < E -> arr_get FC2 u = 0 -> arr_get DL u = 0;
  dli_len : arr_len DL = tsize t;
  dli_rng : forall u, 0 <= arr_get DL u < 65536 }.

Lemma nleaf_step : forall h, HM + 1 <= h -> nleaf (h + 1) = nleaf h + zind (leafb h).
Proof.
  intros h Hh. unfold nleaf. replace (Z.to_nat (h + 1 - HM - 1)) with (S (Z.to_nat (h - HM - 1))) by lia.
  rewrite zsum_snoc. replace (HM + 1 + Z.of_nat (Z.to_nat (h - HM - 1))) with h by lia. reflexivity.
Qed.

Lemma nleaf_base : nleaf (HM + 1) = 0.
Proof. unfold nleaf. replace (Z.to_nat (HM + 1 - HM - 1)) with 0%nat by lia. reflexivity. Qed.

(* [comment removed for export] *)
Definition S_opt (DL : arr) : Z :=
  zsum (fun i => zind (leafb i) * (arr_get FC2 (nd i) * (arr_get DL (nd i) + xbits t (nd i)))) (HM + 1) (Z.to_nat (572 - HM)).

(* [comment removed for export] *)
Lemma S_opt_set : forall DL p v, HM < p < 573 -> leafb p = true -> arr_len DL = tsize t -> 0 <= v < 2 ^ 16 ->
  S_opt (arr_set DL (nd p) (wrap16 v)) = S_opt DL + arr_get FC2 (nd p) * (v - arr_get DL (nd p)).
Proof.
  intros DL p v Hp Lp LDL Hv. pose proof (HM_range _ _ _ _ _ _ _ _ _ HR). pose proof (elems_range t). pose proof (hr_L _ _ _ _ _ _ _ _ _ HR).
  pose proof (nd_cases _ _ _ _ _ _ _ _ _ HR p ltac:(unfold tail; lia)) as NC.
  unfold S_opt.
  transitivity (zsum (fun i => zind (leafb i) * (arr_get FC2 (nd i) * (arr_get DL (nd i) + xbits t (nd i)))
                              + (if i =? p then arr_get FC2 (nd p) * (v - arr_get DL (nd p)) else 0)) (HM + 1) (Z.to_nat (572 - HM))).
  - apply zsum_ext. intros i Hi. rewrite arr_get_set. unfold arr_inb. rewrite LDL.
    destruct (Z.eqb_spec i p) as [->|Nip].
    + rewrite Z.eqb_refl, Lp. replace ((0 <=? nd p) && (nd p <? tsize t)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le | apply Z.ltb_lt]; lia).
      cbn [andb zind]. rewrite wrap16_id by lia. lia.
    + destruct (Z.eqb_spec (nd p) (nd i)) as [Epi|Npi]; cbn [andb]; [|lia].
      exfalso. apply Nip. symmetry. apply (hr_inj _ _ _ _ _ _ _ _ _ HR p i); [unfold RefDeflSafeB3.HM in *; lia | unfold RefDeflSafeB3.HM in *; lia | exact Epi].
  - rewrite zsum_add. rewrite (zsum_single (fun i => if i =? p then _ else 0) (HM + 1) (Z.to_nat (572 - HM)) p); [| lia |].
    + rewrite Z.eqb_refl. reflexivity.
    + intros i Hi Ni. replace (i =? p) with false by (symmetry; apply Z.eqb_neq; exact Ni). reflexivity.
Qed.

(* [comment removed for export] *)
Definition S_stat : Z := zsum (w_stat t FC2 HPf) (HM + 1) (Z.to_nat (572 - HM)).

Lemma S_opt_pass1 : forall DL, (forall u, arr_get DL u = dl_at t L DLf HPf 573 u) ->
  S_opt DL = zsum (w_opt t FC2 L HPf) (HM + 1) (Z.to_nat (572 - HM)).
Proof.
  intros DL HDL. pose proof (HM_range _ _ _ _ _ _ _ _ _ HR). unfold S_opt. apply zsum_ext. intros i Hi. unfold w_opt.
  rewrite HDL. unfold dl_at. destruct (tid_nd _ _ _ _ _ _ _ _ _ HR i ltac:(unfold tail; lia)) as [T P]. rewrite T, P.
  replace (i <? 573) with true by (symmetry; apply Z.ltb_lt; lia). cbn [andb]. reflexivity.
Qed.

(* [comment removed for export] *)
Lemma loop3i_run : forall f s DL BC (B : Z) OL SL bits n h,
  (Z.of_nat f >= h - HM) -> HM + 1 <= h <= 573 -> 0 <= n <= nleaf h -> 1 <= bits <= ML ->
  DLI DL -> OL = wrap64 (B + S_opt DL) ->
  let X := bt_upd s t FCf DL HPf 1 HM DPf BC OL SL mc in
  exists DL' OL' h',
    gen_bitlen_loop3i f X t mc bits n h = (bt_upd s t FCf DL' HPf 1 HM DPf BC OL' SL mc, h')
    /\ HM + 1 <= h' <= h /\ nleaf h' = nleaf h - n
    /\ DLI DL' /\ OL' = wrap64 (B + S_opt DL')
    /\ gb3i_ok t mc f X bits n h.
Proof.
  induction f as [|f IH]; intros s DL BC B OL SL bits n h Hf Hh Hn Hbits HDL HOL; cbv zeta.
  - exists DL, OL, h. cbn [gen_bitlen_loop3i gb3i_ok]. assert (n = 0 \/ h = HM) by lia.
    pose proof nleaf_base. destruct H as [->| ->]; [| ]. 1: { split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [exact HDL|]. split; [exact HOL | exact I]. }
    exfalso. lia.
  - rewrite (GL3i_step t mc). cbn [gb3i_ok].
    destruct (Z.eqb_spec n 0) as [N0|N0]; cbn [negb].
    + exists DL, OL, h. split; [reflexivity|]. split; [lia|]. split; [lia|]. split; [exact HDL|]. split; [exact HOL | exact I].
    + (* [comment removed for export] *)
      assert (Hh1 : HM + 1 <= h - 1).
      { destruct (Z_lt_le_dec (HM + 1) h) as [|C0]; [lia|]. exfalso. replace h with (HM + 1) in Hn by lia. rewrite nleaf_base in Hn. lia. }
      pose proof (HM_range _ _ _ _ _ _ _ _ _ HR) as RHM. pose proof (hr_L _ _ _ _ _ _ _ _ _ HR) as RL. pose proof (elems_range t) as RE.
      pose proof (hr_mc _ _ _ _ _ _ _ _ _ HR) as Rmc. pose proof (ML_range t _ _ _ _ _ _ _ _ HR) as RML.
      assert (Th : tail L (h - 1)) by (unfold tail; lia).
      pose proof (nd_cases _ _ _ _ _ _ _ _ _ HR (h - 1) Th) as NC. pose proof (leaf_mc _ _ _ _ _ _ _ _ _ HR (h - 1) Th) as LM.
      pose proof (nleaf_step (h - 1) ltac:(lia)) as NS. replace (h - 1 + 1) with h in NS by lia.
      assert (HG : 0 <= heap_get (bt_upd s t FCf DL HPf 1 HM DPf BC OL SL mc) (h - 1) < 573).
      { unfold heap_get. rewrite bt_heap. change (arr_get HPf (h - 1)) with (nd (h - 1)). lia. }
      rewrite (GB3i_flat t mc). cbv zeta. change (arr_get HPf (h - 1)) with (nd (h - 1)).
      destruct (Z.ltb_spec mc (nd (h - 1))) as [Ci|Cl].
      * (* [comment removed for export] *)
        unfold RefDeflSafeB3.leafb in NS. replace (RefDeflSafeB3.nd HPf (h - 1) <? E) with false in NS by (symmetry; apply Z.ltb_ge; lia). cbn [zind] in NS.
        destruct (IH s DL BC B OL SL bits n (h - 1) ltac:(lia) ltac:(lia) ltac:(lia) Hbits HDL HOL) as (DL' & OL' & h' & EQ & R1 & R2 & R3 & R4 & R5).
        exists DL', OL', h'. split; [exact EQ|]. split; [lia|]. split; [lia|]. split; [exact R3|]. split; [exact R4|].
        split; [lia|]. split; [exact HG|]. exact R5.
      * assert (Lf : leafb (h - 1) = true) by (unfold RefDeflSafeB3.leafb; apply Z.ltb_lt; lia).
        rewrite Lf in NS. cbn [zind] in NS.
        destruct (Z.eqb_spec (arr_get DL (nd (h - 1))) bits) as [Eb|Nb].
        -- destruct (IH s DL BC B OL SL bits (n - 1) (h - 1) ltac:(lia) ltac:(lia) ltac:(lia) Hbits HDL HOL) as (DL' & OL' & h' & EQ & R1 & R2 & R3 & R4 & R5).
           exists DL', OL', h'. split; [exact EQ|]. split; [lia|]. split; [lia|]. split; [exact R3|]. split; [exact R4|].
           split; [lia|]. split; [exact HG|]. exact R5.
        -- assert (HDL' : DLI (arr_set DL (nd (h - 1)) (wrap16 bits))).
           { destruct HDL as [A0 B0 Cq D0]. constructor.
             - intros i Hi Li. rewrite arr_get_set. destruct (_ && _); [rewrite wrap16_id by lia; lia | apply A0; assumption].
             - intros u Hu Fu. rewrite arr_get_set. destruct (Z.eqb_spec (nd (h - 1)) u) as [Eu|Nu]; cbn [andb]; [| apply B0; assumption].
               exfalso. rewrite <- Eu in Fu. destruct NC as [[_ X]|X]; [exact (X Fu) | lia].
             - rewrite arr_len_set. exact Cq.
             - intros u. rewrite arr_get_set. destruct (_ && _); [apply wrap16_range | apply D0]. }
           assert (HOL' : wrap64 (OL + (bits - arr_get DL (nd (h - 1))) * arr_get FCf (nd (h - 1))) = wrap64 (B + S_opt (arr_set DL (nd (h - 1)) (wrap16 bits)))).
           { rewrite HOL, wrap64_add_l. rewrite (S_opt_set DL (h - 1) bits) by (try lia; try exact Lf; apply (dli_len _ HDL)).
             rewrite (hr_fc _ _ _ _ _ _ _ _ _ HR) by lia. f_equal. lia. }
           destruct (IH s (arr_set DL (nd (h - 1)) (wrap16 bits)) BC B (wrap64 (OL + (bits - arr_get DL (nd (h - 1))) * arr_get FCf (nd (h - 1)))) SL bits (n - 1) (h - 1)
                     ltac:(lia) ltac:(lia) ltac:(lia) Hbits HDL' HOL') as (DL' & OL' & h' & EQ & R1 & R2 & R3 & R4 & R5).
           exists DL', OL', h'. split; [exact EQ|]. split; [lia|]. split; [lia|]. split; [exact R3|]. split; [exact R4|].
           split; [lia|]. split; [exact HG|]. exact R5.
Qed.

(* [comment removed for export] *)
Lemma loop3_run : forall f s DL BC B OL SL bits h,
  (Z.of_nat f >= bits) -> 0 <= bits <= ML -> HM + 1 <= h <= 573 ->
  zsum (arr_get BC) 1 (Z.to_nat bits) <= nleaf h -> (forall b, 1 <= b <= ML -> 0 <= arr_get BC b) ->
  DLI DL -> OL = wrap64 (B + S_opt DL) ->
  let X := bt_upd s t FCf DL HPf 1 HM DPf BC OL SL mc in
  exists DL' OL',
    gen_bitlen_loop3 f X t mc bits h = bt_upd s t FCf DL' HPf 1 HM DPf BC OL' SL mc
    /\ DLI DL' /\ OL' = wrap64 (B + S_opt DL')
    /\ gb3_ok t mc f X bits h.
Proof.
  induction f as [|f IH]; intros s DL BC B OL SL bits h Hf Hbits Hh Hdem Hnn HDL HOL; cbv zeta.
  - exists DL, OL. cbn [gen_bitlen_loop3 gb3_ok]. split; [reflexivity|]. split; [exact HDL|]. split; [exact HOL | exact I].
  - rewrite (GL3_step t mc). cbn [gb3_ok]. rewrite bt_bl_count_get.
    destruct (Z.eqb_spec bits 0) as [B0|B0]; cbn [negb].
    + exists DL, OL. split; [reflexivity|]. split; [exact HDL|]. split; [exact HOL | exact I].
    + assert (Hc : 0 <= arr_get BC bits <= nleaf h).
      { pose proof (Hnn bits ltac:(lia)). split; [lia|].
        pose proof (zsum_ge_point (arr_get BC) 1 (Z.to_nat bits) bits ltac:(intros; apply Hnn; lia) ltac:(lia)). lia. }
      destruct (loop3i_run 574 s DL BC B OL SL bits (arr_get BC bits) h ltac:(pose proof (HM_range _ _ _ _ _ _ _ _ _ HR); lia) Hh Hc ltac:(lia) HDL HOL)
        as (DL1 & OL1 & h1 & EQ1 & R1 & R2 & R3 & R4 & R5).
      rewrite EQ1.
      destruct (IH s DL1 BC B OL1 SL (bits - 1) h1 ltac:(lia) ltac:(lia) ltac:(lia)) as (DL' & OL' & EQ & D' & O' & G'); try assumption.
      { replace (Z.to_nat bits) with (S (Z.to_nat (bits - 1))) in Hdem by lia. rewrite zsum_snoc in Hdem.
        replace (1 + Z.of_nat (Z.to_nat (bits - 1))) with bits in Hdem by lia. lia. }
      exists DL', OL'. split; [exact EQ|]. split; [exact D'|]. split; [exact O'|]. split; [exact R5|]. exact G'.
Qed.

(* [comment removed for export] *)
Lemma DLI_pass1 : forall DL, (forall u, arr_get DL u = dl_at t L DLf HPf 573 u) -> arr_len DL = tsize t -> DLI DL.
Proof.
  intros DL HDL LDL. pose proof (HM_range _ _ _ _ _ _ _ _ _ HR). pose proof (ML_range t _ _ _ _ _ _ _ _ HR).
  constructor.
  - intros i Hi Li. rewrite HDL. unfold dl_at.
    destruct (tid_nd _ _ _ _ _ _ _ _ _ HR i ltac:(unfold tail; lia)) as [T P]. rewrite T, P.
    replace (i <? 573) with true by (symmetry; apply Z.ltb_lt; lia). cbn [andb].
    pose proof (C_range _ _ _ _ _ _ _ _ _ HR i ltac:(unfold tail; lia)). pose proof (C_pos _ _ _ _ _ _ _ _ _ HR i ltac:(lia)). lia.
  - intros u Hu Fu. rewrite HDL. unfold dl_at.
    destruct (tid L HPf u) eqn:Tu; cbn [andb].
    + exfalso. apply (tid_true _ _ _ _ _ _ _ _ _ HR) in Tu. destruct Tu as [Tu Eu].
      destruct (nd_cases _ _ _ _ _ _ _ _ _ HR (posof L HPf u) Tu) as [[A B]|A]; rewrite Eu in *; [exact (B Fu) | lia].
    + apply (hr_dl0 _ _ _ _ _ _ _ _ _ HR); assumption.
  - exact LDL.
  - intros u. rewrite HDL. unfold dl_at. destruct (_ && _); [| apply (hr_dlr _ _ _ _ _ _ _ _ _ HR)].
    pose proof (C_range _ _ _ _ _ _ _ _ _ HR (posof L HPf u) (posof_range _ _ _ _ _ _ _ _ _ HR u)). lia.
Qed.


Lemma NI_bound : 0 <= NI <= 570.
Proof.
  pose proof (HM_range _ _ _ _ _ _ _ _ _ HR) as RHM. unfold RefDeflSafeB3.NI.
  pose proof (zsum_nonneg (fun i => zind (negb (leafb i) && (C i =? ML))) (HM + 1) (Z.to_nat (573 - HM - 1)) ltac:(intros; apply (proj1 (zind_le1 _)))) as A.
  pose proof (zsum_mono (fun i => zind (negb (leafb i) && (C i =? ML))) (fun _ => 1) (HM + 1) (Z.to_nat (573 - HM - 1)) ltac:(intros; apply (proj2 (zind_le1 _)))) as B.
  rewrite zsum_const1 in B. lia.
Qed.

(* [comment removed for export] *)
Theorem gen_bitlen_run : forall s BC OL SL,
  arr_len BC = 16 -> 0 <= OL < 2 ^ 64 -> 0 <= SL < 2 ^ 64 ->
  let s7 := bt_upd s t FCf DLf HPf 1 HM DPf BC OL SL mc in
  let s8 := set_bl_count s7 (arr_fill (ds_bl_count s7) 0 (MAX_BITS + 1) 0) in
  let s9 := set_Len s8 t (heap_get s8 (ds_heap_max s8)) 0 in
  (exists DL' BC' OL' SL',
      gen_bitlen s7 t = bt_upd s t FCf DL' HPf 1 HM DPf BC' OL' SL' mc
      /\ DLI DL' /\ OL' = wrap64 (OL + S_opt DL') /\ SL' = (if stree_has t then wrap64 (SL + S_stat) else SL) /\ arr_len BC' = 16
      /\ (forall b, 0 <= b < 16 -> 0 <= arr_get BC' b <= 572))
  /\ gb1_ok t mc 573%nat s9 (ds_heap_max s9 + 1) 0
  /\ (let '(s10, ovf) := gen_bitlen_loop1 573%nat s9 t mc (sd_extra_base t) ML (ds_heap_max s9 + 1) 0 in
      (ovf <> 0 -> gb2_ok ML 573%nat s10 ovf /\ gb3_ok t mc (Z.to_nat ML) (gen_bitlen_loop2 573%nat s10 ML ovf) ML HEAP_SIZE)).
Proof.
  intros s BC OL SL LBC HOL HSL. cbv zeta.
  pose proof (HM_range _ _ _ _ _ _ _ _ _ HR) as RHM. pose proof (ML_range t _ _ _ _ _ _ _ _ HR) as RML.
  unfold gen_bitlen. autorewrite with btupd.
  set (s9 := bt_upd s t FCf (arr_set DLf (arr_get HPf HM) (wrap16 0)) HPf 1 HM DPf (arr_fill BC 0 (MAX_BITS + 1) 0) OL SL mc) in *.
  pose proof (L1_init _ _ _ _ _ _ _ _ _ HR s BC OL SL LBC HOL HSL) as I0. fold s9 in I0.
  pose proof (L1_run _ _ _ _ _ _ _ _ _ HR 573 s BC OL SL (HM + 1) s9 0 I0 ltac:(lia)) as [I1 G1].
  destruct (gen_bitlen_loop1 573 s9 t mc (sd_extra_base t) ML (HM + 1) 0) as [X10 ovf] eqn:ER1. cbn [fst snd] in I1.
  destruct I1 as [Hh (DL10 & BC10 & OL10 & SL10 & EX & HDL10 & LDL10 & HBC10 & LBC10 & HOL10 & HSL10) Hovf].
  replace (Z.to_nat (573 - HM - 1)) with (Z.to_nat (572 - HM)) in HBC10, HOL10, HSL10, Hovf by lia.
  assert (D10 : DLI DL10) by (apply DLI_pass1; assumption).
  assert (O10 : OL10 = wrap64 (OL + S_opt DL10)) by (rewrite HOL10, (S_opt_pass1 DL10 HDL10); reflexivity).
  assert (S10 : SL10 = (if stree_has t then wrap64 (SL + S_stat) else SL)) by (rewrite HSL10; reflexivity).
  rewrite (ovf_identity _ _ _ _ _ _ _ _ _ HR) in Hovf.
  split; [| split; [exact G1 |]].
  - subst X10. destruct (Z.eqb_spec ovf 0) as [Z0|NZ].
    + exists DL10, BC10, OL10, SL10. split; [reflexivity|]. split; [exact D10|]. split; [exact O10|]. split; [exact S10|]. split; [exact LBC10|].
      intros b Hb. rewrite HBC10 by exact Hb. pose proof (cnt_bound t L HPf b (HM + 1) (Z.to_nat (572 - HM))). pose proof (HM_range _ _ _ _ _ _ _ _ _ HR). lia.
    + pose proof (L2_init) as L20.
      assert (HI : L2I (arr_get BC10) (2 * NI)).
      { apply (L2I_ext cntL); [exact L20|]. intros b Hb. rewrite HBC10 by exact Hb. reflexivity. }
      assert (NIB : 1 <= NI <= 570) by (pose proof NI_bound; lia).
      rewrite Hovf.
      destruct (loop2_run 573 NI s FCf DL10 HPf 1 HM DPf BC10 OL10 SL10 mc ltac:(lia) ltac:(lia) HI LBC10) as (BC' & EQ2 & HI2 & LBC' & GB2).
      rewrite EQ2.
      destruct (loop3_run (Z.to_nat ML) s DL10 BC' OL OL10 SL10 ML 573 ltac:(lia) ltac:(lia) ltac:(lia)) as (DL' & OL' & EQ3 & D' & O' & G3); try assumption.
      { destruct HI2 as [NN Z0 HI0 _ TOT _ _]. rewrite <- TOT.
        replace 16%nat with (S (Z.to_nat ML + (15 - Z.to_nat ML)))%nat by lia.
        rewrite zsum_shift, Z0, zsum_split. replace (0 + 1) with 1 by lia.
        pose proof (zsum_nonneg (arr_get BC') (1 + Z.of_nat (Z.to_nat ML)) (15 - Z.to_nat ML) ltac:(intros; apply NN; lia)). lia. }
      { intros b Hb. apply (l2_nn _ _ HI2). lia. }
      exists DL', BC', OL', SL10. split; [exact EQ3|]. split; [exact D'|]. split; [exact O'|]. split; [exact S10|]. split; [exact LBC'|].
      intros b Hb. exact (L2_bound _ _ b HI2 Hb).
  - intros NZ. subst X10.
    pose proof (L2_init) as L20.
    assert (HI : L2I (arr_get BC10) (2 * NI)).
    { apply (L2I_ext cntL); [exact L20|]. intros b Hb. rewrite HBC10 by exact Hb. reflexivity. }
    assert (NIB : 1 <= NI <= 570) by (pose proof NI_bound; lia).
    rewrite Hovf.
    destruct (loop2_run 573 NI s FCf DL10 HPf 1 HM DPf BC10 OL10 SL10 mc ltac:(lia) ltac:(lia) HI LBC10) as (BC' & EQ2 & HI2 & LBC' & GB2).
    split; [exact GB2|]. rewrite EQ2. unfold HEAP_SIZE.
    destruct (loop3_run (Z.to_nat ML) s DL10 BC' OL OL10 SL10 ML 573 ltac:(lia) ltac:(lia) ltac:(lia)) as (DL' & OL' & EQ3 & D' & O' & G3); try assumption.
    { destruct HI2 as [NN Z0 HI0 _ TOT _ _]. rewrite <- TOT.
      replace 16%nat with (S (Z.to_nat ML + (15 - Z.to_nat ML)))%nat by lia.
      rewrite zsum_shift, Z0, zsum_split. replace (0 + 1) with 1 by lia.
      pose proof (zsum_nonneg (arr_get BC') (1 + Z.of_nat (Z.to_nat ML)) (15 - Z.to_nat ML) ltac:(intros; apply NN; lia)). lia. }
    { intros b Hb. apply (l2_nn _ _ HI2). lia. }
Qed.
End Tail2.
