(*                          (                       ;      the author agreed       ): COMMENT-ONLY edit: the function equalities dsl_choice_pure / dsl_hget_pure are marked
   "do not use in an arm". Every statement is
   unchanged. *)
(*                         for        (claim                   ,            ,    ): D17b/DU/Tr2/Sp/P_mut_model.v = the UBSan
   twin of          's                              (md5             ; image-free in content), by             
                         the one import line of the Tr2/Sp twins moved to D17b/DU/Tr2/Sp (P_u16_u64 8ea71970; P_mut_lib,
   P_tr_M, P_vop_lib: this piece). No statement changed; same names. *)
(*                            , piece                 (RULING    , under       ;     path D17b/DP/Tr2/Sp/P_mut_model.v): the r2
   twin of the 11-15                          (          , Orig r0b; image-free in content), ALL NAMES KEPT, every line
   unchanged but this header and the one import line of the 11-15 D17b/DP/Sp modules, moved to their D17b/DP/Tr2/Sp twins
   (P_u16_u64:       ; P_mut_lib, P_tr_M, P_vop_lib: this piece). Made by                        *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import P_u16_u64 P_mut_lib P_tr_M P_vop_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD DslZlibD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation MDP := (MD PState bptr DslZlib.zt DslZlib.zobj).

(* ====================================================================== *)
(** ** dsl_flag at nbits = 0, dsl_choice, dsl_hget as pure functions *)
(* ====================================================================== *)
Definition flagD (d : DS) : bool * DS :=
  let '(b, d1) := u8D d in (Z.odd b, sd_nbits (sd_bits d1 (Z.shiftr b 1)) 7).

Definition choiceD (n : N) (d : DS) : N * DS :=
  let '(b, d1) := u8D d in ((if (n =? 0)%N then 0%N else (Z.to_N b mod n)%N), d1).

(**                   (              ): a FUNCTION equality, proved with functional_extensionality: Print Assumptions
    of anything that rewrites with it lists functional_extensionality_dep. DO NOT USE IT IN AN ARM; use the pointwise
    choiceD run (bindD over dsl_u8_eval) instead. *)
Lemma dsl_choice_pure : forall n, @dsl_choice PState bptr DslZlib.zt DslZlib.zobj n = pureD (choiceD n).
Proof.
  intros n. unfold dsl_choice. rewrite dsl_u8_pure. apply functional_extensionality. intros d. apply functional_extensionality. intros s.
  rewrite bindD_pure_eval. unfold pureD, ret, retD, choiceD. destruct (u8D d) as [b d1]. reflexivity.
Qed.

Definition hgetD (L : dsl_limits) (kind : Z) (d : DS) : option (N * handle DslZlib.zobj) * DS :=
  let '(start, d1) := choiceD (DSL_HANDLES L) d in
  (match hscan L (N.to_nat (DSL_HANDLES L)) 0 start kind (d_h d1) with
   | None => None
   | Some slot => Some (slot, nthN slot (d_h d1) h_empty)
   end, d1).

(**                   (              ): a FUNCTION equality, proved with functional_extensionality: Print Assumptions
    of anything that rewrites with it lists functional_extensionality_dep. DO NOT USE IT IN AN ARM; use the pointwise
    hgetD run (bindD over the choice run) instead. *)
Lemma dsl_hget_pure : forall L kind, @dsl_hget PState bptr DslZlib.zt DslZlib.zobj L kind = pureD (hgetD L kind).
Proof.
  intros L kind. unfold dsl_hget. rewrite dsl_choice_pure. apply functional_extensionality. intros d. apply functional_extensionality. intros s.
  rewrite bindD_pure_eval. unfold pureD, hgetD. destruct (choiceD (DSL_HANDLES L) d) as [st d1]. cbn [fst snd].
  destruct (hscan L _ 0 st kind (d_h d1)); reflexivity.
Qed.

Lemma choiceD_fun : forall n (d : DS), Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
  choiceD n d = ((if (n =? 0)%N then 0%N else (Z.to_N (fst (obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d))) mod n)%N),
                 sd_pc d (snd (obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d)))).
Proof. intros n d FB PC. unfold choiceD. rewrite (u8D_fun d FB PC). reflexivity. Qed.

Lemma flagD_fun : forall (d : DS), Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d ->
  flagD d = (Z.odd (fst (obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d))),
             sd_nbits (sd_bits (sd_pc d (snd (obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d)))) (Z.shiftr (fst (obyte (d_fe d) (to_bytes (d_prog d)) (d_pc d))) 1)) 7).
Proof. intros d FB PC. unfold flagD. rewrite (u8D_fun d FB PC). reflexivity. Qed.

(* ====================================================================== *)
(** ** the circular scan: kit [hscan] over the D handles = machine [mscan] over V's triples, under [hs_rel] *)
(* ====================================================================== *)
Section Scan.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  Lemma hs_rel_kind : forall dh mh i, hs_rel hp dh mh -> (i < length dh)%nat -> hkd (nth i mh hzero) = h_kind (nth i dh h_empty).
  Proof.
    intros dh mh i R L. pose proof (hs_rel_nth hp dh mh i h_empty hzero R L) as HR.
    destruct (nth i mh hzero) as [[k p] n]. cbn in HR |- *. unfold hkd. cbn. destruct HR as (E & _). exact E.
  Qed.

  Lemma hscan_mscan : forall k i b kind dh mh,
    hs_rel hp dh mh -> length dh = 16%nat -> 0 <= b < 256 -> 0 <= i ->
    hscan DslZlib.Lz k (Z.to_N i) (Z.to_N b mod 16)%N kind dh
    = match mscan k i b kind mh with None => None | Some s => Some (Z.to_N s) end.
  Proof.
    induction k as [|k IH]; intros i b kind dh mh R L B I0; cbn [hscan mscan]; [reflexivity|].
    change (DSL_HANDLES DslZlib.Lz) with 16%N.
    assert (ES : ((Z.to_N b mod 16 + Z.to_N i) mod 16)%N = Z.to_N ((b + i) mod 16)).
    { pose proof (Z.mod_pos_bound b 16 ltac:(lia)). pose proof (Z.mod_pos_bound (b + i) 16 ltac:(lia)).
      apply N2Z.inj. rewrite N2Z.inj_mod, N2Z.inj_add, N2Z.inj_mod, !Z2N.id by lia. change (Z.of_N 16) with 16.
      rewrite Z.add_mod_idemp_l by lia. reflexivity. }
    rewrite ES. rewrite nthN_nth. replace (N.to_nat (Z.to_N ((b + i) mod 16))) with (Z.to_nat ((b + i) mod 16)) by lia.
    rewrite <- (hs_rel_kind dh mh) by (try exact R; rewrite L; pose proof (Z.mod_pos_bound (b + i) 16); lia).
    destruct (Z.eqb_spec (hkd (nth (Z.to_nat ((b + i) mod 16)) mh hzero)) kind) as [E|NE]; [reflexivity|].
    replace (N.succ (Z.to_N i)) with (Z.to_N (i + 1)) by lia. apply IH; auto. lia.
  Qed.
End Scan.

(* ====================================================================== *)
(** ** byte-list bridges *)
(* ====================================================================== *)
Lemma to_bytes_app : forall a b, to_bytes (a ++ b) = to_bytes a ++ to_bytes b.
Proof. intros a b. unfold to_bytes. apply map_app. Qed.
Lemma to_bytes_firstn : forall n l, to_bytes (firstn n l) = firstn n (to_bytes l).
Proof. intros n l. unfold to_bytes. rewrite firstn_map. reflexivity. Qed.
Lemma to_bytes_skipn : forall n l, to_bytes (skipn n l) = skipn n (to_bytes l).
Proof. intros n l. unfold to_bytes. rewrite skipn_map. reflexivity. Qed.
Lemma to_bytes_set_nth : forall l i v, to_bytes (set_nth i l v) = upd (to_bytes l) i (Z_to_bv 8 v).
Proof.
  induction l as [|x l IH]; intros [|i] v; try reflexivity. cbn [set_nth]. unfold to_bytes in *. cbn [map upd]. rewrite IH. reflexivity.
Qed.
Lemma nth_to_bytes : forall l i, (i < length l)%nat -> nth i (to_bytes l) (Z_to_bv 8 0) = Z_to_bv 8 (nth i l 0).
Proof. intros l i H. unfold to_bytes. rewrite (map_nth (Z_to_bv 8)). reflexivity. Qed.

(* ====================================================================== *)
(** ** the filler: kit [fill_bytes] / [fill_byte] vs the machine's [fillw] / [mbyte] *)
(* ====================================================================== *)
Lemma mbyte_fill_byte : forall x, (Z_to_bv 8 (mbyte x) : bv 8) = Z_to_bv 8 (fill_byte x).
Proof.
  intros x. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with (2 ^ 8).
  unfold mbyte, fill_byte, m32. change ones32 with (Z.ones 32). change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia.
  change rand_mult_lo with 1332534557. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
  rewrite !Z.shiftr_div_pow2 by lia.
  apply Z.bits_inj'. intros n Hn.
  destruct (Z_lt_dec n 8).
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.div_pow2_bits by lia. rewrite !Z.mod_pow2_bits_low by lia.
    rewrite <- (Z.mod_pow2_bits_low (x * 1332534557) 32 (n + 24)) by lia.
    rewrite <- (Z.mod_pow2_bits_low (x mod 2 ^ 32 * 1332534557) 32 (n + 24)) by lia.
    rewrite <- Zmult_mod_idemp_l. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

(** [fill_bytes] in cons form *)
Lemma fill_bytes_acc : forall k x acc, fill_bytes k x acc = (rev acc ++ fst (fill_bytes k x []), snd (fill_bytes k x [])).
Proof.
  induction k as [|k IH]; intros x acc; cbn [fill_bytes fst snd].
  - unfold rev'. rewrite <- rev_alt. rewrite app_nil_r. reflexivity.
  - rewrite (IH _ (fill_byte (xorshift_next x) :: acc)). rewrite (IH _ [fill_byte (xorshift_next x)]). cbn [rev app fst snd].
    rewrite <- app_assoc. reflexivity.
Qed.
Lemma fill_bytes_cons : forall k x, fst (fill_bytes (S k) x []) = fill_byte (xorshift_next x) :: fst (fill_bytes k (xorshift_next x) [])
                                  /\ snd (fill_bytes (S k) x []) = snd (fill_bytes k (xorshift_next x) []).
Proof. intros k x. cbn [fill_bytes]. rewrite fill_bytes_acc. cbn [rev app fst snd]. split; reflexivity. Qed.
Lemma fill_bytes_length : forall k x, length (fst (fill_bytes k x [])) = k.
Proof. induction k as [|k IH]; intros x; [reflexivity|]. rewrite (proj1 (fill_bytes_cons k x)). cbn [length]. rewrite IH. reflexivity. Qed.

(** the machine's in-place fill = the kit's list spliced in at [i] *)
Lemma fillw_fill_bytes : forall k i x (bs : list byte), 0 <= i -> (Z.to_nat i + k <= length bs)%nat ->
  fst (fillw k i x bs) = firstn (Z.to_nat i) bs ++ to_bytes (fst (fill_bytes k x [])) ++ skipn (Z.to_nat i + k) bs
  /\ snd (fillw k i x bs) = snd (fill_bytes k x []).
Proof.
  induction k as [|k IH]; intros i x bs I0 LEN; cbn [fillw fst snd].
  - split; [| reflexivity]. cbn. rewrite Nat.add_0_r, firstn_skipn. reflexivity.
  - set (b' := Z_to_bv 8 (mbyte (xorshift_next x)) : byte).
    destruct (IH (i + 1) (xorshift_next x) (upd bs (Z.to_nat i) b') ltac:(lia) ltac:(rewrite upd_length; lia)) as [E1 E2].
    rewrite E1, E2. rewrite (proj1 (fill_bytes_cons k x)), (proj2 (fill_bytes_cons k x)). split; [| reflexivity].
    destruct (upd_app_split bs (Z.to_nat i) b' ltac:(lia)) as (pre & y & post & E & Hlen & Hupd).
    rewrite Hupd, E. replace (Z.to_nat (i + 1)) with (S (length pre)) by lia. rewrite <- Hlen.
    rewrite (firstn_app (S (length pre))), firstn_all2 by lia. replace (S (length pre) - length pre)%nat with 1%nat by lia. cbn [firstn].
    rewrite (firstn_app (length pre)). rewrite (firstn_all2 pre) by lia. rewrite Nat.sub_diag. cbn [firstn]. rewrite app_nil_r.
    rewrite (skipn_app (S (length pre) + k)), (skipn_all2 pre) by lia. replace (S (length pre) + k - length pre)%nat with (S k) by lia. cbn [skipn app].
    rewrite (skipn_app (length pre + S k)), (skipn_all2 pre) by lia. replace (length pre + S k - length pre)%nat with (S k) by lia. cbn [skipn app].
    rewrite <- app_assoc. cbn [app]. unfold to_bytes. cbn [map]. subst b'. rewrite mbyte_fill_byte. reflexivity.
Qed.
