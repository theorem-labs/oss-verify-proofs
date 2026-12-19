(** * A1core — DYN ROUND Leg A1/A2 core: the two-level chase
    (q7-decode, dyn round, 2026-08-20; working text v3, freeze v4
    75426016; statements = A1StmtsV3).

    Contents: the hdecode negative-half lemma; the two-level producing
    FETCH chase (leaf / pointer / marker classification at zr_two_own_v3
    tables); the windowed child fetch (Q6T's zr_fetch2_stream re-proved
    with WINDOW-quantified premises — the banked global-bounds form is
    not derivable from two-own; Q6T itself lifts untouched); and the
    composite inf_decode chase [zr_decode_hdecode_two].

    Vocabulary: ambient [br_stream] = ZReproQ6A's (the Q6P/Q6Q
    convention); ZBitsBridge-spelled library facts cross via
    [zr_stream_eq] (reflexivity-equal constants), the Q6P idiom. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From Stdlib Require Znumtheory.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  Base Chunk Bits BwStream ZBitsIn Huff DeflateSpec Inflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import
  ZReproQ6A ZReproQ6I ZReproQ6N ZReproQ6P.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require DecodeBridge.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require InflateThy.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require ZBitsBridge.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require ZReproQ6M.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require ZReproQ6T.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import GtBrAlign.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import A1StmtsV3.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require GtDecHsel.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require W2Stream.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_A1core () := KReplay.lz_vm "#$AeI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel4Base4Code00I47Corelib4Init9Datatypes4bool00C!tIwztbl!tG,7Numbers7BinNums1Z!te?list!sF>3nat00!vOr7ZBitsIn2BR!tI45Logic3and00C56Stdlib6ZArith6BinInt1Z2ltK!uf?1!s`>e!s`@2!sD=8positive01!sKG3!xYsHuff<ValidLengthsK!w{@2!sEA1!tmr8ItGWidth=zr_two_own_v3!xL82eq!z1>6option!|:uHuff8code_forK!tMC1K!~%A2C!zw8not!~Bxc_op!{<<4land!zSG2!uKB1!u2w7mkCodeTC!#3Lx5br_wfC8!t'b6A1coreDzr_fetch_hde!yC$two!#5VrInflate5Fetch!{Ot!t,'9inf!uB%!v;d9ZReproQ6A9br_stream!s{d8W2S!sp$;br_haligned!z?w6c_bits!z>z7br!t,$!#5A8or!#;%92ex!#;$=6of_natC!#4T;length!#=n<prod!#6Ax7!|#&!t&w:!}$%ab!#==-!uQ81!x<z;br_drop!yG$!wd;3pow!sC=sub!{+w5c_val!y$,5Lists7ListDef6firstn!yg=to!yg$!tgsits:write!|qw!#?;'?zr_width_cover!t6s<ItGClassHead?zr_ptr_children!#>hC2!~>84True00K!#A7:1!#9Ky3Dec!#9I{:!#9I'2K!u5~!#I6<3add!tH~0!uM~c03K!#?-~01!#Eh76eq_ind!sB88!sB%_r!w634Znat5Nat2Z9is_nonneg!#78<list01I4!sk&9micromega:ZM!s1';!t$%!ul$00K!sR56VarMap1t03!sD@2!sD@!tT7!sD,!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!#=5<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!wg8!sp2!#K0=!ur$!uRG5!v}<8B!sJ&C!z2@CZ!sT$Checker_sound!sXA=!sX0C!yb<4fi!#N0-!#Oh-and01!#H@m>br_wf!#?{+!t$dGtBrAlignD!#HF,!t-+K!#FE:1!#:i9x!#7U=>pow_po!#3H&!sN<:pow!#3l'!y-D3!sJF7!{0I1!#=R75False00!#PcjAzrA_land240_small!#6JA!#5:6!#6J:2!u`D5Psatz06!sOK!tLO!#3[E4!wQI5!w4p!#@3$_go_two!#O`}have!#BKy=!#BK+_go!#IP<shiftr!uZz:!#R<%_o!#YYk?zrA!sz%window!yXE3!x/~hold!vzBl!#]P}in!#U:;3app!#Bw=2id!#9\lT<zr_spell!|>$!wX5;ZifyClasses7rew_iff!#Ht<max!sjB5mkrel!#El77iff_sym!ur>7inj!tP$!t3Dapp!sK68ZifyInst@!#Y^$_!#R|$_eq!uJ<8max_spec!x{r;!x{$Bridge!#_C,!#R?qDecode!t4%F!z5$de!uE$lls!tA&!#8lJ4!}f>3Pol!#p,>1Z03!#3MjCzrA_!#5R$!#3T$mo!~#>modulo!vu~eC!#XU+_mod_pow2!z969SatDivModCZ!sN$!#A,$!#AXB7div!uX@3mul!sC=div!sC<=!t|%s_bound!sMAneg!sM25!|_%PreOmega1Z;div_0_r_ext!sL>mod!sL4!~G0Z2Nat2i!#Qp23Nat3ad!s=8sub!~pB;!#4i%_rev!sQB6mkapp2!u9,!tj$8PeanoNa!t?,!#4T<;inj_sub_max!sm@add!#5CBadd!#FtE6!{G~eA!#bA$_!{N,!#Gc2!uK$2le!#iO4!uE-6inj_le!wD+!#cN$4List;!t0&all2!#c0vA!}Y-!#j_$!tT7:!tT'!#<m:!zX$!w\'!#eg:5skip!#=s,7!ym&9MorphismsNtrans_sym_co_inv_impl_m!sF&!sa5?Relation!s6'Equivalence_PER!sXE>eq_e!s[,!tl?@reflexive_proper!sS?:respectful!sM?I!sz,!t+0xy!s\?J!sR,eq_dom!sc,!uhE<eq_R!sUM8symmetry!t$IS!sT%ic!u6??eq!va&!ub3!#`51sym!zN7<!zN&!yg%!#?d|B!#?d'!#Vk+!uM>M!z}%co_eq!z|W=eq_Tran!$$%$!|7@!x/+_partial_app!t9,!#30qHuff@!#~<&complete!#7f>6eq_d!#DGs!tV$F!#ug+_prefix_free!yY85proj2!yX72In!tkwA!tk-In_if!#P1p!{V$!s+%!#jW~h!#lc{!t,&3!#^w7!#r~$1!#_U;2!#qy~!#}X%!#PMcA1StmtsV3Jzr!s{&!$/^-_STMT".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ==========================================================================
   0.  Small-integer band facts (the 15/16-case pattern g1 used).
   ========================================================================== *)

Lemma zrA_land240_small : forall a, 0 <= a < 16 -> Z.land a 240 = 0.
Proof.
  intros a Ha.
  assert (E : a = 0 \/ a = 1 \/ a = 2 \/ a = 3 \/ a = 4 \/ a = 5 \/ a = 6
              \/ a = 7 \/ a = 8 \/ a = 9 \/ a = 10 \/ a = 11 \/ a = 12
              \/ a = 13 \/ a = 14 \/ a = 15) by lia.
  decompose [or] E; subst; reflexivity.
Qed.

Lemma zrA_land240_16 : forall a, 16 <= a < 32 -> Z.land a 240 = 16.
Proof.
  intros a Ha.
  assert (E : a = 16 \/ a = 17 \/ a = 18 \/ a = 19 \/ a = 20 \/ a = 21
              \/ a = 22 \/ a = 23 \/ a = 24 \/ a = 25 \/ a = 26 \/ a = 27
              \/ a = 28 \/ a = 29 \/ a = 30 \/ a = 31) by lia.
  decompose [or] E; subst; reflexivity.
Qed.

Lemma zrA_land64_240 : forall a, Z.land a 64 <> 0 -> Z.land a 240 <> 0.
Proof.
  intros a H C. apply H. exact (proj2 (GtDecHsel.land240_sub a C)).
Qed.

(* ==========================================================================
   1.  Dispatch-alignment facts at the concrete subs ([ADJ-3]'s three
       premises, discharged for sub_len and sub_dist).
   ========================================================================== *)

Lemma zrA_sub_len_240 : forall e, Z.land (c_op e) 240 <> 0 ->
  sub_len e = false.
Proof.
  intros e H. unfold sub_len.
  destruct (Z.eqb_spec (Z.land (c_op e) 240) 0); [contradiction|].
  apply andb_false_r.
Qed.

Lemma zrA_sub_dist_240 : forall e, Z.land (c_op e) 240 <> 0 ->
  sub_dist e = false.
Proof.
  intros e H. unfold sub_dist.
  destruct (Z.eqb_spec (Z.land (c_op e) 240) 0); [contradiction|].
  reflexivity.
Qed.

Lemma zrA_sub_len_ptr : forall e,
  c_op e <> 0 -> Z.land (c_op e) 240 = 0 -> sub_len e = true.
Proof.
  intros e Hnz H240. unfold sub_len.
  destruct (Z.eqb_spec (c_op e) 0); [contradiction|].
  destruct (Z.eqb_spec (Z.land (c_op e) 240) 0); [reflexivity|contradiction].
Qed.

Lemma zrA_sub_dist_ptr : forall e,
  c_op e <> 0 -> Z.land (c_op e) 240 = 0 -> sub_dist e = true.
Proof.
  intros e _ H240. unfold sub_dist.
  destruct (Z.eqb_spec (Z.land (c_op e) 240) 0); [reflexivity|contradiction].
Qed.

Lemma zrA_sub_len_marker : sub_len (mkCodeT 64 1 0) = false.
Proof. reflexivity. Qed.

Lemma zrA_sub_dist_marker : sub_dist (mkCodeT 64 1 0) = false.
Proof. reflexivity. Qed.

Lemma zrA_lents_sub_len : forall ll entl,
  zr_len_ents ll entl ->
  forall sym cw, code_for ll 15%nat sym = Some cw ->
  sub_len (entl sym) = false.
Proof.
  intros ll entl HE sym cw Hcf.
  destruct (HE sym cw Hcf)
    as [ (_ & Hop & _)
       | [ (_ & _ & _ & _ & H64)
         | [ (_ & (b0 & e0 & _ & _ & Hop & _ & _ & _ & _ & _ & _ & He5 & _))
           | (_ & _ & _ & H64) ] ] ].
  - unfold sub_len. rewrite Hop. reflexivity.
  - apply zrA_sub_len_240, zrA_land64_240. exact H64.
  - apply zrA_sub_len_240.
    rewrite (zrA_land240_16 (c_op (entl sym)) ltac:(rewrite Hop; lia)).
    lia.
  - apply zrA_sub_len_240, zrA_land64_240. exact H64.
Qed.

Lemma zrA_dents_sub_dist : forall dl entd,
  zr_dist_ents dl entd ->
  forall sym cw, code_for dl 15%nat sym = Some cw ->
  sub_dist (entd sym) = false.
Proof.
  intros dl entd HE sym cw Hcf.
  destruct (HE sym cw Hcf)
    as [ (b0 & e0 & _ & _ & Hop & _ & _ & _ & _ & He13)
       | (H64 & _) ].
  - apply zrA_sub_dist_240.
    rewrite (zrA_land240_16 (c_op (entd sym)) ltac:(rewrite Hop; lia)).
    lia.
  - apply zrA_sub_dist_240, zrA_land64_240. exact H64.
Qed.

(* ==========================================================================
   2.  The hdecode negative half (Huff has only None -> no-prefix).
   ========================================================================== *)

Theorem zr_hdecode_none_marker : zr_hdecode_none_marker_STMT.
Proof.
  unfold zr_hdecode_none_marker_STMT.
  intros A table.
  induction table as [|[cw a] rest IH]; intros bits Hnp.
  - reflexivity.
  - cbn [hdecode].
    rewrite (Hnp cw a (or_introl eq_refl)).
    apply IH. intros cw' a' Hin. exact (Hnp cw' a' (or_intror Hin)).
Qed.

Lemma zrA_firstn_prefix : forall (cw s : list bool),
  is_prefix cw s = true -> firstn (length cw) s = cw.
Proof.
  intros cw s Hp. apply is_prefix_true_iff in Hp as [r ->].
  rewrite firstn_app, firstn_all, Nat.sub_diag.
  cbn [firstn]. apply app_nil_r.
Qed.

(** The marker window has NO parse: no codeword (of any length)
    prefixes a stream whose root window spells a negatively-owned
    index. *)
Lemma zrA_marker_none : forall (lens : list nat) (root i : Z)
                               (s : list bool),
  0 < root ->
  firstn (Z.to_nat root) s = write_bits (Z.to_nat root) i ->
  zr_no_short_code lens root i ->
  zr_no_long_code_at lens root i ->
  hdecode (code_table lens 15%nat) s = None.
Proof.
  intros lens root i s Hr Hs Hns Hnl.
  apply zr_hdecode_none_marker.
  intros cw sym Hin.
  apply code_table_In_iff in Hin.
  destruct (is_prefix cw s) eqn:Hp; [exfalso|reflexivity].
  pose proof (zrA_firstn_prefix cw s Hp) as Hf.
  destruct (Z.le_gt_cases (Z.of_nat (length cw)) root) as [Hle|Hgt].
  - (* short: the window spelling owns the prefix *)
    apply (Hns sym cw Hin Hle).
    assert (Hcwn : (length cw <= Z.to_nat root)%nat).
    { apply Nat2Z.inj_le. rewrite Z2Nat.id by lia. lia. }
    rewrite <- Hs, firstn_firstn, Nat.min_l by exact Hcwn.
    exact Hf.
  - (* long: the codeword's root prefix would spell the window *)
    apply (Hnl sym cw Hin Hgt).
    apply is_prefix_true_iff in Hp as [r Hsr].
    assert (Hcwn : (Z.to_nat root <= length cw)%nat).
    { apply Nat2Z.inj_le. rewrite Z2Nat.id by lia. lia. }
    rewrite <- Hs, Hsr, firstn_app.
    replace (Z.to_nat root - length cw)%nat with 0%nat by lia.
    cbn [firstn]. rewrite app_nil_r. reflexivity.
Qed.

(* ==========================================================================
   3.  Window arithmetic for the child fetch.
   ========================================================================== *)

(* q6 landing-prep note (freeze v7): callers bound i < 2^root,
   op <= 15 - root; write_bits truncates out-of-range indices silently. *)
Lemma zrA_bits_window : forall n rb b,
  0 <= rb <= n -> 0 <= br_hold b ->
  0 <= Z.shiftr (br_bits_of n b) rb < 2 ^ (n - rb).
Proof.
  intros n rb b Hrn Hh.
  pose proof (InflateThy.land_ones_range (br_hold b) n ltac:(lia)) as Hm.
  unfold br_bits_of.
  rewrite Z.shiftr_div_pow2 by lia.
  split.
  - apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia].
  - apply Z.div_lt_upper_bound; [apply Z.pow_pos_nonneg; lia|].
    rewrite <- Z.pow_add_r by lia.
    replace (rb + (n - rb)) with n by lia.
    lia.
Qed.

(** Bits rb..rb+m of Y, two spellings (pure bit-level). *)
Lemma zrA_div_mod_window : forall Y rb m,
  0 <= rb -> 0 <= m ->
  (Y / 2 ^ rb) mod 2 ^ m = (Y mod 2 ^ (rb + m)) / 2 ^ rb.
Proof.
  intros Y rb m Hrb Hm.
  apply Z.bits_inj'. intros k Hk.
  destruct (Z.lt_ge_cases k m) as [Hkm|Hkm].
  - rewrite Z.mod_pow2_bits_low by lia.
    rewrite Z.div_pow2_bits by lia.
    rewrite Z.div_pow2_bits by lia.
    rewrite Z.mod_pow2_bits_low by lia.
    reflexivity.
  - rewrite Z.mod_pow2_bits_high by lia.
    rewrite Z.div_pow2_bits by lia.
    rewrite Z.mod_pow2_bits_high by lia.
    reflexivity.
Qed.

(** The machine's child index, reduced to the [m]-window: the low [m]
    bits of the [op]-window index are the [m]-window index. *)
Lemma zrA_shiftr_bits_mod : forall b rb m op,
  0 <= rb -> 0 < m <= op -> 0 <= br_hold b ->
  (Z.shiftr (br_bits_of (rb + op) b) rb) mod 2 ^ m
  = Z.shiftr (br_bits_of (rb + m) b) rb.
Proof.
  intros b rb m op Hrb Hm Hh.
  assert (Hp : forall k, 0 <= k -> 0 < 2 ^ k)
    by (intros; apply Z.pow_pos_nonneg; lia).
  unfold br_bits_of. rewrite !Z.shiftl_1_l.
  replace (Z.land (br_hold b) (2 ^ (rb + op) - 1))
    with (br_hold b mod 2 ^ (rb + op))
    by (rewrite <- Z.land_ones by lia; f_equal; rewrite Z.ones_equiv; lia).
  replace (Z.land (br_hold b) (2 ^ (rb + m) - 1))
    with (br_hold b mod 2 ^ (rb + m))
    by (rewrite <- Z.land_ones by lia; f_equal; rewrite Z.ones_equiv; lia).
  rewrite !Z.shiftr_div_pow2 by lia.
  rewrite (zrA_div_mod_window (br_hold b mod 2 ^ (rb + op)) rb m)
    by lia.
  f_equal.
  symmetry.
  apply Znumtheory.Zmod_div_mod;
    [apply Hp; lia | apply Hp; lia |].
  exists (2 ^ (op - m)). rewrite <- Z.pow_add_r by lia. f_equal. lia.
Qed.

Lemma zrA_skipn_skipn : forall (A : Type) (a b : nat) (l : list A),
  skipn a (skipn b l) = skipn (b + a) l.
Proof.
  intros A a b. revert b.
  induction b as [|b IH]; intros l; [reflexivity|].
  destruct l as [|x l]; cbn [skipn].
  - destruct a; reflexivity.
  - apply IH.
Qed.

(* ==========================================================================
   4.  Ownership-derived width bound (feeds the fetch pull-safety and
       the align machinery — leaf <= root, pointer = root, marker = 1).
   ========================================================================== *)

Lemma zrA_two_own_cbits : forall T root lens ent,
  0 < root ->
  zr_two_own_v3 T root lens ent ->
  forall i, 0 <= i < 2 ^ root -> 0 <= c_bits (T i) <= root.
Proof.
  intros T root lens ent Hr Hown i Hi.
  destruct (Hown i Hi)
    as [ (sym & cw & _ & Hcwr & HTi & Hcb & _)
       | [ (Hcb & _) | (Hrec & Hro & _) ] ].
  - rewrite HTi, Hcb. lia.
  - lia.
  - assert (Hc : c_bits (mkCodeT 64 1 0) = 1) by reflexivity.
    rewrite Hrec, Hc. lia.
Qed.

(* ==========================================================================
   5.  The two-level producing FETCH chase.
   ========================================================================== *)

Lemma zrA_fetch_go_two :
  forall (T : ztbl) (root : Z) (lens : list nat) (ent : nat -> Code),
    0 < root <= 15 ->
    ValidLengths lens 15%nat ->
    zr_two_own_v3 T root lens ent ->
    forall f b, br_wf b ->
      match inf_fetch_go f T root b with
      | FetchOk h b' =>
          br_stream b' = br_stream b
          /\ br_wf b'
          /\ (W2Stream.br_haligned b -> W2Stream.br_haligned b')
          /\ c_bits h <= br_bits b'
          /\ ( (exists sym cw,
                  code_for lens 15%nat sym = Some cw
                  /\ h = ent sym
                  /\ c_bits h = Z.of_nat (length cw)
                  /\ hdecode (code_table lens 15%nat) (br_stream b')
                     = Some (sym, br_stream (br_dropbits (c_bits h) b')))
             \/ (exists i, 0 <= i < 2 ^ root
                  /\ h = T i
                  /\ c_bits h = root
                  /\ 1 <= c_op h <= 15 - root
                  /\ 2 ^ root <= c_val h
                  /\ root <= br_bits b'
                  /\ firstn (Z.to_nat root) (br_stream b')
                     = write_bits (Z.to_nat root) i
                  /\ zr_width_covers lens root i (c_op h)
                  /\ zr_ptr_children T root lens ent i (c_op h) (c_val h))
             \/ (h = mkCodeT 64 1 0
                  /\ hdecode (code_table lens 15%nat) (br_stream b') = None))
      | FetchLeave b' => br_stream b' = br_stream b /\ br_wf b'
      | FetchFuel => True
      end.
Proof.
  intros T root lens ent Hroot HV Hown.
  induction f as [|f IH]; intros b Hwf; cbn [inf_fetch_go]; [exact I|].
  pose proof (DecodeBridge.br_bits_of_in_range root b ltac:(lia)) as Hir.
  destruct (Z.leb_spec (c_bits (T (br_bits_of root b))) (br_bits b))
    as [Hle|Hgt].
  - (* stop *)
    destruct (Hown (br_bits_of root b) Hir)
      as [ (sym & cw & Hcf & Hcwr & HTi & Hcb & Hpref)
         | [ (Hcb & Hop & Hval & Hwc & Hch)
           | (Hrec & Hro1 & Hns & Hnl) ] ].
    + (* coded short leaf: Q6M's stop argument *)
      rewrite HTi in Hle. rewrite Hcb in Hle.
      assert (Hcwn : (length cw <= Z.to_nat root)%nat).
      { apply Nat2Z.inj_le. rewrite Z2Nat.id by lia. lia. }
      assert (Hfp : cw = firstn (length cw) (br_stream b)).
      { pose proof (DecodeBridge.br_index_spells_stream
                      (Z.of_nat (length cw)) root b
                      ltac:(lia) ltac:(lia)) as HS.
        change ZBitsBridge.br_stream with br_stream in HS.
        rewrite <- (Nat2Z.id (length cw)).
        rewrite <- HS.
        rewrite Nat2Z.id.
        rewrite <- (DecodeBridge.firstn_write_bits (Z.to_nat root)
                      (length cw) (br_bits_of root b)) by exact Hcwn.
        symmetry. exact Hpref. }
      set (rest := skipn (length cw) (br_stream b)).
      assert (Hsplit : br_stream b = cw ++ rest).
      { unfold rest. rewrite Hfp at 1. rewrite <- Hfp. rewrite Hfp at 1.
        apply eq_sym, firstn_skipn. }
      split; [reflexivity|].
      split; [exact Hwf|].
      split; [intro Hal; exact Hal|].
      split; [rewrite HTi, Hcb; exact Hle|].
      left. exists sym, cw.
      split; [exact Hcf|].
      split; [exact HTi|].
      split; [rewrite HTi; exact Hcb|].
      rewrite HTi, Hcb.
      assert (Hdrop : br_stream (br_dropbits (Z.of_nat (length cw)) b)
                      = rest).
      { pose proof (ZBitsBridge.br_stream_dropbits
                      (Z.of_nat (length cw)) b
                      ltac:(lia)
                      ltac:(destruct Hwf as (_ & Hh & _); lia)) as HD.
        change ZBitsBridge.br_stream with br_stream in HD.
        rewrite HD, Nat2Z.id. reflexivity. }
      rewrite Hdrop, Hsplit.
      exact (hdecode_complete nat Nat.eq_dec (code_table lens 15%nat)
               cw sym rest (code_table_prefix_free lens 15%nat HV)
               (proj2 (code_table_In_iff lens 15%nat sym cw) Hcf)).
    + (* pointer *)
      rewrite Hcb in Hle.
      pose proof (DecodeBridge.br_index_spells_stream root root b
                    ltac:(lia) ltac:(lia)) as HS.
      change ZBitsBridge.br_stream with br_stream in HS.
      split; [reflexivity|].
      split; [exact Hwf|].
      split; [intro Hal; exact Hal|].
      split; [rewrite Hcb; exact Hle|].
      right; left. exists (br_bits_of root b).
      split; [exact Hir|].
      split; [reflexivity|].
      split; [exact Hcb|].
      split; [exact Hop|].
      split; [exact Hval|].
      split; [exact Hle|].
      split; [symmetry; exact HS|].
      split; [exact Hwc|].
      exact Hch.
    + (* marker: bits = 1, root = 1, no parse *)
      assert (Hc1 : c_bits (mkCodeT 64 1 0) = 1) by reflexivity.
      rewrite Hrec, Hc1 in Hle.
      pose proof (DecodeBridge.br_index_spells_stream root root b
                    ltac:(lia) ltac:(lia)) as HS.
      change ZBitsBridge.br_stream with br_stream in HS.
      split; [reflexivity|].
      split; [exact Hwf|].
      split; [intro Hal; exact Hal|].
      split; [rewrite Hrec, Hc1; lia|].
      right; right.
      split; [exact Hrec|].
      apply (zrA_marker_none lens root (br_bits_of root b) (br_stream b)
               ltac:(lia)).
      * symmetry; exact HS.
      * exact Hns.
      * exact Hnl.
  - (* pull *)
    assert (H31 : br_bits b <= 31).
    { pose proof (zrA_two_own_cbits T root lens ent ltac:(lia) Hown
                    (br_bits_of root b) Hir). lia. }
    destruct (br_pullbyte b) as [b2|] eqn:HP.
    + assert (Hwf2 : br_wf b2) by (apply (br_wf_pullbyte b b2 Hwf H31 HP)).
      pose proof (ZBitsBridge.br_stream_pullbyte b b2 Hwf HP) as Hs2.
      change ZBitsBridge.br_stream with br_stream in Hs2.
      pose proof (IH b2 Hwf2) as HI.
      destruct (inf_fetch_go f T root b2) as [h' b'|b'|]; [| |exact I].
      * destruct HI as (S1 & S2 & S3 & S4 & S5).
        split; [rewrite S1; exact Hs2|].
        split; [exact S2|].
        split; [intro Hal;
                exact (S3 (br_haligned_pullbyte b b2 Hwf HP Hal))|].
        split; [exact S4 | exact S5].
      * destruct HI as (S1 & S2).
        split; [rewrite S1; exact Hs2 | exact S2].
    + split; [reflexivity | exact Hwf].
Qed.

Theorem zr_fetch_hdecode_two : zr_fetch_hdecode_two_STMT.
Proof.
  unfold zr_fetch_hdecode_two_STMT.
  intros T root lens ent b Hroot HV Hown Hwf.
  exact (zrA_fetch_go_two T root lens ent Hroot HV Hown
           (S (Z.to_nat (br_have b))) b Hwf).
Qed.

(* ==========================================================================
   6.  The WINDOWED child fetch (the Q6T induction with window-quantified
       premises: two-own constrains nothing outside the child window, so
       the banked global bounds are not derivable — the reads stay inside
       the window by the index formula, which is what this proof threads).
   ========================================================================== *)

Lemma zrA_fetch2_go_two :
  forall (T : ztbl) (root : Z) (lens : list nat) (ent : nat -> Code)
         (i0 : Z) (h0 : Code),
    0 < root <= 15 ->
    c_bits h0 = root ->
    1 <= c_op h0 <= 15 - root ->
    zr_ptr_children T root lens ent i0 (c_op h0) (c_val h0) ->
    forall f b, br_wf b ->
      match inf_fetch2_go f T h0 b with
      | FetchOk h b' =>
          br_stream b' = br_stream b
          /\ br_wf b'
          /\ (W2Stream.br_haligned b -> W2Stream.br_haligned b')
          /\ root + c_bits h <= br_bits b'
          /\ h = T (c_val h0
                    + Z.shiftr (br_bits_of (root + c_op h0) b') root)
      | FetchLeave b' => br_stream b' = br_stream b /\ br_wf b'
      | FetchFuel => True
      end.
Proof.
  intros T root lens ent i0 h0 Hroot Hcb0 Hop0 Hch.
  induction f as [|f IH]; intros b Hwf; cbn [inf_fetch2_go]; [exact I|].
  destruct (Z.leb_spec
              (c_bits h0
               + c_bits (T (c_val h0
                            + Z.shiftr (br_bits_of (c_bits h0 + c_op h0) b)
                                       (c_bits h0))))
              (br_bits b)) as [Hle|Hgt].
  - (* stop *)
    rewrite Hcb0 in Hle |- *.
    split; [reflexivity|].
    split; [exact Hwf|].
    split; [intro Hal; exact Hal|].
    split; [exact Hle | reflexivity].
  - (* pull: the current read is inside the child window *)
    assert (Hj : 0 <= Z.shiftr (br_bits_of (c_bits h0 + c_op h0) b)
                               (c_bits h0)
                 < 2 ^ c_op h0).
    { rewrite Hcb0.
      pose proof (zrA_bits_window (root + c_op h0) root b
                    ltac:(lia)
                    ltac:(destruct Hwf as (_ & Hh & _); lia)) as HW.
      replace (root + c_op h0 - root) with (c_op h0) in HW by lia.
      exact HW. }
    destruct (Hch _ Hj)
      as (sym & cw & _ & Hrng & HTj & Hcbj & _).
    assert (H31 : br_bits b <= 31).
    { rewrite Hcb0 in Hgt.
      rewrite Hcb0 in HTj.
      rewrite HTj, Hcbj in Hgt. lia. }
    destruct (br_pullbyte b) as [b2|] eqn:HP.
    + assert (Hwf2 : br_wf b2) by (apply (br_wf_pullbyte b b2 Hwf H31 HP)).
      pose proof (ZBitsBridge.br_stream_pullbyte b b2 Hwf HP) as Hs2.
      change ZBitsBridge.br_stream with br_stream in Hs2.
      pose proof (IH b2 Hwf2) as HI.
      destruct (inf_fetch2_go f T h0 b2) as [h' b'|b'|]; [| |exact I].
      * destruct HI as (S1 & S2 & S3 & S4 & S5).
        split; [rewrite S1; exact Hs2|].
        split; [exact S2|].
        split; [intro Hal;
                exact (S3 (br_haligned_pullbyte b b2 Hwf HP Hal))|].
        split; [exact S4 | exact S5].
      * destruct HI as (S1 & S2).
        split; [rewrite S1; exact Hs2 | exact S2].
    + split; [reflexivity | exact Hwf].
Qed.

(* ==========================================================================
   7.  The composite decode chase.
   ========================================================================== *)

Theorem zr_decode_hdecode_two : zr_decode_hdecode_two_STMT.
Proof.
  ltac2:(KReplay.run1z (kr_t_A1core ()) [] "#2qMp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g0000S10g001KS11pB100!s4$kg003DS12g003bS13g004BS14O1Q14Q10!sQ+4aS15g006=S16g006XS17g0074S18f3O2g007RS19f3g007nS1:g008LS1;Q!s%$g0091S1<O1O1S1=O1S1>O1S1?O2!sc$9V!s`$;7S1@Q!s%Lg00;VS1A!s|%BO1S1CO1S1DO1S1EO1S1FO1S1G!sF%HO1S1IO1!s$'S1J!tJ$<5f6f5f4f3O4!un$3Q11O1g00=[S1Kg00>5S1L!s>'O1S1Mg00>WS1Nf7Q1Jf1O3g00@4S1O!sL'f0O2S1PO3Q1KQ11f;f7f2O!s}%@VS1QO3!v|%i202cwpB1120i213sym!s3$1Q!wy$A6S1R!sj$2g00AOS1Sf0O1Q18O3O1!s?+BhQ1Sf1O1Q!w@$CFS1TQ!s%,>!ul,O2!sb$!te&<f2!ta$CkS1U!ta'!tg'21e!tY$2!sS&:g00DKQ1:Q!t'0!s%%!xI&VO1S1WO1S1X!s7%Y!tb$!sF$!tG$S1ZO1Q1Q!vQ$EgS1[f6!tQ$GDf;f:f9f8f7!wW&0O9g00HaS1\p-0g00J@S1]!sM$7O3Q16!tg$!wu+KaS1^!v<%^f9O1!sI&[!s9%6g00M6S1_f9O1Q1_f1O!{r&!sL$9g00NLS1`f!ss%OgS1af0O1O2S1bg00QFS1cg00Q`S1d!y>$4Q1d!tM'!s-,!tc%MQ1Nf=!y3&Q!xw%!s@%0f3f<f1!tm+KQ12Q1`f3!tE$R:S1eg00RZS1fQ1!y^&gO1S1hO3S1i!sW$Lg00S:S1j!zn-O2S1kO1S1lg00SZS1mQ14g00U6S1n!tY$O2Q1^!zD$3Q1OQ!~^$VUS1o!sl-f1Q1^g00W5S1p!te&f2O2O1O4O2S1qO3O2O2O2pB0120!s-&!yl$c!v,$2!s%$6!vr%Q18!u7%rQ17f0g00XXS1s!yY'!yJ&tf=O2S1uO2O2!vD,2f>!wE$!vD12O1f=!s:&!t0%!yr'S!uP$2S1v!s=$S!{@&Y5S1wQ1?f=!u-%!s]'ug00YRS1x!s]%!s=%f=Q1af1!s7+!yt/ZlS1yQ11g00[KS1zf=!z#%!x8$g00[kS1{Q!s>%f0O2!ts$g00]JS1|f<f=f0!ts'4g00_2S1}f>f=f<f;!sA+Q!t^&7!t{%!s$,i231i!w2$3!vC/1Q1ZO3S1~!s6$lQ!xc$Q1nf;!x^+0!tn&`^S20Q!y9$21!x4'!s$'!ud1Q!|U,8!wH%[!{p&22g00a@S23i241xi251hi262b'n011240003211251261012600Q1]!uY$8O3Q1\g00a\S24Q1\!y0$25!tF$\Q1]!v%$9O3f0!sP$!s>,?f>f;!s>+p-!um$!t~:>O1O3S2!y4%!~X'Q1_f>!~S7b!zt'!~+GB!~+;A!~+-i!wO3B!wO$S27!}2+S28Q!|VQ!|L%Q1sQ1tfBO2S29O!|:2C!|::B!|:,!{~-Q!{y%B!xk-9Q29Q!{t2B!{t:Q!{o$Q1zfB!{j-Q!{e%B!{e-Q1|fAfB!{`-Q1}fCfBfAf@!{[E!{V0!{I4@!{I1Q!{<N=!{<0Q23!z|<g00b6S2:p-0Q1\Q2:f2Q11Q2:fD!#<]$\Q2:g00cSS2;fCf1f0!||$e5S2<f1Q!#6C$!sP$!#6M'0O!#A'$fRS2=!s;&!sL&O2!sd$foS2>f0O1g00hLS2?i272h1i282b1!tz-0127128!|x'!t@1f0O2!s}'3n010!s#$20000Q!t+%Q2?i292h0i2:2b0!t#1912:!}y+!|[$!{w'_f@!|[%2!|[,!|UMD!|U/S2@!{+,4fC!y`'!xX1D!|R&AQ1^fB!#:^+Q!#:Y4f3!#:H%2B!x|%!|n5!|C+!#6:$2C!t=0!}_%@!yh4Q16Q26!yJ/i2;2nb!vS,3!yP'2;!vV&i2<2HFpB112<i2=2E!s2%=f1Q10Q1!#5Q,BfAf>!xi$ii!yZ$2S2DO3!{#5!s,&?!~K+!w]/?!w]4!#;2$!~i$!~&-!wsMC!#5J84fBf!#@P44O1Q1h!x,5C!}_+3!x&@!zy&4O1f3O2S2E!x9%!#6$[CO2S2F!~g/0f3fD!#6$53O1fCO!#?<83!vR%9!s2&!#69%CO!#69/FQ1x!sP'6Q19fCQ1a!#6J,!#695C!x8%2!#69,C!#691BfC!#5{$3!#69&D!#6;%!s<'!tE'!#69?!{H21nfA!wX+1!#69K!yY$!|$'1!z8$2O!~o23!z85!ts$!v%+!z8D!~n/5!~n,!wr-5!y|7!~y%4!yuG5O1f4!#FO&!yr\DO2S2G!vH/0f4fE!yr64O1fD!yr:4!yr-4!yr+DO!yr0GQ1x!sP'!yr$DQ1a!z'-!yr6DO1!|}-{!s9&!yr0CfD!y\%4!yr'E!yt&!s<'!tE'!#=,@!|d%Q1Z!wX+28!yf4Q!#</%1Q2:fF!t'%\Q2:Q2;fEf4f3O3Q!#;u76!#;u&Q!#;p$6O!#;p-!#:e+!#;Z?4Q2E!wP&!#;O31!#6A1!vX$!#:xYH!#:x0H!y0/G!#:x8H!#:x%IQ1^fF!}B%!#:W=!~$5F!sg&JQ1^fD!#:T71!#A86!#<4%!#A86!#:f4f0!sk24!sk0!va$5!va+C!va%6!~j5!x+$af5!#9|RG!#9|88fF!~~68O!#9|8G!#5J'7!#3,F8O1f7O2S2K!#30aGO2S2L!wS/0f7fH!#3057O1fG!#3097!#30,7O!#30&GO!#30/LQ1x!sP'6Q19fGQ1af6!#30>G!x8%6!#30,G!#301FfG!~r%7!#30&HfGfFfE!s<+!tE'!#30E6!#30-!wb+E!wb+5!#:-7!sf$[!yV%!}]/7!yz5!t]$!uk+!#9fD!}\-9!}\,!w\-9!yf7!}g%8!y_G9O1f8!#9fcHO2S2MO!y\08fI!y\68O1fH!y\:8!y\-8!y\+HO!y\0MQ1x!sP'!y\$HQ1a!ym-!y\6H!y\%7!y\-H!y\2GfH!yF%8!y\'I!y^&!s<'!tE'!y\F7!y\5!#5X$6!yU6!#9s/J!t8%!#9s&If8f7!#9s::!#9s1:O!#9sU8Q2K!w]&!#9sC!ve$!#9sYL!#9s0N!vK,4fK!#9s8L!#92%OQ1^fJ!#9sUJ!sg&PQ1^fH!#9sLF!#9sR[!w|%!vC$G!vC%:!~Y5!wf$af9!#9URK!#9U8<fJ!~m6!|X$!#9U5K!#4q';!~tG<O1f;O2S2Q!~wbKO2S2R!w5/0f;fL!~w6;O1fK!~w:;!~w-;O!~w'KO!~w0RQ1x!sP'!~w$KQ1af:!~w?K!x_%:!~w-K!~w2JfK!~a%;!~w'LfKfJfI!s<+!tE'!~wF:!#9U7I!wb+9!~~71!}3/;!yn5!tQ$!u_+!#9ID!}2-=!}2,!wP-=!yZ7!}=%<!ySG=O1f<!#9IcLO2S2S!yP1<fM!yP6<O1fL!yP:<!yP-<!yP+L!yP1SQ1x!sP'!yP$LQ1a!ya-!yP6L!yP%;!yP-L!yP2KfL!y:%<!yP'M!yR&!s<'!tE'!yPF;!#9I5P!zz,!#5-/!#9G-N!t6%!#9G&Mf<f;!#9G:>!#9G1>O!#9GU<Q2Q!w[&!#9GC!vc$!#9GYP!#9G0T!vI,4fO!#9G8P!#8^%UQ1^fN!#9GUN!sg&VQ1^fL!#9GLJ!#9GR_fJ!v9%=!~M5!w\$af=!#9=RO!#9=8@fN!~a6@O!#9=8O!#4Y'?!~hG@O1f?O2S2W!~kbOO2S2X!w'/0f?fP!~k6?O1fO!~k:?!~k-?O!~k'OO!~k0XQ1x!sP'!~k$OQ1af>!~k?O!xU%>!~k-O!~k2NfO!~U%?!~k'PfOfNfM!s<+!tE'!~kF>!#9=7M!wb+=!zY99!v>&!uF-!#8|D!|g-A!|g,!w7-A!yA7!|r%@!y:GAO1f@!#8|cPO2S2Y!y71@fQ!y76@O1fP!y7:@!y7-@!y7+P!y71YQ1x!sP'!y7$PQ1a!yH-!y76P!y7%?!y7-P!y72OfP!xy%@!y7'Q!y9&!s<'!tE'!y7F?!#8|5V!za,!y0,!#8z/R!t4%!#8z&Qf@f?!#8z:B!#8z1BO!#8zU@Q2W!wY&!#8zC!va$!#8zYT!#8z0Z!vG,4fS!#8z8T!#89%[Q1^fR!#8zUR!sg&\Q1^fP!#8zLN!#8zR9!};+a!zT'!v8MS!#8c8DfR!~H6DO!#8c8S!#4#'CO1O3S2]!~RCDO1!#oe$^!~UbSO2S2_!vo/0fCfT!~U6CO1fS!~U:C!~U-CO!~U'SO!~U0_Q1x!sP'!~U$SQ1afB!~U?S!xA%B!~U-S!~U2RfS!~?%C!~U'TfSfRfQ!s<+!tE'!~UFB!#8f7Q!we+A!~\3!#8NE!|;-E!|;,!vw-E!y+7!|F%D!x}%`!x}CEO1fD!#8QcTO2S2a!xz1DfU!xz6DO1fT!xz:D!xz-D!xz+T!xz1aQ1x!sP'!xz$TQ1a!y3-!xz6T!xz%C!xz-T!xz2SfT!xd%D!xz'U!x|&!s<'!tE'!xzFC!#~}%b!w^1\!zO,!xv'!#8R/V!t5%!#8R&UfDfC!#8R:F!#8R1FO!#8RUDQ2^!wZ&!#8RC!vb$!#8RYX!#8R0c!vH,4fW!#8R8X!#7i%dQ1^fV!{2%e!#8UQV!sj&fQ1^fT!#8ULR!#8UR!u}JU!#8?8FfT!~96!x?$!#8?5U!#3X'E!v4%g!~@CFO1fEO2S2h!~CC!u>JV!u>9GfU!u>6G!u>7!wY%F!u7%i!u7CGO1fF!#4Q@!|V0X!v[%!|V'WfFfE!|V;H!|V2H!|VWFQ2h!w0&!|VDV!|V^Z!$0A:Y!|S9Z!yB+X!w1%j!|PI2e!|7IT!|7OS2kf0!u[=!~t/I!~t,!y`-I!y`8dQ!#h/'!y]BIO1fH!y];!wACYQ1Jf2!wA4JfX!$0u&!tx-JO!}r9Y!wV+I!wV%l!u&82!u&,JO1fIO2S2m!u,7!{\0\!tE%!{\'[fJfI!{\;L!{\2L!{\WJQ2m!tr&!{\DZ!{\^^!{\;]!{\9^!#8E%nQ1^f\!w/%o!#91Q\!sj&pQ1^fZ!sj%q!{{IXO!#94Q!ui6[Q1Jf4!ui4LfZ!$47&!z+-L!z+:[!u:&rQ1^fK!|0<4!z+,LO1!#mK$s!z+1!tj0\Q1Jf5!ss&!|t'O2S2t!ty/Mf[!#}G%!ty/MO1Q1eQ!$V}$!s[$uO1S2v!u32!w=%L!u%<5!u%,MO1fL!~31!{|0`fN!{|/_fNfM!{|;P!{|2P!{|WN!ss&NO1fMO2!s1&!|/D^!|/^b!|/;a!|/9b!#45'`!{@%w!|+R`!yp&xQ1^f^!sj%y!|+I\!|+S!~d07!z513O2S2z!uj/Pf!$&Y'!z5-P!z5/4O2S2{O1S2|!v95_!uP&}Q1^fO!z?<8!z?,PO1!#dP$~!zB0!t`+Qf_!$ag,!t`'Q!t`/5O2S30O1S3!ws3!w$%P!tV<9!tV,QO1fP!{o/!{m0dfR!{m/cfRfQ!{m;T!{m2T!{mWR!ss&RO1fQ!{m%R!{mFb!{m^f!{m;e!{m9f!{m+d!{%$32!{mRd!yC%33Q1^fb!sj%4!{mI`!{mV0fSfa!#uL&!yb-T!yb/8O2S35O1S36!uh5c!uh+S!yi<<!yi,TO1fSO2S37!yl-!tH/U!tH/9O2S38O1S39!tH2!v?%T!tA<=!tA,UO1fT!{+,!{&0h!#Gb$!{&'gfVfU!{&;X!{&2X!{&WV!ss&VO1fU!{&%V!{&Ff!{&^j!{&;i!{&9j!zA&:Q1^fh!zA%;!{,Rh!y++f!sg%<!{&Id!{&V!vc$W!yM/;O2!uO7g!tc+W!yN<@!yN,XO1fWO2S3=!yQ'g00kHS3>Q10fYQ1!#f'&!u2$afYO1!v5&9fGfgfAO1f5O!#q^&!s6$!sO%X!uR$!sm%Z!sm$!u<'0!u</?O2O1S3?O3!s{&2fhfBO1f6O!|>-!s9$!s]/>!us&!t-%[!t-'!u~-k!xO&@Q1^f[!v%<D!v%,0O1f[!|Q,!t^+ifCO1f7!t^&!}R+!yP$Z!t#<C!t#,!sg$O1fZ!t',g00kdS3AQ10fj!#]T$!#K[0o!vE%!}j'nf0f\!}j;2!}j22!}j0S3B!}mJ0!v#-\O!wr'!}mDm!}m^q!}m;p!}m9q!{D+o!sE$!}gQo!sd+m!sd%!}d-S3C!}g<k!}g0S3D!}jB!yQ%Q3AQ11Q1Q!xA%!xJ,0!xF/kfE!w5$!xJ:mf!%%`$3E!xQ,3EQ!#79S!t5$!sz&!s2$O1S3Ff\O2S3GQ3F!xT43CQ!u^Di2>1b!uc$>!uc$2!}W,@O2S3HO1S3I!#iq&rQ19f0Q1af\!ve%JO2i2?1z!sh$?!~&$!z3$!{w$O1S3!~]$3J!sF%f2Q3If1!#3r$3IQ1a!~5$2g00lBS3L!tG&AO2S3MO1Q19Q18Q1eQ3MO!y$$2!%&u$lgS3Ng00mGS3O!zU%3OO1g00n3S3P!sK%nQS3QQ12f!y0$Rf!sE$oS3SQ1!}z$S3Tg00oMS3U!s8$g00okS3Vg010OS3W!s;&11:S3Xg011YS3YQ3Yg0129S3Zg012YS3[Q!sQ&Q3XQ!sG$Q!sB$3=S3\!tX$13hS3]!u3$8O2S3^g014KS3_g0152S3`!sA$<O2S3aO4g015US3bO7S3cQ20Q3YO1Q3V!t57Q!tL9Q!tG$Q3aQ3_Q!t,&!$~U%2S3dO4Q!t,%e!t,'g0165S3f!ss9cQ3eO7S3gO8O8g016Y!sN,ZO2S3hg017;S3if0f2Q24!|A$UO2S3j!}C$1g017mf0f2O2Q1UO3dg018Y!v0%f1O3S3kO4S3li2@4__ffpB212@i2A8__varmap!s8$Ai2B5__wit!s5$Bi2C4__x1!ys$Ci2D4__x!#3F$D!yB%!zp&1!xr%m!{&$9Q18!s6%nQ19f2f3!#3B$o!#5Q$!s++12C!s+$D!{W%^!#:Z-C!#;9$p!t$$4i2E7__arith!tg$Ei2F4cstr!s4$Fi2G4Hbb0!s4$GQ3K!{h%!tY&Q3KO2!{v$K!{v+O2g0198S3qQ1[Q3G!#7N'jO1Q1_!~b&lfF!|r%rf]O2S3s!#7d&S3t!#7gNn!#7g8mfGO1fm!#7k8n!#7,'l!#An$u!#b`?3Ef^!#WO0!#8<0S3vO2S3w!tL,!#5C%!#yM5l!tI+j!tI%x!#8S%S3yO2S3z!v\%SS3{Q3Ff\fSf0O4Q3qQ3tQ3z!ve&g01:mS3|Q3rf]f1!$79%4i2H3Hal!td$Hg01<MS3}Q3wQ3yg01<gS3~Q14Q3vfEQ3~!vu@mQ1JfF!vu4!w|$!x&&!uR4m!#A$$40!#:Q'S41!vx8FQ1^Q3sO1S42O4O2S43!vw/fAQ3q!tZ,lQ1JfEO!#V?/AO2!tf/!#:c$!#9N$3S44!ti&3x!tM8E!tM$G!x@'S45O2f=Q3qQ44Q45!~c$!sz&!#Dq%!#=$+\!vO/!uv-40f0O3Q43O3i2I1!wK%I!yZ$fjO1fWO6O4!s$&3O4O4i2J6Hrange!|i$J!#@e$!z-$K!#D5$!|E&i!|E%3G!#@nVm!|,9!x6'!|,/!wr:1Q!wj%!#@v<!sy%!#Dt%!{Z3!#F~$i!#@}3efn!#<V&fefDf@f<O3O6f\f8O6i2K3Hhd!v7$Ki2L4Hcbw!s4$L!#46$!tM$K!s+$L!${a$n201100001012!#?/%i2M1H!sK$Mi2N4Hent!s4$N!sY=!sT'O3Hcf!s3$O!sSC!zr&!sL6!#@F$!sL-1!sLC!#Cw$!$'9AUO2S46!#OH-0fEfVf!$'94EO1fU!s:&!$'92!{C%!$'9$EO!$'9&UO!#PI+9Q46Q1x!sP'6Q19fUQ1a!$'J,!$'95U!|6%!$n5$!$'9$U!$'91TfU!$&{$EO!$'9%V!$';%!s<'!tE'!$'9ED!$sm/]!$'#+!veCVO2S47!ve1FfW!ve6FO1fV!ve:F!ve-F!ve+V!ve17Q1x!sP'!ve$VQ1a!vv-!ve6V!ve%E!ve-V!ve2UfV!vO%F!ve'W!vg&!s<'!tE'!veFE!ve0`!ve&Q!#xI$!ve?WO2S48!ve1GfX!ve6GO1fW!ve:G!ve-G!ve+W!ve18Q1x!sP'!ve$WQ1a!vv-!ve6W!ve%F!ve-W!ve2VfW!vO%G!ve'X!vg&!s<'!tE'!ve>!v@?XO2S4!%<K1HfY!v@6HO1fX!v@:H!v@-H!v@+X!v@19Q1x!sP'!v@$XQ1a!vQ-!v@6X!v@%G!v@-X!v@2WfX!v&%H!v@'Y!vB&!s<'!tE'!v@:!#Q4/Z!sW%!#Q8&YfHfG!#Q4:J!#VX1JO!#aDUH!ss&HO1fGO!w/'!#VUC!v7$!#VUY\!#VU:[!#<a/2q!$']Ij!#`gHV!t&%!$']I4:f0!zr;ZO2S4;!zr1Jf[!zr6JO1fZ!zr:J!zr-J!zr+Z!zr1;Q1x!sP'!zr$ZQ1afI!zr?Z!ue%I!zr-Z!zr2YfZ!z\%J!zr'[fZ!zv$!s<'!tE'!zr4!uA-8f1O2S4<Q17f1!v9&[O2S4=!v91Kf\f!$-v4KO1f[!v9:K!v9-K!v9+[!v91=Q1x!sP'!v9$[Q1a!vJ-!v96[!v9%J!v9-[!#}~$!v9+Zf[f!tR+!v9$\!v;&!s<'!tE'!v92!}}0^!$$M$!}}']fLfK!}};N!}}2NO!}}VLQ2sQ!$$z$!}rD\O!}r]`!}r;_!}r1y!}rJo!}rIZ!}rOf!$by'8f3O2Q17f3!z]&]!t610fNf_!$,R5NO1f^!zZ:N!zZ-N!zZ+^!zZ0!t;%^O2S4>Q1x!sZ'!zd$^Q1afM!zd?^!uj%M!zd-^!%<1%!zd']f^f4!t\'!zd$_f^f]f\!s<+!tE'!zd3!up+Of`!$-I5OO1f_!up:O!up-O!up+_!up6_O2Q1x!sW'!um$_Q1a!u~-!um6_!um%N!um-_O1f5!um-^f_f5!tY'!um$`!uo&!s<'!tE'!um0!}Q0b!$%n$!}Q'afPfO!}Q;R!}Q2RO!}QVPQ2~Q!$&1$!}QD`O!}Q]d!}Q;c!}Q034!}QJw!}QI^!}QS!td$Qfb!%-{&!z<-RO1fb!z<:R!z<-R!z<+b!z<6b!z<%R!z<-bQ1afQ!z<?b!uD%Q!z<-b!%3N%!z<'afbf8!tY'!z<$cfbfaf`!s<+!tE'!z<1!uX/SO1fc!uX:S!uX-S!uX+c!uX6c!uX%S!uX-cQ1a!ui-!uX6c!uX%R!uX-cO1f9!uX-bfcf!tM'!uX%d!uZ&!tc,!tE%!uX-!|l0f!$'>$!|l'efTfS!|l;V!|l2VO!|lVTQ37Q!$'\$!|lDdO!|l]h!|l;g!|l1<!|lI32!|lIb!|lV!z#$UO1fe!z#:V!z#-V!z#+f!z#6f!z#%V!z#-fQ1afU!z#?f!u1%U!z#-f!%&^%!z#'efff<!tY'!z#$gfffefd!s<+!tE'!z#/!uB7W!uB-W!uB+g!uB6g!uB%W!uB-gQ1a!uS-!uB6gO!#JZ-{!s9&f=!uB-ffgf=!tY'!uB$h!uD&!s<'!tE'7!|A8j!#Mc$!|A'ifXfW!|A;Z!|A2ZO!|AVXQ3!$2\&!|ADhO!|A]l!|A;k!|A1x!|AJ;!|AIf!|AS!yi3Y!yi-Y!yi+i!yi6j!yi%Z!yi-jQ!$0V&!yi;j!tu%Y!yi-j!$yg%!yi'ifjf@Q1S!t$$!yi$kfjfifh!s<+!tE'7!v,0!tf'k!tf%[!tf-kQ1a!tw-!tf6kO!#H9-{!s9&!#mc,|fjfkfAQ1S!t$$!tf$l!th&!s<'!tE'7!{O6n!#K@$!{O'mf\f[!{O;^!{O2^O!{OV\!ss&\!$2Z$!s1&!{ZDlO!{Z]p!{Z;of!#vl7p!#uI'n!sE$!{pIu!{pIj!{pS!yV'm!yV%]!yV-nQ1a!s7-!yV6n!tC%]!yV-n!$pT%!yV'mfnfDQ1Sf^!yV'ofnfmfl!s<+Q1x!sC$7!{</foQ!#}=$!tK=oO!#Ec-{!s9&fE!tK-nfofEQ1Sf_!tK'p!tM&!s<'Q1x!sC$7!zy4r!#Hh$!zy'qf`f_!zy;b!zy2b!zyW`!ss&`O1!#Md$!s1$!zyDp!zy^t!zy;s!zy9t!zy+r!zyM!sd+r!sd+p!sd%!{7Gn!{7TfqQ1a!vY$!yQ<r!t&%a!yQ-r!$dB%!yQ'qfrfHQ1Sfb!yQ'sfrfqfp!s<+Q1x!sC$7!u67!t8'sO!#CZ-{!s9&fI!t8-rfsfIQ1Sfc!t8't!t:&!s<'Q1x!sC$7!za2v!#F]$!za'ufdfc!za;f!za2f!zaWd!ss&dO1!#KW$!s1$!zaDt!za^x!za;w!za9x!y{+v!zaVv!sd+t!zaM!{r$S4?!#I&Q!yA3u!st%d!yA-u!$be$!yA+ufvfLQ1Sff!yA'wfvfuft!s<+Q1x!sC$7!t~&|fvfwfMQ1Sfg!sZ'x!s\&!s<'Q1x!sC$7!ys0z!#D7$!ys'yfhfg!ys;j!ys2j!ysWh!ss&hO1!#I/$!s1$!ysDx!ys^|!ys;{!ys9|!y5+z!ysVz!sd+x!ysMv!#5VR|fxfyfOQ1Sfi!x`'{fzfyfxfPQ1S!wc%xfjO1O7fsfkg01=AS4@Q1tf{O2S4AQ17Q18Q1tO2S4BQ19Q18f|O2!s>'sQ1tf}O2S4CO2!$;o-S4D!sT%!sb&EQ23g01=iS4FQ1tf~f1O3pB0000i2P2Ha!vO$PS4GQ!sR$!sc'!t/$~!vx%!t+&!sM$!%gn$!t]$SO2S4IQ17fSQ4CO2S4JQ!&HS&Q1S!#@%$8O3O1fO!sY&UO2S4KQ17fV!t1%p+01AO2O2S4L!{_$2Q3NQ!$Ds-Q!$Dc$1O2S4MQ!$DJ%!$B^;f!$BuU!$D9$:!$Bo&4NQ3_Q3a!$Bu&4Og01>MS4P!sk7f3O6S4QO7S4R!$CE,?1!$DNVg01?US4SQ3^!tL&O6O8Q3hQ3l!$Bb$!$BV$!$BM$!x$$Ci2Q4__p!$BS$Q!vb&1!#Mt-f0O2S4T!va%U!wf%f!wa%g01@<!$BF9Q!#Er%S!#=B$wQ1?p+01C!|:%S!#=E%3!$B@&R2H!$2P$R!s+$M!$2v'!#3B&!$4r,S6__sat1!sb$Si2T!s6%2!s6$Tg01@YQ1SfkO1Q4AQ4DQ4GQ!z8%4IQ4J!zA+!y|&!{}&!z0&:Q1XO1S4VO2O2fOQ4KQ!yr+12g01B3S4WQ3Og01BSS4Xg01C?S4Y!sD%ChS4Z!sR$BO2Q!s<$Q!s7&@Q1A!t<$!s6&AO2S4[O3!vf$DQS4\O!z}+O3!{#,T!zuZ4O!$JoEg01E=S4]!{1-?O2Q3dO3!yZ'7!$K}C!|EW^g01E`S4^Q!$L1'Q!|2:4O6S4_!tV/!$LI<!ugB4^!u\&!xN$!uW'O8!|5C!s+$D!|31!|6$4TQ!$SJ$wQ1?f1!#8Z,7!$K_%!#t}$6Q3nQ17f!tH&2!|D:D!|J-!|=$!wU$!s0&!|C&f~O5!|E%!|?I!|5%!|'%!#?q$KQ11f}!#V;$UO3!$Xe&UQ!$Xe<~fmfl!#>|:o!#>|1o!#>|RS4`Q2<fm!sv&mO1fl!#?#$m!#?#E}!#?#\p+01!&K894p+01A!#?,7!s\'O2Q1^p+01@!#?3T!s]$!#?6'}!#?63S4a!#?9;{!#?9/S4b!$^<F>g01FGf}f|f{fzfRflfxfFfBf1Q1@Q1zg01GaS4cfk!&]Y$S4dfkfbO=!&Ot$g01I@S4eQ4df}flfkO4!tn<!$`Z$!wm%0!wm+!$bt%!&[W1Q2=f~!yD+Q!&[T&!wK&1!vE%2=Q1xfnO1g01JeS4fg01KES4g!sd&!#7n%f0O2!#?\$O!#BxFl!#Bx<20!vb&!#F\%4e!vC%Q4c!s]$1O1!{y&4!|2$!&E;&!sN/m!sN%!u8$fnfmO4!&Sz0!sR/o!sR,Bfpfo!sR+!&T6'4?!vo4r!vo;p+01D!vrAE!vr&sO1Q4fQ!vh$!s]&Sfs!vk'!s8$!vnLq!vnM!#3l%\Q2:f2!#3[8t!#3[1tO!#KYR!#3-1!#?e$!#31_G!#31=F!#31;G!#31-E!#31XE!sj/C!#KDKp+01A!#KGNi2U2HGpB112Ui2V3EF2!s3$Vf!&Md0!z{/r!z{,EfsfrO4Q!&Mm?s!~}-!#7l+s!wa4!{4-EQ!$pT$!{4%1!{4-!zb$F!{4&t!{42EQ1Sft!{4$1!{4%E!{4E2!s,%t!tt-2O!#XX13!tt8FQ!&HY$!tt%2!tt-3!xv%!tt%u!tt2FQ1Sfu!tt$2!tt%F!tt1!tT%!{~&4!|0+v!%2V$!$Xh+p!}e$1!$b2+5!sR+w!$3S%!{`[H!{`96!uN$!{`<H!zt/!$K9%!%Ep@6!u$+x!$2f%!$bF=!x+,0f4!$b<6!v|&!tR,!&CB4f!&BT9v!xm-!&BT+w!xm%6!xm8I!u7&!xm%5!xm-!vE$J!xm&x!xm2IQ1Sfx!xm$5!xm%I!xm7!&=-,!#Y$%7!tT8JQ!&=6$!tT%6!tT-7p+01K!tT&y!tT2JQ1Sfy!tT$6!tT%J!tT/!zA08!wk+z!&CF$!zA1H!zA/9!sR+{!$0i%!zA[L!zA9:!uL$!zA<L!xm/J!zAG:!u$+|!$09%!zAJ8!zA;J!tR/H!zA8!&6z-{!xM%:!xM8M!tq&!xM%9!xM-!v#$N!xM&|!xM2MQ1Sf|!xM$9!xM%M!xM4_!s\$!&1T5!si%NQ!&1\$!tH%:!tH-;p+01O!tH&}!tH2NQ1Sf}!tH$:!tH%N!tH,!ym0<!w?+~!&7^$!ym1L!ym/=!sR'p!#HM$f<!yp^P!yp9>!uM$!yp<P!xD/N!ypG>!u'/A!$,i%!ysJ<!ys;N!tU/L!ys8_f~!xG%=!xG8Q!tj&!xG%=!xG-!ux$R!xG%!u&&!xJ0QQ1S!s>&O2f=!xM%Q!xM2!t5'RQ!%~6$!t5%>!t5-?p+01S!t5,B!t52R!t5&B!t5$>!t5%R!t5'!yZ0@!w%/C!&'~$!y]1P!y]/A!sU/D!$'X%!y][T!y]9B!uT$!y]<T!x-/R!y]GB!u'/E!$'u%!y]J@!y];R!tU/P!y]8!x7'T!vX&!x7%@!x7-!ua$V!x7,E!x72U!x7&E!x7$A!x7%U!x7+!sQ/V!sQ&F!sQ$B!sQ%VO!#_k%L!sM'W!sM&GO1O2S4h!s:$fCQ24Q12!sw&4hfC!sf%WO2S4i!t}&2f0Q4iO3S4jeQ4jQ4@!#gx%XO2Q!#jT&p+01YO!#jW/p+01ZO2S4k!#Ze0!#ix%4F!sJ&[!#jJ+!wN$P!#jA4!sM$O!#jD1!|C&18fo!tG$foQ4k!|Z+!ta%[O2S4l!#[k%[!v&&[!v&&K!v&%m!w~$k!sr&q!sr%r!tG,]O2S4nO2p-0!#]i+!#j]3T!#jSv!#jC%!#a/+_!#bDzQ4^!#kS-o!#bB:5O6O7S4p!#bBe3_g01N?S4q!s7'!#d{+S4r!#bMRi2W4__p!~&%W!ws01!#kn/!xc$sf!#b^/!s:$tf4!s:%!%/I%Q2=!%/N&!#bgB!s+$W!#bm'_!#gD$19!z$&!$Uh'!sC$O!#lI$!s?&!s9$fd!zl%6!#c7Ni2X!#l@$!#m4$Xi2Y!s6%4!s6$Yi2Z6heq_j!${H$!%~Y$!#lB'a!&%~,!s2$!v?$!'@p%Q1VO1S4u!#]y&vO!vM'!sf&g01NbS4w!sk'7Q!s2%g01PAS4x!$>r+!t6&!sg+!tL$4c!s_'2!sy/PaS4yfD!#pY$z!s~&z!sr$!'=-$Y!t_'{!wZ&12!#Bv%!s}%w!$yY$f:!u_0!$zP+!s2$Q!uE5Q4w!$rm&7!s2&Q!u;1F!u;8F!u;3Q4yfG!u6%!#y>%4|Q!t|5!tH1G!tH-G!tH4G!tH8G!tH7H!tH%}!st&}!tH2!t@,H!vD$0!tT0I!tT-I!tT4I!tT8J!tT7K!tT%~!st&~!tT3!#9j-!#78$_!{u,O2fK!#9{$_O2S50O!#9{&8Q50O3S51eQ51!#9{+`!#9{1aO2S5!#9~3bO2!#9{@c!#9{HcO!#9{:Q4w!$`Q&7!s2&!v`2!sD$!wK/!ud%4!s7,P!sf-Q!sf4Q!sf'!t@&f{!sS$f{!tm,f!t/1S!t/$w!sU&!y+%f~!sU,i!sU%!#:l4!#~AE!%BC,c!#7MBS53!y:$rQ4<!#6@-S54f0Q4wfWO1f6O!#z7$Ei2[2H!#7m$[i2\2H!#|c$\!#qp>!#r>KX!#5q$!#5g$i2]3_!#|>%]i2^2Hh!s2$^!t9BMi2_2_!%2?$_!%0h1!sR-O5!y4-i!xH&i!wE%Q1wQ!#Bd%!|e%!{~8X!{~&!}e$S55fD!|%%XO2S56!|%+1Q56O3S57eQ57!|%%Q1w!sj&Y!sj&!}w$S5!#C0&S59!|H-!sU,Z!sU&!~8$S5:!s:$!y>%!|a,!u4$mp!#Bt&!|i=!s~,\!s~&LO!#b@%\O2S5;!},EQ5;!}'4!~\+[!~\2!s{$<!ty&4n!~RA^!~RI^!~R>!wr-]!uW&M!vW%=fI!u^%]O2S5>!v^%5>!v^,5!s\%!xj&1!$1E%p!#S&$!vV,^!s;,O2S5?!t`'3f5!tS&!#5z$7!t[0`!s\&P!s\%@fL!t[%`O2!tP-@!s9&!#3]0v!#3-$v!ux,a!tq4R!tq/b!s;,!t4%b!tn$r!sv&x!sv%y!sv,d!#3~&!#GoA!$$3BSQ!$&o$!#Dp%dQ3aO3!#Du-!#DlF!tV&!#LX&!uL$!~2%!${B$!#Cs-f0p+01f!uf&V!uf$!#C7+[!#4Vti2`!#CY$!$$X$`i2a!s6%!#DW$a!#C_&!wa-!%1Y%55p!#3/$!$$F%2Q59!#=?0!yE$5:fF!w{%ZO2S5A!zf&A!ws%!#s_$!#R~%?f1!#3Q+f0!%NK-!sr&8fE!sr%YO2S5B!sr&B!z0'!#45+O2O2f0i2b2HW!u9$b!s+$M!s2%!s~$!%,'-!sa&!#A?'S5CeQ5Cf!%B`%!#VzNY!#Vz36Q17!uv$Q1hO!#<'$hQ5:!{z+KQ1!xd$[!#T]+J!#mg%1!w%$!#WX&6!wM'`!s=,!#Im$h!v~&!#VO%!th'!$FN$gg01R>S5D!s4${Q1z!sT%1!#R5${Q1z!#79,!tG%3!'PN$!v+%O!#Wm5!v/MZ!v/<[!v//!#S+$!v/0\!v/,K!'9|&!w%$!v/9Y!v/3[!v/;Q!v&2[O1fp!v&2K!v&$4!v&C!tS$!#^2&GO!#[V,J!&=x%!#^2/WO!#^2,H!sU/K!%7i$!#^2[[!#^28I!wI$!#^2;[!#\[-Y!#^2FI!u'/L!$TY%!#^2IG!&Jb$5E!tX6Y!tX/W!#^57!u}G\!z+<]!}50=!z+4^!z+,M!#D\$!z+%[!z+9[!z+3]!z+K]O1fr!z+2M!z+$6!z+=!uqF]Q!&=e2!uq'^!uq0?!uq4_!uq,N!#sN%!uq$\f2!uq7!s=%!uq-^!uqK^O1fs!uq2N!uq$7!uq;!|o0K!z;/NO1fJ!|o3[!|o/L!sU/O!$Tp%!|o[_!|o9Mp!#Co%!|o9_!{=/]!|oGM!u'/P!&8Y%!|oJK!#g{:]!tU/[!|l8!ul>4!yk7`!yk0@!yk4a!yk,P!#we%!yk$^!%7Y4!s=,!yk-`!ykK`O1fu!yk2P!yk$9!yk5!uV3`Q!&>8%!&>%'!uV'aQ2v!uV%2v!#E^%a!t+&!#S/%!ug2b!ug,QO1f:!ug'_!%7P4!s=,!#Fd$vp!#G'%!ug62u!ug3aO1!#Gj$!ug-Q!ug$:!ug&!$-/8O!yp/RO1fN!|L3_!|L/P!sU/S!&8a$!|L\c!|L9Q!vW$!|L<c!zu/a!|LGQ!u'/T!&96%!|LJO!|L;a!tU/_!|L8!ua-bQ!&=l%!&=]'!yi'dQ2|!yi&|!yi&d!x-&T!yi8e!yi,T!#zD%!yi$b!&>O4!s=,!yi%|p!#Lv%!yi7{!yi3dO1fy!yi2T!yi$=!yi&4!yi0!uH'eQ3!#d$%31!uH&e!se&U!uH8f!uH,UO!&,C%p+01c!&?74!s=,!uH$3!sN$e!uH930!uH3eO1fz!uH2U!uH$>!uH&5O3!|14S!yU/VO1fR!|13c!|1/T!sU/W!&9Q$!|1\g!|19U!vU$!|1<g!zZ/e!|1GU!u'/X!&:;%!|1JS!|1;e!tU/c!|18!yJ'g!%wV+7O2O1S5F!yY%5F!yY&g!wv&W!yY8i!yY,X!#|b%!y1$f!'8\&!yY1!s=%!yY%6p+01h!yY:5!yY3hO1!#cZ$!yY-X!yY$A!yY&8!yY-!tm'j!tm,YO1fB!tm'g!'pU&!tm1!s=%!tm%9p!#db%!tm78!tm3iO1f~!tm2Y!tm$B!tm&9O!$1P2W!xj/ZO1!%fM%!{F-g!{F/X!sU/[!&:-$!{F\k!{F9Y!vS$!{F<k!yo/i!{FGY!u'/\O1!%b$%!{FHW!{F;i!tU/g!#8Q:!xo$l!xo,[!&t7&!si$!'nE,!xo-jf@!#A/'!{~'<O2S5G!s]%l!x~95G!x~3l!$Q,%!y%2\!y%$E!y%&<O!&Fo1!w&$!&>Z&!tQ-=O2S5H!sy%m!tQ:H!tQ3m!sV%C!tQ2]!tQ$F!tQ&!+,f&!zR'[!wv/^!&<{%!zR0k!zR/\!sU/_!&>W%!zR[o!zR9]p+01n!zR<o!x{/m!zRG]!u'/`!&=[$!zRK[!zR;m!tU/k!zR;!xS'm!&@y$Q1wQ3?!u<$!#3o9!xD320!xD%F!xD2`!xD$I!xD&@!#a=%0p+022!{i,a!#Nd%1!&D7&0f!sI$0!%nx$i2c1c!uj$cf5f^fK!&CR%0f!uL$o!%s,&!zX-!#6P&2!#fb%!#o<$1wQ3pp+023O2S5IO!#eG+5IO3S5JeQ5J!#oh424!uD&dO1O2f`O2!s;$O2S5K!sj+MQ5KO3S5LeQ5LQ!&:n'EO2S5!&:n/5MO1S5NO2!#p2&!t%$fO1!#op/!s;$gO!#w1%!#oY+!s>$h!#;:$!#oV<!sL$iO1!#o?E!sR+O!#oF:28!#oF029O!#zy22:!t^?p+02;!#oMG2!#pt4!$r#$17fS!u#0j!#mj$O!{k&!t\%!xo-KO2S5PO1S5Q!s~&S5RO!#?%$!$?H&k!uk%fRQ!$y^/!sD&mO!#{00p+01T!up$!s0$!u&,>!sM+!tT4OO2S5SO1S5Tp+02?O2S5U!tT&!$;e&o!wA&!$E;$!t8'VO2S5V!t;&W!t;,AO2S5WO!#nw&!#nz6P!s<$Rf!${U&!{S$XO4S5Y!${Zwd!$6u/!&?~F!#p9+!&@/$;!$|>&5Z!$t87!$8[[!$uA%!$7<$S5[!trH5[Q3_Q5Z!$s8,!#qyFi2d4__x!&Q/$!%{W'!y/&!#m:&9f0!#r8$!#6~%!yM/!&@9%5\!y7&\!$7\$!{t-!$7T-df0!yW%23!#5@$C!z5,SO2S5]O1S5^fKO4!#r|~!$$T%`!#rh,F!#rn$i2e5heq_m!s5$e!u`+f0O2S5_!$vH%!{i$c!{i%S5`eQ5`!#8q,!#iu$!&V{0f!&U3&7f4faf2!&Vg-a!#5I$!#8=+5Np+025O2S5a!#7Q'2Q5aO3S5beQ5b!#8=56!#7:-fb!#8=$6O2S5c!sj+OQ5cO3S5deQ5d!#8=+GO2S5e!#8=/eO1S5f!#8=1h!#8=6i!#8=,5O!#8-Ck!#8-Mk!#8->:!#8-1;!#8-4<!#8-B=!#8-H=!#8-7KQ17fU!u#0l!#6|&!xI%!{@'MO2S5gO1S5h!ws&=!xU$h!t'+O3fT!tD%fWO2S5iQ17fX!t&0o!#3r$j!}5%!#6d'!%3,+2@!tJ7QO2S5kO1S5l!tJ&A!tJ$l!#7>'mO2O3p!$Mv$!#7o&X!#9%'Y!t-,CO2S5nO!$#ei!#6L&5[!$#Z^!+;J$wf0!%$g%!$#Z42E!v',UO2O!$#_~!#3a?!#3X&!wf$5N!wT&5f!u,$S5oeQ5o!&W6&!u#'FO2S5pO1S5q!ul'4Q5eQ1zf0O!zz%12?Q3A!s>$pQ14!sJ+f0O3i2f1n!sJ$fQ24!sJ%O2Q1zQ5qO1g01R[Q5pO1O6!#3K&!#<f$r!$$2$K!s|'zQ5rO1O3g01S9p+027f4fc!#4_,f!s;$O2S5s!#3s'4Q5sO3S5teS5uQ5t!#4b58!#3_-fd!#4b$8O2S5v!sm+QQ5vO3S5weS5xQ5wg01TQS5y!tm&!vF%IO2S5zQ1z!t#&9f6O2S5{O1S5!&y/&!vu$5zO1S5}g01U8S5~Q18Q5{!wG$60g01UUS6!+c:$!w3&O!&SJ$K!{3%14Q14g01V:!sx+f1!sI$!wU%!sZ%!y=$3g01VW!yH%O3i2g1y!wO$g!s+$4S62Q5zQ5}!v4&5}O2Q5|!s1$~!#9f%!sP'3Q5{!wt$W:S6!ti%4!{m'z!{m$!sP%Q1eQ63g01W_S65Q5{Q5{!t,'{O2O<O<f2O4S66Q60!#8L+JO2S67O1S68!#8O+!s7%9O2S6:g01XLS6;Q18!v}&;f8O2S6<O2S6=Q1c!#>O+6<!#41'!v|%!sK%>Q6!#TN+9Q6<Q18!sO+6>!%A<$2O2S6?!s^&!t7%<f!tQ$@O2S6A!yT$@!#Fj1S6B!#:02n!#:0-j!#8P0S6C!#:3420!#:34S6D!#:6:2!%-R$6E!#8c0S6F!#:<+?O2S6G!#:?/@!tc,W!tc3H!#:82B!t^5I!#:;8BO2S6J!tY3K!#Ix'fZO2S6LQ17fZ!u<01!u<%MO2S6N!th%!sv&fY!sa&\O2S6OQ17f]!sa04!sa%PO2S6QQ16Q4l!$-x+!tg'EO2S6RO2S6S!t+,!$5H%W!#9a+]O2S6T!#}f+!se'HO2S6UO2S6V!%Fv9!%Fl[4oQ4QO7S6W!#H|'4o!#GVG!%Dm,5_f!u{$XQ4t!#Fl3!%:}'2J!%:}&2J!uv%3!#9ty!#9n/i2h!$:K$7!s6$hi2i2z!tH%ii2j2H!s2%j!#:>$i2k5Hlcw!so%k!#:M/!#7a$5xQ5wQ!#3?$68Q6:Q6=Q6?Q!}K%6BQ6CQ6DQ6FQ6GQ6HQ6IQ!zA%6LQ6N!yd&?!yp$6OQ!yJ+6S!sA&CO2S6Y!y0%6TQ!xa^!xB-3cO8S6Z!xEGS6[!t@&6X!$M@1!x>%S6\!xA$fG!{i&:O1O2fGf!x?~!x?/!x5%!x/%!x%/!wx6!&o9'dO1!s0$!$j3%28!#O4$afdO1O2i2l1m!tW$lfRf4f2O6fZO7Q1!$#~3!#<C&7f4O2S6]O1g01XnS6^f!#ov$!#_<17O1Q4g!sX%c!#Ej${Q1zf4!$k1'6]fc!{{%!$}0$!%J?$Z!vw$8!ty%d!#?D+!#AD'!~q$_!#PG$8O2S6`!#>d'5Q6`O3S6aeS6bQ6a!#?S59!#Kw-fe!tN%9O2S6!#M7+RQ6cO3S6deS6eQ6dQ!#?N'67!v#,:f7O2S6fO1S6g!#?D'69!#;9&f!#?7$hQ!#?2>62Q67Q69!tx&69O2Q6gQ63Q6fO1Q!#>#DQ65Q6fQ6f!sh'f!#=z%3O4S6iQ6hQ3LQ5PO1S6j!#9+%5QO2S6kQ!#=c$!#<F$l!#=W0@!#=-+AQ6@!#=L-@!#=L/A!#=L,m!#=L/=f:O2S6nO2S6oQ!#=L1n!#92$p!#=L2o!#=L,!#<I/000S6q!#=L51!#=L6r!#;l/6M!#;_2s!#=:+!ut$t!#=:/A!tQ,J!tQ3u!#=:2C!tL5v!tL05n!tL3w!#=,+[O2S6xQ17f[!#<J/2!#PR$S6yQ!#`S,2CO2!#9H%CQ1af!#_f%fZ!st&]O2S6zQ17f^!st05!w4%{O2S6|Q16Q5<!#<Y%\!#<Y+FO2S6}O2S6~!tB0GO2S7!#:g&GQ1a!%Am$!$XW%!#=Y+^O2S71!s~&_!s~,IO2S72O2S73!$m'$!$m-,!s%14WQ3OQ4XQ!%Vc&\FS74!s1&o!s-%]P!#_W&75!%V_&!%vG$!%W&/D!%W;2CO2S76Q!%W-$S77O3Q!%W-:!#bc$!s+5QQ12!~R$78f7Q!&}#'f7!sA&5O2S79O4f!sX+!sI%!sG+6O2S7:O4O4f1!t%64O2S7;!t%25XO4O4!#@qC!#Sq?!&|9'T!#c6'!#C}$7<Q4S!sF'XO2S7=!$r^&7>!&}[`!tB+=!t8%?!$V++7<Q3aO3S7@!#UH&!t8e4uO2S7AQ4SQ7?!s}K!#er[!t1,!$wL99O6S7B!uPb!$w>'7AO3!$y~/S7C!uSw!${4%!x%%=!%[~'S7D!u^;:O6S7E!w1\!${,<;O6S7F!t#/gO8!s$/!$z6Kdi2m4__x4!s4$mi2n4__x5!s4$ni2o4__x6!s4$oi2p4__x7!s4$p!#DB$!s+$Wi2q4__p!#Y`$q!#4uA!#?'$4f!'H\&2f6Q1wf5f!{o$G!s<+5!,3='7Q18f8O2S7Hf:O!#C3%f4f7!%Aa$!#75&!$|-%7!%41$!s`,6O2S7If?!sP,8!#4V$JQ19f7!%?s$!#:e-!s+D!#kv1!s+$!,8W$n!s+$o!s+$p!#G<$!s+$W!s+$q!#L`'K!$|p02!+I}'!sC$!#D>$9fH!sD,O2S7Kf=fH!#Cp+!&{R%`!%D6$!sm,afw!#D,$Kf@fBfFfGffp+01Q!#:M$A!#HY~!#HYU!#Ea$!#Dx$!#Bp$6jQ6kQ6lQ6mQ!#AR$6pQ6qQ6rQ6sQ6tQ6uQ6vQ!#>g$6xQ6y!#>4&!#>C%fZQ6zQ!#=b'6~!#=5&!#=G%!#=1$71Q73Q!#MWA!#uID!%,m+7L!},A!{d$9f0!#]N$112CS7M!#eV$KO1!w]~!w]VO5!#LS/!#K}&8!#K}'8f!$jE%!#Ln%!sD'6!&%0%!$+?%!sg'^p!#cI$!s8,!#MY4p!#PA$!%^1${!s7,p+01PO!#r{&IfrQ1^feO1f`!#eW%!sn69!tC$f!$@a%{!s<,p+01OO2!'K%%!uV3:!uV+:!&M'$!t~?Q6<!t4%gO1O3S7N!#OK$f0!#O2%8!#O2+<fg!#Mb$;O2O2S7OO3!uE+2!uw3Q!'Q/'7P!'8d$!tJ36g!sJ+!#Pg%7P!tC&7!tC,fff!tC%:!#PO&!uj0!tC-;!u>-!uhA@!sP%h!tI,!ue+9!tH,@fh!tH%<O2S7Q!tK%!ue&0!w4,;!wU%QO2S7R!u`3!vm'Q7RQ!vN%g01]nfh!s~$f!#Q`&lO1!#Rd5L!$2D&!tO$S!#Qr'9Q7SO3S7TeS7UQ7T!#Ra5=!t#&mO1O2fi!u>%=O2S7V!sm+VQ7VO3S7WeS7XQ7WQ!#k11NO2S7Y!#Rk+>f;O2S7ZO1S7[!#k1-7YO1S7\!#P$%7ZO2O3S7]!#RsB7YQ7\!u2&7\O2Q7[Q63Q7Z!#RsK7ZQ7Z!sh'Z!#Rs%7O4S7^Q7]Q3LQ5SO1S7_!#Ne&TO2S7`Q!#iX-@f!v5$aO2S7b!#S#/7!#}%'!uP'!sK$cQ7a!#S2,7a!#S2-7c!#S2+7d!#S2/Af>O2S7eO2S7fQ!#S20!#Or$S7g!#S2123!#S2-P!#Q_17h!#S255!#S257i!#S20{!#Qd17!%D_+2DO2S7k!#S2/E!tQ,}!tQ3l!#S22G!tL5m!#iF8GO!#|[1S7n!#@k+_O2S7oQ17f_!#RF/6!vH%pO2S7qQ70f^!sW&!wc$rQ17fb!sW09!sW%sO2S7t!#RT-1`O2S7u!$`Z+!tg'JO2S7vO2S7w!u{,KO2S7x!#SV%!sh'bO2S7y!sh&c!sh,MO2S7zO2S7{Q6[Q!#b1%p+02O!#gL'O!s|%!#b3~!#b3V!#3X$!~o%!|U%7_Q7`Q7bQ7dQ!zx%7gQ7hQ7iQ7jQ7kQ7lQ7mQ!x'%7oQ7q!#F5+D!#D2$D!wR&7!#Ws%^Q7rQ!wT%7uQ7w!sW,HO2Q7!%9S%\Q7yQ7{!~b&!%IDk4o!'O\$7|!#K@'7|!#K4H!#4=&6Q!$2@%!#If$}!~l%4tQ3m!{90!'M},!uv$?O1!&|8$!xc~!xcW1!%EK0!$1u$19!s2&!%Bj9!sL&7!s2&!%;P1!$CK%!#5~'!%?r$!sZ&!s;/yfif0O2S7!%?r%7~Q!%Dh<!#fQ$_!t|0j!t|-j!t|+S80!u#3k!~h$81!u&&k!u&4k!u&8k!u&7l!u&$8!sR$7Q82!%DnCl!vL-l!tH4l!tH8l!tH7m!tH%!&~W$Q83!%Dn;!#{|$84f!%Dq0n!tW-n!tW4n!tW'S8!%;`-!%}l$!tZ4p!tZ%6!tZ&6!%Dt8!#@b-TO2S87O1S88!#9d&89O!#?y&AQ89O3S8:eQ8:!#@e5E!#cs-fq!#6G$EO2S8;!sj+^Q8;O3S8<eQ8<!#@b2VO2S8=!#@b+FfCO2S8>O1S8?!#@b-8=O1S8@!#=X%8>O2S8AO3S8B!#@eB8=Q8@!u2&8@O2Q8?Q63Q8>!#@eK8>Q8>!sh'>!#@e%?O4Q8B!$'S+WO2S8CO!$<y,8CO1S8DO2!#@n/Hf!v>$EO2!#@k/!s7%!#@k,8!sM$FQ8E!#@k,8E!#@k-8F!#@k'!#@h/IfFO2S8GO2S8HQ!#@h1:!zD%I!#@h2!%kC%!t[$!#=E-!#fw$8!#k[28K!#@z5=!#@z58L!$'T;!#c,$8!#m@28N!#A4+LO2S8O!#A4/MO2S8P!tx/p+02NO2S8Q!ts3R!#AD2O!tn5S!#AD8OO2S8T!ti3U!|}+!&PT$7fg!uI0>!uI%V!~V/{!|'$f!s]&iO2S8WQ17fj!s`0A!s`%X!#3y/wf~!~|-~!~|4!sD$!t:-p!&8>%2f?!s:0!t'&Y!so%p!%i}&!sr/!s;&!#5J/!#Ly$2!#B-%l!v;,V!tD4DO!%@V%h!sa,nO2S8Z!sd&o!sd,Y!#4~$[Q53Q!%L<%p!%<s$!%L?-r2H!#ah$ri2s2H!#b&$s!#=,A!#=S~!#=SI!t&$]!s+$!%M&C!s+$!%L|>!#~T$2g01_JS8\!#6{/<!#Pb%l!x_$!#Rz,8!$2R%!%yV$Q7Q!%@]'!#SP%n!#Q8,!#67&!#TC/7[Q!'c{'8^!$#M2>!#Sh$TO2S8_!#TV%;!'CX&!$@i&f1Q8\!$X2&f:!xa%`!$@,'!#UZ3nO1S8aQ!'\m'!tB2=!tB%SO!$$b&:O1Q8`!#W$5!t]'Q8\f!$Wp%!%x>%!#Yn@!vs%?f!v`$bO1S8cQ!'wt'!t\2?!t\%UO2S8df0!#W/4!v-$WO2S8eg01_j!s9';fW!wQ%f;!w?$9f0f<O!$>o$?!#=5+7\!w-%2S8fO2S8g!#<:%;Q8fO3S8h!#<z5?!x}&o!x}$k!xO%?O2S8iO2S8!'p-$2fXQ8iO3S8k!#<y2PO2S8lQ1zQ7aO1S8mO3S8n!#<p,lO1S8oQ7cO3S8p!#<eClQ8o!#;{&oO2S8qQ8mQ7c!#VJJaQ7!$+{&7aO2O<S8rO<f9O4S8sQ8pQ3LQ5kO1S8t!#48%5lO2S8u!#<]/Bf!uy$vO2S8w!#<`0v!#<`2!sK$xQ8v!#<`-v!#<`/x!#VM+8y!#<c/Cf@O2S8zO2S8{!#<c'fAO2S8|!#:_'fB!#<S'2F!#:L2}!#:L-fD!#:I4~!#:I/2GO2S9!#mW-PS91g01aZS92f_!t0$S93Q7oQ9!&X?$8Q8\fa!{{&EO2S94O!#nf1S95!#>n/7O1O2S96!#>n28!#>n,7s!sj37!#>\5:!#>\598!#>\;!#@7$99!#<q19:!#>\+IO2S9;!#>\/JO2S9<!#>\2KO2S9=!ts3>!#>\2L!tn5?!#>\8LO2S9@!ti3Ag01bKS9BfdQ2MO2S9C!&am+2M!-'9/feQ2=g01blS9D!wX&!uF$Eg01cIS9FfeQ9EO2O2Q8\!s2+O!-'$%S9Gg01cfS9H!sB&S9I!um&9E!#?'-8\ff!t-&!v;$!s'$!v/$LQ17Q9KQ9J!xs,S9Mg01dMS9Nff!s@$S9O!sN$J!{o&!|N$2RQ8\fgQ2RO2S9P!#>K$9P!sI$!sq,Qg01e4S9R!sP+S!v''R!v'$S9T!s7&9FfhQ2SO2S9U!sA$!sj'Vg01eZS9W!sF+X!sj'S!sj&Y!}T'\f!%a`%f!wC$ZO2S9[fi!ss,\Q9FfiQ!s@%]!sZ&!#Bf%fNO2S9^O2S9_Q!#Mn,fkO2S9`Q17fk!z_0!#Ad%S9aQ19fPfPO2fj!#Ar/jO2S9b!#A7%j!yT,T!s^%cQ19fRfR!#Ao$ff?!,dY$!~;%_!#B?&f5!vo,dQ!#s`@!#s3%!+%T$3jQ3kO4S9!'tb$!#sB67Mf0fU!#s,&i2t!$ER$8!s6$t!#@F6!s:7i2u1!+#g$ui2v1q!s1$v!s+$s!s+$[!s+$\!s+$R!s+$!%W\$!#B@:ti2w!tX%9!s6$wi2x7!&e-$!#By$x!s+$!#Y<Ce!#<e%O1g01f@S9ff;Q8gQ8hQ8jQ8kQ!#9?$8tQ8uQ8wQ8yQ!#7b$8|Q8}Q8~Q91Q93Q95Q96Q97Q98Q9:Q9;Q9>Q9?Q9AQ9CQ9GQ9IQ9MQ9OQ9QQ9SQ9VQ9XQ9\Q!yz%!yf+9`Q!yC$Q18!yD,9bQ!xx$Q18!xy39d!$GtD!$GM$!xR=!s+$Q!#cy&f!$re%2!%t{$UfT!#^:+!xaO!sT$u!s+$!xW`!s+$!%|Y$!xBHO2O6O4!#Dr0!#Ew'8_Q8e!#t@85S!sJ'd!#C#$!#Ac,1fXO2S9gO3S9h!#tY8!#D,1@!#D,$VO2S9i!#Cw%=O1fYO2S9jO3S9kf0O3S9!+#?$0!$`u%8cQ!$`u%!s}&9k!tm%f!%>%&!st'!wk&0O1O1S9m!t#%nO3!#E?'fS9o!s|%g01f^S9p!#Ep+Q1z!,H8$S9qQ!sM&!u>1!v1$9qQ8dO3S9r!s7%g01g5S9sQ9q!#D@$Q8dO2S9tO2Q9g!vu$!u-+!+%g%!uN&!tH-!uU3!t?0p!v],!vP&O2S9uQ9iO3!sJ'sQ9uf0O2Q!ue1!u;/8d!wi7!t;'f0!sq/!t@,O2S9v!s|1I!#E5%!${j$KQ12f<Q5UO3S9weS9xQ9w!#H65@!wc-2fl!#H6$@O2S9y!sm+YQ9yO3S9zeS9{Q9zg01gLS9|!sE$4Q1zf>O!tp%!v2'A!v2%!#V>$9}!s<,O2S9~!#^H'!$bA$>O2S:0!#EU%1wQ2=!s2%!sY%2S:1Q:0O2S:2Q:!#:B$:3O3!#I$B!td&:0!#HpHf>f!#^S%f>O2O<S:4Q9~Q:3g01h7S:5!sg$4!sm-2g01h]!tD$!s%%2!uI+!$z-$0!#>{$012!yw%fg01i=Q9}Q:2Q!sw:id!sw,2=g01jD!vq-:!#`rI!sV$!s'$!uI%!vh&O<S:6!v7-:4OBS:7!t/1:6OBO!#c`,5kQ1zQ7eO1S:8!x$,lQ7fO3S:9!wNC5kQ5l!zY'lO2Q:8Q63!sw$!#MRJeQ7e!#MR&e!#c7%:O4S::Q:9!#c:+RO2S:;O1S:<!#F_&eQ!s7%=O2S:>!#Ma$p!$L4&!#MT+!s9+!zT,!s9&S:?!s0%!#MZ'!s5$!#M\-:?!#c>1p!#hH$Q1!#dY%!#M<$!t<,!s6%!{g-BO2S:@fB!t3,fB!t00@!t02fC!t,-!|A%f2f!|2$Af!|/$!tA2Q:!tB2!s7$S:CQ:!tD-Q:!tE1C!#eg2!t8%3f1O2S:D!%&@$!tV,8G!tC2!s7%!#FK$HQ8G!#Q?-G!#Q?/H!#fy8JfGO2S:EO2S:FQ!#Q<'H!$|a,fIO!#Nv&9JO2S:G!#M+-!#Q9/K!$|T?2!yU$H!#Lq-Q92!#JT%!t:&fO2Q:H!#KP+!#I:%:I!#NJ0!#Q$/!&N<$!#P}1?O!#hm8!#8$$:!#hm1!#Q45A!%$MA8X!#O40!#Pt+P!%$>1Q!tW1p+0!v$%K!tR=p+02S!%$AHSO!%$A29BfkQ2XO2!#PZ,X!#Li$:L!#P]'lQ2=Q9DQ2YQ9FflQ2YO2S:M!#PL$!s5'N!#PO+Q9H!s=&!#W6&YO!#PD0m!#M-%QO2S:OO2S:P!sS%:PQ:O!tu,Q9Nfm!s8$!sC$O!#P6-!sh%!v=$QQ8\fnQ:!su$!%:z%:R!#P@/Q9R!sH&!|_'Q!u^$!s4&9Ffo!#M/%!#P/'Q9W!s;+!v9%_!sY/8\fpQ2aO2fp!sX,F!s:&!sG&qQ46O!#vI/frO2S:SQ!&KZ+!y[&!%|w%!w9&CfAO3fq!sZ&t!uv$fu!sW0LO!#jp323O2S:!$pF%23!xh,]!t%-GfE!%'a$o!s^,5O!#kP%26!s[,`O2O2fC!&g,$!x$$4>O!}4'9O2S:U!yc&-!s%9Q!#<:&!s%9!$Z~0!$Z8&I!$ZI'76Q7!#9^$!$Zy'GO2O3S:VO3!$ZO&!sk9HO2S:W!sn,!s/%:V!$[7%!sc:!t<+:WO3!sQ$!$[[1!#F$&!$[_?7:f4!$ZR+S:Xf:!$Zv/8O2S:Yf:!sJ,!$[j5!sY1:O2f5!sV/!$[y4!tI%8!s}/!sk2!wx$Z!tF23!s4/!$03CV!$XpZ!$[F+!&KT$!-YU':[!$\j%:\!$Jt&:]!%@}B!$U{9<O6S:^!$\wG;Q!%^l$S:_Q4^Q!tK+O7O8!$WcC!u|]!'8w$t!$YA+:`!$^'`^Q3_Q!$`4+:a!su+:]O8!uBDg01jgS:b!$5iO!wC9=O6S:c!%GFD!&821!wU+TQ:[O1S:d!w]%e!&8J$:eO3S:f!wd+!$]^W:fQ3_!'Cc+!trG!'D8+!'=^E!v^Q!$b-F!x?,g!%;=F!sV+!v?Z7=!v?1!xQ:>O6O7S:h!v0~!v0;!%KI'S:i!tm;?O6S:j!uyZ5Z!uy0S:k!t5;@O6S:l!'CfG!w:@?!$k2,TQ!{^%!tL+m!t&a=!$j|,?Q!%PY,S:n!$erY:g!v/;AO6S:o!$j~x!$hQ/W!v?-p!t\;BO6!tY\!yr=C!s|1!}IE!$kb'!$hu0!$h{R!s+$!%&o$!%BQ$o!s+$pi2y4__x8!s4$yi2z4__x9!s4$zi2{5__x1!#J%${!s+$!$i-%!s+$qi2|4__p!$-t$|i2}4__p!$/6$}i2~4__p!$ix$~i304__p7pB0130i314__p!tC$31!#C{Y!#S{$9O2Q16f;Q17f7f!%^q,Q4BQ7J!sL&<O2S:q!#Lg/1cQ16f=!#FI%3!#Rc%:f2!&|U$S:r!#SH-r!#R6,f3!#R5+!#Rv$7H!s@'!%tH$!#UD%8!s[$f?O2S:s!sS,IfA!sI+6!sI%B!#G|,9f<!$l8';Q1wf:!+5f+:qfF!#Hw+!$k}%;O2fHO!#L;'8f;O2S:tfJ!sy+:f;O!-{;/!s+V!$l$Ny!s+$z!s+${!s+$!$l:/!s+$|!s+$}!s+$~pB113!t4$31!$Ql'c!$lX1!+7D'!sC$!vP%9f`!sD,!uf+N!#Mt,fN!sU%!s5'L!#QK%u!#R}&!xf$NfLO2!&0f$!#K]%!xr$!&RI%f`O2fNfHf:f`Q!$E+'s!$m\$!tL'!t5$fJfLf?fGfKfMfOfQfSf_p+01ip+02_O!+gR$Ei32!#s0%1pB2132i333H11!{v$3i343H!}'%34!$6[<i352H!}`$35i362H!|]%6!$8?A!#ov%i372H7!tL$!%<s$!#o|:!#oj932i38!u;&2!s7$8i39!s7&3!s7$9i3:2z6!s2$:i3;2H!s2%;i3<2z5!s2$<!sx$ri3=2z4!s8$=!s8$!#q`$!#pv5!%_`%!%Qe-4!#mb%Q!#m,%!#lW&!$hy'4!#l7%!#lh1!#p>1A!#p>$WO2S:w!#p>%>!%ul%3S:x!sV&:w!#ou'!#ol-1!#KK$y!sU%!#m&89j!#m&6!t$-!$6c-Q24!#mM,O!$ia+!u@$9nO3g01kKQ9m!#r7'!#hF&6g01m9S:z!xy%!{7$e!'Ay$!,EU$2S:{!#5]&9!%P412Q:zf!'C4$!sH$S:|Q:{Q:zf3f!#6['g01mSS:}!t/%f!#v|00!z+'!#jA+!th&:!~S%l!s+$ff0!#i''y!$8~%!%>Z$9f0!#{]$!vz&2!%,-&!ss$?!,/~&!w>'!sZ&?f!%QK&!$9Z&5m!~p+>Q5mO3S:~eS;0Q:~!#pA5B!t<-2fn!#pA$BO2S;!#3_+[Q;1O3S;2eS;3Q;2!#jn,]Q1zQ8zO1S;4!#jn+^Q8{O3S;5!#jnC]Q5^!u-'^O2Q;4Q63!sw$!$O#JzQ8z!$:&&z!#jn%<O4S;6Q;5Q3LQ87O1S;7!#^{&8O2S;8!$9?/Ef!ug$9O2S;:!#fs/;!$S6'!#fI%!sK%;Q;!&-k+9Q;9!#f~-;;!#;o'S;<Q8!%S%+fDO2S;=!#fm+!$fl+!#6o$FO2S;>!#c20S;?!#fw/!$fs4;@!#fz0LO2S;A!#:a,PS;BQ92fbQ;>O2S;C!tM&bO2S;DQ;A!v:'\!$53%!tP3EQ8IQ8KQ8LQ8NQ8OQ8RQ8SQ8UQ9B!$2^&;FQ1RQ9T!#c|'h!#c|&SQ9UO2Q:I!$59,;GQ9H!#hA&;H!#cn&S!#=}+8Q9[!v=%9[Q9Z!tc,S;IQ9N!$2I&;J!sI$Z!#c`-9^Q9!$0r%9_!#cL/S;KQ9RfjQ9^O2S;L!wy&9^!#cR1!#fS&!$4[+;MQ9W!s>&S;NQ:!sb':Nfl!sL,OQ:M!s<$P!zr$!#c;&nO2S;PQ17fn!#bb/E!#bb$S;QQ!-&1$!s<$!'4&$m!sb&pO2S;RQ17fq!sb0H!sb'S!#cI-1oO2S;TQ8[Q!+qN$!sR$JO!$O%%k!sO+21O2S;U!#c=%2!#c=+\!s|%V!#c@0;O2Q!#c6&S;W!'1pu4_Q3e!#JD-e!'j<Zf2Q7}O2Q3m!#CN9Qf0!#Dc%\O!#6Q&OO1f\f[!%u:+!#>>$0136!s+$7!$OW@3;!tV$r!#?nH!#>+,!$0f~B!$6&&:yO1Q9f!#94,!#8^$!#7u$!#6%$;7Q;8Q;:Q!#4c';=Q;?Q;@Q;BQ;CQ!~e>;FQ;GQ;HQ;IQ;JQ;KQ;LQ;MQ;NQ!{y5;PQ!{V$Q!#sH'!{W';RQ!{4%!{#'!sI,!{$-;UQ!z\+!zH+!%W;T!'{@+!&}IE!y{04U!%W57f!'yp%!yd&!#I++!'4P,2!'4P%eO!$7B/!y~~!y~~!y~1O2O6!#@O$f>O1!z-$f>!y~~!y~J4I!yo55i!y`7!$y5,f\!wu,O2!+J[$!u\$!wv~!wv~!wv<!uL&MO4O6Q9vf0!';x%MQ9rg01n5!$9D'!$8^6:zf0Q9u!#EV%fQ!$6U$9{Q9zQ9|Q:z!$0[,9}!#=#$:1Q:2O2!#DG+:z!yK$9Q:}!$122!$2|&7O<Q!$/E$:<Q!$-x&f@O!$,_0@!#C10f@O2S;Xf!%X{,f!%Xz/;XQ!$,_1AO2Q!$+/&p!%&k&!$0#0!$l91!s9&S;Y!s0%!$0#/!$l?/;YQ!$0#4F!t?-!#Eb%G!#DS$Z!tI1Q!s7%!#E_-ZO2S;[Q;Z!#E_-Z!tA0[!tA,8!$,H,F!$,H-GO!$#K'M!$%[<fI!$%X?9!uz$\!#EI-Q92!#D{%!t7&dO2S;]Q;\Q9L!t51@!$nP2;^!$,92!'Us%!tv$8V!#Eu2_!$,&5?!$W85;`!$W8;?!tG%a!$'f0S;b!$,B+NO2S;c!$,E/OO2S;dQ!$,H1PO2S;e!ts3f!$,K2Q!tn5g!$,N8QO2S;h!ti3iQ9B!#G+%!$,T+!#G/$3S;j!#HV'j!#HV%9^Q9F!#Fy'kO2Q9_!$,J0!sB%!uE&!s1%!$,J,!#Fz&!$mL$Q;l!s6$!$+N+N!#G\'7!$/'%!#H^&2YQ:N!xw%:NQ!$,+2!$-h&!u6$2Y!#HX1!$-<&!$,+/!s;'!#HO$O!sY/:Rfn!$+}-!$-2&2Q8\!$,d'!#8m$RQ17fp!xu0!'&1%Q19fAQ2=fA!/=a$foQ!$,I$s!sT0J!sT'6Q!#Go'1!w},[!#Go$mQ19fEQ2=fE!&{y$p+01mQ!$,='4!sX,^O!$+`2!#O~$\!t5$!$+]?Q1!#gZ<!$',26!$'62!$'|%FO2!$'>%!%_uN:Xf9!s1'Yf9!$&u?9Q79!$&\>!sd-!s{,Z!s{2!$&R~!$&R,:e!#p<&;n!$&0B7F!#|1A_!sx0!$%]]!$%$D!$$S,;n!$$SE!#ydQ:iQ:^!#xt<:kQ:c!#~4t!#}_Cd!#}_2!#|VG!#xvC!#x>^:j!#vH\pQ:l!#w-^!#yG/4r!#vBv!s+$!&5V$!,k?$!#u{/!s+$|!s+$}!s+$~pB013!#4kT7HQ16f:!#u@$9O!#u@2:t!#?3/!#D?-4O2f<!#:c&f4Q18!%`8$O!#to34!#to%:!&;/+8f;!#pK':Q1wf9!''{$Q16Q:t!$K:$!#t>/:O2f!$kc&7!#pY%!#B<$9f9Q2=f9f!&WA3!s+P!#t9Z!#t3G!#t,'a!#t,1Q!#R#-!'F7%9f^!sD,O2Q:u!vG&J!#<x,fJ!sX%3Q:vQ4>fHf:f^!#sM+q!#sM,Q!#sM$afLfJ!#sM/]p+01gp+02]OI!z^$E!#LN&0134!s+$5!#N>A!#NdE!#N>03;!s2$!#N>:!#N2?3!#rs%p!#rD,p!#r>T9tg01nU!%#x4;o!$dR%9tQ;oO6!$`~+9hO3g020;!#Np+9g!sQ$8cg020ZS;p!ss$f<!#Nf/!#Mn3Q8zO2S;q!$Qs0z!#BM'8{Q8z!$Qs-z!#K:-8{!#K:'S;r!$Qv/DfAO2S;sO2S;tQ!#KT'BO2S;uQ4BQ6Y!#KP&G!#Gc2v!#KS/E!#G`4w!#KV04O2S;x!|I-PS;yQ92f`!$|I$;z!#K\%`O2S;{Q;x!#Ff+!#jD$!tP3|!#Kn/8!#JM$}!#Kn29!#Kn,!$z}/!sj$~!#Kn5;!#Kn5<0!#Kn;!%k`$<1!#J'1<2!#Kn+JO2S<3Q4BQ7x!tY'@!tY2<4!#KT2M!tT55!tT07z!tB36Q9B!$z?&<7!#KJ,E!xr%!#KG&f!#KG&JQ9F!$VB%O2Q9K!#l~,<8Q9H!$z4&<9Q:G!#KB+!$yz$7Q9PQ!/:j$!sZ':Q9N!#n=&<;Q!$zZ$!#K>-SQ:I!#4{$:I!#K>/S<<Q9R!#n>&<=Q!$y_'9]!#K2,S<>Q9W!#n%&<?Q;!%09%Q9_fj!sL,@Q;kQ12Q;lQ1!#ld,lO2S<AQ17fl!x30!'l/%S<!#PY,TO2fkQ!#m:$o!sT0!'jH%S<C!t$+p!&u<$S<D!$yw%m!#Jb+W!sS%E!t%,X!#K9$iQ;!#K9&0!sU,Z!sU%F!#l\09!#l\-<G!%Xg1]!%Xg']p+02Y!#^Z~!#^Z~!#^Z<!#5y;;qQ;rQ!#4n$;uQ;vQ;wQ;yQ;zQ;|Q;}Q;~Q<0Q<2Q<3Q<4Q<5Q<6Q<7Q<8Q<9Q<:Q<;Q<<Q<=Q<>Q<?Q!yR5<AQ!y/'fQ!y+'!xk%<DQ<EQ4K!x=+!w~+!wj0f!'bS%2MO1O2fZf!wh~!wh~!wh@O4O6Q5Sf8O6fOf>!$y,0!$x^0f<!'&4%3fO!$y709k!$,q6!#<B$:8Q!+Ui&f0O!$,u%!,}9%!%@658mQ!+TI&fP!%B3%4!sk$4!sS4f0Q!,#G&fR!t%&ff0Q5kf:!t&75k!tY,QO3f0i3>3HSPpB213>!s+%i3?4Hsp'!s4$?!s@1@2H!wD$3@!s>1A5Hpre!$6K$Ai3B3HS!s3%B!sH%!tX6eQ1!&DO%fGO3g021=S<HQ11Q6_Q!+y;+!vs;5z!%u{'S<IfI!si%[!sW6O1S<Jg022V!sC+!s6$3H!sH,O3!%tD%!$xm%JQ!tY&7!%u$+<K!%C%+y!sC4LQ<K!tR$49S<M!tU,!s-1!#5^&N!s/'Og024fS<P!tj,NQ<JQ!s7-!u',Q<JO4S<QO4S<Rg025MS<SQ<OQ!s4$6CS<T!sm0QQ!s7-!ur07:S<U!uu-4O4!uS'O!ut$Lg027i!s[18!ss+O1Q<LfJ!z~$<KQ<Kg029CS<!w$-KO2O:O7i3C5lemma!~b$Cf1g029o!sM+!vm%<I!w5&!xC-!wX%eO1g02:K!sC34!#DU%!uR'!s>$!x&&I!$7l$S<WeQ<W!&L^+gO!&L^0;!$7B$afgO!$51'fUf7!-Ir&6fQ1a!xM$!'r_52;!#5o$!&nC$!%{i,S<X!#O`'TQ<XO3S<YeQ<Y!%k&%!$4_+gQ8a!$4W+hQ6oO3S<Z!$4WCgQ5!%Hh&5hO2Q8aQ63Q6n!&J4LnQ6n!sh&6n!$4W%6O4S<[Q<ZQ3L!%x&$<!%oY%Q7\O2S<]!#IK&bO2S<^!#IK0bO!#mj0!sK%_Q8b!#IV-b!#IV-<_!#IV+<`Q7cQ1!%\20!$;o$<a!#G@22O!$rC83!#@l$!#Et0b!#GO54!#GO6c!#Ey/!%vt/!sF$d!#G=+CO2S<e!#l,/D!t`+6R!tQ3!#ku3F!tL5!#ku0!%vo/!sF$h!#D9+^O2S<iQ6|!#Ay%FQ1afr!vJ%jf]Q;{Q17!%HM&!#K'/<kO2S<l!#D&/_O2S<mQ73!&\~+afv!sU%!'co%5!$mg%1bQ9@O2S<o!#Yd>!#gH'77!&GnR7:f6!#f4,6Q!&GZ&!s9+!sb17;!sV2!&G9H!&F?a!&Dz%!&EyK!$ar\A!$`TA8!$XoF!&D?[7DQ!&F#G!$6A9oQ!&D,0e!#aio!#aW0!#a3>!#_|%5!#\;'4Q7!/uS&7Q!%Fw$S<pf8!#OD$2=f3f6O2!+>o&1!#_}+6O2f;!s<%<p!&BF$9f6f7!#_oK!#_]H!&Al8NQ1?O2S<!$y>$!~3$>O!#_6,!$S@&fK!sD,O2f=!#^e+^O2O1!sE/Q1afz!#^n$Nf@fAfJfCp+01T!~f$O?!wY$!%zL~!%zLH!%EJ$Zi3D4Hbb!#E+$D!v4&:!#=8+3{p+02;fgf!$I<'R!#<w'8Q5RO3S<reQ<r!$Hq&]!sE+UQ8]O3S<seQ<sQ!#;L$<\Q<]Q<^Q!#::'<aQ<bQ<cQ<dQ<eQ<fQ<gQ!#7@$!#76%!#6V+2FO2Q<jO2!#77$!#6s$!#6f%6Q9<Q<nO2S<t!#6`'<o!$@V_e!}]]!+K@0g!}UPQS<u!u-,7}Q16Q4tf3O2Q!-PM<!{L%S<vf0Q<q!zD0C!z9%5!z9~!z9O!#P/'!'N2$!yw&O2!&<f/afh!&<^+<w!#@n'1a!sY&<fh!sY$<wO3Q3{Q!,DK&!sC$=fiO2S<xf1!$S\&!sy$i!sy%!%jX&!#]V&1`!&#~&9!s2&f!%@\+!$TF%f:!sY'!-]3&w!&%Z%p!'Bv&!sW,!-]5'!#GB1>!#GB&j!#GB,Xf:f8!#GB%n!tt&!#GB7>!#GB%!,#y$j!#GB$>O2S<!%F;+WQ<yO3S<zeQ<z!#Xs%5yQ8nQ!%ftJ!%fi$63Q7aO1Q!%f5'<{!%St8!#E1-!&z?$<|!#E125!#E1,7p!#CO2}!#Dz57!#Dz6~!#eK;!%cn$=0!#Cf1=!+Fu+2FO2S=2Q4BQ7!$J9%Q6U!tY2=3!#E&2!$5l3S=4!#eK02!tB35Q16Q7rQ!#D@,!$iS$9fF!yK&u!yK%!+qD$2f`!sL&cO2S=6Q17fdQ<!uG$7!sr$yQ<o!sr,!%=6$fJ!sr&y!sr%!+k;$2p!&}d$!#E]&dO2S=8!#E>%eQ8TO2S=9!#=i/!#5l2!'I/D!+Wr-!#CoU!%$f$5Z!+9r%!&_L-=:!t$,!#Cf9!+XtF!'HY&d!$x#/=;!+XoQ!#A[$QS=<!#A:06Q5_!,<&$9Q:D!+Xe&!+XQ&1wf3!+{W%2!#@7EQS==!#aI$N!{2&A!~y$+02QQ1af}O1fNfMfC!+X8/!#>w~!#>wIp!#>o%!,TQ$8O6Q1aQ<x!+;/$!#8%&!#5Z&<xO!wv$A!%N\%>!#6J&!sK'lO1Q1pf0fk!vX$!'_R+2<O!'_R,m!sM%1fl!sM%!vy%Q1!'_JN2@!'_J8np+02?!'_J:!s\$O2S=>!&Vx$2!0bH$=?!'_PBn!u%%2fm!u%%!'_HFl!'_H92>!'_H,2<!tP%@!'_K/!#9x&q!vz,k!#;\'>fjO2S=AO2S=B!w'/;!w'/l!sV+?fkO2S=CO2S=D!#_L'=E!w7R?!w79m!ta%!w7;?!ub/!'ni%!w1Am!u/+@flO2S=FO2O1S=G!-g5;=HO2S=I!tb,k!w@;=!t\/;!w@%J!w@&S=KO2S=LO2f0Q3qQ=EQ=L!vx-3|!vu'=C!#?u/k!#7b$?O2S=MQ!#?x1m!#?x,m!#?x0S=N!#?{%<Q!#?{6!'k@$2@O2S=O!s]/P!#@%+!xT$!#@%,@!#@%&l!#@%,Zf<f:O6S=QQ!#\W%!&Bv%S=R!yz$9Q18!#Nr&=Q=OO2!#qI%!$Ul$!#_|':;Q1zQ8vO1S=S!#`+':=Q8xO3S=T!#@%B:;Q:=!#AI%:=O2Q=SQ63!sw$!$m]JvQ8v!#Kj&v!#`+%;O4S=UQ=TQ3LQ5]O1S=V!wH&5^O2S=W!#`+%;sO2S=X!$Np0!$3R'Q;tQ;s!$Ne-s!#_y-;t!#_y+=YQ;;Q!#An1!&SM$=Z!#An27!#An,<!+rs1S=[!#An59!#An5=\!#@@0s!#@@2]!#A\+!{v$^!#_j/IO2S=_!#CD&v!tT3`!#Ai2!%Vv3S=a!$+&0=!tO3bQ16Q!#A0$cQ99O2S=!%pc&!t_$dfb!s5&eO2S=eQ17ffQ8MO2S=f!sb$!#@r&dQ8QO2S=g!sV&LO2S=!+6}$!#AL+fO2S=i!sX&gQ;hO2S=jp+024!+lE$!}p$AO1fr!,@<$_p!&<I$!#wh-!'fW%!$lO$!/C1$!#=7$i3E4Hal!#SX$Ei3F4Hal0!s4$F!#=S~!#=SN!}[0!{g%=VQ=WQ=XQ!z`+=ZQ=[Q=\Q=]Q=^Q=`Q=aQ!wr+!wh$fH!#3x%!&r~&!{J%kfbQ=eQ!wb+!wU$fL!sR&{!sR%O!sR%l!wc%=iQ!wII!#F7]!#E5,=;!#D7N!tC,19Q:Af!#7?$!'Wi$2!'dhBp+02U!&BB+fRfE!$nA-3E!y1~!y1V!tj%!#C`$lO1!#{6$aQ=CO1S=mf2O6Q3|p!#>[$!$&cG!#5?-!#Oo$!#5<16!#5<,!#O%/0!%aB78!%aBA!#6#/!%aB/G!%aB1H!tE+72!tE=p+02J!t@@!#5k/!'bF%;DQ7tQ<tfaQ;]Q17feQ8J!#8n'!#46$cO2Q7{!s9/2!$Y;$!s0$!#Z`%O!#O<%_!s^,eO!#mQ&fQ;!'AH%3!,13$!|E$@O1fq!|E&f~O1Q<uQ<v!#cz'T!$D/%!zP$!%2<$2TfIp+02P!#[j+!zX~!zXS!#[v%!'|p$!,V1$1O4O!%B=$HQ3}Q=IQ=KQ!/%j$=HfR!/%jAp!#Gq%!0%#$!#Ek/lp+02=!/N:&KQ1lQ=@!#EO7SQ1^Q=DO1S=n!#E72fN!/%M-p!#Dn%fRO!/%P/N!$K5&!#ER%p+02<!-M%$S=o!tL'J!tL8R!tL$B!#Jn&S=pO2fJQ3qQ=oQ=pf<g02:lS=q!ub$fj!&/`$e!&/d'eQ8kQ!#Zr:<|Q<}Q<~Q=1Q=2Q=3Q=4Q!#X#1=_!ye&I!#Wx%O!#Wq$=6Q!#W]18P!sP&M!#WV%!{9'^Q=8Q=9!z]2Q!z]'f}!zZ%QfF!sd$!#cF~!#cFV!uR$!&c^3!&d/%7!s2&!&Tb1!sD$O2!~g-Q4c!sZ'!s;/yfkf0O2S=r!st%=r!&c[481fa!sY,!#I1&!s5$!s2$!&gQ084!td&m!td4m!td8m!td7n!td%s!td&s!&eA7!&c41n!so7o!so%!%k?$Q=t!&dh;!&LA$!&de0p!w'-p!uE4p!uE8q!tT7r!tT%u!tT&u!&db;8@p!#a{&!'i[+CQ=vO3S=weQ=!&,D6G!#I>-fs!#7P$GO2S=x!sj+`Q=xO3S=yeQ=y!&NU2XO2S=zQ1zQ8EO1S={!#MQ'1eQ=zO1S=|Q8FO3S=}!#MYB=zQ=|!ts&=|O2Q={Q63!t#$!#MYJEQ8E!#MY&E!#MY%AO4Q=}!&#}+YO2S=~O!&d9,=~O1S>0!&d9':!&d,2:!$vr+:FQ:!&cz-:!$va/:!&cz9KfHO2S>1O2S>!u7$;^Q;_Q;`Q;bQ;cQ;fQ;gQ;i!zZ$WQ17fiQ:J!y{/!,Om$hQ9`Q<B!sM$!&^m,A!&^m6AO!$m_&Q!&^F'!,I}$!&_d0!,7U,p!,^D%!sr4D!sr'6Q!&^q'n!$I8+X!t74FO!%/R%!'Ux%p+020O2Q;m!&_=1J!&_=-!x>$r!s+$!&_1~!&_1~!&_1Z!$C%/6^Q=AO1!$:{%!$Yy$>!s>$!&^4$!$B_$G2HDpB213G!sb/1!sb:!&^p&O3Q=q!#[53=MQ!#ZQ,=PQ=QQ=R!#NDi6Q=dQ=kO2!#N456Q=hQ=!&:F$!#M|&Q=<Q!#hC&P!#4P%!zd$S>3p+02S!zT&@O1fPfO!#hI~!#hIb!#Kg&!#K_%!#<y-=m!|B%=m!&{x8!#L@$>4!}S%>4!}L/=m!#964!sV$O!#972Q=Ff0O2S>!%}v$Q>5!&{v<Q=!%:d$3!sg,!#zk'AfmO2O1S>6!sW%>6!u+:!sU%BfnO2S>7O1S>8!tH&8!#3^0Q>7!#;M6!s=&!u=3!s}%CfoO2S>9!uI%:!t#&:!&|=BQ>9O1S>!+1A%>;!tW39!tW99!tW=DfpO2S><!tW%=!t#&=!#>b:Q><O!#>c3!sq&EfqO2S>>O1S>?!so&?!tp3>!tp8!sg%Ffr!+,V$!ty9GfsO!&9C$>!'xy%>@!#?+<D!#>@&>AO!#>@&DQ>AO3S>BeQ>B!#?+5H!#RW+O2ft!#?+$HO2S>!&<s'faQ>CO3S>DeQ>D!#?++=~Q1zQ8GO1S>E!#>z'>0Q8HO3S>F!#>rC~Q>0!ta&>0O2Q>EQ63!sw$!#>rJGQ8G!#>r&G!#>r%BO4Q>F!#>r+ZO2S>G!#>r->!,H<$!#>o$>!wC$!#>o,!s7%!uB%2Q>1!#>o,>1!#>o->2!#>o8LfI!x\%!#WE0!%3K$!#WE1!,aF%!#fq$a!#WEC@!#WEA:J!#WE:O!#WE1P!tE,h!#WE@R!t@AK!#WE4!|32Qf}O2S>HO1S>!&>`%>I!|33!%P]%!sb3Rf~!|-%f;!sA3S!#9=$!$J8'!s?+T!#Ax$2S>J!#AF2Q>!%0C-!%J#,!sc+V!#B5$!tB%!%J19!sS+Zp+01G!sS%p!%CY+!#A],!sO&^p+01KO2!$x7$!#;7,!#Ag~!#Ag~!#AgqD!#A',!#<i%!s@&CO!'Sc3!sO/mO!#An&FO1S>KO!$\+6f0!sZ+f>!#B=1A!#B=$mO1O3S>LO3S>M!$`=&!tC7!}<&!$`<'S>N!t@6!tr0nO1!'U<%!t%22f=!#5t&!s]2f0O1Q>L!sY/!%e6$!sN3=O1Q>NO3S>OO2!#ws&;O6Q>!/e7$=G!%G{&!#E@0=n!sj,<!uU2?!uU%kO!&;9&!u}->O!ud0lQ!$$29Uf0!#\&$!ue%S>P!vk59u!vd+Q!sF&4Q8!#{]$KQ14f0Q9}!$cf&S>Q!sH&9uQ>Q!v'$4Q9uO2Q8mQ!$z;$@f=!#;T,o!wq%2S>!$DB+=Q>RO3S>SeS>TQ>S!#;W5A!#6i%1!~`%!#;W$AO2S>!&Zj+ZQ>UO3S>VeS>WQ>V!#H-\7x!#G~4;d!#Gv-!$pJ0S!$pJ'!ts$OO!'DN~!'DNV!vu%!v4b=d!v45!#vg&!v41>3!/:3$!u|~!u|V!%%o$lf9!+Fp'8lQ9u!%up'5k!{K'!$+60!1XI$S>X!$+9%!0}=<V!|R%!$ly,!|}-f!/h:0p!&b1$!}o2!tF%>X!'b]$!t1=Q:;!t20S>Y!~4,Z!/iL1mO1Q>Z!#3o-!s;&!$e|$Qf8O3S>[O3g02<Z!tU$KQ1lO1S>\g02=T!s3$!tj+!tG+!s8,!so%Rf9O3S>]!so$>D!t<$!%x6,!tu$^O1S>_!s;,li3H4bitspB113HS>`Q1KQ>_O1S>a!$kB/lQ<JQ>\O4S>b!tH%O1Q<MQ>_Q>`!$$%%>cQ<P!s8%Q>aQ>bO4S>dQ<SQ>cQ>dQ<T!sC'b!$kW/lQ>\Q<U!u^$!$kH%!t0&O!uV$<V!s^$XO2!us&Q>]f0O;Q>YQ>YQ<V!si$YO2O!&#l$Cf7g02??Q14g02@dQ=>fQfUf8g02AGp!$8j%p+02<!vK$C2g02CMS>eQ>^!x`$!vS+fQfUO4Q=>!#IB%!#mt&AQ1J!/c>$!#mt+R!%Ny,1!$:]2U!sR1QO2O3Q!t?7RfV!ul$!sq'g02Cd!sm,fQO4fMO4O8!zr0=>Q>[!zs:U!$mk&!$uJ+!|#%eO2!{q,fhO6!$;p+p+01kO6Q9}!%\o,>Og02EJ!#<U,!#>:34!#<N'i3I3HD!%6{$Ii3J3HD!$'$$JO!/qb/!+sc%n!tB%HO6i3K5Hwfd!sa%Ki3L8Hbits_d!sf%Li3M!sG$!s5%Mi3N5Hr!$X`&Ni3O6Hspl!/~J$3Oi3P4res!s4%Pi3Q7Hcwfull!s7$Qi3R4Hlcw!s4$Ri3S4Hlen!s4$Si3T4Hcbm!s4$Ti3U2H!s2%U!v/$li3V3HTj!s9$Vi3W3Hsp!z?$Wi3X4Hcbj!s4$X!#6O11!#DJ63V!sLCi3Y4Hrng!sT$Y!#Dx1!sz8!/pn~!/pn02122i3Z3H!,w/$3Zi3[2!s2&[Q1!$Df,CO!+zf,F!,,A%!$Dn-1SO!$@i,D!sU/G!0|S$!$DvZ1W!$@e8Ep+01V!+}B;W!+{k-UO!$@eEE!u'/H!,'H%!$DxC!0u/1!tK%U!tK/!#{j$!$Dk-ei3\5Hpos!&6p$\!s+$D!z-HE!z-E]4Hwf!t$%]!sTE^3H!tU&^!sSBU!s+$V!s+$!&C6$!+oi'!-O{6p!&0D$p+01CfqfpO4g02FbS>f!+[T&!%'g0!-P+'!-VD'1!#Rn$!sM3!z5$!/->&!-NZ,!sK03O!#>n%1!1eY'3!#^:&!sO0!-Id%!-OS%!-Ia$!$#z%!sK,6!st+!,#}%!-H[$!#I~,!-JO$!s5,!#Np-!s`%FO1!#?T&fq!s{&f1O6f0O4i3_2G!ym$3_i3`2G!wX%`!#CZ50!wX;!$-G$!wM4n!wM,Afofn!wM$HAS>gO3Q23g02I`S>h!sv/i3a1fn0113a01!2'1'>1112>00!07^$pB2!tH$213a!-Zk%4`Q4aQ!-bjC!#hk$U!-[H-Q2;!-b1%!-h-9n!-[Q1nO!-[Qa!-Fg&!#4BZA!#4B84p+01@!#4B;!1x^+~!~r%!/#cO~!sd+|!#3X3!{g5!-_y%z!zn'!-[BFef~fl!$VX$i3b5Hsu!0:D$3bi3c3Hc!y<$3ci3d3Hwc!s3$d!#3hDe5Hpre!s5$3e!sUEf4Hrb!sT%f!sTEg4Hv!07F$3g!sTEh3Ho!#>&$h!#<RBi3i3Hcb!sS$i!sSEj3Hh!u'%j!sSEk3Hir!sS$k!#>%G3!#>%Bf0!za,0fF!0$G/g!y?&Q16Q!,dp'2i!s<$Q!/uG$!s\$I!s\0l!sF%3>Q!,[e$!&&p$!0V2'KO!$Qs&9f9Q1Z!0I;&1`Q1ZO1S>iQ!/qM'3A!se$Z!0Rn2_!ss%!~_'^f0fLO3Q!0R:WLO!,#1&!-s3C]!~X]fa!~U:f`!~R8f!,UW'f_!~OS!0k=$]O1O3S>!/{30S>k!~N<[!~N0S>l!-rxF!0R6G^Q1Z!wg$!#7H4>i!#7D+>i!#7@Q2<!y2$!sl$LO2S>mQ>i!x40101Q>kQ!uBI!'mZ&!#jH%!#^#&!tf$!s9&!'`7&!#jk'!#6=$!0R'+!-%`$>nO!$`u'>!si'2Q>!%'O$?f!2S7'!%FF$!/VL,afL!tH%!&5dWO!$kcC!%0KA3_Q4N!%0K'O!,4[DQ12Q4!1S#$!#r/$!vZ+4!$Wk0C!v>%NO1f!+~g,212G!xr%!#{5,>iO!#}8$i!v-+O2!$d^+>ifMO2S>o!}N+!,kH+>ifN!#JL+S>p!}YO!,k58Q1Zf!,k30>j!#J-?>ifO!#Is@S>q!t,/!,tQ$>r!~a3!,j`'!}Q%S>s!~&$S>tO2S>uO2S>vO2Q3{!v1$fD!0Kc&>pQ>v!v6'3|!v3$f1fA!~7$!$Ha%g02J<Q>qQ>u!sY$rQ>!,#-$0Q1Z!0H63MO!#^w82nf0!#?5%!s}$If3!t}&fHO6!#UG&!xU$Ji3l4Hc!#Tc%!$vw$!x='K!#Ov+!,SQ$_Q>m!#6cV]!x0<\!x01s!x0=>o!#NvB!wp2!1+H$Y!#B73ef^Q1ZO1fSO6fLf2!#YL%Gi3m5HnonepB013mi3n4Hre!#AJ$n!#?oBf0O1n21!#=c&2!s/$!s'$!sFCi3o2HC!t4$!%8X$G!#?#F3F!#?zDp4Hw!$#}$3p!sTEq3Hs!sS%q!sSB<!s+$=!s+$:!s+$9!#PD21]f@f?f<O3Q!#P'C!2Oy'!#o;$!t26f!#Lv+1]f>f=f:O3Q!#L]%Q!#LX%!sX&!#LS50!#LS2=!#LS$!s2$<!#;c$g02JVf<!2ch%!//,$!#?I-:O!#?I\>!#?I:=!#?I8!$tY'!,cL%!#JrP<!sd+!1q66!#JNCi3r3Hwf!xw$ri3s5Hsub!z1%si3t!s5$P!s5$ti3u!s5$L!s5$ui3v4Hown!s4$vi3w2HV!s2$wi3x5Hroo!%_C$x!u6$>i3y3!0Pz%3yi3z4lens!s4$zi3{4!sU+{i3|1T!s1$|i3}3su!#I8$}g02L8eo").
Qed.
