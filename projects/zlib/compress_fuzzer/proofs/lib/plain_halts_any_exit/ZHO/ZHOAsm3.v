(** * ZHOAsm3 — the L4 delta assembly (leg gamma).

    OWNER: huffman-opt (fork).

    Instantiates the abstract window bridge (ZHOAsm), the census
    (ZHOAsm2) and the cone walk (ZHODelta) at the repaired
    zho_adjust_delta premise set, producing the certificate that the two
    arithmetic closers (12288 generic / 2048 at elems <= 30) consume.

    TRUST BOUNDARY: pure Gallina over the model + Stdlib. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  Base Bits Huff Trees BtWin BtCensus2 BtCensus3 BtCensus4 BtPass2
  KraftAdjust BtAdjust.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.ZHO Require Import ZHOCT ZHODelta ZHOAsm ZHOAsm2 ZHOPass2 ZHOFib.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_ZHOAsm3 () := KReplay.lz_vm "#$-EC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit3ZHO7ZHOAsm3;!s-$sembly<zw_walk_packI47Corelib4Init5Logic2ex00!s@29Datatypes4list!sF/7Numbers7BinNums1Z!sd>3nat00!uSd4Spec8PngModel4Base4zarr!uF83and00C46Stdlib5Lists4List2InC5!s=&6ZArith6BinInt1Z2leK!uZ?2!sD=8positive03!sKG!spH1!wq:q00!u9<3addC9!y^f8ZHODelta7zd_sumC!tA<6of_nat!tDh5ZHOCT5layer!{u|5zw_Sf!vDxP!u'|7zw_CAPF!z_@!yH:or00K!}U@1!yg=sub!sC=pow!sC=mulC!tD;6length!~tr;KraftAdjust5zksum!~J>t!tKr5BtWin4wsum!w3A2!tGx3ind!t#r9BtCensus26live_b!u/sTrees6t_freq!t&x5t_le!#8?<6to_nat!}k|>zw_cost_bridge!#=w~_sum_ratio!#5/g!t4&29zc_blc_ub!#<;'9micromega;ZifyClasses7rew_iff!sMB8or_morph!sNB9and!sOH5mkre!#3n2!#5N$7iff_sy!~b44Znat5Nat2Z7inj_iffK!#<X:1!tMB6eq!ul$!t1=9is_nonneg!zE<>pow_po!sN'!#7k74True!#>7=:pow!sf&!#4+;!#CN$1I!uI5:ZM!uT,!t#$!yO$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKind!#F<<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op2!#D~-!uO81!v6<8B!t\&C!x_@CZ!sT$Checker_sou!vk?bool!#?4=!sF%1!t@A=!t@0C!y[<4find!{4B2K!{4M2!w8D5Psatz06!sOK!tLO1!|Z@3!sD@2!z\F8!z1E2!vk<6option!sH4!#P,+1!#6b78eq_ind_r!s^83a!|h:!tf24!sIE3!wYK!sr?3Pol01!#Gi?3!}LI1!vF9or!{b-!#7I%:!s,%_dec;Z_lt_le_dec!|q26Specif7sum!|q'!x`D!tzJ5!#A6<eq_dec!xH83not!tRF7!#:L75False!#7Z7!#<+-;!#>s%_revC5!w\+!wT&6PosDef3Pos;of_succ_nat!zF9!sl%fl!#=FBmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!#@&Dapp!#Y,<!#UA+!#=n,P!wi+Pos!ur5!x814ZnatBZpos_P_!vBC6!}b%!#KDw?wsum_split_las!tO33Nat!#PX@max!w8?@!#Vc$_!#I#$_eq!sp<8max_spec!z{F6!#C>=8inj!vn$!sJ+5!sI$8PeanoNa!uJ<!sj-;!sj%b_max!w=x;!w=$!#E58!tV%Z2Nat2id!#Z=m:zct_!tG$S!s|h6!#K2$=za_!y\,!#3]2!w<$2l!#G%5!w6-6inj_l!#M~|;zw_NL_facts!von3cge!vho5za_NL!#^~~_lo!t,|4zw_n!t+|8zw_leafb!y;~!y;$total!#4T;;le_gt_cases!#7S79False_ind!#T~o<zc_telescope!t$p4zc_I!sxp8zc_level!s|tI_pos!s|o3>zha_zksum_wsum!#8;w8wsum_ext!#GTD5!#4Lm=!#8='zero!#P$<prod00!#U#';setoid_ring<Ring_polynom!tq&!#DJ+!sP/!#GS%Ring>Zr!s9$_lemma1!sU88!t#$tac@!sP$subst_niterK!tVK7!sPL3!sPL4!#J<7!#Za$!u?9!sl0>mk_monpol_list!#Ak<opp!sC=eq!#BM<7quotrem!wtE3Mon!xDG3Pol!xB:!sN2eq!sLE:norm!x=%!{SE7!#O7=N02!u{<9pow_add_r!sI<=pow_le_mono_r!zpQ2!u]E6PEeval!sO8;!{A%heory5IDphi!tt<4of_N!t<E8Pphi_pow!t>9InitialRing9get_signZK!xgI3!sNJ2!sNJ1!|yL6!sPL5!sPL9!w0=to_N!zPE!#\-K5!sOK7!tC>!wH2!spB3!spC!#\ZF!#XM<2".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** gb_adjust is the iterated cone body *)

Lemma zha_adjust_iter : forall (k f : nat) (blc : zarr),
  (1 <= k)%nat -> (k <= f)%nat ->
  gb_adjust f 15 blc (2 * Z.of_nat k) = zd_iter k blc.
Proof.
  induction k as [|k IH]; intros f blc Hk Hf; [lia|].
  destruct f as [|f]; [lia|].
  destruct k as [|k].
  - rewrite gb_adjust_unfold_last by (cbn [Z.of_nat]; lia).
    reflexivity.
  - rewrite gb_adjust_unfold_step by (rewrite !Nat2Z.inj_succ; lia).
    replace (2 * Z.of_nat (S (S k)) - 2) with (2 * Z.of_nat (S k))
      by (rewrite !Nat2Z.inj_succ; lia).
    rewrite (IH f (gba_body 15 blc) ltac:(lia) ltac:(lia)).
    symmetry. apply zd_iter_S_in.
Qed.

(** ** zksum, split at the top level *)

Lemma zha_zko_wsum : forall (x : zarr) (k a : nat),
  zksum_over 15 x (seq a k)
  = wsum (fun j => x j * 2 ^ (15 - j)) (Z.of_nat a) k.
Proof.
  intros x k; induction k as [|k IH]; intro a; [reflexivity|].
  cbn [seq]. rewrite zksum_over_cons. rewrite (IH (S a)).
  rewrite zct_wsum_S. cbv beta.
  replace (Z.of_nat a + 1) with (Z.of_nat (S a))
    by (rewrite Nat2Z.inj_succ; lia).
  reflexivity.
Qed.

Lemma zha_zksum_wsum : forall (x : zarr),
  zksum 15 x = wsum (fun j => x j * 2 ^ (15 - j)) 1 14 + x 15.
Proof.
  intro x. unfold zksum.
  change (Z.to_nat 15) with 15%nat.
  rewrite (zha_zko_wsum x 15 1).
  change (Z.of_nat 1) with 1.
  rewrite wsum_split_last. cbv beta.
  replace (1 + Z.of_nat 14) with 15 by (cbn [Z.of_nat]; lia).
  replace (15 - 15) with 0 by lia.
  rewrite Z.pow_0_r. lia.
Qed.

Lemma zha_fib_step : forall n, fibZ n <= fibZ (S n).
Proof.
  intro n. destruct n as [|m]; [cbn; lia|].
  rewrite fibZ_SS. pose proof (fibZ_nonneg m). lia.
Qed.

Lemma zha_fib_mono : forall a b, (a <= b)%nat -> fibZ a <= fibZ b.
Proof.
  intros a b Hab. induction Hab as [|b Hab IH]; [lia|].
  pose proof (zha_fib_step b). lia.
Qed.

Section ZHOAssembly.

Variables (elems maxc1 : Z) (tE tL t2 t3 : Tree) (hp3 : zarr)
          (hmaxf ndf : Z) (blc1 blc2 : zarr) (ov ol1 ol2 v K : Z).
Hypothesis Hpk : BtParked elems maxc1 tE tL hp3 hmaxf ndf.
Hypothesis Hel : 0 < elems <= L_CODES.
Hypothesis Hmc : maxc1 < elems.
Hypothesis Hmf0 : 0 <= hmaxf.
Hypothesis Hfnn : forall n, 0 <= n < elems -> 0 <= t_freq tE n.
Hypothesis Hmass : wsum (fun x => ind (live_b tE maxc1 x) * t_freq tE x)
                     0 (Z.to_nat elems) <= 16384.
Hypothesis Hp1len : forall p, hmaxf + 1 <= p < HEAP_SIZE ->
  t_len t2 (hp3 p) = Z.min (t_len t2 (t_dad tL (hp3 p)) + 1) 15.
Hypothesis Hp1root : t_len t2 (ndf - 1) = 0.
Hypothesis Hp1rng : forall p, hmaxf + 1 <= p < HEAP_SIZE ->
  1 <= t_len t2 (hp3 p) <= 15.
Hypothesis Hblc : forall b, 0 <= b <= 15 ->
  blc1 b = wsum (fun p => ind ((hp3 p <=? maxc1)
                               && (Z.eqb (t_len t2 (hp3 p)) b)))
             (hmaxf + 1) (Z.to_nat (HEAP_SIZE - (hmaxf + 1))).
Hypothesis HW1 : forall p q, hmaxf + 1 <= p -> p <= q -> q < HEAP_SIZE ->
  hp3 p <= maxc1 -> hp3 q <= maxc1 ->
  t_freq tE (hp3 q) <= t_freq tE (hp3 p).
Hypothesis HW2 : forall p, hmaxf + 1 <= p < HEAP_SIZE -> hp3 p <= maxc1 ->
  fibZ (Z.to_nat (t_len t2 (hp3 p)) + 1) * t_freq tE (hp3 p)
  <= wsum (fun x => ind (live_b tE maxc1 x) * t_freq tE x)
       0 (Z.to_nat elems).
Hypothesis Hov : ov = 2 * v.
Hypothesis Hv1 : 1 <= v.
Hypothesis HKrng : 0 <= K < 2 ^ 15.
Hypothesis Hzk : zksum 15 blc1 = 2 ^ 15 + v.
Hypothesis HvK : v <= blc1 15.
Hypothesis Hz1 : forall b, b < 1 \/ 15 < b -> blc1 b = 0.
Hypothesis Hbnd : forall b, 0 <= blc1 b <= K - 2 * v.
Hypothesis Eblc2 : blc2 = gb_adjust (Z.to_nat ov + 1) 15 blc1 ov.
Hypothesis Ep2 : gb_pass2 (2 * Z.to_nat HEAP_SIZE + Z.to_nat MAX_BITS + 4)
                   hp3 maxc1 t2 blc2 15 (blc2 15) HEAP_SIZE ol1
                 = (t3, ol2).

(** ** the window instantiation *)

Definition zw_lo : Z := hmaxf + 1.
Definition zw_n : nat := Z.to_nat (HEAP_SIZE - (hmaxf + 1)).
Definition zw_leafb (p : Z) : bool := hp3 p <=? maxc1.
Definition zw_F (p : Z) : Z := t_freq tE (hp3 p).

Lemma zw_hi : zw_lo + Z.of_nat zw_n = HEAP_SIZE.
Proof.
  unfold zw_lo, zw_n.
  pose proof (zc_hmaxf_ub elems maxc1 tE tL hp3 hmaxf ndf Hpk). lia.
Qed.

Lemma zw_Fnn : forall p, zw_lo <= p < zw_lo + Z.of_nat zw_n ->
  zw_leafb p = true -> 0 <= zw_F p.
Proof.
  intros p Hp Hl. unfold zw_F.
  rewrite zw_hi in Hp. unfold zw_lo in Hp.
  unfold zw_leafb in Hl. apply Z.leb_le in Hl.
  destruct (zc_class elems maxc1 tE tL hp3 hmaxf ndf Hpk p ltac:(lia))
    as [Hr|Hr]; [|lia].
  apply Hfnn. lia.
Qed.

Lemma zw_Fmono : forall p q, zw_lo <= p -> p <= q ->
  q < zw_lo + Z.of_nat zw_n ->
  zw_leafb p = true -> zw_leafb q = true -> zw_F q <= zw_F p.
Proof.
  intros p q Hp Hpq Hq Hlp Hlq. unfold zw_F.
  rewrite zw_hi in Hq. unfold zw_lo in Hp.
  unfold zw_leafb in Hlp, Hlq.
  apply Z.leb_le in Hlp. apply Z.leb_le in Hlq.
  apply HW1; lia.
Qed.

(** ** masked symbol sums are leaf-window sums *)

Lemma zw_mask : forall (X : Z -> Z),
  wsum (fun s => ind (live_b tE maxc1 s) * X s) 0 (Z.to_nat elems)
  = wsum (fun p => ind (zw_leafb p) * X (hp3 p)) zw_lo zw_n.
Proof.
  intro X.
  pose proof (zc_hmaxf_ub elems maxc1 tE tL hp3 hmaxf ndf Hpk) as Hub.
  (* RHS: expand each leaf term over the value spike *)
  rewrite (wsum_ext (fun p => ind (zw_leafb p) * X (hp3 p))
             (fun p => wsum (fun s => ind ((hp3 p =? s)
                                           && zw_leafb p) * X s)
                         0 (Z.to_nat elems))
             zw_lo zw_n).
  2:{ intros p Hp.
      rewrite zw_hi in Hp. unfold zw_lo in Hp.
      destruct (zw_leafb p) eqn:El.
      - unfold zw_leafb in El. apply Z.leb_le in El.
        destruct (zc_class elems maxc1 tE tL hp3 hmaxf ndf Hpk p
                    ltac:(lia)) as [Hr|Hr]; [|lia].
        rewrite (wsum_ext (fun s => ind ((hp3 p =? s) && true) * X s)
                   (fun s => ind (hp3 p =? s) * X (hp3 p))
                   0 (Z.to_nat elems)).
        2:{ intros s Hs. rewrite andb_true_r.
            destruct (Z.eqb_spec (hp3 p) s) as [->|Hne];
              cbn [ind]; lia. }
        rewrite (za_wsum_const_ind (fun s => hp3 p =? s) (X (hp3 p))
                   0 (Z.to_nat elems)).
        assert (Hpc1 : wsum (fun s => ind (hp3 p =? s)) 0 (Z.to_nat elems)
                       = 1).
        { rewrite (wsum_ext (fun s => ind (hp3 p =? s))
                     (fun s => if Z.eq_dec s (hp3 p) then 1 else 0)
                     0 (Z.to_nat elems)).
          2:{ intros s _.
              destruct (Z.eqb_spec (hp3 p) s) as [->|Hne]; cbn [ind].
              - destruct (Z.eq_dec s s); [reflexivity|congruence].
              - destruct (Z.eq_dec s (hp3 p)); [congruence|reflexivity]. }
          rewrite zct_wsum_spike.
          replace ((0 <=? hp3 p)
                   && (hp3 p <? 0 + Z.of_nat (Z.to_nat elems))) with true
            by (symmetry; apply andb_true_iff;
                split; [apply Z.leb_le; lia
                       |apply Z.ltb_lt; rewrite Z2Nat.id; lia]).
          reflexivity. }
        rewrite Hpc1. cbn [ind]. ring.
      - rewrite (wsum_ext (fun s => ind ((hp3 p =? s) && false) * X s)
                   (fun _ => 0) 0 (Z.to_nat elems))
          by (intros; rewrite andb_false_r; cbn [ind]; lia).
        rewrite zct_wsum_zero. cbn [ind]. ring. }
  rewrite (za_wsum_swap (fun p s => ind ((hp3 p =? s) && zw_leafb p) * X s)
             zw_lo zw_n 0 (Z.to_nat elems)).
  apply wsum_ext. intros s Hs.
  rewrite Z2Nat.id in Hs by lia.
  (* per symbol: the leaf-window count of s is ind (live s) *)
  assert (Hcnt : wsum (fun p => ind ((hp3 p =? s) && zw_leafb p)) zw_lo zw_n
                 = ind (live_b tE maxc1 s)).
  { pose proof (bp_cnt _ _ _ _ _ _ _ Hpk s) as Hc.
    replace ((elems <=? s) && (s <? ndf)) with false in Hc
      by (symmetry; apply andb_false_iff; left; apply Z.leb_gt; lia).
    cbn [ind] in Hc.
    rewrite Z.add_0_r in Hc.
    rewrite <- Hc.
    unfold pcount, wcount.
    replace (Z.to_nat (HEAP_SIZE - hmaxf)) with (S zw_n)
      by (unfold zw_n; lia).
    rewrite zct_wsum_S. cbv beta.
    rewrite (zc_root elems maxc1 tE tL hp3 hmaxf ndf Hpk).
    pose proof (bp_ndf _ _ _ _ _ _ _ Hpk) as Hndf.
    replace (ndf - 1 =? s) with false
      by (symmetry; apply Z.eqb_neq; lia).
    cbn [ind]. rewrite Z.add_0_l.
    replace (hmaxf + 1) with zw_lo by reflexivity.
    apply wsum_ext. intros p Hp.
    rewrite zw_hi in Hp.
    destruct (Z.eqb_spec (hp3 p) s) as [Ee|Hne]; cbn [andb];
      [|reflexivity].
    unfold zw_leafb. rewrite Ee.
    destruct (live_b tE maxc1 s) eqn:El.
    - pose proof El as El'.
      unfold live_b in El'.
      apply andb_prop in El' as [El1 _].
      apply andb_prop in El1 as [_ El2].
      rewrite El2. reflexivity.
    - exfalso.
      pose proof (pcount_member hp3 hmaxf p
                    ltac:(unfold zw_lo in Hp; lia)) as Hm.
      rewrite Ee in Hm. rewrite Hc in Hm.
      cbn [ind] in Hm. lia. }
  rewrite (za_wsum_const_ind (fun p => (hp3 p =? s) && zw_leafb p)
             (X s) zw_lo zw_n).
  rewrite Hcnt.
  destruct (live_b tE maxc1 s); cbn [ind]; ring.
Qed.

(** ** fibZ positivity *)

Lemma zha_fib_pos : forall n, (1 <= n)%nat -> 1 <= fibZ n.
Proof.
  intros n Hn.
  induction n as [|n IH]; [lia|].
  destruct n as [|n]; [cbn; lia|].
  rewrite fibZ_SS. pose proof (fibZ_nonneg n).
  assert (1 <= fibZ (S n)) by (apply IH; lia). lia.
Qed.

(** ** bsumr is a wsum *)

Lemma zha_bsumr_wsum : forall (x : zarr) (k : nat) (b : Z),
  BtPass2.bsumr x k b = wsum x b k.
Proof.
  intros x k; induction k as [|k IH]; intro b; [reflexivity|].
  cbn [BtPass2.bsumr]. rewrite zct_wsum_S. rewrite IH. reflexivity.
Qed.

(** ** the adjusted histogram: nonneg, zeros, conservation, iter form *)

Lemma zw_adjust_pack :
  (forall b, 0 <= blc2 b)
  /\ (forall b, b < 1 \/ 15 < b -> blc2 b = blc1 b)
  /\ wsum blc2 1 (Z.to_nat 15) = wsum blc1 1 (Z.to_nat 15)
  /\ blc2 = zd_iter (Z.to_nat v) blc1.
Proof.
  assert (Hfuel : 1 <= v <= Z.of_nat (Z.to_nat ov + 1))
    by (rewrite Nat2Z.inj_add, Z2Nat.id by lia; cbn [Z.of_nat]; lia).
  destruct (adjust_chain (Z.to_nat ov + 1) 15 K blc1 v
              ltac:(lia) HKrng Hfuel Hzk HvK Hz1 Hbnd)
    as (_ & _ & Hnn & Hzo & Hcons).
  assert (Eov : 2 * v = ov) by lia.
  rewrite Eov in Hnn, Hzo, Hcons.
  assert (Eit : blc2 = zd_iter (Z.to_nat v) blc1).
  { rewrite Eblc2.
    rewrite <- (zha_adjust_iter (Z.to_nat v) (Z.to_nat ov + 1) blc1
                  ltac:(lia) ltac:(lia)).
    f_equal. lia. }
  split; [intro b; rewrite Eblc2; apply Hnn|].
  split; [intros b Hb; rewrite Eblc2; apply Hzo; exact Hb|].
  split; [rewrite Eblc2; exact Hcons|].
  exact Eit.
Qed.

(** ** pass 2's order package *)

Lemma zw_pass2_pack :
  (forall b, 1 <= b <= 15 ->
     wsum (fun p => ind ((hp3 p <=? maxc1)
                         && (Z.eqb (t_len t3 (hp3 p)) b))) zw_lo zw_n
     = blc2 b)
  /\ (forall p q, hmaxf + 1 <= p -> p <= q -> q < HEAP_SIZE ->
        hp3 p <= maxc1 -> hp3 q <= maxc1 ->
        t_len t3 (hp3 p) <= t_len t3 (hp3 q))
  /\ (forall p, hmaxf + 1 <= p < HEAP_SIZE -> hp3 p <= maxc1 ->
        1 <= t_len t3 (hp3 p) <= 15).
Proof.
  destruct zw_adjust_pack as (Hnn2 & _ & Hcons & _).
  assert (Htot : BtPass2.lcnt maxc1 hp3 t2 (hmaxf + 1)
                   (Z.to_nat (HEAP_SIZE - (hmaxf + 1)))
                 = BtPass2.bsumr blc2 (Z.to_nat 15) 1).
  { unfold BtPass2.lcnt.
    rewrite zha_bsumr_wsum.
    rewrite <- (zc_hist_total elems maxc1 tE tL t2 hp3 hmaxf ndf blc1
                  Hpk Hp1rng Hblc).
    change (Z.to_nat 15) with 15%nat in Hcons |- *.
    change (wsum (fun b => blc1 b) 1 15) with (wsum blc1 1 15).
    lia. }
  destruct (zho_pass2_order elems maxc1 15 tE tL hp3 hmaxf ndf
              Hpk ltac:(lia) Hmf0 t2 blc2 Hp1rng Hnn2 Htot
              ol1 t3 ol2 Ep2) as (Hh & Hor & Hrg & _ & _).
  split; [|split].
  - intros b Hb.
    rewrite <- (Hh b Hb). unfold BtPass2.hist. reflexivity.
  - exact Hor.
  - intros p Hp Hl. exact (Hrg p Hp Hl).
Qed.

(** ** counts against a per-level histogram are cge suffix sums *)

Lemma zw_count_cge : forall (L : Z -> Z) (x : zarr),
  (forall p, zw_lo <= p < HEAP_SIZE -> zw_leafb p = true ->
     1 <= L p <= 15) ->
  (forall b, 1 <= b <= 15 ->
     x b = wsum (fun p => ind (zw_leafb p && (Z.eqb (L p) b)))
             zw_lo zw_n) ->
  forall j, 1 <= j <= 15 ->
  wsum (fun p => ind (zw_leafb p && (j <=? L p))) zw_lo zw_n = cge x j.
Proof.
  intros L x Hrng Hhist j Hj.
  unfold cge.
  rewrite (wsum_ext x
             (fun b => wsum (fun p => ind (zw_leafb p && (Z.eqb (L p) b)))
                         zw_lo zw_n)
             j (Z.to_nat (16 - j))).
  2:{ intros b Hb. apply Hhist.
      rewrite Z2Nat.id in Hb by lia. lia. }
  rewrite (za_wsum_swap
             (fun b p => ind (zw_leafb p && (Z.eqb (L p) b)))
             j (Z.to_nat (16 - j)) zw_lo zw_n).
  apply wsum_ext. intros p Hp.
  rewrite zw_hi in Hp.
  destruct (zw_leafb p) eqn:El; cbn [andb].
  2:{ rewrite (wsum_ext (fun b => ind false) (fun _ => 0)
                 j (Z.to_nat (16 - j))) by (intros; reflexivity).
      rewrite zct_wsum_zero. reflexivity. }
  pose proof (Hrng p ltac:(lia) El) as HL.
  rewrite (wsum_ext (fun b => ind (Z.eqb (L p) b))
             (fun b => if Z.eq_dec b (L p) then 1 else 0)
             j (Z.to_nat (16 - j))).
  2:{ intros b _.
      destruct (Z.eqb_spec (L p) b) as [->|Hne]; cbn [ind].
      - destruct (Z.eq_dec b b); [reflexivity|congruence].
      - destruct (Z.eq_dec b (L p)); [congruence|reflexivity]. }
  rewrite zct_wsum_spike.
  rewrite Z2Nat.id by lia.
  destruct (Z.leb_spec j (L p)) as [Hle|Hgt].
  - replace (L p <? j + (16 - j)) with true
      by (symmetry; apply Z.ltb_lt; lia).
    reflexivity.
  - reflexivity.
Qed.

(** ** cge bounds *)

Lemma zw_cge_nn : forall (x : zarr), (forall b, 0 <= x b) ->
  forall j, 0 <= cge x j.
Proof.
  intros x Hx j. unfold cge. apply wsum_nonneg. intros; apply Hx.
Qed.

Lemma zw_cge_le_total : forall (x : zarr), (forall b, 0 <= x b) ->
  forall j, 1 <= j <= 15 ->
  cge x j <= wsum x 1 15.
Proof.
  intros x Hx j Hj.
  unfold cge.
  rewrite (za_wsum_split x 1 (Z.to_nat (j - 1)) 15 ltac:(lia)).
  replace (1 + Z.of_nat (Z.to_nat (j - 1))) with j by lia.
  replace (15 - Z.to_nat (j - 1))%nat with (Z.to_nat (16 - j)) by lia.
  assert (0 <= wsum x 1 (Z.to_nat (j - 1)));
    [apply wsum_nonneg; intros; apply Hx|lia].
Qed.

(** ** the entry histogram total is the leaf census NL *)

Lemma zw_NL_total :
  za_NL zw_lo zw_n zw_leafb = wsum blc1 1 15.
Proof.
  unfold za_NL, za_rr.
  replace (Z.to_nat (zw_lo + Z.of_nat zw_n - zw_lo)) with zw_n by lia.
  change (wsum blc1 1 15) with (wsum (fun b => blc1 b) 1 15).
  rewrite (zc_hist_total elems maxc1 tE tL t2 hp3 hmaxf ndf blc1
             Hpk Hp1rng Hblc).
  reflexivity.
Qed.

(** ** the cost bridge: masked cost delta <= layer delta *)

Definition zw_Sf : Z -> Z := za_Sx zw_lo zw_n zw_leafb zw_F.
Definition zw_L2 (p : Z) : Z := t_len t2 (hp3 p).
Definition zw_L3 (p : Z) : Z := t_len t3 (hp3 p).
Definition zw_CAPF (lv : Z) : Z := 16384 / fibZ (Z.to_nat lv + 1).

Lemma zw_NL_facts :
  cge blc1 1 <= za_NL zw_lo zw_n zw_leafb
  /\ za_NL zw_lo zw_n zw_leafb <= elems
  /\ (forall j, 1 <= j <= 15 -> cge blc1 j <= za_NL zw_lo zw_n zw_leafb)
  /\ (forall j, 1 <= j <= 15 -> cge blc2 j <= za_NL zw_lo zw_n zw_leafb).
Proof.
  destruct zw_adjust_pack as (Hnn2 & _ & Hcons & _).
  pose proof zw_NL_total as HT.
  assert (Hle : za_NL zw_lo zw_n zw_leafb <= elems).
  { rewrite HT.
    change (wsum blc1 1 15) with (wsum (fun b => blc1 b) 1 15).
    rewrite (zc_hist_total elems maxc1 tE tL t2 hp3 hmaxf ndf blc1
               Hpk Hp1rng Hblc).
    exact (zc_leafcount_le elems maxc1 tE tL hp3 hmaxf ndf Hpk Hel Hmc). }
  assert (H1 : forall j, 1 <= j <= 15 ->
            cge blc1 j <= za_NL zw_lo zw_n zw_leafb).
  { intros j Hj. rewrite HT.
    apply zw_cge_le_total; [intro b; pose proof (Hbnd b); lia|exact Hj]. }
  assert (H2 : forall j, 1 <= j <= 15 ->
            cge blc2 j <= za_NL zw_lo zw_n zw_leafb).
  { intros j Hj. rewrite HT.
    change (Z.to_nat 15) with 15%nat in Hcons.
    rewrite <- Hcons.
    apply zw_cge_le_total; [exact Hnn2|exact Hj]. }
  split; [apply H1; lia|].
  split; [exact Hle|].
  split; [exact H1|exact H2].
Qed.

Lemma zw_cost_bridge :
  wsum (fun s => ind (live_b tE maxc1 s) * t_freq tE s * t_len t3 s)
    0 (Z.to_nat elems)
  - wsum (fun s => ind (live_b tE maxc1 s) * t_freq tE s * t_len t2 s)
    0 (Z.to_nat elems)
  <= layer zw_Sf blc2 - layer zw_Sf blc1.
Proof.
  destruct zw_pass2_pack as (Hh3 & Hor3 & Hrg3).
  destruct zw_NL_facts as (_ & _ & Hc1NL & Hc2NL).
  (* range facts for both length profiles *)
  assert (HL3rng : forall p, zw_lo <= p < zw_lo + Z.of_nat zw_n ->
            zw_leafb p = true -> 0 <= zw_L3 p <= 15).
  { intros p Hp Hl. unfold zw_L3.
    rewrite zw_hi in Hp.
    unfold zw_leafb in Hl. apply Z.leb_le in Hl.
    pose proof (Hrg3 p ltac:(unfold zw_lo in Hp; lia) Hl). lia. }
  assert (HL2rng : forall p, zw_lo <= p < zw_lo + Z.of_nat zw_n ->
            zw_leafb p = true -> 0 <= zw_L2 p <= 15).
  { intros p Hp Hl. unfold zw_L2.
    rewrite zw_hi in Hp.
    pose proof (Hp1rng p ltac:(unfold zw_lo in Hp; lia)). lia. }
  assert (HL3mono : forall p q, zw_lo <= p -> p <= q ->
            q < zw_lo + Z.of_nat zw_n ->
            zw_leafb p = true -> zw_leafb q = true -> zw_L3 p <= zw_L3 q).
  { intros p q Hp Hpq Hq Hlp Hlq. unfold zw_L3.
    rewrite zw_hi in Hq.
    unfold zw_leafb in Hlp, Hlq.
    apply Z.leb_le in Hlp. apply Z.leb_le in Hlq.
    apply Hor3; try lia; assumption. }
  (* to window form *)
  assert (E3 : wsum (fun s => ind (live_b tE maxc1 s) * t_freq tE s
                              * t_len t3 s) 0 (Z.to_nat elems)
               = wsum (fun p => ind (zw_leafb p) * zw_F p * zw_L3 p)
                   zw_lo zw_n).
  { rewrite (wsum_ext
               (fun s => ind (live_b tE maxc1 s) * t_freq tE s
                         * t_len t3 s)
               (fun s => ind (live_b tE maxc1 s)
                         * (t_freq tE s * t_len t3 s))
               0 (Z.to_nat elems)) by (intros; ring).
    rewrite (zw_mask (fun s => t_freq tE s * t_len t3 s)).
    apply wsum_ext. intros p _. unfold zw_F, zw_L3. ring. }
  assert (E2 : wsum (fun s => ind (live_b tE maxc1 s) * t_freq tE s
                              * t_len t2 s) 0 (Z.to_nat elems)
               = wsum (fun p => ind (zw_leafb p) * zw_F p * zw_L2 p)
                   zw_lo zw_n).
  { rewrite (wsum_ext
               (fun s => ind (live_b tE maxc1 s) * t_freq tE s
                         * t_len t2 s)
               (fun s => ind (live_b tE maxc1 s)
                         * (t_freq tE s * t_len t2 s))
               0 (Z.to_nat elems)) by (intros; ring).
    rewrite (zw_mask (fun s => t_freq tE s * t_len t2 s)).
    apply wsum_ext. intros p _. unfold zw_F, zw_L2. ring. }
  rewrite E3, E2.
  rewrite (za_fubini zw_lo zw_n zw_leafb zw_F zw_L3 HL3rng).
  rewrite (za_fubini zw_lo zw_n zw_leafb zw_F zw_L2 HL2rng).
  (* per-level histograms in the window vocabulary *)
  assert (Hh3' : forall b, 1 <= b <= 15 ->
            blc2 b = wsum (fun p => ind (zw_leafb p && (Z.eqb (zw_L3 p) b)))
                       zw_lo zw_n).
  { intros b Hb. symmetry. exact (Hh3 b Hb). }
  assert (Hh2' : forall b, 1 <= b <= 15 ->
            blc1 b = wsum (fun p => ind (zw_leafb p && (Z.eqb (zw_L2 p) b)))
                       zw_lo zw_n).
  { intros b Hb. exact (Hblc b ltac:(lia)). }
  assert (HL3rng' : forall p, zw_lo <= p < HEAP_SIZE ->
            zw_leafb p = true -> 1 <= zw_L3 p <= 15).
  { intros p Hp Hl. unfold zw_L3.
    unfold zw_leafb in Hl. apply Z.leb_le in Hl.
    pose proof (Hrg3 p ltac:(unfold zw_lo in Hp; lia) Hl). lia. }
  assert (HL2rng' : forall p, zw_lo <= p < HEAP_SIZE ->
            zw_leafb p = true -> 1 <= zw_L2 p <= 15).
  { intros p Hp Hl. unfold zw_L2.
    pose proof (Hp1rng p ltac:(unfold zw_lo in Hp; lia)). lia. }
  (* level sums, both directions *)
  assert (H3eq : wsum (fun j => wsum (fun p => ind (zw_leafb p
                                                    && (j <=? zw_L3 p))
                                               * zw_F p) zw_lo zw_n) 1 15
                 = wsum (fun j => zw_Sf (cge blc2 j)) 1 15).
  { apply wsum_ext. intros j Hj.
    cbn [Z.of_nat] in Hj.
    rewrite (za_T3_eq zw_lo zw_n zw_leafb zw_F zw_L3 HL3mono j).
    rewrite (zw_count_cge zw_L3 blc2 HL3rng' Hh3' j ltac:(lia)).
    unfold zw_Sf.
    rewrite (za_Sx_in zw_lo zw_n zw_leafb zw_F (cge blc2 j)
               (Hc2NL j ltac:(lia))).
    reflexivity. }
  assert (H2ge : wsum (fun j => zw_Sf (cge blc1 j)) 1 15
                 <= wsum (fun j => wsum (fun p => ind (zw_leafb p
                                                       && (j <=? zw_L2 p))
                                                  * zw_F p) zw_lo zw_n)
                      1 15).
  { apply wsum_le. intros j Hj.
    cbn [Z.of_nat] in Hj.
    unfold zw_Sf.
    rewrite (za_Sx_in zw_lo zw_n zw_leafb zw_F (cge blc1 j)
               (Hc1NL j ltac:(lia))).
    rewrite <- (zw_count_cge zw_L2 blc1 HL2rng' Hh2' j ltac:(lia)).
    apply (za_T2_ge zw_lo zw_n zw_leafb zw_F zw_Fnn zw_Fmono zw_L2 j). }
  unfold layer.
  lia.
Qed.

(** ** the walk, instantiated at the entry histogram *)

Lemma zw_walk_pack :
  exists (peels : list Z) (m : nat) (ltr TR : Z) (blcT : zarr),
    (forall lv, In lv peels -> 1 <= lv <= 14)
    /\ zd_sumC peels + Z.of_nat m = v
    /\ layer zw_Sf blc2
       <= layer zw_Sf blc1 + zd_sumP zw_CAPF peels + TR
    /\ 0 <= TR
    /\ ((m = O /\ TR = 0)
        \/ (1 <= ltr <= 14
            /\ 1 <= Z.of_nat m <= 2 ^ (15 - ltr) - 1
            /\ TR <= (15 - ltr) * zw_CAPF ltr
            /\ (Z.of_nat m <= 2 ^ (14 - ltr) -> TR <= zw_CAPF ltr)
            /\ blcT 15 = blc1 15 + Z.of_nat (length peels)
            /\ zksum 15 blcT = 2 ^ 15 + Z.of_nat m
            /\ (forall j, 1 <= j < ltr -> blcT j = blc1 j)
            /\ (forall j, ltr < j <= 14 -> blcT j = 0)
            /\ (forall b, b < 1 \/ 15 < b -> blcT b = 0)
            /\ 1 <= blcT ltr <= blc1 ltr
            /\ wsum blcT 1 15 = wsum blc1 1 15)).
Proof.
  destruct zw_adjust_pack as (Hnn2 & _ & _ & Eit).
  assert (Hpnn : forall r, 0 <= phi zw_Sf r).
  { intro r. unfold phi, zw_Sf.
    exact (za_phix_nn zw_lo zw_n zw_leafb zw_F zw_Fnn r). }
  assert (Hpmono : forall a b, a <= b -> phi zw_Sf a <= phi zw_Sf b).
  { intros a b Hab. unfold phi, zw_Sf.
    exact (za_phix_mono zw_lo zw_n zw_leafb zw_F zw_Fnn zw_Fmono
             a b Hab). }
  assert (Hcap : forall lv r, 1 <= lv <= 14 -> 1 <= r <= cge blc1 lv ->
            phi zw_Sf r <= zw_CAPF lv).
  { intros lv r Hlv Hr.
    destruct zw_NL_facts as (_ & _ & Hc1NL & _).
    assert (HrNL : r <= za_NL zw_lo zw_n zw_leafb)
      by (pose proof (Hc1NL lv ltac:(lia)); lia).
    assert (Ephi : phi zw_Sf r = za_phi zw_lo zw_n zw_leafb zw_F r).
    { unfold phi, zw_Sf, za_phi.
      rewrite (za_Sx_in zw_lo zw_n zw_leafb zw_F r) by lia.
      rewrite (za_Sx_in zw_lo zw_n zw_leafb zw_F (r - 1)) by lia.
      reflexivity. }
    rewrite Ephi.
    assert (Hcnt : cge blc1 lv
                   = wsum (fun p => ind (zw_leafb p && (lv <=? zw_L2 p)))
                       zw_lo zw_n).
    { symmetry. apply (zw_count_cge zw_L2 blc1); [| |lia].
      - intros p Hp Hl. unfold zw_L2.
        pose proof (Hp1rng p ltac:(unfold zw_lo in Hp; lia)). lia.
      - intros b Hb. exact (Hblc b ltac:(lia)). }
    apply (za_cap zw_lo zw_n zw_leafb zw_F zw_Fmono zw_L2 zw_CAPF lv r);
      [|lia|rewrite <- Hcnt; lia].
    intros p Hp Hl HlvL.
    unfold zw_F, zw_CAPF.
    rewrite zw_hi in Hp.
    unfold zw_leafb in Hl. apply Z.leb_le in Hl.
    pose proof (HW2 p ltac:(unfold zw_lo in Hp; lia) Hl) as HF.
    assert (Hmono : fibZ (Z.to_nat lv + 1)
                    <= fibZ (Z.to_nat (zw_L2 p) + 1))
      by (apply zha_fib_mono; unfold zw_L2 in *; lia).
    assert (Hpos : 1 <= fibZ (Z.to_nat lv + 1))
      by (apply zha_fib_pos; lia).
    assert (HFp : 0 <= t_freq tE (hp3 p)).
    { destruct (zc_class elems maxc1 tE tL hp3 hmaxf ndf Hpk p
                  ltac:(unfold zw_lo in Hp; lia)) as [Hr'|Hr']; [|lia].
      apply Hfnn; lia. }
    apply Z.div_le_lower_bound; [lia|].
    unfold zw_L2 in Hmono, HlvL. nia. }
  assert (Hcapnn : forall lv, 1 <= lv <= 14 -> 0 <= zw_CAPF lv).
  { intros lv Hlv. unfold zw_CAPF.
    apply Z.div_pos; [lia|].
    pose proof (zha_fib_pos (Z.to_nat lv + 1) ltac:(lia)). lia. }
  assert (HvE : v <= elems).
  { pose proof (zc_blc_ub elems maxc1 tE tL t2 hp3 hmaxf ndf blc1
                  Hpk Hel Hmc Hp1rng Hblc 15 ltac:(lia)). lia. }
  assert (Hbnd' : forall b, 0 <= blc1 b <= 32764 - Z.of_nat (Z.to_nat v)).
  { intro b. rewrite Z2Nat.id by lia.
    unfold L_CODES in *.
    destruct (Z_lt_le_dec b 1) as [Hb|Hb];
      [rewrite (Hz1 b ltac:(lia)); lia|].
    destruct (Z_lt_le_dec 15 b) as [Hb2|Hb2];
      [rewrite (Hz1 b ltac:(lia)); lia|].
    pose proof (zc_blc_ub elems maxc1 tE tL t2 hp3 hmaxf ndf blc1
                  Hpk Hel Hmc Hp1rng Hblc b ltac:(lia)).
    pose proof (Hbnd b).
    lia. }
  assert (Hstock' : Z.of_nat (Z.to_nat v) <= blc1 15)
    by (rewrite Z2Nat.id by lia; exact HvK).
  assert (Hzk' : zksum 15 blc1 = 2 ^ 15 + Z.of_nat (Z.to_nat v))
    by (rewrite Z2Nat.id by lia; exact Hzk).
  assert (HL' : (0 < Z.to_nat v)%nat -> gba_bits 15 blc1 <= 14).
  { intros _. unfold gba_bits.
    pose proof (zct_findbits_le (Z.to_nat MAX_BITS + 1) blc1 (15 - 1)).
    lia. }
  assert (Hinv' : forall j, 1 <= j -> (0 < Z.to_nat v)%nat ->
            j <= gba_bits 15 blc1 ->
            blc1 15 + wsum blc1 j (Z.to_nat (15 - j)) <= cge blc1 j).
  { intros j Hj1 Hv0 Hjle.
    pose proof (HL' Hv0) as H14.
    unfold cge.
    replace (Z.to_nat (16 - j)) with (S (Z.to_nat (15 - j))) by lia.
    rewrite wsum_split_last.
    replace (j + Z.of_nat (Z.to_nat (15 - j))) with 15 by lia.
    lia. }
  destruct (zd_walk zw_Sf Hpnn Hpmono (cge blc1) zw_CAPF Hcap Hcapnn
              (Z.to_nat v) (Z.to_nat v) 14 blc1
              ltac:(lia) Hz1 Hbnd' Hstock' Hzk' HL' Hinv')
    as (peels & m & ltr & TR & blcT
        & Hprng & HsC & Hlay & Htnn & Hpkg).
  exists peels, m, ltr, TR, blcT.
  rewrite Z2Nat.id in HsC by lia.
  rewrite <- Eit in Hlay.
  split; [intros lv Hin; exact (proj1 (Hprng lv Hin))|].
  split; [exact HsC|].
  split; [exact Hlay|].
  split; [exact Htnn|].
  destruct Hpkg as [Hl|Hr]; [left; exact Hl|right].
  destruct Hr as (H1 & HL14 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9
                  & H10 & H11).
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7
          (conj H8 (conj H9 (conj H10 H11)))))))))).
Qed.

Lemma zw_sum_ratio : forall peels,
  (forall lv, In lv peels -> 1 <= lv <= 14) ->
  15 * zd_sumP zw_CAPF peels <= 452 * zd_sumC peels
  /\ 0 <= zd_sumC peels.
Proof.
  induction peels as [|lv ps IH]; intro Hrng.
  - rewrite (zd_sumP_nil zw_CAPF), zd_sumC_nil. lia.
  - rewrite (zd_sumP_cons zw_CAPF lv ps), (zd_sumC_cons lv ps).
    assert (Hlv : 1 <= lv <= 14) by (apply Hrng; left; reflexivity).
    destruct (IH ltac:(intros lv' Hin'; apply Hrng; right; exact Hin'))
      as (IH1 & IH2).
    assert (Hhead : 15 * ((15 - lv) * zw_CAPF lv)
                    <= 452 * (2 ^ (15 - lv) - 1)
                    /\ 0 <= 2 ^ (15 - lv) - 1).
    { unfold zw_CAPF.
      assert (Hc : lv = 1 \/ lv = 2 \/ lv = 3 \/ lv = 4 \/ lv = 5
                   \/ lv = 6 \/ lv = 7 \/ lv = 8 \/ lv = 9 \/ lv = 10
                   \/ lv = 11 \/ lv = 12 \/ lv = 13 \/ lv = 14) by lia.
      destruct Hc as
        [-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> |[-> | ->]]]]]]]]]]]]];
        split; reflexivity || (vm_compute; intro Hd; discriminate Hd). }
    lia.
Qed.

(** ** the certificate *)

Lemma zw_core :
  exists (SP SC TRv mz ltr : Z),
    wsum (fun s => ind (live_b tE maxc1 s) * t_freq tE s * t_len t3 s)
      0 (Z.to_nat elems)
    <= wsum (fun s => ind (live_b tE maxc1 s) * t_freq tE s * t_len t2 s)
         0 (Z.to_nat elems) + SP + TRv
    /\ 0 <= TRv /\ 0 <= SC /\ 15 * SP <= 452 * SC
    /\ SC + mz = v /\ 0 <= mz /\ v <= elems
    /\ (mz = 0 /\ TRv = 0
        \/ (7 <= ltr <= 14
            /\ 1 <= mz <= 2 ^ (15 - ltr) - 1
            /\ v <= elems - 1
            /\ TRv <= (15 - ltr) * zw_CAPF ltr
            /\ (mz <= 2 ^ (14 - ltr) -> TRv <= zw_CAPF ltr))).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZHOAsm3 ()) [] "#2`mp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3p'4g0000g001VS10g0020S11g002PS12O1Q11Q!s-%!sC$nS13Q13Q10Q12!s%$!s/,g003MS14Q14g004fS15Q12g005AS16Q12f0f5O3Q15g005XS17g0064S18g006RS19O1f1O2S1:Q17f1Q!s?$77S1;g007\S1<Q1<Q19O1O1S1=O1S1>O1S1?O2S1@O2S1ApB1000i202lvpB1120!t=%8AS1B!t\%8[S1Cg0098S1Df4O1g00:NS1Ef3O1O2p,1v!ts$Q!tn$:nS1Fg00<?S1Gp,4blc2O2S1HQ1C!s%$FQ!s>'!u1$Ig00=^S1Jg00?4S1Kf4O2O2f1O2O2!s|+@US1L!ub%Mg00A3S1N!sC$BQ13f3g00AMS1OO3!s8$2f1Q1LO3S1PO2S1Q!sP$5Q17Q18!v,$f!ta$RQ17f2Q!v,%SO2S1T!sP4Q!u]'!s:$!s2$g00AlS1Ug00BIS1V!sQ$;!w,+WQ1U!s9$<Q!w9%XO1S1Y!tA%ZO2S1[!t''O2S1\O!s?$]!tE%f1g00BfS1^Q1ZQ1Kf2O!v#$S1_!tf'!tR$Q1VQ!t8&?!t$%`O2S1a!tv$f2Q1K!u+%S1b!xP%S1c!vN'2f0Q1YO1S1dQ1C!wQ&!s8&eQ1Eg00CCS1fQ12!wR$1O2!xN&!y#&CcS1gQ1Yf0O2S1h!xD$!t]%YO2S1i!vR+!s]&2!wC2!s]$jg00EDS1kf0f3!xZ%!tj$2f1O1!tc&f1O1O3S1l!zd'11j!zc$1!s~-kf3f0!un%0!x:&m!st1!xz&n!sl%!sg1NQ1kf0!wW,Q1k!uP&O2S1oQ!s\'i22!vi$122S1p!yg50!wp%!tT$f2!u8,!x-&!vZ+E`S1q!t?,g00G:S1rQ!s%NO!y~%sO1S1tO1S1uO1S1vO1S1wO1S1xO1S1yO1S1zO1S1{O1S1|O1S1}O1S1~O1S20O1S21O3Q1q!xn+!{V&21O3S22O3S2!w]$!v#$24O2S25!s6'!s$/i234blcTpB0123O2i242TR!s4$4O2i253ltr!s5$5O2i261m!s3$6O2S26i275peels!s:$7S27O!#5x$!#6B%27!#677!s/=!wZ%q!s2$^Q1^g00GYg00I2p,2tEp,5maxc1f0O!~#%JR!s>$!x^&28g00KnS29p,2t!ym$O2i281!tn%8Q1Lg00MIS2:p,5elems!z_$2;!#53&!tH'28Q!sk%2!sk%!sf+Q!sa3<f4O2f!vi$!u5'L!~0$2=!s6,3O2S2>!s6'^Q1Yf4O!uY%!#4&$;Q1<!s/'>O1S2?O1!s$'S2@!sg%A!t1&B!ts$Cf3f!#7e0M!t/%p,1v!tr+2S2BQ!#6j%P!|c'!|_%2C!sv&!{o+=O1S2D!~>$2EQ1mO2S2F!sI'!#:B&U!#4j,!#3I$2GO2S2H!#5l,2I!wV%J!t`,Q1U!tc'!sO/KO2S2L!sM%f!wA%GQ1Kf0!sE%M!}I%!#6-0!tB$NO2S2OO2S2PQ17f3Q1Kf1O1O2!~N%!{K1S2QO2S2R!s6'!{6,92mz!s4$9O2i2:3TRv!s5$:O2i2;2SC!s4$;O2i2<2SP!s4$<S2SO2S2Tf!{P-6!{+$!#>j;Q14!s%$!#4d$!#>[%6O3Q!#=Y&!#=S'!xN+Q1Df5!#:`,!#=?-Q!#<~+IQ1JQ1Kf!~<$!#<e,M!xe$!#<&$!#;^$!#:B$!#:#$!#9D+Q1d!sn$eQ1EQ!#9+$5!#9+'!#3:8!#32&!#3+&!vm'!~x%Q!v7%!u~N8!u~D7!u~M7!u~m7!u~Z!upM9!upD8!up%4!upF8!up8!#BC&4Q!#B>$P!sD&!#Ab84O!#Ab+4O1Q!#@n$!vO-!s@,aO2Q!#@,&!vd?8!#?j3Q!#?[%i!t@+O3Q24!w%7!w';!y{&!w$E;!w$D:!up%6!w$F:!w$@6!w$H6!w$-6!w$<6!w$O:!w$A6!w$R!vrD<!vrD;!ub%7!vrF;!vr@7!vr2!vl/!#;\$U!#8M%?O2S2V!sM6!tW+!vy&7O!#:d3!so$WO2S2X!#:;+!t`+7f1Q1^Q2W!#He'!s?'!su+!#:<,!#BT%!#I>'!}p%!x2D;!x2A7O!#H^2jQ1kf0!#N+$Q!#H1&!#H+54!#H+$mO2Q!#Gi5!#G17!#MG&!s1%!#G1&!up'!#E-+O!yeF!}_0!yb6>!ybD=!x1%9!ybF=O!yb?9!yb?5O2S2YQ17f5!yb$O2S2Z!sM4!tW+!xk&9!yb5!so$[O2!y_>[!#=F$!y_29!y_2!#9i%!y_+6!y_I=!y_A9!y_;6O!y_B6!y_U5!y_,5!y_,5!y_R!yQ;?!yQD>!wx%:!yQF>O2!#I>-2=!yQ0:!yQ%!#GY49O1f6O2S2\Q17f6!#45%]O2S2^!sP4!tZ+!x`&:!yT5!sr$_!yT:!#GF$_!x{+!yT/:!yT26!s`'!#GB%7!yTI>!yTA:!yT;7O!yTB7!yTU6!yT,6!yT,6!yTP!#4,%!yQ3A!yQD@!wu%<!yQF@O2O2!#7/&!sJ%Lf4O2S2`!y[0<Q!#]x,4Q1LO3!ye78!uk%8!#45%!sG4!te+!xh&<!y\58O2S2aO2S2b!y_84!y_$a!#Dc$!y_2<!y_28!s`'7f5Q1K!#7-%!y_D@!y_A<!y_;9O!y_B9!y_U8!y_,8!y_,8!y_J!tL'!yQ&B!yQDA!wj%=!yQFAO2O!#N-$!yQ-5O2!yN0=!yN/5!#Tk%c!yQ79!u]%9!#45%d!yT:=!yT-=!yT59O2S2eO2S2f!yT85!yT$e!x{+!yT/=!yT29!s`'7f6!#Gh$!yT5f!#cD$!yX3A!yX6gQ1Yf!u3$!y_'=!y_;:!tF%!t/$3!#bs3!yu<:!yu-!sb,!w;&g!s]7oQ!s>0!w]61!#>r'!s1%!tX'!v\+!uS%qf!#`U0Q22O!zZ@!#B:+!zZ&D!zZDD!xp%@!zZFDO2O!#N|$!zZ-8O2S2h!z]0@!z]/8!#5,;<!uw%<!#5,>@!zW-@!zW5<O2S2iO!#;c88!zT$iQ1K!#3c%!zT-@!zT2<!s`'!|:$K!}a&!zT24!zT8D!zT;4!zT/@!zT;=O!zT,6!zTM=!zT36!zT-j!zT:j!zTA4!#9<'!s1%!tX'<!zT34!zTR1!z11E!xJ%A!z1FEO2O2!#8Q&!z1'9O!#5e0A!z-/9!uz&k!yh6f=!uT%=!#5e%lO!z49A!z4-A!z45=O2S2!w@$!z469!z4$m!y[+!u/,!sr&!z4-!so$n!sJ%7f:!#EL$!z765!z78E!z7;5O!z7-A!z7;>O!z7,7!z7M>!z737!z7-o!z7:o!z7A5!#9w'!s1%!tX'=!z735!z7O!#5c%!z7-G!xM%C!z7FHO2O2!~u%!sJ'L!#3u$p!z:0D!z:/<!#5B;@!uT%@!#5B>D!z4-D!z45@O2S2q!z4:<!z4$q!#ES$!z42D!z42@!s`'!{o$K!}>&!z128!z18H!z1;8!z1/D!z1;AO!z1,:!z1MA!z13:!z1-r!z1:r!z1A8!#9Q'!s1%!tX'@!z138!z1P1!ye:IO2O2!#8:&!ye'=O!#4v0E!yb/=!yb<AO2S2sQ17fA!ye?E!ye-E!ye5!sl$t!ye:=!ye$t!y4+!ye/E!ye2A!s`'7f>Q1KfB!ye79!ye8I!ye;9!ye/E!ye;BO!ye,;!yeMB!ye3;!ye-u!ye:u!yeA9!#9&'!s1%!tX'A!ye39!yeM!#4n%!ye7KO2O2f!xj,!ye$@!ye2H!ye/@!ye<D!u,%D!yb?H!yb-H!yb5DO2S2v!yb:@!yb$v!#Do$!yb2H!yb2D!s`'!{B$K!xi%!yb3<!yb8L!yb;<!yb/H!yb;EO!yb,>!ybME!yb3>!yb-w!yb:w!ybA<!#8X'!s1%!tX'D!yb3<!ybN!t1&LfA!y<2I!y</A!y<<E!t_%E!y<?I!y<-I!y<5EO2S2x!y<:A!y<$x!xc+!y</I!y<2E!s`'7fBQ1KfF!y<7=!y<8M!y<;=!y</I!y<;FO!y<,?!y<MF!y<3?!y<-y!y<:y!y<A=!#8/'!s1%!tX'E!y<3=!y<K!#3v+LfCO2S2z!y?0L!y?/D!y?<H!tb%H!y??L!y?-L!y?5HO2S2{!y?:D!y?${!#C&$!y?2L!y?2H!s`'!zw$K!xF%!y?3@!y?8P!y?;@!y?/L!y?;IO!y?,B!y?MI!y?3B!y?-|!y?:|!y?A@!#7d'!s1%!tX'H!y?3@!y?Kg00Mi!t1$UQ2;Q2<O2!w7$HQ1I!sF&OQfRf>!wb,^Q1Y!#:Z%R!tD%^Q2@Q1DfR!tU'7Q1L!s70!s`4S!s`1S!s`3!s7$!{+,!s`-U!s`1U!s`3VO1!u,$Q7!$3Y&!$8g&!$8t%2tLp,2t2p,3hp3p,5hmaxfp,3ndf!vo&p,3Hpkp,3Help,3Hmcp,6Hp1rngp,4HblcQ1Yg00RNS2}!|h0S!|h$S2~!xc&K!x_%30O2S31!x@5O!x<%O!#tE&3!|t9S!|t-S!|t5OO2S3!}y$!|t'S3!#i%,fKQ1^Q33Q1KfO!vN%S3!t4+!sx&!|z-O!sH%6!tj%LQ1KfP!s{%7!}$3G!$E2$38!}'3WO2O1S39!}-7GO2S3:!}1,S!}1;PO!}1,I!}1MP!}13I!}1,3;!}19!s>0!}16G!vX%Q17!s1%!tX'O!}13G!}1=S3!#]2%!s5'!#JT02!wR+!tw$>Q!yL%?Q3=O2S3@g00S5S3AQ31Q3=Q3?Q15Q!yG82f0i2=1xpB012=!w%'1S3B!y\%3BQ!y6,!xx$p-0p-0f1f1!u}%i2>1y!se$>!sk%S3C!s`'!y-&K!ye-!u9,!xx,2f0!tN&3!#z6-!sL%!xl'3B!s?$!v73Dg00S]S3EQ2~Q30Q!v'$g00TFS3FQ13!vK$BQ13!|,$!s{%O1!$<Q$g00Tk!vo,!xh$Ef0O1!#;8%3f1f0O3g00UH!s1$2O3!u`1GfS!vR&g00UkS3H!wc,O2Q1OQ1LQ!s;&LO2S3IO<g00VES3J!t|$0Q3Hp-0!x/$Q1B!s1%Q30O3eO3O6Q3J!x/$D!sM'D!sM,=Q3D!sM&f6O4Q!xe$VkS3KfTO1!#5=&EfT!tY$3K!|}&YO2S3L!sG-Q3LO1S3MO2g00WPS3N!#35+RO2S3OO!$L~$LQ1WO2S3P!sa'!sI$SO2S3Q!sI,!#3s,TO2S3RO2!#<m&!~q'7!sr,Sg00X8S3Tg00XTS3U!sd,UO2S3Vf!}u$0!z#$?2Ha!w@$?Q3SQ3T!sp'!tA$3VO2S3W!t:-!sN$!uC+?fT!z>$!u50?!t4%X!u56?f!sw$!vM$Z!u82!tL%!t{,?f!uC$[!t{,!tu=[O2S3\!tu9!t;$]!tq-Y!tg,i!tR1S3^!tU1Y!tK3S3_!tN1!sh+S3`!tF%S3ag00Y8S3bg00YXS3cO1Q11Q3c!{8$ZDS3d!|?$g00ZbS3e!s3'[@S3fg00[dS3g!s;'\OS3hg00\nS3iQ3ig00]NS3jg00]nS3kQ!sQ&Q3hQ!sG$Q!sB$^RS3l!$Rv$_=S3m!|<$!#:=+ng00_`S3oQ!sA&!vD$pO4g00`GS3qO7Q!t&9Q!s}$Q3pQ3oQ3pO4Q3qO7O7g00`g!sW,jO2S3rg00aIS3sf0f2Q3Hg00b;S3tg00b[S3uO2S3vQ1BQ!s9$c;f0f!yd$uO3dg00cg!~B%f1O3S3wO4S3xi2@4__ffpB212@i2A8__varmap!s8$Ai2B5__wit!s5$B!#7A2!xj$7Q1Y!s1$O2f0i2C7__arith!sY$Ci2D6__sat4!s6$Di2E!s6%5!s6$Ei2F!s6%6!s6$Fi2G!s6%7!s6$Gi2H!s6%8!s6$Hi2I!s6%9!s6$Ii2J5cstr0!s5$Ji2K4cstr!s4$Ki2L5Hpkg!sC%LO@!t|$e!$PB+Q!#A$1T!#A$$3y!#<Z%L!#:]%zO2S3{!#<74P!#94$P!#A$'|!#:_5!#56&17!s2&!#A$2PO2S3}O!yi0~!#:$'7fLQ1^Q3}!#@I'O2S40!t4'!sx&!~s-P!sH%!#=w%MQ1KfQO!#K#5H!#@}$42!#@}2XO2O1S43!#@}6HO2S44!#@}+T!#@}:QO!#@}+J!#@}LQ!#@}2J!#@}+45!#@}8!s>0!#@}5H!vU%Q17!s1%!tX'P!#@}2H!#@}=46O!#=l-47O!#@}3T!tw+8Q!yI$49Q47O2S4:Q3AQ3{Q47Q49Q15Q!y?8!#?K+!vw&1S4;!yO%4;Q!y%,!xk%!#@R$4;Q!xX$37O!#@G,!xB,!sz,43!#@G2!x6+4;!s?$!uY3<Q3EQ3yQ3zQ!uH$Q!#@=>3GfT!u{'!#?J'T!#?J-IO<Q3J!sn$z!#>k&zO!#>k'zQ3z!#?:,47Q4<!sM&4<!sM+!s=$!#?:&7O4Q4:Q3KfU!#?5-U!#?50ZO2S4=!#?5-4=O1S4>O2!#:t%3Q!#<d-3RO!#:q&!#=C/!#<E6YfVO2S4?!#<EE4?O2S4@!#<E73X!tO0!#<B+!#<u/!#=n8XO2S4A!tOGAO2!tL3]Q3^Q3_Q3a!wx$2!#;&$dFS4BQ3cg00dfS4Cg00eRS4D!sD%f;S4E!sR$sO2S4FQ!s?$Q!s:&!$fv%2S4G!s9'OO2S4HO3S4IO3S4Jg00fdS4KO2Q3bQ3cO1O3S4L!#=l,gPS4M!t<%gnS4NQ12f!zQ$Of1Q!s@$Q!#>4%f3!s6&!sK%3O2S4Pf3!sE'O4S4QO4O4Q!#>W+hLS4R!#<{8!#=:=g00i0S4S!uH$<!$cL&9!}\%TO1S4UO2S4VQ3oQ!sL&!sF&2S4W!#=o%g00iSS4XQ3iO1Q!tTV!t%'9O2S4Y!t:$V!t&&S4ZQ!t$'!siA!s^%!tb'S4[O8O8Q3rQ3x!#>G$!#>;$!#>2$i2M4__x1!ym$Mi2N4__x!$?Z$Ni2O4__x!#K8$O!yX+Q17f2f!uo$\Q17f1f3!#6|$!wf$!{5/!zE$M!s+$N!s+$Of0!#=7,p,1vf:p,3HvKO!#>o$C!#?,$!#>{$!#>q$!#>g$!#>]$!#>S$!#>J$!#>B$!#>9$i2P1!sC%PQ!$gN$!#74$2Tf7!#5g&3fU!#b%-M!#b%-!sE$V!sE/N!sE$!#}b+3fX!sE/Q!sE$g00j5S4]Q12Q2S!#[;%^O2Q!s9%1!$m:E!$ky'2<!sf&bO2S4^!$I:25Q!$k>0Q4^O2Q2AO2Q!$g54!s-$9!s-&:!s-&;Q1Df^O1!tk@!tb:aO2S4_!tb5!#4-%Dfa!#8X$!tn/_O!#^9,aO!#T&11C!s=&!$lj,2Q!#:=+!uA9fR!u47!u':`O2S4`O2!#N5$S4a!u$+fTO2S4b!u80`!~%%c!u;1`!u;/`!#B|&d!u>3`!u>01!$o&&!$nq4T!#?$%e!vd&F!s+$J!s+$!$mT&TQ2MO2Q!$l~$UQ!$l~>!vN;Q1L!vG-!v>:_O2S4fO2!#cg$S4g!v>,SO2S4h!v>0_!v>%i!v>1f!v>/_!v>'j!v>3_!#Aq$!v?&S4k!t%-LO2S4l!vM1!sa%!#Hm%4m!v[&S!s6&nO2S4o!v^,1!#BF0!sw$p!t,&!$qx$!v~0S!v~%!sF&!#c\%T!w-P!$w#$jOS4qQ13Q1O!s+$!ug3!#Zh$!y+-!zA%!z7%!z$%!ya8!vI-!sJ$!v;14mQ!yU'!xH&D!sW$!vn'!#Kq$4r!sG&!v$+!#K\0!vE&sO!#oU1S4t!vK0TQ1^Q4sQ1KQ1L!xq%u!t:,!#K]+!sv$!sg%v!zv'!sX&!voAi2Q3HsCpB112Q!v|$6!v-0^!#E^%O!vi,g00jmS4wQ!zq%!zg%!zX%!z9%!yv%!vV/!yE%!v3%!uX2SQ!uH$!u,%T!u,;S4xO2S4yO2S4zO2S4{O2S4|O2S4}O2S4~O2!#BM7!s%,!#A8+!#@a&!#@g,4O2S50f2!sA66O2S51f6!#A&+!s2/O4f!sv2!sa-5O2S52!sa;!#A}-!#Ax+Q!#AsXkHS53!tH$YQ4WO3S54Q3oQ!s:&!#B5';!s%'!#B8$55O1S56O1S57O2S58!#B:,<Q!sD%9O1S5:O2S5;O3!#@c%Q!#BB^58Q3og00kkS5<!s7$!s+%;!tv-!#C_$5=O3!s;&5!vj$>!tP5!#BjE!t4/4WQ5=O3S5?Q!st-S5@!#C'>!#B{$!#Bs$!#Bk$i2R4__x4!s4$Ri2S4__x5!s4$Si2T4__x6!s4$TQ!zH517Q1Uf0!$Q6$Uf4!$Tf$S5AQ!$Rs$CQ1Cf6f3!$[S+7f!}E%Cf3f4!$U?&!#Cp@!s+$R!s+$S!s+$Tf0Q1IQ1HfVQ4^Q2<Q2;f@fFO8!#D$4Q4wQ4hQ4~!|b3!#Jo%!|X,!{N$!wr$B!{$_!#`h&LO2S5CQ3oQ4Y!wb+D!x[+5D!wkCS5E!w%'Lf0O2S5FQ1M!vC/S5Gf0fVfBO2!uo:iQ4}!uo05EQ5Gf0Q1DfbO1f;!s`<jQ4|f9!s1$kQ4{!#4@54BQ3cQ4CQ!#OU&lNS5H!s1%m7S5I!s1&XS5J!{m+KQ4GO3Q4HO3Q!#O>0!#5%2Of1!#NZ,5L!wZ`!|@&YQ5CO3g00n6S5M!#LH,5N!w_,N!|LI!{h'!#9W%f0!xa$f!#p~&!s:$!#<n$f2!#]]/!{B&f0p,1v!wO'3O3!wO:lQ4z!wD0!zw3!vC&!v>+!v#A!zP$5C!#4&&!u_:Q4lf!#d:$CS5O!tb32BQ4yf7g00n]Q4oQ4x!tx$mQ4nQ3If1O4O3O4!s$/!vQ$QfZf1fFO7!s>,i2U4HTR!#W1$Ui2V3Hm!s3%V!#tS$n200100001012!s/$!#W^%Pf0O!$#@5Q!#3j$Q!$13>!#[<$17!s2&!#e;2QO2S5PO!$138MQ1^Q5P!#dY'!s?'!sr+!#e5,!#KJ%Q17fN!$+f$!#e25I!$13-3M!#dx6IO!$1#,!$+$$!#du5!$,l%!s{$K!#duLR!#du2K!#du+5Q!s]7oQ!s>0!w&5fI!v:%Q17!s1%!tX'!vP+!uS%qfI!#du<!s$/!t05R!t+%R!xU?V!xU-V!xU/!#xS$!xK6NQ1^Q3O!wr+!xK/V!xK2!#S0%Q!$-E$K!#{k$!xK3J!xK/4>!xK7J!xK/V!xK;S!vV,fL!xKMS!xK3L!xK-R!xK:R!xKAJ!v:%Q17!s1%!tX'R!xK3J!xKG!#Xe%!t00TO!#M^&!xK=Y!xK-!w%$UQ3W!xC8Q!xC$VQ1K!$5L+5!s`/V!#e-&O!yj'K!wO%!x<3M!$;n7]!$;n:M!xH/Y!xH;V!xH-O!xHMV!xH3O!xH-S!xH:S!xHAM!#5p'!s1%!tX'U!xH3M!xHH!w}7Z!w}-Z!w}%4@!w}8RQ1^Q4?!wS+!w}/ZO1Q3Z!tx%SQ1KfW!wu7N!wu8^!wu;N!wu/Z!wu;W!wu-P!wuMW!wu3P!wu-T!wu:T!wuAN!#58'!s1%!tX'V!wu3N!wuE!}=6Q1Ef\!wu-\O!#;p3!|B&!x+6UQ1^!sK&YO2Q1K!{g&!x3-]!#6O1Y!sg'7f!}c$Z!xB7Q!xB8a!xB;Q!xB/]!xB;Z!xB-S!xBMZ!xB3S!xB-U!xB:U!xBAQ!#5/'!s1%!tX'Y!xB3Q!xBF!wQ%V!wQ,!|A$!vx&!wQ/^!wQ2Z!wQ,WQ1Kf[!wQ7R!wQ8b!wQ;R!wQ/^!wQ;[!wQ-T!wQM[!wQ3T!wQ-V!wQ:V!wQAR!#4['!s1%!tX'Z!wQ3R!wQC!$H_&fX!wQ,\!wQ%\!wQ3a!wQ2]!wQ,ZQ1K!vX%!wQ3U!wQ8e!wQ;U!wQ/a!wQ;^!wQ-W!wQM^!wQ3W!wQ-W!wQ:W!wQAU!}r%Q17!s1%!tX']!wQ3U!wQD!w/+b!w/2^!w/,[!#iI$!w/6V!w/8f!w/;V!w//b!w/;_!w/-X!w/M_!w/3X!w/-X!w/:X!w/AV!yv%Q17!s1%!tX'^!w/3V!w/A!$Q9+Efd!w/2`!w/,]Q1K!z?%!w/3Y!w/8i!w/;Y!w//e!w/;b!w/-[!w/Mb!w/3[!w/-Y!w/:Y!w/AY!#u=&7!s1%!tX'a!w/3Y!w/B!vP+Z!vP8j!vP;Z!vP/f!vP;c!vP-\!vPMc!vP3\!vP-Z!vP:Z!vPAZ!|O%Q17!s1%!tX'b!vP3Z!vP?!${X,f\!vP8l!vP;]!vP/i!vP;f!vP-_!vPMf!vP3_!vP-[!vP:[!vPA]!{p%!|w$fe!tX,e!vP3]!vP@!u}2^!u}/j!u};g!u}-`!u}Mg!u}3`!u}-\!u}:\!u}A^!{E%Q17!s1%!tX'f!u}3^!u}=!%&#/!u}$`!u}/l!u};j!u}-c!u}Mj!u}3c!u}-]!u}:]!u}Aa!zr%Q17!s1%!tX'i!u}3a!u}>!uW4k!uW-d!uWMk!uW3d!uW-^!uW:^!uWAb!zL%Q17!s1%!tX'j!uW3b!uW;!%>:+!uW,m!uW-f!uWMn!uW3g!uW-_!uW:_!uWAefm!uW'!s1$!tX'm!uW3e!uW<!tq/o!tq3h!tq-`!tq:`!tqAffn!tq'!s1$!tq'n!tq3f!tq9!wH0kfq!tq3j!tq+!tn9!sL%k!sL7!t|6ifq!t|'!s1$!t|'q!t|3i!t|:!tF2l!tFJjfr!tF'!s1$!tF'r!tF3j!tF7!vB,!tF'n!tFJmfu!tF'!s1$!tF'u!tF3m!tF8!sv4nfv!sv'!s1$!sv'v!sv3n!sv5!#a-6pfx!sv'!s1$!sv'x!sv3q!sv6!#=W&p+01CO2O1Q12!$J='!sA,DO2O1S5a!yi+0Q5aO3S5beQ5bQ3Kp+01AO!$I9+!s6&!$I],p+01FO2S5c!sM-Q5c!sK%!$ag,!$M]$!$aY0p+01@O2S5dO!$a\5!t;%!}b$!x9+!$J'7p+01BO2S5e!$H]E5eO!$H]>!$aM,!v[&S5f!$aS3!v[&S5g!u/6!sD$EO2S5h!u2D?!v^+i!u2Gi!u24!#za'!xE-NO2S5jO1S5kf7!#zr&i2W7__sat1!$[9$Wi2X!s7&!$[:$Xi2Y!s7&!#~x$Yi2Z!s7&!$[<$Zi2[!s7%2!#ue$[i2\!s7&1!s7$\!s+$!$D1%i2]5heq_P!s5$]Q5FeQ5F!#5#&jQ1mO2S5lg00o7f1f~O2g00o^S5mQ1k!s7%Q17f~!%k6%!s=%2!yJ&Q17!s0$f!{r$7Q1Lfx!%mX$f0Q1kf3!yT&Q4qQ12!|K'4!{p%5Fi2^1!&&v$^S5np,4Hbnd!sE%!}<%L!sY-!t<%!si/Up,1KQ1^Q1Wp,1vO2O2S5o!{H%!|t4KO2S5pO1S5q!|w+7Q5qO3S5reS5sQ5r!|z&H!|z2HO1O2S5t!|}0MO2S5uO1S5v!}$-!s7$wO2S5x!}-/!yv+yO2S5z!}76GO2S5{!}7;HO2S5|O2S5}!{11S5~!}@9IO2S60!$hB361!{7660O2S6!{:2S63!}I?JO2S64O2S65!}L6KO2S66!}L;LO2S67O2S68!uD269!}R9MO2S6:!uD5;!uD7:O2S6<!uD3=p-0Q!$025!$0$Ef!s=85Dg010>S6>!sE7f3O6S6?!$5a,!$0+Di2_4__p!$P|$_!t~&15Q5F!$4;$!$07/!s+$_f0!{{-?O1Q5oO2!s6-f:O!$'K-W!#3j$!#3_$!#3T$!#3I$!#3>4!#35$!s+$Pfyf4O1fDf4!|g6!xx$@O1S6AO2S6B!|j&6Q6AO3S6C!|c&G!|c2G!|c$6D!|c0!y0$EO1S6F!|c,!s7%GO2S6H!|c3EO2S6I!#8h-5y!z525{O2S6J!#8Q=5|!#8D?!}&0!#:HA!},$K!t^/64!t^266O2S6L!t^>67!t^@!|D012?!y?'!{B6!$3h`4Yg010bS6!$3]-6N!$?ECf!$9WUn!$9L06OQ!|f:4O6S6P!$?I-!t=96OQ6NO7S6Q!$>z'!$sB%vQ3wO4S6R!}>;!$5c$!}<12!#N:$!}>$5Q1:f!#EU&RQ1k!$Zz$!x@1!}\-N!}b-f>Q1?O!{S%f>f:f=!$Zz/!}WTO2O6i2`3Hjl!u#$`!$3J$7p+01Af3O2g011If4p!#B|$Q5!$P=&!s8&3S6Sg011iS6TQ6!%%M$!sJ+5p+01CO3S6UQ6TQ6!$h7'f{!%wG$!#]O'6p+01DO3S6V!#>&%+01EQ12Q5l!t\&G!v[%7Q1Lp!#>r%!#e<$12`i2a2H!&O[$!%#$$1!#HV0!~I&!sp&!%F-+!s5$F!s'$!#>37OO2S6WO1S6X!#>3';Q6XO3S6YeQ6Y!#4K%L!#4K1L!#H+3QO2S6Z!#H+-6ZO1S6[!#H/0p!#5g&\O2S6]!#>#5KO2S6^!#>#:LO2S6_O2S6`!#;a2a!#>#8MO2S6b!#;a4c!#;a6b!#F82S6d!#4}>NO2S6eO2S6f!#=|5!v|$!#HJ;PO2S6hO2S6!%%Q26j!#=|8!w&$k!uA5l!uA7k!uA5m!#=yr6OQ6?O7S6n!#=\M!#3>$S6o!#=W+1jf1O2S6p!#=Z7S6q!#=]$+01I!u~%!#Pv&!s4&!#36$!sB'fG!#=jb012`!s+$af7f0f6f3O8i2b1e!s;$bf0O1!~N$VO1!~+%Q1LQ5n!|o&5wO2S6r!|]&9Q5wO3S6seS6tQ6s!|`&J!|`2J!#>,$uQ3KQ!}H%!#G]&6XO2S6w!z9&5|O2S6x!#<-,0!#<-2!|i$y!yj3z!#<10^!y]5{!y]7^O2S6|!y`3}!{{6!#F0$~!th-:!th3eO2S70!th271!th1g!th472!th7gO2S73!th274Q!$F:%!xeTf|f7O1fCf7Q6r!wo16uQ6vQ6wQ6xQ6zQ6{Q!ux26~Q71Q72Q74!#?T]g012B!#?mUWQ5M!#>Z+O6!#?gB4[!#@1Y6P!tXD!%4U+?O2S75!#@?&76!#?yENQ76O7S77O8!#?{&!#?lS!}'$1f0O3S78g012fS79!y:%Q17f1!#T9$5f4Q!&Fe'k!$W>$Q!&21$!u-$:!#@;3!#@A:2sfAp+01Of:f=f@O!#W^$!#@<_c3Hn!#3q$cf0O1i2d1nn200112800021112b1112d!s\$8!#@g+i2e1l!sQ3e!s'$!sQ-!#?%'!#?d%Q1Lfvf!$i5,!uS$!%'0$3Q21!#>Y%3Q2!#`L%!#5J%CQ1qfv!#`g+!w:$;fv!s@$!s;&1EQ2!&\t$7!%|V%!#`T+!sg%w!sg0fwQ1Y!sV%=!~e$12^!#@G5GO2O1S7>O2S7?!sw&3Q7>O3S7@eS7AQ7@g013CS7!#N/%Q1Y!tf08g013nQ1~O1S7CO1S7DO2S7EO3!sV9!s1%<!&bC&!$b`$7FO1S7GO1S7!&`G-7IO2S7JO3S7KQ3F!zY/O!%1A0!s9+Q12g014WS7LQ78O!#RB$!%H6&7M!%;M$!v#'YO2S7NQ7EQ7Jg0155S7!$|O-!s%+C!t:0!s19C!sS&!t%$g015[S7P!t_+6>S7QQ1C!%Iu%!&V7&!$aT$dS7!$5_+!s-'!tq&!v&,SQ7DQ7Ig016bS7Tg017GS7U!tu-!%st$!tm87U!sw+!$ou%!s>&CQ7IQ7TQ13Q!sr'g017l!y<$8!ut%f!&o8,S7V!vk'Wg018SQ1~Q7H!t+&7HO2O<O<OBO<!#8F%D!#=71D!sl%X!#Ft/!xV$YO1S7Z!#Fw+!s7%[O2S7\!#=L&e!#g|7CO2S7]!#Fj:!zN$^!#es?6I!#efE6!tt$_O!#TSB5i!#gh7GO2S7`!#FD:HO2S7a!tsAK!tsGKO2S7b!ts3!$^6^3pQ5M!$a=%3n!s/'m!x^'Q3nO3!$kX+!$^T:7K!$^T&!#7yRO!%El$]!#3V+7<O3S7ceQ7cg019;S7d!s@&1!#p9'CQ1qfx!#6S1efx!{e%Q1CQ7efx!#5{%!#5x17=O2Q7<f0!#9|%P!#7G11O3g019W!#7[1!sT,!tQ%qfu!sZ0!tc&u!#7O0u!tR+!#8^::Q1Uf~!}:,O1S7fO3!sL&!#8r/7f!|m%gg01;<S7hQ20Q7fO!#tu%2Q1j!u`&7AQ7@Q!#7|&p+01@!#9f2:Q1U!s?&!~],iO1S7jO1S7kO2S7l!#86&!sh3g01;SS7mQ1LQ7iO2S7nO2S7oO3!#7pG7M!sw$!s|%!w\$p!#ly%7lQ7oQ!#7O^!#6l57SQ7kQ7n!#5a%!sx,E!s%$!sp93!%Az+!#6R,S7pQ7j!sr'2!su,2:!sd0EQ12Q!v>$f0!sb,qg01<0S7rQ7iQ7i!zO'iO2O<S7s!#6Y37XQ7ZQ7\g01<]S7t!#3y$p+01B!w|/uO2S7v!%'_&k!w[$u!#WQ&!tT%!s7$S7wQ7u!#{:'7Q7uQ!%$e$!sO%wQ1L!#~@$S7x!s^&!t=%C!t=/yO2S7zQ1!#WZ&7^O2S7{!#LB,I!#5_15!sY$|!#LB2}!#do0{!#LB4~!#c:0J!#L7180!#7H57aO2S81!t]-K!#My24O2S8!#741S83!#7706!t]484!t]1L!t]35!#H1+!$rc0!%Bf&uO2S86!s:&5!#Rg$K!sC'tO2S87O3S88Q4HO3S89O3S8:!$rn$!sw287!t$'F!sS&;O3S8<!sS$S8=!sV,89!$sW1O3O3!#N-O=?S8>!#Lqq5M!%$G&YQ3nO3S8?!#NY&7!#f{W8?!$qw1!tOF!sS'S8@!tF$!#OWYO!%$0F!#OL+8AO7S8B!%$mK!#=6-4W!#<{'!%$\O_S8C!#Of,NQ15f!#On'Q1U!#D4/8D!#3&,8!%4i&!%pL%A!s\&2!#8],f3O!$wq-!#Ol7S8Ef0!}='Up+01K!tA/FO2S8Gf7!s?$f8fe!#iH/!#?1;i2f!$$D%!$%R$fi2g3z!$%N%gi2h3H!s3&!%^L$!#?\7f~Q7gO3Q7d!#;1+!#h3$!#9?&!#?V2!#<'&A!u9/HO1S8IO3S8J!sU$f0Q!#=9$8IO2S8K!#6Y$!#?r/!#Nl-HO2O1S8!#76'f4Q8LO3S8MeS8NQ8M!#=f&3Q1r!tQ%!#E5%AO2S8OO1S8PO1S8QQ8K!#N_+C!#7o%8OO2S8R!u#/S!#82'Q1?!sM'HO2S8!%Bm$8U!#=f%!%Vp<Q8QQ8S!#<G&!#<J'r!#<J%7Wg01=cS8VQ8PQ8R!#;|C7qQ7rQ8OQ8O!vA&8O!#K<$Q8KQ8UQ7O!t8'!#=_+g01>GS8W!#=g&!#6M$!#;@&1U!#NV$S8X!#NW18Yg01>gS8ZQ20Q1?!w['?O2S8[Q8IQ8T!u$KHQ8!#M>&8!#M>$!#=a+E!#M<1E!wE%\Q3KQ6@O1S8]!#9I&!x9$^Q!#>%$7yO2!#=l0y!#=C+zQ7y!#=a-y!#=a/z!#=a'!#=^/D!xm/_O2S8`!sU$!t=$2NO2S8a!t@02N!#?-1!sK%bQ2N!tK-2N!tK/8b!#?-+8c!yz/f!tF$dO2S8e!tF,!#MN$!u]/`!tC27`O2S8fQ7`!uh/`!tC0f!uh3!#>F$gQ!#@6'6!xs$h!#>W,\!#>W'6!#@'28i!#>L0_!#>L4j!#>L0`!#>L2k!#f~6:O2S8l!tR-e!tR+7!%TI1S8m!tR1h!tR5n!tR1i!tR3o!#8C,!#?~6!#?j2wO2S8pO3S8q!#?O&6!#?F%r!%3`&!#@i8vO2S8s!#@+,GO3!sX&S8t!#@M3p!s/'s!tX386O3S8u!tD$O3S8vO3S8w!tI?xO2S8x!sw'qQ8:O3S8y!t~:!sP+!t@,sO3S8zQ8<!u%+!vF<8xO3S8{!u4,8:!s[68y!tI9!ul+u!vG-!v|$|!sl3!vR+8t!#CA0!s$1!%F/8!%`-/4!s<'Pf4!%8H,8}O4f2!s7/~!%`i34!s}650!sm09!s521!s512!%F7F!#E4P!%7-B6!#E1&75!%F&,;Q4TO1S9!'Qb$94O3S95!#D[HYQ5MQ!sS+S96!#EyY95!#Ey/S9!tGH!sV-8!#E|F!vk~!vk%<Q57O1S99O2S9:O3S9;!#HCM!sS+!vc[;!#I^0!#I1H!#L-Q!$2T86O6S9<!tmB:!#LI+94!#LI$9=!uib=!yN2>!tRH!sV'!#LI]!#aq@nQ3oQ94!xkH94!#Ls09?!%N_J!%E9'!vj%@Q!%E7-O8S9A!#u_+!%NXH!s+$!'V6$_!#;f2!#?n-1!#?n'f0Q1`O3S9B!#?e'1!#?e$S9C!sI,LO3S9D!#M>$!sn/UQ1?f4O2S9E!sx+2Q9EO3S9F!sx+9E!#@_$2CO2S9G!sk'f!%Yc%f5Q1U!&p/+O2S9HO3S9I!sg,H!sg&cO2S9JO2Q2Z!#I}'!s`/f5!#Nl3!#Nx<!%P5-_!#O%1P!t\/KO2f;!s<$f9f7f8f:f<fjO9!#O-,!#g,4fi2i!#O$%!$,f$ii2j!s7&!#Nc$ji2k3z!$Q?%ki2l3H!s3&li2m3z!$Qj%mi2n3H!s3&n!s+$g!s+$!#O_<!#M_3@O2S9LO1O1!#Nx%7jO2!#P#%3Q8Q!sY$!#O}2y!#O}-7uO1S9MO3S9N!sC$p+01Bf0!#Ob,d!#g0'fxp!$YK&qfxQ1C!#Pa1Q8PO3O2S9!#d=$!tG09Nf!'[4+^g01?NS9P!#QZ,8I!s[$!$f0'!#f~19MO1S9!%Gp&!#k%%E!u9$yO1S9RO1S9S!si'!$?F$!#UH-!%_\%!tM%S9Tf0Q7yg01@oS9UQ7yQ!$R&$2}!sf9!t:&8_O1S9VO1S9WO2S9XO2S9YO!tC:Q8!${j%S9ZQ3EQ1RQ9Y!t'8!#ur,q!t3&[O1S9\O2S9]O2Q3J!s^$R!&$m%1R!}N$!s1%Q1RO3eO3S9^!#iD,k!#O^/k!s=&7L!$WG$0O2!#z,19_f2f!#y$%f!u&$`Q9XQ9]!#iTu9WQ9\!#iTN7pQ9VQ9[!#R<J_Q8_!#R<&_!#T>$S9aOBO<O6f1O4Q9Z!#RJ%I!#RJ1I!~z%bQ3KQ5jO1S9c!sF&5kO2S9dQ!#iM-G!#3V-eO2S9f!#6H/9e!#P$1!sK%gQ9e!#P$,9e!#P$-9g!#QE+9h!#Rm/!$#u-9iO2S9j!uY$hQ8iQ8jQ!#O%18lQ8mQ8nQ!#Mm'!$={T!$=\,!#BYB3oQ!#dC+!$>-H9k!tg&6!%mi+!'1`+O2S9l!#P0/!$>;&9m!$>;'P!$J9'Pfj!$=z/!#wv@f!#6q:i2o3Hi!#xm$o!#6|$O2O6!wr$:!|L$!}q/7y!~A%f6!|K'Q6G!#;{'8Q6GO3S9neS9oQ9n!z3-9bQ9cQ9d!#}>&{O2S9p!$TA,|!#UC+!#li29q!#So0\!#So39r!#So0y!#So19s!#UC66O2S9t!#UC,7!tR,<!tR3u!tR1!$i73S9v!tR0!$=z/!sF$w!#n=,!%o02!#O8&!s63!%nR1O!#Ox-!s2/O4O4S9x!$FB\!#LXB6!$#l-!%nQ059O1S9yO2S9z!#D4%{!#i}+7!$<Vy9z!#F01|!t9-8B!#kEP!#E=,!#=$79l!#:x&}Q15f3Q1SO2S9~Q1T!#B{?!$T~$!sm'p!$MD%:0!s0$f<f:fh!$U1bi2p2Hi!s4$p!uC$pi2q1i!s1$qO4!zL&8JO2Q9Pfy!#@U%!#z?-:1!#BD/BO2O1S:!v++7!sY&!#y[-:!'|W%!vE&:3!#>o%5fO1O1!#@D55gO1O1!sy3E!sy/4f2O2S:5!#>m':4!#@U0f0Q5gQ9U!s+$oQ9n!#@M%!sY0!t>'hO1S:6O1S:7O2S:8O2S:9!#9y$!sV1!#9g$!$r_$!xQ$::Q3EQ:5Q:9!t%3!#@F/!t1%;O1S:<O2S:=O2Q7LQ:5O1!#?~=!#?^%9`Q:8Q:=!#?Tb:4Q:!$eG&:4O2Q:7Q:<!#?RQ:6Q:;!#?RI5hQ5h!t?&!vS$!$9$%!#?O%::!$JQ6!#go%a!#N717!$zm'Q8gQ7a!#gd-a!#gd/g!#gd2!#~s$2Q6]Q6aQ6cQ!$WJ16fQ6jQ6lQ!$UGu?Q8AO7S:>!#>iN!#ZD+YO3S:!#>wQ:@!$V#'f1!$w5$:A!~9'd!#>r7:B!#4&3QO2S:!}/$Qfk!#>zf!s+$!#>s2!~;'!#o3-:D!$`g$!#?4%:DQ5g!#?/%7f2Q!$Uk2!$PzN!zm&!#fI26Q8;O3S:E!%vm:!#;s[!#X\E!#;N&:F!$i$/!#<SL:F!yG,9zO3!#<=d!#[qFz!tv'!#<:Y!wQ&!xs'!#FX/:G!#9$0G!zv$!~0$1T!#<5=f0p+01Of<f:fi!#Uu%!#;r[!s-$!#;l%!#;g11qfyQ:1Q:!$<\$!$~%25tQ5vQ5xQ5zQ5~Q61Q!${A165Q69Q6;Q6=!&p+$Q!#7w-!z\6<!%~HG!#mG890!&3Bn!#4P&!#d5&!yxC!&'T,!zBt!$sJ+:HQ9<!#Dl\!#gI87O6S:I!}>B!#FV&!#nJ%:J!#E?/!#dFJ!uF%!&&_+?!$28/!#d@\i2r4__p!#AJ$r!z&62=!&Fz&Uf6O2Q15f8Q2]O!#]91f4Q1Cf5f6O2S:KO!$tH4!#bQI!s+$r!#9b3!&Cf$p+0!#Vf$M!$h}/MO!$h}%MQ1q!#D7%C!s6&!#38&Q2:Q6:O1O3!sk/!sV,!u?&!$1b'!sa-S:LO1O3f:f;fCfgO:!#3<^i2s2H!#R}$s!s+$P!vf1Q8JQ9OO2O2eQ1q!#aj%Q8QO3g01AMS:M!s:+PO3O6Q8K!$Kb,7l!s3/;g01BcS:N!$J`,7fQ20Q7?!$Ih$g01D=S:OQ7jQ20!xB%7nQ1?O2!$2%+:OQ1EQ17g01DWS:P!$FQ&s!$/n%8[!$E]7Q7vQ7xQ!$D&$7{Q7}Q7~Q!$Bc181Q83Q84Q8!&~D%!#R37!#<KD!$?Xq!#xR${!}Z,!~vQ5O6S:QQ!#wh$S:R!#3|Y9<Q9|O7S:S!#<++AO8S:T!$fGO!~8$i2t4__p!$R;$t!w23!$=y00Q9l!#Gc%f3Q!#oI$S:UQ15f5Q1SO2Q1S!#Q^@!}|%!s+$t!~&4KO2S:VQ17Q8F!#pd$:WQ8G!sA$f7f8feO!#lF$!#D{_!#lj&O5O6!|q/7;O2g01E9!#??$g01F^S:X!#3U%!~T,g01Gmg01I?g01J^g01L<O3S:YO2S:!+&^$7Q:Y!+Ef,:[!s<$!#UK'7f0Q!&vf$S:\!sT$X!%RU+2Q:Y!#H7/1S:]!||$!sQ02!sQ:^O2S:_O2S:`!#Q<%ZQ:`Q17Q22!ta/af0!sA'5Q:[Q:_Q!s:%!s1$15Q:]Q:^!s:&]Q:^g01M^!#M>%:Y!%J3$!$?d4VO2S:bO1S:c!#Ml&fBQ:cO3S:deS:eQ:d!~q&S!#gI1S!#6Q$f!$a'/XO2S:gO1S:h!sS+Q!s7%iO2S:j!%%#2QO2S:kO2S:l!$a;5RO2S:mO!$a;9SO2S:nO2S:o!#_|1:p!#_|/!sX+TO2S:q!#`13:r!$_\5:qO2S:s!#`<1:t!%%&>UO2S:uO2S:v!$ad5!w3$wO!$ad9WO2S:x!#<_2S:y!uA4?!w0+z!uA5!$zH6:zO2S:!$zH2:}!#EeB8Q8;!#EeM92!$3@'8}!$2n-!#E`c!&Q]-56O1S:~O1S;0O2S;1!$x0/!#7HC!t5?;1!#EB/!srC!#7u,!&l9$!$$\k!}>$3f0O3Q17f4!$w>&6Q7:O2Q17!$w;$!#BqR!#7g3XO2Q:!|#$X!+RX'22f:f@fr!&Oc/!#ATUu2HT!s2$ui2v3_H!#ve$vi2w3_H!zl%w!&Ej10!&Ej2i2x3HNL!s3$x!sS+1!sS;y2_H!s2$y!sR=i2z1a!tf$zQ:a!$_q&[!#5S'5Q7[O3S;2eQ;2!#5P%F!#5P1FO!%7H%5p!s@+5qO!#ASJ!xY1!s%1!$@C:!$Ao4!$?2/!$@;04F!&Oy%S;!$>q-!}}A!s+;NQ12f9O2f9!$=v,;4f9Q51O4f9!#Q;19!sX&7O2S;5O4S;6!#nP0!#Qs9!sn;8O2S;7O4O4!&yg+!s+$50!t`/!sf+5!tw0!#4%f!%+p$!$?7,7FO1S;8O1O2S;9!#3~f!#55+>!s|%:!#T#O!#SFF!u6'!#67$;O2S;<!u1m2?O2S;=!$]J+;<!uK,4U!uK%>!&a[h!t5%;:!srh>!u%,4YQ;9!tqM!#JfO;O6S;?!#^~0!#afE!&f0%!#gN+5=!$w@$!#V/0!#9q]S!s+$Ti2{4__x7!s4${i2|4__x!%/7$|i2}4__x9!s4$}!#:O9!s%2BQ12f1!+yQ$7f8!'#m%!#9q&f:!#6m'9Q1Cf;f7!%x~$!s9$:!+X_$!sE,5f:!%yE%f?Q!+9$$7Q1Cf7!'xs$U!'oi+!#WTA!#;sN!&dH%!s+${!s+$|!s+$}!#<9':V!#Vs%!#x]+20O3Q22!s>51O!%kX0SO2S;@O1S;A!sP&Y!#Mi%!#<v&f?Q1ef9f:f;f<f@fUfeOA!#=$`~4HNL!%4Z$~i303H14pB2130i314Esum!s4$!#:o$CQ1ef2O2Q2KO2g01OCQ2D!%ef$NQ17!s3&S;BQ1kf~Q2!$A4+7Q2Dp!$<C%;CQ1k!s3$!sH$!sC,AO2S;Df0Q;D!#sQ%!&\n%!sT$A!sT$g01Oh!sY,B!s8$PG!'_6f!'_0&lenp,7Hp1root!'_C39MQ6BQ6CeQ6CQ7BQ:OQ9R!#YT+z!#YT9Q:PQ9RQ7z!#v8I7yQ7y!#?o&yO2O<!#Z,4GO1Q6DQ6FQ6H!$68/!#{p-;EO!#vF0;!$EM'!#ut%;EO2S;FQ;E!#vQ,;E!#vQ-;F!$ay8F!|r/Q12Q9pQ9qQ9rQ!$/j19tQ9uQ9vQ9w!#[O3!$X#$=!#?k+S;G!#[bM!#YvE!#6R>9zQ6M!%-c%2DO2S;H!#8;2:TO8O8S;I!$+QMB012!+yu$!#Z+3:U!#~e$!{c%5f6!%AN$2V!#4;E!#Yq/S;Jf0Q:!#I6$!wV$N!xg/K!x0&!xd%K!#dr$Nf7f8f<fh!#I@/!#Y{b!$rf%!+y~'!#XW&0O1Q2H!$&q%1S;L!#5S'9MO3Q1UQ1iQ1^g01QaS;M!}t/!}j2Q9QO5!#UA-Q9!'3D+!$qd%Q!$Ez%!tY'!t=/VO3S;N!t@+Q!t;@f0O5!u-$!%2N+f0Q7yQ!$FL2!|'%!s}KQ9WO5S;O!u=1WO2S;PO2S;QO2S;RO2S;S!$qi'!t'0!s`1!$G#&O2O3S;T!%0;IQ;NQ;N!#3`%;NO2Q;S!t1<9\O2S;UO2S;VO2S;WO2!$,Z9UQ!$,ZD!%?h&!#5+%!%A&%Q7QQ8X!%@w3;X!ta$!%/>&1i!#4;'!s=$O3eQ;RQ;W!t^:^!t^F^!t^<1^!$s,%;Y!tg3Q;OQ;!$t>&;OO2Q;QQ;V!tU:V!tUFV!tU=V!%D48!wg$W!v8'WO2Q;PQ;U!wa`;X!%Fp%7N!$Ja%9aOB!s$&<f1O4Q;T!$BA69fQ9hQ!$GSK!#^[%2_!%B~3!+_r&!$sr$b!#C;0!#^,/2!&'W@2f!#]j0Q9kQ!$FS,R!$FS'Rfl!$-WS!$;C$j!#5i:i325Htel0pB213!$#&$!$-l%!#4E6R!#5\,!#3CA7y!#5W1!$GD&O2O3g01S3!#A;~!#A;/p+01DQ!$HC;!#>CE!#fo-Q:L!xg$!x|1Q;KO2S;ZO!#fe5!#;4%O!#;4-[O2S;\O!%G=>!#5&%!s~$]!%GHE;]O2S;^!yc2!$8+W!%1X,8B!',jC;_Q1!%V$$!+Xb-MS;`!$-_$PfjO!',%-!#ImF!z|/!$-g0!#=S'C!#|c,DO1!zNA!sK%5O!#6j$W!z{B8_O5!zf&TI!zf~!z]+E!$85`!z]%;ZO2S;a!zX,;!$~c+!y-0000S;b!z'6!zg%Q!zg/cO2S;d!#ki3;e!z@7dO2S;!#4}1S;gQ;_Q!x{'Qfk!x{m!vTa;aQ;bQ;eQ;g!#Ub/!'AA9!#`d&!#`Q'Q!$3m0!'@x2O!sE/!$4@Q!#Z78:Q!#YgA;!$O]0;h!#^Wg59O2S;i!$=E0!#`]d;i!sr36O!#[LW!#Zh09~Q4\Q2UQ2U!#X}K_f0Q!$D'%!'6?$ef!}m$vK!s+$1!#~A/!#4mc!#~=+!#4aCEO5!$P;+gQ1Yf}!#Qp$!#\I$!$T6$i!#lA%KO!%UH,fL!sB$!#LP%f~!#LK1!#[5/f}!%e&&;jg01U_f}O1!#>B';j!t40J!t4%g01W;S;!$gs$^p+01@!#MV3l!#>{-2:Q9eO1S;!%ll$!$lK:2:Q9iO1S;n!t_%!&?5$!$S5-!#4S$I!#4S-pO1S;qO1S;rQ9Tf0Q;pQ9UQ;p!$_m&!#p&+=Q6[O3S;seS;tQ;s!$lUB!t<%J!t</uO1S;vO1S;wO2S;xO2S;y!#W1%!sm5!#W\%uO2S;z!#A7$S;{!$lr%;y!$lrD!t>%|O1S;}O2S;~O2Q!$lM?!$SM+;xQ;~!$k{u;wQ;}!$SOQ;vQ;|!#\=I;uQ;u!#K{&uO2O<S<0!$SR/;{!#8D%O!#u-1!'lm$<1!$'X/TO2S<2O1S<3!sS+Q!s7%4O2S<5!#\~%:L!#\l1:L!#\l1:LO2S<6Q:!'et+7Q:L!#\l-<6!#\l2;!$T?%!$+e1OO2S<7O2S<8!$+e5PO2S<9!#D~1:kO2S<!%t'1S<;!#=b/:m!#=E3<<!$&06mO2S<=!#=E1<>!$+K>SO2S<?O2S<@!$+K5!w-$A!u&3uO2S<B!u&3C!u&1w!u&5D!u&7wO!&-52<E!#Hm/!}g%U!}g-<FO2S<GO2S<H!#I,2!sT%V!sT/IO2S<J!#I?=!'8b/S<KO2S<!&?51S<M!#B=;!,@J/S<N!uo5O!uo6<N!uo5P!#P91X!#P9'Xfr!#P9t33Hj!#P7$!t%%!$or>;p!#5A$!&Q/0!#[,$!#I7&^f0Q2XO2S<Q!#_k,3O1!s<$!#:g&!#V6&^!sk0[!v+$+01Bf2O1fLf!&9t6RO2S<RO1S<!zu$T!#8Q%>Q<SO3S<U!#3I,<1Q<3Q<5!$oe&bO2S<V!}M6NO2S<W!y42!}|%X!xr3Y!xr0<9!xX5Z!xX79O2S<[!x[3\!$q\6!~m$]!}@6!uq$!&;+2<?!#Q#2S<_!tr1!'}a3S<`!tr7AO2S<a!tr3b!}@6S!|j/c!{Z%d!}=9T!sQ/eO2S<f!u83G!u85g!u81J!u85h!u87JO2S<!%JS2<j!#:7%!&I@U!$sEnW!$^b$<k!$]s66Q!$GXH!uA&9}!}Z-f!wF$!$|86!$\<%Vf>f<O!&:~R!#Fn<2!$O$%!&,&$!&,0%O5!#\N,l!#3;+mO3!#\a1;m!$1m$!%sG+!~k&+01A!#EG2<!&hs+;!v]$nQ1qQ<mQ;o!%5'%;n!%s8,!#Gi,!t#1B!t#4o!t#,qO3!tN'p!#\9%6!$`:%qQ<o!$T[%!#Eu-<pQ2:Q6KO1S<qO3S<r!#544!#4d,PO2O1S<sO2S<t!tt&<Q<sO3S<ueQ<u!%u3/I!#6t/rO2S<vO3!sF:!#?u%pO2S<wO2S<x!%tdOI!sw%!u%$!ur%2Q<vQ<x!#E9vrQ<w!#E9Rq!sZ'!#E9Ep!#J=+;p!#E9$y!%]Q/M!#E01M!x;%zQ3KQ!#9L${!sF&!#9U$|!#Ds%8FO2S<!+By&8G!#Dn/!sC%~Q8F!#Dn&:W!#Df&~!%1c+=0!#zW/L!yd-=!s'$!uQ$<VQ<YQ<ZQ!#8k1<]Q<_Q<`Q<bQ<dQ<gQ<hQ<jQ8CQ!%hX,<IO2S=3f9!~U%:fp!%hFH!~O4!#>q;!%h90p+01HQ;o!%h<-!%=?$B!yD'!}:-C!}:3=!,56+;vO3S=5Q1qQ=4!%h9';vO2S=6!vv%!~2$=5!~/'p!#[f&yO2S=7!}c%=4!}c&!#OD-=8!}c$4O1S=9O3S=:O2S=;!}f+!#PC$!%h]-=9O1S=<Q=6O!%hH364O2S==!t-/>!%aL-Q!#Oy$S=?!%h=D=<Q=>!%h==Q8VQ=9Q==!{hJ64Q6!${e&64!%h8%=6Q=?!%h87Q!%h3-8YQ!%g`'8[Q;vQ;zQ<0!|L-N!|L2NO!$D^%;@!s@+;AO!%d7&=1!#N81=!&>T&2Q=2Q=1!#N,,=1!#N,-=2!#N,+<6!tw$aQ8cQ!%e=-6h!t+2!s7%!}N-6hO2S=@Q6h!t7-6h!t70@!$|W3k!#9@$!#A'$:mO2S=A!#@i+:n!#@L'!$SI/000S=B!#J>4p!$SC%=C!#@Q3=!#Lz6=CO2S=E!#@Q1=F!#DW5:w!#np-:x!tg,!%f{1!td4?p+01YO2S=G!#nBE=GO2S=H!ta1!tR&<N!#pD4!#55$Y!|-/IO2S=!#N=>!'<{'!|H%KO2S=L!u<B!sb'!-22-=MO2S=N!uLGNO2S=O!uL1!$/N'!$V?B{Q8w!%efB8qQ:EO!%eX:!$Lg+zQ8r!sM=qQ8v!sB;!%f5-|!t8F6Q87!$MH5!%eT;!%dp=!$wB,!$XVI!$iwP9<Q!%bv>97Q:I!%^g~!%^g/8O6S=!&+2M!%b:-9y!zW%QO3S=RO!$kvB!t2@=RQ!%ab~!%ab>9O6S=S!tmBQQ5MQ!%aTE!%a#B!so%!%a#P!$;g?4Q6MQ!$;\4!%_Q&!$]u[B!$;i+i344__p4pB0134!#3O;!$o-$4Q!%_`&9C!,\q&!s?$7Q9FO2Q!%^l,9Q9IO2Q9!#6<$f5!$<b$2!$ix&1C!,Hy+O2f6O!%^G>!#P'1!#p;,!$zz/!s+$tpB1134!#E0'=M!#7e'2nO2Q2k!#7s&!#9G&[O2S=TO2f=!s4$f;f9f:f<f>fIfuO=!vo$C!#EQFi35!%^p%5pB2135i36!s7&6!s7$!#Q4$k!s+$l!s+$m!s+$!%^eM<q!%^S';q!%^S,=<!sG$!#F<6D!#F<3!'\5,:Q8FO1O3S=VQ1qQ=Up+01K!%^g$!#F8&V!#G,&!sB$O1Q6|!#Pr&=U!#F5%!&2c-=WQ2:Q66O1S=XO3O2S=Y!#F2%!%_[+Q=7Q!#FN$Z!s7$!u0'=!'rX$!sX+^Q<TQ<UeS=[Q!#^d8!#K@R!{=/!#YQ2!$]g1!$^e1P!#8|,!$V+H!s/$g01XYS=\Q1!+:3+=]!+:3$3!$X>+!s[+=]O3!+:Q-!~CS!uX0!|}+!#V[$^!#Ym%=^!-Gi&C!sC%=^O2!&8N'!|y8f0!ym0O!ym4_!xz&!#i8,Q2:Q:w!$ce$V!#E3/VO2S=`O2S=ap+01N!s:%1!yk$_!z^/<IO1O3!%8`S!$'-<!z%,5Q=ZO2Q=;O3e!#NC$p+01JQ=<O3Q:M!s6,9O3O6Q=6!%+2,<v!&Q0/Q!#[6,20O3S=bQ:N!s</;nQ20Q<t!#Y'%:OQ;q!$Qs'<w!$Qs=!#VI$<y!$Q=4MO1Q<zQ<{Q<|Q<}Q=0Q!#T<W!#8B2!$Ol8!$ND$!%%RN!#9Y$Q;J!$oP3V!un&I!#LD$=3!s;$f9f:fDfp!$M8S!#USI!%$A$!#MX$b!#55%<n!#~r&p!%>B&}!#_%'m!{9&H!{917a!zR$!&Ue,!&uo%!ug$=Q<pQ<qO!x7$9D!#4u$g01Y<!s?&2Q<rQ;kQ<o!s\5!s8$!#Pi$8!%B$/=8Q1EQ=!#K2%!$#n-=XO!%Sx3!#ZD/c!~Q%d!#}s'=c!%Sx366Q9UQ66!#\u&AO!#bt&?Q;AO3S=eeS=fQ=e!$$4%!su0Q!$$/$67O1S=gO1S=hO2S=iO2S=j!#>p$!sV1!#Qk%7!tT%O2S=kQ3EQ=dQ=j!t%3!$#h/!t1%lO1S=mO2S=n!%T<$=dO!%T<H=iQ=n!#aZb=cQ=c!vH&=cO2Q=hQ=m!#aXQ=gQ=l!#XnJ7Q67!#Xn&7!%T<3=k!~o&Q!#X81Q!xo%oQ3KQ:bO1S=!%h_&:cO2S=q!#W;&gO!#W;1gO!#W;1gO2S=rQ6g!#W;-g!#W;/r!#W;+=@Q12Q:lQ:pQ:rQ!%'+1:vQ:yQ:{Q:}!#T?&K!#T?-<NO!#Sz0=JO!$E5>=!&eL@=!&U81Q:@Q!%S=5Z!#wl$Zft!#zNrp!#zG67Q=W!%S4/=!%hy$O!#zI'!uv$!$'Q'!+j#$!}g%Q3bg01ZUS=sg01[5S=t!#7J$!s-&O2S=uO1S=vQ11Q!s1%wQ4!so$2XQ3b!sL%3Q!-P[%g01[_g01\NS=xf0f1g01]=S=y!#@M$]gS=z!t_%O2S={g01^QS=|!s9$9O2S=}O3S=~Q!sA$_;S>0Q!,/h+1_W!uC'!#;R%1C!'~h$g01`HS>1g01`eS>2g01aBS>3f1O:S>4!u2$sQ=s!tT%acO2g01bKS>5!u\'>6O1S>7g01c!|Q$!sj$cYS>8!tA:Q>1Q>2Q>3Q=xf0Q=~O<Q!sSL{O<O4i373lmp!xB$7!,23$O7i387fv_list!s?$8i398hyp!s8,9!#?_&^!t8$[O!#ab$ep+01Df2O1fJ!#~w'<4!#6|'@Q<4O3!~=-=oQ=pQ=qQ<8Q<;Q<<Q!$/L1<@Q<CQ<DQ<EQ<HQ<MQ<OQ<!$X&&!#yCk!#Qp@@!%1/0!#W%B!#ym'9@Q:?!#y_677!#y_O!|o%7V!|o07VQ2N!|o&15Q<lQ1S!#yt8f>p+01X!#yt~!#yt&!#?x'<!#6=$Q!#LWn!$S5=!#L/E!#~B'3p!%cU$>9!#Kw%!s<'8?!#KlIQ1!#pj-!#GO&GO!$^c$YQ8D!#KA+!#~;%O1!wAk!tH5!&PA$!tH$;uO2S>:!$i@'!sL/^O2S>;!u2-VQ1!+@9%^Q1WQ6`O2S><!#7<'!#7\%^!#L[&!#Ba'>=Q6|O!#NO+f0Q!s]-!#B5$!x`%P!#=X1!,S%$>>!$>B/UO2S>?O1S>@!sS+Q>?!sQ%A!#<A&WO2S>B!#<D,!%{=+!$1I/000S>!$:a1!'Ap4>!#le0!$=O/!sF$E!#lZ5<!v`$F!tR-?!tR,a!tR3G!tR1u!tR5H!tR1B!tR3I!tF'fO2S>J!tF-G!tF,!'Dq2>K!$1+0!#?33S>L!tF1!&mH2>M!$33&!#JD'!#ms+!xs,N!tP&>=!#m9>!sV%!#@_?>!$@w1!~I_=\!#<L$dFS>O!so$!$LC$!yT$Pg01diS>Q!u:%3!~e$Q5M!s\%Q>P!s7$!~`S^Q>=!|T,f0!~Y/!#U~2!%Ne$>R!~l`jpB213!$#8$!~x2!t<$>!%Q1$eG!wG-Q6!}O5>>Q>@Q>AQ>BQ>CQ>DQ!{\2>FQ>GQ>HQ>IQ>JQ>KQ>LQ>M!wc4!#\E%!#73ICQ3oQ3n!w,BQ>Nf!''DR!#61<!uqk!#VS%!$f6T!%vuP>!%=N&!%vgH!td&!%vZ'!z,$f!}[$!#>P6!%H84W!#JJ$Wfq!#>`m5O6!#;U&FO2!#\N-!#9t+Q>:!#9u+y!$Wd%ej!zw&59O1S>T!zz~!zzU6MQ>P!wd&S>U!z}<3P!z}~!z}[!zzY!$A\E!#r44!$bE@mQ12Q>TO2!{TP!yM$kf0!%7U'>TQ!{H3!#BM$WfEO!$o?l!#\x$!zn%TO2S>V!#A6$!$>`%8!,$,,;Q;;!/#^'>WO1S>!'_F'!#8[&2e!uq%>XO3fm!}j'D!#AA$1O2Q!%]n2:fQ:hQ:j!#W$0N!t^,Y!#=7+!t$$!#=/%V!#>Y2Z!#=2/>T!#>Y4[!#=00V!#>Y2!$LZ6:x!$/%/z!tO+!$-,/!$/%;ZO2S>!$vEF>]O2S>!$vE2!tR%=J!tR/=K!tR,O!tRB!$-?&\!#@j-_O2S>`!tbG`O2S>!$N,1!%EV>!$+E1!&mC%yO2S>b!$,$3!%S]-J!%S0T!$+M&8Q50O4!&B4151f8!#ro,8!$p?>Pf8Q52!sL$!t$3!s6%;5f8Q;7!%R1g!#;I$;>!#6c'c!$p8e1<Q1XO1S>dO2S>eQ5M!t0/f!t0`!,'~%!t6$7GO2S>g!#5d2!s}X<!u5,;8O2S>hQ>e!%N-$<k!t0g!$s@%!%b/J!$-&P:O6Q!$u=c!uz%>g!#Hx'!$tI4!uo]>h!sr4[!%Qk0!%Qm`!s+${!s+$|!#C//!s%97Q1Lf6O2S>i!#S]%8f7O3Q>!-,R$Cf6f:O2Q9!-38%6!-Qn$5f=Q!-Rk$!'rW%!#Us%f:f6O2!/28$7f9!%R3$7f8f9!#5f0!s+J!$-,<!%QA:!#E<4\O2fPQ!$SW-dO2O1S>j!#6~%D!s:%1Q1ep!/<2,!#V:%`O1f;f=f>fMf{fvp+01L!,Tr%A!#>%]!#Md;!s+$!#9H$!#n<&!,lP,!#YU%!$#%,G!$#%2>k!#[b+0O!$J^'!$$N$!sX$Q1YO1S>lO!#ZG$i!%tj/>m!#YI&f!%RQ$CQ1qQ!s{/:Q;K!#8Q$!tO$Fp!$IT&!$_-$WO2S>!-X}%!s_%Cp!%Hj0Q2:Q6e!#xL$S>of!#`M+1CQ>o!s{$!$yw%!to0!+~<$3!u{6H!u{4p!t~0[O1S>q!v'1Q!$'<&!si&p!#Fd%<[O2S>rO!t01I!${v3!uL$P!uL2hO1O3S>s!#LH$!,nR%>t!u?2T!w0%u!w0+0Q!$]|0>qO3S>vf7!v8/!s%%>v!xg'p!#cb&X!w3+p!te&O!te2g!w3%Q!xb$>m!vb+>s!v05!tY22:Q;!%QM$>w!v&'p!#je%<:O2S>xO2f0!'uh%!ug&y!ug2!%cs$>z!ug/Lf6!uT5!tJ49!z%%!wV%LO2Q!vk$>u!u9,w!xC>J!yM&Q<=O2S>{!sk&!sA$!ty&|!ty2V!ty%}!ty/!%@0H;cO5Q;f!#Yb$~f=!x&6~Q>x!u?+yO2Q>z!{6,!$LG3!'?G-?0!xS%!wt5!tkI<cO5S?!&nj%!v<&!#I`+oO2S?2!v<-K!v<%?3!v<2W!t[%4!v</^!~U$=O2S?5!zp7!tpJ?0O5Q?!$@_$!wp+Q!wf$>}!vD+?3!uz^eO5S?6!u$&:s!#o+&!v'$Lp!}O%!s>&!tL$!#_F$!uu-XO!%/x-!$7t$e!#9R/[!+fY$S?7f]!v%>?1!tT'o!tT&!wE+Q?7O2Q?4O3!#yb%1^!$a+&!tq'!sa%?!/1q$:sO2S?8!sS'U!s%$!t|'Q1eO2S?9!tr0\!tr%!#z`+!#zb+!u#$!s1%f0!tN3Mp!~%%Q!%A%F<FO!x:%=E!$Pe$!tk2Y!tk&!th0]!th5O3S?:Q=vQ=wQ3bQ>6O1S?;Q>7Q3HQ>!/,u%BQ>7Q>4f0O3S?<dS?=Q?<g01fQS?>Q=xf!tP&p+01Q!tL'!tb%!u<A=IO5!sO&>R!u<'!u6$]!sh+1e!s?+!u@,aO2O1!u>1!#M^%>0f1f0O6!$#M&Q!#|w%!u<$!s1&!#|;H3f1O<!uj%!'tA%g01g@S?@!sd>!sK%iS?A!tD&2g01hPS?BQ1V!vD,T!y?%!vDI>_!vD+!#hH1!/Fc$!vV/`!vV5>j!vG7S?Cf2O>g01hnS?D!uI@!s@/>2Q!uR,Q!uM$g01iYS?EQ?Cf1OBS?FO!$LY%i3:3npepB113:i3;2!s2&;g01jDS?G!v>%jlS?!#Yl$!,Zj$Q!s?'kTS?!$i&$!#7P+JQ19Q!s<&LO2S?KO4S?LO3!s>$G!td$!ss%!s5+!sS$5J!,[q,?MO!sG%KO4O3S?N!s3+4!y<+3H!s1'f0O2S?O!yYVQ!$,u&l<S?PQ12Q=}!s:%Q!$-+%WO2S?QQ!$-#%!,xT'?RO3S?SO3!s@'!,\5'?TO3S?U!zY'VdQ?Vf2Q?!'PJ$!$M7&!zcB!x24Q?CQ?UO>Q?F!$>0+U!#7c%U!}H'!z=2]O2O2S?WO!#4t$!#4eE!sq&!x>/XO5O2S?YQ?W!#<r/!#>X%!#5#&b!#5#6fO2O1S?Z!$x/,!xj&<!y_-Q!yJ&!x{2!tN&[!sB-[!xu,O4O3!x\+!xjW6Q!x_%!xe&!x4$5!ua$\!s4&4TO2S?]!xR+7FO2S?^O3S?_!xM'`dQ?`f5Q?_!xMa!#4$'Wp+01_!#4$I!wu%!$Kr'O2!#47:_!#473c!#7g@g!#7g:S?aQ?_O>Q!#4B`Q?EQ?af1OB!$s++!{5'X!#6#&!u;2`!{5%b!{5S`!v>/O2Q?!,,|%!z|-d!z|7h!,$6&p-!#>K'!#BRQ!tO%a!wg0!u/%!uR2a!uR%c!#Bs/!s@&1Q!s>%!$@w%!#BS3!,1&&2!ts-!#C9&e!#@yO!uTXb!uTE!w7$S?d!uT0Z!s@%1Q!s>%!uT;j!uT>f!#Ae6e!#Ae%!#A]$?=Q?<Q!#A=/!uLHf!|cEf!td,p+0!uK%f!|eAn!|e$!}>/j!#A^R!#@{&!#3jY!usHi!usEi!us1a!s:%!us?21!us4m!#3j:ff2!#3ihf!#A$$gO!+w_,3:!#@s$!#9L&N!#@$6!#@?&!#@91J!s24!#A6';!s%3>W!/t},?h!s,%iO2O4S?j!,eW&!#:b_3g01lfS?k!t^$!s+/P!#@e$m!#;%$Qg01n:!#\C$3S?l!#@q&}Q?S!z+$!s6%?TQ?R!s6%{O3!sq'\Q?]!w\%m!#;<&ndQ?nf2Q?m!#@cafQ?mO>Q?g!%:3/!s%+^Q1^Q?M!zrHj!zr/S?oO!zq4j!#44$p!#96$?pp+01b!}:&!#40$!#8P122!#@N$qO2Q?i!#A21!#45,o!#8u$f;i3<4HTzk!yv$<!#A$/4TQ?j!#@Ad!wY%lQ!#?m$r!wW'sdQ?sf5Q?r!#?me!w5Hl!#3%Dl!#3%0d!s:%!#3%?4!#3%220!#3%:tQ?r!#3&ht!#?m%!z?,!tH$1O1!xd$S?uQ1!#Yk4!z]Rn!vN/!zZ5n!zZ%v!zZ&vp+01f!s?%!zZ:6!zZ%w!zZ&f0O3f>!z70!u$bm!u$Am!u$%x!u$&xp+01e!s?%!u$:!/|O%!|Y%?u!&as'!u:$!|f%bQ?wO3S?yeQ?y!$&k$23O!$Ee/2!/kn$!$Eb,28O2S?z!sM-Q?z!sK%N!u%/2!tf%!%Q;32!#?|%!%0/2!t;%!$c&%!$$[>!zx&S?{!$$KE?{O!%Vx1Q>YQ>ZQ>[Q!$'p71!$':%27!u55?!uu&!u56!sA$9!u5F!sO$:O2S?|!u5G|!u54!%Q[32!&Gd/O!%4U82:!sK2!%4O92;!sN1!$,0H2!/3>'O2S?}O2S?~!uTG~!uT3!#y4;!$,&';!$+KG!-7V,!$'N&6!$'N+7!$+7+S@0!$+</52!'&]n<!s+9!$Gr$!s+%!$86$?MO2Q!-5%$WO3Q!$y1'4YO3O!-5>&4TO2S@1!s6+7FO2S@2O3!sk'iO2S@!$yY0>Q@3!&Rqb!%/uB!&WA'!&U~$Q!'&3V!$V_$!un&Y!u|/!$K?'!v=+!$W9-!s+&>Q!v6$@2!+5|X!$$h@!$$b=!#8B;f!/xs%Q;Y!-7Q$f5!#@e'Cf3!s0$O3!''I$17f7!-DJ&@4!#TN-!+xi$!s{&1W!sn$!$}\%UQ1U!''k$!&T&$!$$[]!$$U32<O2!~4&!#9G,DO2O1!#P>$p+02@!%xQBQ?}!&5\0!t$&!t&%4!s4%1!$__$W!''Q&i3=8!%/h$8!%/i$=i3>!s8'7!s8$>i3?!s8'8!s8$?i3@!s8'9!s8$@i3A!s8&9!%ft$Ai3B!s8'1!s8$Bi3C!s8'2!s8$Ci3D!s8'3!s8$Di3E!s8'!&Sr$Ei3F!s8'!%1l$!-XT$!$&6/f=!+c$$P!y%$i!#@q+!$I[$i3G4thm!tg%Gi3H7res_eq!s7%Hi3I4res!s4%I!yr-!#r/'o!x~%Q?!%hw&!#Rm$!#H,&!s>&!#U:-?qO2!tK'J3th!&V%$Ji3K6!tJ%!s6$Ki3L3res!s3$Li3M:ring_lemma!s:$Mi3N@list_hyp_norm!sa'Ni3O=!s@0!s=$Oi3P8!s='!s8$Pi3Q3HeqpB013QQ?e!|T4!#X]Nc!#G?/!#X]7!%f5$@5!vI0[!s@%1Q!s>%!#X]:k!#X]'!x7-1g!s:$3f3!#D/$S@6!}-%e!#[,/f0O3S@7Q!sD,3H!sD,O2S@8O1i3R:to_rewrite!v?$Rf=O1i3S4goal!s8$S!y?%!y4%!y+'!#v#&!s'$]O1Q?YO2Q?W!$PV+3!zR$3!$t;$L!x-%!wr%!wa%!wU%!wN':!wN'!t#'!%0p+!#w$FI!#w$&aO!#`{0ZO!#`{5!-#['S@!+n=%eQ@7Q!s3-8!$[F$3R!#Ms&8Q1UQ?9fHO2O3!vH%<!s+A!uG3!$2[+!uGF;K!uG&>n!uG2R!uG&f!/3:%!%d23!/9j$@!&dR+CQ@:O3S@;eQ@;!$K{%T!#H601T!#H621YO2S@<!#H6-@!+m;$=AQ=BQ=DQ=F!#FKA:z!$Ii/!$dA+>^!#C_==T!%PeFTO2S@=!$K08!$}r/=!$}r+>a!#D~C?XO2S@>!tPF@>O2S@?!#Do3!%Ec6!#D{9!$JY$!$Jt+x!$Jk,I!#RY$!%Px7!$KY%{O2S@@!s:&!+<@2z!%2L$!t02p!+9c%O!%QT6!#FI<;6!#Ez2!sI/;7!-V:/9Q;!$K'I!$JVa5>!$JC/!sr`!$hY$>PQ>QQ59O1O3S@A!&<dl!#G5%=Q5>!&qE-@1!&qE-!$LQk1!zY$B!$MS&@C!#HHY:HQ;?!$K<r<O6!&tv0!vn]@B!#Hx$5M!-uc+!s}`!-wk$!&{~L!uoP=O6!tLA@1Q!,'$+!#h2$<Q1<Q99!#h#'@DO2!#LI5!%%hTg01nXS@E!ul$YO2!+<_+!%|4'5=!%IM%S@F!v/'!u6AFQ6!,-j-!&yV1!$Nmu!&yD&B!&ja<!s%82h!#;a%4!0V]$7Q>V!,Ze&:KQ1Uf7!#W--!#8F$!$N_$5Q2\!/U^%f@Q!/|_$!#Do%f=f8O2!0Oa$7f=!sV&fD!s4$Q@!&u9%5Q1kQ>1!0@h'Uf;f<!/pY$S@!#;i%@G!01R$!#Ml1!s+S!$OyT!&z<%!s+$!'HD,kQ1L!$Mp,!#Nl/1!'Tp&Ep!#z_%1UQ?!&7N/!#@,/eO2!s^&!$P]%eO1!$PZ-fQ!#OK'!#{U$Wf;f=fAfNf}fsfwp+01M!&J?+elO!#Lp$CpB213=!s+$>!s+$?!s+$!y|$3!y|$3B!s+$!sP%D!s+$E!s+$!#MZ5!wo+Q<X!wp'!td&S!#B`&CO2S@H!wy&H!$J{%S@IeQ@!%~$%Q:!&h['fDQ:iO3S@JeS@KQ@J!#Bh%U!#Bh1!$Iv$@L!#Bk/ZO2S@MO1S@N!#Bn,!%|D$@O!#BM&nO2S@P!$fg,q!#A1'!%oQ/000S@Q!#BS0!$dy3S@R!#A+/=!&3x2@S!#D,A=GO2S@T!$ip,!,&,+@!%#y1S@U!$hJ8\O2S@V!tk5W!#Bq6VO!&=>2@X!t['NO2S@!$kM-!,%m+!#CL/!t[$Z!$hS;^!#bI,@[O2S@!+'|4@]!tk7!u@$!$j:1S@!'/1C!s%@!#DG0g01o;S@`!s1&dS@!-fZ$!#zN6!s%9<!s%?>d!#{%+!#{3,@b!s=7!sC'c!vH%dQ!te$!#E^%!s2%!tl&WO2S@e!/8T,!s%72!ss$fO1S@gO1S@h!t-'iO1S@jO1S@k!#Fp,!-i-%20MS@!#>o$!$?`0Q19!s9'LO2O4S@m!tO&@gO2S@n!sp1!sR&?MO2S@o!sP'fO2S@p!sP2!sE+2!un$q!sE<0O2S@r!sE;1|O2S@s!sE+!vP&eQ8x!sY58pO3!sH-6!#v:-!#Ib&!t37@j!vQ-!sf+!sB&i!vm3Q!vh&K!v[$KO4Q!vE-!sd+!v/-!s:,q!s:6r!s:6s!uR6x!uR0p!uR5S@t!uY-!sQ&!z-'@tQ!sE7!{~-@cO1S@u!ze%v!s]-@!s]5!sE-!%x0&!s|7?h!st%w!sU,4F!sU5!sE/G!u9<g020n!s-%1WQ12Q;0Q@mO3O2S@!#P?&!yJ&~O!s1+}O2!xh0!v53xQ>b!u7=!~1$!s<'!}O+@k!s<$!y6&h!t0%!|/05JQ!vh%!y1$!s$5Q4KO2S@y!#4f%@y!#Q5C!s+6NQ!0Y{$fC!#Q',C!s>&:O2!s4%!sX4BO2!$vM/C!$vM/!t8=@!t823!s>&<!t8&5!/&I=!sm-?!u#:;!u#<C!'Lb0f5!u#0C!t8<A!t824!s>&=!t8&;5!#TLH!#Tc:U!#Q^e!%H_'9=!#R]4!sfC6!'L},57!|y%z!#q--!tnB!u,]!%2v'!t1Bg0228!s?7O5!u\L3o!#W;/1X!#W;${!u_N!#V/L<Q!'P^%@|!#SNf;<Q5MQ!srM!%T`U!#Qq$:J!#Qq5!uI%XO2S@}Q>gO3Q;<O3S@~!#Q|H~Q6MQ:J!#Sm4!v$W!#y5$!tg&Y!%E],WO3SA0O3SA1Q:J!#Wk$!tp,!tA_!#]N$!u7+!sraz!%Gc/:J!#]Ch!z4+5:!z4$A2!&,_/!t&g;Q7!,|T$A!%zQ4!#3C'!tL&4!#~8+!uX$3QA2!u_iA4Q5MQ;1!srg!+4{%!'Vv&SA5!~^a!v&/<!vL+6Q9:!zL%A0!~ih1!$%d+@{!$,1+@!+8L-!t0C!#cH[!,;&HA6!~Ki!vq%A3Q;9!$/+-@{Q@}!yfi;9!s},>gQ@|O!'[vxEO6Q9?!v,h@B!ut$Q!'cK'93O2SA7!|mh7Q3oQ!%73L!#9^U!#;m%V!#92G4VQ6MQ!#=:+!t`,!u=A1!#5U/!#de6!s$;!#d}pi3T5__x10pB013Ti3U!s5$1!s5$Ui3V!s5$2!s5$Vi3W!s5$3!s5$Wi3X!s5$!&<H$Xi3Y!s5$5!s5$Yi3Z!s5$6!s5$Zi3[!s5$7!s5$[i3\!s5$8!s5$\i3]!s5$9!s5$!,wZ$!#Xv`!$?:3!0Wl+O!$?7,fA!#xo5!-S&%Q2p!#`W%@f=O3!#fG+!0yS&Uf:f8O2fAO2SA8!sy%A8!0^p&!#~J+!0r{$1W!1#f$!0H6$!#g-%9!#}m'!#ha$>!#as'F!sZ&?O!'c/+J!%kF$!#b<&1CQ1CfJQ1^f9!0v4%K!sT-KfHO!+sM-fK!te,CfHfLO!tn%Wf=!s\/Q!$/6&f>f!/T6$3Q2z!&'B&!sq&?O2Q17f?!0T5$!s|,K!/:J+fF!u01CfE!tm'5fUQ17fI!%;#3HfIO2fE!#jn$F!0Go$!tF%L!s3%kfHQ!$\K%!s[&U!vH+G!s=%LO!&BHD!s+~!s+-!#kTY3!s>$3U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!sh$!%=94^O2SA9!%6n/W!%7x2A:!%52%!#cs,Q!+_1-!$/f$3Q1qQA!$Hh'Q2:Q@[O1SA;O3!$-]@!sj%5SA<Q@^!%471A;O3fR!'DN,^O1!t730O3Q?Zp!&<j$!/7[+!$62'!,jw$!u7%Ep!$sw&Dp!$eJ%1ep,1Kp,1v!$0TA@[O5SA=!t7$!tY&f2f5!%@3%?fBfCfDfEfFfHfIfJf~fTfGfh!+AO$N!#nc&5HKrngO!%@3$!#neqi3^4Hab!$;9$!$Tt'Up!%:S-!$36G[O!$9@'3Q!#n^2@LQ@NQ@OQ@PQ@QQ@RQ!#lk=@TQ@UQ@WQ@XQ@YQ@ZQ@]Q@_!#w?;!&XU2!+#>34F!#^^%O!$MSG!$MH&5!s<05Bf5Q4P!#Y>35!#ZV;50!sQ/f5Q4O!sd1!sb852!sI2!#Z_9O!$NZa!#Gw$|!#NZ+;1O3SA>!#EO%!#MaJ!#JcgA3!#JS+>!#Bj`!+Q{B@|Q3oQA3!#I#L!$O{9PQ;hO7SA?!sg+=S!#B5g!$#tI!#:M&!}U&!$M-&LO3Q2Y!#;I+4!+RI$!sI$5O!$N2-4!15&'f:Q7:O2f<!#9yc!#~7279QA9!#971!#5_&O2QA<QA=!#7P0!sH/!s,$f>fHfIfTfx!&VY-!#5Wn_5Hzero!sG$_!s+$Qi3`5Hm28!$LP$`i3a4HG9'!s4$ai3b3HG!$N#$bi3c3E!/~B$3ci3d5Ehigh!s5$di3e6Espl!0?k$3ei3f3Es!sC%f!s+$<i3g4Hpo!#6}$gi3h4Hlev!s4$hi3i4Hte!$G&$i!s+%O2i3j3HltpB013jf0O1!+94,!+82$11000i3k1!uI%kQ;BQ!/~G0p!,}2%A@!/~M^p!-GY%AA!/~PCAAO!/~PT!tt%!/~SVp!+NZ%AB!/~V<p!'MK&!tw1B!|<%2@!sI/!sK&!|b&!s@,!/|G,!/~_E{!/~_Lp!-L8%ACO2f}!tO+7Q1L!'Ok$!u>1J!u>5C!u>2J!u><J!/~_J}Q1!'Fw'!/~\7}!/~\-~Q!/~\XEp!'`a%!/~cBp!'-C$SADO2f|!vB1|!vB5I!vB5D!vB2I!vB<IO1!th&!0v>$!vJ+8\Q!/~\5!sP'!#Mv-|!v\41!#Lq-!t,/!s=$!sj+!/~e5|!/~e+!sM,!/~l%}!w>Pp+01@Q4w!w$3A@O2f{!vs1{O2SAE!vv3!-kf$AF!vy1@!vy2!0j9%SAG!v|6H!uu+D!v|,SAHQ15Q7X!w#<D!w#1{!w#&SAI!v|&;C!-p1&!$b=&AJ!w?;D!w?1!12L/!-wB$!#UD-SAK!wW0{Q1^Q5d!zT&!1-p%SAL!sw2!st$9!'mY$!x5$!sV%!12M,SAMO2SANO2SAOO2SAPO2SAQO2SARO2SASO2SATO2SAUO2SAVO2SAWO2Q!,p7$!#H?$EO1Q8\Q8]Q8^!$4'%7]O2SAX!#Wm+7!'DM+!-7c/!tQ$!'F905y!$3f3A!'F907!+S_2A[!$7457`O2SA\!tR-a!tR,!'vA1SA]!tR064!tR5^!tR08!$6w2A_!$p[D!#JF+IO3SA`!%v6T4Q@!%v652!$pq-!s2/!#}~,!sh'!+IK11!sa=!#Ihb!0%+,5;!+|+$!#H9_=S!#fae!,]l$!#pk,9z!$Io+!tn3!0#q$!$o?~!$o?%5AQ@4Q!1Ro$CQ1Cf7!0#B+Q!1`=$!s=$4f5O2!#_n$!#GVW!$nE?!#>@$a!s0$!0$,$p!%k4$!#;D&RO2!0$:%ofdfuO;pB!%oJO!$EF04wQAEQAWfg!s1$FQAVf`!s1$GQAUfa!s1$HQATfoQ4wQ7XQAS!#3~<AXQAYQAZQ!~j2A\QA]QA^QA_Q6oQ!-_d%!#5{%N!#6t$6y!#6l-!sB,f`O3!uYc2BQARf_g022\QAIQAQ!uN$JQAP!uC`!&=M[!#qe@HQ!-qP/Ab!||C!&>D-!}m9AbQ8A!$xoK!uO'2E!+pf%@!#>Q'2D!$Qi$S!{c4!&>E-!{#&f:fd!,,|`!wn$KQAOfV!x7$LQAN!wyg!#8kA!+\],A`!#\1R!#[W3!0;1D!sa'!%'6&4P!s1+52f6!$8=%!$cdh!&-Tb!#~@$V!&,JT!#Y+,!sH:!0UiP!tG+!#u/m!y6:2`!#EF%6!+U4%!#8V$7O2Q1Uf3!#4h05f9!,,8&!#Z$&7!,iF$6!sO/!#927!#9>T!|}%f>Q<S!#9'%!0W607f9f;fd!&%H%<!}CdLQAMfRfN!zO'O!00s1!s$,i3l3Hl!%$N$li3m4HK0P!s4$mi3n6HTnnp!#Xs$ni3o4HPnn!s4$oi3p1!sO%pi3q6HTconspB013qi3r3HTl!s3$r!+if1!01S3i3s3HTz!sS$s!sSEt6HT!#Zf$013t!sVEu5HTlow!sU$u!sUC!sL$<!s{Ev4HT!#{E%v!sTEw4Htr!v9%w!sTEx4Htrb!sT$x!sTEy3Hm!#}Z$y!sSEz4H!2Jm%3z!sT=i3{5Htai!x-%{!#]_%!sM'2!s/$!#]_%|3Hv!#`M$|i3}5HSCnn!s\$}i3~6Hratio!s6$~!t=+!07I5212zi402HBpB2140i414HpkgpB0141i424Ht!s~%42!u[D434Hlay!sT$3!x^G2Q!szE45Hprn!t_%4!s{H!tI812=!sL14!sLH5!sLH6!sLH7!sL?212bo").
Qed.

End ZHOAssembly.
