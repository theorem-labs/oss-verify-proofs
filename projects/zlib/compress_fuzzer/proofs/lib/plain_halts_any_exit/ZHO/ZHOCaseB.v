(** * ZHOCaseB — the Case-B closure: the dynamic counter fits the budget.

    OWNER: huffman-opt (scope items 1+2+3+4 assembled).  THE consumer
    deliverable: under the ZRL1FastNone bed's premise context,

        ts_optlen (S2P ts) <= 8 * slen + 21

    which discharges zr_l1_min_fits's RIGHT disjunct unconditionally
    (l1-adversary wraps with [or_intror]).

    CHAIN:  ts_optlen (S2P ts)
      <= toks_cost(dyn) + EOB-len + desc + 6            [ZHOOl]
      =  sum count*cost_L(dyn) + sum count*cost_D(dyn)
         + EOB-len + desc + 6                           [toks_cost_regroup]
      =  sum f*len_L + sum f*xb + sum f*len_D + sum f*xd + desc + 6
                                                        [FreqInv count/freq tie]
      <= sum f*C_L + K + xb-terms + (sum f*C_D + K | D-corner) + desc + 6
                                                        [build_tree_cost_opt_main x2,
                                                         zho_d_corner when <=1 live dist]
      <= 8*slen + 21                                    [zho_bl_cap + zho_cert]

    The comparison family is RANK-adaptive (l1-adversary's LP: size-based
    families erode via the epsilon-support trick): the mass-dominant
    length code gets 2 bits, EOB 3, literals 9, other length codes 10
    (integer Kraft 29568 <= 2^15), distances flat 5.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.Spec.PngModel Require Import
  Base Bits Chunk ZBitsOut BwStream Trees BtWin BtTerm CbEmit CbFold
  SendItems SendGo ScanCount ScanBase HuffCover ClStream
  BtBlSide BtCensus1 BtCensus2 BtSized BtPass1 BtPass2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require Import ZReproL0 SwTally
  ZReproG6A ZReproG6C ZReproG6D ZReproG6E ZReproG6G ZReproG6N.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit.ZHO Require Import ZHOStmt ZHOMain ZHOOl.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.plain_halts_any_exit Require KReplay.
Ltac2 kr_t_ZHOCaseB () := KReplay.lz_vm "#$ZoI:9OSSVerify6Proofs4zlib?compress_fuzzer3libDplain_halts_any_exit4Spec8PngModel5Trees3TSt00I47Corelib4Init9Datatypes4list00!tIzok!tI45Logic2eq!s@/7Numbers7BinNums1Z00C!taw9ts_optlenK!tK?1!tKx:ts_statlen!v39or00C56Stdlib6ZArith6BinInt1Z2lt!u&@2!sD=8positive01!sKG3!ut|blcountC8!t-b7SwTally7FreqInv!u#x4cEnc!wU>e!sB<6of_natC!}';6length!xs83and00!wmG2!ulx6t_freq!t&x8ts_trees!t+x5TK_BL!t%yt_len!y|yTK_L!t$|D!|yd9ZReproG6GAdispatch_!}{$ers!#8%9x00!{a<3snd!udx=build_bl!yx$!#4px!t1%!t-$!~Y;3pow!us=fst!#6Z{maxcod!th>add!x|mD5LenBL!xp,5Lists7ListDef6Forall00!z>n=tok_widths_ok!#>]xEND_BLOCK!u-mC9toks_cost!wb=mul!uGsBtWin4wsum!t$r9ScanCount:hid_z!#=i$!t2rHuffCover:items_sym!#9+r6SendGo?sen!~3%_!t9$!yox<extra_blbitsK!~~<nat!#CN-!sE7!#Eqx<static_l!#6;{!t0'd!t0$9!t0b3ZHO5ZHOOl3S2M!sun:zho_bldes!#D%34Znat5Nat2Z9is_nonneg!ws<!#Mo$1I4!sk&9micromega:ZM!s1';!t$%!u%$00K!sR56VarMap1!sp9!sD,!sb75Tauto8GFormula05!sh6=Ring!t]+7!sQ'0C!su;5eKind!#P]<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203K!uOA1!v6<8B!t\&C!x_@CZ!sT$Checker_soundK!#A|8q01!w,=bool!#JD-!sF81!tZA=!tZ0C!yu<4fi!#C:y8sd_el!#6rz=sd_max_!#N'$!#<j;>pow_po!~/'!#FR74True!#TJ=:pow!~o+!zJC5!sIE4!zmI!spF7!#V2=N02!#?x<sub!#CBm@!#Ga+_shapeC!#RZ7not!#\xw4Tree!#\Azscan!uP$!}e=prod!tMz8set!#La|8bbl_scan!wv23Nat3add!#XQ<to_na!#L\x8BL_CODESK!w7A!#`Tyset!#az%!t-x3u64!|+88eq_ind_r!#Mjng6_bc_set!yY$!t#qm!t#,!vGq8BtBlSideH!#3],!#R^%_other!v_86!v_%!#8075False!#hb>!#__+0K!#8r<1!tH89!t+$_ind!#F%g8ZHOCaseB@!#F++_b!#?20!#gH53!xNn?!xN+!{q&!~g;8le_trans!sH<;add_le_mono!#GuA2K!#@`?!#Gu/3!#<2C5Psatz!s{P2!s{K6!s{N1!#Io?3!sD@2!#GqE8!sJF3!#?1D!#QO<6option!t[8!sk2!zBstr!zB-!t%lN8toks_ex!#nimcount!#fiy;!#V]$lbits!#3hp8zho_bas!#?EsBtWin;wsum!#G_%!w0l>!w0&!s~'!#Fa;eqb!#H6H1!vrq>zho_!up$scal!#<dmC9!s|$plus!s{n:!s{$delta!xsx8!t-$ex!#dM<8eqb_spec!#H0;7reflect!#n83!#Aq+!#9{$!#>V:sym!#Xm';setoid_ring<Ring_polynom!#4r%!#Xl+!sP/:!u'%Ring>Zr!s9$_lemma1!sU88!t#$tac@!sP$subst_niterK!tVK7!sPL4!sPL5!sPL3C!sPD>mk_monpol_li!#iu>opp!sC<7quotre!weF3Mon00!sNFPol!x3:!sN2eq!sLE:norm!x-%!#3,zle_pt!#7~urow!#UX<6eqb_eq!#\RA!sf=7eqb_neq!#?cE7!#B4J5!sOK!sxL4!#@A=!y>$1!#>@rD!#>@~dbits!#<8rD!#<8&!z@pDzho_!u+-_le1!#DLmCA!t&/range!u6q=zho!$%@$D_le!}Tvspan!s}q:zho_lm_to!#Z7r7BtPass2!#=b$app!#<W75proj!#Z4x7!#[Y%!t'yD!t'&!uK<2!woq<!yr+256!#AM@refl!tKq7zq_dea!#`j<3leb!tAq5zq_t8!|Rsq_mainL!v<sho_CL2!t{yD!#q=5;ZifyClasses7rew_iff!sMB:impl_morph!sPB9and!sOH6eq!tGF5mkrel!#HR8iff!zl%!t7Bmkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~Eapp!#Ju;3nat00!#7'ubl_cap!t#q;zho_dom_max!{Zvdom!#</udom!#=3v!v&$sec!v&zsec!v&vsec!v&w8zho_cer!#Kevsec_ne!y2$!#8|<tb!#K'<ltb_ge!sFAl!u0r?z!#Yv'plit!#EKn<g6!t$%zero!uL>eb_!$Of>leb_gt".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** The comparison family (rank-adaptive) *)

(** the mass-dominant length code of the ENTRY L tree (>= 257 always) *)
Definition zho_dom (t : Tree) : Z :=
  fold_left (fun best c => if t_freq t best <? t_freq t c then c else best)
            (map Z.of_nat (seq 258 28)) 257.

Definition zho_CL (t : Tree) (n : Z) : Z :=
  if Z.eqb n (zho_dom t) then 2
  else if Z.eqb n 256 then 3
  else if Z.ltb n 256 then 9 else 10.

Definition zho_CD (n : Z) : Z := 5.

Lemma zho_fold_dom_in : forall (t : Tree) (l : list Z) (acc : Z),
  In (fold_left (fun best c => if t_freq t best <? t_freq t c then c else best)
        l acc) (acc :: l).
Proof.
  intros t l. induction l as [|c l IH]; intro acc.
  - left. reflexivity.
  - cbn [fold_left].
    destruct (t_freq t acc <? t_freq t c).
    + destruct (IH c) as [E|Hin]; [right; left; exact E | right; right; exact Hin].
    + destruct (IH acc) as [E|Hin]; [left; exact E | right; right; exact Hin].
Qed.

Lemma zho_fold_dom_ge : forall (t : Tree) (l : list Z) (acc x : Z),
  In x (acc :: l) ->
  t_freq t x
  <= t_freq t (fold_left
        (fun best c => if t_freq t best <? t_freq t c then c else best) l acc).
Proof.
  intros t l. induction l as [|c l IH]; intros acc x Hin.
  - destruct Hin as [<-|[]]. cbn [fold_left]. lia.
  - cbn [fold_left].
    destruct (Z.ltb_spec (t_freq t acc) (t_freq t c)) as [Hlt|Hge].
    + destruct Hin as [<-|[<-|Hin]].
      * eapply Z.le_trans; [apply Z.lt_le_incl; exact Hlt|].
        apply (IH c c). left; reflexivity.
      * apply (IH c c). left; reflexivity.
      * apply (IH c x). right; exact Hin.
    + destruct Hin as [<-|[<-|Hin]].
      * apply (IH acc acc). left; reflexivity.
      * eapply Z.le_trans; [exact Hge|].
        apply (IH acc acc). left; reflexivity.
      * apply (IH acc x). right; exact Hin.
Qed.

Lemma zho_dom_range : forall t, 257 <= zho_dom t <= 285.
Proof.
  intro t. unfold zho_dom.
  pose proof (zho_fold_dom_in t (map Z.of_nat (seq 258 28)) 257) as Hin.
  destruct Hin as [E|Hin].
  - rewrite <- E. lia.
  - apply in_map_iff in Hin. destruct Hin as (m & Em & Hm).
    apply in_seq in Hm. rewrite <- Em. lia.
Qed.

Lemma zho_dom_max : forall t c, 257 <= c <= 285 ->
  t_freq t c <= t_freq t (zho_dom t).
Proof.
  intros t c Hc. unfold zho_dom.
  apply zho_fold_dom_ge.
  destruct (Z.eqb_spec c 257) as [->|Hne].
  - left; reflexivity.
  - right. apply in_map_iff. exists (Z.to_nat c).
    split; [lia|]. apply in_seq. lia.
Qed.

(** the SECOND-ranked length code: argmax excluding [zho_dom] (coarse2
    family; countersigned repair of the {3,4} dominance-boundary kink) *)
Definition zho_sec (t : Tree) : Z :=
  fold_left (fun best c =>
               if Z.eqb c (zho_dom t) then best
               else if t_freq t best <? t_freq t c then c else best)
            (map Z.of_nat (seq 258 28))
            (if Z.eqb (zho_dom t) 257 then 258 else 257).

Lemma zho_fold_sec_inv : forall (t : Tree) (d : Z) (l : list Z) (acc : Z),
  acc <> d ->
  In (fold_left (fun best c => if Z.eqb c d then best
                               else if t_freq t best <? t_freq t c then c
                               else best) l acc) (acc :: l)
  /\ fold_left (fun best c => if Z.eqb c d then best
                              else if t_freq t best <? t_freq t c then c
                              else best) l acc <> d
  /\ t_freq t acc
     <= t_freq t (fold_left (fun best c => if Z.eqb c d then best
                                           else if t_freq t best <? t_freq t c
                                                then c else best) l acc)
  /\ (forall x, In x l -> x <> d ->
      t_freq t x
      <= t_freq t (fold_left (fun best c => if Z.eqb c d then best
                                            else if t_freq t best <? t_freq t c
                                                 then c else best) l acc)).
Proof.
  intros t d l. induction l as [|c l IH]; intros acc Hacc.
  - cbn [fold_left]. repeat split.
    + left; reflexivity.
    + exact Hacc.
    + lia.
    + intros x [] _.
  - cbn [fold_left].
    destruct (Z.eqb_spec c d) as [->|Hcd].
    + destruct (IH acc Hacc) as (Hin & Hnd & Hge & Hall).
      repeat split.
      * destruct Hin as [E|Hin'];
          [left; exact E | right; right; exact Hin'].
      * exact Hnd.
      * exact Hge.
      * intros x [->|Hx] Hxd; [congruence | exact (Hall x Hx Hxd)].
    + destruct (Z.ltb_spec (t_freq t acc) (t_freq t c)) as [Hlt|Hge0].
      * destruct (IH c Hcd) as (Hin & Hnd & Hge & Hall).
        repeat split.
        -- destruct Hin as [E|Hin'];
             [right; left; exact E | right; right; exact Hin'].
        -- exact Hnd.
        -- eapply Z.le_trans; [apply Z.lt_le_incl; exact Hlt | exact Hge].
        -- intros x [->|Hx] Hxd; [exact Hge | exact (Hall x Hx Hxd)].
      * destruct (IH acc Hacc) as (Hin & Hnd & Hge & Hall).
        repeat split.
        -- destruct Hin as [E|Hin'];
             [left; exact E | right; right; exact Hin'].
        -- exact Hnd.
        -- exact Hge.
        -- intros x [->|Hx] Hxd;
             [eapply Z.le_trans; [exact Hge0 | exact Hge]
             | exact (Hall x Hx Hxd)].
Qed.

Lemma zho_sec_init_ne : forall t,
  (if Z.eqb (zho_dom t) 257 then 258 else 257) <> zho_dom t.
Proof.
  intro t. destruct (Z.eqb_spec (zho_dom t) 257) as [E|Hne]; lia.
Qed.

Lemma zho_sec_range : forall t, 257 <= zho_sec t <= 285.
Proof.
  intro t. unfold zho_sec.
  destruct (zho_fold_sec_inv t (zho_dom t) (map Z.of_nat (seq 258 28))
              (if Z.eqb (zho_dom t) 257 then 258 else 257)
              (zho_sec_init_ne t)) as (Hin & _ & _ & _).
  destruct Hin as [E|Hin'].
  - rewrite <- E. destruct (Z.eqb_spec (zho_dom t) 257); lia.
  - apply in_map_iff in Hin'. destruct Hin' as (m & Em & Hm).
    apply in_seq in Hm. rewrite <- Em. lia.
Qed.

Lemma zho_sec_ne_dom : forall t, zho_sec t <> zho_dom t.
Proof.
  intro t. unfold zho_sec.
  destruct (zho_fold_sec_inv t (zho_dom t) (map Z.of_nat (seq 258 28))
              (if Z.eqb (zho_dom t) 257 then 258 else 257)
              (zho_sec_init_ne t)) as (_ & Hnd & _ & _).
  exact Hnd.
Qed.

Lemma zho_sec_max : forall t c, 257 <= c <= 285 -> c <> zho_dom t ->
  t_freq t c <= t_freq t (zho_sec t).
Proof.
  intros t c Hc Hcd. unfold zho_sec.
  (* decide the init literal FIRST so the invariant's instantiation and the
     goal share one spelling (unifying mismatched inits converts two huge
     folds and hangs) *)
  destruct (Z.eqb_spec (zho_dom t) 257) as [Ed|Hnd].
  - (* dom = 257: init = 258, and c <> 257 *)
    change (if true then 258 else 257) with 258.
    rewrite Ed in Hcd.
    destruct (zho_fold_sec_inv t (zho_dom t) (map Z.of_nat (seq 258 28))
                258 ltac:(lia)) as (_ & _ & _ & Hall).
    apply Hall; [|rewrite Ed; exact Hcd].
    apply in_map_iff. exists (Z.to_nat c).
    split; [lia|]. apply in_seq. lia.
  - (* dom <> 257: init = 257 *)
    change (if false then 258 else 257) with 257.
    destruct (zho_fold_sec_inv t (zho_dom t) (map Z.of_nat (seq 258 28))
                257 ltac:(lia)) as (_ & _ & Hge & Hall).
    destruct (Z.eqb_spec c 257) as [->|Hne257].
    + exact Hge.
    + apply Hall; [|exact Hcd].
      apply in_map_iff. exists (Z.to_nat c).
      split; [lia|]. apply in_seq. lia.
Qed.

(** sum helpers *)
Lemma zho_wsum_le_pt : forall (f g : Z -> Z) lo n,
  (forall i, lo <= i < lo + Z.of_nat n -> f i <= g i) ->
  wsum f lo n <= wsum g lo n.
Proof.
  intros f g lo n; revert lo; induction n as [|k IH]; intros lo Hpt;
    cbn [wsum]; [lia|].
  cbv beta.
  pose proof (Hpt lo ltac:(rewrite Nat2Z.inj_succ; lia)).
  pose proof (IH (lo + 1)
                ltac:(intros i Hi; apply Hpt; rewrite Nat2Z.inj_succ; lia)).
  lia.
Qed.

Lemma zho_ind_sum_le1 : forall (g : Z -> bool) lo n,
  (forall i j, lo <= i < lo + Z.of_nat n -> lo <= j < lo + Z.of_nat n ->
     i <> j -> g i = false \/ g j = false) ->
  wsum (fun i => ind (g i)) lo n <= 1.
Proof.
  intros g lo n; revert lo; induction n as [|k IH]; intros lo Hpw;
    cbn [wsum]; [lia|].
  cbv beta.
  destruct (g lo) eqn:Eg.
  - assert (Ht0 : wsum (fun i => ind (g i)) (lo + 1) k = 0).
    { apply g6_wsum_zero. intros p Hp.
      destruct (Hpw lo p ltac:(rewrite Nat2Z.inj_succ; lia)
                  ltac:(rewrite Nat2Z.inj_succ; lia) ltac:(lia)) as [E|E];
        [congruence | rewrite E; reflexivity]. }
    rewrite Ht0. cbn [ind]. lia.
  - cbn [ind].
    pose proof (IH (lo + 1)
                  ltac:(intros i j Hi Hj Hne;
                        apply Hpw; try (rewrite Nat2Z.inj_succ); lia)).
    lia.
Qed.

Lemma zho_ind_member_ge1 : forall (g : Z -> bool) lo n p,
  lo <= p < lo + Z.of_nat n -> g p = true ->
  1 <= wsum (fun i => ind (g i)) lo n.
Proof.
  intros g lo n; revert lo; induction n as [|k IH]; intros lo p Hp Hg.
  - cbn [Z.of_nat] in Hp. lia.
  - rewrite Nat2Z.inj_succ in Hp. cbn [wsum]. cbv beta.
    assert (Hnn : 0 <= wsum (fun i => ind (g i)) (lo + 1) k).
    { apply wsum_nonneg. intros i _. destruct (g i); cbn [ind]; lia. }
    destruct (Z.eq_dec p lo) as [->|Hne].
    + rewrite Hg. cbn [ind]. lia.
    + pose proof (IH (lo + 1) p ltac:(lia) Hg).
      destruct (g lo); cbn [ind]; lia.
Qed.

(** ** The tree-description cap *)

(** every send item carries exactly one code-length symbol *)
Lemma zho_items_syms_len : forall l,
  length (items_syms l) = length l.
Proof.
  induction l as [|it l IH]; [reflexivity|].
  unfold items_syms in *. cbn [flat_map].
  rewrite length_app, IH.
  destruct it; reflexivity.
Qed.

(** the per-symbol counts over [0,19) sum to at most the stream length *)
Lemma zho_hid_sum_le : forall (l : list Z),
  wsum (fun sy => hid_zcount sy l) 0 19 <= Z.of_nat (length l).
Proof.
  induction l as [|z l IH].
  - cbn [length]. cbn [Z.of_nat].
    rewrite (g6_wsum_zero (fun sy => hid_zcount sy []) 0 19); [lia|].
    intros p _. unfold hid_zcount. reflexivity.
  - cbn [length]. rewrite Nat2Z.inj_succ.
    rewrite (wsum_ext (fun sy => hid_zcount sy (z :: l))
               (fun sy => ind (Z.eqb z sy) + hid_zcount sy l) 0 19).
    2:{ intros p _. unfold hid_zcount.
        cbn [count_occ].
        destruct (Z.eq_dec z p) as [E|Hne];
          destruct (Z.eqb_spec z p) as [E'|Hne']; try congruence;
          cbn [ind]; lia. }
    rewrite wsum_plus.
    assert (Hle1 : wsum (fun sy => ind (Z.eqb z sy)) 0 19 <= 1).
    { apply zho_ind_sum_le1.
      intros i j _ _ Hne.
      destruct (Z.eqb_spec z i) as [->|Hzi]; [right|left].
      - destruct (Z.eqb_spec i j); [congruence | reflexivity].
      - destruct (Z.eqb_spec z i); [congruence | reflexivity]. }
    lia.
Qed.

(** the amortized item-count bound: at most one item per scanned slot *)
Lemma zho_send_items_len : forall fuel t maxc n prev next count mc mn,
  0 <= count -> 3 <= mn -> n <= maxc + 1 ->
  Z.of_nat (length (send_items fuel t maxc n prev next count mc mn))
  <= (maxc + 1 - n) + count + 1.
Proof.
  induction fuel as [|f IH]; intros t maxc n prev next count mc mn Hc Hmn Hn.
  - cbn [send_items length]. cbn [Z.of_nat]. lia.
  - cbn [send_items]. cbv zeta.
    destruct (Z.ltb_spec maxc n) as [Hlt|Hge].
    + cbn [length]. cbn [Z.of_nat]. lia.
    + destruct ((count + 1 <? mc) && (next =? t_len t (n + 1)))%bool eqn:Erun.
      * (* the run continues *)
        pose proof (IH t maxc (n + 1) prev (t_len t (n + 1)) (count + 1)
                      mc mn ltac:(lia) Hmn ltac:(lia)).
        lia.
      * (* a flush, then the tail *)
        rewrite length_app, Nat2Z.inj_add.
        set (mc' := if Z.eqb (t_len t (n + 1)) 0 then 138
                    else if Z.eqb next (t_len t (n + 1)) then 6 else 7) in *.
        set (mn' := if Z.eqb (t_len t (n + 1)) 0 then 3
                    else if Z.eqb next (t_len t (n + 1)) then 3 else 4) in *.
        assert (Hmn' : 3 <= mn').
        { unfold mn'.
          destruct (Z.eqb (t_len t (n + 1)) 0); [lia|].
          destruct (Z.eqb next (t_len t (n + 1))); lia. }
        pose proof (IH t maxc (n + 1) next (t_len t (n + 1)) 0
                      mc' mn' ltac:(lia) Hmn' ltac:(lia)) as Hrec.
        assert (Hit : Z.of_nat (length
                 (if count + 1 <? mn then
                    repeat (CLit (Z.to_nat next)) (Z.to_nat (count + 1))
                  else if negb (next =? 0) then
                    (if negb (next =? prev)
                     then [CLit (Z.to_nat next);
                           CRep (Z.to_nat next) (Z.to_nat (count + 1 - 1))]
                     else [CRep (Z.to_nat next) (Z.to_nat (count + 1))])
                  else if count + 1 <=? 10 then [CZ3 (Z.to_nat (count + 1))]
                  else [CZ11 (Z.to_nat (count + 1))]))
                <= count + 1).
        { destruct (Z.ltb_spec (count + 1) mn) as [Hsh|Hlong].
          - rewrite repeat_length. lia.
          - destruct (negb (next =? 0)).
            + destruct (negb (next =? prev)); cbn [length]; lia.
            + destruct (count + 1 <=? 10); cbn [length]; lia. }
        lia.
Qed.

Lemma zho_wsum_scale : forall (c : Z) (f : Z -> Z) lo n,
  wsum (fun i => c * f i) lo n = c * wsum f lo n.
Proof.
  intros c f lo n; revert lo; induction n as [|k IH]; intro lo;
    cbn [wsum]; [lia|].
  cbv beta. rewrite IH. lia.
Qed.

(** extra_blbits is at most 7 (the landed range says 16; sharpen) *)
Definition zho_eblb_at (c : Z) : bool :=
  (0 <=? extra_blbits c) && (extra_blbits c <=? 7).

Lemma zho_eblb_all : forallb zho_eblb_at (zseq 19 0) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma zho_extra_blbits_le7 : forall c, 0 <= c < 19 ->
  0 <= extra_blbits c <= 7.
Proof.
  intros c Hc.
  pose proof (forallb_zseq' zho_eblb_at 19 19 c
                ltac:(vm_compute; reflexivity) zho_eblb_all Hc) as H.
  unfold zho_eblb_at in H.
  apply andb_true_iff in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. lia.
Qed.

(** the generic per-tree description bound: nothing about T is needed *)
Lemma zho_bldesc_bound : forall (T : Tree) (maxc : Z) (blt : Tree),
  (forall sy, 0 <= sy < 19 -> 0 <= t_len blt sy <= 7) ->
  -1 <= maxc ->
  wsum (fun sy => hid_zcount sy (items_syms (send_tree_items T maxc))
                  * (t_len blt sy + extra_blbits sy)) 0 19
  <= 14 * (maxc + 2).
Proof.
  intros T maxc blt Hbl Hmc.
  eapply Z.le_trans.
  { apply (zho_wsum_le_pt
             (fun sy => hid_zcount sy (items_syms (send_tree_items T maxc))
                        * (t_len blt sy + extra_blbits sy))
             (fun sy => 14 * hid_zcount sy
                          (items_syms (send_tree_items T maxc)))
             0 19).
    intros sy Hsy.
    change (Z.of_nat 19) with 19 in Hsy.
    pose proof (hid_nonneg sy (items_syms (send_tree_items T maxc))).
    pose proof (Hbl sy ltac:(lia)).
    pose proof (zho_extra_blbits_le7 sy ltac:(lia)).
    nia. }
  rewrite zho_wsum_scale.
  eapply Z.le_trans.
  { apply Z.mul_le_mono_nonneg_l; [lia|].
    apply zho_hid_sum_le. }
  rewrite zho_items_syms_len.
  unfold send_tree_items.
  destruct (Z.eqb (t_len T 0) 0).
  - eapply Z.le_trans;
      [apply Z.mul_le_mono_nonneg_l;
        [lia | apply zho_send_items_len; lia] | lia].
  - eapply Z.le_trans;
      [apply Z.mul_le_mono_nonneg_l;
        [lia | apply zho_send_items_len; lia] | lia].
Qed.

Lemma zho_bl_cap : forall ts toks,
  ts_optlen ts = 0 -> ts_statlen ts = 0 ->
  (forall b, b < 0 \/ 15 < b -> ts_blcount ts b = 0) ->
  FreqInv toks ts -> cEnc toks ->
  Z.of_nat (length toks) <= 16383 ->
  (forall v, 0 <= v < 19 -> t_freq (ts_trees ts TK_BL) v = 0) ->
  (forall i, 0 <= t_len (ts_trees ts TK_L) i) ->
  (forall i, 0 <= t_len (ts_trees ts TK_D) i) ->
  (14 + 3 * (S2M ts + 1)) + zho_bldesc ts TK_L + zho_bldesc ts TK_D
  <= 4551.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZHOCaseB ()) [] "#+j@p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p'2p'3g0000S10g001KS11g001kS12O1g003FS13g003`S14g004>S15f1!sB$5]S16O3Q13Q!sB$6;S17f2O1Q!s=%4g007[g0085S18f0Q16O2Q18g008QS19g008oS1:Q!s%$g009TS1;O1O1S1<O1S1=O1S1>f0O2O2S1?!t7+:9S1@f5f1O2!t9$S1ApB1000i201bpB1120S1Bg00;Yf3f4O2g00<jf4!u,$>DS1Cg00>`S1Dg00?@S1EQ12f5O!u2$9Q!ta'!s%:!te$FO1!s$3S1GO!ta$4g00?`S1HQ1CQ16f0O2S1IQ!uz%9!ue+@;S1JQ1JQ!uk'KO1S1LO1S1MO1S1NO2O2!uk+@`S1Og00B<S1Pf9g00CZS1QO2!u}-R!u}'11v!u}$1Q14!tS%g00E5S1SQ!sc&FPS1TO2!v{%i221i!sW$2!sW+Q!sR%:g00GjS1U!sR'!sM%g00IDf:f9f8f7f6f5f4f3f2f1f0O;g00JaS1V!sr$4Q!s/,H!uD%Q15g00K;S1W!s4$0g00KXS1Xg00M;S1YQ1UQ1YQ1Tf<O2O2O1S1ZO3S1[O1f1O3!so-7Q!s;$0!s;&!w8%!x0+!vy,\!s,%]!vK%Cf1g00N[S1^!sT$!sN,_!s6'!s%%\!xL+2S1`O2S1aO2S1b!t;'IQ1Cf0Q1`!za%c!tS-_g00O8S1d!uY%Q!u8%e!tM$Q1e!t6'!x]$fO1S1g!x]%!sg+6g00OUS1hQ1[Q1TO2S1i!sd&i!uZ'J!zU-JQ!yW%j!zL'kO1S1l!s2%m!t'3Q!s~&UO2S1n!s~&nQ!sO-!w#%SQ1P!tO,og00Q5S1p!tR';O1!sW%!w:+G!tM'q!wo0!sn+!t?$rQ1p!t=$!si/!sW'4!vy0hQ!y<'Q1XQ!y2/=!y2'sO3S1t!tq&u!u7+!{+,!si<>!si%O3S1v!sf&wf!x[$x!v1&xQ1>!{]&000!|2'!tt7t!uR&y!tO8v!sD&z!t,%{!t,&{!t,>!se/!uT'|!};/!sO:!t6$}!sO2g00QRS1~!wM'Q!#5C$Hg00RcS20Q12g00SDS21Q1oQ1rO2f;!|d0!t1%og00T]S22O2S23!u<%23!u<&!sQ'p!s%+g00V<S24!sz%!sx$!s\%p!{g'<O1S25O1S26g00WQS27!yd'!}J%28!sT$e!yC/O2O2g00WnS29Q14Q27g00YHS2:f0g00ZlS2;g00\PS2<Q1|Q!y+$1!tF&!vG+QO2S2=f0!sr$^6S2>f0!~I$2?O2i232sypB0123!}C%_XS2@Q!s%Xg00`7S2A!#3U'1S2BO1S2CO1S2DO1!s$9S2EO3O2Q!u['Q2:f0Q2;Q2<Q1}Q!z%$1O2Q2?O2!tx+Q!s[&1pf1!w''!vk,FO1S2GO2S2H!wv/24g00`VS2Ig00b8S2J!xl%SQ2IQ!x[%KO2S2Lf0!xb$f0!s\$L!#6,0jO1S2M!u2'N!wp'!s$Ci242SL!u7$4O2i252O!s4%5O2Q!#9=?Q1t!#8a6t!#8a,!#7R$!#7@/Q!#7;+sO3S2O!{,&OQ!#7'4!yQ$!s1$uQ!#6D6y!sD&y!#697|!z/$u!#5>8!sL+}!sL$y!#5dI!#4W%2PO!#5?M?!w0$1S2QO3S2R!si&Sf!{T$T!uv&T!#5BK!#4|%2U!tR72R!sD&V!t,%W!t,&W!#5BFw!#57?z!sD4~Q2=O1Q1HQ20Q12Q21!w<$}O2f<!#4m5|!{3&X!tb&X!#4h;Q24!sp%!sn$!sW%pQ26!}=$8!s2$O!#4A2!}_9wQ!wr$!#4,0vQ1Q!#B1$Q!#3}+Y!}}6!sy8zQ!wA$!~Z$!s[8!~;2!}|$J!u@%!}~$Z!}~1ZQ!}dM!}^'!}X%!vT0!v<-g00cZS2[f<!#Gz%!vE+g00diS2\f<!zD$O2Q!s2%!yb&9!#@a0JQ!#@Q$!#5i+]O2f0!~o<2R!~o6!s;$!~oH!|-%^!y4&^!~o8hQ!|O+_!sO&_!~z8h!{q,`!sO&`!#3,62S!v[$_!#3,@2V!sL$`!#Ak`@!wK$1S2aO3S2b!u>&cO!#3RMA!si%O3S2d!sf&e!~H%f!u\&f!#3OJ2b!v>&g!tO72d!sD&h!t,%!#F}%2i!#AkH!uT+j!#AkA!tT+k!#3e5!#5#%!#Af&!#3m+2SQ2VO2f>!#3m42S!#3m%l!u$&l!#3m?!sp$!sn$!sW%!#3m1^!#3mG2jQ!x5$!#3m/2b!#@t%m!#3p1n!#3pI2kQ!wb$1O2Q!s[9!#3p8>!#3p'o!#3p0o!#3pU!~H:bO1f2!~H3b!#Ot3]f!w?$Cf2!#Nf%!s?$!~^;!{}$p!w}&p!~^72c!sD&c!~S72g!sD&g!~H8j!u{$c!~HBk!sL$g!~HI!};+qO!}{NB!w%$1S2rO3S2s!si&t!|w%!#A%%2u!}~L!}`'v!tR72s!sD&!#Mr$2!#Mr%2x!}~F2e!}s?2h!#>O6m!}`3jQ2kO2f?!}`6j!}`&!#CN%2y!}`AjQ2k!sn$!sW%!}`2p!}`IeQ!wr$!}`1d!#>O6z!}]KhQ!wA$!}]$!s[71pf2Q2G!uP1!}d+?!}d+{!}d1{!}dT!vS0!v;0[f@!#>I2Q2\f@!#>D,@!#>D&!#={,!~P/sO1f4!~P3s!~P64!u;%4!~P$S2|O!~SA!{j$}!xp&}!#>3:!|3'~!sO&~!#>3:!{U&3!vi%Q30!~i8t!v4$~!~iBwQ1p!sh$!#>3^C!w5$1S31O3S32!u>%33O!#36MD!si%O3S34!sf&5!~+$36!u\&6!#33J32!v>&7!tO734!sD&8!t,%9!t,&9!#>3H!uT+:!#>3A!tT+;!#>39s!#>37tQ2wO2fA!#3Q5t!#3Q$3<!u$&<!#3Q@tQ2w!sn$!sW%!|<2}!#3QG3:Q!x5$!#3Q/32!#>3$3=!#3T03>!#3TI3;Q!wb$1O2Q!s[81pf4!#3T<A!#3T&3?!#3T/3?!#3TM!{l-5Q32O1f5!~W2!s;$1!~W25!t>%5!~W%3@O!}T0!#f|$a!s;0!~f-!|,%A!x,&A!~f73!#^1%33!~[737!sD&7!~P73:!u|$3!~PA3;!sL$7!~PI!}C+BO!~'NE!w&$!ud$C!sf$!|y%D!u4&D!~$L!}b'E!tL73C!sD$!t&%F!t&&F!}}F35!}r?38!}g63!#U[23:Q3;O2fB!}_53:!}_&G!tb&G!}_@!sp$!sn$!sW%!}_13A!}_I5Q!wi$!}_14!#>253H!}\K8Q!w>$!}\$H!}\95!}\=B!}\+I!#o{'!uG$I!}\L!vK0!#>&1D!#>&6D!#>&,D!#>&2!~K+CO1f7!~K2!{0;F!t'$1S3JO3S3K!#>^,!~p'8!uR%8!~p&LO!~p14O2S3MQ!#>a'!~s5!t$$N!yA&N!#>[93K!}>&!#b&%3O!#>[93K!|A&P!sO&P!#q&9!sx+Q!w\$O!#3<@!sW&!t$$R!sW$P!#>q`G!vw'SO3S3T!tZ&!#`~7!si;H!si%O3S3V!sf&W!~k%!#_d%3X!#3oKT!uR&Y!tO73V!sD&Z!t,%[!t,&[!#>qI!uT'\!#>qB!tT']!#>q83K!#>q63QQ3RO2fE!#485Q!#48%!#\_%3^!#48@QQ3R!sn$!sW%!#481N!#48H\Q3U!#483T!#>q%_!#4;1`!#4;J]Q!wb$1O2Q!s[81pf8!#4;<E!#4;'a!#I2,pQ3a!#4;M!#>Z-T!#>o,!~h'!#Dx$f9!~h&bO!~h15O2S3cQ!#>r1!~h/!{q$d!wq&d!#>]7U!sD&U!#>]7Y!sD&Y!#>]7\!uh$U!#>]A]!sL$Y!#>]I!}/'eO!}oNI!vp$!}o$f!#>],!#X$%3g!}lL!}N'h!tL73f!#>],!#`i%3!#`iF3W!#>]?Z!#>]6_!}K3\Q3]O2fF!}K6\!}K&j!tb&j!}KA\Q3]!sn$!sW%!}K2d!}KIWQ!wi$!}K1V!#>]6k!}HKZQ!w>$!}H$k!}H99!}H=F!}H+l!#G{,pQ3l!}HJ!vI0!#>[1H!#>[6H!#>[,H!#>[87Q3f!#>[,!~7'!#N/$f<!~7&mO!~718O2Q!#>61!#xQ-!{b1J!t_$1S3nO3S3o!xq&o!#>59!|P+!sU%p!||&q!s]&q!#>C:p!|#&r!sO&r!#>C:!sx's!wB$q!#>CD!t$'t!sW$r!#>C`K!v''uO3S3!#yo%3wO!#3RML!si%O3S3x!sf&y!~Q%z!ur&z!#3UK!#yl%3{!tO73x!sD&|!t,%!#Zm%3}!#>CI!uT'~!#>CB!tT&40!#>C9p!#>C7sQ3tO2fI!#3v5s!#3v$4!#HT$Q41!#3v@sQ3t!sn$!sW%!#3v1o!#3vH~Q!x5$!#3v0!#z2$S4!#3y143!#3yI40Q!wb$1O2Q!s[81pf<!#3y<I!#3y&44!#I+,pQ44!#3yK!~s-=!sh%=!~s%45!sE06f9O2Q!#>A1!#>%-uO3S4!#]p%46!#>%7w!yw&w!#>%7!$7G%3{!#>%7~!wr$w!~,A4!#Y+${!#>%I!|m&4!#_<7!}U;M!vX$1O3S48!#>%+4!#_[%49!}RL!}4&4:!tL748!#>%+4;!t&&;!#>%Fy!#>%?!$:l4~Q4!}14~Q40O2fJ!}16~!}1&!#`A%4!#`A@!sp$!sn$4!#`A546!}1IyQ47!}14x!#>%54=!#>%J|Q!w>$!}-$=!}-9=!}-=J!}-+>!#GJ,pQ4>!}-H!vG0!#>#1L!#>#6L!#>#,L!#>#2!}u'?!tW%?!}u&?O!}u1<O2Q!#>#1!#=j<!u;%1S4@O3S4!#`n%4A!#=jB!sU%B!|e&C!s]&C!#=j94B!{h&!#_+%4D!#=j9!sx+E!w'$C!#=jC!t$+F!sW$D!#=j`O!v''GO3S4!#BS$S4IO!#3;MP!si%O3S4J!sf&K!~:%L!ur&L!#3>J4!#Cp$S4M!tO74J!sD&N!t,%!#YS%4O!#=jH!uT+P!#=jA!tT+Q!#=j84B!#=j64EQ4FO2fM!#3_44E!#3_%R!u$&R!#3_?!sp$!sn$!sW%!#3_1!#bAH4PQ!x5$!#3_/4H!#=j%S!#3b1T!#=jJQQ!wb$1O2Q!s[81pf@!#3b<M!#3b'U!#Hu,pQ4U!#3bI!~R-=O2Q!#=^1!~R-!{6%V!w6&V!~;74I!sD&I!}z74M!sD&M!}o74P!u,$I!#=IAQ!sL$M!}YI!|L+WO!}4NQ!v9$!}4$X!#=I,!#VZ%4Y!}1L!|k'Z!tL74X!#=I,!#_7%4!#_7F4K!|{?4N!#=I6S!|h3PQ4QO2fN!|h6P!|h&\!tb&\!|hAPQ4Q!sn$!sW%!|h2V!|hIKQ!wi$!|h1J!#=I6]!|eKNQ!w>$!|e$]!|e9A!|e=N!|e+^!#Fg,pQ4^!|eF!vE0!#=G1P!#=G6P!#=G,P!#=G86f?O2Q!#==1!#=$<R!t'$1S4_O3S4!$@k%4`!#=$C!sU$a!|D&b!s]&b!#=$:a!{G&!$6o%4c!#=$:!sx'd!vb$b!#=$D!t$'e!sW$c!#=$`S!v''fO3S4g!tZ&!#^r7!si;!we$!~r%i!sf&j!}q%k!ur&k!~uLg!uR&l!tO74i!sD&m!t,%!$a0%4n!#=$I!uT'o!#=$B!tT'p!#=$9a!#=$7dQ4eO2fQ!#3>5d!#3>%!#Z:%4q!#3>@dQ4e!sn$!sW%!#3>1`!#3>HoQ4h!#3>3g!#=$%r!#3A1s!#3AJpQ!wb$1O2Q!s[81pfD!#3A<Q!#3A'tf@!v&$f@!uJ$t!#3AG!#<i7!zw$!$>3%4u!#<i7h!sD&h!#<i7!$Ff%4l!#<i7o!tn$h!#<iA!x%$4l!#<iI!|5'!$?W7!|u;U!u|$1S4wO3S4x!#<l,!$>=%4y!|uL!|W'z!tO74x!#<l,!#VI%4!$fjF4!$Kr?4m!#<l6r!|T3oQ4pO2fR!|T6o!|T&|!tb&|!|TAoQ4p!sn$!sW%!|T2u!|TIjQ4v!|T4i!#<l6}!|QKmQ!w>$!|Q$}!|Q9E!|Q=R!|Q+~f!#P\$fA!uG$~!|QD!vC0!#<j1T!#<j6T!#<j,T!#<j8!}@/wO3S5!$>v%50!#<>B!{E2V!tE$1S51O3S5!$;O%53!st&3!#<U95!$;O%5!#w_$Q54!#<U9!sx+5Q1p!sv$!#<UA!t$+6!sW$4!#<U`W!uT'7O3S5!#^+$S59O!~^NX!si%O3S5:!sf&;!}Z$5!#\/%5<!~^K5!#^Q$S5=!tO75:!sD&>!t,%!#X\$Q5?!#<UH!uT+@!#<UA!tT+A!#<U852!#<U655Q56O2fU!#3#455!#3#$5B!u$&B!#3#?!sp$!sn$!sW%!{z1!{=+51O3!#32G5@Q!x@$!#32/58!#<`$5C!#3505D!#35I5AQ!wm$1O2Q!s[81pfH!#35<U!#35&5Ef!#[c$fD!{7$E!#35E!v}-5!#el%59!}@75!#I~$Q5=!}575@!t@$9!}&A5A!sL$=!|wI!{j+FO!|RNYO!|R+G!#</+5H!u4&H!|OL!|1'!#]Q75G!#</+5J!t&&J!|LF5;!|A?5>!|665C!|-3@Q5AO2fV!|-6@!|-&K!tb&K!|-A@Q5A!sn$!sW%!|-;7!|-K;Q!wt$!|-1:!#<:55L!|'K>Q5!#\e&!s[81pfI!|'=V!|'+MfE!v2$fE!zC$M!|'B!vL0!#<81X!#<86X!#<8,X!#Q|9!yo$!zU%S5!$=J%5N!#;?9!{H;Z!tB$1S5OO3S5!#S7$S5Q!st&Q!#;d:!#Sl$S5R!uJ$h!s7'!#;lD!t0'S!vV$Q!#;l`[!u3'TO3S5U!tb&VO!~@N\!si%O3S5W!sf&X!}?%!#]:%5!#]:K5U!uR&!#]:75W!sD&[!t,%!#[Y%5\!#;lI!uT']!#;lB!tT'^!#;l9P!#;l7RQ5SO2fY!~d6R!~d&!$r^%5_!~dARQ5S!sn$!sW%!~d;O!~dK]Q!x@$!~d1U!#;l%`!~g2a!~gK^Q5!#]i&!s[81pfL!~g=Y!~g+bf!#8[$fH!{7$b!~gD!#;L-Z!vp&Z!#;L7]!sx$V!#;LA^!sL$Z!#;LI!{J'!$uZO]O!|2+d!#;L,!%=5%5e!|/L!{i'f!tL75d!#;L,!$<m%5g!#;LFX!#;L?[!#;L6`!{f3]Q5^O2fZ!{f6]!{f&!#Ul%5h!{fA]Q5^!sn$!sW%!{f;T!{fKXQ5!$uA35W!#;L6i!{cK[Q!wI$!{c$i!{c9M!{c=Z!{c+jf!#nc$fI!zC$j!{c@!vJ0!#;J1\!#;J6\!#;J,\!#;J>!$qF%5!#au%5k!#:T9!{F;^!tB$1S5lO3S5m!|1&nQ!#:y%m!#:yIm!tU&o!s_-U!s_;!#;%J_O2S5p!}5'q!tj&rO!}uN`O!}u+s!}u-t!vL&t!}uLq!uW&!%Dd75s!}u-v!t&&v!#:{I!uN'w!#:{B!tQ'x!#:{9m!#:{7nQ5oO2f]!~;6n!~;&!#^R%5!$ui@!sp$!sn$5!$ui5!~;,l!~;KwQ!x:$!~;1q!~;7!$utJ5xQ5!%CG&5!$ut9P!~;=]!~;+{f!$%W$fL!~;$!$ut@Q5p!z8$YQ1U!u/$10g00f?S5|Q!%V/$`O2S5}O1!wB'DQ5}O1O2g00fdS5~g00gDS60O1Q11Q60O1g00h0S61Q1!%W2$hNS62!s3+lS63g00iPS64!s;'j;S65g00jZS66Q66g00k:S67g00kZS68Q!sQ&Q65Q!sG$Q!sB$l>S69!%V7$liS6:!vs$8O2S6;g00mLS6<Q!s<%1!%DP'kO1S6=O1O1S6>O2S6?O4g00n3S6@O7Q!t:9Q!t5$Q6?Q6<Q6?O4Q6@O7O7g00nS!sW,7O2S6Ag00o5f0f2g00ogS6Bg010AS6Cg010aS6DO2Q13Q!s6$1Af0f2O2Q6DO3dg011m!t}$6f1O3O4S6Ei264__ffpB2126i278__varmap!s8$7i285__wit!s5$8!y0&28Q6>!|$%6>!s1$O2f0i297__arith!sT$9i2:4cstr!s4$:!sb+g012LS6FQ1T!{H%CQ!s3&!sq&Q!y4+aO2S6G!y4/6!%[f$5~Q!y&/Q!x}&Q!xx&Q63!w/9!wF@!x:+!}V$S6HQ!xP,!x;$I!wa&!snBI!s^$!sS'O7Q6AQ6E!w%%!vu%!vl0!t@&!t2$!s6$>!#3s%f0!vf%S6J!va0!sW&g013jS6K!vf/!s3%!t}&L!vi/bO2S6M!vi0M!|w%15MS6NQ1!#I7$S6OQ18!sI$_O2S6P!sW'!tl$!s?%^!sS,Q!#7l&S6!%^x%S6S!sY'!sg$Tg0165S6Ug016QS6V!sc%f1O3pB0000i2;2HapB012;S6WQ6TQ6U!si&!t-,pB1!sF$X!xjE!wc>g0175S6Y!x^1KO1S6ZO2S6[g017XS6\!}G'HO3O3g018;S6]g018bS6^!sd-!uY$_g019ES6`Q1=O1O3S6a!y@+!xi;8Q27Q6Zg019cS6bQ6>!#>P/6Q!xn,i2<8__sat28!sk%<i2=!s8'!sw%=!y7'!s}&Q6b!|c+!#?O/!x%$!yJ+S6c!xp$:@S6dQ1Tfd!%b^$f`O6!#;Z0h!#>t%dO!#ix%6e!x~%6e!t7'O!#91&!#>`'8f0!sC/S6fQ!#>]1!s{%fO2S6g!#?k+6!#Gz%6h!ty,!xv'i2>1x!x{$>!t;'!%iL%Q1@Q6gf!{q$6O3!yM-0!ww$fg01;\S6i!sU'OQ1Pf!$`l+!s\$!|/$f2!ug,gO2S6j!uj&k!zL-!t''!#Eq&!vM8e!vM+l!vM&l!vM6!v65!t@&!v+%m!v+&m!v+5!v#=j!v#>Q!uz2g!uzBh!u<&!ut;Q1!#I:9!$/b,f5O!#ix3!#@87!#F10f6!|_%n!tO$Q1hQ!s1&!#AU26n!#AU56o!#AUI!sg&U!t1,U!t1+!sk9!#K716k!xN&k!xNH!vv%jO2S6p!xX-!$'_%6q!xXOp!xXNj!xXBkO2S6r!x[B!zr;r!u@-s!u@&s!u@Or!u@Nk!u@Bl!zr@!zpH9!zpY:!zp%t!zp,t!zp9t!zp7u!zpNt!zp,t!zp0u!zp>!zM=m!vQ&!x0%!#Nk%6v!x0N!sn%n!w^-!x7En!x7BoO2S6w!x:@!y`5w!tONo!tOBp!y`>!y^H=!y^Y>!y^%x!y^,x!y^9!$Y/66y!y^Nx!y^,x!y^0y!y^@!xh5q!xhPr!w?Bs!w??!#FW'pO2S6z!#FW/z!u4%N!#@z1{Q!#FL'!#G\,8!s6$c!t3'S6|!s/'}!#Ea%!#F1$!sY&!#F6+!#F0&~!#F00c!|40;S70f1f@O1Q6|!#K}x;Q!#Q?2!#Q7$71O2S72!#KzG72!#Q21!#KzA28Q7!#6E%7!#Nu&!#F,&!#Eg,<!#Es0!#PK'FQ1U!wD%C!s3'!#Ob3qO2S73!xF/73!xF%{Q6}Q6~Q!vx$A!vx%!#M9%!tE=!#M|&6K!tJ/!s3%!#L:$74!tM/rO2S75!tM05!tM%OQ6SQ6WQ6X!tY2D!tY$f4fEO1Q6R!#Ko_Q!#Kj%[Q!#KR$72!#KR%Q6]Q!#J}LQ6bQ71!#Jx=?!#Jf&!w}%?!vd5i2@!sJ'8!s8$@!sP-!#K84U!#K8;!w<$S76O2Q6dQ1UfD!#K3%4!#K38U!$,@$UO2S77!}`%77!yR,O!#K39!sC&S78!#;+6UfFO2S79Q!#bt'7:!{-&:!tt,!#;/C79!#5>;78!#5>2F!u;&;!#5A:UfGO2S7!%l/$S7=O!#K+OU!$#[$!sa$!#TS%7>!vF6!v/5!t@&!u}%!$6^%7?!u}O<!u}N!$-M$S7@!u}=H!u?&O!#K/^E!#<]XFO1O3S7A!#<]'!s1&!#<]27A!#<]57B!#<]L7AQ!#<]&!s1&!t1&!sk9!#K/17=!xQ&=!xQH!vv%JO2S7!%Ji,7!$kg%7D!x[OC!x[NJ!t;+!xX9KO2S7E!x[B!zu;E!u@-!%M'%7F!u@OE!u@NK!u@BL!zr@!zpHI!zpYJ!zp%G!zp,G!zp9G!zp7H!zpNG!zp,G!zp0H!#DO?!zM;M!vQ&!x0%!$h`%7I!x0N!sn%N!#EE=!x75N!x7BOO2S7J!x:@!y`5J!tONO!tOBP!y`>!y^HM!y^YN!y^%K!y^,K!y^9K!y^7L!y^NK!y^,K!y^0LO!#K/NUfQ!xhPR!w?BS!w?@P!$f{%g01<5S7MQ1hfQ!vJ&4!t,&QO2Q7Mg01=QS7N!&HS%3S7Og01?0S7PQ7MQ7MO2S7Qg01?PS7RQ1QQ1W!s?%!sT%SQ7RQ1TQ1d!s</TfTO3O3!ws$Pf0!va%!tU%1!vn&!tU$2!tU'Q7OQ7Q!sr$QQ!s{&UQ7Tf4!sn+YQ1Q!#w7'1@nS7Ug01BLg01Bcg01CCS7VO1Q2@Q2A!xV%W!tL&QO2Q6bQ7!$3H,S7XO!w5$6BQ7P!yo%O2S7Yg01DaS7Z!s9%f0g01EAS7[g01FaS7\!{9,1pQ!&R3$!{@+f0!{0219Q1\O1S7]O2Q!s'$6ZO!%cG$2O4S7^O2Q13Q7YQ!t?'Q7UQ!u-$!ug%Q!w:1Q7N!zS$!s;6!$,;%Q1h!s0+!s:$QO2O3S7_O3!wp2Q7_O3f\O3O3S7`!{L,!s1'P!s1$!se&a!se&U!se-!s:$`O3O3O2S7!&#Y$Q7XO3S7cQ7[Q!vJ4Q7b!vK-Q7c!vL2!vD3Q7bO2O4Q7^O3e!vF&1Xf\O1!s9$S7deQ7!#3R$?g01H:S7e!}%&!tz1f6O3S7f!vV2f;O3S7g!{#3!s<$hf_O3S7iO3S7jO3S7k!#8G$l!t-$3Q14f0!}O$i2A1z!~f$AS7mQ!tO,!$l7$7nQ!s<0i!s<%o!s</f_!~E$7mf@!}:$2Q7og01HXS7pQ1TQ7h!sH$4O6Q7nQ7p!y,$g!sr%!s;$l!s;$UQ7f!tE%4O6!uz'!ud-!uz$qQ7kO3!t>%!so%qQ!uR$!sZ$Aei2B2Hb!uF$B!s+$0Q1BQ6BQ14!zX+f3!xY/r!{%%14f2Q7rO3S7seQ7s!sZ&1hf!$OW%7t!sO+8Q7tO3S7ueQ7u!sO,`!zu$S7v!sO+>Q7vO3S7weQ7w!#RF'p+01RO2S7x!#RI/xO1!#Y8/!#Nz%y!#Y80!#SN%8Q16Q76!#6<&S7z!s/'{!#Y83U!#Y857|!#Y8/!sp,pB!#Y8$}!#So-!#Ln-f!%R^$S7~!tV%7~!#VZ-!#Vm&1!$L4%1N!#Vc%S80fO!sk,h!#8K%!u@$hf!$hd%81!sr,f5fW!#U3$8fXO1Q7z!#Zi~!#Zi$NO2S8!#Z\H8!#Z\K80!#ZD/!#UE%i2C2H!wT%Ci2D1H!s1$D!|O%n20010!s#$12!s/&!#Uv-!#Uj4i2E7heq_mcL!s7$Ei2F!s7&D!s7$Fi2G!s7%bi!s7$G!ws,6FQ1Q!x-%C!s3'!#[b&!|I24!|I-83!{O+3Q83O3S84eQ84!{x,;!xE&5!sO+9Q85O3S86eQ86!sO,!${P%87!sO+?Q87O3S88eQ88!|I0SO2S89!|I/89!#@`$yQ7{Q7|Q!z{>!$x-%8:!z9%8:!z{4!#]K&19!&TS$8!%D#%8!%D#&S8<f!}H'8!}C'hfj!t$&!#P2,S8>f5!z{$!{+$Y!{+~!$/^,8;O2S8?!{+I?!$/^J8<!{+7!z~%!zya!zn%!zc%!zX0!#au-!z],!s3%!#au$8@!z`55!z`/A!yf+4Q8AO3S8BeQ8B!z7,!#[F%8C!sO+:Q8CO3S8DeQ8D!sO,!&B3%8E!sO+@Q8EO3S8FeQ8F!z`0!sO$!$5Y/8G!z`5NQ1_!ws$!#8/+!z&%!$1g,!x:%H!#85'8I!s/%!#82/8;!#8,2!#8&/!se,!#8&$!|&98=O2Q8>!#b:/1!%ka/!so$S8Jf!$32'hfl!#7m0!$GM%!#7j-[!{d'\O1Q8If;f]!{mJ!#f$M8!#f$/!$2J$_Q6`!}x$O3!#f8B8J!#es+H!#eO%91!s8$H!{Tmi2I!t&'!sJ%I!t0-!{l8!#fe1Q!#fe;!|+$S8K!#fe%Qf7!#fe%3!#fe8Qf7O!&0<%8L!#5`%L!#8U+O!#fe9!sC&S8M!#Vb6Qf9O2S8N!s~$f!t_$!%Fw%8O!tt,!#VeC8N!#Pt;8MQ6iQ1R!#P[1Qf:O2S8!$^L$S8QO!#fIOQ!%ZS$!sa$R!v&&R!v&6!uk5!t@&!ua%S!ua&S!uaOP!uaC!#SW,:!t;+!#SW6Qf;!u<&O!#fF^c!#WtXdO1O3S8T!#Wt'!s1&!#Wt28!%wV$!#Wt08U!#WtL8!%#r$!t1'!#Wt+!sk9!#fF18Q!xN&Q!xNH!vv%=O2S8V!xX-!&`f%8W!xXOV!xXN=!xXB>O2S8X!x[B!zr;X!u@-!$j6%8Y!u@OX!u@N>!u@B?!zr@!zpHg!zpYh!zp%Z!zp,Z!zp9Z!zp7[!zpNZ!zp,Z!zp0[!zp>!zM=@!vQ&!x0%!$n9%8\!x0N!sn%A!#`\=!x75A!x7BBO2S8]!x:@!y`5]!tONB!tOBC!y`>!y^Hk!y^Yl!y^%^!y^,^!y^9^!y^7_!y^N^!y^,^!y^0_O!#fFNQfD!xhPE!u-$S8`!wB=F!wB?7e!#aT-fB!#_?7fC!#bc-B!#_=AS8afCO2S8bO4S8cQ7Y!xPDf0O3S8d!xNQf!xI$e!xI,e!xI9e!xI7f!xINe!xI,e!xI0f!xI:i2J1p!s@$J!w#$MQ1Pf!&FQ$!s3$!v+9f!%f2/S8gO2S8h!td7f1Q1h!wp9E!wp/D!wpBfEO2S8!%F2%8j!vX4!%AD68k!vXNi!vX,!#\1&!%K&%S8mQ!sq9!v^$K1t!s@$K!v^0!{P$n!va0!v?9!|$&!uM$oQ!uP'S8!vD%S!#d5%!uJ,q!uJ?8mQ!sG9!%YW&!ts1U!xS2!tp/!tO'Q8!$|=18r!vtIf1Q!v`'Q!sZ9!tc014Q1h!z8'14!vUD8of1!t+@!w1<!xJ$s!tkKA!tk0U!tkKQ1h!xE+t!tvS8s!uRB!tk,6BQ7MQ8nO!#pL$MQ8nQ8nO3!u+,!uh'u!s6$3!#kv%hf!&/N%8vO3!sr%S8w!s\+!#mL2FO3S8x!#jf2KO3S8y!#mL2!s<$zfoO3S8{O3S8|O3S8}!t=&~Q!t5/8|!s=%90!s=1{!s=&1!s=/fo!s<&2Q8w!#YF%92O2Q91g01J1S93Q1TQ8z!sO%4O6Q90Q93Q1QQ8y!s{&4O6Q8~!s<$UQ8x!tP&4O6!ul'!uV-FO3S94Q8}O3!xi%!sr%!s9$!s\+3Q14Q8uQ92O3e!#:i+!$7<&g01KJ!s7$!vo$!#;V$UQ1QO3S95g01M;!s9'4Q14p-!#vg$MWS96g01N!s8%Q96Q96Q6Un0112J0003100!#V0'Q96!s?$A0003001012J!s'$i2L1e!xM$Lg01N!th$0O6Q!t&$O5Q96f0O2pB212Di2M1E!sR$MQ6iQ95O1e!uY-1h!&Q$%!u`$S97eQ97!wb&8v!{|0!#8{1E!#;sGf!$/0'!s0&S98!#851f!$/1699!|03S9:!t4:!$9t$!sz$!s]5!|g0g01OTS9;Q8oQ8tQ8`f7O4Q1Cg01Q3S9<!#b-$8!${v%9:!t7$6!tx$hfF!u@&_!ug%!#@T$Q9;Q7;Q1hf!$zN%9=Q!$>]$QO2f8!t+$Q!t#'9!%FJ%!vI:!%wT$Q1hf!&jH%9>!vI3!%uM%9?!vL0!uj3!u,0r!s|&!u,1!#BU1F!#=c8G!#=c-F!#BUB9@fGO2S9AO4S9BQ7Y!#YB0!#Al&0O3!xx&!&#b%9!&#b/!#aq&I!sK&!$:u%9!&#^&S9Ei2N4HmcLpB112N!ur$J!zr&98!t4$!%$\,!s[&FQ9E!sV-A!t:,9!&6S$!sa$!sS&Gf!#dW$DQ1hQ9!$>r$g01QQS9HQ9@!{1%!#^z&!uW3Q9B!uX+!$5^%9I!uX7!%}]%9!%I>%9J!tN+K!tx%eQ1XfrO1fE!t9;!sF%!t=+!&$6%9L!t='!sp+fyO1Q9Gg01RlS9M!~19G!#D-/9NO2S9O!zl;!wf%Q9D!zb3I!zb&P!~02Q!~05RO2S9S!t0>!{v&!$^H/!so7T!tO&!uI3Q1!&~l/O2S9U!|+'9Q1:Q!$}o%9VO2S9WO2S9X!sF-FO1S9YO2S9ZO2S9[Q2]g01SNS9\Q9SQ9XQ9TQ9ZQ9\Q9OQ9UQ9RQ9W!|k3G!|k9HO1Q9N!#G<6HO2O4S9]!|Q-_Q8!&Sh%8!&Sh/CQ1_!%6Y,!s?$i2O4Hmb!'Vx$O!|,&!sS+!&f\$fG!sS&S9^!{S,!t:'!#RW'9]O3S9!%CU%9_!tH4!%@`+!ss&`!tC%!zx$sO1fF!zx,!%v5/fsO1O3S9a!t%&a!t%'!sh+f~O1Q9^!#qu/9P!#qn$9bO!#pt&HQ9bO3S9ceQ9c!#qE+!%J[%9d!sO+NQ9dO3S9eeQ9e!sO,!&F^%9f!sO+TQ9fO3S9geQ9g!#qn/hO2S9h!#qn-9h!zQ$!#qn4!#k<+9i!$'#0!#tX%8Q16Q8K!#77&S9j!s/'k!$'#3Q!$'#59l!#q{0!sp+!v]$;S9m!#{&;~!v:&n!tV%9n!$[>'!~n2S!#8@19UO2fg!so+p+01!$L[$S9o!uJ&!s;$!&7?$!s|$f5fQ!#r@&RO1Q9jf;fSO1Q7zp-0!s%/!wV$!s%0g01T3S9pQ60g01TSS9qg01U?S9rQ14Q2AO2S9sg01UhS9tg01VTS9uQ14Q9sQ!sJ&DO2O3g01W=S9!%oz$!#s^%O3!%3C+1WiS9w!s_$!s+3g01XGS9xQ14f5O2S9yf6!#t9&O4f6Q!sA%3O2S9z!s7%!sc$!sI&!sG+4O2S9{O4O4f1!t41!sE$!|J$|!t%3!sM46O2!sJ2!s2+O4O4!#ur&g01XeS9}!#uw8!#~}7g01YIS9~!sB7f8O6S:0!%&cBYmS:!'dG$;O2S:2!$/^,gO2S:3!%4s,1ZPS:4Q66O1Q!tvP!%1eG6O2S:5Q6<Q!t_&MO!$1''!uY:9O6S:6O7Q!tdwH!tY,2!tY,S:!t\<:O6S:8!t\F!tE?!ux/25!tE-9!u[~!u[$1JQ2FO1!tA-:!u`;;O!w;~!w;'1L!tY-;!tY;<!tY0!{SB[2S:<!z1,2!z1$=!$#^&;Q!sC%:!$#^&O3!t\$!s;%!sM53!sM+S:>!|5'8!s$,!$$$:i2P4__x1pB012Pi2Q4__x!#AS$Qi2R4__x!#U]$Ri2S4__x4!s4$Si2T4__x5!s4$Ti2U4__x6!s4$Ui2V4__p!sz%Vi2W4__p!sz%Wi2X4__p!sz%Xi2Y4__p!sz%Yi2Z4__p!sz%Z!#8'CQ1Hf6!#Hq%!#?;/6f!vj$?!#|e$!s:%!#9|$!s?%@f:O2Q:?Q1HQ:@f=O2S:A!s3&?!#:e76!#:e5!#hX1!s+;12P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Zf0Q6LQ74Q8@!tf$hf!'l`%:BQ1!%1y%1_fZO2Q:B!$4%+hp+01!$Z>%!$B?%!s-$TO1fZfBfCfVf5ftp+01EOA!xy$9!$+Z,!$6:l!$,XAi2[5Hmbi'!s5$[Q9MQ9R!#Q3+9J!#Q+%Q9Wf!$6F09?!#CO$:!$5n+GQ:CO3S:DeS:EQ:!$5q,!$YZ$S:F!sR+MQ:FO3S:GeS:HQ:G!sR,u!v~&I!sR+SQ:IO3S:JeS:KQ:J!#CX/gO2S:LO1S:M!#C[+:LO1O2S:N!#C^/9iQ9kQ9lQ!#B8=!#^M%:OO2S:PQ18Q:OQ7!ss$QQ!#U_,1hfS!tw&RO2ff!#B1/!'C4&S:SQ18Q9o!sh&Tf5fPO!#B&%Q!#B&&R!#B&&!|e&!$5M2!#?'-!#?{&2!s65|!#@%%!#?6'!$5~'!#7:m!#:0%!#72+U!#72:4!#8eF!#:g,!#>TE!wB&O2!tR2V!#6_>!#6W$!#6O$!#5g$!#4{,HQ1I!'Rc%Q16!s0'!t6&f!#uE6!#3S-Vf0!~r&!$#@$S:W!~r$S:X!xw&!$sj%:YQ:WfBf5O5!tc$!~I~!~I=O1Q!}L%!|~%!|X%:MQ!|3M:PQ!{k%!~~+:R!~~,!{l$:SQ!{LC!#9E89pQ60Q9qQ9sQ9tQ!#I{2CO2O3Q!#Iv:Q!#Iq9Q9yf5!{w,S:Zf5Q9zO4f5!|N25Q9{O4S:[!#IT4|!si1\!s5/!|s\:U!|vB!#HJ-m!#A2'!#BG[!#F#<7O6S:]!}aP!tIR:Q:0!u/];Q:!#C[J!#Bs%:=!#CB,_!#Bq$^!vm$!sE'!#3U%VO2O3S:_!#C53!#3RKR!s+$S!s+$T!#3d%B012W!s+$X!{T=F!#AN15O2S:`f6O2Q3c!|z$`!&i$$!s0$!$Pn%!},'f5!}+/!#A8c!#A2/!#@~-!#@\&:Y!#@R2!#4}$Uf5fsp+01DO!#4<$!#5-~!#5-<5O6Q9MQ9T!#@F,>!v@+Zf!#5Nl!#lt'n!#5CGQ!#=c6xQ14f1O2!#3?B:U!{Z+:V!zQC!ym$I!#:Z-1!#\;/Pf0Q:Yf5!#sY%!#9v~!#9v~!#9v39n!xV,!#9vP!#9yTB!#9yR!#9R,!#9i-:Z!#980!#9f':\f5Q:[!#9L]!#VKK1f!#YE+!#8KF!#Tmc=!t>-0!#Xdb2Q6]Q!%A9+!#:WBU!#:W]6!#:W_8!#:WJ!#:>8Y!#:>$a!#VMM!#:@SB012Y!#U>?HQ3Mf5!#Tx34O2!$Uy$8f2!#hL+6f3!#:T%@f;O2Q:A!#:W/6!}e/!#Toi!#Ti5!#:c-:XQ:!$NF'!#:f4YfBfUf4!#:h+!#4z$!#:h~!#:h@!#:Jk[Q2]O2S:b!#:HF!$_Q_!#BL%!s+%>Q:_O3Q:a!#^o$!#_C%]!~^,!$_I::b!$ge/!wBK1!wBki2\6HmcLs3!s8$\i2]4HB_!$p&$]i2^4HB_!$pI$^Q8uf0O6i2_4E!$pM&_i2`4EblT!s4$`Q1hQ8!+%u$Q9HQ8a!$9]$3!$4?$8!$gS$!s@,!$#s%P!sZ'g01[US:c!s_1!sE%QO2Q!s@+Q!s@/T!s@/!sy&!$LHB8c!$LDS!#{^'C!#{^8DO1Q8g!#{^6DO2O4O3S:!&8j$Q1hQ!s1&!$D$2:!'xE6:eO!$>PJ!sg$U!t1,!$#d+!sk9]O2eQ1XfnO1fAO6i2a3_H!#dq$ai2b3_!$w1%b!z>?012Di2c7HlenBL7!s7$c!sW+1!sW;d2_!$x'$d!sR=i2e1a!yq$ei2f3HKB!s3$fi2g3HM!s3%gi2h4Hel!s4%hi2i5Hbls!#C{$ii2j2EP!s2$ji2k3!$x5&ki2l2!{\&li2m3s2!#aE$mi2n2p!sd%ni2o3bl!$ii$oi2p3!{^'pi2q2t!s2%qi2r3s1!se%ri2s2p!sX%si2t3bl!}Y%ti2u3!$y}&ui2v2t!s2%v!w$%i2w5HblBD!s5$w!w7C!vXC!w+'x6HmcD3!s6%x!sV?!w'%y3HK!uM%yi2z3HM!s3%zi2{4Hel!s4%{!y8'|!u%$!+H+$|!u%Hb!u%C!uOE!tw%}3HK!v_%}i2~3HM!s3%~i304Hel!s4$30i313BD!wa$31i323BL!s3%2!#3&;2[f_O!&<[5_!}h&!s2&!$r>$!|P$i333_H3pB0133i347HmcD285!s7$4!ugHN!sLHO!x^D353_H!~G$35!syHa!sLH!w|f!sL+!v/812>!sL15!sL?212Li364Hnn!sT$36i374Hnn!zH$37i384HblZ!s4$8i394Hlen!s4$9i3:4Henc!s4$:i3;3HFI!s3$;i3<3Hbl!s3$<i3=3Hs!s3%=i3>3Ho!s3%>i3?4toks!s4$?i3@2t!s2%@o").
Qed.

(** ** The D-tree degenerate corner: at most one live distance code.
    The built tree then assigns the (possibly forced) live code length 1,
    so the distance data cost is at most the match count. *)

(** the corner, with the blcount-hygiene premise the pipeline machinery
    needs (see the defect note at [zho_d_corner] below) *)
Lemma zho_d_corner' : forall ts toks,
  FreqInv toks ts -> cEnc toks ->
  (forall b, b < 0 \/ 15 < b -> ts_blcount ts b = 0) ->
  (forall i, 0 <= t_len (ts_trees ts TK_D) i) ->
  (forall i j, 0 <= i < 30 -> 0 <= j < 30 -> i <> j ->
     t_freq (ts_trees ts TK_D) i = 0 \/ t_freq (ts_trees ts TK_D) j = 0) ->
  forall dynD,
  dynD = ts_trees (build_tree TK_D (build_tree TK_L ts)) TK_D ->
  wsum (fun n => t_freq (ts_trees ts TK_D) n * t_len dynD n)
       0 (Z.to_nat (sd_elems TK_D))
  <= wsum (fun n => t_freq (ts_trees ts TK_D) n) 0 (Z.to_nat (sd_elems TK_D)).
Proof.
  intros ts toks HFI Henc Hbl0ts Hlnn Hone dynD Edyn.
  set (BL' := build_tree TK_L ts) in *.
  set (f := t_freq (ts_trees ts TK_D)) in *.
  assert (NEQ_D_L : TK_D <> TK_L) by (intro E; discriminate E).
  assert (EtD : ts_trees BL' TK_D = ts_trees ts TK_D)
    by (unfold BL'; apply build_tree_tree_other; exact NEQ_D_L).
  assert (HelL : 3 <= sd_elems TK_L <= 286)
    by (change (sd_elems TK_L) with 286; lia).
  assert (HML : 1 <= sd_max_length TK_L <= 15)
    by (change (sd_max_length TK_L) with 15; lia).
  assert (HKL : 4 * (sd_elems TK_L - 1) < 2 ^ sd_max_length TK_L)
    by (change (sd_elems TK_L) with 286;
        change (sd_max_length TK_L) with 15; lia).
  destruct (build_tree_shape TK_L ts HelL HML HKL Hbl0ts)
    as (_ & _ & HblBL & _).
  destruct HFI as [_ HFD].
  assert (Hfnn : forall n, 0 <= n < 30 -> 0 <= f n).
  { intros n Hn. unfold f. rewrite (HFD n) by (unfold D_CODES; lia).
    apply count_D_nonneg. }
  assert (HelD : 3 <= sd_elems TK_D <= 286)
    by (change (sd_elems TK_D) with 30; lia).
  assert (HMD : 1 <= sd_max_length TK_D <= 15)
    by (change (sd_max_length TK_D) with 15; lia).
  (* any live? *)
  destruct (existsb (fun n => negb (f n =? 0)) (map Z.of_nat (seq 0 30)))
    eqn:Elive.
  2:{ (* all dead: both sums vanish pointwise *)
      assert (Hdead : forall n, 0 <= n < 30 -> f n = 0).
      { intros n Hn.
        destruct (Z.eqb_spec (f n) 0) as [E|Hnz]; [exact E|].
        exfalso.
        assert (Htrue : existsb (fun m => negb (f m =? 0))
                          (map Z.of_nat (seq 0 30)) = true).
        { apply existsb_exists. exists n. split.
          - apply in_map_iff. exists (Z.to_nat n).
            split; [lia|]. apply in_seq. lia.
          - apply negb_true_iff. apply Z.eqb_neq. exact Hnz. }
        congruence. }
      apply zho_wsum_le_pt.
      intros i Hi.
      change (Z.to_nat (sd_elems TK_D)) with 30%nat in Hi.
      rewrite Hdead by lia. lia. }
  (* a live distance code exists *)
  apply existsb_exists in Elive.
  destruct Elive as (i0 & Hin0 & Hnz0).
  apply in_map_iff in Hin0. destruct Hin0 as (m0 & Em0 & Hm0).
  apply in_seq in Hm0.
  apply negb_true_iff in Hnz0. apply Z.eqb_neq in Hnz0.
  assert (Hi0 : 0 <= i0 < 30) by lia.
  clear Em0 Hm0 m0.
  (* the D-build pipeline *)
  destruct (bt_init (Z.to_nat L_CODES + 2) 0 (sd_elems TK_D)
              (ts_trees BL' TK_D) (ts_heap BL') (ts_depth BL') 0 (-1))
    as [[[[t0 hp0] dep0] hlen0] maxc0] eqn:E0.
  destruct (bt_init_census_call (Z.to_nat L_CODES + 2) (sd_elems TK_D)
              (ts_trees BL' TK_D) (ts_heap BL') (ts_depth BL')
              t0 hp0 dep0 hlen0 maxc0 E0
              ltac:(change (Z.of_nat (Z.to_nat L_CODES + 2)) with 288; lia)
              ltac:(lia)) as [Hout0 Hfr0].
  assert (Efr0 : forall x, t_freq t0 x = f x)
    by (intro x; rewrite (Hfr0 x), EtD; reflexivity).
  assert (Hmc30 : -1 <= maxc0 < 30)
    by (pose proof (io_maxc _ _ _ _ _ Hout0) as Hm;
        change (sd_elems TK_D) with 30 in Hm; exact Hm).
  (* exactly one live: hlen0 = 1 *)
  assert (Hh01 : hlen0 = 1).
  { rewrite (io_total _ _ _ _ _ Hout0).
    unfold live_total.
    change (Z.to_nat (sd_elems TK_D)) with 30%nat.
    assert (Hle : wsum (fun s' => ind (live_b t0 maxc0 s')) 0 30 <= 1).
    { apply zho_ind_sum_le1.
      intros i j Hi Hj Hne.
      change (Z.of_nat 30) with 30 in Hi, Hj.
      destruct (Hone i j ltac:(lia) ltac:(lia) Hne) as [Hz|Hz];
        [left|right]; apply live_b_false_dead; rewrite Efr0; exact Hz. }
    assert (Hge : 1 <= wsum (fun s' => ind (live_b t0 maxc0 s')) 0 30).
    { apply (zho_ind_member_ge1 _ 0 30 i0);
        [change (Z.of_nat 30) with 30; lia|].
      apply live_b_true; [|rewrite Efr0; exact Hnz0].
      split; [lia|].
      destruct (Z.le_gt_cases i0 maxc0) as [|Hgt]; [assumption|].
      exfalso. apply Hnz0. rewrite <- Efr0.
      apply (io_gapz _ _ _ _ _ Hout0).
      change (sd_elems TK_D) with 30. lia. }
    lia. }
  subst hlen0.
  (* force2 *)
  destruct (bt_force2 3%nat (sd_stree TK_D) t0 hp0 dep0 1 maxc0
              (ts_optlen BL') (ts_statlen BL'))
    as [[[[[[t1 hp1] dep1] hlen1] maxc1] ol1] sl1] eqn:E2.
  destruct (zho_force2_one (sd_stree TK_D) t0 hp0 dep0 maxc0
              (ts_optlen BL') (ts_statlen BL')
              t1 hp1 dep1 hlen1 maxc1 ol1 sl1 E2)
    as (nd & End & Et1 & Emc1 & Eol1 & Esl1).
  pose proof (bt_sized TK_D BL' t0 hp0 dep0 1 maxc0
                t1 hp1 dep1 hlen1 maxc1 ol1 sl1
                ltac:(change (sd_elems TK_D) with 30; lia)
                ltac:(change (sd_elems TK_D) with 30; unfold L_CODES; lia)
                E0 E2) as Hsz.
  assert (HK1 : 4 * (hlen1 - 1) < 2 ^ sd_max_length TK_D)
    by (change (sd_max_length TK_D) with 15;
        unfold L_CODES in Hsz; lia).
  (* the loop terminates *)
  destruct (bt_loop (Z.to_nat HEAP_SIZE)
              {| b_tree := t1;
                 b_heap := bt_heapify (Z.to_nat HEAP_SIZE) t1 dep1 hp1 hlen1
                             (hlen1 / 2);
                 b_dep := dep1; b_hlen := hlen1; b_hmax := HEAP_SIZE;
                 b_node := sd_elems TK_D |}) as [stf|] eqn:Eloop.
  2:{ exfalso. revert Eloop. apply bt_loop_terminates.
      - cbn [b_hlen]. lia.
      - cbn [b_hlen].
        change (Z.of_nat (Z.to_nat HEAP_SIZE)) with 573.
        unfold L_CODES in Hsz. lia. }
  (* the unique live symbol is the heap's single entry *)
  set (w := hp0 1) in *.
  assert (Hlbw : live_b t0 maxc0 w = true).
  { pose proof (io_spec _ _ _ _ _ Hout0 w) as Hsp.
    unfold lcount, wcount in Hsp.
    change (Z.to_nat 1) with 1%nat in Hsp.
    cbn [wsum] in Hsp. cbv beta in Hsp.
    fold w in Hsp.
    rewrite Z.eqb_refl in Hsp. cbn [ind] in Hsp.
    destruct (live_b t0 maxc0 w); [reflexivity | cbn [ind] in Hsp; lia]. }
  assert (Hwr : 0 <= w <= maxc0 /\ f w <> 0).
  { unfold live_b in Hlbw.
    apply andb_true_iff in Hlbw. destruct Hlbw as [Hr Hnzb].
    apply andb_true_iff in Hr. destruct Hr as [H0w Hwm].
    apply Z.leb_le in H0w. apply Z.leb_le in Hwm.
    apply negb_true_iff in Hnzb. apply Z.eqb_neq in Hnzb.
    rewrite Efr0 in Hnzb. auto. }
  destruct Hwr as [[H0w Hwm0] Hfw].
  assert (Hwmc1 : w <= maxc1).
  { rewrite Emc1. destruct (Z.ltb_spec maxc0 2); lia. }
  (* witnesses for the two-coded-symbols cap *)
  assert (Hw2 : forall x, 0 <= x < sd_elems TK_D ->
                t_freq t1 x <> 0 -> x = w \/ x = nd).
  { intros x Hx Hnz.
    destruct (Z.eqb_spec x nd) as [->|Hne]; [right; reflexivity|].
    left.
    rewrite Et1 in Hnz.
    rewrite g6_t_freq_setfreq_other in Hnz by (intro E; exact (Hne E)).
    rewrite Efr0 in Hnz.
    change (sd_elems TK_D) with 30 in Hx.
    destruct (Z.eqb_spec x w) as [->|Hnew]; [reflexivity|].
    exfalso.
    destruct (Hone x w ltac:(lia) ltac:(lia) Hnew) as [Hz|Hz];
      [exact (Hnz Hz) | exact (Hfw Hz)]. }
  (* the length cap at the live symbol *)
  assert (Hlen1 : t_len (ts_trees (build_tree TK_D BL') TK_D) w <= 1).
  { apply (zho_len_le1 TK_D BL' t0 hp0 dep0 1 maxc0
             t1 hp1 dep1 hlen1 maxc1 ol1 sl1 stf
             HelD HMD HK1 HblBL E0 E2 Eloop w nd Hw2).
    split; [exact H0w | exact Hwmc1]. }
  (* the pointwise bound *)
  subst dynD.
  apply zho_wsum_le_pt.
  intros i Hi.
  change (Z.to_nat (sd_elems TK_D)) with 30%nat in Hi.
  change (Z.of_nat 30%nat) with 30 in Hi.
  destruct (Z.eqb_spec (f i) 0) as [Ez|Hnz].
  - rewrite Ez. lia.
  - assert (Ei : i = w).
    { destruct (Z.eqb_spec i w) as [->|Hne]; [reflexivity|].
      exfalso.
      destruct (Hone i w ltac:(lia) ltac:(lia) Hne) as [Hz|Hz];
        [exact (Hnz Hz) | exact (Hfw Hz)]. }
    subst i.
    pose proof (Hfnn w ltac:(lia)) as Hnnw.
    fold BL'.
    eapply Z.le_trans; [apply Z.mul_le_mono_nonneg_l; [exact Hnnw | exact Hlen1]|].
    lia.
Qed.

Lemma zho_d_corner : forall ts toks,
  FreqInv toks ts -> cEnc toks ->
  (forall b, b < 0 \/ 15 < b -> ts_blcount ts b = 0) ->
  (forall i, 0 <= t_len (ts_trees ts TK_D) i) ->
  (* at most one live distance code *)
  (forall i j, 0 <= i < 30 -> 0 <= j < 30 -> i <> j ->
     t_freq (ts_trees ts TK_D) i = 0 \/ t_freq (ts_trees ts TK_D) j = 0) ->
  forall dynD,
  dynD = ts_trees (build_tree TK_D (build_tree TK_L ts)) TK_D ->
  wsum (fun n => t_freq (ts_trees ts TK_D) n * t_len dynD n)
       0 (Z.to_nat (sd_elems TK_D))
  <= wsum (fun n => t_freq (ts_trees ts TK_D) n) 0 (Z.to_nat (sd_elems TK_D)).
Proof.
  intros ts toks HFI Henc Hbl Hnn Hone dynD EdynD.
  exact (zho_d_corner' ts toks HFI Henc Hbl Hnn Hone dynD EdynD).
Qed.

(** ** The LP certificate: the family's cost fits the budget.
    Stated over token counts; the caller ties counts to freqs (FreqInv)
    and the span to the extents (toks_ext).  Constants: literals 9, EOB 3,
    dominant 2 / others 10 (+ length extras), distances 5 (+ extras
    <= 13), caps 4551 (desc) + 6 (ZHOOl slop) + K_L 8192 + K_D 2048. *)

(** table facts for the certificate, by reflection.
    NOTE: the model's base_length[28] is 0 (zlib's own table quirk for
    code 285, whose true base length is 258); the certificate needs the
    TRUE bases, so we use a patched table. *)
Definition zho_base (k : Z) : Z :=
  if Z.eqb k 28 then 258 else base_length k + 3.

Definition zho_t1_at (m : Z) : bool :=
  zho_base (length_code m) <=? m + 3.
Lemma zho_t1_all : forallb zho_t1_at (zseq 256 0) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma zho_base_le_len : forall len, 3 <= len <= 258 ->
  zho_base (length_code (len - 3)) <= len.
Proof.
  intros len Hl.
  pose proof (forallb_zseq' zho_t1_at 256 256 (len - 3)
                ltac:(vm_compute; reflexivity) zho_t1_all ltac:(lia)) as H.
  unfold zho_t1_at in H. apply Z.leb_le in H. lia.
Qed.

Definition zho_t2_at (m : Z) : bool :=
  (0 <=? length_code m) && (length_code m <? 29).
Lemma zho_t2_all : forallb zho_t2_at (zseq 256 0) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma zho_lc_range : forall len, 3 <= len <= 258 ->
  0 <= length_code (len - 3) < 29.
Proof.
  intros len Hl.
  pose proof (forallb_zseq' zho_t2_at 256 256 (len - 3)
                ltac:(vm_compute; reflexivity) zho_t2_all ltac:(lia)) as H.
  unfold zho_t2_at in H.
  apply andb_true_iff in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.

Definition zho_edb13_at (d : Z) : bool := extra_dbits d <=? 13.
Lemma zho_edb13_all : forallb zho_edb13_at (zseq 30 0) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma zho_extra_dbits_le13 : forall d, 0 <= d < 30 -> extra_dbits d <= 13.
Proof.
  intros d Hd.
  pose proof (forallb_zseq' zho_edb13_at 30 30 d
                ltac:(vm_compute; reflexivity) zho_edb13_all Hd) as H.
  unfold zho_edb13_at in H. apply Z.leb_le in H. lia.
Qed.

(** the summed certificate row (in c-257 coordinates):
    28 + xb <= 6*(base+3) + 3 + 7*[k=0] + [k=1] *)
Definition zho_row_at (k : Z) : bool :=
  28 + extra_lbits k
  <=? 6 * zho_base k + 3
      + (if k =? 0 then 7 else 0) + (if k =? 1 then 1 else 0).
Lemma zho_row_all : forallb zho_row_at (zseq 29 0) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma zho_row : forall k, 0 <= k < 29 ->
  28 + extra_lbits k
  <= 6 * zho_base k + 3
     + (if k =? 0 then 7 else 0) + (if k =? 1 then 1 else 0).
Proof.
  intros k Hk.
  pose proof (forallb_zseq' zho_row_at 29 29 k
                ltac:(vm_compute; reflexivity) zho_row_all Hk) as H.
  unfold zho_row_at in H. apply Z.leb_le in H. lia.
Qed.

(** the coarse2 summed certificate row, x2-scaled for integer multipliers
    (lambda1 = 11/2 etc.; rows verified numerically, const slack 5051):
    2*(28 + xb) <= 11*base + 7 + 16*[k=0] + 5*[k=1] *)
Definition zho_row2_at (k : Z) : bool :=
  2 * (28 + extra_lbits k)
  <=? 11 * zho_base k + 7
      + (if k =? 0 then 16 else 0) + (if k =? 1 then 5 else 0).
Lemma zho_row2_all : forallb zho_row2_at (zseq 29 0) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma zho_row2 : forall k, 0 <= k < 29 ->
  2 * (28 + extra_lbits k)
  <= 11 * zho_base k + 7
     + (if k =? 0 then 16 else 0) + (if k =? 1 then 5 else 0).
Proof.
  intros k Hk.
  pose proof (forallb_zseq' zho_row2_at 29 29 k
                ltac:(vm_compute; reflexivity) zho_row2_all Hk) as H.
  unfold zho_row2_at in H. apply Z.leb_le in H. lia.
Qed.

(** the LIVE comparison family (coarse2): dom -> 2, sec -> 3, EOB -> 4,
    literals -> 9, other length codes -> 10 *)
Definition zho_CL2 (t : Tree) (n : Z) : Z :=
  if Z.eqb n (zho_dom t) then 2
  else if Z.eqb n (zho_sec t) then 3
  else if Z.eqb n 256 then 4
  else if Z.ltb n 256 then 9 else 10.

Definition zho_CD2 (n : Z) : Z := 5.

(** ** Assembly support: counting, head tokens, window splits *)

Lemma zho_count256 : forall toks, cEnc toks -> count_L 256 toks = 0.
Proof.
  intros toks He. induction toks as [|t r IH].
  - reflexivity.
  - inversion He as [|? ? Ht Hr]; subst.
    destruct t as [b | len dist]; cbn [count_L].
    + destruct Ht as [Hb0 Hb1].
      replace (Z.eqb b 256) with false
        by (symmetry; apply Z.eqb_neq; lia).
      apply IH; exact Hr.
    + destruct Ht as [Hlen Hdist].
      pose proof (zho_lc_range len
                    ltac:(unfold MIN_MATCH, MAX_MATCH in Hlen; lia)).
      replace (Z.eqb (length_code (len - 3) + LITERALS + 1) 256) with false
        by (symmetry; apply Z.eqb_neq; unfold LITERALS; lia).
      apply IH; exact Hr.
Qed.

Lemma zho_toks_head : forall toks, cEnc toks -> 0 < toks_ext toks ->
  exists s, s <> 256 /\ 0 <= s < 286 /\ 1 <= count_L s toks.
Proof.
  intros toks He Hpos.
  destruct toks as [|t r]; [cbn [toks_ext] in Hpos; lia|].
  inversion He as [|? ? Ht Hr]; subst.
  destruct t as [b | len dist].
  - destruct Ht as [Hb0 Hb1].
    exists b. split; [lia|]. split; [lia|].
    cbn [count_L]. rewrite Z.eqb_refl.
    pose proof (count_L_nonneg b r). lia.
  - destruct Ht as [Hlen Hdist].
    set (c0 := length_code (len - 3) + LITERALS + 1).
    pose proof (zho_lc_range len
                  ltac:(unfold MIN_MATCH, MAX_MATCH in Hlen; lia)) as Hc0.
    exists c0. split; [unfold c0, LITERALS; lia|].
    split; [unfold c0, LITERALS; lia|].
    cbn [count_L]. fold c0. rewrite Z.eqb_refl.
    pose proof (count_L_nonneg c0 r). lia.
Qed.

(** two distinct true positions give an indicator sum of at least 2 *)
Lemma zho_ind_two_ge2 : forall (g : Z -> bool) lo n p q,
  lo <= p < lo + Z.of_nat n -> lo <= q < lo + Z.of_nat n -> p <> q ->
  g p = true -> g q = true ->
  2 <= wsum (fun i => ind (g i)) lo n.
Proof.
  intros g lo n; revert lo; induction n as [|k IH]; intros lo p q Hp Hq Hne Hgp Hgq.
  - cbn [Z.of_nat] in Hp. lia.
  - rewrite Nat2Z.inj_succ in Hp, Hq. cbn [wsum]. cbv beta.
    assert (Hnn : 0 <= wsum (fun i => ind (g i)) (lo + 1) k).
    { apply wsum_nonneg. intros i _. destruct (g i); cbn [ind]; lia. }
    destruct (Z.eq_dec p lo) as [->|Hpl].
    + rewrite Hgp. cbn [ind].
      pose proof (zho_ind_member_ge1 g (lo + 1) k q ltac:(lia) Hgq). lia.
    + destruct (Z.eq_dec q lo) as [->|Hql].
      * rewrite Hgq. cbn [ind].
        pose proof (zho_ind_member_ge1 g (lo + 1) k p ltac:(lia) Hgp). lia.
      * pose proof (IH (lo + 1) p q ltac:(lia) ltac:(lia) Hne Hgp Hgq).
        destruct (g lo); cbn [ind]; lia.
Qed.

(** an indicator sum of at least 2 yields two distinct true positions *)
Lemma zho_ind_two_inv : forall (g : Z -> bool) lo n,
  2 <= wsum (fun i => ind (g i)) lo n ->
  exists p q, lo <= p < lo + Z.of_nat n /\ lo <= q < lo + Z.of_nat n
              /\ p <> q /\ g p = true /\ g q = true.
Proof.
  intros g lo n; revert lo; induction n as [|k IH]; intros lo H2.
  - cbn [wsum] in H2. lia.
  - cbn [wsum] in H2. cbv beta in H2.
    rewrite Nat2Z.inj_succ.
    destruct (g lo) eqn:Eg.
    + cbn [ind] in H2.
      destruct (Z.le_gt_cases 2 (wsum (fun i => ind (g i)) (lo + 1) k))
        as [Hge2|Hlt2].
      * destruct (IH (lo + 1) Hge2) as (p & q & Hp & Hq & Hne & Hgp & Hgq).
        exists p, q. repeat split; try lia; assumption.
      * (* the tail holds at least one *)
        assert (H1 : 1 <= wsum (fun i => ind (g i)) (lo + 1) k) by lia.
        assert (Hex : exists p, lo + 1 <= p < lo + 1 + Z.of_nat k
                                /\ g p = true).
        { clear -H1. revert H1. generalize (lo + 1). clear lo.
          induction k as [|k IHk]; intros lo H1.
          - cbn [wsum] in H1. lia.
          - cbn [wsum] in H1. cbv beta in H1.
            rewrite Nat2Z.inj_succ.
            destruct (g lo) eqn:Eg.
            + exists lo. split; [lia | exact Eg].
            + cbn [ind] in H1.
              destruct (IHk (lo + 1) ltac:(lia)) as (p & Hp & Hgp).
              exists p. split; [lia | exact Hgp]. }
        destruct Hex as (p & Hp & Hgp).
        exists lo, p. repeat split; try lia; assumption.
    + cbn [ind] in H2.
      destruct (IH (lo + 1) ltac:(lia)) as (p & q & Hp & Hq & Hne & Hgp & Hgq).
      exists p, q. repeat split; try lia; assumption.
Qed.

(** a masked sum ignores a [t_setlen] at a dead or out-of-window index *)
Lemma zho_wsum_setlen_dead : forall (fr : Z -> Z) (t : Tree) (g v : Z) lo n,
  (lo <= g < lo + Z.of_nat n -> fr g = 0) ->
  wsum (fun i => fr i * t_len (t_setlen t g v) i) lo n
  = wsum (fun i => fr i * t_len t i) lo n.
Proof.
  intros fr t g v lo n Hdead.
  apply wsum_ext. intros i Hi.
  destruct (Z.eq_dec i g) as [->|Hne].
  - rewrite (Hdead Hi). ring.
  - unfold t_len, t_setlen. cbn [tr_dl].
    rewrite zset_other by exact Hne. reflexivity.
Qed.

(** span: literal count plus base-weighted match counts is at most the
    token extent *)
Lemma zho_span : forall toks, cEnc toks ->
  wsum (fun c => count_L c toks) 0 256
  + wsum (fun c => count_L c toks * zho_base (c - 257)) 257 29
  <= toks_ext toks.
Proof.
  intros toks He.
  induction toks as [|t r IH].
  - cbn [toks_ext].
    rewrite (g6_wsum_zero (fun c => count_L c []) 0 256)
      by (intros; reflexivity).
    rewrite (g6_wsum_zero (fun c => count_L c [] * zho_base (c - 257))
               257 29) by (intros; reflexivity).
    lia.
  - inversion He as [|? ? Ht Hr]; subst.
    specialize (IH Hr).
    destruct t as [b | len dist]; cbn [toks_ext tok_ext].
    + (* literal *)
      destruct Ht as [Hb0 Hb1].
      rewrite (wsum_ext (fun c => count_L c (TLit b :: r))
                 (fun c => (if Z.eqb b c then 1 else 0) * 1 + count_L c r)
                 0 256)
        by (intros p _; cbn [count_L]; ring).
      rewrite (wsum_ext (fun c => count_L c (TLit b :: r)
                                  * zho_base (c - 257))
                 (fun c => count_L c r * zho_base (c - 257))
                 257 29)
        by (intros p Hp; cbn [count_L];
            replace (Z.eqb b p) with false
              by (symmetry; apply Z.eqb_neq; lia);
            ring).
      rewrite wsum_plus.
      rewrite (wsum_delta (fun _ => 1) b 0 256)
        by (change (Z.of_nat 256) with 256; lia).
      lia.
    + (* match *)
      destruct Ht as [Hlen Hdist].
      set (c0 := length_code (len - 3) + LITERALS + 1) in *.
      assert (Hc0 : 257 <= c0 < 286).
      { unfold c0, LITERALS.
        pose proof (zho_lc_range len ltac:(unfold MIN_MATCH, MAX_MATCH in Hlen; lia)).
        lia. }
      rewrite (wsum_ext (fun c => count_L c (TMatch len dist :: r))
                 (fun c => count_L c r) 0 256)
        by (intros p Hp; cbn [count_L]; fold c0;
            replace (Z.eqb c0 p) with false
              by (symmetry; apply Z.eqb_neq;
                  change (Z.of_nat 256) with 256 in Hp; lia);
            ring).
      rewrite (wsum_ext (fun c => count_L c (TMatch len dist :: r)
                                  * zho_base (c - 257))
                 (fun c => (if Z.eqb c0 c then 1 else 0)
                             * zho_base (c - 257)
                           + count_L c r * zho_base (c - 257))
                 257 29)
        by (intros p _; cbn [count_L]; fold c0; ring).
      rewrite wsum_plus.
      rewrite (wsum_delta (fun c => zho_base (c - 257)) c0 257 29)
        by (change (Z.of_nat 29) with 29; lia).
      assert (Hb3 : zho_base (c0 - 257) <= len).
      { unfold c0, LITERALS.
        replace (length_code (len - 3) + 256 + 1 - 257)
          with (length_code (len - 3)) by ring.
        apply zho_base_le_len.
        unfold MIN_MATCH, MAX_MATCH in Hlen. lia. }
      lia.
Qed.

(** literal + match counts equal the token count *)
Lemma zho_lm_tot : forall toks, cEnc toks ->
  wsum (fun c => count_L c toks) 0 256
  + wsum (fun c => count_L c toks) 257 29
  = Z.of_nat (length toks).
Proof.
  intros toks He.
  induction toks as [|t r IH].
  - rewrite (g6_wsum_zero (fun c => count_L c []) 0 256)
      by (intros; reflexivity).
    rewrite (g6_wsum_zero (fun c => count_L c []) 257 29)
      by (intros; reflexivity).
    reflexivity.
  - inversion He as [|? ? Ht Hr]; subst.
    specialize (IH Hr).
    cbn [length]. rewrite Nat2Z.inj_succ.
    destruct t as [b | len dist].
    + destruct Ht as [Hb0 Hb1].
      rewrite (wsum_ext (fun c => count_L c (TLit b :: r))
                 (fun c => (if Z.eqb b c then 1 else 0) * 1 + count_L c r)
                 0 256)
        by (intros p _; cbn [count_L]; ring).
      rewrite (wsum_ext (fun c => count_L c (TLit b :: r))
                 (fun c => count_L c r) 257 29)
        by (intros p Hp; cbn [count_L];
            replace (Z.eqb b p) with false
              by (symmetry; apply Z.eqb_neq; lia);
            ring).
      rewrite wsum_plus.
      rewrite (wsum_delta (fun _ => 1) b 0 256)
        by (change (Z.of_nat 256) with 256; lia).
      lia.
    + destruct Ht as [Hlen Hdist].
      set (c0 := length_code (len - 3) + LITERALS + 1) in *.
      assert (Hc0 : 257 <= c0 < 286).
      { unfold c0, LITERALS.
        pose proof (zho_lc_range len ltac:(unfold MIN_MATCH, MAX_MATCH in Hlen; lia)).
        lia. }
      rewrite (wsum_ext (fun c => count_L c (TMatch len dist :: r))
                 (fun c => count_L c r) 0 256)
        by (intros p Hp; cbn [count_L]; fold c0;
            replace (Z.eqb c0 p) with false
              by (symmetry; apply Z.eqb_neq;
                  change (Z.of_nat 256) with 256 in Hp; lia);
            ring).
      rewrite (wsum_ext (fun c => count_L c (TMatch len dist :: r))
                 (fun c => (if Z.eqb c0 c then 1 else 0) * 1 + count_L c r)
                 257 29)
        by (intros p _; cbn [count_L]; fold c0; ring).
      rewrite wsum_plus.
      rewrite (wsum_delta (fun _ => 1) c0 257 29)
        by (change (Z.of_nat 29) with 29; lia).
      lia.
Qed.

(** the distance-count total is at most the match count *)
Lemma zho_countD_le : forall toks, cEnc toks ->
  wsum (fun d => count_D d toks) 0 30
  <= wsum (fun c => count_L c toks) 257 29.
Proof.
  intros toks He.
  induction toks as [|t r IH].
  - rewrite (g6_wsum_zero (fun d => count_D d []) 0 30)
      by (intros; reflexivity).
    rewrite (g6_wsum_zero (fun c => count_L c []) 257 29)
      by (intros; reflexivity).
    lia.
  - inversion He as [|? ? Ht Hr]; subst.
    specialize (IH Hr).
    destruct t as [b | len dist].
    + rewrite (wsum_ext (fun d => count_D d (TLit b :: r))
                 (fun d => count_D d r) 0 30)
        by (intros p _; reflexivity).
      rewrite (wsum_ext (fun c => count_L c (TLit b :: r))
                 (fun c => count_L c r) 257 29)
        by (intros p Hp; cbn [count_L];
            destruct Ht as [Hb0 Hb1];
            replace (Z.eqb b p) with false
              by (symmetry; apply Z.eqb_neq; lia);
            ring).
      lia.
    + destruct Ht as [Hlen Hdist].
      set (c0 := length_code (len - 3) + LITERALS + 1) in *.
      assert (Hc0 : 257 <= c0 < 286).
      { unfold c0, LITERALS.
        pose proof (zho_lc_range len ltac:(unfold MIN_MATCH, MAX_MATCH in Hlen; lia)).
        lia. }
      rewrite (wsum_ext (fun d => count_D d (TMatch len dist :: r))
                 (fun d => ind (Z.eqb (d_code (dist - 1)) d) + count_D d r)
                 0 30)
        by (intros p _; cbn [count_D];
            destruct (Z.eqb (d_code (dist - 1)) p); cbn [ind]; ring).
      rewrite (wsum_ext (fun c => count_L c (TMatch len dist :: r))
                 (fun c => (if Z.eqb c0 c then 1 else 0) * 1 + count_L c r)
                 257 29)
        by (intros p _; cbn [count_L]; fold c0; ring).
      rewrite !wsum_plus.
      rewrite (wsum_delta (fun _ => 1) c0 257 29)
        by (change (Z.of_nat 29) with 29; lia).
      assert (Hle1 : wsum (fun d => ind (Z.eqb (d_code (dist - 1)) d)) 0 30
                     <= 1).
      { apply zho_ind_sum_le1.
        intros i j _ _ Hne.
        destruct (Z.eqb_spec (d_code (dist - 1)) i) as [->|Hzi]; [right|left].
        - destruct (Z.eqb_spec i j); [congruence | reflexivity].
        - destruct (Z.eqb_spec (d_code (dist - 1)) i);
            [congruence | reflexivity]. }
      lia.
Qed.

(** SUPERSEDED (retained history): the coarse-1 certificate.  l1-adversary
    found the coarse family's binding case at the {3,4} dominance-boundary
    kink (margin only +1,086); the live certificate is the coarse2 form
    below (dom->2, sec->3, EOB->4, K_L=12288). *)
Lemma zho_cert_coarse1 : forall toks slen (dom : Z),
  cEnc toks ->
  Z.of_nat (length toks) <= 16383 ->
  toks_ext toks = slen ->
  32506 < slen ->
  257 <= dom <= 285 ->
  (forall c, 257 <= c <= 285 -> count_L c toks <= count_L dom toks) ->
  9 * wsum (fun c => count_L c toks) 0 256
  + 3
  + wsum (fun c => count_L c toks
                   * ((if Z.eqb c dom then 2 else 10) + extra_lbits (c - 257)))
         257 29
  + wsum (fun d => count_D d toks * (5 + extra_dbits d)) 0 30
  + 4551 + 6 + 8192 + 2048   (* K_L + K_D: the SPLIT form — uniform 2*8192
     FAILS the certificate LP at L=9216, cnt257=5376, cnt258=1791 (margin
     -1471); the split passes at +4673 (certlp.py) *)
  <= 8 * slen + 21.
Proof.
  intros toks slen dom Henc Hlen Hext Hslen Hdom Hdomax.
  set (L := wsum (fun c => count_L c toks) 0 256) in *.
  set (M := wsum (fun c => count_L c toks) 257 29) in *.
  set (XB := wsum (fun c => count_L c toks * extra_lbits (c - 257)) 257 29)
    in *.
  set (BB := wsum (fun c => count_L c toks * zho_base (c - 257)) 257 29)
    in *.
  assert (HLnn : 0 <= L)
    by (apply wsum_nonneg; intros; apply count_L_nonneg).
  assert (HMnn : 0 <= M)
    by (apply wsum_nonneg; intros; apply count_L_nonneg).
  (* R1: the family cost as an equation *)
  assert (R1 : wsum (fun c => count_L c toks
                              * ((if Z.eqb c dom then 2 else 10)
                                 + extra_lbits (c - 257))) 257 29
               = 10 * M + XB - 8 * count_L dom toks).
  { rewrite (wsum_ext
               (fun c => count_L c toks
                         * ((if Z.eqb c dom then 2 else 10)
                            + extra_lbits (c - 257)))
               (fun c => (10 * count_L c toks
                          + count_L c toks * extra_lbits (c - 257))
                         + (if Z.eqb dom c then 1 else 0)
                           * (- 8 * count_L c toks))
               257 29).
    2:{ intros p _.
        destruct (Z.eqb_spec p dom) as [E1|Hne];
          destruct (Z.eqb_spec dom p) as [E2|Hne2].
        - subst dom. ring.
        - exfalso; apply Hne2; symmetry; exact E1.
        - exfalso; apply Hne; symmetry; exact E2.
        - ring. }
    rewrite wsum_plus.
    rewrite (wsum_delta (fun c => - 8 * count_L c toks) dom 257 29)
      by (change (Z.of_nat 29) with 29; lia).
    rewrite wsum_plus.
    rewrite (zho_wsum_scale 10 (fun c => count_L c toks) 257 29).
    fold M XB. lia. }
  (* R2: the summed certificate rows *)
  assert (R2 : wsum (fun c => count_L c toks * (28 + extra_lbits (c - 257)))
                 257 29
               <= 6 * BB + 3 * M + 7 * count_L 257 toks + count_L 258 toks).
  { eapply Z.le_trans.
    { apply (zho_wsum_le_pt
               (fun c => count_L c toks * (28 + extra_lbits (c - 257)))
               (fun c => count_L c toks * (6 * zho_base (c - 257) + 3)
                         + (if Z.eqb 257 c then 1 else 0)
                           * (7 * count_L c toks)
                         + (if Z.eqb 258 c then 1 else 0)
                           * (1 * count_L c toks))
               257 29).
      intros c Hc. change (Z.of_nat 29) with 29 in Hc.
      pose proof (zho_row (c - 257) ltac:(lia)) as HR.
      pose proof (count_L_nonneg c toks) as Hn.
      destruct (Z.eqb_spec 257 c) as [<-|Hne1].
      - replace (257 - 257 =? 0) with true in HR
          by (symmetry; apply Z.eqb_eq; lia).
        replace (257 - 257 =? 1) with false in HR
          by (symmetry; apply Z.eqb_neq; lia).
        destruct (Z.eqb_spec 258 257) as [E|_]; [lia|]. nia.
      - destruct (Z.eqb_spec 258 c) as [<-|Hne2].
        + replace (258 - 257 =? 0) with false in HR
            by (symmetry; apply Z.eqb_neq; lia).
          replace (258 - 257 =? 1) with true in HR
            by (symmetry; apply Z.eqb_eq; lia).
          nia.
        + replace (c - 257 =? 0) with false in HR
            by (symmetry; apply Z.eqb_neq; lia).
          replace (c - 257 =? 1) with false in HR
            by (symmetry; apply Z.eqb_neq; lia).
          nia. }
    rewrite !wsum_plus.
    rewrite (wsum_delta (fun c => 7 * count_L c toks) 257 257 29)
      by (change (Z.of_nat 29) with 29; lia).
    rewrite (wsum_delta (fun c => 1 * count_L c toks) 258 257 29)
      by (change (Z.of_nat 29) with 29; lia).
    rewrite (wsum_ext (fun c => count_L c toks * (6 * zho_base (c - 257) + 3))
               (fun c => 6 * (count_L c toks * zho_base (c - 257))
                         + 3 * count_L c toks)
               257 29) by (intros; ring).
    rewrite wsum_plus.
    rewrite (zho_wsum_scale 6
               (fun c => count_L c toks * zho_base (c - 257)) 257 29).
    rewrite (zho_wsum_scale 3 (fun c => count_L c toks) 257 29).
    fold BB M. lia. }
  (* the distance side *)
  assert (Hdist : wsum (fun d => count_D d toks * (5 + extra_dbits d)) 0 30
                  <= 18 * M).
  { eapply Z.le_trans.
    { apply (zho_wsum_le_pt
               (fun d => count_D d toks * (5 + extra_dbits d))
               (fun d => 18 * count_D d toks) 0 30).
      intros d Hd. change (Z.of_nat 30) with 30 in Hd.
      pose proof (count_D_nonneg d toks).
      pose proof (zho_extra_dbits_le13 d ltac:(lia)).
      pose proof (extra_dbits_range d ltac:(lia)).
      nia. }
    rewrite (zho_wsum_scale 18 (fun d => count_D d toks) 0 30).
    pose proof (zho_countD_le toks Henc) as HDL.
    fold M in HDL. lia. }
  (* span, token totals, dominance *)
  pose proof (zho_span toks Henc) as Hspan.
  fold L BB in Hspan. rewrite Hext in Hspan.
  pose proof (zho_lm_tot toks Henc) as Hlm.
  fold L M in Hlm.
  assert (HLM : L + M <= 16383) by lia.
  pose proof (Hdomax 257 ltac:(lia)) as Hd257.
  pose proof (Hdomax 258 ltac:(lia)) as Hd258.
  (* assemble *)
  rewrite R1.
  assert (HXB : 28 * M + XB
                <= 6 * BB + 3 * M + 7 * count_L 257 toks + count_L 258 toks).
  { eapply Z.le_trans; [|exact R2].
    apply Z.eq_le_incl. symmetry.
    rewrite (wsum_ext (fun c => count_L c toks * (28 + extra_lbits (c - 257)))
               (fun c => 28 * count_L c toks
                         + count_L c toks * extra_lbits (c - 257))
               257 29) by (intros; ring).
    rewrite wsum_plus.
    rewrite (zho_wsum_scale 28 (fun c => count_L c toks) 257 29).
    fold M XB. reflexivity. }
  pose proof (count_L_nonneg 257 toks).
  pose proof (count_L_nonneg 258 toks).
  pose proof (count_L_nonneg dom toks).
  lia.
Qed.

(** ** The LIVE certificate (coarse2): dom -> 2, sec -> 3, EOB -> 4,
    lits 9, rest 10; integer Kraft 8192+4096+2048+16384+864 = 31584
    <= 2^15; constants DESC 4551 + slop 6 + K_L 12288 + K_D 2048.
    Certificate: lambda1=11/2, lambda2=5/2, tau=7/2, nu257=4, sigma257=4,
    sigma258=5/2 (x2-scaled below); const slack 5051; kink-swept LP min
    margin +5157 (CERT-NOTES coarse2 section). *)
Lemma zho_cert : forall toks slen (dom sec : Z),
  cEnc toks ->
  Z.of_nat (length toks) <= 16383 ->
  toks_ext toks = slen ->
  32506 < slen ->
  257 <= dom <= 285 ->
  257 <= sec <= 285 ->
  sec <> dom ->
  (forall c, 257 <= c <= 285 -> count_L c toks <= count_L dom toks) ->
  (forall c, 257 <= c <= 285 -> c <> dom ->
     count_L c toks <= count_L sec toks) ->
  9 * wsum (fun c => count_L c toks) 0 256
  + 4
  + wsum (fun c => count_L c toks
                   * ((if Z.eqb c dom then 2
                       else if Z.eqb c sec then 3 else 10)
                      + extra_lbits (c - 257)))
         257 29
  + wsum (fun d => count_D d toks * (5 + extra_dbits d)) 0 30
  + 4551 + 6 + 12288 + 2048
  <= 8 * slen + 21.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZHOCaseB ()) [] "#+Qmp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g001KS10g001kS11O1g003`S12Q!s%$g00<jf3!s=$>DS13g00>`S14g00?@S15Q11f4O2!sG$8QS16g008oS17Q!s%Fg009TS18O1O1S19O1S1:!s2%;O1!s$3S1<O2g003FS1=!ti$1]0S1>f5O1f4O3g0085S1?Q!tR$@;S1@!t4$@!tF4@Q!t-7O1S1Af5!t2$?`S1BQ13Q16!sX'!s%5!u,&CO1S1DO1S1E!s7%FO1S1G!s2%Hf5O2Q13f5!sq-!tW+D!tH,I!s,%JO2O2S1KQ1Kg01;\S1LQ!ud$f6f7O3O1!w]$!ti%Hf0O2S1MQ13f0Q!sa'NQ13g01^DS1Of1f<O2Q1Of:f<O2O2pB1000i201cpB1120!su$NQ!t4+1f;!t4%3Q1Of2f>!se%;f>!se,!s++120g00WnS1P!sn$Of0f=O2pB0!s@%5]S1Qg00_XS1RQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%Gg00`7S1S!~C%TO1S1UO1S1VO1S1WO1S1XO1S1YO1S1Z!#4G4!s$;S1[O1S1\!sPE!s$~!s$~!s$~!s$~!s$YS1]O3Q12Q!#6K,>!#6K&Q1HQ1[!sF-g00WQS1^!sN%?O2g01_US1_g019cS1`f0Q1HO2S1aO1S1b!so<Q!sj'@!sj$a6S1cQ!s[%d!s[6g01bMS1e!tq+A!sK,QQ1]!#:=,Q!#:=$fQ1?f0g00Q5S1g!sL$4Q1]O1O2O2!tB$cnS1hf1fB!sq$000i211i!s|$1O4!sr&3O2S1iQ!tH-B!tm1!tH'M!t>$Q1g!s=$4Q1[!t9'S1jQ!t7$C!t7'!t2,ig01H:S1k!v7-g!s%$^Q16Q!#?1+!#>3%lO1S1mO1S1n!t\%CO2S1oO2S1p!sZ$oQ1bO2S1qO2S1r!sp%g010AS1s!vf%eFS1tfAf0O2!t1$8O1Q1Qn010!s#$20000S1u!s^%Q3S1vQ!#?M$wQ!t7%xO2S1y!t<$s!u#$tf@!st@!sQ$vQ!#BG$z!sl&{O2S1|O2S1}O2S1~!vr%S!yA2=Q12f0Q1`!s%$!v5%nf5O2f4O2!vC'DO1S21Q1OfA!v-$2!w=$!sD'9O1S23Q1Of@!sD%4!w[$25O3i221z!tG$2S26Q!wL&g!wO'r!tb'7!tb,!s@%}!s@'8!s@'O2Q!sh6y!sN'9!sh3|!s@':!sh-!uh'!sh-!ui&!x[%DO2S2;!uQ%2;!xX%2<!|=3S2=!wU$25O3!uS%!tf'^Q1w!v#%BO2S2>O2S2?!tD02=Q1gf0!}Z-u!s+$zQ2;!#Bh$!t8/!w,$!t58zQ1Of?!t5%@O2S2A!t55!t^&2!wT$Bf0!st:!v%+p!vQ'C!vk3q!s@'D!uz,E!vn1!}Q%2B!uD'!xs&F!u7;n!t&'o!t&'G!ul,S2H!uE0!vQ-2<!sV'I!tZ,JO2Q!t92g00ogS2K!sh$!w3+oQ!#5T4S2LO!{p'2Q2LO3S2MeS2NQ2MQ!sg%!t/$!sH%4Q2JO3S2OeS2PQ2OQ!t10Of0fEO2S2Q!tt'R!t5,S!sk+6Q2SO3S2TeS2UQ2T!sk5FO2S2V!tw'QQ1]O3S2W!sh+8Q2WO3S2XeS2YQ2Xg00f?S2ZQ!#Nx$!se$[O1S2\!#6f$Q14Q2[O1O2S2!#7s$!#Oo+fdS2^g00gDS2_O1Q10Q2_O1g01WiS2`!uw$`!#52$XGS2a!u}$O2S2bf2g00h0S2cQ12O1O4f1Q!sF%!x3$dO4S2eg00hNS2f!sI$g00kZS2gg00iPS2h!s;'j;S2ig00jZS2jQ2jg00k:S2kg00l>S2l!tM%[2S2m!t^$m!s7%75S2n!u<%liS2o!uJ$nO2S2pg01YmS2q!s9$8O2S2rO3Q!s6&!#8?%2S2sO3S2t!sw%Q!sr$Q!sm&wO2!sU'7!sU+uO3!sL1z!sL,CO2S2vO3O3O3g01ecS2wg017XS2x!sX$!s+%t!sg02!s}$yQ2uO3!t&22!vc$zQ!sz&4g00n3S2{O7g00nSQ!v\&Q2kO2S2|g00o5f0f2!yd$sg010aS2}O2S2~!yL$sg011Af0f!~f$}O3dg011!uo$1Qf1O3O4S30i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!zi$6i274__x!|p%7i284__x!}H%8i294__x4!s4$9Q!zB-!~G/!#9x%0O2f1O2S31!#4w'f!#9j&zf3!#>7$!#:U%31Q1^Q21f!#:5'23!sI&3pB1126!s+$7!s+$8!s+$9f0Q1OfEfH!#Rf$FfHO2f9f:O4i2:7__arith!uX$:i2;4cstr!s4$;i2<5heq_L!s5$<i2=!s5$M!s5$=i2>6heq_XB!s6$>i2?!s6$B!s6%?!u`02HQ!#6D$gQ2?Q2A!uI-!u~+4O!|Z$!uW%Q2>!uX,Q2@O2O2S32O3e!#7i01!#3z&g01fJS33Q1nQ!#6^'4O6!#<o0!sU/ggS34Q2CQ!#89'!sU-|!sU4i<S35!sB${!#4Z$f?!sD%Q!#6=%!#5y$!#5:$YQ2XQ2\Q!#4/$2^Q!#3t-!#3>%!xb$6Q!#34'1XeS37!{Q,iQ!~}$Q!~x$hlS38!sB7Q2g!s=9l!|l,1HO2S39g00mLS3:Q2rO4Q2{O7S3;!sfBrQ3:!sl'JO2S3<!sa&O7g01ZPS3=Q2jO1Q!tl:!t/Eg018;S3>!#4F%39!t='!#\Z'9O1S3?O1O1S3@O2S3AO3S3B!tW+S3CO8Q2|Q30!~$%!}t%!}k%!}c%S3D!sz$N!#\g+!wE$EQ1?f!}-%HQ!t'%FO!#[l-!sb$Gf0fEf?O2!|4%!|+%!{{%!{r%!{h%!{^%O5!y\,y!y\1Q!yW&x!yW&@!yWH3DQ!tP$Ff@!tPU}!tP34Q29Q!#DX'!{X-~!sP67Q!#El'!sP-!#?C$g!#I%+0fAO2!#K&&!#J|$3H!sE/@O!x>+!sE&IQ1n!#IP0!#I^2b!#DR+S3J!#?A'3Kg01jRS3LQ3JQ!#MP/jg01l0S3M!#NG$g01lRS3N!#aM'BO3Q1t!sC%O!th$2fCO2Q1sQ!sL+3fDO3!#4i&^Q1Of5f!|L$O!uh+f1Q!uT/5fEO2Q!uGF_Q1`f5!}C$O1S3P!tS%!#8W+Q3O!#5G$3OQ!sD-!#M1,Ff5O2S3Q!#M4@w!so$!#97%!sa'E!#fC$!s^?z!s^&!#9D$f1!#D4&fEO3S3RQ3M!tO'S!vN,Ff5O3Q3QO2S3TQ1tfGf6O2S3U!vt0Hf7O3S3V!vw09fLO2S3WQ1g!vo$!v>$9!v>+X!#8A$Y!vA1W!vA&WQ!sG'Z!vD/f1!#Q><3[!v='WO2S3\!v@2If9!v@FW!tC%]!s,%^!vF-If8O3S3_Q3Mf9fIO2S3`!ux,9fI!z<%!sA&aO2S3bQ1tf:fJO2S3c!vO0;fKO3S3d!vO0=fPO2S3e!vO0=!#8+%fO1S3g!yj5e!vO&eQ!sD%S3h!sD'!ua'!v3%eO2S3i!v32Mf=O2S3j!v6De!t&%k!yS2<fLO3S3lQ3M!sr'm!u\,Mf=O3Q3jO2S3nQ1tfNf>O2S3o!v&0Of?O3S3p!v&0AfTO2S3q!v&0A!yS+r!t]%s!v&1q!v&&qQ!sG't!v&9qO2S3uO2S3v!sW$[!u]'!s?$wO2S3x!u`%S3y!uc+Pf@O3S3zg01O5S3{!u#&!tT%!t9%!sv%!t<'!sp%|!sp%g01m5S3}Q12fQfAfRf0g01mSS3~Q12fRfAf8O4S40O6!t>&QfRO3S41Q3{g01MWS42fKf0O1O2S43i2@3HeqpB212@O2i2A2E!#Eg$Af0O1S44Q1LQ3zO1S45Q!t|?Q!tw%46!ui&47Q!tu-Q!tn%AfQf4O4S48Q!tq$41Q43!tK,B4Hne!tM%Bf0O1i2C1bi2D1ri2E1ei2F1nn10212C12D01021112E1112F!sl$C!s+$Di2G2E!#H4$Gf0O1!u:$lO1S49Q3mQ3nQ!yT+3pQ!wc$44Q45Q2^g01?0S4:g01moS4;!#?y$!s-&O2S4<O1S4=Q10Q!s1%>g01T3S4!#W}$OfBfUO2Q!s5&!z/$B!z/&Q2^!sl%3O3S4@Q10!#CZ&nYS4Ag01oHS4Bf0f1g0207S4CQ12g020aS4!#@$$8O2S4Eg021KS4F!sD%25S4G!w[$HO2S4HQ!sR&!#O9'4I!t@%JQ!sY$!s+'C!s+$!s`$1nO2S4KQ4EO3!s?'EQ4IO3S4LO3S4M!s[76!t/+N!s?1wO2!sq$S4O!sv,!sA%QO2S4P!s:1z!sU+QO3S4R!t|%Sg01NYS4TQ!#Nl+22_!sl%!}A,!}O%`g023PS4UQ1tg023mS4Vf1O:S4W!wp$:Q4:!vL%4NO2g0256!x?&O1S4Xg025^S4Y!t'$tg026DS4Z!t9:Q!t4$Q4VQ4Bf0Q4JO<Q!sSLSO<O4i2H3lm!#PM$H!#Q/$O7i2I7fv_lis!#PW$Ii2J8hyp!s8,JQ47e!|',!{oIK4Hne!{q%K!s\ML2E!#B4$L!|M+_O1S4[!~a-Y!~[$!#<G'QQ3\O2Q!#;;$O3!~O&9fJf4O4!#4:%Jf9O3Q3{Q42f1!#42&\!~^,M4Hne!tG%M!t{MN2E!#St$N!t{+RO1Q3SQ3TQ!#?J'!#?>-!#?5$!#:^$3a!#Bu6!#>w&4]Q!#=V%3_!ur,4]!ur1!#7P&!uw6Jf9f0!uw+9fJ!uw+5!uw'^!uw'!w8-4[Q3`Q3bQ!#>1'!#=}-!#=t$!#E>'!u57!#={'!#=`+QQ3iO2Q!#<m,3l!#5e5!t4,!#;~$I!#;N&4_!#8C+!sv&uO2S4`Q!#;-$S4a!s|%zQ4=Q4>Q!#5:+Q4A!{g$f1!#3e,F!~b,3IO2Q!#4V&b!sA'!#3|1PQ4OO3S4c!s7'NQ4Q!#\L$S4dQ!#30,Q4WQ4XQ!~/'!}UMb!~&OdO<O4!}{1!}p%!}d&!yB&!vT-4`Q!#=_$S4eO3e!#<V+Q!#<K-!sX2!#<@$S4fO3Q48!#=l'AO3Q!|J,!~uQ!#;`,!#;X7!xq21n!xq+gQ!xS,!u#,gQ4e!{X+QfA!{X-AfQO3Q!{J2!uj+!y>NK!y6+h!y64cQ!#9+&i!xuhh!xuOi!xuIgQ4f!xb'!woQK!sTP!#67MO4Hne!#69$O!s\MP2_H!sZ$Pi!#_G'Q!#VL$!#8g$KQ32O3Q!#yY2!#yV'@Q3?O1S4jO1O1S4kQ2;O2S4l!z/$HQ2<O2S4mO2S4n!t'$0S4o!#Vo'1!#wJ,!s{$4kf6O2S4p!se%f5O2S4qO2S4r!#oa&S4s!#r:24l!t%'t!t%,!s@%m!s@'u!s@'O2Q!sh,^Q4k!#q1&;!sQ'v!sQ,S4w!ts+!#u113HQ1^Q2Q!#W]/!t3/r!#rv43HQ2JO2S4x!s|/!tU&2SO2f0!s`1!#pH%!v:'5!#L<%Hf!#t/$4yO!sm-4wQ4xO2Q4y!#db+!uw&!#[&,3!tT$I!#[&3!vc&!sP04kQ!v++!sP-n!sP34Q4tQ!w%+!#[~/2;!ti$k!vQ'!vK$S4z!#[/'4{!#[/'4|Q3LQ4{Q!y9'!sj$j!#3_&!#Hc&2fF!#Hc1!#cv%4}!#Hf0!#:OJ4kO2S4~!sC'H!#4K%O3S50!#:T0~!#G|/HQ4L!sM%1!#4Xf50!#4XM51!#4XG1^Q1Of1fEO2S52!wQ1!vY$1!vY%53O1S5!yl$O!zR-5!#\C%!{S%52Q!sI'!#5S$!$,c+!#38+4|!z?$g01RlS55!xx-QQ!xe-56!xe+57!#3_,g!|d'!#3k'7Q1lO1O1S58Q1dO!#s@%59O2S5:!sK$!#Wa%!$DJ%!#W_@6Q1EO1S5;Q2QO2S5<O2S5=O2S5>!sr1!$/e'F!$4X%5?!$-s@5@!t/'lO1S5A!t/&BO2S5CO2S5D!uq'E!#4T+g!uk,58!$,l&23f6!wN%^Q5;Q1OQ1HfD!|G$5F!s=&AQ1OQ5?!s='GO2S5Hg0271S5IQ56Q!t4'!uF$jg028NQ53Q!#~r2Of0f!sc$J!#~{65KO!#}l+5KO3S5LeS5MQ5L!sp8!ya$NQ!$6x4S5O!sp+8Q5OO3S5PeS5QQ5P!#~^4IO2S5R!vM'S!sk,T!sk+:Q5TO3S5UeS5VQ5U!sk5JO2S5W!sk'X!$#N'5Y!sk+<Q5YO3S5ZeS5[Q5ZQ!$#I'!sc$\O1S5]!$#I+5\O1O2S5^Q!#r@5!#r6+Q!#r18Q3CQ!#pIA!#r7F!yk$_Q3:!#|`&rQ39O3S5`!#p+%!slA5`Q3>Q3A!#pY'!#pVB!tC$!$9X+!#p;$S5a!$;7'Q53O2Q1?Q53Q3@O!#pY1f0f7f6!#o+I2!sx$!#3u$gQ16Q4jO1S5b!#3}%!|=2Q1cQ!#4f$c!~t+d!}x,53!vK$!|P$!}b2O2!sM1!#XK&!|e$!sR4O2S5eQ1hf2fG!tq&Q!#9~$!|G$fO2Q3MQ1Hf3O2!#cJ'!s6%3S5g!#4H%!$4]$!s2%!~F$s!sR05O3!us&1Of7fLO2S5h!#7V57!#7V%i!$=v&!v0-h!v91!sI$!v6$!#3:$!#cZ$5;Q5h!sa'!#5G,5?f7O2S5!#fw@5A!sd+O2!#d5&Q1Hf6O3S5kg01M;S5!z$$1H!z-$aQ5e!vR/!#ng%!ua'3fPO2S5m!ua63!ua&n!ua6m!ua1n!ua2!u9+!uf%m!uf9!zv$!ucB!sa&O2i2R2Hn!{;$Ri2S2HR!s2$Si2T2H!$VV$T!#5J&!#yg%!u6&oQ1?Q1H!|I+p!{L05b!ue%!sV,qO1S5!#Na$5s!{Z7!sG$t!{Z+u!uK-q!#3#%v!{]Dq!{],S5w!{`7S5x!wr+Q!#9|%N!s8$3~Q1sQ5vQ2}!su$!#3$$=!t+$tf1f0O2S5yQ2}!#vW&f2f1O3S5z!~y%!s;&1f0O3S5{!sa,!$%Y$5|!sa$!sR%S5}Q5z!sI,3f!v7$~!sI-g029e!tE%f0n20!u<'1!u=$000i2U1!#G/$U!s+$FS6!$[J$2Q5}!x%$U!s+$FS61f0!vd%!#:~7QO2S62!#;p66!yc$!uM$@Q63O3S64eQ64!sm8RO2S65!#;m666!sm+BQ66O3S67eQ67!#:}4SO2S68!#:}%6!$Ch'S6:!sh+DQ6:O3S6;eQ6;!sh5TO2S6!$>o&6=!#;g'6>!sh+FQ6>O3S6?eQ6?!#;d+!s`$@O1!#;a+6@!}8%!$-u2!$;A$!#;`'!#;#@xQ!$+<$39O3S6AQ2wQ5_!#:t'!#:C8!#40%!{_%3f0!#9^G3i2V1H!s3$V!#X'%sQ2}Q5v!#RI%!{C$1sQ13Q!}9+!|v'f0!|j7S6BO2Q!|@%!vq$Cf2Q2}f0O6!sl35;O2S6C!sS&!|['wg02:ES6D!|`35yQ6DO3Q1LQ5zO1S6E!|S'LQ5{O1!sM'|!sM$!|C&6FQ6E!s@'~!s@-g02:!|:BW!$-C%Wi2X!$-7%XS6!#lM$2Q6F!|9$W!s+$XS6H!|?&!#6F%!{U268!|;8I!{L/IO3S6JeQ6J!sd4<!|28K!{H/KO3S6LeQ6L!{H5UO2S6M!{H'N!sh,O!{H/OO3S6PeQ6!#E`5VO2S6!$F,&6R!|2,!$F,+HQ6SO3S6TeQ6T!|2,!s`$U!|20U!|2Gg02;FS6V!#DOT!|@%!$5a+!#8&$6W!#Cq&6!|RF!s]&3Q4!#CL%!|`K!|[26DQ5w!|[,w!|[06C!|X,!#9m56X!|S-1Q6D!|S16CQ1Q!|H%MQ5?Q1H!#BU-!s7%3S6Y!#={$!#<B$6ZO2Q6ZQ!#BS$6Y!#?f'Q1HfWO2S6[!#?g/!#<m%6\!#?[-6[Q5u!#?F66[!#?F+!#BC%A!s;+O2f1Q6Y!#8V7XO2S6]!|08^!yv+GQ6^O3S6_eS6`Q6_!sp8YO2S6a!|<8b!sp+IQ6bO3S6ceS6dQ6c!{U5ZO2S6e!{U'f!sk,g!sk+KQ6gO3S6heS6iQ6h!sk5[O2S6j!sk'k!|B,l!sk+MQ6lO3S6meS6nQ6m!|E,!sc$oO1S6p!|H-o!{1%qp-0!#9ZC!#N<9!#MrE5?O2S6rQ2wQ39!$@~&6s!#Nt&g01YIS6t!sn7f2O6!#M`<i2Y4__p!#et$Yp-0Q6Yf1!#M=,Yf0!zQ0]O2S6uQ!z>2u!z>;u!z>,!s@/A!s@+O2!#NBJi2Z1E!tv$Z!#w#&6YO1S6vQ!z<%!yP%!xi%!x&%6pQ6!$OJ$!s%'4?Q2_g01UhS6wg01VTS6x!#}I$;jS6y!$QU$U?S6z!sX$VO2S6{Q!s4&SO2S6|O3Q!sZ$Q!sU&2<SS6!#EE$<O2S6~!s?%!s['TO2S70!s4'UO2S7!#a:$!sL0RQ1S!ya$72Q6|O3S7!$QF&W=S74!#7D+O3S75!yy,e!yt`!#T]%v!yi'76!#U_+!zkW!$Rd,3HO2S77!$TP&!{,%bO2Q2sO3O3S78!tI$!$Um+!$Tz558O2S79Q!$Tm$zO3S7!$I7&5;O2S7;O3Q5_O3!#Bi&!u3_!v&&!$Jm'7<!v&av!$K4,<O2S7=!t$+>!t$+!vmGr!vb04kO2S7?!sC&77!vn&O3S7@!vp4!sg'7:O3S7A!s7&6W!sd';Q2rO3S7BO!$Wk+5_!wJ1AO2S7C!sO&DO3S7E!w7+O8!s$%!#ZG@!s+$7!s+$!#J5$!$VD1i!#Q,1!$Ug$S7F!#Pq1f3!#Ph&7G!xo$!#<]&13Q1Qf!sZ$HQ13f6!w8&I!t#%f4!#<1%4q!t#%J!s|+!sA%!t+%6!t++KO2S7L!#4}3f4O2S7M!#5#'Q!#4z$!s=%N!#4|$!%&q1!%&}0!$Ww94!#9X%]O2S7OO1S7PQ5tQ5rQ6uf1f:f>fXO8!#5zF!v|$P!#woL212S!s+$V!s21012!#ck$S!s+$Tf7f0f6f5f4O9!s8$E!#7%&5kO1!#@}$f7!#@|0f7O3Q5jO!#Wz&8O!#\I05?f9!#\I-;fPO2S7QQ!#Yf4;!#Ab$7R!#Yf47!#kW&!#W$$!sI%!#Yf-!wk%;Q7QO!#AA4!s;'!#[x,5?f!|;$SQ!#[s$5?!s+$!#[s2S!sr%LQ5g!#Gp%!u;$4fUO2S7T!u;64!u;&U!u;6T!u;1U!u;<TO!#<>9!s@'!z@$12O!#[U$!#[O$!#[I85?O2S7VQ1?Q5?!#[I&7WQ!#[I7!#F,&7XO1S7Y!sR%Z!}V2!u2$!sG$[!|Y+\Q!#Zw'7X!#[I$7]!#[IB7X!#JE,7^!#HZ77_O!#[I/5?fR!wZ'!x8%!uZ%3S7`O1!#R&%7]Q6DQ6GQ6Hf0!t_%!#O@3Q!#Ft67aO!#DP&EQ7aO3S7beS7cQ7b!#Ft7WO2S7d!#Ft67e!sp+GQ7eO3S7feS7gQ7f!sp06]!#E~%7h!sb,i!sb+IQ7iO3S7jeS7kQ7j!sb1a!sb'l!#Fb'7m!sb+KQ7mO3S7neS7oQ7n!#Fb+YO2S7pO1S7q!#Fb+7p!wN%r!#F_C!#P&V!#YR$6!#mB%7s!#YR/!#P$C!yj%!#O{f7]!#O{'7]!#O{%!{H+7\Q6BO2Q!z3%!v{$Cf3!#Og,!sP/!{K%t!sS&!z8'^Q2}Q60Q61!z8&!}u&!#F:@!#]M_!vk%!#Sm'!viF!#Sk&!veZ2}Q7^!ve,^!ve07tQ!#SF1!#\s+!sH+5!$jl$!}J3a!}J8u!{8+HQ7uO3S7veQ7v!sd4e!}>8w!sd+JQ7wO3S7xeQ7x!sd,6k!sS,!$-M'fLQ7yO3S7zeQ7z!#Pq4\O2S7!$js%S7|!}5,}!sh+NQ7}O3S7~eQ7~!}2,\O2S80!#Z5-80O1O!#A_-2Q!#IqO!#IDa!#Hp47:Q5_O3S81Q7C!#HDK!#GoD!#G7J!#F`4!#FR'5_Q!#FD$S82!#Fe+7DO3!#F'v!#Eq'7G!#wq%!zv%7HQ!#EK$!#E9'!#Du%QQ!#Df,!~X&!#Daf^O2S83O1S84Q7[Q7Y!#;Q%^O2f1f6f;fY!#DhJ!#D:=O!s+$!#D@0;f0f:f9f8f4O:!s:$!#DB'7S!#<_'1tQ7R!#5h$85!#<j-1`f<!#?9$86!#<t65!~P787!|S+AQ87O3S88eQ88!sd48!~P789!sd+CQ89O3S8:eQ8:!~P-=!sS,;!#>/,8;O3S8<eQ8<!sS-N!~;+8=!#=j,8=O3S8>eQ8>!~;,UO2S8?!~;0?O1S8@O2p-0!{6$!$'<S!#<\V39Q2w!#RC+O6S8A!}TC!$ud<!#\`93O6O7S8B!t#+!txW5`!#>H1!}qJY!vn&!#:s$1Hf0!#>],Q1BQ3E!%#x$!sF$4}!#>~0!}6:Yf0Q1?fBQ3FO2fBf;fA!$:A%!#?PU85!#;i'1tQ!{e$O!#F{$!#HH0!$ix0!#H2,3f!#J>'!#?}$!#G_'3f!#G_,8C!$+d:!vG$Cf:!#@O,!#Ii186!#Kl$!tL6!sA%!tL%!u0+2!uA'!tL'!tI;!~v&8C!~k2>!~k&D!#qf;<!~p8E!~2/EO3S8FeQ8F!sd4M!~p8G!~C/GO3S8HeQ8H!~C-!%7n+8I!~C/IO3S8JeQ8!#ry07d!t1%S8K!~|,!%9^+IQ8LO3S8MeQ8M!~|,WO2S8N!~|0NO1!~y~!~y7!#h,$!~y0O!~yC!#3CD!~dh!#s0,!#=YK!~f15?!~f2!~|'1!~|213Q1Hf2!%15&!sc%n!#t,5!#36FD!#36$Df9f=fCO5!#38[C!#38/D!|u-!#3=4!#Vl$!#T^%8P!}~=P!}~2!#u4;!~z3D!sz=D!~z3Q!#IF7M!~&8Q!|6+DQ8QO3S8ReS8SQ8R!sg4Q!~,8!$A{+FQ8TO3S8UeS8VQ8!$A{,8K!sV,!%B6+HQ8WO3S8XeS8YQ8X!sV,7h!~#,Z!sV+JQ8ZO3S8[eS8\Q8[!~&,XO2S8]O1S8^!~,-]!#78$_!zS'!#nQ2Q6w!#mk-!#m+&YO2S8`Q!#n22Q!#mz+{Q!#md%!#mF$Q!#mA0!#JK+!%CU+!s+1aQ12f5O2S8af5Q!%CW+4!s2-2Q!%Co/dO4!#K@d!#4P]!#r0$EO2S8b!#U~+!t>v!#Ac$!t3N!#mIa!#N/-81!#o?N!$HDV39Q3:!uT,!#CS:7O6S8c!#OLE!#O&U82Q!#mc5!#NdXi2[4__x!sF%[!#8Q0!#N~1!#8`&5!#8J-5k!#8V,!#nP35!#5G,7K!#52/!#9''9O2f:O2Q13f9Q1<O!$D:%f7Q!#g3,f8O!#f{0!sE%!#n@$9!#ft7f7O2S8d!s=2Af7O!#fp+!#:/:!#PaI!s+$[!#:Y-E!#:Y$E!#Py+ZO2S8eO1S8fQ1cQ1`fE!#9Z%gO1Q1_Q!s-%OfEfZO2!#nv%Bf6fDfUO=!#;AF!s+$!#Q::M!$h,OO!#ojOR!t<'0!#jF'O5!$eb25>!s@$1S8!#eg+8i!sC'C!sC'j!sC,kO!z1%3!$g+%!#;r+!$cv&23!x4%!xW%!$&A%EO2S8lO2S8m!s@&!$Xa&EO2O2S8nO2S8o!#;E%!%Zn35:!tY'p!tY'!s@'=!s@'q!ts,r!ts'!$g+1!$[;$5AQ2V!#>U'!$dG'S8sO2Q!tR45F!sq+!t^,1^Q2VQ59!sj5tf0O2Q!sq:G!sq08tQ8m!$gl%!uq5P!uw'!#?n$!$_M$dO2S8uO2S8v!w1%!$]M$8wO2S8!%EL%S8y!vB,!t=,f0!t<$Q8n!t=0S8z!w338v!so'{!w328w!s@'|!s@'O2Q!sh,!ty%!sQ%u!sQ'}!v;,~O2S90!vn1!wg023!wa$!sa%!t1/!u06!tC,23Q2SO2S91!t%2!t`0!wz%!#C&592!wK'!t47!#Ak$8~!#A]'4Q8~O3S93eS94Q9!$`332V!#CN695!sg+6Q95O3S96eS97Q96!sg05J!s_38!s_+8Q98O3S99eS9:Q99!s_1N!w7&9;!#Cc'9<!sb+:Q9<O3S9=eS9>Q9=!#Cc+HO2S9?O1S9@!#Cc+9?O1O2S9!%ea$!s%'!#l$3e!$JJI!$/8979Q!%]`$!$&z$zQ2sO3S9B!s9+7;Q2uO3S9C!s9,C!%\3%S9DQ3:Q9D!#lyA!v5$!#d1C!$f\30!#4|'1!#4|+!%Z5+5A!$[j$S9EQ9EO2!#c_>OQ5?fJO2!#5b%JO2f<f:!#YcH!th090Q91O2Q5FO2Q5GO2Q5HO2e!}T1!$rr/23Q!%f5'!$rH+!~@&!sP058Q!}a+!sP-x!sP34Q8{Q!~^+!sP,!#7I%0S9F!sS,LQ9FQ!#4>&!w-$!$r~05f!$rx&cQ!$rnU!%:%,58O2S9GQ4IO3!s9&23O2S9H!yB%I!sZ09GQ4L!$ry'9HQ4E!sM%J!$ryf9I!$ryM9J!$ryOFO2S9KQ5dO!#8l09KQ5c!z['23Q9KO2!$rW88k!%WM%5B!#3q%5!%^#&!#4~$!#4C$!#3h$!#32$9@Q9A!$CQD!#I#[6!$9W'9L!#MEC3>Q!%[b,!#xO;7W!#x?I!v2$r!v2'<!#6},!v2~!v2E!$FR+9M!sVE!v2I5p!v2Oi!~K$pQ!#B8'!~K-D!~u6hQ!#DW'4O6O5Q13Q57Q5HO2f:Q1!#b`&9!#hx'f5Q92O3S9NeQ9N!#<625J!#<67!$Uc+7Q9OO3S9PeQ9!$Uc,9;!sS,!#Yt+9Q9QO3S9ReQ9!#Yq,5S!#;s+!$U{+;Q9SO3S9TeQ9!$U{,IO2S9!$U{/9UO1S9V!$U~D!xw;!xJG:Q!%ek,!$%#<BQ5o!#Nt$!&A^&9!{i+S9X!x`B2Q13Q8lQ1OfCfEO2S9YO2f;Q5?Q!$y7$!$xK$!$wd$!$v}$5]Q5^!uo\!~GF!uoL7V!z&$?!uo+Z!uo,[!uoG!#=9$FO2Q1OfDfFO2O2f<fD!&DJ$3!s<%G!sE%EfG!#6f$hQ1H!%q'$!$k9,H!sB'5?fIO!$720I!sB&fG!#>L$!$<$&!s5$!s@%IfK!s@/!s5$S9\O2Q3MfJ!$Y40!s6%3Q1t!s@&O2Q1tfK!sL%!%YX-L!sO&3!#9%&!#NU&P!#@]+!tr&!s8$O2!sO/fN!sN,16!%8P$9]Q1OfM!sU'!$>j+fM!$Zp$9^!#Hn&!&%5$!&HN,Of1!&I\'N!v|&1fUO2Q7T!#UO,!~T$!&I025O3O1S9_!s]&2fW!w[%TfWO2S9`!#V73!sl$=!#3_/6!$AU$!#r@%f0f5O2S9aQ3!%iI/S!%fsH!%8]5!%uN2GO!%4r$1^Q21!$?{%!#=<%1OfRfUO2S9!sn$!wj&!wa$VO2S9cQ1Of5fV!sY%!zf'!uj&6fW!s>,fUfXO2S9dQ1Of7fX!s@+!y^$8fY!s7+!xp1ZO2S9e!xs2!s;$f!xv49fZ!u2'!xn%W!sP%g!xq%i2\2H!#G/$\i2]5Hdse!$vi$]i2^5Hd25!#G;$^i2_!s5$!#GP$_i2`2R1!s2$`i2a7Hsecmax!s7$ai2b6Hdo!s6'bi2c4Hnds!s4$ci2d4Hdom!s4$di2e3!s3$012eQ9W!yP,N!zT$!z34TO!#Hc&TO2S9h!z=B!{A&iO!&PK+V!wR%S!wj%!z;FM!z;1!~1&!z90R!z9lFO2fE!z9+9h!z91Q!ul%j!z93!zO$kQ9k!z3/VO2Q9c!s8%9`Q6[O!#5O0!z0$f5Q5?!#o?3e!#S|7!$b>+IQ9lO3S9meS9nQ9m!sg4j!#>H7o!sg+KQ9oO3S9peS9qQ9p!#oP,!#WO'S9r!sV+MQ9rO3S9seS9tQ9s!t?1Of0f]!t='S9u!#>`+v!sh+OQ9vO3S9weS9xQ9wQ2ZQ7OO1S9y!v4&7PO2S9zQ!#9wBQ!ui%!u-%!t\%!sx%9yQ9z!$E5Z6s!$DU=6Y!$DJS!xv,YO2S9{Q1OfV!s2%|!#ub5j!x`8!$>,+JQ9}O3S9~eQ9~!sd37{!x]7:0!sd+LQ:0O3S:1eQ:!$&2,9!%Il'S:2!sS+NQ:2O3S:3eQ:3!xW5^!t7,!xT&:4!sb+PQ:4O3S:5eQ:5Q2ZQ8!&[~&QQ84!$$Z'1!#uM/g01TSS:6!#u30}Q12Q9]O2S:7Q6{O3S:8!#uZ$!sP+:8Q72O3!#v5+!$c}&:9Q7!%C3&!#u];aQ12f2O2S::f!s;+!yC%f3Q2bO4!#u9D!#Zc@sQ3:Q2u!#K]&:;!#rw_!$b9%!su,<!#uEv!#vW%9O2S:=!$mA/!#uPD!#Nz\:=!#t/A6O6!#t+,!#^zE7B!#^=,!$gS$:>!#s{+!sE+!$b~$!y~%?!#^z$:@!$Ctc!s+$!#t$43f1!$9,$!#t-%!&%3$!$,R66O2f7!#9#%gQ7M!#?T$!#t0$S:A!s;,9]f6O2S:BO!$D3U!s+$!$qS$f]Q1JO2f]Q1Of]f`O2!#4m%!s0&1Hf`O2f6fEf>fWO9!#5\Fi2f5Hs25!$Dj$f!v3$\!s+$!$W=$^!s+$_!s+$`!s+$!$Vq$b!s+$c!s+$dfNf0fHfFfEfDf=!$D\'!$c+$!$D\'9^O1Q3MfNQ5?!#Ih-!s6$3Q1t!s@&O2Q1tfO!sL%!#Ih-P!sO&!#Cv,9hO!#Cl0!$^v'!#Ci,RfT!#Ci,!#>Y%!#IS+Q!$\+$:C!#o8&!#`K$!#AZ,S!#IS7Y!w<$f4fYO2S:D!#BE7!#IK,[!sU%Xf[O2S:E!#B6G!%jv+Q!#IB3W!#B/kKO2!#Nz$^Q21Q:D!#B/,9|!#A~+9eQ1Of5!#GV&!#<&&!uE$FQ1Of6f[!sA,fYf\O2S:GQ1Of7f\O!#I21]!s7%!w%'9!#FJ'!#ID3!$a6%!xS-_!xS6:!sN,!#I>$\!sM'O2i2g6Hn!#Hj'g!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$!#If$!$>/$eQ9Z!u+,R!yQ$!y04XO!}P'XO2S:H!#HPB!sk'!y@&ZO2Q9g!y7Ha!#HG1!|h%!y>0V!y>lJO2!#UU$!y>%H!y>/dO!#H>1YO2Q9{!xb%9fQ9f!s1%:EQ:F!xx-Q5?!y>%IO2Q6vf6!#_:+!u\+1Of0f_O!%@C7:!&Th+NQ:JO3S:KeS:LQ:K!sm8`O2S:!$DR7:NO!#AY,NO3S:OeS:PQ:!&UZ5aO2S:Q!sh3R!sh+RQ:RO3S:SeS:TQ:S!sh5!tO+S:U!#C,+V!sh+TQ:VO3S:WeS:XQ:W!#`@+bO2S:YO1S:Z!ve'4Q:YO1O2S:[Q!#^TBQ!v;%!uO%!tk%!t/%:ZQ:[!$fyw!$6^$!#j/'!#I<=7`!#I<Z1Hf^!},$f[f^!zX$!xm2:!$?r7:\!w8+OQ:\O3S:]eQ:]!sd4!$?o7:!%5:+QQ:^O3S:_eQ:!%57,:U!sS,`!sS+SQ:`O3S:aeQ:a!y25c!#I64!%5Y+UQ:bO3S:ceQ:c!y+,cO2S:d!#fF-:d!$b40!$?f$!#I:758O2S:eQ71O3S:f!#I:16|!sS023O2S:g!$?v&!$@_2!%/G$!%c|$CO1S:hO1S:iO2S:j!$@o4:7!$A9&XO2S:k!sE+:fQ70O!$@z+O!#JG>!#J=$dO4S:l!#J-`r!#I71m!#J-fs!#G`&!srB:!%,`ar!t<0S:n!#H\H!#HC-!$$1+sO3Q!#H5_Q1!#G{,!&]'$7H!z]%!%\,$3f3!s/&Q!#GU$1^Q5;f5O2Q!#GRRf0Q1OfbfeO!#<h&!s0&1HfeO2f6f8fJf;!#y|%!#G:Ch5Hs25!sS%h!uD$g!s+$!#G@TRf0fLfJfIfHfAf>f=f<f8f4O@!sF$!#GB':CO1fHQ1HQ!$Lu$!$L:$!$Kh$!$K>$8^Q8_!#8'D!seA!$KL470g02=<S:o!%:A$=!&wN$v!$\J&:p!}j$!$K73S:q!$WM~!{4%!#9'0S:r!#STw!%Ad0O6S:!%Af'Q8A!{ZE!vO$=Q!%J'$?!#P9,S:tQ9i!s5-u!#CF&Hf2!$bj?f0fXf6f:!$Uz%!#;JG9hQ9jO2fIQ5?Q!%$?$!%#S$!$~u$!$~?$7qQ7r!#`MD!seA12Q!xlP!w~E!w8/O!w8I:tQ!vn+5?!vnEYf7f;!vnO!#3M$UO2S:vQ9b!#?747d!#?77!$ye+FQ:wO3S:xeQ:x!#b,3]!#?77!$yv+HQ:yO3S:zeQ:!$yv,7l!sS,{!sS+JQ:{O3S:|eQ:|!sS,6f!#?$+!#c/+LQ:}O3S:~eQ:~Q2ZQ8e!#a8+f!#a84!$Wb;!#>z$AO2S;0Q8`!#=q2jQ6{!s:2;0Q71!sN3eQ70O3!#3n%!$X'P8a!$Wga!#<?Fv!#=UI!#`Z]DO2S;1!#GL2!t>v!t3%!#agM!$[$D!#dbD!#A|D!#bu\;1!wd'!$Wc/!#A#K9C!#A&%:?!&w/'!#A#/!#b<]!$WD=3f0!$hG+f5!#9/0!s<&6!#bX23Q1Qf6!#Aq$5!s/,7O!$WC,:O2f;O!#bt&8d!#Y/$!$W4$!#BB+9O!#Xx%f:!#H%$!#BI=!#B[C!s+$!$VY33fZ!#c5$ZQ!#[K$Zf\O2Q:I!#Bu%\O2f7f8f<fAfEfFfT!$V:M!&z[$hi2i!#Zv$!w;%i!$V8Og!$V8O\i2j2H1!s2$ji2k2H!x{%k!s+$!$Wl$]!s+$!&DI$_!wG'm!$MS$!#c8+YO!#];,B!$UA$!wc$!&30,g02>FS;2!&-X%;!sq$5Ag02?WS;4f!&N$$;5O2i2l1!#]0$lS;6Q1QQ1\O3S;7!#XF,6Q1@Q:hO1O1S;8Q;3O2S;9!s[':!s['Q1^Q;8f8O2S;;Q5IQ;6Q!sD'!sq$BQ!'=k%!uD$!'=f$\O!'=f'2A8f1!$2Z,;2!s5%!sB$BPf!#</35W!#</6;!$N^+9Q;<O3S;=eQ;=!#Zm7KO2S;>!#<86;?!sm+;Q;?O3S;@eQ;@!#St4LO2S;A!se3B!se+=Q;BO3S;CeQ;C!se5MO2S;!&5/&;E!#<_';F!sh+?Q;FO3S;GeQ;G!#Ta+!s`$H!#Ta-;H!#Ta$!'B#&!~8$?!$ap%!$G\$@Q!'Xy%;IO2S;J!sU/!x%$KQ1?f8Q;IO2O2f!$r6$Qf9O2S;LQ1?f:Q!s[%!$yeV!#;tC!&zo&5_!#ql%!tt%M!%8RW8!sH;!tUF;M!#7m&7!#7eDS;N!x=$?f0!v;&!vR$!wQ&7HQ1?f!uA%!#ek56S;Of0f<f1f2!#E6+012!%gf$k!%tX$!%tV/!s/&!sR$!$<sA;4f2O1!#YF&@!&yD,;PO1S;QO1S;R!|q$D3f!$Yn3;>!|q8!$C\+:Q;SO3S;TeS;UQ;T!sg4A!|k8!#c-+<Q;VO3S;WeS;XQ;W!sg,;!&={'S;!&9g+>Q;YO3S;ZeS;[Q;Z!|_5N!#dH';\!|\,]!sh+@Q;!s8$^eS;_Q;^!|_,NO2S;`O1S;a!|b-`!#6'$bQ1BQ!|++!|F&!{y%9!|<'7!xh&:!}-%;!sN%;NQ!xQ$=!xQ4!#Uf$j!xQ_!&99&;4f3!~[%3!s2&Q5;!#cN6;A!xA8cO!#5E,cO3S;deQ;d!sd4D!x>8!%Pz+=Q;eO3S;feQ;!%Pw,;\!sS,!%pX+?Q;gO3S;heQ;!%pU5O!#cN3;!%QO+AQ;iO3S;jeQ;j!x2,OO2S;k!#5k/k!#5k&!wt+!}Z'^Q;2f:fQO2S;l!#;j$Q;4f:!%$F&^Q;8Q;l!xJ$8!xJ&;!xJ%<!#5]'!s%%!%GW,!#azD!#`7b!$,L$!#5w$RO2!#5rU!tDWuQ3:Q!%h++;m!#GTH!%gC'!$&u%!$'3&!u:$!$'#,;8O2S;n!%g#$;o!#ane!%e{$!vB%!s3&5!$vo-4!xa%!$w[&^Q;8!&Um$!#F:Lf0Q8@Q;4f>O1Q;2f>fUO2f5f;f<fP!#ae&i2m2H!&W7$!$A~$\!~P[!s+$j!s+$!#Dh%i2n2H!#CH$!&VS$l!$t@+!z}$!|^%;!tM%lS;p!#Ck+qO!#Jk'!ut&9O!#wl&2g02EPfFfB!#3Z%qQ98!#3T45N!#3T7!$>U+7Q;!x>$seQ;s!sd4R!#3T7tO!#CH,tO3S;ueQ;u!sd,5X!sS,v!#4g-vO3S;weQ;w!t90;>!#3N2x!#4_-xO3S;yeQ;y!#3N+KO2S;z!#3N/z!#ov,!#os+|!#W},|!#W0$!#n-$!#n+A!#Vg&!#32C!#kLI;o!|_,;n!$ld$;{!|T+!|NG!uR&13f0!#@K$!#IJ&1!|,+!#OS0!{s+f0f?!w2'2!#<r,l!z''f6!#^zHi2o3HD!'F{$o!sx'!#K2$1!#K/'33Q;8Q!{0+!$^W';7Q;;O2g02FlfG!'9]$3Q1gQ9<Q!zQ%>fG!x3$!&H-%>fHO!$u6+f<f9!$td$!{h%f0fGfB!%:9%gf;f8O2fG!t-$HCfIf!%DA'Q1gQ5YQ!zI$9VO3Q!#AA$!#@^$!#@4$!#?P$;aQ;b!w+'!#jj5Q:9!#]T<!#tIb!#qV$r!y0&|Q2w!#tW+!#8gB!#8:J;|!#8r/!#rO[!vt&!zF%S;}f!$+J$f3!#7e+gf!%Aq%<!#G{6!#7J1!%,s'PO2O1fBfCf6fK!%A_H!t<&=!'{Y$!s'$!#6]$!$-\0=O2!sH%!$O}$!$3w%!$O}&Hf!$mR$2!z++!s%7^Q:if?O!#{F$CO1S;~!$|5%!#B_+2!#PB$Q;5!|r3O!#{~'7!+#c,I!'mC/<!&_g%;PO1S<1O!'Dp'!s%@;PO!'n<:<2!sj6G!sG/!tf$!uS$21!$_p$!ts%m!sE%4!#9i+!$a5%!$`<-!s6&O!$a5&L!sB/!s6%!sB$fK!v3$!sA'!s5%!s@'N!s@1N!#G=61Of0fPO!$2C7<!%#N+?Q<5O3S<6eQ<6!sj362!#:m6<!%\;-<7O3S<8eQ<!%\;065!s\3!%\3-<9O3S<:eQ<!%\3-9!#:m'<!%\3-<;O3S<<eQ<<!#:m+SO2S<=!#:m-<=!$'e0!s%>!#l+7:g!$&X&ZO2!#kY4!#l=3!#l\$3HO2S<>Q!$'0,!sl&WO2!s7'{!$'J&o!s+$p!#lb4;0!#lb%!t_1!$OQ$!s4$<>!#m#,!s$,!%F6X<O2f8!%F3<!$O~/6!sZ&:O2O4!#m^$!sv/!sL&5!sL&9O2O4f3!sD27!sD&;!sj%!#nEa!#8:$!#i_+!#I{_!#9<'qQ12Q3?O2S<?!#IC$!$N`+!t0`!t#$;PO2S<@Q3:Q!#@S'!u/g!$,u'!#pF$:O2O3S<A!$Oo+8bO3S<B!#Ke%!s[2v!%/X':?!si'lO2S<C!#lg,!utgQO2S<DQ3:!%1]>!w>$9BO3Q<AO3Q<B!tQi<DQ2w!t:1?!$1E$!s4&7!'gs%!ufh!&9n$AO2Q3>!yXj;1!#?k/!#Q\Im!s+L!#Qj,:iO2!%6,%!#Qz$~O2O3Q!'kV/!s[/p!vg&!'lU,y!#s=%!s6'zQ!yd&3Q<@!t#+<0!t#%!s3%1!s3/2!s3/3!';r$!zy12yQ:=!sJ,4O2!#tT9!#tVZi2p4__x!sF%pi2q4__x!sN%qi2r4__x!sV%ri2s4__x!s^%si2t5__x1!%/q$ti2u!s5$!&I\$ui2v!s5$!#<?$vQ!#:IF!#Dh$;}f7!$TX&f1f:!$Xx'f7!#L6%!%Lk%!$OS+f=O!#QI$A!+?Y$!s?,6!s?%9]!%Lw&Q13f<!#C</58!se'23!#VL+5!+@L%!s}&?!sd'!#Q,%1gQ!'0t'!t$%3Q1?Q1A!#Du$3f>!#Fk,!#D\;8O!z4%!#Ee2!%P3'^Q21f;!tV'23!+Bo$O2!u$$<0O!ye%!y]$Q!#C20>O!yC&!#x+P!#HR7!#x23p!s+$q!s+$r!s+$!$t+$t!s+$u!s+$vf0Q:vQ9kfE!#BC,!'%;-!#Ae&Q8@fT!#GK1V!#GK7Q9bQ1OfSfUO2fFfGfHf;f<f>f?f@fAfNfPOD!#J4F!s+$!'>n$!#Z-/Q!#e?/!${Y/J!$Rz3I!$Rz[f8O6i2w3HL!'rx$wi2x3Hlm!s3$xi2y5Hspan!s5$y!s+%i2z5Hd!'Ll&zi2{5Hdom!&R2${i2|2R!s2%|i2}6Hrow2!#T6$}!s+$`i2~4HMn!sz%~i304HL!s4%30i312!'t2$31i322!'tN$32i331!to$33i341!sv$3!'W8$!$@</i354HsecpB013!#3s$di365Hslen!s;$6i374Hext!s4$7i384H!sB'8i394Hen!se%9i3:3!sr'!#k-$ei3;4!sq+;i3<4toks!s4$<o").
Qed.

(** ** Assembly support: pipeline frames, guard shapes, kraft bounds *)

Lemma zho_tr_settree_other : forall k t s j, j <> k ->
  ts_trees (set_tree k t s) j = ts_trees s j.
Proof.
  intros k t s j Hne. unfold set_tree, set_trees. cbn [ts_trees].
  destruct (Z.eqb_spec j k) as [E|_]; [congruence | reflexivity].
Qed.

Lemma zho_tr_settree_same : forall k t s, ts_trees (set_tree k t s) k = t.
Proof.
  intros k t s. unfold set_tree, set_trees. cbn [ts_trees].
  rewrite Z.eqb_refl. reflexivity.
Qed.

(** the S2P L tree is the scan-guarded built L tree *)
Lemma zho_s2p_ltree : forall ts,
  ts_trees (S2P ts) TK_L
  = t_setlen (ts_trees (build_tree TK_L ts) TK_L)
             (ts_maxcode (build_tree TK_L ts) TK_L + 1) 65535.
Proof.
  intro ts.
  unfold S2P, build_bl_tree. cbv zeta. cbn [snd].
  rewrite g6_tr_setoptlen.
  rewrite (build_tree_tree_other TK_BL _ TK_L)
    by (intro E; discriminate E).
  rewrite (zho_tr_settree_other TK_BL _ _ TK_L)
    by (intro E; discriminate E).
  rewrite (zho_tr_settree_other TK_D _ _ TK_L)
    by (intro E; discriminate E).
  rewrite (zho_tr_settree_other TK_BL _ _ TK_L)
    by (intro E; discriminate E).
  rewrite zho_tr_settree_same.
  unfold scan_tree. cbn [fst].
  rewrite (build_tree_tree_other TK_D _ TK_L)
    by (intro E; discriminate E).
  rewrite (build_tree_maxcode_other TK_D _ TK_L)
    by (intro E; discriminate E).
  reflexivity.
Qed.

(** the S2P D tree is the scan-guarded built D tree *)
Lemma zho_s2p_dtree : forall ts,
  ts_trees (S2P ts) TK_D
  = t_setlen (ts_trees (build_tree TK_D (build_tree TK_L ts)) TK_D)
             (ts_maxcode (build_tree TK_D (build_tree TK_L ts)) TK_D + 1)
             65535.
Proof.
  intro ts.
  unfold S2P, build_bl_tree. cbv zeta. cbn [snd].
  rewrite g6_tr_setoptlen.
  rewrite (build_tree_tree_other TK_BL _ TK_D)
    by (intro E; discriminate E).
  rewrite (zho_tr_settree_other TK_BL _ _ TK_D)
    by (intro E; discriminate E).
  rewrite zho_tr_settree_same.
  unfold scan_tree. cbn [fst].
  rewrite (zho_tr_settree_other TK_BL _ _ TK_D)
    by (intro E; discriminate E).
  rewrite (zho_tr_settree_other TK_L _ _ TK_D)
    by (intro E; discriminate E).
  rewrite !g6_mc_settree.
  reflexivity.
Qed.

(** clean three-way split of the L-symbol range *)
Lemma zho_wsum_split3 : forall (f : Z -> Z),
  wsum f 0 286 = wsum f 0 256 + f 256 + wsum f 257 29.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZHOCaseB ()) [] "#'G'p%1p%2p%3p%4p%5p%6p'2p'3p'4p'5g003`S10Q10pB1000g01H:S11Q10g00Q5S12g00WnS13f0g005]S14g00_XS15Q!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%Gg00`7S16O1!s$[S17!sKE!s$~!s$~!s$~!s$~!s$[S18O3S19Q13f0Q12Q14g00>`S1:Q18O1O2S1;g01BLS1<!yT$6O1Q17O2S1=O3S1>O2!#6o$3FS1?Q10!sm&2Q13f1Q14Q!t0%@f1g008QS1Ag00@;S1BQ!s%7g009TS1C!tk%DO1S1EO1S1FO1S1GO1S1HO1S1IO1S1JO1S1KO1S1LO!t>'Ag008oS1MQ!sJ%NO1S1OQ17O3O2S1PO3i201zpB0120Q11Q1!t~%!uu$;!uX'O3!v/,;Q1:!s>+1O2!sr&!s_$?!se'@f0O2Q1PO3!t$'!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%Hg00fdg00gDS1QO1g001KQ!s0%1WiS1R!sM$!s+Kg01XGS1SQ10p+041O2p+021g00h0S1TQ10O1O4fpQ!sI'31O2O4fP!sk'!s=&2Q!s`$1Q!sO,QO2O4O4f@!tJ7!t?'A!t?%AQ!t:+p+01A!sl,A!t=$`!t=3a!t=%a!sO,a!t=%O4f8!ui=!tE'9!tE%9!tE,fx!sq,9!tB$X!tB3Y!tB%Y!sO,Y!uY&H!t:?I!t:%I!uY1I!sl,I!t=$h!t=3i!t=%i!sO,i!uY'O4f4!u[=!tM15!tM%5!ua-t!sy,5!tJ$T!tJ3U!tJ%U!sO,U!ua&D!t:?E!t:%E!ua1E!sl,E!t=$d!t=3e!t=%e!sO,e!x<+<!uYE=!tE%=!uY-|!sq,=!tB$\!tB3]!tB%]!sO,]!uY&L!t:?M!t:%M!uY1M!sl,M!t=$l!t=3m!t=%m!sO,m!x<,O4f2!u]=!tU73!tU%3!ui-r!t%,3!tR$R!tR3S!tR%S!sO,S!ui&B!t:?C!t:%C!ui1C!sl,C!t=$b!t=3c!t=%c!sO,c!xD+:!uYE;!tE%;!uY-z!sq,;!tB$Z!tB3[!tB%[!sO,[!uY&J!t:?K!t:%K!uY1K!sl,K!t=$j!t=3k!t=%k!sO,k!}Z-6!u[=!tM17!tM%7!ua-v!sy,7!tJ$V!tJ3W!tJ%W!sO,W!ua&F!t:?G!t:%G!ua1G!sl,G!t=$f!t=3g!t=%g!sO,g!x<+>!uYE?!tE%?!uY-~!sq,?!tB$^!tB3_!tB%_!sO,_!uY&N!t:?O!t:%O!uY1O!sl,O!t=$n!t=3o!t=%o!sO,o!}Z/O4f1!u_=!t]=2!t]%2!uq-q!t1,2!tZ$Q!tZ3R!tZ%R!sO,R!uq&A!t:?B!t:%B!uq1B!sl,B!t=$a!t=3b!t=%b!sO,b!xL+9!uYE:!tE%:!uY-y!sq,:!tB$Y!tB3Z!tB%Z!sO,Z!uY&I!t:?J!t:%J!uY1J!sl,J!t=$i!t=3j!t=%j!sO,j!}b-5!u[=!tM16!tM%6!ua-u!sy,6!tJ$U!tJ3V!tJ%V!sO,V!ua&E!t:?F!t:%F!ua1F!sl,F!t=$e!t=3f!t=%f!sO,f!x<+=!uYE>!tE%>!uY-}!sq,>!tB$]!tB3^!tB%^!sO,^!uY&M!t:?N!t:%N!uY1N!sl,N!t=$m!t=3n!t=%n!sO,n!}b/f3!u]=!tU74!tU%4!ui-s!t%,4!tR$S!tR3T!tR%T!sO,T!ui&C!t:?D!t:%D!ui1D!sl,D!t=$c!t=3d!t=%d!sO,d!xD+;!uYE<!tE%<!uY-{!sq,<!tB$[!tB3\!tB%\!sO,\!uY&K!t:?L!t:%L!uY1L!sl,L!t=$k!t=3l!t=%l!sO,l!}Z-7!u[=!tM18!tM%8!ua-w!sy,8!tJ$W!tJ3X!tJ%X!sO,X!ua&G!t:?H!t:%H!ua1H!sl,H!t=$g!t=3h!t=%h!sO,h!x<+?!uYE@!tE%@!tE1@!st,@!tE$_!tE3`!tE%`!sO,`!u\&O!t782P!sW%P!sW,P!t$$o!sO230!t`%!tr-0!}H/O4O4g00hN!t}$g00kZg00iPS1U!s8'j;g00jZS1VQ1Vg00k:S1Wg00l>!#Q`$[2S1X!tB$X!s7%YmS1Y!s7$CO2!s<%Q!s7&BQ1C!#]D$!s</M!s<8D!sM6!sf&1S1Z!t%6M!sD+[!sb6!sD,\!sD3E!sU6DO1S1]!t46ZO1S1^!sX6!s?$_!sX6[O1S1`!sX6!s?$a!sX6\O1S1b!sX6!s?$c!s?3F!sP6EO1S1d!t&6]O1S1e!sX6!s?$f!sX6^O1S1g!sX6!s?$h!sX6_O1S1i!sX6!s?$j!sX6`O1S1k!sX6!s?$l!sX6aO1S1m!sX6!s?$n!sX6bO1S1o!sX6!s?$p!sX6cO1S1q!sX6!s?$r!s?3G!sP6FO1S1s!t&6dO1S1t!sX6!s?$u!sX6eO1S1v!sX6!s?$w!sX6fO1S1x!sX6!s?$y!sX6gO1S1z!sX6!s?${!sX6hO1S1|!sX6!s?$}!sX6iO1S1~!sX6iO1S20!sX6jO1S2!#3>6!s?$2!sX6kO1S23!sX6!s?$4!sX6lO1S25!sX6!s?$6!sX6mO1S27!sX6!s?$8!sX6nO1S29!sX6!s?$:!sX6oO1S2;!sX6!s?$<!sX6pO1S2=!sX6!s?$>!sX6qO1S2?!sX6!s?$@!sX6rO1S2A!sX6!s?$B!s?3H!sP6GO1S2!#8o6sO1S2!#8K6!s?$E!sX6tO1S2!#5Z6!s?$G!sX6uO1S2!td7!s?$I!sX6vO1S2J!sX6!s?$K!sX6wO1S2L!sX6!s?$M!sX6xO1S2N!sX6!s?$O!sX6yO1S2P!sX6!s?$Q!sX6zO1S2R!sX6!s?$S!sX6{O1S2T!sX6!s?$U!sX6|O1S2V!sX6!s?$W!sX6}O1S2X!sX6!s?$Y!sX6~O1S2Z!sX6!s?$!#>>3BQ20O1S2!#>93M!s?&!#>$521O1S2!#>$5!s?%!#>$522O1S2!#>$5!s?%!#>$523O1S2!#>$5!s?%c!sX64O1S2d!sX6!s?$e!sX65O1S2f!sX6!s?$g!sX66O1S2h!sX6!s?$i!sX67O1S2j!sX6!s?$k!sX68O1S2l!sX6!s?$m!sX69O1S2n!sX6!s?$o!sX6:O1S2p!sX6!s?$q!sX6;O1S2r!sX6!s?$!#=^52<O1S2!#=^5!s?%!#=^52=O1S2!#=^5!s?%!#=^52>O1S2!#=^5!s?%!#=^52?O1S2!#=^5!s?%!#=^52@O1S2!#=^5!s?%!#=^52AO1S2!#=^5!s?$3!#=^52BO1S3!#=^5!s?%!#=^3!#7/3MQ1HO1S33!t&6CO1S34!t&6!s?$5!sX6DO1S36!sX6!s?$7!sX6EO1S38!sX6!s?$9!sX6FO1S3:!sX6!s?$;!sX6GO1S3<!sX6!s?$=!sX6!v1$>!sX6!s?$?!sX6IO1S3@!sX6!s?$A!sX6J!#Nu6!s<7BQ2K!sR8K!sR8L!sR8L!sR8M!sR8M!sR8N!sR8N!sR8O!sR8O!sR8P!sR8P!sR8Q!sR8Q!sR8R!sR8R!sR8S!sR8S!sR8T!sR8T!sR8U!sR8U!sR8V!sR8V!sR8W!sR8W!sR8X!sR8X!sR8Y!sR8Y!sR8Z!sR8Z!sR8[!sR8[!sR8\!sR8\!sR8]!sR8]!sR8^!sR8^!sR8_!sR8_!sR8`!sR8`!sR8a!sR8a!sR8b!sR8b!sR8c!sR8c!sR8d!sR8d!sR8e!sR8e!sR8f!sR8f!sR8g!sR8g!sR8h!sR8h!sR8i!sR8i!sR8j!sR8j!sR8k!sR8k!sR8l!sR8l!sR8m!sR8m!sR8n!sR8n!sR8o!sR8o!sR8p!sR8p!sR8q!sR8q!sR8r!sR8r!sR8s!sR8s!sR8t!sR8t!sR8u!sR8u!sR8v!sR8v!sR8w!sR8w!sR8x!sR8x!sR8y!sR8y!sR8z!sR8z!sR8{!sR8{!sR8|!sR8|!sR8}!sR8}!sR8~!sR8!s<6BQ30!sR7!s<7BQ31!sR81!sR82!sR8!s<6JO2g00li!s3$4O2S3BO3!s$~!s$~!s$~!s$~!s$~!s$ZS3C!y:'!y@/NO2S3DQ3BO3!z,43!z,83!zY84!sR84!sR85!sR85!sR86!sR86!sR87!sR87!sR88!sR88!sR89!sR89!sR8:!sR8:!sR8;!sR8;!sR8<!sR8<!sR8=!sR8=!sR8>!sR8>!sR8?!sR8?!sR8@!sR8@!sR8A!s<$!#4Q^S3EO3O3g01ec!t,'!s+$3CQ3DO3Q!sF$4g00n3O7g00nSQ!#zo%Q1WO2g00o5f0f!s/$gg010AS3Fg010aS3GO2Q1?Q!s6$1Af0f2O2Q3GO3dg011m!t;$4f1O3O4i214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1pB0124i254__x2!s4$5i264__x!$Y_$6i274__x4!s4$7i284__x5!s4$8i294__x6!s4$9i2:4__x7!s4$:i2;4__x8!s4$;i2<4__x9!s4$<i2=5__x10!s5$=i2>!s5$!t\%>i2?!s5$!t]%?i2@!s5$!t^%@i2A!s5$!t_%Ai2B!s5$!t`%Bi2C!s5$!ta%Ci2D!s5$!tb%Di2E!s5$!tc%Ei2F!s5$!td%Fi2G5__x2!td%Gi2H!s5$!td%Hi2I!s5$!td%Ii2J!s5$!td%Ji2K!s5$!td%Ki2L!s5$!td%Li2M!s5$!td%Mi2N!s5$!td%Ni2O!s5$!td%Oi2P!s5$!td%Pi2Q5__x3!td%Qi2R!s5$!td%Ri2S!s5$!td%Si2T!s5$!td%Ti2U!s5$!td%Ui2V!s5$!td%Vi2W!s5$!td%Wi2X!s5$!td%Xi2Y!s5$!td%Yi2Z!s5$!td%Zi2[5__x4!td%[i2\!s5$!td%\i2]!s5$!td%]i2^!s5$!td%^i2_!s5$!td%_i2`!s5$!td%`i2a!s5$!td%ai2b!s5$!td%bi2c!s5$!td%ci2d!s5$!td%di2e5__x5!td%ei2f!s5$!td%fi2g!s5$!td%gi2h!s5$!td%hi2i!s5$!td%ii2j!s5$!td%ji2k!s5$!td%ki2l!s5$!td%li2m!s5$!td%mi2n!s5$!td%ni2o5__x6!td%oi2p!s5$!td%pi2q!s5$!td%qi2r!s5$!td%ri2s!s5$!td%si2t!s5$!td%ti2u!s5$!td%ui2v!s5$!td%vi2w!s5$!td%wi2x!s5$!td%xi2y5__x7!td%yi2z!s5$!td%zi2{!s5$!td%{i2|!s5$!td%|i2}!s5$!td%}i2~!s5$!td%~i30!s5$!td$30i31!s5$!td$31i32!s5$!td$32i33!s5$!td$33i345__x8!td$34i35!s5$!td$35i36!s5$!td$36i37!s5$!td$37i38!s5$!td$38i39!s5$!td$39i3:!s5$!td%:i3;!s5$!td%;i3<!s5$!td%<i3=!s5$!td%=i3>5__x9!td%>i3?!s5$!td%?i3@!s5$!td%@i3A!s5$!td%Ai3B!s5$!td%Bi3C!s5$!td%Ci3D!s5$!td%Di3E!s5$!td%Ei3F!s5$!td%Fi3G!s5$!td%Gi3H6__x10!te%Hi3I!s6%!tf%Ii3J!s6%!tg%Ji3K!s6%!th%Ki3L!s6%!ti%Li3M!s6%!tj%Mi3N!s6%!tk%Ni3O!s6%!tl%Oi3P!s6%!tm%Pi3Q!s6%!tn%Qi3R!s6$!#85$3Ri3S!s6%!tn%Si3T!s6%!tn%Ti3U!s6%!tn%Ui3V!s6%!tn%Vi3W!s6%!tn%Wi3X!s6%!tn%Xi3Y!s6%!tn%Yi3Z!s6%!tn%Zi3[!s6%!tn%[i3\!s6$!#8?$3\i3]!s6%!tn%]i3^!s6%!tn%^i3_!s6%!tn%_i3`!s6%!tn%`i3a!s6%!tn%ai3b!s6%!tn%bi3c!s6%!tn%ci3d!s6%!tn%di3e!s6%!tn%ei3f!s6$!#8I$3fi3g!s6%!tn%gi3h!s6%!tn%hi3i!s6%!tn%ii3j!s6%!tn%ji3k!s6%!tn%ki3l!s6%!tn%li3m!s6%!tn%mi3n!s6%!tn%ni3o!s6%!tn%oi3p!s6$!#8S$3pi3q!s6%!tn%qi3r!s6%!tn%ri3s!s6%!tn%si3t!s6%!tn%ti3u!s6%!tn%ui3v!s6%!tn%vi3w!s6%!tn%wi3x!s6%!tn%xi3y!s6%!tn%yi3z!s6$!#8]$3zi3{!s6%!tn%{i3|!s6%!tn%|i3}!s6%!tn%}i3~!s6%!tn%~i40!s6%!tn$40i41!s6%!tn$41i42!s6%!tn$42i43!s6%!tn$43i44!s6%!tn$44i45!s6$!#8g$45i46!s6%!tn$46i47!s6%!tn$47i48!s6%!tn$48i49!s6%!tn$49i4:!s6%!tn%:i4;!s6%!tn%;i4<!s6%!tn%<i4=!s6%!tn%=i4>!s6%!tn%>i4?!s6$!#8q$4?i4@!s6%!tn%@i4A!s6%!tn%Ai4B!s6%!tn%Bi4C!s6%!tn%Ci4D!s6%!tn%Di4E!s6%!tn%Ei4F!s6%!tn%Fi4G!s6%!tn%Gi4!#5F$!#8z$4Hi4!#5F$!#8{$4Ii4!#5F$!#8|$4Ji4!#5F$!#8}$4Ki4!#5F$!#8~$4Li4!#5F$!#9#$4Mi4!#5F$!#9$$4Ni4!#5F$!#9%$4Oi4!#5F$!#9&$4Pi4!#5F$!#9'$4Qi4!#5F$!#9+$4Ri4!#5F$!#9,$4Si4!#5F$!#9-$4Ti4!#5F$!#9/$4Ui4!#5F$!#90$4Vi4!#5F$!#91$4Wi4!#5F$!#92$4Xi4!#5F$!#93$4Yi4!#5F$!#94$4Zi4!#5F$!#95$4[i4!#5F$!#96$4\i4]6__x2!#96$4]i4^!s6%!tn%^i4_!s6%!tn%_i4`!s6%!tn%`i4a!s6%!tn%ai4b!s6%!tn%bi4c!s6%!tn%ci4d!s6%!tn%di4e!s6%!tn%ei4f!s6%!tn%fi4g!s6$!#96$4gi4h!s6%!tn%hi4i!s6%!tn%ii4j!s6%!tn%ji4k!s6%!tn%ki4l!s6%!tn%li4m!s6%!tn%mi4n!s6%!tn%ni4o!s6%!tn%oi4p!s6%!tn%pi4q!s6$!#96$4qi4r!s6%!tn%ri4s!s6%!tn%si4t!s6%!tn%ti4u!s6%!tn%ui4v!s6%!tn%vi4w!s6%!tn%wi4x!s6%!tn%xi4y!s6%!tn%yi4z!s6%!tn%zi4{!s6$!#96$4{i4|!s6%!tn%|i4}!s6%!tn%}i4~!s6%!tn%~i50!s6%!tn$50i51!s6%!tn$51i52!s6%!tn$52i53!s6%!tn$53i54!s6%!tn$54i55!s6%!tn$55i56!s6$!#96$56i57!s6%!tn$57i58!s6%!tn$58i59!s6%!tn$59i5:!s6%!tn%:i5;!s6%!tn%;i5<!s6%!tn%<i5=!s6%!tn%=i5>!s6%!tn%>i5?!s6%!tn%?i5@!s6$!#96$5@i5A!s6%!tn%Ai5B!s6%!tn%Bi5C!s6%!tn%Ci5D!s6%!tn%Di5E!s6%!tn%Ei5F!s6%!tn%Fi5G!s6%!tn%Gi5H!s6%!tn%Hi5I!s6%!tn%Ii5J!s6$!#96$5Ji5K!s6%!tn%Ki5L!s6%!tn%Li5M!s6%!tn%Mi5N!s6%!tn%Ni5O!s6%!tn%Oi5P!s6%!tn%Pi5Q!s6%!tn%Qi5R!s6%!tn%Ri5S!s6%!tn%Si5T!s6$!#96$5Ti5U!s6%!tn%Ui5V!s6%!tn%Vi5W!s6%!tn%Wi5X!s6%!tn%Xi5Y!s6%!tn%Yi5Z!s6%!tn%Zi5[!s6%!tn%[i5\!s6%!tn%\i5!#5F$!#96$5]i5!#5F$!#96$5^i5!#5F$!#96$5_i5!#5F$!#96$5`i5!#5F$!#96$5ai5!#5F$!#96$5bi5!#5F$!#96$5ci5!#5F$!#96$5dQ10!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%I!%=~'2f0Q12f1Q12f!s5$3Q12f4Q12f5Q12f6Q12f7Q12f8Q12f9Q12f:Q12f;Q12f<Q12f=Q12f>Q12f?Q12f@Q12fAQ12fBQ12fCQ12fDQ12fEQ12fFQ12fGQ12fHQ12fIQ12fJQ12fKQ12fLQ12fMQ12fNQ12fOQ12fPQ12fQQ12fRQ12fSQ12fTQ12fUQ12fVQ12fWQ12fXQ12fYQ12fZQ12f[Q12f\Q12f]Q12f^Q12f_Q12f`Q12faQ12fbQ12fcQ12fdQ12feQ12ffQ12fgQ12fhQ12fiQ12fjQ12fkQ12flQ12fmQ12fnQ12foQ12fpQ12fqQ12frQ12fsQ12ftQ12fuQ12fvQ12fwQ12fxQ12fyQ12fzQ12f{Q12f|Q12f}Q12f~Q12!$gW%!s-$A!s-&B!s-&C!s-&D!s-&E!s-&F!s-&G!s-&H!s-&I!s-&J!s-&K!s-&L!s-&M!s-&N!s-&O!s-&P!s-&Q!s-&R!s-&S!s-&T!s-&U!s-&V!s-&W!s-&X!s-&Y!s-&Z!s-&[!s-&\!s-&]!s-&^!s-&_!s-&`!s-&a!s-&b!s-&c!s-&d!s-&e!s-&f!s-&g!s-&h!s-&i!s-&j!s-&k!s-&l!s-&m!s-&n!s-&o!s-%20!s-&1!s-&2!s-&3!s-&4!s-&5!s-&6!s-&7!s-&8!s-&9!s-&:!s-&;!s-&<!s-&=!s-&>!s-&?!s-&!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&2!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&3!xn&4!$0T$!s$~!s$~!s$~!s$~!s$~!s$ZS!|T$!y#&1!y#$!s3&!s-'!~l&4!~l&4!~l&4!~l&4!~l&4!~l&4!~l&4!~l&4!~l&4!~l&4!~l&4!~l&4!~l&4!~l&4!~l&4!~l&4!~l&4!~l&4!~l&4!~l&4!~l&4!~l&4!~l&4!~l&4!~l&4!~l&4!~l&4N!{d`S3IO2!vJ$Q12Q3Hp!%Q7$Q!s=$3pB1124!s+$5!s+$6!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$\!s+$]!s+$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$f!s+$g!s+$h!s+$i!s+$j!s+$k!s+$l!s+$m!s+$n!s+$o!s+$p!s+$q!s+$r!s+$s!s+$t!s+$u!s+$v!s+$w!s+$x!s+$y!s+$z!s+${!s+$|!s+$}!s+$~pB1130!s+$1!s+$2!s+$!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$3!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$4!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5!xH$5df0f1!%r\&!s%qOQ1A!%:Z%S3J!s3/K!s3/L!s3/M!s3/N!s3/!st0P!s3/Q!s3/R!s3/S!s3/T!s3/U!s3/V!s3/W!s3/X!s3/Y!s3/Z!s3/[!s3/\!s3/]!s3/^!s3/_!s3/`!s3/a!s3/b!s3/c!s3/d!s3/eO1f1Q3d!s,%c!s,%b!s,%a!s,%`!s,%_!s,%^!s,%]!s,%\!s,%[!s,%Z!s,%Y!s,%X!s,%W!s,%V!s,%U!s,%T!s,%S!s,%R!s,%Q!s,%P!s,%O!s,%N!s,%M!s,%L!s,%K!s,%J!s,$1OO1Q1L!zL{!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%O4!~6/f!s3/g!s3/h!s3/i!s3/j!s3/k!s3/l!s3/m!s3/n!s3/o!s3/p!s3/q!s3/r!s3/s!s3/t!s3/u!s3/v!s3/w!s3/x!s3/y!s3/z!s3/{!s3/|!s3/}!s3/~!s3-40!s3/1!s3/2!s3/3!s3/!wL/45!s3/6!s3/7!s3/8!s3/9!s3/:!s3/;!s3/<!s3/=!s3/>!s3/?!s3/@!s3/A!s3/B!s3/C!s3/D!s3/E!s3/F!s3/G!s3/H!s3/I!s3/!#=d-4!#=d-4!#=d-4!#=d-4!#=d-4!#=d-4!#=d-4!#=d-4!#=d-4!#=d-4!#=d-4!#=d-4!#=d-4!#=d-4!#=d-4!#=d-4!#=d-4!#=d-4!#=d-4!#=d-4!#=d-4!#=d-4!#=d-4!#=d-4!#=d-4!#=d-4!#=d-4e!s3/!~a/4!~a/4!~a/4!~a/4!~a/4!~a/4!~a/4!~a/4!~a/4!~a/4!~a/4!~a/4!~a/4!~a/4!~a/4!~a/4!~a/4!~a/4!~a/4!~a/4!~a/4!~a/4!~a/4!~a/4!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/5!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6!~a/6wO1f1Q6v!s,%u!s,%t!s,%s!s,%r!s,%q!s,%p!s,%o!s,%n!s,%m!s,%l!s,%k!s,%j!s,%i!s,%h!s,%g!s,%f!s,%!#Y2$6!#Y2$6!#Y2$6!#Y2$6!#Y2$6!#Y2$6!#Y2$6!#Y2$6!#Y2$6!#Y2$6!#Y2$6!#Y2$6!#Y2$6!#Y2$6!#Y2$6!#Y2$6!#Y2$6!#Y2$6!#Y2$6!#Y2$6!#Y2$6!#Y2$6!#Y2$6!#Y2$6!#Y2$6!#Y2$6!#Y2$6!#Y2$6I!s,%H!s,%G!s,%F!s,%E!s,%D!s,%C!s,%B!s,%A!s,%@!s,%?!s,%>!s,%=!s,%<!s,%;!s,%:!s,%9!s,%8!s,%7!s,%6!s,%5!s,%4!s,%3!s,%2!s,%1!s,%0!s,$5~!s,%}!s,%|!s,%{!s,%z!s,%y!s,%x!s,%!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%5!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%4!y?%3!y?%3!y?%3!y?%3!y?%3!y?%3!y?%3!y?%3!y?%3!y?%3!y?%3!y?%3!y?%3!y?%3!y?%3!y?%3!y?%3!y?%3!y?%3!y?%3!y?%3!y?%3!y?%3!y?%3!y?%3!y?%14O1p$4Ni5e7__arithpB215e!$KD24O1!s0%3f!s0+g!s0+h!s0+i!s0+j!s0+k!s0+l!s0+m!s0+n!s0+o!s0+p!s0+q!s0+r!s0+s!s0+t!s0+u!s0+v!s0+w!s0+x!s0+y!s0+z!s0+{!s0+|!s0+}!s0+~!s0'40!s0+1!s0+2!s0+3!s0+!vJ+45!s0+6!s0+7!s0+8!s0+9!s0+:!s0+;!s0+<!s0+=!s0+>!s0+?!s0+@!s0+A!s0+B!s0+C!s0+D!s0+E!s0+F!s0+G!s0+H!s0+I!s0+J!s0+K!s0+L!s0+M!s0+N!s0+O!s0+P!s0+Q!s0+R!s0+S!s0+T!s0+U!s0+V!s0+W!s0+X!s0+Y!s0+Z!s0+[!s0+\!s0+]!s0+^!s0+_!s0+`!s0+a!s0+b!s0+c!s0+d!s0+e!s0+!{|+4!{|+4!{|+4!{|+4!{|+4!{|+4!{|+4!{|+4!{|+4!{|+4!{|+4!{|+4!{|+4!{|+4!{|+4!{|+4!{|+4!{|+4!{|+4!{|+4!{|+4!{|+4!{|+4!{|+4!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+5!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|+6!{|$!$Sq~!$Sq~!$Sq~!$Sq~!$Sq~!$SqX6x!#J#+KO1S6y!$Sv&f0!$5L%2f0Q3!~O+3!~O+3!~O+3!~O+3!~O+3!sb,!~O+3!~O+3!~O+3!~O+3!~O+3!~O+3!~O+3!~O+3!~O+3!~O+3!~O+3!~O+3!~O+3!~O+3!~O+3!~O+3!~O+3!~O+3!~O+3!~O+3!~O+3!~O$!$TX^6zO!$TX+6xQ6yO2Q!s;$3!#N^-9!s+$3!wc$!'2i3!'3K$S6{!sq-19!sq&{!sq&>g02I\S6|!'3U/Q17O4O6!so&4Q1<Q18Q1=O2O3Q!sR%4!s8&4O6i5f1fpB015fo").
Qed.

(** the family kraft bounds (unmasked totals; liveness only shrinks) *)
Lemma zho_kraft_CL2_bound : forall s,
  zho_kraft s TK_L (zho_CL2 (ts_trees s TK_L)) <= 2 ^ 15.
Proof.
  intro s. unfold zho_kraft.
  change (Z.to_nat (sd_elems TK_L)) with 286%nat.
  pose proof (zho_dom_range (ts_trees s TK_L)) as Hdr.
  pose proof (zho_sec_range (ts_trees s TK_L)) as Hsr.
  pose proof (zho_sec_ne_dom (ts_trees s TK_L)) as Hnd.
  eapply Z.le_trans.
  { apply (zho_wsum_le_pt
             (fun n => (if zho_live s TK_L n then 1 else 0)
                       * 2 ^ (15 - zho_CL2 (ts_trees s TK_L) n))
             (fun n => 2 ^ (15 - zho_CL2 (ts_trees s TK_L) n)) 0 286).
    intros n _.
    pose proof (Z.pow_nonneg 2 (15 - zho_CL2 (ts_trees s TK_L) n)
                  ltac:(lia)).
    destruct (zho_live s TK_L n); lia. }
  rewrite (zho_wsum_split3
             (fun n => 2 ^ (15 - zho_CL2 (ts_trees s TK_L) n))).
  (* literals: 9 bits -> 64 each *)
  rewrite (wsum_ext (fun n => 2 ^ (15 - zho_CL2 (ts_trees s TK_L) n))
             (fun _ => 64) 0 256).
  2:{ intros p Hp. change (Z.of_nat 256) with 256 in Hp.
      unfold zho_CL2.
      replace (Z.eqb p (zho_dom (ts_trees s TK_L))) with false
        by (symmetry; apply Z.eqb_neq; lia).
      replace (Z.eqb p (zho_sec (ts_trees s TK_L))) with false
        by (symmetry; apply Z.eqb_neq; lia).
      replace (Z.eqb p 256) with false
        by (symmetry; apply Z.eqb_neq; lia).
      replace (Z.ltb p 256) with true
        by (symmetry; apply Z.ltb_lt; lia).
      reflexivity. }
  rewrite (wsum_ext (fun _ : Z => 64) (fun _ : Z => 64 * 1) 0 256)
    by (intros; ring).
  rewrite (zho_wsum_scale 64 (fun _ => 1) 0 256).
  rewrite wsum_const1.
  (* EOB: 4 bits -> 2048 *)
  unfold zho_CL2 at 1.
  replace (Z.eqb 256 (zho_dom (ts_trees s TK_L))) with false
    by (symmetry; apply Z.eqb_neq; lia).
  replace (Z.eqb 256 (zho_sec (ts_trees s TK_L))) with false
    by (symmetry; apply Z.eqb_neq; lia).
  rewrite Z.eqb_refl.
  (* match codes: 32 + dom bonus 8160 + sec bonus 4064 *)
  rewrite (wsum_ext (fun n => 2 ^ (15 - zho_CL2 (ts_trees s TK_L) n))
             (fun n => 32
                       + ((if Z.eqb (zho_dom (ts_trees s TK_L)) n
                           then 1 else 0) * 8160
                          + (if Z.eqb (zho_sec (ts_trees s TK_L)) n
                             then 1 else 0) * 4064))
             257 29).
  2:{ intros p Hp.
      change (Z.of_nat 29) with 29 in Hp.
      unfold zho_CL2.
      destruct (Z.eqb_spec p (zho_dom (ts_trees s TK_L))) as [E1|Hne1];
        destruct (Z.eqb_spec (zho_dom (ts_trees s TK_L)) p) as [E2|Hne2];
        try (exfalso; congruence).
      - (* p = dom *)
        replace (Z.eqb p (zho_sec (ts_trees s TK_L))) with false
          by (symmetry; apply Z.eqb_neq; lia).
        destruct (Z.eqb_spec (zho_sec (ts_trees s TK_L)) p) as [E3|Hne3];
          [exfalso; lia | reflexivity].
      - destruct (Z.eqb_spec p (zho_sec (ts_trees s TK_L))) as [E3|Hne3];
          destruct (Z.eqb_spec (zho_sec (ts_trees s TK_L)) p) as [E4|Hne4];
          try (exfalso; congruence).
        + (* p = sec *) reflexivity.
        + replace (Z.eqb p 256) with false
            by (symmetry; apply Z.eqb_neq; lia).
          replace (Z.ltb p 256) with false
            by (symmetry; apply Z.ltb_ge; lia).
          reflexivity. }
  rewrite (wsum_plus (fun _ : Z => 32)
             (fun n => (if Z.eqb (zho_dom (ts_trees s TK_L)) n
                        then 1 else 0) * 8160
                       + (if Z.eqb (zho_sec (ts_trees s TK_L)) n
                          then 1 else 0) * 4064) 257 29).
  rewrite (wsum_plus
             (fun n => (if Z.eqb (zho_dom (ts_trees s TK_L)) n
                        then 1 else 0) * 8160)
             (fun n => (if Z.eqb (zho_sec (ts_trees s TK_L)) n
                        then 1 else 0) * 4064) 257 29).
  rewrite (wsum_delta (fun _ => 8160) (zho_dom (ts_trees s TK_L)) 257 29)
    by (change (Z.of_nat 29) with 29; lia).
  rewrite (wsum_delta (fun _ => 4064) (zho_sec (ts_trees s TK_L)) 257 29)
    by (change (Z.of_nat 29) with 29; lia).
  rewrite (wsum_ext (fun _ : Z => 32) (fun _ : Z => 32 * 1) 257 29)
    by (intros; ring).
  rewrite (zho_wsum_scale 32 (fun _ => 1) 257 29).
  rewrite wsum_const1.
  change (Z.of_nat 29) with 29. change (Z.of_nat 256) with 256. lia.
Qed.

Lemma zho_kraft_CD2_bound : forall s',
  zho_kraft s' TK_D zho_CD2 <= 2 ^ 15.
Proof.
  intro s'. unfold zho_kraft.
  change (Z.to_nat (sd_elems TK_D)) with 30%nat.
  eapply Z.le_trans.
  { apply (zho_wsum_le_pt
             (fun n => (if zho_live s' TK_D n then 1 else 0)
                       * 2 ^ (15 - zho_CD2 n))
             (fun _ => 1024) 0 30).
    intros n _. unfold zho_CD2.
    destruct (zho_live s' TK_D n); cbn; lia. }
  rewrite (wsum_ext (fun _ : Z => 1024) (fun _ : Z => 1024 * 1) 0 30)
    by (intros; ring).
  rewrite (zho_wsum_scale 1024 (fun _ => 1) 0 30).
  rewrite wsum_const1. cbn. lia.
Qed.

(** ** THE DELIVERABLE: the dynamic counter fits the budget. *)

Lemma zq_dead : forall ts toks,
  cEnc toks ->
  (forall b, b < 0 \/ 15 < b -> ts_blcount ts b = 0) ->
  FreqInv toks ts ->
  256 <= ts_maxcode (build_tree TK_L ts) TK_L
  /\ (0 <= ts_maxcode (build_tree TK_L ts) TK_L + 1 < 0 + Z.of_nat 286 ->
      count_L (ts_maxcode (build_tree TK_L ts) TK_L + 1) toks = 0)
  /\ (0 <= ts_maxcode (build_tree TK_D (build_tree TK_L ts)) TK_D + 1
        < 0 + Z.of_nat 30 ->
      count_D (ts_maxcode (build_tree TK_D (build_tree TK_L ts)) TK_D + 1)
        toks = 0).
Proof.
  intros ts toks Henc Hbl HFI.
  assert (HFL := proj1 HFI). assert (HFD := proj2 HFI).
  unfold END_BLOCK in HFL.
  (* --- entry frequency facts --- *)
  assert (Hc256 : count_L 256 toks = 0) by (apply zho_count256; exact Henc).
  assert (HfL256 : t_freq (ts_trees ts TK_L) 256 = 1).
  { rewrite (HFL 256) by (unfold L_CODES; lia).
    rewrite Z.eqb_refl, Hc256. reflexivity. }
  assert (HfLc : forall i, 0 <= i < 286 -> i <> 256 ->
                 t_freq (ts_trees ts TK_L) i = count_L i toks).
  { intros i Hi Hne. rewrite (HFL i) by (unfold L_CODES; lia).
    replace (Z.eqb i 256) with false
      by (symmetry; apply Z.eqb_neq; exact Hne). lia. }
  assert (HfDc : forall i, 0 <= i < 30 ->
                 t_freq (ts_trees ts TK_D) i = count_D i toks).
  { intros i Hi. apply HFD. unfold D_CODES. lia. }
  (* --- built-tree shapes and frames --- *)
  assert (HelL : 3 <= sd_elems TK_L <= 286)
    by (change (sd_elems TK_L) with 286; lia).
  assert (HML : 1 <= sd_max_length TK_L <= 15)
    by (change (sd_max_length TK_L) with 15; lia).
  assert (HKL : 4 * (sd_elems TK_L - 1) < 2 ^ sd_max_length TK_L)
    by (change (sd_elems TK_L) with 286;
        change (sd_max_length TK_L) with 15; lia).
  destruct (build_tree_shape TK_L ts HelL HML HKL Hbl)
    as (HmcL & HlenL15 & HblBL & HmaxL).
  change (sd_elems TK_L) with 286 in HmcL, HlenL15, HmaxL.
  change (sd_max_length TK_L) with 15 in HlenL15.
  assert (HelD : 3 <= sd_elems TK_D <= 286)
    by (change (sd_elems TK_D) with 30; lia).
  assert (HMD : 1 <= sd_max_length TK_D <= 15)
    by (change (sd_max_length TK_D) with 15; lia).
  assert (HKD : 4 * (sd_elems TK_D - 1) < 2 ^ sd_max_length TK_D)
    by (change (sd_elems TK_D) with 30;
        change (sd_max_length TK_D) with 15; lia).
  destruct (build_tree_shape TK_D (build_tree TK_L ts) HelD HMD HKD HblBL)
    as (HmcD & _ & HblBD & HmaxD).
  change (sd_elems TK_D) with 30 in HmcD, HmaxD.
  assert (NEQ_D_L : TK_D <> TK_L) by (intro E; discriminate E).
  assert (EtD : ts_trees (build_tree TK_L ts) TK_D = ts_trees ts TK_D)
    by (apply build_tree_tree_other; exact NEQ_D_L).
  rewrite EtD in HmaxD.
  (* --- guard indices are dead --- *)
  assert (H256mc : 256 <= ts_maxcode (build_tree TK_L ts) TK_L).
  { apply HmaxL; [lia|]. rewrite HfL256. lia. }
  assert (HdeadL : forall fr : Z -> Z,
            (forall i, 0 <= i < 286 -> i <> 256 ->
               fr i = count_L i toks) ->
            0 <= ts_maxcode (build_tree TK_L ts) TK_L + 1 < 0 + Z.of_nat 286 ->
            fr (ts_maxcode (build_tree TK_L ts) TK_L + 1) = 0).
  { intros fr Hfr Hg. change (Z.of_nat 286) with 286 in Hg.
    rewrite (Hfr (ts_maxcode (build_tree TK_L ts) TK_L + 1)
               ltac:(lia) ltac:(lia)).
    destruct (Z.eqb_spec (count_L (ts_maxcode (build_tree TK_L ts) TK_L + 1)
                            toks) 0) as [E|Hne]; [exact E|].
    exfalso.
    assert (Hle : ts_maxcode (build_tree TK_L ts) TK_L + 1
                  <= ts_maxcode (build_tree TK_L ts) TK_L).
    { apply HmaxL; [lia|].
      rewrite (HfLc (ts_maxcode (build_tree TK_L ts) TK_L + 1)
                 ltac:(lia) ltac:(lia)). exact Hne. }
    lia. }
  assert (HdeadD : 0 <= ts_maxcode (build_tree TK_D (build_tree TK_L ts)) TK_D
                        + 1 < 0 + Z.of_nat 30 ->
            count_D (ts_maxcode (build_tree TK_D (build_tree TK_L ts)) TK_D
                     + 1) toks = 0).
  { intros Hg. change (Z.of_nat 30) with 30 in Hg.
    destruct (Z.eqb_spec (count_D (ts_maxcode
                (build_tree TK_D (build_tree TK_L ts)) TK_D + 1) toks) 0)
      as [E|Hne]; [exact E|].
    exfalso.
    assert (Hle : ts_maxcode (build_tree TK_D (build_tree TK_L ts)) TK_D + 1
                  <= ts_maxcode (build_tree TK_D (build_tree TK_L ts)) TK_D).
    { apply HmaxD; [lia|].
      rewrite (HfDc (ts_maxcode (build_tree TK_D (build_tree TK_L ts)) TK_D
                       + 1) ltac:(lia)). exact Hne. }
    lia. }
  refine (conj H256mc (conj _ HdeadD)).
  intros Hg.
  exact (HdeadL (fun i => count_L i toks) (fun i Hi Hne => eq_refl) Hg).
Qed.

Lemma zq_mainL : forall ts toks slen,
  cEnc toks ->
  Z.of_nat (length toks) <= 16383 ->
  toks_ext toks = slen ->
  32506 < slen ->
  (forall b, b < 0 \/ 15 < b -> ts_blcount ts b = 0) ->
  FreqInv toks ts ->
  wsum (fun n => t_freq (ts_trees ts TK_L) n
        * t_len (ts_trees (build_tree TK_L ts) TK_L) n) 0 286
  <= wsum (fun n => t_freq (ts_trees ts TK_L) n
           * zho_CL2 (ts_trees ts TK_L) n) 0 286 + 12288.
Proof.
  intros ts toks slen Henc Hlen Hext Hslen Hbl HFI.
  assert (HFL := proj1 HFI). assert (HFD := proj2 HFI).
  unfold END_BLOCK in HFL.
  (* --- entry frequency facts --- *)
  assert (Hc256 : count_L 256 toks = 0) by (apply zho_count256; exact Henc).
  assert (HfL256 : t_freq (ts_trees ts TK_L) 256 = 1).
  { rewrite (HFL 256) by (unfold L_CODES; lia).
    rewrite Z.eqb_refl, Hc256. reflexivity. }
  assert (HfLc : forall i, 0 <= i < 286 -> i <> 256 ->
                 t_freq (ts_trees ts TK_L) i = count_L i toks).
  { intros i Hi Hne. rewrite (HFL i) by (unfold L_CODES; lia).
    replace (Z.eqb i 256) with false
      by (symmetry; apply Z.eqb_neq; exact Hne). lia. }
  assert (HfDc : forall i, 0 <= i < 30 ->
                 t_freq (ts_trees ts TK_D) i = count_D i toks).
  { intros i Hi. apply HFD. unfold D_CODES. lia. }
  (* --- built-tree shapes and frames --- *)
  assert (HelL : 3 <= sd_elems TK_L <= 286)
    by (change (sd_elems TK_L) with 286; lia).
  assert (HML : 1 <= sd_max_length TK_L <= 15)
    by (change (sd_max_length TK_L) with 15; lia).
  assert (HKL : 4 * (sd_elems TK_L - 1) < 2 ^ sd_max_length TK_L)
    by (change (sd_elems TK_L) with 286;
        change (sd_max_length TK_L) with 15; lia).
  destruct (build_tree_shape TK_L ts HelL HML HKL Hbl)
    as (HmcL & HlenL15 & HblBL & HmaxL).
  change (sd_elems TK_L) with 286 in HmcL, HlenL15, HmaxL.
  change (sd_max_length TK_L) with 15 in HlenL15.
  assert (HelD : 3 <= sd_elems TK_D <= 286)
    by (change (sd_elems TK_D) with 30; lia).
  assert (HMD : 1 <= sd_max_length TK_D <= 15)
    by (change (sd_max_length TK_D) with 15; lia).
  assert (HKD : 4 * (sd_elems TK_D - 1) < 2 ^ sd_max_length TK_D)
    by (change (sd_elems TK_D) with 30;
        change (sd_max_length TK_D) with 15; lia).
  destruct (build_tree_shape TK_D (build_tree TK_L ts) HelD HMD HKD HblBL)
    as (HmcD & _ & HblBD & HmaxD).
  change (sd_elems TK_D) with 30 in HmcD, HmaxD.
  assert (NEQ_D_L : TK_D <> TK_L) by (intro E; discriminate E).
  assert (EtD : ts_trees (build_tree TK_L ts) TK_D = ts_trees ts TK_D)
    by (apply build_tree_tree_other; exact NEQ_D_L).
  rewrite EtD in HmaxD.
  (* ================= L side: the main theorem at TK_L ============== *)
  destruct (bt_init (Z.to_nat L_CODES + 2) 0 (sd_elems TK_L)
              (ts_trees ts TK_L) (ts_heap ts) (ts_depth ts) 0 (-1))
    as [[[[t0L hp0L] dep0L] hlen0L] maxc0L] eqn:E0L.
  assert (HfuelL : sd_elems TK_L <= Z.of_nat (Z.to_nat L_CODES + 2)).
  { change (sd_elems TK_L) with 286.
    change (Z.to_nat L_CODES + 2)%nat with 288%nat.
    change (Z.of_nat 288) with 288. lia. }
  assert (HposL : 0 < sd_elems TK_L)
    by (change (sd_elems TK_L) with 286; lia).
  destruct (bt_init_census_call _ _ _ _ _ _ _ _ _ _ E0L HfuelL HposL)
    as [HoutL HfrL].
  assert (Hh0L : 2 <= hlen0L).
  { rewrite (io_total _ _ _ _ _ HoutL). unfold live_total.
    change (Z.to_nat (sd_elems TK_L)) with 286%nat.
    destruct (zho_toks_head toks Henc ltac:(rewrite Hext; lia))
      as (s0 & Hs0ne & Hs0r & Hs0c).
    assert (Hfs0 : t_freq (ts_trees ts TK_L) s0 <> 0)
      by (rewrite (HfLc s0 Hs0r Hs0ne); lia).
    assert (Hmc256 : 256 <= maxc0L).
    { destruct (Z.lt_ge_cases maxc0L 256) as [Hlt|]; [|assumption].
      exfalso.
      pose proof (io_gapz _ _ _ _ _ HoutL 256
                    ltac:(change (sd_elems TK_L) with 286; lia)) as Hg.
      rewrite HfrL, HfL256 in Hg. lia. }
    assert (Hmcs0 : s0 <= maxc0L).
    { destruct (Z.lt_ge_cases maxc0L s0) as [Hlt|]; [|lia].
      exfalso.
      pose proof (io_gapz _ _ _ _ _ HoutL s0
                    ltac:(change (sd_elems TK_L) with 286; lia)) as Hg.
      rewrite HfrL in Hg. exact (Hfs0 Hg). }
    apply (zho_ind_two_ge2 (live_b t0L maxc0L) 0 286 256 s0);
      [ change (Z.of_nat 286) with 286; lia
      | change (Z.of_nat 286) with 286; lia
      | lia
      | apply live_b_true; [lia|rewrite HfrL, HfL256; lia]
      | apply live_b_true; [lia|rewrite HfrL; exact Hfs0] ]. }
  assert (HhubL : hlen0L <= 286).
  { rewrite (io_total _ _ _ _ _ HoutL). unfold live_total.
    change (Z.to_nat (sd_elems TK_L)) with 286%nat.
    eapply Z.le_trans.
    - apply (wsum_le (fun s => ind (live_b t0L maxc0L s)) (fun _ => 1)).
      intros i _. pose proof (ind_0_1 (live_b t0L maxc0L i)). lia.
    - rewrite wsum_const1. change (Z.of_nat 286) with 286. lia. }
  destruct (bt_force2 3%nat (sd_stree TK_L) t0L hp0L dep0L hlen0L maxc0L
              (ts_optlen ts) (ts_statlen ts))
    as [[[[[[t1L hp1L] dep1L] hlen1L] maxc1L] ol1L] sl1L] eqn:E2L.
  assert (Ehl1L : hlen0L = hlen1L).
  { pose proof E2L as E2'.
    cbn [bt_force2] in E2'.
    rewrite (proj2 (Z.leb_le 2 hlen0L) Hh0L) in E2'.
    injection E2' as _ _ _ E _ _ _. exact E. }
  destruct (bt_loop (Z.to_nat HEAP_SIZE)
              {| b_tree := t1L;
                 b_heap := bt_heapify (Z.to_nat HEAP_SIZE) t1L dep1L hp1L
                             hlen1L (hlen1L / 2);
                 b_dep := dep1L; b_hlen := hlen1L; b_hmax := HEAP_SIZE;
                 b_node := sd_elems TK_L |}) as [stfL|] eqn:EloopL.
  2:{ exfalso. revert EloopL. apply bt_loop_terminates; cbn [b_hlen].
      - lia.
      - change (Z.of_nat (Z.to_nat HEAP_SIZE)) with 573. lia. }
  assert (HfnnL : forall n, 0 <= n < sd_elems TK_L ->
                  0 <= t_freq (ts_trees ts TK_L) n).
  { intros n Hn. change (sd_elems TK_L) with 286 in Hn.
    rewrite (HFL n) by (unfold L_CODES; lia).
    pose proof (count_L_nonneg n toks).
    destruct (Z.eqb n 256); lia. }
  assert (HtotL : wsum (fun n => t_freq (ts_trees ts TK_L) n) 0
                    (Z.to_nat (sd_elems TK_L)) <= 16384).
  { change (Z.to_nat (sd_elems TK_L)) with 286%nat.
    rewrite (zho_wsum_split3 (fun n => t_freq (ts_trees ts TK_L) n)).
    rewrite (wsum_ext (fun n => t_freq (ts_trees ts TK_L) n)
               (fun c => count_L c toks) 0 256)
      by (intros p Hp; change (Z.of_nat 256) with 256 in Hp;
          apply (HfLc p ltac:(lia) ltac:(lia))).
    rewrite (wsum_ext (fun n => t_freq (ts_trees ts TK_L) n)
               (fun c => count_L c toks) 257 29)
      by (intros p Hp; change (Z.of_nat 29) with 29 in Hp;
          apply (HfLc p ltac:(lia) ltac:(lia))).
    rewrite HfL256.
    pose proof (zho_lm_tot toks Henc). lia. }
  assert (HrngL : forall n, 0 <= n < sd_elems TK_L ->
                  zho_live ts TK_L n = true ->
                  1 <= zho_CL2 (ts_trees ts TK_L) n <= 15).
  { intros n _ _. unfold zho_CL2.
    destruct (Z.eqb n (zho_dom (ts_trees ts TK_L))); [lia|].
    destruct (Z.eqb n (zho_sec (ts_trees ts TK_L))); [lia|].
    destruct (Z.eqb n 256); [lia|].
    destruct (Z.ltb n 256); lia. }
  pose proof (build_tree_cost_opt_main TK_L ts t0L hp0L dep0L hlen0L maxc0L
                t1L hp1L dep1L hlen1L maxc1L ol1L sl1L stfL
                (zho_CL2 (ts_trees ts TK_L))
                HelL ltac:(reflexivity) Hbl HfnnL HtotL E0L Hh0L E2L EloopL
                HrngL (zho_kraft_CL2_bound ts)) as HmainL.
  unfold zho_cost in HmainL.
  change (Z.to_nat (sd_elems TK_L)) with 286%nat in HmainL.
  change (ZHO_K TK_L) with 12288 in HmainL.
  cbv beta in HmainL.
  exact HmainL.
Qed.

Lemma zq_mainD : forall ts toks,
  cEnc toks ->
  Z.of_nat (length toks) <= 16383 ->
  (forall b, b < 0 \/ 15 < b -> ts_blcount ts b = 0) ->
  FreqInv toks ts ->
  (forall i, 0 <= t_len (ts_trees ts TK_D) i) ->
  wsum (fun i => t_freq (ts_trees ts TK_D) i
        * t_len (ts_trees (build_tree TK_D (build_tree TK_L ts)) TK_D) i)
       0 30
  <= 5 * wsum (fun d => count_D d toks) 0 30 + 2048.
Proof.
  intros ts toks Henc Hlen Hbl HFI HnnD.
  assert (HFL := proj1 HFI). assert (HFD := proj2 HFI).
  unfold END_BLOCK in HFL.
  (* --- entry frequency facts --- *)
  assert (Hc256 : count_L 256 toks = 0) by (apply zho_count256; exact Henc).
  assert (HfL256 : t_freq (ts_trees ts TK_L) 256 = 1).
  { rewrite (HFL 256) by (unfold L_CODES; lia).
    rewrite Z.eqb_refl, Hc256. reflexivity. }
  assert (HfLc : forall i, 0 <= i < 286 -> i <> 256 ->
                 t_freq (ts_trees ts TK_L) i = count_L i toks).
  { intros i Hi Hne. rewrite (HFL i) by (unfold L_CODES; lia).
    replace (Z.eqb i 256) with false
      by (symmetry; apply Z.eqb_neq; exact Hne). lia. }
  assert (HfDc : forall i, 0 <= i < 30 ->
                 t_freq (ts_trees ts TK_D) i = count_D i toks).
  { intros i Hi. apply HFD. unfold D_CODES. lia. }
  (* --- built-tree shapes and frames --- *)
  assert (HelL : 3 <= sd_elems TK_L <= 286)
    by (change (sd_elems TK_L) with 286; lia).
  assert (HML : 1 <= sd_max_length TK_L <= 15)
    by (change (sd_max_length TK_L) with 15; lia).
  assert (HKL : 4 * (sd_elems TK_L - 1) < 2 ^ sd_max_length TK_L)
    by (change (sd_elems TK_L) with 286;
        change (sd_max_length TK_L) with 15; lia).
  destruct (build_tree_shape TK_L ts HelL HML HKL Hbl)
    as (HmcL & HlenL15 & HblBL & HmaxL).
  change (sd_elems TK_L) with 286 in HmcL, HlenL15, HmaxL.
  change (sd_max_length TK_L) with 15 in HlenL15.
  assert (HelD : 3 <= sd_elems TK_D <= 286)
    by (change (sd_elems TK_D) with 30; lia).
  assert (HMD : 1 <= sd_max_length TK_D <= 15)
    by (change (sd_max_length TK_D) with 15; lia).
  assert (HKD : 4 * (sd_elems TK_D - 1) < 2 ^ sd_max_length TK_D)
    by (change (sd_elems TK_D) with 30;
        change (sd_max_length TK_D) with 15; lia).
  destruct (build_tree_shape TK_D (build_tree TK_L ts) HelD HMD HKD HblBL)
    as (HmcD & _ & HblBD & HmaxD).
  change (sd_elems TK_D) with 30 in HmcD, HmaxD.
  assert (NEQ_D_L : TK_D <> TK_L) by (intro E; discriminate E).
  assert (EtD : ts_trees (build_tree TK_L ts) TK_D = ts_trees ts TK_D)
    by (apply build_tree_tree_other; exact NEQ_D_L).
  rewrite EtD in HmaxD.
  (* ================= D side: live-count split ======================= *)
  assert (HD : wsum (fun i => t_freq (ts_trees ts TK_D) i
                       * t_len (ts_trees (build_tree TK_D (build_tree TK_L ts))
                                  TK_D) i) 0 30
               <= 5 * wsum (fun d => count_D d toks) 0 30 + 2048).
  { destruct (Z.leb 2 (wsum (fun i => ind (negb (Z.eqb
                (t_freq (ts_trees ts TK_D) i) 0))) 0 30)) eqn:ELC.
    - (* >= 2 live distance codes: the theorem at TK_D *)
      apply Z.leb_le in ELC.
      destruct (zho_ind_two_inv
                  (fun i => negb (Z.eqb (t_freq (ts_trees ts TK_D) i) 0))
                  0 30 ELC) as (p & q & Hp & Hq & Hpq & Hgp & Hgq).
      change (Z.of_nat 30) with 30 in Hp, Hq.
      assert (Hfp : t_freq (ts_trees ts TK_D) p <> 0)
        by (apply (proj1 (Z.eqb_neq _ _)); apply negb_true_iff; exact Hgp).
      assert (Hfq : t_freq (ts_trees ts TK_D) q <> 0)
        by (apply (proj1 (Z.eqb_neq _ _)); apply negb_true_iff; exact Hgq).
      destruct (bt_init (Z.to_nat L_CODES + 2) 0 (sd_elems TK_D)
                  (ts_trees (build_tree TK_L ts) TK_D)
                  (ts_heap (build_tree TK_L ts))
                  (ts_depth (build_tree TK_L ts)) 0 (-1))
        as [[[[t0D hp0D] dep0D] hlen0D] maxc0D] eqn:E0D.
      assert (HfuelD : sd_elems TK_D <= Z.of_nat (Z.to_nat L_CODES + 2)).
      { change (sd_elems TK_D) with 30.
        change (Z.to_nat L_CODES + 2)%nat with 288%nat.
        change (Z.of_nat 288) with 288. lia. }
      assert (HposD : 0 < sd_elems TK_D)
        by (change (sd_elems TK_D) with 30; lia).
      destruct (bt_init_census_call _ _ _ _ _ _ _ _ _ _ E0D HfuelD HposD)
        as [HoutD HfrD].
      assert (HfrD' : forall i, t_freq t0D i = t_freq (ts_trees ts TK_D) i)
        by (intro i; rewrite HfrD, EtD; reflexivity).
      assert (Hmcp : p <= maxc0D).
      { destruct (Z.lt_ge_cases maxc0D p) as [Hlt|]; [|lia].
        exfalso.
        pose proof (io_gapz _ _ _ _ _ HoutD p
                      ltac:(change (sd_elems TK_D) with 30; lia)) as Hg.
        rewrite HfrD' in Hg. exact (Hfp Hg). }
      assert (Hmcq : q <= maxc0D).
      { destruct (Z.lt_ge_cases maxc0D q) as [Hlt|]; [|lia].
        exfalso.
        pose proof (io_gapz _ _ _ _ _ HoutD q
                      ltac:(change (sd_elems TK_D) with 30; lia)) as Hg.
        rewrite HfrD' in Hg. exact (Hfq Hg). }
      assert (Hh0D : 2 <= hlen0D).
      { rewrite (io_total _ _ _ _ _ HoutD). unfold live_total.
        change (Z.to_nat (sd_elems TK_D)) with 30%nat.
        apply (zho_ind_two_ge2 (live_b t0D maxc0D) 0 30 p q);
          [ change (Z.of_nat 30) with 30; lia
          | change (Z.of_nat 30) with 30; lia
          | exact Hpq
          | apply live_b_true; [lia|rewrite HfrD'; exact Hfp]
          | apply live_b_true; [lia|rewrite HfrD'; exact Hfq] ]. }
      assert (HhubD : hlen0D <= 30).
      { rewrite (io_total _ _ _ _ _ HoutD). unfold live_total.
        change (Z.to_nat (sd_elems TK_D)) with 30%nat.
        eapply Z.le_trans.
        - apply (wsum_le (fun s => ind (live_b t0D maxc0D s)) (fun _ => 1)).
          intros i _. pose proof (ind_0_1 (live_b t0D maxc0D i)). lia.
        - rewrite wsum_const1. change (Z.of_nat 30) with 30. lia. }
      destruct (bt_force2 3%nat (sd_stree TK_D) t0D hp0D dep0D hlen0D maxc0D
                  (ts_optlen (build_tree TK_L ts))
                  (ts_statlen (build_tree TK_L ts)))
        as [[[[[[t1D hp1D] dep1D] hlen1D] maxc1D] ol1D] sl1D] eqn:E2D.
      assert (Ehl1D : hlen0D = hlen1D).
      { pose proof E2D as E2'.
        cbn [bt_force2] in E2'.
        rewrite (proj2 (Z.leb_le 2 hlen0D) Hh0D) in E2'.
        injection E2' as _ _ _ E _ _ _. exact E. }
      destruct (bt_loop (Z.to_nat HEAP_SIZE)
                  {| b_tree := t1D;
                     b_heap := bt_heapify (Z.to_nat HEAP_SIZE) t1D dep1D hp1D
                                 hlen1D (hlen1D / 2);
                     b_dep := dep1D; b_hlen := hlen1D; b_hmax := HEAP_SIZE;
                     b_node := sd_elems TK_D |}) as [stfD|] eqn:EloopD.
      2:{ exfalso. revert EloopD. apply bt_loop_terminates; cbn [b_hlen].
          - lia.
          - change (Z.of_nat (Z.to_nat HEAP_SIZE)) with 573. lia. }
      assert (HfnnD : forall n, 0 <= n < sd_elems TK_D ->
                      0 <= t_freq (ts_trees (build_tree TK_L ts) TK_D) n).
      { intros n Hn. change (sd_elems TK_D) with 30 in Hn.
        rewrite EtD, (HfDc n Hn). apply count_D_nonneg. }
      assert (HtotD : wsum (fun n => t_freq (ts_trees (build_tree TK_L ts)
                              TK_D) n) 0 (Z.to_nat (sd_elems TK_D)) <= 16384).
      { change (Z.to_nat (sd_elems TK_D)) with 30%nat.
        rewrite (wsum_ext (fun n => t_freq (ts_trees (build_tree TK_L ts)
                             TK_D) n)
                   (fun d => count_D d toks) 0 30)
          by (intros p' Hp'; change (Z.of_nat 30) with 30 in Hp';
              rewrite EtD; apply (HfDc p' ltac:(lia))).
        pose proof (zho_countD_le toks Henc).
        pose proof (zho_lm_tot toks Henc).
        assert (0 <= wsum (fun c => count_L c toks) 0 256)
          by (apply wsum_nonneg; intros; apply count_L_nonneg).
        lia. }
      assert (HrngD : forall n, 0 <= n < sd_elems TK_D ->
                      zho_live (build_tree TK_L ts) TK_D n = true ->
                      1 <= zho_CD2 n <= 15)
        by (intros n _ _; unfold zho_CD2; lia).
      pose proof (build_tree_cost_opt_main TK_D (build_tree TK_L ts)
                    t0D hp0D dep0D hlen0D maxc0D
                    t1D hp1D dep1D hlen1D maxc1D ol1D sl1D stfD zho_CD2
                    HelD ltac:(reflexivity) HblBL HfnnD HtotD E0D Hh0D E2D
                    EloopD HrngD
                    (zho_kraft_CD2_bound (build_tree TK_L ts))) as HmainD.
      unfold zho_cost in HmainD.
      change (Z.to_nat (sd_elems TK_D)) with 30%nat in HmainD.
      change (ZHO_K TK_D) with 2048 in HmainD.
      unfold zho_CD2 in HmainD.
      cbv beta in HmainD.
      rewrite EtD in HmainD.
      assert (E5 : wsum (fun n => t_freq (ts_trees ts TK_D) n * 5) 0 30
                   = 5 * wsum (fun d => count_D d toks) 0 30).
      { rewrite (wsum_ext (fun n => t_freq (ts_trees ts TK_D) n * 5)
                   (fun d => 5 * count_D d toks) 0 30)
          by (intros p' Hp'; change (Z.of_nat 30) with 30 in Hp';
              rewrite (HfDc p' ltac:(lia)); ring).
        apply (zho_wsum_scale 5 (fun d => count_D d toks) 0 30). }
      lia.
    - (* <= 1 live distance code: the corner lemma *)
      apply Z.leb_gt in ELC.
      assert (Hone : forall i j, 0 <= i < 30 -> 0 <= j < 30 -> i <> j ->
                t_freq (ts_trees ts TK_D) i = 0
                \/ t_freq (ts_trees ts TK_D) j = 0).
      { intros i j Hi Hj Hij.
        destruct (Z.eqb_spec (t_freq (ts_trees ts TK_D) i) 0) as [Ei|Ei];
          [left; exact Ei|].
        destruct (Z.eqb_spec (t_freq (ts_trees ts TK_D) j) 0) as [Ej|Ej];
          [right; exact Ej|].
        exfalso.
        assert (H2 : 2 <= wsum (fun x => ind (negb (Z.eqb
                       (t_freq (ts_trees ts TK_D) x) 0))) 0 30).
        { apply (zho_ind_two_ge2 _ 0 30 i j);
            [ change (Z.of_nat 30) with 30; lia
            | change (Z.of_nat 30) with 30; lia
            | exact Hij
            | now rewrite (proj2 (Z.eqb_neq _ _) Ei)
            | now rewrite (proj2 (Z.eqb_neq _ _) Ej) ]. }
        lia. }
      pose proof (zho_d_corner' ts toks HFI Henc Hbl HnnD Hone
                    (ts_trees (build_tree TK_D (build_tree TK_L ts)) TK_D)
                    eq_refl) as Hcor.
      change (Z.to_nat (sd_elems TK_D)) with 30%nat in Hcor.
      assert (HSDnn : 0 <= wsum (fun d => count_D d toks) 0 30)
        by (apply wsum_nonneg; intros; apply count_D_nonneg).
      assert (ESD : wsum (fun n => t_freq (ts_trees ts TK_D) n) 0 30
                    = wsum (fun d => count_D d toks) 0 30).
      { apply wsum_ext. intros p Hp. change (Z.of_nat 30) with 30 in Hp.
        apply HfDc. lia. }
      rewrite ESD in Hcor. lia. }
  exact HD.
Qed.

Lemma zq_t8 : forall ts toks,
  cEnc toks ->
  Z.of_nat (length toks) <= 16383 ->
  ts_optlen ts = 0 ->
  ts_statlen ts = 0 ->
  (forall b, b < 0 \/ 15 < b -> ts_blcount ts b = 0) ->
  FreqInv toks ts ->
  (forall v, 0 <= v < 19 -> t_freq (ts_trees ts TK_BL) v = 0) ->
  (forall i, 0 <= t_len (ts_trees ts TK_L) i) ->
  (forall i, 0 <= t_len (ts_trees ts TK_D) i) ->
  256 <= ts_maxcode (build_tree TK_L ts) TK_L ->
  (0 <= ts_maxcode (build_tree TK_L ts) TK_L + 1 < 0 + Z.of_nat 286 ->
     count_L (ts_maxcode (build_tree TK_L ts) TK_L + 1) toks = 0) ->
  (0 <= ts_maxcode (build_tree TK_D (build_tree TK_L ts)) TK_D + 1
      < 0 + Z.of_nat 30 ->
     count_D (ts_maxcode (build_tree TK_D (build_tree TK_L ts)) TK_D + 1)
       toks = 0) ->
  ts_optlen (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts))))
  <= wsum (fun i => count_L i toks
            * t_len (ts_trees (build_tree TK_L ts) TK_L) i) 0 286
     + wsum (fun i => count_L i toks
              * (if Z.leb 257 i then extra_lbits (i - 257) else 0)) 0 286
     + wsum (fun i => t_freq (ts_trees ts TK_D) i
              * t_len (ts_trees (build_tree TK_D (build_tree TK_L ts))
                         TK_D) i) 0 30
     + wsum (fun i => count_D i toks * extra_dbits i) 0 30
     + t_len (ts_trees (build_tree TK_L ts) TK_L) 256
     + (14 + 3 * (S2M ts + 1))
     + zho_bldesc ts TK_L + zho_bldesc ts TK_D + 6.
Proof.
  intros ts toks Henc Hlen Hol Hsl Hbl HFI HblZ HnnL HnnD H256mc HdL HdD.
  assert (HFL := proj1 HFI). assert (HFD := proj2 HFI).
  unfold END_BLOCK in HFL.
  (* --- entry frequency facts --- *)
  assert (Hc256 : count_L 256 toks = 0) by (apply zho_count256; exact Henc).
  assert (HfL256 : t_freq (ts_trees ts TK_L) 256 = 1).
  { rewrite (HFL 256) by (unfold L_CODES; lia).
    rewrite Z.eqb_refl, Hc256. reflexivity. }
  assert (HfLc : forall i, 0 <= i < 286 -> i <> 256 ->
                 t_freq (ts_trees ts TK_L) i = count_L i toks).
  { intros i Hi Hne. rewrite (HFL i) by (unfold L_CODES; lia).
    replace (Z.eqb i 256) with false
      by (symmetry; apply Z.eqb_neq; exact Hne). lia. }
  assert (HfDc : forall i, 0 <= i < 30 ->
                 t_freq (ts_trees ts TK_D) i = count_D i toks).
  { intros i Hi. apply HFD. unfold D_CODES. lia. }
  pose proof (dispatch_ol_upper ts toks Hol Hsl Hbl HFI Henc Hlen HblZ
                HnnL HnnD) as Hup.
  pose proof (toks_cost_regroup (ts_trees (S2P ts) TK_L)
                (ts_trees (S2P ts) TK_D) toks Henc) as E1.
  assert (EL1 : wsum (fun c => count_L c toks
                   * cost_L (ts_trees (S2P ts) TK_L) c) 0 (Z.to_nat L_CODES)
              = wsum (fun c => count_L c toks
                   * t_len (ts_trees (S2P ts) TK_L) c) 0 286
                + wsum (fun c => count_L c toks
                   * (if Z.leb 257 c then extra_lbits (c - 257) else 0))
                    0 286).
  { change (Z.to_nat L_CODES) with 286%nat.
    etransitivity.
    - apply (wsum_ext
               (fun c => count_L c toks * cost_L (ts_trees (S2P ts) TK_L) c)
               (fun c => count_L c toks * t_len (ts_trees (S2P ts) TK_L) c
                  + count_L c toks
                    * (if Z.leb 257 c then extra_lbits (c - 257) else 0))
               0 286).
      intros p Hp. unfold cost_L. change (LITERALS + 1) with 257.
      apply Z.mul_add_distr_l.
    - apply (wsum_plus
               (fun c => count_L c toks * t_len (ts_trees (S2P ts) TK_L) c)
               (fun c => count_L c toks
                  * (if Z.leb 257 c then extra_lbits (c - 257) else 0))
               0 286). }
  assert (EL2 : wsum (fun c => count_L c toks
                   * t_len (ts_trees (S2P ts) TK_L) c) 0 286
              = wsum (fun i => count_L i toks
                   * t_len (ts_trees (build_tree TK_L ts) TK_L) i) 0 286).
  { etransitivity.
    - exact (f_equal
               (fun t : Tree => wsum (fun c => count_L c toks * t_len t c)
                                  0 286)
               (zho_s2p_ltree ts)).
    - exact (zho_wsum_setlen_dead (fun i => count_L i toks)
               (ts_trees (build_tree TK_L ts) TK_L)
               (ts_maxcode (build_tree TK_L ts) TK_L + 1) 65535 0 286 HdL). }
  assert (ED1 : wsum (fun c => count_D c toks
                   * cost_D (ts_trees (S2P ts) TK_D) c) 0 (Z.to_nat D_CODES)
              = wsum (fun c => count_D c toks
                   * t_len (ts_trees (S2P ts) TK_D) c) 0 30
                + wsum (fun i => count_D i toks * extra_dbits i) 0 30).
  { change (Z.to_nat D_CODES) with 30%nat.
    etransitivity.
    - apply (wsum_ext
               (fun c => count_D c toks * cost_D (ts_trees (S2P ts) TK_D) c)
               (fun c => count_D c toks * t_len (ts_trees (S2P ts) TK_D) c
                  + count_D c toks * extra_dbits c)
               0 30).
      intros p Hp. unfold cost_D.
      apply Z.mul_add_distr_l.
    - apply (wsum_plus
               (fun c => count_D c toks * t_len (ts_trees (S2P ts) TK_D) c)
               (fun c => count_D c toks * extra_dbits c) 0 30). }
  assert (ED2 : wsum (fun c => count_D c toks
                   * t_len (ts_trees (S2P ts) TK_D) c) 0 30
              = wsum (fun i => count_D i toks
                   * t_len (ts_trees (build_tree TK_D (build_tree TK_L ts))
                              TK_D) i) 0 30).
  { etransitivity.
    - exact (f_equal
               (fun t : Tree => wsum (fun c => count_D c toks * t_len t c)
                                  0 30)
               (zho_s2p_dtree ts)).
    - exact (zho_wsum_setlen_dead (fun i => count_D i toks)
               (ts_trees (build_tree TK_D (build_tree TK_L ts)) TK_D)
               (ts_maxcode (build_tree TK_D (build_tree TK_L ts)) TK_D + 1)
               65535 0 30 HdD). }
  assert (ED3 : wsum (fun i => count_D i toks
                   * t_len (ts_trees (build_tree TK_D (build_tree TK_L ts))
                              TK_D) i) 0 30
              = wsum (fun i => t_freq (ts_trees ts TK_D) i
                   * t_len (ts_trees (build_tree TK_D (build_tree TK_L ts))
                              TK_D) i) 0 30).
  { apply wsum_ext. intros p Hp.
    change (Z.of_nat 30) with 30 in Hp.
    rewrite (HfDc p Hp). reflexivity. }
  assert (Eeob : t_len (ts_trees (S2P ts) TK_L) END_BLOCK
               = t_len (ts_trees (build_tree TK_L ts) TK_L) 256).
  { unfold END_BLOCK.
    etransitivity.
    - exact (f_equal (fun t : Tree => t_len t 256) (zho_s2p_ltree ts)).
    - cbv beta. unfold t_len, t_setlen. cbn [tr_dl]. apply zset_other.
      lia. }
  assert (HLlen : wsum (fun i => count_L i toks
                          * t_len (ts_trees (build_tree TK_L ts) TK_L) i)
                    0 286
                  + t_len (ts_trees (build_tree TK_L ts) TK_L) 256
                  = wsum (fun i => t_freq (ts_trees ts TK_L) i
                          * t_len (ts_trees (build_tree TK_L ts) TK_L) i)
                      0 286).
  { rewrite (wsum_ext
               (fun i => t_freq (ts_trees ts TK_L) i
                         * t_len (ts_trees (build_tree TK_L ts) TK_L) i)
               (fun i => count_L i toks
                         * t_len (ts_trees (build_tree TK_L ts) TK_L) i
                         + (if Z.eqb 256 i then 1 else 0)
                           * t_len (ts_trees (build_tree TK_L ts) TK_L) i)
               0 286).
    2:{ intros p Hp. change (Z.of_nat 286) with 286 in Hp.
        destruct (Z.eqb_spec 256 p) as [<-|Hne].
        - rewrite HfL256, Hc256. ring.
        - rewrite (HfLc p Hp ltac:(lia)). ring. }
    rewrite (wsum_plus
               (fun i => count_L i toks
                         * t_len (ts_trees (build_tree TK_L ts) TK_L) i)
               (fun i => (if Z.eqb 256 i then 1 else 0)
                         * t_len (ts_trees (build_tree TK_L ts) TK_L) i)
               0 286).
    rewrite (wsum_delta
               (fun i => t_len (ts_trees (build_tree TK_L ts) TK_L) i)
               256 0 286) by (change (Z.of_nat 286) with 286; lia).
    lia. }
  eapply Z.le_trans; [exact Hup|].
  lia.
Qed.

Theorem zr_l1_dyn_fits : forall ts toks slen,
  cEnc toks ->
  Z.of_nat (length toks) <= 16383 ->
  toks_ext toks = slen ->
  32506 < slen ->
  ts_optlen ts = 0 ->
  ts_statlen ts = 0 ->
  (forall b, b < 0 \/ 15 < b -> ts_blcount ts b = 0) ->
  FreqInv toks ts ->
  (forall v, 0 <= v < 19 -> t_freq (ts_trees ts TK_BL) v = 0) ->
  (forall i, 0 <= t_len (ts_trees ts TK_L) i) ->
  (forall i, 0 <= t_len (ts_trees ts TK_D) i) ->
  ts_optlen (snd (build_bl_tree (build_tree TK_D (build_tree TK_L ts))))
  <= 8 * slen + 21.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZHOCaseB ()) [] "#'{\p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000S10g001KS11g001kS12O1g003`S13g00<jf1!s7$>DS14g00>`S15g00?@S16Q12f2O!sX%8QS17g008oS18Q!s%Fg009TS19O1O1S1:O1S1;!s2%<O1!s$42g003FS1=Q13g01]0f3O1f2O3g0085S1>Q!tL$@;S1?!t-$?!t@4?Q!t$81f3O2Q!t#&04>S1@f6!uI$5]S1AO3!sB+6;f7O1Q!s:%3g007[Q1>f0Q1AO2Q!tQ$Q1;O1f0O2!sy-:9f:f1O2!s_$pB1000i201bpB1120g00;Yf8f9O2!sU%?`S1BQ14Q1Af0O2S1C!t3&7!u?-?Q!vW'DO1S1EO1S1FO1!tF0@`S1Gg00B<S1Hf<g00CZO2!tX411v!tX$1Q13!tE%g00E5S1IQ!s]&FPS1JO2!uM%i221i!sW$2!sW+Q!sR%=g00GjS1K!sR'!sM%g02K<!sR$BQ!uC&g02KWS1LO2O2S1M!u%%Q1GQ1Hf?Q!t;$!xa%Q5S1Ng01^DS1Of1f>O2g010AS1P!xw%eFS1Qf1g00T]O2!vC$9!wj$n010!s#$2!{N%RO2!uj'!te%S1S!tc4M4S1T!tc%U!tc3K!tc'2>FS1V!t[%!sy1f3O3Q1Sg02NQ!sb$!uP1@!uP$S1W!wJ%NQ!uI$?O2Q!tl5!s\$U!se3!tR&Q!tM$?!uH5Xf4O3Q1Xg02Nlf>f<!x}'Q1O!v:$?!s%4!yV$YO1S1Z!{u%S1[O1S1\O1S1]f>!yD&g01H:S1^!sr$N!su$]f?O2S1_Q!wR$Q1QQ1]Q1]O2S1`!wO<!{L$!tb%!{:&9O1O3i231zpB0123Q1^Q1Pg010aS1a!t'$=!tD0@O2!tA%!sg,!x^6b!x|,O3!t$$0Q!u5&A!tQ+Q1N!tT-!sW33g00ogS1c!sP$!sK,_f0O6Q1`g02PGQ1]O1S1dO6!wm$W!ux&ef2Q1]g00f?S1fQ!#6&$!vN$gO1!|D'5Q1g!#52%fdS1hg00gDS1iO1Q11Q1iO1g00h0S1jQ13!s3%NS1k!s3+lS1lg00iPS1m!s;'j;S1ng00jZS1oQ1og00k:S1pg00kZS1qQ!sQ&Q1nQ!sG$Q!sB$l>S1r!#3>$liS1s!vG%O2S1tg00mLS1uQ!s<&!uV$vO4g00n3S1wO7S1xQ!t$9Q!s{$Q1vg018;S1y!sk'7!#7H3!zB$z!z@%{!zI'|O2S1}O4Q1wO7O7g00nS!t6,pO2S1~g00o5S20f0f2Q1c!y2$aO2S21!xS$Pg011Af0f2O2Q1aO3dg01!si$Q1Af1O3S22O4S23i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6Q!#7L&!v0%24Q1>!{h$|O2O2f0i277__arith!sW$7i284cstr!s4$8Q1BQ!sZ,LO2O2eO2O6!zW'e!zK,!s6$!#4U'!t/$S25O2S26g01;\S27!|`&1Q1]O3S28O1S29Q!}e-f2fCO2S2:!}d+!z_$O2S2;!}cKOf3fD!#3{$!|+%1mSS2<Q1PQ2;g02:ES2!u3%!t~%=!t:$Qf1f0O2Q2=O3Q!tx+2f1O3O1S2>!#4p$!s@,1f0O!xL$!se'!#5I$2=!#5C&S2?Q2>!sF,3!xH$!sF,g02:e!tC%f0n20!uI'1!uJ$000i291y!u:$9i2:1x!s1$:S2@!u2&2?pB1129!s+$:S2Af0f3Q1]f1O3i2;1H!x0$;O4!tR&2=Q2;O3g01M;S2B!s9&!#4g0f4fEO2S2CQ1bO2Q2C!#4C+!~|'DO2S2D!~|/2D!#3w$!#>M&4O2S2EQ1>f4!xt&F!t205fFO2S2G!#?w$2GO3f!#=8%f6O2S2HQ1>f7!sa$!s[$hQ!#3r01XGS2I!wK$O2S2JQ!#3r%!~;@g01[2S2K!s1%YmS2L!t'$9O2S2MQ1t!v8$ecS2NQ2M!~%&Q1~Q23!|x%!|l%!|c%i2<4__x1!v:$<!z<+!#7N%AO2f0!xU$12<!zP%9fJO2O1!|p'=2H0!sb$=!s+$;!xu%!xs0!s/&!}<'Qf!#5%%2Of0O6!xI%!#<`%D!#?q$2O2S2Pf6f2!ws,!|[$QO1S2R!wv-QO!vW$S!wy,3O2S2TQ1>f3!w>&BQ2EQ2FO2f2!sJ&!~%$UQ1>f6!wb;Q!wS,g01XeS2V!wX9!#7+>2MQ1yQ!#6M'S2Wg01ZPS2XQ1oO1Q!szW1tQ1u!xF,S2YQ!su'1l!s^82YQ2WO7S2ZO8S2[O8!xz;!xr,25!vH&!v|$\!v|,!w`$]Q1>f2!#6v%!#3%&^!#AO,<f0f8f1f2O!t4%7!y8QBQ!t1+!#7M+i2>3Hne!sj$>i2?2Hi!s2$?!s+$!x1$26Q29!z~&2PQ2:!#C4,!#Cn0!#8&,!#;^$!#Lw$2_O2S2`O2S2af5f1Q2RQ!yr%!t_'!sH%b!s9$!y{&2_O2O2f1Q!#3/$5!s7$!yhAQ!yc^s!s2$_O2!xo+cQ!yfB!y9IcO7O8!y3H`Q!y%%2]Q2b!xp'!xm27!xm`\Q1>f1Q!#J9$eO2!xX4a!#4U&!#3=&!#Hw/C!#Hw2g02PifCfBf@f:f9O5!{8']g00OUS2dg00M;S2eQ1J!#3q$f!#JZ$2g!#8^%!#?b'NQ2g!#Es+S2hO2Q1>Q2hQ1N!#4E$g00_XS2iQ!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%Fg00`7S2j!#7Y$kO1S2lO1S2mO1S2nO1S2oO1S2pO1S2qO1S2rO1S2s!#\v4!s$7S2tO1S2u!sPE!s$~!s$~!s$~!s$~!s$YS2v!sKE!s$=S2wO1S2xO2S2y!#`w+Q1OQ1NQ2dQ!#8|$DO2S2z!#8|%{!#8h-|fCO!#a1-!#9;0!sf%KQ2fO2Q1K!#X[,2S2}!#9K%}!#9K'Q2uO1S2~O2S3!#cu,Q1V!st1z!st531!tW2!se%!#;H%Q2{!#;%12|!tL&|Q!uo?EO2S32!uo$!t;,fD!ui:31!s{%31Q!u6?32O2S33!u92!s|2O!#I?$@g00K;S34!sn$0g00KXS35Q33O1!#R0$Ng00WQS36!sq$YO1S37!v&%7!#i&,!#fZ'38O1S39O1S3:O1S3;!#VW$!vF'!uo'FO!ul%O!#>X4!sI'GO2S3<!v:2S3=!uz&=!vw@HO2S3>!sc4?fGO!yeE3<O!xo5@!tF&@!wBA>!sa6A!tD2!uk23?!t%&?!uI@IO2S3B!yB3H!uF:3!#lM%3A!t~ABO2S3C!yB3!s|34Q1@Q!y;'Q35Q3C!y6+Q36Q37!uY$!x\,!x?7!u/$!wW2D!tt&D!uq@KO2S3E!uq3JO!x9FEO!wV5F!tC&F!v9@!tI%LO2S3!zI$H!vC3K!tN0g01Rl!vE4H!vE,!s%7g00WnS3IQ13Q36Q1Of0!t@%J!#n]$!tS&MO2S3KQ!#o7&S3L!#IF%2Q1AQ2wO3Q!sj+3J!#^l$g02R?S3M!}^'[!}U%Nf0O2g01_US3Og019cS3Pf0Q3NO2O1S3Q!#he43R!t<3O2!t>,!#J]$MQ!#pP&!u/-KQ3K!wE&!#pj&!sl+u!sl2V!up%g02?WS3Sf0O1!sV6!t&%3G!xy&]!x+%N!uZ$?Q1:O1S3TO1S3UQ!#4_%8!#4G'V!w6%cZS3WfLO1!x8,!s$%g00diS3XfL!#4H&!s2%K!t3%!#f{'!su&YO1S3Z!tM%!{h%J!{h&g02R\fLfKfIfHfEfDfCfBfAf@f?f5f1f0O>g02T0!sI$J!sK$GfFfCfBO9Q14!vy6JO2S3[!xi%\Q3LO2i2@1n!v=$@!xq+1N!xt-\g02UGS3]Q!s_%!vk&!sT-!#ph7!s%13Y!ub%^!#=r73_!vU%2V]fMfL!uA$DfCf@O7!u=6N!y89!{G%NO2S3`O2S3a!yE<!w/&17Q!#9Z$b!t0&!yQ$MO2i2A1d!sY$A!yH/!u]/\!u2,c!xD%^!tr$!sn%N!}9+N!ts0JfOO2S3d!wN&e!wN%fO2S3g!sY$!#sQ+!uU%!yn%!|W4Q!sZ%h!uO'S3i!wT'S3j!sj$!#dF&!~p1O!t]2PO2S3k!~m+!}T3S3lQ1IQ3e!|/&S3m!#b`$0123S3n!#k%+!t5&g!t^'o!si,p!sC'h!sC'q!sC,rO2Q!sn,!}J%`!}J,S3s!uD,3m!t8$l!tx$!#kL'2X4S3t!#7Z2!xl&!#7R-uO2S3vQ1>Q3uQ3!w@$wO2S3x!#:n9dO!#8>2!x<%AO3S3y!#8y+!sz+!#DK$2_O2S3z!~U%!sM&S3{g02X[S3|Q!t>/3ufM!sy+}!ss613f!#fO$:Q2_O1S3~O2S40O2S41O2Q3}g02YES42Q3vQ3wQ3vQ41g02YnS43!s:$vQ1cp-0Q3vO2Q1=!s1%Q3vO3eO3g02ZTS4!#9]$3Q1>!t?/!s4$!#8M$[9Q1>!#[r$S45O!#hn$9!sN%S46!vo$uQ!#xx$3uO2Q30Q40g02[WS47!t+'!s%/N!t80!s19N!sS'c!tT%\=!t_+\`Q1N!t_%O4O2i2B1m!s]$B!s+$@S48!v]$A!tc&1AO2S49Q2~Q3~g02]DS4:g02]iS4;!te-5!s%$!t]84;!sr'5!#9I,:S4<Q2uQ2_!sD&2_O2O<S4=OBS4>O<O6Q43Q3}Q3}!wP'}!wP,}Q3}!wP$O6f2O4S4?Q3{Q!{56d!#@~24@O2S4AQ1>Q4@Q2yO2S4BO2S4C!#A/2!~>&!{,-O!z2'4D!{,,!sr+!z8&|O2S4E!{,$!sM'S4FQ3|Q!t1/4@!{{,4G!sn7!vk-|O1S4HO2S4IO2S4JO2Q4GQ42Q4AQ4!s`$4JQ43!s/$A!vL&4A!vL+!s=$!vL$Q!zq=46Q4@!tM$!wU$4@O2Q2yQ4IQ!zG_!ye+49Q2xQ4HQ4!y$%!yPH<Q2wQ1|!yV'|!y8%KOBS4L!y8'4GQ4G!uj'G!uj,GQ4G!y8'4O4S4MQ4F!#q?+OO2S4NO1S4O!yG'5Q4N!y9%P!tk'!#u@3WiS4QQ13Q!#uF$2O2S4Rf1Q!$&I%O4S4S!#uUGQ2K!s+$MQ!#uN%?!z_+TO3S4UQ2NQ4U!#uNA!vG$<i2C4__x!|g%C!u2'!#:g%f0f!s|$VQ4VO!#uZ%!s+$Cf0!#:q/RO2!#96+!#;E1RO2S4W!sU0S!sU&!#;E6O2!#jP&2128i2D4HdL!#j8$Di2E4HdD!s4%EQ3rg01i<!t;$f!sl']!so%Q!~4%!x$%4OQ4P!#nL3!w>&!w9,!#m08!$,?DQ1y!wY&1tQ1}O3!$+k'!wB;Q!$&h-!~O%S4Xf0!uq/!ui%!ua%O5O6Q3jg01ggS4YQ3oQ!#=g'4O6!#C32O!v|+Q3f!#@>'4Z!#>A'4[g01jRS4\Q4ZQ!#@W&!u8$!#rw+!#O9$g01l0!$#p$!s2$RS4]!y7']f1O!#Aq&!$=_%!s2$!s0$PQ!sO/3!$?{&!tt,T!#Bp$4^f5O2S4_!y90TO2S4!#?{$!sE%aO2!#Cj+5fSO2S4bQ4aO2S4c!#CN'f1!#CF<4aO2O2O!sJ$!te'4O3S4dQ2B!s6%!ux2!#71%!u-2V!u-&e!#p}$!u'-VO2S4!#pE%4g!|J%h!u-/1fUO2Q!s:$!#LO%9O1!s6$O2O3i2F2Hp!|o$Fi2G1p!x#$GQ4X!#C2&!uQ'!vj,!}?%4g!#C@$4iO2S4j!t?+Q1]!t@%i!t@2!sN$k!#CY+!$9^54kQ1NQ4jQ!sN1hg01?0S4lg01moS4!{~&!s-&O2S4nO1S4oQ11Q!s1%pg01T3S4q!s|$i!}>$3!$3'$1!s0$g01nYS4rg01oHS4sf0f1g0207S4t!#?a$25S4u!ux-O2g020aS4v!s;$9O2S4!{>$xg021KS4y!t:$t!s+$!s_%AO2S4zQ4wO3Q4xO3S4{g01NYS4|Q!$6u+22_!u~'!w2'!#P-$Pg023PS4}Q1Qg023mS4~f1O:S50!u`$lQ4l!tz%4N!tl$56!v/&O1S51g025^S5!#{\$Qg026DS53!t9:Q!t4$Q4~Q4sf0Q4xO<Q!sSL{O<O4i2H3lm!$8S$H!$98$O7i2I7fv_lis!$8]$Ii2J8hyp!s8,J!{Q-!t5'!{E-UO2S54!{E%55!z0%56O2S57!z0'AQ56O2Q57O2O3e!z@&TO2S58fE!$?V%HfU!sj&9!sj&:fDO!#:-$Ff5f0f4O7i2K1!$$y$Kf0O1Q27Q4dO1!zf&4bQ!{j455f!tZ$;!}#/6!tK%<Q!s=$!tp&;!|}%!{8&4oQ4pQ!z\%5<!s/';!ze,!zg,Q4r!w+$f1!yr'wQ!zA&!#<q'5=O3S5>Q!zA%5>!sP'zQ5=O3O3S5?Q!z1-Q50Q51Q!y0'!xVL5>!y'N5?O<O4!x|1!xq%!xe04c!~P$!#6L$A!#6-'eQ4_fBf5f4!#GK5!#Nv$4`O!#`635@O2S5AQ1>Q5!#eL$S5BO2S5!#FH'!#Ob054!sj6DfTO!#Fh%5E!#G7%5FQ1BQ!t$,zO2S5GO2S5HQ!sK,IQ3|Q!t:/5@!#?^$!sr$JQ5HQ5JQ42Q5AQ5!su$5GQ43!s/$!#G-&5AO2S5K!#FzB5@Q5!#Fz&!ul%LQ30Q3z!#F}l~Q2_Q4=OBS5M!#F<&5JQ5J!tx'!|^$NO3O6f8O4S5OQ5I!wu6!}u&!w%/PO2S5Q!vk$P!#LB$5RO2S5S!#K7+!sb%!#:x%!sb/TfU!vq+U!w@'V!we$!sx'4EO2S5WO2S5XQ!sK,Y!we$!t2-5P!xY-ZQ5XQ5Z!we$QQ5R!s+$W!uk$Q!t%$!uk%QO2S5[!weDPQ5P!we'!ud$\Q2yQ4E!#Kdn1|Q4KOBS5]!we+ZQ5Z!tx'ZO2S5^!we$:O4S5_Q5Y!#Jo+UO2S5`O1S5a!#Jo+5`!w&%b!x2+f8O2S5cQ1>f8!vv$!$EX+9Q1]O3O1S5df!uK'4qQ1ig01UhS5eg01VTS5f!$A%$U?S5gQ13Q2kO2S5hg02=<S5i!#:`$=e!sL%Q3!xW+jQ!sV&jO2S5k!#4w$lg01W=S5mO2!#H'&O3S5n!#H0'!#L]$!#H6%f!s6'!s+&Rf2!#Li+!s2/O4S5o!$87Ag02;FS5p!$><UvQ!$C\-O6S5qQ!$?5_vQ1u!#NH&!{S$r!$9O&5s!t$+!tyW2MQ2NQ1v!ty-tO8S5u!$9Z%!$PM$21Q22O4S5v!#K-4!zm$<!s+$!#OB1]f0!$Iu$WS5w!#s-,]f2O2S5!#^n%!$N/$3Q!sI'!}t'y!s5+!#Ox-!#rO'!{T$!#~O%5{f;f6fC!#9v%7!$:V<!#L_/3!#>O%>f0O1i2L1rn10212012L00021112K1112@!sW$!si%L!#?&$!s+$GO5!$QP+NQ3pQ3sO2Q4[O3g02^HfOfN!#l%%EfLfK!#lV$O;!u|$!#rA&!#nG$3V!s2$WfOO!#n51Q3X!#N'%!s2+!#n-+8!$d'0?Q1{O1S5|!#kL/5}O!$B/'4Q!#r>$S5~Q14!$dn'!sX%S60O2O2S61g02_aQ1HfR!w$%62!$Q7$!u0$GQ6!$=]%GQ62g02a;S63Q62O1S64!#O7$2bQS65Q1HfS!sh&6O1S67!tS+Q63Q!s:%8O2Q14Q68Q!tM'9!#MC&GQ4^!$hV$3!t|&GQ59Q63Q59O1S6:O2S6;!#Q4%3f1!$T;$SO2S6<fBf3Q!#:B$!#5a$5aQ5!#CZ$!$CyTl!}jVsQ13Q3NO2S6=!$J+06>!$DsD!$\F&!v2$!#UB'!#3K'Z!}V%!}G=S6?!se$1Q!$C1-|!w#%@!|j/S6Af0f7f6!#Xe0!|9/!vf5p-0!vip6>g01YIS6B!sE7f3O6O7S6C!#5B+tO8S6D!uzAi2M4__p!#iM$MS6E!u+'BQ5~f1O2S6FQ28!#4%1!#3x,MS6Gf0Q14f7!wO$!vD$3!vD;O3O6!{0$<!zx%Q63Q4^O1S6H!}g$!{;%6!#b<$4!#Vb$U!#Y:$!{#&0Q1OQ6:fTO2S6IfCQ6:!#B?/5DO2S6JQ1>Q5D!#Fn$6KO2S6L!#Fn84!$4d56M!#B/+6N!#gN+!s},zO2S6OO2S6PQ!sH'S6QQ3|Q6LQ5EQ6PQ5EQ42Q6JQ6K!s+$OQ43!s/$!#D\&6JO2!#AlCDQ5D!#Al&D!#mu$3zQ!#EU,EQ5E!#@n&EO2O3O6f9O4S6RQ6Q!v91!vR$S!u:$T!#E:$6!s9$U!#E:2!#96$WO2S6V!#ED26WfV!v;+X!v;-!t#'4EO2S6YO2S6ZQ!sH'S6[!v;$UQ5UQ6ZQ5U!v;$SQ6T!s+$Y!v;$S!sl$!v;%S!v;FTQ5T!v;'T!#id%EQ!#D',!t=$!v;&U!v;&;O4S6\Q6[!#D$+VO2S6]O1S6^!#D$+6]!uf%_Q6?Q6Af0Q63Q1HfY!#7T%`O1S6af5!~r>!wJ%!t;%6^Q6_Q6EQ!|>&Q6a!|?$Q!sj$!|@D1Of4fTO2Q6IO2!#c%%;!s+%i2N3Hd!$gD$N!s9'O2Hc!vK$Oi2P1!s1%P!#5E&!su$1fQO2!|\$4fQO!$XP'!~4$!sP'!$gF,68O3O1S6bg02cmQ4^f!#;7$4!#;7%4^!#bO$GQ4^g02eGS6c!~:&d!#;7%f]S6eQ59O1!#;&,c!#:G%f!#;&%f!#;&%!#;#,ef4!#;#01HfW!wL&gQ6cQ6gO1S6hO2S6i!#;104fUO2S6jfD!#S>16MO2S6kQ1>Q6M!#3-%lO2S6m!#3-86V!#3-5n!{q-o!{O'p!{t$!t$+zO2S6qO2S6rQ!sK,s!{t$mQ6NQ6rQ6N!{t$kQ6l!s+$q!{t$k!sl$!{t%kO2S6t!{wC6MQ6M!{w&!uW%u!#3736NQ6N!s}'NO2S6v!#M#'6wQ6s!vE1!~c$x!uC$W!#3:%!s'$z!#3:8XO2S6{!#3:3|fW!vG+}!uz'~!vG$!t&'4EO2S70O2S71Q!sK+72!vG$zQ6XQ71Q6X!vG$xQ6yQ6xQ70!uH$x!sl$!uH%xO2S73!vGDWQ6W!vG'WO2S74!#3C36XQ6X!s}'XO2S75!vG$<O4S76Q7!$fR,!sh$7O1S78!#3F+77!ur$79!#3F&f8f7!#33>!wC$!t$%78Q79!#33,f!#D$$!sh$!#<KDj!|D%Q6cQ4eO1S7:!#<K-iQ!#<K'6fW!#<K5hfVO2S7;fEQ6h!x|1nO2S7<!wx$n!|C%7=O2S7>!|C:{!|C57?!xz,7!#BD%S7AQ1BQ!t$,zO2S7BO2S7CQ!sK,DQ3|Q7>Q6oQ7CQ6oQ42Q7<Q7=!s+$BQ43!s/$<!w{&7<O2S7E!xzDnQ6n!xz'!uW$F!|C5oQ6o!xz'oO2S7G!#9B'7HQ7D!vE1|O2S7I!uC$!$KA$S7JO2S7K!|C9YO2S7L!|C37MfX!vG+!#?J&7O!vG$!t&'!|C%PO2S7QQ!sK,R!vG$KQ6}Q7QQ6}!vG$IQ7J!s+$P!vG$I!sl$!vG%IO2S7S!vGD|Q6!#}`&!uY%T!|C5}Q6!$'t&6}O2S7U!vG$=O4S7VQ7R!|C,!|a$WO1S7X!|C-W!ur%Y!#<c+cQ1Hf[!#8=$7ZO1S7[!#<c?!wV%!t;%7XQ7Y!#<c-7[!|W$S7\Q!sm$!#<fF5fVO2Q7;!#<f4Q3Hs!#<f$Q!s9'R3Hc!$;G$R!#<m$!#<h/6b!sz&2!#d4$OQ6dfS!#<k/!#<q'g02h9fQfPQ64Q6cQ62O1fOfNfMfLQ65!s6$Q6e!s-$g02iP!sH%1f0O=!t4$!$Fl6!#mj%EO1S7]!#zO%4W!tr'AQ2v!$=G'DO1S7^!$#/-4W!sl$!$~E&0Q!#QO$7!#k>'1S7_!sF0cQ66O1O2Q3VQ17Q39O1S7`!#x`0!$=62!#?r%!t`$3NQ2t!$E{5RO!#mt$bQ!$E|&S7a!s\&!$?_-5}O2Q3ZO2Q3_O2Q3cO!$DY,PO!$MC&!%$~,!$>5-GQ4^!#}U$]!s0&!t1&@S7b!vL'!sP&66!$&T%]!s1'!#W4$IQ7b!u=-1!%%L,!wW'!wO+1Of0fTO2S7c!wX4!wP17c!w,0:O2Q!w@2f!w;%!w3A!w-5!#qF'67Q69Q6eQ4^!#C5/dO!#C,$d!#C,&!$CD-!uC%!u=$UO2S7dO2S7!#sF$PS7f!vQ+1!$BD,1Nf0!w4'e!vb+4!$An'7g!xl0GQ6g!wZ'!s0%!wZ'!w+/!vy9VO2S7h!vy3S7i!v|3h!vi03!#E6$7j!w+5h!w+WS7kO2S7l!$D<'7m!vd'!u$-7d!vV'n!tz/oQ!sT,!t~+d!t~2!#>4$p!t~47:!t~GS7qO2S7r!tN's!u/,t!x%2Q7iQ7g!$-c%!uH,Q!%1R$!%=/$6:O2S7uQ2=Q2@Q2Af0Q1]Q7pQ3tQ6pQ!#G1-!#G_-40O2S7vO2!#GD27v!#GD+6t!$8;%!s5$!$;#E!#GH$!#G=$40Q!$?M+!#G=$6v!sv'NQ6N!$93&:O4!#G>%6~Q!#Eh-!#F>/IO2S7wO2!#E{3w!#E{+73!t-'xQ6x!t~GWQ6WQ!#Et%IQ!$;;+!#Et$75!sv'XQ6X!t~'<O4!#Ds'p!#Zn%3Q!#m$,!#lGC!#\r<Q!#\m94O6!#_c-!s|9!#kP-q!$};D!s+$C!s+$MS7x!uA,!#]4$2O2Q!#jA&!#jQ$3!#]>4!#j>1!#]J%7y!#T2%3Q1HfZ!#?C%zO1S7{!#TD$5{Q7{f6fCO5!#>a<!#>3$!%75-7uO3Q!%708!#4?5WO2S7|!#4?4}!#5A'!$&y$7~!$5n%0!~//!|k$hO2S80Q3V!s='`Q7^Q!$\k&jmS81!%GD&Q7]!~X4S82!s733!s701!s41!#:s&!#4#%|!#4#11HfX!vk%84O1S85!#614cQ!sA%6!#69W87!#8,'7}!#7]$87!#:U'0!#4#/7:O2S88!#4#1!#LA$7AQ!#Jm-!#KC-40O2S89O2!#K$289!#K$+7E!}/&!s5$!~#GnQ6nQ!#Jy$!#4#0oQ6oQ7G!~#'oQ6o!~#';O4S8:!#J}%7OQ!#IO-!#I}/IO2S8;O2!#Ib28;!#Ib+7S!u%'IQ7I!u%G|Q6|Q!#I[%!#4&/}Q6}Q7U!u%'}Q6!$NI'=O4S8<!#HJ+7xQ!|{$7\!#L^+[O2S8=!y>&>Q7[f6fD!|vQ88!|vOXO2S8?!|v48@!|v&84!|v%8A!|v+3VQ!{p3!{b18?!{=0a!{P76`O1S8B!{PYC!{P+8@!{P&CO2S8DO!%Pd-PQ!%Qa2!sV$36Q!uC-7^Q!~F3!uC$!t2$!sw2!$@-5!s|-!ss$!sb63Q!zf%!xi/!yp&!#of1!$M4Q!%Cd%75S8E!su$sQ13Q7!wt$FQ2MO3S8GQ!sB/!#SH+8H!sU'^O2S8IO3O3Q4TO3Q2N!t-/Q8GQ8I!sB&!$N-G!#:8$!uX'!z93f0O2S8JQ!$<o,!vS%!%Yu'NQ8J!s:$f1!%7I%!#}X-!#Fl+Of0!|<%K!#6g4\!|O&LO1S8M!#6g7L!#N:&!#CwA8N!z=5O!tU&8K!|F1S8P!#T'>~fFO6Q1`Q1dO6Q80!%FY-!#7<$pO2!s;/!#D{-oQ36Q5:Q3]Q!$?<%!z%$7t!#8C+o!{q%7t!$:r$!#Nk/e!#Nk'e!#Nk/8Q!uM'Q4\Q8QQ!#FQ&!tI$BQ5~!%A:%NQ3NQ15Q2t!$#A&S8R!{|'Of1fVO2S8S!xc,!$@D$!w;'2Q85O2S8T!wQ02Q86O2S8U!#=;+2;!#=;'Q81!%Rn%!#=56!s4>!#=/3!yG&!#bl$8!t9'!t[/!tQ%!xzCW!$JF-Qf1Q7jO2S8X!sk$!#3o&!t:%3!#6X$Y!#3o+!un-3Q8BO2S8Z!un-O!un03!unfS8[!uq%!tT7!tJ%!#6wBO3f0!$Dn/8Y!$LL4!$Dc7uQ13Q7_O2O3S8\Q8\!$DBf8\O<S8]Q8]!$CsE36Q8V!tQ$S8^Q8^O3eQ8U!wq64fYO2S8_!vC+!#D`+Qf!#;E&`!we0!s<'a!whSS8b!wZ&!t=0!si3!w@7_!w@O3V!w@%cQ8c!w@hcO<S8dQ8d!w@JY!tQ$S8eQ8eO3e!#ET%2O!#EI,!vd$!$H@;5!%4T58fO2S8gQ1>Q8f!#k'$8hO2S8i!#6'&!#k'08=!sj6jfZO!#gb%8k!#};+!s},!$pt$!sB'S8lQ3|Q!t1/8ffY!si+m!sc0!#GH$nO2Q8mQ42Q8gQ8h!s+$nQ43!s/$g!#g&%8gO!$ef&!s=$!#EME8fQ8f!#h5%8fO2!#GX38mQ8m!t-'m!t-,mQ8m!#E]&>O4S8oQ8l!wA38>!vE/pO2S8q!uM$p!#ko$8rO2S8s!u~'!#ko0\O2S8t!#ko28uf[!vH+v!w3-!t#'!$\o%!sB'S8w!w3$!t3-8p!wv-x!sc1IO2S8yO2Q8x!w3$qQ8r!s+$y!v'$q!sQ$!v'%q!v',qQ8q!w3GpQ8p!w3'p!$l_+!#Ib'8xQ8!#v[&8x!t-,xQ8x!w3'@O4S8zQ8w!#lK+[O2S8{O1S8|!#lK+8{!vN%}p!$51C!$3~$!#B_AM!#lE%>f8!#=R&7Q18Q3TO1O1S8~O2S9!#v5E!#?q$!%e+/OO3S91!#K$5!#6L$5fZO2S9!%rm+!#66-!$YJ%93!#66DS94!#6$$92Q7`O2S95!#R%18aQ!%iQ48!#lU$2S96!%iT$14f1f2O2S97!z>'4!$le$!sX,2f1O2S98!%iG-99Q97!sI,!$o5$9:!%iJ0kJ!%iJ>!t|$!$zo%!tv&9!%i7$!%i=%f0!v0$!}?08jO2S9;!{I$j!#5:$9<O2S9=!#5:9tO2S9>!%#;2!},+9?!uG'@Q1BQ!t$,zO2S9AO2S9BQ!sK,CQ3|Q9=Q8k!sT04!tV$DO2Q8kQ42Q9;Q9<!s+$DQ43!s/$;!{q&9;O2S9!#U[&!s@$!||GjQ8j!||'!uy$!#Uf48k!te$!}#%kO2S9!#Uq&!s@$!}&'?O4S9HQ9C!vv1uO2S9I!uF$u!#5#$9JO2S9!#yp9]O!%F63\!vr+L!vM'M!vD$!s|'4EO2S9NO2S9OQ!sK,P!vr$KQ8v!sT1IO2S9QO2Q8v!vr$IQ9J!s+$Q!vr$I!sQ$!vr%!sQ$R!vr'IQ9!#WLF8uQ8!%%w&!uu%S!#4s4v!te$!vr%vO2S9T!vr'vQ8v!vr'AO4S9UQ9P!#4v+\O2S9VO1S9W!#4v+9VO!|Y$Xp!$C%Z!$BE,!$QLF!$RE'!#d_FM!td&6F!u$$]f1!#yT,!$BU'!#66$9Q90O2f9f8!#5vP8a!#Yu7!#5s$6f[O2S9!#H^,!#bV59Z!#5O%YQ7`!#`O,!#D<-9!#HV,S9[!#HYE!sp$S9\Q9!#HYg9\O<S9]Q9!#HYF95Q95O3eQ93!#R>,8`!s3,n011200102010!%s@$0!s:7!#u<%!yz$^fEf1!$$b51!$J8o!%k8F!#Xy$6=!#YJ%8~O2!${j-!$MNL!u2$!#S|+9!#\z$!$MH0f0f5f4!$'lX>f5!{=%5f4O!$'gA!zu'9^!#yG%1O2O2S9_Q36Q8S!#=k&X!#R8/1!#xGIS9`O2S9aO3!#{J$!$Wy-!#x3%!s?%2!#YS&g01fJS9b!|A$!#xF&!$~Y%8Q!sL'!#Wl&!#|?%!vn&!%r$'!%Xw'v!#Wl'9c!#?5&X!#Kb-2Q85!#96/7?O2S9dQ1>Q7?!#=-%eO2S9f!#=-87LO!#KB39g!$3~+9h!#G5+!s},!#KB$!sB'S9iQ3|Q9fQ7@!sN0!#<}$jO2Q7@Q42Q9dQ9e!s+$jQ43!s/$d!#91&d!#Ep'!s=$!#9-E7?Q7?!#9-%7?!#K,57@!t_$!$58$@!t-+!s=$!#vh-9i!va1MO2S9k!u:$M!#<q%lO2S9m!#<q/5!%^`-9n!#N&+9o!vQ-!sm'!#J`%!sB'S9p!vQ$mQ7N!sN1IO2S9qO2Q7N!vQ$kQ9l!s+$q!vQ$k!sQ$!vQ%k!vQ,kQ9!#|'F7MQ7!$DM&7M!#JK57N!t_$!vQ%N!vQ,NQ7N!#NX,Q9p!#<P+YO2S9rO!&,S,9rO!&,S%!&$&$5!{9']O2S9sO2S9t!$Jx+6Q8MO3O1f!$Jg$Af7O2S9u!#J4$!sT%vp!#y0+!$jo%Q5eQ5fQ13!$j0&!wi$wQ5lO3Q!$j%0!$i~1!$j+02Q!%7s-3O2f3!$iy-!%7~-!%{;e!%3e+v!#6y'S9x!$ioC!$_BU!$_7$4T!#j,&!#~595!#~5F!$k?K39!$_p'!$k9e!u3+O6O8!$#TJi2S4__x!#?u$S!#B/$S9y!yX0!#:U$!yq$z!~W&3Nf2O2!$Pv$4!%3Y$!%38%f3f4!$$#<!$$,6S!$$3%9{!$$3-!%5\$O1S9|!$$0$!#I;'`!#I;&9|f:f1f<fI!#@/%!&#WO!#;c0!s-$!#Cz0X!#Cz;GQ6`f3O2Q!#ec&7]Q8Y!#},38U!#9s-3Q8B!#68/9gO2S9}Q1>Q9g!#9s%~O2S:0Q8m!#5k,!sH+!#]Z%!sB&S:1Q3|Q:0Q9h!sN040O2S:!#9i$Q42Q9}Q9~Q9}Q:2Q43!s5$!$EI&9!%J?+!s=$!#5kE9gQ9g!#5k%9g!#9>59h!t_$!t-%h!t-,hQ9h!#{|,Q:1!v+1nO2S:!tB$9n!#9>$:4O2S:5Q8x!v+,!sH+!#\S&!sB&S:6!v+$5Q9o!sN1IO2S:7O2Q9oQ42Q:3Q:4!s+$7Q43!s/$3!t|&:3!t|+!s=$!v+GnQ9!$L{&9n!#8q59o!t_$!v+%o!v+,oQ9o!#R:,Q:6!#8q+ZO2S:8!#8q-:8!#8q'HQ1>f6!}E$!#8c+7!$Im%]!|C&O3O1f5Q!$|d$9!sS%9yQ!|p+!sS$a!|p':9!|p2a!|p&S::Q:9f;!|s$J!|sxU!|s>7zf4O2Q!#j|&7]Q8_!|s4!#hL5!#d7$!#`0$8|Q8}!|,$uQ1>f7!vW28!%#h%f!$L'$Af9O2S:;Q1>f:!sQ%!xj%!$8[O!#:@,5uO8S:<!#|LM9zQ!$zG6S:=!$zJ-b!wh&f<f1fK!$zD&!w`f!#a;;GQ7Zf5O2S:>Q!#`T&7]Q92O2S:?!#`T41a!|E'!#`T&96Q1aO3Q1>!#`&%:!#Lq%Q45!sI'8!sI$!~1'AQ:@!s@':!s@-g02kj!#`3C!%Z?%!tU&:A!vg$B!s+$@!#`3&!#\A$!#XS$9WQ9XQ1BQ5cQ9v!|H%1]O2f7!y2&:O2Q1>f;!y/,!#QHS!y1-!&=KFv!#XWI!yO&!$w8$]!#XN0f0f=!#Xb$!}sp1a!#Xd-!$0c-!$3&%Lf6O2Q!#XF&7]Q9YO2S:BO!$0L09!$OK+!$0>%]O2Q!sM+!%@8&!#X]G]O2S:CO3S:D!sB&:CQ4wO3S:E!#Xnf:D!%?eM:E!%?eG!#j'%!uk$?O3eQ:>fIf5Q3tQ9@Q!#f9-9B!#e~3A!#e~+9E!#edH9!$`<4!#eY$9G!#e?':F!#e?%9MQ!#co-9O!#c\3N!#c\+9R!#cBH!#c7%!$^E-!#c7$9T!#bu':G!}H7BQ!#7A$9!&ZZ&!%8C$!}<_!&LF&!#Z]@9zQ!&Ko3;!&F$-!|SIQ!vw%!uS8!%:a,!#9c8!#9<$!%5FC:=f0Q::!tm$J!%4,T!#`\<Q8Z!s3/T!$4C3!#\3$7]Q8SO2!#[J5!sS$!$a/$NQ!$[/$!%Z8&:Hg02lJS:IQ7bO1!#]@':HQ!$@19SO2S:J!t'$!$[=<:!&#=%!$80%H!$8C4dO!$[=Y!$^A87cQ!&#_+S:K!th'S:LQ3!%WA&SO!#vF%Q3MQ3N!$Zb%OQ3PQ1]!&$b%!&$_4:MO!$B-%:K!$9l':NO!$^b/!$X1-3QO2S:!$d~%S:!$:I+:Q!#6Z'!%yA/A!}b'!u&'R!t%+!u^%!$\g$58Q:MO2S:S!w1/7d!up-!$\I,!t;:!vJ&Q!vy'S:T!tn,U!tF2Q:RQ:S!$Y+%!sw41A!tu;1A!vQ$:Q!s]13tQ5FQ!%MA'5JQ!%Mo-!#MT$VO2!%M?2:VQ!%M?'5K!#I>%!s5$!#JFE!%MC$!%M8$!#MD/!%L=$5N!sv'JQ5J!#J6&8O4!%L>%5VQ!%JZ'5ZQ!%K0/IO2S:WO2!%JX2:!%JX,5[!t-'QQ5Q!t~GP!s%$\!#L>3!%IV$5^!sv'ZQ5Z!t~':O4!%:t0!$FLgQ1t!$F-%!&c'%!$Ek,!#ZN+!$EUX1A!$?y%!y@$f1!s&$!$E5;8?!zp-!$AY'!~3%WO2!#l+=!|p-000!|p'g02mh!s?5Q13Q9cQ49!s;%!|a%O4O6Q:NQ4\Q:KQ!|<'Q13Q8R!#HC%3MQ3N!#H#$X!#HM53M!$%{%:Y!#HV%4!#HV&Z!#Sf&4!sI%!sX,!sG&[!#He/\Q:Z!sI,!$%{$:]!#Hn0o@!#HnR\!#Hn0Q3Nf2!$M<4p!#yye6>!#yOU!vy%!#NW3!#yO%6!#q8$6!$uy@!s-$!#Gi/:X!#Gi;Of3fWO2S:!$09%f0!#8s$f3!&:V&:_!&rg5S:`Q36Q:^Q:!#S3-!#WI$!$Fq&VO2S:a!sv&2!sv+b!#9Y$M!#`m%S:c!#={+!sn$!#r0-:L!zK&1!#922!{#&!zT%:X!$1G5:Y!$1>%>!$1>%:d!zA'>!$1>/:[!$15-:eQ:d!s@']!$1+0o`!$1+Q:e!x/$!$1+'!z/:Q!#k^$9t!xU%3NO2f4Q9uQ9v!zGY!#OiP6=!#OiU3N!#Oi3:!#Oiu2=!z~/!#V/-:`Q1AO!$$r6:^!$F0IzO3S:fQ4z!#Nwgf!%mcNz!#NwJ:aQ!'8`$AO3eQ!|<@!#C>$!#Fn'gQ:IQ:K!#Fi-gQ:UO!#Bq1NQ7rQ:O!#A\+h!#9m+!${`/7k!#B7,h!#:E5!$Q[,4YQ7sQ!#D?'4!#CK/1NQ7q!%#;/S:i!#By+j!~R$iQ!tW'Q!#9w$!$KZ/V!s/'W!xb'b!xb,!%moC!%mW$=!%mx&!&ER%2S:!%_e$:l!%mz3wQ!sB'm!yBhl!#U;Nm!yBK8SQ1NQ9`!#6s%1!#6s'nO2O2!sB$a!sN&!s9%!#MX$!#>?+!%Zw+:j!wm$tQ:Q!#KQ,!yI+36Q3b!%'~$VO2S:oO2S:p!zn$o!%+-+:qO2S:!$zS$AS:s!zZ$u!yo4!ss%!t&&V!$q:%:t!s]%!sZ'!#N2/t!t2-u!u2%!sN,S:v!zF'S:w!#M[+!se%:p!t]'x!t]+!s@&q!s@'y!tC-!sh+!tt/:o!sQ'z!tF/{!uO+!#JA%!sS%u!u@4!tp,!#;{%1NQ:{!tV1!uH0|!uu+!u6&!sD+Q9bQ3bQ!tW+!&-3+!w?&!sP,4YQ:xQ!uT+!&-]/:oQ!%0|+S:}!s['S:~!}E$}Q!x,'!t}$!$/A+!&U@%!}T/1Vf2fXO2!s5&3Sf2O1!}U/!}SE!$VK%bO2S;0!%x-&;1Q!&#e-;0!&#Z$5>O3S;2!}Ng;1!}NN;2!}NK1Vf1!{;$;!zG%bQ3Sf1!$2h$!{g,;!{J$6Q;3!sE-!}X>~Q:|O!$lS=!s%R!$'J2i!s+$!%n]'s!~e$!sB9r!sB/!s9%qO2!s71p!s73o!s73n!s73m!s7+9w!s@'hQ!%p2$!s$1!$,5F!s+/!$,1$:O2f8!s2&BO2O4f4!sF0>O2fB!$,Q/2!sl6<!sL1f6!sD0@!sj3O4f1!t`<;O2f9!sr-5!sD0?!t^4!sj7=!t^27!sD0A!t^5!$/mb!&@x'8!&V?$;4O1O2S;5!$r1+!$rj-3bO2!s['FO2O3S;6!s6'DO2S;7!$rO+!$/'^!$-}%:O2S;8!$sd,!t8%8Q!tu'9!sP'^O2S;:!tKi4TQ2NQ;:!u?m1?Q1E!u$%;!$v&3!v}$8F!sQ,39O1!}K$8IO3S;<Q;9!vtjK!s+E;<Q;8O3Q;5O!xc'5}O2S;=!s6+3ZO2S;>!s6,_O2S;?!s6,cO2S;@O3Q1u!yZ77O2Q5r!sU,;!y_%A!uYy!t3&UO2!tT1VO2!yl03YO2Q8H!#4B$S;B!wV'!zB$CO!x9+YO2S;D!uS%;=!u&n!&K>&38O2S;E!$|D%!tC%zO2S;F!zOn!#G]';G!wl,;6Q;@!z%i;F!s}-;Q;?!s}i!&#</Z!$:{4!{ed!s+%4UQ;GO3Q;7O3Q!wQ$;BO3Q!xu$!xj$!{d%uQ!zs+!$;W$!s$1!%<;KSi2T4__x4!s4$Ti2U4__x5!s4$Ui2V4__x!s\%Vi2W4__x!#TR$Wi2X4__x8!s4$Xi2Y4__x!#Wl$Yi2Z5__x1!#?c$Zi2[!s5$!%s`$[i2\!s5$!#Dc$\i2]!s5$!#FW$]i2^!s5$!t_%^i2_!s5$!t`%_i2`!s5$!ta%`i2a!s5$!tb%ai2b!s5$!tc%!#ff'!s%S=Q13f?!#B?'f<O2f!#pg%!sA+fAfB!s9-3fC!s2+>Q!%+n-@!#rX%!'<o$Q1!%T;<7]fA!sS'B!sW%!%Qk@<O!%Qk+!&%Y8f:!$K`+O2O2f;O2!s]$!&$s$!#K8&6f:O2f@!tm$f9!uo,C!tA&!t/$fBQ1NfC!tW$!t@&]fB!tJ2!s%1f:!t?'f=O2!'`U$!tn1?!tn1!tT$2!u}$!&r%0B!ua+!#\&'!s+Y!$B}6T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!s+$!#g4$]!s+$^!s+$_!s+$`!s+$a!s+$b!#kc/K!#kc6!%0e'!#I`$!%2<$;HQ!%Wd4!sp01NQ8N!%Xi7Q8P!sP&;H!sg;!$-|$0O2S;IQ3]!s3&!sp&!&t;+!sV+;I!&JO%!$v&%!sa%J!sW48>fYQ3Xf[!$VA$!s0%JO2Q3Wf[O!&K<&!%>$%!#yM%!t2+HQ!&yW8!u,0!%5=$!&ta0!$m]%f!&\d2!vR3!&{x4!sE0!uF+!sE+f4f5f6f7f8f;f<f=f>fDOLpB!#j\8i2c6Ecert!s6%ci2d5Ecomb!s5$di2e3Ex!s3%ei2f6EcostC!s6$fi2g5Hcer!&Nn$gi2h5Hsmax!s5$hi2i5Hd!s5'ii2j4Hc!'aB%ji2k5HLlen!s5$ki2l2H!tP%li2m6Hmain!u&%mO5i2n3HdD!u]$ni2o3Hd!&6[$o!#e>&11!#e>4012;i2p6H256m!%\x$p!#en'!sV4i2q1a!t?$qi2r4HfDc!s4$ri2s4HfL!s4%si2t6HfL25!#bo$ti2u5Hc!s5'ui2v3HF!u?%vi2w3HF!u<%wi2x4Hnn!u;%xi2y4Hnn!u<%yi2z4HblZ!s4$zi2{3HFI!s3${i2|3Hbl!s3$|i2}3Hs!s3%}i2~3Ho!s3%~i305Hs!vm$0130i314Hext!s4$1i324H!sB'2i334Hen!v/$33i344!s^+4i354toks!s4$5i362t!s2%6o").
Qed.
