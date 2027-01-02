(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzVprintfS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require ArgsOkD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRheapLawsP.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

 
Lemma gpa_range_apart : forall (P : Z -> Prop) (a n l h : Z),
  0 < n -> l < h -> (forall x, a <= x < a + n -> ~ P x) -> (forall x, l <= x < h -> P x) -> a + n <= l \/ h <= a.
Proof.
  intros P a n l h Hn Hlh HA HB.
  destruct (Z_le_dec (a + n) l) as [H1|H1]; [left; exact H1|].
  destruct (Z_le_dec h a) as [H2|H2]; [right; exact H2|].
  exfalso. apply (HA (Z.max a l)); [lia|]. apply HB. lia.
Qed.

Lemma gpa_disjoint_of_apart : forall (P : Z -> Prop) (W : list Frame.ivl) (a n : Z),
  0 < n -> (forall x, a <= x < a + n -> ~ P x) ->
  Forall (fun iv : Frame.ivl => fst iv < snd iv /\ forall x, fst iv <= x < snd iv -> P x) W ->
  Frame.disjoint_from W a n.
Proof.
  intros P W a n Hn HA HW. induction HW as [|[l h] W' [Hlh HP] _ IH]; cbn in *; [exact I|].
  split; [|exact IH]. eapply gpa_range_apart; [exact Hn | exact Hlh | exact HA | exact HP].
Qed.

Lemma gpa_len : forall (s : list Z) (slack : list byte),
  Z.of_nat (length (F_fmt_fp_lib.zb s ++ Z_to_bv 8 0 :: slack)) = Prelim.zlength s + 1 + Prelim.zlength slack.
Proof.
  intros s slack. unfold F_fmt_fp_lib.zb, Prelim.zlength.
  rewrite length_app, length_map. cbn [length]. lia.
Qed.

Section GzVprintfArgsP.
  Context {rc : runConstT}.
  Variable SYS_B : Z.
  Variable sched_fp : Z -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  #[local] Abbreviation ARG := (GzVprintfS.arg_vp psegsS SYS_B sched_fp rclientS).
  #[local] Abbreviation ARGS := (GzVprintfS.args_vp psegsS SYS_B sched_fp rclientS).
  #[local] Abbreviation fpW L p g W :=
    (Forall (fun iv : Frame.ivl => fst iv < snd iv /\ forall x, fst iv <= x < snd iv -> gzfp L p g x) W).

  Lemma gpa_arg_okd : forall (m m' : mem) (L : N -> option block) (p : Z) (g : gzst) (LBs : list block)
      (sp tp : word) (W : list Frame.ivl) (D n lo q : Z) (slot : word) (a : Printf_model.parg),
    ARG m L p g LBs sp tp slot a -> Frame.munch W m m' -> fpW L p g W ->
    1 <= n -> (forall x, D <= x < D + n -> gzfp L p g x) -> ATOP <= lo -> q <= bv_unsigned sp ->
    ArgsOkD.arg_okd D n m' lo q slot a.
  Proof.
    intros m m' L p g LBs sp tp W D n lo q slot a HA HM HW HN HD HAT HQ.
    destruct a as [s|i|u|d0|i|u]; cbn in HA |- *; try exact HA.
    destruct HA as (slack & BY & HF & PAD & NZ & B47 & KEPT & STK & NFP).
    assert (L0 : 0 <= Prelim.zlength slack) by (unfold Prelim.zlength; lia).
    assert (L1 : 0 <= Prelim.zlength s) by (unfold Prelim.zlength; lia).
    exists slack. split; [|split; [exact HF|split; [exact PAD|split; [exact NZ|split; [|split]]]]].
    - eapply Frame.bytes_at_transport; [exact BY | exact HM |]. rewrite gpa_len.
      eapply (gpa_disjoint_of_apart (gzfp L p g)); [lia | intros x Hx; apply NFP; lia | exact HW].
    - destruct STK as [S1|S1]; [left; lia | right; lia].
    - lia.
    - pose proof (gpa_range_apart (gzfp L p g) (bv_unsigned slot) (Prelim.zlength s + 1 + Prelim.zlength slack) D (D + n))
        as RA.
      destruct RA as [R1|R1]; [lia | lia | intros x Hx; apply NFP; lia | exact HD | left; lia | right; lia].
  Qed.

   
  Lemma gpa_args_okd : forall (m m' : mem) (L : N -> option block) (p : Z) (g : gzst) (LBs : list block)
      (sp tp : word) (W : list Frame.ivl) (D n lo q : Z) (slots : list word) (args : list Printf_model.parg),
    ARGS m L p g LBs sp tp slots args -> Frame.munch W m m' -> fpW L p g W -> 1 <= n ->
    (forall x, D <= x < D + n -> gzfp L p g x) -> ATOP <= lo -> q <= bv_unsigned sp -> ATOP < bv_unsigned sp ->
    (forall x, GzCallP.gz_in_blks LBs x -> x < ATOP) ->
    ArgsOkD.args_okd D n m' lo q slots args.
  Proof.
    intros m m' L p g LBs sp tp W D n lo q slots args. revert slots.
    induction args as [|a args IH]; intros slots HA HM HW HN HD HAT HQ HSP HBK; [destruct slots; exact I|].
    destruct slots as [|w slots]; [destruct HA|]. destruct HA as [HA1 HA2].
    split; [exact (gpa_arg_okd m m' L p g LBs sp tp W D n lo q w a HA1 HM HW HN HD HAT HQ)|].
    exact (IH slots HA2 HM HW HN HD HAT HQ HSP HBK).
  Qed.

  Lemma gpa_arg_munch : forall (m m' : mem) (L : N -> option block) (p : Z) (g : gzst) (LBs : list block)
      (sp tp : word) (W : list Frame.ivl) (lo sp' : Z) (slot : word) (a : Printf_model.parg),
    ARG m L p g LBs sp tp slot a -> Frame.munch ((lo, sp') :: W) m m' -> fpW L p g W ->
    ATOP <= lo -> sp' <= bv_unsigned sp ->
    ARG m' L p g LBs sp tp slot a.
  Proof.
    intros m m' L p g LBs sp tp W lo sp' slot a HA HM HW HAT HS.
    destruct a as [s|i|u|d0|i|u]; cbn in HA |- *; try exact HA.
    destruct HA as (slack & BY & HF & PAD & NZ & B47 & KEPT & STK & NFP).
    assert (L0 : 0 <= Prelim.zlength slack) by (unfold Prelim.zlength; lia).
    assert (L1 : 0 <= Prelim.zlength s) by (unfold Prelim.zlength; lia).
    exists slack. split; [|exact (conj HF (conj PAD (conj NZ (conj B47 (conj KEPT (conj STK NFP))))))].
    eapply Frame.bytes_at_transport; [exact BY | exact HM |]. rewrite gpa_len. cbn [Frame.disjoint_from]. split.
    - destruct STK as [S1|S1]; [left; lia | right; lia].
    - eapply (gpa_disjoint_of_apart (gzfp L p g)); [lia | intros x Hx; apply NFP; lia | exact HW].
  Qed.

   
  Lemma gpa_args_munch : forall (m m' : mem) (L : N -> option block) (p : Z) (g : gzst) (LBs : list block)
      (sp tp : word) (W : list Frame.ivl) (lo sp' : Z) (slots : list word) (args : list Printf_model.parg),
    ARGS m L p g LBs sp tp slots args -> Frame.munch ((lo, sp') :: W) m m' -> fpW L p g W ->
    ATOP <= lo -> sp' <= bv_unsigned sp -> ATOP < bv_unsigned sp ->
    (forall x, GzCallP.gz_in_blks LBs x -> x < ATOP) ->
    ARGS m' L p g LBs sp tp slots args.
  Proof.
    intros m m' L p g LBs sp tp W lo sp' slots args. revert slots.
    induction args as [|a args IH]; intros slots HA HM HW HAT HS HSP HBK; [destruct slots; exact I|].
    destruct slots as [|w slots]; [destruct HA|]. destruct HA as [HA1 HA2].
    split; [exact (gpa_arg_munch m m' L p g LBs sp tp W lo sp' w a HA1 HM HW HAT HS)|].
    exact (IH slots HA2 HM HW HAT HS HSP HBK).
  Qed.

  

  Lemma gpa_arg_step : forall (m1 m2 : mem) (L1 L2 : N -> option block) (p : Z) (g1 g2 : gzst) (LBs : list block)
      (sp' tp' : word) (w : word) (a : Printf_model.parg),
    (forall z, 0 <= z < 2^64 -> rclientS LBs (bv_unsigned sp') z -> ~ gz_xsys SYS_B sched_fp tp' z -> ~ gzfp L1 p g1 z ->
       m2 (Mem.wa z) = m1 (Mem.wa z) /\ ~ gzfp L2 p g2 z) ->
    (forall y x, 0 <= y -> rclientS LBs (bv_unsigned sp') y -> ~ gz_xsys SYS_B sched_fp tp' y -> ~ gzfp L1 p g1 y ->
       ~ gzfp L1 p g1 x -> (y < ATOP \/ bv_unsigned sp' <= y) -> y < x < y - y mod 8 + 8 -> x < 2^47 ->
       (exists b, mrd psegsS m1 (Mem.wa x) = Some b) ->
       (exists b, mrd psegsS m2 (Mem.wa x) = Some b) /\ ~ gzfp L2 p g2 x) ->
    ARG m1 L1 p g1 LBs sp' tp' w a -> ARG m2 L2 p g2 LBs sp' tp' w a.
  Proof.
    intros m1 m2 L1 L2 p g1 g2 LBs sp' tp' w a KEEP SLK HA.
    destruct a as [s|i|u|d0|i|u]; cbn in HA |- *; try exact HA.
    destruct HA as (slack & BY & HF & PAD & NZ & B47 & KEPT & STK & NFP).
    assert (L0 : 0 <= Prelim.zlength slack) by (unfold Prelim.zlength; lia).
    assert (L1' : 0 <= Prelim.zlength s) by (unfold Prelim.zlength; lia).
    assert (LS : Z.of_nat (length (F_fmt_fp_lib.zb s ++ [Z_to_bv 8 0])) = Prelim.zlength s + 1).
    { unfold F_fmt_fp_lib.zb, Prelim.zlength. rewrite length_app, length_map. cbn [length]. lia. }
    set (y := bv_unsigned w + Prelim.zlength s) in *.
    set (pd := (- (bv_unsigned w + Prelim.zlength s + 1)) mod 8) in *.
    assert (PD : 0 <= pd < 8) by (subst pd; apply Z.mod_pos_bound; lia).
    assert (YW : y + 1 + pd = y - y mod 8 + 8) by (subst y pd; Z.div_mod_to_equations; lia).
    replace (F_fmt_fp_lib.zb s ++ Z_to_bv 8 0 :: slack) with ((F_fmt_fp_lib.zb s ++ [Z_to_bv 8 0]) ++ slack) in BY
      by (rewrite <- app_assoc; reflexivity).
    apply bytes_at_app in BY. destruct BY as (BY1 & BY2). rewrite LS in BY2.
    pose proof BY1 as (B0 & B1 & _). rewrite LS in B1.
     
    assert (RD1 : forall x, y + 1 <= x < y + 1 + pd -> exists b, mrd psegsS m1 (Mem.wa x) = Some b).
    { intros x Hx. destruct BY2 as (_ & _ & H).
      assert (Hk : (Z.to_nat (x - (y + 1)) < length slack)%nat) by (unfold Prelim.zlength in PAD; subst pd; lia).
      specialize (H (Z.to_nat (x - (y + 1))) Hk).
      replace (bv_unsigned w + (Prelim.zlength s + 1) + Z.of_nat (Z.to_nat (x - (y + 1)))) with x in H by (subst y; lia).
      rewrite H. destruct (nth_error slack (Z.to_nat (x - (y + 1)))) as [b|] eqn:E; [exists b; reflexivity|].
      apply nth_error_None in E. lia. }
     
    assert (SL : forall x, y + 1 <= x < y + 1 + pd ->
                 (exists b, mrd psegsS m2 (Mem.wa x) = Some b) /\ ~ gzfp L2 p g2 x).
    { intros x Hx. destruct (KEPT y ltac:(subst y; lia)) as [CY XY].
      apply (SLK y x ltac:(subst y; lia) CY XY ltac:(apply NFP; subst y; lia) ltac:(apply NFP; subst y pd; lia));
        [destruct STK as [S1|S1]; [left; subst y; lia | right; subst y; lia] | lia | subst y pd; lia | exact (RD1 x Hx)]. }
    destruct (GzRheapLawsP.bytes_of_present m2 (Z.to_nat pd) (y + 1) ltac:(subst y; lia) ltac:(subst y pd; lia)
                ltac:(intros x Hx; rewrite Z2Nat.id in Hx by lia; exact (proj1 (SL x Hx)))) as (slack' & LEN & BS').
    assert (LZ : Prelim.zlength slack' = pd) by (unfold Prelim.zlength; rewrite LEN; lia).
    subst y pd.
    exists slack'. split; [|split; [exact HF|split; [|split; [exact NZ|split; [|split; [exact KEPT|split]]]]]].
    - replace (F_fmt_fp_lib.zb s ++ Z_to_bv 8 0 :: slack') with ((F_fmt_fp_lib.zb s ++ [Z_to_bv 8 0]) ++ slack')
        by (rewrite <- app_assoc; reflexivity).
      apply bytes_at_app. split.
      + destruct BY1 as (C0 & C1 & BH). split; [exact C0|]. split; [exact C1|].
        intros i Hi. rewrite <- (BH i Hi). rewrite LS in C1.
        assert (Hi' : Z.of_nat i < Prelim.zlength s + 1) by (rewrite <- LS; lia).
        destruct (KEPT (bv_unsigned w + Z.of_nat i) ltac:(lia)) as [CI XI].
        destruct (KEEP (bv_unsigned w + Z.of_nat i) ltac:(lia) CI XI ltac:(apply NFP; lia)) as [E _].
        unfold mrd. rewrite E. reflexivity.
      + rewrite LS. replace (bv_unsigned w + (Prelim.zlength s + 1)) with (bv_unsigned w + Prelim.zlength s + 1) by lia.
        exact BS'.
    - rewrite LZ. lia.
    - rewrite LZ. lia.
    - rewrite LZ. destruct STK as [S1|S1]; [left; lia | right; exact S1].
    - intros x Hx. rewrite LZ in Hx. destruct (Z_lt_le_dec x (bv_unsigned w + Prelim.zlength s + 1)) as [X1|X1].
      + destruct (KEPT x ltac:(lia)) as [CX XX].
        exact (proj2 (KEEP x ltac:(lia) CX XX ltac:(apply NFP; lia))).
      + exact (proj2 (SL x ltac:(lia))).
  Qed.

   
  Lemma gpa_args_step : forall (m1 m2 : mem) (L1 L2 : N -> option block) (p : Z) (g1 g2 : gzst) (LBs : list block)
      (sp' tp' : word) (slots : list word) (args : list Printf_model.parg),
    (forall z, 0 <= z < 2^64 -> rclientS LBs (bv_unsigned sp') z -> ~ gz_xsys SYS_B sched_fp tp' z -> ~ gzfp L1 p g1 z ->
       m2 (Mem.wa z) = m1 (Mem.wa z) /\ ~ gzfp L2 p g2 z) ->
    (forall y x, 0 <= y -> rclientS LBs (bv_unsigned sp') y -> ~ gz_xsys SYS_B sched_fp tp' y -> ~ gzfp L1 p g1 y ->
       ~ gzfp L1 p g1 x -> (y < ATOP \/ bv_unsigned sp' <= y) -> y < x < y - y mod 8 + 8 -> x < 2^47 ->
       (exists b, mrd psegsS m1 (Mem.wa x) = Some b) ->
       (exists b, mrd psegsS m2 (Mem.wa x) = Some b) /\ ~ gzfp L2 p g2 x) ->
    ARGS m1 L1 p g1 LBs sp' tp' slots args -> ARGS m2 L2 p g2 LBs sp' tp' slots args.
  Proof.
    intros m1 m2 L1 L2 p g1 g2 LBs sp' tp' slots args KEEP SLK. revert slots.
    induction args as [|a args IH]; intros slots HA; [destruct slots; exact I|].
    destruct slots as [|w slots]; [destruct HA|]. destruct HA as [HA1 HA2].
    split; [exact (gpa_arg_step m1 m2 L1 L2 p g1 g2 LBs sp' tp' w a KEEP SLK HA1)|].
    exact (IH slots HA2).
  Qed.
End GzVprintfArgsP.
