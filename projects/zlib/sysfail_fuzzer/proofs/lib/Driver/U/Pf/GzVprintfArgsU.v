(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt GzCallP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzVprintfSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require ArgsOkD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

 
Lemma ga_range_apart : forall (P : Z -> Prop) (a n l h : Z),
  0 < n -> l < h -> (forall x, a <= x < a + n -> ~ P x) -> (forall x, l <= x < h -> P x) -> a + n <= l \/ h <= a.
Proof.
  intros P a n l h Hn Hlh HA HB.
  destruct (Z_le_dec (a + n) l) as [H1|H1]; [left; exact H1|].
  destruct (Z_le_dec h a) as [H2|H2]; [right; exact H2|].
  exfalso. apply (HA (Z.max a l)); [lia|]. apply HB. lia.
Qed.

Lemma ga_disjoint_of_apart : forall (P : Z -> Prop) (W : list Frame.ivl) (a n : Z),
  0 < n -> (forall x, a <= x < a + n -> ~ P x) ->
  Forall (fun iv : Frame.ivl => fst iv < snd iv /\ forall x, fst iv <= x < snd iv -> P x) W ->
  Frame.disjoint_from W a n.
Proof.
  intros P W a n Hn HA HW. induction HW as [|[l h] W' [Hlh HP] _ IH]; cbn in *; [exact I|].
  split; [|exact IH]. eapply ga_range_apart; [exact Hn | exact Hlh | exact HA | exact HP].
Qed.

Lemma ga_len : forall (s : list Z) (slack : list byte),
  Z.of_nat (length (F_fmt_fp_lib.zb s ++ Z_to_bv 8 0 :: slack)) = Prelim.zlength s + 1 + Prelim.zlength slack.
Proof.
  intros s slack. unfold F_fmt_fp_lib.zb, Prelim.zlength.
  rewrite length_app, length_map. cbn [length]. lia.
Qed.

Section GzVprintfArgsU.
  Context {rc : runConstT}.
  Variable sched_fp : Z -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  #[local] Notation ARG := (GzVprintfSU.arg_vpU sched_fp rclientS).
  #[local] Notation ARGS := (GzVprintfSU.args_vpU sched_fp rclientS).
  #[local] Notation fpW L p g W :=
    (Forall (fun iv : Frame.ivl => fst iv < snd iv /\ forall x, fst iv <= x < snd iv -> gzfp L p g x) W).

  Lemma ga_arg_okd : forall (m m' : mem) (L : N -> option block) (p : Z) (g : gzst) (LBs : list block)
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
    - eapply Frame.bytes_at_transport; [exact BY | exact HM |]. rewrite ga_len.
      eapply (ga_disjoint_of_apart (gzfp L p g)); [lia | intros x Hx; apply NFP; lia | exact HW].
    - destruct STK as [S1|S1]; [left; lia | right; lia].
    - lia.
    - pose proof (ga_range_apart (gzfp L p g) (bv_unsigned slot) (Prelim.zlength s + 1 + Prelim.zlength slack) D (D + n))
        as RA.
      destruct RA as [R1|R1]; [lia | lia | intros x Hx; apply NFP; lia | exact HD | left; lia | right; lia].
  Qed.

   
  Lemma ga_args_okd : forall (m m' : mem) (L : N -> option block) (p : Z) (g : gzst) (LBs : list block)
      (sp tp : word) (W : list Frame.ivl) (D n lo q : Z) (slots : list word) (args : list Printf_model.parg),
    ARGS m L p g LBs sp tp slots args -> Frame.munch W m m' -> fpW L p g W -> 1 <= n ->
    (forall x, D <= x < D + n -> gzfp L p g x) -> ATOP <= lo -> q <= bv_unsigned sp -> ATOP < bv_unsigned sp ->
    (forall x, GzCallP.gz_in_blks LBs x -> x < ATOP) ->
    ArgsOkD.args_okd D n m' lo q slots args.
  Proof.
    intros m m' L p g LBs sp tp W D n lo q slots args. revert slots.
    induction args as [|a args IH]; intros slots HA HM HW HN HD HAT HQ HSP HBK; [destruct slots; exact I|].
    destruct slots as [|w slots]; [destruct HA|]. destruct HA as [HA1 HA2].
    split; [exact (ga_arg_okd m m' L p g LBs sp tp W D n lo q w a HA1 HM HW HN HD HAT HQ)|].
    exact (IH slots HA2 HM HW HN HD HAT HQ HSP HBK).
  Qed.

  Lemma ga_arg_munch : forall (m m' : mem) (L : N -> option block) (p : Z) (g : gzst) (LBs : list block)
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
    eapply Frame.bytes_at_transport; [exact BY | exact HM |]. rewrite ga_len. cbn [Frame.disjoint_from]. split.
    - destruct STK as [S1|S1]; [left; lia | right; lia].
    - eapply (ga_disjoint_of_apart (gzfp L p g)); [lia | intros x Hx; apply NFP; lia | exact HW].
  Qed.

   
  Lemma ga_args_munch : forall (m m' : mem) (L : N -> option block) (p : Z) (g : gzst) (LBs : list block)
      (sp tp : word) (W : list Frame.ivl) (lo sp' : Z) (slots : list word) (args : list Printf_model.parg),
    ARGS m L p g LBs sp tp slots args -> Frame.munch ((lo, sp') :: W) m m' -> fpW L p g W ->
    ATOP <= lo -> sp' <= bv_unsigned sp -> ATOP < bv_unsigned sp ->
    (forall x, GzCallP.gz_in_blks LBs x -> x < ATOP) ->
    ARGS m' L p g LBs sp tp slots args.
  Proof.
    intros m m' L p g LBs sp tp W lo sp' slots args. revert slots.
    induction args as [|a args IH]; intros slots HA HM HW HAT HS HSP HBK; [destruct slots; exact I|].
    destruct slots as [|w slots]; [destruct HA|]. destruct HA as [HA1 HA2].
    split; [exact (ga_arg_munch m m' L p g LBs sp tp W lo sp' w a HA1 HM HW HAT HS)|].
    exact (IH slots HA2 HM HW HAT HS HSP HBK).
  Qed.
End GzVprintfArgsU.
