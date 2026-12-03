(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import SFModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import STree Malloc MallocCtrl Monad PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require SchedRepSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require MallocFacts_inv2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section CANSEC1. Context {rc : runConstT}.

Lemma gz_rheap_frame_U : forall (st : PState) (LB : list block) (m m' : word -> option byte),
  RHEAP st LB m -> Frame.wmono psegsUS m m' -> (forall x : word, bv_unsigned x < ATOP -> m' x = m x) ->
  RHEAP st LB m'.
Proof.
  intros st LB m m' H WM U.
  eapply (RMalloc_ifaceP.RHEAP_frame_proof st LB m m' [(ATOP, 2^64)]); [exact H| |exact WM|].
  - intros x Ox. apply U. cbn in Ox. pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R.
    change (2 ^ Z.of_N 64) with (2^64) in R. lia.
  - constructor; [left; cbn; lia| constructor].
Qed.

Lemma gz_rheap_below_U : forall (st : PState) (LB : list block) (m : word -> option byte) (k : block),
  RHEAP st LB m -> In k LB -> 0 <= blk_addr k /\ 0 <= blk_size k /\ blk_addr k + blk_size k <= ATOP.
Proof.
  intros st LB m k H I. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ H I) as (A0 & _ & N0 & R & _).
  split; [lia| split; [exact N0| exact R]].
Qed.

Lemma gz_rauxv_frame_U : forall (m m' : word -> option byte) (B : Z),
  rauxv_ok m B -> Frame.wmono psegsUS m m' ->
  (forall x : word, bv_unsigned x < ATOP \/ B <= bv_unsigned x -> m' x = m x) ->
  rauxv_ok m' B.
Proof.
  intros m m' B H WM U. pose proof H as (av & vs & r & rnd & _ & _ & _ & AB & _).
  eapply (rauxv_ok_frame m m' B [(ATOP, B)]); [exact H| |exact WM|].
  - intros x Ox. apply U. cbn [Frame.outside] in Ox. lia.
  - constructor; [| constructor]. cbn. split; [lia|]. right.
    pose proof (@ATOP_lo rc) as AL. unfold RAUXV_CELL. lia.
Qed.

 
Definition blk_wins (LB : list block) : list (Z * Z) := map (fun k => (blk_addr k, blk_addr k + blk_size k)) LB.

Lemma outside_blk_wins : forall LB x k, Frame.outside (blk_wins LB) x -> In k LB ->
  ~ (blk_addr k <= x < blk_addr k + blk_size k).
Proof.
  induction LB as [|k0 LB IH]; intros x k O I; [destruct I|].
  cbn [blk_wins map Frame.outside] in O. destruct O as [O0 O1].
  destruct I as [<-|I]; [exact O0| exact (IH x k O1 I)].
Qed.

Lemma blk_wins_ok : forall LB, Forall (rclient_write_ok LB) (blk_wins LB).
Proof.
  intros LB. apply List.Forall_forall. intros iv Hiv. unfold blk_wins in Hiv. apply in_map_iff in Hiv.
  destruct Hiv as (k & <- & Hk). right; right. exists k. cbn [fst snd]. split; [exact Hk| lia].
Qed.

Lemma gz_rheap_hstore_U : forall (st : PState) (LB : list block) (m m' : word -> option byte),
  RHEAP st LB m -> Frame.wmono psegsUS m m' ->
  (forall x : word, bv_unsigned x < ATOP ->
     ~ (exists k, In k LB /\ blk_addr k <= bv_unsigned x < blk_addr k + blk_size k) -> m' x = m x) ->
  RHEAP st LB m'.
Proof.
  intros st LB m m' H WM U.
  eapply (RMalloc_ifaceP.RHEAP_frame_proof st LB m m' ((ATOP, 2^64) :: blk_wins LB)); [exact H| |exact WM|].
  - intros x Ox. cbn [Frame.outside] in Ox. destruct Ox as [O0 O1].
    pose proof (bv_unsigned_in_range 64 x) as R. unfold bv_modulus in R. change (2 ^ Z.of_N 64) with (2^64) in R.
    apply U; [lia|]. intros (k & Hk & Hx). exact (outside_blk_wins LB _ k O1 Hk Hx).
  - constructor; [left; cbn; lia| apply blk_wins_ok].
Qed.

Lemma gz_rauxv_hstore_U : forall (st : PState) (LB : list block) (m m' : word -> option byte) (B : Z),
  rauxv_ok m B -> RHEAP st LB m -> Frame.wmono psegsUS m m' ->
  (forall x : word, (bv_unsigned x < ATOP /\ ~ (exists k, In k LB /\ blk_addr k <= bv_unsigned x < blk_addr k + blk_size k))
     \/ B <= bv_unsigned x -> m' x = m x) ->
  rauxv_ok m' B.
Proof.
  intros st LB m m' B H HR WM U. pose proof H as (av & vs & r & rnd & _ & _ & _ & AB & _).
  eapply (rauxv_ok_frame m m' B ((ATOP, B) :: blk_wins LB)); [exact H| |exact WM|].
  - intros x Ox. cbn [Frame.outside] in Ox. destruct Ox as [O0 O1]. apply U.
    destruct (Z_lt_ge_dec (bv_unsigned x) ATOP) as [L|L]; [left; split; [exact L|]| right; lia].
    intros (k & Hk & Hx). exact (outside_blk_wins LB _ k O1 Hk Hx).
  - constructor.
    + cbn. split; [lia|]. right. pose proof (@ATOP_lo rc) as AL. unfold RAUXV_CELL. lia.
    + apply List.Forall_forall. intros iv Hiv. unfold blk_wins in Hiv. apply in_map_iff in Hiv.
      destruct Hiv as (k & <- & Hk). cbn [fst snd].
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HR Hk) as (A0 & _ & N0 & RA & IMG).
      split; [lia|]. unfold RAUXV_CELL. lia.
Qed.

Lemma gz_heap_apart_xsys_U : forall (st : PState) (LB : list block) (m : word -> option byte) (a : Z),
  RHEAP st LB m -> (exists k, In k LB /\ blk_addr k <= a < blk_addr k + blk_size k) ->
  ~ ((TrampSysStmt.PLAN_TAB AddrUS.d_fabsent <= a < TrampSysStmt.SYS_END AddrUS.d_fabsent)
     \/ (bv_unsigned (Z_to_bv 64 RMallocRep.RATP) + (-164) <= a < bv_unsigned (Z_to_bv 64 RMallocRep.RATP) + (-164) + 4)
     \/ SchedRepSU.sched_fpSU a).
Proof.
  intros st LB m a H (k & Hk & Ha).
  pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ H Hk) as (A0 & _ & N0 & RA & IMG).
  unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, SchedRepSU.sched_fpSU, PAEF_BLOCK, PAEF_EXT, RMallocRep.RATP.
  rewrite unsigned_lit by lia. lia.
Qed.

 
Lemma gz_rheap_pos_U : forall (st : PState) (LB : list block) (m : word -> option byte) (k : block),
  RHEAP st LB m -> In k LB -> 0 < blk_addr k.
Proof.
  intros st LB m k H I. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ H I) as (A0 & _). exact A0.
Qed.

 
Lemma gz_rheap_disj_U : forall (st : PState) (LB : list block) (m : word -> option byte) (k1 k2 : block),
  RHEAP st LB m -> In k1 LB -> In k2 LB -> blk_id k1 <> blk_id k2 ->
  blk_addr k1 + blk_size k1 <= blk_addr k2 \/ blk_addr k2 + blk_size k2 <= blk_addr k1.
Proof.
  intros st LB m k1 k2. exact (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof st LB m k1 k2).
Qed.

 
Lemma round_up_pg_mod4096 : forall x, round_up_pg x mod 4096 = 0.
Proof.
  intros x. unfold round_up_pg, PGSZ. change (4096 - 1) with (Z.ones 12). rewrite Z.land_ones by lia.
  change (2 ^ 12) with 4096. Z.div_mod_to_equations. lia.
Qed.

Lemma rheap_tail_U : forall (st : PState) (LB : list block) (m : word -> option byte) (k : block),
  RHEAP st LB m -> In k LB ->
  exists E, blk_addr k + blk_size k <= E /\ E mod 8 = 0
    /\ wr_at psegsUS m (blk_addr k) (E - blk_addr k)
    /\ (forall a, blk_addr k <= a < E -> exists b, mrd psegsUS m (wa a) = Some b).
Proof.
  intros st LB m k (st0 & LB0 & HP & _ & MR & [_ AR]) I.
  pose proof (MallocFacts_inv2.areach_facts_proof _ _ AR) as MF.
  assert (IN0 : In k LB0) by (eapply Permutation_in; [apply Permutation_sym; exact HP| exact I]).
  destruct (RMalloc_ifaceP.rblock_inside st0 LB0 m k MF MR IN0) as (r & g & idx & Hr & Hk & SL & LOB & HIB & BZ & R4 & RC & RI1).
  pose proof MR as (WF & _ & _ & _ & _ & SH).
  destruct (SH _ _ Hr Hk) as ((W0 & W1 & WH) & _).
  pose proof WF as (_ & WR & _). destruct (WR _ _ Hr) as (BP & BM & L0 & END & _).
  pose proof (round_up_pg_mod4096 (r_len r)) as RM.
  pose proof (@ATOP_lo rc) as AL.
  exists (r_base r + round_up_pg (r_len r)).
  split; [lia|]. split; [Z.div_mod_to_equations; lia|]. split.
  - split; [lia|]. split; [lia|]. intros i Hi.
    replace (blk_addr k + i) with (r_base r + (blk_addr k - r_base r + i)) by lia. apply WH. lia.
  - intros a Ha.
    specialize (WH (a - r_base r) ltac:(lia)). replace (r_base r + (a - r_base r)) with a in WH by lia.
    assert (UA : bv_unsigned (wa a) = a) by (unfold wa; rewrite unsigned_lit; [reflexivity| lia]).
    rewrite (ref_wview_overlay m (wa a)) in WH by (rewrite UA; lia).
    rewrite (ref_mrd_overlay m (wa a)) by (rewrite UA; lia).
    destruct (m (wa a)) as [b|]; [exists b; reflexivity| congruence].
Qed.

Lemma bytes_of_present : forall (m : word -> option byte) (n : nat) (A : Z), 0 <= A -> A + Z.of_nat n <= 2^64 ->
  (forall a, A <= a < A + Z.of_nat n -> exists b, mrd psegsUS m (wa a) = Some b) ->
  exists bs, length bs = n /\ bytes_at psegsUS m A bs.
Proof.
  intros m n. induction n as [|n IH]; intros A H0 H1 HP.
  - exists []. split; [reflexivity|]. split; [lia|]. split; [cbn [length Z.of_nat]; lia|]. intros i Hi. cbn [length] in Hi. lia.
  - destruct (HP A ltac:(lia)) as [b Hb].
    destruct (IH (A + 1) ltac:(lia) ltac:(lia) ltac:(intros a Ha; apply HP; lia)) as (bs & L & (B0 & B1 & BH)).
    exists (b :: bs). split; [cbn [length]; lia|]. split; [lia|]. split; [cbn [length]; lia|].
    intros i Hi. destruct i as [|i].
    + cbn [nth_error]. rewrite Z.add_0_r. exact Hb.
    + cbn [nth_error]. rewrite <- (BH i ltac:(cbn [length] in Hi; lia)). f_equal. f_equal. lia.
Qed.

Lemma gz_rheap_slack_U : forall (st : PState) (LB : list block) (m : word -> option byte) (k : block) (s : Z) (str : list byte),
  RHEAP st LB m -> In k LB -> bytes_at psegsUS m s (str ++ [Z_to_bv 8 0]) ->
  blk_addr k <= s -> s + Z.of_nat (length str) + 1 <= blk_addr k + blk_size k ->
  GzLocaleP.STRSLACK_OK psegsUS m s str.
Proof.
  intros st LB m k s str H I BS Ls Hs.
  destruct (rheap_tail_U st LB m k H I) as (E & EB & E8 & (W0 & W1 & _) & PR).
  pose proof (Z.mod_pos_bound (- (s + Z.of_nat (length str) + 1)) 8 ltac:(lia)) as NB.
  set (A := s + Z.of_nat (length str) + 1) in *.
  set (n := (- A) mod 8) in *.
  assert (AE : A + n <= E) by (subst n; Z.div_mod_to_equations; lia).
  destruct (bytes_of_present m (Z.to_nat n) A ltac:(lia) ltac:(rewrite Z2Nat.id by lia; lia)
              ltac:(intros a Ha; rewrite Z2Nat.id in Ha by lia; apply PR; lia)) as (slack & L & BSl).
  exists slack. split.
  - replace (str ++ Z_to_bv 8 0 :: slack) with ((str ++ [Z_to_bv 8 0]) ++ slack) by (rewrite <- app_assoc; reflexivity).
    apply bytes_at_app. split; [exact BS|].
    rewrite length_app. cbn [length]. replace (s + Z.of_nat (length str + 1)) with A by (subst A; lia). exact BSl.
  - rewrite L. rewrite Z2Nat.id by lia. subst n A. lia.
Qed.

End CANSEC1.
