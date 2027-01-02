(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*          (          , v6; the B twin of JK2's RtCostTabAX         ,           RULED       ): fscost_tab and
   fs_sites at 25 * CT_RI (the v6 front makes 12 calls before run_init: FSITE (2 * fuel + 20) -> (2 * fuel + 25)). *)
(** * ZL2W.RtCostTabBX — the harness's credit table at the B AX instance (RT-both), the B twin of                 
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
      r3 (g-residue,                  ;           s2).  NEW.
    B: the text of RtCostTabAX r3 (71502025) with its two image reads taken from W5B's twins:
    W5B/A/RT_iface.mcost (malloc's cost, the same body as W5A's) and W5B/A/D_libiface.FUZZ_COST (2^37, as at A).
    The A header follows, unchanged.
    A: the harness's credit table at AX in the fix world (g-residue,           ; F4 U9).
    Under the RT_state fix (           a fake frame costs nothing) a harness run is charged only by its mallocs, so
    every cost below is free of fuel:
    - [CT_CALL] = 2^31 (r5) bounds the AX cost of every callee site that is not one of the data-sized mallocs and not
      run_init (deflate_step's potential bound rpmax and its need reserve nmd are each one window, 2^27);
    - [CT_MB m] bounds the AX cost of one malloc of at most [m] bytes ([mcost_le_MB]: mcost has a 2^27 floor below
      64512 bytes and is 64 * (2n + 1196032) above);
    - the four mode costs and the run's: pcost (the plan part's one fake-stack malloc site), mscost (U6's MSITE: six
      sites), fscost (U7's FSITE with the path's own budget: the path, the deflate step's two, 20 per-call sites, the
      read sites at 0), wcost (U8's WSITE behind the input cap: the two data-sized mallocs, uncompress2 at
      [CT_BIG] = 2^33 (live's ZHC_U2_COSTn grows with its sizes, about 5.2e9 at most) and 5 sites; 0 above the
      cap, where moneshot allocates nothing), hcost (RtM3AJK's HCOST, with equality);
    r2 (g-residue                  , unit-d's u7-r2): uncompress2's site budget is CT_BIG.
    r3 (g-residue                  , the sites census): run_init's AX cost reads the PLAN's settings
      (RtRunInitKA.cost_riAX: deflateInit2_'s ZA_DINITAR_COST (arm_wbits wb) ml, unbounded over arbitrary plans), and
      U6's MSITE / U7's FSITE quantify over every plan.  So run_init's budget is the instance's [ri_b pl] (MSITE's wI,
      FSITE's wC at least it), and HC needs only [HRIB]: ri_b <= CT_CALL at every DECODED plan (settings_decode
      bounds s_mem to 1..9 and the window to 8..15, so deflateInit2_ is at most 5 * 2^27 + 16 there).
    r5 (g-residue                  ,           s6 road (a)): CT_CALL is 2^31, not 2^30, so the inflate entry bound
      icost := the max of mcost over every window the live rep allows (RtIRepAX.isrA_facts: is_wbits = 0 or
      8..23; that max is mcost (2^23) = 1,150,287,872, since mcost is not monotone: it drops at 64,513 bytes) fits
      under it.  Only HC_tab bounds CT_CALL from above: its file branch, 23 * CT_CALL + CT_MB (2^29 + 1) <= 2^37,
      holds up to 2,978,639,688 (slack at 2^31: 19,116,588,928); every other CT_CALL row is a lower bound.
    - [HC_tab]: hcost <= FUZZ_COST below FUZZJ's 2^29 cap (r5: the largest run is about 1.18e11 against 2^37 = 1.37e11);
      [HN_tab]: hneed = 54.
    The site lemmas ([ms_sites], [fs_sites], [ws_sites], [pc_site]) give each walk's site premise its sum at these
    budgets; the AX assembly bounds each site's callee cost by its budget from that callee's bridge.
    Section hypotheses: [PDS] (plan_decode returns a suffix of its input), RtM3AJK's own; [ri_b] / [HRIB] (HC only). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.A.D_libiface.
Import ListNotations.
Local Open Scope Z_scope.

Section CostTab.

(** plan_decode returns a suffix of its input (RtM3AJK's [PDS]) *)
Hypothesis PDS : forall c, exists pre, c = pre ++ snd (plan_decode c).
(** r3: run_init's budget at a plan (the instance's), within one per-call budget at every decoded plan *)
Variable ri_b : rt_plan -> Z.
Hypothesis HRIB : forall d, ri_b (fst (plan_decode d)) <= 2 ^ 30.

(** ** 1. The budgets *)
Definition CT_CALL : Z := 2 ^ 31.
Definition CT_MB (m : Z) : Z := 2 ^ 27 + 64 * (2 * m + 1200832).
(** r2: uncompress2's site (its live cost ZHC_U2_COSTn dlen slen = 1 + (BLK + 16) + 2 * (BLK + 2 slen + dlen + 64)
    + END grows with the sizes) *)
Definition CT_BIG : Z := 2 ^ 33.
(** r3: run_init's site at a plan *)
Definition CT_RI (pl : rt_plan) : Z := Z.max CT_CALL (ri_b pl).

Lemma mcost_le_MB : forall n m, 0 <= m -> n <= m ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.mcost n <= CT_MB m.
Proof.
  intros n m M0 NM. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.RT_iface.mcost,
    CT_MB.
  destruct (n <=? 64512); lia.
Qed.

Lemma CT_RI_ge : forall pl, CT_CALL <= CT_RI pl /\ ri_b pl <= CT_RI pl.
Proof. intros pl. unfold CT_RI. lia. Qed.

(** ** 2. The mode costs and the run's *)
Definition pcost_tab : Z := CT_CALL.
Definition mscost_tab (pl : rt_plan) (fuel : nat) (data : list Z) : Z := CT_RI pl + 5 * CT_CALL.
Definition fscost_tab (pl : rt_plan) (fuel : nat) (data : list Z) : Z :=
  CT_MB (rlen data + 1) + 2 * CT_CALL + 25 * CT_RI pl.
Definition wcost_tab (pl : rt_plan) (data : list Z) : Z :=
  if rlen data <=? RT_INPUT_CAP then CT_MB (RT_INPUT_CAP + 2 ^ 17) + CT_MB RT_INPUT_CAP + CT_BIG + 5 * CT_CALL
  else 0.
Definition hcost_tab (fuel : nat) (d : list Z) : Z :=
  let '(pl, r) := plan_decode d in
  pcost_tab + (if p_file pl then fscost_tab pl fuel r else wcost_tab pl r + mscost_tab pl fuel r).
Definition hneed_tab : Z := 54.

(** ** 3. RtM3AJK's cost premises *)
Lemma HCOST_tab : forall (fuel : nat) (d : list Z) (pl : rt_plan) (r : list Z), plan_decode d = (pl, r) ->
  pcost_tab + (if p_file pl then fscost_tab pl fuel r else wcost_tab pl r + mscost_tab pl fuel r) <= hcost_tab fuel d.
Proof. intros fuel d pl r E. unfold hcost_tab. rewrite E. lia. Qed.

Lemma HW0_tab : forall pl r, 0 <= wcost_tab pl r.
Proof.
  intros pl r. unfold wcost_tab, CT_MB, CT_CALL, CT_BIG, RT_INPUT_CAP. destruct (rlen r <=? 2 ^ 28); lia.
Qed.

Lemma HM0_tab : forall pl fuel r, 0 <= mscost_tab pl fuel r.
Proof. intros pl fuel r. pose proof (CT_RI_ge pl). unfold mscost_tab, CT_CALL in *. lia. Qed.

Lemma HF0_tab : forall pl fuel r, 0 <= fscost_tab pl fuel r.
Proof. intros pl fuel r. pose proof (CT_RI_ge pl). unfold fscost_tab, CT_MB, CT_CALL, rlen in *. lia. Qed.

(** ** 4. FUZZJ's two table facts (RtFuzzJAX's HC / HN) *)
Lemma rlen_snd_decode : forall d, rlen (snd (plan_decode d)) <= rlen d.
Proof.
  intros d. destruct (PDS d) as (pre & E). unfold rlen.
  assert (L : length d = (length pre + length (snd (plan_decode d)))%nat) by (rewrite E at 1; apply length_app).
  lia.
Qed.

Lemma HC_tab : forall (fuel : nat) (d : list Z), Z.of_nat (length d) <= 2 ^ 29 ->
  hcost_tab fuel d <= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.D_libiface.FUZZ_COST.
Proof using PDS ri_b HRIB.
  intros fuel d HD. pose proof (rlen_snd_decode d) as RL. pose proof (HRIB d) as RB. unfold hcost_tab.
  destruct (plan_decode d) as [pl r] eqn:E. cbn [snd fst] in RL, RB.
  assert (RI : CT_RI pl = CT_CALL) by (unfold CT_RI, CT_CALL in *; lia).
  assert (R0 : 0 <= rlen r) by (unfold rlen; lia).
  assert (RD : rlen r <= 2 ^ 29) by (unfold rlen in *; lia).
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5B.A.D_libiface.FUZZ_COST, pcost_tab.
  destruct (p_file pl).
  - unfold fscost_tab. rewrite RI. unfold CT_MB, CT_CALL. lia.
  - unfold wcost_tab, mscost_tab. rewrite RI. unfold CT_MB, CT_CALL, CT_BIG, RT_INPUT_CAP.
    destruct (rlen r <=? 2 ^ 28); lia.
Qed.

Lemma HN_tab : hneed_tab <= 54.
Proof. unfold hneed_tab. lia. Qed.

(** ** 5. The walks' site sums at these budgets (the AX assembly bounds each site by its bridge) *)
(** U6 MSITE: wI + (rpmax + (rpb + rps) * rlen data + rps + nmd) + wSD + wE + wRel at rpb = rps = 0, six budgets,
    wI = CT_RI pl *)
Lemma ms_sites : forall pl fuel data,
  CT_RI pl + (CT_CALL + (0 + 0) * rlen data + 0 + CT_CALL) + CT_CALL + CT_CALL + CT_CALL <= mscost_tab pl fuel data.
Proof. intros. unfold mscost_tab. lia. Qed.

(** U7 FSITE (with the path's own budget wP, g-residue       ): wP + rpmax + nmd + 2 * fuel * wL + 25 * wC (v6) at
    wL = 0 (the read's frame is free), wC = CT_RI pl *)
Lemma fs_sites : forall pl fuel data,
  CT_MB (rlen data + 1) + CT_CALL + CT_CALL + 2 * Z.of_nat fuel * 0 + 25 * CT_RI pl <= fscost_tab pl fuel data.
Proof. intros. unfold fscost_tab. lia. Qed.

(** U8 WSITE (behind the input cap, g-residue       ; unit-d's U8 r1): wB + wM1 + wC + wM2 + wU + wMC + wF1 + wF2,
    the two data-sized mallocs at CT_MB (zc_bound below RT_INPUT_CAP + 2^17; the data below RT_INPUT_CAP),
    uncompress2 (wU) at CT_BIG *)
Lemma ws_sites : forall pl data, rlen data <= RT_INPUT_CAP ->
  CT_CALL + CT_MB (RT_INPUT_CAP + 2 ^ 17) + CT_CALL + CT_MB RT_INPUT_CAP + CT_BIG + CT_CALL + CT_CALL + CT_CALL
  <= wcost_tab pl data.
Proof.
  intros pl data H. unfold wcost_tab. apply Z.leb_le in H. rewrite H. lia.
Qed.

(** the plan part's site (UA_rt_plan_chainJK's PCOST) *)
Lemma pc_site : CT_CALL <= pcost_tab.
Proof. unfold pcost_tab. lia. Qed.

End CostTab.
