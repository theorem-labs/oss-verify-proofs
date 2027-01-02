(*                         (row A_S07_U0;    ,    ): D17b/DP/Tr2/Sp/P_tr_U0.v = the PURE part of the 11-15 text D17b/DP/Sp/P_tr_U0.v
   (      .v 99075208, never compiled in r2: its image walks tr_U0_entry .. tr_U0_tail are the 11-15 plain image's code), word
   for word: ucnt, uloop, uloop_n / uloop_oo / uloop_fe, ucnt_range, hdr_fe_gt, uloop_bounds, ubody_vmc, ubody_wf, uloopv,
   ubody_facts, utail_vmc, uloopv_facts. Over the r2 frame header copy D17b/DP/Tr2/Sp/P_frame_hdr (the one ASpKit and
   A_frame_hdrF use), so the r2 walks (plain P_S07_U0, ASan A_tr_U0) need no bridge. Same names (   ); the one r2 copy (   ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.   (* zbyte_at (image-free; 11-15: through the plain image modules) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DP.Tr2.Sp Require Import P_frame_hdr.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


(** one iteration: the count increment and the header's (op_off, pc, frame_end) *)
Definition ucnt (pl : Z) (payload : list byte) (pc : Z) : Z :=
  let '(raw, pc', fe) := frame_hdr_fun pl payload pc in
  if raw =? 255 then (if fe =? pc' then 1 else if Z.lor (zbyte_at payload pc') 8 =? 8 then 0 else 1) else 0.

(** the whole do-while from [pc] with count [n]: (n', op_off', pc'', fe') where pc'' = fe' is V.pc afterwards *)
Fixpoint uloop (fuel : nat) (pl : Z) (payload : list byte) (pc n : Z) : Z * Z * Z :=
  match fuel with
  | O => (n, pc, pc)
  | S f => let n' := n + ucnt pl payload pc in
           let fe := hdr_fe pl payload pc in
           if fe <? pl then uloop f pl payload fe n' else (n', pc, fe)
  end.
Definition uloop_n  fuel pl payload pc n : Z := let '(n', _, _) := uloop fuel pl payload pc n in n'.
Definition uloop_oo fuel pl payload pc n : Z := let '(_, oo, _) := uloop fuel pl payload pc n in oo.
Definition uloop_fe fuel pl payload pc n : Z := let '(_, _, fe) := uloop fuel pl payload pc n in fe.

Lemma ucnt_range : forall pl payload pc, 0 <= ucnt pl payload pc <= 1.
Proof.
  intros. unfold ucnt. destruct (frame_hdr_fun pl payload pc) as [[raw pc'] fe].
  destruct (raw =? 255); [| lia]. destruct (fe =? pc'); [lia|]. destruct (Z.lor (zbyte_at payload pc') 8 =? 8); lia.
Qed.

(** strict progress of a header read inside the program *)
Lemma hdr_fe_gt : forall pl payload pc, 0 <= pc < pl -> pc < hdr_fe pl payload pc.
Proof.
  intros pl payload pc H. unfold hdr_fe, frame_hdr_fun.
  unfold hbyte at 1. replace (pc <? pl) with true by (symmetry; apply Z.ltb_lt; lia).
  pose proof (hbyte_range pl payload (pc + 1) ltac:(lia)) as [R2 P2]. destruct (hbyte pl payload (pc + 1)) as [lenb pc2]. cbn [fst snd] in R2, P2.
  destruct (lenb =? 255).
  - pose proof (hbyte_range pl payload pc2 ltac:(lia)) as [R3 P3]. destruct (hbyte pl payload pc2) as [lo8 pc3]. cbn [fst snd] in R3, P3.
    pose proof (hbyte_range pl payload pc3 ltac:(lia)) as [R4 P4]. destruct (hbyte pl payload pc3) as [hi8 pc4]. cbn [fst snd] in R4, P4.
    destruct (Z.leb_spec (lo8 + 256 * hi8) (pl - pc4)); lia.
  - destruct (Z.leb_spec lenb (pl - pc2)); lia.
Qed.

Lemma uloop_bounds : forall fuel pl payload pc n, 0 <= pc < pl -> pl - pc <= Z.of_nat fuel -> 0 <= n ->
  n <= uloop_n fuel pl payload pc n <= n + Z.of_nat fuel /\ uloop_fe fuel pl payload pc n = pl
  /\ pc <= uloop_oo fuel pl payload pc n < pl.
Proof.
  induction fuel as [|f IH]; intros pl payload pc n PC FU N; [lia|].
  unfold uloop_n, uloop_oo, uloop_fe in *. cbn [uloop].
  pose proof (ucnt_range pl payload pc) as C. pose proof (hdr_fe_gt pl payload pc PC) as G.
  pose proof (frame_hdr_fun_bounds pl payload pc ltac:(lia)) as (_ & _ & FE).
  destruct (Z.ltb_spec (hdr_fe pl payload pc) pl) as [LT|GE].
  - specialize (IH pl payload (hdr_fe pl payload pc) (n + ucnt pl payload pc) ltac:(lia) ltac:(lia) ltac:(lia)).
    destruct (uloop f pl payload (hdr_fe pl payload pc) (n + ucnt pl payload pc)) as [[n' oo] fe]. lia.
  - lia.
Qed.

(** V after one iteration: the header decode, then pc := frame_end *)
Definition ubody_vmc (v : vmc) (payload : list byte) : vmc :=
  let v1 := hdr_post_vmc v payload in set_pc v1 (mv_frame_end v1).

Lemma ubody_wf : forall v payload, vmc_wf v -> mv_pc v <= mv_prog_len v -> vmc_wf (ubody_vmc v payload).
Proof.
  intros v payload WF LE. pose proof (hdr_post_wf v payload WF LE) as W1. unfold ubody_vmc.
  pose proof (wf_frame_end _ W1) as R. destruct W1; split; cbn in *; try assumption.
Qed.

(** ** the whole do-while: iterate [tr_U0_body] (fuel = any bound on prog_len - pc) *)
Fixpoint uloopv (fuel : nat) (v : vmc) (payload : list byte) (n : Z) : Z * vmc :=
  match fuel with
  | O => (n, v)
  | S f => let n' := n + ucnt (mv_prog_len v) payload (mv_pc v) in
           let v' := ubody_vmc v payload in
           if hdr_fe (mv_prog_len v) payload (mv_pc v) <? mv_prog_len v then uloopv f v' payload n' else (n', v')
  end.

Lemma ubody_facts : forall v payload, vmc_wf v -> 0 <= mv_pc v < mv_prog_len v ->
  mv_prog (ubody_vmc v payload) = mv_prog v /\ mv_prog_len (ubody_vmc v payload) = mv_prog_len v
  /\ mv_pc (ubody_vmc v payload) = hdr_fe (mv_prog_len v) payload (mv_pc v)
  /\ mv_frame_end (ubody_vmc v payload) = hdr_fe (mv_prog_len v) payload (mv_pc v)
  /\ mv_pc v < mv_pc (ubody_vmc v payload) <= mv_prog_len v.
Proof.
  intros v payload WF PC. unfold ubody_vmc, hdr_post_vmc. cbn.
  pose proof (hdr_fe_gt (mv_prog_len v) payload (mv_pc v) PC). pose proof (frame_hdr_fun_bounds (mv_prog_len v) payload (mv_pc v) ltac:(lia)).
  repeat split; try reflexivity; lia.
Qed.

(** ** tr_U0_tail:         — n = 0: straight to the teardown; n <> 0: counters, failed := 1, the FAIL line's dsl_vnote call *)
Definition utail_vmc (v : vmc) (n : Z) : vmc :=
  VMC (mv_prog v) (mv_prog_len v) (mv_pc v) (mv_op_off v) (mv_frame_end v) (mv_cfg v) (mv_cfg_len v) (mv_repeats v) (mv_terse v) (mv_step_max v)
      (mv_budget v) (mv_steps v) (mv_n_ok v) (mv_n_liberr v) (mv_n_skip v) (mv_saw_liberr v) (mv_last_rc v) (mv_n_chk v + n) (mv_n_fail v + n)
      1 (mv_alloc_base v) (mv_out_bytes v) (mv_out_written v) (mv_digest v) (mv_rng v) (mv_arena v) (mv_live v)
      (mv_h v) (mv_bits v) (mv_nbits v) (mv_scratch v).


(** what the composition needs about the walk's result *)
Lemma uloopv_facts : forall fuel v payload n, vmc_wf v -> 0 <= mv_pc v < mv_prog_len v -> 0 <= n ->
  mv_prog_len v - mv_pc v <= Z.of_nat fuel ->
  n <= fst (uloopv fuel v payload n) <= n + Z.of_nat fuel
  /\ vmc_wf (snd (uloopv fuel v payload n))
  /\ mv_prog (snd (uloopv fuel v payload n)) = mv_prog v /\ mv_prog_len (snd (uloopv fuel v payload n)) = mv_prog_len v
  /\ mv_pc (snd (uloopv fuel v payload n)) = mv_prog_len v
  /\ mv_h (snd (uloopv fuel v payload n)) = mv_h v /\ mv_n_chk (snd (uloopv fuel v payload n)) = mv_n_chk v
  /\ mv_n_fail (snd (uloopv fuel v payload n)) = mv_n_fail v /\ mv_step_max (snd (uloopv fuel v payload n)) = mv_step_max v
  /\ mv_arena (snd (uloopv fuel v payload n)) = mv_arena v /\ mv_budget (snd (uloopv fuel v payload n)) = mv_budget v.
Proof.
  induction fuel as [|f IH]; intros v payload n WF PC N FU; [cbn in FU; lia|].
  pose proof (ubody_facts v payload WF PC) as (E1 & E2 & E3 & E4 & E5).
  pose proof (ucnt_range (mv_prog_len v) payload (mv_pc v)) as C.
  pose proof (ubody_wf v payload WF ltac:(lia)) as WF'.
  assert (EH : mv_h (ubody_vmc v payload) = mv_h v /\ mv_n_chk (ubody_vmc v payload) = mv_n_chk v /\ mv_n_fail (ubody_vmc v payload) = mv_n_fail v
               /\ mv_step_max (ubody_vmc v payload) = mv_step_max v /\ mv_arena (ubody_vmc v payload) = mv_arena v /\ mv_budget (ubody_vmc v payload) = mv_budget v)
    by (unfold ubody_vmc, hdr_post_vmc; cbn; repeat split; reflexivity).
  destruct EH as (H1 & H2 & H3 & H4 & H5 & H6).
  cbn [uloopv]. destruct (Z.ltb_spec (hdr_fe (mv_prog_len v) payload (mv_pc v)) (mv_prog_len v)) as [LT|GE].
  - specialize (IH (ubody_vmc v payload) payload (n + ucnt (mv_prog_len v) payload (mv_pc v)) WF' ltac:(lia) ltac:(lia) ltac:(rewrite E2, E3; rewrite Nat2Z.inj_succ in FU; lia)).
    rewrite E1, E2, H1, H2, H3, H4, H5, H6 in IH. rewrite Nat2Z.inj_succ.
    destruct IH as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10 & I11).
    split; [lia|]. split; [exact I2|]. repeat (split; [assumption|]). assumption.
  - cbn [fst snd]. rewrite Nat2Z.inj_succ. rewrite H1, H2, H3, H4, H5, H6, E1, E2, E3.
    split; [lia|]. split; [exact WF'|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
    repeat (split; [reflexivity|]). reflexivity.
Qed.
