(*         2026-11-02 (HNE-2 plain P5, gzio; image-free): closing a callee's call_contract from one machine run.
   - [split_own_client]: one memory change that writes inside the owned blocks and the free stack AND inside one client
     interval [E, E + n) is two changes in a row (owned, then client), so law_own_write then law_client_write give
     env and the frame at [(E, E + n)] (law_frame_mono widens the first frame, law_frame_trans joins them);
   - [own_or_client]: the same over GzReadCallsG's [dst_ok] (an owned output, or the caller's);
   - [close_ret]: a run from the call to [ret_pc ra] with the callee-saved registers back is gz_post for [mret x].
   Shared with the ASan composite (       's A5): nothing here names an image. NEW. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Exec.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzDeflCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require GzReadCallsG.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Lemma outside_app : forall W1 W2 x, outside (W1 ++ W2) x <-> outside W1 x /\ outside W2 x.
Proof.
  induction W1 as [|[a b] W1 IH]; intros W2 x; cbn; [tauto|].
  rewrite IH. tauto.
Qed.

Lemma outside_In : forall W a b x, In (a, b) W -> outside W x -> ~ (a <= x < b).
Proof.
  induction W as [|[a' b'] W IH]; intros a b x Hin Ho; cbn in *; [contradiction|].
  destruct Ho as [H1 H2]. destruct Hin as [E|Hin]; [injection E as -> ->; exact H1| exact (IH a b x Hin H2)].
Qed.

Section PostG.
Variable segs : list Segment.
Context {St ptr Cl : Type}.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable client : Cl -> St -> word -> Z -> Z -> Prop.
Hypothesis L_mi : law_mem_inv segs env.
Hypothesis L_own : law_own_write segs addr env frame.
Hypothesis L_cw : law_client_write segs env frame client.
Hypothesis L_trans : law_frame_trans frame.
Hypothesis L_mono : law_frame_mono frame.

(** the first half of a split change: the client interval as it was, the rest as after *)
Definition msplit (E n : Z) (m m' : mem) : mem :=
  fun a => if (E <=? bv_unsigned a) && (bv_unsigned a <? E + n) then m a else m' a.

Lemma wview_ext : forall (m m' : mem) x, m x = m' x -> wview segs m x = wview segs m' x.
Proof. intros m m' x E. unfold wview. rewrite E. reflexivity. Qed.

Lemma mem_ok_at_ext : forall (m m' : mem) x, m x = m' x -> mem_ok_at segs m x = mem_ok_at segs m' x.
Proof. intros m m' x E. unfold mem_ok_at. rewrite E. reflexivity. Qed.

Lemma split_own_client : forall c s m m' O sp tp lo E n,
  env c s m O sp tp lo -> client c s sp E n ->
  munch ((lo, bv_unsigned sp) :: fp_of addr O ++ [(E, E + n)]) m m' -> wmono segs m m' -> mem_inv segs m' ->
  env c s m' O sp tp lo /\ frame c s s m m' sp [(E, E + n)].
Proof.
  intros c s m m' O sp tp lo E n ENV CL MU WM MI'.
  pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  set (m1 := msplit E n m m').
  assert (E1 : forall x, (E <= bv_unsigned x < E + n) -> m1 x = m x).
  { intros x Hx. unfold m1, msplit. replace ((E <=? bv_unsigned x) && (bv_unsigned x <? E + n)) with true
      by (symmetry; apply andb_true_intro; split; [apply Z.leb_le| apply Z.ltb_lt]; lia). reflexivity. }
  assert (E2 : forall x, ~ (E <= bv_unsigned x < E + n) -> m1 x = m' x).
  { intros x Hx. unfold m1, msplit.
    destruct (Z.leb_spec E (bv_unsigned x)), (Z.ltb_spec (bv_unsigned x) (E + n)); cbn [andb]; [exfalso; lia| | |];
      reflexivity. }
  assert (MU1 : munch ((lo, bv_unsigned sp) :: fp_of addr O) m m1).
  { intros x Hx. destruct (Z_le_dec E (bv_unsigned x)) as [L1|L1]; [destruct (Z_lt_le_dec (bv_unsigned x) (E + n)) as [L2|L2]|].
    - apply E1. lia.
    - rewrite (E2 x ltac:(lia)). apply MU. cbn in Hx |- *. destruct Hx as [H1 H2]. split; [exact H1|].
      apply outside_app. split; [exact H2| cbn; split; [lia| exact I]].
    - rewrite (E2 x ltac:(lia)). apply MU. cbn in Hx |- *. destruct Hx as [H1 H2]. split; [exact H1|].
      apply outside_app. split; [exact H2| cbn; split; [lia| exact I]]. }
  assert (WM1 : wmono segs m m1).
  { intros x Hx. destruct (Z_le_dec E (bv_unsigned x)) as [L1|L1]; [destruct (Z_lt_le_dec (bv_unsigned x) (E + n)) as [L2|L2]|].
    - rewrite (wview_ext m1 m x (E1 x ltac:(lia))). exact Hx.
    - rewrite (wview_ext m1 m' x (E2 x ltac:(lia))). exact (WM x Hx).
    - rewrite (wview_ext m1 m' x (E2 x ltac:(lia))). exact (WM x Hx). }
  assert (MI1 : mem_inv segs m1).
  { intros x. destruct (Z_le_dec E (bv_unsigned x)) as [L1|L1]; [destruct (Z_lt_le_dec (bv_unsigned x) (E + n)) as [L2|L2]|].
    - rewrite (mem_ok_at_ext m1 m x (E1 x ltac:(lia))). exact (MI x).
    - rewrite (mem_ok_at_ext m1 m' x (E2 x ltac:(lia))). exact (MI' x).
    - rewrite (mem_ok_at_ext m1 m' x (E2 x ltac:(lia))). exact (MI' x). }
  destruct (L_own _ _ _ _ _ _ _ _ ENV MU1 WM1 MI1) as [ENV1 FR1].
  assert (MU2 : munch [(E, E + n)] m1 m').
  { intros x Hx. cbn in Hx. destruct Hx as [Hx _]. symmetry. exact (E2 x Hx). }
  assert (WM2 : wmono segs m1 m').
  { intros x Hx. destruct (Z_le_dec E (bv_unsigned x)) as [L1|L1]; [destruct (Z_lt_le_dec (bv_unsigned x) (E + n)) as [L2|L2]|].
    - rewrite (wview_ext m1 m x (E1 x ltac:(lia))) in Hx. exact (WM x Hx).
    - rewrite (wview_ext m1 m' x (E2 x ltac:(lia))) in Hx. exact Hx.
    - rewrite (wview_ext m1 m' x (E2 x ltac:(lia))) in Hx. exact Hx. }
  destruct (L_cw _ _ _ _ _ _ _ _ _ _ ENV1 CL MU2 WM2 MI') as [ENV' FR2].
  split; [exact ENV'|].
  assert (FR1' : frame c s s m m1 sp [(E, E + n)]).
  { apply (L_mono c s s m m1 sp sp [] [(E, E + n)] FR1); [lia| intros; exact I]. }
  exact (L_trans c s s s m m1 m' sp [(E, E + n)] FR1' FR2).
Qed.

(** an owned output (no client footprint) or the caller's ([dst_ok]) *)
Lemma own_or_client : forall c s m m' O sp tp lo X B n,
  env c s m O sp tp lo -> MgU.GzR.GzReadCallsG.dst_ok addr O X B n -> (X = [] \/ client c s sp B n) ->
  munch ((lo, bv_unsigned sp) :: fp_of addr O ++ [(B, B + n)]) m m' -> wmono segs m m' -> mem_inv segs m' ->
  env c s m' O sp tp lo /\ frame c s s m m' sp X.
Proof.
  intros c s m m' O sp tp lo X B n ENV DST CL MU WM MI'.
  destruct DST as [[-> OW]| ->].
  - apply (L_own _ _ _ _ _ _ _ _ ENV); [| exact WM| exact MI'].
    intros x Hx. apply MU. cbn in Hx |- *. destruct Hx as [H1 H2]. split; [exact H1|].
    apply outside_app. split; [exact H2|].
    unfold owned_in in OW. apply Forall_cons_iff in OW. destruct OW as [(lo' & hi' & Hin & L1 & H1') _].
    cbn [fst snd] in L1, H1'. pose proof (outside_In _ _ _ _ Hin H2) as N. cbn. split; [lia| exact I].
  - destruct CL as [E|CL]; [discriminate E|].
    exact (split_own_client c s m m' O sp tp lo B n ENV CL MU WM MI').
Qed.

(** the return: a run to [ret_pc ra] with ra, sp, gp, tp and s0..s11 back closes gz_post for [mret x] *)
Lemma close_ret : forall {A : Type} (x : A) (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                                           s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) pc (m : mem) c s lo X K
    (O' : A -> list (ptr * Z)) (R : A -> St -> mem -> word -> Prop)
    (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem),
  Exec.msteps segs (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F pc fc None m (seg_rom segs))
                   (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                            t3' t4' t5' t6') F' (ret_pc ra) fc' None m' (seg_rom segs)) ->
  frm0 fc' -> env c s m' (O' x) sp tp lo -> frame c s s m m' sp X -> keeps segs K m m' -> R x s m' a0' ->
  implM segs (mret x) s (gz_post segs env frame ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 c s m lo X K O' R)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F pc fc None m
        (seg_rom segs)).
Proof.
  intros A x ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc pc m c s lo
         X K O' R t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' F' fc' m' RUN FC ENV FR KP HR.
  apply implM_ret. eexists. split; [exact RUN|].
  unfold gz_post. exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', F', fc', m'.
  split; [reflexivity|]. split; [exact FC|]. split; [exact ENV|]. split; [exact FR|]. split; [exact KP| exact HR].
Qed.

End PostG.
