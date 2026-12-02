(* SPDX-License-Identifier: MIT *)
(* A cut INSIDE one run_block_gc, that is inside one PRun node of AsanPlan.check.
   run_block (AsanPlanCore) runs the symbolic loop sym_execTXBI_go (AxSymExec3B) over a sym_state with a checkpoint,
   with bc / kx built once from the START state's facts, then carries the store log (carryK) and gc's the result
   (run_block_gc). Here the loop is split by step counts:
   - rcut_start cs        : the loop state run_block starts from;
   - rcut_steps .. n l    : n loop steps, a plain function of the loop state (the same tests in the same order);
   - rcut_fin .. fuel l   : the rest of the loop with the fuel left;
   - rcut_close nx0 bc cs ss : the carry and the gc (cs_gc reads nx0).
   rcut_run: run_block_gc .. fuel stops cs = rcut_close .. (rcut_fin .. (fuel - n) l') when n <= fuel and
   rcut_steps .. n (rcut_start cs) = l'; rcut_steps_chain joins step pieces (n = a + b).
   rcut_prun_step: one PRun node of check at lc = None, from such a chain.
   ACCOUNTING (all from AsanPlan.check l.167-171): the stops are the node's stops ++ STOPS A, K is KC, the nx0 of
   run_block_gc is check's gcb (nx0 at lc = None), the fuel is bfuel; the pieces' step counts add up to n <= bfuel and
   the tail runs with bfuel - n; "first" is true only in rcut_start; bc / kx are the START state's (the facts do not
   change along the run, AxSymExec3B.sym_stepX_know). No layout value. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require Import PropExec AxSymExec3 AxSymExec3B.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.AS Require Import AsanPlanCore AsanPlan.
Import ListNotations.
Open Scope Z_scope.

Module RCUT.
Import AX2. Import AX2B. Import AP.

(* the loop state of sym_execTXBI_go: still running (first flag, state, checkpoint), or done (its result) *)
Inductive rcl : Type := RCMore (first : bool) (ss ck : sym_state) | RCDone (r : sym_state).

Section Loop.
Variable segs : list Segment.
Variable bc : bctx.
Variable kx : kix.
Variable t : itab.
Variable K : nat.
Variable stops : list Z.

Fixpoint rcut_steps (n : nat) (l : rcl) {struct n} : rcl :=
  match n with
  | O => l
  | S m =>
      match l with
      | RCDone r => RCDone r
      | RCMore first ss ck =>
          if (negb first && existsb (Z.eqb (s_pc ss)) stops)%bool then RCDone (if s_clean ss then ss else ck) else
          match itab_lookup t (s_pc ss) with
          | None => RCDone (if s_clean ss then ss else ck)
          | Some i =>
              match sym_stepXBI segs bc kx K i ss scr_nil with
              | SOk ss' [] _ => rcut_steps m (RCMore false ss' (if s_clean ss' then ss' else ck))
              | _ => RCDone (if s_clean ss then ss else ck)
              end
          end
      end
  end.

Definition rcut_fin (fuel : nat) (l : rcl) : sym_state :=
  match l with
  | RCDone r => r
  | RCMore first ss ck => sym_execTXBI_go segs bc kx t K fuel first stops ss ck
  end.

Lemma rcut_steps_done : forall n r, rcut_steps n (RCDone r) = RCDone r.
Proof using segs bc kx t K stops. intros [|n] r; reflexivity. Qed.

Lemma rcut_fin_steps : forall n fuel l, rcut_fin (n + fuel) l = rcut_fin fuel (rcut_steps n l).
Proof using segs bc kx t K stops.
  induction n as [|n IH]; intros fuel l; [reflexivity|].
  destruct l as [first ss ck|r]; [|reflexivity].
  cbn [Nat.add rcut_steps rcut_fin sym_execTXBI_go].
  destruct (negb first && existsb (Z.eqb (s_pc ss)) stops)%bool; [reflexivity|].
  destruct (itab_lookup t (s_pc ss)) as [i|]; [|reflexivity].
  destruct (sym_stepXBI segs bc kx K i ss scr_nil) as [ss' scs scr'|]; [|reflexivity].
  destruct scs as [|sc scs]; [|reflexivity].
  exact (IH fuel (RCMore false ss' (if s_clean ss' then ss' else ck))).
Qed.

Lemma rcut_steps_add : forall a b l, rcut_steps (a + b) l = rcut_steps b (rcut_steps a l).
Proof using segs bc kx t K stops.
  induction a as [|a IH]; intros b l; [reflexivity|].
  destruct l as [first ss ck|r]; [|cbn [Nat.add rcut_steps]; symmetry; apply rcut_steps_done].
  cbn [Nat.add rcut_steps].
  destruct (negb first && existsb (Z.eqb (s_pc ss)) stops)%bool; [symmetry; apply rcut_steps_done|].
  destruct (itab_lookup t (s_pc ss)) as [i|]; [|symmetry; apply rcut_steps_done].
  destruct (sym_stepXBI segs bc kx K i ss scr_nil) as [ss' scs scr'|]; [|symmetry; apply rcut_steps_done].
  destruct scs as [|sc scs]; [apply IH|symmetry; apply rcut_steps_done].
Qed.

Lemma rcut_steps_chain : forall a b l l1 l2,
  rcut_steps a l = l1 -> rcut_steps b l1 = l2 -> rcut_steps (a + b) l = l2.
Proof using segs bc kx t K stops. intros a b l l1 l2 H1 H2. rewrite rcut_steps_add, H1. exact H2. Qed.

Lemma rcut_fin_cut : forall n fuel l l',
  Nat.leb n fuel = true -> rcut_steps n l = l' -> rcut_fin fuel l = rcut_fin (fuel - n) l'.
Proof using segs bc kx t K stops.
  intros n fuel l l' Hle Hs. apply Nat.leb_le in Hle.
  transitivity (rcut_fin (n + (fuel - n)) l); [f_equal; lia|].
  rewrite rcut_fin_steps, Hs. reflexivity.
Qed.
End Loop.

(* the open and the close of run_block *)
Definition rcut_bc (cs : acs) : bctx := mkbc (facts_of (s_know (a_ss cs))).
Definition rcut_kx (cs : acs) : kix := mk_kix (s_know (a_ss cs)).
Definition rcut_start (cs : acs) : rcl :=
  let ss := a_ss cs in
  let s0 := clr (SS (s_pc ss) (s_regs ss) [] (s_know ss) (s_next ss)) in RCMore true s0 s0.
Definition rcut_close (nx0 : nat) (bc : bctx) (cs : acs) (ss' : sym_state) : option acs :=
  match carryK bc (log_dd (s_log ss')) (s_know ss') [] with
  | (kn', [], _) => Some (cs_gc nx0 (with_ss cs (mk_ss (s_pc ss') (s_regs ss') kn' (s_next ss'))))
  | _ => None
  end.

Lemma rcut_open : forall segs IT nx0 K fuel stops cs,
  fresh_ok nx0 cs = true ->
  run_block_gc segs IT nx0 K fuel stops cs
  = rcut_close nx0 (rcut_bc cs) cs (rcut_fin segs (rcut_bc cs) (rcut_kx cs) IT K stops fuel (rcut_start cs)).
Proof.
  intros segs IT nx0 K fuel stops cs Hf.
  unfold run_block_gc, run_block. rewrite Hf.
  unfold rcut_close, rcut_fin, rcut_start, rcut_bc, rcut_kx, sym_execTXBI. cbv beta iota zeta.
  destruct (carryK _ _ _ _) as [[kn' [|x xs]] y]; reflexivity.
Qed.

Lemma rcut_run : forall segs IT nx0 K fuel stops cs n l',
  fresh_ok nx0 cs = true -> Nat.leb n fuel = true ->
  rcut_steps segs (rcut_bc cs) (rcut_kx cs) IT K stops n (rcut_start cs) = l' ->
  run_block_gc segs IT nx0 K fuel stops cs
  = rcut_close nx0 (rcut_bc cs) cs (rcut_fin segs (rcut_bc cs) (rcut_kx cs) IT K stops (fuel - n) l').
Proof.
  intros segs IT nx0 K fuel stops cs n l' Hf Hle Hs.
  rewrite (rcut_open segs IT nx0 K fuel stops cs Hf).
  rewrite (rcut_fin_cut segs (rcut_bc cs) (rcut_kx cs) IT K stops n fuel (rcut_start cs) l' Hle Hs).
  reflexivity.
Qed.

(* one PRun node of check, at any lc, from its run_block_gc result *)
Lemma rcut_check_prun : forall segs IT A nx0 LIMIT XN XE XB HS KC bfuel f lc cs stops k cs',
  match lc with Some c => Nat.leb (lc_bnd c) (nxt cs) | None => true end = true ->
  run_block_gc segs IT (match lc with Some c => lc_bnd c | None => nx0 end) KC bfuel (stops ++ STOPS A) cs = Some cs' ->
  check segs IT A nx0 LIMIT XN XE XB HS KC bfuel (S f) lc cs (PRun stops k)
  = check segs IT A nx0 LIMIT XN XE XB HS KC bfuel f lc cs' k.
Proof.
  intros segs IT A nx0 LIMIT XN XE XB HS KC bfuel f lc cs stops k cs' Hg Hr.
  cbn [check]. rewrite Hg. cbn [negb]. rewrite Hr. reflexivity.
Qed.

(* one PRun node at lc = None, from a step chain (bc / kx given, e.g. as named Definitions) *)
Lemma rcut_prun_step : forall segs IT A nx0 LIMIT XN XE XB HS KC bfuel f cs stops k n bc kx l' cs',
  rcut_bc cs = bc -> rcut_kx cs = kx ->
  fresh_ok nx0 cs = true -> Nat.leb n bfuel = true ->
  rcut_steps segs bc kx IT KC (stops ++ STOPS A) n (rcut_start cs) = l' ->
  rcut_close nx0 bc cs (rcut_fin segs bc kx IT KC (stops ++ STOPS A) (bfuel - n) l') = Some cs' ->
  check segs IT A nx0 LIMIT XN XE XB HS KC bfuel (S f) None cs (PRun stops k)
  = check segs IT A nx0 LIMIT XN XE XB HS KC bfuel f None cs' k.
Proof.
  intros segs IT A nx0 LIMIT XN XE XB HS KC bfuel f cs stops k n bc kx l' cs' Hb Hk Hf Hle Hs Hc.
  subst bc kx.
  apply rcut_check_prun; [reflexivity|].
  rewrite (rcut_run segs IT nx0 KC bfuel (stops ++ STOPS A) cs n l' Hf Hle Hs). exact Hc.
Qed.

End RCUT.
