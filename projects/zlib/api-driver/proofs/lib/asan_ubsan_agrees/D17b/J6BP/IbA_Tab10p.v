(* ZIB_P, IbA_Tab10p (mmap-port): the P twin of               (       ), model lemmas only, verbatim but for the
   names: the counts' values after NEEDBITS(14) (hw_vals), and the order loop and the zero fill keep the mode. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6P Require Import InflRod6p InflCtx6p Callee6ip.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbPull6p IbMem6p IbMem7p IbMem8p IbA_Tab0p
  IbA_Tab1p IbA_Tab2p IbA_Tab4p IbA_TabMp IbA_TabM2p IbA_TabM3p IbA_Tab6p IbA_Tab7p IbA_Tab8p IbA_Tab9p.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Strategy opaque [inflate_table].

(** the counts' values *)
Lemma mod_div_pow : forall h a b, 0 <= h -> 0 <= a -> 0 <= b -> (h / 2 ^ a) mod 2 ^ b = (h mod 2 ^ (a + b)) / 2 ^ a.
Proof.
  intros h a b Hh Ha Hb. rewrite Z.pow_add_r by lia.
  assert (PA : 0 < 2 ^ a) by (apply Z.pow_pos_nonneg; lia). assert (PB : 0 < 2 ^ b) by (apply Z.pow_pos_nonneg; lia).
  remember (2 ^ a) as A eqn:EA. remember (2 ^ b) as B eqn:EB.
  assert (PAB : 0 < A * B) by nia.
  rewrite (Z.div_mod h (A * B)) at 1 by lia.
  remember (h / (A * B)) as q eqn:Eq. remember (h mod (A * B)) as r eqn:Er.
  assert (Hr : 0 <= r < A * B) by (subst r; apply Z.mod_pos_bound; lia).
  replace (A * B * q + r) with ((B * q) * A + r) by ring.
  rewrite Z.div_add_l by lia.
  rewrite Z.add_comm, (Z.mul_comm B q), Z.mod_add by lia.
  apply Z.mod_small. split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; nia.
Qed.

Lemma hw_vals : forall w, 0 <= ir_hold (w_r w) -> 14 <= ir_bits (w_r w) < 2 ^ 31 ->
  is_nlen (w_s (tab_hw w)) = ir_hold (w_r w) mod 2 ^ 5 + 257
  /\ is_ndist (w_s (tab_hw w)) = ir_hold (w_r w) mod 2 ^ 10 / 2 ^ 5 + 1
  /\ is_ncode (w_s (tab_hw w)) = ir_hold (w_r w) mod 2 ^ 14 / 2 ^ 10 + 4
  /\ ir_hold (w_r (tab_hw w)) = ir_hold (w_r w) / 2 ^ 14
  /\ ir_bits (w_r (tab_hw w)) = ir_bits (w_r w) - 14.
Proof.
  intros w Hh Hb. unfold tab_hw. cbn [w_s w_r is_nlen is_ndist is_ncode iset_ncode iset_ndist iset_nlen
                                     ir_hold ir_bits irset_bits irset_hold].
  set (h := ir_hold (w_r w)). set (b := ir_bits (w_r w)).
  unfold BITSv. change (zmask 5) with (Z.ones 5). change (zmask 4) with (Z.ones 4).
  rewrite !tb_land_wrap32_ones by (try apply Z.shiftr_nonneg; lia).
  rewrite !Z.shiftr_div_pow2 by lia.
  assert (Pd : 0 <= h / 2 ^ 5) by (apply Z.div_pos; lia).
  split; [reflexivity|].
  split; [rewrite mod_div_pow by lia; reflexivity|].
  split; [replace (h / 2 ^ 5 / 2 ^ 5) with (h / 2 ^ 10) by (rewrite Z.div_div by lia; reflexivity);
          rewrite tb_land_wrap32_ones by (try (apply Z.div_pos; lia); lia); rewrite (mod_div_pow h 10 4) by lia; reflexivity|].
  split; [rewrite !Z.div_div by lia; reflexivity|].
  rewrite (wrap32_id (b - 5)) by lia. rewrite (wrap32_id (b - 5 - 5)) by lia. rewrite wrap32_id by lia. lia.
Qed.

(** the order loop and the zero fill keep the mode *)
Lemma ll1_mode : forall (k : nat) (w w1 : iw), lenlens_while1 k w = ARun tt w1 -> 0 <= ir_bits (w_r w) ->
  is_mode (w_s w1) = is_mode (w_s w).
Proof.
  induction k as [|k IH]; intros w w1 HR Hb.
  { rewrite ll1_zero in HR. injection HR as <-. reflexivity. }
  destruct (is_have (w_s w) <? is_ncode (w_s w)) eqn:Hlt.
  - destruct (NEEDBITS 3 w) as [[] w'| w' | rc w'] eqn:HN.
    + rewrite (ll1_trip0 k w w' Hlt HN) in HR.
      assert (Es : w_s w' = w_s w) by (destruct (needbits3_run_inv w w' Hb HN) as [-> | ->]; reflexivity).
      rewrite (IH (ll1_w w') w1 HR ltac:(unfold ll1_w; cbn [w_r ir_bits irset_bits irset_hold]; rewrite wrap32_mod;
                    pose proof (Z.mod_pos_bound (ir_bits (w_r w') - 3) (2 ^ 32) ltac:(lia)); lia)).
      change (is_mode (w_s (ll1_w w'))) with (is_mode (w_s w')). rewrite Es. reflexivity.
    + rewrite (ll1_leave0 k w w' Hlt HN) in HR. discriminate HR.
    + exfalso. exact (needbits3_not_ret w rc w' Hb HN).
  - rewrite (ll1_exit0 k w Hlt) in HR. injection HR as <-. reflexivity.
Qed.
Lemma ll2_mode : forall (k : nat) (w w1 : iw), lenlens_while2 k w = ARun tt w1 -> is_mode (w_s w1) = is_mode (w_s w).
Proof.
  induction k as [|k IH]; intros w w1 HR.
  { cbn in HR. injection HR as <-. reflexivity. }
  destruct (is_have (w_s w) <? 19) eqn:Hlt.
  - rewrite (ll2_trip0 k w Hlt) in HR. rewrite (IH _ _ HR). reflexivity.
  - rewrite (ll2_exit0 k w Hlt) in HR. injection HR as <-. reflexivity.
Qed.
