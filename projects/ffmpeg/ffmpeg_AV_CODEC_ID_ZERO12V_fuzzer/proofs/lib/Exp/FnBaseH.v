(* Experiment 7: VNULL's FnBase head-state helpers (h_env, h_regs, h_fregs and their lemmas), copied verbatim
   (FnBase.v of the contributor's VNULL proof, not in this repository); image-independent. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From LinuxProcessSemantics.Common Require Import PropExec.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06.
Import ListNotations.
Open Scope Z_scope.
Definition h_regs : list sv := map (fun r => if Nat.eqb r 0 then SLit 0 else SOff r 0) (seq 0 32).
Definition h_fregs : list sv := map (fun r => SOff (100 + r) 0) (seq 0 32).
Definition h_env (regs fregs : bvmap 5 word) (xs : nat -> word) : env :=
  mkEnv (fun n => if Nat.ltb n 32 then getr regs (Z_to_bv 5 (Z.of_nat n))
                  else if Nat.leb 100 n && Nat.ltb n 132 then reg_get fregs (Z_to_bv 5 (Z.of_nat (n - 100)))
                  else xs (n - 200)%nat)
        (fun _ => []).
Definition h_head (pc : Z) (M : smem) : sstate := mkSST pc h_regs h_fregs M None (mkFacts [] [] []).

Lemma reg_cases : forall r : reg, exists m, (m < 32)%nat /\ r = Z_to_bv 5 (Z.of_nat m).
Proof.
intros r. pose proof (bv_unsigned_in_range _ r) as Hr. change (bv_modulus 5) with 32 in Hr.
exists (Z.to_nat (bv_unsigned r)). split; [lia|].
apply bv_eq. rewrite Z_to_bv_unsigned. change (bv_wrap 5 (Z.of_nat (Z.to_nat (bv_unsigned r)))) with (Z.of_nat (Z.to_nat (bv_unsigned r)) mod 32).
rewrite Z.mod_small by lia. lia.
Qed.
Lemma denot_off0 : forall E n, sv_denot E (SOff n 0) = ew E n.
Proof. intros. cbn [sv_denot]. rewrite Z.add_0_r, Z_to_bv_bv_unsigned. reflexivity. Qed.

Lemma h_regs_ok : forall regs fregs xs, regs_ok (h_env regs fregs xs) h_regs regs.
Proof.
intros regs fregs xs r. destruct (reg_cases r) as (m & Hlt & ->).
do 32 (destruct m as [|m]; [
  lazymatch goal with |- getr ?rr ?r = _ =>
    let v := eval vm_compute in (sr_get h_regs r) in change (getr rr r = sv_denot (h_env regs fregs xs) v) end;
  first [reflexivity | rewrite denot_off0; reflexivity] |]).
lia.
Qed.
Lemma h_fregs_ok : forall regs fregs xs, fregs_ok (h_env regs fregs xs) h_fregs fregs.
Proof.
intros regs fregs xs r. destruct (reg_cases r) as (m & Hlt & ->).
do 32 (destruct m as [|m]; [
  lazymatch goal with |- reg_get ?rr ?r = _ =>
    let v := eval vm_compute in (sfr_get h_fregs r) in change (reg_get rr r = sv_denot (h_env regs fregs xs) v) end;
  rewrite denot_off0; reflexivity |]).
lia.
Qed.
Lemma h_ew_x : forall regs fregs xs i, ew (h_env regs fregs xs) (200 + i) = xs i.
Proof.
intros. unfold h_env. cbn [ew].
destruct (Nat.ltb (200 + i) 32) eqn:H1; [apply Nat.ltb_lt in H1; lia|].
destruct (Nat.leb 100 (200 + i) && Nat.ltb (200 + i) 132) eqn:H2.
- apply andb_prop in H2 as [_ H2]. apply Nat.ltb_lt in H2. lia.
- f_equal. lia.
Qed.
Lemma h_ew_r : forall regs fregs xs (n : nat), (n < 32)%nat -> ew (h_env regs fregs xs) n = getr regs (Z_to_bv 5 (Z.of_nat n)).
Proof. intros. unfold h_env. cbn [ew]. destruct (Nat.ltb n 32) eqn:H1; [reflexivity | apply Nat.ltb_ge in H1; lia]. Qed.
