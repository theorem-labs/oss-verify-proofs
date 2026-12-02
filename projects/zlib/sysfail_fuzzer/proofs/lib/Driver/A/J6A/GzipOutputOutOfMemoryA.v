(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompStaticOutputA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms Inflate InflateInv
  InflateInvC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require InflArmLib6.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputCtxA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputEntryA.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.

Definition iamem_C : cfg := CFG [] [] [] [pca_ret] [].

 
Lemma iamem : forall (R : bvmap 5 word) (M : word -> option byte) (RNG : footprint),
  exists R', mstepsF s6a_segs RNG (mkst R (zw (pca_arm MEM)) M s6a_rom) (mkst R' (zw pca_ret) M s6a_rom)
    /\ getr R' 23 = zw (-4) /\ (forall q, reg_in q [23]%bv = false -> getr R' q = getr R q).
Proof.
  intros R M RNG.
  replace (pca_arm MEM) with (addr! (AddrAS.f_inflate + 0x4b18)) by (vm_compute; reflexivity).
  unfold pca_ret. symex_pc_lit.
  symexF s6a_segs iamem_C 4%nat (@nil bool) (@nil (option expr)) (@nil (Z * expr)) (@nil (nat * Z))
    NoRegions (@nil Z) NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAS.f_inflate + 0x4b18))) M s6a_rom) R' HR Hfr Hms.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-IAMEM" G end.
  exists R'. split; [hms Hms|].
  split; [symex_reg HR (23%bv : reg) as A; rewrite A; reflexivity|].
  fr_done Hfr.
Qed.

Theorem mem_armA_L : arm_stmtA_L MEM.
Proof.
  intros v RNG w R M C FP Hm HE HP. destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite InflArmLib6.dispatch_eq. cbn [w_s]. rewrite Hm.
  change (InflArmLib6.arm_for ivar_16 (ca_flush v) MEM) with arm_MEM.
  unfold arm_MEM, areturn.
  destruct HE as (HM & HX & HF & HV & C504).
  assert (Eput : ic_next_out c = ir_put r).
  { pose proof HP as HPx. destruct HPx as (_ & _ & _ & _ & _ & CIx & _). destruct CIx as (_ & _ & CM & _).
    cbn [w_s w_c w_r] in CM. rewrite Hm in CM. exact (proj1 (CM ltac:(unfold MEM; lia))). }
  destruct (iamem R M RNG) as (R' & Ms & G27 & Gf).
  exists R', M, pca_ret. split; [exact Ms|].
  split.
  - cbn [arm_postA]. split; [reflexivity|]. split; [| exact (MFRAMEA_refl v _ M)].
    unfold loop_postA. split; [exact (LMEMAN_of v _ _ HM)|]. split; [exact HX|].
    split; [exact (same_blocksA_refl s)|].
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    split.
    + unfold LREGA_ret.
      split; [rewrite Gf by reflexivity; exact F8|]. split; [rewrite Gf by reflexivity; exact F9|].
      split; [rewrite Gf by reflexivity; exact F20|]. split; [rewrite Gf by reflexivity; exact F23|].
      split; [exact G27|]. split; [rewrite Gf by reflexivity; exact F3|].
      split; [rewrite Gf by reflexivity; exact F4 | rewrite Gf by reflexivity; exact F10].
    + split; [unfold Z_MEM_ERROR, Z_OK; lia|]. split; [unfold Z_MEM_ERROR; lia | exact Eput].
  - cbn [res_frameN]. exact (MFRAMEAN_refl v _ M).
Qed.

Theorem mem_armA : arm_stmtA MEM.
Proof. exact (arm_stmtA_of_L MEM mem_armA_L). Qed.
End FXG.
