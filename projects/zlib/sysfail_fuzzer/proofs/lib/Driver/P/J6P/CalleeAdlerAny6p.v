(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
 
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import CatExec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import CatSim. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import SeqExec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import StoreOk. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import Hoare. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import Frame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import RefMemcpyLib. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import FuzzMem. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import P6AdlerBase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import P6AdlerIface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import P6Adler.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.cks Require Import CkTables CkModel CkMathAdler.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface ZChecksum ZChkAdl AdlerModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflAdlerCk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p Callee6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import CalleeKits6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import CalleeAny6p.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Theorem adler32_any_run6p_ok : adler32_any_run6p ROM6p.
Proof.
  unfold adler32_any_run6p.
  intros mem regs adler P d usp ra Hrd Ha HP HPl Hl32 Husp1 Husp2 Hmap Hbelow HROM Hret H1 H2 H10 H11 H12.
  unfold ADLER_FR6p in *.
  rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.CalleeKits6_free.getr_nz regs 1 eq_refl) in H1. rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.CalleeKits6_free.getr_nz regs 2 eq_refl) in H2.
  rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.CalleeKits6_free.getr_nz regs 10 eq_refl) in H10. rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.CalleeKits6_free.getr_nz regs 11 eq_refl) in H11.
  rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.CalleeKits6_free.getr_nz regs 12 eq_refl) in H12.
  set (len := Z.of_nat (length d)) in *.
  assert (Hrd1 : forall i, 0 <= i < len -> exists b : byte, rdn RSEGS mem (Z_to_bv 64 (P + i)) 1 = Some [b]).
  { intros i Hi. exists (nth (Z.to_nat i) d (Z_to_bv 8 0)).
    replace (Z_to_bv 64 (P + i)) with (zw P + nat_to_word (Z.to_nat i))%bv
      by (rewrite <- zw_add_nat, Z2Nat.id by lia; reflexivity).
    apply (rdn_nth _ mem (length d)); [exact Hrd | lia]. }
  destruct (rdn_bytes_at RSEGS mem (length d) P ltac:(lia) ltac:(lia) Hrd1) as (bs' & Hbs' & Hmap').
  unfold zw, DPSImg.psegsS in Hrd. rewrite Hrd in Hbs'. injection Hbs' as <-.
  destruct (p6_adler32 regs mem s6p_rom ra usp adler P len len H1 Hret H2 H10 H11 H12
              ltac:(lia) ltac:(apply Z.mod_small; lia) Ha HP ltac:(lia) ltac:(lia)
              ltac:(apply symex_store_ok; [lia | lia | lia | intros x Hx; apply Hmap; lia])
              Hbelow (ROM6p_img_ok _ HROM) Hrd1)
    as (r & m' & Hms & Hv & Hk & Hfm).
  exists r, m'. split; [|split; [|split; [|split; [|split]]]].
  - replace (zw A6P_ADLER32) with ((waddr! AddrPS.f_adler32) : word) by (apply bv_eq; reflexivity). exact Hms.
  - rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.CalleeKits6_free.getr_nz r 10 eq_refl), Hv. subst len. rewrite Nat2Z.id, <- Hmap'.
    change (map (fun b : byte => bv_unsigned b) d) with (bZ d).
    rewrite (adler32_z_model_exact adler (bZ d)) by first [lia | apply bZ_range]. reflexivity.
  - rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S.CalleeKits6_free.getr_nz r 2 eq_refl), <- H2. apply Hk. cbn. tauto.
  - apply (frame_of_keeps callee_saved c_clob regs r Hk). vm_compute. reflexivity.
  - intros x Hx. apply (proj1 Hfm). cbn [outside]. split; [|exact I].
    unfold in_rng. change (Z_to_bv 64 (usp - 32)) with (zw (usp - 32)). rewrite u_zw_small by lia. cbn in Hx. lia.
  - exact (proj2 Hfm).
Qed.
End FXG.
