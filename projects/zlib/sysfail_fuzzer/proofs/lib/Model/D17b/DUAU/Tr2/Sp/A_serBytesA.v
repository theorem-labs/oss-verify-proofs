(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes.    
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require Import H_fold.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp Require H_serbytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require A_serbytesF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).



Definition ser_cellsA (m : mem) (S : Z) (acc : list Z) (tr : Z) (bz : list Z) (n : Z) : Prop :=
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength acc + n <= 4194304
   /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m S [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.fnv64 (acc ++ bz))); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength acc + n)); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (wz tr)])
  \/ (exists j, 0 <= j < n /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength acc + j = 4194304
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m S [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.fnv64 (acc ++ firstn (Z.to_nat j) bz))); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength acc + j)); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (wz 1)]).

 
Lemma nshz_valB : forall P len, 0 <= P -> 0 < len -> Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.nshz P len) = (P + len - 1) / 8 - P / 8 + 1.
Proof.
  intros P len HP HL. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id; [reflexivity|]. assert (P / 8 <= (P + len - 1) / 8) by (apply Z.div_le_mono; lia). lia.
Qed.

 
Lemma cap_ctr_landA : forall c, 0 <= c <= 4194304 ->
  Z_to_bv 64 (Z.land (Z.land (Z.b2z (0 <? Z.shiftr c 22) + -1) 18446744073709551615)
                     (Z.land (c + -4194304) 18446744073709551615)) = Z_to_bv 64 (c - 4194304).
Proof.
  intros c Hc. rewrite <- (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Sp.H_serbytes.cap_ctr_bv c Hc). f_equal.
  change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia. reflexivity.
Qed.

 
Lemma shr_off : forall S o k, S mod 8 = 0 -> 0 <= S -> o = 8 * k -> 0 <= k ->
  Z.shiftr (S + o) 3 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.SHB = Z.shiftr S 3 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.SHB + k.
Proof.
  intros S o k H8 H0 Ho Hk. subst o.
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. rewrite Z.mul_comm, Z.div_add by lia. lia.
Qed.



Lemma ser_cells_conv0A_K : forall (K : nat) (m' : mem) (A : Z) (bz : list Z) (n : Z),
  Z.of_nat K = 4194304 -> Z.of_nat (length bz) = n -> ser_cellsA m' A [] 0 bz n ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m' A [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl.DslBytes.fnv64 (firstn K bz))); OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength (firstn K bz)));
                       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 (wz (if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.zlength bz <=? 4194304 then 0 else 1))].
Proof.
  intros K m' A bz n EK LEN [(ROOM & SC)|(j & Hj & CAP & SC)]; cbn [app] in SC.
  - change (zlength (@nil Z)) with 0 in ROOM, SC.
    rewrite firstn_all2 by lia.
    replace (zlength bz <=? 4194304) with true by (symmetry; apply Z.leb_le; unfold zlength; lia).
    replace (zlength bz) with (0 + n) by (unfold zlength; lia). exact SC.
  - change (zlength (@nil Z)) with 0 in CAP, SC.
    replace K with (Z.to_nat j) by lia.
    replace (zlength bz <=? 4194304) with false by (symmetry; apply Z.leb_gt; unfold zlength; lia).
    replace (zlength (firstn (Z.to_nat j) bz)) with (0 + j) by (unfold zlength; rewrite length_firstn; lia). exact SC.
Qed.



Lemma ser_cellsF_A : forall (m : mem) (S : Z) (acc : list Z) (tr : Z) (bz : list Z) (n : Z),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_serbytesF.ser_cellsF m S acc tr bz n -> ser_cellsA m S acc tr bz n.
Proof. intros m S acc tr bz n H. exact H. Qed.
