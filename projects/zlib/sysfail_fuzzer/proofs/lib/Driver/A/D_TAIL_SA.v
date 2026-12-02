(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg DASImgFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
Definition SA_DTAB : Z := (addr! (AddrAS.f_dsl_step + 0x2e4)).

Definition D_TAIL_stmtSA (k : N) : Prop :=
  forall (Q : machine_state -> Prop) (RNG : footprint)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (FR : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
    mem_inv psegsAS m ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    (forall y0 y1 : word, Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 y0 y1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz 2) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                              FR (wz (SA_ARM_ENTRY k)) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz (Z.of_N k)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz SA_DTAB) fc None m (seg_rom psegsAS)).

Local Ltac tail_tacSA kv :=
  unfold D_TAIL_stmtSA; intros until m; intros MI RIMG K; unfold SA_DTAB in *; unfold wz in *;
  zstep;
  let v := eval vm_compute in (Z.land (Z.of_N kv) 255) in change (Z.land (Z.of_N kv) 255) with v;
  zstep; zstep; zstep; let Br := fresh "Br" in (brF_t Br; clear Br);
  zstep; zstep; zstep; zstep; zstep; zstep; zstep;
  let e := eval vm_compute in (SA_ARM_ENTRY kv) in change (Z_to_bv 64 e) with (Z_to_bv 64 (SA_ARM_ENTRY kv));
  apply evtF_done; apply K.

Lemma D_TAIL_SA0 : D_TAIL_stmtSA 0. Proof. tail_tacSA 0%N. Qed.
Lemma D_TAIL_SA1 : D_TAIL_stmtSA 1. Proof. tail_tacSA 1%N. Qed.
Lemma D_TAIL_SA2 : D_TAIL_stmtSA 2. Proof. tail_tacSA 2%N. Qed.
Lemma D_TAIL_SA3 : D_TAIL_stmtSA 3. Proof. tail_tacSA 3%N. Qed.
Lemma D_TAIL_SA4 : D_TAIL_stmtSA 4. Proof. tail_tacSA 4%N. Qed.
Lemma D_TAIL_SA5 : D_TAIL_stmtSA 5. Proof. tail_tacSA 5%N. Qed.
Lemma D_TAIL_SA6 : D_TAIL_stmtSA 6. Proof. tail_tacSA 6%N. Qed.
Lemma D_TAIL_SA7 : D_TAIL_stmtSA 7. Proof. tail_tacSA 7%N. Qed.
Lemma D_TAIL_SA8 : D_TAIL_stmtSA 8. Proof. tail_tacSA 8%N. Qed.
Lemma D_TAIL_SA9 : D_TAIL_stmtSA 9. Proof. tail_tacSA 9%N. Qed.
Lemma D_TAIL_SA10 : D_TAIL_stmtSA 10. Proof. tail_tacSA 10%N. Qed.
Lemma D_TAIL_SA11 : D_TAIL_stmtSA 11. Proof. tail_tacSA 11%N. Qed.
Lemma D_TAIL_SA12 : D_TAIL_stmtSA 12. Proof. tail_tacSA 12%N. Qed.
Lemma D_TAIL_SA13 : D_TAIL_stmtSA 13. Proof. tail_tacSA 13%N. Qed.
Lemma D_TAIL_SA14 : D_TAIL_stmtSA 14. Proof. tail_tacSA 14%N. Qed.
Lemma D_TAIL_SA15 : D_TAIL_stmtSA 15. Proof. tail_tacSA 15%N. Qed.
Lemma D_TAIL_SA16 : D_TAIL_stmtSA 16. Proof. tail_tacSA 16%N. Qed.
Lemma D_TAIL_SA17 : D_TAIL_stmtSA 17. Proof. tail_tacSA 17%N. Qed.
Lemma D_TAIL_SA18 : D_TAIL_stmtSA 18. Proof. tail_tacSA 18%N. Qed.
Lemma D_TAIL_SA19 : D_TAIL_stmtSA 19. Proof. tail_tacSA 19%N. Qed.
Lemma D_TAIL_SA20 : D_TAIL_stmtSA 20. Proof. tail_tacSA 20%N. Qed.
Lemma D_TAIL_SA21 : D_TAIL_stmtSA 21. Proof. tail_tacSA 21%N. Qed.
Lemma D_TAIL_SA22 : D_TAIL_stmtSA 22. Proof. tail_tacSA 22%N. Qed.
Lemma D_TAIL_SA23 : D_TAIL_stmtSA 23. Proof. tail_tacSA 23%N. Qed.
Lemma D_TAIL_SA24 : D_TAIL_stmtSA 24. Proof. tail_tacSA 24%N. Qed.
Lemma D_TAIL_SA25 : D_TAIL_stmtSA 25. Proof. tail_tacSA 25%N. Qed.
Lemma D_TAIL_SA26 : D_TAIL_stmtSA 26. Proof. tail_tacSA 26%N. Qed.
Lemma D_TAIL_SA27 : D_TAIL_stmtSA 27. Proof. tail_tacSA 27%N. Qed.
Lemma D_TAIL_SA28 : D_TAIL_stmtSA 28. Proof. tail_tacSA 28%N. Qed.
Lemma D_TAIL_SA29 : D_TAIL_stmtSA 29. Proof. tail_tacSA 29%N. Qed.
Lemma D_TAIL_SA30 : D_TAIL_stmtSA 30. Proof. tail_tacSA 30%N. Qed.
Lemma D_TAIL_SA31 : D_TAIL_stmtSA 31. Proof. tail_tacSA 31%N. Qed.
Lemma D_TAIL_SA32 : D_TAIL_stmtSA 32. Proof. tail_tacSA 32%N. Qed.
Lemma D_TAIL_SA33 : D_TAIL_stmtSA 33. Proof. tail_tacSA 33%N. Qed.
Lemma D_TAIL_SA34 : D_TAIL_stmtSA 34. Proof. tail_tacSA 34%N. Qed.
Lemma D_TAIL_SA35 : D_TAIL_stmtSA 35. Proof. tail_tacSA 35%N. Qed.
Lemma D_TAIL_SA36 : D_TAIL_stmtSA 36. Proof. tail_tacSA 36%N. Qed.
Lemma D_TAIL_SA37 : D_TAIL_stmtSA 37. Proof. tail_tacSA 37%N. Qed.
Lemma D_TAIL_SA38 : D_TAIL_stmtSA 38. Proof. tail_tacSA 38%N. Qed.
Lemma D_TAIL_SA39 : D_TAIL_stmtSA 39. Proof. tail_tacSA 39%N. Qed.
Lemma D_TAIL_SA40 : D_TAIL_stmtSA 40. Proof. tail_tacSA 40%N. Qed.
Lemma D_TAIL_SA41 : D_TAIL_stmtSA 41. Proof. tail_tacSA 41%N. Qed.
Lemma D_TAIL_SA42 : D_TAIL_stmtSA 42. Proof. tail_tacSA 42%N. Qed.
Lemma D_TAIL_SA43 : D_TAIL_stmtSA 43. Proof. tail_tacSA 43%N. Qed.
Lemma D_TAIL_SA44 : D_TAIL_stmtSA 44. Proof. tail_tacSA 44%N. Qed.
Lemma D_TAIL_SA45 : D_TAIL_stmtSA 45. Proof. tail_tacSA 45%N. Qed.
Lemma D_TAIL_SA46 : D_TAIL_stmtSA 46. Proof. tail_tacSA 46%N. Qed.
Lemma D_TAIL_SA47 : D_TAIL_stmtSA 47. Proof. tail_tacSA 47%N. Qed.
Lemma D_TAIL_SA48 : D_TAIL_stmtSA 48. Proof. tail_tacSA 48%N. Qed.
Lemma D_TAIL_SA49 : D_TAIL_stmtSA 49. Proof. tail_tacSA 49%N. Qed.
Lemma D_TAIL_SA50 : D_TAIL_stmtSA 50. Proof. tail_tacSA 50%N. Qed.
Lemma D_TAIL_SA51 : D_TAIL_stmtSA 51. Proof. tail_tacSA 51%N. Qed.
Lemma D_TAIL_SA52 : D_TAIL_stmtSA 52. Proof. tail_tacSA 52%N. Qed.
Lemma D_TAIL_SA53 : D_TAIL_stmtSA 53. Proof. tail_tacSA 53%N. Qed.
Lemma D_TAIL_SA54 : D_TAIL_stmtSA 54. Proof. tail_tacSA 54%N. Qed.
Lemma D_TAIL_SA55 : D_TAIL_stmtSA 55. Proof. tail_tacSA 55%N. Qed.
Lemma D_TAIL_SA56 : D_TAIL_stmtSA 56. Proof. tail_tacSA 56%N. Qed.
Lemma D_TAIL_SA57 : D_TAIL_stmtSA 57. Proof. tail_tacSA 57%N. Qed.
Lemma D_TAIL_SA58 : D_TAIL_stmtSA 58. Proof. tail_tacSA 58%N. Qed.

 
Lemma D_TAIL_SA : forall k, (k < 59)%N -> D_TAIL_stmtSA k.
Proof.
  intros k Hk.
  destruct (N.eq_dec k 58) as [->|Hn]; [exact D_TAIL_SA58|]. assert (Hk2 : (k < 58)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 57) as [->|Hn]; [exact D_TAIL_SA57|]. assert (Hk2 : (k < 57)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 56) as [->|Hn]; [exact D_TAIL_SA56|]. assert (Hk2 : (k < 56)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 55) as [->|Hn]; [exact D_TAIL_SA55|]. assert (Hk2 : (k < 55)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 54) as [->|Hn]; [exact D_TAIL_SA54|]. assert (Hk2 : (k < 54)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 53) as [->|Hn]; [exact D_TAIL_SA53|]. assert (Hk2 : (k < 53)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 52) as [->|Hn]; [exact D_TAIL_SA52|]. assert (Hk2 : (k < 52)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 51) as [->|Hn]; [exact D_TAIL_SA51|]. assert (Hk2 : (k < 51)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 50) as [->|Hn]; [exact D_TAIL_SA50|]. assert (Hk2 : (k < 50)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 49) as [->|Hn]; [exact D_TAIL_SA49|]. assert (Hk2 : (k < 49)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 48) as [->|Hn]; [exact D_TAIL_SA48|]. assert (Hk2 : (k < 48)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 47) as [->|Hn]; [exact D_TAIL_SA47|]. assert (Hk2 : (k < 47)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 46) as [->|Hn]; [exact D_TAIL_SA46|]. assert (Hk2 : (k < 46)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 45) as [->|Hn]; [exact D_TAIL_SA45|]. assert (Hk2 : (k < 45)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 44) as [->|Hn]; [exact D_TAIL_SA44|]. assert (Hk2 : (k < 44)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 43) as [->|Hn]; [exact D_TAIL_SA43|]. assert (Hk2 : (k < 43)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 42) as [->|Hn]; [exact D_TAIL_SA42|]. assert (Hk2 : (k < 42)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 41) as [->|Hn]; [exact D_TAIL_SA41|]. assert (Hk2 : (k < 41)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 40) as [->|Hn]; [exact D_TAIL_SA40|]. assert (Hk2 : (k < 40)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 39) as [->|Hn]; [exact D_TAIL_SA39|]. assert (Hk2 : (k < 39)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 38) as [->|Hn]; [exact D_TAIL_SA38|]. assert (Hk2 : (k < 38)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 37) as [->|Hn]; [exact D_TAIL_SA37|]. assert (Hk2 : (k < 37)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 36) as [->|Hn]; [exact D_TAIL_SA36|]. assert (Hk2 : (k < 36)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 35) as [->|Hn]; [exact D_TAIL_SA35|]. assert (Hk2 : (k < 35)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 34) as [->|Hn]; [exact D_TAIL_SA34|]. assert (Hk2 : (k < 34)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 33) as [->|Hn]; [exact D_TAIL_SA33|]. assert (Hk2 : (k < 33)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 32) as [->|Hn]; [exact D_TAIL_SA32|]. assert (Hk2 : (k < 32)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 31) as [->|Hn]; [exact D_TAIL_SA31|]. assert (Hk2 : (k < 31)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 30) as [->|Hn]; [exact D_TAIL_SA30|]. assert (Hk2 : (k < 30)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 29) as [->|Hn]; [exact D_TAIL_SA29|]. assert (Hk2 : (k < 29)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 28) as [->|Hn]; [exact D_TAIL_SA28|]. assert (Hk2 : (k < 28)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 27) as [->|Hn]; [exact D_TAIL_SA27|]. assert (Hk2 : (k < 27)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 26) as [->|Hn]; [exact D_TAIL_SA26|]. assert (Hk2 : (k < 26)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 25) as [->|Hn]; [exact D_TAIL_SA25|]. assert (Hk2 : (k < 25)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 24) as [->|Hn]; [exact D_TAIL_SA24|]. assert (Hk2 : (k < 24)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 23) as [->|Hn]; [exact D_TAIL_SA23|]. assert (Hk2 : (k < 23)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 22) as [->|Hn]; [exact D_TAIL_SA22|]. assert (Hk2 : (k < 22)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 21) as [->|Hn]; [exact D_TAIL_SA21|]. assert (Hk2 : (k < 21)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 20) as [->|Hn]; [exact D_TAIL_SA20|]. assert (Hk2 : (k < 20)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 19) as [->|Hn]; [exact D_TAIL_SA19|]. assert (Hk2 : (k < 19)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 18) as [->|Hn]; [exact D_TAIL_SA18|]. assert (Hk2 : (k < 18)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 17) as [->|Hn]; [exact D_TAIL_SA17|]. assert (Hk2 : (k < 17)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 16) as [->|Hn]; [exact D_TAIL_SA16|]. assert (Hk2 : (k < 16)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 15) as [->|Hn]; [exact D_TAIL_SA15|]. assert (Hk2 : (k < 15)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 14) as [->|Hn]; [exact D_TAIL_SA14|]. assert (Hk2 : (k < 14)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 13) as [->|Hn]; [exact D_TAIL_SA13|]. assert (Hk2 : (k < 13)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 12) as [->|Hn]; [exact D_TAIL_SA12|]. assert (Hk2 : (k < 12)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 11) as [->|Hn]; [exact D_TAIL_SA11|]. assert (Hk2 : (k < 11)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 10) as [->|Hn]; [exact D_TAIL_SA10|]. assert (Hk2 : (k < 10)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 9) as [->|Hn]; [exact D_TAIL_SA9|]. assert (Hk2 : (k < 9)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 8) as [->|Hn]; [exact D_TAIL_SA8|]. assert (Hk2 : (k < 8)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 7) as [->|Hn]; [exact D_TAIL_SA7|]. assert (Hk2 : (k < 7)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 6) as [->|Hn]; [exact D_TAIL_SA6|]. assert (Hk2 : (k < 6)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 5) as [->|Hn]; [exact D_TAIL_SA5|]. assert (Hk2 : (k < 5)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 4) as [->|Hn]; [exact D_TAIL_SA4|]. assert (Hk2 : (k < 4)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 3) as [->|Hn]; [exact D_TAIL_SA3|]. assert (Hk2 : (k < 3)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 2) as [->|Hn]; [exact D_TAIL_SA2|]. assert (Hk2 : (k < 2)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 1) as [->|Hn]; [exact D_TAIL_SA1|]. assert (Hk2 : (k < 1)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  assert (E : k = 0%N) by lia. subst k. exact D_TAIL_SA0.
Qed.
