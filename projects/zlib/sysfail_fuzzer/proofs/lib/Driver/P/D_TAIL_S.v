(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg DPSImgFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
Definition S_DTAB : Z := (addr! (AddrPS.f_dsl_step + 0x8c)).

Definition D_TAIL_stmtS (k : N) : Prop :=
  forall (Q : machine_state -> Prop) (ra sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (FR : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
    mem_inv psegsS m ->
    (forall y0 y1 : word, Q (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz 2) y0 y1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                              FR (wz (S_ARM_ENTRY k)) fc None m (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (Z.of_N k)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                     FR (wz S_DTAB) fc None m (seg_rom psegsS)).

Local Ltac tail_tacS kv :=
  unfold D_TAIL_stmtS; intros until m; intros MI K; unfold S_DTAB in *; unfold wz in *;
  zstep;
  let v := eval vm_compute in (Z.land (Z.of_N kv) 255) in change (Z.land (Z.of_N kv) 255) with v;
  zstep; zstep; zstep; let Br := fresh "Br" in (br_t Br; clear Br);
  zstep; zstep; zstep; zstep; zstep; zstep; zstep;
  let e := eval vm_compute in (S_ARM_ENTRY kv) in change (Z_to_bv 64 e) with (Z_to_bv 64 (S_ARM_ENTRY kv));
  apply evt_done; apply K.

Lemma D_TAIL_S0 : D_TAIL_stmtS 0. Proof. tail_tacS 0%N. Qed.
Lemma D_TAIL_S1 : D_TAIL_stmtS 1. Proof. tail_tacS 1%N. Qed.
Lemma D_TAIL_S2 : D_TAIL_stmtS 2. Proof. tail_tacS 2%N. Qed.
Lemma D_TAIL_S3 : D_TAIL_stmtS 3. Proof. tail_tacS 3%N. Qed.
Lemma D_TAIL_S4 : D_TAIL_stmtS 4. Proof. tail_tacS 4%N. Qed.
Lemma D_TAIL_S5 : D_TAIL_stmtS 5. Proof. tail_tacS 5%N. Qed.
Lemma D_TAIL_S6 : D_TAIL_stmtS 6. Proof. tail_tacS 6%N. Qed.
Lemma D_TAIL_S7 : D_TAIL_stmtS 7. Proof. tail_tacS 7%N. Qed.
Lemma D_TAIL_S8 : D_TAIL_stmtS 8. Proof. tail_tacS 8%N. Qed.
Lemma D_TAIL_S9 : D_TAIL_stmtS 9. Proof. tail_tacS 9%N. Qed.
Lemma D_TAIL_S10 : D_TAIL_stmtS 10. Proof. tail_tacS 10%N. Qed.
Lemma D_TAIL_S11 : D_TAIL_stmtS 11. Proof. tail_tacS 11%N. Qed.
Lemma D_TAIL_S12 : D_TAIL_stmtS 12. Proof. tail_tacS 12%N. Qed.
Lemma D_TAIL_S13 : D_TAIL_stmtS 13. Proof. tail_tacS 13%N. Qed.
Lemma D_TAIL_S14 : D_TAIL_stmtS 14. Proof. tail_tacS 14%N. Qed.
Lemma D_TAIL_S15 : D_TAIL_stmtS 15. Proof. tail_tacS 15%N. Qed.
Lemma D_TAIL_S16 : D_TAIL_stmtS 16. Proof. tail_tacS 16%N. Qed.
Lemma D_TAIL_S17 : D_TAIL_stmtS 17. Proof. tail_tacS 17%N. Qed.
Lemma D_TAIL_S18 : D_TAIL_stmtS 18. Proof. tail_tacS 18%N. Qed.
Lemma D_TAIL_S19 : D_TAIL_stmtS 19. Proof. tail_tacS 19%N. Qed.
Lemma D_TAIL_S20 : D_TAIL_stmtS 20. Proof. tail_tacS 20%N. Qed.
Lemma D_TAIL_S21 : D_TAIL_stmtS 21. Proof. tail_tacS 21%N. Qed.
Lemma D_TAIL_S22 : D_TAIL_stmtS 22. Proof. tail_tacS 22%N. Qed.
Lemma D_TAIL_S23 : D_TAIL_stmtS 23. Proof. tail_tacS 23%N. Qed.
Lemma D_TAIL_S24 : D_TAIL_stmtS 24. Proof. tail_tacS 24%N. Qed.
Lemma D_TAIL_S25 : D_TAIL_stmtS 25. Proof. tail_tacS 25%N. Qed.
Lemma D_TAIL_S26 : D_TAIL_stmtS 26. Proof. tail_tacS 26%N. Qed.
Lemma D_TAIL_S27 : D_TAIL_stmtS 27. Proof. tail_tacS 27%N. Qed.
Lemma D_TAIL_S28 : D_TAIL_stmtS 28. Proof. tail_tacS 28%N. Qed.
Lemma D_TAIL_S29 : D_TAIL_stmtS 29. Proof. tail_tacS 29%N. Qed.
Lemma D_TAIL_S30 : D_TAIL_stmtS 30. Proof. tail_tacS 30%N. Qed.
Lemma D_TAIL_S31 : D_TAIL_stmtS 31. Proof. tail_tacS 31%N. Qed.
Lemma D_TAIL_S32 : D_TAIL_stmtS 32. Proof. tail_tacS 32%N. Qed.
Lemma D_TAIL_S33 : D_TAIL_stmtS 33. Proof. tail_tacS 33%N. Qed.
Lemma D_TAIL_S34 : D_TAIL_stmtS 34. Proof. tail_tacS 34%N. Qed.
Lemma D_TAIL_S35 : D_TAIL_stmtS 35. Proof. tail_tacS 35%N. Qed.
Lemma D_TAIL_S36 : D_TAIL_stmtS 36. Proof. tail_tacS 36%N. Qed.
Lemma D_TAIL_S37 : D_TAIL_stmtS 37. Proof. tail_tacS 37%N. Qed.
Lemma D_TAIL_S38 : D_TAIL_stmtS 38. Proof. tail_tacS 38%N. Qed.
Lemma D_TAIL_S39 : D_TAIL_stmtS 39. Proof. tail_tacS 39%N. Qed.
Lemma D_TAIL_S40 : D_TAIL_stmtS 40. Proof. tail_tacS 40%N. Qed.
Lemma D_TAIL_S41 : D_TAIL_stmtS 41. Proof. tail_tacS 41%N. Qed.
Lemma D_TAIL_S42 : D_TAIL_stmtS 42. Proof. tail_tacS 42%N. Qed.
Lemma D_TAIL_S43 : D_TAIL_stmtS 43. Proof. tail_tacS 43%N. Qed.
Lemma D_TAIL_S44 : D_TAIL_stmtS 44. Proof. tail_tacS 44%N. Qed.
Lemma D_TAIL_S45 : D_TAIL_stmtS 45. Proof. tail_tacS 45%N. Qed.
Lemma D_TAIL_S46 : D_TAIL_stmtS 46. Proof. tail_tacS 46%N. Qed.
Lemma D_TAIL_S47 : D_TAIL_stmtS 47. Proof. tail_tacS 47%N. Qed.
Lemma D_TAIL_S48 : D_TAIL_stmtS 48. Proof. tail_tacS 48%N. Qed.
Lemma D_TAIL_S49 : D_TAIL_stmtS 49. Proof. tail_tacS 49%N. Qed.
Lemma D_TAIL_S50 : D_TAIL_stmtS 50. Proof. tail_tacS 50%N. Qed.
Lemma D_TAIL_S51 : D_TAIL_stmtS 51. Proof. tail_tacS 51%N. Qed.
Lemma D_TAIL_S52 : D_TAIL_stmtS 52. Proof. tail_tacS 52%N. Qed.
Lemma D_TAIL_S53 : D_TAIL_stmtS 53. Proof. tail_tacS 53%N. Qed.
Lemma D_TAIL_S54 : D_TAIL_stmtS 54. Proof. tail_tacS 54%N. Qed.
Lemma D_TAIL_S55 : D_TAIL_stmtS 55. Proof. tail_tacS 55%N. Qed.
Lemma D_TAIL_S56 : D_TAIL_stmtS 56. Proof. tail_tacS 56%N. Qed.
Lemma D_TAIL_S57 : D_TAIL_stmtS 57. Proof. tail_tacS 57%N. Qed.
Lemma D_TAIL_S58 : D_TAIL_stmtS 58. Proof. tail_tacS 58%N. Qed.

 
Lemma D_TAIL_S : forall k, (k < 59)%N -> D_TAIL_stmtS k.
Proof.
  intros k Hk.
  destruct (N.eq_dec k 58) as [->|Hn]; [exact D_TAIL_S58|]. assert (Hk2 : (k < 58)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 57) as [->|Hn]; [exact D_TAIL_S57|]. assert (Hk2 : (k < 57)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 56) as [->|Hn]; [exact D_TAIL_S56|]. assert (Hk2 : (k < 56)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 55) as [->|Hn]; [exact D_TAIL_S55|]. assert (Hk2 : (k < 55)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 54) as [->|Hn]; [exact D_TAIL_S54|]. assert (Hk2 : (k < 54)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 53) as [->|Hn]; [exact D_TAIL_S53|]. assert (Hk2 : (k < 53)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 52) as [->|Hn]; [exact D_TAIL_S52|]. assert (Hk2 : (k < 52)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 51) as [->|Hn]; [exact D_TAIL_S51|]. assert (Hk2 : (k < 51)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 50) as [->|Hn]; [exact D_TAIL_S50|]. assert (Hk2 : (k < 50)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 49) as [->|Hn]; [exact D_TAIL_S49|]. assert (Hk2 : (k < 49)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 48) as [->|Hn]; [exact D_TAIL_S48|]. assert (Hk2 : (k < 48)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 47) as [->|Hn]; [exact D_TAIL_S47|]. assert (Hk2 : (k < 47)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 46) as [->|Hn]; [exact D_TAIL_S46|]. assert (Hk2 : (k < 46)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 45) as [->|Hn]; [exact D_TAIL_S45|]. assert (Hk2 : (k < 45)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 44) as [->|Hn]; [exact D_TAIL_S44|]. assert (Hk2 : (k < 44)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 43) as [->|Hn]; [exact D_TAIL_S43|]. assert (Hk2 : (k < 43)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 42) as [->|Hn]; [exact D_TAIL_S42|]. assert (Hk2 : (k < 42)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 41) as [->|Hn]; [exact D_TAIL_S41|]. assert (Hk2 : (k < 41)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 40) as [->|Hn]; [exact D_TAIL_S40|]. assert (Hk2 : (k < 40)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 39) as [->|Hn]; [exact D_TAIL_S39|]. assert (Hk2 : (k < 39)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 38) as [->|Hn]; [exact D_TAIL_S38|]. assert (Hk2 : (k < 38)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 37) as [->|Hn]; [exact D_TAIL_S37|]. assert (Hk2 : (k < 37)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 36) as [->|Hn]; [exact D_TAIL_S36|]. assert (Hk2 : (k < 36)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 35) as [->|Hn]; [exact D_TAIL_S35|]. assert (Hk2 : (k < 35)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 34) as [->|Hn]; [exact D_TAIL_S34|]. assert (Hk2 : (k < 34)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 33) as [->|Hn]; [exact D_TAIL_S33|]. assert (Hk2 : (k < 33)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 32) as [->|Hn]; [exact D_TAIL_S32|]. assert (Hk2 : (k < 32)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 31) as [->|Hn]; [exact D_TAIL_S31|]. assert (Hk2 : (k < 31)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 30) as [->|Hn]; [exact D_TAIL_S30|]. assert (Hk2 : (k < 30)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 29) as [->|Hn]; [exact D_TAIL_S29|]. assert (Hk2 : (k < 29)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 28) as [->|Hn]; [exact D_TAIL_S28|]. assert (Hk2 : (k < 28)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 27) as [->|Hn]; [exact D_TAIL_S27|]. assert (Hk2 : (k < 27)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 26) as [->|Hn]; [exact D_TAIL_S26|]. assert (Hk2 : (k < 26)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 25) as [->|Hn]; [exact D_TAIL_S25|]. assert (Hk2 : (k < 25)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 24) as [->|Hn]; [exact D_TAIL_S24|]. assert (Hk2 : (k < 24)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 23) as [->|Hn]; [exact D_TAIL_S23|]. assert (Hk2 : (k < 23)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 22) as [->|Hn]; [exact D_TAIL_S22|]. assert (Hk2 : (k < 22)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 21) as [->|Hn]; [exact D_TAIL_S21|]. assert (Hk2 : (k < 21)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 20) as [->|Hn]; [exact D_TAIL_S20|]. assert (Hk2 : (k < 20)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 19) as [->|Hn]; [exact D_TAIL_S19|]. assert (Hk2 : (k < 19)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 18) as [->|Hn]; [exact D_TAIL_S18|]. assert (Hk2 : (k < 18)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 17) as [->|Hn]; [exact D_TAIL_S17|]. assert (Hk2 : (k < 17)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 16) as [->|Hn]; [exact D_TAIL_S16|]. assert (Hk2 : (k < 16)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 15) as [->|Hn]; [exact D_TAIL_S15|]. assert (Hk2 : (k < 15)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 14) as [->|Hn]; [exact D_TAIL_S14|]. assert (Hk2 : (k < 14)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 13) as [->|Hn]; [exact D_TAIL_S13|]. assert (Hk2 : (k < 13)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 12) as [->|Hn]; [exact D_TAIL_S12|]. assert (Hk2 : (k < 12)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 11) as [->|Hn]; [exact D_TAIL_S11|]. assert (Hk2 : (k < 11)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 10) as [->|Hn]; [exact D_TAIL_S10|]. assert (Hk2 : (k < 10)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 9) as [->|Hn]; [exact D_TAIL_S9|]. assert (Hk2 : (k < 9)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 8) as [->|Hn]; [exact D_TAIL_S8|]. assert (Hk2 : (k < 8)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 7) as [->|Hn]; [exact D_TAIL_S7|]. assert (Hk2 : (k < 7)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 6) as [->|Hn]; [exact D_TAIL_S6|]. assert (Hk2 : (k < 6)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 5) as [->|Hn]; [exact D_TAIL_S5|]. assert (Hk2 : (k < 5)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 4) as [->|Hn]; [exact D_TAIL_S4|]. assert (Hk2 : (k < 4)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 3) as [->|Hn]; [exact D_TAIL_S3|]. assert (Hk2 : (k < 3)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 2) as [->|Hn]; [exact D_TAIL_S2|]. assert (Hk2 : (k < 2)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 1) as [->|Hn]; [exact D_TAIL_S1|]. assert (Hk2 : (k < 1)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  assert (E : k = 0%N) by lia. subst k. exact D_TAIL_S0.
Qed.
