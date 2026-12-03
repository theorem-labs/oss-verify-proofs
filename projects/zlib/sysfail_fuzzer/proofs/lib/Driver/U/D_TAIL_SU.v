(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
Definition SU_DTAB : Z := (addr! (AddrUS.f_dsl_step + 0x8c)).

Definition D_TAIL_stmtSU (k : N) : Prop :=
  forall (Q : machine_state -> Prop) (ra sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (FR : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
    mem_inv psegsUS m ->
    (forall y0 y1 : word, Q (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz 2) y0 y1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                              FR (wz (SU_ARM_ENTRY k)) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz (Z.of_N k)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                     FR (wz SU_DTAB) fc None m (seg_rom psegsUS)).

Local Ltac tail_tacSU kv :=
  unfold D_TAIL_stmtSU; intros until m; intros MI K; unfold SU_DTAB in *; unfold wz in *;
  zstep;
  let v := eval vm_compute in (Z.land (Z.of_N kv) 255) in change (Z.land (Z.of_N kv) 255) with v;
  zstep; zstep; zstep; let Br := fresh "Br" in (br_t Br; clear Br);
  zstep; zstep; zstep; zstep; zstep; zstep; zstep;
  let e := eval vm_compute in (SU_ARM_ENTRY kv) in change (Z_to_bv 64 e) with (Z_to_bv 64 (SU_ARM_ENTRY kv));
  apply evt_done; apply K.

Lemma D_TAIL_SU0 : D_TAIL_stmtSU 0. Proof. tail_tacSU 0%N. Qed.
Lemma D_TAIL_SU1 : D_TAIL_stmtSU 1. Proof. tail_tacSU 1%N. Qed.
Lemma D_TAIL_SU2 : D_TAIL_stmtSU 2. Proof. tail_tacSU 2%N. Qed.
Lemma D_TAIL_SU3 : D_TAIL_stmtSU 3. Proof. tail_tacSU 3%N. Qed.
Lemma D_TAIL_SU4 : D_TAIL_stmtSU 4. Proof. tail_tacSU 4%N. Qed.
Lemma D_TAIL_SU5 : D_TAIL_stmtSU 5. Proof. tail_tacSU 5%N. Qed.
Lemma D_TAIL_SU6 : D_TAIL_stmtSU 6. Proof. tail_tacSU 6%N. Qed.
Lemma D_TAIL_SU7 : D_TAIL_stmtSU 7. Proof. tail_tacSU 7%N. Qed.
Lemma D_TAIL_SU8 : D_TAIL_stmtSU 8. Proof. tail_tacSU 8%N. Qed.
Lemma D_TAIL_SU9 : D_TAIL_stmtSU 9. Proof. tail_tacSU 9%N. Qed.
Lemma D_TAIL_SU10 : D_TAIL_stmtSU 10. Proof. tail_tacSU 10%N. Qed.
Lemma D_TAIL_SU11 : D_TAIL_stmtSU 11. Proof. tail_tacSU 11%N. Qed.
Lemma D_TAIL_SU12 : D_TAIL_stmtSU 12. Proof. tail_tacSU 12%N. Qed.
Lemma D_TAIL_SU13 : D_TAIL_stmtSU 13. Proof. tail_tacSU 13%N. Qed.
Lemma D_TAIL_SU14 : D_TAIL_stmtSU 14. Proof. tail_tacSU 14%N. Qed.
Lemma D_TAIL_SU15 : D_TAIL_stmtSU 15. Proof. tail_tacSU 15%N. Qed.
Lemma D_TAIL_SU16 : D_TAIL_stmtSU 16. Proof. tail_tacSU 16%N. Qed.
Lemma D_TAIL_SU17 : D_TAIL_stmtSU 17. Proof. tail_tacSU 17%N. Qed.
Lemma D_TAIL_SU18 : D_TAIL_stmtSU 18. Proof. tail_tacSU 18%N. Qed.
Lemma D_TAIL_SU19 : D_TAIL_stmtSU 19. Proof. tail_tacSU 19%N. Qed.
Lemma D_TAIL_SU20 : D_TAIL_stmtSU 20. Proof. tail_tacSU 20%N. Qed.
Lemma D_TAIL_SU21 : D_TAIL_stmtSU 21. Proof. tail_tacSU 21%N. Qed.
Lemma D_TAIL_SU22 : D_TAIL_stmtSU 22. Proof. tail_tacSU 22%N. Qed.
Lemma D_TAIL_SU23 : D_TAIL_stmtSU 23. Proof. tail_tacSU 23%N. Qed.
Lemma D_TAIL_SU24 : D_TAIL_stmtSU 24. Proof. tail_tacSU 24%N. Qed.
Lemma D_TAIL_SU25 : D_TAIL_stmtSU 25. Proof. tail_tacSU 25%N. Qed.
Lemma D_TAIL_SU26 : D_TAIL_stmtSU 26. Proof. tail_tacSU 26%N. Qed.
Lemma D_TAIL_SU27 : D_TAIL_stmtSU 27. Proof. tail_tacSU 27%N. Qed.
Lemma D_TAIL_SU28 : D_TAIL_stmtSU 28. Proof. tail_tacSU 28%N. Qed.
Lemma D_TAIL_SU29 : D_TAIL_stmtSU 29. Proof. tail_tacSU 29%N. Qed.
Lemma D_TAIL_SU30 : D_TAIL_stmtSU 30. Proof. tail_tacSU 30%N. Qed.
Lemma D_TAIL_SU31 : D_TAIL_stmtSU 31. Proof. tail_tacSU 31%N. Qed.
Lemma D_TAIL_SU32 : D_TAIL_stmtSU 32. Proof. tail_tacSU 32%N. Qed.
Lemma D_TAIL_SU33 : D_TAIL_stmtSU 33. Proof. tail_tacSU 33%N. Qed.
Lemma D_TAIL_SU34 : D_TAIL_stmtSU 34. Proof. tail_tacSU 34%N. Qed.
Lemma D_TAIL_SU35 : D_TAIL_stmtSU 35. Proof. tail_tacSU 35%N. Qed.
Lemma D_TAIL_SU36 : D_TAIL_stmtSU 36. Proof. tail_tacSU 36%N. Qed.
Lemma D_TAIL_SU37 : D_TAIL_stmtSU 37. Proof. tail_tacSU 37%N. Qed.
Lemma D_TAIL_SU38 : D_TAIL_stmtSU 38. Proof. tail_tacSU 38%N. Qed.
Lemma D_TAIL_SU39 : D_TAIL_stmtSU 39. Proof. tail_tacSU 39%N. Qed.
Lemma D_TAIL_SU40 : D_TAIL_stmtSU 40. Proof. tail_tacSU 40%N. Qed.
Lemma D_TAIL_SU41 : D_TAIL_stmtSU 41. Proof. tail_tacSU 41%N. Qed.
Lemma D_TAIL_SU42 : D_TAIL_stmtSU 42. Proof. tail_tacSU 42%N. Qed.
Lemma D_TAIL_SU43 : D_TAIL_stmtSU 43. Proof. tail_tacSU 43%N. Qed.
Lemma D_TAIL_SU44 : D_TAIL_stmtSU 44. Proof. tail_tacSU 44%N. Qed.
Lemma D_TAIL_SU45 : D_TAIL_stmtSU 45. Proof. tail_tacSU 45%N. Qed.
Lemma D_TAIL_SU46 : D_TAIL_stmtSU 46. Proof. tail_tacSU 46%N. Qed.
Lemma D_TAIL_SU47 : D_TAIL_stmtSU 47. Proof. tail_tacSU 47%N. Qed.
Lemma D_TAIL_SU48 : D_TAIL_stmtSU 48. Proof. tail_tacSU 48%N. Qed.
Lemma D_TAIL_SU49 : D_TAIL_stmtSU 49. Proof. tail_tacSU 49%N. Qed.
Lemma D_TAIL_SU50 : D_TAIL_stmtSU 50. Proof. tail_tacSU 50%N. Qed.
Lemma D_TAIL_SU51 : D_TAIL_stmtSU 51. Proof. tail_tacSU 51%N. Qed.
Lemma D_TAIL_SU52 : D_TAIL_stmtSU 52. Proof. tail_tacSU 52%N. Qed.
Lemma D_TAIL_SU53 : D_TAIL_stmtSU 53. Proof. tail_tacSU 53%N. Qed.
Lemma D_TAIL_SU54 : D_TAIL_stmtSU 54. Proof. tail_tacSU 54%N. Qed.
Lemma D_TAIL_SU55 : D_TAIL_stmtSU 55. Proof. tail_tacSU 55%N. Qed.
Lemma D_TAIL_SU56 : D_TAIL_stmtSU 56. Proof. tail_tacSU 56%N. Qed.
Lemma D_TAIL_SU57 : D_TAIL_stmtSU 57. Proof. tail_tacSU 57%N. Qed.
Lemma D_TAIL_SU58 : D_TAIL_stmtSU 58. Proof. tail_tacSU 58%N. Qed.

 
Lemma D_TAIL_SU : forall k, (k < 59)%N -> D_TAIL_stmtSU k.
Proof.
  intros k Hk.
  destruct (N.eq_dec k 58) as [->|Hn]; [exact D_TAIL_SU58|]. assert (Hk2 : (k < 58)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 57) as [->|Hn]; [exact D_TAIL_SU57|]. assert (Hk2 : (k < 57)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 56) as [->|Hn]; [exact D_TAIL_SU56|]. assert (Hk2 : (k < 56)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 55) as [->|Hn]; [exact D_TAIL_SU55|]. assert (Hk2 : (k < 55)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 54) as [->|Hn]; [exact D_TAIL_SU54|]. assert (Hk2 : (k < 54)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 53) as [->|Hn]; [exact D_TAIL_SU53|]. assert (Hk2 : (k < 53)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 52) as [->|Hn]; [exact D_TAIL_SU52|]. assert (Hk2 : (k < 52)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 51) as [->|Hn]; [exact D_TAIL_SU51|]. assert (Hk2 : (k < 51)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 50) as [->|Hn]; [exact D_TAIL_SU50|]. assert (Hk2 : (k < 50)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 49) as [->|Hn]; [exact D_TAIL_SU49|]. assert (Hk2 : (k < 49)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 48) as [->|Hn]; [exact D_TAIL_SU48|]. assert (Hk2 : (k < 48)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 47) as [->|Hn]; [exact D_TAIL_SU47|]. assert (Hk2 : (k < 47)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 46) as [->|Hn]; [exact D_TAIL_SU46|]. assert (Hk2 : (k < 46)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 45) as [->|Hn]; [exact D_TAIL_SU45|]. assert (Hk2 : (k < 45)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 44) as [->|Hn]; [exact D_TAIL_SU44|]. assert (Hk2 : (k < 44)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 43) as [->|Hn]; [exact D_TAIL_SU43|]. assert (Hk2 : (k < 43)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 42) as [->|Hn]; [exact D_TAIL_SU42|]. assert (Hk2 : (k < 42)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 41) as [->|Hn]; [exact D_TAIL_SU41|]. assert (Hk2 : (k < 41)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 40) as [->|Hn]; [exact D_TAIL_SU40|]. assert (Hk2 : (k < 40)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 39) as [->|Hn]; [exact D_TAIL_SU39|]. assert (Hk2 : (k < 39)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 38) as [->|Hn]; [exact D_TAIL_SU38|]. assert (Hk2 : (k < 38)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 37) as [->|Hn]; [exact D_TAIL_SU37|]. assert (Hk2 : (k < 37)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 36) as [->|Hn]; [exact D_TAIL_SU36|]. assert (Hk2 : (k < 36)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 35) as [->|Hn]; [exact D_TAIL_SU35|]. assert (Hk2 : (k < 35)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 34) as [->|Hn]; [exact D_TAIL_SU34|]. assert (Hk2 : (k < 34)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 33) as [->|Hn]; [exact D_TAIL_SU33|]. assert (Hk2 : (k < 33)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 32) as [->|Hn]; [exact D_TAIL_SU32|]. assert (Hk2 : (k < 32)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 31) as [->|Hn]; [exact D_TAIL_SU31|]. assert (Hk2 : (k < 31)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 30) as [->|Hn]; [exact D_TAIL_SU30|]. assert (Hk2 : (k < 30)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 29) as [->|Hn]; [exact D_TAIL_SU29|]. assert (Hk2 : (k < 29)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 28) as [->|Hn]; [exact D_TAIL_SU28|]. assert (Hk2 : (k < 28)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 27) as [->|Hn]; [exact D_TAIL_SU27|]. assert (Hk2 : (k < 27)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 26) as [->|Hn]; [exact D_TAIL_SU26|]. assert (Hk2 : (k < 26)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 25) as [->|Hn]; [exact D_TAIL_SU25|]. assert (Hk2 : (k < 25)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 24) as [->|Hn]; [exact D_TAIL_SU24|]. assert (Hk2 : (k < 24)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 23) as [->|Hn]; [exact D_TAIL_SU23|]. assert (Hk2 : (k < 23)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 22) as [->|Hn]; [exact D_TAIL_SU22|]. assert (Hk2 : (k < 22)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 21) as [->|Hn]; [exact D_TAIL_SU21|]. assert (Hk2 : (k < 21)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 20) as [->|Hn]; [exact D_TAIL_SU20|]. assert (Hk2 : (k < 20)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 19) as [->|Hn]; [exact D_TAIL_SU19|]. assert (Hk2 : (k < 19)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 18) as [->|Hn]; [exact D_TAIL_SU18|]. assert (Hk2 : (k < 18)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 17) as [->|Hn]; [exact D_TAIL_SU17|]. assert (Hk2 : (k < 17)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 16) as [->|Hn]; [exact D_TAIL_SU16|]. assert (Hk2 : (k < 16)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 15) as [->|Hn]; [exact D_TAIL_SU15|]. assert (Hk2 : (k < 15)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 14) as [->|Hn]; [exact D_TAIL_SU14|]. assert (Hk2 : (k < 14)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 13) as [->|Hn]; [exact D_TAIL_SU13|]. assert (Hk2 : (k < 13)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 12) as [->|Hn]; [exact D_TAIL_SU12|]. assert (Hk2 : (k < 12)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 11) as [->|Hn]; [exact D_TAIL_SU11|]. assert (Hk2 : (k < 11)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 10) as [->|Hn]; [exact D_TAIL_SU10|]. assert (Hk2 : (k < 10)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 9) as [->|Hn]; [exact D_TAIL_SU9|]. assert (Hk2 : (k < 9)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 8) as [->|Hn]; [exact D_TAIL_SU8|]. assert (Hk2 : (k < 8)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 7) as [->|Hn]; [exact D_TAIL_SU7|]. assert (Hk2 : (k < 7)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 6) as [->|Hn]; [exact D_TAIL_SU6|]. assert (Hk2 : (k < 6)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 5) as [->|Hn]; [exact D_TAIL_SU5|]. assert (Hk2 : (k < 5)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 4) as [->|Hn]; [exact D_TAIL_SU4|]. assert (Hk2 : (k < 4)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 3) as [->|Hn]; [exact D_TAIL_SU3|]. assert (Hk2 : (k < 3)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 2) as [->|Hn]; [exact D_TAIL_SU2|]. assert (Hk2 : (k < 2)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 1) as [->|Hn]; [exact D_TAIL_SU1|]. assert (Hk2 : (k < 1)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  assert (E : k = 0%N) by lia. subst k. exact D_TAIL_SU0.
Qed.
