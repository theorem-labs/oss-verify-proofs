(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg DAUSImgFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
Definition SAU_DTAB : Z := (addr! (AddrAUS.f_dsl_step + 0x2e0)).

Definition D_TAIL_stmtSAU (k : N) : Prop :=
  forall (Q : machine_state -> Prop) (RNG : footprint)
         (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (FR : bvmap 5 word) (fc : bv 32) (m : word -> option byte),
    mem_inv psegsAUS m ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (forall y0 y1 : word, Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 y0 y1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz 2) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                              FR (wz (SAU_ARM_ENTRY k)) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz (Z.of_N k)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (wz SAU_DTAB) fc None m (seg_rom psegsAUS)).

Local Ltac tail_tacSAU kv :=
  unfold D_TAIL_stmtSAU; intros until m; intros MI RIMG K; unfold SAU_DTAB in *; unfold wz in *;
  zstep;
  let v := eval vm_compute in (Z.land (Z.of_N kv) 255) in change (Z.land (Z.of_N kv) 255) with v;
  zstep; zstep; zstep; let Br := fresh "Br" in (brF_t Br; clear Br);
  zstep; zstep; zstep; zstep; zstep; zstep; zstep;
  let e := eval vm_compute in (SAU_ARM_ENTRY kv) in change (Z_to_bv 64 e) with (Z_to_bv 64 (SAU_ARM_ENTRY kv));
  apply evtF_done; apply K.

Lemma D_TAIL_SAU0 : D_TAIL_stmtSAU 0. Proof. tail_tacSAU 0%N. Qed.
Lemma D_TAIL_SAU1 : D_TAIL_stmtSAU 1. Proof. tail_tacSAU 1%N. Qed.
Lemma D_TAIL_SAU2 : D_TAIL_stmtSAU 2. Proof. tail_tacSAU 2%N. Qed.
Lemma D_TAIL_SAU3 : D_TAIL_stmtSAU 3. Proof. tail_tacSAU 3%N. Qed.
Lemma D_TAIL_SAU4 : D_TAIL_stmtSAU 4. Proof. tail_tacSAU 4%N. Qed.
Lemma D_TAIL_SAU5 : D_TAIL_stmtSAU 5. Proof. tail_tacSAU 5%N. Qed.
Lemma D_TAIL_SAU6 : D_TAIL_stmtSAU 6. Proof. tail_tacSAU 6%N. Qed.
Lemma D_TAIL_SAU7 : D_TAIL_stmtSAU 7. Proof. tail_tacSAU 7%N. Qed.
Lemma D_TAIL_SAU8 : D_TAIL_stmtSAU 8. Proof. tail_tacSAU 8%N. Qed.
Lemma D_TAIL_SAU9 : D_TAIL_stmtSAU 9. Proof. tail_tacSAU 9%N. Qed.
Lemma D_TAIL_SAU10 : D_TAIL_stmtSAU 10. Proof. tail_tacSAU 10%N. Qed.
Lemma D_TAIL_SAU11 : D_TAIL_stmtSAU 11. Proof. tail_tacSAU 11%N. Qed.
Lemma D_TAIL_SAU12 : D_TAIL_stmtSAU 12. Proof. tail_tacSAU 12%N. Qed.
Lemma D_TAIL_SAU13 : D_TAIL_stmtSAU 13. Proof. tail_tacSAU 13%N. Qed.
Lemma D_TAIL_SAU14 : D_TAIL_stmtSAU 14. Proof. tail_tacSAU 14%N. Qed.
Lemma D_TAIL_SAU15 : D_TAIL_stmtSAU 15. Proof. tail_tacSAU 15%N. Qed.
Lemma D_TAIL_SAU16 : D_TAIL_stmtSAU 16. Proof. tail_tacSAU 16%N. Qed.
Lemma D_TAIL_SAU17 : D_TAIL_stmtSAU 17. Proof. tail_tacSAU 17%N. Qed.
Lemma D_TAIL_SAU18 : D_TAIL_stmtSAU 18. Proof. tail_tacSAU 18%N. Qed.
Lemma D_TAIL_SAU19 : D_TAIL_stmtSAU 19. Proof. tail_tacSAU 19%N. Qed.
Lemma D_TAIL_SAU20 : D_TAIL_stmtSAU 20. Proof. tail_tacSAU 20%N. Qed.
Lemma D_TAIL_SAU21 : D_TAIL_stmtSAU 21. Proof. tail_tacSAU 21%N. Qed.
Lemma D_TAIL_SAU22 : D_TAIL_stmtSAU 22. Proof. tail_tacSAU 22%N. Qed.
Lemma D_TAIL_SAU23 : D_TAIL_stmtSAU 23. Proof. tail_tacSAU 23%N. Qed.
Lemma D_TAIL_SAU24 : D_TAIL_stmtSAU 24. Proof. tail_tacSAU 24%N. Qed.
Lemma D_TAIL_SAU25 : D_TAIL_stmtSAU 25. Proof. tail_tacSAU 25%N. Qed.
Lemma D_TAIL_SAU26 : D_TAIL_stmtSAU 26. Proof. tail_tacSAU 26%N. Qed.
Lemma D_TAIL_SAU27 : D_TAIL_stmtSAU 27. Proof. tail_tacSAU 27%N. Qed.
Lemma D_TAIL_SAU28 : D_TAIL_stmtSAU 28. Proof. tail_tacSAU 28%N. Qed.
Lemma D_TAIL_SAU29 : D_TAIL_stmtSAU 29. Proof. tail_tacSAU 29%N. Qed.
Lemma D_TAIL_SAU30 : D_TAIL_stmtSAU 30. Proof. tail_tacSAU 30%N. Qed.
Lemma D_TAIL_SAU31 : D_TAIL_stmtSAU 31. Proof. tail_tacSAU 31%N. Qed.
Lemma D_TAIL_SAU32 : D_TAIL_stmtSAU 32. Proof. tail_tacSAU 32%N. Qed.
Lemma D_TAIL_SAU33 : D_TAIL_stmtSAU 33. Proof. tail_tacSAU 33%N. Qed.
Lemma D_TAIL_SAU34 : D_TAIL_stmtSAU 34. Proof. tail_tacSAU 34%N. Qed.
Lemma D_TAIL_SAU35 : D_TAIL_stmtSAU 35. Proof. tail_tacSAU 35%N. Qed.
Lemma D_TAIL_SAU36 : D_TAIL_stmtSAU 36. Proof. tail_tacSAU 36%N. Qed.
Lemma D_TAIL_SAU37 : D_TAIL_stmtSAU 37. Proof. tail_tacSAU 37%N. Qed.
Lemma D_TAIL_SAU38 : D_TAIL_stmtSAU 38. Proof. tail_tacSAU 38%N. Qed.
Lemma D_TAIL_SAU39 : D_TAIL_stmtSAU 39. Proof. tail_tacSAU 39%N. Qed.
Lemma D_TAIL_SAU40 : D_TAIL_stmtSAU 40. Proof. tail_tacSAU 40%N. Qed.
Lemma D_TAIL_SAU41 : D_TAIL_stmtSAU 41. Proof. tail_tacSAU 41%N. Qed.
Lemma D_TAIL_SAU42 : D_TAIL_stmtSAU 42. Proof. tail_tacSAU 42%N. Qed.
Lemma D_TAIL_SAU43 : D_TAIL_stmtSAU 43. Proof. tail_tacSAU 43%N. Qed.
Lemma D_TAIL_SAU44 : D_TAIL_stmtSAU 44. Proof. tail_tacSAU 44%N. Qed.
Lemma D_TAIL_SAU45 : D_TAIL_stmtSAU 45. Proof. tail_tacSAU 45%N. Qed.
Lemma D_TAIL_SAU46 : D_TAIL_stmtSAU 46. Proof. tail_tacSAU 46%N. Qed.
Lemma D_TAIL_SAU47 : D_TAIL_stmtSAU 47. Proof. tail_tacSAU 47%N. Qed.
Lemma D_TAIL_SAU48 : D_TAIL_stmtSAU 48. Proof. tail_tacSAU 48%N. Qed.
Lemma D_TAIL_SAU49 : D_TAIL_stmtSAU 49. Proof. tail_tacSAU 49%N. Qed.
Lemma D_TAIL_SAU50 : D_TAIL_stmtSAU 50. Proof. tail_tacSAU 50%N. Qed.
Lemma D_TAIL_SAU51 : D_TAIL_stmtSAU 51. Proof. tail_tacSAU 51%N. Qed.
Lemma D_TAIL_SAU52 : D_TAIL_stmtSAU 52. Proof. tail_tacSAU 52%N. Qed.
Lemma D_TAIL_SAU53 : D_TAIL_stmtSAU 53. Proof. tail_tacSAU 53%N. Qed.
Lemma D_TAIL_SAU54 : D_TAIL_stmtSAU 54. Proof. tail_tacSAU 54%N. Qed.
Lemma D_TAIL_SAU55 : D_TAIL_stmtSAU 55. Proof. tail_tacSAU 55%N. Qed.
Lemma D_TAIL_SAU56 : D_TAIL_stmtSAU 56. Proof. tail_tacSAU 56%N. Qed.
Lemma D_TAIL_SAU57 : D_TAIL_stmtSAU 57. Proof. tail_tacSAU 57%N. Qed.
Lemma D_TAIL_SAU58 : D_TAIL_stmtSAU 58. Proof. tail_tacSAU 58%N. Qed.

 
Lemma D_TAIL_SAU : forall k, (k < 59)%N -> D_TAIL_stmtSAU k.
Proof.
  intros k Hk.
  destruct (N.eq_dec k 58) as [->|Hn]; [exact D_TAIL_SAU58|]. assert (Hk2 : (k < 58)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 57) as [->|Hn]; [exact D_TAIL_SAU57|]. assert (Hk2 : (k < 57)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 56) as [->|Hn]; [exact D_TAIL_SAU56|]. assert (Hk2 : (k < 56)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 55) as [->|Hn]; [exact D_TAIL_SAU55|]. assert (Hk2 : (k < 55)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 54) as [->|Hn]; [exact D_TAIL_SAU54|]. assert (Hk2 : (k < 54)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 53) as [->|Hn]; [exact D_TAIL_SAU53|]. assert (Hk2 : (k < 53)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 52) as [->|Hn]; [exact D_TAIL_SAU52|]. assert (Hk2 : (k < 52)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 51) as [->|Hn]; [exact D_TAIL_SAU51|]. assert (Hk2 : (k < 51)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 50) as [->|Hn]; [exact D_TAIL_SAU50|]. assert (Hk2 : (k < 50)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 49) as [->|Hn]; [exact D_TAIL_SAU49|]. assert (Hk2 : (k < 49)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 48) as [->|Hn]; [exact D_TAIL_SAU48|]. assert (Hk2 : (k < 48)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 47) as [->|Hn]; [exact D_TAIL_SAU47|]. assert (Hk2 : (k < 47)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 46) as [->|Hn]; [exact D_TAIL_SAU46|]. assert (Hk2 : (k < 46)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 45) as [->|Hn]; [exact D_TAIL_SAU45|]. assert (Hk2 : (k < 45)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 44) as [->|Hn]; [exact D_TAIL_SAU44|]. assert (Hk2 : (k < 44)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 43) as [->|Hn]; [exact D_TAIL_SAU43|]. assert (Hk2 : (k < 43)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 42) as [->|Hn]; [exact D_TAIL_SAU42|]. assert (Hk2 : (k < 42)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 41) as [->|Hn]; [exact D_TAIL_SAU41|]. assert (Hk2 : (k < 41)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 40) as [->|Hn]; [exact D_TAIL_SAU40|]. assert (Hk2 : (k < 40)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 39) as [->|Hn]; [exact D_TAIL_SAU39|]. assert (Hk2 : (k < 39)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 38) as [->|Hn]; [exact D_TAIL_SAU38|]. assert (Hk2 : (k < 38)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 37) as [->|Hn]; [exact D_TAIL_SAU37|]. assert (Hk2 : (k < 37)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 36) as [->|Hn]; [exact D_TAIL_SAU36|]. assert (Hk2 : (k < 36)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 35) as [->|Hn]; [exact D_TAIL_SAU35|]. assert (Hk2 : (k < 35)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 34) as [->|Hn]; [exact D_TAIL_SAU34|]. assert (Hk2 : (k < 34)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 33) as [->|Hn]; [exact D_TAIL_SAU33|]. assert (Hk2 : (k < 33)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 32) as [->|Hn]; [exact D_TAIL_SAU32|]. assert (Hk2 : (k < 32)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 31) as [->|Hn]; [exact D_TAIL_SAU31|]. assert (Hk2 : (k < 31)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 30) as [->|Hn]; [exact D_TAIL_SAU30|]. assert (Hk2 : (k < 30)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 29) as [->|Hn]; [exact D_TAIL_SAU29|]. assert (Hk2 : (k < 29)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 28) as [->|Hn]; [exact D_TAIL_SAU28|]. assert (Hk2 : (k < 28)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 27) as [->|Hn]; [exact D_TAIL_SAU27|]. assert (Hk2 : (k < 27)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 26) as [->|Hn]; [exact D_TAIL_SAU26|]. assert (Hk2 : (k < 26)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 25) as [->|Hn]; [exact D_TAIL_SAU25|]. assert (Hk2 : (k < 25)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 24) as [->|Hn]; [exact D_TAIL_SAU24|]. assert (Hk2 : (k < 24)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 23) as [->|Hn]; [exact D_TAIL_SAU23|]. assert (Hk2 : (k < 23)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 22) as [->|Hn]; [exact D_TAIL_SAU22|]. assert (Hk2 : (k < 22)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 21) as [->|Hn]; [exact D_TAIL_SAU21|]. assert (Hk2 : (k < 21)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 20) as [->|Hn]; [exact D_TAIL_SAU20|]. assert (Hk2 : (k < 20)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 19) as [->|Hn]; [exact D_TAIL_SAU19|]. assert (Hk2 : (k < 19)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 18) as [->|Hn]; [exact D_TAIL_SAU18|]. assert (Hk2 : (k < 18)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 17) as [->|Hn]; [exact D_TAIL_SAU17|]. assert (Hk2 : (k < 17)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 16) as [->|Hn]; [exact D_TAIL_SAU16|]. assert (Hk2 : (k < 16)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 15) as [->|Hn]; [exact D_TAIL_SAU15|]. assert (Hk2 : (k < 15)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 14) as [->|Hn]; [exact D_TAIL_SAU14|]. assert (Hk2 : (k < 14)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 13) as [->|Hn]; [exact D_TAIL_SAU13|]. assert (Hk2 : (k < 13)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 12) as [->|Hn]; [exact D_TAIL_SAU12|]. assert (Hk2 : (k < 12)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 11) as [->|Hn]; [exact D_TAIL_SAU11|]. assert (Hk2 : (k < 11)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 10) as [->|Hn]; [exact D_TAIL_SAU10|]. assert (Hk2 : (k < 10)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 9) as [->|Hn]; [exact D_TAIL_SAU9|]. assert (Hk2 : (k < 9)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 8) as [->|Hn]; [exact D_TAIL_SAU8|]. assert (Hk2 : (k < 8)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 7) as [->|Hn]; [exact D_TAIL_SAU7|]. assert (Hk2 : (k < 7)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 6) as [->|Hn]; [exact D_TAIL_SAU6|]. assert (Hk2 : (k < 6)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 5) as [->|Hn]; [exact D_TAIL_SAU5|]. assert (Hk2 : (k < 5)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 4) as [->|Hn]; [exact D_TAIL_SAU4|]. assert (Hk2 : (k < 4)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 3) as [->|Hn]; [exact D_TAIL_SAU3|]. assert (Hk2 : (k < 3)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 2) as [->|Hn]; [exact D_TAIL_SAU2|]. assert (Hk2 : (k < 2)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  destruct (N.eq_dec k 1) as [->|Hn]; [exact D_TAIL_SAU1|]. assert (Hk2 : (k < 1)%N) by lia. clear Hk Hn. rename Hk2 into Hk.
  assert (E : k = 0%N) by lia. subst k. exact D_TAIL_SAU0.
Qed.
