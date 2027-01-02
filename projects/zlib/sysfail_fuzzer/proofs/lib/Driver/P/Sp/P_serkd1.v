(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslLemmas.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZApiMisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr InitMem SysStep RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface ZRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import ZtRepP ZtHrepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_zmisc P_seru32 P_serstr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ser_rawz_raw_S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_zmsgstr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_serkKT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DslSpec Require ZSerPub.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

 
Local Lemma fnv_step_rangeL : forall h b, 0 <= fnv_step h b < 2^64.
Proof. intros h b. rewrite fnv_step_spec. unfold two64. apply Z.mod_pos_bound. lia. Qed.
Local Lemma fnv_fold_rangeL : forall l h, 0 <= h < 2^64 -> 0 <= fnv_fold h l < 2^64.
Proof. induction l as [|b l IH]; intros h Hh; [exact Hh|]. cbn [fnv_fold fold_left]. apply IH. apply fnv_step_rangeL. Qed.
Local Lemma fnv64_rangeL : forall l, 0 <= fnv64 l < 2^64.
Proof. intros l. unfold fnv64. apply fnv_fold_rangeL. unfold fnv_basis. lia. Qed.



Lemma pkd_tag : forall (A : Z) (s : list Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  A mod 8 = 0 -> 0 < A -> A + 24 <= 2^64 -> mem_inv psegsS m -> pscellsS m A s ->
  evt psegsS (ptag_post x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 A) x9 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
               x24 x25 x26 x27 x28 x29 x30 x31 F fc (addr! (AddrPS.f_dsl_serialize + 0x30c)) A s [68] m)
    (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 A) x9 (Z_to_bv 64 (zlength (firstn (Z.to_nat 4194304) s)))
             (Z_to_bv 64 (zlength (firstn (Z.to_nat 4194304) s) ≫ 22)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
             x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 (addr! (AddrPS.f_dsl_serialize + 0xf4))) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros A8 A0 AB MI SC. unfold pscellsS in SC.
  assert (ACL : 0 <= zlength (firstn (Z.to_nat 4194304) s) <= 4194304) by (unfold zlength; rewrite length_firstn; lia).
  pose proof (fnv64_rangeL (firstn (Z.to_nat 4194304) s)) as RH.
  destruct (exist (fun a => a = firstn (Z.to_nat 4194304) s) _ eq_refl) as [acc EACC]. rewrite <- EACC in SC, ACL, RH |- *.
  pose proof (munch_refl [(A, A + 20)] m) as MU0. pose proof (wmono_refl psegsS m) as WM0.
   
  zstep.
  destruct (Z.eq_dec (zlength acc) 4194304) as [CEQ|CL].
  - br_f_by B1 sh22. try clear B1.
     
    zstep. zstep. zstep.
    apply evt_done. do 4 eexists. split; [reflexivity|].
    split; [exact MU0|]. split; [exact WM0|]. split; [exact MI|]. pbyte_cap s acc 68 EACC.
  - br_t_by B1 sh22. try clear B1.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. do 4 eexists. split; [reflexivity|].
    split; [exact MU0|]. split; [exact WM0|]. split; [exact MI|]. pbyte_fold s acc 68 EACC ltac:(reflexivity).
Qed.

 
Local Ltac psc_assoc :=
  unfold pscellsS; match goal with H : rw_cells psegsS _ _ [C8 (Z_to_bv 64 (fnv64 _)); _; _] |- _ =>
    rewrite <- ?app_assoc in H; exact H end.

Section PKD1.
  Context {rc : runConstT}.

  

  Lemma pkd_fb : forall (Q : machine_state -> Prop) (SPF lo A pv n S : Z) (z : zstrm) (s : list Z) (m0 m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (r1 r5 r6 r7 r10 r11 r12 r13 r14 r15 r16 r17 r18 r28 r29 r30 r31 : word) (j4 : list byte),
    mem_inv psegsS m -> stk psegsS m lo (SPF + -64) -> ATOP <= lo -> lo + 16384 + 80 <= SPF -> SPF mod 16 = 0 -> SPF + 1232 <= 2^47 ->
    A mod 8 = 0 -> SPF <= A -> A + 20 <= SPF + 480 ->
    pscellsS m A (s ++ DslState.ser_tag 68 ++ DslState.ser_u32 n ++ DslState.ser_u64 (zs_total_in z)
                 ++ DslState.ser_u64 (zs_total_out z) ++ DslState.ser_u64 (zs_adler z)) ->
    rw_cells psegsS m (SPF + -64) [C4 z64; CB 4 j4; C4 z64; C4 z64; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
    0 < pv -> pv mod 8 = 0 -> pv + 112 <= lo -> zsrep m0 pv S z ->
    munch [(lo, SPF); (A, A + 20)] m0 m -> wmono psegsS m0 m ->
    (forall (m' : mem) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word) (j4 : list byte),
       mem_inv psegsS m' -> stk psegsS m' lo (SPF + -64) ->
       rw_cells psegsS m' (SPF + -64) [C4 z64; CB 4 j4; C4 z64; C4 z64; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
       pscellsS m' A (s ++ ZSerPub.ser_zhead 68 n z) -> munch [(lo, SPF); (A, A + 20)] m0 m' -> wmono psegsS m0 m' ->
       evt psegsS Q
         (MS (mkR y1 (Z_to_bv 64 (SPF + -64)) x3 x4 y5 y6 y7 (Z_to_bv 64 A) (Z_to_bv 64 pv)
                  y10 y11 y12 y13 y14 y15 y16 y17 y18 x19 x20
                  x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
             F (Z_to_bv 64 (addr! (AddrPS.f_dsl_serialize + 0x394))) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR r1 (Z_to_bv 64 (SPF + -64)) x3 x4 r5 r6 r7 (Z_to_bv 64 A) (Z_to_bv 64 pv) r10 r11 r12 r13 r14 r15 r16 r17
               r18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r28 r29 r30 r31)
          F (Z_to_bv 64 (addr! (AddrPS.f_dsl_serialize + 0x36c))) fc None m (seg_rom psegsS)).
  Proof.
    intros until j4. intros MI ST CE LOSP A16 SPH A8 ASP AV SC FR P0 P8 PVLO ZS MUA WMA K.
    unfold pscellsS in SC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (AL64 : (SPF + -64) mod 16 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    assert (A0 : 0 < A) by lia. assert (AB64 : A + 24 <= 2^64) by lia.
    destruct ZS as (Z_st & Z_za & Z_zf & Z_op & Z_ti & Z_to & Z_dt & Z_ad & (ma & ZMA & Z_msg) & (ni & ai & no & ao & rs & Z_ni & Z_ai & Z_no & Z_ao & Z_rs)
                    & ZR_ti & ZR_to & ZR_ad & ZR_dt).
    pxkd m0 m MUA WMA.
    assert (MAR : 0 <= ma < lo).
    { destruct (Z.eq_dec ma 0) as [->|NM]; [lia|].
      pose proof (zmsgPr2_str m _ ma MI ZMA NM) as (_ & _ & _ & _ & EPR & _). lia. }
     
    zstep. zstep. zstep. zstep. pu32d (SPF + -64) 0x37c. zstep. zstep. zstep. pu32d (SPF + -64) 0x388. pi64fd (zs_data_type z).
     
    zstep. zstep. zstep.
    match goal with MIc : mem_inv psegsS ?mc |- _ =>
    eapply evt_cut;
    [ eapply (p_dsl_ser_str_spec (SPF + -64) lo A ma _ (to_bytes (zmsg (zs_msg z))) (to_bytes (zmsg_slackP_r2 (zs_msg z))) mc);
      [exact MIc| eassumption| lia| exact AL64| reflexivity| exact A8| exact A0| exact AB64| lia| psc_exactd| lia| ] | ] end.
    { intros PN.
      match goal with MIc : mem_inv psegsS ?mc |- bytes_at psegsS ?mc _ _ /\ _ =>
        destruct (zmsgPr2_str mc (zs_msg z) ma MIc ZMA PN) as (ESTR & ENONUL & ESL & ELEN & EPR & EFB) end.
      split; [exact ESTR|]. split; [exact ENONUL|]. rewrite ESL.
      split; [pose proof (Z.mod_pos_bound (- (ma + Z.of_nat (length (to_bytes (zmsg (zs_msg z)))) + 1)) 8 ltac:(lia)); cbn; lia|].
      split; [lia| left; lia]. }
    intros msg' POm.
    destruct POm as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & mqm & -> & MUm & WMm & MIm & STm & SCm).
    unfold pscellsS in SCm. rewrite (pmsg_fold mqm z ma MIm ZMA) in SCm.
    rewrite (ret_pc_even (addr! (AddrPS.f_dsl_serialize + 0x394))) by (cbn; lia).
    match type of MUm with munch _ ?mo _ => pxkd mo mqm MUm WMm end. pmaccd MUm WMm.
    match goal with H : rw_cells psegsS _ (SPF + -64) _ |- _ => rename H into FR1 end.
    eapply K; [eassumption| eassumption| exact FR1| | eassumption| eassumption].
    unfold pscellsS, ZSerPub.ser_zhead. rewrite <- !app_assoc in SCm. exact SCm.
  Qed.

  

  Lemma pkd_fa : forall (Q : machine_state -> Prop) (SPF lo A pv n S : Z) (z : zstrm) (s : list Z) (m0 m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (r1 r5 r6 r7 r10 r11 r12 r13 r14 r15 r16 r17 r18 r28 r29 r30 r31 : word) (j4 : list byte),
    mem_inv psegsS m -> stk psegsS m lo (SPF + -64) -> ATOP <= lo -> lo + 16384 + 80 <= SPF -> SPF mod 16 = 0 -> SPF + 1232 <= 2^47 ->
    A mod 8 = 0 -> SPF <= A -> A + 20 <= SPF + 480 ->
    pscellsS m A (s ++ DslState.ser_tag 68 ++ DslState.ser_u32 n) ->
    rw_cells psegsS m (SPF + -64) [C4 z64; CB 4 j4; C4 z64; C4 z64; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
    0 < pv -> pv mod 8 = 0 -> pv + 112 <= lo -> zsrep m0 pv S z ->
    munch [(lo, SPF); (A, A + 20)] m0 m -> wmono psegsS m0 m ->
    (forall (m' : mem) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word) (j4 : list byte),
       mem_inv psegsS m' -> stk psegsS m' lo (SPF + -64) ->
       rw_cells psegsS m' (SPF + -64) [C4 z64; CB 4 j4; C4 z64; C4 z64; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
       pscellsS m' A (s ++ ZSerPub.ser_zhead 68 n z) -> munch [(lo, SPF); (A, A + 20)] m0 m' -> wmono psegsS m0 m' ->
       evt psegsS Q
         (MS (mkR y1 (Z_to_bv 64 (SPF + -64)) x3 x4 y5 y6 y7 (Z_to_bv 64 A) (Z_to_bv 64 pv)
                  y10 y11 y12 y13 y14 y15 y16 y17 y18 x19 x20
                  x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
             F (Z_to_bv 64 (addr! (AddrPS.f_dsl_serialize + 0x394))) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR r1 (Z_to_bv 64 (SPF + -64)) x3 x4 r5 r6 r7 (Z_to_bv 64 A) (Z_to_bv 64 pv) r10 r11 r12 r13 r14 r15 r16 r17
               r18 x19 x20 x21 x22 x23 x24 x25 x26 x27 r28 r29 r30 r31)
          F (Z_to_bv 64 (addr! (AddrPS.f_dsl_serialize + 0x318))) fc None m (seg_rom psegsS)).
  Proof.
    intros until j4. intros MI ST CE LOSP A16 SPH A8 ASP AV SC FR P0 P8 PVLO ZS MUA WMA K.
    unfold pscellsS in SC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (AL64 : (SPF + -64) mod 16 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    assert (A0 : 0 < A) by lia. assert (AB64 : A + 24 <= 2^64) by lia.
    pose proof ZS as ZS0.
    destruct ZS as (Z_st & Z_za & Z_zf & Z_op & Z_ti & Z_to & Z_dt & Z_ad & (ma & ZMA & Z_msg) & (ni & ai & no & ao & rs & Z_ni & Z_ai & Z_no & Z_ao & Z_rs)
                    & ZR_ti & ZR_to & ZR_ad & ZR_dt).
    pxkd m0 m MUA WMA.
     
    zstep. zstep. zstep. zstep. pu32d (SPF + -64) 0x328. zstep. zstep. zstep. pu32d (SPF + -64) 0x334. pu64fd (zs_total_in z).
    zstep. zstep. zstep. zstep. pu32d (SPF + -64) 0x344. zstep. zstep. zstep. pu32d (SPF + -64) 0x350. pu64fd (zs_total_out z).
    zstep. zstep. zstep. zstep. pu32d (SPF + -64) 0x360. zstep. zstep. zstep. pu32d (SPF + -64) 0x36c. pu64fd (zs_adler z).
    eapply pkd_fb; first [eassumption| psc_assoc| exact ZS0| exact K].
  Qed.

  Lemma pkd_s1 : forall (Q : machine_state -> Prop) (SPF lo A pv n S : Z) (z : zstrm) (s : list Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsS m -> stk psegsS m lo SPF -> ATOP <= lo -> lo + 16384 + 80 <= SPF -> SPF mod 16 = 0 -> SPF + 1232 <= 2^47 ->
    bv_unsigned x1 mod 2 = 0 ->
    A mod 8 = 0 -> SPF <= A -> A + 20 <= SPF + 480 -> pscellsS m A s ->
    0 < pv -> pv mod 8 = 0 -> pv + 112 <= lo -> zsrep m pv S z -> 0 <= n < 2^64 ->
    (forall (m' : mem) (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word) (j4 : list byte),
       mem_inv psegsS m' -> stk psegsS m' lo (SPF + -64) ->
       rw_cells psegsS m' (SPF + -64) [C4 z64; CB 4 j4; C4 z64; C4 z64; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
       pscellsS m' A (s ++ ZSerPub.ser_zhead 68 n z) -> munch [(lo, SPF); (A, A + 20)] m m' -> wmono psegsS m m' ->
       evt psegsS Q
         (MS (mkR y1 (Z_to_bv 64 (SPF + -64)) x3 x4 y5 y6 y7 (Z_to_bv 64 A) (Z_to_bv 64 pv)
                  y10 y11 y12 y13 y14 y15 y16 y17 y18 x19 x20
                  x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
             F (Z_to_bv 64 (addr! (AddrPS.f_dsl_serialize + 0x394))) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 3) (Z_to_bv 64 pv) (Z_to_bv 64 n) (Z_to_bv 64 A) x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S_DSL_SERIALIZE) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros MI ST CE LOSP A16 SPH RA A8 ASP AV SC P0 P8 PVLO ZS NR K.
    unfold pscellsS in SC. pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    pose proof (munch_refl [(lo, SPF); (A, A + 20)] m) as MUA. pose proof (wmono_refl psegsS m) as WMA.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (AL64 : (SPF + -64) mod 16 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
    assert (A0 : 0 < A) by lia. assert (AB64 : A + 24 <= 2^64) by lia.
    assert (ACL : 0 <= zlength (firstn (Z.to_nat 4194304) s) <= 4194304) by (unfold zlength; rewrite length_firstn; lia).
    destruct (exist (fun a => a = firstn (Z.to_nat 4194304) s) _ eq_refl) as [acc EACC]. rewrite <- EACC in SC, ACL.
    unfold S_DSL_SERIALIZE.
     
    zstep. carve_frame 64%nat ST. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. br_f B0. try clear B0.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    zstep. zstep. zstep. zstep. zstep.
    subst acc.
     
    eapply evt_cut; [eapply pkd_tag; [exact A8| exact A0| exact AB64| eassumption| unfold pscellsS; psc_exactd]|].
    pblkd.
    replace (map bv_unsigned [Z_to_bv 8 68]) with (DslState.ser_tag 68) in * by reflexivity.
     
    zstep. zstep. zstep. pu32d (SPF + -64) 0x318. pw32d.
     
    eapply pkd_fa; first [eassumption| psc_assoc| exact ZS| exact K].
  Qed.
End PKD1.
