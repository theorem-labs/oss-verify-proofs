(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface ZApiMisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk Arr Frame InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm H_serbytes H_seru32 H_serstr U_serkitSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZRepU U_zmsgstrU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

 
Definition kd_out1SU (n : Z) (z : zstrm) : list Z :=
  DslState.ser_tag 68 ++ DslState.ser_u32 n ++ DslState.ser_u64 (zs_total_in z) ++ DslState.ser_u64 (zs_total_out z)
  ++ DslState.ser_u64 (zs_adler z) ++ DslState.ser_i64 (zs_data_type z) ++ DslZlib.ser_msg z.

Lemma kd_s1SU : forall (Q : machine_state -> Prop) (SPF lo A pv n S : Z) (z : zstrm) (s : list Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  mem_inv psegsUS m -> stk psegsUS m lo SPF -> lo + 112 <= SPF -> SPF mod 16 = 0 -> bv_unsigned x1 mod 2 = 0 ->
  A mod 8 = 0 -> 0 < A -> A + 24 <= 2^64 -> SPF <= A -> scells m A s ->
  0 < pv -> pv mod 8 = 0 -> pv + 112 <= lo -> AddrUS.img_hi <= lo -> zsrep m pv S z -> 0 <= n < 2^64 ->
  (forall (m' : mem) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (j1 j2 : list byte),
     mem_inv psegsUS m' -> stk psegsUS m' lo (SPF + -64) ->
     rw_cells psegsUS m' (SPF + -64) [C4 (Z_to_bv 64 0); CB 8 j1; C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 3 j2; C1 (Z_to_bv 8 68);
                                      C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
     scells m' A (s ++ kd_out1SU n z) -> munch [(SPF - 112, SPF); (A, A + 20)] m m' -> wmono psegsUS m m' ->
     evt psegsUS Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_dsl_serialize + 0x224))) (Z_to_bv 64 (SPF + -64)) x3 x4 y5 y6 y7 (Z_to_bv 64 A) (Z_to_bv 64 pv)
                (Z_to_bv 64 A) y11 y12 y13 y14 y15 y16 y17 (sx32 (Z_to_bv 64 (zs_data_type z))) x19
                x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
           F (Z_to_bv 64 (addr! (AddrUS.f_dsl_serialize + 0x224))) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q
    (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 3) (Z_to_bv 64 pv) (Z_to_bv 64 n) (Z_to_bv 64 A) x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 AddrUS.f_dsl_serialize) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros MI ST LOSP A16 RA A8 A0 AB64 ASP SC P0 P8 PVLO ROLO ZS NR K.
  unfold scells in SC.
  pose proof (munch_refl [(SPF - 112, SPF); (A, A + 20)] m) as MUA. pose proof (wmono_refl psegsUS m) as WMA.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= SPF <= 2^64) by (destruct ST as (? & ? & _); lia).
  assert (AL64 : (SPF + -64) mod 16 = 0) by (clear - A16; Z.div_mod_to_equations; lia).
  destruct ZS as (Z_st & Z_za & Z_zf & Z_op & Z_ti & Z_to & Z_dt & Z_ad & (ma & ZMA & Z_msg) & (ni & ai & no & ao & rs & Z_ni & Z_ai & Z_no & Z_ao & Z_rs)
                  & ZR_ti & ZR_to & ZR_ad & ZR_dt).
  assert (MAR : 0 <= ma < lo).
  { destruct (Z.eq_dec ma 0) as [->|NM]; [lia|].
    pose proof (zmsgU_strSU m _ ma MI ZMA NM) as (_ & _ & _ & _ & EPR & _). lia. }
   
  zstep. carve_frame 64%nat ST. zstep. zstep. zstep. zstep. zstep.
   
  zstep. zstep. zstep. zstep. br_f B0. try clear B0.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  match goal with H : rw_cells psegsUS _ (SPF + -64) _ |- _ => rename H into FR0 end.
  pose proof (rw_cells_C1_bytesSU _ _ [C4 _; CB 8 _; C4 _; C4 _; CB 3 _] _ _ FR0) as BT.
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in BT. replace (SPF + -64 + 23) with (SPF + -41) in BT by lia.
  eapply evt_cut.
  { eapply (dsl_ser_bytes_spec A (SPF + -41) 1 s); [exact A8| exact A0| exact AB64| exact BT| lia| reflexivity| lia| assumption| exact SC]. }
  intros ms1 PO1. destruct PO1 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & mq1 & -> & MU1 & WM1 & MI1 & SC1). unfold scells in SC1.
  replace (map bv_unsigned [Z_to_bv 8 68]) with (DslState.ser_tag 68) in SC1 by reflexivity.
  rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + 0x190))) by (cbn; lia).
  clear BT.
  match type of MU1 with munch _ ?mo _ => xkdSU mo mq1 MU1 WM1 end. maccdSU MU1 WM1.
   
  zstep. zstep. zstep. u32dSU (SPF + -64) 0x19c. u32gdSU n.
   
  zstep. br_f B0. try clear B0.
  zstep. rewrite (land7_mod8 pv) by lia. zstep. br_f B0. try clear B0.
   
  zstep. zstep. zstep. zstep. u32dSU (SPF + -64) 0x1b8. zstep. zstep. zstep. u32dSU (SPF + -64) 0x1c4. u64dSU (zs_total_in z).
  zstep. zstep. zstep. zstep. u32dSU (SPF + -64) 0x1d4. zstep. zstep. zstep. u32dSU (SPF + -64) 0x1e0. u64dSU (zs_total_out z).
  zstep. zstep. zstep. zstep. u32dSU (SPF + -64) 0x1f0. zstep. zstep. zstep. u32dSU (SPF + -64) 0x1fc. u64dSU (zs_adler z).
   
  zstep. zstep. zstep. zstep. u32dSU (SPF + -64) 0x20c. zstep. zstep. zstep. u32dSU (SPF + -64) 0x218. i64dSU (zs_data_type z).
   
  zstep. zstep. zstep.
  match goal with MIc : mem_inv psegsUS ?mc |- _ =>
  eapply evt_cut;
  [ eapply (dsl_ser_str_spec (SPF + -64) lo A ma _ (to_bytes (zmsg (zs_msg z))) (to_bytes (zmsg_slackSU (zs_msg z))) mc);
    [exact MIc| eassumption| lia| exact AL64| first [vm_compute; reflexivity| reflexivity]| exact A8| exact A0| exact AB64
    | right; lia| sc_exactdSU| lia| ] | ] end.
  { intros PN.
    match goal with MIc : mem_inv psegsUS ?mc |- bytes_at psegsUS ?mc _ _ /\ _ =>
      destruct (zmsgU_strSU mc (zs_msg z) ma MIc ZMA PN) as (ESTR & ENONUL & ESL & ELEN & EPR & EFB) end.
    split; [exact ESTR|]. split; [exact ENONUL|]. rewrite ESL.
    split; [pose proof (Z.mod_pos_bound (- (ma + Z.of_nat (length (to_bytes (zmsg (zs_msg z)))) + 1)) 8 ltac:(lia)); cbn; lia|].
    split; [cbn; lia|]. left. cbn. lia. }
  intros msg' POm. destruct POm as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & mqm & -> & MUm & WMm & MIm & STm & SCm).
  unfold scells in SCm. rewrite (msg_foldSU mqm z ma MIm ZMA) in SCm.
  rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + 0x224))) by (cbn; lia).
  match type of MUm with munch _ ?mo _ => xkdSU mo mqm MUm WMm end. maccdSU MUm WMm.
  match goal with H : rw_cells psegsUS _ (SPF + -64) _ |- _ => rename H into FR1 end.
  eapply K; [eassumption| eassumption| exact FR1| | eassumption| eassumption].
  unfold scells, kd_out1SU. rewrite <- !app_assoc in SCm. exact SCm.
Qed.
