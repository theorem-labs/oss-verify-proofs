(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import SA_tr_J.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition SA_TD_OHEAD0 : Z := (addr! (AddrAS.f_target_run + 0x1524)).
Definition SA_TD_ISTEP0 : Z := (addr! (AddrAS.f_target_run + 0x1530)).
Definition SA_TD_ITAIL0 : Z := (addr! (AddrAS.f_target_run + 0x1544)).
Definition SA_TD_OTAIL0 : Z := (addr! (AddrAS.f_target_run + 0x1550)).
Definition SA_TD2_STEP0 : Z := (addr! (AddrAS.f_target_run + 0x1560)).
Definition SA_TD2_TAIL0 : Z := (addr! (AddrAS.f_target_run + 0x156c)).

Section TrTD.
Context {rc : runConstT}.

 
Lemma SA_tr_TD_head : forall (RNG : footprint) (GP SPE S1 V FB : Z) (m : word -> option byte)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32),
  ExecF.evtF psegsAS RNG
    (fun ms' => ms' = MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 (Z_to_bv 64 64) x11 x12 x13 x14 x15 x16 x17
                                  (Z_to_bv 64 64) (Z_to_bv 64 0) (Z_to_bv 64 (V + 192)) x28 x29 x30 x31)
                         F (Z_to_bv 64 SA_TD_ISTEP0) fc None m (seg_rom psegsAS))
    (MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
        F (Z_to_bv 64 SA_TD_HEAD) fc None m (seg_rom psegsAS)).
Proof.
  intros. unfold SA_TD_HEAD, SA_TD_ISTEP0, lregs0S.
  zstep. zstep. zstep. zstep. apply ExecF.evtF_done. reflexivity.
Qed.

 
Lemma SA_tr_TD_ohead : forall (RNG : footprint) (GP SPE S1 V FB k : Z) (m : word -> option byte)
    (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32),
  ExecF.evtF psegsAS RNG
    (fun ms' => ms' = MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 (Z_to_bv 64 k) x11 x12 x13 x14 x15 x16 x17
                                  (Z_to_bv 64 k) (Z_to_bv 64 0) (Z_to_bv 64 (V + 192)) x28 x29 x30 x31)
                         F (Z_to_bv 64 SA_TD_ISTEP0) fc None m (seg_rom psegsAS))
    (MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 (Z_to_bv 64 k) x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x28 x29 x30 x31)
        F (Z_to_bv 64 SA_TD_OHEAD0) fc None m (seg_rom psegsAS)).
Proof.
  intros. unfold SA_TD_OHEAD0, SA_TD_ISTEP0, lregs0S.
  zstep. zstep. zstep. apply ExecF.evtF_done. reflexivity.
Qed.

 
Lemma SA_tr_TD_itail : forall (RNG : footprint) (GP SPE S1 V FB k i : Z) (m : word -> option byte)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32),
  0 <= V -> V + 648 <= 2^64 -> 0 <= i < 16 ->
  ExecF.evtF psegsAS RNG
    (fun ms' => ms' = MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
                                  (Z_to_bv 64 k) (Z_to_bv 64 (i + 1)) (Z_to_bv 64 (V + 192 + 24 * (i + 1))) x28 x29 x30 x31)
                         F (Z_to_bv 64 (if i + 1 <? 16 then SA_TD_ISTEP0 else SA_TD_OTAIL0)) fc None m (seg_rom psegsAS))
    (MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 k) (Z_to_bv 64 i) (Z_to_bv 64 (V + 192 + 24 * i)) x28 x29 x30 x31)
        F (Z_to_bv 64 SA_TD_ITAIL0) fc None m (seg_rom psegsAS)).
Proof.
  intros RNG GP SPE S1 V FB k i m x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 F fc V0 VB IR.
  unfold SA_TD_ITAIL0, SA_TD_ISTEP0, SA_TD_OTAIL0, lregs0S.
  zstep. zstep. zstep.
  match goal with |- context [Z_to_bv 64 (bv_swrap 32 ?e)] => rewrite (swrap32_id e) by lia | _ => idtac end.
   
  destruct (Z.eq_dec (i + 1) 16) as [E16|N16].
  - replace (V + 192 + 24 * i + 24) with (V + 576) by lia. rewrite bv_eqb_refl. cbn [negb].
    apply ExecF.evtF_done. replace (i + 1 <? 16) with false by (symmetry; apply Z.ltb_ge; lia).
    replace (V + 192 + 24 * (i + 1)) with (V + 576) by lia. reflexivity.
  - destruct (bv_eqb (Z_to_bv 64 (V + 192 + 24 * i + 24)) (Z_to_bv 64 (V + 576))) eqn:K.
    + exfalso. unfold bv_eqb in K. apply Z.eqb_eq in K.
      rewrite (unsigned_lit (V + 192 + 24 * i + 24)) in K by lia.
      destruct (Z.lt_ge_cases (V + 576) (2^64)) as [LT|GE].
      * rewrite (unsigned_lit (V + 576)) in K by lia. lia.
      * rewrite unsigned_lit_wrap in K. replace (V + 576) with (2^64) in K by lia.
        rewrite Z_mod_same_full in K. lia.
    + cbn [negb]. apply ExecF.evtF_done. replace (i + 1 <? 16) with true by (symmetry; apply Z.ltb_lt; lia).
      replace (V + 192 + 24 * i + 24) with (V + 192 + 24 * (i + 1)) by lia. reflexivity.
Qed.

 
Lemma SA_tr_TD_otail : forall (RNG : footprint) (GP SPE S1 V FB k : Z) (m : word -> option byte)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32),
  1 <= k <= 64 ->
  ExecF.evtF psegsAS RNG
    (fun ms' => ms' = MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 (Z_to_bv 64 (k - 1)) x11 x12 x13 x14 x15 x16 x17
                                  (if 1 <? k then Z_to_bv 64 k else Z_to_bv 64 16) (if 1 <? k then x20 else Z_to_bv 64 0)
                                  x21 x28 x29 x30 x31)
                         F (Z_to_bv 64 (if 1 <? k then SA_TD_OHEAD0 else SA_TD2_STEP0)) fc None m (seg_rom psegsAS))
    (MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 k) x20 x21 x28 x29 x30 x31)
        F (Z_to_bv 64 SA_TD_OTAIL0) fc None m (seg_rom psegsAS)).
Proof.
  intros RNG GP SPE S1 V FB k m x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x28 x29 x30 x31 F fc KR.
  unfold SA_TD_OTAIL0, SA_TD_OHEAD0, SA_TD2_STEP0, lregs0S.
  zstep.
  match goal with |- context [Z_to_bv 64 (bv_swrap 32 ?e)] => rewrite (swrap32_id e) by lia | _ => idtac end.
  replace (k + -1) with (k - 1) by lia || idtac.
  zstep.
  destruct (Z.eq_dec k 1) as [E1|N1].
  - brF_f Br. clear Br. zstep. zstep. apply ExecF.evtF_done.
    replace (1 <? k) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
  - brF_t Br. clear Br. apply ExecF.evtF_done.
    replace (1 <? k) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.

 
Lemma SA_tr_TD2_tail : forall (RNG : footprint) (GP SPE S1 V FB i : Z) (m : word -> option byte)
    (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : bv 32),
  0 <= i < 16 ->
  ExecF.evtF psegsAS RNG
    (fun ms' => ms' = MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
                                  (Z_to_bv 64 16) (Z_to_bv 64 (i + 1)) x21 x28 x29 x30 x31)
                         F (Z_to_bv 64 (if i + 1 <? 16 then SA_TD2_STEP0 else SA_E0)) fc None m (seg_rom psegsAS))
    (MS (lregs0S GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 16) (Z_to_bv 64 i) x21 x28 x29 x30 x31)
        F (Z_to_bv 64 SA_TD2_TAIL0) fc None m (seg_rom psegsAS)).
Proof.
  intros RNG GP SPE S1 V FB i m x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x28 x29 x30 x31 F fc IR.
  unfold SA_TD2_TAIL0, SA_TD2_STEP0, SA_E0, lregs0S.
  zstep.
  match goal with |- context [Z_to_bv 64 (bv_swrap 32 ?e)] => rewrite (swrap32_id e) by lia | _ => idtac end.
  zstep.
  destruct (Z.eq_dec (i + 1) 16) as [E16|N16].
  - brF_f Br. clear Br. apply ExecF.evtF_done.
    replace (i + 1 <? 16) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
  - brF_t Br. clear Br. apply ExecF.evtF_done.
    replace (i + 1 <? 16) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.
End TrTD.
