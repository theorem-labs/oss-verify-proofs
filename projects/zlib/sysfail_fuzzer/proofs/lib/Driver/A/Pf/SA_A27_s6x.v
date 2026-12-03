(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr RunConst MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells ByteFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg A_u16 ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA A_flag A_u32 H_flagP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hgetA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A27_s6_stmt SA_A27_s6x_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.

Section SA27S6XPf.
  Context {rc : runConstT}.

   
  Lemma sa27s6x_evtF_eq : forall (RNG : footprint) (Q : machine_state -> Prop) (s s' : machine_state),
    evtF psegsAS RNG Q s -> s = s' -> evtF psegsAS RNG Q s'.
  Proof. intros RNG Q s s' H E. subst s'. exact H. Qed.

  Lemma sa27s6x_le1_lit : forall v, 0 <= v < 2^64 -> le1 (Z_to_bv 64 v) = [Z_to_bv 8 v].
  Proof. intros v Hv. unfold le1. rewrite unsigned_lit by lia. reflexivity. Qed.

  Lemma sa27_s6x : sa27_s6x_stmt.
  Proof.
    unfold sa27_s6x_stmt.
    intros Q RNG SP S1 C off nn mk fl bs m F fc x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x18 x19 x20 x21 x22 x23 x25 x26
      x28 x29 x30 x31 NP OFF MK FLR SL MI CPY SZC RC C40 C64 SEPC HS1 S1T FS FC FCS K.
    pose proof (rw_cells_bound _ _ _ _ C40) as C40B. pose proof (rw_cells_bound _ _ _ _ C64) as C64B.
    cbn [cells_size csize Nat.add] in C40B, C64B.
    assert (SHBp : 0 < SHB) by (unfold SHB; lia).
    pose proof (A_hgetA.amem_rng_bnd _ _ RC) as [C0 C47].
    pose proof (A_hgetA.shadow_topA C nn RC NP) as [SP0 SPT].
    pose proof SZC as (r & LAST & SZU).
    pose proof (A_hgetA.shz_len_divA C nn r ltac:(lia) NP) as NBv.
    rewrite (A_hgetA.nshz_lenA C nn r ltac:(lia) NP) in SPT, FCS.
    unfold shadow_of in SZU, FCS, SP0, SPT.
    set (NB := Z.of_nat (length (shz_bytes C nn r))) in *.
    assert (HNB : Z.of_nat (length (shz_bytes C nn r)) = NB) by reflexivity.
    clearbody NB. assert (NBR : id (NB = (C + nn - 1) / 8 - C / 8 + 1)) by exact NBv. clear NBv.
    set (SPB := Z.shiftr C 3 + SHB) in *; assert (EPB : id (SPB = Z.shiftr C 3 + SHB)) by reflexivity; clearbody SPB.
    pose proof (munch_refl [(C, C + nn)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    unfold SA27_FLIP.
    zstep. zstep. zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      assert (SZPc : shz psegsAS mc C nn)
        by (exists r; split; [exact LAST| unfold id in EPB; unfold shadow_of; rewrite <- EPB; exact SZU]) end.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc _) =>
      destruct (shz_read psegsAS mc C nn (C + off) ltac:(lia) ltac:(lia) ltac:(lia) SZPc ltac:(lia)) as (ks & RDP & AOK) end.
    unfold shadow_of in RDP. clear SZPc.
    set (QS := Z.shiftr (C + off) 3 + SHB) in *.
    lazymatch type of RDP with mrd ?s ?mm (wa QS) = _ =>
      assert (RDQ : ov_read_bytes s mm (wa QS) 1 = Some [Z_to_bv 8 ks]) by (rewrite ov_rdn, rdn_unfold, RDP; reflexivity) end.
    assert (QSin : SPB <= QS /\ QS + 1 <= SPB + NB).
    { unfold QS. unfold id in EPB, NBR. rewrite EPB, NBR. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      assert (C / 8 <= (C + off) / 8) by (apply Z.div_le_mono; lia).
      assert ((C + off) / 8 <= (C + nn - 1) / 8) by (apply Z.div_le_mono; lia).
      lia. }
    zstep. zstep.
    pose proof (u8arr_of_rw_cells _ _ _ _ _ CPY) as DA.
    destruct (nth_error_in bs off ltac:(lia) ltac:(lia)) as (bb & NB1 & ZB).
    pose proof (u8arr_read psegsAS _ C bs off bb (wa (C + off)) DA NB1 ltac:(lia) eq_refl) as RD.
    pose proof (bv_unsigned_in_range 8 bb) as BBR. unfold bv_modulus in BBR. cbn in BBR.
    pose proof (lxor_byte (bv_unsigned bb) mk ltac:(lia) ltac:(lia)) as XR.
    destruct (Z.eqb_spec ks 0) as [K0|KN].
    - subst ks. zstep. if_true.
      zstep. cbn beta.
      zstep.
      pose proof (u8arr_store_ok psegsAS _ _ _ off (wa (C + off)) DA ltac:(lia) eq_refl) as SOK.
      zstep. rewrite sa27s6x_le1_lit by lia.
      pose proof (u8arr_write psegsAS _ _ _ off (Z_to_bv 8 (Z.lxor (bv_unsigned bb) mk)) DA ltac:(lia)) as DA2.
      clear DA CPY RD. store_done.
      pose proof (rw_cells_of_u8arr _ _ _ _ DA2) as CPY. rewrite upd_length, SL in CPY. clear DA2.
      zstep.
      rewrite (nth_error_nth _ _ _ NB1) in K.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
        eapply sa27s6x_evtF_eq; [eapply (K mm); eassumption| reflexivity] end.
    - assert (KR : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia).
      rewrite (sxb_small ks) by lia.
      zstep. brF_f K3. clear K3.
      zstep. zstep. zstep.
      rewrite (lts_land7 (C + off) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia).
      lazymatch goal with |- context [if negb true then ?a else ?c] => change (if negb true then a else c) with c end.
      zstep.
      zstep. cbn beta.
      zstep.
      pose proof (u8arr_store_ok psegsAS _ _ _ off (wa (C + off)) DA ltac:(lia) eq_refl) as SOK.
      zstep. rewrite sa27s6x_le1_lit by lia.
      pose proof (u8arr_write psegsAS _ _ _ off (Z_to_bv 8 (Z.lxor (bv_unsigned bb) mk)) DA ltac:(lia)) as DA2.
      clear DA CPY RD. store_done.
      pose proof (rw_cells_of_u8arr _ _ _ _ DA2) as CPY. rewrite upd_length, SL in CPY. clear DA2.
      zstep.
      rewrite (nth_error_nth _ _ _ NB1) in K.
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
        eapply sa27s6x_evtF_eq; [eapply (K mm); eassumption| reflexivity] end.
  Qed.
End SA27S6XPf.
