(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux MemFill DSLayout ZSLayout FillWinMem TreeMem. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import FillWinMemE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState DeflateLz ZChkAdl LmatchModel AdlerModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require FillWin6uA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6U Require Import RbWrap6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA LayoutA ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a DKBase6a ShadowE1 ShadowSym RtCellsA Callee6a DeflKitA6aE FillWin6aAE FillWinF6aCE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Import Ck6aStmt Ck6aProof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import CalleeF6a CalleeFk6a FillWinF6aKE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Import Ck6aStmtF.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
Local Ltac symexF_acc_hook0 ::= fwf_hook.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Section Walk.
Variable mem : word -> option byte.
Variables (S sp : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (ra : word).
Variable regs0 : bvmap 5 word.
Variable ROM : (word -> option byte) -> Prop.
Variable RNG : footprint.
Hypothesis Hret : ret_ok ra.
Hypothesis HFW : fw_preE s6a_segs AddrAS.d_static_l_desc AddrAS.d_static_d_desc AddrAS.d_static_bl_desc FW_STK mem S sp p zp ds.
Hypothesis HF : FWF RNG S sp p zp ds.
Hypothesis HD2 : 2 <= p_head p.
Hypothesis PV2 : 2 <= p_prev p.
Hypothesis HROM : ROM mem.
Hypothesis ROM_local : rom_local6a ROM.
Hypothesis HUB : FillWin6uA.ub_pre S p zp.
Hypothesis HSHW : SHW S p zp ds sp mem.
Hypothesis HAM : FWAM S p zp ds sp.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis ADLERF : adler32_run6aF.
Hypothesis CRCF : crc32_run6aF.
Hypothesis HINP : 0 < zp_in zp \/ arr_len (cs_input (ds_strm ds)) = 0.

Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation LF := (FillWin6aAE.LF S sp p ds).
Hypothesis HLFimg : forall x, in_franges LF x -> IMG6A_LO <= x < IMG6A_HI -> False.
Local Abbreviation RI := (FillWin6aAE.RI mem S sp p zp ds ra regs0 ROM).
Local Abbreviation CSTL := (FillWin6aAE.CSTL ds).
Local Abbreviation LREGSA := (FillWin6aAE.LREGSA S sp).
Local Abbreviation LREGSC := (FillWin6aAE.LREGSC S sp).
Local Abbreviation FWX := (FillWin6aAE.FWX S sp).
Local Abbreviation SHW_RI := (FillWin6aAE.SHW_RI mem S sp p zp ds ra regs0 ROM HFW HSHW HAM HLFimg).
Local Abbreviation RI_updZ := (FillWin6aAE.RI_updZ mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation FWX_write_other := (FillWin6aAE.FWX_write_other mem S sp p zp ds HFW).

Local Ltac open_fw := open_fwpreE HFW; unfold FW_STK in *.
Local Ltac apart i j := apart_ofE HFW i j.
Local Ltac open_slots H :=
  repeat match type of H with
         | ?A /\ ?B => let C := fresh "SL" in destruct H as [C H]; try unfold cell in C
         end.
Local Ltac open_ri HRI :=
  let Hz := fresh "Hz" in let Hfs := fresh "Hfs" in let Hfl := fresh "Hfl" in
  let MF := fresh "MF" in let MS := fresh "MS" in let MW := fresh "MW" in let MP := fresh "MP" in
  let MH := fresh "MH" in let MZ := fresh "MZ" in
  pose proof HRI as (Hz & Hfs & Hfl & MF & MS & MW & MP & MH & MZ & _);
  unfold mapped, FW_STK, dsl_SIZE, zsl_SIZE in MF, MS, MW, MP, MH, MZ;
  let Hfl1 := fresh "Hfl1" in let Hfl2 := fresh "Hfl2" in destruct Hfl as [Hfl1 Hfl2];
  unfold FillWin6aAE.fl_list1, FillWin6aAE.fl_list2 in Hfl1, Hfl2; cbn [FillWin6aAE.slots] in Hfl1, Hfl2;
  open_slots Hfl1; open_slots Hfl2;
  let SH := fresh "SH" in pose proof (SHW_RI _ _ HRI) as SH;
  let RTC := fresh "RTC" in let TB := fresh "TB" in let SSS := fresh "SSS" in let SSW := fresh "SSW" in
  let SSP := fresh "SSP" in let SSH := fresh "SSH" in let SSZ := fresh "SSZ" in
  destruct SH as (RTC & TB & SSS & SSW & SSP & SSH & SSZ & _);
  unfold dsl_SIZE, zsl_SIZE in SSS, SSZ;
  let AMS := fresh "AMS" in let AMW := fresh "AMW" in let AMP := fresh "AMP" in let AMH := fresh "AMH" in
  let AMZ := fresh "AMZ" in
  pose proof HAM as (AMS & AMW & AMP & AMH & AMZ & _);
  unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE, zsl_SIZE in AMS, AMW, AMP, AMH, AMZ.

Local Abbreviation RBREGS := (FillWinF6aCE.RBREGS S sp p).
Local Abbreviation LREGSN := (FillWinF6aCE.LREGSN S sp).
Local Abbreviation RI_updW := (FillWin6aAE.RI_updW mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).
Local Abbreviation RI_below := (FillWin6aAE.RI_below mem S sp p zp ds ra regs0 ROM HFW HD2 PV2 ROM_local HLFimg).

Local Ltac regkeep Hfr := lazymatch goal with |- getr _ ?r = _ => rewrite (Hfr r eq_refl) end.
Local Ltac regval := lazymatch goal with |- getr ?R ?r = _ => match goal with H : getr R r = _ |- _ => rewrite H end end.

Lemma shS_outk : forall c k, 0 <= c <= 5968 -> 0 <= k ->
  (S + c) / 2 ^ 3 + 2147450881 <= S + k \/ S + 5936 <= (S + c) / 2 ^ 3 + 2147450880.
Proof.
  intros c k Hc Hk. pose proof HAM as (A1 & _). unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in A1.
  destruct A1 as [[L1 L2] | [L1 L2]]; [right | left]; Z.div_mod_to_equations; lia.
Qed.
Lemma shS_top : forall c, 0 <= c <= 5968 -> (S + c) / 2 ^ 3 + 2147450881 <= 2 ^ 64.
Proof.
  intros c Hc. pose proof HAM as (A1 & _). unfold amem_rng, SHB, HIGHMEM_LO, dsl_SIZE in A1.
  destruct A1 as [[L1 L2] | [L1 L2]]; Z.div_mod_to_equations; lia.
Qed.
Local Ltac fwa_shape :=
  lazymatch goal with
  | |- (S + ?c) / 2 ^ 3 + 2147450881 <= S + ?k \/ S + 5936 <= (S + ?c) / 2 ^ 3 + 2147450880 =>
      apply (shS_outk c k); lia
  | |- (S + ?c) / 2 ^ 3 + 2147450881 <= 2 ^ 64 => apply (shS_top c); lia
  end.

Lemma win_tight : forall mw m' (usp N : Z),
  agree_out (stk_out usp N) mw m' -> stk_shz0 s6a_segs mw usp N -> stk_shz0 s6a_segs m' usp N ->
  sp - 4416 <= usp - N -> usp <= sp - 320 -> 0 < N ->
  agree_out [(sp - 4416, 4096)] mw m'.
Proof.
  intros mw m' usp N Hag HZ0 HZ1 H1 H2 HN. open_fw.
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  eapply agree_out_weaken; [apply (stk_out_tighten _ _ usp N Hag HZ0 HZ1); lia|].
  intros x [Hx|[]]. cbn [in_franges]. left. lia.
Qed.

Lemma grows_win : forall m mw m',
  agree_out [(sp - 4416, 4096)] mw m' -> (forall x, m x <> None -> m' x <> None) -> mapped m (sp - 4416) 4096 ->
  forall x, mw x <> None -> m' x <> None.
Proof.
  intros m mw m' Hag Hgr MF x Hx. unfold mapped in MF.
  destruct (Z_lt_dec (bv_unsigned x) (sp - 4416)) as [L|L];
    [| destruct (Z_lt_dec (bv_unsigned x) (sp - 320)) as [L2|L2]].
  - rewrite (Hag x) by (cbn; lia). exact Hx.
  - destruct (Z_lt_dec (bv_unsigned x) (sp - 4416 + 4096)) as [L3|L3].
    + apply Hgr. apply MF. lia.
    + rewrite (Hag x) by (cbn; lia). exact Hx.
  - rewrite (Hag x) by (cbn; lia). exact Hx.
Qed.

Lemma RI_callee : forall mw m' s',
  RI mw s' -> FillWin6aAE.CSTL ds s' -> FWX mw -> agree_out [(sp - 4416, 4096)] mw m' ->
  (forall x, mw x <> None -> m' x <> None) ->
  RI m' s' /\ FWX m'.
Proof.
  intros mw m' s' HRI HK HXw Hag' Hgw. open_fw.
  pose proof (am_bounds mem S sp p zp ds HFW HD2 PV2 HAM) as AMB.
  split.
  - apply (RI_below mw m' s' HRI HK); [unfold FW_STK; replace (4416 - 320) with 4096 by lia; exact Hag' | exact Hgw].
  - eapply (FillWin6aAE.FWX_agree S sp _ _ _ HXw Hag'); [intros x Hx [Hin|[]]; lia | lia].
Qed.


End Walk.
End FXG.
