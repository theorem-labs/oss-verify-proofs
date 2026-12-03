(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate GzipOutputLenF4aAU to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/J6S/InflA_LenF.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputLayoutAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipOutputMemory.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipInputBytes.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import InffastCtxa.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputCtxAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputMemAU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require Import GzipOutputStateAU.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Definition mbyteA (M:word->option byte) a := GzipOutputMemory.byte_value s6a_segs M a.
Definition mem_obA (M : word -> option byte) (P0 NO : Z) : arr := arr_init NO (fun i => mbyteA M (P0 + i)).

Lemma mem_obA_len : forall M P0 NO, arr_len (mem_obA M P0 NO) = NO.
Proof. intros. reflexivity. Qed.
Lemma mem_obA_get : forall M P0 NO i, arr_get (mem_obA M P0 NO) i = mbyteA M (P0 + i).
Proof.
  intros. unfold mem_obA, arr_init, arr_get. cbn. destruct ((0 <=? i) && (i <? NO)); [| reflexivity].
  rewrite FMapPositive.PositiveMap.gempty. reflexivity.
Qed.
Lemma mbyteA_range M a : 0<=mbyteA M a<256.
Proof. unfold mbyteA,GzipOutputMemory.byte_value;destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mrd s6a_segs M (zw a));[apply u8_range|lia]. Qed.

Lemma mem_obA_cells M p n : GzipDecompStaticOutputAU.backed M p n -> 0<=p -> p+n<=2^64 ->
  cells s6a_segs M p 1 1 n (arr_get (mem_obA M p n)).
Proof.
  intros backing low high i inside. rewrite mem_obA_get. replace (p+1*i) with (p+i) by lia.
  apply GzipOutputMemory.byte_cell. destruct backing as [mapped|fixed].
  - pose proof (mapped (zw (p+i)) ltac:(rewrite u_zw_small by lia;lia)) as present.
    destruct (M (zw (p+i))) eqn:at_output;[|congruence]. eexists;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mrd;
       rewrite at_output;reflexivity.
  - eexists; apply (proj1 (GzipDecompStaticOutputAU.view M (p+i) ltac:(unfold GzipDecompStaticOutputAU.inside in fixed;lia))).
Qed.

Lemma mem_obA_prefix M p n used f : cells s6a_segs M p 1 1 used f ->
  (forall i,0<=i<used -> 0<=f i<256) -> GzipDecompStaticOutputAU.backed M p n -> used<=n -> 0<=p -> p+n<=2^64 ->
  forall i,0<=i<used -> arr_get (mem_obA M p n) i=f i.
Proof.
  intros cells bounds _ _ _ _ i range. rewrite mem_obA_get.
  eapply GzipOutputMemory.byte_from_cell;[exact (bounds i range)|].
  replace (p+i) with (p+1*i) by lia. exact (cells i range).
Qed.
Lemma cell1_sameA : forall (M M' : word -> option byte) a v,
  cell s6a_segs M a 1 v -> cell s6a_segs M' a 1 v -> M (zw a) <> None -> M' (zw a) <> None -> M' (zw a) = M (zw a).
Proof.
  intros M M' a v H1 H2 Hs Hs'. unfold cell in *. cbn [rdn Z_to_le_bytes] in H1, H2.
  destruct (M (zw a)) as [b|]; [| exfalso; exact (Hs eq_refl)].
  destruct (M' (zw a)) as [b'|]; [| exfalso; exact (Hs' eq_refl)].
  cbn in H1, H2. injection H1 as H1. injection H2 as H2. rewrite <- H2 in H1. congruence.
Qed.

Section X.
  Variable v : icvA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation WB := (ca_WB v). Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation WN := (ca_WN v). Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

  Local Ltac zl := cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *; lia.
  Local Ltac zg := cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
  Local Ltac inshz := unfold ia_shz_rngs; cbn [In]; repeat (first [left; reflexivity | right]).

  

  Definition ia_rd_x (a n : Z) : Prop :=
    (0 <= a /\ a + n <= AddrAUS.img_hi /\ (a+n<=AddrAUS.d_sc_io \/ AddrAUS.d_sc_io+32769<=a)) \/ ia_frd_v v a n \/ (I0 <= a /\ a + n <= I0 + NI)
    \/ (WB <= a /\ a + n <= WB + WN)
    \/ (exists P len, In (P, len) (ia_shz_rngs v) /\ 0 < len /\ a = shadow_of P /\ n = Z.of_nat (nshz P len))
    \/ (a = shadow_of NF /\ n = 8).

  Lemma lmemA_xgen : forall (w w' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iw) (M M' : word -> option byte) (F : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.franges),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.ictxA v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.LMEMA v w M -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out F M M' -> (forall x : word, M x <> None -> M' x <> None) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' ->
    (forall a n, ia_rd_x a n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.disj_franges F a n) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' CSP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_CSTK ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_input (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_c w') = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_input (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_c w) -> (WN <> 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w') = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.izsA v M' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_c w') ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.ISLayout.isl_scalars OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_LENFIX OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.IA_DISTFIX M' S (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.ISLayout.ISP ZP WB) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_head (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w') (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.InflCtx6a.ca_hd v)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (S + 168) 2 2 320 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_lens (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w'))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (S + 808) 2 2 288 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_work (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w'))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (S + 1384) 4 4 1444 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_codes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w'))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' P0 1 1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w')) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_outbuf (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_c w'))) ->
    

    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (FA + 464) 8 (P0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w')) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (FA + 536) 8 (I0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w')) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (FA + 424) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_out (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w')) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (FA + 264) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_ret (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w')) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M' (FA + 496) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w')) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipOutputCtxAU.LMEMA v w' M'.
  Proof.
    intros w w' M M' F C HM HA HG Hinv DJ Hstk Hci Hwin Hzs Csc Cl Cw Ct Co Cpu Cnx Cou Cre Cle.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (ia_S v C) as (CS1 & CS2 & CS3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_WB v C) as (CW1 & CW2 & CW3).
    pose proof (ia_NF v C) as (CN1 & CN2 & CN3).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    destruct HM as [Mrod Msc Mlens Mwork Mcodes Mwin Min Mout Mzs Mfr Mputc Mnextc Moutc Mretc Mleftc Msh Mrt Minv Mawin
                    MmF MmN MmZ MmS MmP MmW Mmcs].
    assert (T : forall a (w0 : nat) v0, ia_rd_x a (Z.of_nat w0) -> 0 <= a -> a + Z.of_nat w0 <= 2 ^ 64 ->
                cell s6a_segs M a w0 v0 -> cell s6a_segs M' a w0 v0).
    { intros a w0 v0 Hr Ha Haw Hc. exact (cell_agree_out s6a_segs F M M' a w0 v0 HA (DJ _ _ Hr) Ha Haw Hc). }
    constructor.
    - exact (GzipOutputLayoutAU.ro F M M' HA (fun a n h => DJ a n (or_introl h)) Mrod).
    - exact Csc.
    - exact Cl.
    - exact Cw.
    - exact Ct.
    - intros HW. rewrite (Hwin HW).
      eapply cells_agree_out; [exact HA | apply DJ; do 3 right; left; lia | lia | lia | lia | exact (Mwin HW)].
    - rewrite Hci. eapply GzipInputBytes.preserve; [exact HA | apply DJ; do 2 right; left; lia | lia | lia | exact Min].
       
    - exact Co.
    - exact Hzs.
    - destruct Mfr as (Fsv & Fsl). split.
      + intros r o Hin. specialize (Fsv r o Hin). pose proof (ia_saved_rng r o Hin) as Ho. unfold IA_SAVE in *.
         
        apply T; [right; left; unfold ia_frd_v; do 9 right; zl | lia | zl | exact Fsv].
      + intros o c Hin. specialize (Fsl o c Hin). pose proof (ia_fslots_rngV v o c Hin) as Ho.
        apply T; [right; left; unfold ia_frd_v | lia | zl | exact Fsl].
        destruct Ho as [Ho|[Ho|[Ho|[Ho|[Ho|[Ho|[Ho|[Ho|Ho]]]]]]]];
          [left | right; left | do 2 right; left | do 3 right; left | do 4 right; left | do 5 right; left
          | do 6 right; left | do 7 right; left | do 8 right; left]; zl.
    - exact Cpu.
    - exact Cnx.
    - exact Cou.
    - exact Cre.
    - exact Cle.
    - destruct Msh as (Ss & Sz & Si & Sp & Sw & Slf & Sdf & Sor & Shb & _).
      assert (DS : forall P len, In (P, len) (ia_shz_rngs v) -> 0 < len ->
                   disj_franges F (shadow_of P) (Z.of_nat (nshz P len))).
      { intros P len Hin Hl. apply DJ. do 4 right; left. exists P, len. tauto. }
      unfold iashA.
      split; [exact (shz0_agree s6a_segs F M M' S 7176 HA (DS S 7176 ltac:(inshz) ltac:(lia)) Ss)|].
      split; [exact (shz0_agree s6a_segs F M M' ZP 112 HA (DS ZP 112 ltac:(inshz) ltac:(lia)) Sz)|].
      split; [intros Hn; exact (shz_agree s6a_segs F M M' (I0+4) (NI-4) ltac:(lia) ltac:(lia) HA (GzipOutputCtxAU.shadow_suffix F I0 NI Hn (DS I0 NI ltac:(inshz) ltac:(lia))) (Si Hn))|].
      split; [intros Hn; exact (shz_agree s6a_segs F M M' P0 NO ltac:(lia) Hn HA (DS P0 NO ltac:(inshz) Hn) (Sp Hn))|].
      split; [intros Hn; exact (shz_agree s6a_segs F M M' WB WN ltac:(lia) Hn HA (DS WB WN ltac:(inshz) Hn) (Sw Hn))|].
      split; [exact (shz0_agree s6a_segs F M M' IA_LENFIX 2048 HA (DS IA_LENFIX 2048 ltac:(inshz) ltac:(lia)) Slf)|].
      split; [exact (shz0_agree s6a_segs F M M' IA_DISTFIX 128 HA (DS IA_DISTFIX 128 ltac:(inshz) ltac:(lia)) Sdf)|].
      split; [exact (shz_agree s6a_segs F M M' IA_ORDER 38 ltac:(unfold IA_ORDER; lia) ltac:(lia) HA
                       (DS IA_ORDER 38 ltac:(inshz) ltac:(lia)) Sor)|].
      split; [|exact Hstk].
      apply (u8ro_agree s6a_segs F M M' (shadow_of NF) ia_hbuf_sh HA); [| exact Shb].
      apply DJ. do 5 right. split; [reflexivity | reflexivity].
    - exact (GzipOutputLayoutAU.runtime F M M' HA (fun a n h => DJ a n (or_introl h)) Mrt).
    - exact Hinv.
    - destruct Mawin as (A1 & A2 & A3).
      split; [intros H; exact (asan_win_grow M M' _ _ HG (A1 H))|].
      split; [intros H; exact (asan_win_grow M M' _ _ HG (A2 H)) | intros H; exact (asan_win_grow M M' _ _ HG (A3 H))].
    - intros x Hx. exact (HG x (MmF x Hx)).
    - intros x Hx. exact (HG x (MmN x Hx)).
    - intros x Hx. exact (HG x (MmZ x Hx)).
    - intros x Hx. exact (HG x (MmS x Hx)).
    - exact (GzipDecompStaticOutputAU.grow M M' P0 NO HG MmP).
    - intros HW x Hx. exact (HG x (MmW HW x Hx)).
    - intros x Hx. exact (HG x (Mmcs x Hx)).
  Qed.

   
  Lemma ia_rd_x_obj : ictxA v -> 0 < NO -> forall a n x, ia_rd_x a n -> a <= x < a + n ->
    ~ ((CS <= x < CSP) \/ (P0 <= x < P0 + NO) \/ (ZP <= x < ZP + 112) \/ (S <= x < S + 7176)).
  Proof.
    intros C HNO a n x H Hx Hobj.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (ia_S v C) as (CS1 & CS2 & CS3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_CSP v C) as (CC1 & CC2 & CC3).
    pose proof (ia_o_Z v C) as OZ. pose proof (ia_o_S v C) as OS. pose proof (ia_o_P v C HNO) as OP. pose proof (ia_output_location v C HNO) as destination; unfold GzipOutputLayoutAU.location, GzipDecompStaticOutputAU.inside in destination.
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_I & Am_P & Am_W & _).
    specialize (Am_P HNO).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE, IA_CSTK in *.
    pose proof (ia_d_fC v C) as DfC. unfold IA_CSTK in DfC.
    assert (HNI : 0 < NI) by lia.
    unfold ia_rd_x in H. destruct H as [H|[H|[H|[H|[H|H]]]]].
    - lia.
    - unfold ia_frd_v in H.
      assert (Hf : FA <= x < sp) by lia.
      destruct Hobj as [Ho|[Ho|[Ho|Ho]]].
      + lia.
      + exact (proj1 (proj2 (ia_d_sP v C x Ho)) Hf).
      + exact (proj1 (proj2 (ia_d_sZ v C x Ho)) Hf).
      + exact (proj1 (proj2 (ia_d_sS v C x Ho)) Hf).
    - assert (Hi : I0 <= x < I0 + NI) by lia.
      destruct Hobj as [Ho|[Ho|[Ho|Ho]]].
      + exact (proj1 (ia_d_sI v C x Hi) ltac:(unfold IA_CSTK; lia)).
      + pose proof (ia_d_IP v C) as D. unfold sep in D. lia.
      + pose proof (ia_d_ZI v C) as D. unfold sep in D. lia.
      + pose proof (ia_d_SI v C ltac:(lia)) as D. unfold sep in D. lia.
    - assert (Hw : WB <= x < WB + WN) by lia.
      destruct Hobj as [Ho|[Ho|[Ho|Ho]]].
      + exact (proj1 (ia_d_sW v C x Hw) ltac:(unfold IA_CSTK; lia)).
      + pose proof (ia_d_PW v C HNO) as D. unfold sep in D. lia.
      + pose proof (ia_d_ZW v C) as D. unfold sep in D. lia.
      + pose proof (ia_d_SW v C) as D. unfold sep in D. lia.
    - destruct H as (P & len & HinP & HL & -> & ->).
      pose proof (ia_shz_am v C P len HinP HL) as AmP.
      destruct Hobj as [Ho|[Ho|[Ho|Ho]]].
      + exact (no_shadow_inS CS IA_CSTK P len x Am_C AmP HL ltac:(unfold IA_CSTK; lia) Hx).
      + exact (no_shadow_inS P0 NO P len x Am_P AmP HL Ho Hx).
      + exact (no_shadow_inS ZP 112 P len x Am_Z AmP HL Ho Hx).
      + exact (no_shadow_inS S 7176 P len x Am_S AmP HL Ho Hx).
    - destruct H as [-> ->].
      assert (Hx' : shadow_of NF <= x < shadow_of NF + Z.of_nat (nshz NF IA_NFR)) by (rewrite (ia_nfr8 v C); exact Hx).
      assert (HN : 0 < IA_NFR) by (unfold IA_NFR; lia).
      destruct Hobj as [Ho|[Ho|[Ho|Ho]]].
      + exact (no_shadow_inS CS IA_CSTK NF IA_NFR x Am_C Am_N HN ltac:(unfold IA_CSTK; lia) Hx').
      + exact (no_shadow_inS P0 NO NF IA_NFR x Am_P Am_N HN Ho Hx').
      + exact (no_shadow_inS ZP 112 NF IA_NFR x Am_Z Am_N HN Ho Hx').
      + exact (no_shadow_inS S 7176 NF IA_NFR x Am_S Am_N HN Ho Hx').
  Qed.

   
  Lemma ia_rd_x_ffall : ictxA v -> 0 < NO ->
     
    forall a n, ia_rd_x a n -> disj_franges (FFall (CSP - 272) P0 NO ZP S) a n.
  Proof.
    intros C HNO a n H x Hx Hin. apply (ia_rd_x_obj C HNO a n x H Hx).
    unfold FFall in Hin. cbn [in_franges] in Hin. unfold IA_CSTK.
    destruct Hin as [Hi|[Hi|[Hi|[Hi|[Hi|[Hi|[Hi|[]]]]]]]]; lia.
  Qed.

   
  Definition lf_FAz : franges := [(ZP, 36)].

  Lemma ia_rd_z_zs36 : ictxA v -> forall a n, ia_rd_z v a n -> disj_franges lf_FAz a n.
  Proof.
    intros C.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_o_Z v C) as OZ.
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & _).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    intros a n H x Hx Hin. unfold lf_FAz in Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
    unfold ia_rd_z in H.
    destruct H as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]].
    - lia.
    - unfold ia_frd in H. exact (proj1 (proj2 (ia_d_sZ v C x ltac:(lia))) ltac:(lia)).
    - destruct H.
    - pose proof (ia_d_ZS v C) as D. unfold sep in D. lia.
    - pose proof (ia_d_ZI v C) as D. unfold sep in D. lia.
    - pose proof (ia_d_ZO v C) as D. unfold sep in D. lia.
    - pose proof (ia_d_ZW v C) as D. unfold sep in D. lia.
    - destruct H as (P & len & HinP & HL & -> & ->).
      exact (no_shadow_inS ZP 112 P len x Am_Z (ia_shz_am v C P len HinP HL) HL ltac:(lia) Hx).
    - destruct H as [-> ->].
      exact (no_shadow_inS ZP 112 NF IA_NFR x Am_Z Am_N ltac:(unfold IA_NFR; lia) ltac:(lia)
               ltac:(rewrite (ia_nfr8 v C); exact Hx)).
  Qed.

  Local Ltac cw :=
    first [ assumption
          | apply cell_write_same; [lia | rewrite ?length_Z_to_le_bytes; zg]
          | apply cell_write_other; [cw | lia | zg | lia | rewrite length_Z_to_le_bytes; zg
                                    | rewrite length_Z_to_le_bytes; zg] ].

  Lemma lmemA_restore : forall s c r M,
    ictxA v -> LMEMA v (mkW s c r) M -> 0 <= ir_put r <= NO -> 0 <= ir_next r <= NI ->
    0 <= ir_have r < 2 ^ 32 -> 0 <= ir_left r < 2 ^ 32 ->
    LMEMA v (RESTORE (mkW s c r))
      (lf_mem1 M ZP S (I0 + ir_next r) (ir_have r) (P0 + ir_put r) (ir_left r) (ir_hold r) (ir_bits r)).
  Proof.
    intros s c r M C HM Hput Hnx Hhv Hlf.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (ia_S v C) as (CS1 & CS2 & CS3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    unfold RESTORE. cbn [w_s w_c w_r]. cbv zeta.
    set (cR := icset_avail_in (icset_next_in (icset_avail_out (icset_next_out c (ir_put r)) (ir_left r)) (ir_next r))
                 (ir_have r)).
    set (M4 := wbytes (wbytes (wbytes (wbytes M (zw (ZP + 24)) (Z_to_le_bytes 8 (P0 + ir_put r))) (zw (ZP + 32))
                                      (Z_to_le_bytes 4 (ir_left r)))
                              (zw ZP) (Z_to_le_bytes 8 (I0 + ir_next r))) (zw (ZP + 8)) (Z_to_le_bytes 4 (ir_have r))).
    assert (HA : agree_out lf_FAz M M4).
    { subst M4. unfold lf_FAz.
      repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; zg
                                        | intros ?y ?Hy; rewrite length_Z_to_le_bytes in Hy; cbn [in_franges]; zl]).
      apply agree_out_refl. }
    assert (HG : forall x : word, M x <> None -> M4 x <> None) by (intros x Hx; subst M4; repeat apply wbytes_grows; exact Hx).
    assert (Hinv : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv s6a_segs M4).
    { apply (mem_inv_agree lf_FAz M M4 HA); [| exact (la_inv _ _ _ HM)].
      intros x Hx. unfold lf_FAz in Hx. cbn [in_franges] in Hx. destruct Hx as [Hx|[]]. apply (la_map_Z _ _ _ HM). lia. }
    assert (Hstk : StackA.stk_shz0 s6a_segs M4 CSP IA_CSTK).
    { pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hin. unfold lf_FAz in Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      exact (no_shadow_inS ZP 112 CS IA_CSTK y Am_Z Am_C ltac:(unfold IA_CSTK; lia) ltac:(lia) Hy). }
    assert (Hzs : izsA v M4 cR).
    { pose proof (la_zs _ _ _ HM) as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & (ma & Zm & Zok) & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
      cbn [w_c] in *. unfold izsA. subst cR M4. destruct c.
      cbn [icset_next_out icset_avail_out icset_next_in icset_avail_in] in *.
      rewrite Z.add_0_r in *.
      split; [cw|]. split; [cw|]. split; [cw|]. split; [cw|]. split; [cw|]. split; [cw|].
      split; [exists ma; split; [cw | exact Zok]|]. split; [cw|]. split; [cw|]. split; [cw|]. split; [cw|]. split; [cw | cw]. }
    pose proof (lmemA_zagree v (mkW s c r) cR M M4 lf_FAz C HM HA HG Hinv (ia_rd_z_zs36 C) Hstk
                  ltac:(cbn [w_r]; exact Hput) ltac:(subst cR; destruct c; reflexivity)
                  ltac:(subst cR; destruct c; reflexivity) Hzs) as K1.
    cbn [wset_c w_s w_r] in K1.
    pose proof (lmemA_upd_hold v (mkW s cR r) M4 (ir_hold r) C K1 ltac:(cbn [w_r]; exact Hput)) as K2.
    cbn [wset_s w_s w_c w_r] in K2.
    pose proof (lmemA_upd_bits v (mkW (iset_hold s (ir_hold r)) cR r) _ (ir_bits r) C K2 ltac:(cbn [w_r]; exact Hput))
      as K3.
    cbn [wset_s w_s w_c w_r] in K3.
    unfold lf_mem1. subst M4. exact K3.
  Qed.

  

  Lemma lmemA_restoreN : forall s c r n0 M,
    ictxA v -> LMEMA v (mkW s c (irset_next r n0)) M -> 0 <= ir_put r <= NO -> 0 <= ir_next r <= NI ->
    0 <= ir_have r < 2 ^ 32 -> 0 <= ir_left r < 2 ^ 32 ->
    LMEMA v (wset_r (RESTORE (mkW s c r)) (irset_next r n0))
      (lf_mem1 M ZP S (I0 + ir_next r) (ir_have r) (P0 + ir_put r) (ir_left r) (ir_hold r) (ir_bits r)).
  Proof.
    intros s c r n0 M C HM Hput Hnx Hhv Hlf.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (ia_S v C) as (CS1 & CS2 & CS3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    assert (Z47 : ZP + 112 <= 2 ^ 47) by (clear - Am_Z; unfold amem_rng, SHB, HIGHMEM_LO in Am_Z; lia).
    unfold RESTORE. cbn [w_s w_c w_r wset_r]. cbv zeta.
    set (cR := icset_avail_in (icset_next_in (icset_avail_out (icset_next_out c (ir_put r)) (ir_left r)) (ir_next r))
                 (ir_have r)).
    set (M4 := wbytes (wbytes (wbytes (wbytes M (zw (ZP + 24)) (Z_to_le_bytes 8 (P0 + ir_put r))) (zw (ZP + 32))
                                      (Z_to_le_bytes 4 (ir_left r)))
                              (zw ZP) (Z_to_le_bytes 8 (I0 + ir_next r))) (zw (ZP + 8)) (Z_to_le_bytes 4 (ir_have r))).
    assert (HA : agree_out lf_FAz M M4).
    { subst M4. unfold lf_FAz.
      repeat (apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; zg
                                        | intros ?y ?Hy; rewrite length_Z_to_le_bytes in Hy; cbn [in_franges]; zl]).
      apply agree_out_refl. }
    assert (HG : forall x : word, M x <> None -> M4 x <> None) by (intros x Hx; subst M4; repeat apply wbytes_grows; exact Hx).
    assert (Hinv : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv s6a_segs M4).
    { apply (mem_inv_agree lf_FAz M M4 HA); [| exact (la_inv _ _ _ HM)].
      intros x Hx. unfold lf_FAz in Hx. cbn [in_franges] in Hx. destruct Hx as [Hx|[]]. apply (la_map_Z _ _ _ HM). lia. }
    assert (Hstk : StackA.stk_shz0 s6a_segs M4 CSP IA_CSTK).
    { pose proof (la_sh _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
      eapply stk_shz0_agree; [exact HA | | exact Stk].
      intros y Hy Hin. unfold lf_FAz in Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      exact (no_shadow_inS ZP 112 CS IA_CSTK y Am_Z Am_C ltac:(unfold IA_CSTK; lia) ltac:(lia) Hy). }
    assert (Hzs : izsA v M4 cR).
    { pose proof (la_zs _ _ _ HM) as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & (ma & Zm & Zok) & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
      cbn [w_c] in *. unfold izsA. subst cR M4. destruct c.
      cbn [icset_next_out icset_avail_out icset_next_in icset_avail_in] in *.
      rewrite Z.add_0_r in *.
      split; [cw|]. split; [cw|]. split; [cw|]. split; [cw|]. split; [cw|]. split; [cw|].
      split; [exists ma; split; [cw | exact Zok]|]. split; [cw|]. split; [cw|]. split; [cw|]. split; [cw|]. split; [cw | cw]. }
    pose proof (lmemA_zagree v (mkW s c (irset_next r n0)) cR M M4 lf_FAz C HM HA HG Hinv (ia_rd_z_zs36 C) Hstk
                  ltac:(cbn [w_r]; exact Hput) ltac:(subst cR; destruct c; reflexivity)
                  ltac:(subst cR; destruct c; reflexivity) Hzs) as K1.
    cbn [wset_c w_s w_r] in K1.
    pose proof (lmemA_upd_hold v (mkW s cR (irset_next r n0)) M4 (ir_hold r) C K1 ltac:(cbn [w_r]; exact Hput)) as K2.
    cbn [wset_s w_s w_c w_r] in K2.
    pose proof (lmemA_upd_bits v (mkW (iset_hold s (ir_hold r)) cR (irset_next r n0)) _ (ir_bits r) C K2
                  ltac:(cbn [w_r]; exact Hput))
      as K3.
    cbn [wset_s w_s w_c w_r] in K3.
    unfold lf_mem1. subst M4. exact K3.
  Qed.
End X.
End FXG.
