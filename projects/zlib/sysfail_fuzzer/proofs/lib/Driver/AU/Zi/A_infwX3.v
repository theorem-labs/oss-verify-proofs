(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Cells Mem Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZIBA Require UncompressShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZIBA Require IbPostKitA.
Import ListNotations.
Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation EPI F flagp := [(F, 8); (shadow_of F, 8); (flagp, 1)].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Context {rc : runConstT}.

 
Lemma obj_disj : forall P len F flagp, amem_rng P len ->
  (P + len <= F \/ F + 64 <= P) -> (P + len <= flagp \/ flagp + 1 <= P) -> 0 <= F -> F + 64 <= 2 ^ 47 ->
  MemRel.disj_franges (EPI F flagp) P len.
Proof.
  intros P len F flagp A DF DL F0 F1 x Hx Hin. cbn [MemRel.in_franges] in Hin.
  pose proof (UncompressShadowA.sh_rng F) as RF. unfold amem_rng, SHB, HIGHMEM_LO in *.
  change (2 ^ 47) with 140737488355328 in *. lia.
Qed.

Lemma sh_disj : forall P len F flagp, P mod 8 = 0 -> len mod 8 = 0 -> 0 < len -> 0 <= P -> P + len <= 2 ^ 47 ->
  F mod 64 = 0 -> (P + len <= F \/ F + 64 <= P) -> ABase.ablk F (F + 64) -> ABase.ablk flagp (flagp + 1) ->
  MemRel.disj_franges (EPI F flagp) (shadow_of P) (Z.of_nat (nshz P len)).
Proof.
  intros P len F flagp P8 L8 L0 P0 PL F64 DF BF BL.
  destruct (UncompressShadowA.mod_ex P 8 ltac:(lia) P8) as (a & Ea). destruct (UncompressShadowA.mod_ex len 8 ltac:(lia) L8) as (b & Eb).
  destruct (UncompressShadowA.mod_ex F 64 ltac:(lia) F64) as (q & Eq).
  assert (EN : Z.of_nat (nshz P len) = b) by (rewrite Ea, Eb; apply UncompressShadowA.nshz_al8; lia).
  pose proof (UncompressShadowA.sh_rng P) as RP. pose proof (UncompressShadowA.sh_rng F) as RF.
  intros y Hy Hin. rewrite EN in Hy. cbn [MemRel.in_franges] in Hin.
  unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in BF, BL. pose proof (@ATOP_hi rc) as AH.
  change (2 ^ 47) with 140737488355328 in *. lia.
Qed.

 
Lemma x_state : forall (M' m2 : mem) (F flagp pv S W WN : Z) (s : inflate_state),
  MemRel.agree_out (EPI F flagp) M' m2 ->
  MemRel.disj_franges (EPI F flagp) S 7176 -> (WN <> 0 -> MemRel.disj_franges (EPI F flagp) W WN) ->
  0 <= S -> S + 7176 <= 2 ^ 64 -> 0 <= W -> W + WN <= 2 ^ 64 ->
   
  ISLayout.isl_scalars psegsAUS AddrAUS.d_lenfix AddrAUS.d_distfix M' S
    (ISLayout.ISP pv W) s ->
  MemRel.cells psegsAUS M' (S + 168) 2 2 320 (arr_get (is_lens s)) ->
  MemRel.cells psegsAUS M' (S + 808) 2 2 288 (arr_get (is_work s)) ->
  MemRel.cells psegsAUS M' (S + 1384) 4 4 1444 (arr_get (is_codes s)) ->
  (WN <> 0 -> MemRel.cells psegsAUS M' W 1 1 WN (arr_get (is_window s))) ->
  ISLayout.isl_scalars psegsAUS AddrAUS.d_lenfix AddrAUS.d_distfix m2 S
    (ISLayout.ISP pv W) s
  /\ MemRel.cells psegsAUS m2 (S + 168) 2 2 320 (arr_get (is_lens s))
  /\ MemRel.cells psegsAUS m2 (S + 808) 2 2 288 (arr_get (is_work s))
  /\ MemRel.cells psegsAUS m2 (S + 1384) 4 4 1444 (arr_get (is_codes s))
  /\ (WN <> 0 -> MemRel.cells psegsAUS m2 W 1 1 WN (arr_get (is_window s))).
Proof.
  intros M' m2 F flagp pv S W WN s AG DS DW S0 S1 W0 W1 SC CL CW CC CWn.
  assert (DSub : forall a n, S <= a -> a + n <= S + 7176 -> MemRel.disj_franges (EPI F flagp) a n)
    by (intros a n H1 H2 x Hx; apply DS; lia).
  split; [exact (ISLayout.isl_scalars_agree psegsAUS _ _ _ M' m2 S _ _ SC AG ltac:(apply DSub; unfold ISLayout.isl_SIZE; lia)
                   S0 ltac:(unfold ISLayout.isl_SIZE; lia))|].
  split; [exact (MemRel.cells_agree_out psegsAUS _ M' m2 (S + 168) 2 2 320 _ AG ltac:(apply DSub; lia) ltac:(lia) ltac:(lia)
                   ltac:(lia) CL)|].
  split; [exact (MemRel.cells_agree_out psegsAUS _ M' m2 (S + 808) 2 2 288 _ AG ltac:(apply DSub; lia) ltac:(lia) ltac:(lia)
                   ltac:(lia) CW)|].
  split; [exact (MemRel.cells_agree_out psegsAUS _ M' m2 (S + 1384) 4 4 1444 _ AG ltac:(apply DSub; lia) ltac:(lia) ltac:(lia)
                   ltac:(lia) CC)|].
  intros HW. apply (MemRel.cells_agree_out psegsAUS _ M' m2 _ 1 1 WN _ AG); [| lia | lia | lia | exact (CWn HW)].
  intros x Hx. apply (DW HW). lia.
Qed.

 
Lemma x_shz : forall (M' m2 : mem) (F flagp pv S W WN : Z),
  MemRel.agree_out (EPI F flagp) M' m2 ->
  MemRel.disj_franges (EPI F flagp) (shadow_of pv) (Z.of_nat (nshz pv 112)) ->
  MemRel.disj_franges (EPI F flagp) (shadow_of S) (Z.of_nat (nshz S 7176)) ->
  (0 < WN -> MemRel.disj_franges (EPI F flagp) (shadow_of W) (Z.of_nat (nshz W WN))) ->
  0 <= W -> 0 <= WN ->
  shz0 psegsAUS M' pv 112 -> shz0 psegsAUS M' S 7176 -> (0 < WN -> shz psegsAUS M' W WN) ->
  shz0 psegsAUS m2 pv 112 /\ shz0 psegsAUS m2 S 7176 /\ (0 < WN -> shz psegsAUS m2 W WN).
Proof.
  intros M' m2 F flagp pv S W WN AG DP DS DW W0 N0 ZP ZS ZW.
  split; [exact (ShadowE1.shz0_agree psegsAUS _ M' m2 pv 112 AG DP ZP)|].
  split; [exact (ShadowE1.shz0_agree psegsAUS _ M' m2 S 7176 AG DS ZS)|].
  intros HW. exact (ShadowE1.shz_agree psegsAUS _ M' m2 W WN W0 HW AG (DW HW) (ZW HW)).
Qed.

 
Lemma x_out : forall (M' m2 : mem) (F flagp outp cap put : Z) (ob : arr),
  wr_at psegsAUS m2 outp cap -> AddrAUS.img_hi <= outp -> outp + cap <= 2 ^ 64 -> 0 <= put <= cap ->
  MemRel.cells psegsAUS M' outp 1 1 put (arr_get ob) ->
  MemRel.agree_out (EPI F flagp) M' m2 -> MemRel.disj_franges (EPI F flagp) outp put ->
  exists junk', rw_cells psegsAUS m2 outp [CB (length (arr_slice ob 0 put)) (to_bytes (arr_slice ob 0 put));
                                        CB (Z.to_nat (cap - zlength (arr_slice ob 0 put))) junk'].
Proof.
  intros M' m2 F flagp outp cap put ob WR OI OC PC CO AG D.
  pose proof WR as (W0 & W1 & W).
  assert (C2 : MemRel.cells psegsAUS m2 outp 1 1 put (arr_get ob))
    by exact (MemRel.cells_agree_out psegsAUS _ M' m2 outp 1 1 put _ AG ltac:(intros x Hx; apply D; lia) ltac:(lia) ltac:(lia)
                ltac:(lia) CO).
  pose proof (IbPostKitA.cells1_bytes_atA m2 outp put ob put C2 W0 ltac:(lia) ltac:(lia)) as B.
  assert (LEN : length (arr_slice ob 0 put) = Z.to_nat put) by (apply Nat2Z.inj; rewrite Z2Nat.id by lia; apply IbPostKitA.zlength_slice0A; lia).
  rewrite (IbPostKitA.zlength_slice0A ob put ltac:(lia)).
  destruct (IbPostKitA.rw_cb_of_wviewA m2 (outp + put) (Z.to_nat (cap - put)) ltac:(lia) ltac:(lia) ltac:(right; lia))
    as (junk & RT).
  { intros a Ha. pose proof (W (a - outp) ltac:(lia)) as Q. replace (outp + (a - outp)) with a in Q by lia. exact Q. }
  exists junk. apply IbPostKitA.rw_join1A.
  - split; [split|].
    + cbn [cells_wf cell_wf]. unfold to_bytes. rewrite length_map. split; [reflexivity | exact I].
    + cbn [cells_bytes cbytes]. rewrite app_nil_r. exact B.
    + cbn [cells_size csize]. rewrite Nat.add_0_r, LEN.
      pose proof (IbPostKitA.wr_subA m2 outp cap 0 put WR ltac:(lia) ltac:(lia) ltac:(lia)) as WS.
      rewrite Z.add_0_r in WS. rewrite ?Z2Nat.id by lia. exact WS.
  - apply (IbPostKitA.rw_atA _ (outp + put)); [cbn [csize]; rewrite LEN; lia | exact RT].
Qed.
End FXG.
