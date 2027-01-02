(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require InflateBackStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateBackWinA InflateBackWinFactsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ZtRepA ZtRepLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
Lemma sc_win_blkA_app4 : forall (LA0 : list ablk3) b4 b3 b2 b1, sc_win_blkA (LA0 ++ [b4; b3; b2; b1]) = Some b4.
Proof.
  intros LA0 b4 b3 b2 b1. unfold sc_win_blkA. rewrite length_app. cbn [length].
  replace (length LA0 + 4 - 4)%nat with (length LA0) by lia. rewrite nth_error_app2 by lia.
  rewrite Nat.sub_diag. reflexivity.
Qed.
Lemma arr_slice_nat_mapA : forall {A} (a : parr A) n ofs,
  arr_slice_nat a ofs n = map (fun i => arr_get a (ofs + Z.of_nat i)) (seq 0 n).
Proof.
  intros A a n. induction n as [|n IH]; intros ofs; [reflexivity|].
  cbn [arr_slice_nat seq map]. rewrite Z.add_0_r. f_equal. rewrite IH, <- seq_shift, map_map.
  apply map_ext. intros i. f_equal. lia.
Qed.
Local Transparent arr_slice.
Lemma zbytes_winA : forall t, zbytesA (win_bytesA t)
  = CB (Z.to_nat InflateBackStmtA.WIN_A) (to_bytes (arr_slice (DslZlibS.zt_win t) 0 InflateBackStmtA.WIN_A)).
Proof.
  intros t. unfold zbytesA, win_bytesA, arr_slice, to_bytes. rewrite arr_slice_nat_mapA.
  replace (Z.to_nat InflateBackStmtA.WIN_A) with (N.to_nat OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.SC_WIN) by reflexivity.
  rewrite length_map, length_seq. f_equal; try (rewrite map_map; apply map_ext; intros i; reflexivity).
Qed.
Section WinLaws.
  Theorem trepA_win_get_ok : InflateBackWinA.TREP_WIN_GET_A trepA.
  Proof.
    intros m t LA HA LA0 p4 A4 b3 b2 b1 (IH & WR & _) ELA.
    destruct WR as (_ & b & Eb & _ & RW). rewrite ELA, sc_win_blkA_app4 in Eb. injection Eb as <-.
    rewrite zbytes_winA in RW. exact RW.
  Qed.
  Theorem trepA_win_tfp_ok : InflateBackWinA.TREP_WIN_TFP_A tfpA.
  Proof. intros t w LA HA a. reflexivity. Qed.
  Theorem trepA_win_set_ok : InflateBackWinA.TREP_WIN_SET_A trepA tfpA.
  Proof.
    intros m m' t LA HA LA0 p4 A4 b3 b2 b1 w (IH & WR & HR & ND & VP & RA & IB & VR & NDV) ELA IHI WL WG RW' KP.
    set (t' := DslZlibS.zt_set_win t w).
    assert (EH : DslZlibS.zt_heads t' = DslZlibS.zt_heads t) by reflexivity.
    assert (Eb : sc_win_blkA LA = Some (p4, A4, 32784)) by (rewrite ELA; apply sc_win_blkA_app4).
    assert (AG : forall x, 0 <= x < 2^64 -> tfpA t LA HA x -> ~ (A4 + 16 <= x < A4 + 16 + InflateBackStmtA.WIN_A) ->
                 m' (Mem.wa x) = m (Mem.wa x))
      by (intros x Hx0 Ht Hn; exact (proj1 (KP x Hx0 (conj Ht Hn)))).
    assert (WOUT : forall r x, In r (flat_map (view_rangesA HA t) (DslZlibS.zt_ibufs t)
                                     ++ flat_map (head_rangesA HA) (DslZlibS.zt_heads t)) ->
                     fst r <= x < fst r + snd r -> ~ (A4 + 16 <= x < A4 + 16 + InflateBackStmtA.WIN_A)).
    { intros r x Hr Hx Hw. unfold trep_rangesA in RA. rewrite Eb in RA.
      refine (InflateBackWinFactsA.apart_app_midA [] _ _ _ r x RA (or_introl eq_refl) Hr _ Hx).
      unfold ArmStmtSAU.ab3_addr. cbn [fst snd]. unfold InflateBackStmtA.WIN_A in Hw.
      change (Z.of_N OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.SC_WIN) with 32768. lia. }
    split; [| split; [| split; [| split; [exact ND| split; [exact VP| split; [exact RA| split; [exact IB| split; [| exact NDV]]]]]]]].
    - destruct IH as (h & e & n & c & emax & nmax & cmax & pad & RW & PL & REL).
      exists h, e, n, c, emax, nmax, cmax, pad. split; [| split; [exact PL| exact REL]].
      apply (InflateBackWinFactsA.ihdr_cellsA_keep m m' h e n c emax nmax cmax pad RW). intros x Hx0 HI.
      apply AG; [exact Hx0| left; exact HI|]. unfold LibRepA.ihdr_rangeA in HI. unfold InflateBackStmtA.WIN_A. lia.
    - destruct WR as (L4 & b' & Eb' & Sz & _). split; [exact L4|]. rewrite Eb in Eb'. injection Eb' as <-.
      exists (p4, A4, 32784). split; [exact Eb|]. split; [exact Sz|].
      rewrite zbytes_winA. exact RW'.
    - apply Forall_forall. intros e He. pose proof (proj1 (Forall_forall _ _) HR e He) as HE.
      apply (head_repA_frame m m' LA HA e HE). intros x Hx0 (r & Hr & Hx).
      apply AG; [exact Hx0| exact (tfpA_of_range t LA HA r x (head_rangeA_in t LA HA e r He Hr) Hx)|].
      apply (WOUT r x); [apply in_or_app; right; apply in_flat_map; exists e; auto| exact Hx].
    - apply Forall_forall. intros e He. pose proof (proj1 (Forall_forall _ _) VR e He) as VE.
      apply (InflateBackWinFactsA.view_repA_heads m' LA HA t t' e EH). apply (view_repA_frame m m' LA HA t e VE).
      intros x Hx0 (r & Hr & Hx).
      apply AG; [exact Hx0| exact (tfpA_of_range t LA HA r x (view_rangeA_in t LA HA e r He Hr) Hx)|].
      apply (WOUT r x); [apply in_or_app; left; apply in_flat_map; exists e; auto| exact Hx].
  Qed.
End WinLaws.
