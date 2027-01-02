(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg ShadowA StackA StderrW0A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a Callee6a CalleeI6a RtCellsA ShadowE1 DeflKitA6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_strlenA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS.
#[local] Abbreviation segs6A := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs.
#[local] Abbreviation stk_outA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out.
#[local] Abbreviation AM_STKA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK.
#[local] Abbreviation shadow_ofA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of.
#[local] Abbreviation nshzA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz.

Section GzErrorStrlenKeepSAU.
  Context {rc : runConstT}.

   
  Lemma gea_wmono_of_definedA : forall (m m' : mem),
    (forall x, m x <> None -> m' x <> None) -> wmono psegsA m m'.
  Proof.
    intros m m' D x W. unfold wview in *.
    destruct (m' x) as [b'|] eqn:E'; [discriminate|].
    destruct (m x) as [b|] eqn:E; [exfalso; apply (D x); [rewrite E; discriminate | exact E']|].
    exact W.
  Qed.

   
  Lemma gea_strlen_ok_keepA : forall (RNG : footprint) (m m' : mem) (sp s : Z) (str slack : list byte),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_strlenA.strlen_okA RNG m sp s str slack ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_strlenA.strlen_keptA m m' sp ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.disj_franges (stk_outA sp AM_STKA) s
      (Z.of_nat (length str + S (length slack))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.disj_franges (stk_outA sp AM_STKA) (shadow_ofA s)
      (Z.of_nat (nshzA s (Z.of_nat (length str) + 1))) ->
    (forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges (stk_outA sp AM_STKA) x ->
       ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_lo <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeI6a.rt_real_slots m' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_strlenA.strlen_okA RNG m' sp s str slack.
  Proof.
    intros RNG m m' sp s str slack SK (AG & SZ' & DEF & MI') DSTR DSH DIMG RRS'.
    destruct SK as (RD & NN & SL & S0 & SB & SHZ & AW & RTC & RRS & MI0 & HL0 & S47 & SZ0 & MAP & SEP & FIMG & FSTK & FSTR & FWIN).
    assert (SHZ' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz segs6A m' s (Z.of_nat (length str) + 1)).
    { exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ShadowE1.shz_agree segs6A (stk_outA sp AM_STKA) m m' s
               (Z.of_nat (length str) + 1) S0 ltac:(lia) AG DSH SHZ). }
    assert (AW' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m' s (Z.of_nat (length str) + 1)).
    { exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StderrW0A.asan_win_wmonoA m m' s _ AW (gea_wmono_of_definedA m m' DEF)). }
    assert (RTC' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m').
    { exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.DeflKitA6a.rt_cellsA_agree (stk_outA sp AM_STKA) m m' RTC AG DIMG). }
    assert (MAP' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m' (sp - AM_STKA) AM_STKA).
    { intros x Hx. apply DEF. exact (MAP x Hx). }
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_strlenA.strlen_okA.
    refine (conj _ (conj NN (conj SL (conj S0 (conj SB (conj SHZ' (conj AW' (conj RTC' (conj RRS' (conj MI'
             (conj HL0 (conj S47 (conj SZ' (conj MAP' (conj SEP (conj FIMG (conj FSTK (conj FSTR FWIN)))))))))))))))))).
     
    etransitivity; [| exact RD].
    exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.rdn_agree_out segs6A (stk_outA sp AM_STKA) m m' s
             (length str + S (length slack)) AG DSTR S0 ltac:(lia)).
  Qed.
End GzErrorStrlenKeepSAU.
