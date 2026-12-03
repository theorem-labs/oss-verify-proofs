(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg StackA GzCallAU GzDpostSeqAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_strlenA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrorStrlenKeepSAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS.
#[local] Abbreviation AM_STKA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK.

Section GzErrorMsgPreSA.
  Context {rc : runConstT}.

   
  Lemma gea_shz0_cellA : forall (m : mem) (P len : Z) (x : word),
    shz0 psegsA m P len ->
    shadow_of P <= bv_unsigned x < shadow_of P + Z.of_nat (nshz P len) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= bv_unsigned x ->
    m x = Some (Z_to_bv 8 0).
  Proof.
    intros m P len x SZ Hx HI.
    unfold shz0, u8ro in SZ. destruct SZ as (_ & _ & RD).
    assert (Hi : (Z.to_nat (bv_unsigned x - shadow_of P) < length (repeat (Z_to_bv 8 0) (nshz P len)))%nat)
      by (rewrite repeat_length; lia).
    specialize (RD _ Hi).
    rewrite repeat_length in Hi.
    rewrite nth_error_repeat in RD by lia.
    rewrite Z2Nat.id in RD by lia.
    replace (shadow_of P + (bv_unsigned x - shadow_of P)) with (bv_unsigned x) in RD by lia.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa in RD. rewrite Z_to_bv_bv_unsigned in RD.
    rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.ref_mrd_overlay m x (or_intror HI)) in RD.
    exact RD.
  Qed.

   
  Lemma gea_strlen_chgA : forall (m m' : mem) (lo q D : Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_strlenA.strlen_keptA m m' q ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsA m q D ->
    AM_STKA <= D -> lo <= q - AM_STKA -> HIGHMEM_LO <= q - D -> q <= 2 ^ 47 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzCallAU.gz_stk_chgA psegsA lo q m m'.
  Proof.
    intros m m' lo q D (AG & SZ' & DEF & _) SZ HD HLO HHM HQ.
    assert (AMV : AM_STKA = 4096) by reflexivity.
    assert (HM0 : 0 <= HIGHMEM_LO) by (vm_compute; discriminate).
    assert (IMS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= HIGHMEM_LO / 8 + SHB)
      by (vm_compute; discriminate).
    split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzErrorStrlenKeepSAU.gea_wmono_of_definedA m m' DEF)|].
    intros x Hx.
    pose proof (bv_unsigned_in_range 64 x) as XR. unfold bv_modulus in XR.
    change (2 ^ Z.of_N 64) with (2 ^ 64) in XR.
     
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzDpostSeqAU.shadow_of_val (q - AM_STKA)) as SV.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzDpostSeqAU.nshz_val (q - AM_STKA) AM_STKA
                  ltac:(lia) ltac:(lia)) as NV.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzDpostSeqAU.shadow_of_val (q - D)) as SVD.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.GzDpostSeqAU.nshz_val (q - D) D ltac:(lia) ltac:(lia)) as NVD.
    destruct (Z_lt_le_dec (bv_unsigned x) (shadow_of (q - AM_STKA))) as [L1|L1];
      [| destruct (Z_lt_le_dec (bv_unsigned x) (shadow_of (q - AM_STKA) + Z.of_nat (nshz (q - AM_STKA) AM_STKA)))
           as [L2|L2]].
    - apply AG. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges]. lia.
    -  
      assert (HI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= bv_unsigned x).
      { rewrite SV in L1. Z.div_mod_to_equations. lia. }
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZ, SZ'.
      rewrite (gea_shz0_cellA m' (q - AM_STKA) AM_STKA x SZ' (conj L1 L2) HI).
      symmetry. apply (gea_shz0_cellA m (q - D) D x SZ); [| exact HI].
      rewrite SV in L1, L2. rewrite NV in L2. rewrite SVD, NVD.
      Z.div_mod_to_equations. lia.
    - apply AG. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_out.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges]. lia.
  Qed.
End GzErrorMsgPreSA.
