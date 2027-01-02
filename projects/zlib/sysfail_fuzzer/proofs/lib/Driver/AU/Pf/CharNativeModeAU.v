(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Walk RunConst AddrEval Frame Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzRepsCAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzWriteIdlePfAU GzWriteIdlePf2AU CharNativeGuardAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.
Import ListNotations.
Open Scope Z_scope.
Local Notation gd:=GzRepsCAU.gz_defrepCA.
Local Notation gi:=GzRepsCAU.gz_infrepCA.
Local Notation handle:=(GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation wz z:=(Z_to_bv 64 z).
Section Guard.
  Context {rc:runConstT}.
  Variables (R:footprint) (Q:machine_state->Prop) (F:bvmap 5 word) (fc:bv 32) (m:word->option byte).
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31:word.
  Local Notation ev ip regs := (evtF psegsAUS R Q (MS regs F ip fc None m (seg_rom psegsAUS))).
  Local Notation pc ofs := (wz (addr! (AddrAUS.f_gzputc+ofs))).
  Lemma guard d LBL p g :
    handle m d LBL p g -> 0<p -> mem_inv psegsAUS m -> gz_fpA R p -> rng R AddrAUS.img_lo (AddrAUS.img_hi-AddrAUS.img_lo) ->
    (gz_mode g=GZ_WRITE -> gz_err g=0 \/ gz_again g<>0 ->
      ev (wz AddrAUS.f_gz_error) (mkR (pc 0x174) x2 x3 x4 x5 x6 x7 x8 x9 (wz p) (wz 0) (wz 0)
        x13 x14 x15 x16 x17 x18 x19 (wz p) x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)) ->
    (gz_mode g<>GZ_WRITE \/ (gz_err g<>0 /\ gz_again g=0) -> forall u v,
      ev (pc 0x2d0) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) u v
        x13 x14 x15 x16 x17 x18 x19 (wz p) x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev (pc 0xf8) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      x13 x14 x15 x16 x17 x18 x19 (wz p) x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros [[REP [_ WR]] _] POS MI FP RI OK FAIL.
    destruct (GzWriteIdlePfAU.gzwi_cellsA gd gi m _ p g REP) as (MODE & _ & BK & RG & MODES).
    assert (MD:0<=gz_mode g<2^31) by (destruct MODES as [->| ->];unfold GZ_READ,GZ_WRITE;lia).
    eapply CharNativeGuardAU.mode_guard;try solve [eassumption].
    - intros W. change (gz_mode g=GZ_WRITE) in W.
      pose proof (WR W) as (_ & (WOK & _) & _).
      destruct (GzWriteIdlePf2AU.gzwi_err_cellsA gd gi m _ p g REP) as (ER & AGAIN & _).
      assert (ERB: -2^31<=gz_err g<2^31).
      { destruct RG as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ERB & _);exact ERB. }
      assert (AG:0<=gz_again g<2^31) by (destruct WOK as (_ & _ & _ & _ & _ & [->| ->] & _);lia).
      eapply CharNativeGuardAU.error_guard;try solve [eassumption|apply USpTac.sx32_small;exact ERB].
      + exact (OK W).
      + intros N A. apply FAIL. right;now split.
    - intros N. apply FAIL. left;exact N.
  Qed.
End Guard.
