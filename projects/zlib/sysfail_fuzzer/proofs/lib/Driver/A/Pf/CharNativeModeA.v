(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Walk RunConst AddrEval Frame Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzRepsCA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzWriteIdlePfA GzWriteIdlePf2A CharNativeGuardA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.
Import ListNotations.
Open Scope Z_scope.
Local Notation gd:=GzRepsCA.gz_defrepCA.
Local Notation gi:=GzRepsCA.gz_infrepCA.
Local Notation handle:=(GzWriteSA.gz_ahandleA gd gi GzRhinvCA.gz_rhinvCA).
Local Notation wz z:=(Z_to_bv 64 z).
Section Guard.
  Context {rc:runConstT}.
  Variables (R:footprint) (Q:machine_state->Prop) (F:bvmap 5 word) (fc:bv 32) (m:word->option byte).
  Variables x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31:word.
  Local Notation ev ip regs := (evtF psegsAS R Q (MS regs F ip fc None m (seg_rom psegsAS))).
  Local Notation pc ofs := (wz (addr! (AddrAS.f_gzputc+ofs))).
  Lemma guard d LBL p g :
    handle m d LBL p g -> 0<p -> mem_inv psegsAS m -> gz_fpA R p -> rng R AddrAS.img_lo (AddrAS.img_hi-AddrAS.img_lo) ->
    (gz_mode g=GZ_WRITE -> gz_err g=0 \/ gz_again g<>0 ->
      ev (wz AddrAS.f_gz_error) (mkR (pc 0x16c) x2 x3 x4 x5 x6 x7 x8 x9 (wz p) (wz 0) (wz 0)
        x13 x14 x15 x16 x17 x18 x19 (wz p) x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)) ->
    (gz_mode g<>GZ_WRITE \/ (gz_err g<>0 /\ gz_again g=0) -> forall u v,
      ev (pc 0x290) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (-1)) u v
        x13 x14 x15 x16 x17 x18 x19 (wz p) x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)) ->
    ev (pc 0xf8) (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      x13 x14 x15 x16 x17 x18 x19 (wz p) x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31).
  Proof.
    intros [[REP [_ WR]] _] POS MI FP RI OK FAIL.
    destruct (GzWriteIdlePfA.gzwi_cellsA gd gi m _ p g REP) as (MODE & _ & BK & RG & MODES).
    assert (MD:0<=gz_mode g<2^31) by (destruct MODES as [->| ->];unfold GZ_READ,GZ_WRITE;lia).
    eapply CharNativeGuardA.mode_guard;try solve [eassumption].
    - intros W. change (gz_mode g=GZ_WRITE) in W.
      pose proof (WR W) as (_ & (WOK & _) & _).
      destruct (GzWriteIdlePf2A.gzwi_err_cellsA gd gi m _ p g REP) as (ER & AGAIN & _).
      assert (ERB: -2^31<=gz_err g<2^31).
      { destruct RG as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ERB & _);exact ERB. }
      assert (AG:0<=gz_again g<2^31) by (destruct WOK as (_ & _ & _ & _ & _ & [->| ->] & _);lia).
      eapply CharNativeGuardA.error_guard;try solve [eassumption|apply USpTac.sx32_small;exact ERB].
      + exact (OK W).
      + intros N A. apply FAIL. right;now split.
    - intros N. apply FAIL. left;exact N.
  Qed.
End Guard.
