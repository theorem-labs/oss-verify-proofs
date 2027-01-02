(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2W.RtIInitRepAX — the inflate rep at inflateInit2_'s end (g-residue,           ; item (b) text 2, ISR_INITA's
      discharger).  NEW.
    [isrA_init]: from IREPq haII of the model's fresh state (unit-d's RtIinitRepA.iar_repR_IREPq_kept gives it from
    iar_repR + iar_keptR), the fresh istate's RtIRepAX.isrA, for a 7160-byte junk.  The model facts are the plain row's:
    IREL_init_wb, ATY and PATIq as W5N/P/Zn_iinit_wb l.347-359 proves them, and IREL2's translation / invariant as
    M0J/IRep.isr_init_wb's second bullet.
    r3: [isrA_init_kept], ISR_INITA's D2 premise list (unit-d        s3) plus [Z.of_nat (length junk) = 7160]
    after the kept bytes (notes/iinit-len), at isr := isrA: [isrA_init] over RtIinitRepA r2's
    [iar_repR_IREPq_kept].  The kept-bytes premise is RtIinitRepA.iar_keptD, whose body RtIinitJ's iar_keptR is to
    have (              ), so ISR_INITA at RtIinitJ.iar_keptR takes this lemma by [exact]. *)
(* [A14] g-residue            DEV draft (ASan 1.4 edition), from the d11-asan stage copy: the fresh block is 7176 bytes; the model reduction uses ZG_iinit_kit 1.4's ired14A (reqwrap / reqbits); isrA_init_kept (1.3.1: iar_repR + the kept junk) is REPLACED by isrA_init14 over             's iar_repR14 (RtIinitJ14_cells         , at the round trip's allocator and opaque 0) and RtIinitRepA 1.4's iar_repR14_IREPq. ISR_INITA's consumers (RtIinitAXJK, RtRunInitKA, RtM2FileAX) take its new premise list. Not built. *)
From Stdlib Require Import ZArith List Lia Bool FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Zn_ireset2_wb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.RefInflateSafeTY ubsan_halts.Z.RefInflateInit1
  ubsan_halts.Z.RefInflateInit_run ubsan_halts.Z.ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZG.ZTaintI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.ZApi
  ubsan_halts.Spec.ZInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep
  AsanOnly.W5A.A.ZG_iinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5AC.AI.Z_zriA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.GzIA.IA_InitR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5R.P.Z_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zn_iinit_wb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr Core.M0J.TrLeave
  Core.M0J.IStepE.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.IRep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.I3Init ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.Zg_infl_iface_flA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA AsanOnly.ZL2W.RtIRepAX
  AsanOnly.ZL2W.RtIinitJ AsanOnly.ZL2W.RtIinitRepA AsanOnly.ZL2W.RtIinitJ14_cells.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
#[local] Existing Instance harness_allocator.
 Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_drep Asan.A.ZG_drep.
Local Notation psegs := RtImageA.rta_psegs.
Local Notation mem := (word -> option byte).
Import ListNotations.
Open Scope Z_scope.
#[local] Transparent the_zapi.

(** W5N/P/Zn_iinit_wb's two tactics, copied (they are local to its Sections) *)
Ltac w5_cases H v :=
  let C := fresh "C" in pose proof (iwb_w5_cases _ H) as C;
  repeat match goal with
         | C : (_ \/ _) \/ _ |- _ => destruct C as [C | C]
         | C : v = _ \/ _ |- _ => destruct C as [-> | C]
         end; try subst v.
Ltac iinit_red_wb HB :=
  unfold iinit_of_wb, ireset_s, s_pre, is_of_oracle, lay_ref;
  cbn [lay_mode lay_last lay_wrap lay_havedict lay_flags lay_dmax lay_check lay_total lay_head lay_wbits lay_wsize lay_whave lay_wnext lay_window lay_hold lay_bits
       lay_length lay_offset lay_extra lay_lencode lay_distcode lay_lenbits lay_distbits lay_ncode lay_nlen lay_ndist lay_have lay_next lay_lens lay_work lay_codes
       lay_sane lay_back lay_was il_S il_As il_Aw il_NI il_NO win_addr cp_addr];
  ired14A.

Lemma isrA_init : forall (A wb S : Z) (junk : list byte) (m : mem),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.iar_wb_ok wb -> Z.of_nat (length
    junk) = 7176 ->
  IREPq haII psegs m (mkIL S A 0 0 0) (iinit_of_wb
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5R.P.Z_dinit_kit.orc junk) wb) (iz_z (zi_init_wb
    wb)) ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.isrA
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.I3Init.iW
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.fit 7176 (map bv_unsigned junk))
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.bA A, A) wb) m S.
Proof.
  intros A wb S junk m HB0 LEN IQ.
  assert (HB : iwb_w5 wb) by (unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.iar_wb_ok in HB0; unfold iwb_w5,
    iwb_zl; lia).
  assert (EF : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.fit 7176 (map bv_unsigned
    junk) = map bv_unsigned junk).
  { assert (LN : length junk = Z.to_nat 7176) by (apply Nat2Z.inj; rewrite Z2Nat.id by lia; exact LEN).
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.fit. rewrite length_map.
      rewrite <- LN. rewrite Nat.sub_diag. cbn [repeat]. rewrite app_nil_r.
    rewrite <- (length_map (fun b : byte => bv_unsigned b) junk). apply firstn_all. }
  rewrite EF.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.IRep.iwb_w5_ok wb HB) as ZOK.
  assert (HI : IREL (iinit_of_wb (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5R.P.Z_dinit_kit.orc
    junk) wb) (zi_init_wb wb))
    by (apply IREL_init_wb; apply
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Zn_iinit_wb.iwb_w5_bad; exact HB).
  assert (HT : ATY (iinit_of_wb (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5R.P.Z_dinit_kit.orc
    junk) wb)).
  { unfold ATY. iinit_red_wb HB. split; [apply ty16_init|]. split; [apply ty16_init| apply ty32_init]. }
  assert (EWB : is_window_blk (iinit_of_wb
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5R.P.Z_dinit_kit.orc junk) wb) = None) by
    (iinit_red_wb HB; reflexivity).
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.isrA_intro _ m S (zi_init_wb
    wb) (iinit_of_wb (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5R.P.Z_dinit_kit.orc junk) wb)).
  - exists (mkIL S A 0 0 0), (iinit_of_wb
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5R.P.Z_dinit_kit.orc junk) wb).
    split.
    { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.chA,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.iw_optA,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.Zg_infl_iface_flA.i_chunksN, ichunks,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.I3Init.iW. cbn [IRealS.ii_w IRealS.ii_s
      option_map app]. rewrite EWB.
      cbn [app il_As]. reflexivity. }
    split; [reflexivity|]. split; [exact IQ|]. split; [exact HI|]. split; [exact HT|].
    left; unfold PATIq0. w5_cases HB wb; iinit_red_wb HB;
      (split; [first [left; reflexivity | right; left; reflexivity | right; right; left; reflexivity | right; right; right; reflexivity]|]);
      (split; [first [left; vm_compute; split; discriminate
                     | right; split; [intros HZ; vm_compute in HZ; discriminate HZ|]; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|];
                       left; split; reflexivity]|]);
      (split; [reflexivity|]);
      (split; [right; split; [reflexivity| left; reflexivity]|]); (split; [unfold HEAD, FLAGS, HCRC; lia|]);
      (split; [left; reflexivity|]); (split; [left; reflexivity|]);
      intros i Hi; unfold arr_make in Hi; rewrite arr_len_init in Hi; lia.
  - split; [exact HI|]. split; [exact HT|].
    split; [apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.IRep.init_state_tr_wb|]. split;
      [apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.IRep.init_strm_tr_wb; exact HB|].
    split.
    + split; [| split].
      * exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.I3Init.UIW_okb (map bv_unsigned junk)
        wb ZOK).
      * intros Hw. change (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits (IRealS.ii_x
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.I3Init.iW (map bv_unsigned junk)
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.bA A, A) wb)) = 0) in Hw.
        rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.I3Init.iW_wbits in Hw. rewrite
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.I3Init.iW_wrap,
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.I3Init.iW_mode.
        split; [clear - HB Hw; w5_cases HB wb; first [intros E; vm_compute in E; discriminate E | vm_compute in Hw; discriminate Hw]|].
        split; [left; reflexivity| reflexivity].
      * change (ubsan_halts.ZlibSpec.zmodel.InflateState.is_bits (IRealS.ii_x
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.I3Init.iW (map bv_unsigned junk)
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.bA A, A) wb)) <= 39). vm_compute.
        discriminate.
    + w5_cases HB wb; vm_compute; repeat split; first [discriminate | reflexivity].
  - rewrite EWB. split; intros _; reflexivity.
Qed.

(** [A14] ISR_INITA's body at isr := isrA at 1.4:             's iar_repR14 (the round trip's allocator, opaque 0); no kept bytes *)
Lemma isrA_init14 : forall (m : mem) (S A wb : Z) (junk : list byte),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.iar_wb_ok wb ->
  RtIinitJ14_cells.iar_repR14 m S A wb
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.IAR_ZALLOC
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.IAR_ZFREE 0 ->
  Z.of_nat (length junk) = 7176 ->
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.GzIA.IA_InitR.iar_wrap wb = 0 -> rw_cells psegs
    m (S + 96) [C8 (Z_to_bv 64 (zs_adler (iz_z (zi_init_wb wb))))]) ->
  ichunk_ok haII A 7176 -> istrm_ok haII S ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart S 112 A 7176 ->
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.A.ZG_drep.sh_apart S A 7176 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.A.ZG_drep.sh_apart S S 112 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIRepAX.isrA
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.I3Init.iW
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.Monad.fit 7176 (map bv_unsigned junk))
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.bA A, A) wb) m S.
Proof.
  intros m S A wb junk WB REP LEN RAW ICH ISO AP SH1 SH2.
  apply (isrA_init A wb S junk m WB LEN).
  exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.ZL2W.RtIinitRepA.iar_repR14_IREPq m S A wb
    junk WB REP RAW ICH ISO AP SH1 SH2).
Qed.

