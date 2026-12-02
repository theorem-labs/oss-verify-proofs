(* unit-d            B 1.4 (reader of RtIinitRepB, whose 1.4 theorem is iar_repR14_IREPq): ZL2W/RtIInitRepBX = my ASan 1.4 RtIInitRepAX (                ) by             's                        with                                 *)
(** * ZL2W.RtIInitRepAX — the inflate rep at inflateInit2_'s end (g-residue,           ; item (b) text 2, ISR_INITA's
      discharger).  NEW.
    [isrA_init]: from IREPq haII of the model's fresh state (unit-d's RtIinitRepB.iar_repR_IREPq_kept gives it from
    iar_repR + iar_keptR), the fresh istate's RtIRepBX.isrA, for a 7160-byte junk.  The model facts are the plain row's:
    IREL_init_wb, ATY and PATIq as W5N/P/Zn_iinit_wb l.347-359 proves them, and IREL2's translation / invariant as
    M0J/IRep.isr_init_wb's second bullet.
    r3: [isrA_init_kept], ISR_INITA's D2 premise list (unit-d        s3) plus [Z.of_nat (length junk) = 7160]
    after the kept bytes (notes/iinit-len), at isr := isrA: [isrA_init] over RtIinitRepB r2's
    [iar_repR_IREPq_kept].  The kept-bytes premise is RtIinitRepB.iar_keptD, whose body RtIinitJ's iar_keptR is to
    have (              ), so ISR_INITA at IJ.iar_keptR takes this lemma by [exact]. *)
(* [A14] g-residue            DEV draft (ASan 1.4 edition), from the d11-asan stage copy: the fresh block is 7176 bytes; the model reduction uses ZG_iinit_kit 1.4's ired14A (reqwrap / reqbits); isrA_init_kept (1.3.1: iar_repR + the kept junk) is REPLACED by isrA_init14 over             's ibr_repR14 (RtIinitJ14B_cells         , at the round trip's allocator and opaque 0) and RtIinitRepB 1.4's iar_repR14_IREPq. ISR_INITA's consumers (RtIinitAXJK, RtRunInitKA, RtM2FileAX) take its new premise list. Not built. *)
From Stdlib Require Import ZArith List Lia Bool FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zn_ireset2_wb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZProg ZIface InflateState RefInflateSafeTY RefInflateInit1 RefInflateInit_run
  ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZG Require Import ZTaintI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import ZApi ZInst.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_iinit_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_zriA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_InitR.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_dinit_kit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zn_iinit_wb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.Tr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrLeave
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IStepE.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IRep.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.I3Init OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zg_infl_iface_flA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB RtIRepBX RtIinitJB RtIinitRepB RtIinitJ14B_cells.
Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Module RMSA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpecA.
Module I3I := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.I3Init.
Module SM := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.Monad.
Module IIR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_InitR.
Module ZDK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_dinit_kit.
Module IRP := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IRep.
Module IRA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIRepBX.
Module ZFA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zg_infl_iface_flA.
Module IJ := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIinitJB.
Module RIR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIinitRepB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Module ZDR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Module ZGD := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Local Notation psegs := RtImageB.rtb_psegs.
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
  IIR.ibr_wb_ok wb -> Z.of_nat (length junk) = 7176 ->
  IREPq haII psegs m (mkIL S A 0 0 0) (iinit_of_wb (ZDK.orc junk) wb) (iz_z (zi_init_wb wb)) ->
  IRA.isrA (I3I.iW (SM.fit 7176 (map bv_unsigned junk)) (RMSA.bA A, A) wb) m S.
Proof.
  intros A wb S junk m HB0 LEN IQ.
  assert (HB : iwb_w5 wb) by (unfold IIR.ibr_wb_ok in HB0; unfold iwb_w5, iwb_zl; lia).
  assert (EF : SM.fit 7176 (map bv_unsigned junk) = map bv_unsigned junk).
  { assert (LN : length junk = Z.to_nat 7176) by (apply Nat2Z.inj; rewrite Z2Nat.id by lia; exact LEN).
    unfold SM.fit. rewrite length_map. rewrite <- LN. rewrite Nat.sub_diag. cbn [repeat]. rewrite app_nil_r.
    rewrite <- (length_map (fun b : byte => bv_unsigned b) junk). apply firstn_all. }
  rewrite EF.
  pose proof (IRP.iwb_w5_ok wb HB) as ZOK.
  assert (HI : IREL (iinit_of_wb (ZDK.orc junk) wb) (zi_init_wb wb))
    by (apply IREL_init_wb; apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zn_iinit_wb.iwb_w5_bad; exact HB).
  assert (HT : ATY (iinit_of_wb (ZDK.orc junk) wb)).
  { unfold ATY. iinit_red_wb HB. split; [apply ty16_init|]. split; [apply ty16_init| apply ty32_init]. }
  assert (EWB : is_window_blk (iinit_of_wb (ZDK.orc junk) wb) = None) by (iinit_red_wb HB; reflexivity).
  apply (IRA.isrA_intro _ m S (zi_init_wb wb) (iinit_of_wb (ZDK.orc junk) wb)).
  - exists (mkIL S A 0 0 0), (iinit_of_wb (ZDK.orc junk) wb).
    split.
    { unfold IRA.chA, IRA.iw_optA, ZFA.i_chunksN, ichunks, I3I.iW. cbn [GR.ii_w GR.ii_s option_map app]. rewrite EWB.
      cbn [app il_As]. reflexivity. }
    split; [reflexivity|]. split; [exact IQ|]. split; [exact HI|]. split; [exact HT|].
    (* B: B's Z_zriA.PATIq is Z_irep.PATIq /\ bk_ok (       's [N4a] P4); bk_ok closes as B's Z_iinitA2 l.311 does
       (            's B hand edit of the 1.3.1 B text, carried over by unit-d) *)
    apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_zriA.PATIq_intro;
      [| unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_zriA.bk_ok, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_zriA.bkmax;
         w5_cases HB wb; iinit_red_wb HB; cbn; lia].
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
    split; [apply IRP.init_state_tr_wb|]. split; [apply IRP.init_strm_tr_wb; exact HB|].
    split.
    + split; [| split].
      * exact (I3I.UIW_okb (map bv_unsigned junk) wb ZOK).
      * intros Hw. change (SS.is_wbits (GR.ii_x (I3I.iW (map bv_unsigned junk) (RMSA.bA A, A) wb)) = 0) in Hw.
        rewrite I3I.iW_wbits in Hw. rewrite I3I.iW_wrap, I3I.iW_mode.
        split; [clear - HB Hw; w5_cases HB wb; first [intros E; vm_compute in E; discriminate E | vm_compute in Hw; discriminate Hw]|].
        split; [left; reflexivity| reflexivity].
      * change (SS.is_bits (GR.ii_x (I3I.iW (map bv_unsigned junk) (RMSA.bA A, A) wb)) <= 39). vm_compute. discriminate.
    + w5_cases HB wb; vm_compute; repeat split; first [discriminate | reflexivity].
  - rewrite EWB. split; intros _; reflexivity.
Qed.

(** [A14] ISR_INITA's body at isr := isrA at 1.4:             's ibr_repR14 (the round trip's allocator, opaque 0); no kept bytes *)
Lemma isrA_init14 : forall (m : mem) (S A wb : Z) (junk : list byte),
  IIR.ibr_wb_ok wb ->
  RtIinitJ14B_cells.ibr_repR14 m S A wb IIR.IBR_ZALLOC IIR.IBR_ZFREE 0 ->
  Z.of_nat (length junk) = 7176 ->
  (IIR.ibr_wrap wb = 0 -> rw_cells psegs m (S + 96) [C8 (Z_to_bv 64 (zs_adler (iz_z (zi_init_wb wb))))]) ->
  ichunk_ok haII A 7176 -> istrm_ok haII S -> ZDR.apart S 112 A 7176 -> ZGD.sh_apart S A 7176 ->
  ZGD.sh_apart S S 112 ->
  IRA.isrA (I3I.iW (SM.fit 7176 (map bv_unsigned junk)) (RMSA.bA A, A) wb) m S.
Proof.
  intros m S A wb junk WB REP LEN RAW ICH ISO AP SH1 SH2.
  apply (isrA_init A wb S junk m WB LEN).
  exact (RIR.iar_repR14_IREPq m S A wb junk WB REP RAW ICH ISO AP SH1 SH2).
Qed.

