(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5U.U.IRepU - the U twin (UBSan round-trip image RtImageU) of plain live            (unit-d's RT-form compress
    family), drafted by                                        imports to the U kits and W5U/U/Zc_ifaceR, psegs ->
    usegs, the names U Zc_iface also defines -> their R forms, addresses by the per-function map; every proof
    kept verbatim (the ones that fail on the UBSan code become G units).  NEW. *)

(*                    (the iinit re-point,           s3, part C): REPLACE of live M0J/IRep.v md5                                 ; the inflate arm over W5N (zlib windowBits 0 and 9..15, every window size); edits marked [C]. *)
(* unit-d           , M0 inflate: the inflate stream's private part [isr] and zlib's blocks [isown],           's two
   inflate slots of RtM2ZDefs, in the deflate side's form (              's RtM0DRep).
   - [isr i m S]: W5R's representation of a W5 istream x at the stream's blocks (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.U.Z_irep.zr_i_def over
     OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5U.U.Zlib_iface.iblocks, the block list W5R's inflate statement names), with route (A)'s IREL2 from x to rzc_spec's
     istate i (IStepE), and the window agreement IStepE.istep needs.
   - [isown i]: IRealS.iblocks i (the state block, then the window if any).
   - [isr_init]: W5R's inflateInit2 post (Zr_iinit.iinitR_post's representation clauses, at windowBits 15) gives
     [isr] of rzc_spec's iW at the same junk.
   SCOPE: zr_i_def carries PATIq (zlib wrap 5, windowBits 15); other harness windowBits need W5R widened (N4 / N6). *)

From Stdlib Require Import ZArith List Lia Bool FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.TrLeave.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.IStepE.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5U.U.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5W.U.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5V.U.Z_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.I3Init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.ZInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.ZApi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5W.U.Zn_ireset2_wb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5W.U.Zn_iinit_wb.   (* [C] *)
(* the body that zify_convert_to_euclidean_division_equations_flag has here comes from ubsan_halts/Spec/ZInst.v *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** the stream's blocks in W5R's words: the window (if any) at its grant's address, the state at its own *)
Definition iw_addr (i : IRealS.istate NoAsan.ZL2.RtMSpec.gptr) : Z := match IRealS.ii_w i with Some p =>
  NoAsan.ZL2.RtMSpec.gaddr p | None => 0 end.
(* [C] W5N's block list names the window's size: 2 ^ the spec state's wbits (W5N/P/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5W.U.Z_irep.iblk_list) *)
Definition iblks (i : IRealS.istate NoAsan.ZL2.RtMSpec.gptr) :=
  ubsan_halts.W5W.U.Z_irep.iblk_list (option_map fst (IRealS.ii_w i)) (iw_addr i) (2 ^
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits (IRealS.ii_x i)) (fst (IRealS.ii_s i)) (NoAsan.ZL2.RtMSpec.gaddr
    (IRealS.ii_s i)).

(** the private part of an inflate stream at [S], between calls *)
Definition isr (i : IRealS.istate NoAsan.ZL2.RtMSpec.gptr) (m : mem) (S : Z) : Prop :=
  exists (x : ubsan_halts.Z.ZApiInst.istream) (s_z : ubsan_halts.Z.InflateState.inflate_state),
    ubsan_halts.W5W.U.Z_irep.zr_i_def m S (iblks i) x /\ IREL2 i x s_z /\ (IRealS.ii_w i = None <->
      ubsan_halts.Z.InflateState.is_window_blk s_z = None).

(** zlib's blocks of an inflate stream *)
Definition isown (i : IRealS.istate NoAsan.ZL2.RtMSpec.gptr) : list (NoAsan.ZL2.RtMSpec.gptr * Z) := IRealS.iblocks i.

Lemma isr_intro : forall i m S x s_z, ubsan_halts.W5W.U.Z_irep.zr_i_def m S (iblks i) x -> IREL2 i x s_z ->
  (IRealS.ii_w i = None <-> ubsan_halts.Z.InflateState.is_window_blk s_z = None) -> isr i m S.
Proof. intros i m S x s_z A B C. exists x, s_z. exact (conj A (conj B C)). Qed.

(** ** the init at windowBits 15 *)

Lemma jorc_orc : forall junk : list byte, IRealS.jorc (map bv_unsigned junk) =
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_dinit_kit.orc junk.
Proof.
  intros junk. apply functional_extensionality. intros k. unfold IRealS.jorc,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_dinit_kit.orc.
  rewrite <- (map_nth bv_unsigned junk (Z_to_bv 8 0) (Z.to_nat k)). reflexivity.
Qed.

Lemma init_state_tr : forall {ptr} (junk : list byte) (p : ptr),
  trIS (ubsan_halts.ZG.ZTaintI.iinit_of
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_dinit_kit.orc junk)) = IRealS.ii_x
    (Core.ZL2.I3Init.iW (map bv_unsigned junk) p 15).
Proof.
  intros ptr junk p. unfold Core.ZL2.I3Init.iW, Core.ZL2.I3Init.initW, Core.ZL2.I3Init.initW_pre. cbn [IRealS.ii_x].
    rewrite jorc_orc. reflexivity.
Qed.

Transparent ubsan_halts.Spec.ZInst.the_zapi.

Lemma init_strm_tr : forall {ptr} (j : list Z) (p : ptr),
  trZS (ubsan_halts.Z.ZApiInst.iz_z
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.ZApi.i_init
    ubsan_halts.Spec.ZInst.the_zapi)) = IRealS.ii_z (Core.ZL2.I3Init.iW j p 15).
Proof. intros ptr j p. vm_compute. reflexivity. Qed.

Lemma isr_init : forall (p : NoAsan.ZL2.RtMSpec.gptr) (junk : list byte) (m : mem) (S : Z),
  ubsan_halts.W5W.U.Z_irep.IREPq m (ubsan_halts.W5W.U.Z_irep.mkIL S (NoAsan.ZL2.RtMSpec.gaddr p) 0 0 0)
    (ubsan_halts.ZG.ZTaintI.iinit_of
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_dinit_kit.orc junk))
    (ubsan_halts.Z.ZApiInst.iz_z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.ZApi.i_init
    ubsan_halts.Spec.ZInst.the_zapi)) ->
  ubsan_halts.ZG.ZTaintI.IREL (ubsan_halts.ZG.ZTaintI.iinit_of
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_dinit_kit.orc junk))
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.ZApi.i_init
    ubsan_halts.Spec.ZInst.the_zapi) -> ubsan_halts.Z.RefInflateSafeTY.ATY (ubsan_halts.ZG.ZTaintI.iinit_of
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_dinit_kit.orc junk)) ->
  ubsan_halts.W5W.U.Z_irep.PATIq (ubsan_halts.ZG.ZTaintI.iinit_of
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_dinit_kit.orc junk)) ->
  isr (Core.ZL2.I3Init.iW (map bv_unsigned junk) p 15) m S.
Proof.
  intros p junk m S HR HI HT HP.
  apply (isr_intro _ m S (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.ZApi.i_init
    ubsan_halts.Spec.ZInst.the_zapi) (ubsan_halts.ZG.ZTaintI.iinit_of
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_dinit_kit.orc junk))).
  - exists (ubsan_halts.ZG.ZTaintI.iinit_of
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_dinit_kit.orc junk)),
    (ubsan_halts.W5W.U.Z_irep.mkIL S (NoAsan.ZL2.RtMSpec.gaddr p) 0 0 0), None, (fst p).
    split; [reflexivity|]. split; [reflexivity|].
    split; [split; intros _; reflexivity|]. split; [exact HR|]. split; [exact HI|]. split; [exact HT | exact HP].
  - split; [exact HI|]. split; [exact HT|].
    split; [apply init_state_tr|]. split; [apply init_strm_tr|].
    split.
    + split; [| split].
      * exact (Core.ZL2.I3Init.UIW_zg (map bv_unsigned junk) 15 ltac:(unfold Core.ZL2.I3Init.iwb_zg; lia)).
      * intros Hw. exfalso. change (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits (IRealS.ii_x (Core.ZL2.I3Init.iW
        (map bv_unsigned junk) p 15)) = 0) in Hw.
        rewrite Core.ZL2.I3Init.iW_wbits in Hw. vm_compute in Hw. discriminate Hw.
      * change (ubsan_halts.ZlibSpec.zmodel.InflateState.is_bits (IRealS.ii_x (Core.ZL2.I3Init.iW (map bv_unsigned junk)
        p 15)) <= 39). vm_compute. discriminate.
    + vm_compute. repeat split; first [discriminate | reflexivity].
  - split; intros _; reflexivity.
Qed.

(** ** [C] the init at every zlib windowBits the harness passes (W5N/P/Zn_iinit_wb,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5W.U.Zn_ireset2_wb.iwb_zl: 0, 9..15) *)

Lemma init_state_tr_wb : forall {ptr} (junk : list byte) (p : ptr) iwb,
  trIS (ubsan_halts.ZG.ZTaintI.iinit_of_wb
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_dinit_kit.orc junk) iwb) = IRealS.ii_x
    (Core.ZL2.I3Init.iW (map bv_unsigned junk) p iwb).
Proof.
  intros ptr junk p iwb. unfold Core.ZL2.I3Init.iW, Core.ZL2.I3Init.initW, Core.ZL2.I3Init.initW_pre,
    ubsan_halts.ZG.ZTaintI.iinit_of_wb. cbn [IRealS.ii_x]. rewrite jorc_orc. reflexivity.
Qed.

(* [ZG] W5N's band over the widened UWS: zlib 0 / 9..15, gzip 16 / 25..31, auto 32 / 41..47
  (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5W.U.Zn_ireset2_wb.iwb_w5) *)
Ltac w5_split H v :=
  let C := fresh "C" in pose proof (W5W.U.Zn_ireset2_wb.iwb_w5_cases _ H) as C;
  repeat match goal with
         | C : (_ \/ _) \/ _ |- _ => destruct C as [C | C]   (* [N4b] the header window 0's 0 / 16 / 32 come first *)
         | C : v = _ \/ _ |- _ => destruct C as [-> | C]
         end; try subst v.

Lemma iwb_w5_ok : forall iwb, W5W.U.Zn_ireset2_wb.iwb_w5 iwb -> Core.ZL2.I3Init.iwb_ok iwb.
Proof. intros iwb H. unfold Core.ZL2.I3Init.iwb_ok, Core.ZL2.I3Init.iwb_zg, Core.ZL2.I3Init.iwb_raw,
  Core.ZL2.I3Init.iwb_auto. unfold W5W.U.Zn_ireset2_wb.iwb_w5, W5W.U.Zn_ireset2_wb.iwb_zl in H. lia. Qed.

Lemma init_strm_tr_wb : forall {ptr} (j : list Z) (p : ptr) iwb, W5W.U.Zn_ireset2_wb.iwb_w5 iwb ->
  trZS (ubsan_halts.Z.ZApiInst.iz_z (ubsan_halts.ZG.ZTaintI.zi_init_wb iwb)) = IRealS.ii_z (Core.ZL2.I3Init.iW j p iwb).
Proof. intros ptr j p iwb H. w5_split H iwb; vm_compute; reflexivity. Qed.

Lemma isr_init_wb : forall (iwb : Z) (p : NoAsan.ZL2.RtMSpec.gptr) (junk : list byte) (m : mem) (S : Z),
  W5W.U.Zn_ireset2_wb.iwb_w5 iwb ->
  ubsan_halts.W5W.U.Z_irep.IREPq m (ubsan_halts.W5W.U.Z_irep.mkIL S (NoAsan.ZL2.RtMSpec.gaddr p) 0 0 0)
    (ubsan_halts.ZG.ZTaintI.iinit_of_wb
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_dinit_kit.orc junk) iwb)
    (ubsan_halts.Z.ZApiInst.iz_z (ubsan_halts.ZG.ZTaintI.zi_init_wb iwb)) ->
  ubsan_halts.ZG.ZTaintI.IREL (ubsan_halts.ZG.ZTaintI.iinit_of_wb
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_dinit_kit.orc junk) iwb)
    (ubsan_halts.ZG.ZTaintI.zi_init_wb iwb) -> ubsan_halts.Z.RefInflateSafeTY.ATY (ubsan_halts.ZG.ZTaintI.iinit_of_wb
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_dinit_kit.orc junk) iwb) ->
  ubsan_halts.W5W.U.Z_irep.PATIq (ubsan_halts.ZG.ZTaintI.iinit_of_wb
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_dinit_kit.orc junk) iwb) ->
  isr (Core.ZL2.I3Init.iW (map bv_unsigned junk) p iwb) m S.
Proof.
  intros iwb p junk m S HB HR HI HT HP.
  pose proof (iwb_w5_ok iwb HB) as ZOK.   (* [ZG] *)
  apply (isr_intro _ m S (ubsan_halts.ZG.ZTaintI.zi_init_wb iwb) (ubsan_halts.ZG.ZTaintI.iinit_of_wb
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_dinit_kit.orc junk) iwb)).
  - exists (ubsan_halts.ZG.ZTaintI.iinit_of_wb
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5V.U.Z_dinit_kit.orc junk) iwb),
    (ubsan_halts.W5W.U.Z_irep.mkIL S (NoAsan.ZL2.RtMSpec.gaddr p) 0 0 0), None, (fst p).
    split; [reflexivity|]. split; [reflexivity|].
    split; [split; intros _; reflexivity|]. split; [exact HR|]. split; [exact HI|]. split; [exact HT | exact HP].
  - split; [exact HI|]. split; [exact HT|].
    split; [apply init_state_tr_wb|]. split; [apply init_strm_tr_wb; exact HB|].
    split.
    + split; [| split].
      * exact (Core.ZL2.I3Init.UIW_okb (map bv_unsigned junk) iwb ZOK).   (* [ZG] was UIW_zg *)
      * intros Hw. change (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits (IRealS.ii_x (Core.ZL2.I3Init.iW (map
        bv_unsigned junk) p iwb)) = 0) in Hw.
        rewrite Core.ZL2.I3Init.iW_wbits in Hw. rewrite Core.ZL2.I3Init.iW_wrap, Core.ZL2.I3Init.iW_mode.
        split; [clear - HB Hw; w5_split HB iwb; first [intros E; vm_compute in E; discriminate E | vm_compute in Hw; discriminate Hw]|].   (* [ZG] no raw at window 0; [N7] raw's wbits are 9..15 *)
        split; [left; reflexivity| reflexivity].
      * change (ubsan_halts.ZlibSpec.zmodel.InflateState.is_bits (IRealS.ii_x (Core.ZL2.I3Init.iW (map bv_unsigned junk)
        p iwb)) <= 39). vm_compute. discriminate.
    + w5_split HB iwb; vm_compute; repeat split; first [discriminate | reflexivity].
  - split; intros _; reflexivity.
Qed.
