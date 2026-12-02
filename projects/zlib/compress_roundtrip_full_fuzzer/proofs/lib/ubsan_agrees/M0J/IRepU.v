(** * W5U.U.IRepU - the U twin (UBSan round-trip image RtImageU) of plain live            (unit-d's RT-form compress
    family), drafted by                                        imports to the U kits and W5U/U/Zc_ifaceR, psegs ->
    usegs, the names U Zc_iface also defines -> their R forms, addresses by the per-function map; every proof
    kept verbatim (the ones that fail on the UBSan code become G units).  NEW. *)

(*                    (the iinit re-point,           s3, part C): REPLACE of live M0J/IRep.v md5                                 ; the inflate arm over W5N (zlib windowBits 0 and 9..15, every window size); edits marked [C]. *)
(* unit-d           , M0 inflate: the inflate stream's private part [isr] and zlib's blocks [isown],           's two
   inflate slots of RtM2ZDefs, in the deflate side's form (              's RtM0DRep).
   - [isr i m S]: W5R's representation of a W5 istream x at the stream's blocks (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_irep.zr_i_def over
     OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.iblocks, the block list W5R's inflate statement names), with route (A)'s IREL2 from x to rzc_spec's
     istate i (IStepE), and the window agreement IStepE.istep needs.
   - [isown i]: IRealS.iblocks i (the state block, then the window if any).
   - [isr_init]: W5R's inflateInit2 post (Zr_iinit.iinitR_post's representation clauses, at windowBits 15) gives
     [isr] of rzc_spec's iW at the same junk.
   SCOPE: zr_i_def carries PATIq (zlib wrap 5, windowBits 15); other harness windowBits need W5R widened (N4 / N6). *)

From Stdlib Require Import ZArith List Lia Bool FunctionalExtensionality.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.Tr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.TrLeaveU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IStepE.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_irep.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dinit_kit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.I3Init.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.ZInst.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.ZApi.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zn_ireset2_wb.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zn_iinit_wb.   (* [C] *)
Module ZIR5 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zn_ireset2_wb.
Module ZIW := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zn_iinit_wb.
Module ZLI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.
Module ZIR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_irep.
(* kitfix4 alias stage: Module ZDK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dinit_kit expanded *)
Module RMS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.RtMSpec.
Module I3I := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2.I3Init.
Module ZIn5 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.ZInst.
(* kitfix4 alias stage: Module ZAp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.ZApi expanded *)
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** the stream's blocks in W5R's words: the window (if any) at its grant's address, the state at its own *)
Definition iw_addr (i : GR.istate RMS.gptr) : Z := match GR.ii_w i with Some p => RMS.gaddr p | None => 0 end.
(* [C] W5N's block list names the window's size: 2 ^ the spec state's wbits (W5N/P/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Z_irep.iblk_list) *)
Definition iblks (i : GR.istate RMS.gptr) :=
  ZIR.iblk_list (option_map fst (GR.ii_w i)) (iw_addr i) (2 ^ SS.is_wbits (GR.ii_x i)) (fst (GR.ii_s i)) (RMS.gaddr (GR.ii_s i)).

(** the private part of an inflate stream at [S], between calls *)
Definition isr (i : GR.istate RMS.gptr) (m : mem) (S : Z) : Prop :=
  exists (x : ZAI.istream) (s_z : ZS.inflate_state),
    ZIR.zr_i_def m S (iblks i) x /\ IREL2 i x s_z /\ (GR.ii_w i = None <-> ZS.is_window_blk s_z = None).

(** zlib's blocks of an inflate stream *)
Definition isown (i : GR.istate RMS.gptr) : list (RMS.gptr * Z) := GR.iblocks i.

Lemma isr_intro : forall i m S x s_z, ZIR.zr_i_def m S (iblks i) x -> IREL2 i x s_z ->
  (GR.ii_w i = None <-> ZS.is_window_blk s_z = None) -> isr i m S.
Proof. intros i m S x s_z A B C. exists x, s_z. exact (conj A (conj B C)). Qed.

(** ** the init at windowBits 15 *)

Lemma jorc_orc : forall junk : list byte, GR.jorc (map bv_unsigned junk) = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dinit_kit.orc junk.
Proof.
  intros junk. apply functional_extensionality. intros k. unfold GR.jorc, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dinit_kit.orc.
  rewrite <- (map_nth bv_unsigned junk (Z_to_bv 8 0) (Z.to_nat k)). reflexivity.
Qed.

Lemma init_state_tr : forall {ptr} (junk : list byte) (p : ptr),
  trIS (ZTI.iinit_of (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dinit_kit.orc junk)) = GR.ii_x (I3I.iW (map bv_unsigned junk) p 15).
Proof.
  intros ptr junk p. unfold I3I.iW, I3I.initW, I3I.initW_pre. cbn [GR.ii_x]. rewrite jorc_orc. reflexivity.
Qed.

Transparent ZIn5.the_zapi.

Lemma init_strm_tr : forall {ptr} (j : list Z) (p : ptr),
  trZS (ZAI.iz_z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.ZApi.i_init ZIn5.the_zapi)) = GR.ii_z (I3I.iW j p 15).
Proof. intros ptr j p. vm_compute. reflexivity. Qed.

Lemma isr_init : forall (p : RMS.gptr) (junk : list byte) (m : mem) (S : Z),
  ZIR.IREPq m (ZIR.mkIL S (RMS.gaddr p) 0 0 0) (ZTI.iinit_of (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dinit_kit.orc junk)) (ZAI.iz_z (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.ZApi.i_init ZIn5.the_zapi)) ->
  ZTI.IREL (ZTI.iinit_of (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dinit_kit.orc junk)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.ZApi.i_init ZIn5.the_zapi) -> ZTY.ATY (ZTI.iinit_of (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dinit_kit.orc junk)) ->
  ZIR.PATIq (ZTI.iinit_of (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dinit_kit.orc junk)) ->
  isr (I3I.iW (map bv_unsigned junk) p 15) m S.
Proof.
  intros p junk m S HR HI HT HP.
  apply (isr_intro _ m S (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec.ZApi.i_init ZIn5.the_zapi) (ZTI.iinit_of (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dinit_kit.orc junk))).
  - exists (ZTI.iinit_of (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dinit_kit.orc junk)), (ZIR.mkIL S (RMS.gaddr p) 0 0 0), None, (fst p).
    split; [reflexivity|]. split; [reflexivity|].
    split; [split; intros _; reflexivity|]. split; [exact HR|]. split; [exact HI|]. split; [exact HT | exact HP].
  - split; [exact HI|]. split; [exact HT|].
    split; [apply init_state_tr|]. split; [apply init_strm_tr|].
    split.
    + split; [| split].
      * exact (I3I.UIW_zg (map bv_unsigned junk) 15 ltac:(unfold I3I.iwb_zg; lia)).
      * intros Hw. exfalso. change (SS.is_wbits (GR.ii_x (I3I.iW (map bv_unsigned junk) p 15)) = 0) in Hw.
        rewrite I3I.iW_wbits in Hw. vm_compute in Hw. discriminate Hw.
      * change (SS.is_bits (GR.ii_x (I3I.iW (map bv_unsigned junk) p 15)) <= 39). vm_compute. discriminate.
    + vm_compute. repeat split; first [discriminate | reflexivity].
  - split; intros _; reflexivity.
Qed.

(** ** [C] the init at every zlib windowBits the harness passes (W5N/P/Zn_iinit_wb, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zn_ireset2_wb.iwb_zl: 0, 9..15) *)

Lemma init_state_tr_wb : forall {ptr} (junk : list byte) (p : ptr) iwb,
  trIS (ZTI.iinit_of_wb (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dinit_kit.orc junk) iwb) = GR.ii_x (I3I.iW (map bv_unsigned junk) p iwb).
Proof.
  intros ptr junk p iwb. unfold I3I.iW, I3I.initW, I3I.initW_pre, ZTI.iinit_of_wb. cbn [GR.ii_x]. rewrite jorc_orc. reflexivity.
Qed.

(* [ZG] W5N's band over the widened UWS: zlib 0 / 9..15, gzip 16 / 25..31, auto 32 / 41..47 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.U.Zn_ireset2_wb.iwb_w5) *)
Ltac w5_split H v :=
  let C := fresh "C" in pose proof (ZIR5.iwb_w5_cases _ H) as C;
  repeat match goal with
         | C : (_ \/ _) \/ _ |- _ => destruct C as [C | C]   (* [N4b] the header window 0's 0 / 16 / 32 come first *)
         | C : v = _ \/ _ |- _ => destruct C as [-> | C]
         end; try subst v.

Lemma iwb_w5_ok : forall iwb, ZIR5.iwb_w5 iwb -> I3I.iwb_ok iwb.
Proof. intros iwb H. unfold I3I.iwb_ok, I3I.iwb_zg, I3I.iwb_raw, I3I.iwb_auto. unfold ZIR5.iwb_w5, ZIR5.iwb_zl in H. lia. Qed.

Lemma init_strm_tr_wb : forall {ptr} (j : list Z) (p : ptr) iwb, ZIR5.iwb_w5 iwb ->
  trZS (ZAI.iz_z (ZTI.zi_init_wb iwb)) = GR.ii_z (I3I.iW j p iwb).
Proof. intros ptr j p iwb H. w5_split H iwb; vm_compute; reflexivity. Qed.

Lemma isr_init_wb : forall (iwb : Z) (p : RMS.gptr) (junk : list byte) (m : mem) (S : Z), ZIR5.iwb_w5 iwb ->
  ZIR.IREPq m (ZIR.mkIL S (RMS.gaddr p) 0 0 0) (ZTI.iinit_of_wb (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dinit_kit.orc junk) iwb) (ZAI.iz_z (ZTI.zi_init_wb iwb)) ->
  ZTI.IREL (ZTI.iinit_of_wb (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dinit_kit.orc junk) iwb) (ZTI.zi_init_wb iwb) -> ZTY.ATY (ZTI.iinit_of_wb (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dinit_kit.orc junk) iwb) ->
  ZIR.PATIq (ZTI.iinit_of_wb (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dinit_kit.orc junk) iwb) ->
  isr (I3I.iW (map bv_unsigned junk) p iwb) m S.
Proof.
  intros iwb p junk m S HB HR HI HT HP.
  pose proof (iwb_w5_ok iwb HB) as ZOK.   (* [ZG] *)
  apply (isr_intro _ m S (ZTI.zi_init_wb iwb) (ZTI.iinit_of_wb (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dinit_kit.orc junk) iwb)).
  - exists (ZTI.iinit_of_wb (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dinit_kit.orc junk) iwb), (ZIR.mkIL S (RMS.gaddr p) 0 0 0), None, (fst p).
    split; [reflexivity|]. split; [reflexivity|].
    split; [split; intros _; reflexivity|]. split; [exact HR|]. split; [exact HI|]. split; [exact HT | exact HP].
  - split; [exact HI|]. split; [exact HT|].
    split; [apply init_state_tr_wb|]. split; [apply init_strm_tr_wb; exact HB|].
    split.
    + split; [| split].
      * exact (I3I.UIW_okb (map bv_unsigned junk) iwb ZOK).   (* [ZG] was UIW_zg *)
      * intros Hw. change (SS.is_wbits (GR.ii_x (I3I.iW (map bv_unsigned junk) p iwb)) = 0) in Hw.
        rewrite I3I.iW_wbits in Hw. rewrite I3I.iW_wrap, I3I.iW_mode.
        split; [clear - HB Hw; w5_split HB iwb; first [intros E; vm_compute in E; discriminate E | vm_compute in Hw; discriminate Hw]|].   (* [ZG] no raw at window 0; [N7] raw's wbits are 9..15 *)
        split; [left; reflexivity| reflexivity].
      * change (SS.is_bits (GR.ii_x (I3I.iW (map bv_unsigned junk) p iwb)) <= 39). vm_compute. discriminate.
    + w5_split HB iwb; vm_compute; repeat split; first [discriminate | reflexivity].
  - split; intros _; reflexivity.
Qed.
