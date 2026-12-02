(*                         (          s2, zlib 1.4): REPLACE.  The G kit over mmap-port's 1.4 W5V/U/Zg_sto_kit: the
   1.4 UBSan deflate_stored (       ) keeps s0 = As, s3 = lz, s5 = As + 5928, s6 = (flush == 4), s7 = ai0,
   s8 = min_block (ld s8,24(s0); lwu a0,80(s0); addi s8,s8,-5; bltu; mv; sext.w, as at 1.3.1), s9 = (flush <> 0),
   s10 = 65535, s11 = 65534, and s1 / s2 / s4 free, with flush in the frame's sp+0 slot (the base's 1.4 sto_frame).  So
   [stoRG] / [TKG] / [TK10G] / [TK11G] take the base's 1.4 register file and binders with x24 at [mbG WS LB], and
   [sto_epiG] walks the base's 1.4 epilogue (13 loads, then release, addi, ret).  Edits marked [14]. *)
(** * W5V.U.Zg_sto_kitG — deflate_stored's walk kit at every deflateInit2 geometry, on the UBSan round-trip image
      (                  , the UBSan deflate-arm G layer: kit class; hand text).

    mmap-port's W5R/P/Zg_sto_kitG (            's W5G/P copy) over the W5V/U base W5V/U/Zg_sto_kit.  The UBSan
    prologue (        ..        ) keeps min_block in s8: [ld s8,24(s0); lwu a0,80(s0); addi s8,s8,-5;
    bltu s8,a0; mv s8,a0; sext.w s8,s8], so min_block is [mbG WS LB] in the register file ([stoRG], x24; the base
    has 32768 there), and the frame is the base's [sto_frame flush r] (14 cells at sp-112, no geometry).
    [sto_ctxG] / [STOINVG] / [TKG] / [TK10G] / [TK11G] are the context, invariant and continuation shapes over the
    G layout and [DREPG] + [dszG]; [sto_dinG] / [sto_epiG] are the base's two lemmas; [sto_epiG] walks the UBSan
    epilogue at [Z_STO_EPI] (13 loads, addi sp,sp,112, ret).  The constants, [sto_frame] and [sto_c26] carry no
    geometry and are the base's.  NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import InitMem Z_kit Zg_sto_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_ukit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_defl_iface.
(* Export: the stored family's G texts use the base's constants (Z_STO_HEAD .. Z_STO_TRAP), sto_frame and sto_c26 *)
Require Export OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_sto_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkitG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_slow_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState DeflateLz DeflateBlk FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** deflate_stored's first min_block at the geometry: [wrap32 (MIN (pending_buf_size - 5) w_size)]. *)
Definition mbG (WS LB : Z) : Z := wrap32 (MIN (LB * 4 - 5) WS).

Lemma mbG_old : mbG 32768 16384 = 32768. Proof. reflexivity. Qed.

(** At every geometry ([geoG_ranges]: 512 <= WS <= 32768, 128 <= LB <= 32768) min_block is in [507, WS]. *)
Lemma mbG_range : forall WS LB, 512 <= WS <= 32768 -> 128 <= LB <= 32768 -> 507 <= mbG WS LB <= WS.
Proof.
  intros WS LB HW HL. unfold mbG, MIN. destruct (Z.ltb_spec WS (LB * 4 - 5));
    rewrite wrap32_mod, Z.mod_small by lia; lia.
Qed.

(** The geometry a rep and its size equations give: [Rgw] / [Rgh] / [Rgl] over the state's sizes, [SZw] / [SZh] / [SZl]
    tying them to [WS] / [HS] / [LB], and min_block's range. *)
Ltac sto_geo DR SZ :=
  let GE := fresh "GEOs" in pose proof (stg_geo _ _ _ _ (proj2 DR)) as GE;
  let a := fresh "SZw" in let b := fresh "SZh" in let c := fresh "SZl" in pose proof SZ as (a & b & c);
  let x := fresh "Rgw" in let y := fresh "Rgh" in let z := fresh "Rgl" in pose proof (geoG_ranges _ GE) as (x & y & z);
  lazymatch type of SZ with dszG _ ?W _ ?B =>
    let M := fresh "MB" in pose proof (mbG_range W B ltac:(lia) ltac:(lia)) as M end.

Definition sto_WG := slow_WG.

(** [14] The base's 1.4 [stoR] with min_block (x24, s8) at [mbG WS LB]. *)
Definition stoRG (L : dlay) (WS HS LB : Z) (flush ai0 lz : Z) (r : sregs)
    (x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (bv_unsigned (r_sp r) + -112)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz lz)
      x20 (wz (dl_As L + 5928)) (wz (if flush =? Z_FINISH then 1 else 0)) (wz ai0) (wz (mbG WS LB)) (wz (if flush =? 0 then 0 else 1))
      (wz 65535) (wz 65534) x28 x29 x30 x31.

Lemma stoRG_old : forall L flush ai0 lz r x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x28 x29 x30 x31,
  stoRG L 32768 32768 16384 flush ai0 lz r x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x28 x29 x30 x31
  = stoR L flush ai0 lz r x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x28 x29 x30 x31.
Proof. intros. unfold stoRG, stoR. rewrite mbG_old. reflexivity. Qed.

Record sto_ctxG (L : dlay) (WS HS LB : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) : Prop :=
  mkStoCtxG {
  tcg_lo : lo <= bv_unsigned (r_sp r) - Z_STORED_STACK;
  tcg_sp16 : bv_unsigned (r_sp r) mod 16 = 0;
  tcg_lay : dlay_okG L WS HS LB;
  tcg_bel : dlay_belowG L WS HS LB lo (bv_unsigned (r_sp r));
  tcg_io : dio_sepG L WS HS LB (zlength inp) (Z.of_nat (length rest0)) lo;
  tcg_din : din me L inp }.

Lemma sto_ctx_G : forall L inp rest0 lo r me, sto_ctx L inp rest0 lo r me -> sto_ctxG L 32768 32768 16384 inp rest0 lo r me.
Proof.
  intros L inp rest0 lo r me [LO SP LAY BEL IO DIN]. constructor; try assumption;
    first [apply dlay_ok_G | apply dlay_below_G | apply dio_sep_G]; assumption.
Qed.

Definition STOINVG (L : dlay) (WS HS LB : Z) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem)
    (X : deflate_state) (m : mem) : Prop :=
  DREPG m L X /\ dszG X WS HS LB /\ dout m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat
  /\ rw_cells usegs m (bv_unsigned (r_sp r) + -112) (sto_frame flush r)
  /\ stk usegs m lo (bv_unsigned (r_sp r) + -112)
  /\ munch (sto_WG L WS HS LB rest0 lo r) me m /\ wmono usegs me m /\ mem_inv usegs m.

Definition TKG (L : dlay) (WS HS LB : Z) (flush ai0 lz : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
    (fc : bv 32) (me : mem) (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y20 y28 y29 y30 y31 : word) (m' : mem),
    STOINVG L WS HS LB flush rest0 lo r me X m' ->
    evt usegs Q (MS (stoRG L WS HS LB flush ai0 lz r y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y20 y28 y29 y30 y31) F (wz pc) fc None m' (seg_rom usegs)).

Definition TK10G (L : dlay) (WS HS LB : Z) (flush ai0 lz : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
    (fc : bv 32) (me : mem) (Q : machine_state -> Prop) (pc : Z) (v : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y18 y20 y28 y29 y30 y31 : word) (m' : mem),
    STOINVG L WS HS LB flush rest0 lo r me X m' ->
    evt usegs Q (MS (stoRG L WS HS LB flush ai0 lz r y1 y5 y6 y7 y9 (wz v) y11 y12 y13 y14 y15 y16 y17 y18 y20 y28 y29 y30 y31) F (wz pc) fc None m' (seg_rom usegs)).

Definition TK11G (L : dlay) (WS HS LB : Z) (flush ai0 lz : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
    (fc : bv 32) (me : mem) (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y10 y12 y13 y14 y15 y16 y17 y18 y20 y28 y29 y30 y31 : word) (m' : mem),
    STOINVG L WS HS LB flush rest0 lo r me X m' ->
    evt usegs Q (MS (stoRG L WS HS LB flush ai0 lz r y1 y5 y6 y7 y9 y10 (wz (ds_strstart X)) y12 y13 y14 y15 y16 y17 y18 y20 y28 y29 y30 y31) F (wz pc) fc None m' (seg_rom usegs)).

Section KITG.
Variables (L : dlay) (WS HS LB flush ai0 : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
  (fc : bv 32) (me : mem).
Hypothesis CTX : sto_ctxG L WS HS LB inp rest0 lo r me.

Lemma sto_dinG : forall m, munch (sto_WG L WS HS LB rest0 lo r) me m -> din m L inp.
Proof using L WS HS LB inp rest0 lo r me CTX.
  intros m MU. destruct CTX as [LOsp SP16 LAY BEL IO DIN]. unfold Z_STORED_STACK in LOsp. unfold din in *.
  eapply bytes_at_transport; [exact DIN| exact MU|]. unfold sto_WG, slow_WG. cbn [disjoint_from]. rewrite zb8_length.
  below_openG BEL. pose proof IO as I0. io_openG I0. unfold zlength in *.
  pose proof (iog_is _ _ _ _ _ _ _ IO) as J1. pose proof (iog_iw _ _ _ _ _ _ _ IO) as J2.
  pose proof (iog_ip _ _ _ _ _ _ _ IO) as J3. pose proof (iog_ih _ _ _ _ _ _ _ IO) as J4.
  pose proof (iog_ib _ _ _ _ _ _ _ IO) as J5. pose proof (iog_io _ _ _ _ _ _ _ IO) as J6.
  unfold apart, zlength in *. repeat split; lia.
Qed.

(** The UBSan epilogue at [Z_STO_EPI]: ld ra .. s11 (13 loads); addi sp,sp,112; ret. *)
Lemma sto_epiG : forall (lz : Z) (dF : deflate_state) (code : Z),
  TK10G L WS HS LB flush ai0 lz rest0 lo r F fc me (slow_post_genG r F fc L WS HS LB dF code inp rest0 lo me) Z_STO_EPI code dF.
Proof using L WS HS LB flush ai0 inp rest0 lo r F fc me CTX.
  intros lz dF code. unfold TK10G. intros until m'. intros (DR & SZ & DOUT & _ & FR & STK & MU & WM & MI).
  unfold sto_frame in FR. unfold Z_STO_EPI, stoRG.
  pose proof (sto_dinG m' MU) as DIN. unfold sto_WG, slow_WG in MU.
  pose proof (tcg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_STORED_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  (* [14] the base's 1.4 epilogue *)
  do 13 zs.
  release_frame FR STK (bv_unsigned (r_sp r)). zs. zs.
  apply evt_done. unfold slow_post_genG. do 14 eexists. exists m'.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|].
  split; [exact DR|]. split; [exact SZ|]. split; [exact DIN| exact DOUT].
Qed.
End KITG.
