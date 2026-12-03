(*                         (          s2, zlib 1.4): REPLACE.  The G kit over mmap-port's 1.4 W5V/U/Z_fw_kit: the 1.4
   UBSan fill_window saves ra, s0 .. s9 under an 8-byte junk slot ([fw_frame r fj], 12 cells at sp-96), so [FWINVG]
   takes [fj] and states the frame and stack at sp-96, and [fw_epiG] walks the 1.4 epilogue (11 loads, addi sp,sp,96,
   ret), exactly as the base's [FWINV] / [fw_epi] do at 1.4.  Edits marked [14]. *)
(** * W5V.U.Z_fw_kitG — fill_window's walk kit at every deflateInit2 geometry, on the UBSan round-trip image
      (                  , the UBSan deflate-arm G layer: kit class).

    mmap-port's W5R/P/Z_fw_kitG over the W5V/U base W5V/U/Z_fw_kit: the UBSan fill_window saves ra, s0 .. s8
    ([fw_frame r], 10 cells at sp-80; no junk cells), so [FWINVG] keeps the base's frame; the footprint, context,
    invariant and post take the window, prev and head blocks at [2 * WS], [2 * WS] and [2 * HS] bytes, with
    mmap-port's U [Z_drepG] / [Z_dkitG].  [fw_epiG] walks the UBSan epilogue at [Z_FW_EPI] (10 loads, addi, ret).
    NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5R.P.Z_slow_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_fw_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_fw_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface DeflateState DeflateLz FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib.Step.slia ::=
  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.k1_zsep_fast
        | solve [ repeat (match goal with |- _ /\ _ => split end);
                  first [ exact I | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.k1_zsep_fast | lia | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Z_dkit.zsep ] ]
        | lia ].
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition fw_WG (L : dlay) (WS HS : Z) (lo : Z) (r : sregs) : list ivl :=
  [(lo, bv_unsigned (r_sp r)); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Aw L, dl_Aw L + 2 * WS);
   (dl_Ap L, dl_Ap L + 2 * WS); (dl_Ah L, dl_Ah L + 2 * HS)].

Record fw_ctxG (L : dlay) (WS HS LB : Z) (inp : list Z) (nout lo : Z) (r : sregs) (me : mem) : Prop := mkFWctxG {
  fcg_lo : lo <= bv_unsigned (r_sp r) - Z_FILLWIN_STACK;
  fcg_sp16 : bv_unsigned (r_sp r) mod 16 = 0;
  fcg_lay : dlay_okG L WS HS LB;
  fcg_bel : dlay_belowG L WS HS LB lo (bv_unsigned (r_sp r));
  fcg_io : dio_sepG L WS HS LB (zlength inp) nout lo;
  fcg_din : din me L inp }.

Definition FWINVG (L : dlay) (WS HS LB : Z) (inp : list Z) (lo : Z) (r : sregs) (fj : list byte) (me : mem)
    (X : deflate_state) (m : mem) : Prop :=
  DREPG m L X /\ dszG X WS HS LB /\ din m L inp
  /\ rw_cells usegs m (bv_unsigned (r_sp r) + -96) (fw_frame r fj)   (* [14] *)
  /\ stk usegs m lo (bv_unsigned (r_sp r) + -96)
  /\ munch (fw_WG L WS HS lo r) me m /\ wmono usegs me m /\ mem_inv usegs m.

Definition fw_post_genG (r : sregs) (F : bvmap 5 word) (fc : bv 32) (L : dlay) (WS HS LB : Z) (dF : deflate_state)
    (inp : list Z) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) a0 a1 a2 a3 a4 a5 a6 a7
                  (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
             F (ret_pc (r_ra r)) fc None m' (seg_rom usegs)
    /\ munch (fw_WG L WS HS lo r) m m'
    /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ stk usegs m' lo (bv_unsigned (r_sp r))
    /\ DREPG m' L dF /\ dszG dF WS HS LB /\ din m' L inp.

(** Z_fw_kit's footprint and context are the instance at the 32768 / 32768 / 16384 geometry. *)
Lemma fw_WG_old : forall L lo r, fw_WG L 32768 32768 lo r = fw_W L lo r.
Proof. reflexivity. Qed.

Lemma fw_ctx_G : forall L inp nout lo r me, fw_ctx L inp nout lo r me -> fw_ctxG L 32768 32768 16384 inp nout lo r me.
Proof.
  intros L inp nout lo r me [LO SP LAY BEL IO DIN]. constructor; try assumption;
    first [apply dlay_ok_G | apply dlay_below_G | apply dio_sep_G]; assumption.
Qed.

Section KITG.
Variables (L : dlay) (WS HS LB : Z) (inp : list Z) (nout lo : Z) (r : sregs) (fj : list byte) (F : bvmap 5 word)
  (fc : bv 32) (me : mem).
Hypothesis CTX : fw_ctxG L WS HS LB inp nout lo r me.

Lemma fw_dinG : forall m, munch (fw_WG L WS HS lo r) me m -> din m L inp.
Proof.
  intros m MU. destruct CTX as [LOsp SP16 LAY BEL IO DIN]. unfold Z_FILLWIN_STACK in LOsp. unfold din in *.
  eapply bytes_at_transport; [exact DIN| exact MU|]. unfold fw_WG. cbn [disjoint_from]. rewrite zb8_length.
  below_openG BEL. pose proof IO as I0. io_openG I0. unfold zlength in *.
  pose proof (iog_is _ _ _ _ _ _ _ IO) as J1. pose proof (iog_iw _ _ _ _ _ _ _ IO) as J2.
  pose proof (iog_ip _ _ _ _ _ _ _ IO) as J3. pose proof (iog_ih _ _ _ _ _ _ _ IO) as J4.
  pose proof (iog_ib _ _ _ _ _ _ _ IO) as J5.
  unfold apart, zlength in *. repeat split; lia.
Qed.

(** [14] The 1.4 UBSan epilogue at [Z_FW_EPI]: ld ra, s0 .. s9 (11 loads); addi sp,sp,96; ret (the base's fw_epi). *)
Lemma fw_epiG : forall (dF : deflate_state)
    (y1 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 : word) (m' : mem),
  FWINVG L WS HS LB inp lo r fj me dF m' ->
  evt usegs (fw_post_genG r F fc L WS HS LB dF inp lo me)
    (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -96)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24
             y25 (r_s10 r) (r_s11 r) y28 y29 y30 y31)
        F (wz Z_FW_EPI) fc None m' (seg_rom usegs)).
Proof.
  intros until m'. intros (DR & SZ & DIN & FR & STK & MU & WM & MI). unfold fw_frame in FR. unfold Z_FW_EPI.
  pose proof (fcg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_FILLWIN_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  do 11 zs. release_frame FR STK (bv_unsigned (r_sp r)). zs. zs.
  apply evt_done. unfold fw_post_genG. do 15 eexists. exists m'.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|].
  split; [exact DR|]. split; [exact SZ| exact DIN].
Qed.
End KITG.
