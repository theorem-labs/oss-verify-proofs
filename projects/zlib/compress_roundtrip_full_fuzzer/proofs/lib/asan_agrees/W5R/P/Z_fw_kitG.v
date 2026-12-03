(** * W5R.P.Z_fw_kitG — fill_window's walk kit at every deflateInit2 geometry (mmap-port,           ; geometry pin
      sample, layer (i);           s3: NON-breaking, beside Z_fw_kit, whose names keep the old sizes)

    [fw_WG] / [fw_ctxG] / [FWINVG] / [fw_post_genG] are Z_fw_kit's footprint, context, invariant and post with the
    window, prev and head blocks at [2 * WS], [2 * WS] and [2 * HS] bytes, the layout facts of [Z_drepG], and the
    rep [DREPG] whose state has the context's sizes ([dszG]).  [fw_dinG] / [fw_epiG] are Z_fw_kit's two lemmas over
    them (same scripts, G names).  NEW. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                  md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Z_fw_kit.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt a90ccc386730ba6d486ff17ba44c9661 *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.InitMem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5P.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_slow_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_fw_model.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_fw_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState DeflateLz FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImage.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_dkitG.slia_W5R_P_Z_dkitG. (* slia pin (        applier): winner W5R/P/Z_dkitG.v *)
Local Notation psegs := RtImage.rt_psegs.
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
  /\ rw_cells psegs m (bv_unsigned (r_sp r) + -112) (fw_frame r fj)
  /\ stk psegs m lo (bv_unsigned (r_sp r) + -112)
  /\ munch (fw_WG L WS HS lo r) me m /\ wmono psegs me m /\ mem_inv psegs m.

Definition fw_post_genG (r : sregs) (F : bvmap 5 word) (fc : bv 32) (L : dlay) (WS HS LB : Z) (dF : deflate_state)
    (inp : list Z) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) a0 a1 a2 a3 a4 a5 a6 a7
                  (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
             F (ret_pc (r_ra r)) fc None m' (seg_rom psegs)
    /\ munch (fw_WG L WS HS lo r) m m'
    /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned (r_sp r))
    /\ DREPG m' L dF /\ dszG dF WS HS LB /\ din m' L inp.

(** Z_fw_kit's context, invariant and post are the instance at the 32768 / 32768 / 16384 geometry. *)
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
Proof using L WS HS LB inp nout lo r me CTX.
  intros m MU. destruct CTX as [LOsp SP16 LAY BEL IO DIN]. unfold Z_FILLWIN_STACK in LOsp. unfold din in *.
  eapply bytes_at_transport; [exact DIN| exact MU|]. unfold fw_WG. cbn [disjoint_from]. rewrite zb8_length.
  below_openG BEL. pose proof IO as I0. io_openG I0. unfold zlength in *.
  pose proof (iog_is _ _ _ _ _ _ _ IO) as J1. pose proof (iog_iw _ _ _ _ _ _ _ IO) as J2.
  pose proof (iog_ip _ _ _ _ _ _ _ IO) as J3. pose proof (iog_ih _ _ _ _ _ _ _ IO) as J4.
  pose proof (iog_ib _ _ _ _ _ _ _ IO) as J5.
  unfold apart, zlength in *. repeat split; lia.
Qed.

Lemma fw_epiG : forall (dF : deflate_state)
    (y1 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word) (m' : mem),
  FWINVG L WS HS LB inp lo r fj me dF m' ->
  evt psegs (fw_post_genG r F fc L WS HS LB dF inp lo me)
    (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -112)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
        F (wz Z_FW_EPI) fc None m' (seg_rom psegs)).
Proof using L WS HS LB inp nout lo r fj F fc me CTX.
  intros until m'. intros (DR & SZ & DIN & FR & STK & MU & WM & MI). unfold fw_frame in FR. unfold Z_FW_EPI.
  pose proof (fcg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_FILLWIN_STACK in LOsp.
  pose proof (bv_unsigned_in_range 64 (r_sp r)) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  do 13 zs. release_frame FR STK (bv_unsigned (r_sp r)). zs. zs.
  apply evt_done. unfold fw_post_genG. do 15 eexists. exists m'.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|].
  split; [exact DR|]. split; [exact SZ| exact DIN].
Qed.
End KITG.
