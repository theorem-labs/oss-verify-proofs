(** * W5R.P.Z_slow_kitG — deflate_slow's walk kit at every deflateInit2 geometry (mmap-port,           ; geometry
      pin, kit gap; beside Z_slow_kit, whose names keep the old sizes)

    Z_slow_kit's footprint, context, invariant, continuation shapes and post ([slow_WG], [slow_ctxG], [SINVG],
    [SKG] / [SKxG] / [SKretG] / [KHG] / [KDG], [slow_post_genG]) with the window, prev, head and pending blocks at
    [2 * WS], [2 * WS], [2 * HS], [4 * LB] bytes, the layout facts of [Z_drepG], and [DREPG] with the context's sizes
    ([dszG]).  [slow_relroG] / [slow_dinG] / [slow_epiG] are Z_slow_kit's lemmas over them.  The register file
    [slowR], the frame and the 16-bit value lemmas carry no geometry and are used as they are.  NEW. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                    md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Z_slow_kit.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt 5b2da630087938d88c0ad4641fd848f6 *)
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_slow_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState DeflateLz DeflateBlk FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImage.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5R.P.Z_dkitG.slia_W5R_P_Z_dkitG. (* slia pin (        applier): winner W5R/P/Z_dkitG.v *)
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition slow_WG (L : dlay) (WS HS LB : Z) (rest0 : list byte) (lo : Z) (r : sregs) : list ivl :=
  [(lo, bv_unsigned (r_sp r)); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Aw L, dl_Aw L + 2 * WS);
   (dl_Ap L, dl_Ap L + 2 * WS); (dl_Ah L, dl_Ah L + 2 * HS); (dl_Ab L, dl_Ab L + 4 * LB);
   (dl_NO L, dl_NO L + Z.of_nat (length rest0))].

Definition slow_post_genG (r : sregs) (F : bvmap 5 word) (fc : bv 32) (L : dlay) (WS HS LB : Z)
    (dF : deflate_state) (code : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) (wz code) a1 a2 a3 a4 a5 a6 a7
                  (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
             F (ret_pc (r_ra r)) fc None m' (seg_rom psegs)
    /\ munch (slow_WG L WS HS LB rest0 lo r) m m'
    /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned (r_sp r))
    /\ DREPG m' L dF /\ dszG dF WS HS LB /\ din m' L inp /\ dout m' L rest0 (ds_strm dF).

Record slow_ctxG (L : dlay) (WS HS LB : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) : Prop :=
  mkSctxG {
  scg_lo : lo <= bv_unsigned (r_sp r) - Z_SLOW_STACK;
  scg_sp16 : bv_unsigned (r_sp r) mod 16 = 0;
  scg_lay : dlay_okG L WS HS LB;
  scg_bel : dlay_belowG L WS HS LB lo (bv_unsigned (r_sp r));
  scg_io : dio_sepG L WS HS LB (zlength inp) (Z.of_nat (length rest0)) lo;
  scg_relro : relro_clean me;
  scg_din : din me L inp }.

Definition SINVG (L : dlay) (WS HS LB : Z) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem)
    (X : deflate_state) (m : mem) : Prop :=
  DREPG m L X /\ dszG X WS HS LB /\ dout m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat
  /\ (exists j0, rw_cells psegs m (bv_unsigned (r_sp r) + -128) (slow_frame j0 r))
  /\ stk psegs m lo (bv_unsigned (r_sp r) + -128)
  /\ munch (slow_WG L WS HS LB rest0 lo r) me m /\ wmono psegs me m /\ mem_inv psegs m.

Definition SKG (L : dlay) (WS HS LB : Z) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
    (fc : bv 32) (me : mem) (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31 : word) (m' : mem),
    SINVG L WS HS LB flush rest0 lo r me X m' ->
    evt psegs Q (MS (slowR L r y1 y5 y6 y7 (wz flush) y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31) F (wz pc) fc None m' (seg_rom psegs)).

Definition SKxG (L : dlay) (WS HS LB : Z) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
    (fc : bv 32) (me : mem) (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y25 y28 y29 y30 y31 : word) (m' : mem),
    SINVG L WS HS LB flush rest0 lo r me X m' ->
    evt psegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19
                          y20 (wz (dl_As L + 5888)) (wz (dl_As L + 212)) (wz (-1)) (wz 262) y25 (wz 3) (wz (dl_As L + 2504)) y28 y29 y30 y31)
                     F (wz pc) fc None m' (seg_rom psegs)).

Definition SKretG (L : dlay) (WS HS LB : Z) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
    (fc : bv 32) (me : mem) (Q : machine_state -> Prop) (code : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y25 y28 y29 y30 y31 : word) (m' : mem),
    SINVG L WS HS LB flush rest0 lo r me X m' ->
    evt psegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) y9 (wz code) y11 y12 y13 y14 y15 y16 y17 y18 y19
                          y20 (wz (dl_As L + 5888)) (wz (dl_As L + 212)) (wz (-1)) (wz 262) y25 (wz 3) (wz (dl_As L + 2504)) y28 y29 y30 y31)
                     F (wz Z_SLOW_EPI) fc None m' (seg_rom psegs)).

Definition KHG (L : dlay) (WS HS LB : Z) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
    (fc : bv 32) (me : mem) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y11 w13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31 : word) (m' : mem),
    SINVG L WS HS LB flush rest0 lo r me X m' -> le4 w13 = le4 (wz (ds_match_start X)) ->
    evt psegs Q (MS (slowR L r y1 y5 y6 y7 (wz flush) y10 y11 (wz (ds_match_length X)) w13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31) F (wz Z_SLOW_HASH) fc None m' (seg_rom psegs)).

Definition KDG (L : dlay) (WS HS LB : Z) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
    (fc : bv 32) (me : mem) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y11 y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31 : word) (m' : mem),
    SINVG L WS HS LB flush rest0 lo r me X m' ->
    evt psegs Q (MS (slowR L r y1 y5 y6 y7 (wz flush) (wz (ds_match_length X)) y11 (wz (ds_prev_length X)) y13 y14 y15 y16 y17 y18 y19 y25 y28 y29 y30 y31) F (wz Z_SLOW_DECIDE) fc None m' (seg_rom psegs)).

(** Z_slow_kit's footprint and context are the instance at the 32768 / 32768 / 16384 geometry. *)
Lemma slow_WG_old : forall L rest0 lo r, slow_WG L 32768 32768 16384 rest0 lo r = slow_W L rest0 lo r.
Proof. reflexivity. Qed.

Lemma slow_ctx_G : forall L inp rest0 lo r me, slow_ctx L inp rest0 lo r me -> slow_ctxG L 32768 32768 16384 inp rest0 lo r me.
Proof.
  intros L inp rest0 lo r me [LO SP LAY BEL IO RE DIN]. constructor; try assumption;
    first [apply dlay_ok_G | apply dlay_below_G | apply dio_sep_G]; assumption.
Qed.

Section KITG.
Variables (L : dlay) (WS HS LB : Z) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs)
  (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctxG L WS HS LB inp rest0 lo r me.

Lemma slow_relroG : forall m, munch (slow_WG L WS HS LB rest0 lo r) me m -> relro_clean m.
Proof using L WS HS LB inp rest0 lo r me CTX.
  intros m MU. destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp.
  eapply relro_clean_munch; [exact RELRO| exact MU|]. unfold slow_WG, RELRO_LO, RELRO_HI. cbn [disjoint_from].
  below_openG BEL. pose proof IO as I0. io_openG I0.
  pose proof (lgo_s _ _ _ _ LAY) as (_ & _ & _ & Is). pose proof (lgo_w _ _ _ _ LAY) as (_ & _ & _ & Iw).
  pose proof (lgo_p _ _ _ _ LAY) as (_ & _ & _ & Ip).
  pose proof (lgo_h _ _ _ _ LAY) as (_ & _ & _ & Ih). pose proof (lgo_b _ _ _ _ LAY) as (_ & _ & _ & Ib).
  pose proof (iog_img _ _ _ _ _ _ _ IO) as Io.
  repeat split; lia.
Qed.

Lemma slow_dinG : forall m, munch (slow_WG L WS HS LB rest0 lo r) me m -> din m L inp.
Proof using L WS HS LB inp rest0 lo r me CTX.
  intros m MU. destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_SLOW_STACK in LOsp. unfold din in *.
  eapply bytes_at_transport; [exact DIN| exact MU|]. unfold slow_WG. cbn [disjoint_from]. rewrite zb8_length.
  below_openG BEL. pose proof IO as I0. io_openG I0. unfold zlength in *.
  pose proof (iog_is _ _ _ _ _ _ _ IO) as J1. pose proof (iog_iw _ _ _ _ _ _ _ IO) as J2.
  pose proof (iog_ip _ _ _ _ _ _ _ IO) as J3. pose proof (iog_ih _ _ _ _ _ _ _ IO) as J4.
  pose proof (iog_ib _ _ _ _ _ _ _ IO) as J5. pose proof (iog_io _ _ _ _ _ _ _ IO) as J6.
  unfold apart, zlength in *. repeat split; lia.
Qed.

Lemma slow_epiG : forall (dF : deflate_state) (code : Z),
  SKretG L WS HS LB flush rest0 lo r F fc me (slow_post_genG r F fc L WS HS LB dF code inp rest0 lo me) code dF.
Proof using L WS HS LB flush inp rest0 lo r F fc me CTX.
  intros dF code. unfold SKretG. intros until m'. intros (DR & SZ & DOUT & _ & (j0 & FR) & STK & MU & WM & MI).
  unfold slow_frame in FR. unfold Z_SLOW_EPI.
  pose proof (slow_dinG m' MU) as DIN. unfold slow_WG in MU.
  pose proof (scg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_SLOW_STACK in LOsp.
  do 15 zs.
  release_frame FR STK (bv_unsigned (r_sp r)).
  apply evt_done. unfold slow_post_genG. do 14 eexists. exists m'.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|].
  split; [exact DR|]. split; [exact SZ|]. split; [exact DIN| exact DOUT].
Qed.
End KITG.
