(** * W5R.P.Z_defl_kitG — deflate()'s arm kit at every deflateInit2 geometry (mmap-port,           ; geometry pin,
      the deflate-arms kit rows of ORDER-1108; beside Z_defl_kit, whose names keep the old sizes)

    Z_defl_kit's footprint, context, invariant, continuation shapes and post ([defl_WG], [defl_ctxG], [DINVG],
    [DKEG] / [DKG] / [DKBG] / [DKHG] / [DKLG], [defl_post_genG]) with the window, prev, head and pending blocks at
    [2 * WS], [2 * WS], [2 * HS], [4 * LB] bytes, the layout facts of [Z_drepG], and [DREPG] with the context's sizes
    ([dszG]).  [defl_dinG] / [defl_relroG] / [defl_epiG] are Z_defl_kit's lemmas over them; [DSTxG_set_strm] is
    Z_drep's [DST_set_strm] over the 17-field rep.  The frame [defl_frame], the register file [deflR], the epilogue
    pc, [closed_br] / [join_x19] and [errmsg_cells] carry no geometry and are used from Z_defl_kit as they are.  NEW. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                    md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Z_defl_kit.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt f74255877f363944b8980958d0358da6 *)
                                               
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Lib.Tac asan_agrees.Lib.Image asan_agrees.Lib.ZBridge asan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.P.InitMem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_trees_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_defl_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_slow_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_defl_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_drepG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Z.ZIface asan_agrees.Z.DeflateState asan_agrees.Z.DeflateLz asan_agrees.Z.DeflateBlk asan_agrees.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_agrees.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition defl_WG (L : dlay) (WS HS LB : Z) (rest0 : list byte) (lo : Z) (r : sregs) : list ivl :=
  [(lo, bv_unsigned (r_sp r)); (dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Aw L, dl_Aw L + 2 * WS);
   (dl_Ap L, dl_Ap L + 2 * WS); (dl_Ah L, dl_Ah L + 2 * HS); (dl_Ab L, dl_Ab L + 4 * LB);
   (dl_NO L, dl_NO L + Z.of_nat (length rest0))].

Record defl_ctxG (L : dlay) (WS HS LB : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) : Prop :=
  mkDctxG {
  dcg_lo : lo <= bv_unsigned (r_sp r) - Z_DEFLATE_IN_STACK;
  dcg_sp16 : bv_unsigned (r_sp r) mod 16 = 0;
  dcg_lay : dlay_okG L WS HS LB;
  dcg_bel : dlay_belowG L WS HS LB lo (bv_unsigned (r_sp r));
  dcg_io : dio_sepG L WS HS LB (zlength inp) (Z.of_nat (length rest0)) lo;
  dcg_relro : relro_clean me;
  dcg_din : din me L inp }.

Definition DINVG (L : dlay) (WS HS LB : Z) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) (X : deflate_state)
    (m : mem) : Prop :=
  DREPG m L X /\ dszG X WS HS LB /\ dout m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat
  /\ rw_cells psegs m (bv_unsigned (r_sp r) + -64) (defl_frame r)
  /\ stk psegs m lo (bv_unsigned (r_sp r) + -64)
  /\ munch (defl_WG L WS HS LB rest0 lo r) me m /\ wmono psegs me m /\ mem_inv psegs m.

Definition DKEG (L : dlay) (WS HS LB : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32)
    (me : mem) (Q : machine_state -> Prop) (w : word) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y8 y9 y10 y11 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y28 y29 y30 y31 : word) (m' : mem),
    DINVG L WS HS LB rest0 lo r me X m' ->
    evt psegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 y10 y11 w y13 y14 y15 y16 y17 y18 y19 y20 y21 y22
                         (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31) F (wz Z_DEFL_EPI) fc None m' (seg_rom psegs)).

Definition DKG (L : dlay) (WS HS LB : Z) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
    (fc : bv 32) (me : mem) (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y12 y13 y14 y15 y16 y17 y18 y19 y21 y22 y28 y29 y30 y31 : word) (m' : mem),
    DINVG L WS HS LB rest0 lo r me X m' ->
    evt psegs Q (MS (deflR L flush r y1 y5 y6 y7 (wz (dl_S L)) (wz flush) y12 y13 y14 y15 y16 y17 y18 y19 y21 y22 y28 y29 y30 y31)
                    F (wz pc) fc None m' (seg_rom psegs)).

Definition DKBG (L : dlay) (WS HS LB : Z) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
    (fc : bv 32) (me : mem) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y14 y15 y16 y17 y18 y19 y21 y22 y28 y29 y30 y31 : word) (m' : mem),
    DINVG L WS HS LB rest0 lo r me X m' ->
    evt psegs Q (MS (deflR L flush r y1 y5 y6 y7 (wz (dl_S L)) (wz flush) (wz (ds_pending X)) (wz (ds_status X)) y14 y15 y16 y17 y18 y19 y21 y22 y28 y29 y30 y31)
                    F (wz (symaddr (Symbols.Plain.s_deflate + 0x1a0)%Z)) fc None m' (seg_rom psegs)).

Definition DKHG (L : dlay) (WS HS LB : Z) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
    (fc : bv 32) (me : mem) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y13 y14 y15 y16 y17 y18 y19 y21 y22 y28 y29 y30 y31 : word) (m' : mem),
    DINVG L WS HS LB rest0 lo r me X m' ->
    evt psegs Q (MS (deflR L flush r y1 y5 y6 y7 (wz (dl_S L)) (wz flush) (wz (ds_pending X)) y13 y14 y15 y16 y17 y18 y19 y21 y22 y28 y29 y30 y31)
                    F (wz (symaddr (Symbols.Plain.s_deflate + 0x1c4)%Z)) fc None m' (seg_rom psegs)).

Definition DKLG (L : dlay) (WS HS LB : Z) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
    (fc : bv 32) (me : mem) (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y22 y28 y29 y30 y31 : word) (m' : mem),
    DINVG L WS HS LB rest0 lo r me X m' ->
    evt psegs Q (MS (deflR L flush r y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y22 y28 y29 y30 y31)
                    F (wz (symaddr (Symbols.Plain.s_deflate + 0xd98)%Z)) fc None m' (seg_rom psegs)).

Definition defl_post_genG (r : sregs) (F : bvmap 5 word) (fc : bv 32) (L : dlay) (WS HS LB : Z)
    (dF : deflate_state) (w : word) (inp : list Z) (rest0 : list byte) (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (r_ra r) (r_sp r) (r_gp r) (r_tp r) t0 t1 t2 (r_s0 r) (r_s1 r) w a1 a2 a3 a4 a5 a6 a7
                  (r_s2 r) (r_s3 r) (r_s4 r) (r_s5 r) (r_s6 r) (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) t3 t4 t5 t6)
             F (ret_pc (r_ra r)) fc None m' (seg_rom psegs)
    /\ munch (defl_WG L WS HS LB rest0 lo r) m m'
    /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned (r_sp r))
    /\ DREPG m' L dF /\ dszG dF WS HS LB /\ din m' L inp /\ dout m' L rest0 (ds_strm dF).

(** Z_defl_kit's footprint and context are the instance at the 32768 / 32768 / 16384 geometry. *)
Lemma defl_WG_old : forall L rest0 lo r, defl_WG L 32768 32768 16384 rest0 lo r = defl_W L rest0 lo r.
Proof. reflexivity. Qed.

Lemma defl_ctx_G : forall L inp rest0 lo r me, defl_ctx L inp rest0 lo r me -> defl_ctxG L 32768 32768 16384 inp rest0 lo r me.
Proof.
  intros L inp rest0 lo r me [LO SP LAY BEL IO RE DIN]. constructor; try assumption;
    first [apply dlay_ok_G | apply dlay_below_G | apply dio_sep_G]; assumption.
Qed.

(** Z_drep's [DST_set_strm] over the 17-field rep. *)
Lemma DSTxG_set_strm : forall B m L s c, (B m L s -> B m L (set_strm s c)) -> DSTxG B m L s -> DSTxG B m L (set_strm s c).
Proof.
  intros B m L s c HB [HA HB0 HC HD Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend Hlens Hlay Hgeo].
  constructor; [exact HA| exact (HB HB0)| exact HC| exact HD| exact Hlt| exact Hdt| exact Hbt| exact Hblc| exact Hheap| exact Hdep
               | exact Hwin| exact Hprev| exact Hhead| exact Hpend| | exact Hlay| exact Hgeo].
  destruct Hlens as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13].
  constructor; [exact L1| exact L2| exact L3| exact L4| exact L5| exact L6| exact L7| exact L8| exact L9| exact L10| exact L11| exact L12| exact L13].
Qed.

Lemma dszG_set_strm : forall s c WS HS LB, dszG s WS HS LB -> dszG (set_strm s c) WS HS LB.
Proof. intros s c WS HS LB H. exact H. Qed.

Section DKITG.
Variables (L : dlay) (WS HS LB : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word)
  (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctxG L WS HS LB inp rest0 lo r me.

Lemma defl_dinG : forall m, munch (defl_WG L WS HS LB rest0 lo r) me m -> din m L inp.
Proof using L WS HS LB inp rest0 lo r me CTX.
  intros m MU. destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp. unfold din in *.
  eapply bytes_at_transport; [exact DIN| exact MU|]. unfold defl_WG. cbn [disjoint_from]. rewrite zb8_length.
  below_openG BEL. pose proof IO as I0. io_openG I0. unfold zlength in *.
  pose proof (iog_is _ _ _ _ _ _ _ IO) as J1. pose proof (iog_iw _ _ _ _ _ _ _ IO) as J2.
  pose proof (iog_ip _ _ _ _ _ _ _ IO) as J3. pose proof (iog_ih _ _ _ _ _ _ _ IO) as J4.
  pose proof (iog_ib _ _ _ _ _ _ _ IO) as J5. pose proof (iog_io _ _ _ _ _ _ _ IO) as J6.
  unfold apart, zlength in *. repeat split; lia.
Qed.

Lemma defl_relroG : forall m, munch (defl_WG L WS HS LB rest0 lo r) me m -> relro_clean m.
Proof using L WS HS LB inp rest0 lo r me CTX.
  intros m MU. destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp.
  eapply relro_clean_munch; [exact RELRO| exact MU|]. unfold defl_WG, RELRO_LO, RELRO_HI. cbn [disjoint_from].
  below_openG BEL. pose proof IO as I0. io_openG I0.
  pose proof (lgo_s _ _ _ _ LAY) as (_ & _ & _ & Is). pose proof (lgo_w _ _ _ _ LAY) as (_ & _ & _ & Iw).
  pose proof (lgo_p _ _ _ _ LAY) as (_ & _ & _ & Ip).
  pose proof (lgo_h _ _ _ _ LAY) as (_ & _ & _ & Ih). pose proof (lgo_b _ _ _ _ LAY) as (_ & _ & _ & Ib).
  pose proof (iog_img _ _ _ _ _ _ _ IO) as Io.
  repeat split; lia.
Qed.

Lemma defl_epiG : forall (dF : deflate_state) (w12 : word)
    (y1 y5 y6 y7 y8 y9 y10 y11 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y28 y29 y30 y31 : word) (m' : mem),
  DINVG L WS HS LB rest0 lo r me dF m' ->
  evt psegs (defl_post_genG r F fc L WS HS LB dF w12 inp rest0 lo me)
    (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -64)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 y10 y11 w12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 (r_s7 r) (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31)
        F (wz Z_DEFL_EPI) fc None m' (seg_rom psegs)).
Proof using L WS HS LB inp rest0 lo r F fc me CTX.
  intros until m'. intros (DR & SZ & DOUT & _ & FR & STK & MU & WM & MI). unfold defl_frame in FR. unfold Z_DEFL_EPI.
  pose proof (defl_dinG m' MU) as DIN.
  pose proof (dcg_lo _ _ _ _ _ _ _ _ _ CTX) as LOsp. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp.
  do 9 zs. release_frame FR STK (bv_unsigned (r_sp r)).
  zs. zs.
  apply evt_done. unfold defl_post_genG. do 14 eexists. exists m'.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|].
  split; [exact DR|]. split; [exact SZ|]. split; [exact DIN| exact DOUT].
Qed.
End DKITG.
