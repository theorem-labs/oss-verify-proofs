(* unit-d            B 1.4 (the window pointer +72 -> +88 and the 1.4 isA head, as my         RtIEndRepAX         ): ZL2W/RtIEndRepBX = that A text by             's                        with its                           , unchanged *)
(** * ZL2W.RtIEndRepAX — the inflate rep's end facts (g-residue,           ; item (b) text 2, piece (c)).  NEW.
    [isrA_end]: RtIendAXJK's ISR_ENDA in its corrected form (              s2): from RtIRepBX.isrA and the stream's
    public cells (the iend K pre's zpub), the stream's 112 bytes as IB_EndR.ibr_strmF, the state block's head (the
    stream pointer and a live mode), its alignment, the window pointer at +88, and the stream's blocks up to order.
    The cells come from W5AR's rep as W5B/A/Zc_iendA reads them (izq's private cells, IST's isA, MF_mode_range). *)
(* [A14] g-residue            DEV draft (ASan 1.4 inflate rep), from the d10-asan stage copy: the window pointer +72 -> +88, the state block 7160 -> 7176, and the isA head read for it gains 1.4's reqwrap and pad (after wrap / dmax) and reqbits and pad (around wbits..wnext), as in the 1.4 ZG_irep draft. Not built. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZProg ZIface InflateState RefInflateSafeTY RefInflateSafeS2 ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZG Require Import ZTaintI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import ZApi ZInst.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_zriA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_EndR OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_InitR.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Malloc.Malloc_ifaceP.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI.IRealS.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zg_infl_iface_flA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB RtEnvBX RtIRepBX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.Tr.
Module SI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.
Module SS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.
Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Module GR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI.IRealS.
Module IER := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_EndR.
Module IRA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtIRepBX.
Module ZRA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_zriA.
Module ZFA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zg_infl_iface_flA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Module ZHK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Local Notation psegs := RtImageB.rtb_psegs.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Import ListNotations.
Open Scope Z_scope.
#[local] Transparent the_zapi.

(** a cell group read as one blob of the same size *)
Lemma rw_cells_blob_mid : forall (m : mem) (A : Z) (l1 l2 l3 : list cell),
  rw_cells psegs m A (l1 ++ l2 ++ l3) ->
  exists j : list byte, rw_cells psegs m A (l1 ++ [CB (cells_size l2) j] ++ l3).
Proof.
  intros m A l1 l2 l3 H.
  apply (proj1 (ZHK.rw_cells_app m A l1 (l2 ++ l3))) in H. destruct H as (H1 & H23).
  apply (proj1 (ZHK.rw_cells_app m _ l2 l3)) in H23. destruct H23 as (H2 & H3).
  destruct (rw_cells_forget psegs m _ _ H2) as (j & Hj). exists j.
  apply (proj2 (ZHK.rw_cells_app m A l1 _)). split; [exact H1|].
  apply (proj2 (ZHK.rw_cells_app m _ _ l3)). split; [exact Hj|].
  cbn [cells_size csize]. rewrite Nat.add_0_r. exact H3.
Qed.

(** izq's private cells, read as iar_strmF's (the data type and the reserved word as blobs) *)
Lemma priv_recast : forall (m : mem) A (c1 c2 c3 c4 c5 c6 c7 : word) (dt : word) (p3 : list byte),
  rw_cells psegs m A [C8 c1; C8 c2; C8 c3; C8 c4; C8 c5; C4 dt; CB 4 p3; C8 c6; C8 c7] ->
  exists jdt jrs : list byte, rw_cells psegs m A [C8 c1; C8 c2; C8 c3; C8 c4; C8 c5; CB 8 jdt; C8 c6; CB 8 jrs].
Proof.
  intros m A c1 c2 c3 c4 c5 c6 c7 dt p3 H.
  destruct (rw_cells_blob_mid m A [C8 c1; C8 c2; C8 c3; C8 c4; C8 c5] [C4 dt; CB 4 p3] [C8 c6; C8 c7] H) as (jdt & H1).
  destruct (rw_cells_blob_mid m A [C8 c1; C8 c2; C8 c3; C8 c4; C8 c5; CB 8 jdt; C8 c6] [C8 c7] [] H1) as (jrs & H2).
  exists jdt, jrs. exact H2.
Qed.

Lemma isrA_end : forall (i : GR.istate RMSp.gptr) (m : mem) (S nin ain tin nout aout tout : Z) (p1 p2 : list byte),
  IRA.isrA i m S -> rw_cells psegs m S (zs_pub nin ain tin nout aout tout p1 p2) ->
  exists (msgp adl md : Z) (jdt jrs : list byte) (ps : RMSp.gptr),
    GR.ii_s i = ps
    /\ rw_cells psegs m S (IER.ibr_strmF nin ain tin nout aout tout p1 p2 msgp (RMSp.gaddr ps) jdt adl jrs)
    /\ rw_cells psegs m (RMSp.gaddr ps) [C8 (Z_to_bv 64 S); C4 (Z_to_bv 64 md)] /\ 16180 <= md <= 16211
    /\ RMSp.gaddr ps mod 8 = 0
    /\ ((exists (pw : RMSp.gptr) (nw : Z), GR.ii_w i = Some pw
           /\ rw_cells psegs m (RMSp.gaddr ps + 88) [C8 (Z_to_bv 64 (RMSp.gaddr pw))] /\ 0 <= nw
           /\ Permutation (map (RtEnvBX.oblk RMSp.gaddr) (IRA.isownA i)) [(RMSp.gaddr pw, nw); (RMSp.gaddr ps, 7176)])
        \/ (GR.ii_w i = None /\ rw_cells psegs m (RMSp.gaddr ps + 88) [C8 (Z_to_bv 64 0)]
           /\ Permutation (map (RtEnvBX.oblk RMSp.gaddr) (IRA.isownA i)) [(RMSp.gaddr ps, 7176)])).
Proof.
  intros i m S nin ain tin nout aout tout p1 p2 ISR PUB.
  pose proof (IRA.isrA_facts i m S ISR) as (_ & WLEN).
  pose proof (IRA.chA_perm i WLEN) as PCH.
  destruct ISR as (x & s_z & ZR & HR & HW).
  destruct ZR as (L & sa & EL & ES & IQ & IR & TY & PT).
  assert (MODE : 16180 <= is_mode sa <= 16211).
  { destruct IR as (_ & _ & HINV & _). destruct HINV as (_ & _ & HMF). pose proof (MF_mode_range _ _ _ _ HMF) as RM.
    unfold HEAD, MEM in RM. lia. }
  destruct IQ as ((dt & p3 & resv & ZQ) & ISTm).
  pose proof (ist_lay _ _ _ _ _ ISTm) as LAY. pose proof (ilayA_ranges haII L sa LAY) as ((As0 & As16 & AsT) & _ & RW).
  pose proof (ist_A _ _ _ _ _ ISTm) as GA. unfold isA, isA_cells in GA.
  (* the stream's chunks: the state at il_As L *)
  assert (EAs : RMSp.gaddr (GR.ii_s i) = il_As L).
  { unfold IRA.chA, IRA.iw_optA, ZFA.i_chunksN, ichunks in EL.
    destruct (GR.ii_w i) as [pw|]; destruct (is_window_blk sa) as [b|]; cbn [option_map app] in EL.
    - injection EL as E1 E2 E3. exact E3.
    - apply (f_equal (@length _)) in EL. cbn [length] in EL. discriminate EL.
    - apply (f_equal (@length _)) in EL. cbn [length] in EL. discriminate EL.
    - injection EL as E1. exact E1. }
  (* the stream's 112 bytes *)
  rewrite ES in ZQ.
  destruct (priv_recast m (S + 48) _ _ _ _ _ _ _ dt p3 ZQ) as (jdt & jrs & ZQ').
  assert (EZA : ii_zcalloc haII = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_InitR.IBR_ZALLOC) by reflexivity.
  assert (EZF : ii_zcfree haII = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.GzIA.IB_InitR.IBR_ZFREE) by reflexivity.
  rewrite EZA, EZF in ZQ'.
  exists (imsg_ptr haII (zs_msg (iz_z x))), (zs_adler (iz_z x)), (is_mode sa), jdt, jrs, (GR.ii_s i).
  split; [reflexivity|].
  split.
  { unfold IER.ibr_strmF. apply (proj2 (ZHK.rw_cells_app m S _ _)). split; [exact PUB|].
    cbn [cells_size csize Nat.add zs_pub]. rewrite EAs. exact ZQ'. }
  (* the state block's head *)
  split.
  { rewrite EAs. rewrite ES in GA.
    exact (proj1 (proj1 (ZHK.rw_cells_app m (il_As L) [C8 (wz S); C4 (wz (is_mode sa))] _) GA)). }
  split; [exact MODE|].
  split; [rewrite EAs; Z.div_mod_to_equations; lia|].
  (* the window pointer at +88 *)
  pose proof (proj2 (proj1 (ZHK.rw_cells_app m (il_As L)
    [C8 (wz (il_S L)); C4 (wz (is_mode sa)); C4 (wz (is_last sa)); C4 (wz (is_wrap sa)); C4 (wz (is_reqwrap sa)); C4 (wz (is_havedict sa));
     C4 (wz (is_flags sa)); C4 (wz (is_dmax sa)); C4 (wz 0); C8 (wz (is_check sa)); C8 (wz (is_total sa)); C8 (wz (is_head sa));
     C4 (wz (is_reqbits sa)); C4 (wz (is_wbits sa)); C4 (wz (is_wsize sa)); C4 (wz (is_whave sa)); C4 (wz (is_wnext sa)); C4 (wz 0)] _) GA)) as GW.
  cbn [cells_size csize Nat.add] in GW.
  pose proof (proj1 (proj1 (ZHK.rw_cells_app m _ [C8 (wz (win_addr L (is_window_blk sa)))] _) GW)) as GW1.
  rewrite EAs.
  unfold IRA.chA, IRA.iw_optA, ZFA.i_chunksN, ichunks in EL.
  unfold IRA.isownA, GR.iblocks in PCH |- *.
  destruct (GR.ii_w i) as [pw|] eqn:EW; destruct (is_window_blk sa) as [b|] eqn:EB; cbn [option_map app] in EL.
  - injection EL as E1 E2 E3.
    left. exists pw, (SI.arr_len (SS.is_window (GR.ii_x i))).
    split; [reflexivity|].
    split; [unfold win_addr in GW1; rewrite E1; exact GW1|].
    split; [rewrite (WLEN ltac:(discriminate)); apply Z.pow_nonneg; lia|].
    cbn [map]. unfold RtEnvBX.oblk. cbn [fst snd]. rewrite EAs. change SS.SIZEOF_inflate_state with 7176. apply perm_swap.
  - apply (f_equal (@length _)) in EL. cbn [length] in EL. discriminate EL.
  - apply (f_equal (@length _)) in EL. cbn [length] in EL. discriminate EL.
  - right. split; [reflexivity|].
    split; [unfold win_addr in GW1; exact GW1|].
    cbn [map]. unfold RtEnvBX.oblk. cbn [fst snd]. rewrite EAs. change SS.SIZEOF_inflate_state with 7176. apply Permutation_refl.
Qed.
