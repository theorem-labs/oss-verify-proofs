(** * ZL2W.RtIEndRepAX — the inflate rep's end facts (g-residue,           ; item (b) text 2, piece (c)).  NEW.
    [isrA_end]: RtIendAXJK's ISR_ENDA in its corrected form (              s2): from RtIRepAX.isrA and the stream's
    public cells (the iend K pre's zpub), the stream's 112 bytes as IA_EndR.iar_strmF, the state block's head (the
    stream pointer and a live mode), its alignment, the window pointer at +88, and the stream's blocks up to order.
    The cells come from W5AR's rep as W5A/A/Zc_iendA reads them (izq's private cells, IST's isA, MF_mode_range). *)
(* [A14] g-residue            DEV draft (ASan 1.4 inflate rep), from the d10-asan stage copy: the window pointer +72 -> +88, the state block 7160 -> 7176, and the isA head read for it gains 1.4's reqwrap and pad (after wrap / dmax) and reqbits and pad (around wbits..wnext), as in the 1.4 ZG_irep draft. Not built. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZProg ZIface InflateState RefInflateSafeTY RefInflateSafeS2 ZApiInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZG Require Import ZTaintI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Spec Require Import ZApi ZInst.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Z_iimgA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Z_zriA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.GzIA.IA_EndR OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.GzIA.IA_InitR.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Malloc.Malloc_ifaceP.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzI.IRealS.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zg_infl_iface_flA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require RtImageA RtEnvAX RtIRepAX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.M0J.Tr.
(* kitfix4 alias stage: Module SI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.ZIface expanded *)
(* kitfix4 alias stage: Module SS := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateState expanded *)
(* kitfix4 alias stage: Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec expanded *)
(* kitfix4 alias stage: Module GR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzI.IRealS expanded *)
(* kitfix4 alias stage: Module IER := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.GzIA.IA_EndR expanded *)
(* kitfix4 alias stage: Module IRA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIRepAX expanded *)
(* kitfix4 alias stage: Module ZRA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5AR.AI.Z_zriA expanded *)
(* kitfix4 alias stage: Module ZFA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zg_infl_iface_flA expanded *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.
(* kitfix4 alias stage: Module ZHK := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit expanded *)
Local Notation psegs := RtImageA.rta_psegs.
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
  apply (proj1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.rw_cells_app m A l1 (l2 ++ l3))) in H. destruct H as (H1 & H23).
  apply (proj1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.rw_cells_app m _ l2 l3)) in H23. destruct H23 as (H2 & H3).
  destruct (rw_cells_forget psegs m _ _ H2) as (j & Hj). exists j.
  apply (proj2 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.rw_cells_app m A l1 _)). split; [exact H1|].
  apply (proj2 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.rw_cells_app m _ _ l3)). split; [exact Hj|].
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

Lemma isrA_end : forall (i : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzI.IRealS.istate OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr) (m : mem) (S nin ain tin nout aout tout : Z) (p1 p2 : list byte),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIRepAX.isrA i m S -> rw_cells psegs m S (zs_pub nin ain tin nout aout tout p1 p2) ->
  exists (msgp adl md : Z) (jdt jrs : list byte) (ps : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr),
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzI.IRealS.ii_s i = ps
    /\ rw_cells psegs m S (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.GzIA.IA_EndR.iar_strmF nin ain tin nout aout tout p1 p2 msgp (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr ps) jdt adl jrs)
    /\ rw_cells psegs m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr ps) [C8 (Z_to_bv 64 S); C4 (Z_to_bv 64 md)] /\ 16180 <= md <= 16211
    /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr ps mod 8 = 0
    /\ ((exists (pw : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gptr) (nw : Z), OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzI.IRealS.ii_w i = Some pw
           /\ rw_cells psegs m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr ps + 88) [C8 (Z_to_bv 64 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr pw))] /\ 0 <= nw
           /\ Permutation (map (RtEnvAX.oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIRepAX.isownA i)) [(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr pw, nw); (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr ps, 7176)])
        \/ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzI.IRealS.ii_w i = None /\ rw_cells psegs m (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr ps + 88) [C8 (Z_to_bv 64 0)]
           /\ Permutation (map (RtEnvAX.oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIRepAX.isownA i)) [(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr ps, 7176)])).
Proof.
  intros i m S nin ain tin nout aout tout p1 p2 ISR PUB.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIRepAX.isrA_facts i m S ISR) as (_ & WLEN).
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIRepAX.chA_perm i WLEN) as PCH.
  destruct ISR as (x & s_z & ZR & HR & HW).
  destruct ZR as (L & sa & EL & ES & IQ & IR & TY & PT).
  assert (MODE : 16180 <= is_mode sa <= 16211).
  { destruct IR as (_ & _ & HINV & _). destruct HINV as (_ & _ & HMF). pose proof (MF_mode_range _ _ _ _ HMF) as RM.
    unfold HEAD, MEM in RM. lia. }
  destruct IQ as ((dt & p3 & resv & ZQ) & ISTm).
  pose proof (ist_lay _ _ _ _ _ ISTm) as LAY. pose proof (ilayA_ranges haII L sa LAY) as ((As0 & As16 & AsT) & _ & RW).
  pose proof (ist_A _ _ _ _ _ ISTm) as GA. unfold isA, isA_cells in GA.
  (* the stream's chunks: the state at il_As L *)
  assert (EAs : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtMSpec.gaddr (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzI.IRealS.ii_s i) = il_As L).
  { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIRepAX.chA, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIRepAX.iw_optA, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zg_infl_iface_flA.i_chunksN, ichunks in EL.
    destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzI.IRealS.ii_w i) as [pw|]; destruct (is_window_blk sa) as [b|]; cbn [option_map app] in EL.
    - injection EL as E1 E2 E3. exact E3.
    - apply (f_equal (@length _)) in EL. cbn [length] in EL. discriminate EL.
    - apply (f_equal (@length _)) in EL. cbn [length] in EL. discriminate EL.
    - injection EL as E1. exact E1. }
  (* the stream's 112 bytes *)
  rewrite ES in ZQ.
  destruct (priv_recast m (S + 48) _ _ _ _ _ _ _ dt p3 ZQ) as (jdt & jrs & ZQ').
  assert (EZA : ii_zcalloc haII = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.GzIA.IA_InitR.IAR_ZALLOC) by reflexivity.
  assert (EZF : ii_zcfree haII = OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.GzIA.IA_InitR.IAR_ZFREE) by reflexivity.
  rewrite EZA, EZF in ZQ'.
  exists (imsg_ptr haII (zs_msg (iz_z x))), (zs_adler (iz_z x)), (is_mode sa), jdt, jrs, (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzI.IRealS.ii_s i).
  split; [reflexivity|].
  split.
  { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.GzIA.IA_EndR.iar_strmF. apply (proj2 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.rw_cells_app m S _ _)). split; [exact PUB|].
    cbn [cells_size csize Nat.add zs_pub]. rewrite EAs. exact ZQ'. }
  (* the state block's head *)
  split.
  { rewrite EAs. rewrite ES in GA.
    exact (proj1 (proj1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.rw_cells_app m (il_As L) [C8 (wz S); C4 (wz (is_mode sa))] _) GA)). }
  split; [exact MODE|].
  split; [rewrite EAs; Z.div_mod_to_equations; lia|].
  (* the window pointer at +88 *)
  pose proof (proj2 (proj1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.rw_cells_app m (il_As L)
    [C8 (wz (il_S L)); C4 (wz (is_mode sa)); C4 (wz (is_last sa)); C4 (wz (is_wrap sa)); C4 (wz (is_reqwrap sa)); C4 (wz (is_havedict sa));
     C4 (wz (is_flags sa)); C4 (wz (is_dmax sa)); C4 (wz 0); C8 (wz (is_check sa)); C8 (wz (is_total sa)); C8 (wz (is_head sa));
     C4 (wz (is_reqbits sa)); C4 (wz (is_wbits sa)); C4 (wz (is_wsize sa)); C4 (wz (is_whave sa)); C4 (wz (is_wnext sa)); C4 (wz 0)] _) GA)) as GW.
  cbn [cells_size csize Nat.add] in GW.
  pose proof (proj1 (proj1 (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zh_kit.rw_cells_app m _ [C8 (wz (win_addr L (is_window_blk sa)))] _) GW)) as GW1.
  rewrite EAs.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIRepAX.chA, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIRepAX.iw_optA, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.Zg_infl_iface_flA.i_chunksN, ichunks in EL.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W.RtIRepAX.isownA, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzI.IRealS.iblocks in PCH |- *.
  destruct (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzI.IRealS.ii_w i) as [pw|] eqn:EW; destruct (is_window_blk sa) as [b|] eqn:EB; cbn [option_map app] in EL.
  - injection EL as E1 E2 E3.
    left. exists pw, (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateState.is_window (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.GzI.IRealS.ii_x i))).
    split; [reflexivity|].
    split; [unfold win_addr in GW1; rewrite E1; exact GW1|].
    split; [rewrite (WLEN ltac:(discriminate)); apply Z.pow_nonneg; lia|].
    cbn [map]. unfold RtEnvAX.oblk. cbn [fst snd]. rewrite EAs. change OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateState.SIZEOF_inflate_state with 7176. apply perm_swap.
  - apply (f_equal (@length _)) in EL. cbn [length] in EL. discriminate EL.
  - apply (f_equal (@length _)) in EL. cbn [length] in EL. discriminate EL.
  - right. split; [reflexivity|].
    split; [unfold win_addr in GW1; exact GW1|].
    cbn [map]. unfold RtEnvAX.oblk. cbn [fst snd]. rewrite EAs. change OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.InflateState.SIZEOF_inflate_state with 7176. apply Permutation_refl.
Qed.
