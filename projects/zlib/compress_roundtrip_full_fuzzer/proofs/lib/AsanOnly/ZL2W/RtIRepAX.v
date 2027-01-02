(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [A14] g-residue            DEV draft (ASan 1.4 inflate rep), from the d10-asan stage copy: the fresh state block is
  7176 bytes (ubsan_halts.ZlibSpec.zmodel.InflateState.SIZEOF_inflate_state at 1.4). Not built. *)
(** * ZL2W.RtIRepAX — the inflate stream's rep at AX (g-residue,           ; item (b) text 2, piece (a)).  NEW.
    The ASan twin of the plain row's          (unit-d            /         [C]), at W5AR's rep:
    - [isrA i m S]: W5AC/AI/Z_zriA.zr_iA of a W5 istream x at the stream's chunks [chA i] (the window, if any, at its
      grant's address and 2 ^ the spec state's wbits; then the state at its own, z_isize), with IStepE's IREL2 from x
      to rzc_specA's istate i and the window agreement IStepE.istep needs;
    - [isownA i]: IRealS.iblocks i (the state block, then the window if any).
    Proved here: [isrA_intro], [isrA_facts] (IBrEnv.isr_facts' text), the keep law [isrA_keep] (the walks' ISR_K) and
    [isownA_iW] (RtIinitAXJK's ISOWN_A).  The init link (ISR_INITA: inflateInit2_'s cells to isrA) and the end facts
    (ISR_ENDA) are pieces (b) and (c); the step (INFJ) is RtInflJA. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr Core.M0J.TrLeave
  Core.M0J.IStepE.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5AC.AI.Z_zriA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.Zg_infl_iface_flA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.RT_iface AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.A.Zlib_iface ubsan_halts.Spec.ZInst.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.ZApi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec Asan.ZL2.RtMSpecA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.I3Init.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZG.RefInflateEqU
  ubsan_halts.ZG.RefInflateEqD.
From Stdlib Require Import Permutation.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.ZL2W.RtEnvAX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzRel Core.Gz.GzContracts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
#[local] Existing Instance harness_allocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.A.ZG_dkit.slia_A_ZG_dkit. (* slia pin (        applier):
  winner A/ZG_dkit.v *)
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageA.rta_psegs.

(** ** 1. The rep *)
Definition iw_optA (i : IRealS.istate OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr) :
  option Z := option_map OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr (IRealS.ii_w
  i).

(** the stream's chunks in W5AR's words (W5A.A.Zg_infl_iface_flA.i_chunksN: the window first, then the state) *)
Definition chA (i : IRealS.istate OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr) : list
  (Z * Z) :=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.Zg_infl_iface_flA.i_chunksN (iw_optA i)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr (IRealS.ii_s i)) (2 ^
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits (IRealS.ii_x i)).

Definition isrA (i : IRealS.istate OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr) (m :
  mem) (S : Z) : Prop :=
  exists (x : ubsan_halts.Z.ZApiInst.istream) (s_z : ubsan_halts.Z.InflateState.inflate_state),
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_zriA.zr_iA m S (chA i) x /\ IREL2 i x
      s_z /\ (IRealS.ii_w i = None <-> ubsan_halts.Z.InflateState.is_window_blk s_z = None).

Definition isownA (i : IRealS.istate OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr) :
  list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr * Z) := IRealS.iblocks i.

Lemma isrA_intro : forall i m S x s_z,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_zriA.zr_iA m S (chA i) x -> IREL2 i x s_z
  ->
  (IRealS.ii_w i = None <-> ubsan_halts.Z.InflateState.is_window_blk s_z = None) -> isrA i m S.
Proof. intros i m S x s_z A B C. exists x, s_z. exact (conj A (conj B C)). Qed.

(** ** 2. Its model facts (IBrEnv.isr_facts' text and proof) *)
Lemma isrA_facts : forall i m S, isrA i m S ->
  (ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits (IRealS.ii_x i) = 0 \/ 8 <=
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits (IRealS.ii_x i) <= 23)
  /\ (IRealS.ii_w i <> None -> ubsan_halts.ZlibSpec.zmodel.ZIface.arr_len
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_window (IRealS.ii_x i)) = 2 ^
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits (IRealS.ii_x i)).
Proof.
  intros i m S (x & s_z & ZR & HR & HW).
  destruct HR as (IRz & _ & ETR & _ & (UIi & _ & _) & _).
  destruct UIi as ((SR & _ & UW) & _).
  split.
  - destruct SR as (_ & _ & _ & _ & _ & _ & _ & _ & WR & _). exact WR.
  - intros NW.
    assert (BL : ubsan_halts.Z.InflateState.is_window_blk s_z <> None) by (intros E; apply NW; apply HW; exact E).
    assert (EB : ubsan_halts.ZlibSpec.zmodel.InflateState.is_window_blk (IRealS.ii_x i) =
      ubsan_halts.Z.InflateState.is_window_blk s_z) by (rewrite <- ETR; reflexivity).
    rewrite EB in UW. destruct (ubsan_halts.Z.InflateState.is_window_blk s_z) as [b|]; [| exfalso; apply BL;
      reflexivity].
    exact (proj1 UW).
Qed.

(** ** 3. The keep law (the walks' ISR_K at isrA / isownA) *)
Lemma outside_fp_in : forall (l : list (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr *
  Z)) x q k, outside (fp_of OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr l) x -> In
  (q, k) l ->
  ~ (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr q <= x <
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr q + k).
Proof.
  induction l as [|[q0 k0] l IH]; intros x q k HO HI; [destruct HI|].
  cbn [fp_of map outside fst snd] in HO. destruct HO as (H0 & HO).
  destruct HI as [E|HI]; [injection E as -> ->; exact H0| exact (IH x q k HO HI)].
Qed.

#[local] Transparent OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.ZInst.the_zapi.
(** W5A's state size is IRealS's *)
Lemma isize_eq : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.ZApi.z_isize
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Spec.ZInst.the_zapi
  = ubsan_halts.ZlibSpec.zmodel.InflateState.SIZEOF_inflate_state.
Proof. reflexivity. Qed.

Lemma isrA_keep : forall i m m' S, isrA i m S ->
  keeps psegs ((S + 48, S + 112) :: fp_of
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr (isownA i)) m m' -> isrA i m' S.
Proof.
  intros i m m' S HI KP.
  pose proof (isrA_facts i m S HI) as (_ & WLEN).
  destruct HI as (x & s_z & ZR & HR & HW). exists x, s_z. split; [| split; [exact HR| exact HW]].
  apply (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_zriA.zr_iA_frame m m' S (chA i) x
    ZR).
  intros a Ha.
  assert (NO : ~ outside ((S + 48, S + 112) :: fp_of
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr (isownA i)) (bv_unsigned a)).
  2:{ exact (proj1 (KP a NO)). }
  cbn [outside]. intros (N1 & N2).
  destruct Ha as [H1 | (p & n & HIn & H2)].
  - apply N1. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.Zlib_iface.ZS_PUB,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.Zlib_iface.ZS_SIZEOF in H1. lia.
  - unfold chA, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.Zg_infl_iface_flA.i_chunksN,
    iw_optA in HIn. unfold isownA, IRealS.iblocks in N2.
    destruct (IRealS.ii_w i) as [w|] eqn:EW; cbn [option_map app In] in HIn.
    + destruct HIn as [E|[E|[]]]; injection E as <- <-.
      * apply (outside_fp_in _ _ w (ubsan_halts.ZlibSpec.zmodel.ZIface.arr_len
        (ubsan_halts.ZlibSpec.zmodel.InflateState.is_window (IRealS.ii_x i))) N2); [right; left; reflexivity|].
        rewrite (WLEN ltac:(discriminate)). exact H2.
      * apply (outside_fp_in _ _ (IRealS.ii_s i) ubsan_halts.ZlibSpec.zmodel.InflateState.SIZEOF_inflate_state N2);
        [left; reflexivity|].
        rewrite <- isize_eq. exact H2.
    + destruct HIn as [E|[]]. injection E as <- <-.
      apply (outside_fp_in _ _ (IRealS.ii_s i) ubsan_halts.ZlibSpec.zmodel.InflateState.SIZEOF_inflate_state N2); [left;
        reflexivity|].
      rewrite <- isize_eq. exact H2.
Qed.

(** ** 3a. The rep facts the INFJ glue reads (IBrEnv.iblks_perm, isr_head; IBrRT.isr_of_rep, at W5AR) *)
Lemma chA_perm : forall i : IRealS.istate
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr,
  (IRealS.ii_w i <> None -> ubsan_halts.ZlibSpec.zmodel.ZIface.arr_len
    (ubsan_halts.ZlibSpec.zmodel.InflateState.is_window (IRealS.ii_x i)) = 2 ^
    ubsan_halts.ZlibSpec.zmodel.InflateState.is_wbits (IRealS.ii_x i)) ->
  Permutation (map (RtEnvAX.oblk OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gaddr)
    (isownA i)) (chA i).
Proof.
  intros i HW. destruct i as [ix iz is iw].
  unfold isownA, IRealS.iblocks, chA, iw_optA,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.Zg_infl_iface_flA.i_chunksN in *. cbn
    [IRealS.ii_w IRealS.ii_s IRealS.ii_x] in *.
  rewrite isize_eq.
  destruct iw as [p|]; cbn [map option_map app] in *.
  - rewrite (HW ltac:(discriminate)). unfold RtEnvAX.oblk. cbn [fst snd]. apply perm_swap.
  - unfold RtEnvAX.oblk. cbn [fst snd]. apply Permutation_refl.
Qed.

Lemma isrA_head : forall i m S, isrA i m S -> ubsan_halts.ZlibSpec.zmodel.InflateState.is_head (IRealS.ii_x i) = 0.
Proof.
  intros i m S (x & s_z & ZR & HR & _).
  destruct ZR as (L & sa & EL & ES & IQ & IRa & TY & PA).
  destruct HR as (IRz & _ & ETR & _).
  unfold ubsan_halts.ZG.ZTaintI.IREL,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZG.RefInflateEqU.ICALL,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZG.RefInflateEqD.IEQ in IRa, IRz. cbv zeta in
    IRa, IRz.
  destruct IRa as (((_ & _ & _ & _ & _ & _ & _ & HDa & _) & _) & _).
  destruct IRz as (((_ & _ & _ & _ & _ & _ & _ & HDz & _) & _) & _).
  destruct PA as [(_ & _ & PH & _)|(_ & _ & PH & _)].
  all: rewrite <- ETR; cbn [trIS ubsan_halts.ZlibSpec.zmodel.InflateState.is_head]; lia.
Qed.

Lemma isrA_of_rep : forall (i : IRealS.istate
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr) x s_z m S,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_zriA.zr_iA m S (chA i) x -> IREL2 i x s_z
    -> isrA i m S.
Proof.
  intros i x s_z m S ZR HR. apply (isrA_intro i m S x s_z ZR HR).
  pose proof ZR as (L & sa & EL & ES & IQ & IRa & TY & PA).
  pose proof HR as (IRz & _).
  unfold ubsan_halts.ZG.ZTaintI.IREL,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZG.RefInflateEqU.ICALL,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.ZG.RefInflateEqD.IEQ in IRa, IRz. cbv zeta in
    IRa, IRz.
  destruct IRa as (((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BLa & _) & _) & _).
  destruct IRz as (((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & BLz & _) & _) & _).
  assert (EW : IRealS.ii_w i = None <-> ubsan_halts.Z.InflateState.is_window_blk sa = None).
  { unfold chA, iw_optA,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5A.A.Zg_infl_iface_flA.i_chunksN,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5A.A.ZG_irep.ichunks in EL.
    destruct (IRealS.ii_w i) as [p|]; destruct (ubsan_halts.Z.InflateState.is_window_blk sa) as [b|]; cbn [option_map
      app] in EL;
      split; intros E; try reflexivity; try discriminate E;
      apply (f_equal (@length _)) in EL; cbn [length] in EL; discriminate EL. }
  rewrite EW, <- BLa, BLz. reflexivity.
Qed.

(**       's ISOWN_LEN (       ): the stream owns at most its state and its window *)
Lemma isownA_len : forall i : IRealS.istate
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.RtMSpec.gptr, (length (isownA i) <= 2)%nat.
Proof. intros i. unfold isownA, IRealS.iblocks. destruct (IRealS.ii_w i); cbn [length]; lia. Qed.

(** ** 4. The fresh state's blocks (RtIinitAXJK's ISOWN_A) *)
Lemma isownA_iW : forall (j : list Z) (A wb : Z),
  isownA (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.I3Init.iW j
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.bA A, A) wb) =
    [((OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.ZL2.RtMSpecA.bA A, A), 7176)].
Proof. intros j A wb. unfold isownA, IRealS.iblocks,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2.I3Init.iW. cbn [IRealS.ii_s IRealS.ii_w].
  reflexivity. Qed.
