(* SPDX-License-Identifier: MIT *)
(** * GzAT.GzDeflIoA2 — GzAInst/GzDeflA's IO and IOP at the halts instance, whole

    io_in put every input fact of [dio_sep] under [0 < nin] and gave IO the premise [in_placeA] (the
    caller's buffer: none, owned apart from the stream, or on the stack at or above sp).  This file assembles IO and
    its deflateParams twin IOP at env := genvA, RT := RTA, over any stream record's projections, from GzDeflIoA's
    field lemmas:
    - [gA_io]: IO, the type GzAT/GzCompPremAL takes as its section premise IO;
    - [gA_iop]: IOP, the type GzDeflA.gA_dparams_cspecA takes.
    Both take the callee stack as a free table [cs]: their premise [lo <= sp - cs _] is not used. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA Arr FP.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_dview.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow RT_iface RT_rep RT_artfacts ZG_dview ZG_drep ZA_kit Z_dimgA
  Zg_defl_ifaceA Z_fwA Z_deflateA Zlib_iface ZA_env Z_defl_iface L_libA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzRel GzContracts GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import GzContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAW Require Import GzDeflCallsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzDAA Require Import DAA_Zrd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAInst Require Import GzEnvA GzZrdA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAInst Require GzDeflA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAT Require GzDeflIoA.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section Io2.
Context {DS : Type}.
Variables (ds dw dp dh db : DS -> gptr).
Variable cs : gz_callee -> Z.
Local Notation DBL := (dblocksA ds dw dp dh db).
Local Notation LAYI S d := (GzDeflA.dlayI ds dw dp dh db S d).

(** in_placeA's input, when there is input, in the two forms GzDeflIoA.gA_io_in reads: owned apart from the stream,
    or on the client's stack at the call's runtime state (art_acc_stack_keep, through GzDeflA.in_placeA_stk). *)
Lemma gA_in_place_split : forall (Σ : rts RTA) m O sp lo S ni d (inb : list Z),
  ART RTA Σ m -> call_ok RTA Σ m sp lo -> 0 < zlen inb ->
  in_placeA gaddr DBL O sp S ni d inb m ->
  (owned_in gaddr O [(ni, ni + zlen inb)] /\ disjoint_from ((S, S + ZSTREAM_SIZE) :: fp_of gaddr (DBL d)) ni (zlen inb))
  \/ in_stk RTA Σ (bv_unsigned sp) ni (zlen inb).
Proof.
  intros Σ m O sp lo S ni d inb HA CALL NE PL.
  destruct PL as [E | [PL | (H1 & H2 & H3)]].
  - subst inb. cbn in NE. unfold zlen in NE. cbn in NE. lia.
  - left. exact PL.
  - right. destruct CALL as (_ & C1 & C2 & _).
    unfold RT_STACK in C2.
    (* in_placeA_stk's frame-table premise is about its own cfk_of: a constant table meets it *)
    exact (GzDeflA.in_placeA_stk RTA (fun _ => ZA_FRAMES) (le_n _) rta_art_facts Σ m sp ni (zlen inb) HA
             ltac:(lia) H1 H2 H3).
Qed.

Lemma gA_io : forall (Σ : rts RTA) c s m O sp tp lo S ni no d (inb w : list Z),
  env_A gaddr genvA clA_live clA_frames RTA Σ c s m O sp tp lo -> ART RTA Σ m -> call_ok RTA Σ m sp lo ->
  lo <= bv_unsigned sp - cs CDeflate -> 0 < zlen w < 2 ^ 31 -> zlen inb < 2 ^ 31 ->
  (inb = [] \/ ni + zlen inb <= no \/ no + zlen w <= ni) ->
  owned_in gaddr O ((S, S + ZSTREAM_SIZE) :: (no, no + zlen w) :: fp_of gaddr (DBL d)) ->
  disjoint_from ((S, S + ZSTREAM_SIZE) :: fp_of gaddr (DBL d)) no (zlen w) ->
  in_placeA gaddr DBL O sp S ni d inb m ->
  dlay_below (dl_io (LAYI S d) ni no) lo (bv_unsigned sp)
  /\ dio_sep haI (dl_io (LAYI S d) ni no) (zlength (map (fun v => v mod 256) inb)) (Z.of_nat (length (gz_bytes w))) lo
       (bv_unsigned sp)
  /\ (map (fun v => v mod 256) inb = [] \/ in_chunk (rt_live RTA Σ) ni (zlength (map (fun v => v mod 256) inb))
      \/ in_stk RTA Σ (bv_unsigned sp) ni (zlength (map (fun v => v mod 256) inb)))
  /\ (gz_bytes w = [] \/ in_chunk (rt_live RTA Σ) no (Z.of_nat (length (gz_bytes w)))).
Proof.
  intros Σ c s m O sp tp lo S ni no d inb w HE HA CALL Hlo Hw Hn SEP OWN DJ PL.
  destruct (GzDeflIoA.gA_io_out ds dw dp dh db Σ c s m O sp tp lo S ni no d w HE OWN DJ)
    as (BEL & NO & IMG & OS & OW & OP & OH & OB & OSS & ZO & OC).
  assert (EI : zlength (map (fun v => v mod 256) inb) = zlen inb)
    by (unfold zlength, zlen; rewrite length_map; reflexivity).
  destruct inb as [|b inb'].
  - (* no input: every input fact is vacuous *)
    split; [exact BEL|]. split.
    + constructor.
      * (* zlength (map _ []) is 0 by computation *)
        split; [exact (Z.le_refl 0) | intros Hc; exfalso; exact (Z.lt_irrefl 0 Hc)].
      * exact NO.
      * exact IMG.
      * exact OS.
      * exact OW.
      * exact OP.
      * exact OH.
      * exact OB.
      * exact OSS.
      * exact ZO.
    + split; [left; reflexivity| exact OC].
  - assert (NE : 0 < zlen (b :: inb')) by (unfold zlen; cbn [length]; lia).
    pose proof (gA_in_place_split Σ m O sp lo S ni d (b :: inb') HA CALL NE PL) as PL2.
    destruct (GzDeflIoA.gA_io_in ds dw dp dh db Σ c s m O sp tp lo S ni no d (b :: inb') w HE OWN SEP PL2 NE)
      as (I1 & I2 & I3 & I4 & I5 & I6 & I7 & I8 & I9 & I10 & IH).
    split; [exact BEL|]. split.
    + constructor.
      * split; [rewrite EI; unfold zlen; lia|].
        intros _. unfold io_inp.
        split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. split; [exact I4|].
        split; [exact I5|]. split; [exact I6|]. split; [exact I7|]. split; [exact I8|].
        split; [exact I9| exact I10].
      * exact NO.
      * exact IMG.
      * exact OS.
      * exact OW.
      * exact OP.
      * exact OH.
      * exact OB.
      * exact OSS.
      * exact ZO.
    + split; [right; exact IH| exact OC].
Qed.

Lemma gA_iop : forall (Σ : rts RTA) c s m O sp tp lo S ni no d (w : list Z),
  env_A gaddr genvA clA_live clA_frames RTA Σ c s m O sp tp lo -> ART RTA Σ m -> call_ok RTA Σ m sp lo ->
  lo <= bv_unsigned sp - cs CDeflateParams -> 0 <= zlen w < 2 ^ 31 ->
  owned_in gaddr O ((S, S + ZSTREAM_SIZE) :: (no, no + zlen w) :: fp_of gaddr (DBL d)) ->
  disjoint_from ((S, S + ZSTREAM_SIZE) :: fp_of gaddr (DBL d)) no (zlen w) ->
  dlay_below (dl_io (LAYI S d) ni no) lo (bv_unsigned sp)
  /\ dio_sep haI (dl_io (LAYI S d) ni no) 0 (Z.of_nat (length (gz_bytes w))) lo (bv_unsigned sp)
  /\ (gz_bytes w = [] \/ in_chunk (rt_live RTA Σ) no (Z.of_nat (length (gz_bytes w)))).
Proof.
  intros Σ c s m O sp tp lo S ni no d w HE HA CALL Hlo Hw OWN DJ.
  destruct (GzDeflIoA.gA_io_out ds dw dp dh db Σ c s m O sp tp lo S ni no d w HE OWN DJ)
    as (BEL & NO & IMG & OS & OW & OP & OH & OB & OSS & ZO & OC).
  split; [exact BEL|]. split; [|exact OC].
  constructor.
  - split; [lia | intros Hc; lia].
  - exact NO.
  - exact IMG.
  - exact OS.
  - exact OW.
  - exact OP.
  - exact OH.
  - exact OB.
  - exact OSS.
  - exact ZO.
Qed.

End Io2.
