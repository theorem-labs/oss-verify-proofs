(* SPDX-License-Identifier: MIT *)
(** * GzAT.GzDeflIoA — GzAInst/GzDeflA's IO / IOP at the halts instance

    IO (and its deflateParams twin IOP) asks, at a deflate call of the instance (env := genvA, RTA), the layout below
    the stack window ([dlay_below]), the I/O separation ([dio_sep]) and the buffers' homes ([in_chunk] / [in_stk]).
    This file proves them field by field, so that the record is one [constructor] once ' weakened
    [io_ni] lands:
    - [gA_io_out]: the layout and the output side, from the owned blocks (genvA's owned_ok: below lo, outside the
      image and the shadow) and the output's disjointness from the stream and its blocks; the output's home from
      env_A's owned-in-live conjunct. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Frame.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_drep Z_deflate.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow RT_iface RT_rep ZG_drep Z_dimgA Zlib_iface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.Gz Require Import GzDefs GzRel GzDeflCalls.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzA Require Import GzContractsA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzDAA Require Import DAA_Zrd.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzAInst Require Import GzEnvA GzZrdA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** Each interval of [W] owned: inside one owned block, which is owned_ok. *)
Lemma owned_in_ok : forall lo (O : list (gptr * Z)) W, Forall (owned_ok lo) (fp_of gaddr O) -> owned_in gaddr O W ->
  Forall (fun iv => exists a b, In (a, b) (fp_of gaddr O) /\ owned_ok lo (a, b) /\ a <= fst iv /\ snd iv <= b) W.
Proof.
  intros lo O W OK OW. unfold owned_in in OW. rewrite Forall_forall in OK, OW |- *. intros iv Hin.
  destruct (OW iv Hin) as (a & b & Hab & H1 & H2). exists a, b. split; [exact Hab|]. split; [exact (OK _ Hab)|].
  split; assumption.
Qed.

(** An owned interval is inside a live chunk of the runtime (env_A's owned-in-live conjunct). *)
Lemma owned_fp_live : forall (Σ : rts RTA) (O : list (gptr * Z)) a b,
  Forall (fun pn => In (gaddr (fst pn), snd pn) (rt_live RTA Σ)) O -> In (a, b) (fp_of gaddr O) ->
  exists k, In (a, k) (rt_live RTA Σ) /\ a + k = b.
Proof.
  intros Σ O a b HL Hin. unfold fp_of in Hin. apply in_map_iff in Hin as (pn & E & Hpn). injection E as <- <-.
  rewrite Forall_forall in HL. exists (snd pn). split; [exact (HL pn Hpn)| reflexivity].
Qed.

(** The output clear of the stream's shadow: the stream lies in [0, USTACK_TOP), the output off the shadow region. *)
Lemma sh_apart_off : forall S no n lo, 0 < S -> S + 112 <= lo -> lo <= USTACK_TOP -> 0 <= n ->
  (no + n <= shad 0 \/ shad USTACK_TOP <= no) -> sh_apart S no n.
Proof.
  intros S no n lo H1 H2 H3 H4 H5. unfold sh_apart. unfold shad in *. unfold USTACK_TOP in *.
  Z.div_mod_to_equations. lia.
Qed.

Section Io.
Context {DS : Type}.
Variables (ds dw dp dh db : DS -> gptr).
Local Notation DBL := (dblocksA ds dw dp dh db).
Local Notation LAY S d ni no :=
  (Z_deflate.dl_io (dlayA_of S (gaddr (ds d)) (gaddr (dw d)) (gaddr (dp d)) (gaddr (dh d)) (gaddr (db d))) ni no).

Lemma gA_io_out : forall (Σ : rts RTA) c s m O sp tp lo S ni no d (w : list Z),
  env_A gaddr genvA clA_live clA_frames RTA Σ c s m O sp tp lo ->
  owned_in gaddr O ((S, S + ZSTREAM_SIZE) :: (no, no + zlen w) :: fp_of gaddr (DBL d)) ->
  disjoint_from ((S, S + ZSTREAM_SIZE) :: fp_of gaddr (DBL d)) no (zlen w) ->
  dlay_below (LAY S d ni no) lo (bv_unsigned sp)
  /\ (0 < Z_drep.dl_NO (LAY S d ni no) /\ 0 <= Z.of_nat (length (gz_bytes w))
      /\ Z_drep.dl_NO (LAY S d ni no) + Z.of_nat (length (gz_bytes w)) <= lo)
  /\ (Z_drep.dl_NO (LAY S d ni no) + Z.of_nat (length (gz_bytes w)) <= 0x10000
      \/ di_top haI <= Z_drep.dl_NO (LAY S d ni no))
  /\ Z_drep.apart (Z_drep.dl_NO (LAY S d ni no)) (Z.of_nat (length (gz_bytes w))) (Z_drep.dl_As (LAY S d ni no)) 5968
  /\ Z_drep.apart (Z_drep.dl_NO (LAY S d ni no)) (Z.of_nat (length (gz_bytes w))) (Z_drep.dl_Aw (LAY S d ni no)) 65536
  /\ Z_drep.apart (Z_drep.dl_NO (LAY S d ni no)) (Z.of_nat (length (gz_bytes w))) (Z_drep.dl_Ap (LAY S d ni no))
       (2 * 32768)
  /\ Z_drep.apart (Z_drep.dl_NO (LAY S d ni no)) (Z.of_nat (length (gz_bytes w))) (Z_drep.dl_Ah (LAY S d ni no))
       (2 * 32768)
  /\ Z_drep.apart (Z_drep.dl_NO (LAY S d ni no)) (Z.of_nat (length (gz_bytes w))) (Z_drep.dl_Ab (LAY S d ni no)) 65536
  /\ Z_drep.apart (Z_drep.dl_NO (LAY S d ni no)) (Z.of_nat (length (gz_bytes w))) (Z_drep.dl_S (LAY S d ni no)) 112
  /\ sh_apart (Z_drep.dl_S (LAY S d ni no)) (Z_drep.dl_NO (LAY S d ni no)) (Z.of_nat (length (gz_bytes w)))
  /\ (gz_bytes w = [] \/ in_chunk (rt_live RTA Σ) (Z_drep.dl_NO (LAY S d ni no)) (Z.of_nat (length (gz_bytes w)))).
Proof.
  intros Σ c s m O sp tp lo S ni no d w HE OWN DJ.
  destruct HE as (EV & _ & HLV & _).
  destruct EV as (_ & LOSP & SEGLO & SPU & _ & _ & OWOK & _).
  pose proof (owned_in_ok lo O _ OWOK OWN) as OW.
  unfold dblocksA, fp_of in OW, DJ. cbn [map fst snd] in OW, DJ.
  inversion OW as [|x1 l1 OS OW1]; subst. inversion OW1 as [|x2 l2 ON OW2]; subst.
  inversion OW2 as [|x3 l3 O1 OW3]; subst. inversion OW3 as [|x4 l4 O2 OW4]; subst.
  inversion OW4 as [|x5 l5 O3 OW5]; subst. inversion OW5 as [|x6 l6 O4 OW6]; subst.
  inversion OW6 as [|x7 l7 O5 _]; subst.
  destruct OS as (aS & bS & _ & KS & AS1 & AS2). destruct ON as (aN & bN & HN & KN & AN1 & AN2).
  destruct O1 as (a1 & b1 & _ & K1 & A11 & A12). destruct O2 as (a2 & b2 & _ & K2 & A21 & A22).
  destruct O3 as (a3 & b3 & _ & K3 & A31 & A32). destruct O4 as (a4 & b4 & _ & K4 & A41 & A42).
  destruct O5 as (a5 & b5 & _ & K5 & A51 & A52).
  unfold owned_ok in KS, KN, K1, K2, K3, K4, K5. cbn [fst snd] in *.
  (* keep only the bounds each goal needs: lia splits every disjunction in its context *)
  destruct KS as (KS1 & _ & KS3 & _ & _ & _ & _). destruct KN as (KN1 & _ & KN3 & KNI & _ & KNH & _).
  destruct K1 as (_ & _ & K13 & _ & _ & _ & _). destruct K2 as (_ & _ & K23 & _ & _ & _ & _).
  destruct K3 as (_ & _ & K33 & _ & _ & _ & _). destruct K4 as (_ & _ & K43 & _ & _ & _ & _).
  destruct K5 as (_ & _ & K53 & _ & _ & _ & _).
  destruct DJ as (DS1 & DJ1 & DJ2 & DJ3 & DJ4 & DJ5 & _).
  assert (EL : Z.of_nat (length (gz_bytes w)) = zlen w) by (unfold gz_bytes, zlen; rewrite length_map; reflexivity).
  rewrite EL. unfold Z_deflate.dl_io, dlayA_of. cbn [Z_drep.dl_S Z_drep.dl_As Z_drep.dl_Aw Z_drep.dl_Ap Z_drep.dl_Ah
    Z_drep.dl_Ab Z_drep.dl_NI Z_drep.dl_NO].
  unfold ZSTREAM_SIZE in *. unfold SEGTOP_A in SEGLO.
  assert (ZL : 0 <= zlen w) by (unfold zlen; lia).
  split.
  { clear DS1 DJ1 DJ2 DJ3 DJ4 DJ5 KNI KNH. unfold dlay_below.
    cbn [Z_drep.dl_S Z_drep.dl_As Z_drep.dl_Aw Z_drep.dl_Ap Z_drep.dl_Ah Z_drep.dl_Ab]. lia. }
  split; [clear DS1 DJ1 DJ2 DJ3 DJ4 DJ5 KNI KNH; lia|].
  split; [clear DS1 DJ1 DJ2 DJ3 DJ4 DJ5 KNH; unfold haI, ZA_SEGTOP; cbn [di_top]; unfold SEGTOP_A in *; lia|].
  clear KNI. unfold Z_drep.apart.
  split; [clear DS1 DJ2 DJ3 DJ4 DJ5 KNH; lia|].
  split; [clear DS1 DJ1 DJ3 DJ4 DJ5 KNH; lia|].
  split; [clear DS1 DJ1 DJ2 DJ4 DJ5 KNH; lia|].
  split; [clear DS1 DJ1 DJ2 DJ3 DJ5 KNH; lia|].
  split; [clear DS1 DJ1 DJ2 DJ3 DJ4 KNH; lia|].
  split; [clear DJ1 DJ2 DJ3 DJ4 DJ5 KNH; lia|].
  clear DS1 DJ1 DJ2 DJ3 DJ4 DJ5.
  split.
  - apply (sh_apart_off S no (zlen w) lo); lia.
  - clear KNH. destruct w as [|z w']; [left; reflexivity| right].
    destruct (owned_fp_live Σ O aN bN HLV HN) as (k & Hk & Ek).
    exists aN, k. split; [exact Hk|]. split; lia.
Qed.

Lemma gA_io_in : forall (Σ : rts RTA) c s m O sp tp lo S ni no d (inb w : list Z),
  env_A gaddr genvA clA_live clA_frames RTA Σ c s m O sp tp lo ->
  owned_in gaddr O ((S, S + ZSTREAM_SIZE) :: (no, no + zlen w) :: fp_of gaddr (DBL d)) ->
  (inb = [] \/ ni + zlen inb <= no \/ no + zlen w <= ni) ->
  ((owned_in gaddr O [(ni, ni + zlen inb)] /\ disjoint_from ((S, S + ZSTREAM_SIZE) :: fp_of gaddr (DBL d)) ni (zlen inb))
   \/ in_stk RTA Σ (bv_unsigned sp) ni (zlen inb)) ->
  0 < zlen inb ->
  0 < Z_drep.dl_NI (LAY S d ni no) /\ Z_drep.dl_NI (LAY S d ni no) + ZIface.zlength (map (fun v => v mod 256) inb) <= 2^47
  /\ io_low (LAY S d ni no) (ZIface.zlength (map (fun v => v mod 256) inb)) lo (bv_unsigned sp)
  /\ Z_drep.apart (Z_drep.dl_NI (LAY S d ni no)) (ZIface.zlength (map (fun v => v mod 256) inb))
       (Z_drep.dl_NO (LAY S d ni no)) (Z.of_nat (length (gz_bytes w)))
  /\ Z_drep.apart (Z_drep.dl_NI (LAY S d ni no)) (ZIface.zlength (map (fun v => v mod 256) inb))
       (Z_drep.dl_As (LAY S d ni no)) 5968
  /\ Z_drep.apart (Z_drep.dl_NI (LAY S d ni no)) (ZIface.zlength (map (fun v => v mod 256) inb))
       (Z_drep.dl_Aw (LAY S d ni no)) 65536
  /\ Z_drep.apart (Z_drep.dl_NI (LAY S d ni no)) (ZIface.zlength (map (fun v => v mod 256) inb))
       (Z_drep.dl_Ap (LAY S d ni no)) (2 * 32768)
  /\ Z_drep.apart (Z_drep.dl_NI (LAY S d ni no)) (ZIface.zlength (map (fun v => v mod 256) inb))
       (Z_drep.dl_Ah (LAY S d ni no)) (2 * 32768)
  /\ Z_drep.apart (Z_drep.dl_NI (LAY S d ni no)) (ZIface.zlength (map (fun v => v mod 256) inb))
       (Z_drep.dl_Ab (LAY S d ni no)) 65536
  /\ Z_drep.apart (Z_drep.dl_NI (LAY S d ni no)) (ZIface.zlength (map (fun v => v mod 256) inb))
       (Z_drep.dl_S (LAY S d ni no)) 112
  /\ (in_chunk (rt_live RTA Σ) ni (ZIface.zlength (map (fun v => v mod 256) inb))
      \/ in_stk RTA Σ (bv_unsigned sp) ni (ZIface.zlength (map (fun v => v mod 256) inb))).
Proof.
  intros Σ c s m O sp tp lo S ni no d inb w HE OWN SEP PL NE.
  destruct HE as (EV & _ & HLV & _).
  destruct EV as (_ & LOSP & SEGLO & SPU & _ & _ & OWOK & _).
  assert (EI : ZIface.zlength (map (fun v => v mod 256) inb) = zlen inb)
    by (unfold ZIface.zlength, zlen; rewrite length_map; reflexivity).
  assert (EL : Z.of_nat (length (gz_bytes w)) = zlen w) by (unfold gz_bytes, zlen; rewrite length_map; reflexivity).
  rewrite EI, EL.
  assert (SEP' : ni + zlen inb <= no \/ no + zlen w <= ni).
  { destruct SEP as [->|SEP]; [cbn in NE; unfold zlen in NE; cbn in NE; lia| exact SEP]. }
  clear SEP.
  pose proof (owned_in_ok lo O _ OWOK OWN) as OW.
  unfold dblocksA, fp_of in OW. cbn [map fst snd] in OW.
  inversion OW as [|x1 l1 OS OW1]; subst. inversion OW1 as [|x2 l2 ON OW2]; subst.
  inversion OW2 as [|x3 l3 O1 OW3]; subst. inversion OW3 as [|x4 l4 O2 OW4]; subst.
  inversion OW4 as [|x5 l5 O3 OW5]; subst. inversion OW5 as [|x6 l6 O4 OW6]; subst.
  inversion OW6 as [|x7 l7 O5 _]; subst.
  destruct OS as (aS & bS & _ & KS & AS1 & AS2). destruct ON as (aN & bN & _ & KN & AN1 & AN2).
  destruct O1 as (a1 & b1 & _ & K1 & A11 & A12). destruct O2 as (a2 & b2 & _ & K2 & A21 & A22).
  destruct O3 as (a3 & b3 & _ & K3 & A31 & A32). destruct O4 as (a4 & b4 & _ & K4 & A41 & A42).
  destruct O5 as (a5 & b5 & _ & K5 & A51 & A52).
  unfold owned_ok in KS, KN, K1, K2, K3, K4, K5. cbn [fst snd] in *.
  destruct KS as (KS1 & _ & KS3 & _ & _ & _ & _). destruct KN as (KN1 & _ & KN3 & _ & _ & _ & _).
  destruct K1 as (K11 & _ & K13 & _ & _ & _ & _). destruct K2 as (K21 & _ & K23 & _ & _ & _ & _).
  destruct K3 as (K31 & _ & K33 & _ & _ & _ & _). destruct K4 as (K41 & _ & K43 & _ & _ & _ & _).
  destruct K5 as (K51 & _ & K53 & _ & _ & _ & _).
  unfold Z_deflate.dl_io, dlayA_of, io_low. cbn [Z_drep.dl_S Z_drep.dl_As Z_drep.dl_Aw Z_drep.dl_Ap Z_drep.dl_Ah
    Z_drep.dl_Ab Z_drep.dl_NI Z_drep.dl_NO].
  unfold ZSTREAM_SIZE in *. unfold SEGTOP_A in SEGLO. unfold Z_drep.apart.
  assert (ZW : 0 <= zlen w) by (unfold zlen; lia).
  destruct PL as [(OWI & DJ) | STK].
  - (* the input owned, apart from the stream and its blocks *)
    pose proof (owned_in_ok lo O _ OWOK OWI) as OWI'. inversion OWI' as [|y1 m1 OI _]; subst.
    destruct OI as (aI & bI & HI & KI & AI1 & AI2). unfold owned_ok in KI. cbn [fst snd] in *.
    destruct KI as (KI1 & _ & KI3 & _ & _ & _ & _).
    unfold dblocksA, fp_of in DJ. cbn [map fst snd] in DJ.
    destruct DJ as (DS1 & DJ1 & DJ2 & DJ3 & DJ4 & DJ5 & _).
    unfold USTACK_TOP in SPU.
    split; [clear DS1 DJ1 DJ2 DJ3 DJ4 DJ5 SEP'; lia|].
    split; [clear DS1 DJ1 DJ2 DJ3 DJ4 DJ5 SEP'; lia|].
    split; [left; clear DS1 DJ1 DJ2 DJ3 DJ4 DJ5 SEP'; lia|].
    split; [clear DS1 DJ1 DJ2 DJ3 DJ4 DJ5; lia|].
    split; [clear DS1 DJ2 DJ3 DJ4 DJ5 SEP'; lia|].
    split; [clear DS1 DJ1 DJ3 DJ4 DJ5 SEP'; lia|].
    split; [clear DS1 DJ1 DJ2 DJ4 DJ5 SEP'; lia|].
    split; [clear DS1 DJ1 DJ2 DJ3 DJ5 SEP'; lia|].
    split; [clear DS1 DJ1 DJ2 DJ3 DJ4 SEP'; lia|].
    split; [clear DJ1 DJ2 DJ3 DJ4 DJ5 SEP'; lia|].
    left. destruct (owned_fp_live Σ O aI bI HLV HI) as (k & Hk & Ek).
    exists aI, k. split; [exact Hk|]. clear DS1 DJ1 DJ2 DJ3 DJ4 DJ5 SEP'. split; lia.
  - (* the input on the client's stack, at or above sp *)
    pose proof STK as (ST1 & ST2 & _). unfold USTACK_TOP in ST2, SPU.
    split; [clear SEP'; lia|].
    split; [clear SEP'; lia|].
    split; [right; clear SEP'; lia|].
    split; [clear SEP'; lia|].
    do 5 (split; [clear SEP'; lia|]).
    split; [clear SEP'; lia|].
    right. exact STK.
Qed.

End Io.
