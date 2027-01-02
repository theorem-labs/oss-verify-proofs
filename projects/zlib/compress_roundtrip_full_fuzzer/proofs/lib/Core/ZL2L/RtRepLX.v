(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2L.RtRepLX — the M2 files' stream-rep keep laws (RtM2Run's DSR_K / ISR_K) at zlib-98kb's round-trip instance
      (          ,           ;           s2b, "m3 at RtEnvLX").  NEW.
    - ISR_K at M0J/IRep's [isr] / [isown], from W5N's [zr_i_def_frame] and M0J/IBrEnv's [iblks_perm] (the stream's
      W5N block list is isown's, up to order, once the window has its 2 ^ wbits bytes: [isr_facts]).
    - DSR_K at RtM0DRepG's [dsrG] / [dsownG] (the G arms' rep): next, from W5R's [DREPqG_agree]. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes ubsan_halts.Lib.Mem ubsan_halts.Lib.Frame ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Gz.GzDefs Core.Gz.GzRel
  Core.Gz.GzContracts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr Core.M0J.TrLeave
  Core.M0J.IStepE Core.M0J.IRep Core.M0J.IBrEnv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImage
  Core.ZL2W.RtEnvLX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_infl_defs_tac.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5N.P.Z_infl_defs_tac.slia_W5N_P_Z_infl_defs. (* slia
  pin (        applier): winner W5N/P/Z_infl_defs.v *)
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImage.rt_psegs.

Lemma outside_in_not : forall (V : list (Z * Z)) l h a, outside V a -> In (l, h) V -> ~ (l <= a < h).
Proof.
  induction V as [|[l' h'] V IH]; intros l h a Ho Hin; [contradiction|].
  cbn [outside] in Ho. destruct Ho as [H1 H2]. destruct Hin as [E|Hin]; [injection E as -> ->; exact H1|].
  exact (IH l h a H2 Hin).
Qed.

(** RtM2Run's ISR_K at the instance (addr = RtMSpec.gaddr = RtEnvLX.raddr = snd) *)
Lemma isr_k_lx : forall (i : IRealS.istate Core.ZL2.RtMSpec.gptr) (m m' : mem) (S : Z),
  isr i m S -> keeps psegs ((S + 48, S + 112) :: fp_of Core.ZL2.RtMSpec.gaddr (isown i)) m m' -> isr i m' S.
Proof.
  intros i m m' S HI HK. pose proof (isr_facts i m S HI) as (_ & WLEN).
  destruct HI as (x & s_z & ZR & HR & HW). exists x, s_z. split; [| exact (conj HR HW)].
  apply (ubsan_halts.W5N.P.Z_irep.zr_i_def_frame m m' S (iblks i) x ZR). intros a Ha Hin.
  assert (NO : ~ outside ((S + 48, S + 112) :: fp_of Core.ZL2.RtMSpec.gaddr (isown i)) a).
  { intros Ho. destruct Hin as [Hs|(b & Hb & Hab)].
    - exact (outside_in_not _ _ _ a Ho (or_introl eq_refl) Hs).
    - apply (Permutation_in _ (Permutation_sym (iblks_perm i WLEN))) in Hb.
      apply in_map_iff in Hb. destruct Hb as ([p k] & <- & Hpk).
      apply (outside_in_not _ (Core.ZL2.RtMSpec.gaddr p) (Core.ZL2.RtMSpec.gaddr p + k) a Ho).
      + right. unfold fp_of. apply in_map_iff. exists (p, k). split; [reflexivity| exact Hpk].
      + unfold rblk, blk_addr, blk_size, Core.ZL2.RtMSpec.gaddr in *. cbn [fst snd] in *. lia. }
  destruct (HK (wa a)) as [E W]; [rewrite wa_unsigned by lia; exact NO|].
  split; [exact E| exact W].
Qed.

(** ** DSR_K at RtM0DRepG's [dsrG] / [dsownG] (the G arms' rep, GSwitchG's dsrR / dsownR) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5R.P.Z_drep
  ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtM0DRep Core.ZL2W.RtM0DRepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Deflate.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.W5R.P.Z_dkitG.slia_W5R_P_Z_dkitG. (* slia pin (
  applier): winner W5R/P/Z_dkitG.v *)

(** a kept interval agrees, byte for byte, inside the address space *)
Lemma agree_of_keeps : forall V (m m' : mem) lo hi, keeps psegs V m m' -> 0 <= lo -> hi <= 2 ^ 64 ->
  In (lo, hi) V -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Z_dview.agree_on lo hi m
    m'.
Proof.
  intros V m m' lo hi HK H0 H1 Hin a Ha. destruct (HK (wa a)) as [E W].
  - rewrite wa_unsigned by lia. intros Ho. exact (outside_in_not V lo hi a Ho Hin Ha).
  - split; [exact E| exact W].
Qed.

Section DsrK.
Context {CE__ : Ceiling}.

(** RtM2Run's DSR_K at the instance's deflate rep *)
Lemma dsr_k_lx : forall (ds : option (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtM0DRep.dblk5
  Core.ZL2.RtMSpec.gptr) * OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.Spec.PngModel.Deflate.DSt) (m
  m' : mem) (S : Z),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtM0DRepG.dsrG Core.ZL2.RtMSpec.gptr
    Core.ZL2.RtMSpec.gaddr ds m S ->
  keeps psegs ((S + 48, S + 112) :: fp_of Core.ZL2.RtMSpec.gaddr
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtM0DRepG.dsownG Core.ZL2.RtMSpec.gptr ds)) m m'
    ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtM0DRepG.dsrG Core.ZL2.RtMSpec.gptr
    Core.ZL2.RtMSpec.gaddr ds m' S.
Proof.
  intros [ob t] m m' S (b & L & sa & Eb & BA & ES & DR & CE & DSZ & DW) HK.
  cbn [fst snd] in Eb, CE, DSZ, DW. subst ob.
  destruct b as [[[[b0 b1] b2] b3] b4].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtM0DRep.dblk_at in BA. cbv beta iota zeta
    in BA. destruct BA as (BA0 & BA1 & BA2 & BA3 & BA4).
  destruct DSZ as (DW1 & DH1 & DL1).
  pose proof DR as (DZ & DST). unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drepG.DSTG in DST.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drepG.stg_lay _ _ _ _ DST) as
    LAY.
  destruct LAY as [LS LW LP LH LB LSS].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.blk_ok in LS, LW, LP, LH, LB.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtM0DRepG.dsownG in HK. cbn [fst snd fp_of
    map] in HK.
  unfold Core.ZL2.RtMSpec.gaddr in *. cbn [fst snd] in *.
  assert (AS : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Z_dview.agree_on
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.dl_S L + 48)
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.dl_S L + 112) m m').
  { apply (agree_of_keeps _ m m' _ _ HK); [lia| lia| left; f_equal; lia]. }
  assert (AB : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drepG.ag_blocksG m m' L sa).
  { unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drepG.ag_blocksG. split;
    [|split; [|split; [|split]]].
    - apply (agree_of_keeps _ m m' _ _ HK); [lia| lia|]. right; left. f_equal; lia.
    - apply (agree_of_keeps _ m m' _ _ HK); [lia| lia|]. right; right; left. f_equal; lia.
    - apply (agree_of_keeps _ m m' _ _ HK); [lia| lia|]. right; right; right; left. f_equal; lia.
    - apply (agree_of_keeps _ m m' _ _ HK); [lia| lia|]. right; right; right; right; left. f_equal; lia.
    - apply (agree_of_keeps _ m m' _ _ HK); [lia| lia|]. right; right; right; right; right; left. f_equal; lia. }
  exists (b0, b1, b2, b3, b4), L, sa. cbn [fst snd].
  split; [reflexivity|]. split; [unfold
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2W.RtM0DRep.dblk_at; cbv beta iota zeta; unfold
    Core.ZL2.RtMSpec.gaddr; cbn [fst snd]; lia|].
  split; [exact ES|]. split; [exact
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drepG.DREPqG_agree m m' L sa _ DR AB
    AS)|].
  split; [exact CE|]. split; [exact (conj DW1 (conj DH1 DL1))| exact DW].
Qed.

End DsrK.
