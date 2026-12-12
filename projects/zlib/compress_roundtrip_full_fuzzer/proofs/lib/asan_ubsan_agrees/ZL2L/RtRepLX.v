(** * ZL2L.RtRepLX — the M2 files' stream-rep keep laws (RtM2Run's DSR_K / ISR_K) at zlib-98kb's round-trip instance
      (          ,           ;           s2b, "m3 at RtEnvLX").  NEW.
    - ISR_K at M0J/IRep's [isr] / [isown], from W5N's [zr_i_def_frame] and M0J/IBrEnv's [iblks_perm] (the stream's
      W5N block list is isown's, up to order, once the window has its 2 ^ wbits bytes: [isr_facts]).
    - DSR_K at RtM0DRepG's [dsrG] / [dsownG] (the G arms' rep): next, from W5R's [DREPqG_agree]. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Arr Bytes Mem Frame Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gz.GzDefs asan_ubsan_agrees.Gz.GzRel asan_ubsan_agrees.Gz.GzContracts.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.Tr OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.TrLeave
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IStepE OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IRep
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IBrEnv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.ZL2W.RtImage asan_ubsan_agrees.ZL2W.RtEnvLX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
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
Lemma isr_k_lx : forall (i : GR.istate RMS.gptr) (m m' : mem) (S : Z),
  isr i m S -> keeps psegs ((S + 48, S + 112) :: fp_of RMS.gaddr (isown i)) m m' -> isr i m' S.
Proof.
  intros i m m' S HI HK. pose proof (isr_facts i m S HI) as (_ & WLEN).
  destruct HI as (x & s_z & ZR & HR & HW). exists x, s_z. split; [| exact (conj HR HW)].
  apply (ZIR.zr_i_def_frame m m' S (iblks i) x ZR). intros a Ha Hin.
  assert (NO : ~ outside ((S + 48, S + 112) :: fp_of RMS.gaddr (isown i)) a).
  { intros Ho. destruct Hin as [Hs|(b & Hb & Hab)].
    - exact (outside_in_not _ _ _ a Ho (or_introl eq_refl) Hs).
    - apply (Permutation_in _ (Permutation_sym (iblks_perm i WLEN))) in Hb.
      apply in_map_iff in Hb. destruct Hb as ([p k] & <- & Hpk).
      apply (outside_in_not _ (RMS.gaddr p) (RMS.gaddr p + k) a Ho).
      + right. unfold fp_of. apply in_map_iff. exists (p, k). split; [reflexivity| exact Hpk].
      + unfold rblk, blk_addr, blk_size, RMS.gaddr in *. cbn [fst snd] in *. lia. }
  destruct (HK (wa a)) as [E W]; [rewrite wa_unsigned by lia; exact NO|].
  split; [exact E| exact W].
Qed.

(** ** DSR_K at RtM0DRepG's [dsrG] / [dsownG] (the G arms' rep, GSwitchG's dsrR / dsownR) *)
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_dview.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drepG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.
Module ZDV := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_dview.
Module ZDX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.
Module ZDG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drepG.
Module RDX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRep.
Module RGX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.
Module RDfX := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.Spec.PngModel.Deflate.

(** a kept interval agrees, byte for byte, inside the address space *)
Lemma agree_of_keeps : forall V (m m' : mem) lo hi, keeps psegs V m m' -> 0 <= lo -> hi <= 2 ^ 64 ->
  In (lo, hi) V -> ZDV.agree_on lo hi m m'.
Proof.
  intros V m m' lo hi HK H0 H1 Hin a Ha. destruct (HK (wa a)) as [E W].
  - rewrite wa_unsigned by lia. intros Ho. exact (outside_in_not V lo hi a Ho Hin Ha).
  - split; [exact E| exact W].
Qed.

Section DsrK.
Context {CE__ : Ceiling}.

(** RtM2Run's DSR_K at the instance's deflate rep *)
Lemma dsr_k_lx : forall (ds : option (RDX.dblk5 RMS.gptr) * RDfX.DSt) (m m' : mem) (S : Z),
  RGX.dsrG RMS.gptr RMS.gaddr ds m S ->
  keeps psegs ((S + 48, S + 112) :: fp_of RMS.gaddr (RGX.dsownG RMS.gptr ds)) m m' ->
  RGX.dsrG RMS.gptr RMS.gaddr ds m' S.
Proof.
  intros [ob t] m m' S (b & L & sa & Eb & BA & ES & DR & CE & DSZ & DW) HK.
  cbn [fst snd] in Eb, CE, DSZ, DW. subst ob.
  destruct b as [[[[b0 b1] b2] b3] b4].
  unfold RDX.dblk_at in BA. cbv beta iota zeta in BA. destruct BA as (BA0 & BA1 & BA2 & BA3 & BA4).
  destruct DSZ as (DW1 & DH1 & DL1).
  pose proof DR as (DZ & DST). unfold ZDG.DSTG in DST.
  pose proof (ZDG.stg_lay _ _ _ _ DST) as LAY.
  destruct LAY as [LS LW LP LH LB LSS].
  unfold ZDX.blk_ok in LS, LW, LP, LH, LB.
  unfold RGX.dsownG in HK. cbn [fst snd fp_of map] in HK.
  unfold RMS.gaddr in *. cbn [fst snd] in *.
  assert (AS : ZDV.agree_on (ZDX.dl_S L + 48) (ZDX.dl_S L + 112) m m').
  { apply (agree_of_keeps _ m m' _ _ HK); [lia| lia| left; f_equal; lia]. }
  assert (AB : ZDG.ag_blocksG m m' L sa).
  { unfold ZDG.ag_blocksG. split; [|split; [|split; [|split]]].
    - apply (agree_of_keeps _ m m' _ _ HK); [lia| lia|]. right; left. f_equal; lia.
    - apply (agree_of_keeps _ m m' _ _ HK); [lia| lia|]. right; right; left. f_equal; lia.
    - apply (agree_of_keeps _ m m' _ _ HK); [lia| lia|]. right; right; right; left. f_equal; lia.
    - apply (agree_of_keeps _ m m' _ _ HK); [lia| lia|]. right; right; right; right; left. f_equal; lia.
    - apply (agree_of_keeps _ m m' _ _ HK); [lia| lia|]. right; right; right; right; right; left. f_equal; lia. }
  exists (b0, b1, b2, b3, b4), L, sa. cbn [fst snd].
  split; [reflexivity|]. split; [unfold RDX.dblk_at; cbv beta iota zeta; unfold RMS.gaddr; cbn [fst snd]; lia|].
  split; [exact ES|]. split; [exact (ZDG.DREPqG_agree m m' L sa _ DR AB AS)|].
  split; [exact CE|]. split; [exact (conj DW1 (conj DH1 DL1))| exact DW].
Qed.

End DsrK.
