(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2L.RtRepLXU — the UBSan twin of              (       ,           ): RtM3UInstStkM's ISR_K at the UBSan
      round-trip image (RtImageU.rtu_psegs), at        's M0J/IRepU [isr] / [isown] (gfrz-r6c).  NEW.
    - ISR_K: plain RtRepLX.isr_k_lx's proof word for word, from W5W/U Z_irep's [zr_i_def_frame] and M0J/IBrEnvU's
      [isr_facts] / [iblks_perm] (both proved there).
    - DSR_K: waits for the U deflate rep the U DINIT / DEFLATE arms will state (plain: RtM0DRepG.dsrG, by W5R's
      DREPqG_agree); not here yet. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5W.U.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.M0J.Tr Core.M0J.TrLeave
  Core.M0J.IStepE UbsanHalts.M0J.IRepU UbsanHalts.M0J.IBrEnvU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2W.RtImageU
  Ubsan.ZL2W.RtEnvLXU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.ZL2.RtMSpec.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation psegs := RtImageU.rtu_psegs.

Lemma outside_in_notU : forall (V : list (Z * Z)) l h a, outside V a -> In (l, h) V -> ~ (l <= a < h).
Proof.
  induction V as [|[l' h'] V IH]; intros l h a Ho Hin; [contradiction|].
  cbn [outside] in Ho. destruct Ho as [H1 H2]. destruct Hin as [E|Hin]; [injection E as -> ->; exact H1|].
  exact (IH l h a H2 Hin).
Qed.

(** RtM3UInstStkM's ISR_K at the instance (addr = RtMSpec.gaddr = RtEnvLXU.raddr = snd) *)
Lemma isr_k_lxU : forall (i : IRealS.istate NoAsan.ZL2.RtMSpec.gptr) (m m' : mem) (S : Z),
  isr i m S -> keeps psegs ((S + 48, S + 112) :: fp_of NoAsan.ZL2.RtMSpec.gaddr (isown i)) m m' -> isr i m' S.
Proof.
  intros i m m' S HI HK. pose proof (isr_facts i m S HI) as (_ & WLEN).
  destruct HI as (x & s_z & ZR & HR & HW). exists x, s_z. split; [| exact (conj HR HW)].
  apply (ubsan_halts.W5W.U.Z_irep.zr_i_def_frame m m' S (iblks i) x ZR). intros a Ha Hin.
  assert (NO : ~ outside ((S + 48, S + 112) :: fp_of NoAsan.ZL2.RtMSpec.gaddr (isown i)) a).
  { intros Ho. destruct Hin as [Hs|(b & Hb & Hab)].
    - exact (outside_in_notU _ _ _ a Ho (or_introl eq_refl) Hs).
    - apply (Permutation_in _ (Permutation_sym (iblks_perm i WLEN))) in Hb.
      apply in_map_iff in Hb. destruct Hb as ([p k] & <- & Hpk).
      apply (outside_in_notU _ (NoAsan.ZL2.RtMSpec.gaddr p) (NoAsan.ZL2.RtMSpec.gaddr p + k) a Ho).
      + right. unfold fp_of. apply in_map_iff. exists (p, k). split; [reflexivity| exact Hpk].
      + unfold rblk, blk_addr, blk_size, NoAsan.ZL2.RtMSpec.gaddr in *. cbn [fst snd] in *. lia. }
  destruct (HK (wa a)) as [E W]; [rewrite wa_unsigned by lia; exact NO|].
  split; [exact E| exact W].
Qed.
