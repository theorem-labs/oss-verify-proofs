(** * ZL2W.RtPlainAngI (unit-d,           ; A4 r5b). NEW.
    The angelic invariant at the plain start: [HPa [] sP0 (moP inp t)] for every input and every tid lps assigns
    (RtPlainTop.sP0 = Prog.ps_init (Prog.reservedZ psegs); RtPlainP1.moP), the appended premise of A4 r5b's
    rt_pairA_tracesN_stmt. The heap half is RtHeapInst2.hH2_init at RtPlainP1.heap_entry2_P; PLA holds because lps's
    initial model has no maps and its break floor is the chosen break BRKP <= reserved top + brk_aslr_max <= 2^33. *)

From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Specs Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Nodes Decode Ceiling NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec Require Import Prelim Malloc Unforced.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Spec Require Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require Import RtHeapInst2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtImage.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainP1.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngV.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngR.
Import ListNotations.
Local Open Scope Z_scope.

(* kitfix4 alias stage: Module RI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtImage expanded *)
(* kitfix4 alias stage: Module P1 := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainP1 expanded *)
(* kitfix4 alias stage: Module AV := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngV expanded *)
(* kitfix4 alias stage: Module AR := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngR expanded *)

Local Notation psegs := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtImage.rt_psegs.

Section I.
Context {CE__ : Ceiling}.

Lemma PLA_moP : forall inp t, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngV.PLA (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainP1.moP inp t).
Proof.
  intros inp t. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngV.PLA, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainP1.moP. rewrite m_vmmaps_with_tid, m_vmmaps_init_model.
  cbn [vm_maps vm_start_brk vm_init_sp vm_mmap_base].
  split; [intros a sz []|]. split.
  - destruct OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainP1.BRKP_facts as (_ & H2 & _ & H4). destruct OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainP1.entry_common as (_ & _ & E3).
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainP1.brkP. rewrite OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainP1.bv_unsigned_Z_to_bv64 by exact H4. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainP1.RT_TOP in H2. lia.
  - (*          (R6'): PLA's third conjunct is mmap_base_min <= vm_mmap_base; the plain partner's mmap base is
       alloc_ceiling (RtPlainP1.mbP), at or above mmap_base_min (RtPlainP1.mbP_min) *)
    cbn [vm_mmap_base]. exact OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainP1.mbP_min.
Qed.

(** A4 r5b's appended start premise, at every tid lps assigns (Lib/Decode.nstep_dec_set_tid: 0 < t < 2^22).
              the two input premises RtPlainP1.heap_entry2_P takes on lps 7706 (G5 / A4), after the tid premise *)
Theorem HPa_start : forall inp t, 0 < bv_unsigned t < PID_MAX_ENVELOPE ->
  in_channel_reader inp = true -> valid_image inp ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainAngR.HPa [] (Prog.ps_init (Prog.reservedZ psegs)) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainP1.moP inp t).
Proof.
  intros inp t Ht Hcr Hvi. split; [| exact (PLA_moP inp t)].
  exact (hH2_init psegs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainP1.moP inp t) (fun _ _ => True) (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W.RtPlainP1.heap_entry2_P inp t Ht Hcr Hvi) I).
Qed.

End I.
