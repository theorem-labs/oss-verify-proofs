(** * ZL2W.GzCallCfA —                   (          catch 11        (b)).  NEW.
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
    The caller-frame fact GzCallJ r4's call_contractJ2c asks at the harness's streaming inflate call (            ,
    ra        ; pc-inflate's e2 rgR premise at that head, SITE_TRACES l.103 [       ;        ], ras = []):
    [fp_stop sp s0].
    Read in the RT ASan image (seg_001, objdump): the function at         sets [s0 := a0] at         and does not
    write s0 again before         (inflate's argument is s0 + 120); both of its callers pass [a0 := s0], and so does
    the function at         ([s0 := a0] at        , called with [a0 := s6]); LLVMFuzzerTestOneInput (       ) has
    [s6 := s7 + 512] (       ) with [s7] its ASan stack frame: __asan_stack_malloc_5 (1408 bytes,        ) when
    detect_stack_use_after_return is on, else the real stack.  So at the call, s0 = (the harness frame) + 512.
    - FAKE arm (the frame is the class-5 slot the config names): the slot's whole frame lies below lo
      (envAX: rcX_ff c + rta_ff_size <= lo) and lo <= sp, so s0 <= sp: [cf_slot_envAX].
    - REAL arm (__asan_stack_malloc_5 answered 0): s0 is a data pointer into the harness's real stack frame, ABOVE the
      call's sp, 8-aligned and below 2^63, so fp_stop is FALSE there; ASan's unwinder then reads a frame record
      through a data pointer, and the trace is the frame's bytes, not l.103's.  The real arm needs its own unwinder
      story, or the harness walk shows the fake arm is the one taken at this call. *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2W Require Import RtImageA RtKitA RtM2ShA RtM2FsA RtEnvA0 RtEnvA5 RtEnvAX.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_unwind_chain.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.
(* kitfix4 alias stage: Module UW := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_unwind_chain expanded *)
(* kitfix4 alias stage: Module RTI := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface expanded *)
Import ListNotations.
Local Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** the arithmetic: a frame pointer at or below the frame stops the unwinder *)
Lemma fp_stop_le : forall f fp, fp <= f -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_unwind_chain.fp_stop f fp.
Proof. intros f fp H. left. exact H. Qed.

Section Cf.
Context {St ptr : Type}.
Variable addr : ptr -> Z.
Variable rts : Type.
Variable ART : rts -> mem -> Prop.
Variable rt_live : rts -> list (Z * Z).
Variable rt_frames : rts -> list (Z * nat).
Variable rt_sp0 : rts -> Z.
Variable rt_ceil : rts -> Z.
Variable rt_slot5 : rts -> Z -> Prop.
Variable rt_cstatic : Z -> Prop.
Variable rt_flag5 : rts -> Z -> Z.
Variable rt_allowB : rts -> Prop.

(** the FAKE arm: s0 is the config's class-5 slot + 512, so it is at or below the call's sp *)
Lemma cf_slot_envAX : forall (c : rcX) (s : St) (m : mem) (O : list (ptr * Z)) (sp tp s0 : word) (lo : Z),
  envAX addr rts ART rt_live rt_frames rt_sp0 rt_ceil rt_slot5 rt_cstatic rt_flag5 rt_allowB c s m O sp tp lo ->
  bv_unsigned s0 = rcX_ff c + 512 ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_unwind_chain.fp_stop (bv_unsigned sp) (bv_unsigned s0).
Proof.
  intros c s m O sp tp lo s0
    (Σ & _ & _ & _ & LOSP & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & FFL & _) E.
  apply fp_stop_le. unfold rta_ff_size in FFL. lia.
Qed.
End Cf.

(** ** r2 (g-residue        s1): the cf the inflate K spec cites, e2's chain premise WORD FOR WORD, so it pins the
    return address too (SITE_TRACES' only         :: _ :: _ trace is l.103 [       ;        ], ras = []) *)
Definition cf_e2 (ra sp s0 : word) (m : mem) : Prop :=
  exists ras : list Z, In (0x85234 :: bv_unsigned ra :: ras) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.SITE_TRACES
                       /\ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_unwind_chain.uw_chain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.USTACK_TOP m (bv_unsigned sp) (bv_unsigned s0) ras.

(** at the harness's call (ra =        ), fp_stop is all it takes *)
Lemma cf_e2_of_fp_stop : forall (ra sp s0 : word) (m : mem),
  bv_unsigned ra = 0x8794c -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.R_unwind_chain.fp_stop (bv_unsigned sp) (bv_unsigned s0) -> cf_e2 ra sp s0 m.
Proof.
  intros ra sp s0 m Era Hfp. exists []. split.
  - rewrite Era. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5A.A.RT_iface.SITE_TRACES. apply in_or_app. right.
    repeat (first [left; reflexivity | right]).
  - exact Hfp.
Qed.

(** the FAKE arm at        , as one fact: the config's slot + 512 in s0 and the jal's return address *)
Lemma cf_e2_slot_envAX : forall {St ptr : Type} (addr : ptr -> Z) (rts : Type) (ART : rts -> mem -> Prop)
    (rt_live : rts -> list (Z * Z)) (rt_frames : rts -> list (Z * nat)) (rt_sp0 rt_ceil : rts -> Z)
    (rt_slot5 : rts -> Z -> Prop) (rt_cstatic : Z -> Prop) (rt_flag5 : rts -> Z -> Z) (rt_allowB : rts -> Prop)
    (c : rcX) (s : St) (m : mem) (O : list (ptr * Z)) (ra sp tp s0 : word) (lo : Z),
  envAX addr rts ART rt_live rt_frames rt_sp0 rt_ceil rt_slot5 rt_cstatic rt_flag5 rt_allowB c s m O sp tp lo ->
  bv_unsigned s0 = rcX_ff c + 512 -> bv_unsigned ra = 0x8794c -> cf_e2 ra sp s0 m.
Proof.
  intros St ptr addr rts ART rt_live rt_frames rt_sp0 rt_ceil rt_slot5 rt_cstatic rt_flag5 rt_allowB c s m O ra sp tp
    s0 lo HE Hs0 Era.
  apply cf_e2_of_fp_stop; [exact Era|].
  exact (cf_slot_envAX addr rts ART rt_live rt_frames rt_sp0 rt_ceil rt_slot5 rt_cstatic rt_flag5 rt_allowB c s m O sp tp
           s0 lo HE Hs0).
Qed.
