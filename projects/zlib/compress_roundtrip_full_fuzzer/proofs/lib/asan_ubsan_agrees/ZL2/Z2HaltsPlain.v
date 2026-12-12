(** * ZL2.Z2HaltsPlain — SKELETON of zlib-98kb's plain halts row (zlib_compress_roundtrip_full_fuzzer_halts_plain:
      halts_allowed over HaltsAllowed.AnyExit (every exit status: the row claims halting only), budget premise,
      forced-only memory) (pc-inflate,           ;           s2). NEW. r2 (      ): comments only.
      r3 (          ;           s2, unit-d's wiring price): RT_MODEL at inputs below 2^32 bytes and every file system
      whose file is bytes (FS_BYTES), at cu := RtCuSpec.cu_spec, and PROVED here ([rt_model]) from ZL2/Z2Glue64's
      rt_glue64_zo2 and ZL2/RtTrunc. So z2_halts_plain takes only IE_OK ie and H_MACH.

    The row's shell, HaltsAllowed.halts_allowed_T_scfg_budgets, follows from FO/FOCore.halts_core, as for every other
    halts row (GzInst/GzHalts). The core is where the binary is: [H_MACH] names it as one premise, the step from the
    harness model's round trip ([RT_MODEL]) to the plain image halting with an allowed status at every valid entry
    and input. That step is the round-trip wiring (unit-d,           s2): the image's run follows rtl_entry's calls,
    with the cli.c driver walk, the zlib callee walks equal to Z2Inst.zo2's calls, the forced-only lps nodes for the
    harness's syscalls and the harness's stack budget.
    - The input bound 2^32 is enough: the driver refuses inputs of 2^28 bytes or more, which the driver walk proves.
    - FS_BYTES, not FS_LEN: in file mode the harness reads the file the input names, of any length lps admits, but
      never past byte 2^63 - 1 (RtTrunc.rtl_entry_trunc); an lps file is a list of 8-bit words, so FS_BYTES holds of
      every file the wiring meets. No file-size waiver is needed.
    The image, the allowed statuses and the budget are parameters here, because zlib-98kb's TaskSpecification
    module is not in our tree; the row's Checker fixes them. *)

Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_P_Z_dkit.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop plain_halts.ZL2.RtGlueIface asan_ubsan_agrees.ZL2.Z2Inst asan_ubsan_agrees.ZL2.Z2IH17 plain_halts.ZL2.RtTrunc.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Z2Glue64.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.SliaPin.S_P_Z_dkit.slia_P_Z_dkit. (* slia pin (        applier): winner P/Z_dkit.v *)
Local Open Scope Z_scope.

Section Row.
Context {ptr : Type}.
Variable ie : istate ptr -> Z.
(** zlib-98kb's plain image, the row's allowed statuses (AnyExit.codes) and its budget. *)
Variable img : Image.
Variable S : list word.
Variable lim : Z.

(** The harness model's round trip at zo2, at EVERY state block (p, junk) and window grant: rtl_entry makes one
    inflateInit2 per run, and the block and grant malloc returns there depend on the input, so the wiring
    instantiates zo2 per run with the run's own returns. *)
Definition RT_MODEL : Prop :=
  forall (p : ptr) junk grant fs, FS_BYTES fs -> forall inp, bytes inp -> rlen inp < 2 ^ 32 ->
    exists fuel tr, rtl_entry (zo2 p junk grant ie OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtCuSpec.cu_spec) fs fuel inp
                    = ROk tr.

Theorem rt_model : IE_OK ie -> RT_MODEL.
Proof.
  intros HE p junk grant.
  apply (rt_of_fs_len _ (fun n => n < 2 ^ 32)).
  exact (Z2Glue64.rt_glue64_zo2 ptr p junk grant ie HE).
Qed.

(** H_MACH (open: the round-trip wiring, unit-d). *)
Definition H_MACH : Prop := RT_MODEL -> halts_core forced_only_cfg lim S img.

Theorem z2_halts_plain : IE_OK ie -> H_MACH -> halts_allowed_T_scfg_budgets forced_only_cfg lim S img.
Proof.
  intros HE HM. apply halts_allowed_T_scfg_budgets_of_core. apply HM. exact (rt_model HE).
Qed.

End Row.
