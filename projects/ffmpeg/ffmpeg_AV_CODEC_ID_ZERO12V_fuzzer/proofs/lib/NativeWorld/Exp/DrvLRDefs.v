From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvUDefs.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
(* DrvLRDefs: computation only.  The return-leaf layer over DrvPDefs.driveP_ok (soundness in DrvLRSound, the leaf in
   DrvLRLeaf).  driveP_ok itself is unchanged; one structural check on the certificate is added, certLR_ok:
   - every goto's renaming binds no saved atom (SAV: atom 0 = sp and the atoms of the callee-saved registers s0..s11 in
     LeafDefs.l_regs0) except to itself (SOff n 0);
   - every join target's k is at least KLR = 28 (fresh atoms are >= k, so they never touch a saved atom).
   With these, the env at every node agrees with the entry's on SAV, and the leaf's register check (leaf3) speaks about
   the entry's registers. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP0e YP09.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YN3v.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LoopCov.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvUDefs.
Import ListNotations.
Open Scope Z_scope.

Definition SAV : list nat := [0; 3; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%nat.
Definition KLR : nat := 28.
Definition is_sav (n : nat) : bool := existsb (Nat.eqb n) SAV.
Definition ren_sav (s : ren) : bool :=
  forallb (fun p => negb (is_sav (fst p)) || match snd p with SOff m z => Nat.eqb m (fst p) && Z.eqb z 0 | _ => false end) s.

Fixpoint certLR_ok (c : certU) : bool :=
match c with
| CULeaf => true
| CUBranch t f | CUSplit0 t f => certLR_ok t && certLR_ok f
| CUPm s | CUReallocNull s | CUFree s | CUFreeNull s | CUMemset s | CUMemcpy s | CUMemcpy0 s => certLR_ok s
| CUJoin _ kJ _ s r => Nat.leb KLR kJ && certLR_ok s && certLR_ok r
| CULoop _ _ b => certLR_ok b
| CUGoto _ s => ren_sav s
| CUScan _ cs => forallb certLR_ok cs
end.

(* diagnostics: the offending goto bindings and join ks *)
Fixpoint certLR_bad (c : certU) : list (nat * sv) :=
match c with
| CULeaf => []
| CUBranch t f | CUSplit0 t f => certLR_bad t ++ certLR_bad f
| CUPm s | CUReallocNull s | CUFree s | CUFreeNull s | CUMemset s | CUMemcpy s | CUMemcpy0 s => certLR_bad s
| CUJoin _ kJ _ s r => (if Nat.leb KLR kJ then [] else [(kJ, SLit (-1))]) ++ certLR_bad s ++ certLR_bad r
| CULoop _ _ b => certLR_bad b
| CUGoto _ s => List.filter (fun p => negb (ren_sav [p])) s
| CUScan _ cs => flat_map certLR_bad cs
end.

End NativeWorldImage.
