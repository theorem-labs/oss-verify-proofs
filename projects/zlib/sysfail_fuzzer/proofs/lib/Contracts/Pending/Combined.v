(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Write Resource Factor Channel Cells32 Window.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Frame Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdStmt2A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Backend.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Intervals.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Pending Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Pending Require Outputs.
Import ListNotations.
Open Scope Z_scope.

Section Pending.
#[local] Abbreviation allocation := (AsanCtrl.aptr * Z * Z)%type.

Record site := pack {
  range : footprint;
  owners : N -> option allocation; handles : Z -> option Z;
  regs : registers; low : Z; ptr : Z; pend : Z; bits : Z; stream : zstrm; state : deflate_state;
  old_pending : word; old_bits : word
}.

Definition pre s :=
  let r := regs s in let p := pend s in let b := bits s in
  ZdRepA.srep_defA (mem r) (owners s) (handles s) (ptr s) (stream s) (state s) /\
  ZdStmtA.zd_preA (mem r) (low s) (x2 r) (x1 r) (fc r) PENDING_STACK_A /\
  ZdStmtA.stk_apartA (owners s) (ptr s) (state s) (low s) (x2 r) /\
  ZdStmtA.zd_fpA (range s) (mem r) (owners s) (ptr s) (state s) (x2 r) PENDING_STACK_A /\
  rw_cells psegsAUS (mem r) p [C4 (old_pending s)] /\ rw_cells psegsAUS (mem r) b [C4 (old_bits s)] /\
  p mod 4 = 0 /\ b mod 4 = 0 /\
  AddrAUS.img_hi <= p /\ AddrAUS.img_hi <= b /\
  (p + 4 <= low s \/ bv_unsigned (x2 r) <= p) /\ (b + 4 <= low s \/ bv_unsigned (x2 r) <= b) /\
  (p + 4 <= b \/ b + 4 <= p) /\
  (forall a, (p <= a < p + 4 \/ b <= a < b + 4) ->
    ~ LibRepA.fp_strmA (ptr s) a /\ ~ LibRepA.fp_blksA (owners s) (LibRepA.def_blksA (state s)) a) /\
  ZdStmtA.slice_okA (range s) (mem r) p 4 /\ ZdStmtA.slice_okA (range s) (mem r) b 4.

Definition outputs s := Outputs.regions (pend s) (bits s).
Definition writes s := outputs s ++ [(low s, bv_unsigned (x2 (regs s)))].
Definition cells s := Outputs.cells psegsAUS (pend s) (bits s) (old_pending s) (old_bits s).

Definition post s (out : result) ms :=
  let r := regs s in let '(v, pending, count) := out in
  ZdStmtA.zd_retA (fr r) (x1 r) (x2 r) (x3 r) (x4 r) (x8 r) (x9 r)
    (x18 r) (x19 r) (x20 r) (x21 r) (x22 r) (x23 r) (x24 r) (x25 r) (x26 r) (x27 r)
    (low s) (outputs s) PENDING_STACK_A (mem r) v
    (fun m => ZdRepA.srep_defA m (owners s) (handles s) (ptr s) (stream s) (state s)
      /\ 0 <= pending < 2^32 /\ -2^31 <= count < 2^31 /\ cells s v pending count m) ms.

Definition backend : Backend.backend_for deflate_state site.
Proof.
  refine {| Backend.rom := seg_rom psegsAUS; Backend.registers_at := regs;
    Backend.stream_at := ptr; Backend.state_at := state; Backend.run := (fun s => evtF psegsAUS (range s)) |}.
  intros s pc P Q. apply evtF_mono.
Defined.

Definition abi : Operation.layout deflate_state result.
Proof.
  refine (Backend.bind backend (fun s => s) (Backend.state_at backend)
    (fun s => Backend.start2 backend A_DEFLATEPENDING s (pend s) (bits s)) (fun s => Intervals.covered (writes s)) pre post _).
  intros s [[v n] b] ms Post. unfold post, ZdStmtA.zd_retA in Post. cbn beta iota zeta in Post.
  Operation.expose_memory Post ms. apply Intervals.preserve. assumption.
Defined.

Definition image : layout.
Proof.
  refine (Write.bind deflate_state result abi
    (fun i => Cells32.pair
      (Cells32.at32 psegsAUS (pend i) (old_pending i))
      (Cells32.at32 psegsAUS (bits i) (old_bits i))
      (Window.grant psegsAUS (range i) (pend i) 4) (Window.grant psegsAUS (range i) (bits i) 4))
    (fun i r => Resource.both
      (Cells32.at32 psegsAUS (pend i) (if fst (fst r) =? Z_STREAM_ERROR then old_pending i else Z_to_bv 64 (snd (fst r))))
      (Cells32.at32 psegsAUS (bits i) (if fst (fst r) =? Z_STREAM_ERROR then old_bits i else Z_to_bv 64 (snd r)))) _ _ (fun _ _ _ h => h)).
  - intro i. Channel.resources pre i.
    Cells32.extract
      (rw_cells psegsAUS (mem (regs i)) (pend i) [C4 (old_pending i)])
      (rw_cells psegsAUS (mem (regs i)) (bits i) [C4 (old_bits i)])
      (ZdStmtA.slice_okA (range i) (mem (regs i)) (pend i) 4 /\ ZdStmtA.slice_okA (range i) (mem (regs i)) (bits i) 4).
    Cells32.apart.
  - intros i [[v n] b] ms Post. change (post i ((v, n), b) ms) in Post.
    unfold post, ZdStmtA.zd_retA in Post. cbn beta iota zeta in Post.
    Operation.expose_memory Post ms. exact Post.
Defined.

Theorem lift : deflatePending_stmtA -> contract image.
Proof.
  intro H. apply Write.lift. intros s V.
  unfold deflatePending_stmtA in H. apply_premises H V.
Qed.

Theorem lower : contract image -> deflatePending_stmtA.
Proof.
  intro H. intros until jb.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Write.lower _ _ H (pack RNG L HA rs lo pv pendc bitsc z ds jp jb) facts))).
Qed.
End Pending.
