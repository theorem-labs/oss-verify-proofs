(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Exec Frame FP Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface GzHeader DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_dbStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Backend.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Intervals Unsigned.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateBound Require Import Spec.
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.

Section Bound.
#[local] Abbreviation allocation := (AsanCtrl.aptr * Z * Z)%type.

Record site := pack {
  range : footprint;
  owners : N -> option allocation; handles : Z -> option Z; arena : list allocation; world : DslZlibS.zt;
  regs : registers; low : Z; ptr : Z; size : Z; stream : zstrm; state : deflate_state
}.

Definition lookup s := DslZlib.hd_lookup (DslZlibS.zt_heads (world s)) (ds_gzhead (state s)).
Definition pre s :=
  let r := regs s in
  ZdRepA.srep_defA (mem r) (owners s) (handles s) (ptr s) (stream s) (state s) /\
  ZtRepA.trepA (mem r) (world s) (arena s) (handles s) /\
  (ds_gzhead (state s) <> 0 ->
    In (ds_gzhead (state s)) (map fst (DslZlibS.zt_heads (world s))) /\
    (forall l, gzh_name (lookup s) = Some l -> In 0 l) /\
    (forall l, gzh_comment (lookup s) = Some l -> In 0 l)) /\
  ZdStmtA.zd_preA (mem r) (low s) (x2 r) (x1 r) (fc r) BOUND_STACK_A /\
  ZdStmtA.stk_apartA (owners s) (ptr s) (state s) (low s) (x2 r) /\
  ZdStmtA.zd_fpA (range s) (mem r) (owners s) (ptr s) (state s) (x2 r) BOUND_STACK_A /\
  (forall b, In b (arena s) -> ZdStmtA.slice_okA (range s) (mem r) (snd (fst b)) (snd b)) /\
  (forall b, In b (arena s) -> snd (fst b) + snd b <= low s \/ bv_unsigned (x2 r) <= snd (fst b)) /\
  0 <= size s < 2^32.

Definition writes s := [(low s, bv_unsigned (x2 (regs s)))].

Definition post s :=
  let r := regs s in
  Unsigned.post (seg_rom psegsAUS) r (writes s) (fun m' =>
    wmono psegsAUS (mem r) m' /\ mem_inv psegsAUS m' /\ RtCellsA.rt_cellsA m' /\
    stk psegsAUS m' (low s) (bv_unsigned (x2 r)) /\ stk_shz0 psegsAUS m' (bv_unsigned (x2 r)) BOUND_STACK_A).

Definition backend : Backend.backend_for deflate_state site.
Proof.
  refine {| Backend.rom := seg_rom psegsAUS; Backend.registers_at := regs;
    Backend.stream_at := ptr; Backend.state_at := state; Backend.run := (fun s => evtF psegsAUS (range s)) |}.
  intros s pc P Q. apply evtF_mono.
Defined.

Definition native_at (pc : Z) : Prop.
Proof. relocate (deflateBound_stmtA) A_DEFLATEBOUND pc. Defined.

Definition image_at (pc : Z) : layout.
Proof.
  refine (Backend.bind backend (fun s => s) (fun s => args (lookup s) (state s) (size s))
    (fun s => Backend.start1 backend pc s (size s)) (fun s => Intervals.covered (writes s)) pre post _).
  intros s v ms Post. exact (Unsigned.preserve _ _ _ _ _ _ Post).
Defined.

Definition image := image_at A_DEFLATEBOUND.
Definition wide := image_at AddrAUS.f_deflateBound_z.

Theorem lift_at pc : native_at pc -> contract (image_at pc).
Proof.
  intro H. apply Operation.lift. intros s V.
  hnf in H. apply_premises H V.
Qed.

Definition lift : deflateBound_stmtA -> contract image := lift_at A_DEFLATEBOUND.

Theorem lower : contract image -> deflateBound_stmtA.
Proof.
  intro H. intros until ds.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Operation.lower _ _ H (pack RNG L HA LA t rs lo pv slen z ds) facts))).
Qed.
End Bound.
