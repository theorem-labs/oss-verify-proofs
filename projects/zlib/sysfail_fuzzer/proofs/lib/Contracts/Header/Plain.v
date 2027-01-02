(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZtRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import ZiStmtDP ZiStmt2DP ZiStmt2DPE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation Write Factor Resource Cells32 Conditional.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Callbacks Require Direct.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Header Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Header Require Field.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Import Plain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Backend.
Open Scope Z_scope.

Section Header.
Context {rc : runConstT}.
Variable rep : heap -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.

Variable hrep : heap -> (Z -> option Z) -> Z -> gz_header -> Prop.
Variable hfp : (Z -> option Z) -> Z -> gz_header -> Z -> Prop.

Record invocation := issue { base : site; address : Z; key : Z; data : gz_header }.
Definition argument i := args (state (base i)) (key i) (data i).
Definition writes i a := let s := base i in
  X_state (owners s) (state s) a \/ hfp (handles s) (key i) (data i) a.
Definition ready i :=
  let s := base i in let hp := address i in let hid := key i in let h := data i in
  pre rep s /\ hid <> 0 /\ handles s hid = Some hp /\ 0 < hp < 2^64 /\
  hrep (mem (regs s)) (handles s) hid h /\
  (forall a, hfp (handles s) hid h a -> ~ fp_strm (ptr s) a /\ ~ fp_blks (owners s) (LibInvD.inf_blks (state s)) a) /\
  (exists b, In b (blocks s) /\ blk_addr b <= hp /\ hp + 80 <= blk_addr b + blk_size b) /\
  ZtRepP.ranges_apart (ZtRepP.head_ranges (handles s) (hid, h)).

Definition post i (out : result) ms :=
  let s := base i in
  let '(res, h) := out in let '(next, v) := res in
  let r := regs s in
  -2^31 <= v < 2^31 /\
  zi_pure_postP_e rep (writes i) (process s) (blocks s) (x1 r) (x2 r) (x3 r) (x4 r) (x8 r) (x9 r)
    (x18 r) (x19 r) (x20 r) (x21 r) (x22 r) (x23 r) (x24 r) (x25 r) (x26 r) (x27 r)
    (fr r) (owners s) (handles s) (ptr s) (low s) (aux s) (mem r) (err s) v (stream s) next (fun m => hrep m (handles s) (key i) h) ms.

Definition abi : Operation.layout input result.
Proof.
  refine (Backend.bind backend base argument
    (fun i => Backend.start1 backend P_INFLATEGETHEADER (base i) (address i))
    (fun i => let s := base i in Preserve.footprint
      (rclient_addr (blocks s) (bv_unsigned (x2 (regs s)))) (writes i)) ready post _).
  intros i [[next v] h] ms [_ Post]. unfold zi_pure_postP_e in Post.
  Operation.expose_memory Post ms. Direct.frame_client.
Defined.

Variable field : forall m ha k h, Factor.factor (hrep m ha k h)
  (holds (Field.done psegsS (Field.location (ha k)) h) m).

Definition done i := Field.done psegsS (Field.location (handles (base i) (key i))).

Definition image : layout.
Proof.
  refine (Write.bind _ _ abi (fun i => Resource.own (done i (data i)))
    (fun i v => done i (snd v)) _ _ _).
  - intro i. let s := constr:(base i) in
    let P := eval cbv beta iota zeta delta [ready] in (ready i) in
    let H := constr:(hrep (mem (regs s)) (handles s) (key i) (data i)) in
    let part := constr:(ltac:(Factor.select_fact) : Factor.factor P H) in
    let slot := constr:(Conditional.then_split part
      (field (mem (regs s)) (handles s) (key i) (data i))) in
    exact (Factor.pair slot (Factor.empty _)).
  - intros i [[next v] h] ms [_ Post]. unfold zi_pure_postP_e in Post.
    Operation.expose_memory Post ms.
    exact (proj2 (proj1 (Factor.split_iff (field _ _ _ _)) Post)).
  - intros i v x A. exact A.
Defined.

Theorem lift : inflateGetHeader_stmtP_e rep hrep hfp -> contract image.
Proof.
  intro H. apply Write.lift. intros s (V & N & M & R & Rep & A & B & D).
  eapply H; [exact V|exact N|exact M|exact R|exact Rep|exact A|exact B|exact D].
Qed.

Theorem lower : contract image -> inflateGetHeader_stmtP_e rep hrep hfp.
Proof.
  intro H. intros until h. intros V N M R Rep A B D.
  Leaf.with_registers ltac:(fun rs tag k =>
    refine (Write.lower _ _ H (issue (pack st LB L HA rs errv lo ab pv z ist) hp hid h) _)).
  repeat first [assumption | exact I | split].
Qed.
End Header.
