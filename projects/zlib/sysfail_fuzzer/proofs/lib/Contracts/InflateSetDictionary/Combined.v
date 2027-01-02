(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports Borrow Resource Channel Window.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Agreement Project.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateSetDictionary Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Shadow.
Import ListNotations.
Open Scope Z_scope.

Section Shadow.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Variable RESV : list (Z * Z).

#[local] Abbreviation entry := (@site (input * Z) ABase.alayout ABase.ablock).
Definition logical (s : entry) := fst (argument s).
Definition address (s : entry) := snd (argument s).
Definition owners (s : entry) := LibRepA.bmapA (d_blocks (initial_world s)) (owned s).

Definition pre (s : entry) :=
  let r := regs s in let i := logical s in let dp := address s in let dc := dictionary i in
  let all := blocks s ++ owned s in
  zi_hook_preA AI RESV (arena s) (range s) (initial_world s) (process s) (blocks s) (owned s)
    (frames s) (mem r) (x1 r) (x2 r) (x4 r) (fc r) (low s) ISDW_STACK_A /\
  In [ABase.AMALLOC_PC; A_hookStmt.A_HOOK_MRA] (ABase.al_U (arena s)) /\
  In [ABase.AMALLOC_PC] (ABase.al_U (arena s)) /\
  ZiRepA.srep_infA (mem r) (owners s) (handles s) (ptr s) (stream i) (initial i) /\
  (exists b, In b all /\ ab3_addr b <= ptr s /\ ptr s + 112 <= ab3_addr b + ab3_size b) /\
  zi_apartA (owners s) (ptr s) (initial i) (low s) (x2 r) /\
  zi_strm_fpA (range s) (mem r) (owners s) (ptr s) (initial i) /\
  bytes_at psegsAUS (mem r) dp (Stdio.to_bytes dc) /\ Forall (fun b => 0 <= b < 256) dc /\
  zlength dc < 2^31 /\ 0 < dp /\
  (exists b, In b all /\ ab3_addr b <= dp /\ dp + zlength dc <= ab3_addr b + ab3_size b) /\
  (dp + zlength dc <= low s \/ bv_unsigned (x2 r) <= dp) /\
  (forall a, dp <= a < dp + zlength dc ->
    ~ LibRepA.fp_strmA (ptr s) a /\ ~ LibRepA.fp_blksA (owners s) (LibRepA.inf_blksA (initial i)) a) /\
  slice_okIA (range s) (mem r) dp (Z.max 1 (zlength dc)) /\ InflateCarDef.CAR (initial i).

Definition clients (s : entry) :=
  AMalloc_iface.aclient_addr (AMalloc_iface.aci AI)
    (map to_ablock (blocks s ++ owned s) ++ frames s) (bv_unsigned (x2 (regs s))).
Definition writes (s : entry) := isdX (owners s) (ptr s) (initial (logical s)).
Definition post (s : entry) (out : @response result) :=
  let '(payload, st, rng, ms) := out in
  let i := logical s in let r := regs s in
  isdw_postA AI
    (x1 r) (x2 r) (x3 r) (x4 r) (x8 r) (x9 r) (x18 r) (x19 r) (x20 r) (x21 r)
    (x22 r) (x23 r) (x24 r) (x25 r) (x26 r) (x27 r) (arena s) (range s) (initial_world s)
    (process s) (blocks s) (owned s) (frames s) (handles s) (low s) (ptr s) (initial i)
    (mem r) payload st rng ms.

Definition start (s : entry) :=
  let r := regs s in
  at_args (seg_rom psegsAUS) r (Z_to_bv 64 A_INFLATESETDICTIONARY)
    (Z_to_bv 64 (ptr s)) (Z_to_bv 64 (address s))
    (Z_to_bv 64 (zlength (dictionary (logical s)))) (x13 r).

Definition scratch (s : entry) := Preserve.footprint (clients s) (writes s).

Lemma preserve : forall s r, post s r -> modifies (scratch s) (mem (regs s)) (ms_mem (snd r)).
Proof.
  intros s [[[[[next zr] d] st] rng] ms] Post. unfold post, isdw_postA in Post.
  cbn beta iota zeta in Post.
  Operation.expose_memory Post ms. apply Preserve.preserve. intros a B C W.
  match goal with H : forall a, _ -> AMalloc_iface.aclient_addr _ _ _ a -> _ |- _ =>
    exact (proj1 (H a B C W)) end.
Qed.

Definition concrete := Shadow.image psegsAUS AProto.fstepS RESV start scratch pre post preserve.
Definition abi := Project.image fst concrete.
Definition semantics : Agreement.interpreter abi :=
  Project.semantics fst concrete (Shadow.semantics psegsAUS AProto.fstepS RESV start scratch pre post preserve).

Definition image : layout.
Proof.
  refine (Borrow.Build_layout dictionary (abi) (address)
    (fun s => Window.interpret psegsAUS (range s)
      (fun p _ => p) (fun _ n => Z.max 1 n)) _).
  intro s. Channel.resources pre s.
  Borrow.extract psegsAUS (mem (regs s)) (address s) (dictionary (logical s))
    (slice_okIA (range s) (mem (regs s)) (address s) (Z.max 1 (zlength (dictionary (logical s))))).
Defined.

Theorem lift : inflateSetDictionary_stmtA AI RESV -> contract image.
Proof.
  intro H. apply Ports.lift.
  intros s (Pre & Hook & Trace & Rep & Live & Apt & Fp & Bytes & Values & Len & Pos & Range & Gap & Apart & Slice & Car).
  eapply H; [exact Pre|exact Hook|exact Trace|exact Rep|exact Live|exact Apt|exact Fp|exact Bytes|
             exact Values|exact Len|exact Pos|exact Range|exact Gap|exact Apart|exact Slice|exact Car].
Qed.

Theorem lower : contract image -> inflateSetDictionary_stmtA AI RESV.
Proof.
  intro H. intros until ist. intros Pre Hook Trace Rep Live Apt Fp Bytes Values Len Pos Range Gap Apart Slice Car.
  Leaf.with_registers ltac:(fun rs tag k =>
    exact (Ports.lower (ports image) model H
      (pack L RNG d s LB LBL FK HA rs lo pv (args ist z dc, dp))
      (conj Pre (conj Hook (conj Trace (conj Rep (conj Live (conj Apt (conj Fp (conj Bytes
      (conj Values (conj Len (conj Pos (conj Range (conj Gap (conj Apart (conj Slice Car))))))))))))))))).
Qed.
End Shadow.
