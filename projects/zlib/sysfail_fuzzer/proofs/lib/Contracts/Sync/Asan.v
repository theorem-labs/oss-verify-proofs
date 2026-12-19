(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports Borrow Resource Channel Granular.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateInvW InflateCarReq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA A_irStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require Import A_irwStmt A_isyncStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Agreement Project.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Sync Require Import Spec Cursors.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Shadow.
Import ListNotations.
Open Scope Z_scope.

Section Shadow.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Variable RESV : list (Z * Z).

#[local] Abbreviation entry := (@site cursors ABase.alayout ABase.ablock).

Definition owners (s : entry) := LibRepA.bmapA (d_blocks (initial_world s)) (owned s).

Definition pre (s : entry) :=
  let r := regs s in let c := argument s in let i := logical c in
  let inp := source c in let inb := bytes i in let ist := initial i in
  let n := zlength inb in let L := arena s in let ra := bv_unsigned (x1 r) in
  let sp := bv_unsigned (x2 r) in let fp := bv_unsigned (x8 r) in
  let all := map to_ablock (blocks s ++ owned s) ++ frames s in
  zi_hook_preA AI RESV L (range s) (initial_world s) (process s) (blocks s) (owned s)
    (frames s) (mem r) (x1 r) (x2 r) (x4 r) (fc r) (low s) ISYNC_STACK_A /\
  uar_on psegsAS (mem r) /\ FrameOccA.sm_free L all 0 /\
  AFake_iface.afake_rng L (range s) /\
  ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ) /\
  In [ABase.AFREE_PC; A_irStmtS.A_IR_RA_ZF] (ABase.al_U L) /\
  ra <> ABase.AFREE_PC /\ 4096 <= ra /\ sp + 16 < ABase.al_top L /\
  (sp < fp -> sp + 16 <= fp) /\
  (exists ct, ABase.uchain (mem r) (ABase.al_top L) ABase.AFREE_PC sp fp (ABase.UDEPTH - 1) ct /\
     In ([ABase.AFREE_PC; A_ISYNC_RA_ZF; ra] ++ ct) (ABase.al_U L)) /\
  ZiRepA.srep_infA (mem r) (owners s) (handles s) (ptr s) (stream i) ist /\
  InflateCarReq.CARq ist /\ InflateCarReq.CARw ist /\ (is_wrap ist = 0 -> is_flags ist = -1) /\
  (exists b, In b (blocks s) /\ ab3_addr b <= ptr s /\ ptr s + 112 <= ab3_addr b + ab3_size b) /\
  zi_apartA (owners s) (ptr s) ist (low s) (x2 r) /\ zi_strm_fpA (range s) (mem r) (owners s) (ptr s) ist /\
  InflateInvW.WCL ist /\ is_bits ist < 40 /\
  zi_cursorsA (mem r) (ptr s) inp n (output c) (space c) /\
  bytes_at psegsAS (mem r) inp (Stdio.to_bytes inb) /\ Forall (fun b => 0 <= b < 256) inb /\ n < 2^32 /\
  amem_rng inp n /\ (inp + n <= low s \/ sp <= inp) /\
  (0 < n -> shz psegsAS (mem r) inp n /\ in_heap_listIA all inp n) /\
  (forall a, inp <= a < inp + n -> ~ isyncX (owners s) (ptr s) ist a) /\
  (0 < n -> rng (range s) inp n /\ rng (range s) (shadow_of inp) (Z.of_nat (nshz inp n))).

Definition clients (s : entry) a :=
  forall kept, AMalloc_iface.aclient_addr (AMalloc_iface.aci AI)
    (map to_ablock (blocks s ++ kept) ++ frames s) (bv_unsigned (x2 (regs s))) a.
Definition writes (s : entry) := isyncX (owners s) (ptr s) (initial (logical (argument s))).
Definition post (s : entry) (out : @response result) :=
  let '(payload, st, rng, ms) := out in let c := argument s in let i := logical c in let r := regs s in
  isync_postA AI
    (x1 r) (x2 r) (x3 r) (x4 r) (x8 r) (x9 r) (x18 r) (x19 r) (x20 r) (x21 r)
    (x22 r) (x23 r) (x24 r) (x25 r) (x26 r) (x27 r) (arena s) (range s) (initial_world s)
    (process s) (blocks s) (owned s) (frames s) (handles s) (low s) (ptr s)
    (source c) (output c) (space c) (bytes i) (stream i) (initial i) (mem r) payload st rng ms.

Definition start (s : entry) :=
  at_pc (seg_rom psegsAS) (regs s) (Z_to_bv 64 A_INFLATESYNC) (Z_to_bv 64 (ptr s)).

Definition scratch (s : entry) := Preserve.footprint (clients s) (writes s).

Lemma preserve : forall s r, post s r -> modifies (scratch s) (mem (regs s)) (ms_mem (snd r)).
Proof.
  intros s [[[[[next zr] d] st] rng] ms] Post. unfold post, isync_postA in Post.
  cbn beta iota zeta in Post.
  Operation.expose_memory Post ms. apply Preserve.preserve. intros a B C W.
  match goal with H : forall a, _ -> AMalloc_iface.aclient_addr _ _ _ a -> _ |- _ =>
    exact (proj1 (H a B (C _) W)) end.
Qed.

Definition concrete := Shadow.image psegsAS AProto.fstepS RESV start scratch pre post preserve.
Definition abi := Project.image logical concrete.
Definition semantics : Agreement.interpreter abi :=
  Project.semantics logical concrete (Shadow.semantics psegsAS AProto.fstepS RESV start scratch pre post preserve).

Definition image : layout.
Proof.
  refine (Borrow.Build_layout bytes (abi) (fun s => source (argument s))
    (fun s => Granular.interpret psegsAS (range s)
      (in_heap_listIA (map to_ablock (blocks s ++ owned s) ++ frames s))) _).
  intro s. Channel.resources pre s.
  Borrow.extract psegsAS (mem (regs s)) (source (argument s)) (bytes (logical (argument s)))
    ((0 < (zlength (bytes (logical (argument s)))) -> shz psegsAS (mem (regs s)) (source (argument s)) (zlength (bytes (logical (argument s)))) /\
          in_heap_listIA (map to_ablock (blocks s ++ owned s) ++ frames s) (source (argument s)) (zlength (bytes (logical (argument s))))) /\
       (0 < (zlength (bytes (logical (argument s)))) -> rng (range s) (source (argument s)) (zlength (bytes (logical (argument s)))) /\
          rng (range s) (shadow_of (source (argument s))) (Z.of_nat (nshz (source (argument s)) (zlength (bytes (logical (argument s)))))))).
Defined.

Theorem lift : inflateSync_stmtA AI RESV -> contract image.
Proof.
  intro H. apply Ports.lift.
  intros s (Pre &
    Uar & Free & Fake & Block & Trace & Pc & Ra & Top & Gap & Chain &
    Rep & Q & W & Tie & Live & Apt & Fp & Win & Bits & Cur & Bytes & Values & Len & Mem & Split & Sh & Apart & FpIn).
  eapply H; [exact Pre|
    exact Uar|exact Free|exact Fake|exact Block|exact Trace|exact Pc|exact Ra|exact Top|exact Gap|exact Chain|
    exact Rep|exact Q|exact W|exact Tie|exact Live|exact Apt|exact Fp|exact Win|exact Bits|exact Cur|
    exact Bytes|exact Values|exact Len|exact Mem|exact Split|exact Sh|exact Apart|exact FpIn].
Qed.

#[local] Infix "&&&:" := conj (at level 80, right associativity).
Theorem lower : contract image -> inflateSync_stmtA AI RESV.
Proof.
  intro H. intros until ist. intros Pre
    Uar Free Fake Block Trace Pc Ra Top Gap Chain
    Rep Q W Tie Live Apt Fp Win Bits Cur Bytes Values Len Mem Split Sh Apart FpIn.
  Leaf.with_registers ltac:(fun rs tag k =>
    exact (Ports.lower (ports image) model H
      (pack L RNG d s LB LBL FK HA rs lo pv (locate (args ist z inb) inp no ao))
    (Pre &&&:
     Uar &&&: Free &&&: Fake &&&: Block &&&: Trace &&&: Pc &&&: Ra &&&: Top &&&: Gap &&&: Chain &&&:
     Rep &&&: Q &&&: W &&&: Tie &&&: Live &&&: Apt &&&: Fp &&&: Win &&&: Bits &&&: Cur &&&:
     Bytes &&&: Values &&&: Len &&&: Mem &&&: Split &&&: Sh &&&: Apart &&&: FpIn))).
Qed.
End Shadow.
