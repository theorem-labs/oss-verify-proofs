(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_ibewStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_ibeStmt InflateBackStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA ShadowA StackA RTlsA AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Agreement Project.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Callbacks Require Direct.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.BackEnd Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Shadow.
Import ListNotations.
Open Scope Z_scope.

Section Shadow.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Variable RESV : list (Z * Z).

#[local] Abbreviation entry := (@site request ABase.alayout ABase.ablock).
Definition pre (site0 : entry) :=
  let r := regs site0 in
  let L := arena site0 in let RNG := range site0 in let d := initial_world site0 in
  let s := process site0 in let LB := blocks site0 in let LBL := owned site0 in
  let FK := frames site0 in let m := mem r in
  let ra := x1 r in let sp := x2 r in let tp := x4 r in let status := fc r in
  let lo := low site0 in let pv := ptr site0 in
  let ist := fst (argument site0) in
  exists (S : Z) (j1 j2 : list byte),
  AMalloc_iface.AHEAP AI L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m /\
  AMalloc_iface.aresv_ok L RESV /\
  LibRepA.lbl_relA (d_blocks d) LBL /\
  ZRepA.grant_atA A_hookStmt.HOOK_HDR_A (LibRepA.bmapA (d_blocks d) LBL)
    (is_self_blk ist) S InflateBackStmtA.ISTATE_SIZE_A /\
  mem_inv psegsAUS m /\ RtCellsA.rt_cellsA m /\
  stk psegsAUS m lo (bv_unsigned sp) /\ ATOP + 4096 <= lo /\ HIGHMEM_LO <= lo /\ lo + IBEW_STACK_A <= bv_unsigned sp /\
  bv_unsigned sp <= ABase.al_top L /\ bv_unsigned sp mod 16 = 0 /\
  stk_shz0 psegsAUS m (bv_unsigned sp) IBEW_STACK_A /\
  tp = Z_to_bv 64 RATP_A /\ bv_unsigned ra mod 2 = 0 /\ frm0 status /\
  In [ABase.AFREE_PC; A_ibeStmt.A_IBE_RA]
     (ABase.al_U L) /\
  rw_cells psegsAUS m pv (InflateBackStmtA.zstrm_back_cellsA j1 S j2) /\ pv mod 8 = 0 /\ 0 < pv /\
  shz0 psegsAUS m pv InflateBackStmtA.ZSTRM_SIZE_BA /\ amem_rng pv InflateBackStmtA.ZSTRM_SIZE_BA /\ AddrAUS.img_hi <= pv /\
  (pv + InflateBackStmtA.ZSTRM_SIZE_BA <= lo \/ bv_unsigned sp <= pv) /\
  InflateBackStmtA.in_fake_listA FK pv InflateBackStmtA.ZSTRM_SIZE_BA /\
  rng RNG lo (ABase.al_top L - lo) /\
  rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo) /\
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) /\
  rng RNG (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo) /\
  rng RNG pv InflateBackStmtA.ZSTRM_SIZE_BA /\ rng RNG (shadow_of pv) (Z.of_nat (nshz pv InflateBackStmtA.ZSTRM_SIZE_BA)).

Definition clients (s : entry) :=
  AMalloc_iface.aclient_addr (AMalloc_iface.aci AI)
    (map to_ablock (blocks s ++ LibRepA.lremA (is_self_blk (fst (argument s)))
      (d_blocks (initial_world s)) (owned s)) ++ frames s) (bv_unsigned (x2 (regs s))).
Definition writes (s : entry) := fun a => ptr s + 56 <= a < ptr s + 64.
Definition post (s : entry) (out : @response result) :=
  let '(payload, st, rng, ms) := out in let r := regs s in
  ibew_postA AI
    (x1 r) (x2 r) (x3 r) (x4 r) (x8 r) (x9 r) (x18 r) (x19 r) (x20 r) (x21 r)
    (x22 r) (x23 r) (x24 r) (x25 r) (x26 r) (x27 r) (arena s) (range s) (initial_world s)
    (process s) (blocks s) (owned s) (frames s) (low s) (ptr s) (is_self_blk (fst (argument s))) (mem r) payload st rng ms.

Definition start (s : entry) :=
  at_pc (seg_rom psegsAUS) (regs s) (Z_to_bv 64 A_ibeStmt.A_IBE) (Z_to_bv 64 (ptr s)).
Definition scratch (s : entry) := Preserve.footprint (clients s) (writes s).
Lemma preserve : forall s r, post s r -> modifies (scratch s) (mem (regs s)) (ms_mem (snd r)).
Proof.
  intros s [[[[[next zr] d] st] rng] ms] Post. unfold post, ibew_postA in Post.
  cbn beta iota zeta in Post.
  Operation.expose_memory Post ms. Callbacks.Direct.frame_client.
Qed.

Definition concrete := Shadow.image psegsAUS AProto.fstepS RESV start scratch pre post preserve.
Definition image : layout := concrete.
Definition semantics : Agreement.interpreter image :=
  (Shadow.semantics psegsAUS AProto.fstepS RESV start scratch pre post preserve).

#[local] Abbreviation native := (inflateBackEnd_stmtA AI RESV).

Theorem lift : native -> contract image.
Proof.
  intro H. apply Hooked.lift. intros i (S & j1 & j2 & V).
  unfold native in H. apply_premises H V.
Qed.

Theorem lower : contract image -> native.
Proof.
  intro H. intros until z.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Hooked.lower _ _ H
        (pack L RNG d s LB LBL FK (fun _ => None) rs lo pv (ist, z))
        (ex_intro _ S (ex_intro _ j1 (ex_intro _ j2 facts)))))).
Qed.
End Shadow.
