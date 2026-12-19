(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_i2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import A_d2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateInit Require ABI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA ShadowA StackA RTlsA AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Agreement.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateInit Require Import Spec.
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
  AMalloc_iface.AHEAP AI L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m /\
  AMalloc_iface.aresv_ok L RESV /\
  A_hookStmt.hook_ciA (AMalloc_iface.aci AI) /\
  LibRepA.lbl_relA (d_blocks d) LBL /\ aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m d /\
  0 <= d_sched32 d < 2^32 /\ 0 <= d_alloc_n d /\ d_alloc_n d + D2W_TICKS < 2^31 /\ Forall (fun b => 0 <= b < 256) (d_cfg d) /\
  ids_ok (d_blocks d) (d_alloc_n d) /\
  mem_inv psegsAUS m /\ RtCellsA.rt_cellsA m /\
  stk psegsAUS m lo (bv_unsigned sp) /\ ATOP + 4096 <= lo /\ HIGHMEM_LO <= lo /\ lo + D2W_LO_A <= bv_unsigned sp /\
  bv_unsigned sp <= ABase.al_top L /\ bv_unsigned sp mod 16 = 0 /\
  stk_shz0 psegsAUS m (bv_unsigned sp) D2W_STACK_A /\
  tp = Z_to_bv 64 RATP_A /\ bv_unsigned ra mod 2 = 0 /\ frm0 status /\
  In [ABase.AMALLOC_PC; A_hookStmt.A_HOOK_MRA]
     (ABase.al_U L) /\
  In [ABase.AMALLOC_PC] (ABase.al_U L) /\
  Forall (fun ra => In [ABase.AFREE_PC; ra] (ABase.al_U L)) D2W_FREE_RAS /\
  bytes_at psegsAUS m A_ZLIB_VERSION_A [Z_to_bv 8 49] /\
  (exists vk, u8ro psegsAUS m (shadow_of A_ZLIB_VERSION_A) [Z_to_bv 8 vk] /\
              addr_ok A_ZLIB_VERSION_A vk /\ 0 <= vk < 256) /\
  rw_cells psegsAUS m pv fresh_zstreamA /\ pv mod 8 = 0 /\ 0 < pv /\ shz0 psegsAUS m pv ZSTRM_SIZE_A /\
  amem_rng pv ZSTRM_SIZE_A /\ AddrAUS.img_hi <= pv /\ (pv + ZSTRM_SIZE_A <= lo \/ bv_unsigned sp <= pv) /\
  (exists b, In b LB /\ ab3_addr b <= pv /\ pv + ZSTRM_SIZE_A <= ab3_addr b + ab3_size b) /\
  rng RNG lo (ABase.al_top L - lo) /\
  rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo) /\
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) /\
  rng RNG (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo) /\
  rng RNG pv ZSTRM_SIZE_A /\ rng RNG (shadow_of pv) (Z.of_nat (nshz pv ZSTRM_SIZE_A)) /\
  -2^31 <= compression (argument site0) < 2^31 /\ -2^31 <= window (argument site0) < 2^31 /\
  -2^31 <= memory_level (argument site0) < 2^31 /\ -2^31 <= strategy (argument site0) < 2^31.

Definition clients (s : entry) :=
  AMalloc_iface.aclient_addr (AMalloc_iface.aci AI)
    (map to_ablock (blocks s ++ owned s) ++ frames s) (bv_unsigned (x2 (regs s))).
Definition writes (s : entry) := d2wX (ptr s).
Definition post (s : entry) (out : @response result) :=
  let '(payload, st, rng, ms) := out in let r := regs s in
  d2w_postA AI
    (x1 r) (x2 r) (x3 r) (x4 r) (x8 r) (x9 r) (x18 r) (x19 r) (x20 r) (x21 r)
    (x22 r) (x23 r) (x24 r) (x25 r) (x26 r) (x27 r) (arena s) (range s) (initial_world s)
    (process s) (blocks s) (owned s) (frames s) (low s) (ptr s) (window (argument s)) (mem r) payload st rng ms.

Definition start (s : entry) := ABI.start (seg_rom psegsAUS) (regs s) A_DEFLATEINIT2_
  (ptr s) A_ZLIB_VERSION_A ZSTRM_SIZE_A (argument s).

Definition scratch (s : entry) := Preserve.footprint (clients s) (writes s).
Lemma preserve : forall s r, post s r -> modifies (scratch s) (mem (regs s)) (ms_mem (snd r)).
Proof.
  intros s [[[[[next zr] d] st] rng] ms] Post. unfold post, d2w_postA in Post.
  cbn beta iota zeta in Post.
  Operation.expose_memory Post ms. apply Preserve.preserve. intros a B C W.
  match goal with H : forall a, _ -> AMalloc_iface.aclient_addr _ _ _ a -> _ |- _ =>
    exact (proj1 (H a B C W)) end.
Qed.

Definition image : layout := Shadow.image psegsAUS AProto.fstepS RESV start scratch pre post preserve.
Definition semantics : Agreement.interpreter image :=
  Shadow.semantics psegsAUS AProto.fstepS RESV start scratch pre post preserve.

Theorem lift : deflateInit2_stmtA AI RESV -> contract image.
Proof.
  intro H. apply Hooked.lift. intros s Valid.
  unfold deflateInit2_stmtA in H. apply_premises H Valid.
Qed.

Theorem lower : contract image -> deflateInit2_stmtA AI RESV.
Proof.
  intro H. intros until st.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Hooked.lower _ _ H
        (pack L RNG d s LB LBL FK (fun _ => None) rs lo pv (args level wb ml st)) facts))).
Qed.
End Shadow.
