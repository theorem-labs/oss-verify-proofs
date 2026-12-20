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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_i2wStmt A_i1wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA ShadowA StackA RTlsA AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Agreement.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateInit Require Import Spec WindowPremises.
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
  let FK := frames site0 in let HA := handles site0 in let m := mem r in
  let ra := x1 r in let sp := x2 r in let tp := x4 r in let status := fc r in
  let lo := low site0 in let pv := ptr site0 in
  AMalloc_iface.AHEAP AI L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m /\
  AMalloc_iface.aresv_ok L RESV /\
  A_hookStmt.hook_ciA (AMalloc_iface.aci AI) /\
  LibRepA.lbl_relA (d_blocks d) LBL /\ aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m d /\
  0 <= d_sched32 d < 2^32 /\ 0 <= d_alloc_n d /\ d_alloc_n d + 1 < 2^31 /\ Forall (fun b => 0 <= b < 256) (d_cfg d) /\
  ids_ok (d_blocks d) (d_alloc_n d) /\
  mem_inv psegsAUS m /\ RtCellsA.rt_cellsA m /\
  stk psegsAUS m lo (bv_unsigned sp) /\ ATOP + 4096 <= lo /\ HIGHMEM_LO <= lo /\ lo + I2W_STACK_A <= bv_unsigned sp /\
  bv_unsigned sp <= ABase.al_top L /\ bv_unsigned sp mod 16 = 0 /\
  stk_shz0 psegsAUS m (bv_unsigned sp) I2W_STACK_A /\
  tp = Z_to_bv 64 RATP_A /\ bv_unsigned ra mod 2 = 0 /\ frm0 status /\
  In [ABase.AMALLOC_PC; A_hookStmt.A_HOOK_MRA]
     (ABase.al_U L) /\
  In [ABase.AMALLOC_PC] (ABase.al_U L) /\
  bytes_at psegsAUS m A_ZLIB_VERSION_A [Z_to_bv 8 49] /\
  (exists vk, u8ro psegsAUS m (shadow_of A_ZLIB_VERSION_A) [Z_to_bv 8 vk] /\
              addr_ok A_ZLIB_VERSION_A vk /\ 0 <= vk < 256) /\
  rw_cells psegsAUS m pv fresh_zstreamA /\ pv mod 8 = 0 /\ 0 < pv /\ shz0 psegsAUS m pv ZSTRM_SIZE_A /\
  amem_rng pv ZSTRM_SIZE_A /\ AddrAUS.img_hi <= pv /\ (pv + ZSTRM_SIZE_A <= lo \/ bv_unsigned sp <= pv) /\
  (exists b, In b (LB ++ LBL) /\ ab3_addr b <= pv /\ pv + ZSTRM_SIZE_A <= ab3_addr b + ab3_size b) /\
  rng RNG lo (ABase.al_top L - lo) /\
  rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo) /\
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) /\
  rng RNG (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo) /\
  rng RNG pv ZSTRM_SIZE_A /\ rng RNG (shadow_of pv) (Z.of_nat (nshz pv ZSTRM_SIZE_A)) /\
  match argument site0 with
  | Default => True
  | Window w =>
      (~ A_ir2StmtS.ir2_ok w -> In [ABase.AFREE_PC; A_i2StmtS.A_I2_RA_ZF] (ABase.al_U L)) /\
      -2^31 <= w < 2^31
  end.

Definition clients (s : entry) :=
  AMalloc_iface.aclient_addr (AMalloc_iface.aci AI)
    (map to_ablock (blocks s ++ owned s) ++ frames s) (bv_unsigned (x2 (regs s))).
Definition writes (s : entry) := i2wX (ptr s).
Definition post (s : entry) (out : @response result) :=
  let '(payload, st, rng, ms) := out in let r := regs s in
  i2w_postA AI
    (x1 r) (x2 r) (x3 r) (x4 r) (x8 r) (x9 r) (x18 r) (x19 r) (x20 r) (x21 r)
    (x22 r) (x23 r) (x24 r) (x25 r) (x26 r) (x27 r) (arena s) (range s) (initial_world s)
    (process s) (blocks s) (owned s) (frames s) (handles s) (low s) (ptr s) (mem r) payload st rng ms.

Definition start (s : entry) :=
  let r := regs s in let pv := Z_to_bv 64 (ptr s) in
  let version := Z_to_bv 64 A_ZLIB_VERSION_A in let size := Z_to_bv 64 ZSTRM_SIZE_A in
  match argument s with
  | Default => at_args (seg_rom psegsAUS) r (Z_to_bv 64 A_INFLATEINIT_) pv version size (x13 r)
  | Window w => at_args (seg_rom psegsAUS) r (Z_to_bv 64 A_INFLATEINIT2_) pv (Z_to_bv 64 w) version size
  end.
Definition run (s : entry) := execute (B := result) psegsAUS AProto.fstepS RESV s (start s).

Definition scratch (s : entry) := Preserve.footprint (clients s) (writes s).
Lemma preserve : forall s r, post s r -> modifies (scratch s) (mem (regs s)) (ms_mem (snd r)).
Proof.
  intros s [[[[[next zr] d] st] rng] ms] Post. unfold post, i2w_postA in Post.
  cbn beta iota zeta in Post.
  Operation.expose_memory Post ms. apply Preserve.preserve. intros a B C W.
  match goal with H : forall a, _ -> AMalloc_iface.aclient_addr _ _ _ a -> _ |- _ =>
    exact (proj1 (H a B C W)) end.
Qed.

Definition image : layout := Shadow.image psegsAUS AProto.fstepS RESV start scratch pre post preserve.
Definition semantics : Agreement.interpreter image :=
  Shadow.semantics psegsAUS AProto.fstepS RESV start scratch pre post preserve.

Theorem lift : inflateInit_stmtA AI RESV -> inflateInit2_stmtA AI RESV -> contract image.
Proof.
  intros Init Init2. apply Hooked.lift. intros s (Heap & Res & Hook & Blocks & Cells & Sched & Count & Ticks &
      Cfg & Ids & Inv & Rt & Stack & Atop & High & Floor & Top & Align & Shadow & Tp & Ra & Fc & Trace & Malloc
      & Version & Byte & Fresh & Al & Pos & Sh & Addr & Hi & Gap & Block & Rstk & Sstk & Rimg & Simg & Rp & Sp &
      Bits).
  change (run s (model (argument s)) (post s)).
  unfold run, start. cbn beta iota zeta in Bits |- *. destruct (argument s) as [|w].
  - eapply Init; [exact Heap| exact Res| exact Hook| exact Blocks| exact Cells| exact Sched| exact Count| exact
      Ticks| exact Cfg| exact Ids| exact Inv| exact Rt| exact Stack| exact Atop| exact High| exact Floor| exact
      Top| exact Align| exact Shadow| exact Tp| exact Ra| exact Fc| exact Trace| exact Malloc| exact Version|
      exact Byte| exact Fresh| exact Al| exact Pos| exact Sh| exact Addr| exact Hi| exact Gap| exact Block|
      exact Rstk| exact Sstk| exact Rimg| exact Simg| exact Rp| exact Sp].
  - destruct Bits as [Free Len]. eapply Init2; [exact Heap| exact Res| exact Hook| exact Blocks| exact Cells|
      exact Sched| exact Count| exact Ticks| exact Cfg| exact Ids| exact Inv| exact Rt| exact Stack| exact Atop|
      exact High| exact Floor| exact Top| exact Align| exact Shadow| exact Tp| exact Ra| exact Fc| exact Trace|
      exact Malloc| exact Free| exact Version| exact Byte| exact Fresh| exact Al| exact Pos| exact Sh| exact
      Addr| exact Hi| exact Gap| exact Block| exact Rstk| exact Sstk| exact Rimg| exact Simg| exact Rp| exact
      Sp| exact Len].
Qed.

Theorem default : contract image -> inflateInit_stmtA AI RESV.
Proof.
  intro H. intros until pv.
  pack_premises_with_true ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Hooked.lower _ _ H
        (pack L RNG d s LB LBL FK HA rs lo pv Default) facts))).
Qed.

Theorem window : contract image -> inflateInit2_stmtA AI RESV.
Proof.
  intro H. intros until wb.
  pack_window ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Hooked.lower _ _ H
        (pack L RNG d s LB LBL FK HA rs lo pv (Window wb)) facts))).
Qed.

End Shadow.
