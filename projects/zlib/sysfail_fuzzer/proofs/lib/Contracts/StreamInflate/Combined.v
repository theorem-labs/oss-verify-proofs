(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AProto.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_irwStmt A_infwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtRepA AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateCarDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Agreement Project.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.StreamInflate Require Import Spec Buffers.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Channel Ports Factor Window.
Import ListNotations.
Open Scope Z_scope.

Section Shadow.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Variable RESV : list (Z * Z).

#[local] Abbreviation entry := (@site buffers ABase.alayout ABase.ablock).
Definition owners (s : entry) := LibRepA.bmapA (d_blocks (initial_world s)) (owned s).
Definition logical (s : entry) := data (argument s).
Definition pre (s : entry) :=
  let b := argument s in let i := logical s in let pv := ptr s in let HA := handles s in
  let inp := source b in let outp := dest b in let out_cap := capacity i in let hp := head b in
  let inb := bytes i in let ist := initial i in
  let hd := header i in let z := stream i in let junk := garbage b in
  let r := regs s in let m := mem r in let sp := x2 r in let lo := low s in
  let LB := blocks s in let LBL := owned s in let d := initial_world s in
  let L := arena s in let RNG := range s in let FK := frames s in
  zi_hook_preA AI RESV L RNG d (process s) LB LBL FK m (x1 r) sp (x4 r) (fc r) lo INFW_STACK_A /\
  bv_unsigned sp < 2^47 /\
  In [ABase.AMALLOC_PC; A_hookStmt.A_HOOK_MRA] (ABase.al_U L) /\
  In [ABase.AMALLOC_PC] (ABase.al_U L) /\
  uar_on psegsAUS m /\
  shbase_ok psegsAUS m /\
  FrameOccA.sm_free L (map to_ablock (LB ++ LBL) ++ FK) 0 /\
  AFake_iface.afake_rng L RNG /\
  ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ) /\
  ZiRepA.srep_infA m (LibRepA.bmapA (d_blocks d) LBL) HA pv z ist /\
  pv mod 8 = 0 /\
  in_blocksA (LB ++ LBL) pv 112 /\
  A_irwStmt.zi_apartA (LibRepA.bmapA (d_blocks d) LBL) pv ist lo sp /\
  A_irwStmt.zi_strm_fpA RNG m (LibRepA.bmapA (d_blocks d) LBL) pv ist /\
  InflateCarDef.CAR ist /\
  zi_cursorsA m pv inp (zlength inb) outp out_cap /\
  bytes_at psegsAUS m inp (Stdio.to_bytes inb) /\
  Forall (fun b => 0 <= b < 256) inb /\
  zlength inb + 4 < 2^31 /\
  bytes_at psegsAUS m (inp - 4) (Stdio.to_bytes [0; 0; 0; 0]) /\
  AddrAUS.img_hi <= inp - 4 /\
  amem_rng (inp - 4) (zlength inb + 4) /\
  in_blocksA (LB ++ LBL) (inp - 4) (zlength inb + 4) /\
  (inp + zlength inb <= lo \/ bv_unsigned sp <= inp - 4) /\
  A_irwStmt.slice_okIA RNG m (inp - 4) (zlength inb + 4) /\
  (forall a, inp - 4 <= a < inp + zlength inb -> ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA (LibRepA.bmapA
      (d_blocks d) LBL) (LibRepA.inf_blksA ist) a) /\
  rw_cells psegsAUS m outp [CB (Z.to_nat out_cap) junk] /\
  0 <= out_cap < 2^31 /\
  0 < outp /\
  AddrAUS.img_hi <= outp /\
  (outp + out_cap <= lo \/ bv_unsigned sp <= outp) /\
  rng RNG outp out_cap /\
  amem_rng outp out_cap /\
  (0 < out_cap -> amem_rng outp out_cap /\ in_blocksA (LB ++ LBL) outp out_cap /\ A_irwStmt.slice_okIA RNG m outp out_cap) /\
  (forall a, outp <= a < outp + out_cap -> ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks
      d) LBL) (LibRepA.inf_blksA ist) a /\ ~ (inp - 4 <= a < inp + zlength inb) /\ (hp <> 0 -> ~ hfpA HA (is_head
      ist) hd a) /\ ~ A_hookStmt.hook_XA a) /\
  (out_cap = 0 -> ~ (pv < outp < pv + 112) /\ ~ (inp - 4 < outp < inp + zlength inb) /\ ~ (exists b blk, In b
      (LibRepA.inf_blksA ist) /\ LibRepA.bmapA (d_blocks d) LBL b = Some blk /\ ab3_addr blk < outp < ab3_addr blk
      + ab3_size blk)) /\
  Z_NO_FLUSH <= flush i <= Z_TREES /\
  head_atA HA ist hp /\
  (hp <> 0 -> hrepA m HA (is_head ist) hd) /\
  (is_head ist <> 0 -> hfitA hd) /\
  (is_head ist <> 0 -> forall r, In r (ZtRepA.head_rangesA HA (is_head ist, hd)) -> in_blocksA (LB ++ LBL) (fst r)
      (snd r) /\ amem_rng (fst r) (snd r) /\ AddrAUS.img_hi <= fst r /\ (fst r + snd r <= lo \/ bv_unsigned sp
      <= fst r) /\ A_irwStmt.slice_okIA RNG m (fst r) (snd r)) /\
  (is_head ist <> 0 -> ZtRepA.ranges_apartA (ZtRepA.head_rangesA HA (is_head ist, hd))) /\
  (is_head ist <> 0 -> forall a, hfpA HA (is_head ist) hd a -> ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA
      (LibRepA.bmapA (d_blocks d) LBL) (LibRepA.inf_blksA ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) /\
  shz0 psegsAUS m INF_LENFIX_A 2048 /\
  shz0 psegsAUS m INF_DISTFIX_A 128 /\
  shz psegsAUS m INF_ORDER_A 38 /\
  Ck6aStmt.ck_tabs_shz0 m /\
  shz psegsAUS m AddrAUS.d_inflate_table__lbase 62 /\
  shz psegsAUS m AddrAUS.d_inflate_table__lext 62 /\
  shz0 psegsAUS m AddrAUS.d_inflate_table__dbase 64 /\
  shz0 psegsAUS m AddrAUS.d_inflate_table__dext 64.

Definition clients (s : entry) :=
  AMalloc_iface.aclient_addr (AMalloc_iface.aci AI)
    (map to_ablock (blocks s ++ owned s) ++ frames s) (bv_unsigned (x2 (regs s))).
Definition changed (s : entry) hd :=
  infXA (owners s) (handles s) (ptr s) (initial (logical s)) (dest (argument s))
    (capacity (logical s)) (head (argument s)) hd.
Definition writes (s : entry) a := exists hd, changed s hd a.
Definition post (s : entry) (out : @response result) :=
  let '(payload, st, rng, ms) := out in let c := argument s in let i := logical s in let r := regs s in
  infw_postA AI
    (x1 r) (x2 r) (x3 r) (x4 r) (x8 r) (x9 r) (x18 r) (x19 r) (x20 r) (x21 r)
    (x22 r) (x23 r) (x24 r) (x25 r) (x26 r) (x27 r) (arena s) (range s) (initial_world s)
    (process s) (blocks s) (owned s) (frames s) (handles s) (low s) (ptr s)
    (source c) (dest c) (capacity i) (head c) (bytes i) (initial i) (header i) (mem r) payload st rng ms.

Definition start (s : entry) :=
  let r := regs s in
  at_args (seg_rom psegsAUS) r (Z_to_bv 64 A_INFLATE)
    (Z_to_bv 64 (ptr s)) (Z_to_bv 64 (flush (logical s))) (x12 r) (x13 r).

Definition scratch (s : entry) := Preserve.footprint (clients s) (writes s).

Lemma preserve : forall s r, post s r -> modifies (scratch s) (mem (regs s)) (ms_mem (snd r)).
Proof.
  intros s [[[[[[next zr] hd] d] st] rng] ms] Post. unfold post, infw_postA in Post.
  cbn beta iota zeta in Post.
  Operation.expose_memory Post ms. apply Preserve.preserve. intros a B C W.
  match goal with H : forall a, _ -> AMalloc_iface.aclient_addr _ _ _ a -> _ |- _ =>
    exact (proj1 (H a B C (fun I => W (ex_intro _ hd I)))) end.
Qed.

Definition concrete := Shadow.image psegsAUS AProto.fstepS RESV start scratch pre post preserve.
Definition abi := Project.image data concrete.
Definition semantics : Agreement.interpreter abi :=
  Project.semantics data concrete (Shadow.semantics psegsAUS AProto.fstepS RESV start scratch pre post preserve).

Definition image : layout.
Proof.
  refine (Channel.Build_layout bytes capacity (abi) psegsAUS
    (fun s => (source (argument s))) (fun s => (dest (argument s))) (fun s => (garbage (argument s)))
    (fun s => Window.grant psegsAUS (range s)
      ((source (argument s)) - 4) ((zlength (bytes (logical s))) + 4))
    (fun s => Channel.guarded (0 < (capacity (logical s))) (amem_rng (dest (argument s)) (capacity (logical s)))
      (in_blocksA (blocks s ++ owned s) (dest (argument s)) (capacity (logical s)))
      (Window.grant psegsAUS (range s) (dest (argument s)) (capacity (logical s))))
    (fun _ r => zr_output (snd (fst (fst (fst (fst (fst r))))))) _ _).
  - intro s. cbn beta zeta. Channel.resources pre s.
    Channel.extract psegsAUS (mem (regs s)) (source (argument s)) (bytes (logical s))
      (dest (argument s)) (capacity (logical s)) (garbage (argument s))
      (A_irwStmt.slice_okIA (range s) (mem (regs s)) ((source (argument s)) - 4) ((zlength (bytes (logical s))) + 4) /\
        (0 < (capacity (logical s)) -> amem_rng (dest (argument s)) (capacity (logical s)) /\
          in_blocksA (blocks s ++ owned s) (dest (argument s)) (capacity (logical s)) /\
          A_irwStmt.slice_okIA (range s) (mem (regs s)) (dest (argument s)) (capacity (logical s)))).
    unfold ZIface.zlength. Channel.buffers_apart.
  - intros s r Post.
    change (post s r) in Post.
    destruct r as [[[[[[next zr] hd] d] st] rng] ms].
    unfold post, infw_postA in Post.
    cbn beta iota zeta in Post. Operation.expose_memory Post ms.
    Channel.initialized.
Defined.

Theorem lift : inflate_stmtA AI RESV -> contract image.
Proof.
  intro H. apply Ports.lift. intros i V. change (pre i) in V.
  unfold inflate_stmtA in H. apply_premises H V.
Qed.

Theorem lower : contract image -> inflate_stmtA AI RESV.
Proof.
  intro H. intros until junk.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Ports.lower (ports image) model H (pack L RNG d s LB LBL FK HA rs lo pv
        (locate (args ist z inb out_cap flush hd) inp outp hp junk)) facts))).
Qed.
End Shadow.
