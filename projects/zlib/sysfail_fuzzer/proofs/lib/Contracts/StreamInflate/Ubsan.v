(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require HookU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateHead InflateCarDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZiStmtDU ZiStmt2DU ZiStmt2DUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Agreement Project.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.StreamInflate Require Import Spec Buffers.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Direct.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Channel Ports Factor.
Import ListNotations.
Open Scope Z_scope.

Section Direct.
Context {rc : runConstT}.
Variable rep : heap -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.

Variable hrep : heap -> (Z -> option Z) -> Z -> gz_header -> Prop.
Variable hfp : (Z -> option Z) -> Z -> gz_header -> Z -> Prop.

#[local] Abbreviation entry := (@site buffers).
Definition logical (s : entry) := data (argument s).
Definition pre (s : entry) :=
  let b := argument s in let i := logical s in let pv := ptr s in let HA := handles s in
  let inp := source b in let outp := dest b in let out_cap := capacity i in let hp := head b in
  let inb := bytes i in let ist := initial i in
  let hd := header i in let z := stream i in let junk := garbage b in
  let r := regs s in let m := mem r in let sp := x2 r in let ab := aux s in
  let LB := blocks s in let LBL := owned s in let d := initial_world s in let st := process s in
  zi_hook_pre d st LB LBL m (err s) (x1 r) sp (x4 r) (fc r) (low s) ab /\
  Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried /\
  rep m (bmap (d_blocks d) LBL) HA pv z ist /\
  head_at HA ist hp /\
  (hp <> 0 -> hrep m HA (is_head ist) hd) /\
  (is_head ist <> 0 -> ZiHdKept.hfit hd) /\
  (is_head ist <> 0 -> forall r, In r (ZtRepU.head_ranges HA (is_head ist, hd)) -> rclient_range LB
      (bv_unsigned sp) (fst r) (snd r) /\ wr_at psegsUS m (fst r) (snd r) /\ (fst r + snd r <= AddrUS.img_lo \/
      AddrUS.img_hi <= fst r) /\ fst r + snd r <= ab) /\
  (is_head ist <> 0 -> ZtRepU.ranges_apart (ZtRepU.head_ranges HA (is_head ist, hd))) /\
  (is_head ist <> 0 -> forall a, hfp HA (is_head ist) hd a -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL)
      (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) /\
  InflateCarDef.CAR ist /\
  ArmStmtSU.prelro_cells0 m /\
  0 < pv /\
  (pv + ZSTRM_SIZE' <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) /\
  rclient_range (LB ++ LBL) (bv_unsigned sp) pv ZSTRM_SIZE' /\
  pv + ZSTRM_SIZE' <= ab /\
  zi_cursors m pv inp (zlength inb) outp out_cap /\
  bytes_at psegsUS m inp (to_bytes inb) /\
  Forall (fun b => 0 <= b < 256) inb /\
  zlength inb + 4 < 2^31 /\
  bytes_at psegsUS m (inp - 4) (to_bytes [0; 0; 0; 0]) /\
  (inp + zlength inb <= AddrUS.img_lo \/ AddrUS.img_hi <= inp - 4) /\
  rclient_range (LB ++ LBL) (bv_unsigned sp) (inp - 4) (zlength inb + 4) /\
  inp + zlength inb <= ab /\
  (forall a, inp - 4 <= a < inp + zlength inb -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) /\
  rw_cells psegsUS m outp [CB (Z.to_nat out_cap) junk] /\
  0 <= out_cap < 2^31 /\
  (0 < outp /\ (outp + out_cap <= AddrUS.img_lo \/ AddrUS.img_hi <= outp)) /\
  rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap /\
  outp + out_cap <= ab /\
  Z_NO_FLUSH <= flush i <= Z_TREES /\
  (forall a, outp <= a < outp + out_cap -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\
      ~ (inp - 4 <= a < inp + zlength inb) /\ (hp <> 0 -> ~ hfp HA (is_head ist) hd a) /\ ~ HookU.hook_X
      a) /\
  (out_cap = 0 -> ~ (pv < outp < pv + ZSTRM_SIZE') /\ ~ (inp - 4 < outp < inp + zlength inb) /\ ~ (exists b blk,
      In b (inf_blks ist) /\ bmap (d_blocks d) LBL b = Some blk /\ blk_addr blk < outp < blk_addr blk + blk_size
      blk)).

Definition clients (s : entry) a :=
  forall kept, rclient_addr (blocks s ++ kept) (bv_unsigned (x2 (regs s))) a.
Definition changed (s : entry) hd :=
  zi2X hfp (owners s) (handles s) (ptr s) (initial (logical s)) (dest (argument s))
    (capacity (logical s)) (head (argument s)) hd.
Definition writes (s : entry) a := exists hd, changed s hd a.

Definition post (s : entry) (out : @response result) :=
  let '((((next, zr), hd'), d'), st', ms) := out in
  let b := argument s in let i := logical s in let pv := ptr s in let HA := handles s in
  let inp := source b in let outp := dest b in let out_cap := capacity i in let hp := head b in
  let inb := bytes i in let ist := initial i in
  let r := regs s in
  zi_hook_post_e (changed s hd') (initial_world s) (process s) (blocks s) (owned s) (mem r) (err s)
    (x1 r) (x2 r) (x3 r) (x4 r) (x8 r) (x9 r) (x18 r) (x19 r) (x20 r) (x21 r)
    (x22 r) (x23 r) (x24 r) (x25 r) (x26 r) (x27 r) (low s) (aux s) (zr_rc zr) d' st'
    (fun m L nb freed => freed = [] /\
      Permutation (map fst nb ++ LibInvD.inf_blks (initial i)) (LibInvD.inf_blks next) /\
      rep m L (handles s) (ptr s) (zr_strm zr) next /\
      zi_cursors m pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
        (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr)) /\
      (exists junk', rw_cells psegsUS m outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
          CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk']) /\
      -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap /\
      (hp <> 0 -> hrep m HA (is_head ist) hd') /\
      Forall (fun x => 0 <= x < 256) (zr_output zr)) ms.

Definition start (s : entry) :=
  let r := regs s in
  at_args (seg_rom psegsUS) r (Z_to_bv 64 U_INFLATE)
    (Z_to_bv 64 (ptr s)) (Z_to_bv 64 (flush (logical s))) (x12 r) (x13 r).

Definition scratch (s : entry) := Preserve.footprint (clients s) (writes s).

Lemma preserve : forall s r, post s r -> modifies (scratch s) (mem (regs s)) (ms_mem (snd r)).
Proof.
  intros s [[[[[next zr] hd] d] st] ms] Post. unfold post, zi_hook_post_e in Post.
  cbn beta iota zeta in Post.
  Operation.expose_memory Post ms. apply Preserve.preserve. intros a B C W.
  match goal with H : USpPres.rpres _ _ _ _ _ |- _ => exact (proj1 (H a B (C _) (fun I => W (ex_intro _ hd I)))) end.
Qed.

Definition concrete := Direct.image psegsUS start scratch pre post preserve.
Definition abi := Project.image data concrete.
Definition semantics : Agreement.interpreter abi :=
  Project.semantics data concrete (Direct.semantics psegsUS start scratch pre post preserve).

Definition image : layout.
Proof.
  refine (Channel.Build_layout bytes capacity (abi) psegsUS
    (fun s => (source (argument s))) (fun s => (dest (argument s))) (fun s => (garbage (argument s)))
    (fun s => emp)
    (fun s => emp)
    (fun _ r => zr_output (snd (fst (fst (fst (fst r)))))) _ _).
  - intro s. cbn beta zeta. Channel.resources pre s.
    Channel.extract psegsUS (mem (regs s)) (source (argument s)) (bytes (logical s))
      (dest (argument s)) (capacity (logical s)) (garbage (argument s))
      (True /\ True).
    unfold ZIface.zlength. Channel.buffers_apart.
  - intros s r Post.
    change (post s r) in Post.
    destruct r as [[[[[next zr] hd] d] st] ms].
    unfold post, zi_hook_post_e in Post.
    cbn beta iota zeta in Post. Operation.expose_memory Post ms.
    Channel.initialized.
Defined.

Theorem lift : inflate_stmtU_e rep hrep hfp -> contract image.
Proof.
  intro H. apply Ports.lift. intros i V. change (pre i) in V.
  unfold inflate_stmtU_e in H. apply_premises H V.
Qed.

Theorem lower : contract image -> inflate_stmtU_e rep hrep hfp.
Proof.
  intro H. intros until junk.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Ports.lower (ports image) model H (pack d st LB LBL HA rs lo ab pv errv
        (locate (args ist z inb out_cap flush hd) inp outp hp junk)) facts))).
Qed.
End Direct.
