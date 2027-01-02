(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import AddrUS DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Agreement.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState FP Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require ZdRepU ZdEndWalk1U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require Import ZcHkStmtUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateEnd Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Direct.
Import ListNotations.
Open Scope Z_scope.

Section Direct.
Context {rc : runConstT}.

Variable hook : ZRepU.hook_kind.
#[local] Abbreviation entry := (@site request).
Definition input (e : entry) := argument e.
Definition pre (e : entry) :=
  let d := initial_world e in let st := process e in let LB := blocks e in let LBL := owned e in
  let s := fst (input e) in let ab := aux e in let errv := err e in
  let r := regs e in let m := mem r in let ra := x1 r in let sp := x2 r in let tp := x4 r in
  let z := snd (input e) in let lo := low e in let pv := ptr e in
  let HA := handles e in let status := fc r in
  ZdRepU.srep_def_h hook m (LibBlkMap.bmap (d_blocks d) LBL) HA pv z s /\
  RHEAP st (LB ++ LBL) m /\ LibBlkMap.lbl_rel (d_blocks d) LBL /\ List.NoDup (map fst (d_blocks d)) /\
  rw_cells psegsUS m RERRNO [C4 errv] /\ Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried /\ rauxv_ok m ab /\ mem_inv psegsUS m /\
  stk psegsUS m lo (bv_unsigned sp) /\ ATOP <= lo /\ lo + ZdEndWalk1U.DE_STACK_U <= bv_unsigned sp /\ bv_unsigned sp <= ab /\
  ab <= 2^47 /\ tp = Z_to_bv 64 RATP /\ bv_unsigned ra mod 2 = 0 /\ frm0 status /\
  rclient_range (LB ++ LibBlkMap.lrems (ZdEndWalk1U.de_frees s) (d_blocks d) LBL) (bv_unsigned sp) pv ZdStmtDU.ZSTRM_SIZE /\ pv + ZdStmtDU.ZSTRM_SIZE <= ab /\
  (pv + ZdStmtDU.ZSTRM_SIZE <= lo \/ bv_unsigned sp <= pv).

Definition clients e := rclient_addr
  (blocks e ++ LibBlkMap.lrems (ZdEndWalk1U.de_frees (fst (input e)))
    (d_blocks (initial_world e)) (owned e)) (bv_unsigned (x2 (regs e))).
Definition writes (e : entry) a :=
  ptr e + AddrUS.o_z_stream__state <= a < ptr e + AddrUS.o_z_stream__state + 8.

Definition post (e : entry) (out : @response result) :=
  let '((zr, d'), st', ms') := out in
  let d := initial_world e in let st := process e in let LB := blocks e in let LBL := owned e in
  let s := fst (input e) in let ab := aux e in let errv := err e in
  let r := regs e in let m := mem r in let ra := x1 r in let sp := x2 r in let tp := x4 r in
  let z := snd (input e) in let lo := low e in let pv := ptr e in
  let gp := x3 r in let s0 := x8 r in let s1 := x9 r in
  let s2 := x18 r in let s3 := x19 r in let s4 := x20 r in let s5 := x21 r in let s6 := x22 r in
  let s7 := x23 r in let s8 := x24 r in let s9 := x25 r in let s10 := x26 r in let s11 := x27 r in
  exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32) (m' : heap),
  ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1' a2' a3' a4' a5' a6' a7'
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           (fr r) (ret_pc ra) fc' None m' (seg_rom psegsUS)
  /\ Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried
  /\ frm0 fc' /\ zr = zret0 z (if ds_status s =? BUSY_STATE then Z_DATA_ERROR else Z_OK)
  /\ d' = sd_alloc_n (sd_blocks d (LibBlkMap.brems (ZdEndWalk1U.de_frees s) (d_blocks d))) (d_alloc_n d)
  /\ RHEAP st' (LB ++ LibBlkMap.lrems (ZdEndWalk1U.de_frees s) (d_blocks d) LBL) m' /\ ps_so st' = ps_so st
  /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp) /\ rw_cells psegsUS m' RERRNO [C4 errv] /\ rauxv_ok m' ab
  /\ rw_cells psegsUS m' (pv + AddrUS.o_z_stream__state) [C8 (Z_to_bv 64 0)]
  /\ rpres (LB ++ LibBlkMap.lrems (ZdEndWalk1U.de_frees s) (d_blocks d) LBL) (bv_unsigned sp)
       (fun a => pv + AddrUS.o_z_stream__state <= a < pv + AddrUS.o_z_stream__state + 8) m m'.

Definition start (e : entry) :=
  at_pc (seg_rom psegsUS) (regs e) (Z_to_bv 64 AddrUS.f_deflateEnd) (Z_to_bv 64 (ptr e)).
Definition run (s : entry) := execute (B := result) psegsUS s (start s).

Definition scratch (e : entry) := Preserve.footprint (clients e) (writes e).
Lemma preserve : forall s r, post s r -> modifies (scratch s) (mem (regs s)) (ms_mem (snd r)).
Proof.
  intros s [[[zr d] st] ms] Post. unfold post in Post.
  cbn beta iota zeta in Post.
  Operation.expose_memory Post ms. apply Preserve.preserve. intros a B C W.
  match goal with H : USpPres.rpres _ _ _ _ _ |- _ => exact (proj1 (H a B C W)) end.
Qed.

Definition image : layout := Direct.image psegsUS start scratch pre post preserve.
Definition semantics : Agreement.interpreter image :=
  Direct.semantics psegsUS start scratch pre post preserve.

Variable req : Z -> Z -> Z.

Theorem lift : deflateEnd_hkU_e hook req -> contract image.
Proof.
  intros Run. apply Hooked.lift. intros e Valid.
  change (run e (model (input e)) (post e)).
  unfold run, execute, start. rewrite (request_irrelevant _ _ req_fa req).
  unfold deflateEnd_hkU_e in Run. apply_premises Run Valid.
Qed.

Theorem lower : contract image -> deflateEnd_hkU_e hook req.
Proof.
  intro H. intros until pv.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      let e := constr:(pack d st LB LBL HA rs lo ab pv errv (ds, z)) in
      pose proof (Hooked.lower _ _ H e facts) as R;
      change (run e (model (input e)) (post e)) in R;
      unfold run, execute in R; rewrite (request_irrelevant _ _ req_fa req) in R; exact R)).
Qed.
End Direct.
