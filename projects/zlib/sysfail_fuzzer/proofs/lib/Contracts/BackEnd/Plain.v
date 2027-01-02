(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import AddrPS DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import ZiStmtDP ZiStmt2DP ZiStmt2DPE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Agreement Project.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Callbacks Require Direct.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState FP Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require HookP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import zib_libDPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.BackEnd Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Direct.
Import ListNotations.
Open Scope Z_scope.

Section Direct.
Context {rc : runConstT}.

Record details := info { state_addr : Z; prefix : list byte; suffix : list byte; released : block }.
#[local] Abbreviation entry := (@site (request * details)).
Definition input (s : entry) := fst (argument s).
Definition pre (s : entry) :=
  let r := regs s in let d := initial_world s in let st := process s in
  let LB := blocks s in let LBL := owned s in let m := mem r in
  let ra := x1 r in let sp := x2 r in let tp := x4 r in let errv := err s in
  let lo := low s in let ab := aux s in let pv := ptr s in
  let status := fc r in let ist := fst (input s) in let i := snd (argument s) in
  let blk := released i in let S := state_addr i in let j1 := prefix i in let j2 := suffix i in
  RHEAP st (LB ++ LBL) m /\ Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried /\
  lbl_rel (d_blocks d) LBL /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m d /\
  rw_cells psegsS m RERRNO [C4 errv] /\ rauxv_ok m ab /\ mem_inv psegsS m /\
  stk psegsS m lo (bv_unsigned sp) /\ ATOP <= lo /\ lo + ZiStmtDP.ZI_STACK_P <= bv_unsigned sp /\ bv_unsigned sp <= ab /\ ab <= 2^47 /\
  bv_unsigned sp mod 16 = 0 /\ tp = Z_to_bv 64 RATP /\ bv_unsigned ra mod 2 = 0 /\ frm0 status /\
  bmap (d_blocks d) LBL (is_self_blk ist) = Some blk /\ S = blk_addr blk + HookP.HOOK_HDR /\
  rw_cells psegsS m pv (zstrm_back_cells j1 S j2) /\ pv mod 8 = 0 /\ 0 < pv /\ pv + ZiStmtDP.ZSTRM_SIZE' <= 2^64 /\
  bv_unsigned sp <= pv /\ pv + ZiStmtDP.ZSTRM_SIZE' <= ab.

Definition clients (s : entry) :=
  rclient_addr (blocks s ++ lb_remove (blk_id (released (snd (argument s)))) (owned s))
    (bv_unsigned (x2 (regs s))).
Definition writes (s : entry) := fp_strm (ptr s).

Definition post (s : entry) (out : @response result) :=
  let '(((_, rcv), d'), st', ms') := out in let r := regs s in
  let FR := fr r in let ist := fst (input s) in let i := snd (argument s) in
  let blk := released i in let j1 := prefix i in let j2 := suffix i in
  let r := regs s in let d := initial_world s in let st := process s in
  let LB := blocks s in let LBL := owned s in let m := mem r in
  let ra := x1 r in let sp := x2 r in let tp := x4 r in let errv := err s in
  let lo := low s in let ab := aux s in let pv := ptr s in
  let gp := x3 r in let s0 := x8 r in let s1 := x9 r in
  let s2 := x18 r in let s3 := x19 r in let s4 := x20 r in let s5 := x21 r in let s6 := x22 r in
  let s7 := x23 r in let s8 := x24 r in let s9 := x25 r in let s10 := x26 r in let s11 := x27 r in
  exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32) (m' : heap),
  ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           FR (ret_pc ra) fc' None m' (seg_rom psegsS)
  /\ frm0 fc' /\ rcv = Z_OK
  /\ d' = sd_blocks d (blk_remove (is_self_blk ist) (d_blocks d))
  /\ lbl_rel (blk_remove (is_self_blk ist) (d_blocks d)) (lb_remove (blk_id blk) LBL)
  /\ RHEAP st' (LB ++ lb_remove (blk_id blk) LBL) m' /\
  Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried /\ ps_so st' = ps_so st
  /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d'
  /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 errv] /\ rauxv_ok m' ab
  /\ rw_cells psegsS m' pv (zstrm_back_cells j1 0 j2)
  /\ rpres (LB ++ lb_remove (blk_id blk) LBL) (bv_unsigned sp) (fp_strm pv) m m'.

Definition start (s : entry) :=
  at_pc (seg_rom psegsS) (regs s) (Z_to_bv 64 P_INFLATEBACKEND) (Z_to_bv 64 (ptr s)).
Definition scratch (s : entry) := Preserve.footprint (clients s) (writes s).
Lemma preserve : forall s r, post s r -> modifies (scratch s) (mem (regs s)) (ms_mem (snd r)).
Proof.
  intros s [[[[next zr] d] st] ms] Post. unfold post in Post.
  cbn beta iota zeta in Post.
  Operation.expose_memory Post ms. Callbacks.Direct.frame_client.
Qed.

Definition concrete := Direct.image psegsS start scratch pre post preserve.
Definition image : layout := Project.image fst concrete.
Definition semantics : Agreement.interpreter image :=
  Project.semantics fst concrete (Direct.semantics psegsS start scratch pre post preserve).

#[local] Abbreviation native := (inflateBackEnd_stmtS).

Theorem lift : native -> contract image.
Proof.
  intro H. apply Hooked.lift. intros i V.
  unfold native in H. apply_premises H V.
Qed.

Theorem lower : contract image -> native.
Proof.
  intro H. intros until blk.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Hooked.lower _ _ H
        (pack d st LB LBL (fun _ => None) rs lo ab pv errv ((ist, z), info S j1 j2 blk))
        facts))).
Qed.
End Direct.
