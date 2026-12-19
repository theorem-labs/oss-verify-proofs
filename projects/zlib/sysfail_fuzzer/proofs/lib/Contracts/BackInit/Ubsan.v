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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import AddrUS DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZiStmtDU ZiStmt2DU ZiStmt2DUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Agreement Project.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Callbacks Require Direct.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState FP Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import zib_libDUSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.BackInit Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Back Require ABI.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Direct.
Import ListNotations.
Open Scope Z_scope.

Section Direct.
Context {rc : runConstT}.

#[local] Abbreviation entry := (@site (request * Z)).
Definition input (s : entry) := fst (argument s).
Definition window (s : entry) := snd (argument s).
Definition pre (s : entry) :=
  let r := regs s in let d := initial_world s in let st := process s in
  let LB := blocks s in let LBL := owned s in let m := mem r in
  let ra := x1 r in let sp := x2 r in let tp := x4 r in let errv := err s in
  let lo := low s in let ab := aux s in let pv := ptr s in
  let status := fc r in let wb := input s in let w := window s in
  RHEAP st (LB ++ LBL) m /\ Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried /\
  lbl_rel (d_blocks d) LBL /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d /\
  rw_cells psegsUS m RERRNO [C4 errv] /\ rauxv_ok m ab /\ mem_inv psegsUS m /\
  stk psegsUS m lo (bv_unsigned sp) /\ ATOP <= lo /\ lo + ZiStmtDU.ZI_STACK_U <= bv_unsigned sp /\ bv_unsigned sp <= ab /\ ab <= 2^47 /\
  bv_unsigned sp mod 16 = 0 /\ tp = Z_to_bv 64 RATP /\ bv_unsigned ra mod 2 = 0 /\ frm0 status /\
  0 <= d_sched32 d < 2^32 /\ 0 <= d_alloc_n d /\ d_alloc_n d + ZiStmtDU.ZI_TICKS < 2^31 /\ Forall (fun b => 0 <= b < 256) (d_cfg d) /\
  ids_ok (d_blocks d) (d_alloc_n d) /\
  rw_cells psegsUS m pv ZiStmtDU.fresh_zstream_cells' /\ pv mod 8 = 0 /\ 0 < pv /\ pv + ZiStmtDU.ZSTRM_SIZE' <= 2^64 /\
  bv_unsigned sp <= pv /\ pv + ZiStmtDU.ZSTRM_SIZE' <= ab /\
  0 < w < 2^64 /\ 8 <= wb <= 15.

Definition clients (s : entry) := rclient_addr (blocks s ++ owned s) (bv_unsigned (x2 (regs s))).
Definition writes (s : entry) := zbiX (ptr s).

Definition post (s : entry) (out : @response result) :=
  let '((((os, z1), rcv), d'), st', ms') := out in
  let w := window s in
  let r := regs s in let d := initial_world s in let st := process s in
  let LB := blocks s in let LBL := owned s in let m := mem r in
  let ra := x1 r in let sp := x2 r in let tp := x4 r in let errv := err s in
  let lo := low s in let ab := aux s in let pv := ptr s in
  let gp := x3 r in let s0 := x8 r in let s1 := x9 r in
  let s2 := x18 r in let s3 := x19 r in let s4 := x20 r in let s5 := x21 r in let s6 := x22 r in
  let s7 := x23 r in let s8 := x24 r in let s9 := x25 r in let s10 := x26 r in let s11 := x27 r in
  exists (t0' t1' t2' a1 a2 a3 a4 a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : heap)
       (nb : list (N * (bptr * Z))) (NL : list block),
  ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1 a2 a3 a4 a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
           FR' (ret_pc ra) fc' None m' (seg_rom psegsUS)
  /\ frm0 fc'
  /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
  /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZiStmtDU.ZI_TICKS
  /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
  /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried /\ ps_so st' = ps_so st
  /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d'
  /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp) /\ rw_cells psegsUS m' RERRNO [C4 errv] /\ rauxv_ok m' ab
  /\ rpres (LB ++ LBL) (bv_unsigned sp) (zbiX pv) m m'
  /\ -2^31 <= rcv < 2^31
  /\ match os with
     | Some ist => rcv = Z_OK /\ Permutation (map fst nb) (inf_blks ist) /\ 0 < is_wsize ist <= WIN_U
                   /\ is_wnext ist = 0 /\ is_sane ist = 1
                   /\ exists (S : Z) (j1 j2 : list byte),
                        ZRepU.grant_at (bmap (nb ++ d_blocks d) (NL ++ LBL)) (is_self_blk ist) S ISTATE_SIZE
                        /\ rw_cells psegsUS m' pv (zstrm_back_cells j1 S j2)
                        /\ brep_infU m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) S w ist
     | None => rcv <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegsUS m' pv ZiStmtDU.fresh_zstream_cells'
     end.

Definition start (s : entry) :=
  ABI.start (seg_rom psegsUS) (regs s) (Z_to_bv 64 U_INFLATEBACKINIT_)
    (Z_to_bv 64 (ptr s)) (Z_to_bv 64 (input s)) (Z_to_bv 64 (window s))
    (Z_to_bv 64 ZiStmtDU.U_ZLIB_VERSION_STR') (Z_to_bv 64 ZiStmtDU.ZSTRM_SIZE').
Definition scratch (s : entry) := Preserve.footprint (clients s) (writes s).
Lemma preserve : forall s r, post s r -> modifies (scratch s) (mem (regs s)) (ms_mem (snd r)).
Proof.
  intros s [[[[[next z1] zr] d] st] ms] Post. unfold post in Post.
  cbn beta iota zeta in Post.
  Operation.expose_memory Post ms. Callbacks.Direct.frame_client.
Qed.

Definition concrete := Direct.image psegsUS start scratch pre post preserve.
Definition image : layout := Project.image fst concrete.
Definition semantics : Agreement.interpreter image :=
  Project.semantics fst concrete (Direct.semantics psegsUS start scratch pre post preserve).

#[local] Abbreviation native := ((inflateBackInit_stmtSU brep_infU)).

Theorem lift : native -> contract image.
Proof.
  intro H. apply Hooked.lift. intros i V.
  unfold native in H. apply_premises H V.
Qed.

Theorem lower : contract image -> native.
Proof.
  intro H. intros until errv.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Hooked.lower _ _ H
        (pack d st LB LBL (fun _ => None) rs lo ab pv errv (wb, w))
        facts))).
Qed.
End Direct.
