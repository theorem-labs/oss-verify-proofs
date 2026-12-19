(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Inflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import AddrPS DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMallocE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import ZiStmtDP ZiStmt2DP ZiStmt2DPE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Hooked.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Preserve Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Agreement.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState FP Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZdStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateInit Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Import Direct.
Import ListNotations.
Open Scope Z_scope.

Section Direct.
Context {rc : runConstT}.
Variable rep : heap -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.

#[local] Abbreviation entry := (@site request).
Definition pre (s : entry) :=
  let r := regs s in let d := initial_world s in let st := process s in
  let LB := blocks s in let LBL := owned s in let m := mem r in
  let ra := x1 r in let sp := x2 r in let tp := x4 r in let errv := err s in
  let lo := low s in let ab := aux s in let pv := ptr s in
  RHEAP st (LB ++ LBL) m /\ lbl_rel (d_blocks d) LBL /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m d /\
  rw_cells psegsS m RERRNO [C4 errv] /\ rauxv_ok m ab /\ mem_inv psegsS m /\
  Malloc.c_brk (Malloc.s_ctx (ps_m st))
    <> Malloc.BrkUntried /\
  stk psegsS m lo (bv_unsigned sp) /\ ATOP <= lo /\ lo + ZI_STACK_P <= bv_unsigned sp /\ bv_unsigned sp <= ab /\ ab <= 2^47 /\
  bv_unsigned sp mod 16 = 0 /\ tp = Z_to_bv 64 RATP /\ bv_unsigned ra mod 2 = 0 /\ frm0 (fc r) /\
  0 <= d_sched32 d < 2^32 /\ 0 <= d_alloc_n d /\ d_alloc_n d + ZI_TICKS < 2^31 /\ Forall (fun b => 0 <= b < 256) (d_cfg d) /\
  ids_ok (d_blocks d) (d_alloc_n d) /\
  rw_cells psegsS m pv fresh_zstream_cells' /\ pv mod 8 = 0 /\ 0 < pv /\
  ((exists b, In b (LB ++ LBL) /\ blk_addr b <= pv /\ pv + ZSTRM_SIZE' <= blk_addr b + blk_size b)
   \/ (bv_unsigned sp <= pv /\ pv + ZSTRM_SIZE' <= ab)) /\
  pv + ZSTRM_SIZE' <= ab /\
  match argument s with Default => True | Window w => -2^31 <= w < 2^31 end.

Definition clients (s : entry) := rclient_addr (blocks s ++ owned s) (bv_unsigned (x2 (regs s))).
Definition writes (s : entry) := ziiX (ptr s).

Definition post (s : entry) (out : @response result) :=
  let '(((os, zr), d'), st', ms') := out in let r := regs s in
  let d := initial_world s in let st := process s in let LB := blocks s in let LBL := owned s in
  let HA := handles s in let m := mem r in let ra := x1 r in let sp := x2 r in let tp := x4 r in
  let lo := low s in let ab := aux s in let pv := ptr s in let errv := err s in
  let gp := x3 r in let s0 := x8 r in let s1 := x9 r in
  let s2 := x18 r in let s3 := x19 r in let s4 := x20 r in let s5 := x21 r in let s6 := x22 r in
  let s7 := x23 r in let s8 := x24 r in let s9 := x25 r in let s10 := x26 r in let s11 := x27 r in
  exists (t0' t1' t2' a1 a2 a3 a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : heap)
         (nb : list (N * (bptr * Z))) (NL : list block),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (zr_rc zr)) a1 a2 a3 a4' a5' a6' a7' s2 s3 s4 s5 s6
      s7 s8 s9 s10 s11 t3' t4' t5' t6')
             FR' (ret_pc ra) fc' None m' (seg_rom psegsS)
    /\ Malloc.c_brk (Malloc.s_ctx (ps_m st'))
         <> Malloc.BrkUntried
    /\ frm0 fc'
    /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
    /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + ZI_TICKS
    /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
    /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st
    /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d'
    /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 errv] /\ rauxv_ok m' ab
    /\ rpres (LB ++ LBL) (bv_unsigned sp) (ziiX pv) m m'
    /\ -2^31 <= zr_rc zr < 2^31
    /\ match os with
       | Some ist => zr_rc zr = Z_OK /\ Permutation (map fst nb) (inf_blks ist)
                     /\ rep m' (bmap (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist /\ is_head ist = 0
       | None => zr_rc zr <> Z_OK /\ nb = [] /\ NL = [] /\ rw_cells psegsS m' pv fresh_zstream_cells'
                 /\ exists ma, ZdStmtDP.zmsgP (zs_msg (zr_strm zr)) = Some ma
                              /\ rw_cells psegsS m' (pv + 48) [C8 (Z_to_bv 64 ma)]
       end.

Definition start (s : entry) :=
  let r := regs s in let pv := Z_to_bv 64 (ptr s) in
  let version := Z_to_bv 64 P_ZLIB_VERSION_STR' in let size := Z_to_bv 64 ZSTRM_SIZE' in
  match argument s with
  | Default => at_args (seg_rom psegsS) r (Z_to_bv 64 P_INFLATEINIT_) pv version size (x13 r)
  | Window w => at_args (seg_rom psegsS) r (Z_to_bv 64 P_INFLATEINIT2_) pv (Z_to_bv 64 w) version size
  end.
Definition run (s : entry) := execute (B := result) psegsS s (start s).

Definition scratch (s : entry) := Preserve.footprint (clients s) (writes s).
Lemma preserve : forall s r, post s r -> modifies (scratch s) (mem (regs s)) (ms_mem (snd r)).
Proof.
  intros s [[[[next zr] d] st] ms] Post. unfold post in Post.
  cbn beta iota zeta in Post.
  Operation.expose_memory Post ms. apply Preserve.preserve. intros a B C W.
  match goal with H : PSpPres.rpres _ _ _ _ _ |- _ => exact (proj1 (H a B C W)) end.
Qed.

Definition image : layout := Direct.image psegsS start scratch pre post preserve.
Definition semantics : Agreement.interpreter image :=
  Direct.semantics psegsS start scratch pre post preserve.

Theorem lift : inflateInit__stmtP_e rep -> inflateInit2_stmtP_e rep -> contract image.
Proof.
  intros Init Init2. apply Hooked.lift. intros s (Heap & Rel & Cells & Err & Aux & Inv & Brk & Stack & Floor &
      Room & Top & Bound & Align & Tp & Ra & Fc & Sched & Count & Ticks & Cfg & Ids & Fresh & Al & Pos & Live &
      Limit & Bits).
  change (run s (model (argument s)) (post s)).
  unfold run, start. cbn beta iota zeta in Bits |- *. destruct (argument s) as [|w].
  - eapply Init; [exact Heap| exact Rel| exact Cells| exact Err| exact Aux| exact Inv| exact Brk| exact Stack|
      exact Floor| exact Room| exact Top| exact Bound| exact Align| exact Tp| exact Ra| exact Fc| exact Sched|
      exact Count| exact Ticks| exact Cfg| exact Ids| exact Fresh| exact Al| exact Pos| exact Live| exact
      Limit].
  - eapply Init2; [exact Heap| exact Rel| exact Cells| exact Err| exact Aux| exact Inv| exact Brk| exact Stack|
      exact Floor| exact Room| exact Top| exact Bound| exact Align| exact Tp| exact Ra| exact Fc| exact Sched|
      exact Count| exact Ticks| exact Cfg| exact Ids| exact Fresh| exact Al| exact Pos| exact Live| exact Limit|
      exact Bits].
Qed.

Theorem default : contract image -> inflateInit__stmtP_e rep.
Proof.
  intro H. intros until errv.
  pack_premises_with_true ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Hooked.lower _ _ H
        (pack d st LB LBL HA rs lo ab pv errv Default) facts))).
Qed.

Theorem window : contract image -> inflateInit2_stmtP_e rep.
Proof.
  intro H. intros until errv.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Hooked.lower _ _ H
        (pack d st LB LBL HA rs lo ab pv errv (Window wb)) facts))).
Qed.

End Direct.
