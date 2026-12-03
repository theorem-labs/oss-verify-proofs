(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysStateBody DslZlibS ZHooksS GzqM.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

Section GzLeaf.
   
  Variable ssegs : list Segment.
  Variables (d_str_oom d_str_empty : Z).

  Definition gz_mode_ok (mode : Z) : bool := (mode =? GZ_READ) || (mode =? GZ_WRITE).

   
  Definition gzeof_val (p mode past : Z) : Z :=
    if p =? 0 then 0 else if mode =? GZ_READ then past else 0.

  

  Definition gzerror_ret (p mode err msg : Z) : Z :=
    if p =? 0 then 0 else if negb (gz_mode_ok mode) then 0
    else if err =? -4 then d_str_oom else if msg =? 0 then d_str_empty else msg.
  Definition gzerror_stores (p mode q : Z) : bool := negb (p =? 0) && gz_mode_ok mode && negb (q =? 0).

   
  Definition gzeof_cells (m : word -> option byte) (p mode past : Z) : Prop :=
    0 < p /\ p + 248 <= 2 ^ 64 /\ gz_s32 mode /\ gz_s32 past /\
    rw_cells ssegs m (p + 24) [C4 (Z_to_bv 64 mode)] /\ rw_cells ssegs m (p + 92) [C4 (Z_to_bv 64 past)].

   
  Definition gzerror_cells (m : word -> option byte) (p mode err msg : Z) : Prop :=
    0 < p /\ p + 248 <= 2 ^ 64 /\ gz_s32 mode /\ gz_s32 err /\ 0 <= msg < 2 ^ 64 /\
    rw_cells ssegs m (p + 24) [C4 (Z_to_bv 64 mode)] /\ rw_cells ssegs m (p + 120) [C4 (Z_to_bv 64 err)] /\
    rw_cells ssegs m (p + 128) [C8 (Z_to_bv 64 msg)].

  

  Definition gztell_val (p mode past pos skip : Z) : Z :=
    if p =? 0 then -1 else if negb (gz_mode_ok mode) then -1 else pos + (if past =? 0 then skip else 0).

   
  Definition gztell_cells (m : word -> option byte) (p mode past pos skip : Z) : Prop :=
    0 < p /\ p + 248 <= 2 ^ 64 /\ gz_s32 mode /\ gz_s32 past /\
    - 2 ^ 63 <= pos < 2 ^ 63 /\ - 2 ^ 63 <= skip < 2 ^ 63 /\
    rw_cells ssegs m (p + 16) [C8 (Z_to_bv 64 pos)] /\ rw_cells ssegs m (p + 24) [C4 (Z_to_bv 64 mode)] /\
    rw_cells ssegs m (p + 92) [C4 (Z_to_bv 64 past)] /\ rw_cells ssegs m (p + 112) [C8 (Z_to_bv 64 skip)].

  

  Definition gzoffset_val (p mode avail r : Z) : Z :=
    if p =? 0 then -1 else if negb (gz_mode_ok mode) then -1
    else if r =? -1 then -1 else if mode =? GZ_READ then r - avail else r.
  Definition gzoffset_calls (p mode : Z) : bool := negb (p =? 0) && gz_mode_ok mode.

   
  Definition gzoffset_cells (m : word -> option byte) (p mode fd avail : Z) : Prop :=
    0 < p /\ p + 248 <= 2 ^ 64 /\ gz_s32 mode /\ gz_s32 fd /\ 0 <= avail < 2 ^ 32 /\
    rw_cells ssegs m (p + 24) [C4 (Z_to_bv 64 mode); C4 (Z_to_bv 64 fd)] /\
    rw_cells ssegs m (p + 144) [C4 (Z_to_bv 64 avail)].

   
  Definition GZOFF_DEPTH : Z := 32.
End GzLeaf.

 
Section GzLift.
  Context {rc : runConstT}.
  Definition gzclearerr_z (g : gzst) : DS -> Monad.M PState (gzst * DS) :=
    ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzqM.gzclearerr_hm hk g).
  Definition gzdirect_z (g : gzst) : DS -> Monad.M PState ((Z * gzst) * DS) :=
    ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzqM.gzdirect_hm hk g).
End GzLift.

 
Lemma sys_lseek_r_range : forall s e fd off wh, - 1 <= fst (fst (SysState.sys_lseek s e fd off wh)) < 2 ^ 63.
Proof.
  intros s e fd off wh. unfold SysState.sys_lseek.
  destruct (SysState.tick s SysState.K_LSEEK) as [en s1].
  destruct (SysState.desc_of s1 fd) as [d|]; cbn [fst]; [| lia].
  cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c eqn:?; cbv iota beta end.
  all: cbn [fst]; try lia.
  all: match goal with H : (SysState.s64 ?x <? 0) = false |- _ =>
         apply Z.ltb_ge in H; pose proof (SysStateBody.s64_range x); lia end.
Qed.
