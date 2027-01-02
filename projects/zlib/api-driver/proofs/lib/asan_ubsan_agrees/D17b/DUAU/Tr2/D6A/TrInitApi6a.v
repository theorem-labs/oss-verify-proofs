(*            (shared C5               , rules                ):                                ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(* unit-d            (ASan trees.c,          ): D6U/TrApi6u's init_block / _tr_init contracts on the dsl ASan image, in
   the footprint form of TrSmallApiF6a (RNG first, the run as mstepsF over RNG, one rng fact per object the run touches).
   BRi6a is D6U's BRi6u over s6a_segs and AddrA's static descriptors: the state as deflateReset hands it to _tr_init,
   its three tree descriptors not yet set. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel DSLayout BitsLib BuildTreeLib TreesRod.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel GenBitlenModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Abbreviation dsR_vals6a := (dsl_vals AddrAU.d_static_l_desc AddrAU.d_static_d_desc AddrAU.d_static_bl_desc).

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* the state's fields with the six descriptor words (dyn_tree / stat_desc of l_desc, d_desc, bl_desc) left open *)
Definition dvals6a (ds : deflate_state) (p : ds_ptrs) (S : Z) (d : Z * Z * Z * Z * Z * Z) : list Z :=
  let '(d1, d2, d3, d4, d5, d6) := d in
  list_upd (list_upd (list_upd (list_upd (list_upd (list_upd (dsR_vals6a ds p S) 37 d1) 39 d2) 40 d3) 42 d4) 43 d5) 45 d6.

Definition BRi6a (F : franges) (mem0 : word -> option byte) (S : Z) (p : ds_ptrs) (PBL : Z)
           (m : word -> option byte) (s : deflate_state) : Prop :=
  (exists d, fields s6a_segs m S dsl_layout (dvals6a s p S d))
  /\ dsl_arrays s6a_segs m S s
  /\ tree_lens s
  /\ cells s6a_segs m (p_pending_buf p) 1 1 PBL (arr_get (ds_pending_buf s))
  /\ arr_len (ds_pending_buf s) = PBL
  /\ agree_out F mem0 m
  /\ mapped m S dsl_SIZE /\ mapped m (p_pending_buf p) PBL
  /\ (forall x, mem0 x <> None -> m x <> None).

Definition TI_CLOB6a : list reg := [10; 11; 12; 13; 14; 15; 16; 17]%bv.
Definition TI_FRAME6a : Z := 16.
(* init_block's frame: 16 bytes and __asan_memset's window below them (also _tr_init's, which tail-calls it) *)
Definition IB_FRAME6a : Z := 16 + Callee6a.AM_STK.
Definition A6A_TR_INIT : Z := AddrAU.f__tr_init.
Definition A6A_INIT_BLOCK : Z := AddrAU.f_init_block.

End FXG.
