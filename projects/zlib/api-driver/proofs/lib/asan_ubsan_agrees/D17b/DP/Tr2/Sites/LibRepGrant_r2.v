(*                           r2 SHARED DEFINITION librepG, the library representation of the creating call sites (        R3,
      ,    ; module OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites.LibRepGrant_r2 by    ). 11-15           
   D17b/DP/Sp/A_pendGP.v:41 (librepGP: librepPx at the arena list BEFORE dsl_zalloc's grant, the grant = the list's head).
   Over the FREE librep (R1,    , R7) the HA binder goes, and the representation is held at the PRE-grant D-state [b], which
   is exactly arm_machP.lr_arena's antecedent (form agreed with                  and                 ): the arm gets it from
   zinl_grantP / zalloc_siteA's post with b := the entry state (zgrant keeps d_h, d_t, d_blocks), and LR_ARENA turns it into
   [librep m d ps LA LBL] where the ordinary relation is needed. At the concrete instance it is librepGP plus the arena
   equations (LibRepP.lrx_vm needs only d_h, d_t, d_blocks). The creating sites (init / copy / inflateBackInit_ calls on the
   fresh head block's payload) take [MemInvPc (librepG librep) hp] at the call. Definition only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.   (* mem, block, DS's fields; LAST *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(** the representation held before the head arena block (p, A, n) was granted, at the pre-grant D-state b *)
Definition librepG (librep : mem -> DS -> list Z -> list block -> list block -> Prop)
    (m : mem) (d : DS) (ps : list Z) (LA LBL : list block) : Prop :=
  exists (p : bptr) (A : Z) (n : Z) (LA0 : list block) (b : DS),
    LA = (p, A, n) :: LA0 /\ d_arena d = (p, n) :: d_arena b
    /\ d_h d = d_h b /\ d_t d = d_t b /\ d_blocks d = d_blocks b
    /\ librep m b ps LA0 LBL.
