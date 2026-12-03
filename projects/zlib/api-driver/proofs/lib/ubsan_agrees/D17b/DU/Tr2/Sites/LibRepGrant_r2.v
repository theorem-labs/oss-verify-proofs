(*                              DU TWIN of       's                                (md5         ,         R3,    ,    ,    ;
   module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.LibRepGrant_r2), at       's request (      ). 11-15 source of
   the DP text: w2                          (librepGP); its UBSan twin is the 11-15 A14.v / A_pendG.v librepG. The text is the
   DP file's word for word but for the vocabulary import (D17b/DU/Tr2/ArmStmtP, the r2 UBSan names). Definition only.

         's header of the DP text: the library representation of the creating call sites, held before the head arena block
   (p, A, n) was granted, at the PRE-grant D-state [b] (arm_machP.lr_arena's antecedent). The creating sites (init / copy /
   inflateBackInit_ calls on the fresh head block's payload) take [MemInvPc (librepG librep) hp] at the call. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.   (* mem, block, DS's fields; LAST *)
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
