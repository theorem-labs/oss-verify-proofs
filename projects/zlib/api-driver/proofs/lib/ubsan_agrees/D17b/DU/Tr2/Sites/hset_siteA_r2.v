(*                              SITE hset_siteA_r2, UBSan (DU) only (        R3,    ,    ,    ; owner of the proof:       , the
   dsl_hset walk). 11-15             UBSan site                     (       , Part D) l.53-70, lemma hset_siteA (its
   [hset_c c i k p n] l.27 written out as its body [VmCells.set_h c (set_nth (N.to_nat i) (mv_h c) (k, p, n))], so that this
   file makes no second constant for it, RULING    ), carried to the r2 UBSan pin: dsl_hset is OUT OF LINE in the r2 UBSan
   target_run (the plain r2 pin inlines it), called by arm 13 at target_run+0x12d4 ([li a1,3 ; mv a2,s1 ; mv a3,s1 ;
   jal dsl_hset], ra target_run+0x12d8) and by other UBSan arms (dsl.c fa6ddf48 l.909, 1017, 1076, 1121, 1189, 1243).
   Module OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites.hset_siteA_r2 (   ).
   r2 code check (symbol + offset, the r2 UBSan pin): dsl_hset+0x0 .. +0x4c is a leaf (no frame): the UBSan alignment test of
   V (dsl_hset+0x0, trap at +0x50) and the pointer-overflow test of &V->h (+0x18), the scan of V->h[0..16) comparing the kind
   word (lw, +0x20) with a1 and the p word (ld, +0x2c) with a2, the two stores of the hit (p at +0x44, n at +0x48), ret. It
   writes only V->h, keeps a1..a4, clobbers a0, a5..a7, t0..t2: the 11-15 contract, address only changed (AddrU.f_dsl_hset).
   dsl_hset updates the FIRST triple (kind, p, _); it is slot i's when no earlier slot of that kind holds the word p (premise
   FIRST: the caller's, from word distinctness of the occupied slots, LibRepDef_r2.LR_WORDS_APART). V-level only: the
   library representation is the caller's. Use as a Section Hypothesis named hset_siteA_r2 : hset_siteA_r2_stmt hp. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.   (* pws *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DState KitFacts VmRep.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

Definition P_DSL_HSET_r2 : Z := AddrU.f_dsl_hset.

Section HsetSiteR2.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  (** THE SITE (A_hset.v l.53-70, hset_siteA) *)
  Definition hset_siteA_r2_stmt : Prop :=
    forall PAY CFG (d : DS) (c : vmc) (i : N) (e' : handle DslZlib.zobj) (vA p n' : Z) (m : word -> option BvBase.byte)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    VAT psegs m vA c -> vm_rel hp PAY CFG d c -> vm_wf d -> vmc_wf c -> vA mod 8 = 0 -> 0 < vA -> vA + VSIZE <= 2^64 -> mem_inv psegs m ->
    (i < 16)%N -> nthN i (pws c) 0 = p -> h_kind (nthN i (d_h d) h_empty) = h_kind e' ->
    (forall j, (j < i)%N -> h_kind (nthN j (d_h d) h_empty) = h_kind e' -> nthN j (pws c) 0 <> p) ->
    h_n e' = n' -> hp (h_p e') p -> 0 <= p < 2^64 -> 0 <= n' < 2^64 -> 0 <= h_kind e' < 2^31 ->
    evt psegs (fun ms' => exists (y5 y6 y7 y10 y15 y16 y17 : word) (m' : word -> option BvBase.byte),
         ms' = MS (mkR x1 x2 x3 x4 y5 y6 y7 x8 x9 y10 (Z_to_bv 64 (h_kind e')) (Z_to_bv 64 p) (Z_to_bv 64 p) (Z_to_bv 64 n') y15 y16 y17
                       x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (ret_pc x1) fc None m' (seg_rom psegs)
         /\ munch [(vA + 192, vA + 576)] m m' /\ wmono psegs m m' /\ mem_inv psegs m'
         /\ VAT psegs m' vA (VmCells.set_h c (set_nth (N.to_nat i) (mv_h c) (h_kind e', p, n')))
         /\ vm_rel hp PAY CFG (sd_h d (set_nthN i (d_h d) e')) (VmCells.set_h c (set_nth (N.to_nat i) (mv_h c) (h_kind e', p, n')))
         /\ vmc_wf (VmCells.set_h c (set_nth (N.to_nat i) (mv_h c) (h_kind e', p, n')))
         /\ pws (VmCells.set_h c (set_nth (N.to_nat i) (mv_h c) (h_kind e', p, n'))) = pws c)
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) (Z_to_bv 64 (h_kind e')) (Z_to_bv 64 p) (Z_to_bv 64 p) (Z_to_bv 64 n')
               x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_DSL_HSET_r2) fc None m (seg_rom psegs)).
End HsetSiteR2.
