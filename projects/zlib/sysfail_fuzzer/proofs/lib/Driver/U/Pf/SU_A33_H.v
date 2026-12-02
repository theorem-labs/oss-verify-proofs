(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require LibRepP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section Floor33.
  Context {rc : runConstT}.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep    : mem -> dstate bptr DslZlibS.zt DslZlibS.zobj -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.
  Hypothesis LR_KINDS : LR_KINDS_lawSU gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_BYTES : LR_BYTES_lawSU librep.
  Hypothesis LR_ZSTRM : LR_ZSTRM_lawSU librep.

   
  Lemma arena_floor33 : forall (s : PState) (LB0 LA LBL : list block) (m : mem) (b : block),
      RHEAP s (LB0 ++ LA ++ LBL) m -> In b (lib_arena LA) -> 4096 <= blk_addr b.
  Proof using.
    intros s LB0 LA LBL m b HR Hb. eapply LibRepP.rheap_floor; [exact HR|].
    apply in_or_app; right; apply in_or_app; left.
    unfold lib_arena in Hb. rewrite <- (firstn_skipn (length LA - 3) LA). apply in_or_app; left; exact Hb.
  Qed.

   
  Lemma words_floor33 : forall (s : PState) (LB0 : list block) (m : mem) (d : dstate bptr DslZlibS.zt DslZlibS.zobj)
      (ps : list Z) (LA LBL : list block) (j : N) (o : DslZlibS.zobj),
      librep m d ps LA LBL -> RHEAP s (LB0 ++ LA ++ LBL) m -> (j < 16)%N ->
      h_p (nthN j (d_h d) h_empty) = Some o -> (forall fd, o <> ZO_fd fd) -> 4096 <= nthN j ps 0.
  Proof using LR_BYTES LR_KINDS LR_ZSTRM.
    intros s LB0 m d ps LA LBL j o HL HR Hj Ho NF.
    destruct o as [bs|bs|z ds|z st|g|fd].
    - destruct (LR_BYTES m d ps LA LBL j (ZO_raw bs) bs HL Hj Ho (or_introl eq_refl)) as (_ & _ & p & A & t & IN & EQ & _).
      pose proof (arena_floor33 s LB0 LA LBL m _ HR IN) as FL. unfold blk_addr in FL. cbn [fst snd] in FL. lia.
    - destruct (LR_BYTES m d ps LA LBL j (ZO_zbuf bs) bs HL Hj Ho (or_intror eq_refl)) as (_ & _ & p & A & t & IN & EQ & _).
      pose proof (arena_floor33 s LB0 LA LBL m _ HR IN) as FL. unfold blk_addr in FL. cbn [fst snd] in FL. lia.
    - destruct (LR_ZSTRM m d ps LA LBL j (ZO_def z ds) HL Hj Ho (or_introl (ex_intro _ z (ex_intro _ ds eq_refl))))
        as (p & A & t & IN & EQ & _).
      pose proof (arena_floor33 s LB0 LA LBL m _ HR IN) as FL. unfold blk_addr in FL. cbn [fst snd] in FL. lia.
    - destruct (LR_ZSTRM m d ps LA LBL j (ZO_inf z st) HL Hj Ho (or_intror (ex_intro _ z (ex_intro _ st eq_refl))))
        as (p & A & t & IN & EQ & _).
      pose proof (arena_floor33 s LB0 LA LBL m _ HR IN) as FL. unfold blk_addr in FL. cbn [fst snd] in FL. lia.
    - pose proof (proj1 (proj2 (LR_KINDS m d ps LA LBL HL)) j g Hj Ho) as GH.
      unfold GzStateP.gz_handle_inv, GzStateP.gzrep in GH.
      destruct GH as ((pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 & BI & _) & _).
      unfold GzStateP.blk_is in BI. destruct BI as (k & Lk & Ak & _).
      apply LibBlkMap.bmap_In in Lk.
      assert (FL : 4096 <= blk_addr k).
      { eapply LibRepP.rheap_floor; [exact HR|]. apply in_or_app; right; apply in_or_app; right; exact Lk. }
      lia.
    - exfalso. exact (NF fd eq_refl).
  Qed.

   
  Lemma fd_word_apart33 : forall (s : PState) (LB0 : list block) (m : mem) (d : dstate bptr DslZlibS.zt DslZlibS.zobj)
      (ps : list Z) (LA LBL : list block) (fd : Z),
      librep m d ps LA LBL -> RHEAP s (LB0 ++ LA ++ LBL) m -> fd + 1 < 4096 ->
      forall j, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None ->
        ~ (exists fd', h_p (nthN j (d_h d) h_empty) = Some (ZO_fd fd')) -> nthN j ps 0 <> fd + 1.
  Proof using LR_BYTES LR_KINDS LR_ZSTRM.
    intros s LB0 m d ps LA LBL fd HL HR FB j Hj HN HNF.
    case_eq (h_p (nthN j (d_h d) h_empty)); [intros o E | intros E; exfalso; exact (HN E)].
    assert (NF : forall fd', o <> ZO_fd fd') by (intros fd' EQ; apply HNF; exists fd'; rewrite E, EQ; reflexivity).
    pose proof (words_floor33 s LB0 m d ps LA LBL j o HL HR Hj E NF). lia.
  Qed.
End Floor33.
