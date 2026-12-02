(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require CatExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp Require ShadowKitA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition A_KEEPW : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.f_keep.
Definition A_KEEP_RET1 : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.f_keep + 0x48)).      
Definition A_KEEP_RET2 : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.f_keep + 0x5c)).      
Definition A_DSL_ZALLOC' : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.f_dsl_zalloc.
Definition A_DSL_HPUT' : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.f_dsl_hput.
Definition KEEP_MAXA : Z := 8192.

 
Definition keep_nA (n : Z) : Z := Z.min n KEEP_MAXA.
Lemma keep_nA_range : forall n, 0 < n -> 0 < keep_nA n <= 8192.
Proof. intros n H. unfold keep_nA, KEEP_MAXA. lia. Qed.

 
Lemma rw_cells_agreeK : forall (m m' : word -> option byte) A cs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m A cs ->
  (forall a, A <= a < A + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_size cs) -> m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a)) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m' A cs.
Proof.
  intros m m' A cs [[Hwf (H0 & H1 & HB)] HW] EQ. pose proof (cells_bytes_length cs Hwf) as CL.
  split; [split; [exact Hwf|]|].
  - split; [exact H0|]. split; [exact H1|]. intros i Hi. rewrite <- (HB i Hi). unfold mrd.
    rewrite EQ by (rewrite CL in Hi; lia). reflexivity.
  - destruct HW as (W0 & W1 & WW). split; [exact W0|]. split; [exact W1|]. intros i Hi.
    assert (E : m' (Mem.wa (A + i)) = m (Mem.wa (A + i))) by (apply EQ; lia).
    specialize (WW i Hi). unfold wview in *. rewrite E. exact WW.
Qed.

 
Lemma stk_growK : forall (m m' : word -> option byte) a b, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m a b ->
  (forall x, m x <> None -> m' x <> None) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m' a b.
Proof.
  intros m m' a b (H1 & H2 & H) GR. split; [exact H1|]. split; [exact H2|].
  intros x Hx. destruct (H x Hx) as [W (c & Hc)]. split.
  - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.ShadowKitA.wmono_grow psegs _ _ GR). exact W.
  - revert Hc. unfold mrd.
    lazymatch goal with |- context [m ?y] => destruct (m y) eqn:E; destruct (m' y) eqn:E' end; intros Hc.
    all: try (eexists; reflexivity).
    + exfalso. apply (GR _ ltac:(rewrite E; discriminate)). exact E'.
    + exists c. exact Hc.
Qed.

 
Lemma stk_mappedK : forall (m : word -> option byte) a b, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m a b -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.AddrAU.img_hi <= a ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m a (b - a).
Proof.
  intros m a b (H0 & H1 & H) HI x Hx. pose proof (bv_unsigned_in_range 64 x) as XR.
  destruct (H (bv_unsigned x) ltac:(lia)) as [_ (c & Hc)].
  assert (Ex : Mem.wa (bv_unsigned x) = x) by (apply bv_eq; rewrite Mem.wa_unsigned by lia; reflexivity).
  rewrite Ex in Hc. rewrite ref_mrd_overlay in Hc by lia. rewrite Hc. discriminate.
Qed.

 
Lemma keep_win_shK : forall sp, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO + 48 + 4096 <= sp -> sp <= 2 ^ 47 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.shadow_of (sp + -48 - 4096) + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.ShadowA.nshz (sp + -48 - 4096) 4096) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO.
Proof.
  intros sp H1 H2.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_minvA.shadow_of_div,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by (unfold HIGHMEM_LO in *; lia).
  unfold SHB, HIGHMEM_LO in *. Z.div_mod_to_equations. lia.
Qed.

Section KeepA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variables (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint)
            (x1 x3 x4 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
            (F : bvmap 5 word) (fc : bv 32) (sp vA kind p n lo : Z).
  Hypothesis HvA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.zu64 vA.
  Hypothesis HK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.zu64 kind.
  Hypothesis Hp : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.zu64 p.
  Hypothesis Hn : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmCells.zu64 n.
  Hypothesis LO : lo + 48 <= sp.
  Hypothesis SPH : sp <= 2^64.
  Hypothesis FSTK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG lo (sp - lo).

   
  Definition keep_frameA (m : word -> option byte) : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.DAUImg.psegs m (sp + -48) [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x20; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x19; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x18; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x9; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x8; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C8 x1].
End KeepA.
