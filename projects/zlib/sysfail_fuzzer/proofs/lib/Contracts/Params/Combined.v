(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Write Resource Factor Channel Window.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateHdrpDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Step FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdParamsStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdDeflRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA DeflPremA TreesApiF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowWrA ArmStmtSAU RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA StackA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Backend Intervals.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Import DeflateCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Params Require Conditions.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Params Require Import Spec.
Import ListNotations.
Open Scope Z_scope.

Section ChangeSettings.
Context {rc : runConstT}.
#[local] Abbreviation block := (AsanCtrl.aptr * Z * Z)%type.
#[local] Abbreviation rep := ZdRepA.srep_defA.
Variable AI : AMalloc_iface.AMallocIface.
#[local] Abbreviation table := ZtRepA.trepA.
#[local] Abbreviation cursors := ZdDeflRepA.zs_cursorsA.
#[local] Abbreviation native := (deflateParams_stmtA AI).

Record entry := invoke {
  base : site;
  arena : ABase.alayout; allocator : AsanCtrl.astate; live : list ABase.ablock;
  regions : list block; world : DslZlibS.zt;
  requested : Z; mode : Z; dest : Z; size : Z; padding : list byte
}.
Definition lookup i := DslZlib.hd_lookup (DslZlibS.zt_heads (world i)) (ds_gzhead (state (base i))).
Definition logical i :=
  let s := base i in
  args (lookup i) (state s) (DeflateCombined.stream s) (size i) (requested i) (mode i).

Definition pre i :=
  let s := base i in
  let L := owners s in let HA := handles s in let LA := regions i in let t := world i in
  let r := regs s in let m := mem r in let sp := x2 r in let ra := x1 r in
  let lo := low s in let pv := ptr s in let outp := dest i in let out_cap := size i in
  let ds := state s in
  let AL := arena i in let RNG := range s in let LBk := live i in
  rep m L HA pv (DeflateCombined.stream s) ds /\ table m t LA HA /\
  ZdStmtA.zd_preA m lo sp ra (fc r) PARAMS_STACK_A /\
  ZdStmtA.stk_apartA L pv ds lo sp /\
  ZdStmtA.zd_fpA RNG m L pv ds sp PARAMS_STACK_A /\
  DeflPremA.dcfg_okA m /\
  cursors m pv 0 0 outp out_cap /\
  rw_cells psegsAUS m outp [CB (Z.to_nat out_cap) (padding i)] /\
  0 <= out_cap < 2^31 /\
  0 < outp /\
  AddrAUS.img_hi <= outp /\
  (outp + out_cap <= lo \/ bv_unsigned sp <= outp) /\
  amem_rng outp (Z.max 1 out_cap) /\
  (forall a, outp - 1 <= a < outp + out_cap -> ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA L (LibRepA.def_blksA ds) a) /\
  ZdStmtA.slice_okA RNG m outp (Z.max 1 out_cap) /\
  Conditions.change (logical i) (
    (forall m' : heap, munch (ZdStmtA.strm_ivlsA L pv ds ++ [(outp - 1, outp + out_cap); (lo, bv_unsigned sp)]) m
        m' -> wmono psegsAUS m m' -> table m' t LA HA) /\
    DeflateHdrpDef.HDRP (lookup i) ds /\
    Conditions.header_ready (logical i) /\
    (forall blk, In blk LA -> ZdStmtA.slice_okA RNG m (snd (fst blk)) (snd blk)) /\
    AMalloc_iface.AHEAP AI AL RNG (allocator i) LBk m /\
    (forall b, In b LBk -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b)) /\
    AFake_iface.afake_rng AL RNG /\
    amem_rng (ABase.al_fake AL) AFake_iface.FAKESZ /\
    ABase.al_fake AL mod 8 = 0 /\
    bv_unsigned sp <= ABase.al_top AL /\
    ATOP + 4096 <= lo /\
    x4 r = Z_to_bv 64 RTlsA.RATP_A /\
    rng RNG lo (ABase.al_top AL - lo) /\
    rng RNG (shadow_of lo) (shadow_of (ABase.al_top AL) - shadow_of lo) /\
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) /\
    rng RNG (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo) /\
    ShadowWrA.stk_shw psegsAUS m (bv_unsigned sp) PARAMS_STACK_A /\
    TreesApiF6a.trees_tab_shz m /\
    Ck6aStmt.ck_tabs_shz0 m /\
    (exists b, In b LBk /\ ABase.ab_addr b <= pv /\ pv + 112 <= ABase.ab_addr b + ABase.ab_size b) /\
    (forall b blk, In b (LibRepA.def_blksA ds) -> L b = Some blk -> In (ArmStmtSAU.to_ablock blk) LBk) /\
    fake_apartA AL pv 112 /\
    (forall b blk, In b (LibRepA.def_blksA ds) -> L b = Some blk -> fake_apartA AL (snd (fst blk)) (snd blk)) /\
    (out_cap = 0 \/ exists b, In b LBk /\ ABase.ab_addr b <= outp /\ outp + out_cap <= ABase.ab_addr b + ABase.ab_size b) /\
    (forall a, outp - 1 <= a < outp + out_cap -> ~ MemRel.in_franges (FrameA.fake_out AL) a) /\
    (forall blk, In blk LA -> In (ArmStmtSAU.to_ablock blk) LBk) /\
    (forall blk, In blk LA -> fake_apartA AL (snd (fst blk)) (snd blk)) /\
    (ds_gzhead ds <> 0 -> In (ds_gzhead ds) (map fst (DslZlibS.zt_heads t)))).

Definition start i := Backend.start2 backend AddrAUS.f_deflateParams (base i) (requested i) (mode i).
Definition outputs i :=
  let s := base i in
  blocks s ++ [(dest i, dest i + size i)] ++ fake_ivlsA (arena i).
Definition footprint_of i := let s := base i in outputs i ++ [(low s, bv_unsigned (x2 (regs s)))].

Definition post i (out : result) ms :=
  let s := base i in
  let r := regs s in let '(next, zr) := out in
  ZdStmtA.zd_retA (fr r) (x1 r) (x2 r) (x3 r) (x4 r) (x8 r) (x9 r)
    (x18 r) (x19 r) (x20 r) (x21 r) (x22 r) (x23 r) (x24 r) (x25 r) (x26 r) (x27 r)
    (low s) (outputs i)
    PARAMS_STACK_A
    (mem r) (zr_rc zr)
    (fun m => rep m (owners s) (handles s) (ptr s) (zr_strm zr) next /\
      cursors m (ptr s) 0 0 (dest i + zlength (zr_output zr)) (size i - zlength (zr_output zr)) /\
      (exists tail, rw_cells psegsAUS m (dest i) [CB (length (zr_output zr)) (Stdio.to_bytes (zr_output zr));
        CB (Z.to_nat (size i - zlength (zr_output zr))) tail]) /\
      zlength (zr_output zr) <= size i /\ Forall (fun x => 0 <= x < 256) (zr_output zr) /\
      DeflateHdrpDef.HDRP (lookup i) next
      /\ AMalloc_iface.AHEAP AI (arena i) (range s) (allocator i) (live i) m
      /\ FrameA.fk_keep_out (strm_rngsA (owners s) (ptr s) (state s) ++ [(dest i, size i)])
           (live i) (mem r) m
    ) ms.

Definition abi : Operation.layout input result.
Proof.
  refine (Backend.bind backend base logical start
    (fun i => Intervals.covered (footprint_of i)) pre post _).
  intros s [next zr] ms Post. unfold post, ZdStmtA.zd_retA in Post. cbn beta iota zeta in Post.
  Operation.expose_memory Post ms. apply Intervals.preserve. assumption.
Defined.

Definition image : layout.
Proof.
  refine (Write.bind input result abi
    (fun i => Resource.Build_resource (Channel.space psegsAUS (dest i) (size i) (padding i))
      (Window.grant psegsAUS (range (base i)) (dest i) (Z.max 1 (size i))))
    (fun i r => Channel.prefix psegsAUS (dest i) (size i) (zr_output (snd r))) _ _ (fun _ _ _ h => h)).
  - intro i. Channel.resources pre i.
    lazymatch goal with
    | |- Factor.factor ?P _ =>
      let f := constr:(ltac:(Factor.gather) : Factor.factor P
        (rw_cells psegsAUS (mem (regs (base i))) (dest i) [CB (Z.to_nat (size i)) (padding i)] /\
         ZdStmtA.slice_okA (range (base i)) (mem (regs (base i))) (dest i) (Z.max 1 (size i)))) in exact f
    end.
  - intros i [next zr] ms Post. change (post i (next, zr) ms) in Post.
    unfold post, ZdStmtA.zd_retA in Post. cbn beta iota zeta in Post.
    Operation.expose_memory Post ms. Channel.initialized.
Defined.

Theorem lift : native -> contract image.
Proof.
  intro H. apply Write.lift. intros s V.
  unfold deflateParams_stmtA in H. apply_premises H V.
Qed.

Theorem lower : contract image -> native.
Proof.
  intro H. intros until junk.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Write.lower _ _ H
        (invoke (pack RNG L HA rs lo pv z ds) AL st LBk LA t level strategy outp out_cap junk) facts))).
Qed.
End ChangeSettings.
