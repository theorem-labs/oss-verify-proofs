(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Frame MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateHdrpDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Step FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdDeflW4A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ParamsDeflateHookA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcDeflStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA CalleeF6a DeflKitA6a DeflBlkApiF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdDeflRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameA DeflPremA TreesApiF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowWrA ArmStmtSAU RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA StackA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Backend Intervals.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Import DeflateCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.StreamDeflate Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Channel Ports Factor Window.
Import ListNotations.
Open Scope Z_scope.

Section Pump.
Context {rc : runConstT}.
#[local] Abbreviation block := (AsanCtrl.aptr * Z * Z)%type.
Variable AI : AMalloc_iface.AMallocIface.
Variable hk : ZRepA.hook_kindA.
#[local] Abbreviation native := (ParamsDeflateHookA.deflate_hkGA AI hk).
#[local] Abbreviation table := ZtRepA.trepA.
#[local] Abbreviation rep :=
  (ZdRepA.srep_defA_hz (ZRepA.hka_za hk) (ZRepA.hka_zf hk) (ZRepA.hka_hdr hk)).

Record entry := invoke {
  base : site;
  arena : ABase.alayout; allocator : AsanCtrl.astate; live : list ABase.ablock;
  current : gz_header;
  regions : list block; world : DslZlibS.zt;
  mode : Z; source : Z; dest : Z; size : Z;
  payload : list Z; padding : list byte
}.
Definition logical i :=
  let s := base i in
  args (current i) (state s) (DeflateCombined.stream s) (payload i) (size i) (mode i).

Definition pre i :=
  let s := base i in
  let L := arena i in let RNG := range s in let LBk := live i in let st := allocator i in
  let BL := owners s in let HA := handles s in let LA := regions i in let t := world i in
  let gzh := current i in let tp := x4 (regs s) in
  let r := regs s in let m := mem r in let sp := x2 r in let ra := x1 r in
  let lo := low s in let pv := ptr s in let outp := dest i in let out_cap := size i in
  let ds := state s in let z := DeflateCombined.stream s in let flush := mode i in
  let inp := source i in let inb := payload i in let junk := padding i in
  rep m BL HA pv z ds /\
  gzh = DslZlib.hd_lookup (DslZlibS.zt_heads t) (ds_gzhead ds) /\
  table m t LA HA /\
  (forall m' : heap, munch (ZdStmtA.strm_ivlsA BL pv ds ++ [(outp - 1, outp + out_cap); (lo, bv_unsigned sp)])
      m m' -> wmono psegsAUS m m' -> table m' t LA HA) /\
  DeflateHdrpDef.HDRP gzh ds /\
  (ds_gzhead ds <> 0 -> In (ds_gzhead ds) (map fst (DslZlibS.zt_heads t)) /\ (forall l, GzHeader.gzh_name gzh =
      Some l -> In 0 l) /\ (forall l, GzHeader.gzh_comment gzh = Some l -> In 0 l) /\ (forall l,
      GzHeader.gzh_extra gzh = Some l -> Z.land (GzHeader.gzh_extra_len gzh) 65535 <= zlength l)) /\
  (forall blk, In blk LA -> ZdStmtA.slice_okA RNG m (snd (fst blk)) (snd blk)) /\
  (forall blk, In blk LA -> In (ArmStmtSAU.to_ablock blk) LBk) /\
  Forall (fun blk => snd (fst blk) + snd blk <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= snd
      (fst blk)) LA /\
  (forall b blk, In b (LibRepA.def_blksA ds) -> BL b = Some blk -> In (ArmStmtSAU.to_ablock blk) LBk) /\
  (exists b, In b LBk /\ ABase.ab_addr b <= pv /\ pv + 112 <= ABase.ab_addr b + ABase.ab_size b) /\
  AMalloc_iface.AHEAP AI L RNG st LBk m /\
  (forall b, In b LBk -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b)) /\
  AFake_iface.afake_rng L RNG /\
  amem_rng (ABase.al_fake L) AFake_iface.FAKESZ /\
  ABase.al_fake L mod 8 = 0 /\
  Mem.mem_inv psegsAUS m /\
  RtCellsA.rt_cellsA m /\
  stk psegsAUS m lo (bv_unsigned sp) /\
  ATOP + 4096 <= lo /\
  lo + ZcDeflStmtA.DEFL_STACK_A <= bv_unsigned sp /\
  bv_unsigned sp <= ABase.al_top L /\
  bv_unsigned sp mod 16 = 0 /\
  stk_shz0 psegsAUS m (bv_unsigned sp) ZcDeflStmtA.DEFL_STACK_A /\
  ShadowWrA.stk_shw psegsAUS m (bv_unsigned sp) ZcDeflStmtA.DEFL_STACK_A /\
  tp = Z_to_bv 64 RTlsA.RATP_A /\
  bv_unsigned ra mod 2 = 0 /\
  frm0 (fc r) /\
  TreesApiF6a.trees_tab_shz m /\
  DeflPremA.dcfg_okA m /\
  Ck6aStmt.ck_tabs_shz0 m /\
  AddrAUS.img_hi <= pv /\
  pv + 112 <= lo /\
  Forall (fun r => fst r + snd r <= lo \/ bv_unsigned sp <= fst r) (ZcDeflStmtA.strm_rngsA BL pv ds) /\
  ZdDeflRepA.zs_cursorsA m pv inp (zlength inb) outp out_cap /\
  bytes_at psegsAUS m inp (Stdio.to_bytes inb) /\
  Forall (fun b => 0 <= b < 256) inb /\
  zlength inb < 2^31 /\
  rw_cells psegsAUS m outp [CB (Z.to_nat out_cap) junk] /\
  0 <= out_cap < 2^31 /\
  0 <= inp /\
  0 < outp /\
  AddrAUS.img_hi <= outp /\
  inp + zlength inb <= 2^47 /\
  outp + out_cap <= 2^47 /\
  (bv_unsigned sp <= inp - 1 \/ inp + zlength inb <= lo) /\
  (bv_unsigned sp <= outp - 1 \/ outp + out_cap <= lo) /\
  (forall a, outp - 1 <= a < outp + out_cap -> ~ in_franges (ZcDeflStmtA.strm_rngsA BL pv ds) a /\ ~ (inp - 1
      <= a < inp + zlength inb)) /\
  (forall a, outp - 1 <= a < outp + out_cap -> ~ in_franges (FrameA.fake_out L) a) /\
  (0 < zlength inb -> ZdStmtA.slice_okA RNG m inp (zlength inb)) /\
  (0 < out_cap -> ZdStmtA.slice_okA RNG m outp out_cap) /\
  DeflKitA6a.rwin m outp out_cap /\
  CalleeF6a.win_shad_rng RNG outp out_cap /\
  rng RNG outp out_cap /\
  ((inp = 0 /\ zlength inb = 0) \/ (0 < inp /\ AddrAUS.img_hi <= inp - 1 /\ (forall a, inp - 1 <= a < inp +
      zlength inb -> ~ in_franges (ZcDeflStmtA.strm_rngsA BL pv ds) a) /\ (forall a, inp - 1 <= a < inp +
      zlength inb -> ~ in_franges (FrameA.fake_out L) a) /\ DeflKitA6a.rwin m inp (zlength inb) /\
      CalleeF6a.win_shad_rng RNG inp (zlength inb) /\ rng RNG inp (zlength inb))) /\
  ZdStmtA.slice_okA RNG m pv 112 /\
  (out_cap = 0 \/ exists b, In b LBk /\ ABase.ab_addr b <= outp /\ outp + out_cap <= ABase.ab_addr b + ABase.ab_size b) /\
  Forall (fun r => fst r + snd r <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= fst r) (blk_rngsA BL ds) /\
  DeflBlkApiF6a.fake_okA L LBk (pv, 112) /\
  rng RNG lo (ABase.al_top L - lo) /\
  rng RNG (shadow_of lo) (shadow_of (ABase.al_top L) - shadow_of lo) /\
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) /\
  rng RNG (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo) /\
  Z_NO_FLUSH <= flush <= Z_TREES /\
  ZArmsD.dslp_deflate_bad gzh ds (zlength inb) out_cap flush = false.

Definition start i := Backend.start1 backend AddrAUS.f_deflate (base i) (mode i).
Definition touched i :=
  let s := base i in
  let sp := bv_unsigned (x2 (regs s)) in let n := ZcDeflStmtA.DEFL_STACK_A in
  ZcDeflStmtA.strm_rngsA (owners s) (ptr s) (state s)
    ++ [(dest i, size i); (sp - n, n)] ++ FrameA.fake_out (arena i).

Definition post i (out : result) ms :=
  let s := base i in
  let '(next, zr) := out in let r := regs s in
  let L := arena i in let RNG := range s in let LBk := live i in let st := allocator i in
  let BL := owners s in let HA := handles s in let pv := ptr s in let ds := state s in
  let inp := source i in let inb := payload i in let outp := dest i in let out_cap := size i in
  let m := mem r in let lo := low s in let sp := x2 r in
  exists (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (fc' : bv 32) (m' : heap) (junk' : list
      byte), ms = MS (mkR (x1 r) sp (x3 r) (x4 r) t0' t1' t2' (x8 r) (x9 r) (Z_to_bv 64 (zr_rc zr)) a1 a2' a3'
      a4' a5' a6' a7' (x18 r) (x19 r) (x20 r) (x21 r) (x22 r) (x23 r) (x24 r) (x25 r) (x26 r) (x27 r) t3' t4'
      t5' t6') (fr r) (ret_pc (x1 r)) fc' None m' (seg_rom psegsAUS)
    /\ frm0 fc'
    /\ -2^31 <= zr_rc zr < 2^31
    /\ agree_out (touched i) m m'
    /\ FrameA.fk_keep_out (ZcDeflStmtA.strm_rngsA BL pv ds ++ [(outp, out_cap)]) LBk m m'
    /\ (forall x : word, m x <> None -> m' x <> None)
    /\ Mem.mem_inv psegsAUS m'
    /\ RtCellsA.rt_cellsA m'
    /\ stk psegsAUS m' lo (bv_unsigned sp)
    /\ stk_shz0 psegsAUS m' (bv_unsigned sp) ZcDeflStmtA.DEFL_STACK_A
    /\ AMalloc_iface.AHEAP AI L RNG st LBk m'
    /\ TreesApiF6a.trees_tab_shz m'
    /\ DeflPremA.dcfg_okA m'
    /\ Ck6aStmt.ck_tabs_shz0 m'
    /\ rep m' BL HA pv (zr_strm zr) next
    /\ ds_gzhead next = ds_gzhead ds
    /\ DeflateHdrpDef.HDRP (current i) next
    /\ ZdDeflRepA.zs_cursorsA m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr) (outp + zlength
      (zr_output zr)) (out_cap - zlength (zr_output zr))
    /\ rw_cells psegsAUS m' outp [CB (length (zr_output zr)) (Stdio.to_bytes (zr_output zr)); CB (Z.to_nat
      (out_cap - zlength (zr_output zr))) junk']
    /\ 0 <= zr_consumed zr <= zlength inb
    /\ zlength (zr_output zr) <= out_cap
    /\ Forall (fun b => 0 <= b < 256) (zr_output zr).

Definition abi : Operation.layout input result.
Proof.
  refine (Backend.bind backend base logical start
    (fun i a => in_franges (touched i) (bv_unsigned a)) pre post _).
  intros i [next zr] ms Post. unfold post in Post. cbn beta iota zeta in Post.
  Operation.expose_memory Post ms. unfold modifies. assumption.
Defined.

Definition image : layout.
Proof.
  refine (Channel.Build_layout bytes capacity (Ports.operation abi model) psegsAUS
    (source) (dest) (padding)
    (fun s => Channel.positive (zlength (payload s))
      (Window.grant psegsAUS (range (base s)) (source s) (zlength (payload s))))
    (fun s => Channel.positive (size s)
      (Window.grant psegsAUS (range (base s)) (dest s) (size s)))
    (fun s _ => zr_output (snd (model (logical s)))) _ _).
  - intro s. cbn beta zeta. Channel.resources pre s.
    Channel.extract psegsAUS (mem (regs (base s))) (source s) (payload s)
      (dest s) (size s) (padding s)
      ((0 < (zlength (payload s)) -> ZdStmtA.slice_okA (range (base s)) (mem (regs (base s))) (source s) (zlength (payload s))) /\
       (0 < (size s) -> ZdStmtA.slice_okA (range (base s)) (mem (regs (base s))) (dest s) (size s))).
    unfold ZIface.zlength. Channel.buffers_apart.
  - intros s ms Post.
    change (post s (model (logical s)) ms) in Post.
    change (holds (Channel.prefix psegsAUS (dest s) (size s) (zr_output (snd (model (logical s))))) (ms_mem ms)).
    destruct (model (logical s)) as [next zr].
    unfold post in Post.
    cbn beta iota zeta in Post. Operation.expose_memory Post ms.
    Channel.initialized.
Defined.

Theorem lift : native -> contract image.
Proof.
  intro H. apply Ports.lift. intros i V. change (pre i) in V.
  unfold ParamsDeflateHookA.deflate_hkGA in H. apply_premises H V.
Qed.

Theorem lower : contract image -> native.
Proof.
  intro H. intros until junk.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Ports.lower (ports image) model H
        (invoke (pack RNG BL HA rs lo pv z ds) L st LBk gzh LA t
          flush inp outp out_cap inb junk) facts))).
Qed.
End Pump.
