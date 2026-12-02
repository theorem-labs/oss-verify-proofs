(*                      (                                   ;                    / route          ): the AU edition of
   the 11-15 Both D17b/Both/DUA/Sp/A_stgGA.v (      unreplayed copy, 0 replay lines), names kept (   ), by the Both route:
   port_r4 +            , retarget_r5 +             (                         ). The route holds because the AU r2
   stage_bytes is EQUAL up to addresses to the 11-15 Both asan-ubsan build's (288 bytes, 72 instructions; its walked callees
   dsl_u8 / dsl_hget / dsl_fill / dsl_take differ only in auipc low halves that resolve to the same symbol + offset;
   __asan_memcpy is the runtime contract asan_memcpy_run6aF). The stale absolute addresses the 11-15 comments kept (an
   older listing) are written as symbol + offset (comments only). *)
(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                              5 border Require(s) re-pointed at the twin's D17b/ texts, 6 line(s) changed; nothing else differs *)
(* s6 (                ), subagent of             ,           ;                   (a copy of g-residue's                 , itself a copy of       's s3g_twin          with Require join / split and the body's whole paths): the MECHANICAL both twin of                  (md5         ): rule 2; no other change. *)
(* reloc14 12b181a88c622f3cf8fb53a211f5dafc *)
(* s6: RE-WALKED on the both listing (stage_bytes + 0x58 .. + 0x84 and + 0xf0, stage_bytes + 0x58 .. stage_bytes + 0x84, stage_bytes + 0xf0,
   B l.90749-     ,      ). THE BOTH CODE: s0 = D, s1 = cap, s2 = V, s3 = kind and then the count (ASan: s0 = cap
   then the count, s1 = D, s3 = the shadow base, kind in a3); dsl_hget's contract is A_hgetAW.dsl_hget_specA (64
   bytes of stack under sp - 48; ASan 16); cap < n: `sd s1,0(sp)` STORES cap into the out slot before the copy
   (ASan did not); cap >= n: `beqz s3` at + 0xf0 goes to the epilogue, else the copy at + 0xf4.
   OLD / NEW row S3 of                                   the entry register file; every premise is the template's. *)
(*         (ASan stage site,           ): stage_bytes' handle path (P_stage's stageP_hget_path):
   (pick 0) n := 0 in the frame's word at sp - 48, p = dsl_hget(V, kind, &n);
   p = 0 -> the filler (A_stgF2A.stg_fillA); else n' = min(n, cap): n' <> 0 -> the copy tail (A_stgCA.stg_copy2A) of
   the handle's first n' bytes [hsrc], n' = 0 -> the epilogue (A_stgCA.stg_epi2A). The result is H_stage.stage_res's
   pick-0 branch. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_u16. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_hget.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require H_stage.   (* fill_src: image-free, already in the cone (ArmKitM1A) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hgetA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hgetAW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_cstrWA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_stgHA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_stgPA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_stgTA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_stgF2A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_stgCA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(** stage_res's pick-0 result from the handle path's record [vc] *)
Definition hget_resS (vc : vmc) (P : list byte) (cap kind : Z) (hsrc : list byte) : list byte * vmc :=
  let v2 := set_pc vc (u8_pc vc) in
  match hget_res vc P kind with
  | Some (_, p, n) => if p =? 0 then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_stage.fill_src v2 P cap else (firstn (Z.to_nat (Z.min n cap)) hsrc, v2)
  | None => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_stage.fill_src v2 P cap
  end.

Section StgGA.
  Context {rc : runConstT}.
  Variables (Q : machine_state -> Prop) (RNG : footprint) (sp lo vA D cap : Z) (v0 : vmc) (P : list byte) (m0 : mem)
            (F : bvmap 5 word) (fc : bv 32) (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word).
  Local Notation KS res := (stgK Q RNG sp lo vA D cap v0 P m0 F fc x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 res).
  Local Notation WS := (stgW sp vA D cap).

  (* the closers of stg_hgetA's exits: every premise is a hypothesis of the proof, an arithmetic fact, or one of them
     with STG_STACK / VSIZE unfolded *)
  Local Ltac stg_close :=
    first [ eassumption | lia | (unfold STG_STACK; eassumption) | (unfold STG_STACK, VSIZE in *; lia) ].
  Local Ltac stg_fill_exit :=
    replace (sp + -48) with (sp - 48) by lia; eapply A_stgF2A.stg_fillA; stg_close.

  Lemma stg_hgetA : forall (vc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (m : mem) (c0 junkc hsrc : list byte) (kind : Z)
      (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 x16 x17 y28 y29 y30 y31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memcpy_run6aF -> KS (hget_resS vc P cap kind hsrc) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.U_u8.u8_pre vA vc P -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog vc = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len vc = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA vc -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v0) P -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 48) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (sp - 48) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 c0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x19; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x18; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x9; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x8; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x1] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m D [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat cap) junkc] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch WS m0 m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m0 m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v0) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m sp OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_stgCA.STG_STACK -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
    0 <= kind < 2^31 ->
    (* the handle the scan hits: its bytes, below the stack, apart from D, with its slice facts *)
    (forall k p n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp.H_hget.hget_res vc P kind = Some (k, p, n) -> p <> 0 ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m p hsrc /\ Z.of_nat (length hsrc) = n /\ 0 <= p /\ p + n <= lo
       /\ (D + cap <= p \/ p + n <= D) /\ (p + n <= vA \/ vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE <= p) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_stgTA.sliceS RNG m p n) ->
    (* placement *)
    0 < cap <= 65535 -> sp mod 16 = 0 -> lo + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_stgCA.STG_STACK <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP <= lo -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_stgCA.STG_STACK <= sp ->
    sp <= 2 ^ 47 -> (sp <= vA \/ vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE <= lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= vA ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v0 <= lo -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v0) -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v0 ->
    0 < D -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= D -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng D cap -> D + cap <= lo ->
    (vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE <= D \/ D + cap <= vA) -> (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v0 <= D \/ D + cap <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v0) ->
    (* the buffer: its slice facts and its shadow's footprint *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_stgTA.sliceS RNG m D cap -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of D) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz D cap)) ->
    (* the footprint *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (sp - lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of lo) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of vA) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v0) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v0)) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v0))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (sp - 48)) x3 x4 y5 y6 y7 (wz D) (wz cap) y10 y11 y12 y13 y14 y15 x16 x17
                              (wz vA) (wz kind) x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                         F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_stgHA.A_STG_HGET) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros until y31. intros AMC K PRE EPG EPL V PB MI ST FR DC MU0 WM0 SHB0 SZV SZP SZS RTC KR HS CAP SP16 LOs LOA HM
      SP47 SEPV RV VIM SEPP RPg PLP D0 DIM DAM DLO SEPVD SEPPD SLD FDS FIMG FST FSTS FV FVS FP FPS.
    pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP).
    rewrite EPL in PL, FEPL. rewrite EPG in PP. rewrite EPG, EPL in SEP.
    unfold STG_STACK in *. unfold A_stgHA.A_STG_HGET.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    (* the frame: the out slot (sp - 48) as one word, and the saved registers *)
    apply (proj1 (Startup_kit.rw_cells_app psegs m (sp - 48) [CB 8 c0] _)) in FR. destruct FR as [FA FS].
    cbn [cells_size csize] in FS. replace (sp - 48 + Z.of_nat 8) with (sp + -40) in FS by lia.
    pose proof (A_cstrWA.rw_cells_CB8_C8A m (sp - 48) c0 FA) as OC. clear FA.
    assert (SZO : shz0 psegs m (sp - 48) 8).
    { unfold stk_shz0 in SZS. apply (ShadowKitA.shz0_sub psegs m (sp - (48 + 4096)) (48 + 4096)); [lia| lia| lia| lia| lia| exact SZS]. }
    replace (sp - 48) with (sp + -48) in * by lia.
    unfold stgW, STG_STACK in MU0.   (* the kit checks every store against each munch fact's list *)
    pose proof (munch_refl [(sp + -48, sp + -40)] m) as MUs. pose proof (wmono_refl psegs m) as WMs.
    assert (BANDs : forall x, SHB <= x < HIGHMEM_LO -> outside [(sp + -48, sp + -40)] x).
    { intros x Hx. cbn [outside]. unfold SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    (* the facts the kit does not carry across a store: hidden, carried by MUs *)
    assert (Vh : id (VAT psegs m vA vc)) by exact V. clear V.
    assert (Hh : id (shbase_ok psegs m /\ shz0 psegs m vA VSIZE /\ shz psegs m (mv_prog v0) (mv_prog_len v0)
                     /\ stk_shz0 psegs m sp (48 + 4096) /\ RtCellsA.rt_cellsA m /\ stk psegs m lo (sp + -48)
                     /\ A_stgTA.sliceS RNG m D cap)) by (exact (conj SHB0 (conj SZV (conj SZP (conj SZS (conj RTC (conj ST SLD))))))).
    clear SHB0 SZV SZP SZS RTC ST SLD SZO.
    (* sd zero,0(sp) *)
    zstep.
    lazymatch goal with MU : munch [(sp + -48, sp + -40)] m ?m1 |- _ =>
      unfold id in Vh, Hh; destruct Hh as (SHB0 & SZV & SZP & SZS & RTC & ST & SLD);
      assert (V : VAT psegs m1 vA vc)
        by (unfold VAT in *; eapply rw_cells_transport; [exact Vh| exact MU| exact WMs|]; rewrite vcells_size;
            cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia);
      assert (SHB1 : shbase_ok psegs m1)
        by (destruct SHB0 as [GOT SHV]; split; (eapply rw_cells_transport; [eassumption| exact MU| exact WMs|]);
            unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR; cbn [disjoint_from cells_size csize]; unfold HIGHMEM_LO in *;
            repeat split; lia);
      assert (SZV1 : shz0 psegs m1 vA VSIZE)
        by (eapply A_u32.shz0_munch; [| | | exact BANDs| exact SZV| exact MU]; unfold amem_rng, SHB, VSIZE in *; lia);
      assert (SZP1 : shz psegs m1 (mv_prog v0) (mv_prog_len v0))
        by (eapply A_u32.shz_munch; [| | | exact BANDs| exact SZP| exact MU]; unfold amem_rng, SHB in *; lia);
      assert (SZS1 : stk_shz0 psegs m1 sp (48 + 4096))
        by (unfold stk_shz0 in *; eapply A_u32.shz0_munch; [| | | exact BANDs| exact SZS| exact MU]; lia);
      assert (SZO1 : shz0 psegs m1 (sp + -48) 8)
        by (unfold stk_shz0 in SZS1; apply (ShadowKitA.shz0_sub psegs m1 (sp - (48 + 4096)) (48 + 4096));
            [lia| lia| lia| lia| lia| exact SZS1]);
      assert (RTC1 : RtCellsA.rt_cellsA m1)
        by (eapply A_hclearA.rt_cellsA_munch; [exact RTC| exact MU| exact WMs|]; intros x Hx; cbn [outside];
            unfold HIGHMEM_LO in *; repeat split; try exact I; lia);
      assert (ST1 : stk psegs m1 lo (sp + -48))
        by (eapply stk_transport_disjoint; [exact ST| exact MU| exact WMs|]; cbn [disjoint_from]; repeat split; lia);
      assert (SLD1 : A_stgTA.sliceS RNG m1 D cap)
        by (eapply A_stgTA.sliceS_munch; [exact SLD| exact MU| exact WMs| lia| unfold amem_rng, SHB in DAM; lia| exact BANDs])
    end.
    clear Vh SHB0 SZV SZP SZS RTC ST SLD.
    (* mv a2,sp ; mv a0,s2 ; mv a1,s3 ; jal dsl_hget *)
    zstep. zstep. zstep. zstep.
    lazymatch goal with MU : munch [(sp + -48, sp + -40)] m ?m1 |- _ => rename MU into MUs1; set (m1' := m1) in * end.
    eapply evtF_cut.
    { eapply (A_hgetAW.dsl_hget_specA RNG (sp + -48) vA (sp + -48) (wz 0) vc P kind lo m1' F fc);
        [ exact V | rewrite EPG; exact PB | exact MI | exact PRE | exact KR | exact OC | clear - SP16; Z.div_mod_to_equations; lia
        | unfold VSIZE in *; lia | right; lia | rewrite EPG, EPL; lia | exact ST1 | lia | exact LOA | unfold VSIZE in *; lia
        | rewrite EPG, EPL; lia | rewrite EPL; exact PLP | exact SHB1 | exact SZV1 | rewrite EPG, EPL; exact SZP1 | exact SZO1
        | exact RV | rewrite EPG, EPL; exact RPg | unfold amem_rng, HIGHMEM_LO in *; right; lia | exact VIM
        | unfold HIGHMEM_LO in *; lia
        | eapply rng_sub; [exact FST| lia| lia] | exact FIMG | exact FV | exact FVS
        | rewrite EPG, EPL; exact FP | rewrite EPG, EPL; exact FPS
        | eapply rng_sub; [exact FST| lia| lia]
        | eapply rng_sub; [exact FSTS| unfold shadow_of; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                                       Z.div_mod_to_equations; lia
                          | unfold shadow_of; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                            Z.div_mod_to_equations; lia] ]. }
    intros ms' POST.
    destruct POST as (z11 & z12 & z13 & z14 & z15 & z16 & z17 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & ST2 & OC2
                      & SHB2 & SZV2 & SZP2 & SZO2).
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k')) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 k')) with (Z_to_bv 64 k') by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
    rewrite EPG in PB2. rewrite EPG, EPL in SZP2.
    (* the facts at m2 every exit uses *)
    assert (BAND2 : forall x, SHB <= x < HIGHMEM_LO ->
              outside [(vA + 16, vA + 24); (sp + -48, sp + -48 + 8); (sp + -48 - 64, sp + -48)] x).
    { intros x Hx. cbn [outside]. unfold amem_rng, SHB, HIGHMEM_LO, VSIZE in *. repeat split; try exact I; lia. }
    assert (MU02 : munch (stgW sp vA D cap) m0 m2).
    { eapply munch_trans; [exact MU0|]. eapply munch_weaken; [| exact MU2].
      intros x Hx. unfold stgW, STG_STACK in Hx. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & H3 & H4 & _).
      repeat split; try exact I; lia. }
    assert (WM02 : wmono psegs m0 m2) by (eapply wmono_trans; [exact WM0| exact WM2]).
    assert (MUm2 : munch [(vA + 16, vA + 24); (sp + -48 - 64, sp + -40)] m m2).
    { eapply munch_trans; [eapply munch_weaken; [| exact MUs1]| eapply munch_weaken; [| exact MU2]];
        intros x Hx; cbn [outside] in Hx |- *; destruct Hx as (H1 & H2 & _); repeat split; try exact I; lia. }
    assert (WMm2 : wmono psegs m m2) by (eapply wmono_trans; [exact WMs| exact WM2]).
    assert (BANDm : forall x, SHB <= x < HIGHMEM_LO -> outside [(vA + 16, vA + 24); (sp + -48 - 64, sp + -40)] x).
    { intros x Hx. cbn [outside]. unfold amem_rng, SHB, HIGHMEM_LO, VSIZE in *. repeat split; try exact I; lia. }
    assert (SZS2 : stk_shz0 psegs m2 sp (48 + 4096)).
    { unfold stk_shz0 in *. eapply A_u32.shz0_munch; [| | | exact BAND2| exact SZS1| exact MU2]; lia. }
    assert (SLD2 : A_stgTA.sliceS RNG m2 D cap).
    { eapply A_stgTA.sliceS_munch; [exact SLD1| exact MU2| exact WM2| lia| unfold amem_rng, SHB in DAM; lia| exact BAND2]. }
    assert (FS2 : rw_cells psegs m2 (sp + -40) [C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]).
    { eapply rw_cells_transport; [exact FS| exact MU2| exact WM2|]. cbn [disjoint_from cells_size csize Nat.add].
      unfold VSIZE in *. repeat split; lia. }
    assert (ST2' : stk psegs m2 lo (sp - 48)) by (replace (sp - 48) with (sp + -48) by lia; exact ST2).
    assert (DC2 : rw_cells psegs m2 D [CB (Z.to_nat cap) junkc]).
    { eapply rw_cells_transport; [exact DC| exact MU2| exact WM2|]. cbn [disjoint_from cells_size csize].
      rewrite Nat.add_0_r, Z2Nat.id by lia. unfold VSIZE in *. repeat split; lia. }
    assert (RTC2 : RtCellsA.rt_cellsA m2).
    { eapply A_hclearA.rt_cellsA_munch; [exact RTC1| exact MU2| exact WM2|]; intros x Hx; cbn [outside];
        unfold amem_rng, SHB, HIGHMEM_LO, VSIZE in *; repeat split; try exact I; lia. }
    pose proof (u8_pre_next vA vc P PRE) as PRE2.
    unfold hget_resS in K. cbv zeta in K.
    revert K OC2 HS.
    destruct (hget_res vc P kind) as [[[k p] n]|] eqn:HR; cbn [hget_p hget_n]; intros K OC2 HS.
    (* the frame at m2 with the out slot as bytes *)
    all: lazymatch type of OC2 with rw_cells _ _ _ [C8 ?w] =>
           assert (FR2 : rw_cells psegs m2 (sp - 48) [CB 8 (le8 w); C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])
             by (apply (proj2 (Startup_kit.rw_cells_app psegs m2 (sp - 48) [CB 8 (le8 w)] _)); split;
                 [replace (sp - 48) with (sp + -48) by lia; exact (A_stgTA.rw_cells_C8_CBS _ _ _ OC2)
                 | cbn [cells_size csize]; replace (sp - 48 + Z.of_nat 8) with (sp + -40) by lia; exact FS2]) end.
    all: destruct (SLD2 D cap ltac:(lia) ltac:(lia) ltac:(lia)) as (SHD & _ & RDD & _).
    (* beqz a0 *)
    all: zstep.
    2: (try first [brF_t Bx; try clear Bx | if_true]; stg_fill_exit).
    destruct (Z.eq_dec p 0) as [P0|PN].
    - (* a hit with a null payload pointer: the filler *)
      subst p. first [brF_t Bx; try clear Bx | if_true]. rewrite Z.eqb_refl in K. stg_fill_exit.
    - destruct (HS k p n eq_refl PN) as (HB & HL & HP0 & HPL & HSEP & HSV & HSL). pose proof (bytes_at_bound _ _ _ _ HB) as HBB.
      replace (p =? 0) with false in K by (symmetry; apply Z.eqb_neq; exact PN).
      first [brF_f Bx; try clear Bx | if_false].
      assert (HB2 : bytes_at psegs m2 p hsrc).
      { eapply bytes_at_transport; [exact HB| exact MUm2|]. cbn [disjoint_from]. unfold VSIZE in *. repeat split; lia. }
      assert (HSL2 : A_stgTA.sliceS RNG m2 p n).
      { eapply A_stgTA.sliceS_munch; [exact HSL| exact MUm2| exact WMm2| lia| lia| exact BANDm]. }
      (* mv a1,a0 ; ld s3,0(sp) ; bgeu s1,s3 *)
      zstep. zstep. zstep.
      destruct (Z_lt_dec cap n) as [LT|GE].
      + (* cap < n: THE BOTH CODE stores cap into the out slot (ASan did not), then the copy of cap bytes *)
        first [brF_f Bx; try clear Bx | if_false].
        clear FR2 MU2 WM2 MUm2 WMm2 BAND2 BANDm.
        pose proof (munch_refl [(sp + -48, sp + -40)] m2) as MUt. pose proof (wmono_refl psegs m2) as WMt.
        assert (BANDt : forall x, SHB <= x < HIGHMEM_LO -> outside [(sp + -48, sp + -40)] x).
        { intros x Hx. cbn [outside]. unfold SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
        (* the facts the kit does not carry across the store: hidden, re-made at the store's memory from the window *)
        assert (Vh : id (VAT psegs m2 vA (set_pc vc (u8_pc vc)))) by exact V2.
        assert (Hh : id (shbase_ok psegs m2 /\ shz0 psegs m2 vA VSIZE /\ shz psegs m2 (mv_prog v0) (mv_prog_len v0)
                         /\ stk_shz0 psegs m2 sp (48 + 4096) /\ RtCellsA.rt_cellsA m2 /\ stk psegs m2 lo (sp + -48)
                         /\ A_stgTA.sliceS RNG m2 D cap /\ A_stgTA.sliceS RNG m2 p n /\ bytes_at psegs m2 p hsrc
                         /\ u8ro psegs m2 (mv_prog v0) P
                         /\ rw_cells psegs m2 (sp + -40) [C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]
                         /\ rw_cells psegs m2 D [CB (Z.to_nat cap) junkc]
                         /\ munch (stgW sp vA D cap) m0 m2 /\ wmono psegs m0 m2))
          by (exact (conj SHB2 (conj SZV2 (conj SZP2 (conj SZS2 (conj RTC2 (conj ST2 (conj SLD2 (conj HSL2 (conj HB2
                 (conj PB2 (conj FS2 (conj DC2 (conj MU02 WM02)))))))))))))).
        clear V2 SHB2 SZV2 SZP2 SZS2 RTC2 ST2 ST2' SLD2 HSL2 HB2 PB2 FS2 DC2 MU02 WM02 SZO2.
        (* sd s1,0(sp) ; mv s3,s1 ; j + 0xf4 *)
        zstep. zstep. zstep.
        lazymatch goal with MU : munch [(sp + -48, sp + -40)] m2 ?mx |- _ => rename MU into MUt1; set (mT := mx) in * end.
        unfold id in Vh, Hh.
        destruct Hh as (SHBh & SZVh & SZPh & SZSh & RTCh & STh & SLDh & HSLh & HBh & PBh & FSh & DCh & MU0h & WM0h).
        assert (V3 : VAT psegs mT vA (set_pc vc (u8_pc vc)))
          by (unfold VAT in *; eapply rw_cells_transport; [exact Vh| exact MUt1| exact WMt|]; rewrite vcells_size;
              cbn [disjoint_from]; unfold VSIZE in *; repeat split; lia).
        assert (SHB3 : shbase_ok psegs mT)
          by (destruct SHBh as [GOT SHV]; split; (eapply rw_cells_transport; [eassumption| exact MUt1| exact WMt|]);
              unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR; cbn [disjoint_from cells_size csize]; unfold HIGHMEM_LO in *;
              repeat split; lia).
        assert (SZV3 : shz0 psegs mT vA VSIZE)
          by (eapply A_u32.shz0_munch; [| | | exact BANDt| exact SZVh| exact MUt1]; unfold amem_rng, SHB, VSIZE in *; lia).
        assert (SZP3 : shz psegs mT (mv_prog v0) (mv_prog_len v0))
          by (eapply A_u32.shz_munch; [| | | exact BANDt| exact SZPh| exact MUt1]; unfold amem_rng, SHB in *; lia).
        assert (SZS3 : stk_shz0 psegs mT sp (48 + 4096))
          by (unfold stk_shz0 in *; eapply A_u32.shz0_munch; [| | | exact BANDt| exact SZSh| exact MUt1]; lia).
        assert (RTC3 : RtCellsA.rt_cellsA mT)
          by (eapply A_hclearA.rt_cellsA_munch; [exact RTCh| exact MUt1| exact WMt|]; intros x Hx; cbn [outside];
              unfold HIGHMEM_LO in *; repeat split; try exact I; lia).
        assert (ST3 : stk psegs mT lo (sp - 48))
          by (replace (sp - 48) with (sp + -48) by lia;
              eapply stk_transport_disjoint; [exact STh| exact MUt1| exact WMt|]; cbn [disjoint_from]; repeat split; lia).
        assert (SLD3 : A_stgTA.sliceS RNG mT D cap)
          by (eapply A_stgTA.sliceS_munch; [exact SLDh| exact MUt1| exact WMt| lia| unfold amem_rng, SHB in DAM; lia
                                           | exact BANDt]).
        assert (HSL3 : A_stgTA.sliceS RNG mT p n)
          by (eapply A_stgTA.sliceS_munch; [exact HSLh| exact MUt1| exact WMt| lia| lia| exact BANDt]).
        assert (HB3 : bytes_at psegs mT p hsrc)
          by (eapply bytes_at_transport; [exact HBh| exact MUt1|]; cbn [disjoint_from]; repeat split; lia).
        assert (PB3 : u8ro psegs mT (mv_prog v0) P)
          by (unfold u8ro in *; eapply bytes_at_transport; [exact PBh| exact MUt1|]; rewrite PL; cbn [disjoint_from];
              repeat split; lia).
        assert (FS3 : rw_cells psegs mT (sp + -40) [C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])
          by (eapply rw_cells_transport; [exact FSh| exact MUt1| exact WMt|]; cbn [disjoint_from cells_size csize Nat.add];
              repeat split; lia).
        assert (DC3 : rw_cells psegs mT D [CB (Z.to_nat cap) junkc])
          by (eapply rw_cells_transport; [exact DCh| exact MUt1| exact WMt|]; cbn [disjoint_from cells_size csize];
              rewrite Nat.add_0_r, Z2Nat.id by lia; repeat split; lia).
        assert (MU03 : munch (stgW sp vA D cap) m0 mT).
        { eapply munch_trans; [exact MU0h|]. eapply munch_weaken; [| exact MUt1].
          intros x Hx. unfold stgW, STG_STACK in Hx. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & H3 & H4 & _).
          repeat split; try exact I; lia. }
        assert (WM03 : wmono psegs m0 mT) by (eapply wmono_trans; [exact WM0h| exact WMt]).
        lazymatch goal with OC : rw_cells psegs mT (sp + -48) [C8 ?w] |- _ =>
          assert (FR3 : rw_cells psegs mT (sp - 48) [CB 8 (le8 w); C8 x19; C8 x18; C8 x9; C8 x8; C8 x1])
            by (apply (proj2 (Startup_kit.rw_cells_app psegs mT (sp - 48) [CB 8 (le8 w)] _)); split;
                [replace (sp - 48) with (sp + -48) by lia; exact (A_stgTA.rw_cells_C8_CBS _ _ _ OC)
                | cbn [cells_size csize]; replace (sp - 48 + Z.of_nat 8) with (sp + -40) by lia; exact FS3]) end.
        rewrite Z.min_r in K by lia.
        set (bs := firstn (Z.to_nat cap) hsrc) in *.
        assert (LBS : Z.of_nat (length bs) = cap) by (subst bs; rewrite length_firstn; lia).
        pose proof (A_stgTA.bytes_at_firstnS _ _ _ (Z.to_nat cap) HB3) as SRC. fold bs in SRC.
        destruct (HSL3 p cap ltac:(lia) ltac:(lia) ltac:(lia)) as (SHP & AWP & RP & WSP).
        destruct (SLD3 D cap ltac:(lia) ltac:(lia) ltac:(lia)) as (SHQ & AWQ & RQ & WSQ).
        rewrite <- LBS in SHP, AWP, RP, WSP, SHQ, AWQ, RQ, WSQ.
        replace (wz cap) with (wz (Z.of_nat (length bs))) by (rewrite LBS; reflexivity).
        replace (sp + -48) with (sp - 48) by lia.
        eapply stg_copy2A with (junkc := junkc); stg_close.
      + first [brF_t Bx; try clear Bx | if_true].
        (* at + 0xf0: beqz s3 *)
        zstep.
        destruct (Z.eq_dec n 0) as [N0|NN].
        * (* an empty payload: s3 = 0 ; the epilogue *)
          first [brF_t Bx; try clear Bx | if_true].
          rewrite N0 in K. rewrite Z.min_l in K by lia. change (Z.to_nat 0) with 0%nat in K. cbn [firstn] in K.
          replace (wz n) with (wz (Z.of_nat (@length byte []))) by (rewrite N0; reflexivity).
          replace (sp + -48) with (sp - 48) by lia.
          eapply stg_epi2A; [exact K| lia| exact FST| exact ST2'| exact MI2| exact FR2| exact V2| exact PB2
                            | apply A_stgTA.bytes_at_nilS; lia | exact MU02| exact WM02| exact SHB2| exact SZV2| exact SZP2
                            | unfold STG_STACK; exact SZS2].
        * (* the copy of the whole payload: the branch falls into + 0xf4 *)
          first [brF_f Bx; try clear Bx | if_false].
          rewrite Z.min_l in K by lia. rewrite firstn_all2 in K by lia.
          set (bs := hsrc) in *.
          assert (LBS : Z.of_nat (length bs) = n) by (subst bs; lia).
          destruct (HSL2 p n ltac:(lia) ltac:(lia) ltac:(lia)) as (SHP & AWP & RP & WSP).
          destruct (SLD2 D n ltac:(lia) ltac:(lia) ltac:(lia)) as (SHQ & AWQ & RQ & WSQ).
          rewrite <- LBS in SHP, AWP, RP, WSP, SHQ, AWQ, RQ, WSQ.
          pose proof HB2 as SRC.
          replace (wz n) with (wz (Z.of_nat (length bs))) by (rewrite LBS; reflexivity).
          replace (sp + -48) with (sp - 48) by lia.
          eapply stg_copy2A with (junkc := junkc); stg_close.
  Qed.
End StgGA.
