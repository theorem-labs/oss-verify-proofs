(*                      (                                   ;                    / route          ): the AU edition of
   the 11-15 Both D17b/Both/DUA/Sp/A_stgCA.v (      unreplayed copy, 0 replay lines), names kept (   ), by the Both route:
   port_r4 +            , retarget_r5 +             (                         ). The route holds because the AU r2
   stage_bytes is EQUAL up to addresses to the 11-15 Both asan-ubsan build's (288 bytes, 72 instructions; its walked callees
   dsl_u8 / dsl_hget / dsl_fill / dsl_take differ only in auipc low halves that resolve to the same symbol + offset;
   __asan_memcpy is the runtime contract asan_memcpy_run6aF). The stale absolute addresses the 11-15 comments kept (an
   older listing) are written as symbol + offset (comments only). Retarget: the image range FIXED as AddrAU.img_lo / (AddrAU.img_hi - AddrAU.img_lo). *)
(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* g-residue (               ),           ;                        (a copy of       's s3g_twin         , with Require join / split and the body's whole paths): the both twin of                  (md5         ): rule 2; `<11-15 image extent>` -> `<11-15 image extent + 0x1000>` at l.104. EDITION r1 (g-residue           ): the two heads on the LAID both kit                       (stg_epiA, stg_copyA): stg_epi2A with s3 = |staged| (the both epilogue's `a0 := s3`), stg_copy2A at A_stgPA.A_STG_COPY with s0 = D, a1 = src, s3 = |bs| (ASan: s0 = |bs|, s1 = D at f_stage_bytes + 0x1b8). *)
(* reloc14 8dd7d194c6c9d5f7b4cae453e00261b2 *)
(*         (ASan stage site,           ): the shared ends of stage_bytes' three paths on the dsl ASan image, over one
   continuation [stgK res], the stage's own post (back at ra with a0 = |staged|, V at the result's record, the staged
   bytes at D, every write inside [stgW]; P_stage's P_stage_post in continuation form):
   - [stg_epi2A]: the epilogue at ASan stage_bytes + 0x1c4 (A_stgPA.stg_epiA);
   - [stg_copy2A]: the __asan_memcpy tail at ASan stage_bytes + 0x1b8 (A_stgPA.stg_copyA), the runtime's stack window folded into stgW
     and its shadow, zero before and after, shown unchanged (A_zallocA.zero_window_eq, A_ksiteA's E23). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require CatExec SeqExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_minvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_stgPA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).

(** the stack stage_bytes uses below its caller's sp: its frame and __asan_memcpy's runtime window under it *)
Definition STG_STACK : Z := 48 + 4096.

(** [n] bytes read as one [rdn] are [bytes_at] (A_ksiteA.bytes_at_of_rdnK) *)
Lemma bytes_at_of_rdnS : forall (M : mem) n a bs,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.rdn psegs M (Mem.wa a) n = Some bs -> 0 <= a -> a + Z.of_nat n <= 2^64 -> bytes_at psegs M a bs.
Proof.
  intros M n. induction n as [|n IH]; intros a bs H Ha Hn.
  - cbn in H. injection H as <-. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - rewrite Mem.rdn_unfold in H.
    destruct (Mem.mrd psegs M (Mem.wa a)) as [b|] eqn:E; [|discriminate].
    rewrite Mem.wa_succ in H.
    destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.rdn psegs M (Mem.wa (a + 1)) n) as [r|] eqn:E2; [|discriminate]. injection H as <-.
    pose proof (IH (a + 1) r E2 ltac:(lia) ltac:(lia)) as (_ & L & B).
    split; [lia|]. split; [cbn [length]; lia|].
    intros [|i] Hi; cbn [nth_error].
    + rewrite Z.add_0_r. exact E.
    + replace (a + Z.of_nat (S i)) with (a + 1 + Z.of_nat i) by lia. apply B. cbn in Hi. lia.
Qed.

Section StgCA.
  Context {rc : runConstT}.
  Variables (Q : machine_state -> Prop) (RNG : footprint) (sp lo vA D cap : Z) (v0 : vmc) (P : list byte) (m0 : mem)
            (F : bvmap 5 word) (fc : bv 32) (x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word).

  (** what the stage writes: V's cursor and rng words, the buffer, its stack *)
  Definition stgW : list (Z * Z) := [(vA + 16, vA + 24); (vA + 168, vA + 176); (D, D + cap); (sp - STG_STACK, sp)].

  (** the stage's post from its entry memory [m0], for a result [res] = (staged bytes, V's record) *)
  Definition stgK (res : list byte * vmc) : Prop :=
    forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
      VAT psegs m' vA (snd res) -> u8ro psegs m' (mv_prog v0) P -> mem_inv psegs m' -> stk psegs m' lo sp ->
      bytes_at psegs m' D (fst res) -> munch stgW m0 m' -> wmono psegs m0 m' ->
      shbase_ok psegs m' -> shz0 psegs m' vA VSIZE -> shz psegs m' (mv_prog v0) (mv_prog_len v0) ->
      stk_shz0 psegs m' sp STG_STACK ->
      evtF psegs RNG Q (MS (mkR x1 (wz sp) x3 x4 t0 t1 t2 x8 x9 (wz (Z.of_nat (length (fst res)))) a1 a2 a3 a4 a5 a6 a7
                                x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
                           F (ret_pc x1) fc None m' (seg_rom psegs)).

  (** [stg_epi2A]: the epilogue (A_stgPA.A_STG_EPI) with s3 = |staged|. THE BOTH IMAGE: `a0 := s3` there; ASan: the
      epilogue at ASan stage_bytes + 0x1c4 with s0 = |staged| *)
  Lemma stg_epi2A : forall (staged : list byte) (vf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (m : mem) (c0 : list byte)
      (y1 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word),
    stgK (staged, vf) -> lo + 48 <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (sp - lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 48) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (sp - 48) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 c0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x19; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x18; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x9; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x8; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x1] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA vf -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v0) P -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m D staged ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch stgW m0 m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m0 m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v0) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m sp STG_STACK ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (sp - 48)) x3 x4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14
                              y15 y16 y17 y18 (wz (Z.of_nat (length staged))) x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                         F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_stgPA.A_STG_EPI) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros until y31. intros K LO FST ST MI FR V PB DB MU WM SHB0 SZV SZP SZS.
    eapply A_stgPA.stg_epiA; [exact ST| exact MI| exact FST| exact LO| exact FR|].
    intros ST'. exact (K m y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 V PB MI ST' DB MU WM SHB0 SZV SZP SZS).
  Qed.

  (** [stg_copy2A]: at A_stgPA.A_STG_COPY: __asan_memcpy(D, src, |bs|), the epilogue. THE BOTH IMAGE: s0 = D, a1 = src,
      s3 = |bs|; ASan: at ASan stage_bytes + 0x1b8 with a1 = src, s0 = |bs|, s1 = D *)
  Lemma stg_copy2A : forall (bs : list byte) (vf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.vmc) (src : Z) (m : mem) (c0 junkc : list byte)
      (y1 y5 y6 y7 y9 y10 y12 y13 y14 y15 y16 y17 y18 y28 y29 y30 y31 : word),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.asan_memcpy_run6aF -> stgK (bs, vf) ->
    0 < Z.of_nat (length bs) <= cap -> 0 < D -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= D -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng D cap ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO + STG_STACK <= sp -> sp <= 2 ^ 47 -> lo + STG_STACK <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG lo (sp - lo) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 48) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (sp - 48) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 c0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x19; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x18; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x9; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x8; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x1] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m D [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat cap) junkc] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m src bs -> 0 <= src -> src + Z.of_nat (length bs) <= lo -> D + cap <= lo ->
    (D + cap <= src \/ src + Z.of_nat (length bs) <= D) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m src (Z.of_nat (length bs)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m D (Z.of_nat (length bs)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m src (Z.of_nat (length bs)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win m D (Z.of_nat (length bs)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m sp STG_STACK ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG src (Z.of_nat (length bs)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG D (Z.of_nat (length bs)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG src (Z.of_nat (length bs)) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng RNG D (Z.of_nat (length bs)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VAT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA vf -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Arr.u8ro OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v0) P -> Z.of_nat (length P) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch stgW m0 m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m0 m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shbase_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v0) ->
    (vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE <= D \/ D + cap <= vA) -> (sp <= vA \/ vA + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE <= sp - STG_STACK) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng vA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.VSIZE ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v0 <= D \/ D + cap <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v0) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v0 <= lo ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog v0 -> 0 < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmCells.mv_prog_len v0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (sp - 48)) x3 x4 y5 y6 y7 (wz D) y9 y10 (wz src) y12 y13
                              y14 y15 y16 y17 y18 (wz (Z.of_nat (length bs))) x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                         F (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_stgPA.A_STG_COPY) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros until y31. intros AMC K KB D0 DIM DAM HM SP47 LOs FST ST MI FR DC SRC S0 SLO DLO SEPc SHP SHQ AWP AWQ RTC SZS
      RIMG RP RQ WP WQ V PB PLv MU0 WM0 SHB0 SZV SZP SEPVD SEPV RV SEPPD SEPP PG0 PLP.
    unfold STG_STACK in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (Mem.bytes_at_rdn psegs m src bs 0 (length bs) SRC ltac:(lia)) as RD.
    replace (src + Z.of_nat 0) with src in RD by lia. cbn [skipn] in RD. rewrite firstn_all in RD.
    pose proof (A_zallocA.cells_mapped m D _ DC DIM) as MAPD. cbn [cells_size csize] in MAPD.
    rewrite Nat.add_0_r, Z2Nat.id in MAPD by lia.
    assert (SZ0 : stk_shz0 psegs m (sp - 48) Callee6a.AM_STK).
    { unfold stk_shz0, Callee6a.AM_STK in SZS |- *.
      apply (ShadowKitA.shz0_sub psegs m (sp - (48 + 4096)) (48 + 4096)); [lia| lia| lia| lia| lia| exact SZS]. }
    eapply (A_stgPA.stg_copyA Q RNG sp lo D src (Z.of_nat (length bs)) bs m c0 F fc);
      [ exact AMC | lia | exact D0 | lia | lia | exact FST | exact ST | exact MI | exact FR
      | rewrite Nat2Z.id; exact RD | exact S0 | lia | lia
      | eapply MemRel.mapped_sub; [exact MAPD| lia| lia]
      | exact SHP | exact SHQ | exact AWP | exact AWQ | exact RTC | lia | exact SP47 | lia | exact SZ0
      | lia | lia | exact RIMG | exact RP | exact RQ | exact WP | exact WQ |].
    intros m3 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 AG3 SZ3 GR3 MI3 ST3.
    set (k := Z.of_nat (length bs)) in *.
    (* what the copy changed: D's first k bytes and the runtime's window below sp - 48; its shadow is zero before and
       after *)
    pose proof SZ0 as SZ0u. pose proof SZ3 as SZ3u.
    unfold stk_shz0, shz0, Callee6a.AM_STK in SZ0u, SZ3u.
    replace (sp - 48 - 4096) with (sp - 4144) in SZ0u, SZ3u by lia.
    assert (SHL : AddrAU.img_hi <= shadow_of (sp - 4144)).
    { unfold shadow_of, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SHH : SHB <= shadow_of (sp - 4144) /\ shadow_of (sp - 4144) + Z.of_nat (nshz (sp - 4144) 4096) <= HIGHMEM_LO).
    { rewrite A_minvA.shadow_of_div, A_minvA.nshz_val by (unfold HIGHMEM_LO in *; lia).
      unfold SHB, HIGHMEM_LO in *. Z.div_mod_to_equations. lia. }
    assert (E3 : forall a, 0 <= a < 2^64 -> ~ (D <= a < D + k) -> ~ (sp - 4144 <= a < sp - 48) -> m3 (wa a) = m (wa a)).
    { intros a Ha NQ NS.
      destruct (Z_lt_le_dec a (shadow_of (sp - 4144))) as [L1|L1];
        [| destruct (Z_lt_le_dec a (shadow_of (sp - 4144) + Z.of_nat (nshz (sp - 4144) 4096))) as [L2|L2]].
      - rewrite (AG3 (wa a)).
        + apply MemRel.wbytes_inside; [lia| lia|]. rewrite wa_unsigned by lia. exact NQ.
        + rewrite wa_unsigned by lia. unfold stk_out, Callee6a.AM_STK. replace (sp - 48 - 4096) with (sp - 4144) by lia.
          cbn [MemRel.in_franges]. intros [HH|[HH|[]]]; lia.
      - eapply A_zallocA.zero_window_eq; [exact SZ0u| exact SZ3u| lia| exact SHL| lia].
      - rewrite (AG3 (wa a)).
        + apply MemRel.wbytes_inside; [lia| lia|]. rewrite wa_unsigned by lia. exact NQ.
        + rewrite wa_unsigned by lia. unfold stk_out, Callee6a.AM_STK. replace (sp - 48 - 4096) with (sp - 4144) by lia.
          cbn [MemRel.in_franges]. intros [HH|[HH|[]]]; lia. }
    assert (MU3 : munch [(D, D + k); (sp - 4144, sp - 48)] m m3).
    { intros x Hx. cbn [outside] in Hx. destruct Hx as (H1 & H2 & _).
      pose proof (bv_unsigned_in_range 64 x) as XR. unfold bv_modulus in XR. change (2 ^ Z.of_N 64) with (2 ^ 64) in XR.
      rewrite <- (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.Z_to_bv_bv_unsigned x). apply E3; [lia| exact H1| exact H2]. }
    assert (WM3 : wmono psegs m m3) by (exact (ShadowKitA.wmono_grow psegs _ _ GR3)).
    assert (BAND : forall x, SHB <= x < HIGHMEM_LO -> outside [(D, D + k); (sp - 4144, sp - 48)] x).
    { intros x Hx. cbn [outside]. unfold amem_rng, SHB, HIGHMEM_LO in *. repeat split; try exact I; lia. }
    (* the copied bytes at D *)
    assert (BW : bytes_at psegs (CatExec.wbytes m (wz D) bs) D bs).
    { apply (bytes_at_of_rdnS _ (length bs)); [| lia| lia].
      apply SeqExec.rdn_wbytes_hit. change (wz D) with (Mem.wa D). rewrite Mem.wa_unsigned by lia. lia. }
    assert (DB3 : bytes_at psegs m3 D bs).
    { eapply ShadowKitA.bytes_at_agree; [exact BW| exact AG3|].
      intros i Hi. unfold stk_out, Callee6a.AM_STK. replace (sp - 48 - 4096) with (sp - 4144) by lia.
      cbn [MemRel.in_franges]. intros [HH|[HH|[]]]; [lia|].
      unfold amem_rng, SHB, HIGHMEM_LO in *. lia. }
    eapply K.
    - unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU3| exact WM3|].
      rewrite vcells_size. cbn [disjoint_from]. unfold VSIZE in *. repeat split; lia.
    - unfold u8ro in *. eapply bytes_at_transport; [exact PB| exact MU3|]. rewrite PLv. cbn [disjoint_from].
      repeat split; lia.
    - exact MI3.
    - exact ST3.
    - exact DB3.
    - eapply munch_trans; [exact MU0|]. eapply munch_weaken; [| exact MU3].
      intros x Hx. unfold stgW, STG_STACK in Hx. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & H3 & H4 & _).
      repeat split; try exact I; lia.
    - eapply wmono_trans; [exact WM0| exact WM3].
    - destruct SHB0 as [GOT SHV]. split.
      + eapply rw_cells_transport; [exact GOT| exact MU3| exact WM3|]. unfold A_SHGOT. cbn [disjoint_from cells_size csize].
        unfold HIGHMEM_LO in *. repeat split; lia.
      + eapply rw_cells_transport; [exact SHV| exact MU3| exact WM3|]. unfold A_SHVAR. cbn [disjoint_from cells_size csize].
        unfold HIGHMEM_LO in *. repeat split; lia.
    - eapply A_u32.shz0_munch; [| | | exact BAND| exact SZV| exact MU3]; unfold VSIZE, amem_rng in *; lia.
    - eapply A_u32.shz_munch; [| | | exact BAND| exact SZP| exact MU3]; lia.
    - unfold stk_shz0, STG_STACK in *. eapply A_u32.shz0_munch; [| | | exact BAND| exact SZS| exact MU3]; lia.
  Qed.
End StgCA.
