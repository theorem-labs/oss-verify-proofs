(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(* BOTH-image text Both/DUA/Zi/A_ibewStmt.v (b5 (                ), seat of             ,           ), handed in in
                      NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a contract text's twin, NOT built, NOT a delivery
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(*        (arm 24 on ASan; the   's        rule: the arm prover drafts the whole-call statement in A_i2wStmt's form, for
            's fit; r0 STATEMENT           ): inflateBackEnd on the set-17 dsl ASan image as ONE call of the model, as
   dsl.c's OP_INF_BACK calls it after inflateBack (ZArmsGen.op_inf_back):
     zliftD (amallocD RESV) afreeD req_fa G0 (fun hk => InfBack.inflateBackEnd_m hk ist z).
   Its proof composes pc-inflate's A_ibeStmt pieces (abeA_enter / abeA_zf) with A_hookStmt.zfree_hookA:
   - the z_stream is dsl_step's st, in a fake frame of FK, with state = S, the hooks and opaque 0
     (ZiBackStmtA.zstrm_back_cellsA); S is the grant of the state's block (a library block, ZRepA.grant_atA with the
     hook's 32-byte header), as ZiBackStmtA.brep_infA has it;
   - the zfree hook tail-calls free from inflateBackEnd's frame with s0 = st + 56 (a fake-frame address, off the thread
     stack), so ASan's free records [AFREE_PC; A_IBE_RA] and its walk stops at once: that trace is a premise;
   - the post: the block leaves the table (blk_remove) and the heap list (LibRepA.lremA), st's state := NULL,
     rc = Z_OK, the client addresses outside st kept (the freed block is no longer in the list), st's zero shadow kept.
   r1 (                        , for arm 24's one close across the three calls): the frame keeps every client
   address outside st's state field [pv + 56, pv + 64) (was: outside the whole z_stream). A_ibeStmt's second piece
   writes only that field (munch [(pv + 56, pv + 64)]), its first piece only its own frame, and the zfree hook stays
   outside st, so the instance still follows from the same pieces. The arm needs st's other bytes after the call: its
   close re-reads them at both ends.
   Statement only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState InfBack.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_ibeStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiBackStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(** the stack an inflateBackEnd call uses below its sp: its 32-byte frame, then free's (the zfree hook tail-calls it) *)
Definition IBEW_STACK_A : Z := 32 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK.

Section IbewStmt.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

  (** the post; [r] = ((the z_stream, the call's result), d'). Back at ra with a0 = rc = Z_OK and every callee-saved
      register kept; the block [b] leaves the table and the heap list; the stack and its window's zero shadow; the
      frame rule outside st; st's state field NULL *)
  Definition ibew_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (L : alayout) (RNG : footprint)
      (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (lo pv : Z) (b : N) (m : mem)
      (r : (zstrm * Z) * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    let '(res, d') := r in let '(_, rcv) := res in
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk L RNG RNG' /\   (* release path: the state's free *)
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ rcv = Z_OK
      (* the D-state, the heap *)
      /\ d' = sd_blocks d (blk_remove b (d_blocks d))
      /\ AHEAPa L RNG' (psa_m s') (map to_ablock (LB ++ LibRepA.lremA b (d_blocks d) LBL) ++ FK) m'
      /\ psa_so s' = psa_so s
      (* the machine *)
      /\ mem_inv psegs m' /\ RtCellsA.rt_cellsA m' /\ stk psegs m' lo (bv_unsigned sp)
      /\ stk_shz0 psegs m' (bv_unsigned sp) IBEW_STACK_A
      /\ (forall a, 0 <= a < 2^64 ->
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI
              (map to_ablock (LB ++ LibRepA.lremA b (d_blocks d) LBL) ++ FK) (bv_unsigned sp) a ->
            ~ (pv + 56 <= a < pv + 64) ->
            m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None))
      (* the result *)
      /\ rw_cells psegs m' (pv + 56) [C8 (wz 0)] /\ shz0 psegs m' pv ZiBackStmtA.ZSTRM_SIZE_BA.

  (** inflateBackEnd(strm = pv) on the state [ist] at S. THE MODEL is
      [zliftD (amallocD RESV) afreeD req_fa G0 (fun hk => InfBack.inflateBackEnd_m hk ist z) d] *)
  Definition inflateBackEnd_stmtA : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo pv S : Z) (j1 j2 : list byte) (ist : inflate_state) (z : zstrm),
      (* the heap; the state's block is a library block of the table, S its grant *)
      AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV ->
      LibRepA.lbl_relA (d_blocks d) LBL ->
      ZRepA.grant_atA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.HOOK_HDR_A (LibRepA.bmapA (d_blocks d) LBL)
        (is_self_blk ist) S ZiBackStmtA.ISTATE_SIZE_A ->
      (* the machine, the stack *)
      mem_inv psegs m -> RtCellsA.rt_cellsA m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> HIGHMEM_LO <= lo -> lo + IBEW_STACK_A <= bv_unsigned sp ->
      bv_unsigned sp <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L -> bv_unsigned sp mod 16 = 0 ->
      stk_shz0 psegs m (bv_unsigned sp) IBEW_STACK_A ->
      tp = wz RATP_A -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      (* the unwinder's trace at free (the walk stops at s0 = st + 56, off the thread stack) *)
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ibeStmt.A_IBE_RA]
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
      (* the z_stream: dsl_step's st, state = S, the hooks, opaque 0; in a fake frame of FK apart from the stack *)
      rw_cells psegs m pv (ZiBackStmtA.zstrm_back_cellsA j1 S j2) -> pv mod 8 = 0 -> 0 < pv ->
      shz0 psegs m pv ZiBackStmtA.ZSTRM_SIZE_BA -> amem_rng pv ZiBackStmtA.ZSTRM_SIZE_BA -> AddrAU.img_hi <= pv ->
      (pv + ZiBackStmtA.ZSTRM_SIZE_BA <= lo \/ bv_unsigned sp <= pv) ->
      ZiBackStmtA.in_fake_listA FK pv ZiBackStmtA.ZSTRM_SIZE_BA ->
      (* the footprint: the stack to the run's top, the image, the z_stream, their shadow *)
      rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo) ->
      rng RNG (shadow_of lo) (shadow_of (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top L) - shadow_of lo) ->
      rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
      rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo) ->
      rng RNG pv ZiBackStmtA.ZSTRM_SIZE_BA -> rng RNG (shadow_of pv) (Z.of_nat (nshz pv ZiBackStmtA.ZSTRM_SIZE_BA)) ->
      implMDA RNG
        (zliftD (amallocD RESV) afreeD req_fa G0 (fun hk => InfBack.inflateBackEnd_m hk ist z) d) s
        (ibew_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK lo pv (is_self_blk ist) m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_ibeStmt.A_IBE) fc None m (seg_rom psegs)).
End IbewStmt.
