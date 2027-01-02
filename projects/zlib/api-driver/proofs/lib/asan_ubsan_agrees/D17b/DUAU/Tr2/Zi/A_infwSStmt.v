(*            (shared C5               , rules                ):                               ,                 11-15 text                                (unreplayed copy, md5                                 ):
   module paths and short qualifiers only. Image values: see the RETARGET notes below (none yet = the 11-15
   values). *)
(* BOTH-image text Both/DUA/Zi/A_infwSStmt.v (b5 (                ), seat of             ,           ), handed in in
                           NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts, judged literals, return addresses by the function map
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(* g-residue (inflate() G6 case S, the top's statement,           ): inflate_stmtA (A_infwStmt r4) when inflate is
   entered in SYNC mode with no header record (hp = 0): the twin of J6U's ICallS6.inflate_fl_R_sync. The machine runs
   the entry (the prologue, __asan_stack_malloc_0, the frame's constants) and the dispatch head, whose range check
   sends SYNC to the switch's default (+0x4bc8, s11 = Z_STREAM_ERROR), then the return block (+0x4f20) releases the
   fake frame. The model leaves the state as it was and asks no window (ICallS6.dispatch_sync / inflate_p_sync).
   Generated from A_infwStmt.v by                        the same binders and premises, two more premises before the
   conclusion. Statement only. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateHead GzHeader InflateCarDef.
Import -(notations) ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtSyncA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_infwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).


Section inflate_S_stmtA_sec.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

  Definition inflate_S_stmtA : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock)
           (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo pv flush inp outp out_cap hp : Z)
           (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : gz_header) (junk : list byte),
      (* the heap, the D-state, the machine, the stack and the image in the footprint (A_irwStmt's shared PRE) *)
      A_irwStmt.zi_hook_preA AI RESV L RNG d s LB LBL FK m ra sp tp fc lo INFW_STACK_A ->
      bv_unsigned sp < 2^47 ->   (* r2: the J6A legs take sp strictly below 2^47 *)
      (* the unwinder's traces at the zalloc hook's malloc (A_hookStmt) *)
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.A_HOOK_MRA]
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
      (* inflate's hbuf frame: use-after-return on, a free class-0 slot; the fake stack in the footprint *)
      uar_on psegs m -> shbase_ok psegs m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameOccA.sm_free L (map to_ablock (LB ++ LBL) ++ FK) 0 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.afake_rng L RNG ->
      ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ) ->   (* r3 (              ): as ZiBackStmtA *)
      (* the stream: represented over the caller's block map, its z_stream in a block of LB ++ LBL, apart from the free
         stack, in the footprint; the carrier (U's r13); the cursors as dsl.c stored them *)
      ZiRepA.srep_infA m (LibRepA.bmapA (d_blocks d) LBL) HA pv z ist ->
      pv mod 8 = 0 -> in_blocksA (LB ++ LBL) pv 112 ->
      A_irwStmt.zi_apartA (LibRepA.bmapA (d_blocks d) LBL) pv ist lo sp ->
      A_irwStmt.zi_strm_fpA RNG m (LibRepA.bmapA (d_blocks d) LBL) pv ist ->
      InflateCarDef.CAR ist ->
      zi_cursorsA m pv inp (zlength inb) outp out_cap ->
      (* the input, with the 4 zero bytes below it (U's PRIME_UNDERFLOW pad: inflate_fast may hand back up to 3 bytes
         below next_in after an inflatePrime and the slow path re-reads them): client memory in a block, above the
         image, apart from the stack and the stream, addressable *)
      bytes_at psegs m inp (Stdio.to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      bytes_at psegs m (inp - 4) (Stdio.to_bytes [0; 0; 0; 0]) ->
      AddrAU.img_hi <= inp - 4 -> amem_rng (inp - 4) (zlength inb + 4) ->
      in_blocksA (LB ++ LBL) (inp - 4) (zlength inb + 4) ->
      (inp + zlength inb <= lo \/ bv_unsigned sp <= inp - 4) ->
      A_irwStmt.slice_okIA RNG m (inp - 4) (zlength inb + 4) ->
      (forall a, inp - 4 <= a < inp + zlength inb ->
         ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) LBL) (LibRepA.inf_blksA ist) a) ->
      (* the output: out_cap bytes at outp (dsl.c may pass 0), above the image, apart from the stack, the stream, the
         input with its pad, the header record and the hook's counters, in the footprint (r1: also when empty, since
         updatewindow's __asan_memcpy (dst, next_out - out, out) asks the source's footprint at out = 0 too); when not
         empty, client memory in a block, addressable *)
      rw_cells psegs m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 -> 0 < outp -> AddrAU.img_hi <= outp ->
      (outp + out_cap <= lo \/ bv_unsigned sp <= outp) -> rng RNG outp out_cap ->
      amem_rng outp out_cap ->   (* r3 (              ): client memory also when empty; it bounds outp below 2^47 *)
      (0 < out_cap ->
         amem_rng outp out_cap /\ in_blocksA (LB ++ LBL) outp out_cap /\ A_irwStmt.slice_okIA RNG m outp out_cap) ->
      (forall a, outp <= a < outp + out_cap ->
         ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) LBL) (LibRepA.inf_blksA ist) a
         /\ ~ (inp - 4 <= a < inp + zlength inb) /\ (hp <> 0 -> ~ hfpA HA (is_head ist) hd a)
         /\ ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_XA a) ->
      (out_cap = 0 -> ~ (pv < outp < pv + 112) /\ ~ (inp - 4 < outp < inp + zlength inb)
        /\ ~ (exists b blk, In b (LibRepA.inf_blksA ist) /\ LibRepA.bmapA (d_blocks d) LBL b = Some blk
                            /\ ab3_addr blk < outp < ab3_addr blk + ab3_size blk)) ->
      Z_NO_FLUSH <= flush <= Z_TREES ->
      (* the header record the state's head id names (U's INFL_HP_FITS): its fit, its ranges in blocks of LB ++ LBL
         above the image and apart from the stack, addressable, pairwise apart, and apart from the stream and the
         input *)
      head_atA HA ist hp -> (hp <> 0 -> hrepA m HA (is_head ist) hd) ->
      (is_head ist <> 0 -> hfitA hd) ->
      (is_head ist <> 0 -> forall r, In r (ZtRepA.head_rangesA HA (is_head ist, hd)) ->
           in_blocksA (LB ++ LBL) (fst r) (snd r) /\ amem_rng (fst r) (snd r) /\ AddrAU.img_hi <= fst r
           /\ (fst r + snd r <= lo \/ bv_unsigned sp <= fst r) /\ A_irwStmt.slice_okIA RNG m (fst r) (snd r)) ->
      (is_head ist <> 0 -> ZtRepA.ranges_apartA (ZtRepA.head_rangesA HA (is_head ist, hd))) ->
      (is_head ist <> 0 -> forall a, hfpA HA (is_head ist) hd a ->
           ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) LBL) (LibRepA.inf_blksA ist) a
           /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      (* inflate.c's tables and crc32's, through their shadow (from the caller's glob_shzA) *)
      shz0 psegs m INF_LENFIX_A 2048 -> shz0 psegs m INF_DISTFIX_A 128 -> shz psegs m INF_ORDER_A 38 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m ->
      (* case S: no header record, a SYNC entry *)
      hp = 0 ->
      is_mode ist = SYNC ->
      implMDA RNG
        (zliftD (amallocD RESV) afreeD req_fa G0
           (fun hk => InflateHead.inflate_hm ivar_16 hk ist (mkZCall inb out_cap z) flush hd) d) s
        (infw_postA AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv inp outp out_cap hp
           inb ist hd m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 t3 t4 t5 t6)
            FR (wz A_INFLATE) fc None m (seg_rom psegs)).
End inflate_S_stmtA_sec.
