(*              (inflate() G6 the header layer, H4,           ): EXT-H, case R's exit bridge (g-residue's
   A_infwJRx.infw_exitA r4c, proved by A_infwX and X1-X6) at hp <> 0, as infw_jrHA's composition uses it. Under
   infw_jrHA's premises, the entry's facts (inf_entryA's continuation, ENT-H's J6A world at the head-erased twin with
   the record's buffer addresses hb) and InflA_CallHh.inflate_callAh's post at inflate's return (the header loop's
   stop and record x', finA's (wf, rcf) at the head-erased record, brel to the twin's inflate_p result, the header
   run's length, LMEMAN, the body's frame bodyXAH, the record at hp), the return memory m2 carries infw_jrHA's post:
   the heap with the fake frame given back, the D-state, the machine invariants, the frame rule (sparing the final
   record's ranges), the machine's exit state w_s wf in memory with sT's head id and the head cell at hp, and the
   record snd x' at hp (hrepA). The body's object writes for fk_keep_out add the entry record's ranges. Statement
   only. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_infwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require HarnessFacts Prog InflateIeq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwJR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwEntry.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateArms InflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflCallC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_En5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_Lv7a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallG. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallH.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallAh.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflatePHead InflateHmBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHJRe.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).   
Import ListNotations.
Open Scope Z_scope.

Local Notation FKBo0 F := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABFake 0) F
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_fsize 0)).
Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).


Section infw_exitHA_sec.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

  Definition infw_exitHA : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock)
           (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo pv flush inp outp out_cap hp : Z)
           (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : gz_header) (junk : list byte)
           (sT : inflate_state) (S W : Z) (ans : option (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Prog.blk * (Z -> Z))),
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
      ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ) ->   (* r4 (              ): as ZiBackStmtA *)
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
      (* the header record's twin (infw_jrHA's): the state's SEQ twin at (S, W) with its head cell at hp; an answer
         the head-erased twin's call does not ask *)
      hp <> 0 -> InflateIeq.SEQ ist sT ->
      ZiRepA.srep_infA_at_hz (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA) (ZRepA.hka_hdr ZRepA.HKA_FA) m
        (LibRepA.bmapA (d_blocks d) LBL) HA pv z sT S W hp ->
      snd (HarnessFacts.inflate_p ivar_16 ans (iset_head sT 0) (mkZCall inb out_cap z) flush) = None ->
      forall (m' : mem) (F : Z) (hb : InflHdSA.hbufsA) (stop : InflateArms.istop) (x' : InflateHead.hw) (wf : iw)
             (rcf : Z) (M' : mem),
        let v := A_infwHJRe.infw_cvAh (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   (bv_unsigned sp) pv S inp outp W (zlength inb) out_cap (arr_len (is_window sT)) flush
                   (zs_total_out z) F L hp in
        let c := InflA_CallH.cpA [0; 0; 0; 0] (mkZCall inb out_cap z) in
        let flagp := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 0 F in
        let pJ := HarnessFacts.inflate_p ivar_16 ans (iset_head sT 0) (mkZCall inb out_cap z) flush in
        let w' := InflatePHead.whd (fst x') 0 in
        (* the entry: inf_entryA's continuation facts and the entry bridge's J6A world *)
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out ([(bv_unsigned sp - 672, 672)] ++ FrameA.fake_out L
                   ++ stk_out (InflCtx6a.fa_ofA (bv_unsigned sp)) FrameA.SM_STK) m m' ->
        (forall x, m x <> None -> m' x <> None) ->
        mem_inv psegs m' -> RtCellsA.rt_cellsA m' -> stk psegs m' lo (bv_unsigned sp) ->
        stk_shz0 psegs m' (InflCtx6a.fa_ofA (bv_unsigned sp)) FrameA.SM_STK ->
        A_infwEntry.infw_fkokA L F ->
        AHEAPa L RNG (psa_m s) (FKBo0 F :: map to_ablock (LB ++ LBL) ++ FK) m' ->
        shz0 psegs m' F 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m' F 64 ->
        InflCtx6a.ictxA v -> InflCtx6a.IAFP v RNG -> InflA_En5a.CMEMA v (iset_head sT 0) c m' ->
        (* ENT-H's record at the J6A level *)
        A_infwHJRe.hb_ofA HA (is_head ist) hd hb -> InflHdSA.hctxA v RNG hb hd -> ZiHdKept.hfit hd ->
        InflHdSA.hrepA6 m' hp hb hd ->
        (* InflA_CallHh.inflate_callAh's post at inflate's return *)
        InflateHead.inf_loop_h ivar_16 flush (InflatePHead.whd (InflA_En5a.W1A (iset_head sT 0) c) hp, hd) = (stop, x') ->
        InflA_CallG.finA v stop w' = (wf, rcf) ->
        InflateHmBridge.brel (w_s wf, zret_of_icall (InflCallC.cunpad (w_c wf)) rcf) (fst pJ) ->
        is_length (w_s wf) = is_length (w_s (fst x')) ->
        InflateInv.LRNGq (zlength inb + 4) out_cap (arr_len (is_window sT)) (zs_total_out z) w' ->
        InflateInv.sinv (w_s w') ->
        (forall rc0, stop = InflateArms.SRet rc0 -> ic_next_out (w_c w') = ir_put (w_r w')) ->
        InflCtx6a.LMEMANS v wf M' ->
        (forall x : word, ~ InflA_CallAh.bodyXAH v hb (snd x') (ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) c)))
                              (ir_put (w_r w')) (bv_unsigned x) ->
                          ~ (W <= bv_unsigned x < W + arr_len (is_window sT)) -> M' x = m' x) ->
        (forall x, m' x <> None -> M' x <> None) ->
        InflA_CallB.fkfA v M' flagp ->
        (* the record after the call *)
        is_head (w_s (fst x')) = hp -> InflHdSA.hrepA6 M' hp hb (snd x') -> ZiHdKept.hrel hd (snd x') ->
        (* r3 (ext-shape-2209): the live blocks and the heap through the call. The entry's __asan_stack_malloc_0 keeps
           every live block and fake frame's shadow (FrameOccA.smocc_post's fk_keep); the body keeps them outside its
           object writes (ZIB_A's kb_keep, unit-d's fk_keep_out). r4 (                ): the body keeps the fake
           region's header cells and every slot flag (DUA/FrameShA's fk_hdr_same / fk_flags_same, spelled out), so
           frame_sh_a gives AHEAP at the loop's end. The last three are the J6A loop's to supply (the KEEP batch). *)
        FrameA.fk_keep (map to_ablock (LB ++ LBL) ++ FK) m m' ->
        FrameA.fk_keep_out ([(S, 7176); (pv, 112); (outp, out_cap); (W, arr_len (is_window sT)); (F, 64);
                             (shadow_of F, 8)] ++ ZtRepA.head_rangesA HA (is_head ist, hd))
                           (map to_ablock (LB ++ LBL) ++ FK) m' M' ->
        (forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 88 <= a
                   < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_fake L + 97 -> M' (wa a) = m' (wa a)) ->
        (forall c pos, 0 <= c < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.FK_NCLS ->
           0 <= pos < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_nframes c ->
           M' (wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_flag L c pos))
           = m' (wa (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fk_flag L c pos))) ->
        (* r2: the model's result message is NULL or one of inflate's (U's MR, zmsgU) *)
        (zs_msg (zr_strm (snd (fst pJ))) = MSG_NULL \/ 10 <= zs_msg (zr_strm (snd (fst pJ))) <= 27) ->
        (* the return state's memory: the flag byte cleared (the fake frame released), and infw_jrHA's post *)
        let m2 := InflA_Lv7a.lv_memEF M' F (shadow_of F) flagp in
        AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m2
        /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m2 d
        /\ mem_inv psegs m2 /\ RtCellsA.rt_cellsA m2 /\ stk psegs m2 lo (bv_unsigned sp)
        /\ stk_shz0 psegs m2 (bv_unsigned sp) INFW_STACK_A
        /\ (forall a, 0 <= a < 2^64 ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK)
                (bv_unsigned sp) a -> ~ infXA (LibRepA.bmapA (d_blocks d) LBL) HA pv ist outp out_cap hp (snd x') a ->
              m2 (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m2 (wa a) <> None))
        /\ ZiRepA.srep_infA_at_hz (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA) (ZRepA.hka_hdr ZRepA.HKA_FA)
             m2 (LibRepA.bmapA (d_blocks d) LBL) HA pv (zr_strm (snd (fst pJ))) (iset_head (w_s wf) (is_head sT)) S W hp
        /\ zi_cursorsA m2 pv (inp + zr_consumed (snd (fst pJ))) (zlength inb - zr_consumed (snd (fst pJ)))
             (outp + zlength (zr_output (snd (fst pJ)))) (out_cap - zlength (zr_output (snd (fst pJ))))
        /\ (exists junk', rw_cells psegs m2 outp
              [CB (length (zr_output (snd (fst pJ)))) (Stdio.to_bytes (zr_output (snd (fst pJ))));
               CB (Z.to_nat (out_cap - zlength (zr_output (snd (fst pJ))))) junk'])
        /\ -4 <= zr_consumed (snd (fst pJ)) <= zlength inb /\ zlength (zr_output (snd (fst pJ))) <= out_cap
        /\ -2^31 <= rcf < 2^31 /\ Forall (fun b => 0 <= b < 256) (zr_output (snd (fst pJ)))
        (* the record at hp *)
        /\ hrepA m2 HA (is_head ist) (snd x').
End infw_exitHA_sec.
