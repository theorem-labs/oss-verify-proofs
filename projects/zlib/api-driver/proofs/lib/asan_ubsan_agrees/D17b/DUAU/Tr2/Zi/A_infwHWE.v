(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_infwHWE.v (b5 (                ), seat of             ,           ), handed in in
                         NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(* g-residue (inflate() G6 case H-W, the entry bridge,           ): A_infwHJRe.infw_entry2HA without its last
   premise (the head-erased twin's call asks no window), which its proof (          's A_ientHP) never reads: case H-W
   asks one.                          r1 (        ) with that premise line removed and the names infw_entryHWA /
   infw_entryHWA_sec. Statement only. A_infwHJRe's header follows.
                 ENT-H, case R's entry bridge (g-residue's
   A_infwJRe.infw_entry2A, proved by        's A_ient files) at hp <> 0, as infw_jrHA's composition uses it. Under
   infw_jrHA's premises (the state's SEQ twin sT at (S, W), its head cell at hp), for the fake frame F and the memory m'
   at __asan_stack_malloc_0's return, at the call constants v = infw_cvAh (infw_cvA with ca_hd = hp) and the padded
   call c: the J6A world at the head-erased twin iset_head sT 0 (ictxA, IAFP, CMEMA, LXA, the mode), the hbuf frame's
   flag pointer and what the body's frame keeps of it (now over bodyXAH, the final record's footprint included),
   updatewindow's window bound and footprints, and the record at the J6A level: its buffer addresses hb (the ones HA
   files, ZtRepA.obuf_ptrA), hctxA, hfit and hrepA6 at hp. Statement only. Proof:            (         ). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateInvC InflateInvW.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_En5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallH.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallAh.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).   (*                  , text-local as in the placed A twin                           (                   ) *)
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

(** the J6A call constants at a header record: A_infwEntry.infw_cvA with ca_hd = hp (InflCtx6a r10) *)
Definition infw_cvAh (R0 : bvmap 5 word) (SP pv S inp outp W n ocap WN flush TOT0 F : Z) (L : alayout) (hp : Z)
  : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ICVA SP R0 pv S (inp - 4) outp W (n + 4) ocap WN flush TOT0
    (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA) 0 F
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA SP) (A_infwEntry.fk_scrA L F) F
    L []
    hp.

(** the record's buffer addresses: the ones HA files for the header id (Z_NULL for an absent field) *)
Definition hb_ofA (HA : Z -> option Z) (id : Z) (g : gz_header) (hb : InflHdSA.hbufsA) : Prop :=
  ZtRepA.obuf_ptrA HA (ZtRepA.hkeyA id 1) (gzh_extra g) (InflHdSA.hba_x hb)
  /\ ZtRepA.obuf_ptrA HA (ZtRepA.hkeyA id 2) (gzh_name g) (InflHdSA.hba_n hb)
  /\ ZtRepA.obuf_ptrA HA (ZtRepA.hkeyA id 3) (gzh_comment g) (InflHdSA.hba_c hb).

Section infw_entryHWA_sec.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

  Definition infw_entryHWA : Prop :=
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
         the head-erased twin's call does not ask: dropped for case H-W *)
      hp <> 0 -> InflateIeq.SEQ ist sT ->
      is_mode ist <> SYNC ->   (* the J6A loop runs no SYNC entry; that is case H-S *)
      ZiRepA.srep_infA_at_hz (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA) (ZRepA.hka_hdr ZRepA.HKA_FA) m
        (LibRepA.bmapA (d_blocks d) LBL) HA pv z sT S W hp ->
      forall (m' : mem) (F : Z),
        (* inf_entryA's continuation facts at __asan_stack_malloc_0's return (InflA_CallE) *)
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out ([(bv_unsigned sp - 672, 672)] ++ FrameA.fake_out L
                   ++ stk_out (InflCtx6a.fa_ofA (bv_unsigned sp)) FrameA.SM_STK) m m' ->
        (* r4 (              , fit question 3): stack_malloc keeps every live block and live fake frame's shadow
           (FrameOccA.smocc_post's fk_keep, passed on by inf_entryA) *)
        FrameA.fk_keep (map to_ablock (LB ++ LBL) ++ FK) m m' ->
        (forall x, m x <> None -> m' x <> None) ->
        mem_inv psegs m' -> RtCellsA.rt_cellsA m' -> stk psegs m' lo (bv_unsigned sp) ->
        stk_shz0 psegs m' (InflCtx6a.fa_ofA (bv_unsigned sp)) FrameA.SM_STK ->
        A_infwEntry.infw_fkokA L F ->
        AHEAPa L RNG (psa_m s) (FKBo0 F :: map to_ablock (LB ++ LBL) ++ FK) m' ->
        shz0 psegs m' F 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowWrA.shw psegs m' F 64 ->
        (exists (j0 j1 j2 : word) (jk : list byte),
           rw_cells psegs m' F [C8 j0; C8 j1; C8 j2; CB 32 jk;
                                C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 0 F))]) ->
        let v := infw_cvAh (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   (bv_unsigned sp) pv S inp outp W (zlength inb) out_cap (arr_len (is_window sT)) flush
                   (zs_total_out z) F L hp in
        let c := InflA_CallH.cpA [0; 0; 0; 0] (mkZCall inb out_cap z) in
        let flagp := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.fflag L 0 F in
        exists hb : InflHdSA.hbufsA,
        (* the record at the J6A level: its buffers' addresses as HA files them, its place, fit and cells *)
        hb_ofA HA (is_head ist) hd hb
        /\ InflHdSA.hctxA v RNG hb hd /\ ZiHdKept.hfit hd /\ InflHdSA.hrepA6 m' hp hb hd
        (* the J6A world at the padded entry of the head-erased twin *)
        /\ InflCtx6a.ictxA v /\ InflCtx6a.IAFP v RNG /\ InflA_En5a.CMEMA v (iset_head sT 0) c m'
        /\ InflCtx6a.LXA v (InflA_En5a.W1A (iset_head sT 0) c) /\ HEAD <= is_mode sT <= MEM
        (* the hbuf frame's flag pointer, and what the body's frame keeps (the final record's footprint included) *)
        /\ InflA_CallB.fkpA v RNG flagp
        /\ (forall (M2 : mem) (g' : gz_header) (put1 : Z),
              put1 <= out_cap ->   (* the loop's put is at most the output's size *)
              (* r1 (                 ): the final record's footprint inside the entry's *)
              (forall x, InflHdSA.hfpA6 hp hb g' x -> InflHdSA.hfpA6 hp hb hd x) ->
              (forall x : word, ~ InflA_CallAh.bodyXAH v hb g' (ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) c))) put1
                                    (bv_unsigned x) -> M2 x = m' x) ->
              (forall x, m' x <> None -> M2 x <> None) ->
              InflA_CallB.fkfA v M2 flagp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 M2)
        (* updatewindow's window bound (CAR) and footprint, the output's footprint and place *)
        /\ arr_len (is_window sT) <= 2 ^ 15
        /\ (0 < arr_len (is_window sT) -> CalleeF6a.win_shad_rng RNG W (arr_len (is_window sT)))
        /\ (forall P n, outp <= P -> P + n <= outp + out_cap -> 0 < n -> CalleeF6a.win_shad_rng RNG P n)
        /\ (outp + out_cap <= InflCtx6a.fa_ofA (bv_unsigned sp) - InflCtx6a.IA_CSTK
            \/ InflCtx6a.fa_ofA (bv_unsigned sp) <= outp)
        (* the head-erased twin's model invariants, and the hbuf frame's shadow mapped *)
        /\ InflateInvC.UIc (iset_head sT 0) /\ InflateInvW.WCL (iset_head sT 0)
        /\ (forall x : word, shadow_of F <= bv_unsigned x < shadow_of F + 8 -> m' x <> None).
End infw_entryHWA_sec.
