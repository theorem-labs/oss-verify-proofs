(*                          (            ,        row 33): r2 port of         D17b/DUA/Zc/ZcInfWStmtA.v. Relabelled by symbol + offset
   (          's               over r2 AddrA;                    ,               ;     decimal image bounds by
                    ; dsl.c strings by           's              where used), the five unlinked inflate entry points
   dropped as       's ZiStmtDP (marked in place), and repathed (                 ). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc.ZcInfWStmtA. *)
(* g-residue            (zc item 6, piece Z2;           item 3, unit-d's                     ): CASE W (G / D) of
   unit-d's ZcHkStmtIA.inflate_zcA, the zc twin of                                     inflate_zcA's binders and
   premises word for word, then the case premise (the model's inflate_p asks a window: updatewindow at the leave finds
   the window unset and calls zcalloc), then inflate_zcA's conclusion. inflate_zcA is head-less (is_head ist = 0,
   gz_header_zero), so A_infwWStmt's `hp = 0` has no twin. Generated from ZcHkStmtIA.v (        ) by
                     (zcw/wstmt.subs). Statement only. NEW.
   r1 (unit-d, Z5; g-residue's        item 4): inflate_zcA r3's (d) line (ZcHkStmtIA         ), word for word as in
          's ZcInfRStmtA, so the three case statements share r3's text. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateHead InflateCarDef GzHeader InflateIeqApi.
Import -(notations) ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA FrameOccA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA A_hookStmt A_i2wStmt A_irwStmt A_infwStmt ZiBackStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_d2wStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcHkStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zc Require ZcU2DtU.   (* dt_of: machine-free, qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zi Require InflPadAt.   (* pad_at: generic in the segments, qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require Import ZcHkStmtIA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

Section inflate_W_stmtZA_sec.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

  Definition inflate_W_stmtZA : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock)
           (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo pv flush inp outp out_cap : Z)
           (inb : list Z) (z : zstrm) (ist : inflate_state) (junk : list byte),
      (* the heap, the D-state, the machine, the stack and the image in the footprint (A_irwStmt's shared PRE) *)
      A_irwStmt.zi_hook_preA AI RESV L RNG d s LB LBL FK m ra sp tp fc lo INFZ_STACK_A ->
      bv_unsigned sp < 2^47 -> (exists errv, rw_cells psegs m RERRNO_A [C4 errv]) ->
      (* the unwinder's trace at updatewindow's window ZALLOC: updatewindow's ra, inflate's frame record (the ra it was
         called with), then the frame records from the caller's s0; r1 (                ): the step through inflate's
         record needs ra a code address other than malloc's and the record below the run's top *)
      4096 <= bv_unsigned ra -> bv_unsigned ra <> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC ->
      bv_unsigned sp + 16 < OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L ->
      In [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L) ->
      (exists CT, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.uchain m (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L)
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC (bv_unsigned sp) (bv_unsigned s0)
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.UDEPTH - 1) CT
         /\ In ([OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; UPW_MRA; bv_unsigned ra] ++ CT)
               (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_U L)) ->
      (* r3 (              , inflateInit__zcA's twin): the chain's first record is not inflate's own at sp - 16 *)
      bv_unsigned s0 <> bv_unsigned sp + 8 ->
      (* inflate's hbuf frame: use-after-return on, a free class-0 slot; the fake stack in the footprint *)
      uar_on psegs m -> shbase_ok psegs m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.sm_free L (map to_ablock (LB ++ LBL) ++ FK) 0 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.afake_rng L RNG ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ) ->
      (* the stream at HKA_ZC, head-less; its z_stream in a block of LB ++ LBL or in a live fake frame of FK *)
      ZiRepA.srep_infA_hz (ZRepA.hka_za ZcHkStmtA.HKA_ZC) (ZRepA.hka_zf ZcHkStmtA.HKA_ZC) (ZRepA.hka_hdr ZcHkStmtA.HKA_ZC)
        m (LibRepA.bmapA (d_blocks d) LBL) HA pv z ist ->
      pv mod 8 = 0 -> (A_infwStmt.in_blocksA (LB ++ LBL) pv 112 \/ ZiBackStmtA.in_fake_listA FK pv 112) ->
      A_irwStmt.zi_apartA (LibRepA.bmapA (d_blocks d) LBL) pv ist lo sp ->
      A_irwStmt.zi_strm_fpA RNG m (LibRepA.bmapA (d_blocks d) LBL) pv ist ->
      InflateCarDef.CAR ist -> is_head ist = 0 ->
      A_infwStmt.zi_cursorsA m pv inp (zlength inb) outp out_cap ->
      (* the input, as A_infwStmt's, with r1's call-local pad (                , U's ZiStmtHkU r8): the 4 bytes below
         it are zeros, or this call cannot take the fast path (uncompress2's later calls) *)
      bytes_at psegs m inp (Stdio.to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      InflPadAt.pad_at psegs m inp inb out_cap ->
      AddrA.img_hi <= inp - 4 -> amem_rng (inp - 4) (zlength inb + 4) ->
      A_infwStmt.in_blocksA (LB ++ LBL) (inp - 4) (zlength inb + 4) ->
      (inp + zlength inb <= lo \/ bv_unsigned sp <= inp - 4) ->
      A_irwStmt.slice_okIA RNG m (inp - 4) (zlength inb + 4) ->
      (forall a, inp - 4 <= a < inp + zlength inb ->
         ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) LBL) (LibRepA.inf_blksA ist) a) ->
      (* the output, as A_infwStmt's, apart from the zc hooks' cells; r1 (                ): also in a live fake frame
         of FK (uncompress2's 1-byte buf when *destLen = 0) *)
      rw_cells psegs m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 -> 0 < outp -> AddrA.img_hi <= outp ->
      (outp + out_cap <= lo \/ bv_unsigned sp <= outp) -> rng RNG outp out_cap -> amem_rng outp out_cap ->
      (0 < out_cap ->
         amem_rng outp out_cap
         /\ (A_infwStmt.in_blocksA (LB ++ LBL) outp out_cap \/ ZiBackStmtA.in_fake_listA FK outp out_cap)
         /\ A_irwStmt.slice_okIA RNG m outp out_cap) ->
      (forall a, outp <= a < outp + out_cap ->
         ~ LibRepA.fp_strmA pv a /\ ~ LibRepA.fp_blksA (LibRepA.bmapA (d_blocks d) LBL) (LibRepA.inf_blksA ist) a
         /\ ~ (inp - 4 <= a < inp + zlength inb) /\ ~ zcXA a) ->
      (out_cap = 0 -> ~ (pv < outp < pv + 112) /\ ~ (inp - 4 < outp < inp + zlength inb)
        /\ ~ (exists b blk, In b (LibRepA.inf_blksA ist) /\ LibRepA.bmapA (d_blocks d) LBL b = Some blk
                            /\ ab3_addr blk < outp < ab3_addr blk + ab3_size blk)) ->
      Z_NO_FLUSH <= flush <= Z_TREES ->
      (* inflate.c's tables and crc32's, through their shadow *)
      shz0 psegs m A_infwStmt.INF_LENFIX_A 2048 -> shz0 psegs m A_infwStmt.INF_DISTFIX_A 128 ->
      shz psegs m A_infwStmt.INF_ORDER_A 38 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 m ->
      (* r3 (d) (g-residue       ; A_infwStmt's rH,          ): inftrees.c's static tables, through their shadow *)
      shz psegs m AddrA.d_inflate_table__lbase 62 -> shz psegs m AddrA.d_inflate_table__lext 62 ->
      shz0 psegs m AddrA.d_inflate_table__dbase 64 -> shz0 psegs m AddrA.d_inflate_table__dext 64 ->
      (* case W (G / D): the call asks a window *)
      snd (HarnessFacts.inflate_p ivar_16 None ist (mkZCall inb out_cap z) flush) <> None ->
      implMDA RNG
        (zliftD (amallocD RESV) afreeD req_zc G0
           (fun hk => InflateHead.inflate_hm ivar_16 hk ist (mkZCall inb out_cap z) flush gz_header_zero) d) s
        (infz_postA AI ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv inp outp out_cap
           inb ist m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 t3 t4 t5 t6)
            FR (wz A_infwStmt.A_INFLATE) fc None m (seg_rom psegs)).
End inflate_W_stmtZA_sec.
