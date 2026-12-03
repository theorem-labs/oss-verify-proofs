(*                      (                     ): r2 port (ASan pin) of         D17b/DUA/Zc/ZcInfWEA.v (replay 0) by           's relabel_a1 + repath_a1; no hand rule. Names and statements are kept otherwise. *)
(* g-residue            (zc item 6, piece Z2;           item 3): THE CASE W ENTRY BRIDGE at zlib's own hooks, the zc
   twin of                               ZcHkStmtIA.inflate_zcA's binders and premises, then A_infwWE's SEQ twin
   premises and conclusion. What differs from infw_entryWA:
   - the PRE is inflate_zcA's (the stream at HKA_ZC, head-less, the z_stream / output possibly in a fake frame, errno,
     the unwinder chain), with its call-local pad named: `pad_at` is unfolded to a pad pd (InflatePadOk.pad_bytes,
     its bytes at inp - 4, pad_ok), and the padded call is `InflA_CallH.cpA pd` in place of `cpA [0; 0; 0; 0]`;
   - the twin's representation is srep_infA_at_hz at HKA_ZC; the call constants are [infw_cvZA] below,
     A_infwEntry.infw_cvA at zcalloc / zcfree (opaque 0).
          's twin of A_iwentP proves it (Z1); its JRe twin is this statement plus JRe's last premise. Generated from
   ZcHkStmtIA.v (        ) and A_infwWE.v (        ) by                   (zcw/we.subs). Statement only. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateHead GzHeader InflateCarDef.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA Callee6a CalleeF6a FrameOccA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA A_hookStmt A_irwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_infwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require HarnessFacts Prog InflateIeq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwJR A_infwEntry.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflateInvC InflateInvW.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflCtx6a InflA_En5a InflA_CallB InflA_CallF InflA_CallH.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require Import ZcHkStmtIA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcHkStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiBackStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zi Require InflPadAt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflatePadOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

Local Notation FKBo0 F := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake 0) F
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 0)).
Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(** A_infwEntry.infw_cvA at zlib's own hooks (zalloc = zcalloc, zfree = zcfree, opaque = 0): the call constants of
    the zc world *)
Definition infw_cvZA (R0 : bvmap 5 word) (SP pv S inp outp W n ocap WN flush TOT0 F : Z) (L : alayout)
  : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A.InflCtx6a.icvA :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A.InflCtx6a.ICVA SP R0 pv S (inp - 4) outp W (n + 4) ocap WN flush TOT0
    (ZRepA.hka_za ZcHkStmtA.HKA_ZC) (ZRepA.hka_zf ZcHkStmtA.HKA_ZC) 0 F
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A.InflCtx6a.fa_ofA SP) (A_infwEntry.fk_scrA L F) F
    L []
    0.

Section infw_entryWZA_sec.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

  Definition infw_entryWZA : Prop :=

    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock)
           (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo pv flush inp outp out_cap : Z)
           (inb : list Z) (z : zstrm) (ist : inflate_state) (junk : list byte)
           (sT : inflate_state) (S W : Z) (ans : option (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.Prog.blk * (Z -> Z)))
           (pd : list Z),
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
      (* the call-local pad, named (InflPadAt.pad_at unfolded) *)
      InflatePadOk.pad_bytes pd -> bytes_at psegs m (inp - 4) (Stdio.to_bytes pd) -> InflatePadOk.pad_ok pd inb out_cap ->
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

      (* the state's SEQ twin at (S, W) (ans is unused here, kept for A_infwJRe's binder order) *)
      InflateIeq.SEQ ist sT ->
      is_mode ist <> SYNC ->   (* r3 (              ): the J6A loop runs no SYNC entry; that is case S (ICallS6's twin) *)
      ZiRepA.srep_infA_at_hz (ZRepA.hka_za ZcHkStmtA.HKA_ZC) (ZRepA.hka_zf ZcHkStmtA.HKA_ZC) (ZRepA.hka_hdr ZcHkStmtA.HKA_ZC) m
        (LibRepA.bmapA (d_blocks d) LBL) HA pv z sT S W 0 ->
      forall (m' : mem) (F : Z),
        (* inf_entryA's continuation facts at __asan_stack_malloc_0's return (InflA_CallE) *)
        OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.MemRel.agree_out ([(bv_unsigned sp - 640, 640)] ++ FrameA.fake_out L
                   ++ stk_out (InflCtx6a.fa_ofA (bv_unsigned sp)) FrameA.SM_STK) m m' ->
        (* r4 (              , fit question 3): stack_malloc keeps every live block and live fake frame's shadow
           (FrameOccA.smocc_post's fk_keep, passed on by inf_entryA) *)
        FrameA.fk_keep (map to_ablock (LB ++ LBL) ++ FK) m m' ->
        (forall x, m x <> None -> m' x <> None) ->
        mem_inv psegs m' -> RtCellsA.rt_cellsA m' -> stk psegs m' lo (bv_unsigned sp) ->
        stk_shz0 psegs m' (InflCtx6a.fa_ofA (bv_unsigned sp)) FrameA.SM_STK ->
        A_infwEntry.infw_fkokA L F ->
        AHEAPa L RNG (psa_m s) (FKBo0 F :: map to_ablock (LB ++ LBL) ++ FK) m' ->
        shz0 psegs m' F 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ShadowWrA.shw psegs m' F 64 ->
        (exists (j0 j1 j2 : word) (jk : list byte),
           rw_cells psegs m' F [C8 j0; C8 j1; C8 j2; CB 32 jk;
                                C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag L 0 F))]) ->
        let v := infw_cvZA (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                                          s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   (bv_unsigned sp) pv S inp outp W (zlength inb) out_cap (arr_len (is_window sT)) flush
                   (zs_total_out z) F L in
        let c := InflA_CallH.cpA pd (mkZCall inb out_cap z) in
        let flagp := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag L 0 F in
        (* the J6A world at the padded entry *)
        InflCtx6a.ictxA v /\ InflCtx6a.IAFP v RNG /\ InflA_En5a.CMEMA v sT c m'
        /\ InflCtx6a.LXA v (InflA_En5a.W1A sT c) /\ HEAD <= is_mode sT <= MEM
        (* the hbuf frame's flag pointer, and what the loop's frame keeps *)
        /\ InflA_CallB.fkpA v RNG flagp
        /\ (forall (M2 : mem) (put1 : Z),
              put1 <= out_cap ->   (* r4 (              , Q4): the loop's put is at most the output's size *)
              (forall x : word, ~ InflA_CallF.bodyXA v (ir_put (w_r (InflA_En5a.W1A sT c))) put1 (bv_unsigned x) ->
                                M2 x = m' x) ->
              (forall x, m' x <> None -> M2 x <> None) ->
              InflA_CallB.fkfA v M2 flagp /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 M2)
        (* updatewindow's window bound (CAR) and footprint, the output's footprint and place *)
        /\ arr_len (is_window sT) <= 2 ^ 15
        /\ (0 < arr_len (is_window sT) -> CalleeF6a.win_shad_rng RNG W (arr_len (is_window sT)))
        /\ (forall P n, outp <= P -> P + n <= outp + out_cap -> 0 < n -> CalleeF6a.win_shad_rng RNG P n)
        /\ (outp + out_cap <= InflCtx6a.fa_ofA (bv_unsigned sp) - InflCtx6a.IA_CSTK
            \/ InflCtx6a.fa_ofA (bv_unsigned sp) <= outp)
        (* the twin's model invariants (CAR through SEQ), and the hbuf frame's shadow mapped *)
        /\ InflateInvC.UIc sT /\ InflateInvW.WCL sT
        /\ (forall x : word, shadow_of F <= bv_unsigned x < shadow_of F + 8 -> m' x <> None).
End infw_entryWZA_sec.
