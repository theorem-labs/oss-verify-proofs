(*                      (                     ): r2 port (ASan pin) of         D17b/DUA/Zc/ZcUwcA.v (replay 0) by           's relabel_a1 + repath_a1; no hand rule. Names and statements are kept otherwise. *)
(* unit-d            (zc item 6, the seam;                      item 5): THE zc UWC SOCKET, the twin of g-residue's
   DUA/Zi/A_infwUwc.uwc_stmtA (r4) at zlib's own hooks (HKA_ZC / req_zc), for inflate_zcA's case W (G / D). Case W's
   zc composition (piece Z2) cites it, its discharge (Z3, the twins of       's A_uwGDB / A_uwhookA over
   ZcHookA.zc_zalloc_hookA) proves it, and the chain (Z4) feeds its new premise. What differs from uwc_stmtA:
   - strm->zalloc is zcalloc (ca_fa v = ZcHookA.A_ZCALLOC); the model's request is req_zc;
   - the trace: zcalloc ->            tail-calls malloc with updatewindow's sp (CSP - 112) and inflate's frame pointer
     (s0 = sp), so the PRE states malloc's unwinder premise there, `aunw M L RNG lo AMALLOC_PC (CSP - 112) sp
     A_UW_RA_ZA tr`, at the socket's entry memory; it replaces `[AMALLOC_PC; A_HOOK_MRA]` / `[AMALLOC_PC]`. The chain
     reads inflate's record at sp - 16 and the caller's chain above, none of which updatewindow's frame touches;
   - the stack below updatewindow's frame: AMALLOC_STACK (the hook's is           's 16 + malloc's, at the caller's sp);
   - errno: its cell in the PRE and in each outcome's premises, errno in a CI range (ZcHookA.zc_ci_errnoA);
   - the client keep: ZcHkStmtIA.zcXA (   's tick and errno) in place of hook_XA (   's tick and fa_n);
   - the grant: the window IS the block (A0, hdr 0), of req_zc (2 ^ wbits) 1 bytes.
   Statement only. NEW.
   zlib 1.4 (                         , STATEMENT EDIT, s3's "W14 set" A_infwUwc.uwc_stmtA edit word for word): the
   callee-saved registers s2 .. s11 (x18 .. x27) at updatewindow's entry are ANY words, the same at lv5_RU. The 1.3.1
   form fixed nine of them to the 1.3.1 inflate's values, which the 1.4 inflate does not hold there.
   zlib 1.4 (g-residue           , e2, STATEMENT EDIT, the twin's l.126 word for word): the client the hook keeps
   is outside the state's 1.4 window block S + 68 .. S + 96 (1.3.1: S + 56 .. S + 80). Citers, all g-residue's:
   ZcUwGDBA (proves it), ZcInfWJFA, ZcUwInstA, ZcChainA. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateIeq HarnessFacts.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookStmt A_updwinStmt A_infwUwc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zc Require ZcHkStmtIA ZcHookA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflCtx6a InflA_Lv5a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA ZHooksD.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation MDA A := (MD PStateA aptrA DslZlib.zt DslZlib.zobj A).
Local Notation mem := (word -> option byte).
Local Notation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
Local Notation HB p A n := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                              (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A n).
Local Notation fp_le := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA.ITreeAU2.fp_le.
Local Notation icvA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A.InflCtx6a.icvA.
Local Notation wz z := (Z_to_bv 64 z).

(* icv_setwA (the call constants with the new window) and eqonUA (a client address both sides agree on) are
   A_infwUwc's own, so the zc case W composes with the same constants *)
Local Notation icv_setwA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_infwUwc.icv_setwA.
Local Notation eqonUA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi.A_infwUwc.eqonUA.

Section UwcZ.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

  Definition uwc_stmtZA : Prop :=
    forall (A : Type) (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.alayout) (RNG : footprint) (d : DS)
           (st : PStateA) (LB : list ablock) (v : icvA) (s : inflate_state) (c : icall) (r : iregs) (M : mem)
           (F : bvmap 5 word) (fc : bv 32) (lo : Z) (KD : option inflate_state -> MDA A)
           (Q : A * DS -> PStateA -> footprint -> machine_state -> Prop)
           (x3 x4 x5 x6 x7 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
      let sp := InflCtx6a.ca_sp v in let ZP := InflCtx6a.ca_ZP v in let S := InflCtx6a.ca_S v in
      let P0 := InflCtx6a.ca_P0 v in let NO := InflCtx6a.ca_NO v in let NF := InflCtx6a.ca_NF v in
      let CSP := InflCtx6a.ca_CSP v in let FA := InflCtx6a.fa_ofA (InflCtx6a.ca_sp v) in
      let copy := ir_out r - ir_left r in
      (* PRE: the relation, the copy, the output *)
      InflCtx6a.ictxA v -> InflCtx6a.IAFP v RNG -> InflCtx6a.LMEMA v (mkW s c r) M ->
      0 <= copy < 2 ^ 31 -> copy <= ir_put r -> 0 <= ir_put r <= NO ->
      (P0 + NO <= CSP - InflCtx6a.IA_CSTK \/ CSP <= P0) -> rng RNG (P0 + ir_put r - copy) copy ->
      (0 < copy -> CalleeF6a.win_shad_rng RNG (P0 + ir_put r - copy) copy) ->
      (* PRE: the window unset *)
      is_window_blk s = None -> InflCtx6a.ca_WB v = 0 -> InflCtx6a.ca_WN v = 0 ->
      is_wsize s = 0 -> is_whave s = 0 -> is_wnext s = 0 -> arr_len (is_window s) = 0 -> 8 <= is_wbits s <= 15 ->
      InflateIeq.WDW s ->   (* r3 (             ): POST's SEQ carries WDW, which needs is_sane *)
      (* PRE: the heap, the stack, the D-state (             ) *)
      AHEAPa L RNG (psa_m st) LB M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV ->
      A_hookStmt.hook_ciA CI -> ZcHookA.zc_ci_errnoA AI -> (exists errv, rw_cells psegs M RERRNO_A [C4 errv]) ->
      (* the unwinder at zcalloc's malloc: updatewindow's sp, inflate's frame pointer sp, updatewindow's ra *)
      (exists tr, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aunw M L RNG lo
                    OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC (wz (CSP - 112)) (wz sp)
                    (wz A_updwinStmt.A_UW_RA_ZA) tr) ->
      ATOP + 4096 <= lo -> lo <= CSP - 112 - OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK ->
      CSP <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L -> stk psegs M lo CSP ->
      rng RNG lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_top L - lo) ->
      aef_cells psegs PAEF_BLOCK PAEF_EXT M d -> 0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d < 2^32 ->
      Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      (* r1 (             ): the callees' sp is FA, the hbuf frame is inflate's fake frame (a block of LB), the stack
         reaches the callees' stack, and the objects LMEMA reads lie in heap blocks of LB *)
      CSP = FA -> NF = InflCtx6a.ca_FK v ->
      x4 = wz RATP_A -> InflCtx6a.ca_fa v = ZcHookA.A_ZCALLOC ->
      In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake 0)
            (InflCtx6a.ca_FK v) (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 0)) LB ->
      lo <= CSP - InflCtx6a.IA_CSTK ->
      (exists p A0 k, In (HB p A0 k) LB /\ A0 <= S /\ S + 7176 <= A0 + k) ->
      (* the z_stream and the output: a heap block or a live fake frame of LB (uncompress2's are fake frames) *)
      (exists b, In b LB /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b <= ZP
                 /\ ZP + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b
                                + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b) ->
      (exists p A0 k, In (HB p A0 k) LB /\ A0 <= InflCtx6a.ca_I0 v /\ InflCtx6a.ca_I0 v + InflCtx6a.ca_NI v <= A0 + k) ->
      (0 < NO -> exists b, In b LB /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b <= P0
                           /\ P0 + NO <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b
                                         + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b) ->
      (* the continuation at lv5_RU, for each outcome *)
      (forall (so : option inflate_state) (d' : DS) (st' : PStateA) (RNG' : footprint) (m' : mem)
              (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (nb : list (N * (aptrA * Z))) (NL : list ablock),
         fp_le RNG RNG' ->
         d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (DslBytes.m32 (d_alloc_n d + 1)) ->
         AHEAPa L RNG' (psa_m st') (NL ++ LB) m' -> psa_so st' = psa_so st ->
         aef_cells psegs PAEF_BLOCK PAEF_EXT m' d' ->
         mem_inv psegs m' -> RtCellsA.rt_cellsA m' -> stk psegs m' lo CSP ->
         (exists errv', rw_cells psegs m' RERRNO_A [C4 errv']) ->
         (forall a, 0 <= a < 2^64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB CSP a ->
            ~ ZcHkStmtIA.zcXA a -> ~ (S + 68 <= a < S + 96) ->
            ~ (shadow_of (CSP - InflCtx6a.IA_CSTK) <= a < shadow_of CSP) -> eqonUA M m' a) ->
         match so with
         | None => nb = [] /\ NL = [] /\ InflCtx6a.LMEMA v (mkW s c r) m'
         | Some s1 =>
             exists (b : N) (p : aptrA) (A0 : Z) (s'' : inflate_state),
               b = Z.to_N (d_alloc_n d)
               (* r4 (11-01): the twin is the grant with memory's bytes as its garbage, so the continuation can tie it
                  to the model's grant and read its carrier *)
               /\ (exists g', s'' = HarnessFacts.uw_core (HarnessFacts.uw_fresh s b g') (ic_outbuf c) (ir_put r) copy)
               /\ nb = [(b, (p, req_zc (2 ^ is_wbits s) 1))]
               /\ NL = [HB p A0 (req_zc (2 ^ is_wbits s) 1)]
               /\ InflateIeq.SEQ s1 s''
               /\ InflCtx6a.ictxA (icv_setwA v A0 (2 ^ is_wbits s))
               /\ InflCtx6a.IAFP (icv_setwA v A0 (2 ^ is_wbits s)) RNG'
               /\ InflCtx6a.LMEMA (icv_setwA v A0 (2 ^ is_wbits s)) (mkW s'' c r) m'
         end ->
         implMDA RNG' (KD so d') st' Q
           (MS (mkR (wz InflA_Lv5a.lv5_RU) (wz CSP) x3 x4 t0 t1 t2 (wz sp) (wz FA)
                    (wz (match so with None => 1 | Some _ => 0 end)) a1 a2 a3 a4 a5 a6 a7
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
               F (ret_pc (wz InflA_Lv5a.lv5_RU)) fc None m' (seg_rom psegs))) ->
      implMDA RNG
        (bindD (zliftD (amallocD RESV) afreeD req_zc G0
                  (fun hk => Inflate.updatewindow hk s (ic_outbuf c) (ir_put r) copy)) KD d) st Q
        (MS (mkR (wz InflA_Lv5a.lv5_RU) (wz CSP) x3 x4 x5 x6 x7 (wz sp) (wz FA) (wz ZP) (wz (P0 + ir_put r)) (wz copy)
                 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (wz AddrA.f_updatewindow) fc None M (seg_rom psegs)).
End UwcZ.
