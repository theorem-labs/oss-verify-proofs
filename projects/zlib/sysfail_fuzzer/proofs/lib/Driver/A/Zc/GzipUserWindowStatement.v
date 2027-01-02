(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompStaticOutputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputLayoutA GzipOutputCtxA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require GzipUserPlacement.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputTableInputA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateIeq HarnessFacts.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_hookStmt A_updwinStmt A_infwUwc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zc Require UncompressInflateStmtA UncompressHookStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputCtxA InflA_Lv5a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD.    
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation MDA A := (MD PStateA aptrA DslZlibS.zt DslZlibS.zobj A).
Local Notation mem := (word -> option byte).
Local Notation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
Local Notation HB p A n := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p) A n).
Local Notation fp_le := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le.
Local Notation icvA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A.InflCtx6a.icvA.
Local Notation wz z := (Z_to_bv 64 z).



Local Notation icv_setwA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_infwUwc.icv_setwA.
Local Notation eqonUA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.A_infwUwc.eqonUA.

Section UwcZ.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

  Definition uwc_stmtZA : Prop :=
    forall (A : Type) (L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout) (RNG : footprint) (d : DS)
           (st : PStateA) (LB : list ablock) (v : icvA) (s : inflate_state) (c : icall) (r : iregs) (M : mem)
           (F : bvmap 5 word) (fc : bv 32) (lo : Z) (input_errno : word) (KD : option inflate_state -> MDA A)
           (Q : A * DS -> PStateA -> footprint -> machine_state -> Prop)
           (x3 x4 x5 x6 x7 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
      let sp := InflCtx6a.ca_sp v in let ZP := InflCtx6a.ca_ZP v in let S := InflCtx6a.ca_S v in
      let P0 := InflCtx6a.ca_P0 v in let NO := InflCtx6a.ca_NO v in let NF := InflCtx6a.ca_NF v in
      let CSP := InflCtx6a.ca_CSP v in let FA := InflCtx6a.fa_ofA (InflCtx6a.ca_sp v) in
      let copy := ir_out r - ir_left r in
       
      GzipOutputCtxA.ictxA v -> GzipOutputCtxA.IAFP v RNG -> GzipOutputCtxA.LMEMA v (mkW s c r) M ->
      0 <= copy < 2 ^ 31 -> copy <= ir_put r -> 0 <= ir_put r <= NO ->
      (P0 + NO <= CSP - InflCtx6a.IA_CSTK \/ CSP <= P0) -> rng RNG (P0 + ir_put r - copy) copy ->
      (0 < copy -> CalleeF6a.win_shad_rng RNG (P0 + ir_put r - copy) copy) ->
       
      is_window_blk s = None -> InflCtx6a.ca_WB v = 0 -> InflCtx6a.ca_WN v = 0 ->
      is_wsize s = 0 -> is_whave s = 0 -> is_wnext s = 0 -> arr_len (is_window s) = 0 -> 8 <= is_wbits s <= 15 ->
      InflateIeq.WDW s ->    
       
      AHEAPa L RNG (psa_m st) LB M -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok L RESV ->
      A_hookStmt.hook_ciA CI -> UncompressHookStmtA.zc_ci_errnoA AI -> rw_cells psegsAS M RERRNO_A [C4 input_errno] ->
       
      (exists tr, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aunw M L RNG lo
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_PC (wz (CSP - 112)) (wz sp)
                    (wz A_updwinStmt.A_UW_RA_ZA) tr) ->
      ATOP + 4096 <= lo -> lo <= CSP - 112 - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AMALLOC_STACK ->
      CSP <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L -> stk psegsAS M lo CSP ->
      rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.al_top L - lo) ->
      aef_cells psegsAS PAEF_BLOCK PAEF_EXT M d -> 0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d < 2^32 ->
      Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      

      CSP = FA -> NF = InflCtx6a.ca_FK v ->
      x4 = wz RATP_A -> InflCtx6a.ca_fa v = UncompressHookStmtA.A_ZCALLOC ->
      In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake 0)
            (InflCtx6a.ca_FK v) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize 0)) LB ->
      lo <= CSP - InflCtx6a.IA_CSTK ->
      (exists p A0 k, In (HB p A0 k) LB /\ A0 <= S /\ S + 7176 <= A0 + k) ->
       
      (exists b, In b LB /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b <= ZP
                 /\ ZP + 112 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b
                                + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b) ->
      (exists p A0 k, In (HB p A0 k) LB /\ A0 <= InflCtx6a.ca_I0 v+4 /\ InflCtx6a.ca_I0 v + InflCtx6a.ca_NI v <= A0 + k) ->
      (0 < NO -> (exists b, In b LB /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b <= P0
                           /\ P0 + NO <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b
                                         + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b) \/ GzipUserPlacement.fixed CI P0 NO) ->
       
      (forall (so : option inflate_state) (d' : DS) (st' : PStateA) (RNG' : footprint) (m' : mem)
              (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (nb : list (N * (aptrA * Z))) (NL : list ablock),
         fp_le RNG RNG' ->
         d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (DslBytes.m32 (d_alloc_n d + 1)) ->
         AHEAPa L RNG' (psa_m st') (NL ++ LB) m' -> psa_so st' = psa_so st ->
         aef_cells psegsAS PAEF_BLOCK PAEF_EXT m' d' ->
         mem_inv psegsAS m' -> RtCellsA.rt_cellsA m' -> stk psegsAS m' lo CSP ->
         rw_cells psegsAS m' RERRNO_A [C4 (if aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) then Z_to_bv 64 12 else input_errno)] ->
         (forall a, 0 <= a < 2^64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_addr CI LB CSP a ->
            ~ UncompressInflateStmtA.zcXA a -> ~ (S + 68 <= a < S + 96) ->
            ~ (shadow_of (CSP - InflCtx6a.IA_CSTK) <= a < shadow_of CSP) -> eqonUA M m' a) ->
         match so with
         | None => nb = [] /\ NL = [] /\ GzipOutputCtxA.LMEMA v (mkW s c r) m'
         | Some s1 =>
             exists (b : N) (p : aptrA) (A0 : Z) (s'' : inflate_state),
               b = Z.to_N (d_alloc_n d)
               

               /\ (exists g', s'' = HarnessFacts.uw_core (HarnessFacts.uw_fresh s b g') (ic_outbuf c) (ir_put r) copy)
               /\ nb = [(b, (p, req_zc (2 ^ is_wbits s) 1))]
               /\ NL = [HB p A0 (req_zc (2 ^ is_wbits s) 1)]
               /\ InflateIeq.SEQ s1 s''
               /\ GzipOutputCtxA.ictxA (icv_setwA v A0 (2 ^ is_wbits s))
               /\ GzipOutputCtxA.IAFP (icv_setwA v A0 (2 ^ is_wbits s)) RNG'
               /\ GzipOutputCtxA.LMEMA (icv_setwA v A0 (2 ^ is_wbits s)) (mkW s'' c r) m'
         end ->
         implMDA RNG' (KD so d') st' Q
           (MS (mkR (wz InflA_Lv5a.lv5_RU) (wz CSP) x3 x4 t0 t1 t2 (wz sp) (wz FA)
                    (wz (match so with None => 1 | Some _ => 0 end)) a1 a2 a3 a4 a5 a6 a7
                    x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6)
               F (ret_pc (wz InflA_Lv5a.lv5_RU)) fc None m' (seg_rom psegsAS))) ->
      implMDA RNG
        (bindD (zliftD (amallocD RESV) afreeD req_zc G0
                  (fun hk => Inflate.updatewindow hk s (ic_outbuf c) (ir_put r) copy)) KD d) st Q
        (MS (mkR (wz InflA_Lv5a.lv5_RU) (wz CSP) x3 x4 x5 x6 x7 (wz sp) (wz FA) (wz ZP) (wz (P0 + ir_put r)) (wz copy)
                 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (wz AddrAS.f_updatewindow) fc None M (seg_rom psegsAS)).
End UwcZ.
