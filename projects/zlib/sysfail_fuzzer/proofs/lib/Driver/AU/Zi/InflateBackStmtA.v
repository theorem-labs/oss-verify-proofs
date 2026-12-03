(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt A_hookStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState InfBack.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUo.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Open Scope Z_scope.
Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Definition A_INFLATEBACK : Z := AddrAUS.f_inflateBack.
Definition A_IB_IN : Z := AddrAUS.f_ib_in.
Definition A_IB_OUT : Z := AddrAUS.f_ib_out.
Definition WIN_A : Z := 32768.
Definition ISTATE_SIZE_A : Z := AddrAUo.osz_inflate_state.
Definition ZSTRM_SIZE_BA : Z := 112.
Definition IBC_SIZE_A : Z := 48.
Definition IB_STACK_A : Z := 640 + 16384.
Definition IB_LENFIX_A : Z := AddrAUS.d_lenfix.
Definition IB_DISTFIX_A : Z := AddrAUS.d_distfix.
Definition IB_ORDER_A : Z := AddrAUS.d_inflateBack__order.
Definition zstrm_back_cellsA (j1 : list byte) (S : Z) (j2 : list byte) : list cell :=
  [CB 56 j1; C8 (wz S); C8 (wz AddrAUS.f_fa_zalloc_hook); C8 (wz AddrAUS.f_fa_zfree_hook); C8 (wz 0); CB 24 j2].
Definition zstrm_back_in_cellsA (nin ain : Z) (j1 : list byte) (S : Z) (j2 : list byte) : list cell :=
  [C8 (wz nin); C4 (wz ain); CB 44 j1; C8 (wz S); C8 (wz AddrAUS.f_fa_zalloc_hook); C8 (wz AddrAUS.f_fa_zfree_hook);
   C8 (wz 0); CB 24 j2].
Definition ibctx_cellsA (inp : Z) (ic : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_inst) (oc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_outst) (pad : word) : list cell :=
  [C8 (wz inp); C4 (wz (zlength (snd ic))); C4 (wz (if fst ic then 1 else 0));
   C8 (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_total oc)); C8 (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_calls oc)); C4 (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_stopped oc));
   C4 pad; C8 (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_h oc))].
Definition ibctx_okA (ic : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_inst) (oc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_outst) : Prop :=
  zlength (snd ic) < 2^32 /\ Forall (fun b => 0 <= b < 256) (snd ic)
  /\ 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_total oc <= IB_OUT_MAX /\ 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_calls oc < 2^62
  /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_stopped oc = 0 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_stopped oc = 1) /\ 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_h oc < 2^64.
Definition ibout_rngA (oc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_outst) : Prop :=
  0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_total oc <= IB_OUT_MAX + WIN_A /\ 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_calls oc < 2^63
  /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_stopped oc = 0 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_stopped oc = 1) /\ 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_h oc < 2^64.
Definition ib_in_nA (bytes : list Z) (ic : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_inst) : Z :=
  zlength bytes + (if fst ic then 0 else zlength (snd ic)).
Definition bstate_cellsA (j0 j1 jp j3 j3' j4 : list byte) (w : Z) (ist : inflate_state) : list cell :=
  [CB 32 j0; C4 (wz (is_dmax ist)); CB 32 j1; C4 (wz (is_wbits ist)); C4 (wz (is_wsize ist));
   C4 (wz (is_whave ist)); C4 (wz (is_wnext ist)); CB 4 jp; C8 (wz w); CB 4000 j3; CB 3064 j3';
   C4 (wz (is_sane ist)); CB 12 j4].
Lemma brep_layoutA :
  32 = AddrAUo.o_inflate_state__dmax /\ 32 + 4 + 32 = AddrAUo.o_inflate_state__wbits /\ 72 = AddrAUo.o_inflate_state__wsize
  /\ 76 = AddrAUo.o_inflate_state__whave /\ 80 = AddrAUo.o_inflate_state__wnext /\ 84 + 4 = AddrAUo.o_inflate_state__window
  /\ 96 + 4000 + 3064 = AddrAUo.o_inflate_state__sane /\ 7160 + 4 + 12 = ISTATE_SIZE_A.
Proof. repeat split. Qed.
Definition brep_infA (m : mem) (BM : N -> option ablk3) (S w : Z) (ist : inflate_state) : Prop :=
  ZRepA.grant_atA A_hookStmt.HOOK_HDR_A BM (is_self_blk ist) S ISTATE_SIZE_A /\ is_window_blk ist = None
  /\ (exists j0 j1 jp j3 j3' j4, rw_cells psegsAUS m S (bstate_cellsA j0 j1 jp j3 j3' j4 w ist))
  /\ arr_len (is_lens ist) = 320 /\ arr_len (is_work ist) = 288 /\ arr_len (is_codes ist) = 1444
  /\ shz0 psegsAUS m S ISTATE_SIZE_A /\ amem_rng S ISTATE_SIZE_A /\ AddrAUS.img_hi <= S /\ S mod 16 = 0.
Definition in_heap_listA (LBk : list ablock) (P n : Z) : Prop :=
  exists b, In b LBk /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b <= P
            /\ P + n <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ab_size b.
Definition in_fake_listA (FK : list ablock) (P n : Z) : Prop :=
  exists c A k, In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ABFake c) A k) FK
                /\ A <= P /\ P + n <= A + k.
Definition win_shA (RNG : footprint) (P n : Z) : Prop :=
  rng RNG (shadow_of (64 * (P / 64))) (shadow_of (64 * ((P + n + 63) / 64)) - shadow_of (64 * (P / 64))).
Definition zbXA (BM : N -> option ablk3) (pv cp w : Z) (ist : inflate_state) (a : Z) : Prop :=
  LibRepA.fp_strmA pv a \/ (cp <= a < cp + IBC_SIZE_A) \/ (w <= a < w + WIN_A)
  \/ LibRepA.fp_blksA BM (LibRepA.inf_blksA ist) a.
Section InflateBackStmtA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Definition ib_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (L : alayout) (RNG : footprint)
      (ms : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate) (LB : list ablk3) (FK : list ablock)
      (BM : N -> option ablk3) (lo pv S w cp inp : Z) (pad : word) (ist : inflate_state) (m : mem)
      (res : @InfBack.ib_result OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_inst OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_outst) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
           (j1' j2' : list byte),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (InfBack.ibr_rc res)) a1 a2 a3 a4 a5 a6 a7
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegsAUS)
      /\ frm0 fc' /\ -2^31 <= InfBack.ibr_rc res < 2^31
      /\ AHEAPa L RNG ms (map to_ablock LB ++ FK) m'
      /\ mem_inv psegsAUS m' /\ RtCellsA.rt_cellsA m' /\ stk psegsAUS m' lo (bv_unsigned sp)
      /\ stk_shz0 psegsAUS m' (bv_unsigned sp) IB_STACK_A
      /\ (forall a, 0 <= a < 2^64 ->
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock LB ++ FK)
              (bv_unsigned sp) a -> ~ zbXA BM pv cp w ist a ->
            m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None))
      /\ rw_cells psegsAUS m' pv (zstrm_back_cellsA j1' S j2')
      /\ rw_cells psegsAUS m' w [CB (Z.to_nat WIN_A) (to_bytes (arr_slice (InfBack.ibr_win res) 0 WIN_A))]
      /\ rw_cells psegsAUS m' cp (ibctx_cellsA inp (InfBack.ibr_ins res) (InfBack.ibr_outs res) pad)
      /\ ibout_rngA (InfBack.ibr_outs res)
      /\ arr_len (InfBack.ibr_win res) = WIN_A /\ (forall j, 0 <= arr_get (InfBack.ibr_win res) j < 256).
  Definition inflateBack_stmtA : Prop :=
    forall (L : alayout) (RNG : footprint) (ms : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate)
           (LB : list ablk3) (FK : list ablock) (BM : N -> option ablk3) (m : mem) (FR : bvmap 5 word) (fc : bv 32)
           (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (lo pv S w cp inp nin : Z) (j1 j2 : list byte) (pad : word) (ist : inflate_state) (win : arr)
           (in_null : bool) (bytes : list Z) (ic : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_inst) (oc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_outst),
      brep_infA m BM S w ist ->
      (forall b blk, In b (LibRepA.inf_blksA ist) -> BM b = Some blk -> In blk LB) ->
      AHEAPa L RNG ms (map to_ablock LB ++ FK) m ->
      uar_on psegsAUS m -> shbase_ok psegsAUS m ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L (map to_ablock LB ++ FK) 0 ->
      mem_inv psegsAUS m -> RtCellsA.rt_cellsA m ->
      (forall x : word, AddrAUS.seg0_lo <= bv_unsigned x < AddrAUS.seg1_hi -> m x = None) ->
      stk psegsAUS m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> HIGHMEM_LO <= lo -> lo + IB_STACK_A <= bv_unsigned sp ->
      bv_unsigned sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L -> bv_unsigned sp mod 16 = 0 ->
      stk_shz0 psegsAUS m (bv_unsigned sp) IB_STACK_A -> stk_shw psegsAUS m (bv_unsigned sp) IB_STACK_A ->
      tp = wz RATP_A -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      rw_cells psegsAUS m pv (zstrm_back_in_cellsA nin (zlength bytes) j1 S j2) -> 0 < pv -> pv mod 8 = 0 ->
      shz0 psegsAUS m pv ZSTRM_SIZE_BA -> amem_rng pv ZSTRM_SIZE_BA -> AddrAUS.img_hi <= pv ->
      (pv + ZSTRM_SIZE_BA <= lo \/ bv_unsigned sp <= pv) ->
      in_heap_listA (map to_ablock LB ++ FK) pv ZSTRM_SIZE_BA ->
      (in_null = true <-> nin = 0) -> (in_null = true -> bytes = []) -> (in_null = false -> fst ic = true) ->
      (in_null = false -> bytes_at psegsAUS m nin (to_bytes bytes) /\ 0 < nin) ->
      (in_null = false -> 0 < zlength bytes ->
         shz psegsAUS m nin (zlength bytes) /\ Callee6a.asan_win m nin (zlength bytes) /\ amem_rng nin (zlength bytes)
         /\ AddrAUS.img_hi <= nin /\ in_heap_listA (map to_ablock LB ++ FK) nin (zlength bytes)) ->
      zlength bytes < 2^31 -> Forall (fun b => 0 <= b < 256) bytes ->
      ib_in_nA bytes ic < 2^31 -> zlength (snd ic) < 2^31 ->
      rw_cells psegsAUS m w [CB (Z.to_nat WIN_A) (to_bytes (arr_slice win 0 WIN_A))] -> 0 < w -> w mod 8 = 0 ->
      (exists b, In b LB /\ ab3_addr b <= w /\ w + WIN_A <= ab3_addr b + ab3_size b) ->
      shz psegsAUS m w WIN_A -> Callee6a.asan_win m w WIN_A -> amem_rng w WIN_A -> AddrAUS.img_hi <= w ->
      0 < is_wsize ist <= WIN_A ->
      arr_len win = WIN_A -> (forall j, 0 <= arr_get win j < 256) ->
      is_wnext ist = 0 -> is_sane ist = 1 ->
      rw_cells psegsAUS m cp (ibctx_cellsA inp ic oc pad) -> 0 < cp -> cp mod 8 = 0 ->
      shz0 psegsAUS m cp IBC_SIZE_A -> amem_rng cp IBC_SIZE_A -> AddrAUS.img_hi <= cp ->
      (cp + IBC_SIZE_A <= lo \/ bv_unsigned sp <= cp) -> in_heap_listA (map to_ablock LB ++ FK) cp IBC_SIZE_A ->
      ibctx_okA ic oc -> bytes_at psegsAUS m inp (to_bytes (snd ic)) -> 0 < inp ->
      (0 < zlength (snd ic) ->
         shz psegsAUS m inp (zlength (snd ic)) /\ Callee6a.asan_win m inp (zlength (snd ic)) /\ amem_rng inp (zlength (snd ic))
         /\ AddrAUS.img_hi <= inp /\ in_heap_listA (map to_ablock LB ++ FK) inp (zlength (snd ic))) ->
      (bv_unsigned sp <= inp \/ inp + zlength (snd ic) <= lo) -> inp + zlength (snd ic) < 2^47 ->
      amem_rng inp (zlength (snd ic)) -> amem_rng nin (zlength bytes) ->
      (in_null = false -> (bv_unsigned sp <= nin \/ nin + zlength bytes <= lo) /\ nin + zlength bytes < 2^47) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_calls oc <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ibo_total oc ->
      (pv + ZSTRM_SIZE_BA <= cp \/ cp + IBC_SIZE_A <= pv) -> (pv + ZSTRM_SIZE_BA <= w \/ w + WIN_A <= pv) ->
      (cp + IBC_SIZE_A <= w \/ w + WIN_A <= cp) ->
      (forall a, LibRepA.fp_blksA BM (LibRepA.inf_blksA ist) a ->
         ~ LibRepA.fp_strmA pv a /\ ~ (cp <= a < cp + IBC_SIZE_A) /\ ~ (w <= a < w + WIN_A)) ->
      (forall a, inp <= a < inp + zlength (snd ic) -> ~ zbXA BM pv cp w ist a) ->
      (in_null = false -> forall a, nin <= a < nin + zlength bytes -> ~ zbXA BM pv cp w ist a) ->
      (zlength (snd ic) = 0 -> ~ zbXA BM pv cp w ist inp) ->
      (in_null = false -> bytes = [] -> ~ zbXA BM pv cp w ist nin) ->
      shz0 psegsAUS m IB_LENFIX_A 2048 -> shz0 psegsAUS m IB_DISTFIX_A 128 -> shz psegsAUS m IB_ORDER_A 38 ->
      shz psegsAUS m AddrAUS.d_inflate_table__lbase 62 -> shz psegsAUS m AddrAUS.d_inflate_table__lext 62 ->
      shz0 psegsAUS m AddrAUS.d_inflate_table__dbase 64 -> shz0 psegsAUS m AddrAUS.d_inflate_table__dext 64 ->
      rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L - lo) ->
      rng RNG (shadow_of lo) (shadow_of (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L) - shadow_of lo) ->
      rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
      rng RNG (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_rng L RNG ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ) ->
      (S + ISTATE_SIZE_A <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L
       \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ <= S) ->
      rng RNG pv ZSTRM_SIZE_BA -> rng RNG (shadow_of pv) (Z.of_nat (nshz pv ZSTRM_SIZE_BA)) ->
      rng RNG cp IBC_SIZE_A -> rng RNG (shadow_of cp) (Z.of_nat (nshz cp IBC_SIZE_A)) ->
      rng RNG S ISTATE_SIZE_A -> rng RNG (shadow_of S) (Z.of_nat (nshz S ISTATE_SIZE_A)) ->
      rng RNG w WIN_A -> rng RNG (shadow_of w) (Z.of_nat (nshz w WIN_A)) -> win_shA RNG w WIN_A ->
      (0 < zlength (snd ic) ->
         rng RNG inp (zlength (snd ic)) /\ rng RNG (shadow_of inp) (Z.of_nat (nshz inp (zlength (snd ic))))
         /\ win_shA RNG inp (zlength (snd ic))) ->
      (in_null = false -> 0 < zlength bytes ->
         rng RNG nin (zlength bytes) /\ rng RNG (shadow_of nin) (Z.of_nat (nshz nin (zlength bytes)))
         /\ win_shA RNG nin (zlength bytes)) ->
      in_fake_listA FK pv ZSTRM_SIZE_BA -> in_fake_listA FK cp IBC_SIZE_A ->
      (w + WIN_A <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L
       \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ <= w) ->
      (0 < zlength (snd ic) ->
         inp + zlength (snd ic) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L
         \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ <= inp) ->
      (in_null = false -> 0 < zlength bytes ->
         nin + zlength bytes <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L
         \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ <= nin) ->
      evtF psegsAUS RNG
        (ib_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG ms LB FK BM lo pv S w cp inp pad ist m
           (InfBack.inflateBack_m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_in OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.ib_out ist win in_null bytes ic oc (ib_in_nA bytes ic)))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz A_IB_IN) (wz cp) (wz A_IB_OUT) (wz cp)
                 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (wz A_INFLATEBACK) fc None m (seg_rom psegsAUS)).
End InflateBackStmtA.
