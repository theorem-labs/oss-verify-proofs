(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateApi2 Api14.


Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMap. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import ZiCopyP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import HookP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Definition ZS_SIZE : Z := AddrPS.osz_z_stream.
Definition IST_SIZE : Z := AddrPS.osz_inflate_state.
 
Definition ZC_STACK_P : Z := 16384.

 
Definition zs_cells (z0 : list byte) (state za zf opq : Z) (z1 : list byte) : list cell :=
  [CB 56 z0; C8 (Z_to_bv 64 state); C8 (Z_to_bv 64 za); C8 (Z_to_bv 64 zf); C8 (Z_to_bv 64 opq); CB 24 z1].



Definition is_cells (strm mode : Z) (b1 : list byte) (wbits : Z) (b2 : list byte) (whave : Z) (b2' : list byte)
    (win : Z) (b3 : list byte)
    (lc dc : Z) (b4 : list byte) (nx : Z) (b5 : list byte) : list cell :=
  [C8 (Z_to_bv 64 strm); C4 (Z_to_bv 64 mode); CB 56 b1; C4 (Z_to_bv 64 wbits); CB 4 b2; C4 (Z_to_bv 64 whave);
   CB 8 b2'; C8 (Z_to_bv 64 win); CB 24 b3;
   C8 (Z_to_bv 64 lc); C8 (Z_to_bv 64 dc); CB 24 b4; C8 (Z_to_bv 64 nx); CB 7008 b5].

 
Lemma layout_ok :
  ZS_SIZE = 112 /\ AddrPS.o_z_stream__state = 56 /\ AddrPS.o_z_stream__zalloc = 64 /\ AddrPS.o_z_stream__zfree = 72
  /\ AddrPS.o_z_stream__opaque = 80
  /\ IST_SIZE = 7176 /\ IS_STRM = 0 /\ AddrPS.o_inflate_state__mode = 8 /\ IS_WBITS = 68
  /\ AddrPS.o_inflate_state__whave = 76 /\ IS_WINDOW = 88
  /\ IS_LENCODE = 120 /\ IS_DISTCODE = 128 /\ IS_NEXT = 160 /\ IS_CODES = 1384 /\ ENOUGH = 1444.
Proof. vm_compute. repeat split. Qed.

Section ZiCopyWalkP.
  Context {rc : runConstT}.

   
  Definition ccX (dst : Z) (a : Z) : Prop := (dst <= a < dst + ZS_SIZE) \/ hook_X a.

   
  Definition no_hookX (A n : Z) : Prop := forall a, A <= a < A + n -> ~ hook_X a.
  

  Definition lib_X (a : Z) : Prop :=
    hook_X a \/ (PAEF_BLOCK <= a < PAEF_BLOCK + 24) \/ (PAEF_EXT <= a < PAEF_EXT + 4096).
  Definition no_libX (A n : Z) : Prop := forall a, A <= a < A + n -> ~ lib_X a.

  Definition copy_walkP : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab : Z) (errv : word)
           (s : inflate_state) (src dst S win : Z) (z0 z1 dj b1 b2 b2' b3 b4 b5 wb : list byte)
           (opq mode wbits whave lc dc nx : Z),
       
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> aef_cells psegsS PAEF_BLOCK PAEF_EXT m d ->
      rw_cells psegsS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsS m ->
      stk psegsS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + ZC_STACK_P <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d -> d_alloc_n d + 2 < 2^31 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
      ids_ok (d_blocks d) (d_alloc_n d) ->
       
      rw_cells psegsS m src (zs_cells z0 S AddrPS.f_fa_zalloc_hook AddrPS.f_fa_zfree_hook opq z1) ->
      0 < src -> src + ZS_SIZE <= 2^47 -> src mod 8 = 0 -> rclient_range (LB ++ LBL) (bv_unsigned sp) src ZS_SIZE -> no_hookX src ZS_SIZE ->
       
      rw_cells psegsS m S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5) ->
      0 < S -> S + IST_SIZE <= 2^47 -> S mod 8 = 0 -> rclient_range (LB ++ LBL) (bv_unsigned sp) S IST_SIZE -> no_hookX S IST_SIZE ->
      0 <= mode < 2^31 -> 0 <= wbits < 2^32 -> codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH ->
      0 <= lc < 2^64 -> 0 <= dc < 2^64 ->
       
      0 <= win ->
      (win <> 0 -> 0 <= wbits <= 15 /\ win + 2^wbits <= 2^47 /\ rw_cells psegsS m win [CB (Z.to_nat (2^wbits)) wb]
                   /\ rclient_range (LB ++ LBL) (bv_unsigned sp) win (2^wbits) /\ no_hookX win (2^wbits)
                   /\ 0 <= whave <= 2^wbits) ->
       
      rw_cells psegsS m dst [CB 112 dj] -> 0 < dst -> dst + ZS_SIZE <= 2^47 -> dst mod 8 = 0 ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) dst ZS_SIZE -> no_libX dst ZS_SIZE -> dst + ZS_SIZE <= ab ->
      (dst + ZS_SIZE <= src \/ src + ZS_SIZE <= dst) -> (dst + ZS_SIZE <= S \/ S + IST_SIZE <= dst) ->
      (win <> 0 -> dst + ZS_SIZE <= win \/ win + 2^wbits <= dst) ->
       
      is_mode s = mode -> is_wbits s = wbits -> is_whave s = whave -> (win = 0 <-> is_window_blk s = None) ->
      implM psegsS (zliftD raw_malloc raw_free req_fa G0 (fun hk => Api14.inflateCopy14_m hk s) d) st
        (fun r st' ms' => let '(res, d') := r in let '(os, rcv) := res in
           exists (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
                  (errv' : word) (nb : list (N * (bptr * Z))) (NL : list block),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1 a2' a3' a4' a5' a6' a7'
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegsS)
             /\ frm0 fc'
              
             /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
             /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 2
             /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
              
             /\ lbl_rel nb NL /\ RHEAP st' (LB ++ NL ++ LBL) m' /\ ps_so st' = ps_so st
             /\ aef_cells psegsS PAEF_BLOCK PAEF_EXT m' d'
             /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ rw_cells psegsS m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
             /\ -2^31 <= rcv < 2^31
             /\ match os with
                | None => rcv <> Z_OK /\ nb = [] /\ NL = []
                           
                          /\ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m'
                          /\ exists dj', rw_cells psegsS m' dst [CB 112 dj']
                | Some s' =>
                    rcv = Z_OK /\ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m'
                    /\ exists (blkS : block) (NS W' : Z),
                         bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk s') = Some blkS /\ NS = blk_addr blkS + HOOK_HDR
                         /\ match is_window_blk s' with
                            | Some bw => exists blkW, bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW
                                                      /\ W' = blk_addr blkW + HOOK_HDR
                            | None => W' = 0
                            end
                         /\ (W' = 0 <-> win = 0)
                         /\ rw_cells psegsS m' NS
                              (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4
                                 (NS + (nx - S)) b5)
                         /\ rw_cells psegsS m' dst (zs_cells z0 NS AddrPS.f_fa_zalloc_hook AddrPS.f_fa_zfree_hook opq z1)
                          
                         /\ (W' <> 0 -> exists wb', rw_cells psegsS m' W' [CB (Z.to_nat (2^wbits)) wb']
                                                    /\ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb)
                end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 src) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 AddrPS.f_inflateCopy) fc None m (seg_rom psegsS)).
End ZiCopyWalkP.
