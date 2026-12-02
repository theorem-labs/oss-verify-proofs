(* Machine-generated data computed from the task's compiled program image. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipOutputLayoutAU GzipOutputCtxAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipUserPlacement.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipInputLayoutAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadPlace.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateHead InflateCarDef GzHeader
  InflateIeqApi.
Import -(notations) ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUo.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21 Require Ck6aStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2wStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_infwStmt. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiBackStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_d2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcHkStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcU2DtU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadAt.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).



Definition IIZ_MRA : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateInit_ + 0x138.


Definition UPW_MRA : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_updatewindow + 0xf4.


Definition IEZ_FREE_RAS : list Z := [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateEnd + 0x138; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflateEnd + 0x168].
 
Definition IIZ_STACK_A : Z := A_d2wStmt.D2W_STACK_A.
Definition IEZ_STACK_A : Z := A_d2wStmt.D2W_STACK_A.


Definition IIZ_LO_A : Z := A_d2wStmt.D2W_LO_A.
Definition IEZ_LO_A : Z := A_d2wStmt.D2W_LO_A.
Definition INFZ_STACK_A : Z := A_infwStmt.INFW_STACK_A.



Definition ziz_strm0A (nin : word) (j1 j2 : list byte) : list cell :=
  [C8 nin; C4 (wz 0); CB 52 j1; C8 (wz 0); C8 (wz 0); C8 (wz 0); CB 24 j2].

 
Definition zcXA (a : Z) : Prop := (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12) \/ (RERRNO_A <= a < RERRNO_A + 4).
 
Definition iizX (pv a : Z) : Prop := (pv + 12 <= a < pv + A_i2wStmt.ZSTRM_SIZE_A) \/ zcXA a.
 
Definition infzX (BM : N -> option ablk3) (pv : Z) (ist : inflate_state) (outp ocap a : Z) : Prop :=
  LibRepA.fp_strmA pv a \/ LibRepA.fp_blksA BM (LibRepA.inf_blksA ist) a \/ (outp <= a < outp + ocap) \/ zcXA a.

 
Definition zc_ie_freesA (ist : inflate_state) : list N :=
  match is_window_blk ist with Some b => [b; is_self_blk ist] | None => [is_self_blk ist] end.

Section ZcHkStmtIA.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

  

  Definition infz_postA (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (L : alayout) (RNG : footprint)
      (d : DS) (s : PStateA) (LB LBL : list ablk3) (FK : list ablock) (HA : Z -> option Z)
      (lo pv inp outp out_cap : Z) (inb : list Z) (ist : inflate_state) (m : mem) (input_errno : word)
      (r : ((inflate_state * ZRet) * gz_header) * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    let '(res, d') := r in let '(ir, _) := res in let '(ist', zr) := ir in
    ITreeAU2.fp_le RNG RNG' /\
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem)
           (nb : list (N * (aptrA * Z))) (NL : list ablk3),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (zr_rc zr)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegsAUS)
      /\ frm0 fc'
       
      /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d')
      /\ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 1
      /\ (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') /\ List.NoDup (map fst nb)
       
      /\ LibRepA.lbl_relA nb NL
      /\ AHEAPa L RNG' (psa_m s') (map to_ablock (LB ++ NL ++ LBL) ++ FK) m' /\ psa_so s' = psa_so s
      /\ aef_cells psegsAUS PAEF_BLOCK PAEF_EXT m' d'
       
      /\ mem_inv psegsAUS m' /\ RtCellsA.rt_cellsA m' /\ rw_cells psegsAUS m' RERRNO_A [C4 (if Z.eqb (d_alloc_n d') (d_alloc_n d) then input_errno else if aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) then Z_to_bv 64 12 else input_errno)]
      /\ stk psegsAUS m' lo (bv_unsigned sp) /\ stk_shz0 psegsAUS m' (bv_unsigned sp) INFZ_STACK_A
       
      /\ (forall a, 0 <= a < 2^64 ->
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK)
              (bv_unsigned sp) a -> ~ infzX (LibRepA.bmapA (d_blocks d) LBL) pv ist outp out_cap a ->
            m' (wa a) = m (wa a) /\ (wview psegsAUS m (wa a) <> None -> wview psegsAUS m' (wa a) <> None))
       
      /\ -2^31 <= zr_rc zr < 2^31
      /\ Permutation (map fst nb ++ LibRepA.inf_blksA ist) (LibRepA.inf_blksA ist')
      /\ ZiRepA.srep_infA_hz (ZRepA.hka_za ZcHkStmtA.HKA_ZC) (ZRepA.hka_zf ZcHkStmtA.HKA_ZC)
           (ZRepA.hka_hdr ZcHkStmtA.HKA_ZC) m' (LibRepA.bmapA (nb ++ d_blocks d) (NL ++ LBL)) HA pv (zr_strm zr) ist'
      /\ A_infwStmt.zi_cursorsA m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr)
           (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr))
      /\ (exists junk', rw_cells psegsAUS m' outp [CB (length (zr_output zr)) (Stdio.to_bytes (zr_output zr));
                                             CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk'])
      /\ -4 <= zr_consumed zr <= zlength inb /\ zlength (zr_output zr) <= out_cap
      /\ Forall (fun b => 0 <= b < 256) (zr_output zr)
      /\ InflateCarDef.CAR ist' /\ is_head ist' = 0.

  

  Definition inflate_zcA : Prop :=
    forall (L : alayout) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : DS) (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (LB LBL : list ablk3) (FK : list ablock)
           (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo pv flush inp outp out_cap : Z)
           (inb : list Z) (z : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zstrm) (ist : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state) (junk : list byte),
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.zi_hook_preA AI RESV L RNG d s LB LBL FK m ra sp tp fc lo INFZ_STACK_A ->
      bv_unsigned sp < 2^47 -> forall input_errno : word, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RERRNO_A [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C4 input_errno] ->
      

      In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L) ->
      In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_PC; UPW_MRA]
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L) ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.uar_on OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shbase_ok OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free L (map OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.to_ablock (LB ++ LBL) ++ FK) 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.afake_rng L RNG ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L)
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FAKESZ) ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.srep_infA_hz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.hka_za OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcHkStmtA.HKA_ZC) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.hka_zf OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcHkStmtA.HKA_ZC) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZRepA.hka_hdr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc.ZcHkStmtA.HKA_ZC)
        m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) HA pv z ist ->
      pv mod 8 = 0 -> (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.in_blocksA (LB ++ LBL) pv 112 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiBackStmtA.in_fake_listA FK pv 112) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.zi_apartA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) pv ist lo sp ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.zi_strm_fpA RNG m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) pv ist ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateCarDef.CAR ist -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_head ist = 0 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.zi_cursorsA m pv inp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb) outp out_cap ->
      

      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m inp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Stdio.to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb + 4 < 2^31 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= inp - 4 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng (inp - 4) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb + 4) ->
      GzipInputLayoutAU.allocated L (LB ++ LBL) inp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb) ->
      (inp + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb <= lo \/ bv_unsigned sp <= inp - 4) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.slice_okIA RNG m inp (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb) ->
      (forall a, inp - 4 <= a < inp + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb ->
         ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_strmA pv a /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_blksA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.inf_blksA ist) a) ->
      

      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m outp [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 -> 0 < outp -> GzipOutputLayoutAU.location outp out_cap ->
      (outp + out_cap <= lo \/ bv_unsigned sp <= outp) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG outp out_cap -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng outp out_cap ->
      (0 < out_cap ->
         OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng outp out_cap
         /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.in_blocksA (LB ++ LBL) outp out_cap \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiBackStmtA.in_fake_listA FK outp out_cap \/ GzipUserPlacement.fixed (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) outp out_cap)
         /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_irwStmt.slice_okIA RNG m outp out_cap) ->
      (forall a, outp <= a < outp + out_cap ->
         ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_strmA pv a /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.fp_blksA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.inf_blksA ist) a
         /\ ~ (inp - 4 <= a < inp + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb) /\ ~ zcXA a) ->
      (out_cap = 0 -> ~ (pv < outp < pv + 112) /\ ~ (inp - 4 < outp < inp + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.zlength inb)
        /\ ~ (exists b blk, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.inf_blksA ist) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.d_blocks d) LBL b = Some blk
                            /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr blk < outp < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_addr blk + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.ab3_size blk)) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_NO_FLUSH <= flush <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_TREES ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.INF_LENFIX_A 2048 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.INF_DISTFIX_A 128 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.INF_ORDER_A 38 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AUB21.Ck6aStmt.ck_tabs_shz0 m ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_inflate_table__lbase 62 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_inflate_table__lext 62 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_inflate_table__dbase 64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_inflate_table__dext 64 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.zliftD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.req_zc OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZHooksD.G0
           (fun hk => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateHead.inflate_hm OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ivar_16 hk ist (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.mkZCall inb out_cap z) flush OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.GzHeader.gz_header_zero) d) s
        (infz_postA ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv inp outp out_cap
           inb ist m input_errno)
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 t3 t4 t5 t6)
            FR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_infwStmt.A_INFLATE) fc None m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS)).

  

End ZcHkStmtIA.
