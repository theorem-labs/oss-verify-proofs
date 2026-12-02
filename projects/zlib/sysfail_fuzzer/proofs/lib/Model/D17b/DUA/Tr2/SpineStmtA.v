(* Machine-generated data computed from the task's compiled program image. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW Require ABase AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A Require RtCellsA ImplA FrameOccA.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA ArmSpecA DriverD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2 Require Import ArmStmtA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.alayout.
Local Notation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablock.
Local Notation al_top := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_top.
Local Notation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Local Notation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.



Definition dslc_cells0A (m : mem) : Prop :=
  rw_cells psegs m AddrA.d_dsl_alloc_armed [C1 (Z_to_bv 8 1)]
  /\ rw_cells psegs m AddrA.d_fa_ready [C1 (Z_to_bv 8 0)]
  /\ rw_cells psegs m AddrA.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)]
  /\ rw_cells psegs m AddrA.d_sc_in [C8 (wz 0)] /\ rw_cells psegs m AddrA.d_sc_out [C8 (wz 0)]
  /\ rw_cells psegs m AddrA.d_sc_dict [C8 (wz 0)] /\ rw_cells psegs m AddrA.d_sc_win [C8 (wz 0)].



Definition glob_shzS (m : mem) : Prop :=
  shz psegs m AddrA.d_dsl_alloc_armed 1 /\ shz psegs m AddrA.d_fa_ready 1 /\ shz0 psegs m AddrA.d_ihdr 48
  /\ shz0 psegs m AddrA.d_sc_in 8 /\ shz0 psegs m AddrA.d_sc_out 8 /\ shz0 psegs m AddrA.d_sc_dict 8
  /\ shz0 psegs m AddrA.d_sc_win 8
  /\ shz0 psegs m PAEF_BLOCK 24 /\ shz0 psegs m PAEF_EXT PAEF_EXT_MAX
  /\ shz0 psegs m RERRNO_A 4
  /\ shz0 psegs m RSTDOUT 232 /\ shz0 psegs m RSTDOUT_BUF 1024.





Definition A_TR_FRAME : Z := 1024.
Definition TR_STACK_A : Z := A_TR_FRAME + ARM_STACK_A.




Definition A_TR_KEEP : Z := ARM_STACK_A.





Definition A_TR_MALLOC_RAS : list Z :=
  [(addr! (AddrA.f_target_run + 0x5e4)); (addr! (AddrA.f_target_run + 0x67c)); (addr! (AddrA.f_target_run + 0x710));
   (addr! (AddrA.f_target_run + 0x7a8))].
Definition A_TR_FREE_RA : Z := (addr! (AddrA.f_target_run + 0x6148)).



Definition atr_unw (L : alayout) (sp ra : word) : list Z :=
  if bv_unsigned sp + 16 <? al_top L then [bv_unsigned ra] else [].
 
Definition atr_cstop (L : alayout) (sp s0 : word) : Prop :=
  ~ (bv_unsigned sp < bv_unsigned s0 /\ bv_unsigned s0 < al_top L - 16 /\ bv_unsigned s0 mod 8 = 0).

Section SpineStmtA.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable zstepD : N -> MD PStateA aptrA zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PStateA aptrA zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
   
  Variable glob_shzA : mem -> Prop.
   
  Variable exit_kitA : mem -> Prop.

  #[local] Abbreviation RUN := (runD_zlibA RESV zstepD zkill_def zkill_inf zser_def zser_inf).

  

  Definition tr_presA (LB : list ablk3) (LF : list ablock) (SP : Z) (m m' : mem) : Prop :=
    forall a, 0 <= a < 2^64 ->
      ((SP <= a < 2^47) \/ in_ablk3 LB a \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.in_block LF a
       \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.in_ranges
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) a /\ ~ alib_w a)
       \/ (exists a', ((SP <= a' < 2^47) \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.in_block LF a')
                      /\ a = shadow_of a')) ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).

  Definition dtarget_run_postA (L : alayout) (RNG : footprint) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (s : PStateA) (LB : list ablk3) (LF : list ablock) (AB lo : Z) (m : mem)
      (r : Z * Z) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    let '(status, n) := r in
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (errv' : word),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz status) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ 0 <= status <= 3 /\ 0 <= n < 2^31
      /\ mem_inv psegs m' /\ frm0 fc' /\ stk psegs m' lo (bv_unsigned sp)
      /\ rw_cells psegs m' RERRNO_A [C4 errv']
      /\ rauxv_okA m' AB
      /\ tr_presA LB LF (bv_unsigned sp) m m'
      /\ AHEAPa L RNG' (psa_m s') (map to_ablock LB ++ LF) m'
      /\ stdout_file m' (psa_so s')
      /\ aef_cellsN psegs PAEF_BLOCK m' n
      /\ stk_shz0 psegs m' (bv_unsigned sp) A_TR_KEEP /\ stk_shw psegs m' (bv_unsigned sp) A_TR_KEEP
      /\ exit_kitA m'.    

  Definition dtarget_run_stmtA : Prop :=
    forall (L : alayout) (RNG : footprint)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem)
           (s : PStateA) (LB : list ablk3) (LF : list ablock) (p : aptrA) (A cap Lc : Z) (content : list Z)
           (AB lo : Z) (errv : word) (bitmap : Z),
       
      AHEAPa L RNG (psa_m s) (map to_ablock LB ++ LF) m -> In (p, A, cap) LB ->
      (forall b, In b LF -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_addr b)
                              (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_addr b
                               + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ab_size b)) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_fake L)
        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_fake L + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.FrameOccA.sm_free L (map to_ablock LB ++ LF) 5 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.FrameOccA.sm_free L (map to_ablock LB ++ LF) 3 ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.FrameOccA.sm_free L (map to_ablock LB ++ LF) 0 ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.FrameOccA.sm_free L (map to_ablock LB ++ LF) 2 ->
      sm_free2A L (map to_ablock LB ++ LF) 3 -> ArmStmtA.atraces_okA L -> exit_kitA m ->    
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV ->
       
      bytes_at psegs m A (map (Z_to_bv 8) content) -> Forall (fun c => 0 <= c < 256) content ->
      zlength content <= cap -> cap <= 2^26 -> 0 <= Lc -> 6 + Lc <= zlength content ->
      cap mod 8 = 0 ->    
      bitmap = hdr_bitmap Lc content ->
      aef_cells0 psegs PAEF_BLOCK PAEF_EXT m bitmap -> dslc_cells0A m ->
       
      rauxv_okA m AB -> bv_unsigned sp <= AB -> AB <= 2^47 ->
      stk psegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - TR_STACK_A ->
      bv_unsigned sp + 128 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_sp0 L ->
       
      rw_cells psegs m RERRNO_A [C4 errv] -> astdout_ptr_cells m ->
      mem_inv psegs m -> frm0 fc ->
      stdout_file m (psa_so s) ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA m ->
      stk_shz0 psegs m (bv_unsigned sp) TR_STACK_A -> stk_shw psegs m (bv_unsigned sp) TR_STACK_A ->
      glob_shzA m -> glob_shzS m ->
      shw psegs m A_DSLC_LO (A_DSLC_HI - A_DSLC_LO) ->    
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.PenvA.penvA_m m ->    
      

      rng RNG lo (al_top L - lo) -> rng RNG (shadow_of lo) (shadow_of (al_top L) - shadow_of lo) ->
      rng RNG lo (bv_unsigned sp - lo) ->
      rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
      rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFake_iface.afake_rng L RNG ->
       
      4096 <= bv_unsigned ra -> bv_unsigned ra <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC ->
      bv_unsigned ra <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC ->
      bv_unsigned ra = AddrA.f_main + 0x174 ->    
      atr_cstop L sp s0 ->
      (forall r, In r A_TR_MALLOC_RAS ->
         In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC :: r :: atr_unw L sp ra)
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_U L)) ->
      In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AFREE_PC :: A_TR_FREE_RA :: atr_unw L sp ra)
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_U L) ->
       
       
      In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC; (AddrA.f_dsl_zalloc + 0x68)] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_U L) ->
      In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.ABase.al_U L) ->
       
      tp = wz RATP_A -> bv_unsigned sp mod 16 = 0 ->
      a0 = wz (A + 2) -> a1 = wz Lc -> a2 = wz (A + 6 + Lc) -> a3 = wz (zlength content - 6 - Lc) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.D6A.ImplA.implMDA RNG (RUN bitmap (hdr_config Lc content) (hdr_payload Lc content)) s
            (fun r s' RNG' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUA.Tr2.AsanW.AFpZone.fpk L RNG RNG'
               /\ dtarget_run_postA L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB LF AB lo m r s' RNG' ms')
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                FR (wz ptarget_run_entry) fc None m (seg_rom psegs)).
End SpineStmtA.
