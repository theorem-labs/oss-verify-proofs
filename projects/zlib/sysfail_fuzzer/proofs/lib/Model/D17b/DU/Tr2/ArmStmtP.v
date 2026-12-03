(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocate ArmStmtP to the zlib scripted driver library. *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU Require AddrU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Tr2 Require Import PSpFrame.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep ArmSpec SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU Require ExitKitU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import BudDef.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Export DslZlibD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Notation mem := (word -> option byte).
#[local] Abbreviation DS := (dstate bptr zt zobj).

 
 
 


Definition P_DEFLATE_END   : Z := AddrU.f_deflateEnd.    
Definition P_INFLATE_END   : Z := AddrU.f_inflateEnd.    
Definition P_SER_RA_SNAP   : Z := (addr! (AddrU.f_target_run + 0x41c)).    
Definition P_SER_RA_OBJ    : Z := (addr! (AddrU.f_target_run + 0x269c)).   


Definition plib_w (a : Z) : Prop :=
  (PLIB_W_LO <= a < PLIB_W_HI) \/ ralloc_static a \/ (RSTDOUT <= a < RSTDOUT + 232) \/ (RSTDOUT_BUF <= a < RSTDOUT_BUF + 1024).
 
Definition prelro_cells0 (m : mem) : Prop := forall a, PRELRO_LO <= a < PRELRO_HI -> m (wz a) = None.
Definition ARM_STACK_P  : Z := 65536.
Definition KILL_STACK_P : Z := 16384.
Definition SER_STACK_P  : Z := 16384.

Section ArmStmtP.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr zt zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr zt zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr zt zobj unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  

  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option zobj -> Z -> Prop.

   
  Record actxP : Type := ACTX {
    ac_sp : Z;           
    ac_gp : Z;           
    ac_buf : block;      
    ac_lb : list block;  
    ac_pay : Z;          
    ac_cfg : Z;          
    ac_lo : Z;           
    ac_ab : Z;           
    ac_k : pconst        
  }.

  

  Definition PCONSTS_any (F : actxP) (m : mem) : Prop :=
    exists af rp : Z, PCONSTS m (ac_sp F) (ac_k F) af rp.

  

  Definition scratch_ok (m : mem) (d : DS) (LA : list block) : Prop :=
    zt_in_ok (d_t d) = true /\ zt_out_ok (d_t d) = true /\ zt_dict_ok (d_t d) = true /\ zt_win_ok (d_t d) = true
    /\ exists (LA0 : list block) (p1 p2 p3 p4 : bptr) (A1 A2 A3 A4 : Z) (j1 j2 j3 : list byte),
         LA = LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]
         /\ rw_cells psegs m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))]
         /\ rw_cells psegs m (A1 + 16) [CB 8192 j1] /\ rw_cells psegs m (A2 + 16) [CB 16384 j2] /\ rw_cells psegs m (A3 + 16) [CB 32768 j3].
   
  Definition lib_arena (LA : list block) : list block := firstn (length LA - 3) LA.
  

  Definition pay_arena (LA : list block) : list block := firstn (length LA - 4) LA.
   
  Definition pws (c : vmc) : list Z := map (fun x : Z * Z * Z => snd (fst x)) (mv_h c).

   
  Definition MemInvPc (F : actxP) (d : DS) (s : PState) (m : mem) (c : vmc) : Prop :=
    exists (LA LBL : list block) (errv : word),
      VAT psegs m (ac_sp F + P_V_OFF) c /\ vm_rel hp (ac_pay F) (ac_cfg F) d c /\ vm_wf d
      /\ PCONSTS_any F m                                                             
      /\ arena_chain psegs m (mv_arena c) (d_arena d) LA /\ scratch_ok m d LA
      /\ RHEAP s (ac_lb F ++ LA ++ LBL) m /\ librep m d (pws c) LA LBL
      /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m d
      /\ stdout_file m (ps_so s)
      /\ bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))
      /\ blk_addr (ac_buf F) <= ac_cfg F /\ ac_cfg F + zlength (d_cfg d) <= ac_pay F
      /\ ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
      /\ rw_cells psegs m RERRNO [C4 errv] /\ stdout_ptr_cells m /\ prelro_cells0 m
      /\ mem_inv psegs m /\ stk psegs m (ac_lo F) (ac_sp F) /\ rauxv_ok m (ac_ab F).
  Definition MemInvP (F : actxP) (d : DS) (s : PState) (m : mem) : Prop := exists c : vmc, MemInvPc F d s m c.

  

  Definition MemInvPKc (F : actxP) (i : N) (pv : Z) (d : DS) (s : PState) (m : mem) (c : vmc) (LA LBL : list block) : Prop :=
    exists (errv : word),
      VAT psegs m (ac_sp F + P_V_OFF) c /\ vm_rel hp (ac_pay F) (ac_cfg F) (hclr i d) c /\ vm_wf d
      /\ PCONSTS_any F m                                                             
      /\ arena_chain psegs m (mv_arena c) (d_arena d) LA /\ scratch_ok m d LA
      /\ RHEAP s (ac_lb F ++ LA ++ LBL) m /\ librep m d (set_nthN i (pws c) pv) LA LBL
      /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m d
      /\ stdout_file m (ps_so s)
      /\ bytes_at psegs m (ac_pay F) (to_bytes (d_prog d)) /\ bytes_at psegs m (ac_cfg F) (to_bytes (d_cfg d))
      /\ blk_addr (ac_buf F) <= ac_cfg F /\ ac_cfg F + zlength (d_cfg d) <= ac_pay F
      /\ ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F)
      /\ rw_cells psegs m RERRNO [C4 errv] /\ stdout_ptr_cells m /\ prelro_cells0 m
      /\ mem_inv psegs m /\ stk psegs m (ac_lo F) (ac_sp F) /\ rauxv_ok m (ac_ab F).
  Definition MemInvPK (F : actxP) (i : N) (pv : Z) (d : DS) (s : PState) (m : mem) : Prop :=
    exists (c : vmc) (LA LBL : list block), MemInvPKc F i pv d s m c LA LBL.

   
  Definition pclient (F : actxP) (W : Z -> Prop) (a : Z) : Prop :=
    (ac_sp F <= a /\ ~ W a) \/ in_block (ac_lb F) a \/ (PRELRO_LO <= a < GLOBALS_TOP /\ ~ plib_w a).
  Definition presP (F : actxP) (W : Z -> Prop) (m m' : mem) : Prop :=
    forall a, 0 <= a < 2^64 -> pclient F W a -> m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).
  Definition winVP (F : actxP) (a : Z) : Prop := ac_sp F + P_V_OFF <= a < ac_sp F + P_V_OFF + 648.
  Definition winVSP (F : actxP) (a : Z) : Prop := winVP F a \/ ac_sp F + P_S_OFF <= a < ac_sp F + P_S_OFF + 20.    
  

  Definition winArmP (F : actxP) (a : Z) : Prop :=
    (ac_sp F <= a < ac_sp F + P_BANDC_OFF) \/ (ac_sp F + 64 <= a < ac_sp F + P_BAND_OFF) \/ (ac_sp F + 144 <= a < ac_sp F + P_BANDB_OFF)
    \/ (ac_sp F + P_S_OFF <= a < ac_sp F + P_SAVES_OFF).

  

  Definition pscratch (F : actxP) (m : mem) : Prop :=
    (exists scr : list byte, rw_cells psegs m (ac_sp F) [CB 48 scr])
    /\ (exists sc2 : list byte, rw_cells psegs m (ac_sp F + 64) [CB 32 sc2])
    /\ (exists sc3 : list byte, rw_cells psegs m (ac_sp F + 144) [CB 8 sc3])
    /\ (exists hl : list byte, rw_cells psegs m (ac_sp F + P_S_OFF) [CB 240 hl])
    /\ (exists loc : list byte, rw_cells psegs m (ac_sp F + P_LOCALS_OFF) [CB 56 loc]).

   
  Definition pactx_ok (F : actxP) : Prop :=
    ac_sp F mod 16 = 0 /\ ATOP <= ac_lo F /\ ac_lo F + ARM_STACK_P <= ac_sp F /\ ac_sp F + P_TR_FRAME <= ac_ab F /\ ac_ab F <= 2^47
    /\ In (ac_buf F) (ac_lb F).

   
   
   
   
  Definition arm_regsP (F : actxP) (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 : word) : bvmap 5 word :=
    mkR ra (wz (ac_sp F)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2
        (wz P_FNV_BASIS) (wz 8) s5 (wz (ac_sp F + P_VH_OFF)) (wz 255) (wz PDSL_STATICS) (wz (ac_sp F + P_VH_END))
        s10 (wz 1) t3 t4 t5 t6.

  Definition arm_postP (F : actxP) (k : N) (d : DS) (m : mem) (gp tp : word)
      (r : unit * DS) (s' : PState) (ms' : machine_state) : Prop :=
    let '(_, d') := r in
    exists (ra t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (arm_regsP F ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6)
               FR' (wz P_ARM_EXIT) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ MemInvP F d' s' m' /\ pscratch F m' /\ presP F (winArmP F) m m'
      /\ fl_rel (Z.of_N k) d d'.
  


  Definition arm_stmtP (k : N) : Prop :=
    forall (F : actxP) (d : DS) (s : PState)
           (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      pactx_ok F -> MemInvP F d s m -> pscratch F m -> dinv d -> arm_room d ->
      d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->      
      d_nbits d = 0 ->      
      gp = wz (ac_gp F) -> tp = wz RATP -> s5 = wz (Z.of_N k) -> frm0 fc ->
      implM psegs (bindD (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) k)
                         (fun r => accountD (Z.of_N k) r) d) s
            (arm_postP F k d m gp tp)
            (MS (arm_regsP F ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6)
                FR (wz (P_ARM_ENTRY k)) fc None m (seg_rom psegs)).
  

  Definition mutate_stmtP : Prop := arm_stmtP 27%N.
   
  Definition arm_stmtPx (k : N) : Prop :=
    forall (F : actxP) (d : DS) (s : PState)
           (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      pactx_ok F -> MemInvP F d s m -> pscratch F m -> dinv d -> arm_room d ->
      d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
      d_nbits d = 0 ->
      gp = wz (ac_gp F) -> tp = wz RATP -> s5 = wz (Z.of_N k) -> frm0 fc -> ExitKitU.exit_kitU m ->
      implM psegs (bindD (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) k)
                         (fun r => accountD (Z.of_N k) r) d) s
            (arm_postP F k d m gp tp)
            (MS (arm_regsP F ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6)
                FR (wz (P_ARM_ENTRY k)) fc None m (seg_rom psegs)).
  Lemma arm_stmtPx_of : forall k, arm_stmtP k -> arm_stmtPx k.
  Proof. intros k H. unfold arm_stmtPx. intros. apply H; assumption. Qed.
  

  Definition arm_stmtPxB (k : N) : Prop :=
    forall (F : actxP) (d : DS) (s : PState)
           (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      pactx_ok F -> MemInvP F d s m -> pscratch F m -> dinv d -> arm_room d ->
      d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
      d_nbits d = 0 ->
      gp = wz (ac_gp F) -> tp = wz RATP -> s5 = wz (Z.of_N k) -> frm0 fc -> ExitKitU.exit_kitU m -> bud_pre d ->
      implM psegs (bindD (dtD_step (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf) k)
                         (fun r => accountD (Z.of_N k) r) d) s
            (fun r s' ms' => arm_postP F k d m gp tp r s' ms' /\ bud_post (snd r))
            (MS (arm_regsP F ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s10 t3 t4 t5 t6)
                FR (wz (P_ARM_ENTRY k)) fc None m (seg_rom psegs)).

   
   
   
  

  Definition presA (LA : list block) (pv : Z) (m m' : mem) : Prop :=
    forall a, in_block LA a -> ~ (pv <= a < pv + 112) -> m' (wa a) = m (wa a).
  

  Definition kill_postP (F : actxP) (LA : list block) (pv : Z) (c : vmc) (dc : DS) (m : mem) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (r : unit * DS) (s' : PState) (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ MemInvPc F (snd r) s' m' c /\ presP F (fun _ => False) m m' /\ presA LA pv m m'
      /\ (forall a, bv_unsigned sp <= a < 2^64 -> m' (wa a) = m (wa a))
      /\ dinv (snd r) /\ kill_frame dc (snd r)
      /\ (forall a, 0 <= a < 2^64 -> in_block (ac_lb F ++ LA) a -> wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).    

  

  Definition kill_stmtP (entry : Z) (act : DS -> Monad.M PState (unit * DS)) (pv : Z) (F : actxP) (i : N) (d : DS) : Prop :=
    forall (s : PState)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem) (c : vmc) (LA LBL : list block),
      pactx_ok F -> MemInvPKc F i pv d s m c LA LBL -> dinv d ->
      ac_sp F - ARM_STACK_P + KILL_STACK_P <= bv_unsigned sp <= ac_sp F -> bv_unsigned sp mod 16 = 0 ->
      gp = wz (ac_gp F) -> tp = wz RATP -> bv_unsigned ra mod 2 = 0 -> a0 = wz pv -> frm0 fc ->
      implM psegs (act (hclr i d)) s (kill_postP F LA pv c (hclr i d) m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                FR (wz entry) fc None m (seg_rom psegs)).

   
   
   
   
  Definition PS_cells0 (m : mem) (F : actxP) : Prop :=
    rw_cells psegs m (ac_sp F + P_S_OFF) [C8 (wz fnv_basis); C8 (wz 0); C4 (wz 0)].
  Definition PS_cellsN (m : mem) (F : actxP) (stream : list Z) : Prop :=
    let acc := firstn (Z.to_nat 4194304) stream in
    rw_cells psegs m (ac_sp F + P_S_OFF)
      [C8 (wz (fnv64 acc)); C8 (wz (zlength acc)); C4 (wz (if zlength stream <=? 4194304 then 0 else 1))].    

  Definition ser_postP (F : actxP) (m : mem) (stream : list Z) (d : DS) (s : PState) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (ms' : machine_state) : Prop :=
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               FR' (ret_pc ra) fc' None m' (seg_rom psegs)
      /\ frm0 fc' /\ MemInvP F d s m' /\ PS_cellsN m' F stream /\ presP F (winVSP F) m m'.

  

  Definition ser_stmtP (kind : Z) (streamf : DS -> zobj -> Z -> option (list Z)) : Prop :=
    forall (F : actxP) (d : DS) (s : PState) (c : vmc) (i : N) (o : zobj) (n : Z) (stream : list Z)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (m : mem),
      pactx_ok F -> MemInvPc F d s m c -> dinv d -> PS_cells0 m F ->
      (i < 16)%N -> nthN i (d_h d) h_empty = {| h_kind := kind; h_p := Some o; h_n := n |} -> streamf d o n = Some stream ->
      sp = wz (ac_sp F) -> gp = wz (ac_gp F) -> tp = wz RATP -> (ra = wz P_SER_RA_SNAP \/ ra = wz P_SER_RA_OBJ) ->
      a0 = wz kind -> a1 = wz (nthN i (pws c) 0) -> a2 = wz n -> a3 = wz (ac_sp F + P_S_OFF) -> frm0 fc ->
      evt psegs (ser_postP F m stream d s ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              FR (wz P_DSL_SERIALIZE) fc None m (seg_rom psegs)).

   
  Definition ser_def_streamf (d : DS) (o : zobj) (n : Z) : option (list Z) :=
    match o with ZO_def z ds => Some (zser_def (d_t d) n z ds) | _ => None end.
  Definition ser_inf_streamf (d : DS) (o : zobj) (n : Z) : option (list Z) :=
    match o with ZO_inf z st => Some (zser_inf (d_t d) n z st) | _ => None end.
   
  Definition ser_bytes_streamf (d : DS) (o : zobj) (n : Z) : option (list Z) :=
    match o with ZO_raw bs | ZO_zbuf bs => Some bs | _ => None end.

   
   
   
  

  Definition begun_ok (m : mem) (d : DS) : Prop :=
    Forall (fun e => e = h_empty) (d_h d) /\ d_blocks d = [] /\ zt_heads (d_t d) = [] /\ zt_ibufs (d_t d) = [] /\ zt_ihdr (d_t d) = 0
    /\ 1 <= zt_next_hid (d_t d).    
   
  Definition arena_blocks_of (d : DS) (LA : list block) : Prop :=
    map (fun b : block => fst (fst b)) LA = map fst (d_arena d).

  

  Definition lr_file_stmt : Prop :=
    forall m d ps LA LBL i kind o bs pv, librep m d ps LA LBL -> (i < 16)%N -> nthN i (d_h d) h_empty = h_empty ->
        (kind = K_RAW /\ o = ZO_raw bs) \/ (kind = K_ZBUF /\ o = ZO_zbuf bs) -> 0 < pv < 2^64 -> bytes_at psegs m pv (to_bytes bs) ->
        (exists p A t, In (p, A, t) (pay_arena LA) /\ pv = A + 16 /\ 16 + zlength bs <= t) ->
         
        (forall j, (j < 16)%N -> j <> i -> h_p (nthN j (d_h d) h_empty) <> None -> nthN j ps 0 <> pv) ->
        forall (m0 : mem) (d0 : DS) ps0 LA0 LBL0 blk, librep m0 d0 ps0 LA0 LBL0 -> d_t d0 = d_t d -> LA = blk :: LA0 ->
        (forall a, pv <= a < pv + zlength bs -> ~ (PDSL_STATICS <= a < PDSL_STATICS + 88) /\ ~ in_block (lib_arena LA0) a) ->
        librep m (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o; h_n := zlength bs |})) (set_nthN i ps pv) LA LBL.

  Record arm_machP : Prop := mkArmMachP {
     
    

    lr_frame : forall m m' d ps LA LBL, librep m d ps LA LBL ->
        (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PLIB_W_LO <= a < PLIB_W_HI)) -> m' (wa a) = m (wa a)) ->
        arena_blocks_of d LA -> librep m' d ps LA LBL;
    

    lr_frame_s : forall m m' d ps LA LBL, librep m d ps LA LBL ->
        (forall a, (in_block LBL a \/ in_block (lib_arena LA) a \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)) -> m' (wa a) = m (wa a)) ->
        arena_blocks_of d LA -> librep m' d ps LA LBL;
     
    lr_vm : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d -> d_arena d' = d_arena d ->
        librep m d' ps LA LBL;
    

    lr_clear : forall m d ps LA LBL i, librep m d ps LA LBL -> lib_payload (h_p (nthN i (d_h d) h_empty)) = false ->
        librep m (hclr i d) (set_nthN i ps 0) LA LBL;
     
    lr_arena : forall m d ps LA LBL b p A n, d_arena d = (p, n) :: d_arena b -> d_h d = d_h b -> d_t d = d_t b ->
        d_blocks d = d_blocks b -> librep m b ps LA LBL -> librep m d ps ((p, A, n) :: LA) LBL;    
     
    

     
    

    lr_begin : forall m d ps (p1 p2 p3 p4 : bptr) (A1 A2 A3 A4 : Z) (cs40 : list cell),
        begun_ok m d -> ps = repeat 0 16%nat -> length (d_h d) = 16%nat -> zt_win (d_t d) = arr_make (Z.of_N SC_WIN) 0 ->
        cells_size cs40 = 40%nat -> rw_cells psegs m PDSL_STATICS cs40 ->
        rw_cells psegs m (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]] ->     
        rw_cells psegs m (PDSL_STATICS + 40) [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
        rw_cells psegs m (A4 + 16) [CB (Z.to_nat 32768) (repeat (Z_to_bv 8 0) (Z.to_nat 32768))] ->
        librep m d ps [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] [];
     
    lr_empty : forall m d ps LA LBL, librep m d ps LA LBL -> Forall (fun e => h_kind e = 0) (d_h d) -> LBL = [] /\ d_blocks d = [];
     
    lr_statics : forall m d ps LA LBL, librep m d ps LA LBL -> exists cs, cells_size cs = 88%nat /\ rw_cells psegs m PDSL_STATICS cs;
     
    lr_fa_ready : forall m d ps LA LBL, librep m d ps LA LBL -> rw_cells psegs m (PDSL_STATICS + 4) [CB 1 [Z_to_bv 8 1]];
     
    lr_bytes : forall m d ps LA LBL i o bs, librep m d ps LA LBL -> (i < 16)%N ->
        h_p (nthN i (d_h d) h_empty) = Some o -> (o = ZO_raw bs \/ o = ZO_zbuf bs) ->
        h_n (nthN i (d_h d) h_empty) = zlength bs /\ bytes_at psegs m (nthN i ps 0) (to_bytes bs)
        /\ exists p A t, In (p, A, t) (lib_arena LA) /\ nthN i ps 0 = A + 16 /\ 16 + zlength bs <= t;
     
    lr_kinds : forall m d ps LA LBL e, librep m d ps LA LBL -> In e (d_h d) ->
        (h_kind e = K_DEF <-> exists z ds, h_p e = Some (ZO_def z ds)) /\ (h_kind e = K_INF <-> exists z st, h_p e = Some (ZO_inf z st))
        /\ (h_kind e = 0 -> h_p e = None) /\ (exists pv, hp (h_p e) pv /\ 0 <= pv < 2^64)
        /\ (h_kind e = K_RAW <-> exists bs, h_p e = Some (ZO_raw bs)) /\ (h_kind e = K_ZBUF <-> exists bs, h_p e = Some (ZO_zbuf bs));
    lr_hp_none : forall pv, hp None pv <-> pv = 0;
    lr_hp_some : forall o pv, 0 < pv < 2^64 -> hp (Some o) pv;    
    lr_hp_nz : forall o pv, hp (Some o) pv -> 0 < pv;    
    

    lr_zstrm : forall m d ps LA LBL i o, librep m d ps LA LBL -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some o ->
        lib_payload (Some o) = true -> exists p A t, In (p, A, t) (lib_arena LA) /\ A + 16 <= nthN i ps 0 /\ nthN i ps 0 + 112 <= A + t;
     
    am_step : forall k, (k < 28)%N -> k <> 27%N -> arm_stmtPxB k;    
     
    am_kill_def : forall F d i z ds pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
        kill_stmtP P_DEFLATE_END (zkill_def z ds) pv F i d;
    am_kill_inf : forall F d i z st pv, h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
        kill_stmtP P_INFLATE_END (zkill_inf z st) pv F i d;
     
    am_ser_def : ser_stmtP K_DEF ser_def_streamf;
    am_ser_inf : ser_stmtP K_INF ser_inf_streamf;
     
    am_ser_raw : ser_stmtP K_RAW ser_bytes_streamf;
    am_ser_zbuf : ser_stmtP K_ZBUF ser_bytes_streamf;
    

    lr_ser_nowin13 : forall m d ps LA LBL i z ds, librep m d ps LA LBL ->
        h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) -> dslp_win13 ds = false
  }.
End ArmStmtP.
