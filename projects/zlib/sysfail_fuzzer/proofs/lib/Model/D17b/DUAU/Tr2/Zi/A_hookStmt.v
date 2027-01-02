(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD.    
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
Local Notation mem := (word -> option byte).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.alayout.
Local Notation HB p A n := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p) A n).

Definition A_FA_ZALLOC : Z := AddrAU.f_fa_zalloc_hook.             
Definition A_FA_ZFREE : Z := AddrAU.f_fa_zfree_hook.               
 
Definition A_HOOK_MRA : Z := AddrAU.f_fa_zalloc_hook + 0x5c.      
 
Definition HOOK_HDR_A : Z := 32.
 
Definition HOOK_STACK_A : Z := 32 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK.



Definition hook_ciA (CI : list (Z * Z)) : Prop :=
  (exists iv, In iv CI /\ fst iv <= AddrAU.d_fa_n /\ AddrAU.d_fa_n + 4 <= snd iv)
  /\ (exists iv, In iv CI /\ fst iv <= PAEF_BLOCK /\ PAEF_BLOCK + 24 <= snd iv)
  /\ (exists iv, In iv CI /\ fst iv <= PAEF_EXT /\ PAEF_EXT + PAEF_EXT_MAX <= snd iv).

 
Definition hook_XA (a : Z) : Prop :=
  (PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12) \/ (AddrAU.d_fa_n <= a < AddrAU.d_fa_n + 4).

Section HookA.
  Context {rc : runConstT}.

   
  Definition hpresA (CI : list (Z * Z)) (LB : list ablock) (sp : Z) (X : Z -> Prop) (m m' : mem) : Prop :=
    forall a, 0 <= a < 2^64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI LB sp a -> ~ X a ->
      m' (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m' (wa a) <> None).

  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
   
  Variable garb : Z -> Z -> Z.

  

  Definition zalloc_hook_postA (ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB : list ablock) (sp lo items size : Z) (m : mem)
      (r : option (N * (Z -> Z)) * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    let '(o, d') := r in
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le RNG RNG' /\
    exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem) (nb : list (N * (aptrA * Z)))
           (NL : list ablock),
      ms' = MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP_A) t0 t1 t2 s0 s1
                    (Z_to_bv 64 (match NL with [blk] => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ab_addr blk + HOOK_HDR_A
                                               | _ => 0 end))
                    a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom psegs)
       
      /\ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (DslBytes.m32 (d_alloc_n d + 1))
      /\ match o with
         | None => nb = [] /\ NL = []
         | Some (b, _) => b = Z.to_N (d_alloc_n d)
                          /\ exists p A, nb = [(b, (p, req_fa items size))] /\ NL = [HB p A (req_fa items size)]
         end
       
      /\ AHEAPa L RNG' (psa_m s') (NL ++ LB) m' /\ psa_so s' = psa_so s
      /\ (forall blk, In blk NL ->
            rw_cells psegs m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ab_addr blk) [C8 (Z_to_bv 64 (items * size))]
            /\ (exists body, rw_cells psegs m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ab_addr blk + HOOK_HDR_A)
                                      [CB (Z.to_nat (items * size)) body])
            /\ rng RNG' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ab_addr blk) (req_fa items size)
            /\ rng RNG' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.ab_addr blk))
                   (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shlen (req_fa items size + 7)))
      /\ aef_cells psegs PAEF_BLOCK PAEF_EXT m' d'
      /\ mem_inv psegs m' /\ stk psegs m' lo sp /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m'
      /\ hpresA CI LB sp hook_XA m m'.

   
  Definition zalloc_hookA : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB : list ablock) (m : mem)
           (ra gp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (sp lo items size : Z),
      AHEAPa L RNG (psa_m s) LB m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aresv_ok L RESV -> hook_ciA CI ->
      mem_inv psegs m -> stk psegs m lo sp -> ATOP + 4096 <= lo -> lo <= sp - HOOK_STACK_A -> sp mod 16 = 0 ->
      sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.al_top L ->
       
      In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC; A_HOOK_MRA] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
      In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_PC] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.al_U L) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
       
      aef_cells psegs PAEF_BLOCK PAEF_EXT m d ->
      0 <= d_sched32 d < 2^32 -> 0 <= d_alloc_n d < 2^32 -> Forall (fun b => 0 <= b < 256) (d_cfg d) ->
       
      0 <= items < 2^32 -> 0 <= size < 2^32 -> HOOK_HDR_A + items * size <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.AREQMAX ->
       
      rng RNG lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.al_top L - lo) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
      implMDA RNG (zliftD (amallocD RESV) afreeD req_fa garb (fun hk => zalloc hk items size) d) s
        (zalloc_hook_postA ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L RNG d s LB sp lo items size m)
        (MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP_A) t0 t1 t2 s0 s1 a0 (Z_to_bv 64 items) (Z_to_bv 64 size)
                 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 A_FA_ZALLOC) fc None m (seg_rom psegs)).

  

  Definition zfree_hook_postA (ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB : list ablock) (p : aptrA) (b : N) (sp lo : Z) (m : mem)
      (r : unit * DS) (s' : PStateA) (RNG' : footprint) (ms' : machine_state) : Prop :=
    let '(_, d') := r in
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AFpZone.fpk L RNG RNG' /\    
    exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP_A) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom psegs)
      /\ d' = sd_blocks d (blk_remove b (d_blocks d))
      /\ AHEAPa L RNG' (psa_m s') (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.lb_remove p LB) m' /\ psa_so s' = psa_so s
      /\ mem_inv psegs m' /\ stk psegs m' lo sp /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m'
      /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aheap_pres CI
           (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.lb_remove p LB) sp m m'.

  

  Definition zfree_hookA : Prop :=
    forall (L : alayout) (RNG : footprint) (d : DS) (s : PStateA) (LB : list ablock) (m : mem)
           (ra gp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (sp lo A n rq : Z) (b : N) (p : aptrA) (tr : list Z),
      AHEAPa L RNG (psa_m s) LB m -> In (HB p A n) LB -> blk_lookup b (d_blocks d) = Some (p, rq) ->
      mem_inv psegs m -> stk psegs m lo sp -> ATOP + 4096 <= lo -> lo <= sp - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK ->
      sp mod 16 = 0 -> sp <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.al_top L ->
       
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aunw m L RNG lo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC
        (Z_to_bv 64 sp) s0 ra tr ->
      bv_unsigned s0 <> sp + 8 -> 4096 <= bv_unsigned ra -> bv_unsigned ra <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
      rng RNG lo (sp - lo) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
      implMDA RNG (zliftD (amallocD RESV) afreeD req_fa garb (fun hk => zfree hk b) d) s
        (zfree_hook_postA ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc L RNG d s LB p b sp lo m)
        (MS (mkR ra (Z_to_bv 64 sp) gp (Z_to_bv 64 RATP_A) t0 t1 t2 s0 s1 a0 (Z_to_bv 64 (A + HOOK_HDR_A))
                 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 A_FA_ZFREE) fc None m (seg_rom psegs)).
End HookA.
