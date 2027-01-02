                                                                                                                
                                                                                                                       
                                                                                                     
                                                                                                                     
                                                                                                             
                                                                                                                    
                                                                                                                     
                                                         
                                                                                    
                                                                                                    
                                                                                                        
                                                                                                                        
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout State Specs Run.                                           
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import MState Mem ITree Nodes RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require RSim AsanCtrl StepB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import AcctCore ExecF ITreeAU2 MmXfer NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU Require A_j2pBase A_j2pMain AsanTopDefs.
Import ListNotations.
Open Scope Z_scope.

                                                                                                               
Definition fp_outside (addr len b : Z) (j : nat) : Prop :=
  b + Z.of_nat j <= bv_unsigned (Z_to_bv 64 addr) \/
  bv_unsigned (Z_to_bv 64 addr) + page_round_up_Z (bv_unsigned (Z_to_bv 64 len)) <= b.

                                
Definition pg_outside (addr len : Z) (p : word) : Prop :=                                                              
  bv_unsigned p < bv_unsigned (Z_to_bv 64 addr) \/
  bv_unsigned (Z_to_bv 64 addr) + page_round_up_Z (bv_unsigned (Z_to_bv 64 len)) <= bv_unsigned p.

                                                                                                       
Definition fstepS2 (n : node) (rsp : resp) (R R' : footprint) : Prop :=
  match n with
  | NMadvise addr len adv =>
      if adv =? AsanCtrl.MADV_DONTNEED then forall b j, R b j -> fp_outside addr len b j -> R' b j
      else D17b.DUAU.Tr2.AsanW.AProto.fstepS n rsp R R'
  | _ => D17b.DUAU.Tr2.AsanW.AProto.fstepS n rsp R R'
  end.

                                                                                                             
Definition alw_stepA (n : node) (rsp : resp) (A A' : alw) : Prop :=
  match n with
  | NMadvise addr len adv =>
                                                                                                                        
      if (adv =? AsanCtrl.MADV_DONTNEED) && (bv_unsigned (eff_ret rsp) =? 0)
      then forall p, A p -> pg_outside addr len p -> A' p else alw_le A A'
  | _ => alw_le A A'
  end.

                            
Definition tsafeA2 (NMAX : nat) {R} (RNG : footprint) (A : alw) (t : itree node R) (mo : Model) : Prop :=
  @tsafeQ node nstepA (nsafeA NMAX) fstepS2 alw_stepA (acct_ok NMAX) R RNG A t mo (fun _ _ _ _ => True).

                                                                                                   
Definition roomA (NMAX : nat) (n : node) (mo : Model) : Prop :=
  match n with
  | NMmap addr len prot flags =>
      mmap_noreserve_b (Z_to_bv 64 flags) = true \/
      nonlazy_bytes mo + page_round_up_Z (bv_unsigned (Z_to_bv 64 len)) + Z.of_nat NMAX * page_size
        <= vm_limit (m_vmmaps mo)
  | _ => True
  end.

                                                                                                                         
Definition noNR (n : node) : Prop :=
  match n with
  | NMmap _ _ _ flags => mmap_noreserve_b (Z_to_bv 64 flags) = false
  | _ => True
  end.

                                                                                                                    
                                                       
Definition PhiA (NMAX : nat) (n : node) (mo : Model) : Prop :=
  minvA mo /\ m_halted mo = None /\ nsafeA NMAX n mo /\ StepB.NF n mo /\ noNR n /\ roomA NMAX n mo.

Section MokA.
  Context {rc : runConstT}.
  Variables (en : ExecEntry) (inp : ProcInput) (w : bool) (V : nat -> Z) (m : word -> option byte) (mo : Model).
  Local Notation usp := (bv_unsigned (en_sp en)).
  Local Notation LL := (D17b.ASU.AsanTopDefs.L_start en V).
  Local Notation T0 := (D17b.ASU.AsanTopDefs.t_start en inp V).

                                                                              
  Definition mok_startA (RNG0 : footprint) (A0 : alw) : Prop :=
    D17b.ASU.A_j2pMain.j2p_fp RNG0 usp LL (in_argv inp) (in_envp inp) (ed_top (en_draw en)) (in_execfn inp)
    /\ (forall p, In p (m_vm_materialized mo) -> A0 p)
    /\ minvA (D17b.ASU.AsanTopDefs.demat mo).

                             
  Definition MOK_A : Prop :=
    D17b.ASU.A_j2pBase.j2at en inp w V m mo -> ATOP = usp - stack_max_size -> SECRET = entry_secret en ->
    valid_argv (in_argv inp) ->
    valid_input_either inp ->                                                                                    
                                                                                                           
    target_alloc_limit <= vm_limit (m_vmmaps mo) ->                                                              
                                                                                                                
                                                                                                              
                                                                                                                 
                                                                                                      
    valid_sp (en_sp en) -> valid_envp (in_envp inp) ->
    entry_launch_ok_va Sv48 (mkEntry (en_sp en) (en_brk en) (en_mmap_base en) (en_draw en)) inp ->
    exists (RNG0 : footprint) (A0 : alw) (NMAX : nat),
      mok_startA RNG0 A0 /\ tsafeA2 NMAX RNG0 A0 T0 (D17b.ASU.AsanTopDefs.demat mo).

                                                                                                                 
                                                                                                             
  Definition ROOM_A : Prop :=
    D17b.ASU.A_j2pBase.j2at en inp w V m mo -> ATOP = usp - stack_max_size -> SECRET = entry_secret en ->
    valid_argv (in_argv inp) ->
    valid_input_either inp ->                                                                                    
                                                                                                           
    target_alloc_limit <= vm_limit (m_vmmaps mo) ->              
    exists NMAX : nat, RSim.tglob nstepA (PhiA NMAX) T0 (D17b.ASU.AsanTopDefs.demat mo).
End MokA.
