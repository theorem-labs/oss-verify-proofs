(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmt2SAU StrErrorStmtSAU.


From Stdlib Require Import ZArith NArith List Lia Bool Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzBoundS GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzPrintf_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase F_pop_arg F_printf_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzWriteSAU GzVprintfSAU GzOpenSAU GzLeafKeepAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostSeqAU RoLitSAU GzWriteDSAU ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS GzRunFacts GzReadRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzCallP GzRoLitP GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRclientLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzVprintfPhasesAU GzipPrintfTailWalkAU GzipPrintfEntryWalkAU GzVprintfKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfErrorStepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfErrorStepAU GzipPrintfPinAU GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipDiagnosticAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU GzRepsCAU ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation pargA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.parg.

 


 
Section GzVprintfStallWalkA.
  Context {rc : runConstT}.

  Lemma gzv_stall_ret_walkA : forall (RNG : footprint) (Q : machine_state -> Prop)
      (sp gp tp t0 t1 t2 k0 k1 a0 a1 a2 a3 a4 a5 a6 a7 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 t3 t4 t5 t6 : word)
      (rac s0c s1c s2c s3c s4c s5c s6c s7c s8c s9c s10c s11c : word) (j24 : list byte)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p e : Z),
    0 < p -> p + 248 <= 2 ^ 64 ->
    bv_unsigned k8 = p + 120 -> bv_unsigned k4 = shadow_of (p + 120) ->
    - 2 ^ 31 <= e < 2 ^ 31 -> rw_cells psegsAUS m (p + 120) [C4 (Z_to_bv 64 e)] ->
    gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m (bv_unsigned sp - 128)
      [CB 24 j24; C8 s11c; C8 s10c; C8 s9c; C8 s8c; C8 s7c; C8 s6c; C8 s5c; C8 s4c; C8 s3c; C8 s2c; C8 s1c; C8 s0c;
       C8 rac] ->
    stk psegsAUS m lo (bv_unsigned sp - 128) -> ATOP <= lo -> lo + 128 <= bv_unsigned sp -> bv_unsigned sp <= 2 ^ 47 ->
    rng RNG lo (bv_unsigned sp - lo) -> mem_inv psegsAUS m ->
    (stk psegsAUS m lo (bv_unsigned sp) ->
       evtF psegsAUS RNG Q
         (MS (mkR rac sp gp tp t0 t1 t2 s0c s1c (Z_to_bv 64 e) a1 a2 a3 a4 a5 a6 a7 s2c s3c s4c s5c s6c s7c s8c s9c s10c
                  s11c t3 t4 t5 t6)
             F (ret_pc rac) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0x540)) (Z_to_bv 64 (bv_unsigned sp - 128)) gp tp t0 t1 t2 k0 k1 a0 a1
               a2 a3 a4 a5 a6 a7 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0x540)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG Q sp gp tp t0 t1 t2 k0 k1 a0 a1 a2 a3 a4 a5 a6 a7 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 t3 t4 t5 t6
      rac s0c s1c s2c s3c s4c s5c s6c s7c s8c s9c s10c s11c j24 F fc m lo p e
      Hp Hp2 Hk0 Hk8 Re C120 BLK FPA FR ST LOA LOS SPHI FSTK MI K.
     
    apply (GzipPrintfTailWalkAU.gzv_after_stall_walkA RNG Q (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0x540))
             (Z_to_bv 64 (bv_unsigned sp - 128)) gp tp t0 t1 t2 k0 k1 a0 a1 a2 a3 a4 a5 a6 a7 k2 k3 k4 k5 k6 k7 k8 k9
             k10 k11 t3 t4 t5 t6 F fc m p Hp Hp2 Hk8 MI BLK FPA).
    intros a0'.
     
    apply (GzipPrintfEntryWalkAU.gzv_ret_err_walkA RNG Q (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0x540)) sp gp tp t0 t1 t2 k0 k1
             a0' a1 a2 a3 a4 a5 a6 a7 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 t3 t4 t5 t6
             rac s0c s1c s2c s3c s4c s5c s6c s7c s8c s9c s10c s11c j24 F fc m lo p e
             Hp Hp2 Hk0 Re C120 BLK FPA FR ST LOA LOS SPHI FSTK MI).
    intros a0'' Ha0 ST'.
    assert (E : a0'' = Z_to_bv 64 e) by (apply bv_eq; rewrite Ha0, unsigned_lit_wrap; reflexivity).
    subst a0''. exact (K ST').
  Qed.
End GzVprintfStallWalkA.

 
 
 
 
Fixpoint gzv_rom_runA (a : Z) (n : nat) : list byte :=
  match n with
  | O => []
  | S k => match seg_rom psegsAUS (Mem.wa a) with
           | Some b => b :: gzv_rom_runA (a + 1) k
           | None => []
           end
  end.

 
Definition gzv_stall_slackA : list byte :=
  gzv_rom_runA (GzVprintfSAU.STALL_SA + 26) (Z.to_nat ((- (GzVprintfSAU.STALL_SA + 26)) mod 8)).

Lemma gzv_stall_lenA : Z.of_nat (length STALL_MSG) = 25.
Proof. vm_compute. reflexivity. Qed.



Lemma gzv_stall_imgA :
  0 < GzVprintfSAU.STALL_SA /\ GzVprintfSAU.STALL_SA <= ATOP_MIN
  /\ AddrAUS.img_lo <= GzVprintfSAU.STALL_SA
  /\ GzVprintfSAU.STALL_SA + 26 + Z.of_nat (length gzv_stall_slackA) <= AddrAUS.img_hi
  /\ GzVprintfSAU.STALL_SA + 26 + Z.of_nat (length gzv_stall_slackA) <= SHB
  /\ GzVprintfSAU.STALL_SA + 33 <= 2 ^ 47
  /\ (- (GzVprintfSAU.STALL_SA + 26)) mod 8 <= Z.of_nat (length gzv_stall_slackA)
  /\ Z.of_nat (length gzv_stall_slackA) <= 7
  /\ shadow_of AddrAUS.img_lo <= shadow_of GzVprintfSAU.STALL_SA
  /\ shadow_of GzVprintfSAU.STALL_SA + Z.of_nat (nshz GzVprintfSAU.STALL_SA 26) <= shadow_of AddrAUS.img_hi.
Proof.
  repeat match goal with |- _ /\ _ => split end;
    first [apply Z.ltb_lt | apply Z.leb_le]; vm_compute; reflexivity.
Qed.

 
Lemma gzv_stall_slack_roA : Mem.ro_bytes psegsAUS (GzVprintfSAU.STALL_SA + 26) gzv_stall_slackA.
Proof. apply GzRoLitP.ro_bytesb_ok. vm_compute. reflexivity. Qed.

 


 
Lemma gzv_self_inA : forall (g : gzst), In (gz_self g) (gz_blks g).
Proof. intros g. unfold gz_blks. apply in_or_app. left. left. reflexivity. Qed.

Lemma gzv_msg_inA : forall (g : gzst) (b : N) (s : list Z), gz_msg g = GzMsg b s -> In b (GzStateBlkA.gz_ownedA g).
Proof.
  intros g b s EM. unfold GzStateBlkA.gz_ownedA, gz_blks. cbn [tl app]. rewrite EM.
  right. apply in_or_app; right. apply in_or_app; right. apply in_or_app; left. simpl. left. reflexivity.
Qed.

Lemma gzv_freed_msgA : forall (g : gzst) (b : N), gz_msg_freed g = Some b -> exists s, gz_msg g = GzMsg b s.
Proof.
  intros g b EF. unfold gz_msg_freed in EF.
  destruct (gz_msg g); try discriminate EF.
  destruct (gz_err g =? Z_MEM_ERROR); [discriminate EF |].
  injection EF as ->. eexists. reflexivity.
Qed.

Lemma gzv_errx_blkA : forall (L : N -> option ablk3) (p : Z) (g : gzst) (LBL : list ablk3) (a : Z),
  GzStateBlkA.blk_isA L (gz_self g) p 248 -> GzStateBlkA.gz_in_heapA L g LBL ->
  GzOpenSAU.gz_error_xA L p g a ->
  exists k, In k LBL /\ LibBlkMapA.ab3_addr k <= a < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k.
Proof.
  intros L p g LBL a (kS & LkS & AkS & SkS) (ND & INH & UQ) HX.
  unfold GzOpenSAU.gz_error_xA in HX.
  destruct HX as [H | [H | (b & EF & (b' & k & Hin & Lk & Hr))]].
  - destruct (INH (gz_self g) (gzv_self_inA g)) as (k & Lk & Ik).
    rewrite LkS in Lk. injection Lk as Ek. subst k. exists kS. split; [exact Ik | lia].
  - destruct (INH (gz_self g) (gzv_self_inA g)) as (k & Lk & Ik).
    rewrite LkS in Lk. injection Lk as Ek. subst k. exists kS. split; [exact Ik | lia].
  - destruct Hin as [Eb | []]. subst b'.
    destruct (gzv_freed_msgA g b EF) as (s & EM).
    assert (INB : In b (gz_blks g)).
    { assert (EBL : gz_blks g = gz_self g :: GzStateBlkA.gz_ownedA g) by reflexivity.
      rewrite EBL. right. exact (gzv_msg_inA g b s EM). }
    destruct (INH b INB) as (k' & Lk' & Ik').
    rewrite Lk in Lk'. injection Lk' as Ek. subst k'. exists k. split; [exact Ik' | exact Hr].
Qed.

Lemma gzv_errx_fpA : forall (L : N -> option ablk3) (p : Z) (g : gzst) (a : Z),
  GzStateBlkA.blk_isA L (gz_self g) p 248 -> GzStateBlkA.gz_apartA L g p ->
  GzOpenSAU.gz_error_xA L p g a -> GzStateBlkA.gzfpA L p g a.
Proof.
  intros L p g a (kS & LkS & AkS & SkS) AP HX.
  unfold GzOpenSAU.gz_error_xA in HX. unfold GzStateBlkA.gzfpA.
  destruct HX as [H | [H | (b & EF & (b' & k & Hin & Lk & Hr))]]; [left; lia | left; lia |].
  destruct Hin as [Eb | []]. subst b'.
  destruct (gzv_freed_msgA g b EF) as (s & EM).
  pose proof (gzv_msg_inA g b s EM) as INO.
  assert (EBL : gz_blks g = gz_self g :: GzStateBlkA.gz_ownedA g) by reflexivity.
  right. exists b, k. split; [rewrite EBL; right; exact INO |].
  split; [| split; [exact Lk | exact Hr]].
  intros ES. pose proof (AP b k INO Lk) as AB.
  rewrite ES in Lk. rewrite LkS in Lk. injection Lk as Ek. subst k. lia.
Qed.

Section GzipPrintfStallCutAU.
  Context {rc : runConstT}.
   
  Variable RESV : list (Z * Z).
  #[local] Notation AI := (@AInstanceFSAU.AI_SA rc).
  #[local] Notation AHEAPS := (AMalloc_iface.AHEAP AI).
  #[local] Notation apresS := (GzCallInstSAU.gzc_apresA AI).
  #[local] Notation sched_rep := GzCallInstSAU.gzc_sched_repA.
  #[local] Notation sched_fp := GzCallInstSAU.gzc_sched_fpA.
  #[local] Notation rauxv_okA := GzCallInstSAU.gzc_rauxv_okA.
  #[local] Notation sys_preA := GzCallInstSAU.gzc_sys_preA.
  #[local] Notation errno_preA := GzCallInstSAU.gzc_errno_preA.
  #[local] Notation sys_cellsA := GzCallInstSAU.gzc_sys_cellsA.
  #[local] Notation errno_addrA := GzCallInstSAU.gzc_errno_addrA.
  #[local] Notation sys_fpA := GzCallInstSAU.gzc_sys_fpA.
  #[local] Notation RATPA := GzCallInstSAU.gzc_RATPA.
  #[local] Notation rt_cellsS := GzCallInstSAU.gzc_rt_cellsA.
  #[local] Notation glob_shzS := GzCallInstSAU.gzc_glob_shzA.
  #[local] Notation atraces_okS := ArmStmtSAU.atraces_okA.
  #[local] Notation aresv_okS := (fun L => AMalloc_iface.aresv_ok L RESV).
  #[local] Notation LOCPS := AciLocaleSAU.LOCP_SAU.
  #[local] Notation gz_defrep := GzRepsCAU.gz_defrepCA.
  #[local] Notation gz_infrep := GzRepsCAU.gz_infrepCA.
  Variable gz_rhinv : mem -> (N -> option ablk3) -> Z -> gzst -> Prop.
  #[local] Notation aclientS := (GzCallInstSAU.gzc_aclientA AI).
  Variables (DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A : Z).
  #[local] Notation GZERROR_DEPTH_A := GzStackDepthsSA.GZERROR_STACK_SA.
  Variables (MEMSET_DEPTH_A MEMCPY_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A : Z).
  #[local] Notation str_out := (fun _ _ : Z => True).
  Variables (GZVACATE_DEPTH_A AMEMMOVE_DEPTH_A ICVSN_DEPTH_A : Z).
   
  Variable FOK : list Z -> list pargA -> list Z -> Z -> Prop.

  #[local] Notation Lof d LBL := (LibBlkMapA.bmapA (DState.d_blocks d) LBL).
  #[local] Notation liftA := (ZHooksS.zliftS (ModelA.amallocD RESV) ModelA.afreeD ZHooksD.G0).
  #[local] Notation STK := (GzVprintfSAU.GZVPRINTF_DEPTH_A DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A
                              GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A GZVACATE_DEPTH_A
                              AMEMMOVE_DEPTH_A ICVSN_DEPTH_A).
  #[local] Notation POST := (GzVprintfSAU.gzv_postA AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA
                              sys_fpA rt_cellsS glob_shzS gz_defrep gz_infrep gz_rhinv STK).
  #[local] Notation preA := (GzVprintfPhasesAU.gzv_preA AHEAPS sched_rep sched_fp rauxv_okA sys_preA errno_preA
                              errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS LOCPS gz_defrep
                              gz_infrep gz_rhinv aclientS DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A TSWRITE_DEPTH_A
                              GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A str_out GZVACATE_DEPTH_A
                              AMEMMOVE_DEPTH_A ICVSN_DEPTH_A FOK).
  #[local] Notation midA := (GzVprintfPhasesAU.gzv_midA AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA
                              errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS
                              aresv_okS LOCPS gz_defrep gz_infrep aclientS DEFL_DEPTH_A TMALLOC_DEPTH_A FREE_DEPTH_A
                              TSWRITE_DEPTH_A GZERROR_DEPTH_A MEMSET_DEPTH_A STRERR_DEPTH_A ERRNO_DEPTH_A
                              GZVACATE_DEPTH_A AMEMMOVE_DEPTH_A ICVSN_DEPTH_A).

  #[local] Notation call_preA :=
    (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA errno_preA
       errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).
  #[local] Notation call_postA :=
    (@GzCallAU.gz_call_postA rc psegsAUS AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
       rt_cellsS glob_shzS).
  #[local] Notation xsysA := (GzCallAU.gz_xsysA sched_fp errno_addrA sys_fpA).
  #[local] Notation lpinA := (GzCallAU.gz_locale_pinA psegsAUS LOCPS).
  #[local] Notation gzfpA := GzStateBlkA.gzfpA.
  #[local] Notation blocksA := GzCallAU.gz_blocksA.
  #[local] Notation ahandleA := (GzWriteSAU.gz_ahandleAU gz_defrep gz_infrep gz_rhinv).
  #[local] Notation whandleA := (GzWriteSAU.gz_whandleAU gz_defrep gz_infrep).

   
  Hypothesis HPF : @GzCallAU.GZA_PRE_FRAME rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA
                     errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L2 : GzCallAU.GZA_ERRNO_CELL psegsAUS errno_preA errno_addrA.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallAU.GZA_AHEAP_FP AHEAPS.
  Hypothesis L5 : GzCallAU.GZA_APRES_STK psegsAUS apresS.
  Hypothesis L6 : GzCallAU.GZA_RT_SHBASE psegsAUS rt_cellsS.
  Hypothesis P_SYS : GzCallAU.GZA_SYS_PUSH psegsAUS sys_preA.
  Hypothesis P_ERRNO : GzCallAU.GZA_ERRNO_PUSH errno_preA.
  Hypothesis N_SYS : GzCallAU.GZA_SYS_NEXT psegsAUS sys_preA sys_cellsA.
  Hypothesis N_ERRNO : GzCallAU.GZA_ERRNO_NEXT psegsAUS errno_preA errno_addrA.
  Hypothesis W_AHEAP : @GzCallAU.GZA_AHEAP_WR rc psegsAUS AHEAPS.
  Hypothesis W_RAUXV : @GzCallAU.GZA_RAUXV_WR rc psegsAUS AHEAPS rauxv_okA.
  Hypothesis W_SCHED : @GzCallAU.GZA_SCHED_WR rc psegsAUS AHEAPS sched_rep.
  Hypothesis W_SYS : @GzCallAU.GZA_SYS_WR rc psegsAUS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : @GzCallAU.GZA_ERRNO_WR rc psegsAUS AHEAPS errno_addrA RATPA.
  Hypothesis W_RT : @GzCallAU.GZA_RT_WR rc psegsAUS AHEAPS rt_cellsS.
  Hypothesis W_GLOB : @GzCallAU.GZA_GLOB_WR rc psegsAUS AHEAPS glob_shzS.
  Hypothesis W_STKSH : @GzCallAU.GZA_STKSH_WR rc psegsAUS AHEAPS.
  Hypothesis W_LOCALE : GzCallAU.GZA_LOCALE_WR psegsAUS AHEAPS RATPA.
  Hypothesis W_APRES : @GzCallAU.GZA_APRES_WR rc psegsAUS apresS.
  Hypothesis A_TRANS : GzCallAU.GZA_APRES_TRANS apresS.
  Hypothesis A_MONO : GzCallAU.GZA_APRES_MONO apresS.
  Hypothesis A_LIST : GzCallAU.GZA_APRES_LIST apresS.
  Hypothesis A_SHIFT : GzCallAU.GZA_APRES_SHIFT apresS.
  Hypothesis C_APRES : GzCallAU.GZA_APRES_CLIENT psegsAUS apresS aclientS.
  Hypothesis C_ABOVE : GzCallAU.GZA_ACLIENT_ABOVE aclientS.
  Hypothesis C_STKSH : GzCallAU.GZA_ACLIENT_STKSH aclientS.
  Hypothesis C_HEAP : GzCallAU.GZA_ACLIENT_HEAP aclientS.
  Hypothesis X_STKSH : GzCallAU.GZA_XSYS_OFF_STKSH sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis X_BELOW : GzCallAU.GZA_XSYS_BELOW sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis LP_APRES : GzCallAU.GZA_LOCPIN_APRES psegsAUS apresS RATPA LOCPS.
  Hypothesis LP_XSYS : GzCallAU.GZA_LOCPIN_XSYS sched_fp errno_addrA sys_fpA RATPA LOCPS.
  Hypothesis E_ZAPART : GzCallAU.GZA_ERRNO_ZAPART errno_addrA RATPA.
  Hypothesis S_T : GzCallAU.GZA_SCHED_T sched_rep.
  Hypothesis A_POS : GzCallAU.GZA_AHEAP_POS AHEAPS.
  Hypothesis A_OFFSH : GzCallAU.GZA_AHEAP_OFF_SHADOW AHEAPS.
  Hypothesis A_OFFX : GzCallAU.GZA_AHEAP_OFF_XSYS AHEAPS sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis A_OFFLOC : GzCallAU.GZA_AHEAP_OFF_LOCALE AHEAPS RATPA LOCPS.
  Hypothesis A_BLKEQ : GzCallAU.GZA_AHEAP_BLK_EQ AHEAPS.
  Hypothesis A_IDEQ : GzCallAU.GZA_AHEAP_ID_EQ AHEAPS.
  Hypothesis A_WIN : GzCallAU.GZA_AHEAP_WIN AHEAPS.
  Hypothesis A_IMG : GzCallAU.GZA_AHEAP_ABOVE_IMG AddrAUS.img_hi AHEAPS.
  Hypothesis FDK : GzLeafKeepAU.GZA_DEFREP_HEAP_KEEP gz_defrep.
  Hypothesis FIK : GzLeafKeepAU.GZA_INFREP_HEAP_KEEP gz_infrep.
   
  Hypothesis H_SYSWF : forall (m : mem) (s : SysState.sysS), sys_cellsA m s -> SysState.sys_wf s.
   

  

  Hypothesis GZV_RO_WIN : forall m : mem, glob_shzS m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m GzVprintfSAU.STALL_SA (Z.of_nat (length STALL_MSG) + 1).

  

  Hypothesis A_NONCL : GzRclientLawsAU.GZA_APRES_NONCLIENT apresS aclientS.

   
   
   
   
  Let H_CPRE : forall (Dc Tc T : Z) (L : alayout) (RNG : footprint) (m m1 : mem) (st : PStateA) (d : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (ra ra' sp tp : word) (fc : bv 32) (lo B : Z) (X : Z -> Prop)
      (W : list (Z * Z)),
    call_preA STK T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    0 < Dc -> 128 + Dc <= STK -> Tc <= T -> bv_unsigned ra' mod 2 = 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W m m1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m1 ->
    GzDpostSeqAU.gz_wfx_okA (blocksA LB LBL FK) (bv_unsigned sp - 128) (bv_unsigned sp) X W ->
    Mem.mem_inv psegsAUS m1 -> stk psegsAUS m1 lo (bv_unsigned sp) ->
    call_preA Dc Tc L RNG m1 st d LB LBL FK ra' (Z_to_bv 64 (bv_unsigned sp - 128)) tp fc lo B.
  Proof. intros. eapply GzipPrintfErrorStepAU.gzv_callee_preA; eassumption. Qed.

   
  Let H_CPOST : forall (Dc T : Z) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
      (LB LBL : list ablk3) (FK : list ablock) (ra sp tp : word) (fc fc' : bv 32) (lo B : Z) (m1 m2 m' : mem)
      (Xk X : Z -> Prop) (st' : PStateA) (d' : DSA) (LBL' : list ablk3) (RNG' : footprint) (W1 W2 : list (Z * Z)),
    call_preA STK T L RNG m st d LB LBL FK ra sp tp fc lo B ->
    0 < Dc -> 128 + Dc <= STK -> Dc mod 8 = 0 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W1 m m1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m m1 ->
    GzDpostSeqAU.gz_wfx_okA (blocksA LB LBL FK) (bv_unsigned sp - 128) (bv_unsigned sp) X W1 ->
    call_postA Dc (Z_to_bv 64 (bv_unsigned sp - 128)) tp L RNG LB LBL FK Xk lo m1 st' d' m2 LBL' fc' B RNG' ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch W2 m2 m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m2 m' ->
    GzDpostSeqAU.gz_wfx_okA (blocksA LB LBL' FK) (bv_unsigned sp - 128) (bv_unsigned sp) X W2 ->
    Mem.mem_inv psegsAUS m' -> stk psegsAUS m' (bv_unsigned sp - 128) (bv_unsigned sp) ->
    (forall a, Xk a -> X a \/ (bv_unsigned sp - 128 <= a < bv_unsigned sp)) ->
    (forall a, bv_unsigned sp - STK <= a < bv_unsigned sp -> ~ Xk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a)) ->
    call_postA STK sp tp L RNG LB LBL FK X lo m st' d' m' LBL' fc' B RNG'.
  Proof. intros. eapply GzipPrintfErrorStepAU.gzv_callee_postA; eassumption. Qed.

   
  Let H_FOLD : forall (sp tp : word) (L : alayout) (RNG RNG2 RNGf : footprint) (LB LBL LBL2 LBLf : list ablk3)
      (FK : list ablock) (lo B p : Z) (m m2 mf : mem) (st2 stf : PStateA) (d d2 df : DSA) (fc2 fcf : bv 32)
      (g g2 gf : gzst) (Xt : Z -> Prop),
    call_postA STK sp tp L RNG LB LBL FK (fun a => gzfpA (Lof d LBL) p g a \/ gzfpA (Lof d2 LBL2) p g2 a) lo m st2 d2 m2
      LBL2 fc2 B RNG2 ->
    GzCallAU.gz_bkeepA d d2 LBL (fun a => gzfpA (Lof d LBL) p g a \/ gzfpA (Lof d2 LBL2) p g2 a) ->
    GzCallAU.gz_lkeepA d d2 LBL LBL2 ->
    (forall a, gzfpA (Lof d2 LBL2) p g2 a ->
       gzfpA (Lof d LBL) p g a \/ ~ aclientS (blocksA LB LBL FK) (bv_unsigned sp) a) ->
    DState.d_alloc_n d <= DState.d_alloc_n d2 ->
    Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d) ->
    LibBlkMapA.lbl_relA (DState.d_blocks d) LBL ->
    call_postA STK sp tp L RNG2 LB LBL2 FK Xt lo m2 stf df mf LBLf fcf B RNGf ->
    GzCallAU.gz_bkeepA d2 df LBL2 Xt -> GzCallAU.gz_lkeepA d2 df LBL2 LBLf -> GzipPrintfErrorStepAU.gzv_oldkeepA d2 df ->
    (forall a, Xt a -> gzfpA (Lof d2 LBL2) p g2 a \/ gzfpA (Lof d LBL) p g a
                       \/ ~ aclientS (blocksA LB LBL FK) (bv_unsigned sp) a) ->
    call_postA STK sp tp L RNG LB LBL FK (fun a => gzfpA (Lof d LBL) p g a \/ gzfpA (Lof df LBLf) p gf a) lo m stf df mf
      LBLf fcf B RNGf
    /\ GzCallAU.gz_bkeepA d df LBL (fun a => gzfpA (Lof d LBL) p g a \/ gzfpA (Lof df LBLf) p gf a)
    /\ GzCallAU.gz_lkeepA d df LBL LBLf.
  Proof. intros. eapply GzipPrintfErrorStepAU.gzv_post_foldA; eassumption. Qed.

   
  Let H_SEG : forall {Bt : Type} (k : gzst -> ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS Bt)
      (err : Z) (msg : option (list Z)) (n2 j2 : Z) (own2 : gzst -> list N) (R2 : gzst -> Bt -> list N -> Prop)
      (fk : Z) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA) (LB LBL : list ablk3) (FK : list ablock)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (lo B q p : Z) (g : gzst) (cs : list cell)
      (Q : Bt * DSA -> PStateA -> footprint -> machine_state -> Prop),
    ImplA.implMDA RNG (GzOpenSAU.gz_error_zA RESV g err msg d) st
      (@GzOpenSAU.gz_error_postDA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_cellsA errno_addrA sys_fpA
        rt_cellsS glob_shzS gz_defrep gz_infrep GZERROR_DEPTH_A ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        F fc L RNG LB LBL FK lo B p g (Lof d LBL) m d)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gz_error) fc None m (seg_rom psegsAUS)) ->
    call_preA GZERROR_DEPTH_A GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
    lpinA m tp ->
    bv_unsigned sp = q - fk -> q <= 2 ^ 47 ->
    rw_cells psegsAUS m (q - fk) cs -> Z.of_nat (cells_size cs) = fk ->
    (forall a, q - fk <= a < q -> ~ GzOpenSAU.gz_error_xA (Lof d LBL) p g a /\ ~ xsysA tp a) ->
    bv_unsigned a0 = p -> 0 < p -> bv_signed a1 = err -> gz_s32 err ->
    match msg with
    | Some s =>
        GzCallP.cstr_at psegsAUS str_out m (bv_unsigned a2) s /\ 0 < bv_unsigned a2 /\ bv_unsigned a2 <= ATOP
        /\ Z.of_nat (length s) <= 40
        /\ (exists slack : list byte,
              GzOpenS.msg_slack psegsAUS m (bv_unsigned a2) s slack
              /\ GzOpenSAU.kept_roA sched_fp errno_addrA sys_fpA aclientS (blocksA LB LBL FK) sp tp (bv_unsigned a2)
                   (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
              /\ GzOpenSAU.str_shA RNG m (bv_unsigned a2) (Z.of_nat (length s) + 1)
                   (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
              /\ GzOpenSAU.gz_msg_roA (bv_unsigned a2) s
              /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m (bv_unsigned a2)
                   (Z.of_nat (length s) + 1)
              /\ GzOpenSAU.msg_avoids_xA (Lof d LBL) p g (bv_unsigned a2) (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
              /\ bv_unsigned a2 + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= 2^47)
    | None => bv_unsigned a2 = 0
    end ->
    GzPathS.gz_path_ok g ->
    GzLeafStateAU.gzrepA gz_defrep gz_infrep m (Lof d LBL) p g ->
    GzStateBlkA.gz_in_heapA (Lof d LBL) g LBL ->
    GzReadRun.gz_msgok g -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
    (forall g1 kept, (Permutation (gz_blks g1) kept /\ exists alloc, g1 = gz_error_m g err msg alloc) ->
       GzRunFacts.gz_runL n2 j2 ZHooksD.G0 (k g1) (own2 g1) (R2 g1)) ->
    (forall g1, GzRunFacts.gz_lfr ZHooksD.G0 (k g1)) ->
    (forall (g1 : gzst) (d1 : DSA) (st1 : PStateA) (RNG1 : footprint) (m1 : mem) (LBL1 : list ablk3)
            (F1 : bvmap 5 word) (fc1 : bv 32) (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       (exists alloc, g1 = gz_error_m g err msg alloc) ->
       (forall r, bv_unsigned r <> 10 ->
          LinuxProcessSemantics.Riscv.Sem.reg_get F1 r = LinuxProcessSemantics.Riscv.Sem.reg_get F r) ->
       call_postA GZERROR_DEPTH_A sp tp L RNG LB LBL FK (GzOpenSAU.gz_error_xA (Lof d LBL) p g) lo m st1 d1 m1 LBL1 fc1 B
         RNG1 ->
       GzCallAU.gz_bkeepA d d1 LBL (GzOpenSAU.gz_error_xA (Lof d LBL) p g) ->
       GzCallAU.gz_lkeepA d d1 LBL LBL1 ->
       GzOpenSAU.gz_error_lookup_keepA g d d1 ->
       GzLeafStateAU.gzrepA gz_defrep gz_infrep m1 (Lof d1 LBL1) p g1 ->
       GzStateBlkA.gz_in_heapA (Lof d1 LBL1) g1 LBL1 ->
       rw_cells psegsAUS m1 (q - fk) cs ->
       DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
       DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + GzOpenS.GZERROR_TICKS ->
       SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1)) ->
       GzipPrintfErrorStepAU.gzv_oldkeepA d d1 ->
       (forall b, In b (gz_blks g1) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b) ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG1 (liftA (k g1) d1) st1 Q
         (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3' t4' t5' t6')
             F1 (ret_pc ra) fc1 None m1 (seg_rom psegsAUS))) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG (liftA (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g err msg) (fun g1 => k g1 hk)) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gz_error) fc None m (seg_rom psegsAUS)).
  Proof. intros. eapply GzipPrintfErrorStepAU.gzv_error_segA; eassumption. Qed.

   
  Let H_WAE : forall (Dk : Z) (spk tp : word) (L : alayout) (RNG RNG1 : footprint)
      (LB LBL LBL1 : list ablk3) (FK : list ablock) (lo B p : Z) (m m1 : mem) (st1 : PStateA) (d d1 : DSA) (fc1 : bv 32)
      (g g1 : gzst) (err : Z) (msg : option (list Z)),
    whandleA m d LBL p g ->
    (exists alloc, g1 = gz_error_m g err msg alloc) ->
    call_postA Dk spk tp L RNG LB LBL FK (GzOpenSAU.gz_error_xA (Lof d LBL) p g) lo m st1 d1 m1 LBL1 fc1 B RNG1 ->
    GzCallAU.gz_lkeepA d d1 LBL LBL1 -> GzOpenSAU.gz_error_lookup_keepA g d d1 ->
    GzLeafStateAU.gzrepA gz_defrep gz_infrep m1 (Lof d1 LBL1) p g1 -> GzStateBlkA.gz_in_heapA (Lof d1 LBL1) g1 LBL1 ->
    tp = Z_to_bv 64 RATPA ->
    List.NoDup (map fst (DState.d_blocks d)) -> LibBlkMapA.lbl_relA (DState.d_blocks d) LBL ->
    whandleA m1 d1 LBL1 p g1.
  Proof. intros. eapply GzipPrintfErrorStepAU.gzv_whandle_after_errorA; eassumption. Qed.

   
  

   
  Lemma gzv_err_cellA : forall (m : mem) (L : N -> option ablk3) (p : Z) (g : gzst),
    GzLeafStateAU.gzrepA gz_defrep gz_infrep m L p g ->
    rw_cells psegsAUS m (p + 120) [C4 (Z_to_bv 64 (gz_err g))] /\ - 2 ^ 31 <= gz_err g < 2 ^ 31
    /\ gz_blkA m p /\ GzStateBlkA.blk_isA L (gz_self g) p 248 /\ GzStateBlkA.gz_apartA L g p.
  Proof.
    intros m L p g Hrep. unfold GzLeafStateAU.gzrepA in Hrep.
    destruct Hrep as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & AP & BK).
    assert (CE : rw_cells psegsAUS m (p + 120) [C4 (Z_to_bv 64 (gz_err g))]).
    { pose proof CL as C1. unfold GzStateP.gz_cells in C1.
      match type of C1 with rw_cells ?segs ?m0 ?a ?cs =>
        apply (proj1 (Malloc_ifaceP.rw_cells_app segs m0 a (firstn 23 cs) (skipn 23 cs))) in C1 end.
      destruct C1 as [_ C1]. cbn [firstn skipn cells_size csize GzStateP.c4 GzStateP.c8] in C1.
      match type of C1 with rw_cells _ _ ?a _ => replace a with (p + 120) in C1 by lia end.
      apply (proj1 (Malloc_ifaceP.rw_cells_app psegsAUS m (p + 120) [C4 (Z_to_bv 64 (gz_err g))] _)) in C1.
      exact (proj1 C1). }
    assert (ER : - 2 ^ 31 <= gz_err g < 2 ^ 31).
    { destruct RG as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RE & _). exact RE. }
    exact (conj CE (conj ER (conj BK (conj BS AP)))).
  Qed.

  Lemma gzv_ahandle_of_wA : forall (m : mem) (d : DSA) (LBL : list ablk3) (p : Z) (g : gzst),
    whandleA m d LBL p g -> ahandleA m d LBL p g.
  Proof.
    intros m d LBL p g (HM & HR & HH & HW & HI).
    split; [| exact HI].
    split; [exact HR |]. split.
    - intros HRD. rewrite HM in HRD. unfold GZ_WRITE, GZ_READ in HRD. lia.
    - intros _. exact (conj HH HW).
  Qed.

   
   
   
  Lemma gzv_stall_msg_okA : forall (RNG : footprint) (m : mem) (LBs : list ablock) (sp' tp' : word)
      (Lm : N -> option ablk3) (p : Z) (g : gzst) (a2 : word),
    bv_unsigned a2 = GzVprintfSAU.STALL_SA ->
    Mem.mem_inv psegsAUS m -> str_out GzVprintfSAU.STALL_SA (Prelim.zlength STALL_MSG + 1) ->
    GzVprintfSAU.GZV_SHZ_A AHEAPS glob_shzS -> glob_shzS m ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    rng RNG (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo) ->
    (forall x, GzOpenSAU.gz_error_xA Lm p g x -> AddrAUS.img_hi <= x) ->
    GzCallP.cstr_at psegsAUS str_out m (bv_unsigned a2) STALL_MSG /\ 0 < bv_unsigned a2 /\ bv_unsigned a2 <= ATOP
    /\ Z.of_nat (length STALL_MSG) <= 40
    /\ exists slack : list byte,
         GzOpenS.msg_slack psegsAUS m (bv_unsigned a2) STALL_MSG slack
         /\ GzOpenSAU.kept_roA sched_fp errno_addrA sys_fpA aclientS LBs sp' tp' (bv_unsigned a2)
              (Z.of_nat (length STALL_MSG) + 1 + Z.of_nat (length slack))
         /\ GzOpenSAU.str_shA RNG m (bv_unsigned a2) (Z.of_nat (length STALL_MSG) + 1)
              (Z.of_nat (length STALL_MSG) + 1 + Z.of_nat (length slack))
         /\ GzOpenSAU.gz_msg_roA (bv_unsigned a2) STALL_MSG
         /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m (bv_unsigned a2)
              (Z.of_nat (length STALL_MSG) + 1)
         /\ GzOpenSAU.msg_avoids_xA Lm p g (bv_unsigned a2)
              (Z.of_nat (length STALL_MSG) + 1 + Z.of_nat (length slack))
         /\ bv_unsigned a2 + Z.of_nat (length STALL_MSG) + 1 + Z.of_nat (length slack) <= 2 ^ 47.
  Proof.
    intros RNG m LBs sp' tp' Lm p g a2 Ha2 MI SO SHZ GS RI RS XI.
    rewrite Ha2.
    pose proof gzv_stall_lenA as LS.
    pose proof gzv_stall_imgA as (I0 & IATOP & ILO & IHI & ISHB & I47 & I8 & I7 & ISLO & ISHI).
    pose proof (@ATOP_range rc) as AR.
    pose proof (Nat2Z.is_nonneg (length gzv_stall_slackA)) as K0.
    destruct GzVprintfKitAU.gzv_stall_litA as (LRO & LBY & LCH).
    rewrite LS in LRO.
    split.
    { unfold GzCallP.cstr_at. split; [exact (LBY m MI)|]. split; [exact LCH|].
      unfold Prelim.zlength in SO. exact SO. }
    split; [exact I0|]. split; [lia|]. split; [lia|].
    exists gzv_stall_slackA. rewrite LS. change (25 + 1) with 26.
    split.
    { unfold GzOpenS.msg_slack. rewrite LS.
      replace (GzVprintfSAU.STALL_SA + 25 + 1) with (GzVprintfSAU.STALL_SA + 26) by lia.
      split; [| exact I8].
      apply Mem.ro_bytes_at; [exact MI | lia | lia | exact gzv_stall_slack_roA]. }
    split.
    { unfold GzOpenSAU.kept_roA, GzCallAU.gz_str_kept_roA. intros x Hx. right. apply LRO. lia. }
    split.
    { unfold GzOpenSAU.str_shA.
      split.
      { assert (SH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS m GzVprintfSAU.STALL_SA (Prelim.zlength STALL_MSG + 1)).
        { exact (GzVprintfKitAU.gzv_stall_shA AHEAPS glob_shzS m SHZ GS). }
        unfold Prelim.zlength in SH. rewrite LS in SH. exact SH. }
      split; [unfold amem_rng; left; lia|].
      split; [apply (ExecF.rng_sub RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)); [exact RI | lia | lia]|].
      apply (ExecF.rng_sub RNG (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo));
        [exact RS | lia | lia]. }
    split.
    { unfold GzOpenSAU.gz_msg_roA. rewrite LS. split; apply Z.leb_le; vm_compute; reflexivity. }
    split.
    { pose proof (GZV_RO_WIN m GS) as RW. rewrite LS in RW. exact RW. }
    split; [| lia].
    unfold GzOpenSAU.msg_avoids_xA. intros x Hx HX. pose proof (XI x HX). lia.
  Qed.

   
  Definition gzv_stall_stmtA : Prop :=
    forall (ra sp gp tp s0 s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (fc : bv 32) (m : mem) (AL : alayout) (RNG : footprint) (st : PStateA) (d : DSA) (LB LBL : list ablk3)
           (FK : list ablock) (p : Z) (g : gzst)
           (lo B A VA : Z) (fmt : list Z) (slots : list word) (args : list pargA) (ps : list (list Z)) (r : Z)
           (canary : word)
           (t0' t1' t2' k0 k1 x0 x1 x2 a3' a4' a5' a6' a7' k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 t3' t4' t5' t6' : word)
           (F3 : bvmap 5 word) (fc3 : bv 32) (m3 : mem) (st3 : PStateA) (d3 : DSA) (LBL3 : list ablk3) (g3 : gzst)
           (RNG3 : footprint),
      preA ra sp tp a0 a1 a2 fc m AL RNG st d LB LBL FK p g lo B A VA fmt slots args ps r canary ->
      midA ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL RNG m d LB LBL FK p g lo B A VA fmt slots args r
        GzOpenS.GZERROR_TICKS m3 st3 d3 LBL3 g3 fc3 RNG3 ->
      GzipRuntimePinAU.pin psegsAUS LOCPS m tp ->
      gz_again g3 <> 0 ->
      bv_unsigned k8 = p + 120 -> bv_unsigned k4 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (p + 120) ->
      bv_unsigned x0 = p -> bv_unsigned x1 = (- 5) mod 2 ^ 64 -> bv_unsigned x2 = AddrAUS.d_gzwrite____str__3 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA RNG3 (liftA (fun hk => gzv_stall hk g3) d3) st3
        (POST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d)
        (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0x540)) (Z_to_bv 64 (bv_unsigned sp - 128)) gp tp t0' t1' t2'
                 k0 k1 x0 x1 x2 a3' a4' a5' a6' a7' k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 t3' t4' t5' t6')
            F3 (Z_to_bv 64 AddrAUS.f_gz_error) fc3 None m3 (seg_rom psegsAUS)).

   
   
   
  

  Hypothesis HDEPTHS : 0 <= DEFL_DEPTH_A /\ DEFL_DEPTH_A mod 16 = 0
    /\ 0 <= TMALLOC_DEPTH_A /\ TMALLOC_DEPTH_A mod 16 = 0 /\ 0 <= FREE_DEPTH_A /\ FREE_DEPTH_A mod 16 = 0
    /\ 0 <= TSWRITE_DEPTH_A /\ TSWRITE_DEPTH_A mod 16 = 0 /\ 0 < GZERROR_DEPTH_A /\ GZERROR_DEPTH_A mod 16 = 0
    /\ 0 <= MEMSET_DEPTH_A /\ MEMSET_DEPTH_A mod 16 = 0 /\ 0 <= MEMCPY_DEPTH_A /\ MEMCPY_DEPTH_A mod 16 = 0
    /\ 0 <= STRERR_DEPTH_A /\ STRERR_DEPTH_A mod 16 = 0 /\ 0 <= ERRNO_DEPTH_A /\ ERRNO_DEPTH_A mod 16 = 0
    /\ 0 <= GZVACATE_DEPTH_A /\ GZVACATE_DEPTH_A mod 16 = 0 /\ 0 <= AMEMMOVE_DEPTH_A /\ AMEMMOVE_DEPTH_A mod 16 = 0
    /\ 0 <= ICVSN_DEPTH_A /\ ICVSN_DEPTH_A mod 16 = 0.

  Lemma gzv_stall_okA : gzv_stall_stmtA.
  Proof.
    unfold gzv_stall_stmtA.
    intros ra sp gp tp s0 s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m AL RNG st d LB LBL FK p g lo B A VA fmt slots
      args ps r canary t0' t1' t2' k0 k1 x0 x1 x2 a3' a4' a5' a6' a7' k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 t3' t4' t5' t6'
      F3 fc3 m3 st3 d3 LBL3 g3 RNG3 HPRE HMID PIN HAG Hk0 Hk8 Hx0 Hx1 Hx2.
    unfold GzVprintfPhasesAU.gzv_preA in HPRE.
    destruct HPRE as (SHZ & Ha0 & Hp & Ha1 & Ha2 & AH0 & SZB & LP0 & CP0 & FB & FC & A64 & ASP & AROM & AGL & AFP
                      & VAA & VSP & VTOP & V47 & VX & ARG & FOK0 & POS & SSP & SOUT).
    unfold GzVprintfPhasesAU.gzv_midA in HMID. cbv zeta in HMID.
    destruct HMID as ((j & FRm) & STK3 & WH3 & SZ3 & CPO1 & BK1 & LK1 & SCH3 & CFG3 & CPR3 & LP3 & FB3 & VA3 & ARG3
                      & CAN3 & POS3 & FPC & ALC & BLK3).
     
    pose proof CP0 as [(_ & P2e & _) (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (IDSe & _) & _)].
     
    pose proof CPR3 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                        (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    destruct (L1 _ _ _ _ _ _ P6) as (SC3 & ST3 & LD3).
    destruct P15 as (FP1 & FP2 & FP3 & FP4).
    unfold GzCallAU.GZA_PAGE in P9.
     
    pose proof HDEPTHS as (_ & _ & _ & _ & _ & _ & _ & _ & DGZ & DG16 & _).
    assert (DG8 : id (GZERROR_DEPTH_A mod 8 = 0)) by (unfold id; clear - DG16; Z.div_mod_to_equations; lia).
    clear DG16 HDEPTHS.
    assert (DGE : 128 + GZERROR_DEPTH_A <= STK).
    { unfold GzVprintfSAU.GZVPRINTF_DEPTH_A.
      apply Z.add_le_mono; [unfold GzWriteDSAU.GZVPRINTF_FRAME_AU; lia |].
      apply (Z.le_trans _ (Z.max GZERROR_DEPTH_A GZVACATE_DEPTH_A)); apply Z.le_max_l. }
     
    pose proof WH3 as (MD3 & REP3 & HV3 & ((W3a & MOK3 & W3b & PO3) & NX3) & IH3).
    destruct (gzv_err_cellA m3 (Lof d3 LBL3) p g3 REP3) as (_ & _ & _ & BS3 & AP3).
    pose proof BS3 as (kS & LkS & AkS & SkS).
    pose proof IH3 as (_ & INH3 & _).
    destruct (INH3 (gz_self g3) (gzv_self_inA g3)) as (kS' & LkS' & IkS).
    rewrite LkS in LkS'. injection LkS' as EkS. subst kS'.
    assert (INS : In (GzCallAU.to_ablockS kS) (blocksA LB LBL3 FK))
      by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact IkS).
    assert (SBD : 0 <= LibBlkMapA.ab3_addr kS /\ 0 <= LibBlkMapA.ab3_size kS
                  /\ LibBlkMapA.ab3_addr kS + LibBlkMapA.ab3_size kS <= ATOP) by exact (L3 _ _ _ _ _ _ P1 INS).
    destruct SBD as (SB0 & SB1 & SB2). rewrite AkS in SB0, SB2.
     
    assert (BLKS : forall x, GzOpenSAU.gz_error_xA (Lof d3 LBL3) p g3 x ->
              exists k, In (GzCallAU.to_ablockS k) (blocksA LB LBL3 FK)
                /\ LibBlkMapA.ab3_addr k <= x < LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k).
    { intros x HX. destruct (gzv_errx_blkA (Lof d3 LBL3) p g3 LBL3 x BS3 IH3 HX) as (k & Ik & Hk).
      exists k. split; [| exact Hk].
      unfold GzCallAU.gz_blocksA. apply in_or_app; left. apply in_map. apply in_or_app; right. exact Ik. }
    assert (FRX : forall a, bv_unsigned sp - 128 <= a < bv_unsigned sp ->
              ~ GzOpenSAU.gz_error_xA (Lof d3 LBL3) p g3 a /\ ~ xsysA tp a).
    { intros a Ha. split.
      - intros HX. destruct (BLKS a HX) as (k & INK & Hk).
        assert (KB : 0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k
                     /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) by exact (L3 _ _ _ _ _ _ P1 INK).
        lia.
      - intros HX. rewrite X1 in HX. pose proof (X_BELOW a HX). lia. }
    assert (XI : forall x, GzOpenSAU.gz_error_xA (Lof d3 LBL3) p g3 x -> AddrAUS.img_hi <= x).
    { intros x HX. destruct (BLKS x HX) as (k & INK & Hk).
      assert (KI : AddrAUS.img_hi <= LibBlkMapA.ab3_addr k) by exact (A_IMG _ _ _ _ _ _ P1 INK). lia. }
     
    assert (SPU : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 128)) = bv_unsigned sp - 128)
      by (apply unsigned_lit; lia).
    assert (RA0 : 0 <= AddrAUS.f_gzvprintf + 0x540) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (RA1 : AddrAUS.f_gzvprintf + 0x540 < 2 ^ 64) by (apply Z.ltb_lt; vm_compute; reflexivity).
    assert (RA2 : (AddrAUS.f_gzvprintf + 0x540) mod 2 = 0) by (vm_compute; reflexivity).
     
    assert (CPE : call_preA GZERROR_DEPTH_A GzOpenS.GZERROR_TICKS AL RNG3 m3 st3 d3 LB LBL3 FK
                    (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0x540)) (Z_to_bv 64 (bv_unsigned sp - 128)) tp fc3 lo B).
    { apply (H_CPRE GZERROR_DEPTH_A GzOpenS.GZERROR_TICKS GzOpenS.GZERROR_TICKS AL RNG3 m3 m3 st3 d3 LB LBL3 FK ra
               (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0x540)) sp tp fc3 lo B (fun _ => False) []).
      - exact CPR3.
      - exact DGZ.
      - exact DGE.
      - lia.
      - rewrite (unsigned_lit _ (conj RA0 RA1)). exact RA2.
      - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_refl.
      - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_refl.
      - unfold GzDpostSeqAU.gz_wfx_okA. constructor.
      - exact P10.
      - exact ST3. }
     
    unfold gzv_stall.
    apply (H_SEG (fun g1 _ => ZIface.sret (gz_err g1, g1)) GzPrintf_m.Z_BUF_ERROR (Some STALL_MSG) 0 0 gz_blks
             (fun _ _ _ => True) 128 AL RNG3 m3 st3 d3 LB LBL3 FK (Z_to_bv 64 (AddrAUS.f_gzvprintf + 0x540))
             (Z_to_bv 64 (bv_unsigned sp - 128)) gp tp t0' t1' t2' k0 k1 x0 x1 x2 a3' a4' a5' a6' a7' k2 k3 k4 k5 k6 k7
             k8 k9 k10 k11 t3' t4' t5' t6' F3 fc3 lo B (bv_unsigned sp) p g3
             [CB 24%nat j; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
             (POST ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 AL LB LBL FK lo B p m RNG g d)).
    - eapply (GzipDiagnosticAU.diagnose RESV).
      + exact Hx0.
      + exact Hp.
      + assert (code : x1 = Z_to_bv 64 (-5)) by (apply bv_eq; rewrite unsigned_lit_wrap; exact Hx1).
        rewrite code. reflexivity.
      + unfold gz_s32, GzPrintf_m.Z_BUF_ERROR. lia.
      + discriminate.
      + exact PO3.
      + exact REP3.
      + exact IH3.
      + exact XI.
      + intros R m' d' blocks h inv globals img shadow away.
        exact (gzv_stall_msg_okA R m' (blocksA LB blocks FK) (Z_to_bv 64 (bv_unsigned sp - 128)) tp (Lof d' blocks)
                 p h x2 Hx2 inv I SHZ globals img shadow away).
      + pose proof CP0 as [(initial_heap & _) _].
        pose proof CPO1 as [(_ & _ & _ & _ & _ & _ & agree & _) _].
        eapply GzipPrintfPinAU.after_phase; [exact X1|exact initial_heap|exact (proj1 (proj1 AH0))|exact (proj2 AH0)
          |exact P1|exact REP3|exact IH3|exact agree|exact PIN].
      + exact CPE.
    - exact CPE.
    - exact LP3.
    - exact SPU.
    - lia.
    - exact FRm.
    - reflexivity.
    - exact FRX.
    - exact Hx0.
    - exact Hp.
    - assert (EX1 : x1 = Z_to_bv 64 (- 5)) by (apply bv_eq; rewrite unsigned_lit_wrap; exact Hx1).
      rewrite EX1. unfold GzPrintf_m.Z_BUF_ERROR. vm_compute. reflexivity.
    - unfold gz_s32, GzPrintf_m.Z_BUF_ERROR. lia.
    - exact (gzv_stall_msg_okA RNG3 m3 (blocksA LB LBL3 FK) (Z_to_bv 64 (bv_unsigned sp - 128)) tp (Lof d3 LBL3) p g3
               x2 Hx2 P10 SOUT SHZ P12 FP3 FP4 XI).
    - exact PO3.
    - exact REP3.
    - exact IH3.
    - exact MOK3.
    - exact (H_SYSWF m3 _ SC3).
    - intros g1 kept _. cbv beta. apply GzRunFacts.gz_runL_ret; [lia | lia | exact I].
    - intros g1. cbv beta. apply GzRunFacts.gz_lfr_ret.
    - intros g1 d1 st1 RNG1 m1 LBL1 F1 fc1 t0'' t1'' t2'' a0'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6''
        EG FREG CPO BK LK LKP REP1 IH1 FR1 SCH1 CFG1 ALC1 SWF1 OK1 BLK1.
      pose proof CPO as ((Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13 & Q14 & Q15) & QX & QND
                         & QIDS).
      rewrite SPU in Q3.
       
      destruct (gzv_err_cellA m1 (Lof d1 LBL1) p g1 REP1) as (EC1 & ER1 & BKB1 & BS1 & _).
      pose proof BS1 as (kS1 & LkS1 & AkS1 & SkS1).
      pose proof IH1 as (_ & INH1 & _).
      destruct (INH1 (gz_self g1) (gzv_self_inA g1)) as (kS1' & LkS1' & IkS1).
      rewrite LkS1 in LkS1'. injection LkS1' as EkS1. subst kS1'.
      assert (INS1 : In (GzCallAU.to_ablockS kS1) (blocksA LB LBL1 FK))
        by (unfold GzCallAU.gz_blocksA; apply in_or_app; left; apply in_map; apply in_or_app; right; exact IkS1).
      assert (FPA1 : gz_fpA RNG1 p).
      { assert (R12 : rng RNG1 (LibBlkMapA.ab3_addr kS1) (LibBlkMapA.ab3_size kS1)
                      /\ rng RNG1 (shadow_of (LibBlkMapA.ab3_addr kS1))
                           (Z.of_nat (nshz (LibBlkMapA.ab3_addr kS1) (LibBlkMapA.ab3_size kS1))))
          by exact (L4 _ _ _ _ _ kS1 Q5 INS1).
        destruct R12 as (R1 & R2). rewrite AkS1 in R1, R2.
        assert (NL : Z.of_nat (nshz p 248) <= Z.of_nat (nshz p (LibBlkMapA.ab3_size kS1))).
        { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
        apply (fun H => ExecF.rng_sub RNG1 p (LibBlkMapA.ab3_size kS1) p 248 H (Z.le_refl p) ltac:(lia)) in R1.
        apply (fun H => ExecF.rng_sub RNG1 (shadow_of p) (Z.of_nat (nshz p (LibBlkMapA.ab3_size kS1))) (shadow_of p)
                          (Z.of_nat (nshz p 248)) H (Z.le_refl _) ltac:(lia)) in R2.
        exact (conj R1 R2). }
       
      assert (FSTK1 : rng RNG1 lo (bv_unsigned sp - lo)).
      { apply (ExecF.rng_sub RNG1 lo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top AL - lo)); [| lia | lia].
        apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.rng_fpk AL RNG3 RNG1 _ _ Q1 FP1). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.zapart_atop. lia. }
       
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.zliftS_idleA (ModelA.amallocD RESV) ModelA.afreeD RNG1 _ ZHooksD.G0 _ (gz_err g1, g1) d1 st1).
      { reflexivity. }
      rewrite (ret_pc_even (AddrAUS.f_gzvprintf + 0x540) (conj RA0 RA1) RA2).
      assert (P64 : p + 248 <= 2 ^ 64) by lia.
      assert (LOA : ATOP <= lo) by lia.
      assert (LOS : lo + 128 <= bv_unsigned sp) by lia.
      assert (SPHI : bv_unsigned sp <= 2 ^ 47) by lia.
      apply (gzv_stall_ret_walkA RNG1 _ sp gp tp t0'' t1'' t2'' k0 k1 a0'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' k2 k3 k4
               k5 k6 k7 k8 k9 k10 k11 t3'' t4'' t5'' t6'' ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 j F1 fc1 m1 lo p
               (gz_err g1) Hp P64 Hk0 Hk8 ER1 EC1 BKB1 FPA1 FR1 Q3 LOA LOS SPHI FSTK1 Q2).
      intros ST6.
      apply ExecF.evtF_done.
       
      assert (CPOS : call_postA STK sp tp AL RNG3 LB LBL3 FK (GzOpenSAU.gz_error_xA (Lof d3 LBL3) p g3) lo m3 st1 d1 m1
                       LBL1 fc1 B RNG1).
      { apply (H_CPOST GZERROR_DEPTH_A GzOpenS.GZERROR_TICKS AL RNG3 m3 st3 d3 LB LBL3 FK ra sp tp fc3 fc1 lo B m3 m1 m1
                 (GzOpenSAU.gz_error_xA (Lof d3 LBL3) p g3) (GzOpenSAU.gz_error_xA (Lof d3 LBL3) p g3) st1 d1 LBL1 RNG1
                 [] []).
        - exact CPR3.
        - exact DGZ.
        - exact DGE.
        - exact DG8.
        - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_refl.
        - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_refl.
        - unfold GzDpostSeqAU.gz_wfx_okA. constructor.
        - exact CPO.
        - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_refl.
        - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_refl.
        - unfold GzDpostSeqAU.gz_wfx_okA. constructor.
        - exact Q2.
        - assert (SPL : lo <= bv_unsigned sp - 128 <= bv_unsigned sp) by lia.
          exact (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_split psegsAUS m1 lo (bv_unsigned sp - 128) (bv_unsigned sp) ST6 SPL)).
        - intros x HX. left. exact HX.
        - intros x Hx HX. destruct (BLKS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of x) HX) as (k & INK & Hk).
          exact (A_OFFSH _ _ _ _ _ k x P1 INK ltac:(lia) Hk). }
       
      assert (XTF : forall x, GzOpenSAU.gz_error_xA (Lof d3 LBL3) p g3 x ->
                gzfpA (Lof d3 LBL3) p g3 x \/ gzfpA (Lof d LBL) p g x
                \/ ~ aclientS (blocksA LB LBL FK) (bv_unsigned sp) x).
      { intros x HX. left. exact (gzv_errx_fpA (Lof d3 LBL3) p g3 x BS3 AP3 HX). }
      destruct (H_FOLD sp tp AL RNG RNG3 RNG1 LB LBL LBL3 LBL1 FK lo B p m m3 m1 st3 st1 d d3 d1 fc3 fc1 g g3 g1
                  (GzOpenSAU.gz_error_xA (Lof d3 LBL3) p g3) CPO1 BK1 LK1 FPC ALC IDSe P2e CPOS BK LK OK1 XTF)
        as (CPF & BKF & LKF).
       
      unfold GzVprintfSAU.gzv_postA. cbv beta iota zeta.
      exists t0'', t1'', t2'', a1'', a2'', a3'', a4'', a5'', a6'', a7'', t3'', t4'', t5'', t6'', F1, fc1, m1, LBL1.
      split; [reflexivity |].
      split; [exact CPF |]. split; [exact BKF |]. split; [exact LKF |].
      apply gzv_ahandle_of_wA.
      exact (H_WAE GZERROR_DEPTH_A (Z_to_bv 64 (bv_unsigned sp - 128)) tp AL RNG3 RNG1 LB LBL3 LBL1 FK lo B p m3 m1 st1
               d3 d1 fc1 g3 g1 GzPrintf_m.Z_BUF_ERROR (Some STALL_MSG) WH3 EG CPO LK LKP REP1 IH1 X1 P3 P2).
  Qed.
End GzipPrintfStallCutAU.
