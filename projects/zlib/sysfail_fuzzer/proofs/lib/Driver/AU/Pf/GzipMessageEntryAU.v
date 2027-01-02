(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDirectMemoryAU.


From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzLeafStateAU GzLeafKeepAU GzOpenSAU ZliftSKitA GzMallocCalleeSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipErrorCasesAU GzErrNullAU GzErrorWalkSAU GzipErrorWalkMoreAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrorCellsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMallocTail.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA CalleeI6a GlobRelroHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrorStrlenKitSAU GzErrorMsgRouteKit2SAU GzErrorMsgRouteKit3SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_strlenA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostSeqAU GzFreeStepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrorCaseDPathSAU GzErrorMsgPreMallocSAU GzErrorMsgPre2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrorStrlenKeepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrMsgH3A.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation PStateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).

 
Lemma gecdo_wz_signedA : forall x : word, Z_to_bv 64 (bv_signed x) = x.
Proof.
  intros x. apply bv_eq. rewrite unsigned_lit_wrap, zb_signed.
  pose proof (bv_unsigned_in_range 64 x) as Hr. unfold bv_modulus in Hr. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Hr.
  destruct (Z.ltb_spec0 (bv_unsigned x) (2^63)).
  - apply Z.mod_small. lia.
  - replace (bv_unsigned x - 2^64) with (bv_unsigned x + (-1) * 2^64) by lia. rewrite Z.mod_add by lia.
    apply Z.mod_small. lia.
Qed.

 
Lemma gecdo_amalloc_pos : 0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK.
Proof. apply Z.ltb_lt. vm_compute. reflexivity. Qed.

 
Lemma gecdo_ret_pcA : forall z : Z, ((0 <=? z) && (z <? 2 ^ 64) && (z mod 2 =? 0))%bool = true ->
  ret_pc (Z_to_bv 64 z) = Z_to_bv 64 z.
Proof.
  intros z H. apply andb_prop in H as (H & H3). apply andb_prop in H as (H1 & H2).
  apply ret_pc_even; [split; [apply Z.leb_le | apply Z.ltb_lt]; assumption | apply Z.eqb_eq; assumption].
Qed.

Section GzipMessageEntryAU.
  Context {rc : runConstT}.
  Variable AI : AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPS := (AMalloc_iface.AHEAP AI).
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_preA : Z -> mem -> SysState.sysS -> word -> word -> Z -> Prop.
  Variable errno_preA : Z -> mem -> word -> word -> word -> Prop.
  Variable sys_cellsA : mem -> SysState.sysS -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  #[local] Abbreviation RATPA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
  Variable aclientS : list ablock -> Z -> Z -> Prop.
  Variable str_out : Z -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZERROR_DEPTH_SA : Z.
  Variable LOCPS : Z.
  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L2 : GzCallAU.GZA_ERRNO_CELL psegsAUS errno_preA errno_addrA.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallAU.GZA_AHEAP_FP AHEAPS.
  Hypothesis L6 : GzCallAU.GZA_RT_SHBASE psegsAUS rt_cellsS.
  Hypothesis W_AHEAP : @GzCallAU.GZA_AHEAP_WR rc psegsAUS AHEAPS.
  Hypothesis W_RAUXV : @GzCallAU.GZA_RAUXV_WR rc psegsAUS AHEAPS rauxv_okA.
  Hypothesis W_SCHED : @GzCallAU.GZA_SCHED_WR rc psegsAUS AHEAPS sched_rep.
  Hypothesis W_SYS : @GzCallAU.GZA_SYS_WR rc psegsAUS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : @GzCallAU.GZA_ERRNO_WR rc psegsAUS AHEAPS errno_addrA RATPA.
  Hypothesis W_RT : @GzCallAU.GZA_RT_WR rc psegsAUS AHEAPS rt_cellsS.
  Hypothesis W_GLOB : @GzCallAU.GZA_GLOB_WR rc psegsAUS AHEAPS glob_shzS.
  Hypothesis W_STKSH : @GzCallAU.GZA_STKSH_WR rc psegsAUS AHEAPS.
  Hypothesis HMDEPTH : 80 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK <= GZERROR_DEPTH_SA.
  Hypothesis HSDEPTH : 80 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK <= GZERROR_DEPTH_SA.
  Hypothesis H_TAIL8 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMallocTail.ablock_tail8 AI.
  Hypothesis H_RTC : forall m : mem, rt_cellsS m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m.
  Hypothesis HPF : @GzCallAU.GZA_PRE_FRAME rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA
                     sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS.
  Hypothesis W_LOC : @GzCallAU.GZA_LOCALE_WR rc psegsAUS AHEAPS RATPA.
  Hypothesis N_SYS : GzCallAU.GZA_SYS_NEXT psegsAUS sys_preA sys_cellsA.
  Hypothesis N_ERRNO : GzCallAU.GZA_ERRNO_NEXT psegsAUS errno_preA errno_addrA.
  Hypothesis P_SYS : GzCallAU.GZA_SYS_PUSH psegsAUS sys_preA.
  Hypothesis P_ERRNO : GzCallAU.GZA_ERRNO_PUSH errno_preA.

  Local Notation pre := (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep
    rauxv_okA sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS).

  Definition path_at_malloc (LBL : list ablk3) (m : mem) (p : Z) (g : gzst) : Prop :=
    exists (pa : Z) (kp : ablk3), In kp LBL /\
      LibBlkMapA.ab3_addr kp = pa /\ Z.of_nat (length (gz_path g)) + 1 <= LibBlkMapA.ab3_size kp /\
      (LibBlkMapA.ab3_addr kp + LibBlkMapA.ab3_size kp <= p \/ p + 248 <= pa) /\
      rw_cells psegsAUS m (p + 32) [C8 (Z_to_bv 64 pa)] /\
      rw_cells psegsAUS m pa [CB (length (gz_path g) + 1) (GzStateP.zbytes (gz_path g ++ [0]))] /\
      GzLeafStateAU.blk_shA m pa (Z.of_nat (length (gz_path g)) + 1).

  Definition at_message_malloc
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a2 : word)
    (F : bvmap 5 word) (fc : bv 32) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
    (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (err : Z) (s : list Z) (lo B : Z)
    (ms : machine_state) : Prop :=
    exists (ks : ablk3) (j8 : list byte) (m2 m3 m4 : mem)
           (t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c : word),
      ms = (MS
         (mkR (Z_to_bv 64 (AddrAUS.f_gz_error + 248)) (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0c t1c t2c a2 (Z_to_bv 64 (p + 120)) (Z_to_bv 64 (Z.of_nat (length (GzStateP.zbytes (gz_path g))) + Z.of_nat (length (GzStateP.zbytes s)) + 3)) a1c a2c a3c a4c a5c a6c
            a7c (Z_to_bv 64 (p + 128)) (Z_to_bv 64 (p + 32)) (Z_to_bv 64 (Z.of_nat (length (GzStateP.zbytes (gz_path g))))) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 16)) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15)) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 4)) s8 s9 s10 s11 t3c t4c t5c t6c)
         F (Z_to_bv 64 AddrAUS.f_tramp_malloc) fc None m4 (seg_rom psegsAUS)) /\
      (In ks LBL) /\
      (LibBlkMapA.ab3_addr ks = p) /\
      (248 <= LibBlkMapA.ab3_size ks) /\
      (0 <= p) /\
      (p + 248 <= ATOP) /\
      (bv_unsigned a2 <= ATOP) /\
      (ATOP <= lo) /\
      (lo + 80 <= bv_unsigned sp) /\
      (bv_unsigned sp <= 2 ^ 47) /\
      (rng RNG lo (bv_unsigned sp - lo)) /\
      (rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)) /\
      (p + 248 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= p) /\
      (tp = Z_to_bv 64 RATPA) /\
      (AHEAPS L RNG (ModelA.psa_m st) (GzCallAU.gz_blocksA LB LBL FK) m) /\
      (forall k : ablk3, In k (LB ++ LBL) -> 0 <= LibBlkMapA.ab3_addr k /\ 0 <= LibBlkMapA.ab3_size k /\ LibBlkMapA.ab3_addr k + LibBlkMapA.ab3_size k <= ATOP) /\
      (GzCallAU.gz_fp0A AddrAUS.img_lo AddrAUS.img_hi L RNG lo) /\
      (munch [(bv_unsigned sp - 80, bv_unsigned sp); (p + 120, p + 124)] m m2) /\
      (wmono psegsAUS m m2) /\
      (GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA LB LBL FK) (bv_unsigned sp - 80) (bv_unsigned sp) (GzOpenSAU.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g) [(bv_unsigned sp - 80, bv_unsigned sp); (p + 120, p + 124)]) /\
      (pre (GZERROR_DEPTH_SA - 80) GzOpenS.GZERROR_TICKS L RNG m2 st d LB LBL FK 
         (Z_to_bv 64 (AddrAUS.f_gz_error + 224)) (Z_to_bv 64 (bv_unsigned sp - 80)) tp fc lo B) /\
      (GzCallAU.gz_stk_chgA psegsAUS lo (bv_unsigned sp - 80) m2 m3) /\
      (mem_inv psegsAUS m3) /\
      (pre (GZERROR_DEPTH_SA - 80) GzOpenS.GZERROR_TICKS L RNG m3 st d LB LBL FK 
         (Z_to_bv 64 (AddrAUS.f_gz_error + 224)) (Z_to_bv 64 (bv_unsigned sp - 80)) tp fc lo B) /\
      (GzCallAU.gz_stk_chgA psegsAUS lo (bv_unsigned sp - 80) m3 m4) /\
      (mem_inv psegsAUS m4) /\
      (stk psegsAUS m4 lo (bv_unsigned sp - 80)) /\
      (pre (GZERROR_DEPTH_SA - 80) GzOpenS.GZERROR_TICKS L RNG m4 st d LB LBL FK 
         (Z_to_bv 64 (AddrAUS.f_gz_error + 224)) (Z_to_bv 64 (bv_unsigned sp - 80)) tp fc lo B) /\
      (pre ABase.AMALLOC_STACK 1 L RNG m4 st d LB LBL FK (Z_to_bv 64 (AddrAUS.f_gz_error + 248))
         (Z_to_bv 64 (bv_unsigned sp - 80)) tp fc lo B) /\
      (rw_cells psegsAUS m4 (bv_unsigned sp + -80) [CB 8 j8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]) /\
      (rw_cells psegsAUS m4 (p + 120) [C4 (Z_to_bv 64 err)]) /\
      (rw_cells psegsAUS m4 (p + 128) [C8 (Z_to_bv 64 0)]) /\
      (GzHandleSAU.gz_blkA m4 p) /\
      path_at_malloc LBL m4 p g /\
      (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) = bv_unsigned sp - 80).

  Lemma from_frame :
    forall (ra sp gp tp current_ra current_s3 current_s6 current_s7 t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (err : Z) (s : list Z) (lo B : Z),
      gz_msg g = GzNoMsg -> err <> Z_MEM_ERROR ->
      0 < p -> gz_s32 err ->
      GzipErrorCasesAU.gzerr_msg_okA sched_fp errno_addrA sys_fpA aclientS str_out RNG m LB LBL FK sp tp d p g a2 (Some s) ->
      GzPathS.gz_path_ok g ->
      GzOpenSAU.repA gz_defrep gz_infrep m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g ->
      GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) g LBL ->
      GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp ->
      @GzOpenSAU.cpreA rc AHEAPS sched_rep rauxv_okA sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS
        atraces_okS aresv_okS GZERROR_DEPTH_SA GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      forall (m1 : mem) (j8 : list byte),
      munch [(bv_unsigned sp - 80, bv_unsigned sp)] m m1 ->
      wmono psegsAUS m m1 -> mem_inv psegsAUS m1 -> stk psegsAUS m1 lo (bv_unsigned sp - 80) ->
      rw_cells psegsAUS m1 (bv_unsigned sp + -80) [CB 8 j8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      rw_cells psegsAUS m1 (p + 128) [C8 (Z_to_bv 64 0)] ->
      u8ro psegsAUS m1 (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) ->
      ExecF.evtF psegsAUS RNG
        (at_message_malloc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a2 F fc L RNG m st d LB LBL FK p g err s lo B)
        (MS (mkR current_ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 a2 (Z_to_bv 64 (p+120))
             (Z_to_bv 64 p) (Z_to_bv 64 err) (Z_to_bv 64 0) a3 a4 a5 a6 a7 (Z_to_bv 64 (p+128)) current_s3
             (Z_to_bv 64 SHB) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 16)) current_s6 current_s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (AddrAUS.f_gz_error + 164)) fc None m1 (seg_rom psegsAUS)).
  Proof.
    intros ra sp gp tp current_ra current_s3 current_s6 current_s7 t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc L RNG m st d LB LBL FK p g err s lo B Em NEM Hp Herr Hmsg HPO Hrep Hheap
           Hloc Hpre.
    pose proof Hpre as Hpre0. unfold GzOpenSAU.cpreA in Hpre0.
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc0 & LL1 & LL2 & LL3 & LL4 & Hrg & Hrest & Hbf & Hmd & Hap & BLK).
    assert (Ema : ma = 0).
    { destruct Hrest as (_ & _ & _ & Hmsg0 & _). change (GzLeafStateAU.msg_okA m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) g ma) in Hmsg0. unfold GzLeafStateAU.msg_okA in Hmsg0. rewrite Em in Hmsg0. exact Hmsg0. }
    subst ma.
    pose proof Hs as (ks & Hks & Hka & Hkz).
    assert (INS : In ks LBL).
    { destruct Hheap as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk0 & Hin0).
      rewrite Hks in Hk0. injection Hk0 as <-. exact Hin0. }
    destruct (GzErrNullAU.gze_entryAU AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                rt_cellsS glob_shzS atraces_okS aresv_okS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK
                GZERROR_DEPTH_SA L1 L3 L4 L6 HMDEPTH gecdo_amalloc_pos
                L RNG m st d LB LBL FK ra sp tp fc lo B p ks Hpre0 INS Hka Hkz)
      as (MI & ST & LO80 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO.
    assert (ER : - 2 ^ 31 <= err < 2 ^ 31) by (unfold gz_s32 in Herr; lia).
    destruct (GzErrorCellsSAU.ge_cells_split psegsAUS m p g pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                Hc0 LL1 LL2) as (K0 & K1 & K2 & K3 & K4 & K5 & K6).
    intros m1 j8 MU1 WM1 MI1 ST1 FR1 C128a SZ1.
     
    destruct Hmsg as (HCS & HQ0 & HQA & HS40 & slack & HMS & HKR & HSH & HRO & HAW & HAV & H47).
    destruct Hrest as (HPBK & HPC & HPS & HMSGOK & HBUF & HSTRM).
    destruct HPBK as (kp & Lkp & Akp & Skp).
    pose proof (LibBlkMapA.bmapA_In _ _ _ _ Lkp) as INp.
    destruct (HB kp (in_or_app _ _ _ (or_intror INp))) as (KP0 & KP1 & KP2).
    assert (PA : 0 <= pa /\ pa + Z.of_nat (length (gz_path g)) + 1 <= ATOP) by (rewrite <- Akp; lia).
     
    assert (C120a : rw_cells psegsAUS m1 (p + 120) [C4 (Z_to_bv 64 (gz_err g))]).
    { eapply rw_cells_transport; [exact K3 | exact MU1 | exact WM1 |]. cbn [disjoint_from].
      repeat split; try exact I; cbn; lia. }
    assert (C32a : rw_cells psegsAUS m1 (p + 32) [C8 (Z_to_bv 64 pa)]).
    { eapply rw_cells_transport; [exact K1 | exact MU1 | exact WM1 |]. cbn [disjoint_from].
      repeat split; try exact I; cbn; lia. }
    pose proof BLK as (BAL & BSZ & BRV).
    assert (BLK1 : GzHandleSAU.gz_blkA m1 p).
    { split; [exact BAL|]. split; [|exact BRV]. unfold shz0. rewrite (GzHandleSAU.nshz_248 p ltac:(lia) BAL). exact SZ1. }
     
    eapply (GzipErrorWalkMoreAU.gea_set_goA RNG _ current_ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 a2 (Z_to_bv 64 0)
              a3 a4 a5 a6 a7 (Z_to_bv 64 (p + 128)) current_s3 (Z_to_bv 64 (Z.shiftr p 3 + SHB + 16)) current_s6 current_s7 s8 s9 s10 s11
              t3 t4 t5 t6 F fc m1 p err pa (Z_to_bv 64 (gz_err g)) Hp ltac:(lia) ER
              ltac:(unfold Z_MEM_ERROR in NEM; exact NEM) ltac:(lia) ltac:(lia) MI1 C120a C32a
              BLK1 FPA).
    intros m2 MU2 WM2 MI2 C120b C32b SZ2.
     
    pose proof Hpre0 as Hpre1.
    destruct Hpre1 as [(P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9 & P10 & P11 & P12 & P13 & P14 & P15 & P16)
                       (X1 & X2 & X3 & X4 & X5 & X6 & X7 & X8 & X9 & X10 & X11 & X12 & X13 & X14)].
    pose proof P9 as P9u. unfold GzCallAU.GZA_PAGE in P9u.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    change (2 ^ Z.of_N 64)%Z with (2 ^ 64)%Z in SPR.
    assert (S47 : bv_unsigned sp <= 2 ^ 47) by lia.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -80)) = bv_unsigned sp - 80)
      by (rewrite unsigned_lit by lia; lia).
     
    assert (INBs : In (GzCallAU.to_ablockS ks) (GzCallAU.gz_blocksA LB LBL FK)).
    { unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. exact INS. }
    assert (WR1 : GzCallAU.gz_wr_okA (GzCallAU.gz_blocksA LB LBL FK) lo (bv_unsigned sp)
                    [(bv_unsigned sp - 80, bv_unsigned sp)]).
    { unfold GzCallAU.gz_wr_okA. constructor; [cbv beta; left; cbn [fst snd]; lia | constructor]. }
    assert (WR2 : GzCallAU.gz_wr_okA (GzCallAU.gz_blocksA LB LBL FK) lo (bv_unsigned sp) [(p + 120, p + 124)]).
    { unfold GzCallAU.gz_wr_okA. constructor; [| constructor].
      cbv beta. right. exists ks. split; [exact INBs | cbn [fst snd]; lia]. }
    pose proof (W_AHEAP _ _ _ _ m m1 lo (bv_unsigned sp) _ P1 P9 S47 MU1 WM1 WR1) as HAH1.
    pose proof (W_AHEAP _ _ _ _ m1 m2 lo (bv_unsigned sp) _ HAH1 P9 S47 MU2 WM2 WR2) as HAH2.
    pose proof (W_RT _ _ _ _ m m1 lo (bv_unsigned sp) _ P11 P1 P9 S47 MU1 WM1 WR1) as RT1.
    pose proof (W_RT _ _ _ _ m1 m2 lo (bv_unsigned sp) _ RT1 HAH1 P9 S47 MU2 WM2 WR2) as RT2.
    pose proof (H_RTC m2 RT2) as RTC2.
    pose proof (GlobRelroHeapA.rtsl_heapA AI _ _ _ _ _ HAH2) as RRS2.
     
    assert (INBp : In (GzCallAU.to_ablockS kp) (GzCallAU.gz_blocksA LB LBL FK)).
    { unfold GzCallAU.gz_blocksA. apply in_or_app. left. apply in_map. apply in_or_app. right. exact INp. }
    assert (APp : LibBlkMapA.ab3_addr kp + LibBlkMapA.ab3_size kp <= p \/ p + 248 <= LibBlkMapA.ab3_addr kp).
    { apply (Hap (gz_path_blk g) kp); [| exact Lkp].
      unfold GzStateBlkA.gz_ownedA, gz_blks. cbn [tl app]. left. reflexivity. }
     
    assert (ST2 : stk psegsAUS m2 lo (bv_unsigned sp - 80)).
    { eapply stk_transport_disjoint; [exact ST1 | exact MU2 | exact WM2 |].
      cbn [disjoint_from]. split; [lia | exact I]. }
    assert (IMGHI : AddrAUS.img_hi <= lo).
    { eapply Z.le_trans; [| exact LOA]. eapply Z.le_trans; [| exact ALO]. apply Z.leb_le. vm_compute. reflexivity. }
    assert (HHL : HIGHMEM_LO <= lo) by (unfold HIGHMEM_LO; lia).
    assert (AMS0 : 0 < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK)
      by (apply Z.ltb_lt; vm_compute; reflexivity).
     
    assert (LZp : length (GzStateP.zbytes (gz_path g)) = length (gz_path g))
      by (unfold GzStateP.zbytes; apply length_map).
    destruct HPS as (SHp & AMp).
    pose proof (GzErrorCaseDPathSAU.gecdo_cells_str_bytesA psegsAUS m pa (gz_path g) HPC) as BYp.
    pose proof (GzErrorCaseDPathSAU.gecdo_zb_nonulA (gz_path g) (GzErrorCaseDPathSAU.gecdo_path_bytesA g Hrg)) as NNp.
     
    assert (SKP : exists slackp : list byte,
               A_strlenA.strlen_okA RNG m2 (bv_unsigned sp - 80) pa (GzStateP.zbytes (gz_path g)) slackp).
    { (apply (GzErrorCaseDPathSAU.gecdo_skp_atm2A AI H_TAIL8 L RNG _ _ m m1 m2 kp (bv_unsigned sp) p pa lo
                  GZERROR_DEPTH_SA (GzStateP.zbytes (gz_path g)) HAH2 INBp Akp ltac:(rewrite LZp; lia) APp BYp NNp
                  ltac:(rewrite LZp; exact SHp) ltac:(rewrite LZp; exact AMp) BRV MU1 MU2 RTC2 RRS2 MI2 P13 ST2 HHL
                  ltac:(lia) IMGHI LD HSDEPTH S47 AMS0 ltac:(rewrite LZp; lia) FIMG FSTK ltac:(lia))). }
     
    pose proof (GzErrorCaseDPathSAU.gecdo_munch_appA _ _ m m1 m2 MU1 MU2) as MU12. cbn [app] in MU12.
    pose proof (wmono_trans psegsAUS m m1 m2 WM1 WM2) as WM12.
    assert (WFX : GzDpostSeqAU.gz_wfx_okA (GzCallAU.gz_blocksA LB LBL FK) (bv_unsigned sp - 80) (bv_unsigned sp)
                    (GzOpenSAU.gz_error_xA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g)
                    [(bv_unsigned sp - 80, bv_unsigned sp); (p + 120, p + 124)]).
    { (unfold GzDpostSeqAU.gz_wfx_okA; constructor; [cbv beta; left; cbn [fst snd]; lia |];
         constructor; [| constructor]; cbv beta; right; split;
         [ exists ks; split; [exact INBs | cbn [fst snd]; lia]
         | intros a Ha; cbn [fst snd] in Ha; unfold GzOpenSAU.gz_error_xA; left; lia ]). }
    assert (FR2 : rw_cells psegsAUS m2 (bv_unsigned sp + -80)
                    [CB 8 j8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { (eapply rw_cells_transport; [exact FR1 | exact MU2 | exact WM2 |]; cbn [disjoint_from];
         split; [right; cbn [cells_size csize]; lia | exact I]). }
    assert (STsp2 : stk psegsAUS m2 lo (bv_unsigned sp)).
    { (pose proof (stk_of_rw_cells psegsAUS m2 _ _ FR2) as SF; cbn in SF;
         replace (bv_unsigned sp) with (bv_unsigned sp + -80 + 80) by lia;
         apply (stk_merge psegsAUS m2 lo (bv_unsigned sp + -80));
         [ replace (bv_unsigned sp + -80) with (bv_unsigned sp - 80) by lia; exact ST2 | exact SF | lia ]). }
    assert (PRE2 : @GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA
                     errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS (GZERROR_DEPTH_SA - 80)
                     GzOpenS.GZERROR_TICKS L RNG m2 st d LB LBL FK (Z_to_bv 64 (AddrAUS.f_gz_error + 224))
                     (Z_to_bv 64 (bv_unsigned sp - 80)) tp fc lo B).
    { (eapply GzErrorMsgPreMallocSAU.gecdo_pre_push1A; first [ eassumption | exact gecdo_amalloc_pos ]). }
    destruct SKP as (slackp & SKP).
    rewrite <- USP in SKP.
    eapply GzErrorStrlenKitSAU.gea_strlen_callA with (s := pa) (str := GzStateP.zbytes (gz_path g)) (slack := slackp);
      [exact SKP | reflexivity |].
    intros t0b t1b t2b a1b a2b a3b a4b a5b a6b a7b t3b t4b t5b t6b m3 KP3.
    rewrite (gecdo_ret_pcA (AddrAUS.f_gz_error + 224) ltac:(vm_compute; reflexivity)).
     
    apply GzipErrorWalkMoreAU.gea_sl1A.
     
    rewrite USP in KP3.
    assert (USP2 : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 80)) = bv_unsigned sp - 80)
      by (rewrite unsigned_lit by lia; lia).
    assert (MI3 : mem_inv psegsAUS m3) by (destruct KP3 as (_ & _ & _ & X); exact X).
    assert (CHG3 : GzCallAU.gz_stk_chgA psegsAUS lo (bv_unsigned sp - 80) m2 m3).
    { (destruct PRE2 as [(Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13 & Q14 & Q15 & Q16) XQ];
         rewrite USP2 in Q13;
         apply (GzErrorMsgPre2SAU.gea_strlen_chgA m2 m3 lo (bv_unsigned sp - 80) (GZERROR_DEPTH_SA - 80) KP3 Q13);
         lia). }
    assert (PRE3 : @GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA
                     errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS (GZERROR_DEPTH_SA - 80)
                     GzOpenS.GZERROR_TICKS L RNG m3 st d LB LBL FK (Z_to_bv 64 (AddrAUS.f_gz_error + 224))
                     (Z_to_bv 64 (bv_unsigned sp - 80)) tp fc lo B).
    { (apply (HPF (GZERROR_DEPTH_SA - 80) GzOpenS.GZERROR_TICKS L RNG m2 m3 st d LB LBL FK _ _ tp fc lo B PRE2);
         [rewrite USP2; lia | exact MI3 | rewrite USP2; exact CHG3]). }
    assert (RRS3 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeI6a.rt_real_slots m3).
    { exact (GlobRelroHeapA.rtsl_heapA AI _ _ _ _ _ (proj1 (proj1 PRE3))). }
     
    destruct HCS as (HCB & HCF & HCO).
    destruct HMS as (HMB & HMSL).
    destruct HSH as (SHm & AMm & FSTRm & FSHm).
    assert (AVX : forall x, bv_unsigned a2 <= x < bv_unsigned a2 + Z.of_nat (length s) + 1 + Z.of_nat (length slack) ->
                    ~ (p + 120 <= x < p + 124)).
    { intros x Hx Hx2. apply (HAV x ltac:(lia)). unfold GzOpenSAU.gz_error_xA. left. exact Hx2. }
    assert (FWINm : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG (bv_unsigned a2)
                      (Z.of_nat (length s) + 1)).
    { destruct HRO as [start stop]. eapply GzErrMsgH3A.gem_win_shad_rngA; [exact (proj2 (proj2 (proj2 P15)))|exact start|lia|lia]. }
    assert (SEG1 : bv_unsigned a2 + Z.of_nat (length s) + 16 <= lo).
    { (destruct HRO as (_ & HR2); apply (Z.le_trans _ (AddrAUS.seg1_lo + 8)); [lia |];
         eapply Z.le_trans; [| exact IMGHI]; apply Z.leb_le; vm_compute; reflexivity). }
    assert (SKM2 : exists slackm : list byte,
               A_strlenA.strlen_okA RNG m2 (bv_unsigned sp - 80) (bv_unsigned a2) (GzStateP.zbytes s) slackm
               /\ amem_rng (bv_unsigned a2) (Z.of_nat (length (GzStateP.zbytes s)) + 1 + Z.of_nat (length slackm))
               /\ bv_unsigned a2 + Z.of_nat (length (GzStateP.zbytes s)) + 1 + Z.of_nat (length slackm) + 8 <= lo).
    { (apply (GzErrorCaseDPathSAU.gecdo_skm_atm2A RNG m m1 m2 (bv_unsigned sp) p (bv_unsigned a2) lo GZERROR_DEPTH_SA
                  s slack HCB HCF HMB HMSL SHm AMm FSTRm HAW FWINm HQ0 SEG1 AVX BRV MU1 MU2 WM1 WM2 RTC2 RRS2 MI2 P13
                  ST2 HHL IMGHI LD HSDEPTH S47 AMS0 FIMG FSTK)). }
    destruct SKM2 as (slackm & SKM2 & AMm2 & ENDm2).
    assert (SKM : A_strlenA.strlen_okA RNG m3 (bv_unsigned sp - 80) (bv_unsigned a2) (GzStateP.zbytes s) slackm).
    { (apply (GzErrorCaseDPathSAU.gecdo_skm_atm3A RNG m2 m3 (bv_unsigned sp - 80) (bv_unsigned a2) (GzStateP.zbytes s)
                  slackm SKM2 KP3 AMm2 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) AMS0 RRS3)). }
    rewrite <- USP in SKM.
    eapply GzErrorStrlenKitSAU.gea_strlen_callA with (s := bv_unsigned a2) (str := GzStateP.zbytes s) (slack := slackm);
      [exact SKM | symmetry; apply Z_to_bv_bv_unsigned |].
    intros t0c t1c t2c a1c a2c a3c a4c a5c a6c a7c t3c t4c t5c t6c m4 KP4.
    rewrite (gecdo_ret_pcA (AddrAUS.f_gz_error + 236) ltac:(vm_compute; reflexivity)).
     
    rewrite USP in KP4.
    assert (MI4 : mem_inv psegsAUS m4) by (destruct KP4 as (_ & _ & _ & X); exact X).
    assert (CHG4 : GzCallAU.gz_stk_chgA psegsAUS lo (bv_unsigned sp - 80) m3 m4).
    { (destruct PRE3 as [(Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & Q13 & Q14 & Q15 & Q16) XQ];
         rewrite USP2 in Q13;
         apply (GzErrorMsgPre2SAU.gea_strlen_chgA m3 m4 lo (bv_unsigned sp - 80) (GZERROR_DEPTH_SA - 80) KP4 Q13);
         lia). }
    assert (PRE4 : @GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA
                     errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS (GZERROR_DEPTH_SA - 80)
                     GzOpenS.GZERROR_TICKS L RNG m4 st d LB LBL FK (Z_to_bv 64 (AddrAUS.f_gz_error + 224))
                     (Z_to_bv 64 (bv_unsigned sp - 80)) tp fc lo B).
    { (apply (HPF (GZERROR_DEPTH_SA - 80) GzOpenS.GZERROR_TICKS L RNG m3 m4 st d LB LBL FK _ _ tp fc lo B PRE3);
         [rewrite USP2; lia | exact MI4 | rewrite USP2; exact CHG4]). }
    assert (ST4 : stk psegsAUS m4 lo (bv_unsigned sp - 80)).
    { (destruct KP3 as (_ & _ & DEF3 & _); destruct KP4 as (_ & _ & DEF4 & _);
         apply (GzErrorCaseDPathSAU.gecdo_stk_definedA m3 m4);
         [ | exact (GzErrorStrlenKeepSAU.gea_wmono_of_definedA m3 m4 DEF4) | exact DEF4 | exact IMGHI ];
         apply (GzErrorCaseDPathSAU.gecdo_stk_definedA m2 m3);
         [ exact ST2 | exact (GzErrorStrlenKeepSAU.gea_wmono_of_definedA m2 m3 DEF3) | exact DEF3 | exact IMGHI ]). }
    assert (PREM : @GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi AHEAPS sched_rep rauxv_okA sys_preA
                     errno_preA errno_addrA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS
                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK 1 L RNG m4 st d LB LBL FK
                     (Z_to_bv 64 (AddrAUS.f_gz_error + 248)) (Z_to_bv 64 (bv_unsigned sp - 80)) tp fc lo B).
    { (eapply GzErrorMsgPreMallocSAU.gecdo_pre_malloc3A;
         first [ eassumption | exact gecdo_amalloc_pos | lia ]). }
     
    apply (GzipErrorWalkMoreAU.gea_sl2A RNG _ (Z.of_nat (length (GzStateP.zbytes (gz_path g))))
             (Z.of_nat (length (GzStateP.zbytes s)))).
    { lia. }
    { lia. }
    { (unfold GzStateP.zbytes in *; rewrite !length_map; lia). }
    apply ExecF.evtF_done.
       
      assert (HA4 : AHEAPS L RNG (ModelA.psa_m st) (GzCallAU.gz_blocksA LB LBL FK) m4).
      { (destruct PRE4 as [(Q1 & _) _]; exact Q1). }
      pose proof (GzErrorCaseDPathSAU.gecdo_chg_munchA m2 m3 lo (bv_unsigned sp - 80) CHG3) as MU3.
      pose proof (GzErrorCaseDPathSAU.gecdo_chg_munchA m3 m4 lo (bv_unsigned sp - 80) CHG4) as MU4.
      assert (FR4 : rw_cells psegsAUS m4 (bv_unsigned sp + -80)
                      [CB 8 j8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { (eapply rw_cells_transport;
           [ eapply rw_cells_transport;
             [ exact FR2 | exact MU3 | exact (proj1 CHG3) | cbn [disjoint_from]; split; [right; cbn [cells_size csize]; lia | exact I] ]
           | exact MU4 | exact (proj1 CHG4) | cbn [disjoint_from]; split; [right; cbn [cells_size csize]; lia | exact I] ]). }
      assert (C120d : rw_cells psegsAUS m4 (p + 120) [C4 (Z_to_bv 64 err)]).
      { (eapply rw_cells_transport;
           [ eapply rw_cells_transport;
             [ exact C120b | exact MU3 | exact (proj1 CHG3) | cbn [disjoint_from]; split; [left; cbn [cells_size csize]; lia | exact I] ]
           | exact MU4 | exact (proj1 CHG4) | cbn [disjoint_from]; split; [left; cbn [cells_size csize]; lia | exact I] ]). }
      assert (C128d : rw_cells psegsAUS m4 (p + 128) [C8 (Z_to_bv 64 0)]).
      { (eapply rw_cells_transport;
           [ eapply rw_cells_transport;
             [ eapply rw_cells_transport;
               [ exact C128a | exact MU2 | exact WM2 | cbn [disjoint_from]; split; [right; cbn [cells_size csize]; lia | exact I] ]
             | exact MU3 | exact (proj1 CHG3) | cbn [disjoint_from]; split; [left; cbn [cells_size csize]; lia | exact I] ]
           | exact MU4 | exact (proj1 CHG4) | cbn [disjoint_from]; split; [left; cbn [cells_size csize]; lia | exact I] ]). }
      assert (SHK4 : forall x, p <= x < p + 248 -> m4 (Mem.wa (shadow_of x)) = m (Mem.wa (shadow_of x))).
      { intros x Hx. apply (proj2 (GzipDirectMemoryAU.block_shadow AI _ _ _ _ _ _ _ m m4 ks P1 HA4 INBs)). lia. }
      assert (BLK4 : GzHandleSAU.gz_blkA m4 p).
      { (split; [exact BAL |]; split; [exact (GzLeafStateAU.shz0_agreeA psegsAUS m m4 p 248 HP0 ltac:(lia) BSZ SHK4) | exact BRV]). }
    assert (path4 : path_at_malloc LBL m4 p g).
    { exists pa, kp. split; [exact INp|]. split; [exact Akp|]. split; [exact Skp|].
      split; [now rewrite <- Akp|].
      assert (carry : forall a cs, a + Z.of_nat (cells_size cs) <= lo -> rw_cells psegsAUS m2 a cs ->
        rw_cells psegsAUS m4 a cs).
      { intros a cs hi cells. eapply rw_cells_transport.
        - eapply rw_cells_transport; [exact cells|exact MU3|exact (proj1 CHG3)|].
          cbn [disjoint_from]. tauto.
        - exact MU4.
        - exact (proj1 CHG4).
        - cbn [disjoint_from]. tauto. }
      split; [apply carry; [cbn; lia|exact C32b]|].
      split.
      - apply carry; [cbn; lia|]. eapply rw_cells_transport; [exact HPC|exact MU12|exact WM12|].
        cbn [disjoint_from cells_size csize]. lia.
      - split; [|exact AMp].
        pose proof (proj2 (GzipDirectMemoryAU.block_shadow AI _ _ _ _ _ _ _ m m4 kp P1 HA4 INBp)) as sh.
        apply (GzLeafStateAU.shz_agreeA psegsAUS m m4 pa _ ltac:(lia) SHp);
          intros; apply sh; lia. }
    unfold at_message_malloc. exists ks, j8, m2, m3, m4, t0c, t1c, t2c, a1c, a2c, a3c, a4c, a5c, a6c, a7c, t3c, t4c, t5c, t6c.
    split; [reflexivity|].
    repeat first [assumption | split; [assumption|]].
  Qed.

  Theorem reach_malloc :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (L : alayout) (RNG : footprint) (m : mem) (st : PStateA) (d : DSA)
           (LB LBL : list ablk3) (FK : list ablock) (p : Z) (g : gzst) (err : Z) (s : list Z) (lo B : Z),
      gz_msg g = GzNoMsg -> err <> Z_MEM_ERROR ->
      bv_unsigned a0 = p -> 0 < p -> bv_signed a1 = err -> gz_s32 err ->
      GzipErrorCasesAU.gzerr_msg_okA sched_fp errno_addrA sys_fpA aclientS str_out RNG m LB LBL FK sp tp d p g a2 (Some s) ->
      GzPathS.gz_path_ok g ->
      GzOpenSAU.repA gz_defrep gz_infrep m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g ->
      GzStateBlkA.gz_in_heapA (LibBlkMapA.bmapA (DState.d_blocks d) LBL) g LBL ->
      GzCallAU.gz_locale_pinA psegsAUS LOCPS m tp ->
      @GzOpenSAU.cpreA rc AHEAPS sched_rep rauxv_okA sys_preA errno_preA errno_addrA RATPA rt_cellsS glob_shzS
        atraces_okS aresv_okS GZERROR_DEPTH_SA GzOpenS.GZERROR_TICKS L RNG m st d LB LBL FK ra sp tp fc lo B ->
      ExecF.evtF psegsAUS RNG
        (at_message_malloc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a2 F fc L RNG m st d LB LBL FK p g err s lo B)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gz_error) fc None m (seg_rom psegsAUS)).
  Proof.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc L RNG m st d LB LBL FK p g err s lo B Em NEM Ha0 Hp Ha1 Herr Hmsg HPO Hrep Hheap
           Hloc Hpre.
    pose proof Hpre as Hpre0. unfold GzOpenSAU.cpreA in Hpre0.
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hs & Hc0 & LL1 & LL2 & LL3 & LL4 & Hrg & Hrest & Hbf & Hmd & Hap & BLK).
    assert (Ema : ma = 0).
    { destruct Hrest as (_ & _ & _ & Hmsg0 & _). change (GzLeafStateAU.msg_okA m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) g ma) in Hmsg0. unfold GzLeafStateAU.msg_okA in Hmsg0. rewrite Em in Hmsg0. exact Hmsg0. }
    subst ma.
    pose proof Hs as (ks & Hks & Hka & Hkz).
    assert (INS : In ks LBL).
    { destruct Hheap as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k0 & Hk0 & Hin0).
      rewrite Hks in Hk0. injection Hk0 as <-. exact Hin0. }
    destruct (GzErrNullAU.gze_entryAU AHEAPS sched_rep rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA RATPA
                rt_cellsS glob_shzS atraces_okS aresv_okS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AMALLOC_STACK
                GZERROR_DEPTH_SA L1 L3 L4 L6 HMDEPTH gecdo_amalloc_pos
                L RNG m st d LB LBL FK ra sp tp fc lo B p ks Hpre0 INS Hka Hkz)
      as (MI & ST & LO80 & LOA & LD & FSTK & FIMG & SB & FPA & SEP & (HP0 & HPB) & HB).
    pose proof (@ATOP_hi rc) as AHI. pose proof (@ATOP_lo rc) as ALO.
    assert (ER : - 2 ^ 31 <= err < 2 ^ 31) by (unfold gz_s32 in Herr; lia).
    assert (Ea0 : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
    assert (Ea1 : a1 = Z_to_bv 64 err) by (rewrite <- Ha1; symmetry; apply gecdo_wz_signedA).
    destruct (GzErrorCellsSAU.ge_cells_split psegsAUS m p g pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
                Hc0 LL1 LL2) as (K0 & K1 & K2 & K3 & K4 & K5 & K6).

    eapply (GzErrorWalkSAU.gea_entry_nomsgA RNG _ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7
              s8 s9 s10 s11 t3 t4 t5 t6 F fc m lo p Ea0 Hp ltac:(lia) K5 MI ST LO80 LOA FSTK FIMG SB BLK FPA SEP).
    intros m1 j8 MU1 WM1 MI1 ST1 FR1 C128a SZ1. rewrite Ea0, Ea1.
    eapply from_frame; eassumption.
  Qed.
End GzipMessageEntryAU.
