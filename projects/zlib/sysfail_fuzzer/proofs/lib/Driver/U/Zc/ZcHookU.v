(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Release Require Direct.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Binders Ports Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Allocator Require Direct.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Import -(notations) ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import HookU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import HookRawU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require HookRawUProof.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AllocationScheduleWalk.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
 
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Local Ltac sz4096 :=
  repeat match goal with |- context [Z.of_nat (cells_size ?cs)] =>
    let E := fresh "SZX" in assert (E : Z.of_nat (cells_size cs) = 4096) by reflexivity; rewrite E; clear E end.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Definition zc_X (a : Z) : Prop := PAEF_BLOCK + 8 <= a < PAEF_BLOCK + 12.

Section ZcHookU.
  Context {rc : runConstT}.

  Definition zc_zalloc_denied : Prop :=
    forall (dd : DS) (st : PState) (LB : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab items size : Z) (errv : word),
      hook_preR dd st LB m errv ra sp tp fc lo ab ->
      0 <= items < 2^32 -> 0 <= size < 2^32 -> items * size < 2^32 ->
      aef_bit (d_sched32 dd) (sched_ext (d_cfg dd)) (d_alloc_n dd) = true ->
      evt psegsUS
        (fun ms' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32)
                           (m' : mem) (errv' : word),
           ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7'
                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                    FR' (ret_pc ra) fc' None m' (seg_rom psegsUS)
           /\ frm0 fc' /\ RHEAP st LB m' /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' (dd_tick dd)
           /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp) /\ rw_cells psegsUS m' RERRNO [C4 errv'] /\ rauxv_ok m' ab
           /\ rpres LB (bv_unsigned sp) zc_X m m')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 items) (Z_to_bv 64 size) a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 AddrUS.f_zcalloc) fc None m (seg_rom psegsUS)).

  Definition zc_zalloc_granted : Prop :=
    forall (dd : DS) (st : PState) (LB : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab items size : Z) (errv : word),
      hook_preR dd st LB m errv ra sp tp fc lo ab ->
      0 <= items < 2^32 -> 0 <= size < 2^32 -> items * size < 2^32 ->
      aef_bit (d_sched32 dd) (sched_ext (d_cfg dd)) (d_alloc_n dd) = false ->
      implM psegsUS (raw_malloc (req_zc items size)) st
        (fun r st' ms' => match r with
           | None => True
           | Some q =>
               evt psegsUS
                 (fun ms'' => exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word)
                                     (fc' : bv 32) (m' : mem) (errv' : word) (A : Z),
                    ms'' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 A) a1' a2' a3' a4' a5' a6' a7'
                                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                             FR' (ret_pc ra) fc' None m' (seg_rom psegsUS)
                    /\ frm0 fc' /\ RHEAP st' ((q, A, req_zc items size) :: LB) m' /\ ps_so st' = ps_so st
                    /\ (exists body, rw_cells psegsUS m' A [CB (Z.to_nat (items * size)) body])
                    /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' (dd_tick dd)
                    /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp) /\ rw_cells psegsUS m' RERRNO [C4 errv']
                    /\ rauxv_ok m' ab /\ rpres LB (bv_unsigned sp) zc_X m m')
                 ms'
           end)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 items) (Z_to_bv 64 size) a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 AddrUS.f_zcalloc) fc None m (seg_rom psegsUS)).

  Definition zc_zfree_raw : Prop :=
    forall (st : PState) (LB : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab : Z) (errv : word) (p : bptr) (A n : Z),
      RHEAP st LB m -> In (p, A, n) LB ->
      rw_cells psegsUS m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegsUS m ->
      stk psegsUS m lo (bv_unsigned sp) -> ATOP <= lo -> lo + HOOK_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab ->
      ab <= 2^47 -> tp = Z_to_bv 64 RATP ->
      implM psegsUS (raw_free p) st
        (fun _ st' ms' => exists (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
           ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7'
                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                    FR (ret_pc ra) fc None m' (seg_rom psegsUS)
           /\ RHEAP st' (lb_remove p LB) m' /\ ps_so st' = ps_so st
           /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (bv_unsigned sp) /\ rw_cells psegsUS m' RERRNO [C4 errv] /\ rauxv_ok m' ab
           /\ rpres (lb_remove p LB) (bv_unsigned sp) (fun _ => False) m m')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 (Z_to_bv 64 A) a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 AddrUS.f_zcfree) fc None m (seg_rom psegsUS)).
End ZcHookU.

Section P.
  Context {rc : runConstT}.

   
  Hypothesis MALLOC' : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (s : PState) (LB : list block) (n lo B : Z) (errv : word),
    RHEAP s LB m -> rauxv_ok m B -> bv_unsigned sp <= B ->
    stk psegsUS m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - RMALLOC_STACK ->
    rw_cells psegsUS m (errno_addr tp) [C4 errv] -> mem_inv psegsUS m -> tp = Z_to_bv 64 RATP ->
    a0 = Z_to_bv 64 n -> 0 <= n < 2^32 ->
    implM psegsUS (raw_malloc n) s (rmalloc_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc s LB n lo B m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrUS.f_malloc) fc None m (seg_rom psegsUS)).
  Hypothesis FREE' : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (s : PState) (LB : list block) (p : bptr) (A n lo B : Z) (errv : word),
    RHEAP s LB m -> In (p, A, n) LB -> rauxv_ok m B -> bv_unsigned sp <= B ->
    stk psegsUS m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - RFREE_STACK ->
    rw_cells psegsUS m (errno_addr tp) [C4 errv] -> mem_inv psegsUS m -> tp = Z_to_bv 64 RATP -> a0 = Z_to_bv 64 A ->
    implM psegsUS (raw_free p) s (rfree_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc s LB p lo B errv m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrUS.f_free) fc None m (seg_rom psegsUS)).

   
  Theorem zc_zfree_raw_proof : zc_zfree_raw.
  Proof.
    unfold zc_zfree_raw. intros until n. intros HP IN ERR AUX MI ST ATL LOSP SPAB AB TP.
    assert (RG : rblock_range A n) by (apply (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (p, A, n) HP IN)).
    destruct RG as (RA1 & RA2 & RA3 & RA4 & RA5).
    apply HookRawUProof.implM_prefix'.
    unfold HOOK_STACK_U in LOSP.
    pose proof (@ATOP_lo rc) as AL.
    zstep. zstep.
    apply evt_done.
    eapply implM_mono.
    { eapply (FREE' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ st LB p A n lo ab errv).
      + exact HP.
      + exact IN.
      + exact AUX.
      + lia.
      + exact ST.
      + exact ATL.
      + unfold RFREE_STACK. lia.
      + rewrite TP. unfold errno_addr, RATP. rewrite unsigned_lit by lia. exact ERR.
      + exact MI.
      + exact TP.
      + reflexivity. }
    cbv beta. intros [] s' ms' PO.
    destruct PO as (t0m & t1m & t2m & a0m & a1m & a2m & a3m & a4m & a5m & a6m & a7m & t3m & t4m & t5m & t6m & m2
                    & EMS & MI2 & ST2 & ERR2 & AUX2 & HPR & FAE & SOE & HEAP2).
    subst ms'.
    do 16 eexists.
    split; [reflexivity|]. split; [exact HEAP2|]. split; [exact SOE|].
    split; [exact MI2|]. split; [exact ST2|].
    split.
    { rewrite TP in ERR2. unfold errno_addr in ERR2. rewrite unsigned_lit in ERR2 by (unfold RATP; lia).
      unfold RATP in ERR2. exact ERR2. }
    split; [exact AUX2|].
    intros a Ha HC _. apply HPR; [exact Ha| exact HC].
  Qed.

   
  Lemma zc_req : forall items size, 0 <= items < 2^32 -> 0 <= size < 2^32 -> items * size < 2^32 ->
    Z.land (size * items) 4294967295 = req_zc items size /\ req_zc items size = items * size.
  Proof.
    intros items size HI HS HN. unfold req_zc, ZIface.mul32, ZIface.wrap32.
    rewrite Z.mul_comm. split; [reflexivity|].
    change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. nia.
  Qed.

   
  Lemma errno_not_client : forall LB SP a, RERRNO <= a < RERRNO + 4 -> SP > RERRNO + 4 ->
    (forall b, In b LB -> blk_addr b + blk_size b <= AddrUS.img_lo \/ AddrUS.img_hi <= blk_addr b) ->
    rclient_addr LB SP a -> False.
  Proof.
    intros LB SP a HA HSP HB HC. destruct HC as [H|[[H1 H2]|(b & Hb & H1 & H2)]].
    - lia.
    - apply H2. unfold ralloc_static. right; left. exact HA.
    - destruct (HB b Hb) as [X|X]; unfold RERRNO in HA; cbn in HA; lia.
  Qed.

   
  Theorem zc_zalloc_denied_proof : zc_zalloc_denied.
  Proof.
    unfold zc_zalloc_denied. intros until errv. intros PRE HI HS HN BIT.
    destruct PRE as (HP & AEF & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM & SCH & AN0 & AN1 & CFG).
    unfold HOOK_STACK_U in LOSP.
    destruct AEF as (AR & NC & EL & (rest & RL & EXT)).
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
    pose proof (@ATOP_lo rc) as AL.
     
    zstep. zstep. zstep. zstep.
    eapply evt_cut.
    { eapply AllocationScheduleWalk.aef_malloc_spec with
                (bits := d_sched32 dd) (n := d_alloc_n dd) (ext := sched_ext (d_cfg dd)) (rest := rest) (lo := lo) (errv := errv);
        [exact AR | exact NC | exact EL | exact EXT | exact SCH | lia | apply HookRawUProof.sched_ext_ok; exact CFG
        | exact ST | unfold AllocationScheduleWalk.AEF_MALLOC_DEPTH; lia | lia | exact TP
        | rewrite TP; unfold errno_addr, RATP; rewrite unsigned_lit by lia; exact ERR | exact MI]. }
    cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & mD
                          & MUD & WMD & MID & STD & NCD & POST).
    rewrite BIT in POST. destruct POST as [E1 ERRD]. subst ms1.
    unfold PAEF_BLOCK in NCD.
    assert (MUD' : munch [(bv_unsigned sp - 16, bv_unsigned sp); (PAEF_BLOCK + 8, PAEF_BLOCK + 12); (RERRNO, RERRNO + 4)] m mD)
      by (rewrite TP in MUD; exact MUD).
    clear MUD. rename MUD' into MUD. unfold PAEF_BLOCK, RERRNO in MUD.
    assert (ERRD' : rw_cells psegsUS mD RERRNO [C4 (Z_to_bv 64 12)]) by (rewrite TP in ERRD; exact ERRD).
    clear ERRD.
    apply evt_done.
    do 18 eexists.
    split; [reflexivity|]. split; [exact FRM|].
    split.
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MUD| exact WMD|].
      unfold rclient_write_ok, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. cbn [app fst snd].
      constructor; [cbn [fst snd]; left; lia|]. constructor; [cbn [fst snd]; right; left; lia|].

      constructor; [cbn [fst snd]; right; left; lia| constructor]. }
    split.
    { unfold aef_cells, dd_tick. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n].
      split; [eapply rw_cells_transport; [exact AR| exact MUD| exact WMD| cbn; unfold PAEF_BLOCK; lia]|].
      split; [exact NCD|].
      split; [eapply rw_cells_transport; [exact EL| exact MUD| exact WMD| cbn; unfold PAEF_BLOCK; lia]|].
      exists rest. split; [exact RL|]. eapply rw_cells_transport; [exact EXT| exact MUD| exact WMD| sz4096; cbn; unfold PAEF_EXT; lia]. }
    split; [exact MID|]. split; [exact STD|]. split; [exact ERRD'|].
    split.
    { eapply rauxv_ok_frame; [exact AUX| exact MUD| exact WMD|]. unfold RAUXV_CELL. cbn [app fst snd].
      constructor; [cbn [fst snd]; lia|]. constructor; [cbn [fst snd]; lia|]. constructor; [cbn [fst snd]; lia| constructor]. }
    eapply HookRawUProof.rpres_of_munch; [exact MUD| exact WMD|].
    intros a Ha HC HX. unfold zc_X, PAEF_BLOCK in HX.
    cbn [outside app]. split; [|split; [|split; [|exact I]]].
    - destruct HC as [HSP|[[HIM HRS]|(b & Hb & Hr)]].
      + lia.
      + lia.
      + pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & R2 & R3 & R4 & R5). lia.
    - lia.
    - intros HE.

      eapply (errno_not_client LB (bv_unsigned sp) a); [unfold RERRNO; cbn in HE |- *; lia| unfold RERRNO; cbn; lia| | exact HC].
      intros b Hb. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & R2 & R3 & R4 & R5). lia.
  Qed.

   
  Theorem zc_zalloc_granted_proof : zc_zalloc_granted.
  Proof.
    unfold zc_zalloc_granted. intros until errv. intros PRE HI HS HN BIT.
    destruct PRE as (HP & AEF & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM & SCH & AN0 & AN1 & CFG).
    apply HookRawUProof.implM_prefix'.
    unfold HOOK_STACK_U in LOSP.
    destruct AEF as (AR & NC & EL & (rest & RL & EXT)).
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
    pose proof (@ATOP_lo rc) as AL.
    destruct (zc_req items size HI HS HN) as [RQ1 RQ2].
     
    zstep. zstep. zstep. zstep.
    eapply evt_cut.
    { eapply AllocationScheduleWalk.aef_malloc_spec with
                (bits := d_sched32 dd) (n := d_alloc_n dd) (ext := sched_ext (d_cfg dd)) (rest := rest) (lo := lo) (errv := errv);
        [exact AR | exact NC | exact EL | exact EXT | exact SCH | lia | apply HookRawUProof.sched_ext_ok; exact CFG
        | exact ST | unfold AllocationScheduleWalk.AEF_MALLOC_DEPTH; lia | lia | exact TP
        | rewrite TP; unfold errno_addr, RATP; rewrite unsigned_lit by lia; exact ERR | exact MI]. }
    cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & mD
                          & MUD & WMD & MID & STD & NCD & POST).
    rewrite BIT in POST. destruct POST as [E1 ERRD]. subst ms1.
    unfold PAEF_BLOCK in NCD.
    assert (MUD' : munch [(bv_unsigned sp - 16, bv_unsigned sp); (PAEF_BLOCK + 8, PAEF_BLOCK + 12); (RERRNO, RERRNO + 4)] m mD)
      by (rewrite TP in MUD; exact MUD).
    clear MUD. rename MUD' into MUD. unfold PAEF_BLOCK, RERRNO in MUD.

    apply evt_done.
    set (RQ := req_zc items size) in *.
    assert (HQ : 0 <= RQ < 2^32) by (rewrite RQ2; nia).
    assert (HPD : RHEAP st LB mD).
    { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MUD| exact WMD|].
      unfold rclient_write_ok, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. cbn [app fst snd].
      constructor; [cbn [fst snd]; left; lia|]. constructor; [cbn [fst snd]; right; left; lia|].
      constructor; [cbn [fst snd]; right; left; lia| constructor]. }
    assert (AUXD : rauxv_ok mD ab).
    { eapply rauxv_ok_frame; [exact AUX| exact MUD| exact WMD|]. unfold RAUXV_CELL. cbn [app fst snd].
      constructor; [cbn [fst snd]; lia|]. constructor; [cbn [fst snd]; lia|]. constructor; [cbn [fst snd]; lia| constructor]. }
    assert (AR2 : rw_cells psegsUS mD (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)])
      by (eapply rw_cells_transport; [exact AR| exact MUD| exact WMD| cbn; lia]).
    match type of EL with rw_cells _ _ ?A ?cs =>
      assert (EL2 : rw_cells psegsUS mD A cs) by (eapply rw_cells_transport; [exact EL| exact MUD| exact WMD| cbn; lia]) end.
    match type of EXT with rw_cells _ _ ?A ?cs =>
      assert (EXT2 : rw_cells psegsUS mD A cs) by (eapply rw_cells_transport; [exact EXT| exact MUD| exact WMD| sz4096; cbn; lia]) end.
    eapply implM_mono.
    { eapply (MALLOC' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ st LB RQ lo ab errv).
      + exact HPD.
      + exact AUXD.
      + lia.
      + exact STD.
      + exact ATL.
      + unfold RMALLOC_STACK. lia.
      + exact ERRD.
      + exact MID.
      + exact TP.
      + rewrite RQ1. reflexivity.
      + exact HQ. }
    cbv beta. intros r s' ms' PO. destruct r as [q|]; [| exact I].
    destruct PO as (t0m & t1m & t2m & a0m & a1m & a2m & a3m & a4m & a5m & a6m & a7m & t3m & t4m & t5m & t6m & m2 & errv2
                    & EMS & MI2 & ST3 & ERR3 & AUX2 & HPR & FAE & SOE & RR).
    destruct RR as (A & junk2 & EA0 & BR & HEAP2 & BLK & _).
    subst ms' a0m.
    apply evt_done.
    assert (ERR3' : rw_cells psegsUS m2 (addr! RERRNO) [C4 errv2]).
    { rewrite TP in ERR3. unfold errno_addr in ERR3. rewrite unsigned_lit in ERR3 by (unfold RATP; lia).
      unfold RATP in ERR3. exact ERR3. }
    clear ERR3.
    assert (AR3 : rw_cells psegsUS m2 (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)])
      by (eapply rheap_pres_rw_cells; [exact HPR| exact AR2| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia]).
    match type of NCD with rw_cells _ _ ?X ?cs => assert (NC3 : rw_cells psegsUS m2 X cs)
      by (eapply rheap_pres_rw_cells; [exact HPR| exact NCD| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia]) end.
    match type of EL2 with rw_cells _ _ ?X ?cs => assert (EL3 : rw_cells psegsUS m2 X cs)
      by (eapply rheap_pres_rw_cells; [exact HPR| exact EL2| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia]) end.
    match type of EXT2 with rw_cells _ _ ?X ?cs => assert (EXT3 : rw_cells psegsUS m2 X cs)
      by (eapply rheap_pres_rw_cells; [exact HPR| exact EXT2| right; left; sz4096; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; lia]) end.
    do 17 eexists. exists errv2, A.
    split; [reflexivity|]. split; [exact FRM|].
    split; [exact HEAP2|]. split; [exact SOE|].
    split; [exists junk2; rewrite <- RQ2; exact BLK|].
    split.
    { unfold aef_cells, dd_tick. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n].
      split; [exact AR3|]. split; [exact NC3|]. split; [exact EL3|]. exists rest. split; [exact RL| exact EXT3]. }
    split; [exact MI2|]. split; [exact ST3|]. split; [unfold RERRNO; exact ERR3'|].
    split; [exact AUX2|].
    eapply rpres_trans.
    { eapply HookRawUProof.rpres_of_munch; [exact MUD| exact WMD|].
      intros a Ha HC HX. unfold zc_X, PAEF_BLOCK in HX.
      cbn [outside app]. split; [|split; [|split; [|exact I]]].
      - destruct HC as [HSP|[[HIM HRS]|(b & Hb & Hr)]].
        + lia.
        + lia.
        + pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & R2 & R3 & R4 & R5). lia.
      - lia.
      - intros HE.

        eapply (errno_not_client LB (bv_unsigned sp) a); [unfold RERRNO; cbn in HE |- *; lia| unfold RERRNO; cbn; lia| | exact HC].
        intros b Hb. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & R2 & R3 & R4 & R5). lia. }
    intros a Ha HC HX. apply HPR; [exact Ha| exact HC].
  Qed.
End P.

 
Section Discharge.
  Context {rc : runConstT}.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis FREE : rfree_stmt.

   
  Theorem denied_machine : zc_zalloc_denied.
  Proof. exact zc_zalloc_denied_proof. Qed.

  Definition denied_valid (t : Direct.site) : Prop.
  Proof. let ty := Direct.signature_at zc_zalloc_denied t in Binders.read_pre ty. Defined.
  Definition denied_start (t : Direct.site) : machine_state.
  Proof. let ty := Direct.signature_at zc_zalloc_denied t in Direct.read_start ty. Defined.
  Definition denied_post (t : Direct.site) (r : machine_state) : Prop.
  Proof. let ty := Direct.signature_at zc_zalloc_denied t in Direct.read_denied ty r. Defined.

  Definition denied_layout : Allocator.Spec.layout.
  Proof.
    refine (Allocator.Spec.bind
      (Direct.refusal psegsUS rclient_addr zc_X denied_start denied_valid denied_post ltac:(Direct.frame rpres))
      psegsUS PAEF_BLOCK _ _).
    - Direct.supply denied_valid (@hook_preR).
    - Direct.recover.
  Defined.

  Theorem denied_contract : Allocator.Spec.contract denied_layout.
  Proof.
    apply Ports.lift. intros t V. pose proof denied_machine as Run.
    hnf in Run. Premises.apply_premises Run V.
  Qed.

  Theorem zc_zalloc_denied_ok : zc_zalloc_denied.
  Proof. intros until errv. Direct.invoke denied_contract dd st LB lo ab items size errv. Qed.

  Theorem granted_machine : zc_zalloc_granted.
  Proof. apply zc_zalloc_granted_proof. intros. unfold rmalloc_stmt in MALLOC. eapply MALLOC; eassumption. Qed.

  Definition granted_valid (t : Direct.site) : Prop.
  Proof. let ty := Direct.signature_at zc_zalloc_granted t in Binders.read_pre ty. Defined.
  Definition granted_start (t : Direct.site) : machine_state.
  Proof. let ty := Direct.signature_at zc_zalloc_granted t in Direct.read_start ty. Defined.
  Definition granted_post (t : Direct.site) (r : bptr * PState * machine_state) : Prop.
  Proof. let ty := Direct.signature_at zc_zalloc_granted t in Direct.read_granted ty r. Defined.

  Definition granted_layout : Allocator.Spec.layout.
  Proof.
    refine (Allocator.Spec.bind
      (Direct.allocation psegsUS rclient_addr zc_X granted_start granted_valid granted_post ltac:(Direct.frame rpres))
      psegsUS PAEF_BLOCK _ _).
    - Direct.supply granted_valid (@hook_preR).
    - Direct.recover.
  Defined.

  Theorem granted_contract : Allocator.Spec.contract granted_layout.
  Proof.
    apply Ports.lift. intros t V. pose proof granted_machine as Run.
    hnf in Run. Premises.apply_premises Run V.
  Qed.

  Theorem zc_zalloc_granted_ok : zc_zalloc_granted.
  Proof. intros until errv. Direct.invoke granted_contract dd st LB lo ab items size errv. Qed.

  Theorem release_machine : zc_zfree_raw.
  Proof. apply zc_zfree_raw_proof. intros. unfold rfree_stmt in FREE. eapply FREE; eassumption. Qed.

  Definition release_valid (t : Release.Direct.site) : Prop.
  Proof. let ty := Release.Direct.signature_at zc_zfree_raw t in Binders.read_pre ty. Defined.
  Definition release_start (t : Release.Direct.site) : machine_state.
  Proof. let ty := Release.Direct.signature_at zc_zfree_raw t in Release.Direct.read_start ty. Defined.
  Definition release_post (t : Release.Direct.site) (r : Release.Direct.result) : Prop.
  Proof. let ty := Release.Direct.signature_at zc_zfree_raw t in Release.Direct.read_post ty r. Defined.

  Definition release_layout : Release.Spec.layout :=
    Release.Direct.image psegsUS rclient_addr release_start release_valid release_post ltac:(Release.Direct.frame).

  Theorem release_contract : Release.Spec.contract release_layout.
  Proof.
    apply Release.Spec.lift.
    - intros t [Heap [Member _]]. apply Release.Direct.remove_one.
      + exact (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ Heap).
      + exact Member.
    - intros t V. pose proof release_machine as Run.
      hnf in Run. Premises.apply_premises Run V.
  Qed.

  Theorem zc_zfree_raw_ok : zc_zfree_raw.
  Proof. intros until n. Release.Direct.invoke release_contract st LB lo ab errv p A n. Qed.
End Discharge.
