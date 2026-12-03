(** * DU/Zi/ZiBackInitU (      , Part D unit C, arm 24): the proof of ZiBackStmtDU.inflateBackInit_stmtU for the
    concrete representation ZiBackRepU.brep_infU, from the hook contract HookU.zalloc_hookU (r4: the grant's body cells;
    a Section hypothesis, HookUProof.zalloc_hookU_ok discharges it).
    inflateBackInit_ (graded UBSan, 71 instructions): the version / size checks, windowBits in 8..15, strm / window not
    NULL, the alignment trap, msg = NULL, the hooks already set (dsl.c's), ONE zalloc(opaque, 1, 7176) through the hook;
    NULL -> -4; else strm->state, the alignment trap, dmax / window / wbits / wsize / whave + wnext / sane, a0 = 0.
    Model side: [zliftD .. (fun hk => inflateBackInit_m hk zstrm0 wb false)] ends in the same hook ghost as
    [zalloc hk 1 7176] (one tick, one event), so the hook's contract carries over (ZiBackEndU.implM_zliftD_then).
    Table form: addresses are AddrU names; inner pcs as the step engine computes them. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState InfBack.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Startup_kit.   (*               speed: rw_cells_app, qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import HookU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require HookUProof. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZiStmtDU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiBackStmtDU ZiBackRepU ZiBackEndU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(** [sllw a5, 1, wb] for windowBits 8..15 is the model's [shl32 1 wb] *)
Lemma wsize_val : forall wb, 8 <= wb <= 15 -> bv_swrap 32 (Z.shiftl 1 (wb mod 32)) = shl32 1 wb.
Proof.
  intros wb H.
  assert (C : wb = 8 \/ wb = 9 \/ wb = 10 \/ wb = 11 \/ wb = 12 \/ wb = 13 \/ wb = 14 \/ wb = 15) by lia.
  destruct C as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; reflexivity.
Qed.

Section Init.
  Context {rc : runConstT}.
  Hypothesis ZALLOC : zalloc_hookU G0.

  Theorem inflateBackInit_proof : ZiBackStmtDU.inflateBackInit_stmtU ZiBackRepU.brep_infU.
  Proof.
    unfold ZiBackStmtDU.inflateBackInit_stmtU. intros until errv.
    intros HP LBL0 ALLOCINJ ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS ZS P8 PP PHI SPV PAB WP WB.
    unfold ZiStmtDU.ZSTRM_SIZE' in *. unfold ZiStmtDU.ZI_STACK_U, ZiStmtDU.ZI_TICKS in *.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold RERRNO in ERR.
    destruct ALLOCINJ as (AR & NC & EL & (rest & RL & EXT)). unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT.
    unfold ZiStmtDU.fresh_zstream_cells', ZiStmtDU.U_FA_ZALLOC_HOOK'', ZiStmtDU.U_FA_ZFREE_HOOK'' in ZS.
    (* the first 64 bytes as msg's and state's cells *)
    apply (rw_cells_split_CB psegs m pv [] 64 _ _ [48; 8; 8]%nat) in ZS; [| reflexivity]. cbn [mk_CB_cells app firstn skipn repeat] in ZS.
    apply HookUProof.implM_prefix'.
    unfold ZiBackStmtDU.U_INFLATEBACKINIT_, ZiStmtDU.U_ZLIB_VERSION_STR'.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp); (pv, pv + 112)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep.
    zstep. zstep.
    zstep. br_f B1. clear B1.
    zstep. zstep. br_f B2. clear B2.
    zstep.   (* lbu a3,0(a3): '1' *)
    zstep. zstep. br_f B3. clear B3.
    zstep. zstep. zstep. zstep. rewrite (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp.USpTac.swrap32_id (wb + -16)) by lia.
    destruct (bv_ltu (Z_to_bv 64 (wb + -16)) (Z_to_bv 64 (-8))) eqn:B4.
    { exfalso. zify_cond B4. change 18446744073709551615 with (Z.ones 64) in B4. rewrite Z.land_ones in B4 by lia.
      rewrite <- (Z.mod_unique (wb + -16) (2^64) (-1) (wb + -16 + 2^64)) in B4 by lia. lia. }
    zify_cond B4. clear B4.   (* windowBits in 8..15 *)
    zstep. br_f B5. clear B5.   (* strm *)
    zstep. br_f B6. clear B6.   (* window *)
    zstep. zstep. rewrite (land7_mod8 pv) by lia. br_f B7. clear B7.
    zstep.   (* ld a3,64(a5): zalloc *)
    zstep.   (* sd zero,48(a5): msg *)
    zstep. br_t B8. clear B8.   (* zalloc set *)
    zstep. zstep. zstep. zstep. br_t B9. clear B9.   (* zfree set *)
    zstep. zstep. zstep. zstep. zstep.
    zstep.   (* jalr a3 *)
    apply evt_done.
    name_mem m0'.
    (* the hook's PRE at the call *)
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (rewrite unsigned_lit by lia; lia).
    assert (HPRE : hook_pre d st LB LBL m0' errv (Z_to_bv 64 (addr! (AddrU.f_inflateBackInit_ + 0xa4))) (Z_to_bv 64 (bv_unsigned sp + -32)) tp fc lo ab).
    { unfold hook_pre. rewrite USP.
      split.
      { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
        constructor; [left; cbn [fst snd]; lia| constructor; [left; cbn [fst snd]; lia| constructor]]. }
      split; [exact LBL0|].
      split; [unfold allocinj_cells, PAEF_BLOCK, PAEF_EXT; split; [exact AR|]; split; [exact NC|]; split; [exact EL|]; exists rest; split; [exact RL| exact EXT]|].
      split; [unfold RERRNO; exact ERR|].
      split.
      { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. unfold RAUXV_CELL.
        constructor; [cbn [fst snd]; lia| constructor; [cbn [fst snd]; lia| constructor]]. }
      split; [exact MI|]. split; [exact ST|]. split; [exact ATL|].
      split; [unfold HOOK_STACK_U; lia|].
      split; [lia|]. split; [exact AB|]. split; [lia|]. split; [exact TP|].
      split; [rewrite unsigned_lit by lia; reflexivity|].
      split; [exact FRM|]. split; [exact SCH|]. split; [exact AN0|]. split; [exact AN1|]. split; [exact CFG| exact IDS]. }
    destruct (allocinj_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d)) eqn:BIT.
    - (* DENIED: zalloc answers NULL; -4 *)
      eapply (ZiBackEndU.implM_zliftD_then req_fa G0 (fun hk => zalloc hk 1 7176) (fun hk => InfBack.inflateBackInit_m hk zstrm0 wb false)
                None (None, zs_set_msg MSG_NULL zstrm0, Z_MEM_ERROR)).
      { cbn [zalloc hooksD zg_tick zg_sched32 zg_cfg zg_log]. rewrite BIT. reflexivity. }
      { unfold InfBack.inflateBackInit_m. rewrite (proj2 (Z.ltb_ge wb 8)) by lia. rewrite (proj2 (Z.ltb_ge 15 wb)) by lia.
        cbn [orb]. unfold sbind. cbn [zalloc hooksD zg_tick zg_sched32 zg_cfg zg_log]. rewrite BIT. reflexivity. }
      { unfold zalloc_hookU in ZALLOC. eapply ZALLOC with (items := 1) (size := 7176) (lo := lo) (ab := ab) (errv := errv); [exact HPRE| lia| lia| unfold HOOK_HDR; lia]. }
      cbv beta. intros d' s' ms' PO.
      destruct PO as (t0m & t1m & t2m & a1m & a2m & a3m & a4m & a5m & a6m & a7m & t3m & t4m & t5m & t6m & FRm & fcm & m2 & errv2 & nb & NL
                      & EMS & FRM2 & ED & ONB & LR2 & HEAP2 & SOE & BLK2 & AEF2 & MI2 & ST2 & ERR2 & AUX2 & RP2).
      destruct ONB as [-> ->]. subst ms'.
      rewrite USP in ST2, RP2.
      replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_inflateBackInit_ + 0xa4)))) with (Z_to_bv 64 (addr! (AddrU.f_inflateBackInit_ + 0xa4))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      assert (NHX : forall a, bv_unsigned sp + -32 <= a -> ~ hook_X a).
      { intros a Ha HX. unfold hook_X, PAEF_BLOCK in HX. lia. }
      assert (ZS2 := rpres_rw_cells _ _ _ _ _ _ _ RP2 ZS ltac:(left; lia) ltac:(intros a Ha; apply NHX; cbn in Ha; lia)).
      assert (FR2 := rpres_rw_cells _ _ _ _ _ _ _ RP2 FR0 ltac:(left; lia) ltac:(intros a Ha; apply NHX; cbn in Ha; lia)).
      clear ZS FR0.
      destruct AEF2 as (AR2 & NC2 & EL2 & (rest2 & RL2 & EXT2)). unfold PAEF_BLOCK, PAEF_EXT in AR2, NC2, EL2, EXT2.
      unfold RERRNO in ERR2.
      clear AR NC EL EXT ERR.
      cbn [app] in *.
      (* beqz a0 (NULL) ; li a0,-4 ; restore ; ret *)
      zstep. br_t B10. clear B10.
      zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR2 ST2 (bv_unsigned sp). zstep.
      apply evt_done. cbv beta.
      do 18 eexists. exists [], [].
      split; [reflexivity|].
      split; [exact FRM2|].
      split; [rewrite ED; reflexivity|].
      split.
      { rewrite ED. cbn [d_alloc_n sd_alloc_n]. rewrite m32_mod. unfold DslBytes.two32. rewrite Z.mod_small by lia. lia. }
      split; [intros b []|]. split; [constructor|]. split; [exact LR2|]. split; [exact HEAP2|]. split; [exact SOE|].
      split; [unfold allocinj_cells, PAEF_BLOCK, PAEF_EXT; split; [exact AR2|]; split; [exact NC2|]; split; [exact EL2|]; exists rest2; split; [exact RL2| exact EXT2]|].
      split; [exact MI2|]. split; [exact ST2|]. split; [unfold RERRNO; exact ERR2|]. split; [exact AUX2|].
      split.
      { eapply rpres_trans.
        - eapply (rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU| exact WM| | exact ATL| unfold ATOP in *; lia].
          constructor; [right; cbn [fst snd]; lia|]. constructor; [left; cbn [fst snd]; intros a Ha; left; exact Ha| constructor].
        - eapply rpres_weaken; [exact RP2| lia| intros b Hb; exact Hb| intros a Ha; right; exact Ha]. }
      split; [unfold Z_MEM_ERROR; lia|].
      split; [unfold Z_MEM_ERROR, Z_OK; lia|]. split; [reflexivity|]. split; [reflexivity|].
      unfold ZiStmtDU.fresh_zstream_cells', ZiStmtDU.U_FA_ZALLOC_HOOK'', ZiStmtDU.U_FA_ZFREE_HOOK''.
      eapply rw_cells_recast; [exact ZS2| | reflexivity| reflexivity].
      cbn. repeat split; reflexivity.
    - (* GRANTED: the state block; strm->state; the seven fields; 0 *)
      eapply (ZiBackEndU.implM_zliftD_then req_fa G0 (fun hk => zalloc hk 1 7176) (fun hk => InfBack.inflateBackInit_m hk zstrm0 wb false)
                (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) _ _).
      { cbn [zalloc hooksD zg_tick zg_sched32 zg_cfg zg_log]. rewrite BIT. reflexivity. }
      { unfold InfBack.inflateBackInit_m. rewrite (proj2 (Z.ltb_ge wb 8)) by lia. rewrite (proj2 (Z.ltb_ge 15 wb)) by lia.
        cbn [orb]. unfold sbind. cbn [zalloc hooksD zg_tick zg_sched32 zg_cfg zg_log]. rewrite BIT. reflexivity. }
      { unfold zalloc_hookU in ZALLOC. eapply ZALLOC with (items := 1) (size := 7176) (lo := lo) (ab := ab) (errv := errv); [exact HPRE| lia| lia| unfold HOOK_HDR; lia]. }
      cbv beta. intros d' s' ms' PO.
      destruct PO as (t0m & t1m & t2m & a1m & a2m & a3m & a4m & a5m & a6m & a7m & t3m & t4m & t5m & t6m & FRm & fcm & m2 & errv2 & nb & NL
                      & EMS & FRM2 & ED & ONB & LR2 & HEAP2 & SOE & BLK2 & AEF2 & MI2 & ST2 & ERR2 & AUX2 & RP2).
      destruct ONB as (EB & p & ->). subst ms'.
      pose proof LR2 as LR2'.
      destruct NL as [|blk [|blk' NL']]; cbn in LR2; try contradiction; [| destruct LR2 as (_ & _ & [])].
      destruct LR2 as (EI & EN & _).
      destruct (BLK2 blk (or_introl eq_refl)) as [HDR (body & BODY)]. clear BLK2.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blk HEAP2 ltac:(apply in_or_app; right; left; reflexivity)) as (BR1 & BR2 & BR3 & BR4 & BR5).
      destruct blk as [[q A] n]. cbn [blk_addr blk_size blk_id fst snd] in *. subst q n.
      unfold HOOK_HDR, req_fa in *.
      rewrite USP in ST2, RP2.
      replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_inflateBackInit_ + 0xa4)))) with (Z_to_bv 64 (addr! (AddrU.f_inflateBackInit_ + 0xa4))) by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      assert (NHX : forall a, bv_unsigned sp + -32 <= a -> ~ hook_X a).
      { intros a Ha HX. unfold hook_X, PAEF_BLOCK in HX. lia. }
      assert (ZS2 := rpres_rw_cells _ _ _ _ _ _ _ RP2 ZS ltac:(left; lia) ltac:(intros a Ha; apply NHX; cbn in Ha; lia)).
      assert (FR2 := rpres_rw_cells _ _ _ _ _ _ _ RP2 FR0 ltac:(left; lia) ltac:(intros a Ha; apply NHX; cbn in Ha; lia)).
      clear ZS FR0.
      destruct AEF2 as (AR2 & NC2 & EL2 & (rest2 & RL2 & EXT2)). unfold PAEF_BLOCK, PAEF_EXT in AR2, NC2, EL2, EXT2.
      unfold RERRNO in ERR2.
      clear AR NC EL EXT ERR.
      (* the body as the fields' cells; the two big sizes as Z.to_nat literals, where the store engine's size cbn
         stops (summing 7176 in unary cost 36 s a store) *)
      (* zlib 1.4 (                 ): the 1.4 layout: dmax @32, wbits @68, wsize @72, whave @76, wnext @80, 4 bytes
         of padding @84, window @88, sane @7160 (ZiBackRepU.bstate_cells) *)
      apply (rw_cells_split_CB psegs m2 (A + 32) [] _ _ _ [32; 4; 32; 4; 4; 4; 4; 4; 8; Z.to_nat 4000; Z.to_nat 3064; 4; 12]%nat) in BODY; [| reflexivity].
      cbn [mk_CB_cells app] in BODY.
      (*                          speed (proof only): BODY as BODYa (9 field cells) / BODYw (the window cells) / BODYs (sane, pad),
         so no store's cell search sums the window sizes in unary (the sane store cost 83.6 s user); joined back before BODY' *)
      match type of BODY with rw_cells ?sg ?mm ?a [?c0; ?c1; ?c2; ?c3; ?c4; ?c5; ?c6; ?c7; ?c8; ?c9; ?c10; ?c11; ?c12] =>
        change (rw_cells sg mm a ([c0; c1; c2; c3; c4; c5; c6; c7; c8] ++ ([c9; c10] ++ [c11; c12]))) in BODY end.
      apply Startup_kit.rw_cells_app in BODY. destruct BODY as [BODYa BODY].
      apply Startup_kit.rw_cells_app in BODY. destruct BODY as [BODYw BODYs].
      match type of BODYw with rw_cells _ _ (_ + Z.of_nat (cells_size ?cs)) _ =>
        let E := fresh "E9" in assert (E : Z.of_nat (cells_size cs) = 96) by (vm_compute; reflexivity); rewrite E in BODYw, BODYs; clear E end.
      match type of BODYs with rw_cells _ _ (_ + Z.of_nat (cells_size ?cs)) _ =>
        let E := fresh "EW" in assert (E : Z.of_nat (cells_size cs) = 7064) by (vm_compute; reflexivity); rewrite E in BODYs; clear E end.
      (* the engine matches a store address to a cell list by the SAME base + one literal (A + k): A + 128, A + 7192 *)
      replace (A + 32 + 96 + 7064) with (A + 7192) in BODYs by lia. replace (A + 32 + 96) with (A + 128) in BODYw by lia.
      pose proof (munch_refl [(pv, pv + 112); (A + 32, A + 32 + 7176)] m2) as MU3.
      pose proof (wmono_refl psegs m2) as WM3.
      zstep. br_f B10. clear B10.
      zstep. zstep. zstep. zstep.
      rewrite (land7_mod8 (A + 32)) by lia. br_f B11. clear B11.
      (* zlib 1.4 (                 , re-walked on the 1.4 code +0xb8 .. +0xe4): whave and wnext are two 4-byte
         stores (1.3.1: one 8-byte store), wnext first *)
      zstep. zstep. zstep. zstep.   (* lui a2 ; li a3,1 ; sw zero,80(a1) ; sd s0,88(a1) *)
      zstep. zstep. zstep.   (* lui ; sllw ; add *)
      zstep. zstep. zstep. zstep.   (* sw a2,32(a1) ; sw s1,68(a1) ; sw a5,72(a1) ; sw zero,76(a1) *)
      (* sane lies past the big cells: the cell lookup reduces Nat.sub, the bound's cbn does not *)
      change (Z.to_nat 4000) with (4000 - 0)%nat in BODYw. change (Z.to_nat 3064) with (3064 - 0)%nat in BODYw.
      zstep.
      rewrite (wsize_val wb WB) in BODYa.
      (* ld ra ; ld s0 ; ld s1 ; ld s2 ; addi sp,32 ; ret *)
      zstep. zstep. zstep. zstep. zstep. release_frame FR2 ST2 (bv_unsigned sp). zstep.
      apply evt_done. cbv beta.
      set (ist := iset_sane (iset_whave (iset_wnext (iset_window (iset_window_blk (iset_wsize (iset_wbits (iset_dmax
                    (is_of_oracle (iv_lay ivar_16) (G0 (d_alloc_n d)) (Z.to_N (d_alloc_n d))) 32768) wb) (shl32 1 wb)) None)
                    (arr_make 0 0)) 0) 0) 1).
      assert (ISELF : is_self_blk ist = Z.to_N (d_alloc_n d)) by reflexivity.
      assert (IWB : is_window_blk ist = None) by reflexivity.
      (*                    bstate_cells has the 1.4 pad cell jp (13 cells) *)
      (*               speed: BODY joined back from BODYa / BODYw / BODYs (the same 13 cells as before the split) *)
      match type of BODYa with rw_cells ?sg ?mm _ ?csa => match type of BODYw with rw_cells _ _ _ ?csw =>
        match type of BODYs with rw_cells _ _ _ ?css =>
          assert (BODY : rw_cells sg mm (A + 32) (csa ++ csw ++ css));
          [ assert (Ea : Z.of_nat (cells_size csa) = 96) by (vm_compute; reflexivity);
            assert (Ew : Z.of_nat (cells_size csw) = 7064) by (vm_compute; reflexivity);
            apply Startup_kit.rw_cells_app; split; [exact BODYa|]; apply Startup_kit.rw_cells_app; split;
            [ replace (A + 32 + Z.of_nat (cells_size csa)) with (A + 128) by lia; exact BODYw
            | replace (A + 32 + Z.of_nat (cells_size csa) + Z.of_nat (cells_size csw)) with (A + 7192) by lia; exact BODYs ]
          | cbn [app] in BODY; clear BODYa BODYw BODYs ] end end end.
      (* the final memory's name is the store engine's (m0 at 1.3.1; 1.4 has one more store): taken from BODY *)
      match type of BODY with rw_cells _ ?mm _ _ =>
        assert (BODY' : exists j0 j1 jp j3 j3' j4, rw_cells psegs mm (A + 32) (ZiBackRepU.bstate_cells j0 j1 jp j3 j3' j4 w ist)) end.
      { match type of BODY with
          rw_cells _ _ _ [CB _ ?x0; _; CB _ ?x1; _; _; _; _; CB _ ?xp; _; CB _ ?x3; CB _ ?x3'; _; CB _ ?x4] =>
          exists x0, x1, xp, x3, x3', x4 end.
        pose proof BODY as [[BWF _] _].
        eapply rw_cells_recast; [exact BODY| | reflexivity| reflexivity].
        cbn in BWF |- *. tauto. }
      do 18 eexists. eexists. eexists.
      split; [reflexivity|].
      split; [exact FRM2|].
      split; [rewrite ED; reflexivity|].
      split.
      { rewrite ED. cbn [d_alloc_n sd_alloc_n]. rewrite m32_mod. unfold DslBytes.two32. rewrite Z.mod_small by lia. lia. }
      split.
      { intros b0 [<-|[]]. rewrite ED. cbn [d_alloc_n sd_alloc_n fst]. rewrite m32_mod. unfold DslBytes.two32. rewrite Z.mod_small by lia.
        rewrite Z2N.id by lia. lia. }
      split; [repeat constructor; intros []|].
      split; [exact LR2'|].
      split.
      { eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HEAP2| exact MU3| exact WM3|].
        constructor; [left; cbn [fst snd]; lia|]. constructor; [| constructor].
        right; right. exists (p, A, 32 + 1 * 7176). cbn [fst snd blk_addr blk_size].
        split; [apply in_or_app; right; left; reflexivity| lia]. }
      split; [exact SOE|].
      split; [unfold allocinj_cells, PAEF_BLOCK, PAEF_EXT; split; [exact AR2|]; split; [exact NC2|]; split; [exact EL2|]; exists rest2; split; [exact RL2| exact EXT2]|].
      split; [exact MI2|]. split; [exact ST2|]. split; [unfold RERRNO; exact ERR2|].
      split.
      { eapply rauxv_ok_frame; [exact AUX2| exact MU3| exact WM3|]. unfold RAUXV_CELL.
        constructor; [cbn [fst snd]; lia| constructor; [cbn [fst snd]; unfold ATOP in *; lia| constructor]]. }
      split.
      { eapply rpres_trans.
        - eapply (rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU| exact WM| | exact ATL| unfold ATOP in *; lia].
          constructor; [right; cbn [fst snd]; lia|]. constructor; [left; cbn [fst snd]; intros a Ha; left; exact Ha| constructor].
        - eapply rpres_trans.
          + eapply rpres_weaken; [exact RP2| lia| intros b Hb; exact Hb| intros a Ha; right; exact Ha].
          + eapply HookUProof.rpres_of_munch; [exact MU3| exact WM3|].
            intros a Ha HC HX. unfold ZiBackStmtDU.zbiX, ZiStmtDU.ziiX, ZiStmtDU.ZSTRM_SIZE' in HX. cbn [outside].
            split; [lia|]. split; [| exact I].
            destruct HC as [HSP|[[HIM HRS]|(b & Hb & Hr)]]; [lia| unfold ATOP in *; lia|].
            pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HEAP2) as ND.
            assert (Hb' : In b (LB ++ [(p, A, 32 + 1 * 7176)] ++ LBL)) by (apply in_app_or in Hb; destruct Hb; apply in_or_app; [left| right; right]; assumption).
            assert (NE : blk_id (p, A, 32 + 1 * 7176) <> blk_id b).
            { intros E0. rewrite !map_app in ND. cbn [map app] in ND. apply List.NoDup_remove_2 in ND. apply ND.
              rewrite E0, <- map_app. apply in_map. exact Hb. }
            pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HEAP2 ltac:(apply in_or_app; right; left; reflexivity) Hb' NE) as DJ.
            cbn in DJ. lia. }
      split; [unfold Z_OK; lia|].
      split; [reflexivity|]. split; [cbn; apply Permutation_refl|].
      split.
      { assert (EW : is_wsize ist = shl32 1 wb) by reflexivity. rewrite EW. unfold ZiBackStmtDU.WIN_U, SC_WIN. clear -WB.
        assert (C : wb = 8 \/ wb = 9 \/ wb = 10 \/ wb = 11 \/ wb = 12 \/ wb = 13 \/ wb = 14 \/ wb = 15) by lia.
        destruct C as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; split; vm_compute; first [reflexivity| intros H; discriminate H]. }
      split; [reflexivity|]. split; [reflexivity|].   (* wnext 0 / sane 1 (the window's        entry facts) *)
      exists (A + 32), (repeat (Z_to_bv 8 0) 56), (repeat (Z_to_bv 8 0) 24).
      assert (GR : ZRepU.grant_at (bmap ([(Z.to_N (d_alloc_n d), (p, 32 + 1 * 7176))] ++ d_blocks d) ([(p, A, 32 + 1 * 7176)] ++ LBL)) (is_self_blk ist) (A + 32) ZiBackStmtDU.ISTATE_SIZE).
      { exists (p, A, 32 + 1 * 7176). rewrite ISELF. cbn [bmap app]. rewrite N.eqb_refl.
        split; [reflexivity|]. cbn [blk_addr blk_size fst snd]. unfold HookU.HOOK_HDR, ZiBackStmtDU.ISTATE_SIZE, SIZEOF_inflate_state. lia. }
      split; [exact GR|].
      split.
      { unfold ZiBackStmtDU.zstrm_back_cells, ZiStmtDU.U_FA_ZALLOC_HOOK'', ZiStmtDU.U_FA_ZFREE_HOOK''.
        eapply rw_cells_recast; [exact ZS2| | reflexivity| reflexivity]. cbn. repeat split; reflexivity. }
      split; [exact GR|]. split; [exact IWB|].
      destruct BODY' as (j0 & j1 & jp & j3 & j3' & j4 & BC). exists j0, j1, jp, j3, j3', j4.
      split; [exact BC| split; [reflexivity| split; reflexivity]].   (* the three lengths (      ) *)
  Qed.
End Init.

(** ** The contract, from malloc's and the     schedule's (as HookUProof.zalloc_hookU_ok) *)
Section Discharge.
  Context {rc : runConstT}.
  Hypothesis MALLOC : rmalloc_stmt.
  Theorem inflateBackInit_ok : ZiBackStmtDU.inflateBackInit_stmtU ZiBackRepU.brep_infU.
  Proof. apply inflateBackInit_proof. apply HookUProof.zalloc_hookU_ok. exact MALLOC. Qed.
End Discharge.
