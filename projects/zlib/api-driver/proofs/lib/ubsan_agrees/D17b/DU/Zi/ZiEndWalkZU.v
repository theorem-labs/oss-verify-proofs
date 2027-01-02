(*                      (G11,                 ): A_close (11-15 U-frame kit, unbuilt on r2) -> D17b/DU/Sp/A_closeL (      , the same pure list lemmas under the same names): the Require and 7 qualified uses. *)
(** * DU/Zi/ZiEndWalkZU: inflateEnd's layer 1 at zlib's own hooks (unit-d, for inflateEnd_hkU HK_ZC;          ).
    ZiEndWalkU.end_walkU / ZiEndWalkUProof (pc-inflate) at the zc hook kind: the z_stream's zalloc / zfree are zlib's
    zcalloc / zcfree, whose blocks have no header (ZRepU.HK_ZC), and the model's request function is any [req] (inflateEnd
    only frees). [end_walkZ_proof] from zcfree's raw step (ZcHookU.zc_zfree_raw, the shape of HookRawU.zfree_hook_raw at
    f_zcfree), [end_walkZ_ok] from free's contract. The walk is pc-inflate's, line for line; only the hook's constants
    and the header offset differ. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import HookU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require Import HookRawU ZiCopyU ZiCopyWalkU ZiEndWalkU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require Import ZiCopyWalkULem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require HookUProof HookRawUProof.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zc Require ZcHookU.   (* zc_zfree_raw: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require A_closeL.   (* lrem_lb_remove *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section ZiEndWalkZU.
  Context {rc : runConstT}.

  (** end_walkU's text at the zc hook kind: zcalloc / zcfree in the z_stream, the blocks' addresses with no header,
      the model at any request function *)
  Definition end_walkZ (req : Z -> Z -> Z) : Prop :=
    forall (d : DS) (st : PState) (LB LBL : list block) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab : Z) (errv : word)
           (s : inflate_state) (z : zstrm) (pv S W : Z) (opq mode : Z),
      RHEAP st (LB ++ LBL) m -> lbl_rel (d_blocks d) LBL -> List.NoDup (map fst (d_blocks d)) ->
      rw_cells psegs m RERRNO [C4 errv] -> rauxv_ok m ab -> mem_inv psegs m ->
      stk psegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo + IE_STACK_U <= bv_unsigned sp -> bv_unsigned sp <= ab -> ab <= 2^47 ->
      bv_unsigned sp mod 16 = 0 -> tp = Z_to_bv 64 RATP -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
      rw_cells psegs m (pv + 56) (zs4_cells S AddrU.f_zcalloc AddrU.f_zcfree opq) ->
      0 < pv -> pv + ZS_SIZE <= 2^47 -> pv mod 8 = 0 -> rclient_range LB (bv_unsigned sp) pv ZS_SIZE -> pv + ZS_SIZE <= ab ->
      rw_cells psegs m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)] -> rw_cells psegs m (S + 88) [C8 (Z_to_bv 64 W)] ->
      0 < S -> S + IST_SIZE <= 2^47 -> S mod 8 = 0 ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) S IST_SIZE ->
      is_mode s = mode -> Inflate.inflateStateCheck s = false ->
      (exists bS, bmap (d_blocks d) LBL (is_self_blk s) = Some bS /\ S = blk_addr bS) ->
      match is_window_blk s with
      | Some bw => exists bW, bmap (d_blocks d) LBL bw = Some bW /\ W = blk_addr bW /\ bw <> is_self_blk s
      | None => W = 0
      end ->
      implM psegs (zliftD raw_malloc raw_free req G0 (fun hk => Inflate.inflateEnd_m hk s (mkZCall [] 0 z)) d) st
        (fun r st' ms' => let '(zr, d') := r in
           exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem),
             ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 Z_OK) a1' a2' a3' a4' a5' a6' a7'
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      FR' (ret_pc ra) fc' None m' (seg_rom psegs)
             /\ frm0 fc' /\ zr = zret0 z Z_OK
             /\ d' = sd_alloc_n (sd_blocks d (brems (ie_frees s) (d_blocks d))) (d_alloc_n d)
             /\ RHEAP st' (LB ++ lrems (ie_frees s) (d_blocks d) LBL) m' /\ ps_so st' = ps_so st
             /\ mem_inv psegs m' /\ stk psegs m' lo (bv_unsigned sp) /\ rw_cells psegs m' RERRNO [C4 errv] /\ rauxv_ok m' ab
             /\ rw_cells psegs m' (pv + 56) (zs4_cells 0 AddrU.f_zcalloc AddrU.f_zcfree opq)
             /\ rpres (LB ++ lrems (ie_frees s) (d_blocks d) LBL) (bv_unsigned sp)
                  (fun a => pv + AddrU.o_z_stream__state <= a < pv + AddrU.o_z_stream__state + 8) m m')
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (Z_to_bv 64 AddrU.f_inflateEnd) fc None m (seg_rom psegs)).
End ZiEndWalkZU.

Section P.
  Context {rc : runConstT}.
  Hypothesis ZFR : ZcHookU.zc_zfree_raw.

  Lemma zs4_cells_split : forall m pv state za zf opq,
    rw_cells psegs m (pv + 56) (zs4_cells state za zf opq) <->
    rw_cells psegs m (pv + 56) [C8 (Z_to_bv 64 state)] /\ rw_cells psegs m (pv + 64) [C8 (Z_to_bv 64 za)]
    /\ rw_cells psegs m (pv + 72) [C8 (Z_to_bv 64 zf)] /\ rw_cells psegs m (pv + 80) [C8 (Z_to_bv 64 opq)].
  Proof.
    intros. unfold zs4_cells. rewrite !rw_cells_cons2. cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ].
    replace (pv + 56 + 8) with (pv + 64) by lia. replace (pv + 64 + 8) with (pv + 72) by lia.
    replace (pv + 72 + 8) with (pv + 80) by lia. reflexivity.
  Qed.
  Lemma strm_mode_split : forall m S strm mode,
    rw_cells psegs m S [C8 (Z_to_bv 64 strm); C4 (Z_to_bv 64 mode)] <->
    rw_cells psegs m S [C8 (Z_to_bv 64 strm)] /\ rw_cells psegs m (S + 8) [C4 (Z_to_bv 64 mode)].
  Proof. intros. rewrite rw_cells_cons2. cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ]. reflexivity. Qed.

  (** inflateStateCheck's mode test in inflateEnd: addw mode, -16180 (lw sign-extends; 0 <= mode < 2^31), then 31 <u it *)
  Lemma swrap_mode_e : forall mode, 0 <= mode < 2^31 -> bv_swrap 32 (mode + 18446744073709535436) = mode - 16180.
  Proof.
    intros mode H. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
    change (2 ^ Z.of_N 32) with (2^32). change (2 ^ 32 `div` 2) with (2^31).
    ZBridge.mlia.
  Qed.
  Lemma mode_ltu_e : forall mode, 0 <= mode < 2^31 ->
    bv_ltu (Z_to_bv 64 31) (Z_to_bv 64 (mode - 16180)) = ((mode <? 16180) || (16211 <? mode)).
  Proof.
    intros mode H. unfold bv_ltu. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
    change (2 ^ Z.of_N 64) with (2^64).
    destruct (Z.ltb_spec mode 16180), (Z.ltb_spec 16211 mode); cbn [orb]; apply Z.ltb_lt || apply Z.ltb_ge; ZBridge.mlia.
  Qed.

  Lemma rclient_range_app_l : forall LB L SP A n, rclient_range LB SP A n -> rclient_range (LB ++ L) SP A n.
  Proof.
    intros LB L SP A n [H|[H|(b & Hb & H1 & H2)]]; [left; exact H| right; left; exact H|].
    right; right. exists b. split; [apply in_or_app; left; exact Hb| split; assumption].
  Qed.

  Lemma rclient_range_sub : forall LB SP A n A' n', rclient_range LB SP A n -> A <= A' -> A' + n' <= A + n -> 0 <= n' ->
    rclient_range LB SP A' n'.
  Proof.
    intros LB SP A n A' n' [H|[H|(b & Hb & H1 & H2)]] L1 L2 L3.
    - left. lia.
    - right; left. unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
    - right; right. exists b. split; [exact Hb| lia].
  Qed.

  (** the second lookup of the replay: removing another id keeps it *)
  Lemma blk_lookup_remove_other : forall b b' (bl : list (N * (bptr * Z))), b <> b' ->
    blk_lookup b (blk_remove b' bl) = blk_lookup b bl.
  Proof.
    intros b b' bl NE. induction bl as [|[i pq] bl IH]; cbn; [reflexivity|].
    destruct (N.eqb_spec i b') as [->|NE'].
    - destruct (N.eqb_spec b' b) as [E|_]; [exfalso; apply NE; symmetry; exact E| reflexivity].
    - cbn. destruct (i =? b)%N; [reflexivity| exact IH].
  Qed.

  Theorem end_walkZ_proof : forall req, end_walkZ req.
  Proof.
    intros req. unfold end_walkZ. intros until mode.
    intros HP LBL0 NDB ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RAE FRM ZS PV0 PVH PV8 PVR PVA IS IW S0 SH47 S8 SR MD ISC BS BW.
    unfold RERRNO in ERR. pose proof (@ATOP_lo rc) as AL.
    unfold IE_STACK_U in LOSP. unfold ZS_SIZE, IST_SIZE in *.
    pose proof ISC as MR. unfold Inflate.inflateStateCheck in MR. rewrite MD in MR. unfold HEAD, SYNC in MR.
    apply orb_false_iff in MR. rewrite !Z.ltb_ge in MR.
    pose proof ZS as ZS1. apply zs4_cells_split in ZS1. destruct ZS1 as (ZST & ZZA & ZZF & ZOP).
    pose proof IS as IS1. apply strm_mode_split in IS1. destruct IS1 as (ISTRM & IMODE). rename IW into IWIN.
    assert (ZSh : hide (rw_cells psegs m (pv + 56) (zs4_cells S AddrU.f_zcalloc AddrU.f_zcfree opq))) by exact ZS.
    clear ZS IS.
    unfold zliftD. apply implM_getD'. unfold Inflate.inflateEnd_m. rewrite ISC.
    apply implM_prefix'.
    (* mv a2,a0 ; li a0,-2 ; beqz a2 ; andi a1,a2,7 ; bnez a1 (trap) *)
    zstep. zstep. zstep. bf B0. zstep. zstep. first [br_f_by B1 ltac:(apply B1; apply land7_mod8; lia); try clear B1 | idtac].
    (* ld a1 = zalloc ; beqz ; ld a3 = zfree ; beqz *)
    zstep. zstep. bf B2. zstep. zstep. bf B3.
    (* ld a1 = state ; beqz ; andi ; bnez (trap) *)
    zstep. zstep. bf B4. zstep. zstep. first [br_f_by B5 ltac:(apply B5; apply land7_mod8; lia); try clear B5 | idtac].
    (* ld a4 = S->strm ; beq a4,a2 (taken) *)
    zstep. zstep. bt B6.
    (* lw a4 = mode ; lui a5 ; addi a5,204 ; addw ; li a5,31 ; bltu a5,a4 (not taken) *)
    zstep. rewrite (Stdio_pure.sx32_small mode) by lia.
    zstep. zstep. zstep. zstep. zstep.
    rewrite (swrap_mode_e mode) by lia. rewrite (mode_ltu_e mode) by lia. bf B7.
    (* the frame: addi sp,-16 ; sd ra,8 ; sd s0,0 *)
    pose proof (rclient_below_or_above _ _ _ _ _ _ HP (rclient_range_app_l _ LBL _ _ _ PVR)) as PVB.
    pose proof (rclient_below_or_above _ _ _ _ _ _ HP SR) as SB.
    pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)] m) as MU.
    pose proof (wmono_refl psegs m) as WM.
    zstep. carve_frame 16%nat ST. zstep. zstep.
    (* the two saves below sp touch no client address *)
    match goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (R01 : rpres (LB ++ LBL) (bv_unsigned sp) (fun a => pv + 56 <= a < pv + 64) m mm)
        by (eapply (USpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo);
            [exact HP| exact MU| exact WM| constructor; [right; cbn [fst snd]; split; lia| constructor]| exact ATL| lia])
    end.
    (* ld a1 = S->window ; beqz a1 *)
    zstep. zstep.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as NDH. rewrite map_app in NDH.
    apply HookUProof.nodup_app_split in NDH. destruct NDH as [NDL DJL].
    destruct BS as (bS & BMS & ESa).
    destruct (HookUProof.bmap_facts _ _ _ _ LBL0 BMS) as [LKS INS].
    destruct bS as [[pS AS] nS]. cbn [blk_id blk_size blk_addr fst snd] in LKS, ESa.
    assert (RGS : rblock_range AS nS)
      by (apply (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (pS, AS, nS) HP); apply in_or_app; right; exact INS).
    destruct RGS as (RS1 & RS2 & RS3 & RS4 & _).
    (* the zc hook's header is 0: S is the block's address *)
    destruct (is_window_blk s) as [bw|] eqn:EW.
    - (* the state has a window: two hook calls *)
      destruct BW as (bW & BMW & EWa & NEW).
      destruct (HookUProof.bmap_facts _ _ _ _ LBL0 BMW) as [LKW INW].
      destruct bW as [[pW AW] nW]. cbn [blk_id blk_size blk_addr fst snd] in LKW, EWa.
      assert (RGW : rblock_range AW nW)
        by (apply (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (pW, AW, nW) HP); apply in_or_app; right; exact INW).
      destruct RGW as (RW1 & RW2 & RW3 & RW4 & _).
      subst W.
      bf B8.
      (* ld a0 = opaque ; mv s0,a2 ; jalr a3 (zfree hook) *)
      zstep. zstep. zstep.
      (* the model: the replay's first ZF (the window's block) is ONE raw_free *)
      apply evt_done.
      cbn [ZIface.sbind ZIface.sret Prog.mbind zfree hooksD zg_log zg_tick zg_sched32 zg_cfg rev app fst snd].
      apply implMD_bind_cps. cbn [replayD]. apply implM_getD'. rewrite LKW. cbn beta iota.
      apply implMD_bind_cps.
      assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -16)) = bv_unsigned sp - 16) by (rewrite unsigned_lit by lia; lia).
      eapply implMD_liftP.
      { eapply ZFR with (st := st) (LB := LB ++ LBL) (p := pW) (A := AW) (n := nW) (lo := lo) (ab := ab) (errv := errv).
        - eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM| constructor; [left; cbn [fst]; lia| constructor]].
        - apply in_or_app. right. exact INW.
        - unfold RERRNO. exact ERR.
        - eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM| unfold RAUXV_CELL; constructor; [cbn [fst snd]; lia| constructor]].
        - exact MI.
        - rewrite USP. match type of ST with stk _ _ _ ?h => replace (bv_unsigned sp - 16) with h by lia; exact ST end.
        - exact ATL.
        - rewrite USP. unfold HOOK_STACK_U. lia.
        - rewrite USP. lia.
        - exact AB.
        - exact TP. }
      cbv beta. intros [] pst2 ms2
        (t0a & t1a & t2a & a0a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a & m2
         & E2 & HP2 & SO2 & MI2 & ST2 & ERR2 & AUX2 & RP2).
      subst ms2. rewrite USP in RP2, ST2.
      replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_inflateEnd + 0x78)))) with (Z_to_bv 64 (addr! (AddrU.f_inflateEnd + 0x78)))
        by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      assert (NIW : ~ In pW (map blk_id LB)).
      { intros H0. apply (DJL pW H0). apply in_map_iff. exists (pW, AW, nW). split; [reflexivity| exact INW]. }
      rewrite HookUProof.lb_remove_app, (HookUProof.lb_remove_notin' pW LB NIW) in HP2, RP2.
      (* the z_stream's cells and the frame across the hook *)
      assert (PVR2 : forall off k, 0 <= off -> off + k <= 112 -> 0 <= k ->
                       rclient_range (LB ++ lb_remove pW LBL) (bv_unsigned sp - 16) (pv + off) k).
      { intros off k O1 O2 O3. apply rclient_range_app_l.
        eapply rclient_range_sub; [eapply rclient_range_mono; [| exact PVR]; lia| lia| lia| lia]. }
      assert (ZST2 : rw_cells psegs m2 (pv + 56) [C8 (Z_to_bv 64 S)])
        by (eapply rpres_rw_cells; [exact RP2| exact ZST| simpl_sizes; apply PVR2; lia| intros a Ha []]).
      assert (ZZF2 : rw_cells psegs m2 (pv + 72) [C8 (Z_to_bv 64 AddrU.f_zcfree)])
        by (eapply rpres_rw_cells; [exact RP2| exact ZZF| simpl_sizes; apply PVR2; lia| intros a Ha []]).
      assert (ZOP2 : rw_cells psegs m2 (pv + 80) [C8 (Z_to_bv 64 opq)])
        by (eapply rpres_rw_cells; [exact RP2| exact ZOP| simpl_sizes; apply PVR2; lia| intros a Ha []]).
      match type of FR0 with rw_cells _ _ ?A ?cs =>
        assert (FR2 : rw_cells psegs m2 A cs) by (eapply rpres_rw_cells; [exact RP2| exact FR0| left; lia| intros a Ha []])
      end.
      clear ZST ZZF ZOP FR0 ZZA ISTRM IMODE IWIN.
      (* the model: the window's id leaves the table; the replay's second ZF (the state's block) *)
      apply evt_done. apply implM_modify_seq. apply implM_getD'. cbv beta.
      rewrite d_blocks_sd, (blk_lookup_remove_other (is_self_blk s) bw) by (intros E; apply NEW; symmetry; exact E).
      rewrite LKS. cbn beta iota. apply implMD_bind_cps. apply implM_prefix'.
      (* mv a2,s0 ; ld a1 = state ; ld a3 = zfree ; ld a0 = opaque ; mv s0,a2 ; jalr a3 (zfree hook) *)
      zstep. zstep. zstep. zstep. zstep. zstep.
      (* the state's block is still in the library's list after the window's left it *)
      assert (LRW : lrem bw (d_blocks d) LBL = lb_remove pW LBL)
        by (exact (A_closeL.lrem_lb_remove bw (d_blocks d) LBL (pW, AW, nW) LBL0 BMW NDL)).
      assert (BMS2 : bmap (blk_remove bw (d_blocks d)) (lrem bw (d_blocks d) LBL) (is_self_blk s) = Some (pS, AS, nS))
        by (rewrite bmap_rem; [exact BMS| exact NDB| intros E; apply NEW; symmetry; exact E| exact LBL0]).
      assert (INS2 : In (pS, AS, nS) (lb_remove pW LBL)) by (rewrite <- LRW; eapply bmap_In; exact BMS2).
      subst S.
      apply evt_done.
      eapply implMD_liftP.
      { eapply ZFR with (st := pst2) (LB := LB ++ lb_remove pW LBL) (p := pS) (A := AS) (n := nS) (lo := lo) (ab := ab) (errv := errv).
        - exact HP2.
        - apply in_or_app. right. exact INS2.
        - exact ERR2.
        - exact AUX2.
        - exact MI2.
        - rewrite USP. exact ST2.
        - exact ATL.
        - rewrite USP. unfold HOOK_STACK_U. lia.
        - rewrite USP. lia.
        - exact AB.
        - exact TP. }
      cbv beta. intros [] pst3 ms3
        (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & m3
         & E3 & HP3 & SO3 & MI3 & ST3 & ERR3 & AUX3 & RP3).
      subst ms3. rewrite USP in RP3, ST3.
      replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_inflateEnd + 0x90)))) with (Z_to_bv 64 (addr! (AddrU.f_inflateEnd + 0x90)))
        by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      assert (NIS : ~ In pS (map blk_id LB)).
      { intros H0. apply (DJL pS H0). apply in_map_iff. exists (pS, AS, nS). split; [reflexivity| exact INS]. }
      rewrite HookUProof.lb_remove_app, (HookUProof.lb_remove_notin' pS LB NIS) in HP3, RP3.
      assert (ZST3 : rw_cells psegs m3 (pv + 56) [C8 (Z_to_bv 64 AS)]).
      { eapply rpres_rw_cells; [exact RP3| exact ZST2| simpl_sizes|  intros a Ha []].
        eapply rclient_range_sub; [eapply rclient_range_app_l, rclient_range_mono; [| exact PVR]; lia| lia| lia| lia]. }
      match type of FR2 with rw_cells _ _ ?A ?cs =>
        assert (FR3 : rw_cells psegs m3 A cs) by (eapply rpres_rw_cells; [exact RP3| exact FR2| left; lia| intros a Ha []])
      end.
      clear ZST2 ZZF2 ZOP2 FR2.
      (* the model: the state's id leaves the table; the replay ends *)
      apply evt_done. apply implM_modify_seq. cbn [replayD]. apply implMD_ret.
      (* li a0,0 ; sd zero,56(s0) ; ld ra ; ld s0 ; addi sp,16 ; ret *)
      pose proof (rclient_range_statics _ _ _ _ _ _ HP (rclient_range_app_l _ LBL _ _ _ PVR) ltac:(lia) ltac:(lia)) as (DE & DA).
      assert (STATh : hide ((pv + 112 <= RERRNO \/ RERRNO + 4 <= pv) /\ (pv + 112 <= RAUXV_CELL \/ RAUXV_CELL + 8 <= pv)))
        by (unfold hide; exact (conj DE DA)).
      clear DE DA.
      assert (ERR3h : hide (rw_cells psegs m3 RERRNO [C4 errv])) by exact ERR3.
      assert (AUX3h : hide (rauxv_ok m3 ab)) by exact AUX3.
      clear ERR3 AUX3 MU WM.
      pose proof (munch_refl [(pv + 56, pv + 64)] m3) as MU3.
      pose proof (wmono_refl psegs m3) as WM3.
      zstep. zstep. zstep. zstep. release_frame FR3 ST3 (bv_unsigned sp). zstep. zstep.
      apply evt_done. apply implM_modify_ret'. apply evt_done.
      (* the POST *)
      match goal with |- context [MS _ _ _ _ None ?mm (seg_rom psegs) = _] => set (m4 := mm) end.
      unfold ie_frees. rewrite EW. cbn [lrems brems]. rewrite !brem_remove.
      pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP2) as ND2. rewrite map_app in ND2.
      apply HookUProof.nodup_app_split in ND2. destruct ND2 as [ND2 _].
      rewrite (A_closeL.lrem_lb_remove (is_self_blk s) _ _ (pS, AS, nS) (lbl_rel_rem _ _ _ LBL0) BMS2) by (rewrite LRW; exact ND2).
      rewrite LRW. cbn [blk_id].
      assert (WOK : rclient_write_ok (LB ++ lb_remove pS (lb_remove pW LBL)) (pv + 56, pv + 64)).
      { replace (pv + 64) with (pv + 56 + 8) by lia. eapply rclient_range_wok with (SP := bv_unsigned sp); [lia| lia|].
        apply rclient_range_app_l. eapply rclient_range_sub; [eapply rclient_range_mono; [| exact PVR]; lia| lia| lia| lia]. }
      (* the client preservation, end to end *)
      assert (RPALL : rpres (LB ++ lb_remove pS (lb_remove pW LBL)) (bv_unsigned sp) (fun a => pv + 56 <= a < pv + 64) m m4).
      { eapply rpres_trans.
        { eapply rpres_weaken; [exact R01| lia| | auto].
          intros b Hb. apply in_app_or in Hb. destruct Hb as [Hb|Hb]; apply in_or_app; [left; exact Hb| right].
          eapply A_closeL.lb_remove_subC, A_closeL.lb_remove_subC. exact Hb. }
        eapply rpres_trans.
        { eapply rpres_weaken; [exact RP2| lia| | intros a []].
          intros b Hb. apply in_app_or in Hb. destruct Hb as [Hb|Hb]; apply in_or_app; [left; exact Hb| right].
          eapply A_closeL.lb_remove_subC. exact Hb. }
        eapply rpres_trans.
        { eapply rpres_weaken; [exact RP3| lia| auto| intros a []]. }
        eapply rpres_of_munch'; [exact MU3| exact WM3|].
        intros a Ha HC HX. cbn [outside]. split; [intros Hd; apply HX; exact Hd| exact I]. }
      unfold hide in STATh, ERR3h, AUX3h. destruct STATh as (DE & DA).
      unfold hide in ZSh. apply zs4_cells_split in ZSh. destruct ZSh as (_ & ZZAm & ZZFm & ZOPm).
      assert (PVR4 : forall off k, 0 <= off -> off + k <= 112 -> 0 <= k ->
                       rclient_range (LB ++ lb_remove pS (lb_remove pW LBL)) (bv_unsigned sp) (pv + off) k).
      { intros off k O1 O2 O3. apply rclient_range_app_l. eapply rclient_range_sub; [exact PVR| lia| lia| lia]. }
      do 17 eexists.
      split; [reflexivity|]. split; [exact FRM|]. split; [reflexivity|].
      split; [cbn [snd]; rewrite ?d_blocks_sd, ?sd_blocks_sd_blocks; reflexivity|].
      split; [eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP3| exact MU3| exact WM3| constructor; [exact WOK| constructor]]|].
      split; [rewrite SO3; exact SO2|].
      split; [assumption|]. split; [assumption|].
      split; [eapply rw_cells_transport; [exact ERR3h| exact MU3| exact WM3| cbn [disjoint_from]; simpl_sizes; unfold RERRNO in *; lia]|].
      split; [eapply rauxv_ok_frame; [exact AUX3h| exact MU3| exact WM3| unfold RAUXV_CELL in *; constructor; [cbn [fst snd]; lia| constructor]]|].
      split.
      { apply zs4_cells_split.
        split; [assumption|].
        split; [eapply rpres_rw_cells; [exact RPALL| exact ZZAm| simpl_sizes; apply PVR4; lia| simpl_sizes; intros a Ha HX; lia]|].
        split; [eapply rpres_rw_cells; [exact RPALL| exact ZZFm| simpl_sizes; apply PVR4; lia| simpl_sizes; intros a Ha HX; lia]|].
        eapply rpres_rw_cells; [exact RPALL| exact ZOPm| simpl_sizes; apply PVR4; lia| simpl_sizes; intros a Ha HX; lia]. }
      exact RPALL.
    - (* no window: one hook call *)
      subst W. bt B8.
      (* ld a1 = state ; ld a3 = zfree ; ld a0 = opaque ; mv s0,a2 ; jalr a3 (zfree hook) *)
      zstep. zstep. zstep. zstep. zstep.
      (* the model: the replay's only ZF (the state's block) is ONE raw_free *)
      apply evt_done.
      cbn [ZIface.sbind ZIface.sret Prog.mbind zfree hooksD zg_log zg_tick zg_sched32 zg_cfg rev app fst snd].
      apply implMD_bind_cps. cbn [replayD]. apply implM_getD'. rewrite LKS. cbn beta iota.
      apply implMD_bind_cps.
      assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -16)) = bv_unsigned sp - 16) by (rewrite unsigned_lit by lia; lia).
      subst S.
      eapply implMD_liftP.
      { eapply ZFR with (st := st) (LB := LB ++ LBL) (p := pS) (A := AS) (n := nS) (lo := lo) (ab := ab) (errv := errv).
        - eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM| constructor; [left; cbn [fst]; lia| constructor]].
        - apply in_or_app. right. exact INS.
        - unfold RERRNO. exact ERR.
        - eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM| unfold RAUXV_CELL; constructor; [cbn [fst snd]; lia| constructor]].
        - exact MI.
        - rewrite USP. match type of ST with stk _ _ _ ?h => replace (bv_unsigned sp - 16) with h by lia; exact ST end.
        - exact ATL.
        - rewrite USP. unfold HOOK_STACK_U. lia.
        - rewrite USP. lia.
        - exact AB.
        - exact TP. }
      cbv beta. intros [] pst3 ms3
        (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b & m3
         & E3 & HP3 & SO3 & MI3 & ST3 & ERR3 & AUX3 & RP3).
      subst ms3. rewrite USP in RP3, ST3.
      replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_inflateEnd + 0x90)))) with (Z_to_bv 64 (addr! (AddrU.f_inflateEnd + 0x90)))
        by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      assert (NIS : ~ In pS (map blk_id LB)).
      { intros H0. apply (DJL pS H0). apply in_map_iff. exists (pS, AS, nS). split; [reflexivity| exact INS]. }
      rewrite HookUProof.lb_remove_app, (HookUProof.lb_remove_notin' pS LB NIS) in HP3, RP3.
      assert (ZST3 : rw_cells psegs m3 (pv + 56) [C8 (Z_to_bv 64 AS)]).
      { eapply rpres_rw_cells; [exact RP3| exact ZST| simpl_sizes|  intros a Ha []].
        eapply rclient_range_sub; [eapply rclient_range_app_l, rclient_range_mono; [| exact PVR]; lia| lia| lia| lia]. }
      match type of FR0 with rw_cells _ _ ?A ?cs =>
        assert (FR3 : rw_cells psegs m3 A cs) by (eapply rpres_rw_cells; [exact RP3| exact FR0| left; lia| intros a Ha []])
      end.
      clear ZST ZZF ZOP FR0 ZZA ISTRM IMODE IWIN.
      (* the model: the state's id leaves the table; the replay ends *)
      apply evt_done. apply implM_modify_seq. cbn [replayD]. apply implMD_ret.
      (* li a0,0 ; sd zero,56(s0) ; ld ra ; ld s0 ; addi sp,16 ; ret *)
      pose proof (rclient_range_statics _ _ _ _ _ _ HP (rclient_range_app_l _ LBL _ _ _ PVR) ltac:(lia) ltac:(lia)) as (DE & DA).
      assert (STATh : hide ((pv + 112 <= RERRNO \/ RERRNO + 4 <= pv) /\ (pv + 112 <= RAUXV_CELL \/ RAUXV_CELL + 8 <= pv)))
        by (unfold hide; exact (conj DE DA)).
      clear DE DA.
      assert (ERR3h : hide (rw_cells psegs m3 RERRNO [C4 errv])) by exact ERR3.
      assert (AUX3h : hide (rauxv_ok m3 ab)) by exact AUX3.
      clear ERR3 AUX3 MU WM.
      pose proof (munch_refl [(pv + 56, pv + 64)] m3) as MU3.
      pose proof (wmono_refl psegs m3) as WM3.
      zstep. zstep. zstep. zstep. release_frame FR3 ST3 (bv_unsigned sp). zstep. zstep.
      apply evt_done. apply implM_modify_ret'. apply evt_done.
      (* the POST *)
      match goal with |- context [MS _ _ _ _ None ?mm (seg_rom psegs) = _] => set (m4 := mm) end.
      unfold ie_frees. rewrite EW. cbn [lrems brems]. rewrite !brem_remove.
      rewrite (A_closeL.lrem_lb_remove (is_self_blk s) _ _ (pS, AS, nS) LBL0 BMS NDL). cbn [blk_id].
      assert (WOK : rclient_write_ok (LB ++ lb_remove pS LBL) (pv + 56, pv + 64)).
      { replace (pv + 64) with (pv + 56 + 8) by lia. eapply rclient_range_wok with (SP := bv_unsigned sp); [lia| lia|].
        apply rclient_range_app_l. eapply rclient_range_sub; [eapply rclient_range_mono; [| exact PVR]; lia| lia| lia| lia]. }
      assert (RPALL : rpres (LB ++ lb_remove pS LBL) (bv_unsigned sp) (fun a => pv + 56 <= a < pv + 64) m m4).
      { eapply rpres_trans.
        { eapply rpres_weaken; [exact R01| lia| | auto].
          intros b Hb. apply in_app_or in Hb. destruct Hb as [Hb|Hb]; apply in_or_app; [left; exact Hb| right].
          eapply A_closeL.lb_remove_subC. exact Hb. }
        eapply rpres_trans.
        { eapply rpres_weaken; [exact RP3| lia| auto| intros a []]. }
        eapply rpres_of_munch'; [exact MU3| exact WM3|].
        intros a Ha HC HX. cbn [outside]. split; [intros Hd; apply HX; exact Hd| exact I]. }
      unfold hide in STATh, ERR3h, AUX3h. destruct STATh as (DE & DA).
      unfold hide in ZSh. apply zs4_cells_split in ZSh. destruct ZSh as (_ & ZZAm & ZZFm & ZOPm).
      assert (PVR4 : forall off k, 0 <= off -> off + k <= 112 -> 0 <= k ->
                       rclient_range (LB ++ lb_remove pS LBL) (bv_unsigned sp) (pv + off) k).
      { intros off k O1 O2 O3. apply rclient_range_app_l. eapply rclient_range_sub; [exact PVR| lia| lia| lia]. }
      do 17 eexists.
      split; [reflexivity|]. split; [exact FRM|]. split; [reflexivity|].
      split; [cbn [snd]; rewrite ?d_blocks_sd, ?sd_blocks_sd_blocks; reflexivity|].
      split; [eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP3| exact MU3| exact WM3| constructor; [exact WOK| constructor]]|].
      split; [exact SO3|].
      split; [assumption|]. split; [assumption|].
      split; [eapply rw_cells_transport; [exact ERR3h| exact MU3| exact WM3| cbn [disjoint_from]; simpl_sizes; unfold RERRNO in *; lia]|].
      split; [eapply rauxv_ok_frame; [exact AUX3h| exact MU3| exact WM3| unfold RAUXV_CELL in *; constructor; [cbn [fst snd]; lia| constructor]]|].
      split.
      { apply zs4_cells_split.
        split; [assumption|].
        split; [eapply rpres_rw_cells; [exact RPALL| exact ZZAm| simpl_sizes; apply PVR4; lia| simpl_sizes; intros a Ha HX; lia]|].
        split; [eapply rpres_rw_cells; [exact RPALL| exact ZZFm| simpl_sizes; apply PVR4; lia| simpl_sizes; intros a Ha HX; lia]|].
        eapply rpres_rw_cells; [exact RPALL| exact ZOPm| simpl_sizes; apply PVR4; lia| simpl_sizes; intros a Ha HX; lia]. }
      exact RPALL.
  Qed.
End P.

(** ** Layer 1 from free's contract (assembly discharges it, as for HookUProof) *)
Section Discharge.
  Context {rc : runConstT}.
  Hypothesis FREE : rfree_stmt.

  Theorem end_walkZ_ok : forall req, end_walkZ req.
  Proof. apply end_walkZ_proof. exact (ZcHookU.zc_zfree_raw_ok FREE). Qed.
End Discharge.
