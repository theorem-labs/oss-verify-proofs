(*                      (G11,                 ): A_close (11-15 U-frame kit, unbuilt on r2) -> D17b/DU/Sp/A_closeL (      , the same pure list lemmas under the same names): the Require and 1 qualified uses. *)
(*                  , zlib 1.4: the heap / hook side of inflateSync's POST on the UBSan image (ZiStmt2DU.zi_hook_post), the U twin of                   (its text with U's names),
   apart from the walk (DU/Zi/ZiSyncU) so the three build side by side.
   [sync_post_nohook]: the paths that run no hook (Z_BUF_ERROR, Z_DATA_ERROR): the memory moved in the frame, the
   state struct and the z_stream only.
   [sync_post_hit]: the found path: the walk's prefix (a munch), then the hooked inflateReset's own post (taken as its
   opened conjuncts), then the tail's six stores (a munch); the D-state and the block lists are the reset's. NEW. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateApi2 InflateIeq Prog.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZiStmtDU ZiStmt2DU HookU. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require Import HookRawU ZiRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require A_closeL.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require Import ZiCopyWalkULem.   (* as ZiReset2UProof's posts *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Zi Require ZiReset2UProof.   (* zi_hook_pre_c, the reset's PRE at a call *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section SyncPost.
  Context {rc : runConstT}.

  (** the D-state a hookless path leaves (zliftD's counter store of the same count) *)
  Lemma sd_alloc_n_self0 : forall (d : DS), sd_alloc_n d (d_alloc_n d) = sd_alloc_n (sd_blocks d ([] ++ d_blocks d)) (d_alloc_n (sd_alloc_n d (d_alloc_n d))).
  Proof. intros []; reflexivity. Qed.
  Lemma d_alloc_n_sd : forall (d : DS) x, d_alloc_n (sd_alloc_n d x) = x.
  Proof. intros [] x; reflexivity. Qed.
  (** rw_cells_transport with the cells' size given (ZiReset2UProof's, its text) *)
  Lemma rw_cells_transport_n : forall W (m m' : mem) A cs n, Z.of_nat (cells_size cs) = n ->
    rw_cells psegs m A cs -> munch W m m' -> wmono psegs m m' -> disjoint_from W A n -> rw_cells psegs m' A cs.
  Proof. intros W m m' A cs n E H MU WM D. eapply rw_cells_transport; [exact H| exact MU| exact WM|]. rewrite E. exact D. Qed.

  (** ** the post of a path that runs no hook: the D-state and the block lists are the entry's *)
  Lemma sync_post_nohook : forall (d : DS) (st : PState) (LB LBL : list block) (m m' : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
      (lo ab pv S rcv : Z) (errv : word) (ist : inflate_state) (sb pb : block)
      (P : mem -> (N -> option block) -> list (N * (bptr * Z)) -> list N -> Prop)
      (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
    zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
    In sb LBL -> blk_addr sb <= S -> S + 7176 <= blk_addr sb + blk_size sb ->
    (forall a, S <= a < S + 7176 -> fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
    In pb LB -> blk_addr pb <= pv -> pv + 112 <= blk_addr pb + blk_size pb ->
    munch [(bv_unsigned sp + -64, bv_unsigned sp); (S, S + 7176); (pv, pv + 112)] m m' -> wmono psegs m m' ->
    mem_inv psegs m' -> stk psegs m' lo (bv_unsigned sp) ->
    -2^31 <= rcv < 2^31 ->
    P m' (bmap (d_blocks d) LBL) [] [] ->
    zi_hook_post (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m
      ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab rcv (sd_alloc_n d (d_alloc_n d)) st P
      (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1' a2' a3' a4' a5' a6' a7'
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
          FR (ret_pc ra) fc None m' (seg_rom psegs)).
  Proof.
    intros d st LB LBL m m' ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo ab pv S rcv errv ist sb pb P
      t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
      PRE SBin SB0 SB1 XS PBin PB0 PB1 MU WM MI' ST' RCR PP.
    pose proof PRE as (HP & LBR & ALLOCINJ & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM
                       & SCH & AN0 & AN1 & CFG & IDS).
    pose proof (@ATOP_lo rc) as AL. unfold ZI_STACK_U in LOSP.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ sb HP (in_or_app _ _ _ (or_intror SBin))) as (RS1 & RS2 & RS3 & RS4 & RS5).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ pb HP (in_or_app _ _ _ (or_introl PBin))) as (RP1 & RP2 & RP3 & RP4 & RP5).
    destruct ALLOCINJ as (AR & NC & EL & (rest & RL & EXT)).
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
    assert (XP : forall a, pv <= a < pv + 112 -> fp_strm pv a)
      by (intros a Ha; unfold fp_strm, DslZlib.SIZEOF_z_stream; cbn; lia).
    unfold zi_hook_post.
    do 18 eexists. exists (@nil (N * (bptr * Z))), (@nil block), (@nil N), LBL.
    split; [reflexivity|]. split; [exact FRM|]. split; [exact RCR|].
    split; [cbn [fold_right]; exact (sd_alloc_n_self0 d)|].
    split; [rewrite d_alloc_n_sd; unfold ZI2_TICKS; lia|].
    split; [intros b []|]. split; [constructor|]. split; [exact I|].
    split; [cbn [fold_right]; exact LBR|]. split; [reflexivity|].
    split.
    { cbn [app]. eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
      apply Forall_cons; [left; cbn [fst]; lia|].
      apply Forall_cons; [right; right; exists sb; split; [apply in_or_app; right; exact SBin| cbn [fst snd]; lia]|].
      apply Forall_cons; [right; right; exists pb; split; [apply in_or_app; left; exact PBin| cbn [fst snd]; lia]|].
      apply Forall_nil. }
    split; [reflexivity|].
    split.
    { unfold allocinj_cells, PAEF_BLOCK, PAEF_EXT. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n].
      split; [eapply rw_cells_transport; [exact AR| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; lia]|].
      split; [eapply rw_cells_transport; [exact NC| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; lia]|].
      split; [eapply rw_cells_transport; [exact EL| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; lia]|].
      exists rest. split; [exact RL|].
      eapply (rw_cells_transport_n _ _ _ _ _ 4096); [reflexivity| exact EXT| exact MU| exact WM| cbn [disjoint_from]; lia]. }
    split; [exact MI'|]. split; [exact ST'|].
    split; [unfold RERRNO; eapply rw_cells_transport; [exact ERR| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; lia]|].
    split; [eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM| unfold RAUXV_CELL;
              repeat (apply Forall_cons; [cbn [fst snd]; lia|]); apply Forall_nil]|].
    split.
    { eapply (USpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU| exact WM| | exact ATL| lia].
      apply Forall_cons; [right; cbn [fst snd]; split; lia|].
      apply Forall_cons; [left; cbn [fst snd]; intros a Ha; right; apply XS; lia|].
      apply Forall_cons; [left; cbn [fst snd]; intros a Ha; left; apply XP; lia|].
      apply Forall_nil. }
    exact PP.
  Qed.

  (** ** the hooked reset's PRE at the call (ZiReset2UProof.zi_hook_pre_c: the stack 64 lower): the walk's prefix
      moved the frame, the struct and the z_stream only *)
  Lemma sync_pre_call : forall (d : DS) (st : PState) (LB LBL : list block) (m m2 : mem) (errv ra sp tp ra' : word)
      (fc : bv 32) (lo ab pv S : Z) (sb pb : block),
    zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
    In sb LBL -> blk_addr sb <= S -> S + 7176 <= blk_addr sb + blk_size sb ->
    In pb LB -> blk_addr pb <= pv -> pv + 112 <= blk_addr pb + blk_size pb ->
    munch [(bv_unsigned sp + -64, bv_unsigned sp); (S, S + 7176); (pv, pv + 112)] m m2 -> wmono psegs m m2 ->
    mem_inv psegs m2 -> stk psegs m2 lo (bv_unsigned sp + -64) ->
    bv_unsigned ra' mod 2 = 0 ->
    ZiReset2UProof.zi_hook_pre_c d st LB LBL m2 errv ra' (Z_to_bv 64 (bv_unsigned sp + -64)) tp fc lo ab.
  Proof.
    intros d st LB LBL m m2 errv ra sp tp ra' fc lo ab pv S sb pb PRE SBin SB0 SB1 PBin PB0 PB1 MU WM MI2 ST2 RA'.
    pose proof PRE as (HP & LBR & ALLOCINJ & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM
                       & SCH & AN0 & AN1 & CFG & IDS).
    pose proof (@ATOP_lo rc) as AL. unfold ZI_STACK_U in LOSP.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ sb HP (in_or_app _ _ _ (or_intror SBin))) as (RS1 & RS2 & RS3 & RS4 & RS5).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ pb HP (in_or_app _ _ _ (or_introl PBin))) as (RP1 & RP2 & RP3 & RP4 & RP5).
    destruct ALLOCINJ as (AR & NC & EL & (rest & RL & EXT)).
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp + -64).
    { pose proof (bv_unsigned_in_range _ sp) as R. change (bv_modulus 64) with (2^64) in R.
      rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64). apply Z.mod_small. lia. }
    unfold ZiReset2UProof.zi_hook_pre_c. rewrite USP.
    split.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
      apply Forall_cons; [left; cbn [fst]; lia|].
      apply Forall_cons; [right; right; exists sb; split; [apply in_or_app; right; exact SBin| cbn [fst snd]; lia]|].
      apply Forall_cons; [right; right; exists pb; split; [apply in_or_app; left; exact PBin| cbn [fst snd]; lia]|].
      apply Forall_nil. }
    split; [exact LBR|].
    split.
    { unfold allocinj_cells, PAEF_BLOCK, PAEF_EXT.
      split; [eapply rw_cells_transport; [exact AR| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; lia]|].
      split; [eapply rw_cells_transport; [exact NC| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; lia]|].
      split; [eapply rw_cells_transport; [exact EL| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; lia]|].
      exists rest. split; [exact RL|].
      eapply (rw_cells_transport_n _ _ _ _ _ 4096); [reflexivity| exact EXT| exact MU| exact WM| cbn [disjoint_from]; lia]. }
    split; [unfold RERRNO; eapply rw_cells_transport; [exact ERR| exact MU| exact WM| cbn [disjoint_from cells_size csize Nat.add]; lia]|].
    split; [eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM| unfold RAUXV_CELL;
              repeat (apply Forall_cons; [cbn [fst snd]; lia|]); apply Forall_nil]|].
    split; [exact MI2|]. split; [exact ST2|]. split; [exact ATL|].
    split; [unfold ZI_STACK_U; lia|]. split; [lia|]. split; [exact AB|].
    split; [clear - SP16; Z.div_mod_to_equations; lia|]. split; [exact TP|]. split; [exact RA'|]. split; [exact FRM|].
    split; [exact SCH|]. split; [exact AN0|]. split; [exact AN1|]. split; [exact CFG| exact IDS].
  Qed.

  (** ** the post of the found path. [m2]: after the walk's prefix; [m3]: after the hooked reset (its post's conjuncts
      are the premises from [frm0 fc'] to [rpres .. m2 m3], with the stack pointer [SPc] the call ran at); [mF]: after
      the tail's stores. [PF] is the call's own part at mF, built by the walk *)
  Lemma sync_post_hit : forall (d d1 : DS) (st st1 : PState) (LB LBL LBL' NL : list block) (m m2 m3 mF : mem)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR' : bvmap 5 word) (fc fc' : bv 32)
      (lo ab pv S SPc : Z) (errv errv' : word) (ist ist2 : inflate_state)
      (nb : list (N * (bptr * Z))) (fr : list N) (sb pb : block)
      (P : mem -> (N -> option block) -> list (N * (bptr * Z)) -> list N -> Prop)
      (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
    zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
    In pb LB -> blk_addr pb <= pv -> pv + 112 <= blk_addr pb + blk_size pb ->
    (forall a, S <= a < S + 7176 -> fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
    munch [(bv_unsigned sp + -64, bv_unsigned sp); (S, S + 7176); (pv, pv + 112)] m m2 -> wmono psegs m m2 ->
    inf_blks ist2 = inf_blks ist ->
    SPc <= bv_unsigned sp ->
    frm0 fc' ->
    d1 = sd_alloc_n (sd_blocks d (nb ++ fold_right blk_remove (d_blocks d) fr)) (d_alloc_n d1) ->
    d_alloc_n d <= d_alloc_n d1 <= d_alloc_n d + ZI2_TICKS ->
    (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d1) -> List.NoDup (map fst nb) ->
    lbl_rel nb NL -> lbl_rel (fold_right blk_remove (d_blocks d) fr) LBL' ->
    match fr with
    | [] => LBL' = LBL
    | [b] => exists blk, bmap (d_blocks d) LBL b = Some blk /\ LBL' = lb_remove (blk_id blk) LBL
    | _ => False
    end ->
    RHEAP st1 (LB ++ NL ++ LBL') m3 -> ps_so st1 = ps_so st ->
    allocinj_cells psegs PAEF_BLOCK PAEF_EXT m3 d1 ->
    rw_cells psegs m3 RERRNO [C4 errv'] -> rauxv_ok m3 ab ->
    rpres (LB ++ LBL') SPc (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist2) a) m2 m3 ->
    In sb (NL ++ LBL') -> blk_addr sb <= S -> S + 7176 <= blk_addr sb + blk_size sb ->
    munch [(S + 8, S + 12); (S + 16, S + 20); (S + 28, S + 32); (S + 68, S + 72); (pv + 16, pv + 24); (pv + 40, pv + 48)] m3 mF ->
    wmono psegs m3 mF -> mem_inv psegs mF -> stk psegs mF lo (bv_unsigned sp) ->
    P mF (bmap (d_blocks d1) (NL ++ LBL')) nb fr ->
    zi_hook_post (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) d st LB LBL m
      ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab Z_OK d1 st1 P
      (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 Z_OK) a1' a2' a3' a4' a5' a6' a7'
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
          FR' (ret_pc ra) fc' None mF (seg_rom psegs)).
  Proof.
    intros d d1 st st1 LB LBL LBL' NL m m2 m3 mF ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR' fc fc'
      lo ab pv S SPc errv errv' ist ist2 nb fr sb pb P t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
      PRE PBin PB0 PB1 XS MU2 WM2 EIB SPC FRM' ED1 TK1 NBR ND1 LBRn LBR' FRL HP3 SO3 AEF3 ERR3 AUX3 PR3
      SBin SB0 SB1 MU3 WM3 MIF STF PP.
    pose proof PRE as (HP & LBR & ALLOCINJ & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM
                       & SCH & AN0 & AN1 & CFG & IDS).
    pose proof (@ATOP_lo rc) as AL. unfold ZI_STACK_U in LOSP.
    assert (SBin3 : In sb (LB ++ NL ++ LBL')) by (apply in_or_app; right; exact SBin).
    assert (PBin3 : In pb (LB ++ NL ++ LBL')) by (apply in_or_app; left; exact PBin).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ sb HP3 SBin3) as (RS1 & RS2 & RS3 & RS4 & RS5).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ pb HP3 PBin3) as (RP1 & RP2 & RP3 & RP4 & RP5).
    destruct AEF3 as (AR & NC & EL & (rest & RL & EXT)).
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR3.
    assert (XP : forall a, pv <= a < pv + 112 -> fp_strm pv a)
      by (intros a Ha; unfold fp_strm, DslZlib.SIZEOF_z_stream; cbn; lia).
    (* the library's list only shrinks *)
    assert (SUBL : forall b, In b (LB ++ LBL') -> In b (LB ++ LBL)).
    { intros b Hb. apply in_app_or in Hb. apply in_or_app. destruct Hb as [Hb|Hb]; [left; exact Hb| right].
      destruct fr as [|f0 [|f1 fr']]; [rewrite FRL in Hb; exact Hb| | destruct FRL].
      destruct FRL as (blk & _ & ELB). rewrite ELB in Hb. exact (A_closeL.lb_remove_subC _ _ _ Hb). }
    assert (SUB3 : forall b, In b (LB ++ LBL') -> In b (LB ++ NL ++ LBL')).
    { intros b Hb. apply in_app_or in Hb. apply in_or_app. destruct Hb as [Hb|Hb]; [left; exact Hb| right].
      apply in_or_app. right. exact Hb. }
    unfold zi_hook_post.
    do 18 eexists. exists nb, NL, fr, LBL'.
    split; [reflexivity|]. split; [exact FRM'|]. split; [unfold Z_OK; lia|].
    split; [exact ED1|]. split; [exact TK1|]. split; [exact NBR|]. split; [exact ND1|].
    split; [exact LBRn|]. split; [exact LBR'|]. split; [exact FRL|].
    split.
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP3| exact MU3| exact WM3|].
      repeat (apply Forall_cons;
                [first [right; right; exists sb; split; [exact SBin3| cbn [fst snd]; lia]
                       | right; right; exists pb; split; [exact PBin3| cbn [fst snd]; lia]]|]).
      apply Forall_nil. }
    split; [exact SO3|].
    split.
    { unfold allocinj_cells, PAEF_BLOCK, PAEF_EXT.
      split; [eapply rw_cells_transport; [exact AR| exact MU3| exact WM3| cbn [disjoint_from cells_size csize Nat.add]; lia]|].
      split; [eapply rw_cells_transport; [exact NC| exact MU3| exact WM3| cbn [disjoint_from cells_size csize Nat.add]; lia]|].
      split; [eapply rw_cells_transport; [exact EL| exact MU3| exact WM3| cbn [disjoint_from cells_size csize Nat.add]; lia]|].
      exists rest. split; [exact RL|].
      eapply (rw_cells_transport_n _ _ _ _ _ 4096); [reflexivity| exact EXT| exact MU3| exact WM3| cbn [disjoint_from]; lia]. }
    split; [exact MIF|]. split; [exact STF|].
    split; [unfold RERRNO; eapply rw_cells_transport; [exact ERR3| exact MU3| exact WM3| cbn [disjoint_from cells_size csize Nat.add]; lia]|].
    split; [eapply rauxv_ok_frame; [exact AUX3| exact MU3| exact WM3| unfold RAUXV_CELL;
              repeat (apply Forall_cons; [cbn [fst snd]; lia|]); apply Forall_nil]|].
    split.
    { (* the client's bytes outside the footprint: the prefix, the reset, the tail *)
      assert (R1 : rpres (LB ++ LBL') (bv_unsigned sp)
                     (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) m m2).
      { eapply (rpres_weaken (LB ++ LBL) (LB ++ LBL') (bv_unsigned sp) (bv_unsigned sp)); [| apply Z.le_refl| exact SUBL| intros a Xa; exact Xa].
        eapply (USpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo); [exact HP| exact MU2| exact WM2| | exact ATL| lia].
        apply Forall_cons; [right; cbn [fst snd]; split; lia|].
        apply Forall_cons; [left; cbn [fst snd]; intros a Ha; right; apply XS; lia|].
        apply Forall_cons; [left; cbn [fst snd]; intros a Ha; left; apply XP; lia|].
        apply Forall_nil. }
      assert (R2 : rpres (LB ++ LBL') (bv_unsigned sp)
                     (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) m2 m3).
      { eapply (rpres_weaken (LB ++ LBL') (LB ++ LBL') SPc (bv_unsigned sp)); [exact PR3| exact SPC| intros b Hb; exact Hb|].
        intros a Xa. rewrite EIB in Xa. exact Xa. }
      assert (R3 : rpres (LB ++ LBL') (bv_unsigned sp)
                     (fun a => fp_strm pv a \/ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) m3 mF).
      { eapply (rpres_weaken (LB ++ NL ++ LBL') (LB ++ LBL') (bv_unsigned sp) (bv_unsigned sp)); [| apply Z.le_refl| exact SUB3| intros a Xa; exact Xa].
        eapply (USpPres.rpres_of_munch st1 (LB ++ NL ++ LBL') (bv_unsigned sp) lo); [exact HP3| exact MU3| exact WM3| | exact ATL| lia].
        repeat (apply Forall_cons; [left; cbn [fst snd]; intros a Ha; first [right; apply XS; lia| left; apply XP; lia]|]).
        apply Forall_nil. }
      exact (rpres_trans _ _ _ _ _ _ R1 (rpres_trans _ _ _ _ _ _ R2 R3)). }
    exact PP.
  Qed.
End SyncPost.
