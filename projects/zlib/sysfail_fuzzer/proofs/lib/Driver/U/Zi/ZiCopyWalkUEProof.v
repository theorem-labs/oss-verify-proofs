(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateApi2.
Import -(notations) ZIface InflateState.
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
From stdpp Require list_basics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import HookU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import HookRawU ZiCopyU ZiCopyWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require F_memcpy F_memset.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.


Local Ltac clear_disj :=
  repeat match goal with
         | H : _ \/ _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         | H : ?A -> ?B |- _ =>
             lazymatch B with False => fail | _ => idtac end;
             lazymatch type of A with Prop => idtac | _ => fail end;
             lazymatch type of B with Prop => idtac | _ => fail end;
             clear H
         end.
Local Ltac dlia := first [ solve [ clear_disj; lia ] | lia ].


Local Ltac dliak := first [ solve [ clear_disj; lia ]
                          | match goal with K : _ \/ _ |- _ => solve [ revert K; clear_disj; intros K; lia ] end
                          | lia ].

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiCopyWalkULem ZiCopyTailU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require HookRawUE ZiCopyWalkUE.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require BrkKeep.    

 



Lemma swrap_mode80 : forall mode, 0 <= mode < 2^31 -> bv_swrap 32 (mode + 18446744073709535436) = mode - 16180.
Proof.
  intros mode H. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with (2^32). change (2 ^ 32 `div` 2) with (2^31).
  ZBridge.mlia.
Qed.
Lemma mode_ltu80 : forall mode, 0 <= mode < 2^31 ->
  bv_ltu (Z_to_bv 64 (mode - 16180)) (Z_to_bv 64 32) = ((16180 <=? mode) && (mode <=? 16211)).
Proof.
  intros mode H. unfold bv_ltu. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2^64).
  destruct (Z.leb_spec 16180 mode), (Z.leb_spec mode 16211); cbn [andb]; apply Z.ltb_lt || apply Z.ltb_ge; ZBridge.mlia.
Qed.

 
Lemma iset_window_none : forall s b, is_window_blk s = None -> iset_self_blk s b = iset_window_blk (iset_self_blk s b) None.
Proof. intros [] b H. cbn in H |- *. subst. reflexivity. Qed.

 
Lemma iset_window_none14 : forall s b, is_window_blk s = None ->
  iset_self_blk s b = iset_window (iset_window_blk (iset_self_blk s b) None) (is_window s).
Proof. intros [] b H. cbn in H |- *. subst. reflexivity. Qed.

 
Lemma perm_self_none : forall s b (x : bptr * Z), is_window_blk s = None ->
  Permutation.Permutation (map fst [(b, x)]) (LibInvD.inf_blks (iset_self_blk s b)).
Proof. intros [] b x H. cbn in H |- *. subst. apply Permutation.Permutation_refl. Qed.

Section P.
  Context {rc : runConstT}.
  Hypothesis ZAD : zalloc_hook_denied.
  Hypothesis ZAG : HookRawUE.zalloc_hook_grantedE.    
  Hypothesis ZFR : zfree_hook_raw.
  Hypothesis BKF : forall p, BrkKeep.brk_keeps (raw_free p).    

  

  Lemma copy_fail_tail : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32) (SP lo dst rc : Z)
      (dj : list byte) (x1 x8 x9 x18 x19 x20 : word)
      (y1 gp tp t0 t1 t2 y9 a2 a3 a4 a5 a6 a7 y18 y19 y20 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    stk psegsUS m lo (SP + -48) -> mem_inv psegsUS m -> lo + 48 <= SP -> SP <= 2^47 ->
    rw_cells psegsUS m (SP + -48) [C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
    rw_cells psegsUS m dst [CB 112 dj] -> 0 < dst -> dst + 112 <= 2^47 -> (dst + 112 <= SP - 48 \/ SP <= dst) ->
    (forall (m' : mem) (dj' : list byte),
       munch [(dst + 56, dst + 64)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo SP ->
       rw_cells psegsUS m' dst [CB 112 dj'] ->
       Q (MS (mkR x1 (Z_to_bv 64 SP) gp tp t0 t1 t2 x8 x9 (Z_to_bv 64 rc) (Z_to_bv 64 rc) a2 a3 a4 a5 a6 a7
                 x18 x19 x20 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc x1) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (SP + -48)) gp tp t0 t1 t2 (Z_to_bv 64 0) y9 (Z_to_bv 64 dst) (Z_to_bv 64 rc)
               a2 a3 a4 a5 a6 a7 y18 y19 y20 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x10c))) fc None m (seg_rom psegsUS)).
  Proof.
    intros until t6. intros ST MI LO SPH FR DST D0 DH DA K.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (LD : length dj = 112%nat) by (pose proof (rw_cells_wf _ _ _ DST) as WF; cbn in WF; tauto).
    rewrite <- LD in DST.
    destruct (H_uwrunU.cb_split3 m dst dj 56 8 DST ltac:(dlia)) as (D1 & D2 & D3).
    change (Z.of_nat 56) with 56 in D2, D3. change (Z.of_nat 8) with 8 in D3.
    replace (dst + 56 + 8) with (dst + 64) in D3 by dlia.
    pose proof (munch_refl [(dst + 56, dst + 64)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
     
    zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST SP. zstep. zstep.
    apply evt_done.
    match goal with
    | A : rw_cells psegsUS ?mm dst ?c1, B : rw_cells psegsUS ?mm (dst + 56) ?c2, C : rw_cells psegsUS ?mm (dst + 64) ?c3 |- _ =>
        assert (GL : rw_cells psegsUS mm dst (c1 ++ c2 ++ c3))
          by (apply (proj2 (rw_cells_app psegsUS _ _ _ _)); split; [exact A|];
              apply (proj2 (rw_cells_app psegsUS _ _ _ _)); cbn [cells_size csize]; rewrite ?Nat.add_0_r;
              change (Z.of_nat 56) with 56; change (Z.of_nat 8) with 8;
              replace (dst + 56 + 8) with (dst + 64) by dlia; split; [exact B| exact C]);
        eapply (K mm (cells_bytes (c1 ++ c2 ++ c3))); [exact MU| exact WM| assumption| exact ST|];
        eapply H_updwinU.rw_cells_reshape; [exact GL| cbn [cells_bytes cbytes app]; rewrite ?app_nil_r; reflexivity| |]
    end.
    - cbn [cells_size csize app Nat.add]. rewrite LD. reflexivity.
    - cbn [cells_wf cell_wf cells_bytes cbytes app]. split; [| exact I].
      rewrite ?app_nil_r, !length_app, length_firstn, length_skipn, LD. cbn. reflexivity.
  Qed.

  

  Lemma dst_munch_keeps : forall (st : PState) (L : list block) (m m' : mem) (dd : DS) (errv : word) (ab SP dst : Z),
    RHEAP st L m -> aef_cells psegsUS PAEF_BLOCK PAEF_EXT m dd -> rw_cells psegsUS m RERRNO [C4 errv] -> rauxv_ok m ab ->
    munch [(dst, dst + 112)] m m' -> wmono psegsUS m m' ->
    rclient_range L SP dst 112 -> ATOP <= SP -> no_libX dst 112 -> 0 < dst -> dst + 112 <= ab ->
    RHEAP st L m' /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' dd /\ rw_cells psegsUS m' RERRNO [C4 errv] /\ rauxv_ok m' ab
    /\ rpres L SP (ccX dst) m m'.
  Proof.
    intros st L m m' dd errv ab SP dst HP AEF ERR AUX MU WM DR AS DX D0 DAB.
    pose proof (rclient_range_statics _ _ _ _ _ _ HP DR ltac:(dlia) AS) as (DE & DA).
    assert (APB : dst + 112 <= PAEF_BLOCK \/ PAEF_BLOCK + 24 <= dst)
      by (apply apart_of_pointwise; [dlia| dlia|]; intros a Ha Hb; apply (DX a Ha); right; left; exact Hb).
    assert (APE : dst + 112 <= PAEF_EXT \/ PAEF_EXT + 4096 <= dst)
      by (apply apart_of_pointwise; [dlia| dlia|]; intros a Ha Hb; apply (DX a Ha); right; right; exact Hb).
    destruct AEF as (AR & NC & EL & (rest & RL & EXT)).
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT, APB, APE. unfold RERRNO in ERR, DE. unfold RAUXV_CELL in DA.
    split; [eapply RMalloc_ifaceP.RHEAP_frame_proof;
              [exact HP| exact MU| exact WM| constructor; [apply (rclient_range_wok L SP); [exact AS| dlia| exact DR]| constructor]]|].
    split.
    { unfold aef_cells, PAEF_BLOCK, PAEF_EXT.
      split; [eapply rw_cells_transport; [exact AR| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; dlia]|].
      split; [eapply rw_cells_transport; [exact NC| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; dlia]|].
      split; [eapply rw_cells_transport; [exact EL| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; dlia]|].
      exists rest. split; [exact RL|].
      eapply (rw_cells_transport_n _ _ _ _ _ 4096); [reflexivity| exact EXT| exact MU| exact WM| cbn [disjoint_from]; dlia]. }
    split; [unfold RERRNO; eapply rw_cells_transport; [exact ERR| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; dlia]|].
    split; [eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM| unfold RAUXV_CELL; constructor; [cbn [fst snd]; dlia| constructor]]|].
    eapply rpres_of_munch'; [exact MU| exact WM|].
    intros a Ha HC HX. cbn [outside]. split; [| exact I]. intros Hin. apply HX. left. unfold ZS_SIZE. exact Hin.
  Qed.

   
  Lemma blk_munch_keeps : forall (st : PState) (L : list block) (m m' : mem) (dd : DS) (errv : word) (ab : Z)
      (b : block) (wl wh : Z),
    RHEAP st L m -> aef_cells psegsUS PAEF_BLOCK PAEF_EXT m dd -> rw_cells psegsUS m RERRNO [C4 errv] -> rauxv_ok m ab ->
    munch [(wl, wh)] m m' -> wmono psegsUS m m' ->
    In b L -> blk_addr b <= wl -> wh <= blk_addr b + blk_size b -> ATOP <= ab ->
    RHEAP st L m' /\ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' dd /\ rw_cells psegsUS m' RERRNO [C4 errv] /\ rauxv_ok m' ab.
  Proof.
    intros st L m m' dd errv ab b wl wh HP AEF ERR AUX MU WM Hb BL BH AAB.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & R2 & R3 & R4 & R5).
    destruct AEF as (AR & NC & EL & (rest & RL & EXT)).
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT.
    unfold RERRNO, RAUXV_CELL, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP in *.
    split; [eapply RMalloc_ifaceP.RHEAP_frame_proof;
              [exact HP| exact MU| exact WM| constructor; [right; right; exists b; split; [exact Hb| cbn [fst snd]; dlia]| constructor]]|].
    split.
    { unfold aef_cells, PAEF_BLOCK, PAEF_EXT.
      split; [eapply rw_cells_transport; [exact AR| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; dlia]|].
      split; [eapply rw_cells_transport; [exact NC| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; dlia]|].
      split; [eapply rw_cells_transport; [exact EL| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; dlia]|].
      exists rest. split; [exact RL|].
      eapply (rw_cells_transport_n _ _ _ _ _ 4096); [reflexivity| exact EXT| exact MU| exact WM| cbn [disjoint_from]; dlia]. }
    split; [eapply rw_cells_transport; [exact ERR| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; dlia]|].
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    unfold RAUXV_CELL, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. constructor; [cbn [fst snd]; dlia| constructor].
  Qed.

   
  Lemma memset_Z0 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (D n : Z) (junk : list byte),
    0 <= D -> D + n <= 2^64 -> 0 < n < 2^64 ->
    rw_cells psegsUS m D [CB (Z.to_nat n) junk] -> mem_inv psegsUS m ->
    (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
       munch [(D, D + n)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' D [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))] ->
       evt psegsUS Q (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 D) a1' a2' a3' a4' a5' a6' a7'
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) (Z_to_bv 64 0) (Z_to_bv 64 n) a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrUS.f_memset) fc None m (seg_rom psegsUS)).
  Proof.
    intros until junk. intros D0 DH N0 DST MI K.
    eapply evt_cut.
    { eapply F_memset.memset_spec with (junk := junk);
        rewrite ?(unsigned_lit D), ?(unsigned_lit n) by dlia; [exact DST| exact MI]. }
    cbv beta. intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & MU & WM & MI' & DC).
    subst ms'. rewrite ?(unsigned_lit D), ?(unsigned_lit n), ?(unsigned_lit 0) in * by dlia.
    change (0 mod 256) with 0 in DC.
    eapply K; eassumption.
  Qed.

   
  Lemma copy_walkU23_p3c :
      forall (d : DS),
      forall (st : PState),
      forall (LB LBL : list block),
      forall (m : mem),
      forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo ab : Z),
      forall (errv : word),
      forall (s : inflate_state),
      forall (src dst S win : Z),
      forall (z0 z1 dj b1 b2 b2' b3 b4 b5 wb : list byte),
      forall (opq mode wbits whave lc dc nx : Z),
      forall (HP : RHEAP st (LB ++ LBL) m),
      forall (LBL0 : LibBlkMap.lbl_rel (d_blocks d) LBL),
      forall (m1 : mem),
      forall (AR : rw_cells psegsUS m1 (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)]),
      forall (NC : rw_cells psegsUS m1 ((addr! PAEF_BLOCK) + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))]),
      forall (EL : rw_cells psegsUS m1 ((addr! PAEF_BLOCK) + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))]),
      forall (rest : list byte),
      forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
      forall (EXT : rw_cells psegsUS m1 (addr! PAEF_EXT) [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]),
      forall (ERR : rw_cells psegsUS m1 (addr! RERRNO) [C4 errv]),
      forall (AUX : rauxv_ok m ab),
      forall (MI : mem_inv psegsUS m1),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (FRM : frm0 fc),
      forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
      forall (AN0 : 0 <= d_alloc_n d),
      forall (AN1 : d_alloc_n d + 2 < 2 ^ 31),
      forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
      forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
      forall (BRK : Malloc.c_brk (Malloc.s_ctx (ps_m st)) ≠ Malloc.BrkUntried),
      forall (SRC0 : 0 < src),
      forall (SRCH : src + 112 <= 2 ^ 47),
      forall (SRC8 : src mod 8 = 0),
      forall (SRCR : rclient_range (LB ++ LBL) (bv_unsigned sp) src 112),
      forall (SRCX : no_hookX src 112),
      forall (S0 : 0 < S),
      forall (SH47 : S + 7176 <= 2 ^ 47),
      forall (S8 : S mod 8 = 0),
      forall (SR : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176),
      forall (SX : no_hookX S 7176),
      forall (MD : 0 <= mode < 2 ^ 31),
      forall (WBR : 0 <= wbits < 2 ^ 32),
      forall (NX : codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH),
      forall (LCR : 0 <= lc < 2 ^ 64),
      forall (DCR : 0 <= dc < 2 ^ 64),
      forall (WIN0 : 0 <= win),
      forall (DST0 : 0 < dst),
      forall (DSTH : dst + 112 <= 2 ^ 47),
      forall (DST8 : dst mod 8 = 0),
      forall (DSTR : rclient_range (LB ++ LBL) (bv_unsigned sp) dst 112),
      forall (DSTX : no_libX dst 112),
      forall (DSTA : dst + 112 <= ab),
      forall (DJ3 : win ≠ 0 → dst + 112 <= win ∨ win + 2 ^ wbits <= dst),
      forall (HMD : is_mode s = mode),
      forall (HWB : is_wbits s = wbits),
      forall (HWH : is_whave s = whave),
      forall (wbk : Prog.blk),
      forall (HIWB : is_window_blk s = Some wbk),
      forall (HWIN : win = 0 ↔ Some wbk = None),
      forall (ZSB : 0 <= src ∧ src + 112 <= 2 ^ 64),
      forall (ISB : 0 <= S ∧ S + 7176 <= 2 ^ 64),
      forall (DSB : 0 <= dst ∧ dst + 112 <= 2 ^ 64),
      forall (DISJ : hide ((bv_unsigned sp <= src ∨ src + 112 <= ATOP) ∧ (bv_unsigned sp <= S ∨ S + 7176 <= ATOP) ∧ (bv_unsigned sp <= dst ∨ dst + 112 <= ATOP) ∧ (dst + 112 <= src ∨ src + 112 <= dst) ∧ (dst + 112 <= S ∨ S + 7176 <= dst))),
      forall (MU : munch [(bv_unsigned sp + -48, bv_unsigned sp)] m m1),
      forall (WM : wmono psegsUS m m1),
      forall (ST : stk psegsUS m1 lo (bv_unsigned sp + -48)),
      forall (junk : list byte),
      forall (CHK : 16180 <= mode <= 16211),
      forall (B0 : 16180 <= mode),
      forall (B1 : mode <= 16211),
      forall (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp - 48),
      forall (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc lo ab),
      forall (GB1 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
      forall (WNZ : win ≠ 0),
      forall (WB15 : 0 <= wbits <= 23),
      forall (WINH : win + 2 ^ wbits <= 2 ^ 47),
      forall (WRANGE : rclient_range (LB ++ LBL) (bv_unsigned sp) win (2 ^ wbits)),
      forall (WNX : no_hookX win (2 ^ wbits)),
      forall (WHV : 0 <= whave <= 2 ^ wbits),
      forall (PW1 : 0 < 2 ^ wbits),
      forall (PW2 : 2 ^ wbits <= 2 ^ 23),
      forall (GB2 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (m32 (d_alloc_n d + 1)) = true),
      forall (q1 : bptr),
      forall (pst3 : PState),
      forall (ms3 : machine_state),
      forall (HR : evt psegsUS (λ ms'' : machine_state, ∃ (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' s0 (Z_to_bv 64 S) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 dst) (Z_to_bv 64 7176) (Z_to_bv 64 src) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c)))) fc' None m' (seg_rom psegsUS) ∧ Malloc.c_brk (Malloc.s_ctx (ps_m pst3)) ≠ Malloc.BrkUntried ∧ frm0 fc' ∧ RHEAP pst3 ((q1, A, req_fa 1 7176) :: LB ++ LBL) m' ∧ ps_so pst3 = ps_so st ∧ rw_cells psegsUS m' A [C8 (Z_to_bv 64 (1 * 7176))] ∧ (∃ body : list byte, rw_cells psegsUS m' (A + 32) [CB (Z.to_nat (1 * 7176)) body]) ∧ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' (dd_tick d) ∧ mem_inv psegsUS m' ∧ stk psegsUS m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) ∧ rw_cells psegsUS m' RERRNO [C4 errv] ∧ rauxv_ok m' ab ∧ rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) hook_X m1 m') ms3),
      forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      forall (FR' : bvmap 5 word),
      forall (fc' : bv 32),
      forall (m3 : mem),
      forall (A1 : Z),
      forall (BRK3 : Malloc.c_brk (Malloc.s_ctx (ps_m pst3)) ≠ Malloc.BrkUntried),
      forall (FRM3 : frm0 fc'),
      forall (SO3 : ps_so pst3 = ps_so st),
      forall (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 48) hook_X m1 m3),
      forall (RA1 : 0 < A1),
      forall (RA2 : A1 mod 16 = 0),
      forall (RA3 : 0 <= 32 + 1 * 7176),
      forall (RA4 : A1 + (32 + 1 * 7176) <= ATOP),
      forall (t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z : word),
      forall (m3z : mem),
      forall (MUz : munch [(A1 + 32, A1 + 32 + 7176)] m3 m3z),
      forall (WMz : wmono psegsUS m3 m3z),
      forall (MI3 : mem_inv psegsUS m3z),
      forall (body1 : list byte),
      forall (RPm : rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m3 m3z),
      forall (ST3 : stk psegsUS m3z lo (bv_unsigned sp - 48)),
      forall (HP3 : RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m3z),
      forall (AEF3 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m3z (dd_tick d)),
      forall (ERR3 : rw_cells psegsUS m3z RERRNO [C4 errv]),
      forall (AUX3 : rauxv_ok m3z ab),
      forall (t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' : word),
      forall (FR'' : bvmap 5 word),
      forall (fc'' : bv 32),
      forall (m4 : mem),
      forall (FRM4 : frm0 fc''),
      forall (HP4 : RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m4),
      forall (AEF4 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m4 (dd_tick (dd_tick d))),
      forall (MI4 : mem_inv psegsUS m4),
      forall (ST4 : stk psegsUS m4 lo (bv_unsigned sp - 48)),
      forall (ERR4 : rw_cells psegsUS m4 RERRNO [C4 errv]),
      forall (AUX4 : rauxv_ok m4 ab),
      forall (RP4 : rpres ((q1, A1, req_fa 1 7176) :: LB ++ LBL) (bv_unsigned sp - 48) hook_X m3z m4),
      forall (ZS4 : rw_cells psegsUS m4 src (zs_cells z0 S (addr! AddrUS.f_fa_zalloc_hook) (addr! AddrUS.f_fa_zfree_hook) opq z1)),
      forall (DST4 : rw_cells psegsUS m4 dst [CB 112 dj]),
      forall (FR4 : rw_cells psegsUS m4 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
      forall (pst4 : PState),
      forall (t0''' t1''' t2''' a0''' a1''' a2''' a3''' a4''' a5''' a6''' a7''' t3''' t4''' t5''' t6''' : word),
      forall (m6 : mem),
      forall (HP6 : RHEAP pst4 (LB ++ LBL) m6),
      forall (SO6 : ps_so pst4 = ps_so pst3),
      forall (MI6 : mem_inv psegsUS m6),
      forall (ST6 : stk psegsUS m6 lo (bv_unsigned sp - 48)),
      forall (ERR6 : rw_cells psegsUS m6 RERRNO [C4 errv]),
      forall (AUX6 : rauxv_ok m6 ab),
      forall (RP6 : rpres (LB ++ LBL) (bv_unsigned sp - 48) (λ _ : Z, False) m4 m6),
      forall (BRK6 : BrkKeep.rtried pst4),
      forall (ND4 : List.NoDup (map blk_id ((q1, A1, req_fa 1 7176) :: LB ++ LBL))),
      evt psegsUS (λ ms'0 : machine_state, implM psegsUS ((modify (λ d0 : DS, sd_blocks d0 (blk_remove (Z.to_N (d_alloc_n d)) (d_blocks d0)));;; ret ()) ((), sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2) pst4 (λ (pr0 : () * DS) (s'0 : PState) (ms'1 : machine_state), implM psegsUS ((modify (λ d0 : DS, sd_alloc_n d0 (zg_tick {| zg_tick := zg_tick (@None (Prog.blk * (Z -> Z)), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZD (m32 (d_alloc_n d + 1)); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2; zg_sched32 := zg_sched32 (@None (Prog.blk * (Z -> Z)), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZD (m32 (d_alloc_n d + 1)); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2; zg_cfg := zg_cfg (@None (Prog.blk * (Z -> Z)), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZD (m32 (d_alloc_n d + 1)); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2; zg_log := ZF (Z.to_N (d_alloc_n d)) :: zg_log (@None (Prog.blk * (Z -> Z)), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZD (m32 (d_alloc_n d + 1)); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2 |}));;; ret (None, Z_MEM_ERROR)) pr0.2) s'0 (λ (r : option inflate_state * Z * DS) (st' : PState) (ms'2 : machine_state), let '(os, rcv, d') := r in ∃ (t0'0 t1'0 t2'0 a1 a2'0 a3'0 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), ms'2 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3'0) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2'0) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 rcv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegsUS) ∧ Malloc.c_brk (Malloc.s_ctx (ps_m st')) ≠ Malloc.BrkUntried ∧ frm0 fc'0 ∧ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') ∧ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 2 ∧ (∀ b : N, In b (map fst nb) → d_alloc_n d <= Z.of_N b < d_alloc_n d') ∧ List.NoDup (map fst nb) ∧ LibBlkMap.lbl_rel nb NL ∧ RHEAP st' (LB ++ NL ++ LBL) m' ∧ ps_so st' = ps_so st ∧ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d' ∧ mem_inv psegsUS m' ∧ stk psegsUS m' lo (bv_unsigned sp) ∧ rw_cells psegsUS m' RERRNO [C4 errv] ∧ rauxv_ok m' ab ∧ - ((addr! (2^31))) <= rcv < (addr! (2^31)) ∧ match os with | Some s'1 => rcv = Z_OK ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ Permutation.Permutation (map fst nb) (inf_blks s'1) ∧ (∃ (b : N) (ow : option N) (A : arr), s'1 = iset_window (iset_window_blk (iset_self_blk s b) ow) A ∧ arr_len A = match ow with | Some _ => 2 ^ wbits | None => arr_len (is_window s) end ∧ ∀ i : Z, 0 <= i < whave → arr_get A i = arr_get (is_window s) i) ∧ ∃ (blkS : block) (NS W' : Z), LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk s'1) = Some blkS ∧ NS = blk_addr blkS + 32 ∧ In blkS NL ∧ NS + 7176 <= blk_addr blkS + blk_size blkS ∧ match is_window_blk s'1 with | Some bw => ∃ blkW : block, LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW ∧ W' = blk_addr blkW + 32 ∧ In blkW NL ∧ W' + 2 ^ wbits <= blk_addr blkW + blk_size blkW | None => W' = 0 end ∧ (W' = 0 ↔ win = 0) ∧ (dst + 112 <= NS ∨ NS + 7176 <= dst) ∧ (W' ≠ 0 → (dst + 112 <= W' ∨ W' + 2 ^ wbits <= dst) ∧ (NS + 7176 <= W' ∨ W' + 2 ^ wbits <= NS)) ∧ rw_cells psegsUS m' NS (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4 (NS + (nx - S)) b5) ∧ rw_cells psegsUS m' dst (zs_cells z0 NS (addr! AddrUS.f_fa_zalloc_hook) (addr! AddrUS.f_fa_zfree_hook) opq z1) ∧ (W' ≠ 0 → ∃ wb' : list byte, rw_cells psegsUS m' W' [CB (Z.to_nat (2 ^ wbits)) wb'] ∧ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb) | None => rcv ≠ Z_OK ∧ nb = [] ∧ NL = [] ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ ∃ dj' : list byte, rw_cells psegsUS m' dst [CB 112 dj'] end) ms'1) ms'0) (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0xe4))) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0''' t1''' t2''' (Z_to_bv 64 (A1 + 32)) (Z_to_bv 64 S) a0''' a1''' a2''' a3''' a4''' a5''' a6''' a7''' (Z_to_bv 64 dst) z64 (Z_to_bv 64 src) s5 s6 s7 s8 s9 s10 s11 t3''' t4''' t5''' t6''') FR'' (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0xe4))) fc'' None m6 (seg_rom psegsUS)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS BRK SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN ZSB ISB DSB DISJ MU WM ST junk CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 GB2 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 A1 BRK3 FRM3 SO3 RP3 RA1 RA2 RA3 RA4 t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MI3 body1 RPm ST3 HP3 AEF3 ERR3 AUX3 t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' FR'' fc'' m4 FRM4 HP4 AEF4 MI4 ST4 ERR4 AUX4 RP4 ZS4 DST4 FR4 pst4 t0''' t1''' t2''' a0''' a1''' a2''' a3''' a4''' a5''' a6''' a7''' t3''' t4''' t5''' t6''' m6 HP6 SO6 MI6 ST6 ERR6 AUX6 RP6 BRK6 ND4.
    pose proof (@ATOP_lo rc) as AL.
              
             apply evt_done. apply implM_modify_seq. apply implMD_ret.
             match type of FR4 with rw_cells _ _ ?A ?cs =>
               assert (FR6 : rw_cells psegsUS m6 A cs)
                 by (eapply rpres_rw_cells; [exact RP6| exact FR4| left; dlia| simpl_sizes; intros a Ha []])
             end.
             assert (DST6 : rw_cells psegsUS m6 dst [CB 112 dj])
               by (eapply rpres_rw_cells_n; [reflexivity| exact RP6| exact DST4
                   | eapply rclient_range_mono; [| exact DSTR]; dlia| intros a Ha []]).
              
             match type of AEF4 with aef_cells _ _ _ _ ?dd4 =>
               assert (AEF6 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m6 dd4)
             end.
             { destruct AEF4 as (AR4 & NC4 & EL4 & (rest4 & RL4 & EXT4)).
               unfold PAEF_BLOCK, PAEF_EXT in AR4, NC4, EL4, EXT4.
               unfold aef_cells, PAEF_BLOCK, PAEF_EXT.
               split; [eapply rpres_rw_cells; [exact RP6| exact AR4| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; dlia
                                               | intros a Ha []]|].
               split; [eapply rpres_rw_cells; [exact RP6| exact NC4| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; dlia
                                               | intros a Ha []]|].
               split; [eapply rpres_rw_cells; [exact RP6| exact EL4| right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; dlia
                                               | intros a Ha []]|].
               exists rest4. split; [exact RL4|].
               eapply (rpres_rw_cells_n _ _ _ _ _ _ _ 4096); [reflexivity| exact RP6| exact EXT4
                   | right; left; unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP; cbn; dlia| intros a Ha []]. }
             clear FR4 DST4 AEF4.
             assert (DA : dst + 112 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= dst)
               by (unfold hide in DISJ; destruct DISJ as (_ & _ & DSTB & _); dlia).
              
             zstep. zstep. first [br_f_by BA ltac:(apply BA; apply land7_mod8; dlia); try clear BA | idtac].
             zstep. zstep. zstep. zstep.
             eapply copy_fail_tail with (SP := bv_unsigned sp) (lo := lo) (dj := dj) (rc := -4);
               [exact ST6| exact MI6| dlia| dlia| exact FR6| exact DST6| dlia| dlia| exact DA|].
             intros m' dj' MUf WMf MIf STf DSTf.
             rewrite Z_to_bv_bv_unsigned.
             assert (SUBd : sub_fp [(dst + 56, dst + 64)] [(dst, dst + 112)]) by (intros x; cbn [outside fst snd]; dlia).
             pose proof (munch_weaken _ _ _ _ SUBd MUf) as MUd.
             destruct (dst_munch_keeps _ _ _ _ _ _ _ (bv_unsigned sp) _ HP6 AEF6 ERR6 AUX6 MUd WMf DSTR ltac:(dlia) DSTX ltac:(dlia) DSTA)
               as (HPz & AEFz & ERRz & AUXz & RPz).
             apply implM_modify_ret'. apply evt_done.
              
             destruct AEFz as (ARz & NCz & ELz & (restz & RLz & EXTz)). unfold dd_tick in *.
             do 17 eexists. exists (@nil (N * (bptr * Z))), (@nil block).
             split; [reflexivity|]. split; [exact BRK6|]. split; [exact FRM4|].
             split; [cbn [zg_tick app]; rewrite ?d_blocks_sd; cbn [blk_remove]; rewrite N.eqb_refl;
                     rewrite ?sd_blocks_sd_blocks, ?d_alloc_n_sd; reflexivity|].
             split; [rewrite d_alloc_n_sd; cbn [zg_tick]; rewrite (m32_small (d_alloc_n d + 1)) by dlia; rewrite m32_small by dlia; cbn [fst snd zg_tick]; dlia|].
             split; [intros b []|]. split; [constructor|].
             split; [exact I|].
             split; [cbn [app]; exact HPz|].
             split; [rewrite SO6; exact SO3|].
             split.
             { unfold aef_cells. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n sd_blocks zg_tick].
               split; [exact ARz|]. split; [exact NCz|]. split; [exact ELz|]. exists restz. split; [exact RLz| exact EXTz]. }
             split; [exact MIf|]. split; [exact STf|]. split; [exact ERRz|]. split; [exact AUXz|].
             split; [unfold Z_MEM_ERROR; dlia|].
             split; [unfold Z_MEM_ERROR, Z_OK; dlia|]. split; [reflexivity|]. split; [reflexivity|].
             split; [| exists dj'; exact DSTf].
             eapply rpres_trans.
             { eapply (USpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo);
                 [exact HP| exact MU| exact WM| constructor; [right; cbn [fst snd]; split; dlia| constructor]| exact ATL| dlia]. }
             eapply rpres_trans.
             { eapply rpres_weaken; [exact RP3| dlia| auto| intros a Ha; right; exact Ha]. }
             eapply rpres_trans; [exact RPm|].
             eapply rpres_trans.
             { eapply rpres_weaken; [exact RP4| dlia| intros b Hb; right; exact Hb| intros a Ha; right; exact Ha]. }
             eapply rpres_trans; [| exact RPz].
             eapply rpres_weaken; [exact RP6| dlia| auto| intros a []].
  Qed.

  

  

  Lemma copy_walkU23_p3b :
      forall (d : DS),
      forall (st : PState),
      forall (LB LBL : list block),
      forall (m : mem),
      forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo ab : Z),
      forall (errv : word),
      forall (s : inflate_state),
      forall (src dst S win : Z),
      forall (z0 z1 dj b1 b2 b2' b3 b4 b5 wb : list byte),
      forall (opq mode wbits whave lc dc nx : Z),
      forall (HP : RHEAP st (LB ++ LBL) m),
      forall (LBL0 : lbl_rel (d_blocks d) LBL),
      forall (m1 : mem),
      forall (AR : rw_cells psegsUS m1 (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)]),
      forall (NC : rw_cells psegsUS m1 ((addr! PAEF_BLOCK) + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))]),
      forall (EL : rw_cells psegsUS m1 ((addr! PAEF_BLOCK) + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))]),
      forall (rest : list byte),
      forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
      forall (EXT : rw_cells psegsUS m1 (addr! PAEF_EXT) [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]),
      forall (ERR : rw_cells psegsUS m1 (addr! RERRNO) [C4 errv]),
      forall (AUX : rauxv_ok m ab),
      forall (MI : mem_inv psegsUS m1),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (FRM : frm0 fc),
      forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
      forall (AN0 : 0 <= d_alloc_n d),
      forall (AN1 : d_alloc_n d + 2 < 2 ^ 31),
      forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
      forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
      forall (BRK : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried),
      forall (SRC0 : 0 < src),
      forall (SRCH : src + 112 <= 2 ^ 47),
      forall (SRC8 : src mod 8 = 0),
      forall (SRCR : rclient_range (LB ++ LBL) (bv_unsigned sp) src 112),
      forall (SRCX : no_hookX src 112),
      forall (S0 : 0 < S),
      forall (SH47 : S + 7176 <= 2 ^ 47),
      forall (S8 : S mod 8 = 0),
      forall (SR : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176),
      forall (SX : no_hookX S 7176),
      forall (MD : 0 <= mode < 2 ^ 31),
      forall (WBR : 0 <= wbits < 2 ^ 32),
      forall (NX : codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH),
      forall (LCR : 0 <= lc < 2 ^ 64),
      forall (DCR : 0 <= dc < 2 ^ 64),
      forall (WIN0 : 0 <= win),
      forall (DST0 : 0 < dst),
      forall (DSTH : dst + 112 <= 2 ^ 47),
      forall (DST8 : dst mod 8 = 0),
      forall (DSTR : rclient_range (LB ++ LBL) (bv_unsigned sp) dst 112),
      forall (DSTX : no_libX dst 112),
      forall (DSTA : dst + 112 <= ab),
      forall (DJ3 : win ≠ 0 → dst + 112 <= win ∨ win + 2 ^ wbits <= dst),
      forall (HMD : is_mode s = mode),
      forall (HWB : is_wbits s = wbits),
      forall (HWH : is_whave s = whave),
      forall (wbk : Prog.blk),
      forall (HIWB : is_window_blk s = Some wbk),
      forall (HWIN : win = 0 ↔ Some wbk = None),
      forall (LDh : hide (in_codes S lc ↔ in_codes S dc)),
      forall (ZSB : 0 <= src ∧ src + 112 <= 2 ^ 64),
      forall (ISB : 0 <= S ∧ S + 7176 <= 2 ^ 64),
      forall (DSB : 0 <= dst ∧ dst + 112 <= 2 ^ 64),
      forall (DISJ : hide ((bv_unsigned sp <= src ∨ src + 112 <= ATOP) ∧ (bv_unsigned sp <= S ∨ S + 7176 <= ATOP) ∧ (bv_unsigned sp <= dst ∨ dst + 112 <= ATOP) ∧ (dst + 112 <= src ∨ src + 112 <= dst) ∧ (dst + 112 <= S ∨ S + 7176 <= dst))),
      forall (MU : munch [(bv_unsigned sp + -48, bv_unsigned sp)] m m1),
      forall (WM : wmono psegsUS m m1),
      forall (ST : stk psegsUS m1 lo (bv_unsigned sp + -48)),
      forall (junk : list byte),
      forall (CHK : 16180 <= mode <= 16211),
      forall (B0 : 16180 <= mode),
      forall (B1 : mode <= 16211),
      forall (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp - 48),
      forall (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc lo ab),
      forall (GB1 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
      forall (WNZ : win ≠ 0),
      forall (WB15 : 0 <= wbits <= 23),
      forall (WINH : win + 2 ^ wbits <= 2 ^ 47),
      forall (WRANGE : rclient_range (LB ++ LBL) (bv_unsigned sp) win (2 ^ wbits)),
      forall (WNX : no_hookX win (2 ^ wbits)),
      forall (WHV : 0 <= whave <= 2 ^ wbits),
      forall (PW1 : 0 < 2 ^ wbits),
      forall (PW2 : 2 ^ wbits <= 2 ^ 23),
      forall (GB2 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (m32 (d_alloc_n d + 1)) = true),
      forall (q1 : bptr),
      forall (pst3 : PState),
      forall (ms3 : machine_state),
      forall (HR : evt psegsUS (λ ms'' : machine_state, ∃ (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' s0 (Z_to_bv 64 S) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 dst) (Z_to_bv 64 7176) (Z_to_bv 64 src) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c)))) fc' None m' (seg_rom psegsUS) ∧ Malloc.c_brk (Malloc.s_ctx (ps_m pst3)) <> Malloc.BrkUntried ∧ frm0 fc' ∧ RHEAP pst3 ((q1, A, req_fa 1 7176) :: LB ++ LBL) m' ∧ ps_so pst3 = ps_so st ∧ rw_cells psegsUS m' A [C8 (Z_to_bv 64 (1 * 7176))] ∧ (∃ body : list byte, rw_cells psegsUS m' (A + 32) [CB (Z.to_nat (1 * 7176)) body]) ∧ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' (dd_tick d) ∧ mem_inv psegsUS m' ∧ stk psegsUS m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) ∧ rw_cells psegsUS m' RERRNO [C4 errv] ∧ rauxv_ok m' ab ∧ rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) hook_X m1 m') ms3),
      forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      forall (FR' : bvmap 5 word),
      forall (fc' : bv 32),
      forall (m3 : mem),
      forall (A1 : Z),
      forall (BRK3 : Malloc.c_brk (Malloc.s_ctx (ps_m pst3)) <> Malloc.BrkUntried),
      forall (FRM3 : frm0 fc'),
      forall (SO3 : ps_so pst3 = ps_so st),
      forall (HDR1 : rw_cells psegsUS m3 A1 [C8 (Z_to_bv 64 (1 * 7176))]),
      forall (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 48) hook_X m1 m3),
      forall (RA1 : 0 < A1),
      forall (RA2 : A1 mod 16 = 0),
      forall (RA3 : 0 <= 32 + 1 * 7176),
      forall (RA4 : A1 + (32 + 1 * 7176) <= ATOP),
      forall (RAh : hide (A1 + (32 + 1 * 7176) <= (addr! AddrUS.img_lo) ∨ (addr! AddrUS.img_hi) <= A1)),
      forall (t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z : word),
      forall (m3z : mem),
      forall (MUz : munch [(A1 + 32, A1 + 32 + 7176)] m3 m3z),
      forall (WMz : wmono psegsUS m3 m3z),
      forall (MI3 : mem_inv psegsUS m3z),
      forall (body1 : list byte),
      forall (BODY1 : rw_cells psegsUS m3z (A1 + 32) [CB (Z.to_nat 7176) body1]),
      forall (RPm : rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m3 m3z),
      forall (ZS3 : rw_cells psegsUS m3z src (zs_cells z0 S (addr! AddrUS.f_fa_zalloc_hook) (addr! AddrUS.f_fa_zfree_hook) opq z1)),
      forall (IS3 : rw_cells psegsUS m3z S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5)),
      forall (DST3 : rw_cells psegsUS m3z dst [CB 112 dj]),
      forall (FR1 : rw_cells psegsUS m3z (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
      forall (ST3 : stk psegsUS m3z lo (bv_unsigned sp - 48)),
      forall (HP3 : RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m3z),
      forall (AEF3 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m3z (dd_tick d)),
      forall (ERR3 : rw_cells psegsUS m3z RERRNO [C4 errv]),
      forall (AUX3 : rauxv_ok m3z ab),
      forall (ZZF3 : rw_cells psegsUS m3z (src + 72) [C8 (Z_to_bv 64 (addr! AddrUS.f_fa_zfree_hook))]),
      evt psegsUS (λ ms' : machine_state, implM psegsUS (liftP (raw_free q1) (sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2))) pst3 (λ (pr : () * DS) (s' : PState) (ms'0 : machine_state), implM psegsUS ((modify (λ d0 : DS, sd_blocks d0 (blk_remove (Z.to_N (d_alloc_n d)) (d_blocks d0)));;; ret ()) pr.2) s' (λ (pr0 : () * DS) (s'0 : PState) (ms'1 : machine_state), implM psegsUS ((modify (λ d0 : DS, sd_alloc_n d0 (zg_tick {| zg_tick := zg_tick (@None (Prog.blk * (Z -> Z)), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZD (m32 (d_alloc_n d + 1)); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2; zg_sched32 := zg_sched32 (@None (Prog.blk * (Z -> Z)), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZD (m32 (d_alloc_n d + 1)); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2; zg_cfg := zg_cfg (@None (Prog.blk * (Z -> Z)), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZD (m32 (d_alloc_n d + 1)); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2; zg_log := ZF (Z.to_N (d_alloc_n d)) :: zg_log (@None (Prog.blk * (Z -> Z)), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZD (m32 (d_alloc_n d + 1)); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2 |}));;; ret (None, Z_MEM_ERROR)) pr0.2) s'0 (λ (r : option inflate_state * Z * DS) (st' : PState) (ms'2 : machine_state), let '(os, rcv, d') := r in ∃ (t0'0 t1'0 t2'0 a1 a2'0 a3'0 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), ms'2 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3'0) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2'0) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 rcv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegsUS) ∧ Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried ∧ frm0 fc'0 ∧ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') ∧ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 2 ∧ (∀ b : N, In b (map fst nb) → d_alloc_n d <= Z.of_N b < d_alloc_n d') ∧ List.NoDup (map fst nb) ∧ lbl_rel nb NL ∧ RHEAP st' (LB ++ NL ++ LBL) m' ∧ ps_so st' = ps_so st ∧ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d' ∧ mem_inv psegsUS m' ∧ stk psegsUS m' lo (bv_unsigned sp) ∧ rw_cells psegsUS m' RERRNO [C4 errv] ∧ rauxv_ok m' ab ∧ - ((addr! (2^31))) <= rcv < (addr! (2^31)) ∧ match os with | Some s'1 => rcv = Z_OK ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ Permutation.Permutation (map fst nb) (inf_blks s'1) ∧ (∃ (b : N) (ow : option N) (A : arr), s'1 = iset_window (iset_window_blk (iset_self_blk s b) ow) A ∧ arr_len A = match ow with | Some _ => 2 ^ wbits | None => arr_len (is_window s) end ∧ ∀ i : Z, 0 <= i < whave → arr_get A i = arr_get (is_window s) i) ∧ ∃ (blkS : block) (NS W' : Z), bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk s'1) = Some blkS ∧ NS = blk_addr blkS + 32 ∧ In blkS NL ∧ NS + 7176 <= blk_addr blkS + blk_size blkS ∧ match is_window_blk s'1 with | Some bw => ∃ blkW : block, bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW ∧ W' = blk_addr blkW + 32 ∧ In blkW NL ∧ W' + 2 ^ wbits <= blk_addr blkW + blk_size blkW | None => W' = 0 end ∧ (W' = 0 ↔ win = 0) ∧ (dst + 112 <= NS ∨ NS + 7176 <= dst) ∧ (W' ≠ 0 → (dst + 112 <= W' ∨ W' + 2 ^ wbits <= dst) ∧ (NS + 7176 <= W' ∨ W' + 2 ^ wbits <= NS)) ∧ rw_cells psegsUS m' NS (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4 (NS + (nx - S)) b5) ∧ rw_cells psegsUS m' dst (zs_cells z0 NS (addr! AddrUS.f_fa_zalloc_hook) (addr! AddrUS.f_fa_zfree_hook) opq z1) ∧ (W' ≠ 0 → ∃ wb' : list byte, rw_cells psegsUS m' W' [CB (Z.to_nat (2 ^ wbits)) wb'] ∧ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb) | None => rcv ≠ Z_OK ∧ nb = [] ∧ NL = [] ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ ∃ dj' : list byte, rw_cells psegsUS m' dst [CB 112 dj'] end) ms'1) ms'0) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6z) TEmpty) (Some a5z) TEmpty) (Some t2z) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some (Z_to_bv 64 7176)) TEmpty) (Some (Z_to_bv 64 (2 ^ wbits))) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0xcc)))) (TNode (TNode (TNode TEmpty (Some a7z) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0z) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (addr! AddrUS.f_fa_zalloc_hook))) (TNode TEmpty (Some t4z) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6z) TEmpty) (Some (Z_to_bv 64 (A1 + 32))) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some (Z_to_bv 64 src)) TEmpty) (Some (Z_to_bv 64 1)) (TNode TEmpty (Some t3z) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -48))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 dst)) TEmpty) (Some (Z_to_bv 64 opq)) (TNode TEmpty (Some s10) TEmpty)) (Some t1z) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4z) (TNode TEmpty (Some t5z) TEmpty))))) FR' (Z_to_bv 64 (addr! AddrUS.f_fa_zalloc_hook)) fc' None m3z (seg_rom psegsUS)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS BRK SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh ZSB ISB DSB DISJ MU WM ST junk CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 GB2 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 A1 BRK3 FRM3 SO3 HDR1 RP3 RA1 RA2 RA3 RA4 RAh t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MI3 body1 BODY1 RPm ZS3 IS3 DST3 FR1 ST3 HP3 AEF3 ERR3 AUX3 ZZF3.
    pose proof (@ATOP_lo rc) as AL.
             eapply evt_cut.
             { pose proof ZAD as ZAD2. unfold zalloc_hook_denied in ZAD2. eapply ZAD2 with (dd := dd_tick d) (LB := (q1, A1, req_fa 1 7176) :: LB ++ LBL) (lo := lo) (ab := ab) (errv := errv)
                 (items := 2^wbits) (size := 1); [| dlia| dlia| unfold HOOK_HDR; dlia| exact GB2].
               unfold hook_preR. rewrite USP.
               split; [exact HP3|]. split; [exact AEF3|]. split; [exact ERR3|]. split; [exact AUX3|]. split; [exact MI3|].
               split; [exact ST3|]. split; [exact ATL|]. split; [unfold HOOK_STACK_U; dlia|]. split; [dlia|]. split; [exact AB|].
               split; [dlia|]. split; [exact TP|]. split; [reflexivity|]. split; [exact FRM3|].
               split; [exact SCH|]. split; [unfold dd_tick; rewrite d_alloc_n_sd; rewrite m32_small by dlia; dlia|].
               split; [unfold dd_tick; rewrite d_alloc_n_sd; rewrite m32_small by dlia; dlia|]. exact CFG. }
             cbv beta. intros ms5 (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & FR'' & fc''
                                   & m4 & E5 & FRM4 & HP4 & AEF4 & MI4 & ST4 & ERR4 & AUX4 & RP4).
             subst ms5. rewrite USP in RP4, ST4.
             replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0xcc)))) with (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0xcc)))
               by (symmetry; apply ret_pc_even; [dlia| reflexivity]).
              
             assert (ZS4 : rw_cells psegsUS m4 src (zs_cells z0 S AddrUS.f_fa_zalloc_hook AddrUS.f_fa_zfree_hook opq z1))
               by (eapply rpres_rw_cells_n; [apply zs_cells_size| exact RP4| exact ZS3
                   | apply rclient_range_cons; eapply rclient_range_mono; [| exact SRCR]; dlia| exact SRCX]).
             assert (DST4 : rw_cells psegsUS m4 dst [CB 112 dj])
               by (eapply rpres_rw_cells_n; [reflexivity| exact RP4| exact DST3
                   | apply rclient_range_cons; eapply rclient_range_mono; [| exact DSTR]; dlia
                   | intros a Ha HX; apply (DSTX a Ha); left; exact HX]).
             match type of FR1 with rw_cells _ _ ?A ?cs =>
               assert (FR4 : rw_cells psegsUS m4 A cs)
                 by (eapply rpres_rw_cells; [exact RP4| exact FR1| left; dlia| simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; dlia])
             end.
             clear ZS3 IS3 DST3 FR1 BODY1 HDR1 ZZF3.
             pose proof ZS4 as ZS4'. apply zs_cells_split in ZS4'. destruct ZS4' as (_ & _ & _ & ZZF4 & ZOP4 & _).
              
             zstep. zstep. bf BG4. zstep. zstep. zstep. zstep.
             clear ZZF4 ZOP4.
              
             apply evt_done.
             eapply implMD_liftP.
             { eapply (BrkKeep.c_brk_keep_implM _ _ _ _ _ (BKF q1)); [| exact BRK3].
               eapply ZFR with (LB := (q1, A1, req_fa 1 7176) :: LB ++ LBL) (p := q1) (A := A1) (n := req_fa 1 7176) (lo := lo) (ab := ab)
                 (errv := errv);
                 [exact HP4| left; reflexivity| exact ERR4| exact AUX4| exact MI4| rewrite USP; exact ST4| exact ATL
                 | rewrite USP; unfold HOOK_STACK_U; dlia| rewrite USP; dlia| exact AB| exact TP]. }
             cbv beta. intros [] pst4 ms6
               ((t0''' & t1''' & t2''' & a0''' & a1''' & a2''' & a3''' & a4''' & a5''' & a6''' & a7''' & t3''' & t4''' & t5''' & t6''' & m6
                & E7 & HP6 & SO6 & MI6 & ST6 & ERR6 & AUX6 & RP6) & BRK6).
             subst ms6. rewrite USP in RP6, ST6.
             replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0xe4)))) with (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0xe4)))
               by (symmetry; apply ret_pc_even; [dlia| reflexivity]).
             pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP4) as ND4.
             change q1 with (blk_id (q1, A1, req_fa 1 7176)) in HP6, RP6.
             rewrite (lb_remove_head' _ _ ND4) in HP6, RP6.
             exact (copy_walkU23_p3c d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS BRK SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN ZSB ISB DSB DISJ MU WM ST junk CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 GB2 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 A1 BRK3 FRM3 SO3 RP3 RA1 RA2 RA3 RA4 t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MI3 body1 RPm ST3 HP3 AEF3 ERR3 AUX3 t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' FR'' fc'' m4 FRM4 HP4 AEF4 MI4 ST4 ERR4 AUX4 RP4 ZS4 DST4 FR4 pst4 t0''' t1''' t2''' a0''' a1''' a2''' a3''' a4''' a5''' a6''' a7''' t3''' t4''' t5''' t6''' m6 HP6 SO6 MI6 ST6 ERR6 AUX6 RP6 BRK6 ND4).
  Qed.

   
  Lemma copy_walkU23_p3m :
      forall (d : DS),
      forall (st : PState),
      forall (LB LBL : list block),
      forall (m : mem),
      forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo ab : Z),
      forall (errv : word),
      forall (s : inflate_state),
      forall (src dst S win : Z),
      forall (z0 z1 dj b1 b2 b2' b3 b4 b5 wb : list byte),
      forall (opq mode wbits whave lc dc nx : Z),
      forall (HP : RHEAP st (LB ++ LBL) m),
      forall (LBL0 : LibBlkMap.lbl_rel (d_blocks d) LBL),
      forall (m1 : mem),
      forall (AR : rw_cells psegsUS m1 (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)]),
      forall (NC : rw_cells psegsUS m1 ((addr! PAEF_BLOCK) + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))]),
      forall (EL : rw_cells psegsUS m1 ((addr! PAEF_BLOCK) + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))]),
      forall (rest : list byte),
      forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
      forall (EXT : rw_cells psegsUS m1 (addr! PAEF_EXT) [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]),
      forall (ERR : rw_cells psegsUS m1 (addr! RERRNO) [C4 errv]),
      forall (AUX : rauxv_ok m ab),
      forall (MI : mem_inv psegsUS m1),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (FRM : frm0 fc),
      forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
      forall (AN0 : 0 <= d_alloc_n d),
      forall (AN1 : d_alloc_n d + 2 < 2 ^ 31),
      forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
      forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
      forall (BRK : Malloc.c_brk (Malloc.s_ctx (ps_m st)) ≠ Malloc.BrkUntried),
      forall (SRC0 : 0 < src),
      forall (SRCH : src + 112 <= 2 ^ 47),
      forall (SRC8 : src mod 8 = 0),
      forall (SRCR : rclient_range (LB ++ LBL) (bv_unsigned sp) src 112),
      forall (SRCX : no_hookX src 112),
      forall (S0 : 0 < S),
      forall (SH47 : S + 7176 <= 2 ^ 47),
      forall (S8 : S mod 8 = 0),
      forall (SR : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176),
      forall (SX : no_hookX S 7176),
      forall (MD : 0 <= mode < 2 ^ 31),
      forall (WBR : 0 <= wbits < 2 ^ 32),
      forall (NX : codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH),
      forall (LCR : 0 <= lc < 2 ^ 64),
      forall (DCR : 0 <= dc < 2 ^ 64),
      forall (WIN0 : 0 <= win),
      forall (DST0 : 0 < dst),
      forall (DSTH : dst + 112 <= 2 ^ 47),
      forall (DST8 : dst mod 8 = 0),
      forall (DSTR : rclient_range (LB ++ LBL) (bv_unsigned sp) dst 112),
      forall (DSTX : no_libX dst 112),
      forall (DSTA : dst + 112 <= ab),
      forall (DJ3 : win ≠ 0 → dst + 112 <= win ∨ win + 2 ^ wbits <= dst),
      forall (HMD : is_mode s = mode),
      forall (HWB : is_wbits s = wbits),
      forall (HWH : is_whave s = whave),
      forall (wbk : Prog.blk),
      forall (HIWB : is_window_blk s = Some wbk),
      forall (HWIN : win = 0 ↔ Some wbk = None),
      forall (LDh : hide (in_codes S lc ↔ in_codes S dc)),
      forall (ZSB : 0 <= src ∧ src + 112 <= 2 ^ 64),
      forall (ISB : 0 <= S ∧ S + 7176 <= 2 ^ 64),
      forall (DSB : 0 <= dst ∧ dst + 112 <= 2 ^ 64),
      forall (DISJ : hide ((bv_unsigned sp <= src ∨ src + 112 <= ATOP) ∧ (bv_unsigned sp <= S ∨ S + 7176 <= ATOP) ∧ (bv_unsigned sp <= dst ∨ dst + 112 <= ATOP) ∧ (dst + 112 <= src ∨ src + 112 <= dst) ∧ (dst + 112 <= S ∨ S + 7176 <= dst))),
      forall (MU : munch [(bv_unsigned sp + -48, bv_unsigned sp)] m m1),
      forall (WM : wmono psegsUS m m1),
      forall (ST : stk psegsUS m1 lo (bv_unsigned sp + -48)),
      forall (junk : list byte),
      forall (CHK : 16180 <= mode <= 16211),
      forall (B0 : 16180 <= mode),
      forall (B1 : mode <= 16211),
      forall (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp - 48),
      forall (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc lo ab),
      forall (GB1 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
      forall (WNZ : win ≠ 0),
      forall (WB15 : 0 <= wbits <= 23),
      forall (WINH : win + 2 ^ wbits <= 2 ^ 47),
      forall (WRANGE : rclient_range (LB ++ LBL) (bv_unsigned sp) win (2 ^ wbits)),
      forall (WNX : no_hookX win (2 ^ wbits)),
      forall (WHV : 0 <= whave <= 2 ^ wbits),
      forall (PW1 : 0 < 2 ^ wbits),
      forall (PW2 : 2 ^ wbits <= 2 ^ 23),
      forall (GB2 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (m32 (d_alloc_n d + 1)) = true),
      forall (q1 : bptr),
      forall (pst3 : PState),
      forall (ms3 : machine_state),
      forall (HR : evt psegsUS (λ ms'' : machine_state, ∃ (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' s0 (Z_to_bv 64 S) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 dst) (Z_to_bv 64 7176) (Z_to_bv 64 src) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c)))) fc' None m' (seg_rom psegsUS) ∧ Malloc.c_brk (Malloc.s_ctx (ps_m pst3)) ≠ Malloc.BrkUntried ∧ frm0 fc' ∧ RHEAP pst3 ((q1, A, req_fa 1 7176) :: LB ++ LBL) m' ∧ ps_so pst3 = ps_so st ∧ rw_cells psegsUS m' A [C8 (Z_to_bv 64 (1 * 7176))] ∧ (∃ body : list byte, rw_cells psegsUS m' (A + 32) [CB (Z.to_nat (1 * 7176)) body]) ∧ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' (dd_tick d) ∧ mem_inv psegsUS m' ∧ stk psegsUS m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) ∧ rw_cells psegsUS m' RERRNO [C4 errv] ∧ rauxv_ok m' ab ∧ rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) hook_X m1 m') ms3),
      forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      forall (FR' : bvmap 5 word),
      forall (fc' : bv 32),
      forall (m3 : mem),
      forall (A1 : Z),
      forall (BRK3 : Malloc.c_brk (Malloc.s_ctx (ps_m pst3)) ≠ Malloc.BrkUntried),
      forall (FRM3 : frm0 fc'),
      forall (HP3 : RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m3),
      forall (SO3 : ps_so pst3 = ps_so st),
      forall (HDR1 : rw_cells psegsUS m3 A1 [C8 (Z_to_bv 64 (1 * 7176))]),
      forall (body1 : list byte),
      forall (BODY1 : rw_cells psegsUS m3 (A1 + 32) [CB (Z.to_nat (1 * 7176)) body1]),
      forall (AEF3 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m3 (dd_tick d)),
      forall (MI3 : mem_inv psegsUS m3),
      forall (ST3 : stk psegsUS m3 lo (bv_unsigned sp - 48)),
      forall (ERR3 : rw_cells psegsUS m3 RERRNO [C4 errv]),
      forall (AUX3 : rauxv_ok m3 ab),
      forall (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 48) hook_X m1 m3),
      forall (RA1 : 0 < A1),
      forall (RA2 : A1 mod 16 = 0),
      forall (RA3 : 0 <= 32 + 1 * 7176),
      forall (RA4 : A1 + (32 + 1 * 7176) <= ATOP),
      forall (RAh : hide (A1 + (32 + 1 * 7176) <= (addr! AddrUS.img_lo) ∨ (addr! AddrUS.img_hi) <= A1)),
      forall (ZS3 : rw_cells psegsUS m3 src (zs_cells z0 S (addr! AddrUS.f_fa_zalloc_hook) (addr! AddrUS.f_fa_zfree_hook) opq z1)),
      forall (IS3 : rw_cells psegsUS m3 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5)),
      forall (DST3 : rw_cells psegsUS m3 dst [CB 112 dj]),
      forall (FR1 : rw_cells psegsUS m3 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
      forall (FAz : hide ((A1 + (32 + 1 * 7176) <= src ∨ src + 112 <= A1) ∧ (A1 + (32 + 1 * 7176) <= S ∨ S + 7176 <= A1) ∧ (A1 + (32 + 1 * 7176) <= dst ∨ dst + 112 <= A1))),
      forall (RPm0 : ∀ mz : mem, munch [(A1 + 32, A1 + 32 + 7176)] m3 mz → wmono psegsUS m3 mz → rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m3 mz),
      evt psegsUS (λ ms' : machine_state, implM psegsUS (match (Some q1, d).1 with | Some p => modify (λ d0 : DS, sd_blocks d0 ((Z.to_N (d_alloc_n d), (p, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d0));;; d0 <- getD;; match blk_lookup (Z.to_N (d_alloc_n d)) (d_blocks d0) with | Some (p1, _) => liftP (raw_free p1);;; modify (λ d1 : DS, sd_blocks d1 (blk_remove (Z.to_N (d_alloc_n d)) (d_blocks d1)));;; ret () | None => ret () end | None => unrD end (Some q1, d).2) pst3 (λ (pr : () * DS) (s' : PState) (ms'0 : machine_state), implM psegsUS ((modify (λ d0 : DS, sd_alloc_n d0 (zg_tick {| zg_tick := zg_tick (@None (Prog.blk * (Z -> Z)), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZD (m32 (d_alloc_n d + 1)); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2; zg_sched32 := zg_sched32 (@None (Prog.blk * (Z -> Z)), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZD (m32 (d_alloc_n d + 1)); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2; zg_cfg := zg_cfg (@None (Prog.blk * (Z -> Z)), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZD (m32 (d_alloc_n d + 1)); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2; zg_log := ZF (Z.to_N (d_alloc_n d)) :: zg_log (@None (Prog.blk * (Z -> Z)), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZD (m32 (d_alloc_n d + 1)); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2 |}));;; ret (None, Z_MEM_ERROR)) pr.2) s' (λ (r : option inflate_state * Z * DS) (st' : PState) (ms'1 : machine_state), let '(os, rcv, d') := r in ∃ (t0'0 t1'0 t2'0 a1 a2'0 a3'0 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), ms'1 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3'0) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2'0) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 rcv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegsUS) ∧ Malloc.c_brk (Malloc.s_ctx (ps_m st')) ≠ Malloc.BrkUntried ∧ frm0 fc'0 ∧ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') ∧ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 2 ∧ (∀ b : N, In b (map fst nb) → d_alloc_n d <= Z.of_N b < d_alloc_n d') ∧ List.NoDup (map fst nb) ∧ LibBlkMap.lbl_rel nb NL ∧ RHEAP st' (LB ++ NL ++ LBL) m' ∧ ps_so st' = ps_so st ∧ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d' ∧ mem_inv psegsUS m' ∧ stk psegsUS m' lo (bv_unsigned sp) ∧ rw_cells psegsUS m' RERRNO [C4 errv] ∧ rauxv_ok m' ab ∧ - 2 ^ 31 <= rcv < 2 ^ 31 ∧ match os with | Some s'0 => rcv = Z_OK ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ Permutation.Permutation (map fst nb) (inf_blks s'0) ∧ (∃ (b : N) (ow : option N) (A : arr), s'0 = iset_window (iset_window_blk (iset_self_blk s b) ow) A ∧ arr_len A = match ow with | Some _ => 2 ^ wbits | None => arr_len (is_window s) end ∧ ∀ i : Z, 0 <= i < whave → arr_get A i = arr_get (is_window s) i) ∧ ∃ (blkS : block) (NS W' : Z), LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk s'0) = Some blkS ∧ NS = blk_addr blkS + 32 ∧ In blkS NL ∧ NS + 7176 <= blk_addr blkS + blk_size blkS ∧ match is_window_blk s'0 with | Some bw => ∃ blkW : block, LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW ∧ W' = blk_addr blkW + 32 ∧ In blkW NL ∧ W' + 2 ^ wbits <= blk_addr blkW + blk_size blkW | None => W' = 0 end ∧ (W' = 0 ↔ win = 0) ∧ (dst + 112 <= NS ∨ NS + 7176 <= dst) ∧ (W' ≠ 0 → (dst + 112 <= W' ∨ W' + 2 ^ wbits <= dst) ∧ (NS + 7176 <= W' ∨ W' + 2 ^ wbits <= NS)) ∧ rw_cells psegsUS m' NS (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4 (NS + (nx - S)) b5) ∧ rw_cells psegsUS m' dst (zs_cells z0 NS (addr! AddrUS.f_fa_zalloc_hook) (addr! AddrUS.f_fa_zfree_hook) opq z1) ∧ (W' ≠ 0 → ∃ wb' : list byte, rw_cells psegsUS m' W' [CB (Z.to_nat (2 ^ wbits)) wb'] ∧ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb) | None => rcv ≠ Z_OK ∧ nb = [] ∧ NL = [] ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ ∃ dj' : list byte, rw_cells psegsUS m' dst [CB 112 dj'] end) ms'0) ms') (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' s0 (Z_to_bv 64 S) (Z_to_bv 64 (A1 + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 dst) (Z_to_bv 64 7176) (Z_to_bv 64 src) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c))) fc' None m3 (seg_rom psegsUS)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS BRK SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh ZSB ISB DSB DISJ MU WM ST junk CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 GB2 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 A1 BRK3 FRM3 HP3 SO3 HDR1 body1 BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RAh ZS3 IS3 DST3 FR1 FAz RPm0.
    pose proof (@ATOP_lo rc) as AL.
              
             apply evt_done. apply implM_modify_seq. cbn [replayD]. apply implM_getD'. cbv beta.
             rewrite d_blocks_sd. cbn [blk_lookup]. rewrite N.eqb_refl. cbn beta iota.
             apply implMD_bind_cps.
             apply implM_prefix'.
              
             zstep. bf BG1. zstep. zstep. zstep. zstep.
             eapply memset_Z0 with (D := A1 + 32) (n := 7176) (junk := body1); [dlia| dlia| dlia| exact BODY1| exact MI3|].
             intros t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MIz NSZ.
             replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0xa0)))) with (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0xa0)))
               by (symmetry; apply ret_pc_even; [dlia| reflexivity]).
             pose proof (RPm0 _ MUz WMz) as RPm. clear RPm0.
              
             match type of ZS3 with rw_cells _ _ _ ?cs =>
               assert (ZS3z : rw_cells psegsUS m3z src cs)
                 by (unfold hide in FAz; destruct FAz as (F1 & _);
                     eapply rw_cells_transport_n; [apply zs_cells_size| exact ZS3| exact MUz| exact WMz| cbn; dlia])
             end.
             match type of IS3 with rw_cells _ _ _ ?cs =>
               assert (IS3z : rw_cells psegsUS m3z S cs)
                 by (unfold hide in FAz; destruct FAz as (_ & F2 & _);
                     eapply rw_cells_transport_n; [apply is_cells_size| exact IS3| exact MUz| exact WMz| cbn; dlia])
             end.
             assert (DST3z : rw_cells psegsUS m3z dst [CB 112 dj])
               by (unfold hide in FAz; destruct FAz as (_ & _ & F3);
                   eapply rw_cells_transport_n; [reflexivity| exact DST3| exact MUz| exact WMz| cbn; dlia]).
             match type of FR1 with rw_cells _ _ ?A ?cs =>
               assert (FR1z : rw_cells psegsUS m3z A cs)
                 by (eapply rw_cells_transport; [exact FR1| exact MUz| exact WMz| cbn [disjoint_from]; simpl_sizes; dlia])
             end.
             match type of ST3 with stk _ _ ?l ?h =>
               assert (ST3z : stk psegsUS m3z l h)
                 by (eapply stk_transport_disjoint; [exact ST3| exact MUz| exact WMz| cbn [disjoint_from]; dlia])
             end.
             destruct (blk_munch_keeps _ _ _ _ _ _ _ (q1, A1, req_fa 1 7176) _ _ HP3 AEF3 ERR3 AUX3 MUz WMz
                         (or_introl eq_refl) ltac:(unfold req_fa; cbn; dlia) ltac:(unfold req_fa; cbn; dlia) ltac:(dlia))
               as (HP3z & AEF3z & ERR3z & AUX3z).
             clear ZS3 IS3 DST3 FR1 ST3 MI3 HP3 AEF3 ERR3 AUX3 BODY1 FAz.
             rename ZS3z into ZS3, IS3z into IS3, DST3z into DST3, FR1z into FR1, ST3z into ST3, MIz into MI3,
                    HP3z into HP3, AEF3z into AEF3, ERR3z into ERR3, AUX3z into AUX3.
             clear body1. remember (repeat (Z_to_bv 8 0) (Z.to_nat 7176)) as body1 eqn:EB1 in NSZ. clear EB1. rename NSZ into BODY1.
             

             pose proof IS3 as IS3'. apply is_cells_split in IS3'. destruct IS3' as (_ & _ & _ & IWB3 & _ & _ & _ & IWIN3 & _).
             pose proof ZS3 as ZS3'. apply zs_cells_split in ZS3'. destruct ZS3' as (_ & _ & ZZA3 & ZZF3 & ZOP3 & _).
             zstep. zstep. bf BG2.
             zstep. rewrite (Stdio_pure.sx32_small wbits) by dlia. zstep. zstep. bf BG3.
             zstep. zstep. zstep. zstep.
             rewrite (sllw_pow23 wbits) by dlia. zstep. zstep.
             clear IWB3 IWIN3 ZZA3 ZOP3.
              
                 
                exact (copy_walkU23_p3b d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS BRK SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh ZSB ISB DSB DISJ MU WM ST junk CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 GB2 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 A1 BRK3 FRM3 SO3 HDR1 RP3 RA1 RA2 RA3 RA4 RAh t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MI3 body1 BODY1 RPm ZS3 IS3 DST3 FR1 ST3 HP3 AEF3 ERR3 AUX3 ZZF3).
  Qed.

  Lemma copy_walkU23_p3 :
      forall (d : DS),
      forall (st : PState),
      forall (LB LBL : list block),
      forall (m : mem),
      forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo ab : Z),
      forall (errv : word),
      forall (s : inflate_state),
      forall (src dst S win : Z),
      forall (z0 z1 dj b1 b2 b2' b3 b4 b5 wb : list byte),
      forall (opq mode wbits whave lc dc nx : Z),
      forall (HP : RHEAP st (LB ++ LBL) m),
      forall (LBL0 : lbl_rel (d_blocks d) LBL),
      forall (m1 : mem),
      forall (AR : rw_cells psegsUS m1 (PAEF_BLOCK) [C1 (Z_to_bv 8 1)]),
      forall (NC : rw_cells psegsUS m1 ((PAEF_BLOCK) + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))]),
      forall (EL : rw_cells psegsUS m1 ((PAEF_BLOCK) + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))]),
      forall (rest : list byte),
      forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
      forall (EXT : rw_cells psegsUS m1 (PAEF_EXT) [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]),
      forall (ERR : rw_cells psegsUS m1 (RERRNO) [C4 errv]),
      forall (AUX : rauxv_ok m ab),
      forall (MI : mem_inv psegsUS m1),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (FRM : frm0 fc),
      forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
      forall (AN0 : 0 <= d_alloc_n d),
      forall (AN1 : d_alloc_n d + 2 < 2 ^ 31),
      forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
      forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
      forall (BRK : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried),
      forall (SRC0 : 0 < src),
      forall (SRCH : src + 112 <= 2 ^ 47),
      forall (SRC8 : src mod 8 = 0),
      forall (SRCR : rclient_range (LB ++ LBL) (bv_unsigned sp) src 112),
      forall (SRCX : no_hookX src 112),
      forall (S0 : 0 < S),
      forall (SH47 : S + 7176 <= 2 ^ 47),
      forall (S8 : S mod 8 = 0),
      forall (SR : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176),
      forall (SX : no_hookX S 7176),
      forall (MD : 0 <= mode < 2 ^ 31),
      forall (WBR : 0 <= wbits < 2 ^ 32),
      forall (NX : codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH),
      forall (LCR : 0 <= lc < 2 ^ 64),
      forall (DCR : 0 <= dc < 2 ^ 64),
      forall (WIN0 : 0 <= win),
      forall (DST0 : 0 < dst),
      forall (DSTH : dst + 112 <= 2 ^ 47),
      forall (DST8 : dst mod 8 = 0),
      forall (DSTR : rclient_range (LB ++ LBL) (bv_unsigned sp) dst 112),
      forall (DSTX : no_libX dst 112),
      forall (DSTA : dst + 112 <= ab),
      forall (DJ3 : win ≠ 0 → dst + 112 <= win ∨ win + 2 ^ wbits <= dst),
      forall (HMD : is_mode s = mode),
      forall (HWB : is_wbits s = wbits),
      forall (HWH : is_whave s = whave),
      forall (wbk : Prog.blk),
      forall (HIWB : is_window_blk s = Some wbk),
      forall (HWIN : win = 0 ↔ Some wbk = None),
      forall (LDh : hide (in_codes S lc ↔ in_codes S dc)),
      forall (ZSB : 0 <= src ∧ src + 112 <= 2 ^ 64),
      forall (ISB : 0 <= S ∧ S + 7176 <= 2 ^ 64),
      forall (DSB : 0 <= dst ∧ dst + 112 <= 2 ^ 64),
      forall (DISJ : hide ((bv_unsigned sp <= src ∨ src + 112 <= ATOP) ∧ (bv_unsigned sp <= S ∨ S + 7176 <= ATOP) ∧ (bv_unsigned sp <= dst ∨ dst + 112 <= ATOP) ∧ (dst + 112 <= src ∨ src + 112 <= dst) ∧ (dst + 112 <= S ∨ S + 7176 <= dst))),
      forall (ZSh : hide (rw_cells psegsUS m src (zs_cells z0 S (AddrUS.f_fa_zalloc_hook) (AddrUS.f_fa_zfree_hook) opq z1))),
      forall (ISh : hide (rw_cells psegsUS m S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))),
      forall (DSTh : hide (rw_cells psegsUS m dst [CB 112 dj])),
      forall (MU : munch [(bv_unsigned sp + -48, bv_unsigned sp)] m m1),
      forall (WM : wmono psegsUS m m1),
      forall (ST : stk psegsUS m1 lo (bv_unsigned sp + -48)),
      forall (junk : list byte),
      forall (FR0 : rw_cells psegsUS m1 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
      forall (ZS : rw_cells psegsUS m1 src (zs_cells z0 S (AddrUS.f_fa_zalloc_hook) (AddrUS.f_fa_zfree_hook) opq z1)),
      forall (IS : rw_cells psegsUS m1 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5)),
      forall (DST : rw_cells psegsUS m1 dst [CB 112 dj]),
      forall (Z0 : rw_cells psegsUS m1 src [CB 56 z0]),
      forall (ZST : rw_cells psegsUS m1 (src + 56) [C8 (Z_to_bv 64 S)]),
      forall (ZZA : rw_cells psegsUS m1 (src + 64) [C8 (Z_to_bv 64 (AddrUS.f_fa_zalloc_hook))]),
      forall (ZZF : rw_cells psegsUS m1 (src + 72) [C8 (Z_to_bv 64 (AddrUS.f_fa_zfree_hook))]),
      forall (ZOP : rw_cells psegsUS m1 (src + 80) [C8 (Z_to_bv 64 opq)]),
      forall (Z1 : rw_cells psegsUS m1 (src + 88) [CB 24 z1]),
      forall (ISTRM : rw_cells psegsUS m1 S [C8 (Z_to_bv 64 src)]),
      forall (IMODE : rw_cells psegsUS m1 (S + 8) [C4 (Z_to_bv 64 mode)]),
      forall (IB1 : rw_cells psegsUS m1 (S + 12) [CB 56 b1]),
      forall (IWB : rw_cells psegsUS m1 (S + 68) [C4 (Z_to_bv 64 wbits)]),
      forall (IB2 : rw_cells psegsUS m1 (S + 72) [CB 4 b2]),
      forall (IWH : rw_cells psegsUS m1 (S + 76) [C4 (Z_to_bv 64 whave)]),
      forall (IB2' : rw_cells psegsUS m1 (S + 80) [CB 8 b2']),
      forall (IWIN : rw_cells psegsUS m1 (S + 88) [C8 (Z_to_bv 64 win)]),
      forall (IB3 : rw_cells psegsUS m1 (S + 96) [CB 24 b3]),
      forall (ILC : rw_cells psegsUS m1 (S + 120) [C8 (Z_to_bv 64 lc)]),
      forall (IDC : rw_cells psegsUS m1 (S + 128) [C8 (Z_to_bv 64 dc)]),
      forall (IB4 : rw_cells psegsUS m1 (S + 136) [CB 24 b4]),
      forall (INX : rw_cells psegsUS m1 (S + 160) [C8 (Z_to_bv 64 nx)]),
      forall (CHK : 16180 <= mode <= 16211),
      forall (B0 : 16180 <= mode),
      forall (B1 : mode <= 16211),
      forall (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp - 48),
      forall (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc lo ab),
      forall (GB1 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
      forall (WNZ : win ≠ 0),
      forall (WB15 : 0 <= wbits <= 23),
      forall (WINH : win + 2 ^ wbits <= 2 ^ 47),
      forall (WRANGE : rclient_range (LB ++ LBL) (bv_unsigned sp) win (2 ^ wbits)),
      forall (WNX : no_hookX win (2 ^ wbits)),
      forall (WHV : 0 <= whave <= 2 ^ wbits),
      forall (PW1 : 0 < 2 ^ wbits),
      forall (PW2 : 2 ^ wbits <= 2 ^ 23),
      forall (WC1 : hide (rw_cells psegsUS m1 win [CB (Z.to_nat (2 ^ wbits)) wb])),
      forall (GB2 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (m32 (d_alloc_n d + 1)) = true),
      evt psegsUS (λ ms' : machine_state, implM psegsUS (match Prog.mbind (Prog.MRet (None, {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZD (m32 (d_alloc_n d + 1)); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |})) (λ p : option (Prog.blk * (Z → Z)) * zghost, match p.1 with | Some (wb0, g) => ZIface.sret (Some (iset_window (iset_window_blk (iset_self_blk s (Z.to_N (d_alloc_n d))) (Some wb0)) (arr_blit (iarr_u8_of g 0 (2 ^ wbits)) 0 (is_window s) 0 (is_whave s))), Z_OK) | None => λ s12 : zghost, ZIface.sret (None, Z_MEM_ERROR) {| zg_tick := zg_tick s12; zg_sched32 := zg_sched32 s12; zg_cfg := zg_cfg s12; zg_log := ZF (Z.to_N (d_alloc_n d)) :: zg_log s12 |} end p.2) with | Prog.MRet (a, g) => replayD raw_malloc raw_free (rev (zg_log g));;; modify (λ d0 : DS, sd_alloc_n d0 (zg_tick g));;; ret a | _ => unrD end d) st (λ (r : option inflate_state * Z * DS) (st' : PState) (ms'0 : machine_state), let '(os, rcv, d') := r in ∃ (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3') (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2') (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 rcv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegsUS) ∧ Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried ∧ frm0 fc' ∧ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') ∧ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 2 ∧ (∀ b : N, In b (map fst nb) → d_alloc_n d <= Z.of_N b < d_alloc_n d') ∧ List.NoDup (map fst nb) ∧ lbl_rel nb NL ∧ RHEAP st' (LB ++ NL ++ LBL) m' ∧ ps_so st' = ps_so st ∧ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d' ∧ mem_inv psegsUS m' ∧ stk psegsUS m' lo (bv_unsigned sp) ∧ rw_cells psegsUS m' RERRNO [C4 errv] ∧ rauxv_ok m' ab ∧ - ((2^31)) <= rcv < (2^31) ∧ match os with | Some s' => rcv = Z_OK ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ Permutation.Permutation (map fst nb) (inf_blks s') ∧ (∃ (b : N) (ow : option N) (A : arr), s' = iset_window (iset_window_blk (iset_self_blk s b) ow) A ∧ arr_len A = match ow with | Some _ => 2 ^ wbits | None => arr_len (is_window s) end ∧ ∀ i : Z, 0 <= i < whave → arr_get A i = arr_get (is_window s) i) ∧ ∃ (blkS : block) (NS W' : Z), bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk s') = Some blkS ∧ NS = blk_addr blkS + HOOK_HDR ∧ In blkS NL ∧ NS + 7176 <= blk_addr blkS + blk_size blkS ∧ match is_window_blk s' with | Some bw => ∃ blkW : block, bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW ∧ W' = blk_addr blkW + HOOK_HDR ∧ In blkW NL ∧ W' + 2 ^ wbits <= blk_addr blkW + blk_size blkW | None => W' = 0 end ∧ (W' = 0 ↔ win = 0) ∧ (dst + 112 <= NS ∨ NS + 7176 <= dst) ∧ (W' ≠ 0 → (dst + 112 <= W' ∨ W' + 2 ^ wbits <= dst) ∧ (NS + 7176 <= W' ∨ W' + 2 ^ wbits <= NS)) ∧ rw_cells psegsUS m' NS (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4 (NS + (nx - S)) b5) ∧ rw_cells psegsUS m' dst (zs_cells z0 NS (AddrUS.f_fa_zalloc_hook) (AddrUS.f_fa_zfree_hook) opq z1) ∧ (W' ≠ 0 → ∃ wb' : list byte, rw_cells psegsUS m' W' [CB (Z.to_nat (2 ^ wbits)) wb'] ∧ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb) | None => rcv ≠ Z_OK ∧ nb = [] ∧ NL = [] ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ ∃ dj' : list byte, rw_cells psegsUS m' dst [CB 112 dj'] end) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some a5) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some (Z_to_bv 64 7176)) TEmpty) (Some (Z_to_bv 64 1)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c)))) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (AddrUS.f_fa_zalloc_hook))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some (Z_to_bv 64 src)) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -48))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 dst)) TEmpty) (Some (Z_to_bv 64 opq)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 32)) (TNode TEmpty (Some t5) TEmpty))))) FR (Z_to_bv 64 (AddrUS.f_fa_zalloc_hook)) fc None m1 (seg_rom psegsUS)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS BRK SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh ZSB ISB DSB DISJ ZSh ISh DSTh MU WM ST junk FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 WC1 GB2.
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
    pose proof (@ATOP_lo rc) as AL.
             cbn [ZIface.sret rev app zg_log zg_tick replayD].
             apply evt_done. apply implMD_bind_cps. apply implMD_bind_cps.
             eapply implMD_liftP.
             { eapply ZAG with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := 1) (size := 7176);
                 [exact HPR1| dlia| dlia| unfold HOOK_HDR; dlia| exact GB1| exact BRK]. }
             cbv beta. intros r pst3 ms3 HR. destruct r as [q1|]; [| apply evt_done; apply implMD_unr].
             eapply evt_cut; [exact HR|]. cbv beta.
             intros ms4 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m3 & A1
                         & E4 & BRK3 & FRM3 & HP3 & SO3 & HDR1 & (body1 & BODY1) & AEF3 & MI3 & ST3 & ERR3 & AUX3 & RP3).
             subst ms4. rewrite USP in RP3, ST3.
             replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c)))) with (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c)))
               by (symmetry; apply ret_pc_even; [dlia| reflexivity]).
             pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q1, A1, req_fa 1 7176) HP3 (or_introl eq_refl)) as RG1.
             unfold rblock_range, req_fa in RG1. cbn [blk_addr blk_size fst snd] in RG1. destruct RG1 as (RA1 & RA2 & RA3 & RA4 & RA5).
             assert (RAh : hide (A1 + (32 + 1 * 7176) <= AddrUS.img_lo \/ AddrUS.img_hi <= A1)) by exact RA5. clear RA5.
             unfold HOOK_HDR in *.
             assert (ZS3 : rw_cells psegsUS m3 src (zs_cells z0 S AddrUS.f_fa_zalloc_hook AddrUS.f_fa_zfree_hook opq z1))
               by (eapply rpres_rw_cells_n; [apply zs_cells_size| exact RP3| exact ZS| eapply rclient_range_mono; [| exact SRCR]; dlia| exact SRCX]).
             assert (IS3 : rw_cells psegsUS m3 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))
               by (eapply rpres_rw_cells_n; [apply is_cells_size| exact RP3| exact IS| eapply rclient_range_mono; [| exact SR]; dlia| exact SX]).
             assert (DST3 : rw_cells psegsUS m3 dst [CB 112 dj])
               by (eapply rpres_rw_cells_n; [reflexivity| exact RP3| exact DST| eapply rclient_range_mono; [| exact DSTR]; dlia
                                             | intros a Ha HX; apply (DSTX a Ha); left; exact HX]).
             match type of FR0 with rw_cells _ _ ?A ?cs =>
               assert (FR1 : rw_cells psegsUS m3 A cs)
                 by (eapply rpres_rw_cells; [exact RP3| exact FR0| left; dlia| simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; dlia])
             end.
             clear FR0 ZS IS DST WC1 Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX ZSh ISh DSTh.
              
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 SRCR ltac:(dlia) ltac:(dlia)) as FZ1.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 SR ltac:(dlia) ltac:(dlia)) as FZ2.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 DSTR ltac:(dlia) ltac:(dlia)) as FZ3.
             unfold req_fa in FZ1, FZ2, FZ3.
             assert (FAz : hide ((A1 + (32 + 1 * 7176) <= src \/ src + 112 <= A1) /\ (A1 + (32 + 1 * 7176) <= S \/ S + 7176 <= A1)
                                 /\ (A1 + (32 + 1 * 7176) <= dst \/ dst + 112 <= A1))) by (unfold hide; exact (conj FZ1 (conj FZ2 FZ3))).
             clear FZ1 FZ2 FZ3.
             assert (RPm0 : forall mz, munch [(A1 + 32, A1 + 32 + 7176)] m3 mz -> wmono psegsUS m3 mz ->
                                       rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m3 mz).
             { intros mz MUz WMz. eapply rpres_of_munch'; [exact MUz| exact WMz|].
               intros a Ha HC HX. cbn [outside]. split; [| exact I].
               pose proof (fresh_apart_addr _ _ _ _ _ _ _ _ HP3 HC ltac:(dlia)) as FAa.
               unfold req_fa in FAa. dlia. }
             exact (copy_walkU23_p3m d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS BRK SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh ZSB ISB DSB DISJ MU WM ST junk CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 GB2 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 A1 BRK3 FRM3 HP3 SO3 HDR1 body1 BODY1 AEF3 MI3 ST3 ERR3 AUX3 RP3 RA1 RA2 RA3 RA4 RAh ZS3 IS3 DST3 FR1 FAz RPm0).
  Qed.

   
  Lemma copy_walkU23_p4postb :
      forall (d : DS),
      forall (st : PState),
      forall (LB LBL : list block),
      forall (m : mem),
      forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo ab : Z),
      forall (errv : word),
      forall (s : inflate_state),
      forall (src dst S win : Z),
      forall (z0 z1 dj b1 b2 b2' b3 b4 b5 wb : list byte),
      forall (opq mode wbits whave lc dc nx : Z),
      forall (HP : RHEAP st (LB ++ LBL) m),
      forall (LBL0 : LibBlkMap.lbl_rel (d_blocks d) LBL),
      forall (m1 : mem),
      forall (AR : rw_cells psegsUS m1 (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)]),
      forall (NC : rw_cells psegsUS m1 ((addr! PAEF_BLOCK) + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))]),
      forall (EL : rw_cells psegsUS m1 ((addr! PAEF_BLOCK) + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))]),
      forall (rest : list byte),
      forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
      forall (EXT : rw_cells psegsUS m1 (addr! PAEF_EXT) [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]),
      forall (ERR : rw_cells psegsUS m1 (addr! RERRNO) [C4 errv]),
      forall (AUX : rauxv_ok m ab),
      forall (MI : mem_inv psegsUS m1),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (FRM : frm0 fc),
      forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
      forall (AN0 : 0 <= d_alloc_n d),
      forall (AN1 : d_alloc_n d + 2 < 2 ^ 31),
      forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
      forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
      forall (BRK : Malloc.c_brk (Malloc.s_ctx (ps_m st)) ≠ Malloc.BrkUntried),
      forall (SRC0 : 0 < src),
      forall (SRCH : src + 112 <= 2 ^ 47),
      forall (SRC8 : src mod 8 = 0),
      forall (SRCR : rclient_range (LB ++ LBL) (bv_unsigned sp) src 112),
      forall (SRCX : no_hookX src 112),
      forall (S0 : 0 < S),
      forall (SH47 : S + 7176 <= 2 ^ 47),
      forall (S8 : S mod 8 = 0),
      forall (SR : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176),
      forall (SX : no_hookX S 7176),
      forall (MD : 0 <= mode < 2 ^ 31),
      forall (WBR : 0 <= wbits < 2 ^ 32),
      forall (NX : codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH),
      forall (LCR : 0 <= lc < 2 ^ 64),
      forall (DCR : 0 <= dc < 2 ^ 64),
      forall (WIN0 : 0 <= win),
      forall (DST0 : 0 < dst),
      forall (DSTH : dst + 112 <= 2 ^ 47),
      forall (DST8 : dst mod 8 = 0),
      forall (DSTR : rclient_range (LB ++ LBL) (bv_unsigned sp) dst 112),
      forall (DSTX : no_libX dst 112),
      forall (DSTA : dst + 112 <= ab),
      forall (DJ3 : win ≠ 0 → dst + 112 <= win ∨ win + 2 ^ wbits <= dst),
      forall (HMD : is_mode s = mode),
      forall (HWB : is_wbits s = wbits),
      forall (HWH : is_whave s = whave),
      forall (wbk : Prog.blk),
      forall (HIWB : is_window_blk s = Some wbk),
      forall (HWIN : win = 0 ↔ Some wbk = None),
      forall (ZSB : 0 <= src ∧ src + 112 <= 2 ^ 64),
      forall (ISB : 0 <= S ∧ S + 7176 <= 2 ^ 64),
      forall (DSB : 0 <= dst ∧ dst + 112 <= 2 ^ 64),
      forall (MU : munch [(bv_unsigned sp + -48, bv_unsigned sp)] m m1),
      forall (WM : wmono psegsUS m m1),
      forall (ST : stk psegsUS m1 lo (bv_unsigned sp + -48)),
      forall (junk : list byte),
      forall (CHK : 16180 <= mode <= 16211),
      forall (B0 : 16180 <= mode),
      forall (B1 : mode <= 16211),
      forall (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp - 48),
      forall (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc lo ab),
      forall (GB1 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
      forall (WNZ : win ≠ 0),
      forall (WB15 : 0 <= wbits <= 23),
      forall (WINH : win + 2 ^ wbits <= 2 ^ 47),
      forall (WRANGE : rclient_range (LB ++ LBL) (bv_unsigned sp) win (2 ^ wbits)),
      forall (WNX : no_hookX win (2 ^ wbits)),
      forall (WHV : 0 <= whave <= 2 ^ wbits),
      forall (PW1 : 0 < 2 ^ wbits),
      forall (PW2 : 2 ^ wbits <= 2 ^ 23),
      forall (GB2 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (m32 (d_alloc_n d + 1)) = false),
      forall (q1 : bptr),
      forall (pst3 : PState),
      forall (ms3 : machine_state),
      forall (HR : evt psegsUS (λ ms'' : machine_state, ∃ (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' s0 (Z_to_bv 64 S) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 dst) (Z_to_bv 64 7176) (Z_to_bv 64 src) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c)))) fc' None m' (seg_rom psegsUS) ∧ Malloc.c_brk (Malloc.s_ctx (ps_m pst3)) ≠ Malloc.BrkUntried ∧ frm0 fc' ∧ RHEAP pst3 ((q1, A, req_fa 1 7176) :: LB ++ LBL) m' ∧ ps_so pst3 = ps_so st ∧ rw_cells psegsUS m' A [C8 (Z_to_bv 64 (1 * 7176))] ∧ (∃ body : list byte, rw_cells psegsUS m' (A + 32) [CB (Z.to_nat (1 * 7176)) body]) ∧ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' (sd_alloc_n d (m32 (d_alloc_n d + 1))) ∧ mem_inv psegsUS m' ∧ stk psegsUS m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) ∧ rw_cells psegsUS m' RERRNO [C4 errv] ∧ rauxv_ok m' ab ∧ rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) hook_X m1 m') ms3),
      forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      forall (FR' : bvmap 5 word),
      forall (fc' : bv 32),
      forall (m3 : mem),
      forall (A1 : Z),
      forall (BRK3 : Malloc.c_brk (Malloc.s_ctx (ps_m pst3)) ≠ Malloc.BrkUntried),
      forall (FRM3 : frm0 fc'),
      forall (SO3 : ps_so pst3 = ps_so st),
      forall (HDR1 : rw_cells psegsUS m3 A1 [C8 (Z_to_bv 64 (1 * 7176))]),
      forall (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 48) hook_X m1 m3),
      forall (RA1 : 0 < A1),
      forall (RA2 : A1 mod 16 = 0),
      forall (RA3 : 0 <= 32 + 1 * 7176),
      forall (RA4 : A1 + (32 + 1 * 7176) <= ATOP),
      forall (t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z : word),
      forall (m3z : mem),
      forall (MUz : munch [(A1 + 32, A1 + 32 + 7176)] m3 m3z),
      forall (WMz : wmono psegsUS m3 m3z),
      forall (MI3 : mem_inv psegsUS m3z),
      forall (body1 : list byte),
      forall (RPm : rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m3 m3z),
      forall (ST3 : stk psegsUS m3z lo (bv_unsigned sp - 48)),
      forall (HP3 : RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m3z),
      forall (AEF3 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m3z (sd_alloc_n d (m32 (d_alloc_n d + 1)))),
      forall (ERR3 : rw_cells psegsUS m3z RERRNO [C4 errv]),
      forall (AUX3 : rauxv_ok m3z ab),
      forall (q2 : bptr),
      forall (pst4 : PState),
      forall (ms5 : machine_state),
      forall (HR2 : evt psegsUS (λ ms'' : machine_state, ∃ (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0xcc))) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' (Z_to_bv 64 (A1 + 32)) (Z_to_bv 64 S) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 dst) (Z_to_bv 64 7176) (Z_to_bv 64 src) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0xcc)))) fc' None m' (seg_rom psegsUS) ∧ Malloc.c_brk (Malloc.s_ctx (ps_m pst4)) ≠ Malloc.BrkUntried ∧ frm0 fc' ∧ RHEAP pst4 ((q2, A, req_fa (2 ^ wbits) 1) :: (q1, A1, req_fa 1 7176) :: LB ++ LBL) m' ∧ ps_so pst4 = ps_so pst3 ∧ rw_cells psegsUS m' A [C8 (Z_to_bv 64 (2 ^ wbits * 1))] ∧ (∃ body : list byte, rw_cells psegsUS m' (A + 32) [CB (Z.to_nat (2 ^ wbits * 1)) body]) ∧ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' (sd_alloc_n (sd_alloc_n d (m32 (d_alloc_n d + 1))) (m32 (d_alloc_n (sd_alloc_n d (m32 (d_alloc_n d + 1))) + 1))) ∧ mem_inv psegsUS m' ∧ stk psegsUS m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) ∧ rw_cells psegsUS m' RERRNO [C4 errv] ∧ rauxv_ok m' ab ∧ rpres ((q1, A1, req_fa 1 7176) :: LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) hook_X m3z m') ms5),
      forall (t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' : word),
      forall (FR'' : bvmap 5 word),
      forall (fc'' : bv 32),
      forall (m4 : mem),
      forall (A2 : Z),
      forall (BRK4 : Malloc.c_brk (Malloc.s_ctx (ps_m pst4)) ≠ Malloc.BrkUntried),
      forall (FRM4 : frm0 fc''),
      forall (HP4 : RHEAP pst4 ((q2, A2, req_fa (2 ^ wbits) 1) :: (q1, A1, req_fa 1 7176) :: LB ++ LBL) m4),
      forall (SO4 : ps_so pst4 = ps_so pst3),
      forall (body2 rest4 : list byte),
      forall (RL4 : length rest4 = (4096 - length (sched_ext (d_cfg (sd_alloc_n (sd_alloc_n d (m32 (d_alloc_n d + 1))) (m32 (d_alloc_n (sd_alloc_n d (m32 (d_alloc_n d + 1))) + 1))))))%nat),
      forall (MI4 : mem_inv psegsUS m4),
      forall (RP4 : rpres ((q1, A1, req_fa 1 7176) :: LB ++ LBL) (bv_unsigned sp - 48) hook_X m3z m4),
      forall (RB1 : 0 < A2),
      forall (RB2 : A2 mod 16 = 0),
      forall (RB3 : 0 <= 32 + 2 ^ wbits * 1),
      forall (RB4 : A2 + (32 + 2 ^ wbits * 1) <= ATOP),
      forall (FAh : hide ((A1 + (32 + 1 * 7176) <= src ∨ src + 112 <= A1) ∧ (A1 + (32 + 1 * 7176) <= S ∨ S + 7176 <= A1) ∧ (A1 + (32 + 1 * 7176) <= dst ∨ dst + 112 <= A1) ∧ (A1 + (32 + 1 * 7176) <= win ∨ win + 2 ^ wbits <= A1))),
      forall (FBh : hide ((A2 + (32 + 2 ^ wbits * 1) <= src ∨ src + 112 <= A2) ∧ (A2 + (32 + 2 ^ wbits * 1) <= S ∨ S + 7176 <= A2) ∧ (A2 + (32 + 2 ^ wbits * 1) <= dst ∨ dst + 112 <= A2) ∧ (A2 + (32 + 2 ^ wbits * 1) <= win ∨ win + 2 ^ wbits <= A2) ∧ (A2 + (32 + 2 ^ wbits * 1) <= A1 ∨ A1 + (32 + 1 * 7176) <= A2))),
      forall (LWB : length wb = Z.to_nat (2 ^ wbits)),
      forall (ra5 t05 t15 t25 a25 a35 a45 a55 a65 a75 t35 t45 t55 t65 : word),
      forall (m5 : mem),
      forall (MUT : munch [(dst, dst + 112); (A1 + 32, A1 + 32 + 7176); (A2 + 32, A2 + 32 + 2 ^ wbits)] m4 m5),
      forall (WMT : wmono psegsUS m4 m5),
      forall (MIT : mem_inv psegsUS m5),
      forall (NSC : rw_cells psegsUS m5 (A1 + 32) (is_cells dst mode b1 wbits b2 whave b2' (A2 + 32) b3 (rebase S (A1 + 32) lc) (rebase S (A1 + 32) dc) b4 (A1 + 32 + (nx - S)) b5)),
      forall (DSC : rw_cells psegsUS m5 dst (zs_cells z0 (A1 + 32) (addr! AddrUS.f_fa_zalloc_hook) (addr! AddrUS.f_fa_zfree_hook) opq z1)),
      forall (WCC : rw_cells psegsUS m5 (A2 + 32) [CB (Z.to_nat (2 ^ wbits)) (firstn (Z.to_nat whave) wb ++ skipn (Z.to_nat whave) body2)]),
      forall (ST5 : stk psegsUS m5 lo (bv_unsigned sp)),
      forall (AR5 : rw_cells psegsUS m5 (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)]),
      forall (NC5 : rw_cells psegsUS m5 ((addr! PAEF_BLOCK) + 4) [C4 (Z_to_bv 64 (d_sched32 (sd_alloc_n (sd_alloc_n d (m32 (d_alloc_n d + 1))) (m32 (d_alloc_n (sd_alloc_n d (m32 (d_alloc_n d + 1))) + 1))))); C4 (Z_to_bv 64 (d_alloc_n (sd_alloc_n (sd_alloc_n d (m32 (d_alloc_n d + 1))) (m32 (d_alloc_n (sd_alloc_n d (m32 (d_alloc_n d + 1))) + 1)))))]),
      forall (EL5 : rw_cells psegsUS m5 ((addr! PAEF_BLOCK) + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg (sd_alloc_n (sd_alloc_n d (m32 (d_alloc_n d + 1))) (m32 (d_alloc_n (sd_alloc_n d (m32 (d_alloc_n d + 1))) + 1)))))))]),
      forall (EXT5 : rw_cells psegsUS m5 (addr! PAEF_EXT) [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg (sd_alloc_n (sd_alloc_n d (m32 (d_alloc_n d + 1))) (m32 (d_alloc_n (sd_alloc_n d (m32 (d_alloc_n d + 1))) + 1))))) ++ rest4)]),
      forall (ERR5 : rw_cells psegsUS m5 (addr! RERRNO) [C4 errv]),
      forall (AUX5 : rauxv_ok m5 ab),
      ps_so pst4 = ps_so st ∧ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m5 (sd_alloc_n ((), sd_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2 ((Z.to_N (m32 (d_alloc_n d + 1)), (q2, req_fa (2 ^ wbits) 1)) :: d_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2)).2 (zg_tick (Some (Z.to_N (m32 (d_alloc_n d + 1)), G0 (m32 (d_alloc_n d + 1))), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (m32 (d_alloc_n d + 1))) (req_fa (2 ^ wbits) 1); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2)) ∧ mem_inv psegsUS m5 ∧ stk psegsUS m5 lo (bv_unsigned sp) ∧ rw_cells psegsUS m5 RERRNO [C4 errv] ∧ rauxv_ok m5 ab ∧ - ((addr! (2^31))) <= Z_OK < (addr! (2^31)) ∧ Z_OK = Z_OK ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m5 ∧ Permutation.Permutation (map fst [(Z.to_N (m32 (d_alloc_n d + 1)), (q2, req_fa (2 ^ wbits) 1)); (Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state))]) (inf_blks (iset_window (iset_window_blk (iset_self_blk s (Z.to_N (d_alloc_n d))) (Some (Z.to_N (m32 (d_alloc_n d + 1))))) (arr_blit (iarr_u8_of (G0 (m32 (d_alloc_n d + 1))) 0 (2 ^ wbits)) 0 (is_window s) 0 (is_whave s)))) ∧ (∃ (b : N) (ow : option N) (A : arr), iset_window (iset_window_blk (iset_self_blk s (Z.to_N (d_alloc_n d))) (Some (Z.to_N (m32 (d_alloc_n d + 1))))) (arr_blit (iarr_u8_of (G0 (m32 (d_alloc_n d + 1))) 0 (2 ^ wbits)) 0 (is_window s) 0 (is_whave s)) = iset_window (iset_window_blk (iset_self_blk s b) ow) A ∧ arr_len A = match ow with | Some _ => 2 ^ wbits | None => arr_len (is_window s) end ∧ ∀ i : Z, 0 <= i < whave → arr_get A i = arr_get (is_window s) i) ∧ ∃ (blkS : block) (NS W' : Z), LibBlkMap.bmap ([(Z.to_N (m32 (d_alloc_n d + 1)), (q2, req_fa (2 ^ wbits) 1)); (Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state))] ++ d_blocks d) ([(q2, A2, req_fa (2 ^ wbits) 1); (q1, A1, req_fa 1 SIZEOF_inflate_state)] ++ LBL) (is_self_blk (iset_window (iset_window_blk (iset_self_blk s (Z.to_N (d_alloc_n d))) (Some (Z.to_N (m32 (d_alloc_n d + 1))))) (arr_blit (iarr_u8_of (G0 (m32 (d_alloc_n d + 1))) 0 (2 ^ wbits)) 0 (is_window s) 0 (is_whave s)))) = Some blkS ∧ NS = blk_addr blkS + 32 ∧ In blkS [(q2, A2, req_fa (2 ^ wbits) 1); (q1, A1, req_fa 1 SIZEOF_inflate_state)] ∧ NS + 7176 <= blk_addr blkS + blk_size blkS ∧ match is_window_blk (iset_window (iset_window_blk (iset_self_blk s (Z.to_N (d_alloc_n d))) (Some (Z.to_N (m32 (d_alloc_n d + 1))))) (arr_blit (iarr_u8_of (G0 (m32 (d_alloc_n d + 1))) 0 (2 ^ wbits)) 0 (is_window s) 0 (is_whave s))) with | Some bw => ∃ blkW : block, LibBlkMap.bmap ([(Z.to_N (m32 (d_alloc_n d + 1)), (q2, req_fa (2 ^ wbits) 1)); (Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state))] ++ d_blocks d) ([(q2, A2, req_fa (2 ^ wbits) 1); (q1, A1, req_fa 1 SIZEOF_inflate_state)] ++ LBL) bw = Some blkW ∧ W' = blk_addr blkW + 32 ∧ In blkW [(q2, A2, req_fa (2 ^ wbits) 1); (q1, A1, req_fa 1 SIZEOF_inflate_state)] ∧ W' + 2 ^ wbits <= blk_addr blkW + blk_size blkW | None => W' = 0 end ∧ (W' = 0 ↔ win = 0) ∧ (dst + 112 <= NS ∨ NS + 7176 <= dst) ∧ (W' ≠ 0 → (dst + 112 <= W' ∨ W' + 2 ^ wbits <= dst) ∧ (NS + 7176 <= W' ∨ W' + 2 ^ wbits <= NS)) ∧ rw_cells psegsUS m5 NS (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4 (NS + (nx - S)) b5) ∧ rw_cells psegsUS m5 dst (zs_cells z0 NS (addr! AddrUS.f_fa_zalloc_hook) (addr! AddrUS.f_fa_zfree_hook) opq z1) ∧ (W' ≠ 0 → ∃ wb' : list byte, rw_cells psegsUS m5 W' [CB (Z.to_nat (2 ^ wbits)) wb'] ∧ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS BRK SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN ZSB ISB DSB MU WM ST junk CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 GB2 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 A1 BRK3 FRM3 SO3 HDR1 RP3 RA1 RA2 RA3 RA4 t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MI3 body1 RPm ST3 HP3 AEF3 ERR3 AUX3 q2 pst4 ms5 HR2 t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' FR'' fc'' m4 A2 BRK4 FRM4 HP4 SO4 body2 rest4 RL4 MI4 RP4 RB1 RB2 RB3 RB4 FAh FBh LWB ra5 t05 t15 t25 a25 a35 a45 a55 a65 a75 t35 t45 t55 t65 m5 MUT WMT MIT NSC DSC WCC ST5 AR5 NC5 EL5 EXT5 ERR5 AUX5.
    pose proof (@ATOP_lo rc) as AL.
             split; [rewrite SO4; exact SO3|].
             split.
             { unfold aef_cells. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n sd_blocks zg_tick].
               split; [exact AR5|]. split; [exact NC5|]. split; [exact EL5|]. exists rest4. split; [exact RL4| exact EXT5]. }
             split; [exact MIT|]. split; [exact ST5|]. split; [exact ERR5|]. split; [exact AUX5|].
             split; [unfold Z_OK; dlia|].
             split; [reflexivity|].
             split.
             { eapply rpres_trans.
               { eapply (USpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo);
                   [exact HP| exact MU| exact WM| constructor; [right; cbn [fst snd]; split; dlia| constructor]| exact ATL| dlia]. }
               eapply rpres_trans.
               { eapply rpres_weaken; [exact RP3| dlia| auto| intros a Ha; right; exact Ha]. }
               eapply rpres_trans; [exact RPm|].
               eapply rpres_trans.
               { eapply rpres_weaken; [exact RP4| dlia| intros b Hb; right; exact Hb| intros a Ha; right; exact Ha]. }
               eapply rpres_of_munch'; [exact MUT| exact WMT|].
               intros a Ha HC HX. cbn [outside]. split; [intros Hd; apply HX; left; exact Hd|].
               pose proof (fresh_apart_addr _ _ _ _ _ _ _ _ HP3 HC ltac:(dlia)) as FAa.
               pose proof (fresh_apart_addr _ _ _ _ _ _ _ _ HP4 (rclient_addr_cons _ _ _ _ HC) ltac:(dlia)) as FBa.
               unfold req_fa, SIZEOF_inflate_state in FAa, FBa. cbn in FAa.
               split; [dlia| split; [dlia| exact I]]. }
             split; [cbn [LibInvD.inf_blks LibInvD.oblk is_self_blk is_reqwrap is_reqbits is_window_blk iset_window iset_window_blk iset_self_blk iset_reqwrap iset_reqbits map fst];
                     apply Permutation.perm_swap|].
              
             split.
             { eexists; eexists; eexists. split; [reflexivity|].
               split; [rewrite arr_len_blit; unfold iarr_u8_of; apply arr_len_init|].
               intros i Hi. rewrite arr_get_blit.
               match goal with |- (if ?c then _ else _) = _ => replace c with true end.
               2:{ symmetry. unfold arr_inb, iarr_u8_of. rewrite arr_len_init, ?HWH.
                   repeat (apply andb_true_intro; split); first [apply Z.leb_le | apply Z.ltb_lt]; dlia. }
               f_equal. dlia. }
             exists (q1, A1, req_fa 1 SIZEOF_inflate_state), (A1 + 32), (A2 + 32).
             split.
             { cbn [bmap app is_self_blk is_reqwrap is_reqbits iset_window iset_window_blk iset_self_blk iset_reqwrap iset_reqbits]. rewrite (m32_small (d_alloc_n d + 1)) by dlia.
               replace ((Z.to_N (d_alloc_n d + 1) =? Z.to_N (d_alloc_n d))%N) with false
                 by (symmetry; apply N.eqb_neq; intros E; apply Z2N.inj in E; dlia).
               rewrite N.eqb_refl. reflexivity. }
             split; [unfold HOOK_HDR; reflexivity|].
             split; [right; left; reflexivity|].
             split; [cbn [blk_addr blk_size fst snd]; unfold req_fa, SIZEOF_inflate_state; cbn; dlia|].
             split.
             { cbn [is_window_blk iset_window iset_window_blk iset_self_blk iset_reqwrap iset_reqbits]. exists (q2, A2, req_fa (2^wbits) 1).
               split; [cbn [bmap app]; rewrite N.eqb_refl; reflexivity|]. split; [unfold HOOK_HDR; reflexivity|].
               split; [left; reflexivity|]. cbn [blk_addr blk_size fst snd]. unfold req_fa. dlia. }
             split; [split; intros; dlia|].
             split; [unfold hide in FAh; destruct FAh as (_ & _ & F3 & _); dlia|].
             split; [intros _; unfold hide in FBh; destruct FBh as (_ & _ & G3 & _ & G5); split; dlia|].
             split; [exact NSC|]. split; [exact DSC|].
             intros _. eexists. split; [exact WCC|].
             rewrite firstn_app, firstn_firstn, Nat.min_id.
             replace (Z.to_nat whave - length (firstn (Z.to_nat whave) wb))%nat with 0%nat
               by (rewrite length_firstn, LWB; first [solve [clear - WHV PW1; lia] | dlia]).    
             cbn [firstn]. apply app_nil_r.
  Qed.

  

  

  Lemma copy_walkU23_p4post :
      forall (d : DS),
      forall (st : PState),
      forall (LB LBL : list block),
      forall (m : mem),
      forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo ab : Z),
      forall (errv : word),
      forall (s : inflate_state),
      forall (src dst S win : Z),
      forall (z0 z1 dj b1 b2 b2' b3 b4 b5 wb : list byte),
      forall (opq mode wbits whave lc dc nx : Z),
      forall (HP : RHEAP st (LB ++ LBL) m),
      forall (LBL0 : lbl_rel (d_blocks d) LBL),
      forall (m1 : mem),
      forall (AR : rw_cells psegsUS m1 (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)]),
      forall (NC : rw_cells psegsUS m1 ((addr! PAEF_BLOCK) + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))]),
      forall (EL : rw_cells psegsUS m1 ((addr! PAEF_BLOCK) + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))]),
      forall (rest : list byte),
      forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
      forall (EXT : rw_cells psegsUS m1 (addr! PAEF_EXT) [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]),
      forall (ERR : rw_cells psegsUS m1 (addr! RERRNO) [C4 errv]),
      forall (AUX : rauxv_ok m ab),
      forall (MI : mem_inv psegsUS m1),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (FRM : frm0 fc),
      forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
      forall (AN0 : 0 <= d_alloc_n d),
      forall (AN1 : d_alloc_n d + 2 < 2 ^ 31),
      forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
      forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
      forall (BRK : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried),
      forall (SRC0 : 0 < src),
      forall (SRCH : src + 112 <= 2 ^ 47),
      forall (SRC8 : src mod 8 = 0),
      forall (SRCR : rclient_range (LB ++ LBL) (bv_unsigned sp) src 112),
      forall (SRCX : no_hookX src 112),
      forall (S0 : 0 < S),
      forall (SH47 : S + 7176 <= 2 ^ 47),
      forall (S8 : S mod 8 = 0),
      forall (SR : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176),
      forall (SX : no_hookX S 7176),
      forall (MD : 0 <= mode < 2 ^ 31),
      forall (WBR : 0 <= wbits < 2 ^ 32),
      forall (NX : codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH),
      forall (LCR : 0 <= lc < 2 ^ 64),
      forall (DCR : 0 <= dc < 2 ^ 64),
      forall (WIN0 : 0 <= win),
      forall (DST0 : 0 < dst),
      forall (DSTH : dst + 112 <= 2 ^ 47),
      forall (DST8 : dst mod 8 = 0),
      forall (DSTR : rclient_range (LB ++ LBL) (bv_unsigned sp) dst 112),
      forall (DSTX : no_libX dst 112),
      forall (DSTA : dst + 112 <= ab),
      forall (DJ3 : win ≠ 0 → dst + 112 <= win ∨ win + 2 ^ wbits <= dst),
      forall (HMD : is_mode s = mode),
      forall (HWB : is_wbits s = wbits),
      forall (HWH : is_whave s = whave),
      forall (wbk : Prog.blk),
      forall (HIWB : is_window_blk s = Some wbk),
      forall (HWIN : win = 0 ↔ Some wbk = None),
      forall (LDh : hide (in_codes S lc ↔ in_codes S dc)),
      forall (ZSB : 0 <= src ∧ src + 112 <= 2 ^ 64),
      forall (ISB : 0 <= S ∧ S + 7176 <= 2 ^ 64),
      forall (DSB : 0 <= dst ∧ dst + 112 <= 2 ^ 64),
      forall (DISJ : hide ((bv_unsigned sp <= src ∨ src + 112 <= ATOP) ∧ (bv_unsigned sp <= S ∨ S + 7176 <= ATOP) ∧ (bv_unsigned sp <= dst ∨ dst + 112 <= ATOP) ∧ (dst + 112 <= src ∨ src + 112 <= dst) ∧ (dst + 112 <= S ∨ S + 7176 <= dst))),
      forall (MU : munch [(bv_unsigned sp + -48, bv_unsigned sp)] m m1),
      forall (WM : wmono psegsUS m m1),
      forall (ST : stk psegsUS m1 lo (bv_unsigned sp + -48)),
      forall (junk : list byte),
      forall (CHK : 16180 <= mode <= 16211),
      forall (B0 : 16180 <= mode),
      forall (B1 : mode <= 16211),
      forall (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp - 48),
      forall (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc lo ab),
      forall (GB1 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
      forall (WNZ : win ≠ 0),
      forall (WB15 : 0 <= wbits <= 23),
      forall (WINH : win + 2 ^ wbits <= 2 ^ 47),
      forall (WRANGE : rclient_range (LB ++ LBL) (bv_unsigned sp) win (2 ^ wbits)),
      forall (WNX : no_hookX win (2 ^ wbits)),
      forall (WHV : 0 <= whave <= 2 ^ wbits),
      forall (PW1 : 0 < 2 ^ wbits),
      forall (PW2 : 2 ^ wbits <= 2 ^ 23),
      forall (GB2 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (m32 (d_alloc_n d + 1)) = false),
      forall (q1 : bptr),
      forall (pst3 : PState),
      forall (ms3 : machine_state),
      forall (HR : evt psegsUS (λ ms'' : machine_state, ∃ (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' s0 (Z_to_bv 64 S) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 dst) (Z_to_bv 64 7176) (Z_to_bv 64 src) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c)))) fc' None m' (seg_rom psegsUS) ∧ Malloc.c_brk (Malloc.s_ctx (ps_m pst3)) <> Malloc.BrkUntried ∧ frm0 fc' ∧ RHEAP pst3 ((q1, A, req_fa 1 7176) :: LB ++ LBL) m' ∧ ps_so pst3 = ps_so st ∧ rw_cells psegsUS m' A [C8 (Z_to_bv 64 (1 * 7176))] ∧ (∃ body : list byte, rw_cells psegsUS m' (A + 32) [CB (Z.to_nat (1 * 7176)) body]) ∧ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' (dd_tick d) ∧ mem_inv psegsUS m' ∧ stk psegsUS m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) ∧ rw_cells psegsUS m' RERRNO [C4 errv] ∧ rauxv_ok m' ab ∧ rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) hook_X m1 m') ms3),
      forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      forall (FR' : bvmap 5 word),
      forall (fc' : bv 32),
      forall (m3 : mem),
      forall (A1 : Z),
      forall (BRK3 : Malloc.c_brk (Malloc.s_ctx (ps_m pst3)) <> Malloc.BrkUntried),
      forall (FRM3 : frm0 fc'),
      forall (SO3 : ps_so pst3 = ps_so st),
      forall (HDR1 : rw_cells psegsUS m3 A1 [C8 (Z_to_bv 64 (1 * 7176))]),
      forall (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 48) hook_X m1 m3),
      forall (RA1 : 0 < A1),
      forall (RA2 : A1 mod 16 = 0),
      forall (RA3 : 0 <= 32 + 1 * 7176),
      forall (RA4 : A1 + (32 + 1 * 7176) <= ATOP),
      forall (RAh : hide (A1 + (32 + 1 * 7176) <= (addr! AddrUS.img_lo) ∨ (addr! AddrUS.img_hi) <= A1)),
      forall (t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z : word),
      forall (m3z : mem),
      forall (MUz : munch [(A1 + 32, A1 + 32 + 7176)] m3 m3z),
      forall (WMz : wmono psegsUS m3 m3z),
      forall (MI3 : mem_inv psegsUS m3z),
      forall (body1 : list byte),
      forall (RPm : rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m3 m3z),
      forall (ST3 : stk psegsUS m3z lo (bv_unsigned sp - 48)),
      forall (HP3 : RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m3z),
      forall (AEF3 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m3z (dd_tick d)),
      forall (ERR3 : rw_cells psegsUS m3z RERRNO [C4 errv]),
      forall (AUX3 : rauxv_ok m3z ab),
      forall (q2 : bptr),
      forall (pst4 : PState),
      forall (ms5 : machine_state),
      forall (HR2 : evt psegsUS (λ ms'' : machine_state, ∃ (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0xcc))) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' (Z_to_bv 64 (A1 + 32)) (Z_to_bv 64 S) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 dst) (Z_to_bv 64 7176) (Z_to_bv 64 src) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0xcc)))) fc' None m' (seg_rom psegsUS) ∧ Malloc.c_brk (Malloc.s_ctx (ps_m pst4)) <> Malloc.BrkUntried ∧ frm0 fc' ∧ RHEAP pst4 ((q2, A, req_fa (2 ^ wbits) 1) :: (q1, A1, req_fa 1 7176) :: LB ++ LBL) m' ∧ ps_so pst4 = ps_so pst3 ∧ rw_cells psegsUS m' A [C8 (Z_to_bv 64 (2 ^ wbits * 1))] ∧ (∃ body : list byte, rw_cells psegsUS m' (A + 32) [CB (Z.to_nat (2 ^ wbits * 1)) body]) ∧ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' (dd_tick (dd_tick d)) ∧ mem_inv psegsUS m' ∧ stk psegsUS m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) ∧ rw_cells psegsUS m' RERRNO [C4 errv] ∧ rauxv_ok m' ab ∧ rpres ((q1, A1, req_fa 1 7176) :: LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) hook_X m3z m') ms5),
      forall (t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' : word),
      forall (FR'' : bvmap 5 word),
      forall (fc'' : bv 32),
      forall (m4 : mem),
      forall (A2 : Z),
      forall (BRK4 : Malloc.c_brk (Malloc.s_ctx (ps_m pst4)) <> Malloc.BrkUntried),
      forall (FRM4 : frm0 fc''),
      forall (HP4 : RHEAP pst4 ((q2, A2, req_fa (2 ^ wbits) 1) :: (q1, A1, req_fa 1 7176) :: LB ++ LBL) m4),
      forall (SO4 : ps_so pst4 = ps_so pst3),
      forall (body2 : list byte),
      forall (AEF4 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m4 (dd_tick (dd_tick d))),
      forall (MI4 : mem_inv psegsUS m4),
      forall (ERR4 : rw_cells psegsUS m4 RERRNO [C4 errv]),
      forall (AUX4 : rauxv_ok m4 ab),
      forall (RP4 : rpres ((q1, A1, req_fa 1 7176) :: LB ++ LBL) (bv_unsigned sp - 48) hook_X m3z m4),
      forall (RB1 : 0 < A2),
      forall (RB2 : A2 mod 16 = 0),
      forall (RB3 : 0 <= 32 + 2 ^ wbits * 1),
      forall (RB4 : A2 + (32 + 2 ^ wbits * 1) <= ATOP),
      forall (RBh : hide (A2 + (32 + 2 ^ wbits * 1) <= (addr! AddrUS.img_lo) ∨ (addr! AddrUS.img_hi) <= A2)),
      forall (FAh : hide ((A1 + (32 + 1 * 7176) <= src ∨ src + 112 <= A1) ∧ (A1 + (32 + 1 * 7176) <= S ∨ S + 7176 <= A1) ∧ (A1 + (32 + 1 * 7176) <= dst ∨ dst + 112 <= A1) ∧ (A1 + (32 + 1 * 7176) <= win ∨ win + 2 ^ wbits <= A1))),
      forall (FBh : hide ((A2 + (32 + 2 ^ wbits * 1) <= src ∨ src + 112 <= A2) ∧ (A2 + (32 + 2 ^ wbits * 1) <= S ∨ S + 7176 <= A2) ∧ (A2 + (32 + 2 ^ wbits * 1) <= dst ∨ dst + 112 <= A2) ∧ (A2 + (32 + 2 ^ wbits * 1) <= win ∨ win + 2 ^ wbits <= A2) ∧ (A2 + (32 + 2 ^ wbits * 1) <= A1 ∨ A1 + (32 + 1 * 7176) <= A2))),
      forall (LWB : length wb = Z.to_nat (2 ^ wbits)),
      forall (ra5 t05 t15 t25 a25 a35 a45 a55 a65 a75 t35 t45 t55 t65 : word),
      forall (m5 : mem),
      forall (MUT : munch [(dst, dst + 112); (A1 + 32, A1 + 32 + 7176); (A2 + 32, A2 + 32 + 2 ^ wbits)] m4 m5),
      forall (WMT : wmono psegsUS m4 m5),
      forall (MIT : mem_inv psegsUS m5),
      forall (NSC : rw_cells psegsUS m5 (A1 + 32) (is_cells dst mode b1 wbits b2 whave b2' (A2 + 32) b3 (rebase S (A1 + 32) lc) (rebase S (A1 + 32) dc) b4 (A1 + 32 + (nx - S)) b5)),
      forall (DSC : rw_cells psegsUS m5 dst (zs_cells z0 (A1 + 32) (addr! AddrUS.f_fa_zalloc_hook) (addr! AddrUS.f_fa_zfree_hook) opq z1)),
      forall (WCC : rw_cells psegsUS m5 (A2 + 32) [CB (Z.to_nat (2 ^ wbits)) (firstn (Z.to_nat whave) wb ++ skipn (Z.to_nat whave) body2)]),
      forall (ST5 : stk psegsUS m5 lo (bv_unsigned sp)),
      ∃ (t0'0 t1'0 t2'0 a1 a2'0 a3'0 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t65) TEmpty) (Some a55) TEmpty) (Some t25) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some z64) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a75) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t05) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a35) (TNode TEmpty (Some t45) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a65) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a25) (TNode TEmpty (Some t35) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some z64) (TNode TEmpty (Some s10) TEmpty)) (Some t15) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a45) (TNode TEmpty (Some t55) TEmpty))))) FR'' (ret_pc ra) fc'' None m5 (seg_rom psegsUS) = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3'0) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2'0) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 Z_OK)) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegsUS) ∧ Malloc.c_brk (Malloc.s_ctx (ps_m pst4)) <> Malloc.BrkUntried ∧ frm0 fc'0 ∧ sd_alloc_n ((), sd_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2 ((Z.to_N (m32 (d_alloc_n d + 1)), (q2, req_fa (2 ^ wbits) 1)) :: d_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2)).2 (zg_tick (Some (Z.to_N (m32 (d_alloc_n d + 1)), G0 (m32 (d_alloc_n d + 1))), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (m32 (d_alloc_n d + 1))) (req_fa (2 ^ wbits) 1); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2) = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n (sd_alloc_n ((), sd_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2 ((Z.to_N (m32 (d_alloc_n d + 1)), (q2, req_fa (2 ^ wbits) 1)) :: d_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2)).2 (zg_tick (Some (Z.to_N (m32 (d_alloc_n d + 1)), G0 (m32 (d_alloc_n d + 1))), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (m32 (d_alloc_n d + 1))) (req_fa (2 ^ wbits) 1); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2))) ∧ d_alloc_n d <= d_alloc_n (sd_alloc_n ((), sd_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2 ((Z.to_N (m32 (d_alloc_n d + 1)), (q2, req_fa (2 ^ wbits) 1)) :: d_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2)).2 (zg_tick (Some (Z.to_N (m32 (d_alloc_n d + 1)), G0 (m32 (d_alloc_n d + 1))), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (m32 (d_alloc_n d + 1))) (req_fa (2 ^ wbits) 1); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2)) <= d_alloc_n d + 2 ∧ (∀ b : N, In b (map fst nb) → d_alloc_n d <= Z.of_N b < d_alloc_n (sd_alloc_n ((), sd_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2 ((Z.to_N (m32 (d_alloc_n d + 1)), (q2, req_fa (2 ^ wbits) 1)) :: d_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2)).2 (zg_tick (Some (Z.to_N (m32 (d_alloc_n d + 1)), G0 (m32 (d_alloc_n d + 1))), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (m32 (d_alloc_n d + 1))) (req_fa (2 ^ wbits) 1); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2))) ∧ List.NoDup (map fst nb) ∧ lbl_rel nb NL ∧ RHEAP pst4 (LB ++ NL ++ LBL) m' ∧ ps_so pst4 = ps_so st ∧ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' (sd_alloc_n ((), sd_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2 ((Z.to_N (m32 (d_alloc_n d + 1)), (q2, req_fa (2 ^ wbits) 1)) :: d_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2)).2 (zg_tick (Some (Z.to_N (m32 (d_alloc_n d + 1)), G0 (m32 (d_alloc_n d + 1))), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (m32 (d_alloc_n d + 1))) (req_fa (2 ^ wbits) 1); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2)) ∧ mem_inv psegsUS m' ∧ stk psegsUS m' lo (bv_unsigned sp) ∧ rw_cells psegsUS m' RERRNO [C4 errv] ∧ rauxv_ok m' ab ∧ - ((addr! (2^31))) <= Z_OK < (addr! (2^31)) ∧ Z_OK = Z_OK ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ Permutation.Permutation (map fst nb) (inf_blks (iset_window (iset_window_blk (iset_self_blk s (Z.to_N (d_alloc_n d))) (Some (Z.to_N (m32 (d_alloc_n d + 1))))) (arr_blit (iarr_u8_of (G0 (m32 (d_alloc_n d + 1))) 0 (2 ^ wbits)) 0 (is_window s) 0 (is_whave s)))) ∧ (∃ (b : N) (ow : option N) (A : arr), iset_window (iset_window_blk (iset_self_blk s (Z.to_N (d_alloc_n d))) (Some (Z.to_N (m32 (d_alloc_n d + 1))))) (arr_blit (iarr_u8_of (G0 (m32 (d_alloc_n d + 1))) 0 (2 ^ wbits)) 0 (is_window s) 0 (is_whave s)) = iset_window (iset_window_blk (iset_self_blk s b) ow) A ∧ arr_len A = match ow with | Some _ => 2 ^ wbits | None => arr_len (is_window s) end ∧ ∀ i : Z, 0 <= i < whave → arr_get A i = arr_get (is_window s) i) ∧ ∃ (blkS : block) (NS W' : Z), bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk (iset_window (iset_window_blk (iset_self_blk s (Z.to_N (d_alloc_n d))) (Some (Z.to_N (m32 (d_alloc_n d + 1))))) (arr_blit (iarr_u8_of (G0 (m32 (d_alloc_n d + 1))) 0 (2 ^ wbits)) 0 (is_window s) 0 (is_whave s)))) = Some blkS ∧ NS = blk_addr blkS + 32 ∧ In blkS NL ∧ NS + 7176 <= blk_addr blkS + blk_size blkS ∧ match is_window_blk (iset_window (iset_window_blk (iset_self_blk s (Z.to_N (d_alloc_n d))) (Some (Z.to_N (m32 (d_alloc_n d + 1))))) (arr_blit (iarr_u8_of (G0 (m32 (d_alloc_n d + 1))) 0 (2 ^ wbits)) 0 (is_window s) 0 (is_whave s))) with | Some bw => ∃ blkW : block, bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW ∧ W' = blk_addr blkW + 32 ∧ In blkW NL ∧ W' + 2 ^ wbits <= blk_addr blkW + blk_size blkW | None => W' = 0 end ∧ (W' = 0 ↔ win = 0) ∧ (dst + 112 <= NS ∨ NS + 7176 <= dst) ∧ (W' ≠ 0 → (dst + 112 <= W' ∨ W' + 2 ^ wbits <= dst) ∧ (NS + 7176 <= W' ∨ W' + 2 ^ wbits <= NS)) ∧ rw_cells psegsUS m' NS (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4 (NS + (nx - S)) b5) ∧ rw_cells psegsUS m' dst (zs_cells z0 NS (addr! AddrUS.f_fa_zalloc_hook) (addr! AddrUS.f_fa_zfree_hook) opq z1) ∧ (W' ≠ 0 → ∃ wb' : list byte, rw_cells psegsUS m' W' [CB (Z.to_nat (2 ^ wbits)) wb'] ∧ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS BRK SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh ZSB ISB DSB DISJ MU WM ST junk CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 GB2 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 A1 BRK3 FRM3 SO3 HDR1 RP3 RA1 RA2 RA3 RA4 RAh t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MI3 body1 RPm ST3 HP3 AEF3 ERR3 AUX3 q2 pst4 ms5 HR2 t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' FR'' fc'' m4 A2 BRK4 FRM4 HP4 SO4 body2 AEF4 MI4 ERR4 AUX4 RP4 RB1 RB2 RB3 RB4 RBh FAh FBh LWB ra5 t05 t15 t25 a25 a35 a45 a55 a65 a75 t35 t45 t55 t65 m5 MUT WMT MIT NSC DSC WCC ST5.
    pose proof (@ATOP_lo rc) as AL.
             pose proof (rclient_range_statics _ _ _ _ _ _ HP DSTR ltac:(dlia) ltac:(dlia)) as (DE & DA).
             assert (DA1 : dst + 112 <= PAEF_BLOCK \/ PAEF_BLOCK + 24 <= dst)
               by (apply apart_of_pointwise; [dlia| dlia| intros a Ha Hb; apply (DSTX a Ha); right; left; exact Hb]).
             assert (DA2 : dst + 112 <= PAEF_EXT \/ PAEF_EXT + 4096 <= dst)
               by (apply apart_of_pointwise; [dlia| dlia| intros a Ha Hb; apply (DSTX a Ha); right; right; exact Hb]).
             assert (STh : hide ((dst + 112 <= RERRNO \/ RERRNO + 4 <= dst) /\ (dst + 112 <= RAUXV_CELL \/ RAUXV_CELL + 8 <= dst)
                                 /\ (dst + 112 <= PAEF_BLOCK \/ PAEF_BLOCK + 24 <= dst) /\ (dst + 112 <= PAEF_EXT \/ PAEF_EXT + 4096 <= dst)))
               by (unfold hide; exact (conj DE (conj DA (conj DA1 DA2)))).
             clear DE DA DA1 DA2.
             destruct AEF4 as (AR4 & NC4 & EL4 & (rest4 & RL4 & EXT4)). unfold dd_tick in *.
             unfold PAEF_BLOCK, PAEF_EXT in AR4, NC4, EL4, EXT4, STh. unfold RERRNO in ERR4, STh. unfold RAUXV_CELL in STh.
             assert (AR5 : rw_cells psegsUS m5 (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)])
               by (unfold hide in STh, RAh, RBh; destruct STh as (_ & _ & S3 & _);
                   eapply rw_cells_transport; [exact AR4| exact MUT| exact WMT| cbn [disjoint_from]; simpl_sizes; dlia]).
             match type of NC4 with rw_cells _ _ ?X ?cs => assert (NC5 : rw_cells psegsUS m5 X cs)
               by (unfold hide in STh, RAh, RBh; destruct STh as (_ & _ & S3 & _);
                   eapply rw_cells_transport; [exact NC4| exact MUT| exact WMT| cbn [disjoint_from]; simpl_sizes; dlia]) end.
             match type of EL4 with rw_cells _ _ ?X ?cs => assert (EL5 : rw_cells psegsUS m5 X cs)
               by (unfold hide in STh, RAh, RBh; destruct STh as (_ & _ & S3 & _);
                   eapply rw_cells_transport; [exact EL4| exact MUT| exact WMT| cbn [disjoint_from]; simpl_sizes; dlia]) end.
             match type of EXT4 with rw_cells _ _ ?X ?cs => assert (EXT5 : rw_cells psegsUS m5 X cs)
               by (unfold hide in STh, RAh, RBh; destruct STh as (_ & _ & _ & S4);
                   eapply (rw_cells_transport_n _ _ _ _ _ 4096); [reflexivity| exact EXT4| exact MUT| exact WMT| cbn [disjoint_from]; dlia]) end.
             assert (ERR5 : rw_cells psegsUS m5 (addr! RERRNO) [C4 errv])
               by (unfold hide in STh, RAh, RBh; destruct STh as (S1 & _ & _ & _);
                   eapply rw_cells_transport; [exact ERR4| exact MUT| exact WMT| cbn [disjoint_from]; simpl_sizes; dlia]).
             assert (AUX5 : rauxv_ok m5 ab).    
             { unfold hide in STh, RAh, RBh; destruct STh as (_ & S2 & _ & _).
               eapply rauxv_ok_frame; [exact AUX4| exact MUT| exact WMT|].
               unfold RAUXV_CELL; cbn [app fst snd].
               constructor; [cbn [fst snd]; dliak|].
               constructor; [cbn [fst snd]; dliak|].
               constructor; [cbn [fst snd]; dliak| constructor]. }
             clear AR4 NC4 EL4 EXT4 ERR4 AUX4.
             do 17 eexists.
             exists [(Z.to_N (m32 (d_alloc_n d + 1)), (q2, req_fa (2^wbits) 1)); (Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state))],
                    [(q2, A2, req_fa (2^wbits) 1); (q1, A1, req_fa 1 SIZEOF_inflate_state)].
             split; [reflexivity|]. split; [exact BRK4|]. split; [exact FRM4|].
             split; [cbn [zg_tick app]; rewrite ?d_blocks_sd, ?sd_blocks_sd_blocks, ?d_alloc_n_sd; reflexivity|].
             split; [rewrite d_alloc_n_sd; cbn [zg_tick snd]; rewrite (m32_small (d_alloc_n d + 1)) by dlia; rewrite m32_small by dlia; dlia|].
             split; [rewrite d_alloc_n_sd; cbn [zg_tick snd]; rewrite (m32_small (d_alloc_n d + 1)) by dlia; rewrite m32_small by dlia; intros b [E|[E|[]]]; cbn [fst] in E; subst b; rewrite Z2N.id by dlia; dlia|].
             split; [rewrite (m32_small (d_alloc_n d + 1)) by dlia; constructor; [intros [E|[]]; apply Z2N.inj in E; dlia|]; constructor; [intros []| constructor]|].
             split; [cbn; repeat split; reflexivity|].
             split.
             { apply RHEAP_perm with (LB := (q2, A2, req_fa (2^wbits) 1) :: (q1, A1, req_fa 1 SIZEOF_inflate_state) :: LB ++ LBL).
               2: { eapply Permutation.perm_trans; [apply Permutation.perm_skip, Permutation.Permutation_middle|].
                    apply Permutation.Permutation_middle. }
               eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP4| exact MUT| exact WMT|].
               constructor; [apply rclient_write_ok_cons, rclient_write_ok_cons; eapply rclient_range_wok; [| | exact DSTR]; dlia|].
               constructor.
               { unfold rclient_write_ok. right; right. exists (q1, A1, req_fa 1 SIZEOF_inflate_state).
                 split; [right; left; reflexivity| cbn; unfold req_fa, SIZEOF_inflate_state; cbn; dlia]. }
               constructor; [| constructor]. unfold rclient_write_ok. right; right. exists (q2, A2, req_fa (2^wbits) 1).
               split; [left; reflexivity| cbn; unfold req_fa; dlia]. }
             exact (copy_walkU23_p4postb d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS BRK SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN ZSB ISB DSB MU WM ST junk CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 GB2 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 A1 BRK3 FRM3 SO3 HDR1 RP3 RA1 RA2 RA3 RA4 t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MI3 body1 RPm ST3 HP3 AEF3 ERR3 AUX3 q2 pst4 ms5 HR2 t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' FR'' fc'' m4 A2 BRK4 FRM4 HP4 SO4 body2 rest4 RL4 MI4 RP4 RB1 RB2 RB3 RB4 FAh FBh LWB ra5 t05 t15 t25 a25 a35 a45 a55 a65 a75 t35 t45 t55 t65 m5 MUT WMT MIT NSC DSC WCC ST5 AR5 NC5 EL5 EXT5 ERR5 AUX5).
  Qed.

  

  Lemma copy_walkU23_p4tail :
      forall (d : DS),
      forall (st : PState),
      forall (LB LBL : list block),
      forall (m : mem),
      forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo ab : Z),
      forall (errv : word),
      forall (s : inflate_state),
      forall (src dst S win : Z),
      forall (z0 z1 dj b1 b2 b2' b3 b4 b5 wb : list byte),
      forall (opq mode wbits whave lc dc nx : Z),
      forall (HP : RHEAP st (LB ++ LBL) m),
      forall (LBL0 : lbl_rel (d_blocks d) LBL),
      forall (m1 : mem),
      forall (AR : rw_cells psegsUS m1 (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)]),
      forall (NC : rw_cells psegsUS m1 ((addr! PAEF_BLOCK) + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))]),
      forall (EL : rw_cells psegsUS m1 ((addr! PAEF_BLOCK) + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))]),
      forall (rest : list byte),
      forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
      forall (EXT : rw_cells psegsUS m1 (addr! PAEF_EXT) [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]),
      forall (ERR : rw_cells psegsUS m1 (addr! RERRNO) [C4 errv]),
      forall (AUX : rauxv_ok m ab),
      forall (MI : mem_inv psegsUS m1),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (FRM : frm0 fc),
      forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
      forall (AN0 : 0 <= d_alloc_n d),
      forall (AN1 : d_alloc_n d + 2 < 2 ^ 31),
      forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
      forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
      forall (BRK : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried),
      forall (SRC0 : 0 < src),
      forall (SRCH : src + 112 <= 2 ^ 47),
      forall (SRC8 : src mod 8 = 0),
      forall (SRCR : rclient_range (LB ++ LBL) (bv_unsigned sp) src 112),
      forall (SRCX : no_hookX src 112),
      forall (S0 : 0 < S),
      forall (SH47 : S + 7176 <= 2 ^ 47),
      forall (S8 : S mod 8 = 0),
      forall (SR : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176),
      forall (SX : no_hookX S 7176),
      forall (MD : 0 <= mode < 2 ^ 31),
      forall (WBR : 0 <= wbits < 2 ^ 32),
      forall (NX : codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH),
      forall (LCR : 0 <= lc < 2 ^ 64),
      forall (DCR : 0 <= dc < 2 ^ 64),
      forall (WIN0 : 0 <= win),
      forall (DST0 : 0 < dst),
      forall (DSTH : dst + 112 <= 2 ^ 47),
      forall (DST8 : dst mod 8 = 0),
      forall (DSTR : rclient_range (LB ++ LBL) (bv_unsigned sp) dst 112),
      forall (DSTX : no_libX dst 112),
      forall (DSTA : dst + 112 <= ab),
      forall (DJ3 : win ≠ 0 → dst + 112 <= win ∨ win + 2 ^ wbits <= dst),
      forall (HMD : is_mode s = mode),
      forall (HWB : is_wbits s = wbits),
      forall (HWH : is_whave s = whave),
      forall (wbk : Prog.blk),
      forall (HIWB : is_window_blk s = Some wbk),
      forall (HWIN : win = 0 ↔ Some wbk = None),
      forall (LDh : hide (in_codes S lc ↔ in_codes S dc)),
      forall (ZSB : 0 <= src ∧ src + 112 <= 2 ^ 64),
      forall (ISB : 0 <= S ∧ S + 7176 <= 2 ^ 64),
      forall (DSB : 0 <= dst ∧ dst + 112 <= 2 ^ 64),
      forall (DISJ : hide ((bv_unsigned sp <= src ∨ src + 112 <= ATOP) ∧ (bv_unsigned sp <= S ∨ S + 7176 <= ATOP) ∧ (bv_unsigned sp <= dst ∨ dst + 112 <= ATOP) ∧ (dst + 112 <= src ∨ src + 112 <= dst) ∧ (dst + 112 <= S ∨ S + 7176 <= dst))),
      forall (MU : munch [(bv_unsigned sp + -48, bv_unsigned sp)] m m1),
      forall (WM : wmono psegsUS m m1),
      forall (ST : stk psegsUS m1 lo (bv_unsigned sp + -48)),
      forall (junk : list byte),
      forall (CHK : 16180 <= mode <= 16211),
      forall (B0 : 16180 <= mode),
      forall (B1 : mode <= 16211),
      forall (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp - 48),
      forall (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc lo ab),
      forall (GB1 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
      forall (WNZ : win ≠ 0),
      forall (WB15 : 0 <= wbits <= 23),
      forall (WINH : win + 2 ^ wbits <= 2 ^ 47),
      forall (WRANGE : rclient_range (LB ++ LBL) (bv_unsigned sp) win (2 ^ wbits)),
      forall (WNX : no_hookX win (2 ^ wbits)),
      forall (WHV : 0 <= whave <= 2 ^ wbits),
      forall (PW1 : 0 < 2 ^ wbits),
      forall (PW2 : 2 ^ wbits <= 2 ^ 23),
      forall (GB2 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (m32 (d_alloc_n d + 1)) = false),
      forall (q1 : bptr),
      forall (pst3 : PState),
      forall (ms3 : machine_state),
      forall (HR : evt psegsUS (λ ms'' : machine_state, ∃ (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' s0 (Z_to_bv 64 S) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 dst) (Z_to_bv 64 7176) (Z_to_bv 64 src) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c)))) fc' None m' (seg_rom psegsUS) ∧ Malloc.c_brk (Malloc.s_ctx (ps_m pst3)) <> Malloc.BrkUntried ∧ frm0 fc' ∧ RHEAP pst3 ((q1, A, req_fa 1 7176) :: LB ++ LBL) m' ∧ ps_so pst3 = ps_so st ∧ rw_cells psegsUS m' A [C8 (Z_to_bv 64 (1 * 7176))] ∧ (∃ body : list byte, rw_cells psegsUS m' (A + 32) [CB (Z.to_nat (1 * 7176)) body]) ∧ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' (dd_tick d) ∧ mem_inv psegsUS m' ∧ stk psegsUS m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) ∧ rw_cells psegsUS m' RERRNO [C4 errv] ∧ rauxv_ok m' ab ∧ rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) hook_X m1 m') ms3),
      forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      forall (FR' : bvmap 5 word),
      forall (fc' : bv 32),
      forall (m3 : mem),
      forall (A1 : Z),
      forall (BRK3 : Malloc.c_brk (Malloc.s_ctx (ps_m pst3)) <> Malloc.BrkUntried),
      forall (FRM3 : frm0 fc'),
      forall (SO3 : ps_so pst3 = ps_so st),
      forall (HDR1 : rw_cells psegsUS m3 A1 [C8 (Z_to_bv 64 (1 * 7176))]),
      forall (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 48) hook_X m1 m3),
      forall (RA1 : 0 < A1),
      forall (RA2 : A1 mod 16 = 0),
      forall (RA3 : 0 <= 32 + 1 * 7176),
      forall (RA4 : A1 + (32 + 1 * 7176) <= ATOP),
      forall (RAh : hide (A1 + (32 + 1 * 7176) <= (addr! AddrUS.img_lo) ∨ (addr! AddrUS.img_hi) <= A1)),
      forall (t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z : word),
      forall (m3z : mem),
      forall (MUz : munch [(A1 + 32, A1 + 32 + 7176)] m3 m3z),
      forall (WMz : wmono psegsUS m3 m3z),
      forall (MI3 : mem_inv psegsUS m3z),
      forall (body1 : list byte),
      forall (RPm : rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m3 m3z),
      forall (ST3 : stk psegsUS m3z lo (bv_unsigned sp - 48)),
      forall (HP3 : RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m3z),
      forall (AEF3 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m3z (dd_tick d)),
      forall (ERR3 : rw_cells psegsUS m3z RERRNO [C4 errv]),
      forall (AUX3 : rauxv_ok m3z ab),
      forall (q2 : bptr),
      forall (pst4 : PState),
      forall (ms5 : machine_state),
      forall (HR2 : evt psegsUS (λ ms'' : machine_state, ∃ (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0xcc))) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' (Z_to_bv 64 (A1 + 32)) (Z_to_bv 64 S) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 dst) (Z_to_bv 64 7176) (Z_to_bv 64 src) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0xcc)))) fc' None m' (seg_rom psegsUS) ∧ Malloc.c_brk (Malloc.s_ctx (ps_m pst4)) <> Malloc.BrkUntried ∧ frm0 fc' ∧ RHEAP pst4 ((q2, A, req_fa (2 ^ wbits) 1) :: (q1, A1, req_fa 1 7176) :: LB ++ LBL) m' ∧ ps_so pst4 = ps_so pst3 ∧ rw_cells psegsUS m' A [C8 (Z_to_bv 64 (2 ^ wbits * 1))] ∧ (∃ body : list byte, rw_cells psegsUS m' (A + 32) [CB (Z.to_nat (2 ^ wbits * 1)) body]) ∧ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' (dd_tick (dd_tick d)) ∧ mem_inv psegsUS m' ∧ stk psegsUS m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) ∧ rw_cells psegsUS m' RERRNO [C4 errv] ∧ rauxv_ok m' ab ∧ rpres ((q1, A1, req_fa 1 7176) :: LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) hook_X m3z m') ms5),
      forall (t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' : word),
      forall (FR'' : bvmap 5 word),
      forall (fc'' : bv 32),
      forall (m4 : mem),
      forall (A2 : Z),
      forall (BRK4 : Malloc.c_brk (Malloc.s_ctx (ps_m pst4)) <> Malloc.BrkUntried),
      forall (FRM4 : frm0 fc''),
      forall (HP4 : RHEAP pst4 ((q2, A2, req_fa (2 ^ wbits) 1) :: (q1, A1, req_fa 1 7176) :: LB ++ LBL) m4),
      forall (SO4 : ps_so pst4 = ps_so pst3),
      forall (HDR2 : rw_cells psegsUS m4 A2 [C8 (Z_to_bv 64 (2 ^ wbits * 1))]),
      forall (body2 : list byte),
      forall (BODY2 : rw_cells psegsUS m4 (A2 + 32) [CB (Z.to_nat (2 ^ wbits * 1)) body2]),
      forall (AEF4 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m4 (dd_tick (dd_tick d))),
      forall (MI4 : mem_inv psegsUS m4),
      forall (ST4 : stk psegsUS m4 lo (bv_unsigned sp - 48)),
      forall (ERR4 : rw_cells psegsUS m4 RERRNO [C4 errv]),
      forall (AUX4 : rauxv_ok m4 ab),
      forall (RP4 : rpres ((q1, A1, req_fa 1 7176) :: LB ++ LBL) (bv_unsigned sp - 48) hook_X m3z m4),
      forall (RB1 : 0 < A2),
      forall (RB2 : A2 mod 16 = 0),
      forall (RB3 : 0 <= 32 + 2 ^ wbits * 1),
      forall (RB4 : A2 + (32 + 2 ^ wbits * 1) <= ATOP),
      forall (RBh : hide (A2 + (32 + 2 ^ wbits * 1) <= (addr! AddrUS.img_lo) ∨ (addr! AddrUS.img_hi) <= A2)),
      forall (ZS4 : rw_cells psegsUS m4 src (zs_cells z0 S (addr! AddrUS.f_fa_zalloc_hook) (addr! AddrUS.f_fa_zfree_hook) opq z1)),
      forall (IS4 : rw_cells psegsUS m4 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5)),
      forall (DST4 : rw_cells psegsUS m4 dst [CB 112 dj]),
      forall (WC4 : hide (rw_cells psegsUS m4 win [CB (Z.to_nat (2 ^ wbits)) wb])),
      forall (NSB4 : hide (rw_cells psegsUS m4 (A1 + 32) [CB (Z.to_nat (1 * 7176)) body1])),
      forall (FR4 : rw_cells psegsUS m4 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
      forall (FAh : hide ((A1 + (32 + 1 * 7176) <= src ∨ src + 112 <= A1) ∧ (A1 + (32 + 1 * 7176) <= S ∨ S + 7176 <= A1) ∧ (A1 + (32 + 1 * 7176) <= dst ∨ dst + 112 <= A1) ∧ (A1 + (32 + 1 * 7176) <= win ∨ win + 2 ^ wbits <= A1))),
      forall (FBh : hide ((A2 + (32 + 2 ^ wbits * 1) <= src ∨ src + 112 <= A2) ∧ (A2 + (32 + 2 ^ wbits * 1) <= S ∨ S + 7176 <= A2) ∧ (A2 + (32 + 2 ^ wbits * 1) <= dst ∨ dst + 112 <= A2) ∧ (A2 + (32 + 2 ^ wbits * 1) <= win ∨ win + 2 ^ wbits <= A2) ∧ (A2 + (32 + 2 ^ wbits * 1) <= A1 ∨ A1 + (32 + 1 * 7176) <= A2))),
      forall (LWB : length wb = Z.to_nat (2 ^ wbits)),
      evt psegsUS (λ ms' : machine_state, implM psegsUS ((modify (λ d0 : DS, sd_alloc_n d0 (zg_tick (Some (Z.to_N (m32 (d_alloc_n d + 1)), G0 (m32 (d_alloc_n d + 1))), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (m32 (d_alloc_n d + 1))) (req_fa (2 ^ wbits) 1); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2));;; ret (Some (iset_window (iset_window_blk (iset_self_blk s (Z.to_N (d_alloc_n d))) (Some (Z.to_N (m32 (d_alloc_n d + 1))))) (arr_blit (iarr_u8_of (G0 (m32 (d_alloc_n d + 1))) 0 (2 ^ wbits)) 0 (is_window s) 0 (is_whave s))), Z_OK)) ((), sd_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2 ((Z.to_N (m32 (d_alloc_n d + 1)), (q2, req_fa (2 ^ wbits) 1)) :: d_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2)).2) pst4 (λ (r : option inflate_state * Z * DS) (st' : PState) (ms'0 : machine_state), let '(os, rcv, d') := r in ∃ (t0'0 t1'0 t2'0 a1 a2'0 a3'0 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3'0) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2'0) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 rcv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegsUS) ∧ Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried ∧ frm0 fc'0 ∧ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') ∧ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 2 ∧ (∀ b : N, In b (map fst nb) → d_alloc_n d <= Z.of_N b < d_alloc_n d') ∧ List.NoDup (map fst nb) ∧ lbl_rel nb NL ∧ RHEAP st' (LB ++ NL ++ LBL) m' ∧ ps_so st' = ps_so st ∧ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d' ∧ mem_inv psegsUS m' ∧ stk psegsUS m' lo (bv_unsigned sp) ∧ rw_cells psegsUS m' RERRNO [C4 errv] ∧ rauxv_ok m' ab ∧ - ((addr! (2^31))) <= rcv < (addr! (2^31)) ∧ match os with | Some s' => rcv = Z_OK ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ Permutation.Permutation (map fst nb) (inf_blks s') ∧ (∃ (b : N) (ow : option N) (A : arr), s' = iset_window (iset_window_blk (iset_self_blk s b) ow) A ∧ arr_len A = match ow with | Some _ => 2 ^ wbits | None => arr_len (is_window s) end ∧ ∀ i : Z, 0 <= i < whave → arr_get A i = arr_get (is_window s) i) ∧ ∃ (blkS : block) (NS W' : Z), bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk s') = Some blkS ∧ NS = blk_addr blkS + 32 ∧ In blkS NL ∧ NS + 7176 <= blk_addr blkS + blk_size blkS ∧ match is_window_blk s' with | Some bw => ∃ blkW : block, bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW ∧ W' = blk_addr blkW + 32 ∧ In blkW NL ∧ W' + 2 ^ wbits <= blk_addr blkW + blk_size blkW | None => W' = 0 end ∧ (W' = 0 ↔ win = 0) ∧ (dst + 112 <= NS ∨ NS + 7176 <= dst) ∧ (W' ≠ 0 → (dst + 112 <= W' ∨ W' + 2 ^ wbits <= dst) ∧ (NS + 7176 <= W' ∨ W' + 2 ^ wbits <= NS)) ∧ rw_cells psegsUS m' NS (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4 (NS + (nx - S)) b5) ∧ rw_cells psegsUS m' dst (zs_cells z0 NS (addr! AddrUS.f_fa_zalloc_hook) (addr! AddrUS.f_fa_zfree_hook) opq z1) ∧ (W' ≠ 0 → ∃ wb' : list byte, rw_cells psegsUS m' W' [CB (Z.to_nat (2 ^ wbits)) wb'] ∧ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb) | None => rcv ≠ Z_OK ∧ nb = [] ∧ NL = [] ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ ∃ dj' : list byte, rw_cells psegsUS m' dst [CB 112 dj'] end) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'') TEmpty) (Some a5'') TEmpty) (Some t2'') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some (Z_to_bv 64 (A2 + 32))) TEmpty) (Some a1'') (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0xcc)))) (TNode (TNode (TNode TEmpty (Some a7'') TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0'') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3'') (TNode TEmpty (Some t4'') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'') TEmpty) (Some (Z_to_bv 64 (A1 + 32))) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some (Z_to_bv 64 src)) TEmpty) (Some a2'') (TNode TEmpty (Some t3'') TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -48))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 dst)) TEmpty) (Some (Z_to_bv 64 (A2 + 32))) (TNode TEmpty (Some s10) TEmpty)) (Some t1'') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'') (TNode TEmpty (Some t5'') TEmpty))))) FR'' (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x140))) fc'' None m4 (seg_rom psegsUS)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS BRK SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh ZSB ISB DSB DISJ MU WM ST junk CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 GB2 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 A1 BRK3 FRM3 SO3 HDR1 RP3 RA1 RA2 RA3 RA4 RAh t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MI3 body1 RPm ST3 HP3 AEF3 ERR3 AUX3 q2 pst4 ms5 HR2 t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' FR'' fc'' m4 A2 BRK4 FRM4 HP4 SO4 HDR2 body2 BODY2 AEF4 MI4 ST4 ERR4 AUX4 RP4 RB1 RB2 RB3 RB4 RBh ZS4 IS4 DST4 WC4 NSB4 FR4 FAh FBh LWB.
    pose proof (@ATOP_lo rc) as AL.
              
             eapply copy_tail23 with (W := A2 + 32) (win := win) (wbits := wbits) (whave := whave) (mode := mode) (lc := lc) (dc := dc)
               (nx := nx) (za := AddrUS.f_fa_zalloc_hook) (zf := AddrUS.f_fa_zfree_hook) (opq := opq) (z0 := z0) (z1 := z1) (dj := dj)
               (b1 := b1) (b2 := b2) (b2' := b2') (b3 := b3) (b4 := b4) (b5 := b5) (body := body1) (wb := wb) (wbody := body2).
              
             1: (dlia).
             1: (dlia).
             1: (dlia).
             1: (dlia).
             1: (dlia).
             1: (dlia).
             1: (dlia).
             1: (dlia).
             1: (dlia).
             1: (dlia).
             1: (dlia).
             1: (unfold codes_lo, CODE_SIZE, ENOUGH, ENOUGH_LENS, ENOUGH_DISTS, IS_CODES in NX; cbn in NX; dlia).
             1: (dlia).
             1: (dlia).
             1: ( 
                 intros IL; unfold hide in LDh; apply (proj1 LDh) in IL;
                 unfold in_codes, codes_last, codes_lo, CODE_SIZE in IL |- *; dlia).
             1: (split; intros; dlia).
             1: (dlia).
             1: (dlia).
             1: (intros _; split; [dlia| split; [dlia| split; dlia]]
                ).
             1: (unfold hide in DISJ; destruct DISJ as (_ & _ & _ & D1 & _); first [solve [clear - D1; lia] | dlia]).
             1: (unfold hide in DISJ; destruct DISJ as (_ & _ & _ & _ & D2); first [solve [clear - D2; lia] | dlia]).
             1: (unfold hide in FAh; destruct FAh as (_ & _ & F3 & _); first [solve [clear - F3; lia] | dlia]).
             1: (unfold hide in FAh; destruct FAh as (F1 & _ & _ & _); first [solve [clear - F1; lia] | dlia]).
             1: (unfold hide in FAh; destruct FAh as (_ & F2 & _ & _); first [solve [clear - F2; lia] | dlia]).
             1: (intros _; unfold hide in FAh, FBh; destruct FAh as (_ & _ & _ & F4); destruct FBh as (_ & G2 & G3 & G4 & G5);
                 destruct (DJ3 WNZ) as [D3|D3];
                 (split; [first [solve [clear - D3; lia] | dlia]| split; [first [solve [clear - G3; lia] | dlia]|
                  split; [first [solve [clear - F4; lia] | dlia]| split; [first [solve [clear - G5; lia] | dlia]|
                  split; [first [solve [clear - G2; lia] | dlia]| first [solve [clear - G4; lia] | dlia]]]]]])).
             1: (exact ZS4).
             1: (exact IS4).
             1: (exact DST4).
             1: (unfold hide in NSB4; exact NSB4).
             1: (intros _; unfold hide in WC4; split; [exact WC4| rewrite Z.mul_1_r in BODY2; exact BODY2]).
             1: (exact MI4).
             intros ra5 t05 t15 t25 a25 a35 a45 a55 a65 a75 t35 t45 t55 t65 m5 MUT WMT MIT NSC DSC WCC.
              
             rewrite (issued_eq_02 S _ lc dc LDh) in NSC.
             unfold WALL, wlen in MUT. rewrite (proj2 (Z.eqb_neq (A2 + 32) 0)) in MUT by dlia.
             specialize (WCC ltac:(dlia)).
             clear ZS4 IS4 DST4 NSB4 WC4 BODY2 HDR2.
              
             match type of FR4 with rw_cells _ _ ?A ?cs =>
               assert (FR5 : rw_cells psegsUS m5 A cs)
                 by (unfold hide in DISJ; destruct DISJ as (_ & _ & DB & _ & _);
                     eapply rw_cells_transport; [exact FR4| exact MUT| exact WMT| cbn [disjoint_from]; simpl_sizes; dlia])
             end.
             assert (ST5 : stk psegsUS m5 lo (bv_unsigned sp - 48))
               by (unfold hide in DISJ; destruct DISJ as (_ & _ & DB & _ & _);
                   eapply stk_transport_disjoint; [exact ST4| exact MUT| exact WMT| cbn [disjoint_from]; dlia]).
             clear FR4 ST4.
              
             zstep.
             zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR5 ST5 (bv_unsigned sp). zstep. zstep.
             apply evt_done.
             apply implM_modify_ret'. apply evt_done.
              
                 
                exact (copy_walkU23_p4post d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS BRK SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh ZSB ISB DSB DISJ MU WM ST junk CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 GB2 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 A1 BRK3 FRM3 SO3 HDR1 RP3 RA1 RA2 RA3 RA4 RAh t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MI3 body1 RPm ST3 HP3 AEF3 ERR3 AUX3 q2 pst4 ms5 HR2 t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' FR'' fc'' m4 A2 BRK4 FRM4 HP4 SO4 body2 AEF4 MI4 ERR4 AUX4 RP4 RB1 RB2 RB3 RB4 RBh FAh FBh LWB ra5 t05 t15 t25 a25 a35 a45 a55 a65 a75 t35 t45 t55 t65 m5 MUT WMT MIT NSC DSC WCC ST5).
  Qed.

   
  Lemma copy_walkU23_p4c :
      forall (d : DS),
      forall (st : PState),
      forall (LB LBL : list block),
      forall (m : mem),
      forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo ab : Z),
      forall (errv : word),
      forall (s : inflate_state),
      forall (src dst S win : Z),
      forall (z0 z1 dj b1 b2 b2' b3 b4 b5 wb : list byte),
      forall (opq mode wbits whave lc dc nx : Z),
      forall (HP : RHEAP st (LB ++ LBL) m),
      forall (LBL0 : LibBlkMap.lbl_rel (d_blocks d) LBL),
      forall (m1 : mem),
      forall (AR : rw_cells psegsUS m1 (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)]),
      forall (NC : rw_cells psegsUS m1 ((addr! PAEF_BLOCK) + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))]),
      forall (EL : rw_cells psegsUS m1 ((addr! PAEF_BLOCK) + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))]),
      forall (rest : list byte),
      forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
      forall (EXT : rw_cells psegsUS m1 (addr! PAEF_EXT) [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]),
      forall (ERR : rw_cells psegsUS m1 (addr! RERRNO) [C4 errv]),
      forall (AUX : rauxv_ok m ab),
      forall (MI : mem_inv psegsUS m1),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (FRM : frm0 fc),
      forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
      forall (AN0 : 0 <= d_alloc_n d),
      forall (AN1 : d_alloc_n d + 2 < 2 ^ 31),
      forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
      forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
      forall (BRK : Malloc.c_brk (Malloc.s_ctx (ps_m st)) ≠ Malloc.BrkUntried),
      forall (SRC0 : 0 < src),
      forall (SRCH : src + 112 <= 2 ^ 47),
      forall (SRC8 : src mod 8 = 0),
      forall (SRCR : rclient_range (LB ++ LBL) (bv_unsigned sp) src 112),
      forall (SRCX : no_hookX src 112),
      forall (S0 : 0 < S),
      forall (SH47 : S + 7176 <= 2 ^ 47),
      forall (S8 : S mod 8 = 0),
      forall (SR : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176),
      forall (SX : no_hookX S 7176),
      forall (MD : 0 <= mode < 2 ^ 31),
      forall (WBR : 0 <= wbits < 2 ^ 32),
      forall (NX : codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH),
      forall (LCR : 0 <= lc < 2 ^ 64),
      forall (DCR : 0 <= dc < 2 ^ 64),
      forall (WIN0 : 0 <= win),
      forall (DST0 : 0 < dst),
      forall (DSTH : dst + 112 <= 2 ^ 47),
      forall (DST8 : dst mod 8 = 0),
      forall (DSTR : rclient_range (LB ++ LBL) (bv_unsigned sp) dst 112),
      forall (DSTX : no_libX dst 112),
      forall (DSTA : dst + 112 <= ab),
      forall (DJ3 : win ≠ 0 → dst + 112 <= win ∨ win + 2 ^ wbits <= dst),
      forall (HMD : is_mode s = mode),
      forall (HWB : is_wbits s = wbits),
      forall (HWH : is_whave s = whave),
      forall (wbk : Prog.blk),
      forall (HIWB : is_window_blk s = Some wbk),
      forall (HWIN : win = 0 ↔ Some wbk = None),
      forall (LDh : hide (in_codes S lc ↔ in_codes S dc)),
      forall (ZSB : 0 <= src ∧ src + 112 <= 2 ^ 64),
      forall (ISB : 0 <= S ∧ S + 7176 <= 2 ^ 64),
      forall (DSB : 0 <= dst ∧ dst + 112 <= 2 ^ 64),
      forall (DISJ : hide ((bv_unsigned sp <= src ∨ src + 112 <= ATOP) ∧ (bv_unsigned sp <= S ∨ S + 7176 <= ATOP) ∧ (bv_unsigned sp <= dst ∨ dst + 112 <= ATOP) ∧ (dst + 112 <= src ∨ src + 112 <= dst) ∧ (dst + 112 <= S ∨ S + 7176 <= dst))),
      forall (MU : munch [(bv_unsigned sp + -48, bv_unsigned sp)] m m1),
      forall (WM : wmono psegsUS m m1),
      forall (ST : stk psegsUS m1 lo (bv_unsigned sp + -48)),
      forall (junk : list byte),
      forall (CHK : 16180 <= mode <= 16211),
      forall (B0 : 16180 <= mode),
      forall (B1 : mode <= 16211),
      forall (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp - 48),
      forall (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc lo ab),
      forall (GB1 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
      forall (WNZ : win ≠ 0),
      forall (WB15 : 0 <= wbits <= 23),
      forall (WINH : win + 2 ^ wbits <= 2 ^ 47),
      forall (WRANGE : rclient_range (LB ++ LBL) (bv_unsigned sp) win (2 ^ wbits)),
      forall (WNX : no_hookX win (2 ^ wbits)),
      forall (WHV : 0 <= whave <= 2 ^ wbits),
      forall (PW1 : 0 < 2 ^ wbits),
      forall (PW2 : 2 ^ wbits <= 2 ^ 23),
      forall (GB2 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (m32 (d_alloc_n d + 1)) = false),
      forall (q1 : bptr),
      forall (pst3 : PState),
      forall (ms3 : machine_state),
      forall (HR : evt psegsUS (λ ms'' : machine_state, ∃ (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' s0 (Z_to_bv 64 S) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 dst) (Z_to_bv 64 7176) (Z_to_bv 64 src) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c)))) fc' None m' (seg_rom psegsUS) ∧ Malloc.c_brk (Malloc.s_ctx (ps_m pst3)) ≠ Malloc.BrkUntried ∧ frm0 fc' ∧ RHEAP pst3 ((q1, A, req_fa 1 7176) :: LB ++ LBL) m' ∧ ps_so pst3 = ps_so st ∧ rw_cells psegsUS m' A [C8 (Z_to_bv 64 (1 * 7176))] ∧ (∃ body : list byte, rw_cells psegsUS m' (A + 32) [CB (Z.to_nat (1 * 7176)) body]) ∧ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' (dd_tick d) ∧ mem_inv psegsUS m' ∧ stk psegsUS m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) ∧ rw_cells psegsUS m' RERRNO [C4 errv] ∧ rauxv_ok m' ab ∧ rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) hook_X m1 m') ms3),
      forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      forall (FR' : bvmap 5 word),
      forall (fc' : bv 32),
      forall (m3 : mem),
      forall (A1 : Z),
      forall (BRK3 : Malloc.c_brk (Malloc.s_ctx (ps_m pst3)) ≠ Malloc.BrkUntried),
      forall (FRM3 : frm0 fc'),
      forall (SO3 : ps_so pst3 = ps_so st),
      forall (HDR1 : rw_cells psegsUS m3 A1 [C8 (Z_to_bv 64 (1 * 7176))]),
      forall (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 48) hook_X m1 m3),
      forall (RA1 : 0 < A1),
      forall (RA2 : A1 mod 16 = 0),
      forall (RA3 : 0 <= 32 + 1 * 7176),
      forall (RA4 : A1 + (32 + 1 * 7176) <= ATOP),
      forall (RAh : hide (A1 + (32 + 1 * 7176) <= (addr! AddrUS.img_lo) ∨ (addr! AddrUS.img_hi) <= A1)),
      forall (t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z : word),
      forall (m3z : mem),
      forall (MUz : munch [(A1 + 32, A1 + 32 + 7176)] m3 m3z),
      forall (WMz : wmono psegsUS m3 m3z),
      forall (MI3 : mem_inv psegsUS m3z),
      forall (body1 : list byte),
      forall (BODY1 : rw_cells psegsUS m3z (A1 + 32) [CB (Z.to_nat 7176) body1]),
      forall (RPm : rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m3 m3z),
      forall (ZS3 : rw_cells psegsUS m3z src (zs_cells z0 S (addr! AddrUS.f_fa_zalloc_hook) (addr! AddrUS.f_fa_zfree_hook) opq z1)),
      forall (IS3 : rw_cells psegsUS m3z S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5)),
      forall (DST3 : rw_cells psegsUS m3z dst [CB 112 dj]),
      forall (WC3 : hide (rw_cells psegsUS m3z win [CB (Z.to_nat (2 ^ wbits)) wb])),
      forall (FR1 : rw_cells psegsUS m3z (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
      forall (ST3 : stk psegsUS m3z lo (bv_unsigned sp - 48)),
      forall (HP3 : RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m3z),
      forall (AEF3 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m3z (dd_tick d)),
      forall (ERR3 : rw_cells psegsUS m3z RERRNO [C4 errv]),
      forall (AUX3 : rauxv_ok m3z ab),
      forall (q2 : bptr),
      forall (pst4 : PState),
      forall (ms5 : machine_state),
      forall (HR2 : evt psegsUS (λ ms'' : machine_state, ∃ (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0xcc))) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' (Z_to_bv 64 (A1 + 32)) (Z_to_bv 64 S) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 dst) (Z_to_bv 64 7176) (Z_to_bv 64 src) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0xcc)))) fc' None m' (seg_rom psegsUS) ∧ Malloc.c_brk (Malloc.s_ctx (ps_m pst4)) ≠ Malloc.BrkUntried ∧ frm0 fc' ∧ RHEAP pst4 ((q2, A, req_fa (2 ^ wbits) 1) :: (q1, A1, req_fa 1 7176) :: LB ++ LBL) m' ∧ ps_so pst4 = ps_so pst3 ∧ rw_cells psegsUS m' A [C8 (Z_to_bv 64 (2 ^ wbits * 1))] ∧ (∃ body : list byte, rw_cells psegsUS m' (A + 32) [CB (Z.to_nat (2 ^ wbits * 1)) body]) ∧ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' (dd_tick (dd_tick d)) ∧ mem_inv psegsUS m' ∧ stk psegsUS m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) ∧ rw_cells psegsUS m' RERRNO [C4 errv] ∧ rauxv_ok m' ab ∧ rpres ((q1, A1, req_fa 1 7176) :: LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) hook_X m3z m') ms5),
      forall (t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' : word),
      forall (FR'' : bvmap 5 word),
      forall (fc'' : bv 32),
      forall (m4 : mem),
      forall (A2 : Z),
      forall (BRK4 : Malloc.c_brk (Malloc.s_ctx (ps_m pst4)) ≠ Malloc.BrkUntried),
      forall (FRM4 : frm0 fc''),
      forall (HP4 : RHEAP pst4 ((q2, A2, req_fa (2 ^ wbits) 1) :: (q1, A1, req_fa 1 7176) :: LB ++ LBL) m4),
      forall (SO4 : ps_so pst4 = ps_so pst3),
      forall (HDR2 : rw_cells psegsUS m4 A2 [C8 (Z_to_bv 64 (2 ^ wbits * 1))]),
      forall (body2 : list byte),
      forall (BODY2 : rw_cells psegsUS m4 (A2 + 32) [CB (Z.to_nat (2 ^ wbits * 1)) body2]),
      forall (AEF4 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m4 (dd_tick (dd_tick d))),
      forall (MI4 : mem_inv psegsUS m4),
      forall (ST4 : stk psegsUS m4 lo (bv_unsigned sp - 48)),
      forall (ERR4 : rw_cells psegsUS m4 RERRNO [C4 errv]),
      forall (AUX4 : rauxv_ok m4 ab),
      forall (RP4 : rpres ((q1, A1, req_fa 1 7176) :: LB ++ LBL) (bv_unsigned sp - 48) hook_X m3z m4),
      forall (RB1 : 0 < A2),
      forall (RB2 : A2 mod 16 = 0),
      forall (RB3 : 0 <= 32 + 2 ^ wbits * 1),
      forall (RB4 : A2 + (32 + 2 ^ wbits * 1) <= ATOP),
      forall (RBh : hide (A2 + (32 + 2 ^ wbits * 1) <= (addr! AddrUS.img_lo) ∨ (addr! AddrUS.img_hi) <= A2)),
      evt psegsUS (λ ms'1 : machine_state, implM psegsUS ((modify (λ d0 : DS, sd_alloc_n d0 (zg_tick (Some (Z.to_N (m32 (d_alloc_n d + 1)), G0 (m32 (d_alloc_n d + 1))), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (m32 (d_alloc_n d + 1))) (req_fa (2 ^ wbits) 1); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2));;; ret (Some (iset_window (iset_window_blk (iset_self_blk s (Z.to_N (d_alloc_n d))) (Some (Z.to_N (m32 (d_alloc_n d + 1))))) (arr_blit (iarr_u8_of (G0 (m32 (d_alloc_n d + 1))) 0 (2 ^ wbits)) 0 (is_window s) 0 (is_whave s))), Z_OK)) ((), sd_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2 ((Z.to_N (m32 (d_alloc_n d + 1)), (q2, req_fa (2 ^ wbits) 1)) :: d_blocks (Some q2, sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2)).2) pst4 (λ (r : option inflate_state * Z * DS) (st' : PState) (ms'2 : machine_state), let '(os, rcv, d') := r in ∃ (t0'0 t1'0 t2'0 a1 a2'0 a3'0 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), ms'2 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3'0) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2'0) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 rcv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegsUS) ∧ Malloc.c_brk (Malloc.s_ctx (ps_m st')) ≠ Malloc.BrkUntried ∧ frm0 fc'0 ∧ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') ∧ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 2 ∧ (∀ b : N, In b (map fst nb) → d_alloc_n d <= Z.of_N b < d_alloc_n d') ∧ List.NoDup (map fst nb) ∧ LibBlkMap.lbl_rel nb NL ∧ RHEAP st' (LB ++ NL ++ LBL) m' ∧ ps_so st' = ps_so st ∧ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d' ∧ mem_inv psegsUS m' ∧ stk psegsUS m' lo (bv_unsigned sp) ∧ rw_cells psegsUS m' RERRNO [C4 errv] ∧ rauxv_ok m' ab ∧ - ((addr! (2^31))) <= rcv < (addr! (2^31)) ∧ match os with | Some s'1 => rcv = Z_OK ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ Permutation.Permutation (map fst nb) (inf_blks s'1) ∧ (∃ (b : N) (ow : option N) (A : arr), s'1 = iset_window (iset_window_blk (iset_self_blk s b) ow) A ∧ arr_len A = match ow with | Some _ => 2 ^ wbits | None => arr_len (is_window s) end ∧ ∀ i : Z, 0 <= i < whave → arr_get A i = arr_get (is_window s) i) ∧ ∃ (blkS : block) (NS W' : Z), LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk s'1) = Some blkS ∧ NS = blk_addr blkS + 32 ∧ In blkS NL ∧ NS + 7176 <= blk_addr blkS + blk_size blkS ∧ match is_window_blk s'1 with | Some bw => ∃ blkW : block, LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW ∧ W' = blk_addr blkW + 32 ∧ In blkW NL ∧ W' + 2 ^ wbits <= blk_addr blkW + blk_size blkW | None => W' = 0 end ∧ (W' = 0 ↔ win = 0) ∧ (dst + 112 <= NS ∨ NS + 7176 <= dst) ∧ (W' ≠ 0 → (dst + 112 <= W' ∨ W' + 2 ^ wbits <= dst) ∧ (NS + 7176 <= W' ∨ W' + 2 ^ wbits <= NS)) ∧ rw_cells psegsUS m' NS (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4 (NS + (nx - S)) b5) ∧ rw_cells psegsUS m' dst (zs_cells z0 NS (addr! AddrUS.f_fa_zalloc_hook) (addr! AddrUS.f_fa_zfree_hook) opq z1) ∧ (W' ≠ 0 → ∃ wb' : list byte, rw_cells psegsUS m' W' [CB (Z.to_nat (2 ^ wbits)) wb'] ∧ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb) | None => rcv ≠ Z_OK ∧ nb = [] ∧ NL = [] ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ ∃ dj' : list byte, rw_cells psegsUS m' dst [CB 112 dj'] end) ms'1) (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0xcc))) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0'' t1'' t2'' (Z_to_bv 64 (A1 + 32)) (Z_to_bv 64 S) (Z_to_bv 64 (A2 + 32)) a1'' a2'' a3'' a4'' a5'' a6'' a7'' (Z_to_bv 64 dst) (Z_to_bv 64 7176) (Z_to_bv 64 src) s5 s6 s7 s8 s9 s10 s11 t3'' t4'' t5'' t6'') FR'' (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0xcc))) fc'' None m4 (seg_rom psegsUS)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS BRK SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh ZSB ISB DSB DISJ MU WM ST junk CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 GB2 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 A1 BRK3 FRM3 SO3 HDR1 RP3 RA1 RA2 RA3 RA4 RAh t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MI3 body1 BODY1 RPm ZS3 IS3 DST3 WC3 FR1 ST3 HP3 AEF3 ERR3 AUX3 q2 pst4 ms5 HR2 t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' FR'' fc'' m4 A2 BRK4 FRM4 HP4 SO4 HDR2 body2 BODY2 AEF4 MI4 ST4 ERR4 AUX4 RP4 RB1 RB2 RB3 RB4 RBh.
    pose proof (@ATOP_lo rc) as AL.
              
             assert (ZS4 : rw_cells psegsUS m4 src (zs_cells z0 S AddrUS.f_fa_zalloc_hook AddrUS.f_fa_zfree_hook opq z1))
               by (abstract (eapply rpres_rw_cells_n; [apply zs_cells_size| exact RP4| exact ZS3
                   | apply rclient_range_cons; eapply rclient_range_mono; [| exact SRCR]; dlia| exact SRCX])).
             assert (IS4 : rw_cells psegsUS m4 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))
               by (abstract (eapply rpres_rw_cells_n; [apply is_cells_size| exact RP4| exact IS3
                   | apply rclient_range_cons; eapply rclient_range_mono; [| exact SR]; dlia| exact SX])).
             assert (DST4 : rw_cells psegsUS m4 dst [CB 112 dj])
               by (abstract (eapply rpres_rw_cells_n; [reflexivity| exact RP4| exact DST3
                   | apply rclient_range_cons; eapply rclient_range_mono; [| exact DSTR]; dlia
                   | intros a Ha HX; apply (DSTX a Ha); left; exact HX])).
             assert (WC4 : hide (rw_cells psegsUS m4 win [CB (Z.to_nat (2^wbits)) wb]))
               by (abstract (unfold hide in WC3 |- *; eapply rpres_rw_cells_n; [apply cb_size; dlia| exact RP4| exact WC3
                   | apply rclient_range_cons; eapply rclient_range_mono; [| exact WRANGE]; dlia| exact WNX])).
             assert (NSB4 : hide (rw_cells psegsUS m4 (A1 + 32) [CB (Z.to_nat (1 * 7176)) body1])).
             { unfold hide. eapply rpres_rw_cells_n; [apply cb_size; (first [abstract dlia | dlia])| exact RP4| exact BODY1| |].
               - right; right. exists (q1, A1, req_fa 1 7176). split; [left; reflexivity| cbn; unfold req_fa; (first [abstract dlia | dlia])].
               - unfold hide in RAh. intros a Ha HX. unfold hook_X, PAEF_BLOCK in HX. (first [abstract dlia | dlia]). }
             match type of FR1 with rw_cells _ _ ?A ?cs =>
               assert (FR4 : rw_cells psegsUS m4 A cs)
                 by (abstract (eapply rpres_rw_cells; [exact RP4| exact FR1| left; dlia| simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; dlia]))
             end.
             clear ZS3 IS3 DST3 WC3 BODY1 FR1.
              
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 SRCR ltac:((first [abstract dlia | dlia])) ltac:((first [abstract dlia | dlia]))) as FA1.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 SR ltac:((first [abstract dlia | dlia])) ltac:((first [abstract dlia | dlia]))) as FA2.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 DSTR ltac:((first [abstract dlia | dlia])) ltac:((first [abstract dlia | dlia]))) as FA3.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 WRANGE ltac:((first [abstract dlia | dlia])) ltac:((first [abstract dlia | dlia]))) as FA4.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP4 (rclient_range_cons _ _ _ _ _ SRCR) ltac:((first [abstract dlia | dlia])) ltac:((first [abstract dlia | dlia]))) as FB1.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP4 (rclient_range_cons _ _ _ _ _ SR) ltac:((first [abstract dlia | dlia])) ltac:((first [abstract dlia | dlia]))) as FB2.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP4 (rclient_range_cons _ _ _ _ _ DSTR) ltac:((first [abstract dlia | dlia])) ltac:((first [abstract dlia | dlia]))) as FB3.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP4 (rclient_range_cons _ _ _ _ _ WRANGE) ltac:((first [abstract dlia | dlia])) ltac:((first [abstract dlia | dlia]))) as FB4.
             assert (F12 : A2 + req_fa (2^wbits) 1 <= A1 \/ A1 + req_fa 1 7176 <= A2).
             { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP4) as ND. cbn [map] in ND.
               apply List.NoDup_cons_iff in ND. destruct ND as [NI _].
               assert (NE : blk_id (q2, A2, req_fa (2^wbits) 1) <> blk_id (q1, A1, req_fa 1 7176))
                 by (abstract (intros E; apply NI; rewrite E; left; reflexivity)).
               pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP4 (or_introl eq_refl) (or_intror (or_introl eq_refl)) NE) as DJ.
               cbn [blk_addr blk_size fst snd] in DJ. exact DJ. }
             unfold req_fa in FA1, FA2, FA3, FA4, FB1, FB2, FB3, FB4, F12.
             assert (FAh : hide ((A1 + (32 + 1 * 7176) <= src \/ src + 112 <= A1) /\ (A1 + (32 + 1 * 7176) <= S \/ S + 7176 <= A1)
                                 /\ (A1 + (32 + 1 * 7176) <= dst \/ dst + 112 <= A1) /\ (A1 + (32 + 1 * 7176) <= win \/ win + 2^wbits <= A1)))
               by (abstract (unfold hide; exact (conj FA1 (conj FA2 (conj FA3 FA4))))).
             assert (FBh : hide ((A2 + (32 + 2^wbits * 1) <= src \/ src + 112 <= A2) /\ (A2 + (32 + 2^wbits * 1) <= S \/ S + 7176 <= A2)
                                 /\ (A2 + (32 + 2^wbits * 1) <= dst \/ dst + 112 <= A2) /\ (A2 + (32 + 2^wbits * 1) <= win \/ win + 2^wbits <= A2)
                                 /\ (A2 + (32 + 2^wbits * 1) <= A1 \/ A1 + (32 + 1 * 7176) <= A2)))
               by (abstract (unfold hide; exact (conj FB1 (conj FB2 (conj FB3 (conj FB4 F12)))))).
             clear FA1 FA2 FA3 FA4 FB1 FB2 FB3 FB4 F12.
             assert (LWB : length wb = Z.to_nat (2^wbits))
               by (abstract (unfold hide in WC4; pose proof (rw_cells_wf _ _ _ WC4) as WF; cbn [cells_wf cell_wf] in WF; tauto)).
              
             zstep. zstep. bt BG4.
              
                 
                exact (copy_walkU23_p4tail d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS BRK SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh ZSB ISB DSB DISJ MU WM ST junk CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 GB2 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 A1 BRK3 FRM3 SO3 HDR1 RP3 RA1 RA2 RA3 RA4 RAh t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MI3 body1 RPm ST3 HP3 AEF3 ERR3 AUX3 q2 pst4 ms5 HR2 t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' FR'' fc'' m4 A2 BRK4 FRM4 HP4 SO4 HDR2 body2 BODY2 AEF4 MI4 ST4 ERR4 AUX4 RP4 RB1 RB2 RB3 RB4 RBh ZS4 IS4 DST4 WC4 NSB4 FR4 FAh FBh LWB).
  Qed.

   
  Lemma copy_walkU23_p4b :
      forall (d : DS),
      forall (st : PState),
      forall (LB LBL : list block),
      forall (m : mem),
      forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo ab : Z),
      forall (errv : word),
      forall (s : inflate_state),
      forall (src dst S win : Z),
      forall (z0 z1 dj b1 b2 b2' b3 b4 b5 wb : list byte),
      forall (opq mode wbits whave lc dc nx : Z),
      forall (HP : RHEAP st (LB ++ LBL) m),
      forall (LBL0 : LibBlkMap.lbl_rel (d_blocks d) LBL),
      forall (m1 : mem),
      forall (AR : rw_cells psegsUS m1 (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)]),
      forall (NC : rw_cells psegsUS m1 ((addr! PAEF_BLOCK) + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))]),
      forall (EL : rw_cells psegsUS m1 ((addr! PAEF_BLOCK) + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))]),
      forall (rest : list byte),
      forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
      forall (EXT : rw_cells psegsUS m1 (addr! PAEF_EXT) [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]),
      forall (ERR : rw_cells psegsUS m1 (addr! RERRNO) [C4 errv]),
      forall (AUX : rauxv_ok m ab),
      forall (MI : mem_inv psegsUS m1),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (FRM : frm0 fc),
      forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
      forall (AN0 : 0 <= d_alloc_n d),
      forall (AN1 : d_alloc_n d + 2 < 2 ^ 31),
      forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
      forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
      forall (BRK : Malloc.c_brk (Malloc.s_ctx (ps_m st)) ≠ Malloc.BrkUntried),
      forall (SRC0 : 0 < src),
      forall (SRCH : src + 112 <= 2 ^ 47),
      forall (SRC8 : src mod 8 = 0),
      forall (SRCR : rclient_range (LB ++ LBL) (bv_unsigned sp) src 112),
      forall (SRCX : no_hookX src 112),
      forall (S0 : 0 < S),
      forall (SH47 : S + 7176 <= 2 ^ 47),
      forall (S8 : S mod 8 = 0),
      forall (SR : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176),
      forall (SX : no_hookX S 7176),
      forall (MD : 0 <= mode < 2 ^ 31),
      forall (WBR : 0 <= wbits < 2 ^ 32),
      forall (NX : codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH),
      forall (LCR : 0 <= lc < 2 ^ 64),
      forall (DCR : 0 <= dc < 2 ^ 64),
      forall (WIN0 : 0 <= win),
      forall (DST0 : 0 < dst),
      forall (DSTH : dst + 112 <= 2 ^ 47),
      forall (DST8 : dst mod 8 = 0),
      forall (DSTR : rclient_range (LB ++ LBL) (bv_unsigned sp) dst 112),
      forall (DSTX : no_libX dst 112),
      forall (DSTA : dst + 112 <= ab),
      forall (DJ3 : win ≠ 0 → dst + 112 <= win ∨ win + 2 ^ wbits <= dst),
      forall (HMD : is_mode s = mode),
      forall (HWB : is_wbits s = wbits),
      forall (HWH : is_whave s = whave),
      forall (wbk : Prog.blk),
      forall (HIWB : is_window_blk s = Some wbk),
      forall (HWIN : win = 0 ↔ Some wbk = None),
      forall (LDh : hide (in_codes S lc ↔ in_codes S dc)),
      forall (ZSB : 0 <= src ∧ src + 112 <= 2 ^ 64),
      forall (ISB : 0 <= S ∧ S + 7176 <= 2 ^ 64),
      forall (DSB : 0 <= dst ∧ dst + 112 <= 2 ^ 64),
      forall (DISJ : hide ((bv_unsigned sp <= src ∨ src + 112 <= ATOP) ∧ (bv_unsigned sp <= S ∨ S + 7176 <= ATOP) ∧ (bv_unsigned sp <= dst ∨ dst + 112 <= ATOP) ∧ (dst + 112 <= src ∨ src + 112 <= dst) ∧ (dst + 112 <= S ∨ S + 7176 <= dst))),
      forall (MU : munch [(bv_unsigned sp + -48, bv_unsigned sp)] m m1),
      forall (WM : wmono psegsUS m m1),
      forall (ST : stk psegsUS m1 lo (bv_unsigned sp + -48)),
      forall (junk : list byte),
      forall (CHK : 16180 <= mode <= 16211),
      forall (B0 : 16180 <= mode),
      forall (B1 : mode <= 16211),
      forall (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp - 48),
      forall (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc lo ab),
      forall (GB1 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
      forall (WNZ : win ≠ 0),
      forall (WB15 : 0 <= wbits <= 23),
      forall (WINH : win + 2 ^ wbits <= 2 ^ 47),
      forall (WRANGE : rclient_range (LB ++ LBL) (bv_unsigned sp) win (2 ^ wbits)),
      forall (WNX : no_hookX win (2 ^ wbits)),
      forall (WHV : 0 <= whave <= 2 ^ wbits),
      forall (PW1 : 0 < 2 ^ wbits),
      forall (PW2 : 2 ^ wbits <= 2 ^ 23),
      forall (GB2 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (m32 (d_alloc_n d + 1)) = false),
      forall (q1 : bptr),
      forall (pst3 : PState),
      forall (ms3 : machine_state),
      forall (HR : evt psegsUS (λ ms'' : machine_state, ∃ (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' s0 (Z_to_bv 64 S) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 dst) (Z_to_bv 64 7176) (Z_to_bv 64 src) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c)))) fc' None m' (seg_rom psegsUS) ∧ Malloc.c_brk (Malloc.s_ctx (ps_m pst3)) ≠ Malloc.BrkUntried ∧ frm0 fc' ∧ RHEAP pst3 ((q1, A, req_fa 1 7176) :: LB ++ LBL) m' ∧ ps_so pst3 = ps_so st ∧ rw_cells psegsUS m' A [C8 (Z_to_bv 64 (1 * 7176))] ∧ (∃ body : list byte, rw_cells psegsUS m' (A + 32) [CB (Z.to_nat (1 * 7176)) body]) ∧ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' (dd_tick d) ∧ mem_inv psegsUS m' ∧ stk psegsUS m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) ∧ rw_cells psegsUS m' RERRNO [C4 errv] ∧ rauxv_ok m' ab ∧ rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) hook_X m1 m') ms3),
      forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      forall (FR' : bvmap 5 word),
      forall (fc' : bv 32),
      forall (m3 : mem),
      forall (A1 : Z),
      forall (BRK3 : Malloc.c_brk (Malloc.s_ctx (ps_m pst3)) ≠ Malloc.BrkUntried),
      forall (FRM3 : frm0 fc'),
      forall (SO3 : ps_so pst3 = ps_so st),
      forall (HDR1 : rw_cells psegsUS m3 A1 [C8 (Z_to_bv 64 (1 * 7176))]),
      forall (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 48) hook_X m1 m3),
      forall (RA1 : 0 < A1),
      forall (RA2 : A1 mod 16 = 0),
      forall (RA3 : 0 <= 32 + 1 * 7176),
      forall (RA4 : A1 + (32 + 1 * 7176) <= ATOP),
      forall (RAh : hide (A1 + (32 + 1 * 7176) <= (addr! AddrUS.img_lo) ∨ (addr! AddrUS.img_hi) <= A1)),
      forall (t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z : word),
      forall (m3z : mem),
      forall (MUz : munch [(A1 + 32, A1 + 32 + 7176)] m3 m3z),
      forall (WMz : wmono psegsUS m3 m3z),
      forall (MI3 : mem_inv psegsUS m3z),
      forall (body1 : list byte),
      forall (BODY1 : rw_cells psegsUS m3z (A1 + 32) [CB (Z.to_nat 7176) body1]),
      forall (RPm : rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m3 m3z),
      forall (ZS3 : rw_cells psegsUS m3z src (zs_cells z0 S (addr! AddrUS.f_fa_zalloc_hook) (addr! AddrUS.f_fa_zfree_hook) opq z1)),
      forall (IS3 : rw_cells psegsUS m3z S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5)),
      forall (DST3 : rw_cells psegsUS m3z dst [CB 112 dj]),
      forall (WC3 : hide (rw_cells psegsUS m3z win [CB (Z.to_nat (2 ^ wbits)) wb])),
      forall (FR1 : rw_cells psegsUS m3z (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
      forall (ST3 : stk psegsUS m3z lo (bv_unsigned sp - 48)),
      forall (HP3 : RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m3z),
      forall (AEF3 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m3z (dd_tick d)),
      forall (ERR3 : rw_cells psegsUS m3z RERRNO [C4 errv]),
      forall (AUX3 : rauxv_ok m3z ab),
      evt psegsUS (λ ms' : machine_state, implM psegsUS (liftP (raw_malloc (req_fa (2 ^ wbits) 1)) (sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2))) pst3 (λ (pr : option bptr * DS) (s' : PState) (ms'0 : machine_state), implM psegsUS (match pr.1 with | Some p => modify (λ d0 : DS, sd_blocks d0 ((Z.to_N (m32 (d_alloc_n d + 1)), (p, req_fa (2 ^ wbits) 1)) :: d_blocks d0));;; ret () | None => unrD end pr.2) s' (λ (pr0 : () * DS) (s'0 : PState) (ms'1 : machine_state), implM psegsUS ((modify (λ d0 : DS, sd_alloc_n d0 (zg_tick (Some (Z.to_N (m32 (d_alloc_n d + 1)), G0 (m32 (d_alloc_n d + 1))), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (m32 (d_alloc_n d + 1))) (req_fa (2 ^ wbits) 1); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |}).2));;; ret (Some (iset_window (iset_window_blk (iset_self_blk s (Z.to_N (d_alloc_n d))) (Some (Z.to_N (m32 (d_alloc_n d + 1))))) (arr_blit (iarr_u8_of (G0 (m32 (d_alloc_n d + 1))) 0 (2 ^ wbits)) 0 (is_window s) 0 (is_whave s))), Z_OK)) pr0.2) s'0 (λ (r : option inflate_state * Z * DS) (st' : PState) (ms'2 : machine_state), let '(os, rcv, d') := r in ∃ (t0'0 t1'0 t2'0 a1 a2'0 a3'0 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), ms'2 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3'0) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2'0) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 rcv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegsUS) ∧ Malloc.c_brk (Malloc.s_ctx (ps_m st')) ≠ Malloc.BrkUntried ∧ frm0 fc'0 ∧ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') ∧ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 2 ∧ (∀ b : N, In b (map fst nb) → d_alloc_n d <= Z.of_N b < d_alloc_n d') ∧ List.NoDup (map fst nb) ∧ LibBlkMap.lbl_rel nb NL ∧ RHEAP st' (LB ++ NL ++ LBL) m' ∧ ps_so st' = ps_so st ∧ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d' ∧ mem_inv psegsUS m' ∧ stk psegsUS m' lo (bv_unsigned sp) ∧ rw_cells psegsUS m' RERRNO [C4 errv] ∧ rauxv_ok m' ab ∧ - ((addr! (2^31))) <= rcv < (addr! (2^31)) ∧ match os with | Some s'1 => rcv = Z_OK ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ Permutation.Permutation (map fst nb) (inf_blks s'1) ∧ (∃ (b : N) (ow : option N) (A : arr), s'1 = iset_window (iset_window_blk (iset_self_blk s b) ow) A ∧ arr_len A = match ow with | Some _ => 2 ^ wbits | None => arr_len (is_window s) end ∧ ∀ i : Z, 0 <= i < whave → arr_get A i = arr_get (is_window s) i) ∧ ∃ (blkS : block) (NS W' : Z), LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk s'1) = Some blkS ∧ NS = blk_addr blkS + 32 ∧ In blkS NL ∧ NS + 7176 <= blk_addr blkS + blk_size blkS ∧ match is_window_blk s'1 with | Some bw => ∃ blkW : block, LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW ∧ W' = blk_addr blkW + 32 ∧ In blkW NL ∧ W' + 2 ^ wbits <= blk_addr blkW + blk_size blkW | None => W' = 0 end ∧ (W' = 0 ↔ win = 0) ∧ (dst + 112 <= NS ∨ NS + 7176 <= dst) ∧ (W' ≠ 0 → (dst + 112 <= W' ∨ W' + 2 ^ wbits <= dst) ∧ (NS + 7176 <= W' ∨ W' + 2 ^ wbits <= NS)) ∧ rw_cells psegsUS m' NS (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4 (NS + (nx - S)) b5) ∧ rw_cells psegsUS m' dst (zs_cells z0 NS (addr! AddrUS.f_fa_zalloc_hook) (addr! AddrUS.f_fa_zfree_hook) opq z1) ∧ (W' ≠ 0 → ∃ wb' : list byte, rw_cells psegsUS m' W' [CB (Z.to_nat (2 ^ wbits)) wb'] ∧ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb) | None => rcv ≠ Z_OK ∧ nb = [] ∧ NL = [] ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ ∃ dj' : list byte, rw_cells psegsUS m' dst [CB 112 dj'] end) ms'1) ms'0) ms') (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0xa0))) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0z t1z t2z (Z_to_bv 64 (A1 + 32)) (Z_to_bv 64 S) (Z_to_bv 64 (A1 + 32)) a1z a2z a3z a4z a5z a6z a7z (Z_to_bv 64 dst) (Z_to_bv 64 7176) (Z_to_bv 64 src) s5 s6 s7 s8 s9 s10 s11 t3z t4z t5z t6z) FR' (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0xa0))) fc' None m3z (seg_rom psegsUS)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS BRK SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh ZSB ISB DSB DISJ MU WM ST junk CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 GB2 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 A1 BRK3 FRM3 SO3 HDR1 RP3 RA1 RA2 RA3 RA4 RAh t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MI3 body1 BODY1 RPm ZS3 IS3 DST3 WC3 FR1 ST3 HP3 AEF3 ERR3 AUX3.
    pose proof (@ATOP_lo rc) as AL.
             

             pose proof IS3 as IS3'. apply is_cells_split in IS3'. destruct IS3' as (_ & _ & _ & IWB3 & _ & _ & _ & IWIN3 & _).
             pose proof ZS3 as ZS3'. apply zs_cells_split in ZS3'. destruct ZS3' as (_ & _ & ZZA3 & _ & ZOP3 & _).
             zstep. zstep. bf BG2.
             zstep. rewrite (Stdio_pure.sx32_small wbits) by (first [abstract dlia | dlia]). zstep. zstep. bf BG3.
             zstep. zstep. zstep. zstep.
             rewrite (sllw_pow23 wbits) by (first [abstract dlia | dlia]). zstep. zstep.
             clear IWB3 IWIN3 ZZA3 ZOP3.
              
             apply evt_done.
             eapply implMD_liftP.
             { pose proof ZAG as ZAG2. unfold HookRawUE.zalloc_hook_grantedE in ZAG2. eapply ZAG2 with (dd := dd_tick d) (LB := (q1, A1, req_fa 1 7176) :: LB ++ LBL) (lo := lo) (ab := ab) (errv := errv)
                 (items := 2^wbits) (size := 1); [| (first [abstract dlia | dlia])| (first [abstract dlia | dlia])| unfold HOOK_HDR; (first [abstract dlia | dlia])| exact GB2| exact BRK3].
               unfold hook_preR. rewrite USP.
               split; [exact HP3|]. split; [exact AEF3|]. split; [exact ERR3|]. split; [exact AUX3|]. split; [exact MI3|].
               split; [exact ST3|]. split; [exact ATL|]. split; [unfold HOOK_STACK_U; (first [abstract dlia | dlia])|]. split; [(first [abstract dlia | dlia])|]. split; [exact AB|].
               split; [(first [abstract dlia | dlia])|]. split; [exact TP|]. split; [reflexivity|]. split; [exact FRM3|].
               split; [exact SCH|]. split; [unfold dd_tick; rewrite d_alloc_n_sd; rewrite m32_small by (first [abstract dlia | dlia]); (first [abstract dlia | dlia])|].
               split; [unfold dd_tick; rewrite d_alloc_n_sd; rewrite m32_small by (first [abstract dlia | dlia]); (first [abstract dlia | dlia])|]. exact CFG. }
             cbv beta. intros r pst4 ms5 HR2. destruct r as [q2|]; [| apply evt_done; apply implMD_unr].
             eapply evt_cut; [exact HR2|]. cbv beta.
             intros ms6 (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & FR'' & fc''
                         & m4 & A2 & E6 & BRK4 & FRM4 & HP4 & SO4 & HDR2 & (body2 & BODY2) & AEF4 & MI4 & ST4 & ERR4 & AUX4 & RP4).
             subst ms6. rewrite USP in RP4, ST4.
             replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0xcc)))) with (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0xcc)))
               by (abstract (symmetry; apply ret_pc_even; [dlia| reflexivity])).
              
             apply evt_done. apply implM_modify_seq. apply implMD_ret.
             pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q2, A2, req_fa (2^wbits) 1) HP4 (or_introl eq_refl)) as RG2.
             unfold rblock_range, req_fa in RG2. cbn [blk_addr blk_size fst snd] in RG2. destruct RG2 as (RB1 & RB2 & RB3 & RB4 & RB5).
             assert (RBh : hide (A2 + (32 + 2^wbits * 1) <= AddrUS.img_lo \/ AddrUS.img_hi <= A2)) by exact RB5. clear RB5.
             unfold HOOK_HDR in *.
             exact (copy_walkU23_p4c d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS BRK SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh ZSB ISB DSB DISJ MU WM ST junk CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 GB2 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 A1 BRK3 FRM3 SO3 HDR1 RP3 RA1 RA2 RA3 RA4 RAh t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MI3 body1 BODY1 RPm ZS3 IS3 DST3 WC3 FR1 ST3 HP3 AEF3 ERR3 AUX3 q2 pst4 ms5 HR2 t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' FR'' fc'' m4 A2 BRK4 FRM4 HP4 SO4 HDR2 body2 BODY2 AEF4 MI4 ST4 ERR4 AUX4 RP4 RB1 RB2 RB3 RB4 RBh).
  Qed.

  Lemma copy_walkU23_p4 :
      forall (d : DS),
      forall (st : PState),
      forall (LB LBL : list block),
      forall (m : mem),
      forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo ab : Z),
      forall (errv : word),
      forall (s : inflate_state),
      forall (src dst S win : Z),
      forall (z0 z1 dj b1 b2 b2' b3 b4 b5 wb : list byte),
      forall (opq mode wbits whave lc dc nx : Z),
      forall (HP : RHEAP st (LB ++ LBL) m),
      forall (LBL0 : lbl_rel (d_blocks d) LBL),
      forall (m1 : mem),
      forall (AR : rw_cells psegsUS m1 (PAEF_BLOCK) [C1 (Z_to_bv 8 1)]),
      forall (NC : rw_cells psegsUS m1 ((PAEF_BLOCK) + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))]),
      forall (EL : rw_cells psegsUS m1 ((PAEF_BLOCK) + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))]),
      forall (rest : list byte),
      forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
      forall (EXT : rw_cells psegsUS m1 (PAEF_EXT) [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]),
      forall (ERR : rw_cells psegsUS m1 (RERRNO) [C4 errv]),
      forall (AUX : rauxv_ok m ab),
      forall (MI : mem_inv psegsUS m1),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (FRM : frm0 fc),
      forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
      forall (AN0 : 0 <= d_alloc_n d),
      forall (AN1 : d_alloc_n d + 2 < 2 ^ 31),
      forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
      forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
      forall (BRK : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried),
      forall (SRC0 : 0 < src),
      forall (SRCH : src + 112 <= 2 ^ 47),
      forall (SRC8 : src mod 8 = 0),
      forall (SRCR : rclient_range (LB ++ LBL) (bv_unsigned sp) src 112),
      forall (SRCX : no_hookX src 112),
      forall (S0 : 0 < S),
      forall (SH47 : S + 7176 <= 2 ^ 47),
      forall (S8 : S mod 8 = 0),
      forall (SR : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176),
      forall (SX : no_hookX S 7176),
      forall (MD : 0 <= mode < 2 ^ 31),
      forall (WBR : 0 <= wbits < 2 ^ 32),
      forall (NX : codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH),
      forall (LCR : 0 <= lc < 2 ^ 64),
      forall (DCR : 0 <= dc < 2 ^ 64),
      forall (WIN0 : 0 <= win),
      forall (DST0 : 0 < dst),
      forall (DSTH : dst + 112 <= 2 ^ 47),
      forall (DST8 : dst mod 8 = 0),
      forall (DSTR : rclient_range (LB ++ LBL) (bv_unsigned sp) dst 112),
      forall (DSTX : no_libX dst 112),
      forall (DSTA : dst + 112 <= ab),
      forall (DJ3 : win ≠ 0 → dst + 112 <= win ∨ win + 2 ^ wbits <= dst),
      forall (HMD : is_mode s = mode),
      forall (HWB : is_wbits s = wbits),
      forall (HWH : is_whave s = whave),
      forall (wbk : Prog.blk),
      forall (HIWB : is_window_blk s = Some wbk),
      forall (HWIN : win = 0 ↔ Some wbk = None),
      forall (LDh : hide (in_codes S lc ↔ in_codes S dc)),
      forall (ZSB : 0 <= src ∧ src + 112 <= 2 ^ 64),
      forall (ISB : 0 <= S ∧ S + 7176 <= 2 ^ 64),
      forall (DSB : 0 <= dst ∧ dst + 112 <= 2 ^ 64),
      forall (DISJ : hide ((bv_unsigned sp <= src ∨ src + 112 <= ATOP) ∧ (bv_unsigned sp <= S ∨ S + 7176 <= ATOP) ∧ (bv_unsigned sp <= dst ∨ dst + 112 <= ATOP) ∧ (dst + 112 <= src ∨ src + 112 <= dst) ∧ (dst + 112 <= S ∨ S + 7176 <= dst))),
      forall (ZSh : hide (rw_cells psegsUS m src (zs_cells z0 S (AddrUS.f_fa_zalloc_hook) (AddrUS.f_fa_zfree_hook) opq z1))),
      forall (ISh : hide (rw_cells psegsUS m S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))),
      forall (DSTh : hide (rw_cells psegsUS m dst [CB 112 dj])),
      forall (MU : munch [(bv_unsigned sp + -48, bv_unsigned sp)] m m1),
      forall (WM : wmono psegsUS m m1),
      forall (ST : stk psegsUS m1 lo (bv_unsigned sp + -48)),
      forall (junk : list byte),
      forall (FR0 : rw_cells psegsUS m1 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
      forall (ZS : rw_cells psegsUS m1 src (zs_cells z0 S (AddrUS.f_fa_zalloc_hook) (AddrUS.f_fa_zfree_hook) opq z1)),
      forall (IS : rw_cells psegsUS m1 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5)),
      forall (DST : rw_cells psegsUS m1 dst [CB 112 dj]),
      forall (Z0 : rw_cells psegsUS m1 src [CB 56 z0]),
      forall (ZST : rw_cells psegsUS m1 (src + 56) [C8 (Z_to_bv 64 S)]),
      forall (ZZA : rw_cells psegsUS m1 (src + 64) [C8 (Z_to_bv 64 (AddrUS.f_fa_zalloc_hook))]),
      forall (ZZF : rw_cells psegsUS m1 (src + 72) [C8 (Z_to_bv 64 (AddrUS.f_fa_zfree_hook))]),
      forall (ZOP : rw_cells psegsUS m1 (src + 80) [C8 (Z_to_bv 64 opq)]),
      forall (Z1 : rw_cells psegsUS m1 (src + 88) [CB 24 z1]),
      forall (ISTRM : rw_cells psegsUS m1 S [C8 (Z_to_bv 64 src)]),
      forall (IMODE : rw_cells psegsUS m1 (S + 8) [C4 (Z_to_bv 64 mode)]),
      forall (IB1 : rw_cells psegsUS m1 (S + 12) [CB 56 b1]),
      forall (IWB : rw_cells psegsUS m1 (S + 68) [C4 (Z_to_bv 64 wbits)]),
      forall (IB2 : rw_cells psegsUS m1 (S + 72) [CB 4 b2]),
      forall (IWH : rw_cells psegsUS m1 (S + 76) [C4 (Z_to_bv 64 whave)]),
      forall (IB2' : rw_cells psegsUS m1 (S + 80) [CB 8 b2']),
      forall (IWIN : rw_cells psegsUS m1 (S + 88) [C8 (Z_to_bv 64 win)]),
      forall (IB3 : rw_cells psegsUS m1 (S + 96) [CB 24 b3]),
      forall (ILC : rw_cells psegsUS m1 (S + 120) [C8 (Z_to_bv 64 lc)]),
      forall (IDC : rw_cells psegsUS m1 (S + 128) [C8 (Z_to_bv 64 dc)]),
      forall (IB4 : rw_cells psegsUS m1 (S + 136) [CB 24 b4]),
      forall (INX : rw_cells psegsUS m1 (S + 160) [C8 (Z_to_bv 64 nx)]),
      forall (CHK : 16180 <= mode <= 16211),
      forall (B0 : 16180 <= mode),
      forall (B1 : mode <= 16211),
      forall (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp - 48),
      forall (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc lo ab),
      forall (GB1 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
      forall (WNZ : win ≠ 0),
      forall (WB15 : 0 <= wbits <= 23),
      forall (WINH : win + 2 ^ wbits <= 2 ^ 47),
      forall (WRANGE : rclient_range (LB ++ LBL) (bv_unsigned sp) win (2 ^ wbits)),
      forall (WNX : no_hookX win (2 ^ wbits)),
      forall (WHV : 0 <= whave <= 2 ^ wbits),
      forall (PW1 : 0 < 2 ^ wbits),
      forall (PW2 : 2 ^ wbits <= 2 ^ 23),
      forall (WC1 : hide (rw_cells psegsUS m1 win [CB (Z.to_nat (2 ^ wbits)) wb])),
      forall (GB2 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (m32 (d_alloc_n d + 1)) = false),
      evt psegsUS (λ ms' : machine_state, implM psegsUS (match Prog.mbind (Prog.MRet (Some (Z.to_N (m32 (d_alloc_n d + 1)), G0 (m32 (d_alloc_n d + 1))), {| zg_tick := m32 (m32 (d_alloc_n d + 1) + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (m32 (d_alloc_n d + 1))) (req_fa (2 ^ wbits) 1); ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |})) (λ p : option (Prog.blk * (Z → Z)) * zghost, match p.1 with | Some (wb0, g) => ZIface.sret (Some (iset_window (iset_window_blk (iset_self_blk s (Z.to_N (d_alloc_n d))) (Some wb0)) (arr_blit (iarr_u8_of g 0 (2 ^ wbits)) 0 (is_window s) 0 (is_whave s))), Z_OK) | None => λ s12 : zghost, ZIface.sret (None, Z_MEM_ERROR) {| zg_tick := zg_tick s12; zg_sched32 := zg_sched32 s12; zg_cfg := zg_cfg s12; zg_log := ZF (Z.to_N (d_alloc_n d)) :: zg_log s12 |} end p.2) with | Prog.MRet (a, g) => replayD raw_malloc raw_free (rev (zg_log g));;; modify (λ d0 : DS, sd_alloc_n d0 (zg_tick g));;; ret a | _ => unrD end d) st (λ (r : option inflate_state * Z * DS) (st' : PState) (ms'0 : machine_state), let '(os, rcv, d') := r in ∃ (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3') (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2') (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 rcv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegsUS) ∧ Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried ∧ frm0 fc' ∧ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') ∧ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 2 ∧ (∀ b : N, In b (map fst nb) → d_alloc_n d <= Z.of_N b < d_alloc_n d') ∧ List.NoDup (map fst nb) ∧ lbl_rel nb NL ∧ RHEAP st' (LB ++ NL ++ LBL) m' ∧ ps_so st' = ps_so st ∧ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d' ∧ mem_inv psegsUS m' ∧ stk psegsUS m' lo (bv_unsigned sp) ∧ rw_cells psegsUS m' RERRNO [C4 errv] ∧ rauxv_ok m' ab ∧ - ((2^31)) <= rcv < (2^31) ∧ match os with | Some s' => rcv = Z_OK ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ Permutation.Permutation (map fst nb) (inf_blks s') ∧ (∃ (b : N) (ow : option N) (A : arr), s' = iset_window (iset_window_blk (iset_self_blk s b) ow) A ∧ arr_len A = match ow with | Some _ => 2 ^ wbits | None => arr_len (is_window s) end ∧ ∀ i : Z, 0 <= i < whave → arr_get A i = arr_get (is_window s) i) ∧ ∃ (blkS : block) (NS W' : Z), bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk s') = Some blkS ∧ NS = blk_addr blkS + HOOK_HDR ∧ In blkS NL ∧ NS + 7176 <= blk_addr blkS + blk_size blkS ∧ match is_window_blk s' with | Some bw => ∃ blkW : block, bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW ∧ W' = blk_addr blkW + HOOK_HDR ∧ In blkW NL ∧ W' + 2 ^ wbits <= blk_addr blkW + blk_size blkW | None => W' = 0 end ∧ (W' = 0 ↔ win = 0) ∧ (dst + 112 <= NS ∨ NS + 7176 <= dst) ∧ (W' ≠ 0 → (dst + 112 <= W' ∨ W' + 2 ^ wbits <= dst) ∧ (NS + 7176 <= W' ∨ W' + 2 ^ wbits <= NS)) ∧ rw_cells psegsUS m' NS (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4 (NS + (nx - S)) b5) ∧ rw_cells psegsUS m' dst (zs_cells z0 NS (AddrUS.f_fa_zalloc_hook) (AddrUS.f_fa_zfree_hook) opq z1) ∧ (W' ≠ 0 → ∃ wb' : list byte, rw_cells psegsUS m' W' [CB (Z.to_nat (2 ^ wbits)) wb'] ∧ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb) | None => rcv ≠ Z_OK ∧ nb = [] ∧ NL = [] ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ ∃ dj' : list byte, rw_cells psegsUS m' dst [CB 112 dj'] end) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some a5) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some (Z_to_bv 64 7176)) TEmpty) (Some (Z_to_bv 64 1)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c)))) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (AddrUS.f_fa_zalloc_hook))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some (Z_to_bv 64 src)) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -48))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 dst)) TEmpty) (Some (Z_to_bv 64 opq)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 32)) (TNode TEmpty (Some t5) TEmpty))))) FR (Z_to_bv 64 (AddrUS.f_fa_zalloc_hook)) fc None m1 (seg_rom psegsUS)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS BRK SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh ZSB ISB DSB DISJ ZSh ISh DSTh MU WM ST junk FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 WC1 GB2.
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
    pose proof (@ATOP_lo rc) as AL.
             cbn [ZIface.sret rev app zg_log zg_tick replayD].
             apply evt_done. apply implMD_bind_cps. apply implMD_bind_cps.
             eapply implMD_liftP.
             { eapply ZAG with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := 1) (size := 7176);
                 [exact HPR1| (first [abstract dlia | dlia])| (first [abstract dlia | dlia])| unfold HOOK_HDR; (first [abstract dlia | dlia])| exact GB1| exact BRK]. }
             cbv beta. intros r pst3 ms3 HR. destruct r as [q1|]; [| apply evt_done; apply implMD_unr].
             eapply evt_cut; [exact HR|]. cbv beta.
             intros ms4 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m3 & A1
                         & E4 & BRK3 & FRM3 & HP3 & SO3 & HDR1 & (body1 & BODY1) & AEF3 & MI3 & ST3 & ERR3 & AUX3 & RP3).
             subst ms4. rewrite USP in RP3, ST3.
             replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c)))) with (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c)))
               by (abstract (symmetry; apply ret_pc_even; [dlia| reflexivity])).
             pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q1, A1, req_fa 1 7176) HP3 (or_introl eq_refl)) as RG1.
             unfold rblock_range, req_fa in RG1. cbn [blk_addr blk_size fst snd] in RG1. destruct RG1 as (RA1 & RA2 & RA3 & RA4 & RA5).
             assert (RAh : hide (A1 + (32 + 1 * 7176) <= AddrUS.img_lo \/ AddrUS.img_hi <= A1)) by exact RA5. clear RA5.
             unfold HOOK_HDR in *.
             assert (ZS3 : rw_cells psegsUS m3 src (zs_cells z0 S AddrUS.f_fa_zalloc_hook AddrUS.f_fa_zfree_hook opq z1))
               by (abstract (eapply rpres_rw_cells_n; [apply zs_cells_size| exact RP3| exact ZS| eapply rclient_range_mono; [| exact SRCR]; dlia| exact SRCX])).
             assert (IS3 : rw_cells psegsUS m3 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))
               by (abstract (eapply rpres_rw_cells_n; [apply is_cells_size| exact RP3| exact IS| eapply rclient_range_mono; [| exact SR]; dlia| exact SX])).
             assert (DST3 : rw_cells psegsUS m3 dst [CB 112 dj])
               by (abstract (eapply rpres_rw_cells_n; [reflexivity| exact RP3| exact DST| eapply rclient_range_mono; [| exact DSTR]; dlia
                                             | intros a Ha HX; apply (DSTX a Ha); left; exact HX])).
             assert (WC3 : hide (rw_cells psegsUS m3 win [CB (Z.to_nat (2^wbits)) wb]))
               by (abstract (eapply rpres_rw_cells_n; [apply cb_size; dlia| exact RP3| exact WC1| eapply rclient_range_mono; [| exact WRANGE]; dlia| exact WNX])).
             match type of FR0 with rw_cells _ _ ?A ?cs =>
               assert (FR1 : rw_cells psegsUS m3 A cs)
                 by (abstract (eapply rpres_rw_cells; [exact RP3| exact FR0| left; dlia| simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; dlia]))
             end.
             clear FR0 ZS IS DST WC1 Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX ZSh ISh DSTh.
              
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 SRCR ltac:((first [abstract dlia | dlia])) ltac:((first [abstract dlia | dlia]))) as FZ1.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 SR ltac:((first [abstract dlia | dlia])) ltac:((first [abstract dlia | dlia]))) as FZ2.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 DSTR ltac:((first [abstract dlia | dlia])) ltac:((first [abstract dlia | dlia]))) as FZ3.
             pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 WRANGE ltac:((first [abstract dlia | dlia])) ltac:((first [abstract dlia | dlia]))) as FZ4.
             unfold req_fa in FZ1, FZ2, FZ3, FZ4.
             assert (FAz : hide ((A1 + (32 + 1 * 7176) <= src \/ src + 112 <= A1) /\ (A1 + (32 + 1 * 7176) <= S \/ S + 7176 <= A1)
                                 /\ (A1 + (32 + 1 * 7176) <= dst \/ dst + 112 <= A1) /\ (A1 + (32 + 1 * 7176) <= win \/ win + 2^wbits <= A1)))
               by (abstract (unfold hide; exact (conj FZ1 (conj FZ2 (conj FZ3 FZ4))))).
             clear FZ1 FZ2 FZ3 FZ4.
             assert (RPm0 : forall mz, munch [(A1 + 32, A1 + 32 + 7176)] m3 mz -> wmono psegsUS m3 mz ->
                                       rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m3 mz).
             { intros mz MUz WMz. eapply rpres_of_munch'; [exact MUz| exact WMz|].
               intros a Ha HC HX. cbn [outside]. split; [| exact I].
               pose proof (fresh_apart_addr _ _ _ _ _ _ _ _ HP3 HC ltac:((first [abstract dlia | dlia]))) as FAa.
               unfold req_fa in FAa. (first [abstract dlia | dlia]). }
              
             apply evt_done. apply implM_modify_seq. cbn [replayD]. apply implMD_bind_cps.
             apply implM_prefix'.
              
             zstep. bf BG1. zstep. zstep. zstep. zstep.
             eapply memset_Z0 with (D := A1 + 32) (n := 7176) (junk := body1); [(first [abstract dlia | dlia])| (first [abstract dlia | dlia])| (first [abstract dlia | dlia])| exact BODY1| exact MI3|].
             intros t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MIz NSZ.
             replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0xa0)))) with (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0xa0)))
               by (abstract (symmetry; apply ret_pc_even; [dlia| reflexivity])).
             pose proof (RPm0 _ MUz WMz) as RPm. clear RPm0.
              
             match type of ZS3 with rw_cells _ _ _ ?cs =>
               assert (ZS3z : rw_cells psegsUS m3z src cs)
                 by (abstract (unfold hide in FAz; destruct FAz as (F1 & _);
                     eapply rw_cells_transport_n; [apply zs_cells_size| exact ZS3| exact MUz| exact WMz| cbn; dlia]))
             end.
             match type of IS3 with rw_cells _ _ _ ?cs =>
               assert (IS3z : rw_cells psegsUS m3z S cs)
                 by (abstract (unfold hide in FAz; destruct FAz as (_ & F2 & _);
                     eapply rw_cells_transport_n; [apply is_cells_size| exact IS3| exact MUz| exact WMz| cbn; dlia]))
             end.
             assert (DST3z : rw_cells psegsUS m3z dst [CB 112 dj])
               by (abstract (unfold hide in FAz; destruct FAz as (_ & _ & F3 & _);
                   eapply rw_cells_transport_n; [reflexivity| exact DST3| exact MUz| exact WMz| cbn; dlia])).
             assert (WC3z : hide (rw_cells psegsUS m3z win [CB (Z.to_nat (2^wbits)) wb]))
               by (abstract (unfold hide in FAz, WC3 |- *; destruct FAz as (_ & _ & _ & F4);
                   eapply rw_cells_transport_n; [apply cb_size; dlia| exact WC3| exact MUz| exact WMz| cbn [disjoint_from]; dlia])).
             match type of FR1 with rw_cells _ _ ?A ?cs =>
               assert (FR1z : rw_cells psegsUS m3z A cs)
                 by (abstract (eapply rw_cells_transport; [exact FR1| exact MUz| exact WMz| cbn [disjoint_from]; simpl_sizes; dlia]))
             end.
             match type of ST3 with stk _ _ ?l ?h =>
               assert (ST3z : stk psegsUS m3z l h)
                 by (abstract (eapply stk_transport_disjoint; [exact ST3| exact MUz| exact WMz| cbn [disjoint_from]; dlia]))
             end.
             destruct (blk_munch_keeps _ _ _ _ _ _ _ (q1, A1, req_fa 1 7176) _ _ HP3 AEF3 ERR3 AUX3 MUz WMz
                         (or_introl eq_refl) ltac:(unfold req_fa; cbn; (first [abstract dlia | dlia])) ltac:(unfold req_fa; cbn; (first [abstract dlia | dlia])) ltac:((first [abstract dlia | dlia])))
               as (HP3z & AEF3z & ERR3z & AUX3z).
             clear ZS3 IS3 DST3 WC3 FR1 ST3 MI3 HP3 AEF3 ERR3 AUX3 BODY1 FAz.
             rename ZS3z into ZS3, IS3z into IS3, DST3z into DST3, WC3z into WC3, FR1z into FR1, ST3z into ST3, MIz into MI3,
                    HP3z into HP3, AEF3z into AEF3, ERR3z into ERR3, AUX3z into AUX3.
             clear body1. remember (repeat (Z_to_bv 8 0) (Z.to_nat 7176)) as body1 eqn:EB1 in NSZ. clear EB1. rename NSZ into BODY1.
             exact (copy_walkU23_p4b d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS BRK SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh ZSB ISB DSB DISJ MU WM ST junk CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 GB2 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 A1 BRK3 FRM3 SO3 HDR1 RP3 RA1 RA2 RA3 RA4 RAh t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MI3 body1 BODY1 RPm ZS3 IS3 DST3 WC3 FR1 ST3 HP3 AEF3 ERR3 AUX3).
  Qed.

  

  

  Lemma copy_walkU23_p2post :
      forall (d : DS),
      forall (st : PState),
      forall (LB LBL : list block),
      forall (m : mem),
      forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo ab : Z),
      forall (errv : word),
      forall (s : inflate_state),
      forall (src dst S : Z),
      forall (z0 z1 dj b1 b2 b2' b3 b4 b5 wb : list byte),
      forall (opq mode wbits whave lc dc nx : Z),
      forall (HP : RHEAP st (LB ++ LBL) m),
      forall (LBL0 : lbl_rel (d_blocks d) LBL),
      forall (m1 : mem),
      forall (AR : rw_cells psegsUS m1 (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)]),
      forall (NC : rw_cells psegsUS m1 ((addr! PAEF_BLOCK) + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))]),
      forall (EL : rw_cells psegsUS m1 ((addr! PAEF_BLOCK) + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))]),
      forall (rest : list byte),
      forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
      forall (EXT : rw_cells psegsUS m1 (addr! PAEF_EXT) [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]),
      forall (ERR : rw_cells psegsUS m1 (addr! RERRNO) [C4 errv]),
      forall (AUX : rauxv_ok m ab),
      forall (MI : mem_inv psegsUS m1),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (FRM : frm0 fc),
      forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
      forall (AN0 : 0 <= d_alloc_n d),
      forall (AN1 : d_alloc_n d + 2 < 2 ^ 31),
      forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
      forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
      forall (BRK : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried),
      forall (SRC0 : 0 < src),
      forall (SRCH : src + 112 <= 2 ^ 47),
      forall (SRC8 : src mod 8 = 0),
      forall (SRCR : rclient_range (LB ++ LBL) (bv_unsigned sp) src 112),
      forall (SRCX : no_hookX src 112),
      forall (S0 : 0 < S),
      forall (SH47 : S + 7176 <= 2 ^ 47),
      forall (S8 : S mod 8 = 0),
      forall (SR : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176),
      forall (SX : no_hookX S 7176),
      forall (MD : 0 <= mode < 2 ^ 31),
      forall (WBR : 0 <= wbits < 2 ^ 32),
      forall (NX : codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH),
      forall (LCR : 0 <= lc < 2 ^ 64),
      forall (DCR : 0 <= dc < 2 ^ 64),
      forall (WINP : 0 ≠ 0 → 0 <= wbits <= 23 ∧ 0 + 2 ^ wbits <= 2 ^ 47 ∧ rw_cells psegsUS m 0 [CB (Z.to_nat (2 ^ wbits)) wb] ∧ rclient_range (LB ++ LBL) (bv_unsigned sp) 0 (2 ^ wbits) ∧ no_hookX 0 (2 ^ wbits) ∧ 0 <= whave <= 2 ^ wbits),
      forall (WIN0 : 0 <= 0),
      forall (DST0 : 0 < dst),
      forall (DSTH : dst + 112 <= 2 ^ 47),
      forall (DST8 : dst mod 8 = 0),
      forall (DSTR : rclient_range (LB ++ LBL) (bv_unsigned sp) dst 112),
      forall (DSTX : no_libX dst 112),
      forall (DSTA : dst + 112 <= ab),
      forall (DJ3 : 0 ≠ 0 → dst + 112 <= 0 ∨ 0 + 2 ^ wbits <= dst),
      forall (HMD : is_mode s = mode),
      forall (HWB : is_wbits s = wbits),
      forall (HWH : is_whave s = whave),
      forall (HIWB : is_window_blk s = None),
      forall (HWIN : 0 = 0 ↔ (@None Prog.blk) = None),
      forall (LDh : hide (in_codes S lc ↔ in_codes S dc)),
      forall (ZSB : 0 <= src ∧ src + 112 <= 2 ^ 64),
      forall (ISB : 0 <= S ∧ S + 7176 <= 2 ^ 64),
      forall (DSB : 0 <= dst ∧ dst + 112 <= 2 ^ 64),
      forall (DISJ : hide ((bv_unsigned sp <= src ∨ src + 112 <= ATOP) ∧ (bv_unsigned sp <= S ∨ S + 7176 <= ATOP) ∧ (bv_unsigned sp <= dst ∨ dst + 112 <= ATOP) ∧ (dst + 112 <= src ∨ src + 112 <= dst) ∧ (dst + 112 <= S ∨ S + 7176 <= dst))),
      forall (MU : munch [(bv_unsigned sp + -48, bv_unsigned sp)] m m1),
      forall (WM : wmono psegsUS m m1),
      forall (ST : stk psegsUS m1 lo (bv_unsigned sp + -48)),
      forall (junk : list byte),
      forall (CHK : 16180 <= mode <= 16211),
      forall (B0 : 16180 <= mode),
      forall (B1 : mode <= 16211),
      forall (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp - 48),
      forall (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc lo ab),
      forall (GB1 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
      forall (q1 : bptr),
      forall (pst3 : PState),
      forall (ms3 : machine_state),
      forall (HR : evt psegsUS (λ ms'' : machine_state, ∃ (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' s0 (Z_to_bv 64 S) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 dst) (Z_to_bv 64 7176) (Z_to_bv 64 src) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c)))) fc' None m' (seg_rom psegsUS) ∧ Malloc.c_brk (Malloc.s_ctx (ps_m pst3)) <> Malloc.BrkUntried ∧ frm0 fc' ∧ RHEAP pst3 ((q1, A, req_fa 1 7176) :: LB ++ LBL) m' ∧ ps_so pst3 = ps_so st ∧ rw_cells psegsUS m' A [C8 (Z_to_bv 64 (1 * 7176))] ∧ (∃ body : list byte, rw_cells psegsUS m' (A + 32) [CB (Z.to_nat (1 * 7176)) body]) ∧ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' (dd_tick d) ∧ mem_inv psegsUS m' ∧ stk psegsUS m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) ∧ rw_cells psegsUS m' RERRNO [C4 errv] ∧ rauxv_ok m' ab ∧ rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) hook_X m1 m') ms3),
      forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      forall (FR' : bvmap 5 word),
      forall (fc' : bv 32),
      forall (m3 : mem),
      forall (A1 : Z),
      forall (BRK3 : Malloc.c_brk (Malloc.s_ctx (ps_m pst3)) <> Malloc.BrkUntried),
      forall (FRM3 : frm0 fc'),
      forall (SO3 : ps_so pst3 = ps_so st),
      forall (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 48) hook_X m1 m3),
      forall (RA1 : 0 < A1),
      forall (RA2 : A1 mod 16 = 0),
      forall (RA3 : 0 <= 32 + 1 * 7176),
      forall (RA4 : A1 + (32 + 1 * 7176) <= ATOP),
      forall (RAh : hide (A1 + (32 + 1 * 7176) <= (addr! AddrUS.img_lo) ∨ (addr! AddrUS.img_hi) <= A1)),
      forall (FAh : hide ((A1 + (32 + 1 * 7176) <= src ∨ src + 112 <= A1) ∧ (A1 + (32 + 1 * 7176) <= S ∨ S + 7176 <= A1) ∧ (A1 + (32 + 1 * 7176) <= dst ∨ dst + 112 <= A1))),
      forall (t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z : word),
      forall (m3z : mem),
      forall (MUz : munch [(A1 + 32, A1 + 32 + 7176)] m3 m3z),
      forall (WMz : wmono psegsUS m3 m3z),
      forall (MI3 : mem_inv psegsUS m3z),
      forall (body1 : list byte),
      forall (RPm : rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m3 m3z),
      forall (HP3 : RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m3z),
      forall (AEF3 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m3z (dd_tick d)),
      forall (ERR3 : rw_cells psegsUS m3z RERRNO [C4 errv]),
      forall (AUX3 : rauxv_ok m3z ab),
      forall (ra5 t05 t15 t25 a25 a35 a45 a55 a65 a75 t35 t45 t55 t65 : word),
      forall (m5 : mem),
      forall (WMT : wmono psegsUS m3z m5),
      forall (MIT : mem_inv psegsUS m5),
      forall (NSC : rw_cells psegsUS m5 (A1 + 32) (is_cells dst mode b1 wbits b2 whave b2' 0 b3 (rebase S (A1 + 32) lc) (rebase S (A1 + 32) dc) b4 (A1 + 32 + (nx - S)) b5)),
      forall (DSC : rw_cells psegsUS m5 dst (zs_cells z0 (A1 + 32) (addr! AddrUS.f_fa_zalloc_hook) (addr! AddrUS.f_fa_zfree_hook) opq z1)),
      forall (MUT' : munch [(dst, dst + 112); (A1 + 32, A1 + 32 + 7176)] m3z m5),
      forall (ST5 : stk psegsUS m5 lo (bv_unsigned sp)),
      ∃ (t0'0 t1'0 t2'0 a1 a2'0 a3'0 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t65) TEmpty) (Some a55) TEmpty) (Some t25) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some z64) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a75) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t05) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a35) (TNode TEmpty (Some t45) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a65) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a25) (TNode TEmpty (Some t35) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some z64) (TNode TEmpty (Some s10) TEmpty)) (Some t15) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a45) (TNode TEmpty (Some t55) TEmpty))))) FR' (ret_pc ra) fc' None m5 (seg_rom psegsUS) = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3'0) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2'0) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 Z_OK)) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegsUS) ∧ Malloc.c_brk (Malloc.s_ctx (ps_m pst3)) <> Malloc.BrkUntried ∧ frm0 fc'0 ∧ sd_alloc_n ((), sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2 (m32 (d_alloc_n d + 1)) = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n (sd_alloc_n ((), sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2 (m32 (d_alloc_n d + 1)))) ∧ d_alloc_n d <= d_alloc_n (sd_alloc_n ((), sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2 (m32 (d_alloc_n d + 1))) <= d_alloc_n d + 2 ∧ (∀ b : N, In b (map fst nb) → d_alloc_n d <= Z.of_N b < d_alloc_n (sd_alloc_n ((), sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2 (m32 (d_alloc_n d + 1)))) ∧ List.NoDup (map fst nb) ∧ lbl_rel nb NL ∧ RHEAP pst3 (LB ++ NL ++ LBL) m' ∧ ps_so pst3 = ps_so st ∧ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' (sd_alloc_n ((), sd_blocks (Some q1, d).2 ((Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state)) :: d_blocks (Some q1, d).2)).2 (m32 (d_alloc_n d + 1))) ∧ mem_inv psegsUS m' ∧ stk psegsUS m' lo (bv_unsigned sp) ∧ rw_cells psegsUS m' RERRNO [C4 errv] ∧ rauxv_ok m' ab ∧ - ((addr! (2^31))) <= Z_OK < (addr! (2^31)) ∧ Z_OK = Z_OK ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ Permutation.Permutation (map fst nb) (inf_blks (iset_self_blk s (Z.to_N (d_alloc_n d)))) ∧ (∃ (b : N) (ow : option N) (A : arr), iset_self_blk s (Z.to_N (d_alloc_n d)) = iset_window (iset_window_blk (iset_self_blk s b) ow) A ∧ arr_len A = match ow with | Some _ => 2 ^ wbits | None => arr_len (is_window s) end ∧ ∀ i : Z, 0 <= i < whave → arr_get A i = arr_get (is_window s) i) ∧ ∃ (blkS : block) (NS W' : Z), bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk (iset_self_blk s (Z.to_N (d_alloc_n d)))) = Some blkS ∧ NS = blk_addr blkS + 32 ∧ In blkS NL ∧ NS + 7176 <= blk_addr blkS + blk_size blkS ∧ match is_window_blk (iset_self_blk s (Z.to_N (d_alloc_n d))) with | Some bw => ∃ blkW : block, bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW ∧ W' = blk_addr blkW + 32 ∧ In blkW NL ∧ W' + 2 ^ wbits <= blk_addr blkW + blk_size blkW | None => W' = 0 end ∧ (W' = 0 ↔ 0 = 0) ∧ (dst + 112 <= NS ∨ NS + 7176 <= dst) ∧ (W' ≠ 0 → (dst + 112 <= W' ∨ W' + 2 ^ wbits <= dst) ∧ (NS + 7176 <= W' ∨ W' + 2 ^ wbits <= NS)) ∧ rw_cells psegsUS m' NS (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4 (NS + (nx - S)) b5) ∧ rw_cells psegsUS m' dst (zs_cells z0 NS (addr! AddrUS.f_fa_zalloc_hook) (addr! AddrUS.f_fa_zfree_hook) opq z1) ∧ (W' ≠ 0 → ∃ wb' : list byte, rw_cells psegsUS m' W' [CB (Z.to_nat (2 ^ wbits)) wb'] ∧ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS BRK SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WINP WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH HIWB HWIN LDh ZSB ISB DSB DISJ MU WM ST junk CHK B0 B1 USP HPR1 GB1 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 A1 BRK3 FRM3 SO3 RP3 RA1 RA2 RA3 RA4 RAh FAh t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MI3 body1 RPm HP3 AEF3 ERR3 AUX3 ra5 t05 t15 t25 a25 a35 a45 a55 a65 a75 t35 t45 t55 t65 m5 WMT MIT NSC DSC MUT' ST5.
    pose proof (@ATOP_lo rc) as AL.
          pose proof (rclient_range_statics _ _ _ _ _ _ HP DSTR ltac:(dlia) ltac:(dlia)) as (DE & DA).
          assert (DA1 : dst + 112 <= PAEF_BLOCK \/ PAEF_BLOCK + 24 <= dst)
            by (apply apart_of_pointwise; [dlia| dlia| intros a Ha Hb; apply (DSTX a Ha); right; left; exact Hb]).
          assert (DA2 : dst + 112 <= PAEF_EXT \/ PAEF_EXT + 4096 <= dst)
            by (apply apart_of_pointwise; [dlia| dlia| intros a Ha Hb; apply (DSTX a Ha); right; right; exact Hb]).
          assert (STh : hide ((dst + 112 <= RERRNO \/ RERRNO + 4 <= dst) /\ (dst + 112 <= RAUXV_CELL \/ RAUXV_CELL + 8 <= dst)
                              /\ (dst + 112 <= PAEF_BLOCK \/ PAEF_BLOCK + 24 <= dst) /\ (dst + 112 <= PAEF_EXT \/ PAEF_EXT + 4096 <= dst)))
            by (unfold hide; exact (conj DE (conj DA (conj DA1 DA2)))).
          clear DE DA DA1 DA2.
          destruct AEF3 as (AR3 & NC3 & EL3 & (rest3 & RL3 & EXT3)). unfold dd_tick in *.
          unfold PAEF_BLOCK, PAEF_EXT in AR3, NC3, EL3, EXT3, STh. unfold RERRNO in ERR3, STh. unfold RAUXV_CELL in STh.
          assert (AR5 : rw_cells psegsUS m5 (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)])
            by (unfold hide in STh, RAh; destruct STh as (_ & _ & S3 & _);
                eapply rw_cells_transport; [exact AR3| exact MUT'| exact WMT| cbn [disjoint_from]; simpl_sizes; dlia]).
          match type of NC3 with rw_cells _ _ ?X ?cs => assert (NC5 : rw_cells psegsUS m5 X cs)
            by (unfold hide in STh, RAh; destruct STh as (_ & _ & S3 & _);
                eapply rw_cells_transport; [exact NC3| exact MUT'| exact WMT| cbn [disjoint_from]; simpl_sizes; dlia]) end.
          match type of EL3 with rw_cells _ _ ?X ?cs => assert (EL5 : rw_cells psegsUS m5 X cs)
            by (unfold hide in STh, RAh; destruct STh as (_ & _ & S3 & _);
                eapply rw_cells_transport; [exact EL3| exact MUT'| exact WMT| cbn [disjoint_from]; simpl_sizes; dlia]) end.
          match type of EXT3 with rw_cells _ _ ?X ?cs => assert (EXT5 : rw_cells psegsUS m5 X cs)
            by (unfold hide in STh, RAh; destruct STh as (_ & _ & _ & S4);
                eapply (rw_cells_transport_n _ _ _ _ _ 4096); [reflexivity| exact EXT3| exact MUT'| exact WMT| cbn [disjoint_from]; dlia]) end.
          assert (ERR5 : rw_cells psegsUS m5 (addr! RERRNO) [C4 errv])
            by (unfold hide in STh, RAh; destruct STh as (S1 & _ & _ & _);
                eapply rw_cells_transport; [exact ERR3| exact MUT'| exact WMT| cbn [disjoint_from]; simpl_sizes; dlia]).
          assert (AUX5 : rauxv_ok m5 ab).    
          { unfold hide in STh, RAh; destruct STh as (_ & S2 & _ & _).
            eapply rauxv_ok_frame; [exact AUX3| exact MUT'| exact WMT|].
            unfold RAUXV_CELL; cbn [app fst snd].
            constructor; [cbn [fst snd]; first [solve [destruct S2 as [S2|S2]; destruct RAh as [RAh|RAh]; clear_disj; lia] | dlia]|].
            constructor; [cbn [fst snd]; first [solve [destruct S2 as [S2|S2]; destruct RAh as [RAh|RAh]; clear_disj; lia] | dlia]| constructor]. }
          clear AR3 NC3 EL3 EXT3 ERR3 AUX3.
          do 17 eexists. exists [(Z.to_N (d_alloc_n d), (q1, req_fa 1 SIZEOF_inflate_state))], [(q1, A1, req_fa 1 SIZEOF_inflate_state)].
          split; [reflexivity|]. split; [exact BRK3|]. split; [exact FRM3|].
          split; [cbn [zg_tick app]; rewrite d_alloc_n_sd; reflexivity|].
          split; [rewrite d_alloc_n_sd; cbn [zg_tick]; rewrite m32_small by dlia; dlia|].
          split; [intros b [E|[]]; cbn [fst] in E; subst b; rewrite d_alloc_n_sd; cbn [zg_tick]; rewrite m32_small by dlia;
                  rewrite Z2N.id by dlia; dlia|].
          split; [constructor; [intros []| constructor]|].
          split; [cbn; split; [reflexivity| split; [reflexivity| exact I]]|].
          split.
          { apply RHEAP_perm with (LB := (q1, A1, req_fa 1 SIZEOF_inflate_state) :: LB ++ LBL); [| apply Permutation.Permutation_middle].
            eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP3| exact MUT'| exact WMT|].
            constructor; [apply rclient_write_ok_cons; eapply rclient_range_wok; [| | exact DSTR]; dlia|].
            constructor; [| constructor]. unfold rclient_write_ok. right; right. exists (q1, A1, req_fa 1 SIZEOF_inflate_state).
            split; [left; reflexivity| cbn; unfold req_fa, SIZEOF_inflate_state; cbn; dlia]. }
          split; [exact SO3|].
          split.
          { unfold aef_cells. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n sd_blocks zg_tick].
            split; [exact AR5|]. split; [exact NC5|]. split; [exact EL5|]. exists rest3. split; [exact RL3| exact EXT5]. }
          split; [exact MIT|]. split; [exact ST5|]. split; [exact ERR5|]. split; [exact AUX5|].
          split; [unfold Z_OK; dlia|].
          split; [reflexivity|].
          split.
          { eapply rpres_trans.
            { eapply (USpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo);
                [exact HP| exact MU| exact WM| constructor; [right; cbn [fst snd]; split; dlia| constructor]| exact ATL| dlia]. }
            eapply rpres_trans.
            { eapply rpres_weaken; [exact RP3| dlia| auto| intros a Ha; right; exact Ha]. }
            eapply rpres_trans; [exact RPm|].
            eapply rpres_of_munch'; [exact MUT'| exact WMT|].
            intros a Ha HC HX. cbn [outside]. split; [intros Hd; apply HX; left; exact Hd|].
            split; [| exact I].
            pose proof (fresh_apart_addr _ _ _ _ _ _ _ _ HP3 HC ltac:(dlia)) as FAa. unfold req_fa, SIZEOF_inflate_state in FAa. cbn in FAa. dlia. }
          split; [apply perm_self_none; exact HIWB|].
          split; [exists (Z.to_N (d_alloc_n d)), None, (is_window s);
                  split; [apply iset_window_none14; exact HIWB| split; [reflexivity| intros i Hi; reflexivity]]|].
          exists (q1, A1, req_fa 1 SIZEOF_inflate_state), (A1 + 32), 0.
          split; [cbn [bmap app is_self_blk is_reqwrap is_reqbits iset_self_blk iset_reqwrap iset_reqbits]; rewrite N.eqb_refl; reflexivity|].
          split; [unfold HOOK_HDR; reflexivity|].
          split; [left; reflexivity|].
          split; [cbn [blk_addr blk_size fst snd]; unfold req_fa, SIZEOF_inflate_state; cbn; dlia|].
          split; [cbn [is_window_blk iset_self_blk iset_reqwrap iset_reqbits]; rewrite HIWB; reflexivity|].
          split; [tauto|].
          split; [unfold hide in FAh; destruct FAh as (_ & _ & F3); dlia|].
          split; [intros H; exfalso; apply H; reflexivity|].
          split; [exact NSC|]. split; [exact DSC|].
          intros H; exfalso; apply H; reflexivity.
  Qed.

   
  Lemma copy_walkU23_p2b :
      forall (d : DS),
      forall (st : PState),
      forall (LB LBL : list block),
      forall (m : mem),
      forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo ab : Z),
      forall (errv : word),
      forall (s : inflate_state),
      forall (src dst S : Z),
      forall (z0 z1 dj b1 b2 b2' b3 b4 b5 wb : list byte),
      forall (opq mode wbits whave lc dc nx : Z),
      forall (HP : RHEAP st (LB ++ LBL) m),
      forall (LBL0 : LibBlkMap.lbl_rel (d_blocks d) LBL),
      forall (m1 : mem),
      forall (AR : rw_cells psegsUS m1 (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)]),
      forall (NC : rw_cells psegsUS m1 ((addr! PAEF_BLOCK) + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))]),
      forall (EL : rw_cells psegsUS m1 ((addr! PAEF_BLOCK) + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))]),
      forall (rest : list byte),
      forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
      forall (EXT : rw_cells psegsUS m1 (addr! PAEF_EXT) [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]),
      forall (ERR : rw_cells psegsUS m1 (addr! RERRNO) [C4 errv]),
      forall (AUX : rauxv_ok m ab),
      forall (MI : mem_inv psegsUS m1),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (FRM : frm0 fc),
      forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
      forall (AN0 : 0 <= d_alloc_n d),
      forall (AN1 : d_alloc_n d + 2 < 2 ^ 31),
      forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
      forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
      forall (BRK : Malloc.c_brk (Malloc.s_ctx (ps_m st)) ≠ Malloc.BrkUntried),
      forall (SRC0 : 0 < src),
      forall (SRCH : src + 112 <= 2 ^ 47),
      forall (SRC8 : src mod 8 = 0),
      forall (SRCR : rclient_range (LB ++ LBL) (bv_unsigned sp) src 112),
      forall (SRCX : no_hookX src 112),
      forall (S0 : 0 < S),
      forall (SH47 : S + 7176 <= 2 ^ 47),
      forall (S8 : S mod 8 = 0),
      forall (SR : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176),
      forall (SX : no_hookX S 7176),
      forall (MD : 0 <= mode < 2 ^ 31),
      forall (WBR : 0 <= wbits < 2 ^ 32),
      forall (NX : codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH),
      forall (LCR : 0 <= lc < 2 ^ 64),
      forall (DCR : 0 <= dc < 2 ^ 64),
      forall (WINP : 0 ≠ 0 → 0 <= wbits <= 23 ∧ 0 + 2 ^ wbits <= 2 ^ 47 ∧ rw_cells psegsUS m 0 [CB (Z.to_nat (2 ^ wbits)) wb] ∧ rclient_range (LB ++ LBL) (bv_unsigned sp) 0 (2 ^ wbits) ∧ no_hookX 0 (2 ^ wbits) ∧ 0 <= whave <= 2 ^ wbits),
      forall (WIN0 : 0 <= 0),
      forall (DST0 : 0 < dst),
      forall (DSTH : dst + 112 <= 2 ^ 47),
      forall (DST8 : dst mod 8 = 0),
      forall (DSTR : rclient_range (LB ++ LBL) (bv_unsigned sp) dst 112),
      forall (DSTX : no_libX dst 112),
      forall (DSTA : dst + 112 <= ab),
      forall (DJ3 : 0 ≠ 0 → dst + 112 <= 0 ∨ 0 + 2 ^ wbits <= dst),
      forall (HMD : is_mode s = mode),
      forall (HWB : is_wbits s = wbits),
      forall (HWH : is_whave s = whave),
      forall (HIWB : is_window_blk s = None),
      forall (HWIN : 0 = 0 ↔ @None Prog.blk = @None Prog.blk),
      forall (LDh : hide (in_codes S lc ↔ in_codes S dc)),
      forall (ZSB : 0 <= src ∧ src + 112 <= 2 ^ 64),
      forall (ISB : 0 <= S ∧ S + 7176 <= 2 ^ 64),
      forall (DSB : 0 <= dst ∧ dst + 112 <= 2 ^ 64),
      forall (DISJ : hide ((bv_unsigned sp <= src ∨ src + 112 <= ATOP) ∧ (bv_unsigned sp <= S ∨ S + 7176 <= ATOP) ∧ (bv_unsigned sp <= dst ∨ dst + 112 <= ATOP) ∧ (dst + 112 <= src ∨ src + 112 <= dst) ∧ (dst + 112 <= S ∨ S + 7176 <= dst))),
      forall (MU : munch [(bv_unsigned sp + -48, bv_unsigned sp)] m m1),
      forall (WM : wmono psegsUS m m1),
      forall (ST : stk psegsUS m1 lo (bv_unsigned sp + -48)),
      forall (junk : list byte),
      forall (CHK : 16180 <= mode <= 16211),
      forall (B0 : 16180 <= mode),
      forall (B1 : mode <= 16211),
      forall (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp - 48),
      forall (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc lo ab),
      forall (GB1 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
      forall (q1 : bptr),
      forall (pst3 : PState),
      forall (ms3 : machine_state),
      forall (HR : evt psegsUS (λ ms'' : machine_state, ∃ (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (A : Z), ms'' = MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0' t1' t2' s0 (Z_to_bv 64 S) (Z_to_bv 64 (A + 32)) a1' a2' a3' a4' a5' a6' a7' (Z_to_bv 64 dst) (Z_to_bv 64 7176) (Z_to_bv 64 src) s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c)))) fc' None m' (seg_rom psegsUS) ∧ Malloc.c_brk (Malloc.s_ctx (ps_m pst3)) ≠ Malloc.BrkUntried ∧ frm0 fc' ∧ RHEAP pst3 ((q1, A, req_fa 1 7176) :: LB ++ LBL) m' ∧ ps_so pst3 = ps_so st ∧ rw_cells psegsUS m' A [C8 (Z_to_bv 64 (1 * 7176))] ∧ (∃ body : list byte, rw_cells psegsUS m' (A + 32) [CB (Z.to_nat (1 * 7176)) body]) ∧ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' (dd_tick d) ∧ mem_inv psegsUS m' ∧ stk psegsUS m' lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) ∧ rw_cells psegsUS m' RERRNO [C4 errv] ∧ rauxv_ok m' ab ∧ rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48))) hook_X m1 m') ms3),
      forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      forall (FR' : bvmap 5 word),
      forall (fc' : bv 32),
      forall (m3 : mem),
      forall (A1 : Z),
      forall (BRK3 : Malloc.c_brk (Malloc.s_ctx (ps_m pst3)) ≠ Malloc.BrkUntried),
      forall (FRM3 : frm0 fc'),
      forall (SO3 : ps_so pst3 = ps_so st),
      forall (HDR1 : rw_cells psegsUS m3 A1 [C8 (Z_to_bv 64 (1 * 7176))]),
      forall (RP3 : rpres (LB ++ LBL) (bv_unsigned sp - 48) hook_X m1 m3),
      forall (RA1 : 0 < A1),
      forall (RA2 : A1 mod 16 = 0),
      forall (RA3 : 0 <= 32 + 1 * 7176),
      forall (RA4 : A1 + (32 + 1 * 7176) <= ATOP),
      forall (RAh : hide (A1 + (32 + 1 * 7176) <= (addr! AddrUS.img_lo) ∨ (addr! AddrUS.img_hi) <= A1)),
      forall (FAh : hide ((A1 + (32 + 1 * 7176) <= src ∨ src + 112 <= A1) ∧ (A1 + (32 + 1 * 7176) <= S ∨ S + 7176 <= A1) ∧ (A1 + (32 + 1 * 7176) <= dst ∨ dst + 112 <= A1))),
      forall (t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z : word),
      forall (m3z : mem),
      forall (MUz : munch [(A1 + 32, A1 + 32 + 7176)] m3 m3z),
      forall (WMz : wmono psegsUS m3 m3z),
      forall (MI3 : mem_inv psegsUS m3z),
      forall (body1 : list byte),
      forall (BODY1 : rw_cells psegsUS m3z (A1 + 32) [CB (Z.to_nat 7176) body1]),
      forall (RPm : rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m3 m3z),
      forall (ZS3 : rw_cells psegsUS m3z src (zs_cells z0 S (addr! AddrUS.f_fa_zalloc_hook) (addr! AddrUS.f_fa_zfree_hook) opq z1)),
      forall (IS3 : rw_cells psegsUS m3z S (is_cells src mode b1 wbits b2 whave b2' 0 b3 lc dc b4 nx b5)),
      forall (DST3 : rw_cells psegsUS m3z dst [CB 112 dj]),
      forall (FR1 : rw_cells psegsUS m3z (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
      forall (ST3 : stk psegsUS m3z lo (bv_unsigned sp - 48)),
      forall (HP3 : RHEAP pst3 ((q1, A1, req_fa 1 7176) :: LB ++ LBL) m3z),
      forall (AEF3 : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m3z (dd_tick d)),
      forall (ERR3 : rw_cells psegsUS m3z RERRNO [C4 errv]),
      forall (AUX3 : rauxv_ok m3z ab),
      evt psegsUS (λ ms' : machine_state, implM psegsUS (match (Some q1, d).1 with | Some p => modify (λ d0 : DS, sd_blocks d0 ((Z.to_N (d_alloc_n d), (p, req_fa 1 SIZEOF_inflate_state)) :: d_blocks d0));;; ret () | None => unrD end (Some q1, d).2) pst3 (λ (pr : () * DS) (s' : PState) (ms'0 : machine_state), implM psegsUS ((modify (λ d0 : DS, sd_alloc_n d0 (m32 (d_alloc_n d + 1)));;; ret (Some (iset_self_blk s (Z.to_N (d_alloc_n d))), Z_OK)) pr.2) s' (λ (r : option inflate_state * Z * DS) (st' : PState) (ms'1 : machine_state), let '(os, rcv, d') := r in ∃ (t0'0 t1'0 t2'0 a1 a2'0 a3'0 a4'0 a5'0 a6'0 a7'0 t3'0 t4'0 t5'0 t6'0 : word) (FR'0 : bvmap 5 word) (fc'0 : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), ms'1 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6'0) TEmpty) (Some a5'0) TEmpty) (Some t2'0) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7'0) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0'0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3'0) (TNode TEmpty (Some t4'0) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6'0) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2'0) (TNode TEmpty (Some t3'0) TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 rcv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1'0) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4'0) (TNode TEmpty (Some t5'0) TEmpty))))) FR'0 (ret_pc ra) fc'0 None m' (seg_rom psegsUS) ∧ Malloc.c_brk (Malloc.s_ctx (ps_m st')) ≠ Malloc.BrkUntried ∧ frm0 fc'0 ∧ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') ∧ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 2 ∧ (∀ b : N, In b (map fst nb) → d_alloc_n d <= Z.of_N b < d_alloc_n d') ∧ List.NoDup (map fst nb) ∧ LibBlkMap.lbl_rel nb NL ∧ RHEAP st' (LB ++ NL ++ LBL) m' ∧ ps_so st' = ps_so st ∧ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d' ∧ mem_inv psegsUS m' ∧ stk psegsUS m' lo (bv_unsigned sp) ∧ rw_cells psegsUS m' RERRNO [C4 errv] ∧ rauxv_ok m' ab ∧ - ((addr! (2^31))) <= rcv < (addr! (2^31)) ∧ match os with | Some s'0 => rcv = Z_OK ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ Permutation.Permutation (map fst nb) (inf_blks s'0) ∧ (∃ (b : N) (ow : option N) (A : arr), s'0 = iset_window (iset_window_blk (iset_self_blk s b) ow) A ∧ arr_len A = match ow with | Some _ => 2 ^ wbits | None => arr_len (is_window s) end ∧ ∀ i : Z, 0 <= i < whave → arr_get A i = arr_get (is_window s) i) ∧ ∃ (blkS : block) (NS W' : Z), LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk s'0) = Some blkS ∧ NS = blk_addr blkS + 32 ∧ In blkS NL ∧ NS + 7176 <= blk_addr blkS + blk_size blkS ∧ match is_window_blk s'0 with | Some bw => ∃ blkW : block, LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW ∧ W' = blk_addr blkW + 32 ∧ In blkW NL ∧ W' + 2 ^ wbits <= blk_addr blkW + blk_size blkW | None => W' = 0 end ∧ (W' = 0 ↔ 0 = 0) ∧ (dst + 112 <= NS ∨ NS + 7176 <= dst) ∧ (W' ≠ 0 → (dst + 112 <= W' ∨ W' + 2 ^ wbits <= dst) ∧ (NS + 7176 <= W' ∨ W' + 2 ^ wbits <= NS)) ∧ rw_cells psegsUS m' NS (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4 (NS + (nx - S)) b5) ∧ rw_cells psegsUS m' dst (zs_cells z0 NS (addr! AddrUS.f_fa_zalloc_hook) (addr! AddrUS.f_fa_zfree_hook) opq z1) ∧ (W' ≠ 0 → ∃ wb' : list byte, rw_cells psegsUS m' W' [CB (Z.to_nat (2 ^ wbits)) wb'] ∧ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb) | None => rcv ≠ Z_OK ∧ nb = [] ∧ NL = [] ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ ∃ dj' : list byte, rw_cells psegsUS m' dst [CB 112 dj'] end) ms'0) ms') (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0xa0))) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0z t1z t2z (Z_to_bv 64 (A1 + 32)) (Z_to_bv 64 S) (Z_to_bv 64 (A1 + 32)) a1z a2z a3z a4z a5z a6z a7z (Z_to_bv 64 dst) (Z_to_bv 64 7176) (Z_to_bv 64 src) s5 s6 s7 s8 s9 s10 s11 t3z t4z t5z t6z) FR' (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0xa0))) fc' None m3z (seg_rom psegsUS)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS BRK SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WINP WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH HIWB HWIN LDh ZSB ISB DSB DISJ MU WM ST junk CHK B0 B1 USP HPR1 GB1 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 A1 BRK3 FRM3 SO3 HDR1 RP3 RA1 RA2 RA3 RA4 RAh FAh t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MI3 body1 BODY1 RPm ZS3 IS3 DST3 FR1 ST3 HP3 AEF3 ERR3 AUX3.
    pose proof (@ATOP_lo rc) as AL.
           
          pose proof IS3 as IS3'. apply is_cells_split in IS3'. destruct IS3' as (_ & _ & _ & _ & _ & _ & _ & IWIN3 & _).
          zstep. zstep. bt BG2. zstep.
          clear IWIN3.
           
          eapply copy_tail23 with (W := 0) (win := 0) (wbits := wbits) (whave := whave) (mode := mode) (lc := lc) (dc := dc) (nx := nx)
            (za := AddrUS.f_fa_zalloc_hook) (zf := AddrUS.f_fa_zfree_hook) (opq := opq) (z0 := z0) (z1 := z1) (dj := dj)
            (b1 := b1) (b2 := b2) (b2' := b2') (b3 := b3) (b4 := b4) (b5 := b5) (body := body1) (wb := wb) (wbody := @nil byte).
           
          1: (dlia).
          1: (dlia).
          1: (dlia).
          1: (dlia).
          1: (dlia).
          1: (dlia).
          1: (dlia).
          1: (dlia).
          1: (dlia).
          1: (dlia).
          1: (dlia).
          1: (unfold codes_lo, CODE_SIZE, ENOUGH, ENOUGH_LENS, ENOUGH_DISTS, IS_CODES in NX; cbn in NX; dlia).
          1: (dlia).
          1: (dlia).
          1: ( 
              intros IL; unfold hide in LDh; apply (proj1 LDh) in IL;
              unfold in_codes, codes_last, codes_lo, CODE_SIZE in IL |- *; dlia).
          1: (tauto).
          1: (dlia).
          1: (dlia).
          1: (intros H; exfalso; apply H; reflexivity).
          1: (unfold hide in DISJ; destruct DISJ as (_ & _ & _ & D1 & _); first [solve [clear - D1; lia] | dlia]).
          1: (unfold hide in DISJ; destruct DISJ as (_ & _ & _ & _ & D2); first [solve [clear - D2; lia] | dlia]).
          1: (unfold hide in FAh; destruct FAh as (_ & _ & F3); first [solve [clear - F3; lia] | dlia]).
          1: (unfold hide in FAh; destruct FAh as (F1 & _ & _); first [solve [clear - F1; lia] | dlia]).
          1: (unfold hide in FAh; destruct FAh as (_ & F2 & _); first [solve [clear - F2; lia] | dlia]).
          1: (intros H; exfalso; apply H; reflexivity).
          1: (exact ZS3).
          1: (exact IS3).
          1: (exact DST3).
          1: (exact BODY1).
          1: (intros H; exfalso; apply H; reflexivity).
          1: (exact MI3).
          intros ra5 t05 t15 t25 a25 a35 a45 a55 a65 a75 t35 t45 t55 t65 m5 MUT WMT MIT NSC DSC _.
           
          rewrite (issued_eq_02 S _ lc dc LDh) in NSC.
          unfold WALL, wlen in MUT. cbn [Z.eqb] in MUT.
          match type of MUT with munch _ ?ma ?mb =>
            assert (MUT' : munch [(dst, dst + 112); (A1 + 32, A1 + 32 + 7176)] ma mb)
              by (eapply munch_weaken; [| exact MUT]; subfp)
          end.
          clear MUT ZS3 IS3 DST3 BODY1 HDR1.
           
          match type of FR1 with rw_cells _ _ ?A ?cs =>
            assert (FR5 : rw_cells psegsUS m5 A cs)
              by (unfold hide in DISJ; destruct DISJ as (_ & _ & DB & _ & _);
                  eapply rw_cells_transport; [exact FR1| exact MUT'| exact WMT| cbn [disjoint_from]; simpl_sizes; dlia])
          end.
          assert (ST5 : stk psegsUS m5 lo (bv_unsigned sp - 48))
            by (unfold hide in DISJ; destruct DISJ as (_ & _ & DB & _ & _);
                eapply stk_transport_disjoint; [exact ST3| exact MUT'| exact WMT| cbn [disjoint_from]; dlia]).
          clear FR1 ST3.
           
          zstep.
          zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR5 ST5 (bv_unsigned sp). zstep. zstep.
          apply evt_done.
           
          apply implM_modify_seq. apply implMD_ret. apply evt_done.
          apply implM_modify_ret'. apply evt_done.
           
              
             exact (copy_walkU23_p2post d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS BRK SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WINP WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH HIWB HWIN LDh ZSB ISB DSB DISJ MU WM ST junk CHK B0 B1 USP HPR1 GB1 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 A1 BRK3 FRM3 SO3 RP3 RA1 RA2 RA3 RA4 RAh FAh t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MI3 body1 RPm HP3 AEF3 ERR3 AUX3 ra5 t05 t15 t25 a25 a35 a45 a55 a65 a75 t35 t45 t55 t65 m5 WMT MIT NSC DSC MUT' ST5).
  Qed.

  Lemma copy_walkU23_p2 :
      forall (d : DS),
      forall (st : PState),
      forall (LB LBL : list block),
      forall (m : mem),
      forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo ab : Z),
      forall (errv : word),
      forall (s : inflate_state),
      forall (src dst S win : Z),
      forall (z0 z1 dj b1 b2 b2' b3 b4 b5 wb : list byte),
      forall (opq mode wbits whave lc dc nx : Z),
      forall (HP : RHEAP st (LB ++ LBL) m),
      forall (LBL0 : lbl_rel (d_blocks d) LBL),
      forall (m1 : mem),
      forall (AR : rw_cells psegsUS m1 (PAEF_BLOCK) [C1 (Z_to_bv 8 1)]),
      forall (NC : rw_cells psegsUS m1 ((PAEF_BLOCK) + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))]),
      forall (EL : rw_cells psegsUS m1 ((PAEF_BLOCK) + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))]),
      forall (rest : list byte),
      forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
      forall (EXT : rw_cells psegsUS m1 (PAEF_EXT) [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]),
      forall (ERR : rw_cells psegsUS m1 (RERRNO) [C4 errv]),
      forall (AUX : rauxv_ok m ab),
      forall (MI : mem_inv psegsUS m1),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (FRM : frm0 fc),
      forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
      forall (AN0 : 0 <= d_alloc_n d),
      forall (AN1 : d_alloc_n d + 2 < 2 ^ 31),
      forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
      forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
      forall (BRK : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried),
      forall (SRC0 : 0 < src),
      forall (SRCH : src + 112 <= 2 ^ 47),
      forall (SRC8 : src mod 8 = 0),
      forall (SRCR : rclient_range (LB ++ LBL) (bv_unsigned sp) src 112),
      forall (SRCX : no_hookX src 112),
      forall (S0 : 0 < S),
      forall (SH47 : S + 7176 <= 2 ^ 47),
      forall (S8 : S mod 8 = 0),
      forall (SR : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176),
      forall (SX : no_hookX S 7176),
      forall (MD : 0 <= mode < 2 ^ 31),
      forall (WBR : 0 <= wbits < 2 ^ 32),
      forall (NX : codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH),
      forall (LCR : 0 <= lc < 2 ^ 64),
      forall (DCR : 0 <= dc < 2 ^ 64),
      forall (WIN0 : 0 <= win),
      forall (WINP : win ≠ 0 → 0 <= wbits <= 23 ∧ win + 2 ^ wbits <= 2 ^ 47 ∧ rw_cells psegsUS m win [CB (Z.to_nat (2 ^ wbits)) wb] ∧ rclient_range (LB ++ LBL) (bv_unsigned sp) win (2 ^ wbits) ∧ no_hookX win (2 ^ wbits) ∧ 0 <= whave <= 2 ^ wbits),
      forall (DST0 : 0 < dst),
      forall (DSTH : dst + 112 <= 2 ^ 47),
      forall (DST8 : dst mod 8 = 0),
      forall (DSTR : rclient_range (LB ++ LBL) (bv_unsigned sp) dst 112),
      forall (DSTX : no_libX dst 112),
      forall (DSTA : dst + 112 <= ab),
      forall (DJ3 : win ≠ 0 → dst + 112 <= win ∨ win + 2 ^ wbits <= dst),
      forall (HMD : is_mode s = mode),
      forall (HWB : is_wbits s = wbits),
      forall (HWH : is_whave s = whave),
      forall (HIWB : is_window_blk s = None),
      forall (HWIN : win = 0 ↔ (@None Prog.blk) = None),
      forall (LDh : hide (in_codes S lc ↔ in_codes S dc)),
      forall (ZSB : 0 <= src ∧ src + 112 <= 2 ^ 64),
      forall (ISB : 0 <= S ∧ S + 7176 <= 2 ^ 64),
      forall (DSB : 0 <= dst ∧ dst + 112 <= 2 ^ 64),
      forall (DISJ : hide ((bv_unsigned sp <= src ∨ src + 112 <= ATOP) ∧ (bv_unsigned sp <= S ∨ S + 7176 <= ATOP) ∧ (bv_unsigned sp <= dst ∨ dst + 112 <= ATOP) ∧ (dst + 112 <= src ∨ src + 112 <= dst) ∧ (dst + 112 <= S ∨ S + 7176 <= dst))),
      forall (ZSh : hide (rw_cells psegsUS m src (zs_cells z0 S (AddrUS.f_fa_zalloc_hook) (AddrUS.f_fa_zfree_hook) opq z1))),
      forall (ISh : hide (rw_cells psegsUS m S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))),
      forall (DSTh : hide (rw_cells psegsUS m dst [CB 112 dj])),
      forall (MU : munch [(bv_unsigned sp + -48, bv_unsigned sp)] m m1),
      forall (WM : wmono psegsUS m m1),
      forall (ST : stk psegsUS m1 lo (bv_unsigned sp + -48)),
      forall (junk : list byte),
      forall (FR0 : rw_cells psegsUS m1 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
      forall (ZS : rw_cells psegsUS m1 src (zs_cells z0 S (AddrUS.f_fa_zalloc_hook) (AddrUS.f_fa_zfree_hook) opq z1)),
      forall (IS : rw_cells psegsUS m1 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5)),
      forall (DST : rw_cells psegsUS m1 dst [CB 112 dj]),
      forall (Z0 : rw_cells psegsUS m1 src [CB 56 z0]),
      forall (ZST : rw_cells psegsUS m1 (src + 56) [C8 (Z_to_bv 64 S)]),
      forall (ZZA : rw_cells psegsUS m1 (src + 64) [C8 (Z_to_bv 64 (AddrUS.f_fa_zalloc_hook))]),
      forall (ZZF : rw_cells psegsUS m1 (src + 72) [C8 (Z_to_bv 64 (AddrUS.f_fa_zfree_hook))]),
      forall (ZOP : rw_cells psegsUS m1 (src + 80) [C8 (Z_to_bv 64 opq)]),
      forall (Z1 : rw_cells psegsUS m1 (src + 88) [CB 24 z1]),
      forall (ISTRM : rw_cells psegsUS m1 S [C8 (Z_to_bv 64 src)]),
      forall (IMODE : rw_cells psegsUS m1 (S + 8) [C4 (Z_to_bv 64 mode)]),
      forall (IB1 : rw_cells psegsUS m1 (S + 12) [CB 56 b1]),
      forall (IWB : rw_cells psegsUS m1 (S + 68) [C4 (Z_to_bv 64 wbits)]),
      forall (IB2 : rw_cells psegsUS m1 (S + 72) [CB 4 b2]),
      forall (IWH : rw_cells psegsUS m1 (S + 76) [C4 (Z_to_bv 64 whave)]),
      forall (IB2' : rw_cells psegsUS m1 (S + 80) [CB 8 b2']),
      forall (IWIN : rw_cells psegsUS m1 (S + 88) [C8 (Z_to_bv 64 win)]),
      forall (IB3 : rw_cells psegsUS m1 (S + 96) [CB 24 b3]),
      forall (ILC : rw_cells psegsUS m1 (S + 120) [C8 (Z_to_bv 64 lc)]),
      forall (IDC : rw_cells psegsUS m1 (S + 128) [C8 (Z_to_bv 64 dc)]),
      forall (IB4 : rw_cells psegsUS m1 (S + 136) [CB 24 b4]),
      forall (INX : rw_cells psegsUS m1 (S + 160) [C8 (Z_to_bv 64 nx)]),
      forall (CHK : 16180 <= mode <= 16211),
      forall (B0 : 16180 <= mode),
      forall (B1 : mode <= 16211),
      forall (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp - 48),
      forall (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c))) (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc lo ab),
      forall (GB1 : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = false),
      evt psegsUS (λ ms' : machine_state, implM psegsUS (match ZIface.sret (Some (iset_self_blk s (Z.to_N (d_alloc_n d))), Z_OK) {| zg_tick := m32 (d_alloc_n d + 1); zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [ZA (Z.to_N (d_alloc_n d)) (req_fa 1 SIZEOF_inflate_state)] |} with | Prog.MRet (a, g) => replayD raw_malloc raw_free (rev (zg_log g));;; modify (λ d0 : DS, sd_alloc_n d0 (zg_tick g));;; ret a | _ => unrD end d) st (λ (r : option inflate_state * Z * DS) (st' : PState) (ms'0 : machine_state), let '(os, rcv, d') := r in ∃ (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3') (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2') (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 rcv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegsUS) ∧ Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried ∧ frm0 fc' ∧ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') ∧ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 2 ∧ (∀ b : N, In b (map fst nb) → d_alloc_n d <= Z.of_N b < d_alloc_n d') ∧ List.NoDup (map fst nb) ∧ lbl_rel nb NL ∧ RHEAP st' (LB ++ NL ++ LBL) m' ∧ ps_so st' = ps_so st ∧ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d' ∧ mem_inv psegsUS m' ∧ stk psegsUS m' lo (bv_unsigned sp) ∧ rw_cells psegsUS m' RERRNO [C4 errv] ∧ rauxv_ok m' ab ∧ - ((2^31)) <= rcv < (2^31) ∧ match os with | Some s' => rcv = Z_OK ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ Permutation.Permutation (map fst nb) (inf_blks s') ∧ (∃ (b : N) (ow : option N) (A : arr), s' = iset_window (iset_window_blk (iset_self_blk s b) ow) A ∧ arr_len A = match ow with | Some _ => 2 ^ wbits | None => arr_len (is_window s) end ∧ ∀ i : Z, 0 <= i < whave → arr_get A i = arr_get (is_window s) i) ∧ ∃ (blkS : block) (NS W' : Z), bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk s') = Some blkS ∧ NS = blk_addr blkS + HOOK_HDR ∧ In blkS NL ∧ NS + 7176 <= blk_addr blkS + blk_size blkS ∧ match is_window_blk s' with | Some bw => ∃ blkW : block, bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW ∧ W' = blk_addr blkW + HOOK_HDR ∧ In blkW NL ∧ W' + 2 ^ wbits <= blk_addr blkW + blk_size blkW | None => W' = 0 end ∧ (W' = 0 ↔ win = 0) ∧ (dst + 112 <= NS ∨ NS + 7176 <= dst) ∧ (W' ≠ 0 → (dst + 112 <= W' ∨ W' + 2 ^ wbits <= dst) ∧ (NS + 7176 <= W' ∨ W' + 2 ^ wbits <= NS)) ∧ rw_cells psegsUS m' NS (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4 (NS + (nx - S)) b5) ∧ rw_cells psegsUS m' dst (zs_cells z0 NS (AddrUS.f_fa_zalloc_hook) (AddrUS.f_fa_zfree_hook) opq z1) ∧ (W' ≠ 0 → ∃ wb' : list byte, rw_cells psegsUS m' W' [CB (Z.to_nat (2 ^ wbits)) wb'] ∧ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb) | None => rcv ≠ Z_OK ∧ nb = [] ∧ NL = [] ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ ∃ dj' : list byte, rw_cells psegsUS m' dst [CB 112 dj'] end) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some a5) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some (Z_to_bv 64 7176)) TEmpty) (Some (Z_to_bv 64 1)) (TNode TEmpty (Some s11) TEmpty))) (Some (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c)))) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (AddrUS.f_fa_zalloc_hook))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some (Z_to_bv 64 src)) TEmpty) (Some (Z_to_bv 64 7176)) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -48))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 dst)) TEmpty) (Some (Z_to_bv 64 opq)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 32)) (TNode TEmpty (Some t5) TEmpty))))) FR (Z_to_bv 64 (AddrUS.f_fa_zalloc_hook)) fc None m1 (seg_rom psegsUS)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS BRK SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 WINP DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH HIWB HWIN LDh ZSB ISB DSB DISJ ZSh ISh DSTh MU WM ST junk FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX CHK B0 B1 USP HPR1 GB1.
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
    pose proof (@ATOP_lo rc) as AL.
          assert (WZ : win = 0) by (apply HWIN; reflexivity). subst win.
          cbn [ZIface.sret rev app zg_log zg_tick replayD].
          apply evt_done. apply implMD_bind_cps. apply implMD_bind_cps.
          eapply implMD_liftP.
          { eapply ZAG with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := 1) (size := 7176);
              [exact HPR1| dlia| dlia| unfold HOOK_HDR; dlia| exact GB1| exact BRK]. }
          cbv beta. intros r pst3 ms3 HR. destruct r as [q1|]; [| apply evt_done; apply implMD_unr].
          eapply evt_cut; [exact HR|]. cbv beta.
          intros ms4 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m3 & A1
                      & E4 & BRK3 & FRM3 & HP3 & SO3 & HDR1 & (body1 & BODY1) & AEF3 & MI3 & ST3 & ERR3 & AUX3 & RP3).
          subst ms4. rewrite USP in RP3, ST3.
          replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c)))) with (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c)))
            by (symmetry; apply ret_pc_even; [dlia| reflexivity]).
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ (q1, A1, req_fa 1 7176) HP3 (or_introl eq_refl)) as RG1.
          unfold rblock_range, req_fa in RG1. cbn [blk_addr blk_size fst snd] in RG1. destruct RG1 as (RA1 & RA2 & RA3 & RA4 & RA5).
          assert (RAh : hide (A1 + (32 + 1 * 7176) <= AddrUS.img_lo \/ AddrUS.img_hi <= A1)) by exact RA5. clear RA5.
          unfold HOOK_HDR in *.
           
          assert (ZS3 : rw_cells psegsUS m3 src (zs_cells z0 S AddrUS.f_fa_zalloc_hook AddrUS.f_fa_zfree_hook opq z1))
            by (eapply rpres_rw_cells_n; [apply zs_cells_size| exact RP3| exact ZS| eapply rclient_range_mono; [| exact SRCR]; dlia| exact SRCX]).
          assert (IS3 : rw_cells psegsUS m3 S (is_cells src mode b1 wbits b2 whave b2' 0 b3 lc dc b4 nx b5))
            by (eapply rpres_rw_cells_n; [apply is_cells_size| exact RP3| exact IS| eapply rclient_range_mono; [| exact SR]; dlia| exact SX]).
          assert (DST3 : rw_cells psegsUS m3 dst [CB 112 dj])
            by (eapply rpres_rw_cells_n; [reflexivity| exact RP3| exact DST| eapply rclient_range_mono; [| exact DSTR]; dlia
                                          | intros a Ha HX; apply (DSTX a Ha); left; exact HX]).
          match type of FR0 with rw_cells _ _ ?A ?cs =>
            assert (FR1 : rw_cells psegsUS m3 A cs)
              by (eapply rpres_rw_cells; [exact RP3| exact FR0| left; dlia| simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; dlia])
          end.
          clear FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX ZSh ISh DSTh.
           
          pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 SRCR ltac:(dlia) ltac:(dlia)) as FA1.
          pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 SR ltac:(dlia) ltac:(dlia)) as FA2.
          pose proof (fresh_apart _ _ _ _ _ _ _ _ _ HP3 DSTR ltac:(dlia) ltac:(dlia)) as FA3.
          unfold req_fa in FA1, FA2, FA3.
          assert (FAh : hide ((A1 + (32 + 1 * 7176) <= src \/ src + 112 <= A1) /\ (A1 + (32 + 1 * 7176) <= S \/ S + 7176 <= A1)
                              /\ (A1 + (32 + 1 * 7176) <= dst \/ dst + 112 <= A1))) by (unfold hide; exact (conj FA1 (conj FA2 FA3))).
          clear FA1 FA2 FA3.
          assert (RPm0 : forall mz, munch [(A1 + 32, A1 + 32 + 7176)] m3 mz -> wmono psegsUS m3 mz ->
                                    rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m3 mz).
          { intros mz MUz WMz. eapply rpres_of_munch'; [exact MUz| exact WMz|].
            intros a Ha HC HX. cbn [outside]. split; [| exact I].
            pose proof (fresh_apart_addr _ _ _ _ _ _ _ _ HP3 HC ltac:(dlia)) as FAa.
            unfold req_fa in FAa. dlia. }
           
          zstep. bf BG1. zstep. zstep. zstep. zstep.
          eapply memset_Z0 with (D := A1 + 32) (n := 7176) (junk := body1); [dlia| dlia| dlia| exact BODY1| exact MI3|].
          intros t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MIz NSZ.
          replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0xa0)))) with (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0xa0)))
            by (symmetry; apply ret_pc_even; [dlia| reflexivity]).
          pose proof (RPm0 _ MUz WMz) as RPm. clear RPm0.
           
          match type of ZS3 with rw_cells _ _ _ ?cs =>
            assert (ZS3z : rw_cells psegsUS m3z src cs)
              by (unfold hide in FAh; destruct FAh as (F1 & _);
                  eapply rw_cells_transport_n; [apply zs_cells_size| exact ZS3| exact MUz| exact WMz| cbn; dlia])
          end.
          match type of IS3 with rw_cells _ _ _ ?cs =>
            assert (IS3z : rw_cells psegsUS m3z S cs)
              by (unfold hide in FAh; destruct FAh as (_ & F2 & _);
                  eapply rw_cells_transport_n; [apply is_cells_size| exact IS3| exact MUz| exact WMz| cbn; dlia])
          end.
          assert (DST3z : rw_cells psegsUS m3z dst [CB 112 dj])
            by (unfold hide in FAh; destruct FAh as (_ & _ & F3);
                eapply rw_cells_transport_n; [reflexivity| exact DST3| exact MUz| exact WMz| cbn; dlia]).
          match type of FR1 with rw_cells _ _ ?A ?cs =>
            assert (FR1z : rw_cells psegsUS m3z A cs)
              by (eapply rw_cells_transport; [exact FR1| exact MUz| exact WMz| cbn [disjoint_from]; simpl_sizes; dlia])
          end.
          match type of ST3 with stk _ _ ?l ?h =>
            assert (ST3z : stk psegsUS m3z l h)
              by (eapply stk_transport_disjoint; [exact ST3| exact MUz| exact WMz| cbn [disjoint_from]; dlia])
          end.
          destruct (blk_munch_keeps _ _ _ _ _ _ _ (q1, A1, req_fa 1 7176) _ _ HP3 AEF3 ERR3 AUX3 MUz WMz
                      (or_introl eq_refl) ltac:(unfold req_fa; cbn; dlia) ltac:(unfold req_fa; cbn; dlia) ltac:(dlia))
            as (HP3z & AEF3z & ERR3z & AUX3z).
          clear ZS3 IS3 DST3 FR1 ST3 MI3 HP3 AEF3 ERR3 AUX3 BODY1.
          rename ZS3z into ZS3, IS3z into IS3, DST3z into DST3, FR1z into FR1, ST3z into ST3, MIz into MI3,
                 HP3z into HP3, AEF3z into AEF3, ERR3z into ERR3, AUX3z into AUX3.
          clear body1. remember (repeat (Z_to_bv 8 0) (Z.to_nat 7176)) as body1 eqn:EB1 in NSZ. clear EB1. rename NSZ into BODY1.
             exact (copy_walkU23_p2b d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS BRK SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WINP WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH HIWB HWIN LDh ZSB ISB DSB DISJ MU WM ST junk CHK B0 B1 USP HPR1 GB1 q1 pst3 ms3 HR t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 A1 BRK3 FRM3 SO3 HDR1 RP3 RA1 RA2 RA3 RA4 RAh FAh t0z t1z t2z a1z a2z a3z a4z a5z a6z a7z t3z t4z t5z t6z m3z MUz WMz MI3 body1 BODY1 RPm ZS3 IS3 DST3 FR1 ST3 HP3 AEF3 ERR3 AUX3).
  Qed.

  

  Lemma copy_walkU23_mode :
      forall (d : DS),
      forall (st : PState),
      forall (LB LBL : list block),
      forall (m : mem),
      forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo ab : Z),
      forall (errv : word),
      forall (s : inflate_state),
      forall (src dst S win : Z),
      forall (z0 z1 dj b1 b2 b2' b3 b4 b5 wb : list byte),
      forall (opq mode wbits whave lc dc nx : Z),
      forall (HP : RHEAP st (LB ++ LBL) m),
      forall (LBL0 : lbl_rel (d_blocks d) LBL),
      forall (m1 : mem),
      forall (AR : rw_cells psegsUS m1 (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)]),
      forall (NC : rw_cells psegsUS m1 ((addr! PAEF_BLOCK) + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))]),
      forall (EL : rw_cells psegsUS m1 ((addr! PAEF_BLOCK) + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))]),
      forall (rest : list byte),
      forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
      forall (EXT : rw_cells psegsUS m1 (addr! PAEF_EXT) [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]),
      forall (ERR : rw_cells psegsUS m1 (addr! RERRNO) [C4 errv]),
      forall (AUX : rauxv_ok m ab),
      forall (MI : mem_inv psegsUS m1),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (FRM : frm0 fc),
      forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
      forall (AN0 : 0 <= d_alloc_n d),
      forall (AN1 : d_alloc_n d + 2 < 2 ^ 31),
      forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
      forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
      forall (BRK : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried),
      forall (SRC0 : 0 < src),
      forall (SRCH : src + 112 <= 2 ^ 47),
      forall (SRC8 : src mod 8 = 0),
      forall (SRCR : rclient_range (LB ++ LBL) (bv_unsigned sp) src 112),
      forall (SRCX : no_hookX src 112),
      forall (S0 : 0 < S),
      forall (SH47 : S + 7176 <= 2 ^ 47),
      forall (S8 : S mod 8 = 0),
      forall (SR : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176),
      forall (SX : no_hookX S 7176),
      forall (MD : 0 <= mode < 2 ^ 31),
      forall (WBR : 0 <= wbits < 2 ^ 32),
      forall (NX : codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH),
      forall (LCR : 0 <= lc < 2 ^ 64),
      forall (DCR : 0 <= dc < 2 ^ 64),
      forall (WIN0 : 0 <= win),
      forall (WINP : win ≠ 0 → 0 <= wbits <= 23 ∧ win + 2 ^ wbits <= 2 ^ 47 ∧ rw_cells psegsUS m win [CB (Z.to_nat (2 ^ wbits)) wb] ∧ rclient_range (LB ++ LBL) (bv_unsigned sp) win (2 ^ wbits) ∧ no_hookX win (2 ^ wbits) ∧ 0 <= whave <= 2 ^ wbits),
      forall (DST0 : 0 < dst),
      forall (DSTH : dst + 112 <= 2 ^ 47),
      forall (DST8 : dst mod 8 = 0),
      forall (DSTR : rclient_range (LB ++ LBL) (bv_unsigned sp) dst 112),
      forall (DSTX : no_libX dst 112),
      forall (DSTA : dst + 112 <= ab),
      forall (DJ3 : win ≠ 0 → dst + 112 <= win ∨ win + 2 ^ wbits <= dst),
      forall (HMD : is_mode s = mode),
      forall (HWB : is_wbits s = wbits),
      forall (HWH : is_whave s = whave),
      forall (HWIN : win = 0 ↔ is_window_blk s = None),
      forall (LDh : hide (in_codes S lc ↔ in_codes S dc)),
      forall (ZSB : 0 <= src ∧ src + 112 <= 2 ^ 64),
      forall (ISB : 0 <= S ∧ S + 7176 <= 2 ^ 64),
      forall (DSB : 0 <= dst ∧ dst + 112 <= 2 ^ 64),
      forall (DISJ : hide ((bv_unsigned sp <= src ∨ src + 112 <= ATOP) ∧ (bv_unsigned sp <= S ∨ S + 7176 <= ATOP) ∧ (bv_unsigned sp <= dst ∨ dst + 112 <= ATOP) ∧ (dst + 112 <= src ∨ src + 112 <= dst) ∧ (dst + 112 <= S ∨ S + 7176 <= dst))),
      forall (ZSh : hide (rw_cells psegsUS m src (zs_cells z0 S (addr! AddrUS.f_fa_zalloc_hook) (addr! AddrUS.f_fa_zfree_hook) opq z1))),
      forall (ISh : hide (rw_cells psegsUS m S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))),
      forall (DSTh : hide (rw_cells psegsUS m dst [CB 112 dj])),
      forall (MU : munch [(bv_unsigned sp + -48, bv_unsigned sp)] m m1),
      forall (WM : wmono psegsUS m m1),
      forall (ST : stk psegsUS m1 lo (bv_unsigned sp + -48)),
      forall (junk : list byte),
      forall (FR0 : rw_cells psegsUS m1 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
      forall (ZS : rw_cells psegsUS m1 src (zs_cells z0 S (addr! AddrUS.f_fa_zalloc_hook) (addr! AddrUS.f_fa_zfree_hook) opq z1)),
      forall (IS : rw_cells psegsUS m1 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5)),
      forall (DST : rw_cells psegsUS m1 dst [CB 112 dj]),
      forall (Z0 : rw_cells psegsUS m1 src [CB 56 z0]),
      forall (ZST : rw_cells psegsUS m1 (src + 56) [C8 (Z_to_bv 64 S)]),
      forall (ZZA : rw_cells psegsUS m1 (src + 64) [C8 (Z_to_bv 64 (addr! AddrUS.f_fa_zalloc_hook))]),
      forall (ZZF : rw_cells psegsUS m1 (src + 72) [C8 (Z_to_bv 64 (addr! AddrUS.f_fa_zfree_hook))]),
      forall (ZOP : rw_cells psegsUS m1 (src + 80) [C8 (Z_to_bv 64 opq)]),
      forall (Z1 : rw_cells psegsUS m1 (src + 88) [CB 24 z1]),
      forall (ISTRM : rw_cells psegsUS m1 S [C8 (Z_to_bv 64 src)]),
      forall (IMODE : rw_cells psegsUS m1 (S + 8) [C4 (Z_to_bv 64 mode)]),
      forall (IB1 : rw_cells psegsUS m1 (S + 12) [CB 56 b1]),
      forall (IWB : rw_cells psegsUS m1 (S + 68) [C4 (Z_to_bv 64 wbits)]),
      forall (IB2 : rw_cells psegsUS m1 (S + 72) [CB 4 b2]),
      forall (IWH : rw_cells psegsUS m1 (S + 76) [C4 (Z_to_bv 64 whave)]),
      forall (IB2' : rw_cells psegsUS m1 (S + 80) [CB 8 b2']),
      forall (IWIN : rw_cells psegsUS m1 (S + 88) [C8 (Z_to_bv 64 win)]),
      forall (IB3 : rw_cells psegsUS m1 (S + 96) [CB 24 b3]),
      forall (ILC : rw_cells psegsUS m1 (S + 120) [C8 (Z_to_bv 64 lc)]),
      forall (IDC : rw_cells psegsUS m1 (S + 128) [C8 (Z_to_bv 64 dc)]),
      forall (IB4 : rw_cells psegsUS m1 (S + 136) [CB 24 b4]),
      forall (INX : rw_cells psegsUS m1 (S + 160) [C8 (Z_to_bv 64 nx)]),
      forall (CHK : Inflate.inflateStateCheck s = false),
      implM psegsUS (match sbind (zalloc (hooksD req_fa G0) 1 SIZEOF_inflate_state) (λ r : option (Prog.blk * (Z → Z)), match r with | Some (b, _) => match is_window_blk s with | Some _ => sbind (zalloc (hooksD req_fa G0) (shl32 1 (is_wbits s)) 1) (λ r2 : option (Prog.blk * (Z → Z)), match r2 with | Some (wb0, g) => ZIface.sret (Some (iset_window (iset_window_blk (iset_self_blk s b) (Some wb0)) (arr_blit (iarr_u8_of g 0 (shl32 1 (is_wbits s))) 0 (is_window s) 0 (is_whave s))), Z_OK) | None => sbind (zfree (hooksD req_fa G0) b) (λ _ : (), ZIface.sret (None, Z_MEM_ERROR)) end) | None => ZIface.sret (Some (iset_self_blk s b), Z_OK) end | None => ZIface.sret (None, Z_MEM_ERROR) end) {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} with | Prog.MRet (a, g) => replayD raw_malloc raw_free (rev (zg_log g));;; modify (λ d0 : DS, sd_alloc_n d0 (zg_tick g));;; ret a | _ => unrD end d) st (λ (r : option inflate_state * Z * DS) (st' : PState) (ms' : machine_state), let '(os, rcv, d') := r in ∃ (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), ms' = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3') (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2') (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 rcv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegsUS) ∧ Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried ∧ frm0 fc' ∧ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') ∧ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 2 ∧ (∀ b : N, In b (map fst nb) → d_alloc_n d <= Z.of_N b < d_alloc_n d') ∧ List.NoDup (map fst nb) ∧ lbl_rel nb NL ∧ RHEAP st' (LB ++ NL ++ LBL) m' ∧ ps_so st' = ps_so st ∧ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d' ∧ mem_inv psegsUS m' ∧ stk psegsUS m' lo (bv_unsigned sp) ∧ rw_cells psegsUS m' RERRNO [C4 errv] ∧ rauxv_ok m' ab ∧ - ((addr! (2^31))) <= rcv < (addr! (2^31)) ∧ match os with | Some s' => rcv = Z_OK ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ Permutation.Permutation (map fst nb) (inf_blks s') ∧ (∃ (b : N) (ow : option N) (A : arr), s' = iset_window (iset_window_blk (iset_self_blk s b) ow) A ∧ arr_len A = match ow with | Some _ => 2 ^ wbits | None => arr_len (is_window s) end ∧ ∀ i : Z, 0 <= i < whave → arr_get A i = arr_get (is_window s) i) ∧ ∃ (blkS : block) (NS W' : Z), bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk s') = Some blkS ∧ NS = blk_addr blkS + HOOK_HDR ∧ In blkS NL ∧ NS + 7176 <= blk_addr blkS + blk_size blkS ∧ match is_window_blk s' with | Some bw => ∃ blkW : block, bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW ∧ W' = blk_addr blkW + HOOK_HDR ∧ In blkW NL ∧ W' + 2 ^ wbits <= blk_addr blkW + blk_size blkW | None => W' = 0 end ∧ (W' = 0 ↔ win = 0) ∧ (dst + 112 <= NS ∨ NS + 7176 <= dst) ∧ (W' ≠ 0 → (dst + 112 <= W' ∨ W' + 2 ^ wbits <= dst) ∧ (NS + 7176 <= W' ∨ W' + 2 ^ wbits <= NS)) ∧ rw_cells psegsUS m' NS (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4 (NS + (nx - S)) b5) ∧ rw_cells psegsUS m' dst (zs_cells z0 NS (addr! AddrUS.f_fa_zalloc_hook) (addr! AddrUS.f_fa_zfree_hook) opq z1) ∧ (W' ≠ 0 → ∃ wb' : list byte, rw_cells psegsUS m' W' [CB (Z.to_nat (2 ^ wbits)) wb'] ∧ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb) | None => rcv ≠ Z_OK ∧ nb = [] ∧ NL = [] ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ ∃ dj' : list byte, rw_cells psegsUS m' dst [CB 112 dj'] end) (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some a5) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 src)) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (addr! AddrUS.f_fa_zalloc_hook))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 (mode - 16180))) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -48))) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 dst)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 32)) (TNode TEmpty (Some t5) TEmpty))))) FR (if negb ((16180 <=? mode) && (mode <=? 16211)) then Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0xfc)) else Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x6c))) fc None m1 (seg_rom psegsUS)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS BRK SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 WINP DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH HWIN LDh ZSB ISB DSB DISJ ZSh ISh DSTh MU WM ST junk FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX CHK.
    pose proof (@ATOP_lo rc) as AL.
      unfold Inflate.inflateStateCheck in CHK. rewrite HMD in CHK. unfold HEAD, SYNC in CHK.
      apply orb_false_iff in CHK. rewrite !Z.ltb_ge in CHK.
      apply implM_prefix'.
      bf B8.
      

      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp - 48) by (rewrite unsigned_lit by dlia; dlia).
      assert (HPR1 : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c)))
                       (Z_to_bv 64 (bv_unsigned sp + -48)) tp fc lo ab).
      { unfold hook_preR. rewrite USP.
        split; [eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM| constructor; [left; cbn [fst]; dlia| constructor]]|].
        split; [unfold aef_cells, PAEF_BLOCK, PAEF_EXT; split; [exact AR|]; split; [exact NC|]; split; [exact EL|];
                exists rest; split; [exact RL| exact EXT]|].
        split; [unfold RERRNO; exact ERR|].
        split; [eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM| unfold RAUXV_CELL; constructor; [cbn [fst snd]; dlia| constructor]]|].
        split; [exact MI|].
        split; [match type of ST with stk _ _ _ ?h => replace (bv_unsigned sp - 48) with h by dlia; exact ST end|].
        split; [exact ATL|]. split; [unfold HOOK_STACK_U; dlia|]. split; [dlia|]. split; [exact AB|].
        split; [dlia|]. split; [exact TP|]. split; [reflexivity|]. split; [exact FRM|].
        split; [exact SCH|]. split; [exact AN0|]. split; [dlia|]. exact CFG. }
      unfold ZIface.sbind. cbv beta. cbn [zalloc zfree hooksD zg_tick zg_sched32 zg_cfg zg_log].
      destruct (aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d)) eqn:GB1.
      +  
        cbn [Prog.mbind fst snd].
        eapply evt_cut.
        { eapply ZAD with (dd := d) (LB := LB ++ LBL) (lo := lo) (ab := ab) (errv := errv) (items := 1) (size := 7176);
            [exact HPR1| dlia| dlia| unfold HOOK_HDR; dlia| exact GB1]. }
        cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m2
                              & E1 & FRM' & HP' & AEF' & MI' & ST' & ERR' & AUX' & RP').
        subst ms1. rewrite USP in RP', ST'.
        replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c)))) with (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x8c)))
          by (symmetry; apply ret_pc_even; [dlia| reflexivity]).
        match type of FR0 with rw_cells _ _ ?A ?cs =>
          assert (FR1 : rw_cells psegsUS m2 A cs)
            by (eapply rpres_rw_cells; [exact RP'| exact FR0| left; dlia| simpl_sizes; intros a Ha HX; unfold hook_X, PAEF_BLOCK in HX; dlia])
        end.
        clear FR0.
        assert (DST2 : rw_cells psegsUS m2 dst [CB 112 dj])
          by (eapply rpres_rw_cells_n; [reflexivity| exact RP'| exact DST| eapply rclient_range_mono; [| exact DSTR]; dlia
                                        | intros a Ha HX; apply (DSTX a Ha); left; exact HX]).
        assert (DA : dst + 112 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= dst)
          by (unfold hide in DISJ; destruct DISJ as (_ & _ & DSTB & _); dlia).
        

        zstep. first [bt B9 | idtac].
        zstep. zstep. first [br_f_by BA ltac:(apply BA; apply land7_mod8; dlia); try clear BA | idtac].
        zstep. zstep. zstep. zstep.
        eapply copy_fail_tail with (SP := bv_unsigned sp) (lo := lo) (dj := dj) (rc := -4);
          [exact ST'| exact MI'| dlia| dlia| exact FR1| exact DST2| dlia| dlia| exact DA|].
        intros m' dj' MUf WMf MIf STf DSTf.
        rewrite Z_to_bv_bv_unsigned.
        assert (SUBd : sub_fp [(dst + 56, dst + 64)] [(dst, dst + 112)]) by (intros x; cbn [outside fst snd]; dlia).
        pose proof (munch_weaken _ _ _ _ SUBd MUf) as MUd.
        destruct (dst_munch_keeps _ _ _ _ _ _ _ (bv_unsigned sp) _ HP' AEF' ERR' AUX' MUd WMf DSTR ltac:(dlia) DSTX ltac:(dlia) DSTA)
          as (HPz & AEFz & ERRz & AUXz & RPz).
        cbn [rev app zg_log replayD zg_tick].
        apply implM_ret_then. apply implM_modify_ret'. apply evt_done.
        do 17 eexists. exists (@nil (N * (bptr * Z))), (@nil block).
        split; [reflexivity|]. split; [exact BRK|]. split; [exact FRM'|].
        split; [apply sd_alloc_n_selfx|].
        split; [rewrite d_alloc_n_sd; cbn [zg_tick]; rewrite m32_small by dlia; dlia|].
        split; [intros b []|]. split; [constructor|].
        split; [exact I|].
        split; [cbn [app]; exact HPz|].
        split; [reflexivity|].
        split; [unfold dd_tick in AEFz; exact AEFz|].
        split; [exact MIf|]. split; [exact STf|]. split; [exact ERRz|]. split; [exact AUXz|].
        split; [unfold Z_MEM_ERROR; dlia|].
        split; [unfold Z_MEM_ERROR, Z_OK; dlia|]. split; [reflexivity|]. split; [reflexivity|].
        split; [| exists dj'; exact DSTf].
        eapply rpres_trans.
        { eapply (USpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo);
            [exact HP| exact MU| exact WM| constructor; [right; cbn [fst snd]; split; dlia| constructor]| exact ATL| dlia]. }
        eapply rpres_trans; [| exact RPz].
        eapply rpres_weaken; [exact RP'| dlia| auto| intros a Ha; right; exact Ha].
      +  
        cbn [Prog.mbind fst snd].
        destruct (is_window_blk s) as [wbk|] eqn:HIWB.
        *  
          assert (WNZ : win <> 0) by (intros E; apply HWIN in E; congruence).
          destruct (WINP WNZ) as (WB15 & WINH & WCELL & WRANGE & WNX & WHV). clear WINP.
          rewrite HWB, (shl32_pow23 wbits) by dlia.
          unfold ZIface.sbind. cbv beta. cbn [zalloc zfree hooksD zg_tick zg_sched32 zg_cfg zg_log Prog.mbind fst snd].
          assert (PW1 : 0 < 2^wbits) by (apply Z.pow_pos_nonneg; dlia).
          assert (PW2 : 2^wbits <= 2^23) by (apply Z.pow_le_mono_r; dlia).
           
          assert (WC1 : hide (rw_cells psegsUS m1 win [CB (Z.to_nat (2^wbits)) wb]))
            by (pose proof (rclient_below_or_above _ _ _ _ _ _ HP WRANGE) as WB;
                eapply rw_cells_transport_n; [apply cb_size; dlia| exact WCELL| exact MU| exact WM| cbn [disjoint_from]; dlia]).
          clear WCELL.
          destruct (aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (m32 (d_alloc_n d + 1))) eqn:GB2.
          --  
              
             exact (copy_walkU23_p3 d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS BRK SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh ZSB ISB DSB DISJ ZSh ISh DSTh MU WM ST junk FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 WC1 GB2).
          --  
              
             exact (copy_walkU23_p4 d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS BRK SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH wbk HIWB HWIN LDh ZSB ISB DSB DISJ ZSh ISh DSTh MU WM ST junk FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX CHK B0 B1 USP HPR1 GB1 WNZ WB15 WINH WRANGE WNX WHV PW1 PW2 WC1 GB2).
        *  
            
           exact (copy_walkU23_p2 d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS BRK SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 WINP DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH HIWB HWIN LDh ZSB ISB DSB DISJ ZSh ISh DSTh MU WM ST junk FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX CHK B0 B1 USP HPR1 GB1).
  Qed.

  

  Lemma copy_walkU23_p0 :
      forall (d : DS),
      forall (st : PState),
      forall (LB LBL : list block),
      forall (m : mem),
      forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo ab : Z),
      forall (errv : word),
      forall (s : inflate_state),
      forall (src dst S win : Z),
      forall (z0 z1 dj b1 b2 b2' b3 b4 b5 wb : list byte),
      forall (opq mode wbits whave lc dc nx : Z),
      forall (HP : RHEAP st (LB ++ LBL) m),
      forall (LBL0 : lbl_rel (d_blocks d) LBL),
      forall (m1 : mem),
      forall (AR : rw_cells psegsUS m1 (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)]),
      forall (NC : rw_cells psegsUS m1 ((addr! PAEF_BLOCK) + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))]),
      forall (EL : rw_cells psegsUS m1 ((addr! PAEF_BLOCK) + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))]),
      forall (rest : list byte),
      forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
      forall (EXT : rw_cells psegsUS m1 (addr! PAEF_EXT) [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]),
      forall (ERR : rw_cells psegsUS m1 (addr! RERRNO) [C4 errv]),
      forall (AUX : rauxv_ok m ab),
      forall (MI : mem_inv psegsUS m1),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (FRM : frm0 fc),
      forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
      forall (AN0 : 0 <= d_alloc_n d),
      forall (AN1 : d_alloc_n d + 2 < 2 ^ 31),
      forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
      forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
      forall (BRK : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried),
      forall (SRC0 : 0 < src),
      forall (SRCH : src + 112 <= 2 ^ 47),
      forall (SRC8 : src mod 8 = 0),
      forall (SRCR : rclient_range (LB ++ LBL) (bv_unsigned sp) src 112),
      forall (SRCX : no_hookX src 112),
      forall (S0 : 0 < S),
      forall (SH47 : S + 7176 <= 2 ^ 47),
      forall (S8 : S mod 8 = 0),
      forall (SR : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176),
      forall (SX : no_hookX S 7176),
      forall (MD : 0 <= mode < 2 ^ 31),
      forall (WBR : 0 <= wbits < 2 ^ 32),
      forall (NX : codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH),
      forall (LCR : 0 <= lc < 2 ^ 64),
      forall (DCR : 0 <= dc < 2 ^ 64),
      forall (WIN0 : 0 <= win),
      forall (WINP : win ≠ 0 → 0 <= wbits <= 23 ∧ win + 2 ^ wbits <= 2 ^ 47 ∧ rw_cells psegsUS m win [CB (Z.to_nat (2 ^ wbits)) wb] ∧ rclient_range (LB ++ LBL) (bv_unsigned sp) win (2 ^ wbits) ∧ no_hookX win (2 ^ wbits) ∧ 0 <= whave <= 2 ^ wbits),
      forall (DST0 : 0 < dst),
      forall (DSTH : dst + 112 <= 2 ^ 47),
      forall (DST8 : dst mod 8 = 0),
      forall (DSTR : rclient_range (LB ++ LBL) (bv_unsigned sp) dst 112),
      forall (DSTX : no_libX dst 112),
      forall (DSTA : dst + 112 <= ab),
      forall (DJ3 : win ≠ 0 → dst + 112 <= win ∨ win + 2 ^ wbits <= dst),
      forall (HMD : is_mode s = mode),
      forall (HWB : is_wbits s = wbits),
      forall (HWH : is_whave s = whave),
      forall (HWIN : win = 0 ↔ is_window_blk s = None),
      forall (LDh : hide (in_codes S lc ↔ in_codes S dc)),
      forall (ZSB : 0 <= src ∧ src + 112 <= 2 ^ 64),
      forall (ISB : 0 <= S ∧ S + 7176 <= 2 ^ 64),
      forall (DSB : 0 <= dst ∧ dst + 112 <= 2 ^ 64),
      forall (DISJ : hide ((bv_unsigned sp <= src ∨ src + 112 <= ATOP) ∧ (bv_unsigned sp <= S ∨ S + 7176 <= ATOP) ∧ (bv_unsigned sp <= dst ∨ dst + 112 <= ATOP) ∧ (dst + 112 <= src ∨ src + 112 <= dst) ∧ (dst + 112 <= S ∨ S + 7176 <= dst))),
      forall (ZSh : hide (rw_cells psegsUS m src (zs_cells z0 S (addr! AddrUS.f_fa_zalloc_hook) (addr! AddrUS.f_fa_zfree_hook) opq z1))),
      forall (ISh : hide (rw_cells psegsUS m S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))),
      forall (DSTh : hide (rw_cells psegsUS m dst [CB 112 dj])),
      forall (MU : munch [(bv_unsigned sp + -48, bv_unsigned sp)] m m1),
      forall (WM : wmono psegsUS m m1),
      forall (ST : stk psegsUS m1 lo (bv_unsigned sp + -48)),
      forall (junk : list byte),
      forall (FR0 : rw_cells psegsUS m1 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
      forall (ZS : rw_cells psegsUS m1 src (zs_cells z0 S (addr! AddrUS.f_fa_zalloc_hook) (addr! AddrUS.f_fa_zfree_hook) opq z1)),
      forall (IS : rw_cells psegsUS m1 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5)),
      forall (DST : rw_cells psegsUS m1 dst [CB 112 dj]),
      forall (Z0 : rw_cells psegsUS m1 src [CB 56 z0]),
      forall (ZST : rw_cells psegsUS m1 (src + 56) [C8 (Z_to_bv 64 S)]),
      forall (ZZA : rw_cells psegsUS m1 (src + 64) [C8 (Z_to_bv 64 (addr! AddrUS.f_fa_zalloc_hook))]),
      forall (ZZF : rw_cells psegsUS m1 (src + 72) [C8 (Z_to_bv 64 (addr! AddrUS.f_fa_zfree_hook))]),
      forall (ZOP : rw_cells psegsUS m1 (src + 80) [C8 (Z_to_bv 64 opq)]),
      forall (Z1 : rw_cells psegsUS m1 (src + 88) [CB 24 z1]),
      forall (ISTRM : rw_cells psegsUS m1 S [C8 (Z_to_bv 64 src)]),
      forall (IMODE : rw_cells psegsUS m1 (S + 8) [C4 (Z_to_bv 64 mode)]),
      forall (IB1 : rw_cells psegsUS m1 (S + 12) [CB 56 b1]),
      forall (IWB : rw_cells psegsUS m1 (S + 68) [C4 (Z_to_bv 64 wbits)]),
      forall (IB2 : rw_cells psegsUS m1 (S + 72) [CB 4 b2]),
      forall (IWH : rw_cells psegsUS m1 (S + 76) [C4 (Z_to_bv 64 whave)]),
      forall (IB2' : rw_cells psegsUS m1 (S + 80) [CB 8 b2']),
      forall (IWIN : rw_cells psegsUS m1 (S + 88) [C8 (Z_to_bv 64 win)]),
      forall (IB3 : rw_cells psegsUS m1 (S + 96) [CB 24 b3]),
      forall (ILC : rw_cells psegsUS m1 (S + 120) [C8 (Z_to_bv 64 lc)]),
      forall (IDC : rw_cells psegsUS m1 (S + 128) [C8 (Z_to_bv 64 dc)]),
      forall (IB4 : rw_cells psegsUS m1 (S + 136) [CB 24 b4]),
      forall (INX : rw_cells psegsUS m1 (S + 160) [C8 (Z_to_bv 64 nx)]),
      forall (CHK : Inflate.inflateStateCheck s = true),
      implM psegsUS (match ZIface.sret (None, Z_STREAM_ERROR) {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} with | Prog.MRet (a, g) => replayD raw_malloc raw_free (rev (zg_log g));;; modify (λ d0 : DS, sd_alloc_n d0 (zg_tick g));;; ret a | _ => unrD end d) st (λ (r : option inflate_state * Z * DS) (st' : PState) (ms' : machine_state), let '(os, rcv, d') := r in ∃ (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), ms' = MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6') TEmpty) (Some a5') TEmpty) (Some t2') (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some a1) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7') TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0') (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3') (TNode TEmpty (Some t4') TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6') TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2') (TNode TEmpty (Some t3') TEmpty))) (Some sp) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 rcv)) (TNode TEmpty (Some s10) TEmpty)) (Some t1') (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4') (TNode TEmpty (Some t5') TEmpty))))) FR' (ret_pc ra) fc' None m' (seg_rom psegsUS) ∧ Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried ∧ frm0 fc' ∧ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') ∧ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 2 ∧ (∀ b : N, In b (map fst nb) → d_alloc_n d <= Z.of_N b < d_alloc_n d') ∧ List.NoDup (map fst nb) ∧ lbl_rel nb NL ∧ RHEAP st' (LB ++ NL ++ LBL) m' ∧ ps_so st' = ps_so st ∧ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d' ∧ mem_inv psegsUS m' ∧ stk psegsUS m' lo (bv_unsigned sp) ∧ rw_cells psegsUS m' RERRNO [C4 errv] ∧ rauxv_ok m' ab ∧ - ((addr! (2^31))) <= rcv < (addr! (2^31)) ∧ match os with | Some s' => rcv = Z_OK ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ Permutation.Permutation (map fst nb) (inf_blks s') ∧ (∃ (b : N) (ow : option N) (A : arr), s' = iset_window (iset_window_blk (iset_self_blk s b) ow) A ∧ arr_len A = match ow with | Some _ => 2 ^ wbits | None => arr_len (is_window s) end ∧ ∀ i : Z, 0 <= i < whave → arr_get A i = arr_get (is_window s) i) ∧ ∃ (blkS : block) (NS W' : Z), bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk s') = Some blkS ∧ NS = blk_addr blkS + HOOK_HDR ∧ In blkS NL ∧ NS + 7176 <= blk_addr blkS + blk_size blkS ∧ match is_window_blk s' with | Some bw => ∃ blkW : block, bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW ∧ W' = blk_addr blkW + HOOK_HDR ∧ In blkW NL ∧ W' + 2 ^ wbits <= blk_addr blkW + blk_size blkW | None => W' = 0 end ∧ (W' = 0 ↔ win = 0) ∧ (dst + 112 <= NS ∨ NS + 7176 <= dst) ∧ (W' ≠ 0 → (dst + 112 <= W' ∨ W' + 2 ^ wbits <= dst) ∧ (NS + 7176 <= W' ∨ W' + 2 ^ wbits <= NS)) ∧ rw_cells psegsUS m' NS (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4 (NS + (nx - S)) b5) ∧ rw_cells psegsUS m' dst (zs_cells z0 NS (addr! AddrUS.f_fa_zalloc_hook) (addr! AddrUS.f_fa_zfree_hook) opq z1) ∧ (W' ≠ 0 → ∃ wb' : list byte, rw_cells psegsUS m' W' [CB (Z.to_nat (2 ^ wbits)) wb'] ∧ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb) | None => rcv ≠ Z_OK ∧ nb = [] ∧ NL = [] ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ ∃ dj' : list byte, rw_cells psegsUS m' dst [CB 112 dj'] end) (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some a5) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 src)) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some (Z_to_bv 64 (addr! AddrUS.f_fa_zalloc_hook))) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some (Z_to_bv 64 (mode - 16180))) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -48))) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 dst)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some (Z_to_bv 64 32)) (TNode TEmpty (Some t5) TEmpty))))) FR (if negb ((16180 <=? mode) && (mode <=? 16211)) then Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0xfc)) else Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x6c))) fc None m1 (seg_rom psegsUS)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS BRK SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 WINP DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH HWIN LDh ZSB ISB DSB DISJ ZSh ISh DSTh MU WM ST junk FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX CHK.
    pose proof (@ATOP_lo rc) as AL.
      cbn [ZIface.sret]. apply implM_prefix'.
      unfold Inflate.inflateStateCheck in CHK. rewrite HMD in CHK. unfold HEAD, SYNC in CHK.
      apply orb_true_iff in CHK. rewrite !Z.ltb_lt in CHK.
      bt B8.
      

      zstep. zstep. first [br_f_by BA ltac:(apply BA; apply land7_mod8; dlia); try clear BA | idtac].
      zstep. zstep.
      assert (DA : dst + 112 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= dst)
        by (unfold hide in DISJ; destruct DISJ as (_ & _ & DSTB & _); dlia).
      match goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        assert (HPm : RHEAP st (LB ++ LBL) mm)
          by (eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM| constructor; [left; cbn [fst]; dlia| constructor]]);
        assert (AUXm : rauxv_ok mm ab)
          by (eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM| unfold RAUXV_CELL; constructor; [cbn [fst snd]; dlia| constructor]]);
        assert (AEFm : aef_cells psegsUS PAEF_BLOCK PAEF_EXT mm d)
          by (unfold aef_cells, PAEF_BLOCK, PAEF_EXT; split; [exact AR|]; split; [exact NC|]; split; [exact EL|];
              exists rest; split; [exact RL| exact EXT]);
        assert (ERRm : rw_cells psegsUS mm RERRNO [C4 errv]) by (unfold RERRNO; exact ERR)
      end.
      eapply copy_fail_tail with (SP := bv_unsigned sp) (lo := lo) (dj := dj) (rc := -2);
        [exact ST| exact MI| dlia| dlia| exact FR0| exact DST| dlia| dlia| exact DA|].
      intros m' dj' MU' WM' MI' ST' DST'.
      rewrite Z_to_bv_bv_unsigned.
      assert (SUBd : sub_fp [(dst + 56, dst + 64)] [(dst, dst + 112)]) by (intros x; cbn [outside fst snd]; dlia).
      pose proof (munch_weaken _ _ _ _ SUBd MU') as MUd.
      destruct (dst_munch_keeps _ _ _ _ _ _ _ (bv_unsigned sp) _ HPm AEFm ERRm AUXm MUd WM' DSTR ltac:(dlia) DSTX ltac:(dlia) DSTA)
        as (HPz & AEFz & ERRz & AUXz & RPz).
      cbn [rev zg_log replayD zg_tick].
      apply implM_ret_then. apply implM_modify_ret'. apply evt_done.
      do 17 eexists. exists (@nil (N * (bptr * Z))), (@nil block).
      split; [reflexivity|]. split; [exact BRK|]. split; [exact FRM|].
      split; [apply sd_alloc_n_self0|].
      split; [cbn [sd_alloc_n d_alloc_n]; dlia|].
      split; [intros b []|]. split; [constructor|].
      split; [exact I|].
      split; [cbn [app]; exact HPz|].
      split; [reflexivity|].
      split; [exact AEFz|].
      split; [exact MI'|]. split; [exact ST'|]. split; [exact ERRz|]. split; [exact AUXz|].
      split; [unfold Z_STREAM_ERROR; dlia|].
      split; [unfold Z_STREAM_ERROR, Z_OK; dlia|]. split; [reflexivity|]. split; [reflexivity|].
      split; [| exists dj'; exact DST'].
      eapply rpres_trans; [| exact RPz].
      eapply (USpPres.rpres_of_munch st (LB ++ LBL) (bv_unsigned sp) lo);
        [exact HP| exact MU| exact WM| constructor; [right; cbn [fst snd]; split; dlia| constructor]| exact ATL| dlia].
  Qed.

   
  Lemma copy_walkU23_e_tail :
      forall (d : DS),
      forall (st : PState),
      forall (LB LBL : list block),
      forall (m : mem),
      forall (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo ab : Z),
      forall (errv : word),
      forall (s : inflate_state),
      forall (src dst S win : Z),
      forall (z0 z1 dj b1 b2 b2' b3 b4 b5 wb : list byte),
      forall (opq mode wbits whave lc dc nx : Z),
      forall (HP : RHEAP st (LB ++ LBL) m),
      forall (LBL0 : LibBlkMap.lbl_rel (d_blocks d) LBL),
      forall (m1 : mem),
      forall (AR : rw_cells psegsUS m1 (addr! PAEF_BLOCK) [C1 (Z_to_bv 8 1)]),
      forall (NC : rw_cells psegsUS m1 ((addr! PAEF_BLOCK) + 4) [C4 (Z_to_bv 64 (d_sched32 d)); C4 (Z_to_bv 64 (d_alloc_n d))]),
      forall (EL : rw_cells psegsUS m1 ((addr! PAEF_BLOCK) + 16) [C8 (Z_to_bv 64 (zlength (sched_ext (d_cfg d))))]),
      forall (rest : list byte),
      forall (RL : length rest = (4096 - length (sched_ext (d_cfg d)))%nat),
      forall (EXT : rw_cells psegsUS m1 (addr! PAEF_EXT) [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)]),
      forall (ERR : rw_cells psegsUS m1 (addr! RERRNO) [C4 errv]),
      forall (AUX : rauxv_ok m ab),
      forall (MI : mem_inv psegsUS m1),
      forall (ATL : ATOP <= lo),
      forall (LOSP : lo + 16384 <= bv_unsigned sp),
      forall (SPAB : bv_unsigned sp <= ab),
      forall (AB : ab <= 2 ^ 47),
      forall (SP16 : bv_unsigned sp mod 16 = 0),
      forall (TP : tp = Z_to_bv 64 RATP),
      forall (RAE : bv_unsigned ra mod 2 = 0),
      forall (FRM : frm0 fc),
      forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
      forall (AN0 : 0 <= d_alloc_n d),
      forall (AN1 : d_alloc_n d + 2 < 2 ^ 31),
      forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
      forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
      forall (BRK : Malloc.c_brk (Malloc.s_ctx (ps_m st)) ≠ Malloc.BrkUntried),
      forall (SRC0 : 0 < src),
      forall (SRCH : src + 112 <= 2 ^ 47),
      forall (SRC8 : src mod 8 = 0),
      forall (SRCR : rclient_range (LB ++ LBL) (bv_unsigned sp) src 112),
      forall (SRCX : no_hookX src 112),
      forall (S0 : 0 < S),
      forall (SH47 : S + 7176 <= 2 ^ 47),
      forall (S8 : S mod 8 = 0),
      forall (SR : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176),
      forall (SX : no_hookX S 7176),
      forall (MD : 0 <= mode < 2 ^ 31),
      forall (WBR : 0 <= wbits < 2 ^ 32),
      forall (NX : codes_lo S <= nx <= codes_lo S + CODE_SIZE * ENOUGH),
      forall (LCR : 0 <= lc < 2 ^ 64),
      forall (DCR : 0 <= dc < 2 ^ 64),
      forall (WIN0 : 0 <= win),
      forall (WINP : win ≠ 0 → 0 <= wbits <= 23 ∧ win + 2 ^ wbits <= 2 ^ 47 ∧ rw_cells psegsUS m win [CB (Z.to_nat (2 ^ wbits)) wb] ∧ rclient_range (LB ++ LBL) (bv_unsigned sp) win (2 ^ wbits) ∧ no_hookX win (2 ^ wbits) ∧ 0 <= whave <= 2 ^ wbits),
      forall (DST0 : 0 < dst),
      forall (DSTH : dst + 112 <= 2 ^ 47),
      forall (DST8 : dst mod 8 = 0),
      forall (DSTR : rclient_range (LB ++ LBL) (bv_unsigned sp) dst 112),
      forall (DSTX : no_libX dst 112),
      forall (DSTA : dst + 112 <= ab),
      forall (DJ3 : win ≠ 0 → dst + 112 <= win ∨ win + 2 ^ wbits <= dst),
      forall (HMD : is_mode s = mode),
      forall (HWB : is_wbits s = wbits),
      forall (HWH : is_whave s = whave),
      forall (HWIN : win = 0 ↔ is_window_blk s = None),
      forall (LDh : hide (in_codes S lc ↔ in_codes S dc)),
      forall (ZSB : 0 <= src ∧ src + 112 <= 2 ^ 64),
      forall (ISB : 0 <= S ∧ S + 7176 <= 2 ^ 64),
      forall (DSB : 0 <= dst ∧ dst + 112 <= 2 ^ 64),
      forall (DISJ : hide ((bv_unsigned sp <= src ∨ src + 112 <= ATOP) ∧ (bv_unsigned sp <= S ∨ S + 7176 <= ATOP) ∧ (bv_unsigned sp <= dst ∨ dst + 112 <= ATOP) ∧ (dst + 112 <= src ∨ src + 112 <= dst) ∧ (dst + 112 <= S ∨ S + 7176 <= dst))),
      forall (ZSh : hide (rw_cells psegsUS m src (zs_cells z0 S (addr! AddrUS.f_fa_zalloc_hook) (addr! AddrUS.f_fa_zfree_hook) opq z1))),
      forall (ISh : hide (rw_cells psegsUS m S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))),
      forall (DSTh : hide (rw_cells psegsUS m dst [CB 112 dj])),
      forall (MU : munch [(bv_unsigned sp + -48, bv_unsigned sp)] m m1),
      forall (WM : wmono psegsUS m m1),
      forall (ST : stk psegsUS m1 lo (bv_unsigned sp + -48)),
      forall (junk : list byte),
      forall (FR0 : rw_cells psegsUS m1 (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]),
      forall (ZS : rw_cells psegsUS m1 src (zs_cells z0 S (addr! AddrUS.f_fa_zalloc_hook) (addr! AddrUS.f_fa_zfree_hook) opq z1)),
      forall (IS : rw_cells psegsUS m1 S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5)),
      forall (DST : rw_cells psegsUS m1 dst [CB 112 dj]),
      forall (Z0 : rw_cells psegsUS m1 src [CB 56 z0]),
      forall (ZST : rw_cells psegsUS m1 (src + 56) [C8 (Z_to_bv 64 S)]),
      forall (ZZA : rw_cells psegsUS m1 (src + 64) [C8 (Z_to_bv 64 (addr! AddrUS.f_fa_zalloc_hook))]),
      forall (ZZF : rw_cells psegsUS m1 (src + 72) [C8 (Z_to_bv 64 (addr! AddrUS.f_fa_zfree_hook))]),
      forall (ZOP : rw_cells psegsUS m1 (src + 80) [C8 (Z_to_bv 64 opq)]),
      forall (Z1 : rw_cells psegsUS m1 (src + 88) [CB 24 z1]),
      forall (ISTRM : rw_cells psegsUS m1 S [C8 (Z_to_bv 64 src)]),
      forall (IMODE : rw_cells psegsUS m1 (S + 8) [C4 (Z_to_bv 64 mode)]),
      forall (IB1 : rw_cells psegsUS m1 (S + 12) [CB 56 b1]),
      forall (IWB : rw_cells psegsUS m1 (S + 68) [C4 (Z_to_bv 64 wbits)]),
      forall (IB2 : rw_cells psegsUS m1 (S + 72) [CB 4 b2]),
      forall (IWH : rw_cells psegsUS m1 (S + 76) [C4 (Z_to_bv 64 whave)]),
      forall (IB2' : rw_cells psegsUS m1 (S + 80) [CB 8 b2']),
      forall (IWIN : rw_cells psegsUS m1 (S + 88) [C8 (Z_to_bv 64 win)]),
      forall (IB3 : rw_cells psegsUS m1 (S + 96) [CB 24 b3]),
      forall (ILC : rw_cells psegsUS m1 (S + 120) [C8 (Z_to_bv 64 lc)]),
      forall (IDC : rw_cells psegsUS m1 (S + 128) [C8 (Z_to_bv 64 dc)]),
      forall (IB4 : rw_cells psegsUS m1 (S + 136) [CB 24 b4]),
      forall (INX : rw_cells psegsUS m1 (S + 160) [C8 (Z_to_bv 64 nx)]),
      evt psegsUS (λ ms' : machine_state, implM psegsUS (match (if Inflate.inflateStateCheck s then ZIface.sret (None, Z_STREAM_ERROR) else sbind (zalloc (hooksD req_fa G0) 1 SIZEOF_inflate_state) (λ r : option (Prog.blk * (Z → Z)), match r with | Some (b, _) => match is_window_blk s with | Some _ => sbind (zalloc (hooksD req_fa G0) (shl32 1 (is_wbits s)) 1) (λ r2 : option (Prog.blk * (Z → Z)), match r2 with | Some (wb0, g) => ZIface.sret (Some (iset_window (iset_window_blk (iset_self_blk s b) (Some wb0)) (arr_blit (iarr_u8_of g 0 (shl32 1 (is_wbits s))) 0 (is_window s) 0 (is_whave s))), Z_OK) | None => sbind (zfree (hooksD req_fa G0) b) (λ _ : (), ZIface.sret (None, Z_MEM_ERROR)) end) | None => ZIface.sret (Some (iset_self_blk s b), Z_OK) end | None => ZIface.sret (None, Z_MEM_ERROR) end)) {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} with | Prog.MRet (a, g) => replayD raw_malloc raw_free (rev (zg_log g));;; modify (λ d0 : DS, sd_alloc_n d0 (zg_tick g));;; ret a | _ => unrD end d) st (λ (r : option inflate_state * Z * DS) (st' : PState) (ms'0 : machine_state), let '(os, rcv, d') := r in ∃ (t0' t1' t2' a1 a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (FR' : bvmap 5 word) (fc' : bv 32) (m' : mem) (nb : list (N * (bptr * Z))) (NL : list block), ms'0 = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 rcv) a1 a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') FR' (ret_pc ra) fc' None m' (seg_rom psegsUS) ∧ Malloc.c_brk (Malloc.s_ctx (ps_m st')) ≠ Malloc.BrkUntried ∧ frm0 fc' ∧ d' = sd_alloc_n (sd_blocks d (nb ++ d_blocks d)) (d_alloc_n d') ∧ d_alloc_n d <= d_alloc_n d' <= d_alloc_n d + 2 ∧ (∀ b : N, In b (map fst nb) → d_alloc_n d <= Z.of_N b < d_alloc_n d') ∧ List.NoDup (map fst nb) ∧ LibBlkMap.lbl_rel nb NL ∧ RHEAP st' (LB ++ NL ++ LBL) m' ∧ ps_so st' = ps_so st ∧ aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d' ∧ mem_inv psegsUS m' ∧ stk psegsUS m' lo (bv_unsigned sp) ∧ rw_cells psegsUS m' RERRNO [C4 errv] ∧ rauxv_ok m' ab ∧ - ((addr! (2^31))) <= rcv < (addr! (2^31)) ∧ match os with | Some s' => rcv = Z_OK ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ Permutation.Permutation (map fst nb) (LibInvD.inf_blks s') ∧ (∃ (b : N) (ow : option N) (A : arr), s' = iset_window (iset_window_blk (iset_self_blk s b) ow) A ∧ arr_len A = match ow with | Some _ => 2 ^ wbits | None => arr_len (is_window s) end ∧ ∀ i : Z, 0 <= i < whave → arr_get A i = arr_get (is_window s) i) ∧ ∃ (blkS : block) (NS W' : Z), LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL) (is_self_blk s') = Some blkS ∧ NS = blk_addr blkS + HookHdrU.HOOK_HDR ∧ In blkS NL ∧ NS + 7176 <= blk_addr blkS + blk_size blkS ∧ match is_window_blk s' with | Some bw => ∃ blkW : block, LibBlkMap.bmap (nb ++ d_blocks d) (NL ++ LBL) bw = Some blkW ∧ W' = blk_addr blkW + HookHdrU.HOOK_HDR ∧ In blkW NL ∧ W' + 2 ^ wbits <= blk_addr blkW + blk_size blkW | None => W' = 0 end ∧ (W' = 0 ↔ win = 0) ∧ (dst + 112 <= NS ∨ NS + 7176 <= dst) ∧ (W' ≠ 0 → (dst + 112 <= W' ∨ W' + 2 ^ wbits <= dst) ∧ (NS + 7176 <= W' ∨ W' + 2 ^ wbits <= NS)) ∧ rw_cells psegsUS m' NS (is_cells dst mode b1 wbits b2 whave b2' W' b3 (rebase S NS lc) (rebase S NS dc) b4 (NS + (nx - S)) b5) ∧ rw_cells psegsUS m' dst (zs_cells z0 NS (addr! AddrUS.f_fa_zalloc_hook) (addr! AddrUS.f_fa_zfree_hook) opq z1) ∧ (W' ≠ 0 → ∃ wb' : list byte, rw_cells psegsUS m' W' [CB (Z.to_nat (2 ^ wbits)) wb'] ∧ firstn (Z.to_nat whave) wb' = firstn (Z.to_nat whave) wb) | None => rcv ≠ Z_OK ∧ nb = [] ∧ NL = [] ∧ rpres (LB ++ LBL) (bv_unsigned sp) (ccX dst) m m' ∧ ∃ dj' : list byte, rw_cells psegsUS m' dst [CB 112 dj'] end) ms') (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some t6) TEmpty) (Some a5) TEmpty) (Some t2) (TNode TEmpty (Some s7) TEmpty)) (Some gp) (TNode (TNode TEmpty (Some s3) TEmpty) (Some (Z_to_bv 64 src)) (TNode TEmpty (Some s11) TEmpty))) (Some ra) (TNode (TNode (TNode TEmpty (Some a7) TEmpty) (Some s1) (TNode TEmpty (Some s9) TEmpty)) (Some t0) (TNode (TNode TEmpty (Some s5) TEmpty) (Some a3) (TNode TEmpty (Some t4) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some a6) TEmpty) (Some s0) (TNode TEmpty (Some s8) TEmpty)) (Some tp) (TNode (TNode TEmpty (Some s4) TEmpty) (Some a2) (TNode TEmpty (Some t3) TEmpty))) (Some (Z_to_bv 64 (bv_unsigned sp + -48))) (TNode (TNode (TNode TEmpty (Some s2) TEmpty) (Some (Z_to_bv 64 dst)) (TNode TEmpty (Some s10) TEmpty)) (Some t1) (TNode (TNode TEmpty (Some s6) TEmpty) (Some a4) (TNode TEmpty (Some t5) TEmpty))))) FR (Z_to_bv 64 (addr! (AddrUS.f_inflateCopy + 0x1c))) fc None m1 (seg_rom psegsUS)).
  Proof.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS BRK SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 WINP DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH HWIN LDh ZSB ISB DSB DISJ ZSh ISh DSTh MU WM ST junk FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX.
    pose proof (@ATOP_lo rc) as AL.
     
    zstep. bf Bd. zstep. bf B0. zstep. zstep. first [br_f_by B1 ltac:(apply B1; apply land7_mod8; dlia); try clear B1 | idtac].
     
    zstep. zstep. bf B2. zstep. zstep. bf B3.
     
    zstep. zstep. bf B4. zstep. zstep. first [br_f_by B5 ltac:(apply B5; apply land7_mod8; dlia); try clear B5 | idtac].
     
    zstep. zstep. bf B6.
     
    zstep. rewrite (Stdio_pure.sx32_small mode) by dlia.
    zstep. zstep. zstep. zstep. zstep.
    rewrite ?(swrap_mode80 mode) by dlia. rewrite ?(mode_ltu80 mode) by dlia.
    apply evt_done.
    destruct (Inflate.inflateStateCheck s) eqn:CHK.
    -  
        
       exact (copy_walkU23_p0 d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS BRK SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 WINP DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH HWIN LDh ZSB ISB DSB DISJ ZSh ISh DSTh MU WM ST junk FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX CHK).
    -  
        
       exact (copy_walkU23_mode d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS BRK SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 WINP DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH HWIN LDh ZSB ISB DSB DISJ ZSh ISh DSTh MU WM ST junk FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX CHK).
  Qed.

  Theorem copy_walkU23_e_proof : ZiCopyWalkUE.copy_walkU23_e.
  Proof.
    unfold ZiCopyWalkUE.copy_walkU23_e. intros until nx.
    intros HP LBL0 AEF ERR AUX MI ST ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS BRK
      ZS SRC0 SRCH SRC8 SRCR SRCX IS S0 SH47 S8 SR SX MD WBR NX LCR DCR LD WIN0 WINP DST DST0 DSTH DST8 DSTR DSTX DSTA DJ1 DJ2 DJ3 HMD HWB HWH HWIN.
     
    assert (LDh : hide (in_codes S lc <-> in_codes S dc)) by exact LD. clear LD.
    destruct AEF as (AR & NC & EL & (rest & RL & EXT)).
    unfold PAEF_BLOCK, PAEF_EXT in AR, NC, EL, EXT. unfold RERRNO in ERR.
    pose proof (@ATOP_lo rc) as AL.
    unfold ZC_STACK_U in LOSP. unfold ZS_SIZE, IST_SIZE in *.
    pose proof (rclient_below_or_above _ _ _ _ _ _ HP SRCR) as SRCB.
    pose proof (rclient_below_or_above _ _ _ _ _ _ HP SR) as SB.
    pose proof (rclient_below_or_above _ _ _ _ _ _ HP DSTR) as DSTB.
    pose proof (rw_cells_bound _ _ _ _ ZS) as ZSB. rewrite zs_cells_size in ZSB.
    pose proof (rw_cells_bound _ _ _ _ IS) as ISB. rewrite is_cells_size in ISB.
    pose proof (rw_cells_bound _ _ _ _ DST) as DSB. change (Z.of_nat (cells_size [CB 112 dj])) with 112 in DSB.
     
    assert (DISJ : hide ((bv_unsigned sp <= src \/ src + 112 <= ATOP) /\ (bv_unsigned sp <= S \/ S + 7176 <= ATOP)
                         /\ (bv_unsigned sp <= dst \/ dst + 112 <= ATOP) /\ (dst + 112 <= src \/ src + 112 <= dst)
                         /\ (dst + 112 <= S \/ S + 7176 <= dst))) by exact (conj SRCB (conj SB (conj DSTB (conj DJ1 DJ2)))).
    clear SRCB SB DSTB DJ1 DJ2.
    assert (ZSh : hide (rw_cells psegsUS m src (zs_cells z0 S AddrUS.f_fa_zalloc_hook AddrUS.f_fa_zfree_hook opq z1))) by exact ZS.
    assert (ISh : hide (rw_cells psegsUS m S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))) by exact IS.
    assert (DSTh : hide (rw_cells psegsUS m dst [CB 112 dj])) by exact DST.
    clear ZS IS DST.
    pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)] m) as MU.
    pose proof (wmono_refl psegsUS m) as WM.
    unfold zliftD. apply implM_getD'. unfold Api14.inflateCopy14_m.
    apply implM_prefix'.
     
    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep. zstep.
     
     
    match goal with |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      assert (ZS : rw_cells psegsUS mm src (zs_cells z0 S AddrUS.f_fa_zalloc_hook AddrUS.f_fa_zfree_hook opq z1))
        by (unfold hide in DISJ; destruct DISJ as (SRCB & _);
            eapply rw_cells_transport_n; [apply zs_cells_size| exact ZSh| exact MU| exact WM| cbn; dlia]);
      assert (IS : rw_cells psegsUS mm S (is_cells src mode b1 wbits b2 whave b2' win b3 lc dc b4 nx b5))
        by (unfold hide in DISJ; destruct DISJ as (_ & SB & _);
            eapply rw_cells_transport_n; [apply is_cells_size| exact ISh| exact MU| exact WM| cbn; dlia]);
      assert (DST : rw_cells psegsUS mm dst [CB 112 dj])
        by (unfold hide in DISJ; destruct DISJ as (_ & _ & DSTB & _);
            eapply rw_cells_transport_n; [reflexivity| exact DSTh| exact MU| exact WM| cbn; dlia])
    end.
    pose proof ZS as ZS1. pose proof IS as IS1.
    apply zs_cells_split in ZS1. destruct ZS1 as (Z0 & ZST & ZZA & ZZF & ZOP & Z1).
    apply is_cells_split in IS1. destruct IS1 as (ISTRM & IMODE & IB1 & IWB & IB2 & IWH & IB2' & IWIN & IB3 & ILC & IDC & IB4 & INX & IB5).
    clear IB5.
             exact (copy_walkU23_e_tail d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo ab errv s src dst S win z0 z1 dj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP LBL0 m1 AR NC EL rest RL EXT ERR AUX MI ATL LOSP SPAB AB SP16 TP RAE FRM SCH AN0 AN1 CFG IDS BRK SRC0 SRCH SRC8 SRCR SRCX S0 SH47 S8 SR SX MD WBR NX LCR DCR WIN0 WINP DST0 DSTH DST8 DSTR DSTX DSTA DJ3 HMD HWB HWH HWIN LDh ZSB ISB DSB DISJ ZSh ISh DSTh MU WM ST junk FR0 ZS IS DST Z0 ZST ZZA ZZF ZOP Z1 ISTRM IMODE IB1 IWB IB2 IWH IB2' IWIN IB3 ILC IDC IB4 INX).
  Qed.

  

End P.
