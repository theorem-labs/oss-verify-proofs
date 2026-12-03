(*         (ZIB_P,           ): the P twin of        's                   dcopy_arm, IbA_DistSp.dcopy_arm_stmt: MATCH's
   copy loop, from its head (dc_pre) to the dispatch (length 0, mode LEN) or to inf_leave (out() said stop in a ROOM,
   s8 = wsize there: J6BP r2's IBFIXL), against dcopy_k. dcopy_k is the loop's first turn
   (IbA_DistCopy0p.dcopy_k_eq), and the loop is IbA_DistCopy9p.dc_loop with 258 trips at most. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbCtx6p IbLib6p IbA_LenSym4p IbA_DistSp IbA_DistCopy0p
  IbA_DistCopy1p IbA_DistCopy5p IbA_DistCopy6p IbA_DistCopy9p.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Arm.
  Variable v : ibcv.
  Hypothesis C : ibctx v.

  Lemma dcopy_arm : dcopy_arm_stmt v.
  Proof.
    intros b I0 R M HP.
    pose proof (dc_pre_DI v b I0 R M HP) as HD.
    destruct HP as [HM HF HV Hm Clen Coff Hlen Hoff Hfar _].
    rewrite (dcopy_k_eq b ltac:(lia)).
    (* zlib 1.4 (                 , read off inflateBack + 0xdb0): MATCH's entry spills strm to FR + 8
       (IbA_DistCopy1p.dc_enter); the loop then runs from its top dc_T with IBFIXM and the spill cell *)
    pose proof C as C'.
    destruct C' as [_ Csp CZ CS _ _ _ DfS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _].
    destruct Csp as (Csp1 & Csp2 & Csp3 & Csp4). destruct CZ as (CZ1 & CZ2 & CZ3). destruct CS as (CS1 & CS2 & CS3).
    pose proof HM as HMm. destruct HMm as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MmF _ _ _ _ _].
    pose proof (IBFIXL_8 v R HF) as HFX.
    pose proof HFX as (F2 & F19 & F23 & F27 & F24 & F9 & F3 & F4).
    unfold IB_FRAME in *.
    destruct (dc_enter M R (bc_sp v - 240) (bc_ZP v) F2 F27 ltac:(lia)
                ltac:(rewrite Zminus_mod, Csp3; reflexivity) ltac:(lia) ltac:(intros x Hx; apply MmF; lia))
      as (R0 & MS0 & FR0).
    set (M0 := wbytes M (zw (bc_sp v - 240 + 8)) (Z_to_le_bytes 8 (bc_ZP v))) in *.
    assert (HM0 : IBMEM v b I0 M0).
    { pose proof (ibmem_spo v C b I0 M 8 (bc_ZP v) ltac:(lia) HM) as P0. unfold IB_FRAME in P0. exact P0. }
    assert (MF0 : ib_mframe v M M0)
      by (subst M0; apply ib_mframe_w; rewrite ?length_Z_to_le_bytes; unfold IB_FRAME; lia).
    assert (C8 : cell DPImg.psegs M0 (bc_sp v - 240 + 8) 8 (bc_ZP v)) by (subst M0; apply cell_write_same; lia).
    assert (Clen0 : cell DPImg.psegs M0 (bc_S v + 108) 4 (is_length (w_s (b_w b))))
      by (subst M0; apply cell_write_other; [exact Clen | ..]; rewrite ?length_Z_to_le_bytes; cbn; lia).
    assert (Coff0 : cell DPImg.psegs M0 (bc_S v + 112) 4 (is_offset (w_s (b_w b))))
      by (subst M0; apply cell_write_other; [exact Coff | ..]; rewrite ?length_Z_to_le_bytes; cbn; lia).
    destruct (dc_loop v C 258 260 b I0 R0 M0 HM0
                ltac:(unfold IBFIXM; rewrite !FR0; exact (IBFIX_M v R HFX))
                ltac:(unfold IBVARS; cbv zeta; rewrite !FR0; exact HV)
                HD Clen0 Coff0 C8 ltac:(lia) ltac:(lia)) as (R' & M' & pc' & MS1 & P).
    assert (MS : msteps DPImg.psegs (mkst R (zw dist_M) M s6p_rom) (mkst R' (zw pc') M' s6p_rom))
      by exact (msteps_trans DPImg.psegs _ _ _ MS0 MS1).
    exists R', M', pc'. split; [exact MS|].
    unfold dc_arm_post, dc_out_post in P. unfold ib_arm_post.
    destruct (bwhile 260 dc_cond dc_body b) as [u b' | b'].
    - destruct P as (MF1 & P). split; [exact (ib_mframe_trans v _ _ _ MF0 MF1) | exact P].
    - destruct P as (MF1 & Epc & HM' & HF' & Q20 & Q19 & Q25 & Q8).
      assert (MF : ib_mframe v M M') by exact (ib_mframe_trans v _ _ _ MF0 MF1).
      split; [exact MF|]. split; [exact Epc|]. split; [exact HM'|]. split; [exact HF'|].
      split; [split; [exact Q20 | exact Q19]|]. split; [exact Q25 | exact Q8].
  Qed.
End Arm.
End FXG.
