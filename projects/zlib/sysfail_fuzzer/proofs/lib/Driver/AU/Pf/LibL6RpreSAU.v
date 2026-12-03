(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a RtCellsA Callee6a CalleeF6a CalleeR6a.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AsanCalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_aefF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require StrFun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeIF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_tr_regs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.



Fixpoint fr_ivsL6 (F : list (Z * Z)) : list (Z * Z) :=
  match F with [] => [] | (s, l) :: F' => (s, s + l) :: fr_ivsL6 F' end.
Lemma agree_out_munchL6 : forall F m m',
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out F m m' -> munch (fr_ivsL6 F) m m'.
Proof.
  intros F m m' H x Hx. apply H. clear H. induction F as [|[s l] F IH]; cbn in *; [tauto|].
  destruct Hx as [H1 H2]. intros [H3|H3]; [lia| exact (IH H2 H3)].
Qed.
Lemma filled_cellsL6 : forall m A n,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemFill.filled m A (A + n) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemFill.ms_bb 0) ->
  wr_at psegsAUS m A n -> 0 <= A -> 0 <= n -> A + n <= 2^64 ->
  rw_cells psegsAUS m A [CB (Z.to_nat n) (repeat (Z_to_bv 8 0) (Z.to_nat n))].
Proof.
  intros m A n FL WR HA HN HAN. split; [split|].
  - cbn. split; [rewrite repeat_length; reflexivity| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. split; [exact HA|]. split; [rewrite repeat_length; lia|].
    intros i Hi. rewrite repeat_length in Hi. rewrite nth_error_repeat by exact Hi.
    unfold mrd. rewrite FL; [reflexivity|]. rewrite wa_unsigned by lia. lia.
  - cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r, Z2Nat.id by lia. exact WR.
Qed.
Lemma cells_mappedL6 : forall m A cs,
  rw_cells psegsAUS m A cs -> AddrAUS.img_hi <= A ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m A (Z.of_nat (cells_size cs)).
Proof.
  intros m A cs ((WF & B0 & B1 & B) & _) HI x Hx.
  pose proof (cells_bytes_length cs WF) as BL.
  assert (Hi : (Z.to_nat (bv_unsigned x - A) < length (cells_bytes cs))%nat) by (rewrite BL; lia).
  specialize (B _ Hi). replace (A + Z.of_nat (Z.to_nat (bv_unsigned x - A))) with (bv_unsigned x) in B by lia.
  unfold wa in B. rewrite (Z_to_bv_bv_unsigned x) in B. rewrite ref_mrd_overlay in B by lia.
  destruct (nth_error_Some (cells_bytes cs) (Z.to_nat (bv_unsigned x - A))) as [_ NE].
  specialize (NE Hi). rewrite B. exact NE.
Qed.



Definition memset0SAU_post {rc : runConstT} (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word)
    (fc : bv 32) (mem : word -> option byte) (SP dst n : Z) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (mem' : word -> option byte),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             FR (ret_pc ra) fc None mem' (seg_rom psegsAUS)
    /\ munch [(dst, dst + n); (SP - 4096, SP);
              (shadow_of (SP - 4096), shadow_of (SP - 4096) + Z.of_nat (nshz (SP - 4096) 4096))] mem mem'
    /\ wmono psegsAUS mem mem' /\ mem_inv psegsAUS mem'
    /\ rw_cells psegsAUS mem' dst [CB (Z.to_nat n) (repeat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemFill.ms_bb 0) (Z.to_nat n))]
    /\ stk_shz0 psegsAUS mem' SP 4096
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped mem' (SP - 4096) 4096.

Section Callee.
  Context {rc : runConstT}.

  

  Lemma memset0SAU_spec : forall (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32) (mem : word -> option byte) (SP dst n : Z) (junk : list byte),
    sp = Z_to_bv 64 SP -> 0 <= dst -> 0 <= n -> dst + n < 2 ^ 64 ->
    rw_cells psegsAUS mem dst [CB (Z.to_nat n) junk] ->
    (0 < n -> shz psegsAUS mem dst n /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win mem dst n) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA mem -> mem_inv psegsAUS mem ->
    HIGHMEM_LO <= SP - 4096 -> SP <= 2 ^ 47 ->
    stk_shz0 psegsAUS mem SP 4096 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped mem (SP - 4096) 4096 ->
    (dst + n <= SP - 4096 \/ SP <= dst) ->
    a0 = Z_to_bv 64 dst -> a1 = Z_to_bv 64 0 -> a2 = Z_to_bv 64 n ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (SP - 4096) 4096 -> rng RNG dst n ->
    (0 < n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG dst n) ->
    evtF psegsAUS RNG (memset0SAU_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc mem SP dst n)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.A6A_ASAN_MEMSET) fc None mem
          (seg_rom psegsAUS)).
  Proof.
    intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc mem
      SP dst n junk ESP D0 N0 DN RW0 SZW RT0 MI0 HL S47 SZS MAPS DJ EA0 EA1 EA2 RIMG RSTK RDST WSR.
    assert (US : bv_unsigned sp = SP) by (rewrite ESP; apply unsigned_lit; unfold HIGHMEM_LO in *; lia).
    eapply evtF_mono.
    - change psegsAUS with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs.
      eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanCalleeR6a.asan_memset_run6aR_ok
                RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc mem dst 0 n junk);
        change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS;
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK; rewrite ?US;
        first [eassumption | lia | (unfold HIGHMEM_LO in *; lia)].
    - intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m3 & EMS & RW & AG & SZ & GR & MI3).
      exists u0, u1, u2, b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, m3.
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in RW, SZ, MI3.
      rewrite US in AG, SZ. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in AG, SZ.
      split; [rewrite EMS; reflexivity|].
      assert (WM : wmono psegsAUS mem m3)
        by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.wmono_grow psegsAUS); exact GR).
      split.
      { pose proof (agree_out_munchL6 _ _ _ AG) as MU3.
        cbn [fr_ivsL6 stk_out] in MU3.
        replace (SP - 4096 + 4096) with SP in MU3 by lia. exact MU3. }
      split; [exact WM|].
      split; [exact MI3|].
      split; [exact RW|].
      split; [exact SZ|].
      intros x Hx. apply GR. eapply (MAPS x). exact Hx.
  Qed.
End Callee.

 


 
Lemma disjoint_outsideL6 : forall W a n x, disjoint_from W a n -> a <= x < a + n -> outside W x.
Proof. intros. eapply disjoint_outside; eassumption. Qed.

Lemma bytes_at_munchDL6 : forall W m m' A bs,
  bytes_at psegsAUS m A bs -> munch W m m' -> disjoint_from W A (Z.of_nat (length bs)) -> bytes_at psegsAUS m' A bs.
Proof.
  intros W m m' A bs H MU D. eapply bytes_at_munch; [exact H| exact MU|]. intros i Hi. eapply disjoint_outsideL6; [exact D| lia].
Qed.

Lemma shz0_munchL6 : forall W m m' P len,
  shz0 psegsAUS m P len -> munch W m m' -> disjoint_from W (shadow_of P) (Z.of_nat (nshz P len)) -> shz0 psegsAUS m' P len.
Proof.
  intros W m m' P len H MU D. unfold shz0, u8ro in *. eapply bytes_at_munchDL6; [exact H| exact MU|]. rewrite repeat_length. exact D.
Qed.

Lemma rd_keep_eqL6 : forall m m' x,
  m' (Mem.wa x) = m (Mem.wa x) -> (wview psegsAUS m (Mem.wa x) <> None -> wview psegsAUS m' (Mem.wa x) <> None) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep psegsAUS m m' x.
Proof. intros m m' x E W. split; [unfold mrd; rewrite E; reflexivity| exact W]. Qed.

Lemma rt_cellsA_munchL6 : forall W m m',
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m -> munch W m m' -> wmono psegsAUS m m' ->
  (forall x, AddrAUS.seg2_lo <= x < (AddrAUS.d__ZN6__asan11kHighMemEndE + 24) -> outside W x) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m'.
Proof.
  intros W m m' RT MU WM OUT.
  assert (K : forall x, AddrAUS.seg2_lo <= x < (AddrAUS.d__ZN6__asan11kHighMemEndE + 24) ->
              OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rd_keep psegsAUS m m' x).
  { intros x Hx. apply rd_keep_eqL6.
    - apply MU. rewrite wa_unsigned by lia. apply OUT. exact Hx.
    - apply WM. }
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in RT |- *.
  destruct RT as ((SG & SV) & UO & UG & (C1 & C2 & C3 & C4) & (L1 & L2)).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHVAR in SG, SV.
  unfold uar_on, A_UAR in UO. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.A_UARGOT, A_UAR in UG.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS.
  split; [split|]; [| | split; [| split; [| split]]].
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHGOT.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact SG|]. intros x Hx. cbn in Hx. apply K. lia.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHVAR.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact SV|]. intros x Hx. cbn in Hx. apply K. lia.
  - unfold uar_on, A_UAR.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact UO|]. intros x Hx. cbn in Hx. apply K. lia.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.A_UARGOT, A_UAR.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact UG|]. intros x Hx. cbn in Hx. apply K. lia.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_asan_mem in *. split; [| split; [| split]].
    + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.cell_keep; [exact C1| lia| cbn; lia|]. intros x Hx. cbn in Hx. apply K. lia.
    + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.cell_keep; [exact C2| lia| cbn; lia|]. intros x Hx. cbn in Hx. apply K. lia.
    + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.cell_keep; [exact C3| lia| cbn; lia|]. intros x Hx. cbn in Hx. apply K. lia.
    + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.cell_keep; [exact C4| lia| cbn; lia|]. intros x Hx. cbn in Hx. apply K. lia.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_layoutA in *. split.
    + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact L1|]. intros x Hx. cbn in Hx. apply K. lia.
    + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsHeapA.rw_cells_keep; [exact L2|]. intros x Hx. cbn in Hx. apply K. lia.
Qed.

 


 
Definition zjunkSAU (bs : list byte) : Z := bytes_le_to_Z bs.

Lemma zjunkSAU_range : forall bs, length bs = 8%nat -> 0 <= zjunkSAU bs < 2^64.
Proof.
  intros bs L. unfold zjunkSAU. pose proof (bytes_le_to_Z_nonneg bs) as N.
  rewrite bytes_le_to_Z_le_val in *. pose proof (le_val_range (map bv_unsigned bs) (bytes_ok_map bs)) as R.
  rewrite length_map, L in R. cbn in R. lia.
Qed.

Lemma junk8_C8SAU : forall bs : list byte, length bs = 8%nat -> cells_bytes [C8 (Z_to_bv 64 (zjunkSAU bs))] = bs.
Proof.
  intros bs L. cbn [cells_bytes cbytes app]. unfold le8, word_to_le_bytes. rewrite app_nil_r.
  pose proof (zjunkSAU_range bs L) as R. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite Z.mod_small by lia. unfold zjunkSAU. rewrite <- L. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.StrFun.Z_to_le_bytes_to_Z.
Qed.

Lemma le8_zeroSAU : le8 (Z_to_bv 64 0) = repeat (Z_to_bv 8 0) 8. Proof. vm_compute. reflexivity. Qed.
Lemma le4_zeroSAU : le4 (Z_to_bv 64 0) = repeat (Z_to_bv 8 0) 4. Proof. vm_compute. reflexivity. Qed.
Lemma repeat_app_headSAU : forall {A} (x : A) n m l, repeat x n ++ (repeat x m ++ l) = repeat x (n + m) ++ l.
Proof. intros. rewrite repeat_app, app_assoc. reflexivity. Qed.

Lemma vzero_bytesSAU : forall p q scr, length scr = 64%nat ->
  cells_bytes (vcells (vzero_tail p q scr)) = le8 (Z_to_bv 64 p) ++ le8 (Z_to_bv 64 q) ++ repeat (Z_to_bv 8 0) 568 ++ scr.
Proof.
  intros p q scr L. unfold vcells, vcells_lo, vcells_hi, vzero_tail, hbytes. cbn [cells_bytes cbytes app mv_prog mv_prog_len mv_pc mv_op_off mv_frame_end mv_cfg mv_cfg_len
    mv_repeats mv_terse mv_step_max mv_budget mv_steps mv_n_ok mv_n_liberr mv_n_skip mv_saw_liberr mv_last_rc mv_n_chk mv_n_fail mv_failed
    mv_alloc_base mv_out_bytes mv_out_written mv_digest mv_rng mv_arena mv_live mv_h mv_bits mv_nbits mv_scratch].
  rewrite hcells_zero_bytes, !le8_zeroSAU, !le4_zeroSAU. rewrite !repeat_app_headSAU, app_nil_r. reflexivity.
Qed.

Lemma vzero_recastSAU : forall m A j0,
  rw_cells psegsAUS m A [CB 16 j0; CB 632 (repeat (Z_to_bv 8 0) 632)] ->
  VAT psegsAUS m A (vzero_tail (zjunkSAU (firstn 8 j0)) (zjunkSAU (skipn 8 j0)) (repeat (Z_to_bv 8 0) 64)).
Proof.
  intros m A j0 H.
  assert (L0 : length j0 = 16%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  unfold VAT. eapply rw_cells_recast; [exact H| apply vcells_wf; [reflexivity| apply repeat_length]| | reflexivity].
  rewrite vzero_bytesSAU by apply repeat_length. cbn [cells_bytes cbytes app]. rewrite app_nil_r.
  pose proof (junk8_C8SAU (firstn 8 j0) ltac:(rewrite length_firstn; lia)) as E1. cbn [cells_bytes cbytes] in E1. rewrite app_nil_r in E1.
  pose proof (junk8_C8SAU (skipn 8 j0) ltac:(rewrite length_skipn; lia)) as E2. cbn [cells_bytes cbytes] in E2. rewrite app_nil_r in E2.
  rewrite E1, E2. rewrite app_assoc, (firstn_skipn 8 j0). rewrite <- repeat_app. reflexivity.
Qed.

 


 
Definition SAU_TR_RZ1 : Z := (addr! (AddrAUS.f_target_run + 0x438)).    



Definition fresh_vmcSAU (s : trslotsSAU) (cfgp ab : Z) : vmc :=
  VMC (ta_pay s) (ta_pay_len s) 0 0 0 cfgp (ta_cfg_len s) (ta_repeats s) (ta_terse s) (ta_step_max s)
      0 0 0 0 0 0 3 0 0 0 ab 0 0 (ta_fnvb s) (ta_rng s) 0 0 (repeat hzero 16) 0 0 (repeat (Z_to_bv 8 0) 64).

 
Definition rpre_wsSAU (V SP : Z) : list (Z * Z) :=
  [(SP + 264, SP + 272); (V, V + 648); (AddrAUS.d_ihdr, AddrAUS.d_ihdr + 48); (SP - 4096, SP);
   (shadow_of (SP - 4096), shadow_of (SP - 4096) + Z.of_nat (nshz (SP - 4096) 4096))].

Section TrR.
  Context {rc : runConstT}.

  Lemma tr_RpreSAU : forall (RNG : footprint) (Q : machine_state -> Prop) (SP GP SPE V FB rep ab cfgp : Z) (s : trslotsSAU)
      (r0 bits : word) (j0 j1 ih : list byte) (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x20 x24 x28 x29 x30 x31 : word),
     
    HIGHMEM_LO + 4096 <= SP -> SP + 448 <= 2^47 -> rng RNG SP 288 ->
    rw_cells psegsAUS m (SP + 24) (firstn 30 (slotsSAU_cells s)) -> rw_cells psegsAUS m (SP + 264) [C8 r0] ->
    rw_cells psegsAUS m (SP + 272) (skipn 31 (slotsSAU_cells s)) ->
    ta_vpc s = V + 16 -> ta_ihdr s = AddrAUS.d_ihdr ->
    0 <= rep < 2^64 -> 0 <= cfgp < 2^64 -> 0 <= ta_pay s < 2^64 -> 0 <= ta_pay_len s < 2^64 -> 0 <= ta_cfg_len s < 2^64 ->
    0 <= ta_repeats s < 2^31 -> 0 <= ta_terse s < 2^31 -> 0 <= ta_step_max s < 2^64 -> 0 <= ta_rng s < 2^64 ->
    0 <= ta_fnvb s < 2^64 -> 0 <= ab < 2^31 ->
     
    AddrAUS.img_hi <= V -> V + 648 <= SP - 4096 -> V mod 8 = 0 -> amem_rng V 656 -> rng RNG V 648 ->
    rw_cells psegsAUS m V [CB 16 j0; CB 632 j1] -> shz0 psegsAUS m V 648 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m (V + 16) 632 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG (V + 16) 632 ->
     
    rw_cells psegsAUS m AddrAUS.d_ihdr [CB 48 ih] -> shz0 psegsAUS m AddrAUS.d_ihdr 48 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m AddrAUS.d_ihdr 48 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG AddrAUS.d_ihdr 48 ->
    rw_cells psegsAUS m (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 ab)] ->
     
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m -> mem_inv psegsAUS m ->
    stk_shz0 psegsAUS m SP 4096 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m (SP - 4096) 4096 ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (SP - 4096) 4096 ->
    (forall (m' : word -> option byte) (y5 y6 y7 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       VAT psegsAUS m' V (fresh_vmcSAU s cfgp ab) ->
       rw_cells psegsAUS m' (SP + 24) (firstn 30 (slotsSAU_cells s)) ->
       rw_cells psegsAUS m' (SP + 264) [C8 (Z_to_bv 64 rep)] ->
       rw_cells psegsAUS m' (SP + 272) (skipn 31 (slotsSAU_cells s)) ->
       rw_cells psegsAUS m' AddrAUS.d_ihdr [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
       rw_cells psegsAUS m' (PAEF_BLOCK + 4) [C4 bits; C4 (Z_to_bv 64 ab)] ->
       munch (rpre_wsSAU V SP) m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       stk_shz0 psegsAUS m' SP 4096 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m' (SP - 4096) 4096 ->
       evtF psegsAUS RNG Q
         (MS (lregs0SAU SP GP SPE V FB (Z_to_bv 64 SAU_TR_RZ1) y5 y6 y7 (Z_to_bv 64 V) (Z_to_bv 64 8192) y12 y13 y14 y15 y16 y17
                        x20 (Z_to_bv 64 cfgp) x24 y28 y29 y30 y31)
             FR (Z_to_bv 64 SAU_DSL_ZALLOC) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (lregs0SAU SP GP SPE V FB x1 x5 x6 x7 (Z_to_bv 64 rep) x11 x12 x13 x14 x15 x16 x17
                                       x20 (Z_to_bv 64 cfgp) x24 x28 x29 x30 x31)
                            FR (Z_to_bv 64 SAU_REPEAT_HEAD) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until x31.
    intros HSP S1B RS SLP SLR SLS EVPC EIH RR CF P1 P2 CL P4 P5 P6 P7 P8 AB VI VSP V8 AV RV VC SZV AWV WSV
      IHC SZI AWI WSI AEF RT MI SZS MAPS RIMG RSTK K.
    unfold lregs0SAU in *.
    cbn [slotsSAU_cells slotsSAU_list firstn skipn map] in SLP, SLS. rewrite EVPC, EIH in SLP.
    pose proof (munch_refl (rpre_wsSAU V SP) m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
     
    pose proof (munch_refl [(SP + 264, SP + 272); (V, V + 648); (SP - 4096, SP);
                            (shadow_of (SP - 4096), shadow_of (SP - 4096) + Z.of_nat (nshz (SP - 4096) 4096))] m) as MU2.
    unfold rpre_wsSAU, SAU_REPEAT_HEAD, SAU_TR_RZ1, SAU_DSL_ZALLOC, PAEF_BLOCK in *.
     
    apply (proj1 (Startup_kit.rw_cells_app psegsAUS m V [CB 16 j0] [CB 632 j1])) in VC. destruct VC as [V0 V1].
    cbn [cells_size csize Nat.add] in V1. replace (V + Z.of_nat 16) with (V + 16) in V1 by lia.
    assert (SZ16 : shz0 psegsAUS m (V + 16) 632) by (eapply shz0_sub; [| | | | | exact SZV]; lia).
     
    assert (SHW : HIGHMEM_LO / 8 + SHB <= shadow_of (SP - 4096)
                  /\ shadow_of (SP - 4096) + Z.of_nat (nshz (SP - 4096) 4096) <= HIGHMEM_LO).
    { clear - HSP S1B. unfold shadow_of, nshz, SHB, HIGHMEM_LO in *. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    destruct SHW as [SHW1 SHW2].
    let v := eval vm_compute in (HIGHMEM_LO / 8 + SHB) in change (HIGHMEM_LO / 8 + SHB) with v in SHW1.
    assert (VR2 : V + 656 <= SHB \/ HIGHMEM_LO <= V /\ V + 656 <= 2 ^ 47)
      by (clear - AV; unfold amem_rng in AV; destruct AV as [AV|AV]; [left| right]; lia).
     
    assert (SHV : shadow_of (V + 16) + Z.of_nat (nshz (V + 16) 632) <= HIGHMEM_LO
                  /\ (shadow_of (V + 16) + Z.of_nat (nshz (V + 16) 632) <= V \/ V + 648 <= shadow_of (V + 16))).
    { clear - VR2 VI. unfold shadow_of, nshz, SHB, HIGHMEM_LO in *. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    destruct SHV as [SHV1 SHV2].
    unfold SHB, HIGHMEM_LO in HSP, SHW2, VR2, SHV1.
    pose proof (munch_refl [(SP + 264, SP + 272)] m) as MUs.
     
    zstep. zstep. zstep. zstep. zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mk _) =>
      assert (SZ16k : shz psegsAUS mk (V + 16) 632)
        by (apply shz0_shz; [lia| lia|]; eapply shz0_munchL6; [exact SZ16| exact MUs|]; cbn [disjoint_from]; repeat split; lia);
      assert (SZSk : stk_shz0 psegsAUS mk SP 4096)
        by (unfold stk_shz0 in *; eapply shz0_munchL6; [exact SZS| exact MUs|]; cbn [disjoint_from]; repeat split; lia);
      assert (RTk : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA mk)
        by (eapply rt_cellsA_munchL6; [exact RT| exact MUs| exact WM|]; intros x Hx; cbn [outside]; repeat split; try exact I; lia);
      assert (MAPk : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped mk (SP - 4096) 4096)
        by (intros x Hx; rewrite MUs; [apply MAPS; exact Hx| cbn [outside]; repeat split; try exact I; lia]);
      assert (AW16k : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win mk (V + 16) 632)
        by (destruct AWV as (A1 & A2 & RLO & RHI & A3 & A4 & A5 & A6 & A7); split; [exact A1|]; split; [exact A2|];
            exists RLO, RHI; repeat (split; [assumption|]);
            change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in *; unfold shw in *;
            eapply wr_at_transport; [exact A7| exact WM])
    end.
    clear MUs SZ16 SZS MAPS AWV.
    call (memset0SAU_spec RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc _ SP (V + 16) 632 j1).
    all: lazymatch goal with
         | |- _ = _ => reflexivity
         | |- 0 < _ -> shz _ _ _ _ /\ _ => intros _; split; [exact SZ16k| exact AW16k]
         | |- 0 < _ -> _ => intros _; exact WSV
         | |- rw_cells _ _ _ _ => exact V1
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA _ => exact RTk
         | |- mem_inv _ _ => eassumption
         | |- stk_shz0 _ _ _ _ => exact SZSk
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped _ _ _ => exact MAPk
         | |- rng _ _ _ => first [exact RIMG| exact RSTK| eapply rng_sub; [exact RV| lia| lia]]
         | |- evtF _ _ _ _ => idtac
         | |- ?G => first [ (unfold HIGHMEM_LO; lia) | lia | (idtac "UNSOLVED" G; fail 1) ]
         end.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => rename mm into m1 end.
     
    assert (VZ : VAT psegsAUS m1 V (vzero_tail (zjunkSAU (firstn 8 j0)) (zjunkSAU (skipn 8 j0)) (repeat (Z_to_bv 8 0) 64))).
    { apply vzero_recastSAU. apply (proj2 (Startup_kit.rw_cells_app psegsAUS m1 V [CB 16 j0] [CB 632 (repeat (Z_to_bv 8 0) 632)])).
      split; [exact V0|]. cbn [cells_size csize Nat.add]. replace (V + Z.of_nat 16) with (V + 16) by lia. exact PC. }
    clear V0 PC. unfold vzero_tail in VZ. vat_open VZ.
    pose proof (munch_refl [(V, V + 648)] m1) as MUv.
    

    do 5 zstep. do 5 zstep. do 5 zstep. do 4 zstep.
     
    zstep.
    eapply evtF_cut; [eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefF.A_aef_count_spec RNG); [exact AEF| lia| exact RIMG]|].
    cbv beta. intros ms' ->.
    lazymatch goal with |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?k)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 k)) with (Z_to_bv 64 k) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
     
    zstep. zstep. zstep. zstep. zstep.
     
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mk _) =>
      assert (SZIk2 : shz psegsAUS mk AddrAUS.d_ihdr 48)
        by (apply shz0_shz; [lia| lia|]; eapply shz0_munchL6; [exact SZI| exact MU|];
            let v := eval vm_compute in (shadow_of AddrAUS.d_ihdr) in change (shadow_of AddrAUS.d_ihdr) with v;
            let w := eval vm_compute in (Z.of_nat (nshz AddrAUS.d_ihdr 48)) in change (Z.of_nat (nshz AddrAUS.d_ihdr 48)) with w;
            cbn [disjoint_from]; repeat split; lia);
      assert (SZSk2 : stk_shz0 psegsAUS mk SP 4096)
        by (unfold stk_shz0 in *; eapply shz0_munchL6; [exact PC0| exact MUv|]; cbn [disjoint_from]; repeat split; lia);
      assert (RTk2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA mk)
        by (eapply rt_cellsA_munchL6; [exact RT| exact MU2| exact WM|]; intros xx Hx; cbn [outside]; repeat split; try exact I; lia);
      assert (MAPk2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped mk (SP - 4096) 4096)
        by (intros xx Hx; rewrite MUv; [apply POST; exact Hx| cbn [outside]; repeat split; try exact I; lia]);
      assert (AWIk2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win mk AddrAUS.d_ihdr 48)
        by (destruct AWI as (A1 & A2 & RLO & RHI & A3 & A4 & A5 & A6 & A7); split; [exact A1|]; split; [exact A2|];
            exists RLO, RHI; repeat (split; [assumption|]);
            change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in *; unfold shw in *;
            eapply wr_at_transport; [exact A7| exact WM])
    end.
    clear SZ16k SZSk RTk MAPk AW16k MUv MU2 PC0 POST.
    call (memset0SAU_spec RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ FR fc _ SP AddrAUS.d_ihdr 48 ih).
    all: lazymatch goal with
         | |- _ = _ => reflexivity
         | |- 0 < _ -> shz _ _ _ _ /\ _ => intros _; split; [exact SZIk2| exact AWIk2]
         | |- 0 < _ -> _ => intros _; exact WSI
         | |- rw_cells _ _ _ _ => exact IHC
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA _ => exact RTk2
         | |- mem_inv _ _ => eassumption
         | |- stk_shz0 _ _ _ _ => exact SZSk2
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped _ _ _ => exact MAPk2
         | |- rng _ _ _ => first [exact RIMG| exact RSTK| eapply rng_sub; [exact RIMG| lia| lia]]
         | |- evtF _ _ _ _ => idtac
         | |- ?G => first [ (unfold HIGHMEM_LO; lia) | lia | (idtac "UNSOLVED" G; fail 1) ]
         end.
     
    zstep. zstep. zstep.
    eapply K; try eassumption.
    all: first [ (unfold fresh_vmcSAU; vat_close; exact VZ)
               | lazymatch goal with |- rw_cells _ _ ?A [CB _ (repeat _ _)] =>
                   match goal with H : rw_cells _ _ A [CB _ (repeat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemFill.ms_bb 0) _)] |- _ =>
                     exact H end end
               | (cbn [slotsSAU_cells slotsSAU_list firstn skipn map]; rewrite ?EVPC, ?EIH; eassumption) ].
  Qed.

   
  

   
  Definition SAU_TR_RRESET_L6 : Z := (addr! (AddrAUS.f_target_run + 0x480)).    

  

  Lemma tsr_atSAU : TrampSysStmt2SAU.tramp_sysm_resetSAU_stmt ->
    forall (RNG : footprint) (SPF lo : Z)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (sy : SysState.sysS),
    HIGHMEM_LO + 4112 <= SPF -> SPF <= 2 ^ 47 -> SPF mod 16 = 0 ->
    AddrAUS.img_hi <= lo -> lo <= SPF - 4112 -> 164 <= bv_unsigned tp ->
    TrampSysStmtSAU.sys_cells m sy -> stk psegsAUS m lo SPF -> mem_inv psegsAUS m ->
    stk_shz0 psegsAUS m SPF 4112 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots m ->
    TrampSysStmt2SAU.sys_asanA m RNG ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG lo (SPF - lo) ->
    evtF psegsAUS RNG
      (fun ms' => exists (r : Z) (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : word -> option byte),
         ms' = MS (mkR ra (Z_to_bv 64 SPF) gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 r) a1' a2' a3' a4' a5' a6' a7'
                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                  F (ret_pc ra) fc None m' (seg_rom psegsAUS)
         /\ munch [(SPF - 4112, SPF); (AddrAUS.d_fabsent - 1054208, AddrAUS.d_fabsent + 1624);
                   (shadow_of (SPF - 4112), shadow_of (SPF - 4112) + Z.of_nat (nshz (SPF - 4112) 4112))] m m'
         /\ wmono psegsAUS m m' /\ mem_inv psegsAUS m' /\ stk psegsAUS m' lo SPF /\ stk_shz0 psegsAUS m' SPF 4112
         /\ TrampSysStmtSAU.sys_cells m' (SysState.sysm_reset sy))
      (MS (mkR ra (Z_to_bv 64 SPF) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_tramp_sysm_reset) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RESET. intros until sy. intros HSP S47 S16 LOI LOS TP SC ST MI SZS RT RIS SAS RIMG RLO.
    unfold HIGHMEM_LO in HSP.
    assert (US : bv_unsigned (Z_to_bv 64 SPF) = SPF) by (apply unsigned_lit; lia).
    eapply evtF_mono.
    - eapply (RESET RNG ra (Z_to_bv 64 SPF) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc m sy lo).
      + unfold TrampSysStmt.sys_pre, TrampSysStmt2SAU.RESET_DEPTH_A, TrampSysStmt2SAU.SYS_ICPT_STK,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK. rewrite US.
        split; [exact SC|]. split; [exact ST|]. split; [lia|]. split; [exact MI|].
        split; [left; unfold TrampSysStmt.SYS_END; lia| exact TP].
      + unfold TrampSysStmt2SAU.sys_icpt_preA, TrampSysStmt2SAU.RESET_DEPTH_A, TrampSysStmt2SAU.SYS_ICPT_STK,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK. rewrite US.
        split; [exact LOI|]. split; [unfold HIGHMEM_LO; lia|]. split; [lia|]. split; [exact S16|].
        split; [exact SZS|]. split; [exact RT|]. split; [exact RIS| exact SAS].
      + exact RIMG.
      + rewrite US. exact RLO.
    - cbv beta. intros ms' (r & PO).
      unfold TrampSysStmt2SAU.sys_postA, TrampSysStmt2SAU.stk_shadow_ivlA, TrampSysStmt2SAU.RESET_DEPTH_A,
        TrampSysStmt2SAU.SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in PO.
      destruct PO as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' &
                      E & MU & WM & MI' & ST' & SZ' & SC').
      rewrite US in MU, ST', SZ'. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in MU. cbn [app] in MU.
      exists r, t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
      split; [exact E|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI'|].
      split; [exact ST'|]. split; [exact SZ'| exact SC'].
  Qed.

  

  Lemma tr_RresetSAU : TrampSysStmt2SAU.tramp_sysm_resetSAU_stmt ->
    forall (RNG : footprint) (Q : machine_state -> Prop) (SP GP SPE V FB lo : Z) (c : vmc)
      (sy : SysState.sysS) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x20 x22 x24 x28 x29 x30 x31 : word),
    HIGHMEM_LO + 4112 <= SP -> SP + 448 <= 2^47 -> SP mod 16 = 0 ->
    AddrAUS.img_hi <= lo -> lo <= SP - 4112 ->
    AddrAUS.img_hi <= V -> V + 648 <= SP - 4112 -> amem_rng V 656 -> rng RNG V 648 -> VAT psegsAUS m V c -> vmc_wf c ->
    TrampSysStmtSAU.sys_cells m sy -> stk psegsAUS m lo SP -> mem_inv psegsAUS m ->
    stk_shz0 psegsAUS m SP 4112 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots m ->
    TrampSysStmt2SAU.sys_asanA m RNG ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG lo (SP - lo) ->
    (forall (m' : word -> option byte) (y5 y6 y7 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
       VAT psegsAUS m' V c ->
       munch [(SP - 4112, SP); (AddrAUS.d_fabsent - 1054208, AddrAUS.d_fabsent + 1624);
              (shadow_of (SP - 4112), shadow_of (SP - 4112) + Z.of_nat (nshz (SP - 4112) 4112))] m m' ->
       wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo SP -> stk_shz0 psegsAUS m' SP 4112 ->
       TrampSysStmtSAU.sys_cells m' (SysState.sysm_reset sy) ->
       evtF psegsAUS RNG Q
         (MS (lregs0SAU SP GP SPE V FB (Z_to_bv 64 SAU_TR_RRESET_L6) y5 y6 y7 (Z_to_bv 64 (mv_prog_len c))
                        (Z_to_bv 64 (mv_pc c)) y12 y13 y14 y15 y16 y17 x20 x22 x24 y28 y29 y30 y31)
             F (Z_to_bv 64 (if mv_pc c <? mv_prog_len c then SAU_LOOP_HEAD else SAU_TD_HEAD)) fc None m'
             (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (lregs0SAU SP GP SPE V FB (Z_to_bv 64 SAU_TR_RRESET_L6) x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17
                                       x20 x22 x24 x28 x29 x30 x31)
                            F (Z_to_bv 64 SAU_SYSM_RESET) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RESET. intros until x31.
    intros HSP S1B S16 LOI LOS VI VSP AV RV V0 WFC SC ST MI SZS RT RIS SAS RIMG RLO K.
    unfold lregs0SAU in *. unfold SAU_SYSM_RESET in *.
    assert (TP : 164 <= bv_unsigned (Z_to_bv 64 RATP_A)) by (intro HX; vm_compute in HX; discriminate HX).
    pose proof (wf_prog_len c WFC) as R1. pose proof (wf_pc c WFC) as R2. unfold zu64 in R1, R2.
    pose proof (munch_refl [(SP - 4112, SP); (AddrAUS.d_fabsent - 1054208, AddrAUS.d_fabsent + 1624);
                            (shadow_of (SP - 4112), shadow_of (SP - 4112) + Z.of_nat (nshz (SP - 4112) 4112))] m) as MU.
    pose proof (wmono_refl psegsAUS m) as WM.
    assert (SHW : shadow_of HIGHMEM_LO <= shadow_of (SP - 4112)
                  /\ shadow_of (SP - 4112) + Z.of_nat (nshz (SP - 4112) 4112) <= HIGHMEM_LO).
    { unfold shadow_of, nshz, SHB, HIGHMEM_LO in *. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia. }
    let s := eval vm_compute in (shadow_of HIGHMEM_LO) in change (shadow_of HIGHMEM_LO) with s in SHW.
    unfold HIGHMEM_LO in SHW, HSP. destruct SHW as [SHW1 SHW2].
    assert (VR2 : V + 656 <= SHB \/ HIGHMEM_LO <= V /\ V + 656 <= 2 ^ 47)
      by (clear - AV; unfold amem_rng in AV; destruct AV as [AV|AV]; [left| right]; lia).
    unfold SHB, HIGHMEM_LO in VR2. clear AV.
    unfold SAU_TR_RRESET_L6 in *.
    vat_open V0.
    call (tsr_atSAU RESET RNG SP lo _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc _ sy).
    all: lazymatch goal with
         | |- evtF _ _ _ _ => idtac
         | |- TrampSysStmtSAU.sys_cells _ _ => exact SC
         | |- stk _ _ _ _ => exact ST
         | |- mem_inv _ _ => exact MI
         | |- stk_shz0 _ _ _ _ => exact SZS
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA _ => exact RT
         | |- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots _ => exact RIS
         | |- TrampSysStmt2SAU.sys_asanA _ _ => exact SAS
         | |- rng _ AddrAUS.img_lo _ => exact RIMG
         | |- rng _ _ _ => exact RLO
         | |- ?G => first [ exact TP | (unfold HIGHMEM_LO; lia) | lia | (idtac "UNSOLVED" G; fail 1) ]
         end.
     
    zstep. zstep. zstep.
    unfold SAU_LOOP_HEAD, SAU_TD_HEAD in K.
    destruct (Z.ltb_spec (mv_pc c) (mv_prog_len c)) as [LT|GE].
    - brF_f Br. clear Br. try (rewrite (proj2 (Z.ltb_lt _ _) LT) in K).
      eapply K; try eassumption; first [ (vat_close; exact V0) | eassumption ].
    - brF_t Br. clear Br. try (rewrite (proj2 (Z.ltb_ge _ _) GE) in K).
      eapply K; try eassumption; first [ (vat_close; exact V0) | eassumption ].
  Qed.
End TrR.
