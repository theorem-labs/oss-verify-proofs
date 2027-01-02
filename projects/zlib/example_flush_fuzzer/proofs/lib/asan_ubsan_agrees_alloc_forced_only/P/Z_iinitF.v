(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)

(* Modified by Theorem Labs, 2026-12. Use the shared stream postcondition. *)
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.Contracts.Stream Require Private Buffers.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.Contracts.Framework Require Spatial.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr Ceiling.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Stdio Prog ZTarget Target ZApi ZHarness ZInst.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.MallocP Require Import RMalloc_iface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd Layout Drv_kit F_fwrite Z_kit Zlib_iface Zh_kit Z_img Startup_glue.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_dinit_kit Z_irep Z_ikit Z_iinit_kit Z_ireset2 Z_iinit Z_irepF.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require F_memset.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState RefInflateSafeTY RefInflateInit1 RefInflateInit_run ZApiInst ZTaintI.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import RefInflateEqS RefInflateEqU ZSyncRel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Transparent the_zapi.

(* the init relation: compress's IREL_init, widened (UWS -> UWSF) and with the two request fields equal *)
Lemma ICALLF_init : forall g, ICALLF (iinit_of g) (iz_s zi_init).
Proof.
  intros g. pose proof (IREL_init g) as H. unfold IREL, ICALL in H. destruct H as (H1 & H2 & H3 & H4).
  unfold ICALLF. split; [exact H1|]. split.
  { destruct H2 as (W & G & F). split; [first [exact W| left; exact W]| split; [exact G| exact F]]. }
  split; [exact H3|]. split; [exact H4|].
  unfold zi_init. cbn [iz_s]. rewrite is0_of. split; reflexivity.
Qed.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

(* copied from P/Z_iinit.v (section-local there) *)
Local Ltac ired14 := cbn [w_s w_c w_r is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk is_reqwrap is_reqbits ic_input ic_next_in ic_avail_in ic_outbuf ic_next_out ic_avail_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax iset_check iset_total iset_head iset_wbits iset_wsize iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits iset_length iset_offset iset_extra iset_lencode iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen iset_ndist iset_have iset_next iset_lens iset_work iset_codes iset_sane iset_back iset_was iset_self_blk iset_reqwrap iset_reqbits icset_input icset_next_in icset_avail_in icset_outbuf icset_next_out icset_avail_out icset_total_in icset_total_out icset_adler icset_data_type icset_msg irset_next irset_have irset_put irset_left irset_hold irset_bits irset_in irset_out irset_ret wset_s wset_c wset_r].

Ltac iinit_red :=
  unfold iinit_of, ireset_s, s_pre, is_of_oracle, lay_ref;
  cbn [lay_mode lay_last lay_wrap lay_havedict lay_flags lay_dmax lay_check lay_total lay_head lay_wbits lay_wsize lay_whave lay_wnext lay_window lay_hold lay_bits
       lay_length lay_offset lay_extra lay_lencode lay_distcode lay_lenbits lay_distbits lay_ncode lay_nlen lay_ndist lay_have lay_next lay_lens lay_work lay_codes
       lay_sane lay_back lay_was il_S il_As il_Aw il_NI il_NO win_addr cp_addr];
  ired14; change (ir2_wrap MAX_WBITS) with 5; change (ir2_wb MAX_WBITS) with 15.

(* PATIqF of the init state (compress's PATIq proof at l.488 of Z_iinit, plus the wrap disjunct and the two
   request fields) *)
Lemma PATIqF_init : forall g, PATIqF (iinit_of g).
Proof.
  intros g. unfold PATIqF. iinit_red. split; [left; reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [right; split; [reflexivity| left; reflexivity]|]. split; [unfold HEAD, FLAGS, HCRC; lia|]. split; [left; reflexivity|]. split; [left; reflexivity|].
  split; [intros i Hi; unfold arr_make in Hi; rewrite arr_len_init in Hi; lia|]. split; reflexivity.
Qed.

Section INIT.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis HFRAME : RHEAP_frame_stmt.
  Hypothesis HBR : RHEAP_block_range_stmt.
  Hypothesis HND : RHEAP_blocks_nodup_stmt.
  Hypothesis HBD : RHEAP_blocks_disjoint_stmt.
  Variable R : zreps.
  Hypothesis ER : zr_i R = zr_i_defF.

  Theorem inflateInit_ok_defF : inflateInit_stmt R.
  Proof.
    unfold inflateInit_stmt. intros until canary. intros ENV ZS SIF LOSP SP16 FRM0 -> -> ->.
    change (lib_malloc lops (z_isize the_zapi)) with (raw_malloc 7176).
    pose proof ENV as E0. unfold lx_env in E0. destruct E0 as (HP & LXS & ZLS & SEW & SSP & AUX & SPB & B63 & STK & LOC & LOG & ERR & TP & MI).
    destruct SIF as (SF1 & SF2 & SF3). unfold ZS_SIZEOF in SF2. unfold Z_INFLATEINIT_STACK, RMALLOC_STACK in LOSP. unfold GLOBALS_TOP in LOG.
    pose proof alloc_ceiling_range as CR.
    eapply implM_evt; [exact (iinit_to_malloc S lo ni ai ti no ao to p1 p2 jmsg jstate jrest ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                               STK ltac:(lia) ltac:(lia) ZS SF1 ltac:(lia) MI)|].
    intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & FR & STK1 & ZS1 & MU1 & WM1 & MI1).
    assert (E32 : bv_unsigned (wz (bv_unsigned sp + -32)) = bv_unsigned sp + -32) by (apply unsigned_lit; lia).
    assert (ENV1 : lx_env m1 s [] LB (wz (bv_unsigned sp + -32)) tp B lo errv canary).
    { eapply (lx_env_munch [(lo, bv_unsigned sp); (S, S + 112)] m m1 s [] LB sp (wz (bv_unsigned sp + -32)) tp B lo errv canary HFRAME ENV MU1 WM1 MI1);
        [rewrite E32; exact STK1| rewrite E32; lia| |].
      - constructor; [|constructor; [|constructor]]; unfold rclient_write_ok; cbn [fst snd]; left; lia.
      - intros a Ha. cbn [outside]. repeat split; lia. }
    pose proof ENV1 as E1. unfold lx_env in E1. destruct E1 as (HP1 & _ & _ & _ & _ & AUX1 & SPB1 & _ & ST1 & LOC1 & _ & ERR1 & TP1 & _).
    eapply implM_post_evt''.
    { eapply (MALLOC (wz PC_II_RET) (wz (bv_unsigned sp + -32)) gp tp t0' t1' t2' _ _ (wz 7176) a1' a2' a3' a4' a5' a6' a7' _ _ _ _ _ _ _ _ _ _ t3' t4' t5' t6' F fc m1 s LB 7176 lo B errv);
        [exact HP1| exact AUX1| exact SPB1| exact ST1| exact LOC1| rewrite E32; unfold RMALLOC_STACK; lia| exact ERR1| exact MI1| exact TP1| reflexivity| lia]. }
    intros r st' ms2 PO.
    destruct PO as (t0'' & t1'' & t2'' & a0'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & m2 & errv2 & -> & MI2 & STK2 & ERR2 & AUX2 & HPR & EFA & ESO & HR).
    rewrite E32 in STK2, HPR.
    replace (ret_pc (wz PC_II_RET)) with (wz PC_II_RET) by (symmetry; apply ret_pc_even; [unfold PC_II_RET; lia| reflexivity]).
    assert (HPRc : rheap_pres LB (bv_unsigned (wz (bv_unsigned sp + -32))) m1 m2) by (rewrite E32; exact HPR).
    (* [comment removed for export] *)
    assert (AGC : forall A0 n, bv_unsigned sp + -32 <= A0 -> 0 <= n -> A0 + n <= 2^64 -> Z_dview.agree_on A0 (A0 + n) m1 m2).
    { intros A0 n H1 H2 H3 a Ha. apply HPR; [lia|]. left. lia. }
    apply (Z_dview.rw_cells_agree m1 m2) in FR; [|apply AGC; cbn [cells_size csize Nat.add]; lia].
    apply (Z_dview.rw_cells_agree m1 m2) in ZS1; [|apply AGC; unfold zs_pub; cbn [app cells_size csize Nat.add]; lia].
    (* [comment removed for export] *)
    assert (BLB : forall b, In b LB -> blk_addr b + blk_size b <= lo /\ 0 < blk_addr b).
    { intros b Hb. pose proof (HBR _ _ _ b HP Hb) as (Q1 & Q2 & Q3 & Q4 & Q5). lia. }
    assert (PRES1 : lx_pres LB (bv_unsigned sp) [(S, S + ZS_SIZEOF)] m m1).
    { apply (lx_pres_of_munch LB (bv_unsigned sp) _ [(lo, bv_unsigned sp); (S, S + 112)] m m1 MU1 WM1).
      intros a (NX & HC). cbn [rin_ivs fst snd] in NX. unfold ZS_SIZEOF in NX. cbn [outside].
      destruct HC as [H|[(b & Hb & Hr)|[H _]]]; [| pose proof (BLB _ Hb)|]; repeat split; lia. }
    assert (PRES2 : lx_pres LB (bv_unsigned sp) [(S, S + ZS_SIZEOF)] m1 m2).
    { apply lx_pres_of_heap_pres. eapply rheap_pres_weaken; [exact HPR| lia| auto]. }
    destruct r as [p|].
    - (* [comment removed for export] *)
      destruct HR as (A & junk & -> & RBR & HP2 & WJ & _).
      destruct RBR as (RB1 & RB2 & RB3 & RB4 & RB5).
      assert (BOK : blk_ok A 7176) by (unfold blk_ok; repeat split; try assumption; lia).
      assert (A1 : A + 7176 <= lo) by lia.
      assert (SEPB : forall b, In b LB -> blk_addr b + blk_size b <= A \/ A + 7176 <= blk_addr b).
      { intros b Hb. pose proof (heap_sep st' [(p, A, 7176)] LB m2 (p, A, 7176) b HND HBD HP2 (or_introl eq_refl) Hb) as X. cbn [blk_addr blk_size fst snd] in X. lia. }
      assert (ENV2 : lx_env m2 st' [(p, A, 7176)] LB (wz (bv_unsigned sp + -32)) tp B lo errv2 canary).
      { apply (lx_env_heap m1 m2 s st' [] [(p, A, 7176)] LB (wz (bv_unsigned sp + -32)) tp B lo errv errv2 canary ENV1 HPRc HP2 MI2); [rewrite E32; exact STK2| exact ERR2| exact AUX2]. }
      assert (LJ' : length junk = Z.to_nat 7176) by exact (proj1 (proj1 (proj1 WJ))).
      (* 1.4: inflateInit_ zeroes the state past byte 8 and calls inflateReset (iinit_block14); the model state is read
         from jkz = the block's first 8 junk bytes followed by zeros *)
      eapply evt_mono; [exact (iinit_block14 S A lo ni ai ti no ao to p1 p2 jstate jrest junk ra sp gp tp t0'' t1'' t2'' s0 a1'' a2'' a3'' a4'' a5'' a6'' a7'' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                                  t3'' t4'' t5'' t6'' s1 F fc m2 FR STK2 ltac:(lia) ltac:(lia) ZS1 WJ SF1 ltac:(lia) RB1 A1 MI2)|].
      clear WJ.
      intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU' & WM' & MI' & STK' & ZS' & GA' & GT' & ZL & ZW & ZC).
      remember (sub junk (Z.to_nat 0) (Z.to_nat 8) ++ repeat (Z_to_bv 8 0) (Z.to_nat 7168)) as jkz eqn:Ejkz.
      assert (HZz : forall k, 8 <= Z.of_nat k < 7176 -> nth k jkz (Z_to_bv 8 0) = Z_to_bv 8 0).
      { intros k Hk. subst jkz. rewrite app_nth2.
        - apply nth_repeat.
        - rewrite sub_length; [lia| rewrite LJ'; lia]. }
      pose proof (iinit_IST14 m' S A 0 0 jkz HZz GA' GT' ZL ZW ZC BOK) as HIST.
      apply rw_cells_app in ZS'. destruct ZS' as [ZPUB ZPRIV]. unfold zs_pub in ZPRIV. cbn [cells_size csize Nat.add] in ZPRIV.
      unfold inflateInit_post. exists u0, u1, u2, (wz 0), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F, fc, m'.
      split; [reflexivity|]. exists A. change (Zlib_iface.iblocks None 0 p A) with [(p, A, 7176)].
      split; [|split; [|split]].
      + unfold lx_post_env. split.
        { exists errv2. eapply (lx_env_munch _ m2 m' st' [(p, A, 7176)] LB (wz (bv_unsigned sp + -32)) sp tp B lo errv2 canary HFRAME ENV2 MU' WM' MI' STK'); [lia| |].
          - constructor; [|constructor; [|constructor; [|constructor]]]; unfold rclient_write_ok; cbn [fst snd].
            + left; lia.
            + left; lia.
            + right; right. exists (p, A, 7176). split; [left; reflexivity|]. cbn [blk_addr blk_size fst snd]. lia.
          - intros a Ha. cbn [outside]. repeat split; lia. }
        split; [exact FRM0|]. split; [|split; assumption].
        eapply lx_pres_trans; [exact PRES1|]. eapply lx_pres_trans; [exact PRES2|].
        apply (lx_pres_of_munch LB (bv_unsigned sp) _ _ m2 m' MU' WM').
        intros a (NX & HC). cbn [rin_ivs fst snd] in NX. unfold ZS_SIZEOF in NX. cbn [outside].
        destruct HC as [H|[(b & Hb & Hr)|[H _]]]; [| pose proof (BLB _ Hb); pose proof (SEPB _ Hb)|]; repeat split; lia.
      + unfold wint, Z_OK. reflexivity.
      + exact ZPUB.
      + cbv beta iota delta [Buffers.start Spatial.holds Private.direct Private.shadow].
        rewrite ER. destruct zi_init_z as (EMSG & EADL & _ & _).
        exists (iinit_of (orc jkz)), (Z_irep.mkIL S A 0 0 0), None, p. cbn [il_S il_As il_Aw].
        split; [reflexivity|]. split; [reflexivity|]. split; [split; intros _; reflexivity|].
        split; [split; [|exact HIST]|].
        { (* [1.4: inflateReset stores data_type = 0; its pad and reserved stay the strm's junk] *)
          pose proof (proj1 (proj1 ZPRIV)) as WF. cbn [cells_wf cell_wf] in WF. destruct WF as (_ & _ & _ & _ & _ & _ & L1 & _ & L2 & _).
          destruct (le8_of_bytes (firstn 8 (skipn 8 (skipn 4 (skipn 4 jrest))))) as (zrs & _ & Ers); [exact L2|].
          exists (wz 0), (firstn 4 (skipn 4 jrest)), (wz zrs). cbn [il_S].
          eapply rw_cells_recast; [exact ZPRIV| |].
          - unfold izs_priv_cells. cbn [cells_wf cell_wf]. repeat split. exact L1.
          - unfold izs_priv_cells. cbn [cells_bytes cbytes il_As]. rewrite EMSG, EADL. change (imsg_ptr MSG_NULL) with 0.
            rewrite Ers. reflexivity. }
        change (i_init the_zapi) with zi_init.
        split; [exact (ICALLF_init (orc jkz))|]. split.
        { unfold ATY. iinit_red. split; [apply ty16_init|]. split; [apply ty16_init| apply ty32_init]. }
        first [ exact (PATIqF_init (orc jkz))
              | split; [exact (PATIqF_init (orc jkz))| split; [lia| intros NW; exfalso; apply NW; reflexivity]] ].
    - (* [comment removed for export] *)
      destruct HR as (-> & HP2).
      assert (ENV2 : lx_env m2 st' [] LB (wz (bv_unsigned sp + -32)) tp B lo errv2 canary).
      { apply (lx_env_heap m1 m2 s st' [] [] LB (wz (bv_unsigned sp + -32)) tp B lo errv errv2 canary ENV1 HPRc HP2 MI2); [rewrite E32; exact STK2| exact ERR2| exact AUX2]. }
      eapply evt_mono; [exact (iinit_null lo ra sp gp tp t0'' t1'' t2'' s0 a1'' a2'' a3'' a4'' a5'' a6'' a7'' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3'' t4'' t5'' t6'' s1 (wz S) F fc m2
                                  FR STK2 ltac:(lia) ltac:(lia) ltac:(lia) MI2)|].
      intros ms' (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m' & -> & MU' & WM' & MI' & STK').
      unfold inflateInit_post. exists u0, u1, u2, (wz (-4)), b1, b2, b3, b4, b5, b6, b7, u3, u4, u5, u6, F, fc, m'.
      split; [reflexivity|]. split; [|split].
      + unfold lx_post_env. split.
        { exists errv2. eapply (lx_env_munch [(lo, bv_unsigned sp)] m2 m' st' [] LB (wz (bv_unsigned sp + -32)) sp tp B lo errv2 canary HFRAME ENV2 MU' WM' MI' STK'); [lia| |].
          - constructor; [|constructor]. unfold rclient_write_ok; cbn [fst snd]; left; lia.
          - intros a Ha. cbn [outside]. repeat split; lia. }
        split; [exact FRM0|]. split; [|split; assumption].
        eapply lx_pres_trans; [exact PRES1|]. eapply lx_pres_trans; [exact PRES2|].
        apply (lx_pres_of_munch LB (bv_unsigned sp) _ [(lo, bv_unsigned sp)] m2 m' MU' WM').
        intros a (NX & HC). cbn [outside].
        destruct HC as [H|[(b & Hb & Hr)|[H _]]]; [| pose proof (BLB _ Hb)|]; repeat split; lia.
      + unfold wint, Z_MEM_ERROR. apply Z_to_bv_eqm. rewrite Z.mod_mod by lia. reflexivity.
      + apply (rw_cells_transport psegs [(lo, bv_unsigned sp)] m2 m') in ZS1; [| exact MU'| exact WM'| unfold zs_pub; cbn [app cells_size csize Nat.add disjoint_from]; split; [lia| exact I]].
        destruct (rw_cells_forget psegs m' _ _ ZS1) as (j & Hj). exists j. exact Hj.
  Qed.
End INIT.
End WithCeiling0.
