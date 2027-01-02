(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzPrintf_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt GzCallP GzWriteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzDpostSeqP StdioFiles GzVprintfS GzPrintfSw ZliftSTailP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_pop_arg F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_model2 Printf_ref2s.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.
#[local] Ltac zs_idioms ::=
  match goal with
  | |- context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) by (first [lia | zrange_nonneg])
  end.
#[local] Ltac zs_idioms_in H ::=
  match type of H with
  | context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) in H by (first [lia | zrange_nonneg])
  end.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma gzp_to_vprintf_machine : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) (P : machine_state -> Prop),
  stk psegsS m lo (bv_unsigned sp) -> 0 <= lo -> lo + 64 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 ->
  bv_unsigned sp mod 16 = 0 -> mem_inv psegsS m ->
  (forall (va : word) (m1 : mem), bv_unsigned va = bv_unsigned sp - 48 ->
     munch [(bv_unsigned sp - 64, bv_unsigned sp)] m m1 -> wmono psegsS m m1 ->
     mem_inv psegsS m1 -> stk psegsS m1 lo (bv_unsigned sp - 64) ->
     rw_cells psegsS m1 (bv_unsigned sp - 64) [C8 va; C8 ra; C8 a2; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7] ->
     P (MS (mkR (Z_to_bv 64 (AddrPS.f_gzprintf + 0x2c)) (Z_to_bv 64 (bv_unsigned sp - 64)) gp tp t0 t1 t2 s0 s1
                a0 a1 va a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrPS.f_gzvprintf) fc None m1 (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 AddrPS.f_gzprintf) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros ST LO0 LOSP SPHI SP16 MI HP.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  zstep. carve_frame 64%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  apply evt_done. eapply HP; [ | exact MU | exact WM | exact MI | exact ST | exact FR].
  rewrite unsigned_lit; [lia |].
  pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R. lia.
Qed.

 
Lemma gzp_ret_machine : forall (rac sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (va x2 x3 x4 x5 x6 x7 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z) (P : machine_state -> Prop),
  rw_cells psegsS m (bv_unsigned sp - 64) [C8 va; C8 rac; C8 x2; C8 x3; C8 x4; C8 x5; C8 x6; C8 x7] ->
  stk psegsS m lo (bv_unsigned sp - 64) -> 0 <= lo -> lo + 64 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 ->
  bv_unsigned sp mod 16 = 0 -> mem_inv psegsS m ->
  (stk psegsS m lo (bv_unsigned sp) ->
     P (MS (mkR rac sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (ret_pc rac) fc None m (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR (Z_to_bv 64 (AddrPS.f_gzprintf + 0x2c)) (Z_to_bv 64 (bv_unsigned sp - 64)) gp tp t0 t1 t2 s0 s1
                     a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (ret_pc (Z_to_bv 64 (AddrPS.f_gzprintf + 0x2c))) fc None m (seg_rom psegsS)).
Proof.
  intros until P. intros FR ST LO0 LOSP SPHI SP16 MI HP.
  replace (ret_pc (Z_to_bv 64 (AddrPS.f_gzprintf + 0x2c))) with (Z_to_bv 64 (AddrPS.f_gzprintf + 0x2c))
    by (symmetry; apply ret_pc_even; [lia | reflexivity]).
  zstep. zstep.
  release_frame FR ST (bv_unsigned sp).
  zstep. apply evt_done.
  replace (Z_to_bv 64 (bv_unsigned sp - 64 + 64)) with sp
    by (apply bv_eq; rewrite unsigned_lit; [lia | pose proof (bv_unsigned_in_range 64 sp) as R;
        unfold bv_modulus in R; change (2 ^ Z.of_N 64)%Z with (2^64)%Z in R; lia]).
  apply HP. exact ST.
Qed.

 
Lemma gzp_disj_of_pts : forall lo hi a n, lo < hi -> 0 < n -> (forall x, a <= x < a + n -> ~ (lo <= x < hi)) ->
  a + n <= lo \/ hi <= a.
Proof.
  intros lo hi a n LH N0 H. destruct (Z_lt_le_dec a lo) as [A|A].
  - left. destruct (Z_le_gt_dec (a + n) lo) as [B|B]; [exact B|]. exfalso. apply (H lo); lia.
  - right. destruct (Z_le_gt_dec hi a) as [B|B]; [exact B|]. exfalso. apply (H a); lia.
Qed.

 
Lemma gzp_whinv_frame : GZ_WHINV_FRAME psegsS (gz_whinv psegsS).
Proof.
  unfold GZ_WHINV_FRAME, GZ_HINV_FRAME.
  intros m m' L L' p g [Hw H136] WM HL HA. split; [exact Hw|]. intros Hs.
  destruct (H136 Hs) as (b & s & k & Hin & Hk & C). exists b, s, k. split; [exact Hin|].
  split.
  - rewrite HL; [exact Hk|]. change (gz_blks g) with (gz_self g :: gz_owned g). right. exact (in_owned_in g b s Hin).
  - apply (rw_cells_agree psegsS m m' _ _ C WM). intros a Ha. apply HA. left. cbn [cells_size csize c8] in Ha. lia.
Qed.

Section GzPrintfPf.
  Context {rc : runConstT}.
   
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable str_out : Z -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> gzst -> Prop.
  Variable GZERROR_STACK_S : Z.
  #[local] Abbreviation Lof d LBL := (bmapS (DState.d_blocks d) LBL).

  Hypothesis RHF : GZ_RHEAP_FRAME psegsS RHEAP.
  Hypothesis RHB : GZ_RHEAP_BELOW RHEAP.
  Hypothesis RPS : GZ_RPRES_STK psegsS rpresS.
  Hypothesis RXF : GZ_RAUXV_FRAME psegsS rauxv_okS.
  Hypothesis SCF : GZ_SCHED_FRAME psegsS sched_rep sched_fp.
  Hypothesis SCB : GZ_SCHED_BELOW sched_fp.
  Hypothesis PRF : GZ_PRELRO_FRAME psegsS prelro0S.
  Hypothesis TLB : GzDpostSeqP.GZ_TLS_BELOW RATPS.
  Hypothesis RTR : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis RWK : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis RPC : GZ_RPRES_CLIENT psegsS rpresS rclientS.
  Hypothesis RCA : GZ_RCLIENT_ABOVE rclientS.
  Hypothesis RCM : GZ_RCLIENT_MONO rclientS.
  Hypothesis RCS : GZ_RCLIENT_SPLIT rclientS.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsS gz_infrep.
  Hypothesis RHI : GZ_RHINV_FRAME psegsS gz_rhinv.
  Hypothesis HVP : GzVprintfS.gzvprintf_stmtP psegsS SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS str_out
                     RATPS prelro0S rclientS gz_defrep gz_infrep gz_rhinv GZERROR_STACK_S.

   
  Lemma gzp_fp_below : forall st LB LBL (m : mem) L p g a,
    RHEAP st (LB ++ LBL) m -> gz_in_heap L g LBL -> blk_is L (gz_self g) p 248 -> gzfp L p g a -> 0 <= a < ATOP.
  Proof using RHB.
    intros st LB LBL m L p g a HR (ND & HIN & HID) (ks & Hks & HA & HN) [Ha | (b & k & Hb & Hbs & Hk & Ha)].
    - destruct (HIN (gz_self g) ltac:(change (gz_blks g) with (gz_self g :: gz_owned g); left; reflexivity))
        as (k' & Hk' & Hin).
      rewrite Hks in Hk'. injection Hk' as <-.
      destruct (RHB st (LB ++ LBL) m ks HR ltac:(apply in_or_app; right; exact Hin)) as (A0 & A1 & A2). lia.
    - destruct (HIN b Hb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
      destruct (RHB st (LB ++ LBL) m k HR ltac:(apply in_or_app; right; exact Hin)) as (A0 & A1 & A2). lia.
  Qed.

   
  Lemma gzp_client_off_frame : forall st (LBs : list block) (m : mem) (spv x : Z),
    RHEAP st LBs m -> ATOP <= spv - 64 -> rclientS LBs spv x -> ~ (spv - 64 <= x < spv).
  Proof using RHB RCS.
    intros st LBs m spv x HR HA HC.
    destruct (RCS LBs spv x HC) as [H | [H | (k & Hk & Hx)]]; [lia | lia |].
    destruct (RHB st LBs m k HR Hk) as (A0 & A1 & A2). lia.
  Qed.

   
  Lemma gzp_args_push : forall st (m m1 : mem) L p g LBs (sp sp' tp : word) slots args,
    RHEAP st LBs m -> ATOP <= bv_unsigned sp - 64 ->
    munch [(bv_unsigned sp - 64, bv_unsigned sp)] m m1 -> bv_unsigned sp' <= bv_unsigned sp ->
    GzVprintfS.args_vp psegsS SYS_B sched_fp rclientS m L p g LBs sp tp slots args ->
    GzVprintfS.args_vp psegsS SYS_B sched_fp rclientS m1 L p g LBs sp' tp slots args.
  Proof using RHB RCM RCS.
    intros st m m1 L p g LBs sp sp' tp slots args HR HA MU HSP.
    revert slots. induction args as [|a args IH]; intros slots H;
      (destruct slots as [|w slots]; simpl in H |- *; [try exact I; destruct H|]); [exact I|].
    destruct H as (Ha & Hr). split; [|exact (IH slots Hr)].
    unfold GzVprintfS.arg_vp in Ha |- *. destruct a as [s|i|u|dd|i|u]; try exact Ha.
    destruct Ha as (slack & Hb & Hf & Hm & H0 & H47 & Hk & HS & Hfp). exists slack.
    split.
    {  
      apply (bytes_at_transport psegsS [(bv_unsigned sp - 64, bv_unsigned sp)] m m1 _ _ Hb MU).
      cbn [disjoint_from]. split; [| exact I].
      rewrite length_app, F_fmt_fp_lib.zb_length. cbn [length]. unfold Prelim.zlength in HS.
      destruct HS as [HS | HS]; [left | right]; lia. }
    split; [exact Hf|]. split; [exact Hm|]. split; [exact H0|]. split; [exact H47|].
    split.
    { intros x Hx. destruct (Hk x Hx) as [C X]. split; [| exact X].
      exact (RCM LBs LBs (bv_unsigned sp) (bv_unsigned sp') x C HSP (fun H => H)). }
    split; [| exact Hfp].
    destruct HS as [HS | HS]; [left; exact HS | right; lia].
  Qed.

  Theorem gzprintf_proofS :
    GzPrintfSw.gzprintf_stmtS psegsS SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S
      rclientS gz_defrep gz_infrep gz_rhinv GZERROR_STACK_S.
  Proof using RHF RHB RPS RXF SCF SCB PRF TLB RTR RWK RPC RCA RCM RCS FDH FIH RHI HVP.
    unfold GzPrintfSw.gzprintf_stmtS.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d
      LB LBL p g lo B A fmt args ps r canary
      Ha0 Hp Ha1 HAH HPRE HFB HFC HP1 HA64 HAS HROM HFFP HSPX HARGS HPP HPOS HSTAR HNOG HSSP HSTR.
    unfold GzPrintfSw.GZPRINTF_STACK_S in HPRE.
    pose proof HPRE as HPRE0.
    destruct HPRE as ((HR & HLR & HND & HAUX & HSB & (HSC & HSTK & HLOD & HMI & HSYS & HTP4) & HERR & HSCH & HATOP & HBRK)
                      & XPRE).
    destruct XPRE as (HTPR & HSPA & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAL0 & HALT & HCFG & HIDS).
    destruct HERR as (HEC & HEA & HEB).
    pose proof HAH as HAH0.
    destruct HAH as ((HREP & HRD & HWR) & HHEAP).
    pose proof HREP as HREP0.
    destruct HREP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 & Hself & _).
    pose proof (@ATOP_lo rc) as HAT0.
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in SPR.
    assert (HD0 : 0 <= GzVprintfS.GZVPRINTF_STACK_S GZERROR_STACK_S).
    { unfold GzVprintfS.GZVPRINTF_STACK_S.
      match goal with |- 0 <= 48 + Z.max ?x ?y => assert (Y : 0 <= y) by (apply Z.leb_le; vm_compute; reflexivity) end.
      lia. }
    assert (LO0 : 0 <= lo) by lia.
    assert (LO64 : lo + 64 <= bv_unsigned sp) by lia.
    assert (SPH : bv_unsigned sp <= 2^47) by lia.
    assert (FRA : ATOP <= bv_unsigned sp - 64) by lia.
     
    eapply implM_evt; [| intros ms' H'; exact H'].
    eapply (gzp_to_vprintf_machine ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
              t5 t6 F fc m lo); [exact HSTK | exact LO0 | exact LO64 | exact SPH | exact HSPA | exact HMI | ].
    intros va m1 HVA MU1 WM1 MI1 ST1 FR1.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 64)) = bv_unsigned sp - 64) by (rewrite unsigned_lit by lia; reflexivity).
    assert (AG1 : forall a, 0 <= a < bv_unsigned sp - 64 -> m1 (wa a) = m (wa a)).
    { intros a Ha. apply MU1. cbn [outside]. split; [| exact I]. rewrite wa_unsigned by lia. lia. }
     
    assert (HAH1 : gz_ahandle psegsS bmapS gz_defrep gz_infrep gz_rhinv m1 d LBL p g).
    { split; [| exact HHEAP].
      eapply gz_handle_inv_agree; [exact FDH | exact FIH | exact RHI | exact gzp_whinv_frame
                                  | exact (conj HREP0 (conj HRD HWR)) | exact WM1 | intros; reflexivity | ].
      intros a Ha. pose proof (gzp_fp_below st LB LBL m (Lof d LBL) p g a HR HHEAP Hself Ha) as [A0 A1]. apply AG1. lia. }
    assert (HPRE1 : gz_call_pre psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
                      (GzVprintfS.GZVPRINTF_STACK_S GZERROR_STACK_S) GzVprintfS.GZVPRINTF_TICKS_S m1 st d LB LBL
                      (Z_to_bv 64 (AddrPS.f_gzprintf + 0x2c)) (Z_to_bv 64 (bv_unsigned sp - 64)) tp fc lo B).
    { pose proof (GzDpostSeqP.gz_call_pre_push (rc:=rc)) as PUSH. unfold GzDpostSeqP.gz_call_pre_push_stmt in PUSH.
      eapply PUSH; clear PUSH.
      all: first [exact RHF | exact RXF | exact SCF | exact SCB | exact PRF | exact TLB | exact HPRE0 | exact MU1
                 | exact WM1 | exact MI1 | exact ST1 | idtac].
      all: first [lia | (vm_compute; reflexivity) | idtac]. }
    assert (HFB1 : bytes_at psegsS m1 A (F_fmt_fp_lib.zb fmt)).
    { apply (bytes_at_transport psegsS [(bv_unsigned sp - 64, bv_unsigned sp)] m m1 _ _ HFB MU1).
      cbn [disjoint_from]. split; [| exact I]. left. rewrite F_fmt_fp_lib.zb_length.
      unfold Prelim.zlength in HAS.
      assert (SPL : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.F_printf_iface.STATIC_SPLIT <= 2^40)
        by (apply Z.leb_le; vm_compute; reflexivity).
      lia. }
    assert (HVAA : F_pop_arg.va_area m1 (bv_unsigned sp - 48) [a2; a3; a4; a5; a6; a7]).
    { unfold F_pop_arg.va_area.
      pose proof (rw_cells_bytes_at psegsS m1 _ _ FR1) as BB. cbn [cells_bytes cbytes] in BB.
      apply bytes_at_app in BB. destruct BB as [_ BB]. apply bytes_at_app in BB. destruct BB as [_ BB].
      rewrite !length_le8 in BB.
      eapply bytes_at_eqa; [exact BB | lia]. }
    assert (HSSP1 : StdioFiles.ssp_cells m1 canary).
    { unfold StdioFiles.ssp_cells in HSSP |- *. destruct HSSP as [S1 S2].
      split; [apply (rw_cells_transport psegsS [(bv_unsigned sp - 64, bv_unsigned sp)] m m1 _ _ S1 MU1 WM1)
             | apply (rw_cells_transport psegsS [(bv_unsigned sp - 64, bv_unsigned sp)] m m1 _ _ S2 MU1 WM1)];
        cbn [disjoint_from cells_size csize]; (split; [| exact I]); left;
        match goal with |- ?x + _ <= _ => assert (X : x <= 2^40) by (apply Z.leb_le; vm_compute; reflexivity) end; lia. }
    assert (HARGS1 : GzVprintfS.args_vp psegsS SYS_B sched_fp rclientS m1 (Lof d LBL) p g (LB ++ LBL)
                       (Z_to_bv 64 (bv_unsigned sp - 64)) tp [a2; a3; a4; a5; a6; a7] args).
    { apply (gzp_args_push st m m1 (Lof d LBL) p g (LB ++ LBL) sp (Z_to_bv 64 (bv_unsigned sp - 64)) tp _ _ HR FRA MU1);
        [rewrite USP; lia | exact HARGS]. }
    assert (HVA' : va = Z_to_bv 64 (bv_unsigned sp - 48)) by (apply bv_eq; rewrite unsigned_lit by lia; exact HVA).
     
    eapply ZliftSTailP.ztl_implM_post_evt.
    { exact (HVP (Z_to_bv 64 (AddrPS.f_gzprintf + 0x2c)) (Z_to_bv 64 (bv_unsigned sp - 64)) gp tp t0 t1 t2 s0 s1 a0 a1 va
               a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 st d LB LBL p g lo B A
               (bv_unsigned sp - 48) fmt [a2; a3; a4; a5; a6; a7] args ps r canary
               Ha0 Hp Ha1 HVA' HAH1 HPRE1 HFB1 HFC HP1 HA64 HAS HROM HFFP HVAA
               ltac:(rewrite USP; lia) ltac:(unfold Prelim.zlength; cbn [length Z.of_nat]; lia)
               ltac:(intros x Hx; apply HSPX; unfold Prelim.zlength in Hx; cbn [length Z.of_nat] in Hx; lia)
               HARGS1 HPP HPOS HSTAR HNOG HSSP1 HSTR). }
    intros [[r' g'] d'] st' ms2 HP2.
    unfold GzVprintfS.gzv_post in HP2. cbv beta iota zeta in HP2.
    destruct HP2 as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & F' & fc' & m2 & LBL'
                     & -> & HCP & HBK & HLK & HAH2).
    pose proof HCP as HCP0.
    destruct HCP as ((MI2 & ST2 & RX2 & RH2 & LR2 & RP2 & SC2 & EC2 & SR2 & KP2) & XP2 & ND2 & IDS2).
    rewrite USP in ST2, RP2.
     
    assert (FPB2 : forall a, gzfp (Lof d' LBL') p g' a -> 0 <= a < ATOP).
    { intros a Ha. destruct HAH2 as ((HREP2 & _ & _) & HHEAP2).
      destruct HREP2 as (pa2 & ma2 & ia2 & oa2 & nx2 & st2 & jk2 & hw2 & ef2 & rs2 & fn2 & ni2 & no2 & ao2 & p12 & p22 & z12 & z22
                         & Hself2 & _).
      exact (gzp_fp_below st' LB LBL' m2 (Lof d' LBL') p g' a RH2 HHEAP2 Hself2 Ha). }
     
    assert (FR2 : rw_cells psegsS m2 (bv_unsigned sp - 64) [C8 va; C8 ra; C8 a2; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7]).
    { refine (DrvAgree.rw_cells_magree psegsS (fun a => bv_unsigned sp - 64 <= a < bv_unsigned sp) m1 m2 _ _ _ FR1 _).
      - intros a Ha Hpa. apply (RPC (LB ++ LBL) (bv_unsigned sp - 64) _ m1 m2 a RP2 Ha).
        + apply RCA. lia.
        + intros [[Hx | Hx] | Hx].
          * pose proof (gzp_fp_below st LB LBL m (Lof d LBL) p g a HR HHEAP Hself Hx). lia.
          * pose proof (FPB2 a Hx). lia.
          * unfold gz_xsys in Hx. destruct Hx as [Hx | [Hx | Hx]]; [revert HSYS; lia | revert HEA; lia |].
            pose proof (SCB a Hx). lia.
      - intros a Ha. cbn [cells_size csize] in Ha. lia. }
     
    eapply (gzp_ret_machine ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 r') b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3' t4' t5' t6' va a2 a3 a4 a5 a6 a7 F' fc' m2 lo);
      [exact FR2 | exact ST2 | exact LO0 | exact LO64 | exact SPH | exact HSPA | exact MI2 | ].
    intros ST3.
    unfold GzVprintfS.gzv_post. cbv beta iota zeta.
    exists t0', t1', t2', b1, b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', F', fc', m2, LBL'.
    split; [reflexivity|].
    split; [| exact (conj HBK (conj HLK HAH2))].
    pose proof (GzDpostSeqP.gz_call_post_seq (rc:=rc)) as SEQ. unfold GzDpostSeqP.gz_call_post_seq_stmt in SEQ.
    eapply SEQ with (sp_k := Z_to_bv 64 (bv_unsigned sp - 64)) (m1 := m1) (m2 := m2); clear SEQ.
    all: first [exact RHF | exact RHB | exact RPS | exact RXF | exact SCF | exact SCB | exact RTR | exact RWK
               | exact (proj1 HPRE0) | exact WM1 | exact HCP0 | exact (wmono_refl psegsS m2) | exact (munch_refl _ m2)
               | exact MI2 | idtac].
    - rewrite USP. lia.
    - rewrite USP. exact MU1.
    - rewrite USP. exact (proj2 (stk_split psegsS m2 lo (bv_unsigned sp - 64) (bv_unsigned sp) ST3 ltac:(lia))).
    - intros a Ha. exact Ha.
  Qed.
End GzPrintfPf.
