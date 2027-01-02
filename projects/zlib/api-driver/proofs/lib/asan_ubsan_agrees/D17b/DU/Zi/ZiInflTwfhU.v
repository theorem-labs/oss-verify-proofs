(*        (Part D, the inflate DU lift at hp <> 0,           ; the D case): ICall6.twf_local over ICall6h.TWFH. J6U's
   call state at the zalloc hook (the W run's exit, with the header at hp) survives a memory change that keeps the
   call's own objects and the header's footprint at the loop's exit record (hrep6_local). The proof is twf_local's
   text over cvWh, with the header's tail. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Frame Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateFast InflateArms Inflate
     InflateInv InflateInvKit InflateInvRun InflateInvApi InflateInvLoop InflateInvCall InflateRc InflateCall HarnessKit HarnessFacts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateInvW.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.FMQ6 Require Import CallocLib6u CallocTail6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Import Segs6u Callee6u CalleeKits6u CalleeAny6u CalleeAdlerAny6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem InffastOk_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import IS6 InflRod6 InflCtx6 InflArmLib6 Callee6i Itab6u UpdWin6 InflA_LenF InflA_Cl3
     InflArms6 Infl6 Infl6B Infl6C IfSpec6 IfFast6 IRep6 IInit6 ITok6 InffastClPinvU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require Import InflInvC InflCallC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require Import InflWb0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import Callee6c Callee6cB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import ZlibStmtBase ExSmallIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import FlGen6u FlInf6u.
Import InflLv Infl6A.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import GzHeader InflateHead InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateHmBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflHdS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import ICall6 ICall6h.

(** a present buffer's cells and mapping, at a memory equal on the buffer *)
Lemma obuf6_local : forall (M M' : word -> option byte) p o, obuf6 M p o ->
  (forall z, 0 <= z < 2 ^ 64 -> obuf_in p o z -> M' (Z_to_bv 64 z) = M (Z_to_bv 64 z)) -> obuf6 M' p o.
Proof.
  intros M M' p [l|] B HE; [| exact I].
  destruct B as (B0 & B63 & B16 & BOI & BF & BC & BM). cbn [obuf_in] in HE.
  split; [exact B0|]. split; [exact B63|]. split; [exact B16|]. split; [exact BOI|]. split; [exact BF|].
  split.
  - apply (cells_local M M' _ _ _ _ _ BC); [cbn; lia | lia | unfold ZIface.zlength in *; lia |].
    intros z Hz. apply HE; [unfold ZIface.zlength in *; lia | unfold ZIface.zlength in *; lia].
  - intros x Hx. rewrite <- (Z_to_bv_bv_unsigned _ x). pose proof (bv_unsigned_in_range 64 x) as Rx.
    change (bv_modulus 64) with (2 ^ 64) in Rx.
    rewrite (HE (bv_unsigned x) ltac:(lia) Hx). rewrite Z_to_bv_bv_unsigned. exact (BM x Hx).
Qed.

(** the header struct and its buffers, at a memory equal on the header's footprint *)
Lemma hrep6_local : forall (M M' : word -> option byte) H hb g, hrep6 M H hb g ->
  (forall z, 0 <= z < 2 ^ 64 -> hfp6 H hb g z -> M' (Z_to_bv 64 z) = M (Z_to_bv 64 z)) -> hrep6 M' H hb g.
Proof.
  intros M M' H hb g R6 HE.
  destruct R6 as (H0 & H8 & H63 & OI & MP & D0 & D8 & D16 & D20 & D24 & D32 & D36 & D40 & D48 & D56 & D64 & D68 & D72
                  & Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & BX & BN & BC).
  assert (HS : forall z, H <= z < H + Z.of_nat 80 -> M' (Z_to_bv 64 z) = M (Z_to_bv 64 z))
    by (intros z Hz; apply HE; [lia| left; lia]).
  Local Ltac hcl HS C := apply (cell_local _ _ _ _ _ C); [lia | cbn; lia | intros z Hz; apply HS; cbn in Hz |- *; lia].
  split; [exact H0|]. split; [exact H8|]. split; [exact H63|]. split; [exact OI|].
  split.
  { intros x Hx. rewrite <- (Z_to_bv_bv_unsigned _ x). pose proof (bv_unsigned_in_range 64 x) as Rx.
    change (bv_modulus 64) with (2 ^ 64) in Rx. rewrite (HS (bv_unsigned x) ltac:(cbn; lia)).
    rewrite Z_to_bv_bv_unsigned. exact (MP x Hx). }
  split; [hcl HS D0|]. split; [hcl HS D8|]. split; [hcl HS D16|]. split; [hcl HS D20|]. split; [hcl HS D24|].
  split; [hcl HS D32|]. split; [hcl HS D36|]. split; [hcl HS D40|]. split; [hcl HS D48|]. split; [hcl HS D56|].
  split; [hcl HS D64|]. split; [hcl HS D68|]. split; [hcl HS D72|].
  split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4|]. split; [exact Q5|].
  split; [exact Q6|]. split; [exact Q7|]. split; [exact Q8|]. split; [exact Q9|]. split; [exact Q10|].
  split; [apply (obuf6_local M M' _ _ BX); intros z Hz Hin; apply HE; [exact Hz | right; left; exact Hin]|].
  split; [apply (obuf6_local M M' _ _ BN); intros z Hz Hin; apply HE; [exact Hz | right; right; left; exact Hin]|].
  apply (obuf6_local M M' _ _ BC); intros z Hz Hin; apply HE; [exact Hz | right; right; right; exact Hin].
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** ICall6.twf_local over TWFH: the call's objects and the header's footprint at the loop's exit record unchanged *)
Theorem twfh_local : forall (R0 RW : bvmap 5 word) q inp outp s zc f fa ff sz (M M' : word -> option byte) hp hb hd,
      let sp := bv_unsigned (getr R0 2) in
      let hd' := snd (snd (inf_loop_h ivar_16 f (whd (wpad (W1M s (icall_of_zcall zc))) hp, hd))) in
      (forall a, (sp - FL_ZWD <= bv_unsigned a < sp \/ ip_p q <= bv_unsigned a < ip_p q + FL_ISTATE_N \/
                  ip_strm q <= bv_unsigned a < ip_strm q + 112 \/ outp <= bv_unsigned a < outp + zc_avail_out zc \/
                  inp - IPAD <= bv_unsigned a < inp + zlength (zc_input zc)) -> M' a = M a) ->
      (forall a, sp - FL_FRA <= bv_unsigned a < sp - FL_ZWD -> M' a <> None) ->
      (forall z, 0 <= z < 2 ^ 64 -> hfp6 hp hb hd' z -> M' (Z_to_bv 64 z) = M (Z_to_bv 64 z)) ->
      TWFH R0 RW q inp outp s zc f fa ff sz M hp hb hd -> TWFH R0 RW q inp outp s zc f fa ff sz M' hp hb hd.
Proof.
  intros R0 RW q inp outp s zc f fa ff sz M M' hp hb hd. cbv zeta. intros HE HB HEH HT.
  destruct HT as (sp & s0 & cx & rx & L0 & T). cbv zeta in T.
  destruct T as (Gsp & Hchk & EQL & RL0 & EST & EL0 & LN & EWB & HX & Ewb & Esz & W8x & SR & RIv & CIv & Hws0 & U & ZC & HXS & MSG
                 & HW0 & Hblk & Hwl & C & RG & WR & W3 & W4 & HMC & HUW & Mf & Mz & Ms & Mp & HP0 & HCTXw & HFIT & HRf & HKf).
  exists sp, s0, cx, rx, L0. cbv zeta.
  rewrite Gsp in HE, HB. rewrite u_zw_small in HE by (pose proof (ic_sp _ C) as Csp; cbn [cvWh cv_sp] in Csp; unfold IMG6_TOP, INF_FRAME, INF_SCRATCH in Csp; clear - Csp; lia).
  rewrite u_zw_small in HB by (pose proof (ic_sp _ C) as Csp; cbn [cvWh cv_sp] in Csp; unfold IMG6_TOP, INF_FRAME, INF_SCRATCH in Csp; clear - Csp; lia).
  pose proof (ic_sp _ C) as Csp. pose proof (ic_S _ C) as CS. pose proof (ic_ZP _ C) as CZP. pose proof (ic_I0 _ C) as CI0. pose proof (ic_P0 _ C) as CP0.
  cbn [cvWh cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq cv_hd] in Csp, CS, CZP, CI0, CP0.
  unfold IMG6_TOP, INF_FRAME, INF_SCRATCH, FL_ZWD, FL_FRA, FL_ISTATE_N in *.
  pose proof RIv as RIx. unfold RINV in RIx. cbn [rpad irset_in irset_next ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in RIx. destruct RIx as (Rnx & Rhv0 & Rnh & Rpt0 & Rlf0 & Rpl & _).
  assert (HEz : forall z, (sp - 320 <= z < sp) \/ (ip_p q <= z < ip_p q + 7176) \/ (ip_strm q <= z < ip_strm q + 112)
                          \/ (outp <= z < outp + zc_avail_out zc) \/ (inp - IPAD <= z < inp + zlength (zc_input zc)) ->
                          0 <= z < 2 ^ 64 -> M' (Z_to_bv 64 z) = M (Z_to_bv 64 z)).
  { intros z Hz Bz. apply HE. change (Z_to_bv 64 z) with (zw z). rewrite u_zw_small by exact Bz. exact Hz. }
  repeat (split; [assumption|]).
  split; [| split; [| split; [| split; [| split; [| split]]]]].
  - unfold LMEMC in *. cbn [cvWh cv_sp cv_R0 cv_ZP cv_S cv_I0 cv_P0 cv_WB cv_NI cv_NO cv_WN cv_flush cv_TOT0 cv_fa cv_ff cv_opq cv_hd w_s w_c w_r] in HMC |- *. change (ir_put (rpad rx)) with (ir_put rx) in HMC |- *.
    unfold INF_FRAME in *.
    destruct HMC as (Lsc & Llens & Lwork & Lcodes & Lwin & Lin & Lout & Lzs & Lfr & Loutc & Lleftc).
    split; [apply (is6_scalars_local M M' _ _ _ Lsc); [clear - CS; lia | clear - CS; lia | intros z Hz; apply HEz; clear - Hz CS; lia]|].
    split; [apply (cells_local M M' _ _ _ _ _ Llens); [cbn; clear; lia | clear - CS; lia | clear - CS; lia | intros z Hz; apply HEz; clear - Hz CS; lia]|].
    split; [apply (cells_local M M' _ _ _ _ _ Lwork); [cbn; clear; lia | clear - CS; lia | clear - CS; lia | intros z Hz; apply HEz; clear - Hz CS; lia]|].
    split; [apply (cells_local M M' _ _ _ _ _ Lcodes); [cbn; clear; lia | clear - CS; lia | clear - CS; lia | intros z Hz; apply HEz; clear - Hz CS; lia]|].
    split; [intros X; exfalso; apply X; reflexivity|].
    split; [apply (cells_local M M' _ _ _ _ _ Lin); [cbn; clear; lia | clear - CI0; lia | clear - CI0; lia | intros z Hz; apply HEz; clear - Hz CI0; lia]|].
    split; [apply (cells_local M M' _ _ _ _ _ Lout); [cbn; clear; lia | clear - CP0; lia | clear - CP0 Rpt0 Rpl Rlf0; lia | intros z Hz; apply HEz; clear - Hz CP0 Rpt0 Rpl Rlf0; lia]|].
    split; [apply (izs6_local _ _ M M' Lzs); cbn [cvWh cv_ZP]; [clear - CZP; lia | clear - CZP; lia | intros z Hz; apply HEz; clear - Hz CZP; lia]|].
    split; [apply (iframe6_local _ M M' Lfr); cbn [cvWh cv_sp]; [clear - Csp; lia | clear - Csp; lia | intros z Hz; apply HEz; clear - Hz Csp; lia]|].
    split; [apply (cell_local M M' _ _ _ Loutc); [clear - Csp; lia | cbn; clear - Csp; lia | intros z Hz; apply HEz; cbn in Hz; clear - Hz Csp; lia]|].
    apply (cell_local M M' _ _ _ Lleftc); [clear - Csp; lia | cbn; clear - Csp; lia | intros z Hz; apply HEz; cbn in Hz; clear - Hz Csp; lia].
  - unfold UWC, INF_FRAME in *. destruct HUW as (U1 & U2 & U3 & U4 & U5 & U6 & U7).
    repeat match goal with |- _ /\ _ => split end;
      lazymatch goal with |- cell _ _ ?a _ _ =>
        match goal with CC : cell _ M a _ _ |- _ => apply (cell_local M M' _ _ _ CC); [clear - Csp; lia | cbn; clear - Csp; lia | intros z Hz; apply HEz; cbn in Hz; clear - Hz Csp; lia] end
      end.
  - intros x Hx. pose proof (u64_range x) as Bx.
    destruct (Z_lt_le_dec (bv_unsigned x) (sp - 320)) as [LT|GE].
    + apply HB. clear - Hx LT. lia.
    + rewrite (HE x) by (left; clear - Hx GE; lia). exact (Mf x Hx).
  - intros x Hx. rewrite (HE x) by (right; right; left; exact Hx). exact (Mz x Hx).
  - intros x Hx. rewrite (HE x) by (right; left; exact Hx). exact (Ms x Hx).
  - intros x Hx. rewrite (HE x) by (right; right; right; left; exact Hx). exact (Mp x Hx).
  - split; [exact HP0|]. split; [exact HCTXw|]. split; [exact HFIT|]. split; [| exact HKf].
    exact (hrep6_local M M' hp hb _ HRf HEH).
Qed.
End FXG.
