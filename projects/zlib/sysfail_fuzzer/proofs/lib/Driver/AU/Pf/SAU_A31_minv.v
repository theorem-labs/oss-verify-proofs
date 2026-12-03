(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Image Arr Mem Frame RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Walk Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS TrampSysStmtSAU TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA StackA StdioFilesA RTlsA LayoutA SAUSpFrame ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA MinvcSysSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ASpPresSAU ASpKitSAU.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.

Local Notation dep := TrampSysStmt2SAU.UNLINK_DEPTH_A.
Local Notation tab := (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent).
Local Notation fin := (TrampSysStmt.SYS_END AddrAUS.d_fabsent).
Local Notation room h := [(h - dep, h); (shadow_of (h - dep), shadow_of h)].
Local Notation writes h := [(h - dep, h); (shadow_of (h - dep), shadow_of h); (tab, fin)].
Local Ltac closed31 := vm_compute; first [reflexivity | discriminate].
Local Ltac static31 := match goal with
  | S : forall a n, a+n <= SHB -> (a+n <= tab \/ fin <= a) -> _ |- _ =>
    apply S; [closed31 | first [left; closed31 | right; closed31]]
  end.

Local Lemma shadow_end31 a n : 0 <= a -> 0 < n -> (a + n) mod 8 = 0 ->
  shadow_of a + Z.of_nat (nshz a n) = shadow_of (a + n).
Proof.
  intros. rewrite nshz_val by lia. rewrite !shadow_of_div. Z.div_mod_to_equations; lia.
Qed.

Local Lemma shadow_le31 a b : a <= b -> shadow_of a <= shadow_of b.
Proof. intro H. rewrite !shadow_of_div. apply Z.add_le_mono_r, Z.div_le_mono; lia. Qed.

Local Lemma shadow_band31 a : 0 <= a <= 2^47 -> SHB <= shadow_of a <= HIGHMEM_LO.
Proof. intros. rewrite shadow_of_div. pose proof (div8_bounds a). unfold SHB, HIGHMEM_LO; lia. Qed.

Local Lemma low_static31 : fin <= SHB /\ fin <= AddrAUS.img_hi /\ SHB <= HIGHMEM_LO.
Proof. repeat split; closed31. Qed.

Local Lemma collect31 h m m1 m2 : 0 <= h - dep -> h < 2^64 -> h mod 8 = 0 ->
  munch [(bv_unsigned (wa h) - dep, bv_unsigned (wa h)); (tab, fin); TrampSysStmt2SAU.stk_shadow_ivlA (wa h) dep] m m1 ->
  munch [(bv_unsigned (wa h) - 0, bv_unsigned (wa h)); (tab, fin)] m1 m2 -> munch (writes h) m m2.
Proof.
  intros LO HI AL M N. assert (D : 0 < dep) by closed31.
  unfold TrampSysStmt2SAU.stk_shadow_ivlA in M. rewrite !wa_unsigned in M, N by lia.
  rewrite shadow_end31 in M by (try replace (h - dep + dep) with h by lia; lia).
  replace (h - dep + dep) with h in M by lia.
  eapply munch_trans; [eapply munch_weaken; [|exact M]|eapply munch_weaken; [|exact N]];
    intros x K; cbn [outside] in *; intuition lia.
Qed.

Local Lemma data_apart31 h a n : a + n <= h - dep ->
  (a + n <= shadow_of (h-dep) \/ shadow_of h <= a) -> (a + n <= tab \/ fin <= a) ->
  disjoint_from (writes h) a n.
Proof. cbn [disjoint_from]. tauto. Qed.

Local Lemma static_apart31 h a n : HIGHMEM_LO <= h - dep -> 0 <= h-dep <= 2^47 ->
  a + n <= SHB -> (a + n <= tab \/ fin <= a) -> disjoint_from (writes h) a n.
Proof.
  intros. pose proof (shadow_band31 (h-dep) ltac:(lia)). destruct low_static31 as (_ & _ & K).
  apply data_apart31; intuition lia.
Qed.

 
Local Lemma keep_shadow_piece31 h a b m m' : HIGHMEM_LO <= h-dep ->
  0 <= a -> a < b -> b <= 2^47 -> b mod 8 = 0 -> (b <= h-dep \/ h <= a) ->
  shz0 psegsAUS m a (b-a) -> munch (writes h) m m' -> shz0 psegsAUS m' a (b-a).
Proof.
  intros HL A B T AL SEP SH M. eapply shz0_munchA; [exact SH|exact M|].
  cbn [disjoint_from]. replace (shadow_of a + Z.of_nat (nshz a (b-a))) with (shadow_of b)
    by (rewrite shadow_end31 by (try replace (a+(b-a)) with b by lia; lia); f_equal; lia).
  pose proof (shadow_band31 a ltac:(lia)). pose proof (shadow_band31 b ltac:(lia)).
  destruct low_static31 as (FE & _). split; [left; lia|]. split.
  - destruct SEP; [left|right]; apply shadow_le31; lia.
  - split; [right; lia|exact I].
Qed.

Local Lemma join_shadow31 m a b c : 0 <= a -> a < b -> b < c -> c <= 2^47 -> a mod 8 = 0 -> b mod 8 = 0 ->
  shz0 psegsAUS m a (b-a) -> shz0 psegsAUS m b (c-b) -> shz0 psegsAUS m a (c-a).
Proof.
  intros A B C T Aa Ab L R. pose proof (ShadowKitA.shz0_app psegsAUS m a (b-a) (c-b)) as K.
  replace (a+(b-a)) with b in K by lia. replace (b-a+(c-b)) with (c-a) in K by lia.
  apply K; assumption || lia.
Qed.

Local Lemma full_shadow31 h t m m1 m2 : t = h + SAU_DS_FRAME -> t mod 32 = 0 ->
  HIGHMEM_LO <= t - ARM_STACK_A -> t <= 2^47 ->
  stk_shz0 psegsAUS m t ARM_STACK_A -> stk_shz0 psegsAUS m1 h dep ->
  munch (writes h) m m2 -> munch [(h-0,h);(tab,fin)] m1 m2 -> stk_shz0 psegsAUS m2 t ARM_STACK_A.
Proof.
  intros E T8 BASE TOP ORIG MID M N. unfold stk_shz0 in *.
  set (a := t-ARM_STACK_A) in *. set (l := h-dep) in *.
  assert (DIM : 0 <= a /\ a < l /\ l < h /\ h < t /\ HIGHMEM_LO <= l)
    by (unfold a, l in *; change dep with 4112 in *; unfold SAU_DS_FRAME, ARM_STACK_A, HIGHMEM_LO in *; lia).
  assert (ALIGN : a mod 8 = 0 /\ l mod 8 = 0 /\ h mod 8 = 0 /\ t mod 8 = 0)
    by (unfold a,l; change dep with 4112; unfold ARM_STACK_A, SAU_DS_FRAME in *; Z.div_mod_to_equations; lia).
  assert (LEFT : shz0 psegsAUS m a (l-a)).
  { eapply ShadowKitA.shz0_sub; [| | | | |exact ORIG]; unfold a,l in *; lia. }
  assert (RIGHT : shz0 psegsAUS m h (t-h)).
  { eapply ShadowKitA.shz0_sub; [| | | | |exact ORIG]; unfold a,l in *; lia. }
  assert (MID2 : shz0 psegsAUS m2 l (h-l)).
  { replace (h-l) with dep by (unfold l; lia). eapply shz0_munchA; [exact MID|exact N|].
    cbn [disjoint_from]. rewrite shadow_end31 by (try replace (l+dep) with h by (unfold l; lia); lia).
    replace (l+dep) with h by (unfold l; lia). pose proof (shadow_band31 h ltac:(lia)).
    pose proof (shadow_band31 l ltac:(lia)). destruct low_static31 as (FE & _). intuition lia. }
  replace ARM_STACK_A with (t-a) by (unfold a; lia).
  eapply join_shadow31 with (b:=h); [lia|lia|lia|lia|lia|lia| |].
  - eapply join_shadow31 with (b:=l); [lia|lia|lia|lia|lia|lia| |exact MID2].
    eapply keep_shadow_piece31; [| | | | | |exact LEFT|exact M]; fold l; lia.
  - eapply keep_shadow_piece31; [| | | | | |exact RIGHT|exact M]; fold l; lia.
Qed.

Section Close.
Context {rc : runConstT}.
Local Notation ptr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation DS := (dstate ptr zt zobj).
Variable librep : mem -> DS -> list Z -> list (ptr * Z * Z) -> list (ptr * Z * Z) -> Prop.
Variable hp : option zobj -> Z -> Prop.
Variable AI : AMalloc_iface.AMallocIface.
Hypothesis MINVC_SYS_G31 : MinvcSysSA.minvc_sysGA_stmt librep hp AI.

 
Theorem unlink_minvc31SA F RNG d s m c LA LBL errv m1 m2 st :
  actx_siteA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> MemInvAo librep hp AI F RNG d s m c LA LBL errv ->
  let sp := wa (ac_s1 F) in
  munch [(bv_unsigned sp - dep,bv_unsigned sp);(tab,fin);TrampSysStmt2SAU.stk_shadow_ivlA sp dep] m m1 ->
  munch [(bv_unsigned sp - 0,bv_unsigned sp);(tab,fin)] m1 m2 ->
  stk_shz0 psegsAUS m1 (bv_unsigned sp) dep -> wmono psegsAUS m1 m2 -> wmono psegsAUS m m2 ->
  mem_inv psegsAUS m2 -> stk psegsAUS m2 (ac_lo F) (bv_unsigned sp) ->
  TrampSysStmt.sys_cells psegsAUS AddrAUS.d_fabsent m2 st ->
  let d' := sd_t d (zt_set_sys (d_t d) st) in
  librep m2 d' (pws c) LA LBL -> MemInvAc librep hp AI F RNG d' s m2 c.
Proof.
  intros SITE E MO. cbv zeta. intros M1 M2 SH1 _ WM MI ST2 SYS LR.
  pose proof SITE as (AL & LO & ROOM & SP & TOP & _ & _ & _ & _ & FKA & (cf & CF & FIT) & _ & _ & RV & VI & _).
  pose proof MO as (V & REL & WF & _ & SCR & HEAP & _ & _ & SO & _ & _ & _ & _ & _ & ERR & _ & _ & ST & _ & _ & SH & _ & _ & _ & _ & _ & EE & _ & SB & _).
  set (h := ac_s1 F) in *. set (t := ac_sp F) in *.
  assert (GEO : HIGHMEM_LO <= t-ARM_STACK_A /\ 0 <= h-dep /\ ac_lo F + 4096 <= h-dep /\ h < t /\ t <= 2^47).
  { pose proof (@ATOP_lo rc). change dep with 4112. unfold HIGHMEM_LO, ARM_STACK_A, SAU_DS_FRAME in *; lia. }
  assert (HM : h mod 8 = 0) by (unfold SAU_DS_FRAME in E; Z.div_mod_to_equations; lia).
  pose proof (collect31 h _ _ _ ltac:(lia) ltac:(lia) HM M1 M2) as M.
  assert (D : 0 < dep) by closed31. rewrite wa_unsigned in M2, SH1, ST2 by lia.
  assert (HLOW : HIGHMEM_LO <= h-dep) by (unfold ARM_STACK_A, SAU_DS_FRAME in *; change dep with 4112; lia).
  assert (W : warmA F (room h) []).
  { apply warmA_cons_stk; [lia|fold t; lia|]. apply warmA_cons_stksh; [apply shadow_le31; lia|apply shadow_le31; fold t; lia|apply warmA_nil]. }
  assert (SS : forall a n, a+n <= SHB -> (a+n <= tab \/ fin <= a) -> disjoint_from (writes h) a n).
  { intros. apply static_apart31; assumption || lia. }
  assert (VB : V_A F + SAU_V_SIZE <= ATOP).
  { pose proof (FKA _ CF) as AB. cbn [ABase.ab_addr ABase.ab_size] in AB.
    pose proof (ABase.ablk_lin _ _ AB). unfold V_A; lia. }
  assert (ST' : stk psegsAUS m2 (ac_lo F) t).
  { eapply stk_merge with (mid:=h); [exact ST2| |lia]. eapply stk_munchA; [|exact M|exact WM|].
    - exact (proj2 (stk_split psegsAUS m (ac_lo F) h t ST ltac:(lia))).
    - cbn [disjoint_from]. pose proof (shadow_band31 h ltac:(lia)). destruct low_static31 as (FE & _ & K); intuition lia. }
  assert (SH' := full_shadow31 h t m m1 m2 E AL (proj1 GEO) ltac:(lia) SH SH1 M M2).
  assert (BL : forall b, In b LA -> disjoint_from (writes h) (ab3_addr b) (ab3_size b)).
  { intros b HB. assert (I : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact HB).
    destruct (blkA_range AI _ _ _ F LA LBL m b HEAP I) as (AB & SZ & AT).
    pose proof (shadow_band31 (h-dep) ltac:(lia)) as [SHLOW _]. pose proof (shadow_band31 h ltac:(lia)) as [_ SE].
    destruct low_static31 as (_ & FE & _). apply data_apart31; [lia| |].
    - unfold ABase.ablk, ABase.AIMG_HI, ABase.KLS in AB; unfold SHB, HIGHMEM_LO in *; lia.
    - right. pose proof (ABase.ablk_lin _ _ AB). unfold ABase.AIMG_HI in *; lia. }
  assert (SC' : scratch_okA m2 d LA).
  { eapply scratch_okA_munchD; [exact SCR|reflexivity|exact M|static31|static31|static31|static31|exact BL]. }
  assert (SO' : stdout_file m2 (psa_so s)).
  { eapply stdout_file_munchA; [exact SO|exact M|static31|static31]. }
  assert (SB' : sbufs_cellsA m2).
  { eapply sbufs_cellsA_munch; [exact SB|exact M|static31|static31|static31|static31]. }
  assert (ERR' : rw_cells psegsAUS m2 RERRNO_A [C4 (Z_to_bv 64 (zt_errno (d_t d)))]).
  { rewrite <- EE. eapply rw_cells_munchD; [exact ERR|exact M|]. change (disjoint_from (writes h) RERRNO_A 4); static31. }
  assert (V' : VAT psegsAUS m2 (V_A F) c).
  { eapply rw_cells_munchD; [exact V|exact M|]. rewrite vcells_size. change VSIZE with SAU_V_SIZE.
    apply data_apart31; [lia| |right; destruct low_static31 as (_ & FE & _); lia].
    apply amem_apart_stk_shadow; [exact RV|lia|lia]. }
  eapply (MINVC_SYS_G31 false F 0 RNG d (sd_t d (zt_set_sys (d_t d) st)) s m m2 (room h) [] c c LA LBL errv st (zt_errno (d_t d)));
    [exact MO|exact SITE|discriminate| |exact WM|exact W| |exact MI|exact ST'|exact SO'|exact SH'|exact SC'|exact V'|exact REL| |reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact SYS|exact ERR'|exact SB'|exact LR].
  - eapply munch_weaken; [|exact M]. intros x H; cbn [app MinvcSysSA.sys_winSA outside] in *; tauto.
  - intros iv I; contradiction.
  - destruct WF; constructor; assumption.
Qed.
End Close.
