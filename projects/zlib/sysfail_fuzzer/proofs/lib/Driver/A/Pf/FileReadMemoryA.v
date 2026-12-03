(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation mem := (word -> option byte).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import MinvcSysSA.


 


 
#[local] Abbreviation ablk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk.

Definition windows : list (Z*Z) := [(AddrAS.d_sc_file,AddrAS.d_sc_file+65536);
  (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent,TrampSysStmt.SYS_END AddrAS.d_fabsent);(RERRNO_A,RERRNO_A+4)].
Lemma file_bounds : AddrAS.img_lo<=AddrAS.d_sc_file /\ AddrAS.d_sc_file+65536<=AddrAS.img_hi.
Proof. split;apply Z.leb_le;vm_compute;reflexivity. Qed.
Lemma outside_app_SA : forall (W1 W2 : list (Z * Z)) x, outside W1 x -> outside W2 x -> outside (W1 ++ W2) x.
Proof.
  induction W1 as [|[l h] W1 IH]; intros W2 x O1 O2; cbn [app outside] in *; [exact O2|].
  destruct O1 as [O O1]. split; [exact O| exact (IH W2 x O1 O2)].
Qed.

Lemma disjoint_from_app_SA : forall (W1 W2 : list (Z * Z)) A n, disjoint_from W1 A n -> disjoint_from W2 A n ->
  disjoint_from (W1 ++ W2) A n.
Proof.
  induction W1 as [|[l h] W1 IH]; intros W2 A n D1 D2; cbn [app disjoint_from] in *; [exact D2|].
  destruct D1 as [D D1]. split; [exact D| exact (IH W2 A n D1 D2)].
Qed.

 
Lemma sysw_boundsSA :
  AddrAS.img_lo <= TrampSysStmt.PLAN_TAB AddrAS.d_fabsent
  /\ TrampSysStmt.PLAN_TAB AddrAS.d_fabsent <= TrampSysStmt.SYS_END AddrAS.d_fabsent
  /\ TrampSysStmt.SYS_END AddrAS.d_fabsent <= AddrAS.img_hi
  /\ AddrAS.img_lo <= RERRNO_A /\ RERRNO_A + 4 <= AddrAS.img_hi.
Proof. split; [| split; [| split; [| split]]]; apply Z.leb_le; vm_compute; reflexivity. Qed.

Lemma sysw_disjoint_outSA : forall A n, (A + n <= AddrAS.img_lo \/ AddrAS.img_hi <= A) -> disjoint_from windows A n.
Proof.
  intros A n H. pose proof file_bounds as [file_low file_high]. pose proof sysw_boundsSA as (B1 & B2 & B3 & B4 & B5).
  unfold windows. cbn [disjoint_from]. lia.
Qed.

Lemma sysw_outside_outSA : forall x, (x < AddrAS.img_lo \/ AddrAS.img_hi <= x) -> outside windows x.
Proof.
  intros x H. pose proof file_bounds as [file_low file_high]. pose proof sysw_boundsSA as (B1 & B2 & B3 & B4 & B5).
  unfold windows. cbn [outside]. lia.
Qed.

Lemma sysw_disjoint_bSA : forall A n,
  ((A + n <=? TrampSysStmt.PLAN_TAB AddrAS.d_fabsent) || (TrampSysStmt.SYS_END AddrAS.d_fabsent <=? A)) = true ->
  ((A+n <=? AddrAS.d_sc_file) || (AddrAS.d_sc_file+65536 <=? A)) = true ->
  ((A + n <=? RERRNO_A) || (RERRNO_A + 4 <=? A)) = true -> disjoint_from windows A n.
Proof.
  intros A n H1 HD H2. apply orb_true_iff in HD; destruct HD as [HD|HD];apply Z.leb_le in HD; unfold windows; cbn [disjoint_from].
  all: apply orb_true_iff in H1;apply orb_true_iff in H2.
  all: destruct H1 as [H1|H1]; apply Z.leb_le in H1; (destruct H2 as [H2|H2]; apply Z.leb_le in H2); lia.
Qed.

Lemma sysw_outside_bSA : forall x,
  ((x <? TrampSysStmt.PLAN_TAB AddrAS.d_fabsent) || (TrampSysStmt.SYS_END AddrAS.d_fabsent <=? x)) = true ->
  ((x <? AddrAS.d_sc_file) || (AddrAS.d_sc_file+65536 <=? x)) = true ->
  ((x <? RERRNO_A) || (RERRNO_A + 4 <=? x)) = true -> outside windows x.
Proof.
  intros x H1 HD H2. apply orb_true_iff in HD; destruct HD as [HD|HD];[apply Z.ltb_lt in HD|apply Z.leb_le in HD]; unfold windows; cbn [outside].
  all: apply orb_true_iff in H1;apply orb_true_iff in H2.
  all: destruct H1 as [H1|H1]; [apply Z.ltb_lt in H1 | apply Z.leb_le in H1];
    (destruct H2 as [H2|H2]; [apply Z.ltb_lt in H2 | apply Z.leb_le in H2]); lia.
Qed.



#[local] Ltac MST tag tac := first [ solve [ tac ] | fail 0 tag ].
#[local] Ltac MST2 tag sub tac := first [ solve [ tac ] | match goal with |- ?G => fail 0 tag sub G end ].

#[local] Ltac zdecS := first [ apply Z.leb_le; vm_compute; reflexivity | apply Z.ltb_lt; vm_compute; reflexivity
                             | (split; zdecS) | (left; zdecS) | (right; zdecS) ].
#[local] Ltac wnumS := first [ solve [ lia ] | solve [ cbn; lia ] | solve [ zdecS ] ].
#[local] Ltac numsS :=
  unfold amem_rng, ablk, V_A in *;
  unfold SHB, HIGHMEM_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI, SA_V_OFF, SA_V_SIZE, ARM_STACK_A,
    SA_DS_LOC, SA_DS_FKN, A_FK_LSH_LO, A_FK_LSH_HI in *.
 
#[local] Ltac sysnumsS :=
  let pt := eval vm_compute in (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent) in
  let se := eval vm_compute in (TrampSysStmt.SYS_END AddrAS.d_fabsent) in
  let er := eval vm_compute in RERRNO_A in
  assert (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent = pt) by (vm_compute; reflexivity);
  assert (TrampSysStmt.SYS_END AddrAS.d_fabsent = se) by (vm_compute; reflexivity);
  assert (RERRNO_A = er) by (vm_compute; reflexivity).
 
#[local] Ltac sysdjS := first
  [ solve [ apply sysw_disjoint_bSA; vm_compute; reflexivity ]
  | solve [ apply sysw_disjoint_outSA; first [ (right; lia) | (left; lia) ] ]
  | solve [ try unfold windows; cbn [disjoint_from]; sysnumsS; lia ] ].
 
#[local] Ltac djimgS tag := apply disjoint_from_app_SA;
  [ MST2 tag ident:(P_w) ltac:(eapply warmA_disjoint_img; try eassumption; wnumS) | MST2 tag ident:(P_s) ltac:(sysdjS) ].
#[local] Ltac rwtS MUx WMx H tag := eapply rw_cells_transport; [exact H| exact MUx| exact WMx| djimgS tag].
#[local] Ltac cltS MUx H tag := eapply cell_munchA;
  [ exact MUx | djimgS tag | MST2 tag ident:(P_a0) ltac:(lia) | MST2 tag ident:(P_aw) ltac:(first [ (cbn; lia) | lia ]) | exact H ].

Section MinvcSysSAPf.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).

   
  Hypothesis GS_FRAME : forall m m', glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAS m (wa (shadow_of a)) <> None -> wview psegsAS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv.
   
  Hypothesis ACI_SC_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= AddrAS.d_sc_file
                                  /\ AddrAS.d_sc_file + 65536 <= snd iv.
  Hypothesis ACI_SYS : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= TrampSysStmt.PLAN_TAB AddrAS.d_fabsent
                                  /\ TrampSysStmt.SYS_END AddrAS.d_fabsent <= snd iv.
  Hypothesis ACI_ERRNO : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                    /\ fst iv <= RERRNO_A /\ RERRNO_A + 4 <= snd iv.

  Definition statement : Prop := ltac:(
    let T := eval unfold minvc_sysGA_stmt in (minvc_sysGA_stmt librep hp AI) in
    let F := eval pattern sys_winSA in T in
    lazymatch F with ?k sys_winSA => exact (k windows) end).
  Theorem restore : statement.
  Proof.
    unfold statement; cbv beta.
    intros loc F FB RNG d d' s m m' W S c c' LA LBL errv s' e' MO AOK FBK MU WM WA SI MI' ST' SO' SZ' SCR' V' REL' WF'
           EAR EHV EA EH ET EB EP EC ES EN EST SYS' ERR' SBUF' LR'.
    destruct MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK & AUX
                    & RTC & SZ0 & SW & SHZV & GLOB & VH & (PENm & PENr) & ERRV & SYSC & SBUF & GZB & ASTR).
    fold (LBa F LA LBL) in HP.
     
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB & ATR).
    pose proof (or_introl (B := ac_sp F <= ac_fr F) VLOC0) as VLOC.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_A in ALS.
    pose proof VLOC0 as (cf0 & INF0 & VSZ0). pose proof (FKA _ INF0) as FKB0.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in FKB0.
    assert (INBr : In (ac_buf F) (ac_lb F ++ lib_arenaA LA ++ LBL)) by (apply in_or_app; left; exact INB).
    assert (INBf : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    assert (SUBA : forall b, In b LA -> In b (ac_lb F ++ LA ++ LBL))
      by (intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb).
    assert (SBX : SHB + ATOP / 8 + 512 <= shadow_of (ac_lo F + 4096) /\ shadow_of (ac_sp F) <= HIGHMEM_LO).
    { MST ident:(MS_SBX) ltac:(first [ (eapply stk_sh_bounds; eassumption)
                               | (rewrite !shadow_of_div; pose proof (div8_bounds (ac_lo F + 4096)); pose proof (div8_bounds ATOP);
                                  pose proof (div8_bounds (ac_sp F)); numsS; lia) ]). }
    destruct SBX as (SB1 & SB2).
     
    assert (CHF : forall head ar LA', (forall b, In b LA' -> In b LA) ->
                  arena_chain psegsAS m head ar LA' -> arena_chain psegsAS m' head ar LA').
    { MST ident:(MS_C04_CHAIN) ltac:(
        intros head ar LA'; revert head LA';
        induction ar as [|[b t] ar IH]; intros head LA' SUB CH0; destruct LA' as [|[[b' A] sz] LA']; cbn in CH0 |- *; try exact CH0;
        destruct CH0 as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH0'); repeat (split; [assumption|]);
        exists next; split;
        [ eapply rw_cells_transport; [exact CELLS| exact MU| exact WM|]; cbn;
          apply disjoint_from_app_SA;
          [ MST2 ident:(MS_C04_CHAIN) ident:(P_w) ltac:(eapply warmA_disjoint_hdr with (b := (b', A, sz)); try eassumption;
                                           first [ exact (SUB _ (or_introl eq_refl)) | (unfold ab3_size; cbn; lia) ])
          | MST2 ident:(MS_C04_CHAIN) ident:(P_s) ltac:(pose proof (blkA_range AI (ac_L F) RNG (psa_m s) F LA LBL m _ HP (SUBA _ (SUB _ (or_introl eq_refl)))) as (R1 & _ & _);
                                           unfold ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI, ab3_addr, ab3_size in R1;
                                           cbn [fst snd] in R1; apply sysw_disjoint_outSA; right; lia) ]
        | apply IH; [| exact CH0']; intros b0 Hb0; apply SUB; right; exact Hb0 ]). }
    exists LA, LBL, (Z_to_bv 64 e').
    split; [MST ident:(MS_C01) ltac:(exact V')|]. split; [MST ident:(MS_C02) ltac:(exact REL')|]. split; [MST ident:(MS_C03) ltac:(exact WF')|].
    split; [MST ident:(MS_C04_USE) ltac:(rewrite EAR, EA; apply CHF; [intros b Hb; exact Hb | exact CH])|].
    split; [MST ident:(MS_C05) ltac:(exact SCR')|].
     
    split; [MST ident:(MS_C06_AHEAP) ltac:(
      fold (LBa F LA LBL);
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_frame; [exact HP| exact MU| exact WM|];
      apply Forall_app; split;
      [ eapply Forall_impl; [| exact WA]; intros [l h] X0;
        assert (X : warm_baseA F S (l, h)
                    \/ (loc = true /\ FB + SA_DS_LOC <= l /\ h <= FB + SA_DS_FKN)
                    \/ (loc = true /\ shadow_of FB + A_FK_LSH_LO <= l /\ h <= shadow_of FB + A_FK_LSH_HI))
          by (assert (LC : loc = true \/ loc = false) by (generalize loc; intros [|]; auto);
              destruct LC as [LT|LF];
              [ rewrite LT in X0; cbv beta iota delta [warm_bodyA] in X0;
                destruct X0 as [X0|[X0|X0]]; [ left; exact X0 | right; left; split; [exact LT| exact X0]
                                             | right; right; split; [exact LT| exact X0] ]
              | rewrite LF in X0; left; exact X0 ]);
        clear X0; cbv beta iota delta [warm_baseA] in X; cbn in X |- *;
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_range,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_app_range;
        destruct X as [[X|[X|[X|[X|[X|X]]]]]|[(LT & X)|(LT & X)]];
        [ MST2 ident:(MS_C06_AHEAP) ident:(P_w1) ltac:(left; left; lia)
        | MST2 ident:(MS_C06_AHEAP) ident:(P_w2) ltac:(right; right; left; rewrite !shadow_of_div in X; pose proof (div8_bounds (ac_lo F + 4096));
                                          pose proof (div8_bounds (ac_sp F)); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF;
                                          unfold SHB in X; lia)
        | MST2 ident:(MS_C06_AHEAP) ident:(P_w3) ltac:(
            destruct VLOC as [(cf & INF & VSZ) | VST];
            [ left; right; right; exists cf, (ac_fr F), (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize cf);
              split; [first [ exact (In_LBa_fk _ _ _ _ INF) | (apply In_LBa_fk; exact INF) ]|]; numsS; lia
            | left; left; unfold amem_rng, SHB, HIGHMEM_LO in RV; numsS; lia ])
        | MST2 ident:(MS_C06_AHEAP) ident:(P_w4) ltac:(left; right; left; destruct ACI_FILE as (iv & I1 & I2 & I3); exists iv; split; [exact I1| lia])
        | MST2 ident:(MS_C06_AHEAP) ident:(P_w5) ltac:(left; right; left; destruct ACI_BUF as (iv & I1 & I2 & I3); exists iv; split; [exact I1| lia])
        | MST2 ident:(MS_C06_AHEAP) ident:(P_w6) ltac:(
            right; left; destruct (SI _ X) as (b & Hb & B1 & B2 & B3); exists (to_ablock b); split;
            [ apply In_LBa_l; apply in_or_app; right; apply in_or_app; left; apply In_scr_tailA; exact Hb
            | destruct b as [[p A] n]; unfold ab3_addr, ab3_size in *; cbn in B1, B2, B3 |- *; lia ])
        | MST2 ident:(MS_C06_AHEAP) ident:(P_w7) ltac:(
            destruct (FBK LT) as (FBI & _ & _);
            left; right; right; exists SA_DS_FKC, FB, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC);
            split; [first [ exact (In_LBa_fk _ _ _ _ FBI) | (apply In_LBa_fk; exact FBI) ]|];
            change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) with 1024; numsS; lia)
        | MST2 ident:(MS_C06_AHEAP) ident:(P_w8) ltac:(
            destruct (FBK LT) as (FBI & _ & _);
            assert (FBX : ablk FB (FB + 1024) /\ 8 * (FB / 8) = FB /\ shadow_of FB = FB / 8 + SHB) by (eapply fb_facts; eassumption);
            destruct FBX as (FBA & FB8 & FBS);
            right; right; right; right;
            exists SA_DS_FKC, FB, (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC);
            split; [first [ exact (In_LBa_fk _ _ _ _ FBI) | (apply In_LBa_fk; exact FBI) ]|];
            rewrite FBS in X; change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) with 1024;
            unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF; numsS; lia) ]
      | unfold windows; constructor; [|constructor; [|constructor; [|constructor]]];
        [ left;right;left;destruct ACI_SC_FILE as (iv & I1 & I2 & I3);exists iv;split;[exact I1|cbn [fst snd];lia]
        | MST2 ident:(MS_C06_AHEAP) ident:(P_sys) ltac:(left; right; left; destruct ACI_SYS as (iv & I1 & I2 & I3); exists iv;
                                           split; [exact I1 | cbn [fst snd]; lia])
        | MST2 ident:(MS_C06_AHEAP) ident:(P_errno) ltac:(left; right; left; destruct ACI_ERRNO as (iv & I1 & I2 & I3); exists iv;
                                             split; [exact I1 | cbn [fst snd]; lia]) ] ])|].
    split; [MST ident:(MS_C07) ltac:(exact LR')|].
     
    split; [MST ident:(MS_C08_AEF) ltac:(
      assert (AEF' : aef_cells psegsAS PAEF_BLOCK PAEF_EXT m' d)
        by (destruct AEF as (G1 & G2 & G3 & (rest & LRr & G4)); unfold PAEF_BLOCK, PAEF_EXT in *;
            split; [| split; [| split]];
            [ eapply rw_cells_transport; [exact G1| exact MU| exact WM|]; djimgS ident:(MS_C08_AEF1)
            | eapply rw_cells_transport; [exact G2| exact MU| exact WM|]; djimgS ident:(MS_C08_AEF2)
            | eapply rw_cells_transport; [exact G3| exact MU| exact WM|]; djimgS ident:(MS_C08_AEF3)
            | exists rest; split; [exact LRr|]; eapply rw_cells_transport; [exact G4| exact MU| exact WM|];
              match goal with |- disjoint_from _ _ ?n => replace n with 4096 by reflexivity end;
              djimgS ident:(MS_C08_AEF4) ]);
      unfold aef_cells in *; rewrite EC, ES, EN; exact AEF')|].
    split; [MST ident:(MS_C09) ltac:(exact SO')|].
     
    split; [MST ident:(MS_C10_PAY) ltac:(
      rewrite EP; eapply bytes_at_transport; [exact PAY| exact MU|]; apply disjoint_from_app_SA;
      [ MST2 ident:(MS_C10_PAY) ident:(P_w) ltac:(eapply warmA_disjoint_blk with (b := ac_buf F); try eassumption;
                                     unfold zlength, to_bytes in *; rewrite ?length_map; lia)
      | MST2 ident:(MS_C10_PAY) ident:(P_s) ltac:(pose proof (blkA_range AI (ac_L F) RNG (psa_m s) F LA LBL m (ac_buf F) HP INBf) as (R1 & _ & _);
                                     unfold ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in R1;
                                     apply sysw_disjoint_outSA; right; unfold zlength in *; lia) ])|].
    split; [MST ident:(MS_C11_CFG) ltac:(
      rewrite EC; eapply bytes_at_transport; [exact CFG| exact MU|]; apply disjoint_from_app_SA;
      [ MST2 ident:(MS_C11_CFG) ident:(P_w) ltac:(eapply warmA_disjoint_blk with (b := ac_buf F); try eassumption;
                                     unfold zlength, to_bytes in *; rewrite ?length_map; lia)
      | MST2 ident:(MS_C11_CFG) ident:(P_s) ltac:(pose proof (blkA_range AI (ac_L F) RNG (psa_m s) F LA LBL m (ac_buf F) HP INBf) as (R1 & _ & _);
                                     unfold ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in R1;
                                     apply sysw_disjoint_outSA; right; unfold zlength in *; lia) ])|].
    try rewrite EP. try rewrite EC.
    split; [MST ident:(MS_C12) ltac:(exact IB1)|]. split; [MST ident:(MS_C13) ltac:(exact IB2)|]. split; [MST ident:(MS_C14) ltac:(exact IB3)|].
    split; [MST ident:(MS_C15) ltac:(exact ERR')|].
     
    split; [MST ident:(MS_C16_SPC) ltac:(
      destruct SPC as [U1 U2]; unfold astdout_ptr_cells, A_GOT_STDOUT, A_STDOUT_CONST in *; split;
      [ eapply rw_cells_transport; [exact U1| exact MU| exact WM|]; djimgS ident:(MS_C16_SPC1)
      | eapply rw_cells_transport; [exact U2| exact MU| exact WM|]; djimgS ident:(MS_C16_SPC2) ])|].
    split; [MST ident:(MS_C17) ltac:(exact MI')|]. split; [MST ident:(MS_C18) ltac:(exact ST')|].
     
    split; [MST ident:(MS_C19_AUX) ltac:(
      destruct AUX as (av & vs & r & rnd & C1 & B1 & B2 & ATx & BA & R1 & BR & R2 & XS);
      exists av, vs, r, rnd; split; [| split; [| split]];
      [ unfold RAUXV_CELL in *; eapply rw_cells_transport; [exact C1| exact MU| exact WM|]; djimgS ident:(MS_C19_AUX1)
      | eapply bytes_at_transport; [exact B1| exact MU|]; apply disjoint_from_app_SA;
        [ MST2 ident:(MS_C19_AUX2) ident:(P_w) ltac:(eapply warmA_disjoint_above; try eassumption; lia)
        | MST2 ident:(MS_C19_AUX2) ident:(P_s) ltac:(apply sysw_disjoint_outSA; right; first [ lia | (unfold HIGHMEM_LO in *; lia) | (numsS; lia) ]) ]
      | eapply bytes_at_transport; [exact B2| exact MU|]; apply disjoint_from_app_SA;
        [ MST2 ident:(MS_C19_AUX3) ident:(P_w) ltac:(eapply warmA_disjoint_above; try eassumption; lia)
        | MST2 ident:(MS_C19_AUX3) ident:(P_s) ltac:(apply sysw_disjoint_outSA; right; first [ lia | (unfold HIGHMEM_LO in *; lia) | (numsS; lia) ]) ]
      | repeat (split; [assumption|]); exact XS ])|].
     
    split; [MST ident:(MS_C20_RTC) ltac:(
      revert RTC;
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_asan_mem,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_layoutA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.A_UARGOT,
        shbase_ok, uar_on, ShadowA.A_SHGOT, ShadowA.A_SHVAR, A_UAR;
      intros ((S1 & S2) & U1 & U2 & (M1 & M2 & M3 & M4) & L1 & L2);
      split; [split; [rwtS MU WM S1 ident:(MS_C20_RTCs1)| rwtS MU WM S2 ident:(MS_C20_RTCs2)]|];
      split; [rwtS MU WM U1 ident:(MS_C20_RTCu1)|]; split; [rwtS MU WM U2 ident:(MS_C20_RTCu2)|];
      split; [split; [cltS MU M1 ident:(MS_C20_RTCm1)| split; [cltS MU M2 ident:(MS_C20_RTCm2)| split; [cltS MU M3 ident:(MS_C20_RTCm3)| cltS MU M4 ident:(MS_C20_RTCm4)]]]|];
      split; [rwtS MU WM L1 ident:(MS_C20_RTCl1)| rwtS MU WM L2 ident:(MS_C20_RTCl2)])|].
    split; [MST ident:(MS_C21) ltac:(exact SZ')|].
    split; [MST ident:(MS_C22_SW) ltac:(unfold stk_shw, shw in *; eapply wr_at_transport; [exact SW| exact WM])|].
     
    split; [MST ident:(MS_C23_SHZV) ltac:(
      unfold shz0 in *; eapply u8ro_transport; [exact SHZV| exact MU|]; rewrite repeat_length;
      apply disjoint_from_app_SA;
      [ MST2 ident:(MS_C23_SHZV) ident:(P_w) ltac:(eapply warmA_disjoint_Vsh; eassumption)
      | MST2 ident:(MS_C23_SHZV) ident:(P_s) ltac:(apply sysw_disjoint_outSA; right; rewrite shadow_of_div; pose proof (div8_bounds (V_A F)); numsS; lia) ])|].
     
    split; [MST ident:(MS_C24_GLOB) ltac:(
      apply (GS_FRAME m m' GLOB); intros a (iv & Hiv & Hr);
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI;
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HL;
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in HI;
      assert (Ha : 0 <= a < AddrAS.img_hi) by lia;
      split; [| intros X; apply WM; exact X]; apply MU;
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa_unsigned by (rewrite shadow_of_div; pose proof (div8_bounds a); unfold SHB; lia);
      apply outside_app_SA;
      [ MST2 ident:(MS_C24_GLOB) ident:(P_w) ltac:(
          eapply warmA_outside_shadow; try eassumption;
          first [ lia
                | (intros LT;
                   assert (FBX : ablk FB (FB + 1024) /\ 8 * (FB / 8) = FB /\ shadow_of FB = FB / 8 + SHB) by (eapply fb_facts; eassumption);
                   destruct FBX as (FBA & _ & _); numsS; lia) ])
      | MST2 ident:(MS_C24_GLOB) ident:(P_s) ltac:(apply sysw_outside_outSA; right; rewrite shadow_of_div; pose proof (div8_bounds a); unfold SHB; lia) ])|].
    split; [MST ident:(MS_C25_VH) ltac:(eapply vhull_okA_mono; [exact VH| exact WM| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_refl])|].
     
    split; [MST ident:(MS_C26_PEN) ltac:(
      split; [| exact PENr];
      revert PENm; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA_m;
      intros (ASH & (can & S1 & S2) & (SH & LTc) & STRS);
      split; [| split; [| split]];
      [ eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.ashenv_transport; [exact ASH| exact MU| exact WM|];
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.ashsafe;
        repeat split; djimgS ident:(MS_C26_PEN_ash)
      | exists can;
        split; (eapply rw_cells_transport; [eassumption| exact MU| exact WM|]); cbn [cells_size csize Nat.add];
        cbv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.F_syscalls.got_ssp
             OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.F_syscalls.ssp_guard];
        djimgS ident:(MS_C26_PEN_ssp)
      | split; [| exact LTc];
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.shclean_transport; [exact SH| exact MU| exact WM| | exact LTc];
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.RBstdout))
          with ltac:(let v := eval vm_compute in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.r_rlo OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.RBstdout)) in exact v);
        change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.RBstdout))
          with ltac:(let v := eval vm_compute in (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.r_rhi OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.RBstdout)) in exact v);
        apply disjoint_from_app_SA;
        [ MST2 ident:(MS_C26_PEN_shc) ident:(P_w) ltac:(eapply warmA_disjoint_lowsh; try eassumption; unfold SHB; pose proof (div8_bounds AddrAS.img_hi); lia)
        | MST2 ident:(MS_C26_PEN_shc) ident:(P_s) ltac:(first [ (apply sysw_disjoint_bSA; vm_compute; reflexivity)
                                                | (apply sysw_disjoint_outSA; right; unfold SHB; lia) ]) ]
      | eapply Forall_impl; [| exact STRS]; intros [a str] (B & FBz & A1 & A2 & U & AW); cbn [fst snd] in *;
        split; [| split; [exact FBz| split; [exact A1| split; [exact A2| split]]]];
        [ eapply bytes_at_transport; [exact B| exact MU|];
          rewrite length_app; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb; rewrite length_map;
          cbn [length]; unfold zlength in *;
          apply disjoint_from_app_SA;
          [apply (warmA_disjoint_img AI F FB RNG W S s LA LBL m WA HP SI AOK FBK); clear - A1 A2; lia
          |unfold windows; cbn [disjoint_from]; clear - A1 A2; sysnumsS; repeat split; try exact I; left; lia]
        | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.unpoisoned_munch; [exact U| exact MU|];
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF;
          rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
          apply disjoint_from_app_SA;
          [ MST2 ident:(MS_C26_PEN_unp) ident:(P_w) ltac:(apply (warmA_disjoint_lowsh AI F FB RNG W S s LA LBL m WA HP SI AOK FBK); clear - A1 A2; unfold SHB, zlength in *; Z.div_mod_to_equations; lia)
          | MST2 ident:(MS_C26_PEN_unp) ident:(P_s) ltac:(apply sysw_disjoint_outSA; right; clear - A1 A2; unfold SHB, zlength in *; Z.div_mod_to_equations; lia) ]
        | destruct AW as (AR & AN & RLO & RHI & R1 & R2 & R3 & R4 & SWs); split; [exact AR|]; split; [exact AN|];
          exists RLO, RHI; repeat (split; [assumption|]); unfold shw in *; eapply wr_at_transport; [exact SWs| exact WM] ] ])|].
     
    split; [MST ident:(MS_C27_ERRV) ltac:(first [ reflexivity | (rewrite ET; reflexivity) | (rewrite ET; cbn; reflexivity) ])|].
    split; [MST ident:(MS_C28_SYS) ltac:(first [ (rewrite ET; exact SYS') | exact SYS' ])|].
    split; [MST ident:(MS_C29) ltac:(exact SBUF')|].
    split; [MST ident:(MS_C30_GZ) ltac:(intros i g Hi Hg; rewrite EST; rewrite EH in Hg; exact (GZB i g Hi Hg))|].
     
    MST ident:(MS_C31_ASTR) ltac:(
      destruct ASTR as (saK & CK & AOKK); exists saK; split; [| exact AOKK];
      eapply rw_cells_transport; [exact CK| exact MU| exact WM|];
      try (match goal with |- disjoint_from _ _ ?n => let v := eval vm_compute in n in replace n with v by (vm_compute; reflexivity) end);
      djimgS ident:(MS_C31_ASTR)).
  Qed.

End MinvcSysSAPf.
