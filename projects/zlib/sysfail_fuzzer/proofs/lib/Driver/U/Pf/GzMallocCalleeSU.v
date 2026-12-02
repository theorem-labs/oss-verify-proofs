(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD VmRep KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS LibBlkMap GzMallocCalleeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP ZliftSKitP ZliftReplayZA SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_iface RMalloc_ifaceP RMallocTree RMallocRep SchedRepSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMallocE RF_mallocE TrampMallocSiteSU GzCallConcU DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require USpPres.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation psegsUS := DUSImg.psegsUS.

 
 
 
Lemma malloc_runU : forall garb (d : DS) n,
  ZHooksS.gh_malloc (ZHooksS.hooksS garb) n (ZHooksS.gs0 d) =
    if DslState.aef_bit (DState.d_sched32 d) (DslState.sched_ext (DState.d_cfg d)) (DState.d_alloc_n d)
    then Prog.MRet (None, ZHooksS.gs_with (ZHooksS.gs0 d) (DslBytes.m32 (DState.d_alloc_n d + 1))
                            (DslZlibS.zt_sys (DState.d_t d)) DslZlibS.ENOMEM [ZHooksD.ZD (DState.d_alloc_n d)])
    else Prog.MRet (Some (Z.to_N (DState.d_alloc_n d), garb (DState.d_alloc_n d)),
                    ZHooksS.gs_with (ZHooksS.gs0 d) (DslBytes.m32 (DState.d_alloc_n d + 1))
                      (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d))
                      [ZHooksD.ZA (Z.to_N (DState.d_alloc_n d)) n]).
Proof. intros garb d n. reflexivity. Qed.

Lemma m32_smallU : forall x, 0 <= x < 2^32 -> DslBytes.m32 x = x.
Proof.
  intros x Hx. unfold DslBytes.m32. change DslBytes.ones32 with (Z.ones 32). rewrite Z.land_ones by lia.
  apply Z.mod_small. lia.
Qed.

Lemma Forall_firstnU {A} (P : A -> Prop) : forall n l, Forall P l -> Forall P (firstn n l).
Proof. induction n as [|n IH]; intros [|x l] H; cbn; try constructor; inversion H; subst; [assumption| apply IH; assumption]. Qed.

Lemma sched_ext_okU : forall cfg, Forall (fun b => 0 <= b < 256) cfg -> Forall (fun b => 0 <= b < 256) (DslState.sched_ext cfg).
Proof.
  intros cfg H. destruct cfg as [|a [|b e]]; cbn [DslState.sched_ext]; try constructor.
  inversion H as [|? ? _ H1]; subst. inversion H1 as [|? ? _ H2]; subst.
  rewrite KitFacts.ltakeN_firstn. apply Forall_firstnU. exact H2.
Qed.



Lemma ids_ok_consU : forall (bl : list (N * (bptr * Z))) (t : Z) (pn : bptr * Z), 0 <= t -> t + 1 < 2^32 ->
  Forall (fun x => Z.of_N (fst x) < t) bl -> List.NoDup (map fst bl) ->
  Forall (fun x => Z.of_N (fst x) < DslBytes.m32 (t + 1)) ((Z.to_N t, pn) :: bl)
  /\ List.NoDup (map fst ((Z.to_N t, pn) :: bl)).
Proof.
  intros bl t pn H0 H1 HF HN. rewrite m32_smallU by lia. split.
  - constructor; [cbn [fst]; rewrite Z2N.id by lia; lia|].
    rewrite Forall_forall in *. intros x Hx. pose proof (HF x Hx). lia.
  - cbn [map fst]. constructor; [| exact HN].
    intros Hin. apply in_map_iff in Hin. destruct Hin as (x & Ex & Hx).
    rewrite Forall_forall in HF. pose proof (HF x Hx) as Hlt. rewrite Ex in Hlt. rewrite Z2N.id in Hlt by lia. lia.
Qed.



Ltac lit_normU :=
  repeat match goal with
         | |- context [Z.of_nat ?k] =>
             let v := eval vm_compute in (Z.of_nat k) in
             lazymatch v with Z0 => idtac | Z.pos ?q => lazymatch q with context [Z.of_nat] => fail | _ => idtac end end;
             change (Z.of_nat k) with v
         end;
  cbv beta iota;
  repeat (match goal with
          | |- context [Z.pos_sub ?a ?b] =>
              let v := eval vm_compute in (Z.pos_sub a b) in
              lazymatch v with Z0 => idtac | Z.pos ?q => lazymatch q with context [Pos.sub] => fail | _ => idtac end
                          | Z.neg ?q => lazymatch q with context [Pos.sub] => fail | _ => idtac end end;
              change (Z.pos_sub a b) with v
          | |- context [Z.pos ?p] =>
              progress (let v := eval vm_compute in (Z.pos p) in change (Z.pos p) with v)
          end; cbv beta iota).

 
 
 
Section MallocCalleeU.
  Context {rc : runConstT}.

  Theorem malloc_spec_zSU :
    @GzMallocCalleeS.malloc_spec_zS_stmt rc GzCallConcU.gzc_psegsU GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_RHEAPU
      GzCallConcU.gzc_rpresU GzCallConcU.gzc_lbl_relU GzCallConcU.gzc_sched_repU GzCallConcU.gzc_sched_fpU
      GzCallConcU.gzc_rauxv_okU GzCallConcU.gzc_RATPU GzCallConcU.gzc_prelro0U
      AddrUS.f_tramp_malloc RMalloc_iface.RMALLOC_STACK.
  Proof using Type.
    unfold GzMallocCalleeS.malloc_spec_zS_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d LB LBL n
           lo B HA0 HN PRE.
    destruct PRE as (Hdpre & Hxpre).
    destruct Hdpre as (HR0 & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK).
    destruct Hxpre as (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & HS32 & HAN0 & HANT & HCFG & HIDS).
    subst tp.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (IMH : AddrUS.img_hi <= ATOP) by (eapply Z.le_trans; [| exact AL]; apply Z.leb_le; vm_compute; reflexivity).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. change (2 ^ Z.of_N 64) with (2^64) in RSP.
     
    pose proof HSCH as HSCH'. unfold GzCallConcU.gzc_sched_repU, SchedRepSU.sched_repSU, VmRep.aef_cells in HSCH'.
    destruct HSCH' as (SC1 & SC2 & SC3 & (rest & RL & SC4)).
    assert (TS : TrampMallocSiteSU.tm_schedU m (DState.d_sched32 d) (DState.d_alloc_n d)
                   (DslState.sched_ext (DState.d_cfg d))).
    { unfold TrampMallocSiteSU.tm_schedU.
      split; [exact SC1|]. split; [exact SC2|]. split; [exact SC3|]. split; [exists rest; exact SC4|].
      split; [lia|]. split; [lia|]. exact (sched_ext_okU _ HCFG). }
    pose proof (malloc_runU ZHooksD.G0 d n) as RUN.
    destruct (DslState.aef_bit (DState.d_sched32 d) (DslState.sched_ext (DState.d_cfg d)) (DState.d_alloc_n d)) eqn:AB.
    -  
      apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsUS _ ZHooksD.G0
                      (fun hk => ZHooksS.gh_malloc hk n) d None _ st _ _ RUN)).
      cbn [ZHooksS.gs_log ZHooksS.gs_with rev app].
      refine (TrampMallocSiteSU.tramp_malloc_deny_siteU ra sp gp (Z_to_bv 64 RMallocRep.RATP) t0 t1 t2 s0 s1 a0 a1 a2 a3 a4
                a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m (DState.d_sched32 d) (DState.d_alloc_n d)
                (DslState.sched_ext (DState.d_cfg d)) lo (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d))) _ _ _ [] _ d st _
                TS AB HSTK _ _ eq_refl HERR HMI _).
      + unfold RMalloc_iface.RMALLOC_STACK in HLOD. lia.
      + clear - HATL IMH. lia.
      + intros m' y0 y1 y2 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 MU WM MI' ST' NC' ERR'.
        cbn [ZHooksD.replayD].
        apply ZcLift.implMD_modify_l. apply implM_ret. apply evt_done.
        set (W := TrampMallocSiteSU.tm_windowU sp (Z_to_bv 64 RMallocRep.RATP)) in *.
        pose proof (magree_of_munch psegsUS W m m' MU WM) as AG.
        unfold RMalloc_iface.RMALLOC_STACK in HLOD.
         
        assert (HR1 : RMalloc_iface.RHEAP st (LB ++ LBL) m').
        { apply (RMalloc_ifaceP.RHEAP_frame_proof st (LB ++ LBL) m m' W HR0 MU WM).
          unfold W, TrampMallocSiteSU.tm_windowU. constructor; [left; cbn [fst snd]; clear - HLOD HATL; lia|].
          constructor.
          - right; left. cbn [fst snd]. unfold DUSImg.PAEF_BLOCK.
            unfold RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP. lia.
          - constructor; [| constructor].
            right; left. cbn [fst snd].
            unfold RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP.
            unfold RMallocRep.RATP. rewrite unsigned_lit by lia. lia. }
        assert (AUX1 : RMallocTree.rauxv_ok m' B).
        { apply (RMallocTree.rauxv_ok_frame m m' B W HAUX MU WM).
          unfold W, TrampMallocSiteSU.tm_windowU. constructor; [cbn [fst snd]; split; [clear - HSPB; lia| right; unfold DUSImg.RAUXV_CELL; lia]|].
          constructor; [cbn [fst snd]; unfold DUSImg.PAEF_BLOCK, DUSImg.RAUXV_CELL; split; lia|].
          constructor; [| constructor].
          cbn [fst snd]. unfold RMallocRep.RATP, DUSImg.RAUXV_CELL. rewrite unsigned_lit by lia. split; lia. }
        exists y0, y1, y2, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, F, fc, m', LBL, 0.
        split; [reflexivity|].
        split.
        { unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
          refine (conj (conj MI' (conj ST' (conj AUX1 (conj HR1 (conj HL0 (conj _ (conj _ (conj _ (conj _ _)))))))))
                       (conj (conj HFRM HBRK) (conj HND _))).
          -  
            unfold GzCallConcU.gzc_rpresU, USpPres.rpres. intros a Ha Hcl Hx. apply AG; [exact Ha|].
            assert (NX : ~ GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU (Z_to_bv 64 RMallocRep.RATP) a)
              by (intros HX; apply Hx; right; exact HX).
            unfold GzCallP.gz_xsys, GzCallConcU.gzc_sched_fpU, SchedRepSU.sched_fpSU in NX.
            unfold W, TrampMallocSiteSU.tm_windowU. cbn [outside fst snd].
            split; [| split; [| split; [| exact I]]].
            + destruct Hcl as [Hc|[(Hc1 & _)|(k & Hk & Hr)]]; [clear - Hc; lia| clear - Hc1 IMH HATL HLOD; lia|].
              pose proof (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m k HR0 Hk) as (_ & _ & KB).
              clear - Hr KB HATL HLOD. lia.
            + intros HIN. apply NX. right. right. left. clear - HIN. lia.
            + intros HIN. apply NX. right. left. exact HIN.
          -  
            eapply SysCellsP.sys_cells_magree; [exact AG| | exact HSYS]. intros a Ha.
            unfold W, TrampMallocSiteSU.tm_windowU. cbn [outside fst snd].
            split; [unfold PLAN_TAB, SYS_END in Ha; clear - Ha IMH AL HATL HLOD; lia|].
            split; [unfold PLAN_TAB, SYS_END, DUSImg.PAEF_BLOCK in *; clear - Ha; lia|].
            split; [clear - Ha HSEP3; lia| exact I].
          -  
            exact ERR'.
          -  
            unfold GzCallConcU.gzc_sched_repU, SchedRepSU.sched_repSU, VmRep.aef_cells.
            split; [eapply rw_cells_transport; [exact SC1| exact MU| exact WM|]|].
            { unfold W, TrampMallocSiteSU.tm_windowU. cbn [disjoint_from cells_size csize Nat.add fst snd].
              unfold errno_addr, DUSImg.PAEF_BLOCK, RMallocRep.RATP in *. unfold PLAN_TAB, SYS_END in HSEP3.
              rewrite unsigned_lit by lia. lit_normU.
              clear - HSEP3 HLOD HATL IMH AL; lia. }
            split; [exact NC'|].
            split; [eapply rw_cells_transport; [exact SC3| exact MU| exact WM|]|].
            { unfold W, TrampMallocSiteSU.tm_windowU. cbn [disjoint_from cells_size csize Nat.add fst snd].
              unfold errno_addr, DUSImg.PAEF_BLOCK, RMallocRep.RATP in *. unfold PLAN_TAB, SYS_END in HSEP3.
              rewrite unsigned_lit by lia. lit_normU.
              clear - HSEP3 HLOD HATL IMH AL; lia. }
            exists rest. split; [exact RL|].
            eapply rw_cells_transport; [exact SC4| exact MU| exact WM|].
            unfold W, TrampMallocSiteSU.tm_windowU. cbn [disjoint_from fst snd].
            unfold errno_addr, DUSImg.PAEF_BLOCK, DUSImg.PAEF_EXT, RMallocRep.RATP in *. unfold PLAN_TAB, SYS_END in HSEP3.
            rewrite unsigned_lit by lia. lit_normU.
            clear - HSEP3 HLOD HATL IMH AL; lia.
          -  
            intros k Hk. left. exact Hk.
          -  
            unfold GzCallP.gz_ids_ok in *. destruct HIDS as [HID1 HID2]. split; [| exact HID2].
            rewrite Forall_forall in *. intros x Hx. pose proof (HID1 x Hx) as Hlt. cbn.
            rewrite m32_smallU by lia. lia. }
        split; [reflexivity|]. split; [reflexivity|]. reflexivity.
    -  
      apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsUS _ ZHooksD.G0
                      (fun hk => ZHooksS.gh_malloc hk n) d _ _ st _ _ RUN)).
      cbn [ZHooksS.gs_log ZHooksS.gs_with rev app].
      refine (TrampMallocSiteSU.tramp_malloc_grant_siteU RF_mallocE.rmalloc_spec_e ra sp gp (Z_to_bv 64 RMallocRep.RATP)
                t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                (DState.d_sched32 d) (DState.d_alloc_n d) (DslState.sched_ext (DState.d_cfg d)) n lo B
                (Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d))) st (LB ++ LBL) _ _ _ (Z.to_N (DState.d_alloc_n d)) [] _ d _
                TS AB HR0 HAUX HSPB HSTK HATL HLOD _ eq_refl HERR HMI _ HN _).
      + clear - HATL IMH. lia.
      + rewrite <- HA0. symmetry. apply Z_to_bv_bv_unsigned.
      + intros m1 p s' ms' MU WM NC1 HPOST.
        cbn [ZHooksD.replayD].
        apply ZcLift.implMD_modify_l. apply implM_ret. apply evt_done.
        destruct HPOST as (u0 & u1 & u2 & ua0 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & m3 & errv'
                           & Ems & MI3 & ST3 & ERR3 & AUX3 & PRES & FA & SO & RES & ERRE & BRK').
        destruct RES as (A & junk & EA0 & RR & RH3 & CB3 & _).
        subst ms' ua0.
        set (W := TrampMallocSiteSU.tm_windowU sp (Z_to_bv 64 RMallocRep.RATP)) in *.
        pose proof (magree_of_munch psegsUS W m m1 MU WM) as AG.
        assert (AG2 : magree psegsUS (RMalloc_iface.rclient_addr (LB ++ LBL) (bv_unsigned sp)) m1 m3) by exact PRES.
        unfold RMalloc_iface.RMALLOC_STACK in HLOD.
         
        assert (ERRV : errv' = Z_to_bv 64 (DslZlibS.zt_errno (DState.d_t d))).
        { destruct ERRE as [E|[HU _]]; [exact E| exfalso; exact (HBRK HU)]. }
        subst errv'.
        destruct HIDS as [HID1 HID2].
        pose proof (ids_ok_consU (DState.d_blocks d) (DState.d_alloc_n d) (p, n) HAN0 ltac:(lia) HID1 HID2) as IDS.
        exists u0, u1, u2, ua1, ua2, ua3, ua4, ua5, ua6, ua7, u3, u4, u5, u6, F, fc, m3, ((p, A, n) :: LBL), A.
        split; [reflexivity|].
        split.
        { unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
          refine (conj (conj MI3 (conj ST3 (conj AUX3 (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))
                       (conj (conj HFRM (BRK' HBRK)) (conj _ _))).
          -  
            eapply RMalloc_iface.RHEAP_perm; [exact RH3| apply Permutation_middle].
          -  
            change (LibBlkMap.lbl_rel ((Z.to_N (DState.d_alloc_n d), (p, n)) :: DState.d_blocks d) ((p, A, n) :: LBL)).
            split; [reflexivity|]. split; [reflexivity| exact HL0].
          -  
            unfold GzCallConcU.gzc_rpresU, USpPres.rpres. intros a Ha Hcl Hx.
            destruct (AG2 a Ha Hcl) as [E2 V2].
            assert (OW : outside W a).
            { assert (NX : ~ GzCallP.gz_xsys GzCallConcU.gzc_SYS_BU GzCallConcU.gzc_sched_fpU (Z_to_bv 64 RMallocRep.RATP) a)
                by (intros HX; apply Hx; right; exact HX).
              unfold GzCallP.gz_xsys, GzCallConcU.gzc_sched_fpU, SchedRepSU.sched_fpSU in NX.
              unfold W, TrampMallocSiteSU.tm_windowU. cbn [outside fst snd].
              split; [| split; [| split; [| exact I]]].
              + destruct Hcl as [Hc|[(Hc1 & _)|(k & Hk & Hr)]]; [clear - Hc; lia| clear - Hc1 IMH HATL HLOD; lia|].
                pose proof (GzCallConcU.gzc_rheap_belowU st (LB ++ LBL) m k HR0 Hk) as (_ & _ & KB).
                clear - Hr KB HATL HLOD. lia.
              + intros HIN. apply NX. right. right. left. clear - HIN. lia.
              + intros HIN. apply NX. right. left. exact HIN. }
            destruct (AG a Ha OW) as [E1 V1]. split; [congruence| auto].
          -  
            eapply SysCellsP.sys_cells_magree; [exact AG2| |].
            { intros a Ha. right. left. unfold PLAN_TAB, SYS_END in Ha. split; [clear - Ha; lia|].
              unfold RMalloc_iface.ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO,
                RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP. clear - Ha; lia. }
            eapply SysCellsP.sys_cells_magree; [exact AG| | exact HSYS]. intros a Ha.
            unfold W, TrampMallocSiteSU.tm_windowU. cbn [outside fst snd].
            split; [unfold PLAN_TAB, SYS_END in Ha; clear - Ha IMH AL HATL HLOD; lia|].
            split; [unfold PLAN_TAB, SYS_END, DUSImg.PAEF_BLOCK in *; clear - Ha; lia|].
            split; [clear - Ha HSEP3; lia| exact I].
          -  
            exact ERR3.
          -  
            eapply SchedRepSU.sched_repSU_magree; [exact AG2| |].
            { intros a Ha. right. left. unfold SchedRepSU.sched_fpSU, DUSImg.PAEF_BLOCK, DUSImg.PAEF_EXT in Ha.
              split; [clear - Ha; lia|].
              unfold RMalloc_iface.ralloc_static, RMallocRep.RLIBC, RMallocRep.RCTX, RMallocRep.RERRNO,
                RMallocRep.RSSP_GUARD, RMallocRep.RGOT_SSP. clear - Ha; lia. }
            unfold SchedRepSU.sched_repSU, VmRep.aef_cells.
            split; [eapply rw_cells_transport; [exact SC1| exact MU| exact WM|]|].
            { unfold W, TrampMallocSiteSU.tm_windowU. cbn [disjoint_from cells_size csize Nat.add fst snd].
              unfold errno_addr, DUSImg.PAEF_BLOCK, RMallocRep.RATP in *. unfold PLAN_TAB, SYS_END in HSEP3.
              rewrite unsigned_lit by lia. lit_normU.
              clear - HSEP3 HLOD HATL IMH AL; lia. }
            split; [exact NC1|].
            split; [eapply rw_cells_transport; [exact SC3| exact MU| exact WM|]|].
            { unfold W, TrampMallocSiteSU.tm_windowU. cbn [disjoint_from cells_size csize Nat.add fst snd].
              unfold errno_addr, DUSImg.PAEF_BLOCK, RMallocRep.RATP in *. unfold PLAN_TAB, SYS_END in HSEP3.
              rewrite unsigned_lit by lia. lit_normU.
              clear - HSEP3 HLOD HATL IMH AL; lia. }
            exists rest. split; [exact RL|].
            eapply rw_cells_transport; [exact SC4| exact MU| exact WM|].
            unfold W, TrampMallocSiteSU.tm_windowU. cbn [disjoint_from fst snd].
            unfold errno_addr, DUSImg.PAEF_BLOCK, DUSImg.PAEF_EXT, RMallocRep.RATP in *. unfold PLAN_TAB, SYS_END in HSEP3.
            rewrite unsigned_lit by lia. lit_normU.
            clear - HSEP3 HLOD HATL IMH AL; lia.
          -  
            intros k Hk. left. right. exact Hk.
          -  
            exact (proj2 IDS).
          - exact IDS. }
         
        split; [reflexivity|].
        exists (p, A, n), junk.
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exact CB3.
  Qed.
End MallocCalleeU.
