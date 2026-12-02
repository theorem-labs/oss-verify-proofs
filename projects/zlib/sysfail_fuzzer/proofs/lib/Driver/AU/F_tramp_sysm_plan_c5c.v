(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac ITree Nodes Decode SysStep MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit Stdio_pure DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysState SysStateFacts SysStateBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt SysCellsP SysWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a RtCellsA Callee6a CalleeIF6a CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require RuntimeRangesAU ShadowKitA A_zallocA A_hclearA A_u32 A_aefXF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import WriteKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StrwF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import F_tramp_sysm_plan_k.

 
Local Ltac fix_ret :=
  match goal with |- context [ret_pc (Z_to_bv 64 ?x)] =>
    replace (ret_pc (Z_to_bv 64 x)) with (Z_to_bv 64 x) by (symmetry; apply ret_pc_even; [lia | reflexivity])
  end.

Section PlanIcpt.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

Lemma plan_lt6_5c : forall kind, kind = 5 -> plan_lt6_P kind false.
Proof.
  intros kind EK. unfold plan_lt6_P.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s n lo ents
    PRE HN EN ICP BAS RIMG RSTK HZ.
  apply Z.eqb_neq in HZ; unfold plan_n2 in HZ.
  unfold PLAN_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in PRE, ICP |- *.
  destruct ICP as (IHI & HML & S47 & S16 & SZK & RT & RTI & (SZS & AWS & WSS)).
  assert (K : kind < 6) by lia.
  destruct PRE as (SC & ST & LO & MI & SEP & TP).
  pose proof (sys_cells_wf _ _ _ _ SC) as WF.
  pose proof SC as SC0.
  assert (H0 : 0 <= 0 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot psegsAUS AddrAUS.d_fabsent m s 0 WF H0)) in SC.
  destruct SC as (_ & _ & CL & CP & _ & _ & _ & _ & CT & _ & _ & _).
  destruct WF as (_ & _ & _ & _ & _ & LL & LP & _ & _ & FL & FP & _ & _).
    unfold SYS_END, PLAN_TAB in SEP.
    pose proof (munch_refl [(bv_unsigned sp - PLAN_DEPTH_A, bv_unsigned sp);
                            (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624));
                            stk_shadow_ivlA sp PLAN_DEPTH_A]%Z m) as MU.
    unfold stk_shadow_ivlA, PLAN_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MU.
    pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m) as MU2.
    pose proof (wmono_refl psegsAUS m) as WM.
    pose proof (conj CT (conj CL (conj CP I))) as KEEP. clear CT CL CP.
    carve_frame 32%nat ST.
    lstep. lstep. lstep. lstep.
     
    match type of MU2 with munch ?W2 m ?m1 =>
      destruct KEEP as (CT & CL & CP & _);
      pose proof (rw_cells_magree psegsAUS _ m m1 _ _ (magree_of_munch psegsAUS W2 m m1 MU2 WM) CT) as CT1;
      pose proof (rw_cells_magree psegsAUS _ m m1 _ _ (magree_of_munch psegsAUS W2 m m1 MU2 WM) CL) as CL1;
      pose proof (rw_cells_magree psegsAUS _ m m1 _ _ (magree_of_munch psegsAUS W2 m m1 MU2 WM) CP) as CP1;
      assert (SC1 : sys_cells psegsAUS AddrAUS.d_fabsent m1 s)
        by (apply (sys_cells_magree psegsAUS _ _ m _ _ (magree_of_munch psegsAUS W2 m m1 MU2 WM)); [| exact SC0];
            intros ? Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP; lia);
      assert (ENm : bv_unsigned a1 <> 0 -> bytes_at psegsAUS m1 (bv_unsigned a1) ents /\
                      length ents = Z.to_nat (zmin n PLAN_MAX) /\
                      buf_apart AddrAUS.d_fabsent PLAN_DEPTH_A (bv_unsigned a1) (zmin n PLAN_MAX) sp tp)
        by (intros A1; destruct (EN A1) as (SRC & LEN & BA); split; [| exact (conj LEN BA)];
            assert (ZM : 0 <= zmin n PLAN_MAX) by (unfold zmin, PLAN_MAX; destruct (n <? 256); lia);
            pose proof BA as BA0; unfold buf_apart, PLAN_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in BA0; destruct BA0 as [B0 | (_ & B1 & _)];
            [ rewrite B0 in LEN; destruct ents as [| b0 ents]; [| cbn in LEN; discriminate LEN];
              apply bytes_at_nil; pose proof (bv_unsigned_in_range 64 a1) as R; unfold bv_modulus in R;
              change (2 ^ Z.of_N 64) with (2 ^ 64) in R; lia
            | apply (bytes_at_transport psegsAUS _ m m1 _ _ SRC MU2); cbn [disjoint_from]; split; [| exact I];
              rewrite LEN; lia ])
    end.
    specialize (CT1 ltac:(intros x Hx; change (Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (s_tab s)))]))
                            with 1536 in Hx; unfold PLAN_TAB in Hx; cbn [outside]; split; [destruct SEP; lia | exact I])).
    specialize (CL1 ltac:(intros x Hx; rewrite map_C4_size, LL in Hx; cbn [outside]; split; [destruct SEP; lia | exact I])).
    specialize (CP1 ltac:(intros x Hx; rewrite map_C4_size, LP in Hx; cbn [outside]; split; [destruct SEP; lia | exact I])).
    clear CT CL CP EN SC0.
    match goal with |- context [MS _ _ _ _ _ ?mm _] =>
      pose proof (munch_refl [(addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent - 1054208 + 1536));
                              (addr! (AddrAUS.d_fabsent + 16), addr! (AddrAUS.d_fabsent + 64));
                              (bv_unsigned sp - PLAN_DEPTH_A, bv_unsigned sp + -32);
                              stk_shadow_ivlA sp PLAN_DEPTH_A]%Z mm) as MU3;
      pose proof (wmono_refl psegsAUS mm) as WM3
    end.
    unfold stk_shadow_ivlA, PLAN_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MU3.
    lstep. lstep. lstep. lstep. lstep. lstep. lstep.
    rewrite (mask_n_eq a1 n HN).
    set (NN := if bv_unsigned a1 =? 0 then 0 else n).
    set (n2 := if NN >? 256 then 256 else NN).
    change (n2 <> 0) in HZ.
    assert (HNN : 0 <= NN < 2 ^ 64) by (unfold NN; destruct (bv_unsigned a1 =? 0); lia).
    evar (TJ : Prop). assert (CONT : plan_join TJ); subst TJ; cycle 1.
    { if_cases K1; zify_cond K1;
      [ set (XJ := Z_to_bv 64 NN) at 1; replace XJ with (Z_to_bv 64 n2)
          by (unfold XJ; f_equal; unfold n2; replace (NN >? 256) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; lia);
              reflexivity)
      | lstep; set (XJ := Z_to_bv 64 256) at 1; replace XJ with (Z_to_bv 64 n2)
          by (unfold XJ; f_equal; unfold n2; destruct (NN >? 256) eqn:E; [reflexivity | rewrite Z.gtb_ltb in E; apply Z.ltb_ge in E; lia]) ]; unfold plan_join in CONT; exact CONT. }
    unfold plan_join.
    all: assert (HN2 : 0 <= n2 <= 256) by (unfold n2; destruct (NN >? 256) eqn:E;
                                           [lia | rewrite Z.gtb_ltb in E; apply Z.ltb_ge in E; lia]).
    all: assert (MODEL : sysm_plan s kind (map bv_unsigned ents) n (bv_unsigned a1 =? 0) =
             with_plan s (firstn (Z.to_nat kind) (s_tab s) ++
                          (if n2 =? 0 then nth (Z.to_nat kind) (s_tab s) []
                           else upd_range (nth (Z.to_nat kind) (s_tab s) []) 0 (firstn (Z.to_nat n2) (map bv_unsigned ents)))
                          :: skipn (S (Z.to_nat kind)) (s_tab s))
                       (setz (s_len s) kind n2) (setz (s_pos s) kind 0))
           by (unfold sysm_plan, NKINDS, PLAN_MAX;
               replace (kind >=? 6) with false by (symmetry; rewrite Z.geb_leb; apply Z.leb_gt; lia); reflexivity).
    all: lstep.
    all: if_cases K2; zify_cond K2.
    all: try (exfalso; clear - K2 HZ; subst n2; destruct (Z.gtb_spec NN 256); lia).
    all: pose proof (sys_cells_wf _ _ _ _ SC1) as WFs.
    all: destruct WFs as (_ & _ & _ & LT & FT & _).
    all: match type of CT1 with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CT1 end.
    all: pose (ko := (256 * Z.to_nat kind)%nat).
    all: assert (HK0 : (ko <= 1536)%nat) by (unfold ko; lia).
    all: assert (HK1 : (Z.to_nat n2 <= 1536 - ko)%nat) by (unfold ko; lia).
     
    all: destruct (rw_cells_CB_split2 psegsAUS _ _ 1536 _ ko HK0 CT1) as [CTa CTb].
    all: destruct (rw_cells_CB_split2 psegsAUS _ _ (1536 - ko) _ (Z.to_nat n2) HK1 CTb) as [CTm CTp].
    all: clear CTb.
    all: subst kind.
    all: rewrite MODEL.
    all: lstep; lstep; lstep; lstep; lstep; lstep.
     
    all: assert (A1 : bv_unsigned a1 <> 0)
            by (intro E; assert (E2 : NN = 0) by (unfold NN; rewrite E; reflexivity);
                assert (E3 : n2 = 0) by (unfold n2; rewrite E2; reflexivity); clear - K2 E2 E3; lia).
    all: destruct (ENm A1) as (SRC & LEN & BA).
    all: assert (NNn : NN = n)
            by (unfold NN; replace (bv_unsigned a1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact A1); reflexivity).
    all: assert (N2z : n2 = zmin n PLAN_MAX)
            by (unfold n2, zmin, PLAN_MAX; rewrite NNn, Z.gtb_ltb; destruct (Z.ltb_spec 256 n); destruct (Z.ltb_spec n 256); lia).
    all: pose proof (Mem.bytes_at_bound _ _ _ _ SRC) as SB0.
    all: rewrite LEN, <- N2z in SB0.
    all: pose proof (bv_unsigned_in_range 64 a1) as AR.
    all: unfold bv_modulus in AR; change (2 ^ Z.of_N 64) with (2 ^ 64) in AR.
    all: unfold buf_apart, PLAN_TAB, SYS_END, PLAN_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in BA; rewrite <- N2z in BA.
    all: rewrite <- (Z_to_bv_unsigned_id a1).
     
    all: assert (N2P : 0 < n2)
           by (abstract (destruct (Z.eq_dec n2 0) as [E | NE];
               [exfalso; apply K2; unfold n2 in *; rewrite NNn in *; first [exact E | destruct (n >? 256); lia]
               | clear - NE HN2; lia])).
    all: pose proof (BAS A1) as BB; unfold buf_asanA in BB; rewrite <- N2z in BB;
         destruct BB as [BZ | (SZB & AWB & WSB & RNB)]; [exfalso; clear - BZ N2P; lia |].
    all: assert (AB47 : bv_unsigned a1 + n2 <= 2 ^ 47)
           by (abstract (destruct AWB as (AMB & _); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB in AMB; clear - AMB HN2; lia)).
    all: unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in HML.
    all: lazymatch type of MU2 with munch ?W0 ?m0 ?mc => lazymatch type of HML with _ <= _ - (32 + ?K) =>
           assert (OUTW : forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO -> outside W0 x)
             by (abstract (intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx;
                 cbn [outside]; repeat split; try exact I; clear - Hx HML; lia));
           assert (SZK1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS mc (bv_unsigned sp + -32) K)
             by (abstract (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZK |- *;
                 eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W0 m0 mc); [lia | lia | lia | exact OUTW | | exact MU2];
                 eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS m0 (bv_unsigned sp - (32 + K)) (32 + K));
                 [lia | lia | lia | lia | lia | exact SZK]))
         end end.
    all: lazymatch type of MU2 with munch ?W0 ?m0 ?mc => lazymatch type of HML with _ <= _ - (32 + ?K) =>
           assert (SZB1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS mc (bv_unsigned a1) n2)
             by (abstract (eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz_munch psegsAUS W0 m0 mc); [lia | exact AB47 | lia | exact OUTW | exact SZB | exact MU2]));
           assert (AWB1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win mc (bv_unsigned a1) n2)
             by (abstract (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefXF.asan_win_wmonoX; [exact AWB | exact WM]))
         end end.
    all: lazymatch type of MU2 with munch ?W0 ?m0 ?mc => lazymatch type of HML with _ <= _ - (32 + ?K) =>
           assert (RT1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA mc)
             by (abstract (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeRangesAU.rt_cellsA_munch; [exact RT | exact MU2 | exact WM |];
                 intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeRangesAU.A_rt_pages in Hx; cbn [outside]; repeat split; try exact I; lia))
         end end.
     
    all: unfold PLAN_TAB, SYS_END in SZS, AWS, WSS.
    all: lazymatch type of CTm with rw_cells _ ?mc ?DST _ => lazymatch type of MU2 with munch ?W0 ?m0 _ =>
           assert (SZD1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS mc DST n2)
             by (abstract (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0_shz psegsAUS); [unfold ko in *; lia | lia |];
                 eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W0 m0 mc);
                   [unfold ko in *; lia | unfold ko in *; lia | lia | exact OUTW | | exact MU2];
                 lazymatch type of SZS with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 _ _ ?P ?LEN =>
                   eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS m0 P LEN DST n2);
                     [unfold ko in *; lia | unfold ko in *; lia | lia | unfold ko in *; lia | lia | exact SZS] end))
         end end.
    all: lazymatch type of CTm with rw_cells _ ?mc ?DST _ => lazymatch type of MU2 with munch ?W0 ?m0 _ =>
           assert (AWD1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win mc DST n2)
             by (abstract (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefXF.asan_win_wmonoX; [| exact WM];
                 eapply (plan_asan_win_sub m0 _ _ DST n2 AWS); unfold ko in *; lia))
         end end.
    all: lazymatch type of CTm with rw_cells _ ?mc ?DST _ => lazymatch type of MU2 with munch ?W0 ?m0 _ =>
           assert (WSD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG DST n2)
             by (abstract (eapply (plan_win_shad_rng_sub RNG _ _ DST n2 WSS); unfold ko in *; lia));
           assert (RND : rng RNG DST n2)
             by (abstract (eapply rng_sub; [exact RIMG | unfold ko in *; lia | unfold ko in *; lia]))
         end end.
     
    all: lazymatch type of MU2 with munch ?W0 ?m0 ?mc => lazymatch type of HML with _ <= _ - (32 + ?K) =>
           pose proof RTI as RTI1; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots in RTI1;
           change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in RTI1;
           destruct RTI1 as (RI1 & RI2 & RI3);
           pose proof (rw_cells_magree psegsAUS _ m0 mc _ _ (magree_of_munch psegsAUS W0 m0 mc MU2 WM) RI1) as RJ1;
           pose proof (rw_cells_magree psegsAUS _ m0 mc _ _ (magree_of_munch psegsAUS W0 m0 mc MU2 WM) RI2) as RJ2;
           pose proof (rw_cells_magree psegsAUS _ m0 mc _ _ (magree_of_munch psegsAUS W0 m0 mc MU2 WM) RI3) as RJ3;
           specialize (RJ1 ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I; lia));
           specialize (RJ2 ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I; lia));
           specialize (RJ3 ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I; lia));
           assert (RTI2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots mc)
             by (abstract (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots; change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS;
                 exact (conj RJ1 (conj RJ2 RJ3))));
           assert (MAPS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped mc (bv_unsigned sp + -32 - K) K)
             by (abstract (eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.stk_mapped mc lo (bv_unsigned sp + -32)); [exact ST | exact IHI | lia | lia]))
         end end.
     
    all: lazymatch type of CTm with rw_cells _ ?mc ?DST [CB _ ?junk] =>
           eapply evtF_cut;
           [ eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefXF.imemcpyA_spec RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc mc lo
                       (bv_unsigned sp + -32) DST (bv_unsigned a1) (Z.to_nat n2) ents junk);
             rewrite ?Z2Nat.id by lia;
             first [ exact ST | exact IHI | exact SRC | exact CTm | exact SZB1 | exact SZD1 | exact AWB1 | exact AWD1
                   | exact RT1 | exact RTI2 | exact MI | exact SZK1 | exact MAPS | exact RIMG | exact RNB | exact RND
                   | exact WSB | exact WSD | reflexivity | (rewrite LEN, N2z; reflexivity)
                   | (f_equal; unfold ko in *; lia)
                   | (eapply rng_sub; [exact RSTK | lia | lia])
                   | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO; unfold ko in *; destruct BA as [BA | (BA & BA2 & _)]; lia) ]
           | ]
         end.
    all: cbv beta; intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4'' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
                               & EMS & MUm & WMm & MIm & DC & SZK2 & ST2); subst ms1.
    all: fix_ret.
    

    all: pose proof (magree_of_munch psegsAUS _ _ _ MUm WMm) as MG.
    all: lazymatch type of MUm with munch [_; _; (?SLO, ?SHI)] _ _ =>
           assert (SHIV : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB <= SLO /\ SHI <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO)
             by (abstract (clear - HML S47;
                 unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO;
                 rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                 rewrite !Z2Nat.id by (Z.div_mod_to_equations; lia);
                 split; Z.div_mod_to_equations; lia))
         end.
    all: unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in SHIV.
    all: pose proof (rw_cells_magree psegsAUS _ _ m' _ _ MG FR) as FR2;
          specialize (FR2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; repeat split; try exact I;
                                destruct SEP; unfold ko in *; lia)).
    all: pose proof (rw_cells_magree psegsAUS _ _ m' _ _ MG CL1) as CL2;
          specialize (CL2 ltac:(intros x Hx; rewrite map_C4_size, LL in Hx; cbn [outside]; repeat split; try exact I;
                                destruct SEP; unfold ko in *; lia)).
    all: pose proof (rw_cells_magree psegsAUS _ _ m' _ _ MG CP1) as CP2;
          specialize (CP2 ltac:(intros x Hx; rewrite map_C4_size, LP in Hx; cbn [outside]; repeat split; try exact I;
                                destruct SEP; unfold ko in *; lia)).
    all: pose proof (rw_cells_magree psegsAUS _ _ m' _ _ MG CTa) as CTa2;
          specialize (CTa2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; repeat split; try exact I;
                                 destruct SEP; unfold ko in *; lia)).
    all: pose proof (rw_cells_magree psegsAUS _ _ m' _ _ MG CTp) as CTp2;
          specialize (CTp2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; repeat split; try exact I;
                                 destruct SEP; unfold ko in *; lia)).
    all: lazymatch type of MUm with munch [_; _; (?SLO, ?SHI)] ?mb ?mc => lazymatch type of MU with munch ?W _ _ =>
           lazymatch W with [_; _; (?TLO, ?THI)] =>
             assert (SHSUB : TLO <= SLO /\ SHI <= THI)
               by (abstract (clear - HML S47;
                   unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz; rewrite !Z.shiftr_div_pow2 by lia;
                   change (2 ^ 3) with 8; rewrite !Z2Nat.id by (Z.div_mod_to_equations; lia);
                   split; Z.div_mod_to_equations; lia))
           end
         end end.
    all: lazymatch type of MUm with munch _ ?mb ?mc => lazymatch type of MU with munch ?W _ _ =>
           assert (MUw : munch W mb mc)
             by (abstract (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *;
                 destruct Hx as (H1 & H2 & H3 & _); clear - H1 H2 H3 SHSUB HN2 HK0 HK1;
                 repeat split; try exact I; unfold ko in *; lia))
         end end.
    all: lazymatch type of MUm with munch _ ?mb ?mc => lazymatch type of MU3 with munch ?W _ _ =>
           assert (MU3w : munch W mb mc)
             by (abstract (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *;
                 destruct Hx as (H1 & H2 & H3 & H4 & _); clear - H1 H2 H3 H4 SHSUB HN2 HK0 HK1;
                 repeat split; try exact I; unfold ko in *; lia))
         end end.
    all: pose proof (munch_trans _ _ _ _ MU MUw) as MUt.
    all: pose proof (munch_trans _ _ _ _ MU3 MU3w) as MU3t.
    all: pose proof (wmono_trans psegsAUS _ _ _ WM WMm) as WMt.
    all: pose proof (wmono_trans psegsAUS _ _ _ WM3 WMm) as WM3t.
    all: clear OUTW SZK1 SZB1 AWB1 RT1 SZD1 AWD1 WSD RND RI1 RI2 RI3 RJ1 RJ2 RJ3 RTI2 MAPS.
     
    all: lazymatch type of MU2 with munch ?W0 ?m0 ?mc => lazymatch type of SZK with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 _ _ _ (32 + ?K) =>
           assert (SZKA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS mc (bv_unsigned sp) (32 + K))
             by (abstract (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZK |- *;
                 refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W0 m0 mc _ _ _ _ _ _ SZK MU2);
                 [lia | lia | lia | intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx;
                                    cbn [outside]; repeat split; try exact I; lia]))
         end end.
     
    all: lazymatch type of SZK2 with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 _ ?mp _ ?K =>
           assert (FRSH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 psegsAUS mp (bv_unsigned sp - (K + 32) + K) 32)
             by (abstract (lazymatch type of SZKA with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 _ ?mc _ _ =>
                   assert (FRS0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 psegsAUS mc (bv_unsigned sp - (K + 32) + K) 32)
                     by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZKA;
                         eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS mc (bv_unsigned sp - (32 + K)) (32 + K));
                         [lia | lia | lia | lia | lia | exact SZKA]) end;
                 unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0, u8ro in FRS0 |- *;
                 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.bytes_at_munch; [exact FRS0 | exact MUm |];
                 intros i Hi; rewrite repeat_length in Hi; clear - Hi HML S47 S16 SEP HN2 N2P;
                 cbn [outside]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB in *;
                 rewrite !Z.shiftr_div_pow2 in * by lia; change (2 ^ 3) with 8 in *;
                 rewrite !Z2Nat.id in * by (Z.div_mod_to_equations; lia);
                 repeat split; try exact I; unfold ko in *; destruct SEP; Z.div_mod_to_equations; lia));
           assert (SZKP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS mp (bv_unsigned sp) (32 + K))
             by (abstract (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZK2 |- *;
                 replace (32 + K) with (K + 32) by lia;
                 apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_app psegsAUS mp (bv_unsigned sp - (K + 32)) K 32);
                 [ lia | lia | lia | clear - S16; Z.div_mod_to_equations; lia | clear - S16; Z.div_mod_to_equations; lia | lia
                 | replace (bv_unsigned sp - (K + 32)) with (bv_unsigned sp + -32 - K) by lia; exact SZK2
                 | exact FRSH ]))
         end.
    all: clear MU2.
     
    all: pose proof (rw_cells_CB_merge2 psegsAUS m' _ _ _ _ _ DC CTp2) as M1.
    all: pose proof (rw_cells_CB_merge2 psegsAUS m' _ _ _ _ _ CTa2 M1) as M2.
    all: replace (ko + (Z.to_nat n2 + (1536 - ko - Z.to_nat n2)))%nat with 1536%nat in M2 by (unfold ko in *; lia).
    all: unfold ko in M2.
    all: rewrite (plan_row_eq (s_tab s) _ ents (Z.to_nat n2)) in M2;
            [| eapply Forall_impl; [| exact FT]; intros r Hr; exact (proj1 Hr) | rewrite LT; unfold NKINDS; cbn; lia | lia
             | rewrite LEN, N2z; reflexivity].
    all: replace (n2 =? 0) with false by (symmetry; apply Z.eqb_neq; intro E; apply K2; unfold n2 in *; rewrite NNn in *;
                                           first [exact E | destruct (n >? 256); lia]).
    all: clear MU MU3 WM WM3 MI FR ST CL1 CP1 MUm WMm MG MUw MU3w CTa CTp CTm M1 DC CTa2 CTp2 CT1.
    all: rename MUt into MU; rename MU3t into MU3; rename WMt into WM; rename WM3t into WM3; rename MIm into MI;
          rename FR2 into FR; rename ST2 into ST; rename CL2 into CL1; rename CP2 into CP1; rename M2 into CT1.
     
     
    all: pose proof (conj CT1 I) as CTK; clear CT1.
    all: match goal with |- context [MS _ _ _ _ _ ?mm _] =>
           pose proof (munch_refl [(addr! (AddrAUS.d_fabsent + 16), addr! (AddrAUS.d_fabsent + 64))]%Z mm) as MU4;
           pose proof (wmono_refl psegsAUS mm) as WM4
         end.
    all: remember (s_len s) as ll eqn:ELL; remember (s_pos s) as pl eqn:EPL.
    all: destruct ll as [|l0 [|l1 [|l2 [|l3 [|l4 [|l5 [|l6 lr]]]]]]]; cbn [length] in LL; try discriminate.
    all: destruct pl as [|p0 [|p1 [|p2 [|p3 [|p4 [|p5 [|p6 pr]]]]]]]; cbn [length] in LP; try discriminate.
    all: cbn [map] in CL1, CP1.
    all: match type of CL1 with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CL1 end.
    all: match type of CP1 with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CP1 end.
    all: lstep.
    all: lstep.
    all: lstep.
    all: lstep.
    all: lstep.
    all: lstep.
    all: lstep; lstep; lstep; lstep; lstep.
    all: release_frame FR ST (bv_unsigned sp).
    all: apply evtF_done; eexists; unfold sys_postA.
    all: do 15 eexists; split; [reflexivity |].
    all: split; [exact MU |]; split; [exact WM |]; split; [exact MI |]; split; [exact ST |].
     
    all: split; [ lazymatch type of MU4 with munch ?W4 ?m4 ?mf =>
                    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZKP |- *;
                    refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W4 m4 mf _ _ _ _ _ _ SZKP MU4);
                    [ lia | lia | lia
                    | intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx; cbn [outside];
                      repeat split; try exact I; clear - Hx; lia ]
                  end |].
    all: refine (sys_cells_plan psegsAUS AddrAUS.d_fabsent _ _ _ s _ _ _ _ (magree_of_munch psegsAUS _ _ _ MU3 WM3) _ SC1 _ _ _).
    all: lazymatch goal with
      | |- sys_wf _ =>
          apply sys_wf_plan;
          [ exact (sys_cells_wf _ _ _ _ SC1)
          | first [exact LT | rewrite tab_set_length by (rewrite LT; unfold NKINDS; cbn; lia); exact LT]
          | first [exact FT
                  | apply tab_set_Forall; [exact FT |];
                    match goal with |- _ /\ Forall _ (upd_range (nth ?k _ _) _ _) =>
                      pose proof (proj1 (Forall_nth _ (s_tab s)) FT k [] ltac:(rewrite LT; unfold NKINDS; cbn; lia)) as RW;
                      cbv beta in RW; destruct RW as [RW1 RW2];
                      split; [rewrite length_upd_range; exact RW1 |
                              apply Forall_upd_range; [exact RW2 | apply Forall_firstn_l; apply bytes_range_l]]
                    end]
          | reflexivity | reflexivity
          | unfold setz; apply tab_set_Forall; [exact FL | unfold PLAN_MAX; lia]
          | unfold setz; apply tab_set_Forall; [exact FP | lia] ]
      | |- forall a, _ =>
          intros a Ha H1 H2; cbn [outside]; repeat split; try exact I; clear - H1 H2 Ha SEP HML S47;
          unfold PLAN_TAB, SYS_END, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB in *;
          rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; destruct SEP; Z.div_mod_to_equations; lia
      | |- rw_cells _ _ _ [CB _ _] =>
          refine (rw_cells_magree psegsAUS _ _ _ _ _ (magree_of_munch psegsAUS _ _ _ MU4 WM4) (proj1 CTK) _);
          intros x Hx; match type of Hx with context [Z.of_nat (cells_size ?cs)] =>
            change (Z.of_nat (cells_size cs)) with 1536 in Hx end;
          unfold PLAN_TAB in Hx; cbn [outside]; split; [clear - Hx; lia | exact I]
      | |- rw_cells _ _ (_ + 16) _ => exact CL1
      | |- rw_cells _ _ (_ + 40) _ => exact CP1
      end.
Qed.

End PlanIcpt.
