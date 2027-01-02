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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA A_hclearA A_u32 A_imemsetXF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import TrampSysStmt2SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import WriteKitP ReadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StrwF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Local Ltac fix_ret :=
  match goal with |- context [ret_pc (Z_to_bv 64 ?x)] =>
    replace (ret_pc (Z_to_bv 64 x)) with (Z_to_bv 64 x) by (symmetry; apply ret_pc_even; [lia | reflexivity])
  end.

 
Lemma rst_bytes_eq : forall (b : list Z) k, (k <= length b)%nat ->
  map (Z_to_bv 8) (upd_range b 0 (repeat 0 k)) = repeat (Z_to_bv 8 0) k ++ skipn k (map (Z_to_bv 8) b).
Proof.
  intros b k Hk. unfold upd_range. change (Z.to_nat 0) with 0%nat.
  assert (E : firstn (length b - 0) (repeat 0%Z k) = repeat 0%Z k)
    by (apply firstn_all2; rewrite repeat_length, Nat.sub_0_r; exact Hk).
  rewrite E, repeat_length, firstn_O. cbn [app Nat.add]. rewrite map_app, map_repeat, map_skipn'. reflexivity.
Qed.

 
Lemma rst_join : forall segs m A cs1 cs2,
  rw_cells segs m A cs1 -> rw_cells segs m (A + Z.of_nat (cells_size cs1)) cs2 -> rw_cells segs m A (cs1 ++ cs2).
Proof.
  intros segs m A cs1 cs2 [[W1 B1] (H0 & H1 & H2)] [[W2 B2] (K0 & K1 & K2)].
  split.
  - split; [apply cells_wf_app; split; assumption|].
    rewrite cells_bytes_app. apply bytes_at_app. split; [exact B1|]. rewrite (cells_bytes_length cs1 W1). exact B2.
  - rewrite cells_size_app, Nat2Z.inj_add. split; [lia|]. split; [lia|]. intros i Hi.
    destruct (Z.ltb_spec i (Z.of_nat (cells_size cs1))) as [L|L].
    + apply H2. lia.
    + replace (A + i) with (A + Z.of_nat (cells_size cs1) + (i - Z.of_nat (cells_size cs1))) by lia. apply K2. lia.
Qed.

 
Lemma rst_to_CB : forall segs m A cs,
  rw_cells segs m A cs -> rw_cells segs m A [CB (cells_size cs) (cells_bytes cs)].
Proof.
  intros segs m A cs R. pose proof R as [[W _] _].
  refine (rw_cells_same_bytes segs m A cs _ _ _ _ R).
  - cbn. split; [apply cells_bytes_length; exact W | exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. reflexivity.
  - cbn [cells_size csize]. lia.
Qed.

 
Lemma sys_wf_rst : forall s, sys_wf s -> sys_wf (sysm_reset s).
Proof.
  intros s WF. unfold sysm_reset. cbv zeta.
  pose proof (sys_wf_absent _ false (sys_wf_truncate s 0 WF ltac:(lia))) as W.
  set (t := with_absent (file_truncate s 0) false) in *.
  destruct W as (LB & BB & _ & LT & FT & _ & _ & _ & SZ & _).
  unfold sys_wf. cbn [s_absent s_size s_bytes s_fds s_tab s_len s_pos s_calls].
  refine (conj LB (conj BB (conj (repeat_length _ _) (conj LT (conj FT (conj eq_refl (conj eq_refl (conj eq_refl
           (conj SZ (conj _ (conj _ (conj _ _)))))))))))).
  - unfold zeros6. apply Forall_forall. intros x Hx. apply repeat_spec in Hx. subst x. unfold PLAN_MAX. lia.
  - unfold zeros6. apply Forall_forall. intros x Hx. apply repeat_spec in Hx. subst x. lia.
  - unfold zeros6. apply Forall_forall. intros x Hx. apply repeat_spec in Hx. subst x. lia.
  - apply Forall_forall. intros x Hx. apply repeat_spec in Hx. subst x. cbn. lia.
Qed.



Lemma sys_cells_rst : forall segs B P m m' s b,
  sys_wf (mkSys false 0 b (repeat desc_zero (Z.to_nat NFD)) (s_tab s) zeros6 zeros6 zeros6) ->
  magree segs P m m' ->
  (forall a, PLAN_TAB B <= a < SYS_END B -> ~ (B <= a < B + 1624) -> ~ (FBYTES B <= a < FBYTES B + 1048576) -> P a) ->
  sys_cells segs B m s ->
  rw_cells segs m' B [C1 (Z_to_bv 8 0)] ->
  rw_cells segs m' (B + 8)
    ([C8 (Z_to_bv 64 0)] ++ map (fun v => C4 (Z_to_bv 64 v)) zeros6 ++ map (fun v => C4 (Z_to_bv 64 v)) zeros6
     ++ map (fun v => C4 (Z_to_bv 64 v)) zeros6 ++ concat (map desc_cells (repeat desc_zero (Z.to_nat NFD)))) ->
  rw_cells segs m' (FBYTES B) [CB 1048576 (map (Z_to_bv 8) b)] ->
  sys_cells segs B m' (mkSys false 0 b (repeat desc_zero (Z.to_nat NFD)) (s_tab s) zeros6 zeros6 zeros6).
Proof.
  intros segs B P m m' s b WF' HM HP SC HA HR HB.
  destruct SC as (_ & _ & CT & _ & (sj & CS) & _).
  unfold sys_cells. cbn [s_absent s_size s_bytes s_fds s_tab s_len s_pos s_calls b2z].
  unfold PLAN_TAB, SYS_END, FBYTES, SINK in *.
  refine (conj HA (conj HR (conj (rw_cells_magree segs P m m' _ _ HM CT _)
         (conj HB (conj (ex_intro _ sj (rw_cells_magree segs P m m' _ _ HM CS _)) WF'))))).
  - intros a Ha. cbn [cells_size csize] in Ha. apply HP; lia.
  - intros a Ha. cbn [cells_size csize] in Ha. apply HP; lia.
Qed.



 
Lemma rsk_asan_win_sub : forall (m : word -> option byte) P n P' n',
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m P n -> P <= P' -> 0 <= n' -> P' + n' <= P + n ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m P' n'.
Proof.
  intros m P n P' n' (AR & NB & RLO & RHI & A1 & A2 & A3 & A4 & SW) H1 H2 H3.
  split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng in *; lia|]. split; [lia|].
  exists RLO, RHI. split; [exact A1|]. split; [exact A2|]. split; [lia|]. split; [lia| exact SW].
Qed.

 
Lemma rsk_win_shad_rng_sub : forall (RNG : footprint) P n P' n',
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG P n -> 0 <= P -> P <= P' -> 0 <= n' -> P' + n' <= P + n ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG P' n'.
Proof.
  intros RNG P n P' n' H HP H1 H2 H3. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng in *.
  eapply rng_sub; [exact H | |];
    rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.shad_div; Z.div_mod_to_equations; lia.
Qed.

 
Lemma rst_stk_mapped : forall m lo hi a n,
  stk psegsAUS m lo hi -> AddrAUS.img_hi <= lo -> lo <= a -> a + n <= hi ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m a n.
Proof.
  intros m lo hi a n (S0 & S1 & S2) HI L1 L2 x Hx.
  destruct (S2 (bv_unsigned x) ltac:(lia)) as (_ & b & Hb).
  unfold wa in Hb. rewrite (Z_to_bv_bv_unsigned x) in Hb.
  rewrite ref_mrd_overlay in Hb by lia. rewrite Hb. discriminate.
Qed.

 
Lemma rst_asan_win_wmonoX : forall (m m' : word -> option byte) P n,
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m P n -> wmono psegsAUS m m' ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m' P n.
Proof.
  intros m m' P n (AR & NB & RLO & RHI & A1 & A2 & A3 & A4 & SW) WM. split; [exact AR|]. split; [exact NB|].
  exists RLO, RHI. split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact A4|].
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowWrA.shw in *. change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in *.
  exact (wr_at_transport psegsAUS m m' _ _ SW WM).
Qed.

 
Definition rsk_join (P : Prop) : Prop := P.

Section FP1.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
Variable RNG : footprint.
Hypothesis RIMG : rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo).

Lemma rst_tail : forall (ra ra0 sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m mx : word -> option byte) (s : sysS) (lo : Z) (b : list Z)
    (x1 : byte) (x8 : word) (j72 j1536 : list byte),
  sys_cells psegsAUS AddrAUS.d_fabsent m s ->
  sys_wf (mkSys false 0 b (repeat desc_zero (Z.to_nat NFD)) (s_tab s) zeros6 zeros6 zeros6) ->
  sysm_reset s = mkSys false 0 b (repeat desc_zero (Z.to_nat NFD)) (s_tab s) zeros6 zeros6 zeros6 ->
  (addr! (AddrAUS.d_fabsent + 1624) <= bv_unsigned sp - RESET_DEPTH_A \/ bv_unsigned sp <= addr! (AddrAUS.d_fabsent - 1054208)) ->
  lo <= bv_unsigned sp - RESET_DEPTH_A ->
  munch [(bv_unsigned sp - RESET_DEPTH_A, bv_unsigned sp); (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624)); stk_shadow_ivlA sp RESET_DEPTH_A] m mx ->
  munch [(bv_unsigned sp - RESET_DEPTH_A, bv_unsigned sp); (AddrAUS.d_fabsent, addr! (AddrAUS.d_fabsent + 1624));
         (addr! (AddrAUS.d_fabsent - 1052672), addr! (AddrAUS.d_fabsent - 1052672 + 1048576))] m mx ->
  wmono psegsAUS m mx -> mem_inv psegsAUS mx -> stk psegsAUS mx lo (bv_unsigned sp + -16) ->
  rw_cells psegsAUS mx (bv_unsigned sp + -16) [C8 s0; C8 ra] ->
  rw_cells psegsAUS mx AddrAUS.d_fabsent [C1 x1] ->
  rw_cells psegsAUS mx (addr! (AddrAUS.d_fabsent + 8)) [C8 x8] ->
  rw_cells psegsAUS mx (addr! (AddrAUS.d_fabsent + 16)) [CB 72 j72] ->
  rw_cells psegsAUS mx (addr! (AddrAUS.d_fabsent + 88)) [CB 1536 j1536] ->
  rw_cells psegsAUS mx (addr! (AddrAUS.d_fabsent - 1052672)) [CB 1048576 (map (Z_to_bv 8) b)] ->
  AddrAUS.img_hi <= lo -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= bv_unsigned sp - RESET_DEPTH_A -> bv_unsigned sp <= 2 ^ 47 ->
  bv_unsigned sp mod 16 = 0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS mx (bv_unsigned sp) RESET_DEPTH_A ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA mx -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots mx -> sys_asanA mx RNG ->
  rng RNG lo (bv_unsigned sp - lo) ->
  evtF psegsAUS RNG (fun ms' => exists r, sys_postA RESET_DEPTH_A []
                 (fun m' => sys_cells psegsAUS AddrAUS.d_fabsent m' (sysm_reset s))
                 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r ms')
    (MS (mkR ra0 (Z_to_bv 64 (bv_unsigned sp + -16)) gp tp t0 t1 t2 (Z_to_bv 64 AddrAUS.d_fabsent) s1 a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sysm_reset + 0x38))) fc None mx (seg_rom psegsAUS)).
Proof.
  intros until j1536. intros SC0 WF' RST SEP LO MU MU3 WM MI ST FR CA CSZ CI CD FB IHI HML S47 S16 SZKX RT RTI SAS RSTK.
  unfold stk_shadow_ivlA, RESET_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in SEP, LO, MU, MU3, HML, SZKX |- *.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in HML.
  destruct SAS as (SZS & AWS & WSS).
   
  pose proof (conj FB I) as FBK. clear FB.
  pose proof (munch_refl [(AddrAUS.d_fabsent, addr! (AddrAUS.d_fabsent + 1624)); (bv_unsigned sp - (16 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK), bv_unsigned sp + -16)] mx) as MU4.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MU4.
  pose proof (wmono_refl psegsAUS mx) as WM4.
  lstep. lstep.
  lstep. lstep. lstep. lstep.
   
  lazymatch type of MU4 with munch ?W0 ?m0 ?mc => lazymatch type of HML with _ <= _ - (16 + ?K) =>
    assert (OUTW : forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO -> outside W0 x)
      by (intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx;
          cbn [outside]; repeat split; try exact I; clear - Hx HML; lia);
    assert (SZKA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS mc (bv_unsigned sp) (16 + K))
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZKX |- *;
          eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W0 m0 mc); [lia | lia | lia | exact OUTW | exact SZKX | exact MU4]);
    assert (SZK1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS mc (bv_unsigned sp + -16) K)
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZKA |- *;
          eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS mc (bv_unsigned sp - (16 + K)) (16 + K));
          [lia | lia | lia | lia | lia | exact SZKA]);
    assert (RT1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA mc)
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.rt_cellsA_munch; [exact RT | exact MU4 | exact WM4 |];
          intros x Hx; cbn [outside]; repeat split; try exact I; lia);
    pose proof RTI as RTI1; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots in RTI1;
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in RTI1;
    destruct RTI1 as (RI1 & RI2 & RI3);
    pose proof (rw_cells_magree psegsAUS _ m0 mc _ _ (magree_of_munch psegsAUS W0 m0 mc MU4 WM4) RI1) as RJ1;
    pose proof (rw_cells_magree psegsAUS _ m0 mc _ _ (magree_of_munch psegsAUS W0 m0 mc MU4 WM4) RI2) as RJ2;
    pose proof (rw_cells_magree psegsAUS _ m0 mc _ _ (magree_of_munch psegsAUS W0 m0 mc MU4 WM4) RI3) as RJ3;
    specialize (RJ1 ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I; lia));
    specialize (RJ2 ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I; lia));
    specialize (RJ3 ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I; lia));
    assert (RTI2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots mc)
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots; change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS;
          exact (conj RJ1 (conj RJ2 RJ3)));
    assert (MAPS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped mc (bv_unsigned sp + -16 - K) K)
      by (eapply (rst_stk_mapped mc lo (bv_unsigned sp + -16)); [exact ST | exact IHI | lia | lia]);
    assert (SAS1 : sys_asanA mc RNG)
      by (unfold sys_asanA; unfold PLAN_TAB, SYS_END in SZS, AWS, WSS |- *; split; [| split; [| exact WSS]];
          [ eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W0 m0 mc); [lia | lia | lia | exact OUTW | exact SZS | exact MU4]
          | eapply rst_asan_win_wmonoX; [exact AWS | exact WM4] ])
  end end.
  pose proof SAS1 as (SZS1 & AWS1 & WSS1); unfold PLAN_TAB, SYS_END in SZS1, AWS1, WSS1.
  lazymatch type of CD with rw_cells _ ?mc ?DST _ =>
    assert (SZD1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS mc DST 1536)
      by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0_shz psegsAUS); [lia | lia |];
          lazymatch type of SZS1 with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 _ _ ?P ?LEN =>
            eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS mc P LEN DST 1536); [lia | lia | lia | lia | lia | exact SZS1] end);
    assert (AWD1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win mc DST 1536)
      by (eapply (rsk_asan_win_sub mc _ _ DST 1536 AWS1); lia);
    assert (WSD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG DST 1536)
      by (eapply (rsk_win_shad_rng_sub RNG _ _ DST 1536 WSS1); lia);
    assert (RND : rng RNG DST 1536)
      by (eapply rng_sub; [exact RIMG | lia | lia])
  end.
   
  lazymatch type of CD with rw_cells _ ?mc ?DST [CB _ ?junk] =>
    eapply evtF_cut;
    [ eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_imemsetXF.imemsetA_spec RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc mc lo
                (bv_unsigned sp + -16) DST 0 (Z.to_nat 1536) junk);
      rewrite ?Z2Nat.id by lia;
      first [ exact ST | exact IHI | exact CD | exact SZD1 | exact AWD1 | exact RT1 | exact RTI2 | exact MI
            | exact SZK1 | exact MAPS | exact RIMG | exact RND | exact WSD | reflexivity
            | (f_equal; lia) | (eapply rng_sub; [exact RSTK | lia | lia])
            | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO; lia) | lia ]
    | ]
  end.
  cbv beta; intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
                        & EMS & MUm & WMm & MIm & DC & SZK2 & ST2); subst ms1.
  fix_ret.
  change (0 mod 256) with 0 in DC.
   
  pose proof (magree_of_munch psegsAUS _ _ _ MUm WMm) as MG.
  pose proof (rw_cells_magree psegsAUS _ _ m' _ _ MG CA) as CA2;
    specialize (CA2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; repeat split; try exact I; lia)).
  pose proof (rw_cells_magree psegsAUS _ _ m' _ _ MG CSZ) as CSZ2;
    specialize (CSZ2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; repeat split; try exact I; lia)).
  pose proof (rw_cells_magree psegsAUS _ _ m' _ _ MG CI) as CI2;
    specialize (CI2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; repeat split; try exact I; lia)).
  pose proof (rw_cells_magree psegsAUS _ _ m' _ _ MG FR) as FR2;
    specialize (FR2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; repeat split; try exact I; lia)).
  match type of MU with munch ?W ?ma ?mb => match type of MUm with munch _ _ ?mc =>
    assert (MUw : munch W mb mc)
      by (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *; repeat split; try exact I; lia)
  end end.
  match type of MU3 with munch ?W ?ma ?mb => match type of MUm with munch _ _ ?mc =>
    assert (MU3w : munch W mb mc)
      by (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *; repeat split; try exact I; lia)
  end end.
  match type of MU4 with munch ?W ?ma ?mb => match type of MUm with munch _ _ ?mc =>
    assert (MU4w : munch W mb mc)
      by (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *; repeat split; try exact I; lia)
  end end.
  pose proof (munch_trans _ _ _ _ MU MUw) as MUt.
  pose proof (munch_trans _ _ _ _ MU3 MU3w) as MU3t.
  pose proof (munch_trans _ _ _ _ MU4 MU4w) as MU4t.
  pose proof (wmono_trans psegsAUS _ _ _ WM WMm) as WMt.
  pose proof (wmono_trans psegsAUS _ _ _ WM4 WMm) as WM4t.
   
  lazymatch type of SZK2 with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 _ ?mp _ ?K =>
    assert (FRSH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 psegsAUS mp (bv_unsigned sp - (K + 16) + K) 16)
      by (lazymatch type of SZKA with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 _ ?mc _ _ =>
            assert (FRS0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 psegsAUS mc (bv_unsigned sp - (K + 16) + K) 16)
              by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZKA;
                  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS mc (bv_unsigned sp - (16 + K)) (16 + K));
                  [lia | lia | lia | lia | lia | exact SZKA]) end;
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0, u8ro in FRS0 |- *;
          eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.bytes_at_munch; [exact FRS0 | exact MUm |];
          intros i Hi; rewrite repeat_length in Hi; clear - Hi HML S47 S16 SEP;
          cbn [outside]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB in *;
          rewrite !Z.shiftr_div_pow2 in * by lia; change (2 ^ 3) with 8 in *;
          rewrite !Z2Nat.id in * by (Z.div_mod_to_equations; lia);
          repeat split; try exact I; destruct SEP; Z.div_mod_to_equations; lia);
    assert (SZKP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS mp (bv_unsigned sp) (16 + K))
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZK2 |- *;
          replace (16 + K) with (K + 16) by lia;
          apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_app psegsAUS mp (bv_unsigned sp - (K + 16)) K 16);
          [ lia | lia | lia | clear - S16; Z.div_mod_to_equations; lia | clear - S16; Z.div_mod_to_equations; lia | lia
          | replace (bv_unsigned sp - (K + 16)) with (bv_unsigned sp + -16 - K) by lia; exact SZK2
          | exact FRSH ])
  end.
  clear MUw MU3w MU4w MUm WMm MG MU MU3 MU4 WM WM4 CA CSZ CI FR ST CD.
  pose proof (munch_refl [(AddrAUS.d_fabsent, addr! (AddrAUS.d_fabsent + 1624))] m') as MU5.
  change (Z.to_nat 1536) with 1536%nat in DC.
   
  lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
   
  lstep. lstep. lstep. lstep.
  release_frame FR2 ST2 (bv_unsigned sp).
  apply evtF_done. eexists. unfold sys_postA.
  do 15 eexists. split; [reflexivity |].
  split; [exact MUt |]. split; [exact WMt |]. split; [exact MIm |]. split; [exact ST2 |].
  split; [ lazymatch type of MU5 with munch ?W4 ?m4 ?mf =>
             unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZKP |- *;
             refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W4 m4 mf _ _ _ _ _ _ SZKP MU5);
             [ lia | lia | lia
             | intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx; cbn [outside];
               repeat split; try exact I; clear - Hx; lia ]
           end |].
  rewrite RST.
  eapply (sys_cells_rst psegsAUS _ _ m _ s b WF' (magree_of_munch psegsAUS _ m _ MU3t WMt)).
  - intros a Ha H1 H2. unfold PLAN_TAB, SYS_END, FBYTES in *. cbn [outside].
    repeat split; try exact I; destruct SEP; lia.
  - exact SC0.
  - exact CA2.
  - pose proof (rst_join _ _ _ _ _ CSZ2 CI2) as J1.
    pose proof (rst_join _ _ _ _ _ J1 DC) as J2.
    refine (rw_cells_same_bytes psegsAUS m0 _ _ _ _ _ _ J2).
    + vm_compute. repeat split.
    + vm_compute. reflexivity.
    + vm_compute. reflexivity.
  - refine (rw_cells_magree psegsAUS _ mx _ _ _ (magree_of_munch psegsAUS _ mx _ MU4t WM4t) (proj1 FBK) _).
    intros a Ha. change (cells_size [CB 1048576 (map (Z_to_bv 8) b)]) with (1048576 + 0)%nat in Ha.
    rewrite Nat.add_0_r, of_nat_1M in Ha. cbn [outside]. repeat split; try exact I; lia.
Qed.

End FP1.

Section RstIcpt.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

Lemma tramp_sysm_resetSAU_walk : TrampSysStmt2SAU.tramp_sysm_resetSAU_stmt.
Proof.
  unfold TrampSysStmt2SAU.tramp_sysm_resetSAU_stmt.
  intros until lo. intros PRE ICP RIMG RSTK.
  unfold RESET_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in PRE, ICP.
  destruct ICP as (IHI & HML & S47 & S16 & SZK & RT & RTI & (SZS & AWS & WSS)).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in HML.
  destruct PRE as (SC & ST & LO & MI & SEP & TP).
  pose proof SC as SC0. pose proof (conj SC I) as SCK. pose proof (sys_cells_wf _ _ _ _ SC) as WF.
  destruct SC as (CA & C1 & CT & CBY & CS & _).
  apply rw_cells_app in C1 as [CSZ CREST].
  pose proof (conj CA (conj CSZ (conj CREST (conj CBY I)))) as KEEP. clear CA CSZ CREST CBY CT CS.
  unfold SYS_END, PLAN_TAB in SEP.
  pose proof (munch_refl [(bv_unsigned sp - RESET_DEPTH_A, bv_unsigned sp); (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624));
                          stk_shadow_ivlA sp RESET_DEPTH_A]%Z m) as MU.
  unfold stk_shadow_ivlA, RESET_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MU.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)]%Z m) as MU2.
  pose proof (wmono_refl psegsAUS m) as WM.
  unfold entry_ms.
  carve_frame 16%nat ST.
  lstep. lstep. lstep.
   
  match type of MU2 with munch ?W2 m ?mc =>
    destruct KEEP as (CA & CSZ & CREST & CBY & _);
    pose proof (rw_cells_magree psegsAUS _ m mc _ _ (magree_of_munch psegsAUS W2 m mc MU2 WM) CA) as CA';
    pose proof (rw_cells_magree psegsAUS _ m mc _ _ (magree_of_munch psegsAUS W2 m mc MU2 WM) CSZ) as CSZ';
    pose proof (rw_cells_magree psegsAUS _ m mc _ _ (magree_of_munch psegsAUS W2 m mc MU2 WM) CREST) as CREST';
    pose proof (rw_cells_magree psegsAUS _ m mc _ _ (magree_of_munch psegsAUS W2 m mc MU2 WM) CBY) as CBY'
  end.
  pose proof WF as WF0. destruct WF0 as (LB & _ & LF & _ & _ & LL & LP & LC & SZR & _).
  specialize (CA' ltac:(intros a Ha; cbn [cells_size csize] in Ha; cbn [outside]; repeat split; try exact I; destruct SEP; lia)).
  specialize (CSZ' ltac:(intros a Ha; cbn [cells_size csize] in Ha; cbn [outside]; repeat split; try exact I; destruct SEP; lia)).
  specialize (CREST' ltac:(intros a Ha; rewrite !cells_size_app, !map_C4_size, concat_desc_cells_size, LL, LP, LC, LF in Ha;
                           unfold NFD in Ha; cbn [cells_size csize] in Ha; cbn [outside];
                           repeat split; try exact I; destruct SEP; lia)).
  specialize (CBY' ltac:(intros a Ha;
                         change (cells_size [CB 1048576 (map (Z_to_bv 8) (s_bytes s))]) with (1048576 + 0)%nat in Ha;
                         rewrite Nat.add_0_r, of_nat_1M in Ha; unfold FBYTES in Ha; cbn [outside];
                         repeat split; try exact I; destruct SEP; lia)).
  clear CA CSZ CREST CBY.
  match type of CSZ' with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CSZ' end.
  match type of CREST' with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CREST' end.
  match type of CBY' with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CBY' end.
   
  rewrite !app_assoc in CREST'.
  apply rw_cells_app in CREST' as [CI CD].
  rewrite !cells_size_app, !map_C4_size, LL, LP, LC in CD.
  match type of CD with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CD end.
  apply rst_to_CB in CI. apply rst_to_CB in CD.
  rewrite !cells_size_app, !map_C4_size, LL, LP, LC in CI.
  rewrite concat_desc_cells_size, LF in CD.
  match type of CI with rw_cells _ _ _ [CB ?n _] => let v := eval vm_compute in n in change n with v in CI end.
  match type of CD with rw_cells _ _ _ [CB ?n _] => let v := eval vm_compute in n in change n with v in CD end.
   
  match type of MU2 with munch ?W2 m ?mc =>
    assert (MU3 : munch [(bv_unsigned sp - (16 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK), bv_unsigned sp); (AddrAUS.d_fabsent, addr! (AddrAUS.d_fabsent + 1624));
                         (addr! (AddrAUS.d_fabsent - 1052672), addr! (AddrAUS.d_fabsent - 1052672 + 1048576))] m mc)
      by (refine (munch_weaken _ _ _ _ _ MU2); intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in Hx; cbn [outside] in Hx |- *; split; [lia | exact I])
  end.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MU3.
   
  lazymatch type of MU2 with munch ?W0 ?m0 ?mc => lazymatch type of HML with _ <= _ - (16 + ?K) =>
    assert (OUTW : forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO -> outside W0 x)
      by (intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx;
          cbn [outside]; repeat split; try exact I; clear - Hx HML; lia);
    assert (SZKA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS mc (bv_unsigned sp) (16 + K))
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZK |- *;
          eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W0 m0 mc); [lia | lia | lia | exact OUTW | exact SZK | exact MU2]);
    assert (SZK1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS mc (bv_unsigned sp + -16) K)
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZKA |- *;
          eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS mc (bv_unsigned sp - (16 + K)) (16 + K));
          [lia | lia | lia | lia | lia | exact SZKA]);
    assert (RT1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA mc)
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.rt_cellsA_munch; [exact RT | exact MU2 | exact WM |];
          intros x Hx; cbn [outside]; repeat split; try exact I; lia);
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
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots; change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS;
          exact (conj RJ1 (conj RJ2 RJ3)));
    assert (MAPS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped mc (bv_unsigned sp + -16 - K) K)
      by (eapply (rst_stk_mapped mc lo (bv_unsigned sp + -16)); [exact ST | exact IHI | lia | lia]);
    assert (SAS1 : sys_asanA mc RNG)
      by (unfold sys_asanA; unfold PLAN_TAB, SYS_END in SZS, AWS, WSS |- *; split; [| split; [| exact WSS]];
          [ eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W0 m0 mc); [lia | lia | lia | exact OUTW | exact SZS | exact MU2]
          | eapply rst_asan_win_wmonoX; [exact AWS | exact WM] ])
  end end.
  clear MU2.
  lstep. lstep. lstep. lstep.
  if_cases K3; zify_cond K3.
  -  
    assert (RST : sysm_reset s = mkSys false 0 (s_bytes s) (repeat desc_zero (Z.to_nat NFD)) (s_tab s) zeros6 zeros6 zeros6)
      by (unfold sysm_reset, file_truncate; cbv zeta; rewrite K3; reflexivity).
    assert (WF' : sys_wf (mkSys false 0 (s_bytes s) (repeat desc_zero (Z.to_nat NFD)) (s_tab s) zeros6 zeros6 zeros6))
      by (rewrite <- RST; apply sys_wf_rst; exact WF).
    eapply (rst_tail RNG RIMG); [exact SC0 | exact WF' | exact RST | exact SEP | exact LO | exact MU | exact MU3 | exact WM | exact MI
                     | exact ST | exact FR | exact CA' | exact CSZ' | exact CI | exact CD | exact CBY'
                     | exact IHI | exact HML | exact S47 | exact S16 | exact SZKA | exact RT1 | exact RTI2 | exact SAS1 | exact RSTK].
  -  
    set (n := zmin (s_size s) FILE_MAX).
    assert (HN : 0 < n <= 1048576) by (unfold n, zmin, FILE_MAX; destruct (s_size s <? 1048576) eqn:E;
                                       [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; lia).
    set (bj := map (Z_to_bv 8) (s_bytes s)) in CBY'.
    destruct (rw_cells_CB_split2 psegsAUS _ _ 1048576 bj (Z.to_nat n) (nat_1M_le n ltac:(lia)) CBY') as [CB1 CB2].
    clear CBY'.
    lstep. lstep.
    evar (TJ : Prop). assert (CONT : rsk_join TJ); subst TJ; cycle 1.
    { if_cases K4; zify_cond K4;
      [ replace (Z_to_bv 64 (s_size s)) with (Z_to_bv 64 n)
          by (f_equal; unfold n, zmin, FILE_MAX; replace (s_size s <? 1048576) with true
                by (symmetry; apply Z.ltb_lt; lia); reflexivity)
      | lstep; set (XJ := Z_to_bv 64 1048576) at 1; replace XJ with (Z_to_bv 64 n)
          by (unfold XJ; f_equal; unfold n, zmin, FILE_MAX; replace (s_size s <? 1048576) with false
                by (symmetry; apply Z.ltb_ge; lia); reflexivity) ]; unfold rsk_join in CONT; exact CONT. }
    unfold rsk_join.
    all: lstep; lstep; lstep; lstep.
    all: pose proof SAS1 as (SZS1 & AWS1 & WSS1); unfold PLAN_TAB, SYS_END in SZS1, AWS1, WSS1.
    all: lazymatch type of CB1 with rw_cells _ ?mc ?DST _ =>
           assert (SZD1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS mc DST n)
             by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0_shz psegsAUS); [lia | lia |];
                 lazymatch type of SZS1 with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 _ _ ?P ?LEN =>
                   eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS mc P LEN DST n); [lia | lia | lia | lia | lia | exact SZS1] end);
           assert (AWD1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win mc DST n)
             by (eapply (rsk_asan_win_sub mc _ _ DST n AWS1); lia);
           assert (WSD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG DST n)
             by (eapply (rsk_win_shad_rng_sub RNG _ _ DST n WSS1); lia);
           assert (RND : rng RNG DST n)
             by (eapply rng_sub; [exact RIMG | lia | lia])
         end.
          
    all: lazymatch type of CB1 with rw_cells _ ?mc ?DST [CB _ ?junk] =>
           eapply evtF_cut;
           [ eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_imemsetXF.imemsetA_spec RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc mc lo
                       (bv_unsigned sp + -16) DST 0 (Z.to_nat n) junk);
             rewrite ?Z2Nat.id by lia;
             first [ exact ST | exact IHI | exact CB1 | exact SZD1 | exact AWD1 | exact RT1 | exact RTI2 | exact MI
                   | exact SZK1 | exact MAPS | exact RIMG | exact RND | exact WSD | reflexivity
                   | (f_equal; lia) | (eapply rng_sub; [exact RSTK | lia | lia])
                   | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO; lia) | lia ]
           | ]
         end.
    all: cbv beta; intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
                               & EMS & MUm & WMm & MIm & DC & SZK2 & ST2); subst ms1.
    all: fix_ret.
    all: change (0 mod 256) with 0 in DC.
     
    all: pose proof (magree_of_munch psegsAUS _ _ _ MUm WMm) as MG.
    all: pose proof (rw_cells_magree psegsAUS _ _ m' _ _ MG CA') as CA2;
         specialize (CA2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; repeat split; try exact I; lia)).
    all: pose proof (rw_cells_magree psegsAUS _ _ m' _ _ MG CSZ') as CSZ2;
         specialize (CSZ2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; repeat split; try exact I; lia)).
    all: pose proof (rw_cells_magree psegsAUS _ _ m' _ _ MG CI) as CI2;
         specialize (CI2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; repeat split; try exact I; lia)).
    all: pose proof (rw_cells_magree psegsAUS _ _ m' _ _ MG CD) as CD2;
         specialize (CD2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; repeat split; try exact I; lia)).
    all: pose proof (rw_cells_magree psegsAUS _ _ m' _ _ MG FR) as FR2;
         specialize (FR2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; repeat split; try exact I; lia)).
    all: pose proof (rw_cells_magree psegsAUS _ _ m' _ _ MG CB2) as CB22;
         specialize (CB22 ltac:(intros x Hx; cbn [cells_size csize] in Hx;
                     rewrite Nat.add_0_r, Nat2Z.inj_sub, of_nat_1M in Hx by (exact (nat_1M_le n ltac:(lia)));
                     cbn [outside]; repeat split; try exact I; lia)).
    all: match type of MU with munch ?W ?ma ?mb => match type of MUm with munch _ _ ?mc =>
           assert (MUw : munch W mb mc)
             by (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *;
                 repeat split; try exact I; lia)
         end end.
    all: match type of MU3 with munch ?W ?ma ?mb => match type of MUm with munch _ _ ?mc =>
           assert (MU3w : munch W mb mc)
             by (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *;
                 repeat split; try exact I; lia)
         end end.
    all: pose proof (munch_trans _ _ _ _ MU MUw) as MUt.
    all: pose proof (munch_trans _ _ _ _ MU3 MU3w) as MU3t.
    all: pose proof (wmono_trans psegsAUS _ _ _ WM WMm) as WMt.
          
    all: lazymatch type of SZK2 with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 _ ?mp _ ?K =>
           assert (FRSH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 psegsAUS mp (bv_unsigned sp - (K + 16) + K) 16)
             by (lazymatch type of SZKA with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 _ ?mc _ _ =>
                   assert (FRS0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 psegsAUS mc (bv_unsigned sp - (K + 16) + K) 16)
                     by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZKA;
                         eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS mc (bv_unsigned sp - (16 + K)) (16 + K));
                         [lia | lia | lia | lia | lia | exact SZKA]) end;
                 unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0, u8ro in FRS0 |- *;
                 eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.bytes_at_munch; [exact FRS0 | exact MUm |];
                 intros i Hi; rewrite repeat_length in Hi; clear - Hi HML S47 S16 SEP HN;
                 cbn [outside]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB in *;
                 rewrite !Z.shiftr_div_pow2 in * by lia; change (2 ^ 3) with 8 in *;
                 rewrite !Z2Nat.id in * by (Z.div_mod_to_equations; lia);
                 repeat split; try exact I; destruct SEP; Z.div_mod_to_equations; lia);
           assert (SZKP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS mp (bv_unsigned sp) (16 + K))
             by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZK2 |- *;
                 replace (16 + K) with (K + 16) by lia;
                 apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_app psegsAUS mp (bv_unsigned sp - (K + 16)) K 16);
                 [ lia | lia | lia | clear - S16; Z.div_mod_to_equations; lia | clear - S16; Z.div_mod_to_equations; lia | lia
                 | replace (bv_unsigned sp - (K + 16)) with (bv_unsigned sp + -16 - K) by lia; exact SZK2
                 | exact FRSH ])
         end.
    all: assert (RTm : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m')
           by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hclearA.rt_cellsA_munch; [exact RT1 | exact MUm | exact WMm |];
               intros x Hx; cbn [outside]; repeat split; try exact I; lia).
    all: pose proof (rw_cells_magree psegsAUS _ _ m' _ _ MG RJ1) as RK1;
           specialize (RK1 ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I; lia)).
    all: pose proof (rw_cells_magree psegsAUS _ _ m' _ _ MG RJ2) as RK2;
           specialize (RK2 ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I; lia)).
    all: pose proof (rw_cells_magree psegsAUS _ _ m' _ _ MG RJ3) as RK3;
           specialize (RK3 ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I; lia)).
    all: assert (RTIm : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots m')
           by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots; change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS;
               exact (conj RK1 (conj RK2 RK3))).
    all: assert (SASm : sys_asanA m' RNG)
           by (unfold sys_asanA; unfold PLAN_TAB, SYS_END; split; [| split; [| exact WSS1]];
               [ lazymatch type of MUm with munch ?Wm ?ma ?mb =>
                   eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS Wm ma mb);
                   [ lia | lia | lia
                   | intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx; cbn [outside];
                     repeat split; try exact I; lia
                   | exact SZS1 | exact MUm ] end
               | eapply rst_asan_win_wmonoX; [exact AWS1 | exact WMm] ]).
    all: clear MUw MU3w.
     
    all: pose proof (rw_cells_CB_merge2 psegsAUS m' AddrAUS.d_fbytes _ _ _ _ DC CB22) as M.
    all: assert (LB' : length (s_bytes s) = 1048576%nat)
           by (rewrite LB; unfold FILE_MAX; exact to_nat_1M).
    all: pose proof (nat_1M_le n ltac:(lia)) as HNn.
    all: replace (Z.to_nat n + (1048576 - Z.to_nat n))%nat with 1048576%nat in M by lia.
    all: unfold bj in M; rewrite <- (rst_bytes_eq (s_bytes s) (Z.to_nat n) ltac:(lia)) in M.
    all: set (b := upd_range (s_bytes s) 0 (repeat 0 (Z.to_nat n))) in M.
    all: assert (RST : sysm_reset s = mkSys false 0 b (repeat desc_zero (Z.to_nat NFD)) (s_tab s) zeros6 zeros6 zeros6)
           by (unfold sysm_reset, file_truncate; cbv zeta; fold n;
               replace (0 <? n) with true by (symmetry; apply Z.ltb_lt; lia); rewrite Z.sub_0_r; reflexivity).
    all: assert (WF' : sys_wf (mkSys false 0 b (repeat desc_zero (Z.to_nat NFD)) (s_tab s) zeros6 zeros6 zeros6))
           by (rewrite <- RST; apply sys_wf_rst; exact WF).
    all: eapply (rst_tail RNG RIMG); [exact SC0 | exact WF' | exact RST | exact SEP | exact LO | exact MUt | exact MU3t | exact WMt
                          | exact MIm | exact ST2 | exact FR2 | exact CA2 | exact CSZ2 | exact CI2 | exact CD2 | exact M
                          | exact IHI | exact HML | exact S47 | exact S16 | exact SZKP | exact RTm | exact RTIm | exact SASm | exact RSTK].
Qed.

End RstIcpt.

Theorem tramp_sysm_resetSAU_spec : forall (rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT), TrampSysStmt2SAU.tramp_sysm_resetSAU_stmt.
Proof. intros rc. exact (@tramp_sysm_resetSAU_walk rc). Qed.
