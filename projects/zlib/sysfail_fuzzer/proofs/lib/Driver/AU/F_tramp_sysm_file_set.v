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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require RuntimeRangesAU ShadowKitA A_zallocA A_hclearA A_u32 A_aefXF A_imemsetXF.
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

 
Lemma fs_trunc_bytes : forall (b : list Z) k, (k <= length b)%nat ->
  map (Z_to_bv 8) (upd_range b 0 (repeat 0 k)) = repeat (Z_to_bv 8 0) k ++ skipn k (map (Z_to_bv 8) b).
Proof.
  intros b k Hk. unfold upd_range. change (Z.to_nat 0) with 0%nat.
  assert (E : firstn (length b - 0) (repeat 0%Z k) = repeat 0%Z k)
    by (apply firstn_all2; rewrite repeat_length, Nat.sub_0_r; exact Hk).
  rewrite E, repeat_length, firstn_O. cbn [app Nat.add]. rewrite map_app, map_repeat, map_skipn'. reflexivity.
Qed.

 
Lemma fs_copy_bytes : forall (b : list Z) (src : list byte) (k : nat), length src = k -> (k <= length b)%nat ->
  map (Z_to_bv 8) (upd_range b 0 (firstn k (map bv_unsigned src))) = src ++ skipn k (map (Z_to_bv 8) b).
Proof.
  intros b src k Hs Hk. unfold upd_range. change (Z.to_nat 0) with 0%nat.
  rewrite firstn_O, Nat.sub_0_r.
  rewrite (firstn_all2 (n := k) (map bv_unsigned src)) by (rewrite length_map; lia).
  rewrite (firstn_all2 (n := length b) (map bv_unsigned src)) by (rewrite length_map; lia).
  rewrite length_map, Hs. cbn [app Nat.add].
  rewrite map_app, map_bv_byte, map_skipn'. reflexivity.
Qed.

 
Lemma sys_cells_fs : forall segs B P m m' s b z,
  sys_wf (with_absent (with_size (with_bytes s b) z) false) ->
  magree segs P m m' ->
  (forall a, PLAN_TAB B <= a < SYS_END B -> ~ (B <= a < B + 1) -> ~ (B + 8 <= a < B + 16) ->
             ~ (FBYTES B <= a < FBYTES B + 1048576) -> P a) ->
  sys_cells segs B m s ->
  rw_cells segs m' B [C1 (Z_to_bv 8 0)] ->
  rw_cells segs m' (B + 8) [C8 (Z_to_bv 64 z)] ->
  rw_cells segs m' (FBYTES B) [CB 1048576 (map (Z_to_bv 8) b)] ->
  sys_cells segs B m' (with_absent (with_size (with_bytes s b) z) false).
Proof.
  intros segs B P m m' s b z WF' HM HP SC HA HSZ HB.
  pose proof (sys_cells_wf _ _ _ _ SC) as WF.
  assert (H0 : 0 <= 0 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot segs B m s 0 WF H0)) in SC.
  destruct SC as (_ & _ & CL & CP & CC & CPRE & CD & CPOST & CT & _ & (sj & CS) & _).
  apply (proj2 (sys_cells_slot segs B m' (with_absent (with_size (with_bytes s b) z) false) 0 WF' H0)).
  cbn [with_absent with_bytes with_size s_absent s_size s_len s_pos s_calls s_fds s_tab s_bytes b2z].
  pose proof WF as WF0. destruct WF0 as (LB & BB & LF & LT & FT & LL & LP & LC & SZ & _).
  unfold NFD in LF. change (Z.to_nat 64) with 64%nat in LF.
  unfold PLAN_TAB, SYS_END, FBYTES, SINK in *.
  refine (conj HA (conj HSZ
         (conj (rw_cells_magree segs P m m' _ _ HM CL _)
         (conj (rw_cells_magree segs P m m' _ _ HM CP _)
         (conj (rw_cells_magree segs P m m' _ _ HM CC _)
         (conj (rw_cells_magree segs P m m' _ _ HM CPRE _)
         (conj (rw_cells_magree segs P m m' _ _ HM CD _)
         (conj (rw_cells_magree segs P m m' _ _ HM CPOST _)
         (conj (rw_cells_magree segs P m m' _ _ HM CT _)
         (conj HB (conj (ex_intro _ sj (rw_cells_magree segs P m m' _ _ HM CS _)) WF'))))))))))).
  - intros a Ha. rewrite map_C4_size, LL in Ha. apply HP; lia.
  - intros a Ha. rewrite map_C4_size, LP in Ha. apply HP; lia.
  - intros a Ha. rewrite map_C4_size, LC in Ha. apply HP; lia.
  - intros a Ha. rewrite concat_desc_cells_size in Ha.
    replace (length (firstn (Z.to_nat 0) (s_fds s))) with 0%nat in Ha by reflexivity. exfalso. lia.
  - intros a Ha. rewrite desc_cells_size in Ha. apply HP; lia.
  - intros a Ha. rewrite concat_desc_cells_size, length_skipn, LF in Ha. apply HP; lia.
  - intros a Ha. cbn [cells_size csize] in Ha. apply HP; lia.
  - intros a Ha. cbn [cells_size csize] in Ha. apply HP; lia.
Qed.

 
Definition fs_b1 (s : sysS) : list Z := s_bytes (file_truncate (with_absent s false) 0).
Definition fs_b2 (s : sysS) (src : list Z) (n : Z) : list Z :=
  if n =? 0 then fs_b1 s else upd_range (fs_b1 s) 0 (firstn (Z.to_nat n) src).

Lemma fs_model : forall s src n null, n <= 1048576 -> (null = true -> n = 0) ->
  sysm_file_set s src n null = (0, with_absent (with_size (with_bytes s (fs_b2 s src n)) n) false).
Proof.
  intros s src n null H1 H2. unfold sysm_file_set, fs_b2, fs_b1.
  replace ((n >? FILE_MAX) || (null && negb (n =? 0))) with false.
  2: { symmetry. apply Bool.orb_false_iff. split; [unfold FILE_MAX; rewrite Z.gtb_ltb; apply Z.ltb_ge; lia |].
       destruct null; [rewrite (H2 eq_refl); reflexivity | reflexivity]. }
  unfold file_truncate. cbv zeta.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; destruct s; reflexivity.
Qed.

Lemma fs_b1_len : forall s, sys_wf s -> length (fs_b1 s) = 1048576%nat.
Proof.
  intros s WF. unfold fs_b1.
  assert (W1 : sys_wf (file_truncate (with_absent s false) 0))
    by (apply sys_wf_truncate; [apply sys_wf_absent; exact WF | lia]).
  destruct W1 as (LB & _). rewrite LB. unfold FILE_MAX. exact to_nat_1M.
Qed.

Lemma fs_wf : forall s src n, sys_wf s -> 0 <= n <= 1048576 -> Forall (fun x => 0 <= x < 256) src ->
  sys_wf (with_absent (with_size (with_bytes s (fs_b2 s src n)) n) false).
Proof.
  intros s src n WF HN HS.
  assert (W1 : sys_wf (file_truncate (with_absent s false) 0))
    by (apply sys_wf_truncate; [apply sys_wf_absent; exact WF | lia]).
  unfold fs_b2. destruct (Z.eqb_spec n 0) as [E | E].
  - replace (with_absent (with_size (with_bytes s (fs_b1 s)) n) false)
      with (with_size (file_truncate (with_absent s false) 0) n).
    + apply sys_wf_size; [exact W1 | lia].
    + unfold fs_b1, file_truncate. cbv zeta.
      repeat match goal with |- context [if ?c then _ else _] => destruct c end; destruct s; reflexivity.
  - replace (with_absent (with_size (with_bytes s (upd_range (fs_b1 s) 0 (firstn (Z.to_nat n) src))) n) false)
      with (with_size (file_copy_in (file_truncate (with_absent s false) 0) 0 src n) n).
    + apply sys_wf_size; [apply sys_wf_copy_in; [exact W1 | exact HS] | lia].
    + unfold file_copy_in, fs_b1, zmin, FILE_MAX.
      replace (0 <? 1048576) with true by reflexivity.
      replace (1048576 - 0 <? n) with false by (symmetry; apply Z.ltb_ge; lia).
      unfold file_truncate. cbv zeta.
      repeat match goal with |- context [if ?c then _ else _] => destruct c end; destruct s; reflexivity.
Qed.

Lemma fs_bytes_range : forall (src : list byte), Forall (fun x => 0 <= x < 256) (map bv_unsigned src).
Proof.
  intros src. apply Forall_forall. intros x Hx. apply in_map_iff in Hx. destruct Hx as (b & <- & _).
  pose proof (bv_unsigned_in_range 8 b) as R. unfold bv_modulus in R. change (2 ^ Z.of_N 8) with 256 in R. lia.
Qed.

 
Lemma fsk_asan_win_sub : forall (m : word -> option byte) P n P' n',
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m P n -> P <= P' -> 0 <= n' -> P' + n' <= P + n ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m P' n'.
Proof.
  intros m P n P' n' (AR & NB & RLO & RHI & A1 & A2 & A3 & A4 & SW) H1 H2 H3.
  split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng in *; lia|]. split; [lia|].
  exists RLO, RHI. split; [exact A1|]. split; [exact A2|]. split; [lia|]. split; [lia| exact SW].
Qed.

 
Lemma fsk_win_shad_rng_sub : forall (RNG : footprint) P n P' n',
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG P n -> 0 <= P -> P <= P' -> 0 <= n' -> P' + n' <= P + n ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG P' n'.
Proof.
  intros RNG P n P' n' H HP H1 H2 H3. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng in *.
  eapply rng_sub; [exact H | |];
    rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.shad_div; Z.div_mod_to_equations; lia.
Qed.

 
Definition fsk_join (P : Prop) : Prop := P.

Section FsIcpt.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

Lemma tramp_sysm_file_setSAU_walk : TrampSysStmt2SAU.tramp_sysm_file_setSAU_stmt.
Proof.
  unfold TrampSysStmt2SAU.tramp_sysm_file_setSAU_stmt. intros until src. intros PRE -> HN SRCP ICP BAS RIMG RSTK.
  unfold FSET_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in PRE, SRCP, ICP.
  destruct ICP as (IHI & HML & S47 & S16 & SZK & RT & RTI & (SZS & AWS & WSS)).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in HML.
  destruct PRE as (SC & ST & LO & MI & SEP & TP).
  pose proof SC as SC0. pose proof (conj SC I) as SCK.
  destruct SC as (CA & C1 & CT & CBY & CS & WF).
  apply rw_cells_app in C1 as [CSZ _].
  pose proof (conj CA (conj CSZ (conj CBY I))) as KEEP. clear CA CSZ CBY CT CS.
  unfold SYS_END, PLAN_TAB in SEP.
  destruct (sysm_file_set s (map bv_unsigned src) n (bv_unsigned a0 =? 0)) as [r s'] eqn:MODEL.
  pose proof (munch_refl [(bv_unsigned sp - FSET_DEPTH_A, bv_unsigned sp); (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624));
                          stk_shadow_ivlA sp FSET_DEPTH_A]%Z m) as MU.
  unfold stk_shadow_ivlA, FSET_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MU.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m) as MU2.
  pose proof (munch_refl [(bv_unsigned sp - FSET_DEPTH_A, bv_unsigned sp); (AddrAUS.d_fabsent, AddrAUS.d_fabsent + 1);
                          (AddrAUS.d_fabsent + 8, AddrAUS.d_fabsent + 16);
                          (addr! (AddrAUS.d_fabsent - 1052672), addr! (AddrAUS.d_fabsent - 1052672 + 1048576));
                          stk_shadow_ivlA sp FSET_DEPTH_A]%Z m) as MU3.
  unfold stk_shadow_ivlA, FSET_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MU3.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp); (AddrAUS.d_fabsent, AddrAUS.d_fabsent + 1)]%Z m) as MUI.
  pose proof (wmono_refl psegsAUS m) as WM.
  unfold entry_ms.
  carve_frame 32%nat ST.
  lstep. lstep. lstep. lstep. lstep.
  match type of MU2 with munch ?W2 m ?mc =>
    destruct KEEP as (CA & CSZ & CBY & _);
    pose proof (rw_cells_magree psegsAUS _ m mc _ _ (magree_of_munch psegsAUS W2 m mc MU2 WM) CA) as CA';
    pose proof (rw_cells_magree psegsAUS _ m mc _ _ (magree_of_munch psegsAUS W2 m mc MU2 WM) CSZ) as CSZ';
    pose proof (rw_cells_magree psegsAUS _ m mc _ _ (magree_of_munch psegsAUS W2 m mc MU2 WM) CBY) as CBY'
  end.
  pose proof WF as WF0. destruct WF0 as (LB & _ & LF & _ & _ & _ & _ & _ & SZR & _).
  specialize (CA' ltac:(intros a Ha; cbn [cells_size csize] in Ha; cbn [outside]; repeat split; try exact I; destruct SEP; lia)).
  specialize (CSZ' ltac:(intros a Ha; cbn [cells_size csize] in Ha; cbn [outside]; repeat split; try exact I; destruct SEP; lia)).
  specialize (CBY' ltac:(intros a Ha;
                         change (cells_size [CB 1048576 (map (Z_to_bv 8) (s_bytes s))]) with (1048576 + 0)%nat in Ha;
                         rewrite Nat.add_0_r, of_nat_1M in Ha; unfold FBYTES in Ha; cbn [outside];
                         repeat split; try exact I; destruct SEP; lia)).
  clear CA CSZ CBY.
  match type of CSZ' with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CSZ' end.
  match type of CBY' with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CBY' end.
  lstep. lstep. lstep. lstep. lstep. if_cases K; zify_cond K.
  -  
    assert (E1 : (n >? FILE_MAX) = true) by (unfold FILE_MAX; rewrite Z.gtb_ltb; apply Z.ltb_lt; exact K).
    unfold sysm_file_set in MODEL. rewrite E1 in MODEL. cbn [orb] in MODEL. injection MODEL as <- <-.
    lstep. lstep. lstep. lstep. lstep. lstep.
    release_frame FR ST (bv_unsigned sp).
    apply evtF_done. unfold sys_postA.
    do 15 eexists. split; [reflexivity |].
    split; [exact MU |]. split; [exact WM |]. split; [exact MI |]. split; [exact ST |].
    split; [ unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZK |- *;
             refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS _ m _ _ _ _ _ _ _ SZK MU2);
             [ lia | lia | lia
             | intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx; cbn [outside];
               repeat split; try exact I; clear - Hx HML; lia ] |].
    apply (sys_cells_magree psegsAUS _ _ m _ _ (magree_of_munch psegsAUS _ m _ MU2 WM)); [| exact (proj1 SCK)].
    intros ? Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP; lia.
  -  
    match goal with |- evtF _ _ ?Q (MS _ _ _ _ _ ?m1 _) =>
    assert (CONT30 : (bv_unsigned a0 <> 0 \/ n = 0) ->
      evtF psegsAUS RNG Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 n) a0 (Z_to_bv 64 (-1))
                            (Z_to_bv 64 1048576) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sysm_file_set + 0x30))) fc None m1 (seg_rom psegsAUS)))
    end.
    { intros HOK.
      assert (NUL : (bv_unsigned a0 =? 0) = true -> n = 0)
        by (intro E; apply Z.eqb_eq in E; destruct HOK as [H | H]; [contradiction | exact H]).
      rewrite (fs_model s (map bv_unsigned src) n _ K NUL) in MODEL. injection MODEL as <- <-.
      clear MU2.
      pose proof (conj CBY' I) as CBYK. clear CBY'.
      match goal with |- context [MS _ _ _ _ _ ?mm _] =>
        pose proof (munch_refl [(addr! (AddrAUS.d_fabsent), addr! (AddrAUS.d_fabsent + 1))] mm) as MUa;
        pose proof (wmono_refl psegsAUS mm) as WMa
      end.
      lstep. lstep. lstep. lstep.
       
      match type of MUa with munch ?Wa ?ma ?mb =>
        pose proof (rw_cells_magree psegsAUS _ ma mb _ _ (magree_of_munch psegsAUS Wa ma mb MUa WMa) (proj1 CBYK)) as CBY0
      end.
      specialize (CBY0 ltac:(intros a Ha; match type of Ha with context [cells_size ?cs] => change (cells_size cs) with (1048576 + 0)%nat in Ha end;
                             rewrite Nat.add_0_r, of_nat_1M in Ha; cbn [outside]; repeat split; try exact I; lia)).
      clear CBYK MUa WMa. pose proof (conj CBY0 I) as CBYK. clear CBY0.
       
      lazymatch type of MUI with munch ?W0 ?m0 ?mc => lazymatch type of HML with _ <= _ - (32 + ?K) =>
        assert (OUTW : forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO -> outside W0 x)
          by (intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx;
              cbn [outside]; repeat split; try exact I; clear - Hx HML; lia);
        assert (SZKA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS mc (bv_unsigned sp) (32 + K))
          by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZK |- *;
              eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W0 m0 mc); [lia | lia | lia | exact OUTW | exact SZK | exact MUI]);
        assert (SZK1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS mc (bv_unsigned sp + -32) K)
          by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZKA |- *;
              eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS mc (bv_unsigned sp - (32 + K)) (32 + K));
              [lia | lia | lia | lia | lia | exact SZKA]);
        assert (RT1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA mc)
          by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeRangesAU.rt_cellsA_munch; [exact RT | exact MUI | exact WM |];
              intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeRangesAU.A_rt_pages in Hx; cbn [outside]; repeat split; try exact I; lia);
        pose proof RTI as RTI1; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots in RTI1;
        change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in RTI1;
        destruct RTI1 as (RI1 & RI2 & RI3);
        pose proof (rw_cells_magree psegsAUS _ m0 mc _ _ (magree_of_munch psegsAUS W0 m0 mc MUI WM) RI1) as RJ1;
        pose proof (rw_cells_magree psegsAUS _ m0 mc _ _ (magree_of_munch psegsAUS W0 m0 mc MUI WM) RI2) as RJ2;
        pose proof (rw_cells_magree psegsAUS _ m0 mc _ _ (magree_of_munch psegsAUS W0 m0 mc MUI WM) RI3) as RJ3;
        specialize (RJ1 ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I; lia));
        specialize (RJ2 ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I; lia));
        specialize (RJ3 ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I; lia));
        assert (RTI2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots mc)
          by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots; change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS;
              exact (conj RJ1 (conj RJ2 RJ3)));
        assert (MAPS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped mc (bv_unsigned sp + -32 - K) K)
          by (eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.stk_mapped mc lo (bv_unsigned sp + -32)); [exact ST | exact IHI | lia | lia]);
        assert (SAS1 : sys_asanA mc RNG)
          by (unfold sys_asanA; unfold PLAN_TAB, SYS_END in SZS, AWS, WSS |- *; split; [| split; [| exact WSS]];
              [ eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W0 m0 mc); [lia | lia | lia | exact OUTW | exact SZS | exact MUI]
              | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefXF.asan_win_wmonoX; [exact AWS | exact WM] ])
      end end.
      lazymatch type of MUI with munch ?W0 ?m0 ?mc =>
        assert (BAS1 : bv_unsigned a0 <> 0 -> n <> 0 -> buf_asanA mc RNG (bv_unsigned a0) n)
          by (intros A0' NZ; destruct (BAS A0' K) as [BZ | (SZB & AWB & WSB & RNB)]; [exfalso; exact (NZ BZ) |];
              right; split; [| split; [| split; [exact WSB | exact RNB]]];
              [ pose proof AWB as (AMB & _);
                unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in AMB;
                eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz_munch psegsAUS W0 m0 mc);
                [ lia | lia | lia
                | intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx; cbn [outside];
                  repeat split; try exact I; lia
                | exact SZB | exact MUI ]
              | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefXF.asan_win_wmonoX; [exact AWB | exact WM] ])
      end.
      clear MUI.
      match goal with |- evtF _ _ ?Q _ =>
      assert (CONT60 : forall (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
                              (m2 : word -> option byte) (zv : word),
        munch [(bv_unsigned sp - FSET_DEPTH_A, bv_unsigned sp);
               (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624)); stk_shadow_ivlA sp FSET_DEPTH_A] m m2 ->
        munch [(bv_unsigned sp - FSET_DEPTH_A, bv_unsigned sp); (addr! (AddrAUS.d_fabsent), addr! (AddrAUS.d_fabsent + 1));
               (addr! (AddrAUS.d_fabsent + 8), addr! (AddrAUS.d_fabsent + 16));
               (addr! (AddrAUS.d_fabsent - 1052672), addr! (AddrAUS.d_fabsent - 1052672 + 1048576)); stk_shadow_ivlA sp FSET_DEPTH_A] m m2 ->
        wmono psegsAUS m m2 -> mem_inv psegsAUS m2 -> stk psegsAUS m2 lo (bv_unsigned sp + -32) ->
        rw_cells psegsAUS m2 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
        rw_cells psegsAUS m2 (addr! (AddrAUS.d_fabsent)) [C1 (Z_to_bv 8 0)] ->
        rw_cells psegsAUS m2 (addr! (AddrAUS.d_fabsent + 8)) [C8 zv] ->
        rw_cells psegsAUS m2 (addr! (AddrAUS.d_fabsent - 1052672)) [CB 1048576 (map (Z_to_bv 8) (fs_b1 s))] ->
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS m2 (bv_unsigned sp) FSET_DEPTH_A ->
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m2 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots m2 -> sys_asanA m2 RNG ->
        (bv_unsigned a0 <> 0 -> n <> 0 -> buf_asanA m2 RNG (bv_unsigned a0) n) ->
        evtF psegsAUS RNG Q (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0' t1' t2' (Z_to_bv 64 n) a0 a0' a1' a2' a3'
                              a4' a5' a6' a7' (Z_to_bv 64 (addr! (AddrAUS.d_fabsent))) s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3' t4' t5' t6')
                         F (Z_to_bv 64 (addr! (AddrAUS.f_tramp_sysm_file_set + 0x60))) fc None m2 (seg_rom psegsAUS)))
      end.
      { intros ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m2 zv MUt MU3t WMt MI2 ST2 FR2 CA2 CSZ2 CBY2 SZKc RTc RTIc SASc BASc.
        unfold stk_shadow_ivlA, FSET_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MUt, MU3t, SZKc.
        destruct SASc as (SZSc & AWSc & WSSc).
        pose proof (conj CBY2 I) as CBK. clear CBY2.
        pose proof (munch_refl [(addr! (AddrAUS.d_fabsent + 8), addr! (AddrAUS.d_fabsent + 16))] m2) as MU4.
        pose proof (wmono_refl psegsAUS m2) as WM4.
        assert (WF' := fs_wf s (map bv_unsigned src) n WF ltac:(lia) (fs_bytes_range src)).
        pose proof (fs_b1_len s WF) as L1.
        lstep.
        lstep. if_cases KZ; zify_cond KZ.
        -  
          assert (EB : fs_b2 s (map bv_unsigned src) n = fs_b1 s)
            by (unfold fs_b2; replace (n =? 0) with true by (symmetry; apply Z.eqb_eq; exact KZ); reflexivity).
          lstep. lstep.
          lstep. lstep. lstep. lstep. lstep. lstep.
          release_frame FR2 ST2 (bv_unsigned sp).
          apply evtF_done. unfold sys_postA.
          do 15 eexists. split; [reflexivity |].
          split; [exact MUt |]. split; [exact WMt |]. split; [exact MI2 |]. split; [exact ST2 |].
          split; [ lazymatch type of MU4 with munch ?W4 ?m4 ?mf =>
                     unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZKc |- *;
                     refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W4 m4 mf _ _ _ _ _ _ SZKc MU4);
                     [ lia | lia | lia
                     | intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx; cbn [outside];
                       repeat split; try exact I; clear - Hx; lia ]
                   end |].
          eapply (sys_cells_fs psegsAUS AddrAUS.d_fabsent _ m _ s _ n WF' (magree_of_munch psegsAUS _ m _ MU3t WMt)).
          all: lazymatch goal with
            | |- sys_cells _ _ _ _ => exact SC0
            | |- rw_cells _ _ _ [C1 _] => exact CA2
            | |- rw_cells _ _ _ [C8 _] => exact CSZ2
            | |- rw_cells _ _ _ [CB _ _] =>
                rewrite EB;
                match type of MU4 with munch ?W4 ?ma ?mb =>
                  refine (rw_cells_magree psegsAUS _ ma mb _ _ (magree_of_munch psegsAUS W4 ma mb MU4 WM4) (proj1 CBK) _)
                end;
                intros a Ha; match type of Ha with context [cells_size ?cs] => change (cells_size cs) with (1048576 + 0)%nat in Ha end;
                rewrite Nat.add_0_r, of_nat_1M in Ha; cbn [outside]; repeat split; try exact I; lia
            | |- forall a, _ =>
                intros a Ha H1 H2 H3; unfold PLAN_TAB, SYS_END, FBYTES in *; cbn [outside];
                repeat split; try exact I; clear - Ha H1 H2 H3 SEP HML S47;
                unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB in *;
                rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; destruct SEP; Z.div_mod_to_equations; lia
            end.
        -  
          assert (EB : fs_b2 s (map bv_unsigned src) n = upd_range (fs_b1 s) 0 (firstn (Z.to_nat n) (map bv_unsigned src)))
            by (unfold fs_b2; replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; exact KZ); reflexivity).
          assert (A0 : bv_unsigned a0 <> 0) by (destruct HOK as [H | H]; [exact H | contradiction]).
          destruct (SRCP A0 K) as (SRC & LEN & BA).
          unfold buf_apart, PLAN_TAB, SYS_END, FSET_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in BA.
          pose proof (BASc A0 KZ) as BB; unfold buf_asanA in BB;
            destruct BB as [BZ | (SZB & AWB & WSB & RNB)]; [exfalso; exact (KZ BZ) |].
          pose proof AWB as (AMB & _); unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in AMB.
          lazymatch type of MU3t with munch [_; _; _; _; (?TLO, ?THI)] _ _ =>
            assert (SHIVT : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB <= TLO /\ THI <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO)
              by (clear - HML S47;
                  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO;
                  rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                  rewrite !Z2Nat.id by (Z.div_mod_to_equations; lia);
                  split; Z.div_mod_to_equations; lia)
          end.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in SHIVT.
          match type of MU4 with munch ?W4 ?ma ?mb =>
            pose proof (rw_cells_magree psegsAUS _ ma mb _ _ (magree_of_munch psegsAUS W4 ma mb MU4 WM4) (proj1 CBK)) as CBY3
          end.
          specialize (CBY3 ltac:(intros a Ha; match type of Ha with context [cells_size ?cs] => change (cells_size cs) with (1048576 + 0)%nat in Ha end;
                                rewrite Nat.add_0_r, of_nat_1M in Ha; cbn [outside]; repeat split; try exact I; lia)).
          match type of MU3t with munch ?W3 m ?mb =>
            assert (SRCc : bytes_at psegsAUS mb (bv_unsigned a0) src)
              by (apply (bytes_at_transport psegsAUS _ m mb _ _ SRC MU3t); cbn [disjoint_from];
                  repeat split; try exact I; rewrite LEN; rewrite Z2Nat.id by lia; destruct SEP; lia)
          end.
           
          lazymatch type of MU4 with munch ?W0 ?m0 ?mc => lazymatch type of HML with _ <= _ - (32 + ?K) =>
            assert (OUTWc : forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO -> outside W0 x)
              by (intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx;
                  cbn [outside]; repeat split; try exact I; clear - Hx HML; lia);
            assert (SZKAc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS mc (bv_unsigned sp) (32 + K))
              by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZKc |- *;
                  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W0 m0 mc); [lia | lia | lia | exact OUTWc | exact SZKc | exact MU4]);
            assert (SZK1c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS mc (bv_unsigned sp + -32) K)
              by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZKAc |- *;
                  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS mc (bv_unsigned sp - (32 + K)) (32 + K));
                  [lia | lia | lia | lia | lia | exact SZKAc]);
            assert (RT1c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA mc)
              by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeRangesAU.rt_cellsA_munch; [exact RTc | exact MU4 | exact WM4 |];
                  intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeRangesAU.A_rt_pages in Hx; cbn [outside]; repeat split; try exact I; lia);
            pose proof RTIc as RTI1c; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots in RTI1c;
            change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in RTI1c;
            destruct RTI1c as (RI1c & RI2c & RI3c);
            pose proof (rw_cells_magree psegsAUS _ m0 mc _ _ (magree_of_munch psegsAUS W0 m0 mc MU4 WM4) RI1c) as RJ1c;
            pose proof (rw_cells_magree psegsAUS _ m0 mc _ _ (magree_of_munch psegsAUS W0 m0 mc MU4 WM4) RI2c) as RJ2c;
            pose proof (rw_cells_magree psegsAUS _ m0 mc _ _ (magree_of_munch psegsAUS W0 m0 mc MU4 WM4) RI3c) as RJ3c;
            specialize (RJ1c ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I; lia));
            specialize (RJ2c ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I; lia));
            specialize (RJ3c ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I; lia));
            assert (RTI2c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots mc)
              by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots; change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS;
                  exact (conj RJ1c (conj RJ2c RJ3c)));
            assert (MAPSc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped mc (bv_unsigned sp + -32 - K) K)
              by (eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.stk_mapped mc lo (bv_unsigned sp + -32)); [exact ST2 | exact IHI | lia | lia]);
            assert (SAS1c : sys_asanA mc RNG)
              by (unfold sys_asanA; unfold PLAN_TAB, SYS_END in SZSc, AWSc, WSSc |- *; split; [| split; [| exact WSSc]];
                  [ eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W0 m0 mc); [lia | lia | lia | exact OUTWc | exact SZSc | exact MU4]
                  | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefXF.asan_win_wmonoX; [exact AWSc | exact WM4] ])
          end end.
          lazymatch type of MU4 with munch ?W0 ?m0 ?mc =>
            assert (SZB1c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS mc (bv_unsigned a0) n)
              by (eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz_munch psegsAUS W0 m0 mc); [lia | lia | lia | exact OUTWc | exact SZB | exact MU4]);
            assert (AWB1c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win mc (bv_unsigned a0) n)
              by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefXF.asan_win_wmonoX; [exact AWB | exact WM4])
          end.
          clear MU4 WM4 CBK.
          destruct (rw_cells_CB_split2 psegsAUS _ _ 1048576 _ (Z.to_nat n) (nat_1M_le n ltac:(lia)) CBY3) as [CB1 CB2].
          clear CBY3.
          lstep. lstep. lstep. lstep. lstep.
          pose proof (Mem.bytes_at_bound _ _ _ _ SRCc) as SB0.
          pose proof (bv_unsigned_in_range 64 a0) as AR.
          unfold bv_modulus in AR; change (2 ^ Z.of_N 64) with (2 ^ 64) in AR.
          rewrite <- (Z_to_bv_unsigned_id a0).
           
          pose proof SAS1c as (SZS1c & AWS1c & WSS1c); unfold PLAN_TAB, SYS_END in SZS1c, AWS1c, WSS1c.
          lazymatch type of CB1 with rw_cells _ ?mc ?DST _ =>
            assert (SZD1c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS mc DST n)
              by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0_shz psegsAUS); [lia | lia |];
                  lazymatch type of SZS1c with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 _ _ ?P ?LEN =>
                    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS mc P LEN DST n); [lia | lia | lia | lia | lia | exact SZS1c] end);
            assert (AWD1c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win mc DST n)
              by (eapply (fsk_asan_win_sub mc _ _ DST n AWS1c); lia);
            assert (WSDc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG DST n)
              by (eapply (fsk_win_shad_rng_sub RNG _ _ DST n WSS1c); lia);
            assert (RNDc : rng RNG DST n)
              by (eapply rng_sub; [exact RIMG | lia | lia])
          end.
          lazymatch type of CB1 with rw_cells _ ?mc ?DST [CB _ ?junk] =>
            eapply evtF_cut;
            [ eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefXF.imemcpyA_spec RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc mc lo
                        (bv_unsigned sp + -32) DST (bv_unsigned a0) (Z.to_nat n) src junk);
              rewrite ?Z2Nat.id by lia;
              first [ exact ST2 | exact IHI | exact SRCc | exact CB1 | exact SZB1c | exact SZD1c | exact AWB1c | exact AWD1c
                    | exact RT1c | exact RTI2c | exact MI2 | exact SZK1c | exact MAPSc | exact RIMG | exact RNB | exact RNDc
                    | exact WSB | exact WSDc | exact LEN | reflexivity | (f_equal; lia)
                    | (eapply rng_sub; [exact RSTK | lia | lia])
                    | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO; destruct BA as [BA | (BA & BA2 & _)]; lia) | lia ]
            | ]
          end.
          cbv beta; intros ms1 (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & mcp
                                & EMS & MUm & WMm & MIm & DC & SZK2 & ST3); subst ms1.
          fix_ret.
          pose proof (magree_of_munch psegsAUS _ _ _ MUm WMm) as MG.
          lazymatch type of MUm with munch [_; _; (?SLO, ?SHI)] _ _ =>
            assert (SHIV : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB <= SLO /\ SHI <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO)
              by (clear - HML S47;
                  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO;
                  rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
                  rewrite !Z2Nat.id by (Z.div_mod_to_equations; lia);
                  split; Z.div_mod_to_equations; lia)
          end.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in SHIV.
          lazymatch type of MUm with munch [_; _; (?SLO, ?SHI)] _ _ => lazymatch type of MUt with munch [_; _; (?TLO, ?THI)] _ _ =>
            assert (SHSUB : TLO <= SLO /\ SHI <= THI)
              by (clear - HML S47;
                  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz; rewrite !Z.shiftr_div_pow2 by lia;
                  change (2 ^ 3) with 8; rewrite !Z2Nat.id by (Z.div_mod_to_equations; lia);
                  split; Z.div_mod_to_equations; lia)
          end end.
          pose proof (rw_cells_magree psegsAUS _ _ mcp _ _ MG FR2) as FR3;
            specialize (FR3 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; repeat split; try exact I; lia)).
          pose proof (rw_cells_magree psegsAUS _ _ mcp _ _ MG CA2) as CA3;
            specialize (CA3 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; repeat split; try exact I; lia)).
          pose proof (rw_cells_magree psegsAUS _ _ mcp _ _ MG CSZ2) as CSZ3;
            specialize (CSZ3 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; repeat split; try exact I; lia)).
          pose proof (rw_cells_magree psegsAUS _ _ mcp _ _ MG CB2) as CB22;
            specialize (CB22 ltac:(intros x Hx; cbn [cells_size csize] in Hx;
                 rewrite Nat.add_0_r, Nat2Z.inj_sub, of_nat_1M in Hx by (exact (nat_1M_le n ltac:(lia)));
                 cbn [outside]; repeat split; try exact I; lia)).
          match type of MUt with munch ?W ?ma ?mb => match type of MUm with munch _ _ ?mc =>
            assert (MUw : munch W mb mc)
              by (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *;
                  clear - Hx SHSUB HN K; repeat split; try exact I; lia)
          end end.
          match type of MU3t with munch ?W ?ma ?mb => match type of MUm with munch _ _ ?mc =>
            assert (MU3w : munch W mb mc)
              by (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *;
                  clear - Hx SHSUB HN K; repeat split; try exact I; lia)
          end end.
          pose proof (munch_trans _ _ _ _ MUt MUw) as MUt'.
          pose proof (munch_trans _ _ _ _ MU3t MU3w) as MU3t'.
          pose proof (wmono_trans psegsAUS _ _ _ WMt WMm) as WMt'.
          pose proof (rw_cells_CB_merge2 psegsAUS mcp _ _ _ _ _ DC CB22) as M.
          replace (Z.to_nat n + (1048576 - Z.to_nat n))%nat with 1048576%nat in M by (pose proof (nat_1M_le n ltac:(lia)); lia).
          rewrite <- (fs_copy_bytes (fs_b1 s) src (Z.to_nat n) LEN ltac:(rewrite L1; apply nat_1M_le; lia)) in M.
          rewrite <- EB in M.
           
          lazymatch type of SZK2 with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 _ ?mp _ ?KK =>
            assert (FRSH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 psegsAUS mp (bv_unsigned sp - (KK + 32) + KK) 32)
              by (lazymatch type of SZKAc with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 _ ?mc _ _ =>
                    assert (FRS0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 psegsAUS mc (bv_unsigned sp - (KK + 32) + KK) 32)
                      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZKAc;
                          eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS mc (bv_unsigned sp - (32 + KK)) (32 + KK));
                          [lia | lia | lia | lia | lia | exact SZKAc]) end;
                  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0, u8ro in FRS0 |- *;
                  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.bytes_at_munch; [exact FRS0 | exact MUm |];
                  intros i Hi; rewrite repeat_length in Hi; clear - Hi HML S47 S16 SEP HN K KZ;
                  cbn [outside]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB in *;
                  rewrite !Z.shiftr_div_pow2 in * by lia; change (2 ^ 3) with 8 in *;
                  rewrite !Z2Nat.id in * by (Z.div_mod_to_equations; lia);
                  repeat split; try exact I; destruct SEP; Z.div_mod_to_equations; lia);
            assert (SZKP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS mp (bv_unsigned sp) (32 + KK))
              by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZK2 |- *;
                  replace (32 + KK) with (KK + 32) by lia;
                  apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_app psegsAUS mp (bv_unsigned sp - (KK + 32)) KK 32);
                  [ lia | lia | lia | clear - S16; Z.div_mod_to_equations; lia | clear - S16; Z.div_mod_to_equations; lia | lia
                  | replace (bv_unsigned sp - (KK + 32)) with (bv_unsigned sp + -32 - KK) by lia; exact SZK2
                  | exact FRSH ])
          end.
          clear MUm WMm MG MUt MU3t WMt MUw MU3w FR2 CA2 CSZ2 CB1 CB2 CB22 DC ST2 SRCc.
          pose proof (conj M I) as MK. clear M.
          pose proof (munch_refl [(addr! (AddrAUS.d_fabsent + 8), addr! (AddrAUS.d_fabsent + 16))] mcp) as MU5.
          pose proof (wmono_refl psegsAUS mcp) as WM5.
          lstep. lstep.
          lstep. lstep. lstep. lstep. lstep. lstep.
          release_frame FR3 ST3 (bv_unsigned sp).
          apply evtF_done. unfold sys_postA.
          do 15 eexists. split; [reflexivity |].
          split; [exact MUt' |]. split; [exact WMt' |]. split; [exact MIm |]. split; [exact ST3 |].
          split; [ lazymatch type of MU5 with munch ?W4 ?m4 ?mf =>
                     unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZKP |- *;
                     refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W4 m4 mf _ _ _ _ _ _ SZKP MU5);
                     [ lia | lia | lia
                     | intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx; cbn [outside];
                       repeat split; try exact I; clear - Hx; lia ]
                   end |].
          eapply (sys_cells_fs psegsAUS AddrAUS.d_fabsent _ m _ s _ n WF' (magree_of_munch psegsAUS _ m _ MU3t' WMt')).
          all: lazymatch goal with
            | |- sys_cells _ _ _ _ => exact SC0
            | |- rw_cells _ _ _ [C1 _] => exact CA3
            | |- rw_cells _ _ _ [C8 _] => exact CSZ3
            | |- rw_cells _ _ _ [CB _ _] =>
                match type of MU5 with munch ?W5 ?ma ?mb =>
                  refine (rw_cells_magree psegsAUS _ ma mb _ _ (magree_of_munch psegsAUS W5 ma mb MU5 WM5) (proj1 MK) _)
                end;
                intros a Ha; match type of Ha with context [cells_size ?cs] => change (cells_size cs) with (1048576 + 0)%nat in Ha end;
                rewrite Nat.add_0_r, of_nat_1M in Ha; cbn [outside]; repeat split; try exact I; lia
            | |- forall a, _ =>
                intros a Ha H1 H2 H3; unfold PLAN_TAB, SYS_END, FBYTES in *; cbn [outside];
                repeat split; try exact I; clear - Ha H1 H2 H3 SEP HML S47;
                unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB in *;
                rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; destruct SEP; Z.div_mod_to_equations; lia
            end. }
      lstep. if_cases KS; zify_cond KS.
      -  
        assert (SZ0 : s_size s = 0)
          by (first [exact KS | rewrite <- (Z.mod_small (s_size s) (2 ^ 64)) by exact SZR;
                                rewrite <- Z.land_ones by lia; exact KS]).
        assert (EB1 : fs_b1 s = s_bytes s)
          by (unfold fs_b1, file_truncate; cbv zeta; cbn [with_absent s_size]; rewrite SZ0; reflexivity).
        eapply CONT60; [exact MU | exact MU3 | exact WM | exact MI | exact ST | exact FR | exact CA' | exact CSZ' |
                       | exact SZKA | exact RT1 | exact RTI2 | exact SAS1 | exact BAS1].
        rewrite EB1. exact (proj1 CBYK).
      -  
        assert (SZN : s_size s <> 0) by (intro E; apply KS; first [exact E | rewrite E; reflexivity]).
        set (nt := zmin (s_size s) FILE_MAX).
        assert (HNT : 0 < nt <= 1048576) by (unfold nt, zmin, FILE_MAX; destruct (s_size s <? 1048576) eqn:E;
                                             [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; lia).
        assert (EB1 : fs_b1 s = upd_range (s_bytes s) 0 (repeat 0 (Z.to_nat nt)))
          by (unfold fs_b1, file_truncate; cbv zeta; cbn [with_absent s_size s_bytes]; fold nt;
              replace (0 <? nt) with true by (symmetry; apply Z.ltb_lt; lia); rewrite Z.sub_0_r; reflexivity).
        set (bj := map (Z_to_bv 8) (s_bytes s)) in CBYK.
        destruct (rw_cells_CB_split2 psegsAUS _ _ 1048576 bj (Z.to_nat nt) (nat_1M_le nt ltac:(lia)) (proj1 CBYK)) as [CB1 CB2].
        clear CBYK.
        lstep. lstep.
        evar (TJ : Prop). assert (CONT : fsk_join TJ); subst TJ; cycle 1.
        { if_cases K4; zify_cond K4;
          [ replace (Z_to_bv 64 (s_size s)) with (Z_to_bv 64 nt)
              by (f_equal; unfold nt, zmin, FILE_MAX; replace (s_size s <? 1048576) with true
                    by (symmetry; apply Z.ltb_lt; lia); reflexivity)
          | lstep; set (XJ := Z_to_bv 64 1048576) at 2; replace XJ with (Z_to_bv 64 nt)
              by (unfold XJ; f_equal; unfold nt, zmin, FILE_MAX; replace (s_size s <? 1048576) with false
                    by (symmetry; apply Z.ltb_ge; lia); reflexivity) ]; unfold fsk_join in CONT; exact CONT. }
        unfold fsk_join.
        all: lstep; lstep; lstep; lstep.
        all: pose proof SAS1 as (SZS1 & AWS1 & WSS1); unfold PLAN_TAB, SYS_END in SZS1, AWS1, WSS1.
        all: lazymatch type of CB1 with rw_cells _ ?mc ?DST _ =>
               assert (SZD1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS mc DST nt)
                 by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0_shz psegsAUS); [lia | lia |];
                     lazymatch type of SZS1 with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 _ _ ?P ?LEN =>
                       eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS mc P LEN DST nt); [lia | lia | lia | lia | lia | exact SZS1] end);
               assert (AWD1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win mc DST nt)
                 by (eapply (fsk_asan_win_sub mc _ _ DST nt AWS1); lia);
               assert (WSD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG DST nt)
                 by (eapply (fsk_win_shad_rng_sub RNG _ _ DST nt WSS1); lia);
               assert (RND : rng RNG DST nt)
                 by (eapply rng_sub; [exact RIMG | lia | lia])
             end.
              
        all: lazymatch type of CB1 with rw_cells _ ?mc ?DST [CB _ ?junk] =>
               eapply evtF_cut;
               [ eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_imemsetXF.imemsetA_spec RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc mc lo
                           (bv_unsigned sp + -32) DST 0 (Z.to_nat nt) junk);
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
        all: pose proof (rw_cells_magree psegsAUS _ _ m' _ _ MG FR) as FR2;
             specialize (FR2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; repeat split; try exact I; lia)).
        all: pose proof (rw_cells_magree psegsAUS _ _ m' _ _ MG CB2) as CB22;
             specialize (CB22 ltac:(intros x Hx; cbn [cells_size csize] in Hx;
                    rewrite Nat.add_0_r, Nat2Z.inj_sub, of_nat_1M in Hx by (exact (nat_1M_le nt ltac:(lia)));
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
        all: pose proof (rw_cells_CB_merge2 psegsAUS m' AddrAUS.d_fbytes _ _ _ _ DC CB22) as M.
        all: pose proof (nat_1M_le nt ltac:(lia)) as HNn.
        all: replace (Z.to_nat nt + (1048576 - Z.to_nat nt))%nat with 1048576%nat in M by lia.
        all: assert (LB' : length (s_bytes s) = 1048576%nat) by (rewrite LB; unfold FILE_MAX; exact to_nat_1M).
        all: unfold bj in M; rewrite <- (fs_trunc_bytes (s_bytes s) (Z.to_nat nt) ltac:(lia)) in M.
        all: rewrite <- EB1 in M.
              
        all: lazymatch type of SZK2 with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 _ ?mp _ ?K =>
               assert (FRSH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 psegsAUS mp (bv_unsigned sp - (K + 32) + K) 32)
                 by (lazymatch type of SZKA with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 _ ?mc _ _ =>
                       assert (FRS0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 psegsAUS mc (bv_unsigned sp - (K + 32) + K) 32)
                         by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZKA;
                             eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS mc (bv_unsigned sp - (32 + K)) (32 + K));
                             [lia | lia | lia | lia | lia | exact SZKA]) end;
                     unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0, u8ro in FRS0 |- *;
                     eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.bytes_at_munch; [exact FRS0 | exact MUm |];
                     intros i Hi; rewrite repeat_length in Hi; clear - Hi HML S47 S16 SEP HNT;
                     cbn [outside]; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB in *;
                     rewrite !Z.shiftr_div_pow2 in * by lia; change (2 ^ 3) with 8 in *;
                     rewrite !Z2Nat.id in * by (Z.div_mod_to_equations; lia);
                     repeat split; try exact I; destruct SEP; Z.div_mod_to_equations; lia);
               assert (SZKP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS mp (bv_unsigned sp) (32 + K))
                 by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZK2 |- *;
                     replace (32 + K) with (K + 32) by lia;
                     apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_app psegsAUS mp (bv_unsigned sp - (K + 32)) K 32);
                     [ lia | lia | lia | clear - S16; Z.div_mod_to_equations; lia | clear - S16; Z.div_mod_to_equations; lia | lia
                     | replace (bv_unsigned sp - (K + 32)) with (bv_unsigned sp + -32 - K) by lia; exact SZK2
                     | exact FRSH ])
             end.
        all: assert (RTm : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m')
               by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeRangesAU.rt_cellsA_munch; [exact RT1 | exact MUm | exact WMm |];
                   intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeRangesAU.A_rt_pages in Hx; cbn [outside]; repeat split; try exact I; lia).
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
                   | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefXF.asan_win_wmonoX; [exact AWS1 | exact WMm] ]).
        all: lazymatch type of MUm with munch ?W0 ?m0 ?mc =>
               assert (BASm : bv_unsigned a0 <> 0 -> n <> 0 -> buf_asanA mc RNG (bv_unsigned a0) n)
                 by (intros A0' NZ; destruct (BAS1 A0' NZ) as [BZ | (SZB & AWB & WSB & RNB)]; [exfalso; exact (NZ BZ) |];
                     right; split; [| split; [| split; [exact WSB | exact RNB]]];
                     [ pose proof AWB as (AMB & _);
                       unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in AMB;
                       eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz_munch psegsAUS W0 m0 mc);
                       [ lia | lia | lia
                       | intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx; cbn [outside];
                         repeat split; try exact I; lia
                       | exact SZB | exact MUm ]
                     | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefXF.asan_win_wmonoX; [exact AWB | exact WMm] ])
             end.
        all: eapply CONT60; [exact MUt | exact MU3t | exact WMt | exact MIm | exact ST2 | exact FR2 | exact CA2 | exact CSZ2 | exact M
                            | exact SZKP | exact RTm | exact RTIm | exact SASm | exact BASm]. }
    lstep. if_cases KP; zify_cond KP.
    + exact (CONT30 (or_introl KP)).
    + lstep. if_cases KN; zify_cond KN.
      *  
        assert (E1 : (n >? FILE_MAX) = false) by (unfold FILE_MAX; rewrite Z.gtb_ltb; apply Z.ltb_ge; exact K).
        assert (E2 : (bv_unsigned a0 =? 0) = true) by (apply Z.eqb_eq; exact KP).
        assert (E3 : (n =? 0) = false) by (apply Z.eqb_neq; exact KN).
        unfold sysm_file_set in MODEL. rewrite E1, E2, E3 in MODEL. cbn [orb andb negb] in MODEL. injection MODEL as <- <-.
        lstep. lstep. lstep. lstep. lstep. lstep.
        release_frame FR ST (bv_unsigned sp).
        apply evtF_done. unfold sys_postA.
        do 15 eexists. split; [reflexivity |].
        split; [exact MU |]. split; [exact WM |]. split; [exact MI |]. split; [exact ST |].
        split; [ unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZK |- *;
                 refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS _ m _ _ _ _ _ _ _ SZK MU2);
                 [ lia | lia | lia
                 | intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx; cbn [outside];
                   repeat split; try exact I; clear - Hx HML; lia ] |].
        apply (sys_cells_magree psegsAUS _ _ m _ _ (magree_of_munch psegsAUS _ m _ MU2 WM)); [| exact (proj1 SCK)].
        intros ? Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP; lia.
      * exact (CONT30 (or_intror KN)).
Qed.

End FsIcpt.

Theorem tramp_sysm_file_setSAU_spec : forall (rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT), TrampSysStmt2SAU.tramp_sysm_file_setSAU_stmt.
Proof. intros rc. exact (@tramp_sysm_file_setSAU_walk rc). Qed.
