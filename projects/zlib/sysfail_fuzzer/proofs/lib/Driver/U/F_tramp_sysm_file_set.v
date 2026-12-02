(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac ITree Nodes Decode SysStep MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit Stdio_pure DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SysState SysStateFacts SysStateBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import TrampSysStmt SysCellsP SysWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require F_memset F_memcpy.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import WriteKitP ReadKitP.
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

Theorem tramp_sysm_file_setSU_spec : TrampSysStmtSU.tramp_sysm_file_setSU_stmt.
Proof.
  unfold TrampSysStmtSU.tramp_sysm_file_setSU_stmt, tramp_sysm_file_set_stmt. intros until src. intros PRE -> HN SRCP.
  destruct PRE as (SC & ST & LO & MI & SEP & TP).
  pose proof SC as SC0. pose proof (conj SC I) as SCK.
  destruct SC as (CA & C1 & CT & CBY & CS & WF).
  apply rw_cells_app in C1 as [CSZ _].
  pose proof (conj CA (conj CSZ (conj CBY I))) as KEEP. clear CA CSZ CBY CT CS.
  unfold SYS_END, PLAN_TAB in SEP.
  destruct (sysm_file_set s (map bv_unsigned src) n (bv_unsigned a0 =? 0)) as [r s'] eqn:MODEL.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp); (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624))]%Z m) as MU.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m) as MU2.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp); (AddrUS.d_fabsent, AddrUS.d_fabsent + 1);
                          (AddrUS.d_fabsent + 8, AddrUS.d_fabsent + 16);
                          (addr! (AddrUS.d_fabsent - 1052672), addr! (AddrUS.d_fabsent - 1052672 + 1048576))]%Z m) as MU3.
  pose proof (wmono_refl psegsUS m) as WM.
  unfold entry_ms.
  carve_frame 32%nat ST.
  lstep. lstep. lstep. lstep. lstep.
  match type of MU2 with munch ?W2 m ?mc =>
    destruct KEEP as (CA & CSZ & CBY & _);
    pose proof (rw_cells_magree psegsUS _ m mc _ _ (magree_of_munch psegsUS W2 m mc MU2 WM) CA) as CA';
    pose proof (rw_cells_magree psegsUS _ m mc _ _ (magree_of_munch psegsUS W2 m mc MU2 WM) CSZ) as CSZ';
    pose proof (rw_cells_magree psegsUS _ m mc _ _ (magree_of_munch psegsUS W2 m mc MU2 WM) CBY) as CBY'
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
    apply evt_done. unfold sys_post.
    do 15 eexists. split; [reflexivity |].
    split; [exact MU |]. split; [exact WM |]. split; [exact MI |]. split; [exact ST |].
    apply (sys_cells_magree psegsUS _ _ m _ _ (magree_of_munch psegsUS _ m _ MU2 WM)); [| exact (proj1 SCK)].
    intros ? Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP; lia.
  -  
    match goal with |- evt _ ?Q (MS _ _ _ _ _ ?m1 _) =>
    assert (CONT30 : (bv_unsigned a0 <> 0 \/ n = 0) ->
      evt psegsUS Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0 t1 t2 (Z_to_bv 64 n) a0 (Z_to_bv 64 (-1))
                            (Z_to_bv 64 1048576) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 (addr! (AddrUS.f_tramp_sysm_file_set + 0x30))) fc None m1 (seg_rom psegsUS)))
    end.
    { intros HOK.
      assert (NUL : (bv_unsigned a0 =? 0) = true -> n = 0)
        by (intro E; apply Z.eqb_eq in E; destruct HOK as [H | H]; [contradiction | exact H]).
      rewrite (fs_model s (map bv_unsigned src) n _ K NUL) in MODEL. injection MODEL as <- <-.
      clear MU2.
      pose proof (conj CBY' I) as CBYK. clear CBY'.
      match goal with |- context [MS _ _ _ _ _ ?mm _] =>
        pose proof (munch_refl [(addr! (AddrUS.d_fabsent), addr! (AddrUS.d_fabsent + 1))] mm) as MUa;
        pose proof (wmono_refl psegsUS mm) as WMa
      end.
      lstep. lstep. lstep. lstep.
       
      match type of MUa with munch ?Wa ?ma ?mb =>
        pose proof (rw_cells_magree psegsUS _ ma mb _ _ (magree_of_munch psegsUS Wa ma mb MUa WMa) (proj1 CBYK)) as CBY0
      end.
      specialize (CBY0 ltac:(intros a Ha; match type of Ha with context [cells_size ?cs] => change (cells_size cs) with (1048576 + 0)%nat in Ha end;
                             rewrite Nat.add_0_r, of_nat_1M in Ha; cbn [outside]; repeat split; try exact I; lia)).
      clear CBYK MUa WMa. pose proof (conj CBY0 I) as CBYK. clear CBY0.
      match goal with |- evt _ ?Q _ =>
      assert (CONT60 : forall (ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word)
                              (m2 : word -> option byte) (zv : word),
        munch [(bv_unsigned sp + -32, bv_unsigned sp);
               (addr! (AddrUS.d_fabsent - 1054208), addr! (AddrUS.d_fabsent + 1624))] m m2 ->
        munch [(bv_unsigned sp + -32, bv_unsigned sp); (addr! (AddrUS.d_fabsent), addr! (AddrUS.d_fabsent + 1));
               (addr! (AddrUS.d_fabsent + 8), addr! (AddrUS.d_fabsent + 16));
               (addr! (AddrUS.d_fabsent - 1052672), addr! (AddrUS.d_fabsent - 1052672 + 1048576))] m m2 ->
        wmono psegsUS m m2 -> mem_inv psegsUS m2 -> stk psegsUS m2 lo (bv_unsigned sp + -32) ->
        rw_cells psegsUS m2 (bv_unsigned sp + -32) [C8 s2; C8 s1; C8 s0; C8 ra] ->
        rw_cells psegsUS m2 (addr! (AddrUS.d_fabsent)) [C1 (Z_to_bv 8 0)] ->
        rw_cells psegsUS m2 (addr! (AddrUS.d_fabsent + 8)) [C8 zv] ->
        rw_cells psegsUS m2 (addr! (AddrUS.d_fabsent - 1052672)) [CB 1048576 (map (Z_to_bv 8) (fs_b1 s))] ->
        evt psegsUS Q (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -32)) gp tp t0' t1' t2' (Z_to_bv 64 n) a0 a0' a1' a2' a3'
                              a4' a5' a6' a7' (Z_to_bv 64 (addr! (AddrUS.d_fabsent))) s3 s4 s5 s6 s7 s8 s9 s10 s11
                              t3' t4' t5' t6')
                         F (Z_to_bv 64 (addr! (AddrUS.f_tramp_sysm_file_set + 0x60))) fc None m2 (seg_rom psegsUS)))
      end.
      { intros ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m2 zv MUt MU3t WMt MI2 ST2 FR2 CA2 CSZ2 CBY2.
        pose proof (conj CBY2 I) as CBK. clear CBY2.
        pose proof (munch_refl [(addr! (AddrUS.d_fabsent + 8), addr! (AddrUS.d_fabsent + 16))] m2) as MU4.
        pose proof (wmono_refl psegsUS m2) as WM4.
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
          apply evt_done. unfold sys_post.
          do 15 eexists. split; [reflexivity |].
          split; [exact MUt |]. split; [exact WMt |]. split; [exact MI2 |]. split; [exact ST2 |].
          eapply (sys_cells_fs psegsUS AddrUS.d_fabsent _ m _ s _ n WF' (magree_of_munch psegsUS _ m _ MU3t WMt)).
          all: lazymatch goal with
            | |- sys_cells _ _ _ _ => exact SC0
            | |- rw_cells _ _ _ [C1 _] => exact CA2
            | |- rw_cells _ _ _ [C8 _] => exact CSZ2
            | |- rw_cells _ _ _ [CB _ _] =>
                rewrite EB;
                match type of MU4 with munch ?W4 ?ma ?mb =>
                  refine (rw_cells_magree psegsUS _ ma mb _ _ (magree_of_munch psegsUS W4 ma mb MU4 WM4) (proj1 CBK) _)
                end;
                intros a Ha; match type of Ha with context [cells_size ?cs] => change (cells_size cs) with (1048576 + 0)%nat in Ha end;
                rewrite Nat.add_0_r, of_nat_1M in Ha; cbn [outside]; repeat split; try exact I; lia
            | |- forall a, _ =>
                intros a Ha H1 H2 H3; unfold PLAN_TAB, SYS_END, FBYTES in *; cbn [outside];
                repeat split; try exact I; destruct SEP; lia
            end.
        -  
          assert (EB : fs_b2 s (map bv_unsigned src) n = upd_range (fs_b1 s) 0 (firstn (Z.to_nat n) (map bv_unsigned src)))
            by (unfold fs_b2; replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; exact KZ); reflexivity).
          assert (A0 : bv_unsigned a0 <> 0) by (destruct HOK as [H | H]; [exact H | contradiction]).
          destruct (SRCP A0 K) as (SRC & LEN & BA).
          unfold buf_apart, PLAN_TAB, SYS_END in BA.
          match type of MU4 with munch ?W4 ?ma ?mb =>
            pose proof (rw_cells_magree psegsUS _ ma mb _ _ (magree_of_munch psegsUS W4 ma mb MU4 WM4) (proj1 CBK)) as CBY3
          end.
          specialize (CBY3 ltac:(intros a Ha; match type of Ha with context [cells_size ?cs] => change (cells_size cs) with (1048576 + 0)%nat in Ha end;
                                rewrite Nat.add_0_r, of_nat_1M in Ha; cbn [outside]; repeat split; try exact I; lia)).
          match type of MU3t with munch ?W3 m ?mb =>
            assert (SRCc : bytes_at psegsUS mb (bv_unsigned a0) src)
              by (apply (bytes_at_transport psegsUS _ m mb _ _ SRC MU3t); cbn [disjoint_from];
                  repeat split; try exact I; rewrite LEN; rewrite Z2Nat.id by lia; destruct SEP; lia)
          end.
          clear MU4 WM4 CBK.
          destruct (rw_cells_CB_split2 psegsUS _ _ 1048576 _ (Z.to_nat n) (nat_1M_le n ltac:(lia)) CBY3) as [CB1 CB2].
          clear CBY3.
          lstep. lstep. lstep. lstep. lstep.
          pose proof (Mem.bytes_at_bound _ _ _ _ SRCc) as SB0.
          pose proof (bv_unsigned_in_range 64 a0) as AR.
          unfold bv_modulus in AR; change (2 ^ Z.of_N 64) with (2 ^ 64) in AR.
          rewrite <- (Z_to_bv_unsigned_id a0).
          eapply (memcpy_ZnPS _ _ F fc) with (Sr := bv_unsigned a0) (n := n) (src := src);
            [ lia | lia | lia | rewrite LEN, Z2Nat.id in SB0 by lia; lia | lia | exact SRCc | exact LEN | exact CB1
            | destruct BA as [BA | (BA & _ & _)]; [lia | lia] | exact MI2 | ].
          intros t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' mcp MUm WMm MIm DC SB.
          fix_ret.
          pose proof (magree_of_munch psegsUS _ _ _ MUm WMm) as MG.
          pose proof (rw_cells_magree psegsUS _ _ mcp _ _ MG FR2) as FR3;
            specialize (FR3 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [destruct SEP; lia | exact I])).
          pose proof (rw_cells_magree psegsUS _ _ mcp _ _ MG CA2) as CA3;
            specialize (CA3 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [lia | exact I])).
          pose proof (rw_cells_magree psegsUS _ _ mcp _ _ MG CSZ2) as CSZ3;
            specialize (CSZ3 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [lia | exact I])).
          pose proof (rw_cells_magree psegsUS _ _ mcp _ _ MG CB2) as CB22;
            specialize (CB22 ltac:(intros x Hx; destruct Hx as [Hx _]; cbn [outside]; split; [lia | exact I])).
          assert (ST3 : stk psegsUS mcp lo (bv_unsigned sp + -32))
            by (eapply stk_transport_mrd; [exact ST2 | exact MUm | exact WMm |];
                intros x Hx; destruct (Z_lt_le_dec x (addr! (AddrUS.d_fabsent - 1052672))) as [L1' | L1'];
                [left; cbn [outside]; split; [lia | exact I] |];
                destruct (Z_lt_le_dec x (addr! (AddrUS.d_fabsent - 1052672) + n)) as [L2 | L2];
                [right; apply (rw_cells_mrd mcp _ _ x DC); cbn [cells_size csize]; rewrite Nat.add_0_r, Z2Nat.id by lia; lia |
                 left; cbn [outside]; split; [lia | exact I]]).
          match type of MUt with munch ?W ?ma ?mb => match type of MUm with munch _ _ ?mc =>
            assert (MUw : munch W mb mc)
              by (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *;
                  split; [lia | exact I])
          end end.
          match type of MU3t with munch ?W ?ma ?mb => match type of MUm with munch _ _ ?mc =>
            assert (MU3w : munch W mb mc)
              by (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *;
                  split; [lia | exact I])
          end end.
          pose proof (munch_trans _ _ _ _ MUt MUw) as MUt'.
          pose proof (munch_trans _ _ _ _ MU3t MU3w) as MU3t'.
          pose proof (wmono_trans psegsUS _ _ _ WMt WMm) as WMt'.
          pose proof (rw_cells_CB_merge2 psegsUS mcp _ _ _ _ _ DC CB22) as M.
          replace (Z.to_nat n + (1048576 - Z.to_nat n))%nat with 1048576%nat in M by (pose proof (nat_1M_le n ltac:(lia)); lia).
          rewrite <- (fs_copy_bytes (fs_b1 s) src (Z.to_nat n) LEN ltac:(rewrite L1; apply nat_1M_le; lia)) in M.
          rewrite <- EB in M.
          clear MUm WMm MG MUt MU3t WMt MUw MU3w FR2 CA2 CSZ2 CB1 CB2 CB22 DC ST2 SB SRCc.
          pose proof (conj M I) as MK. clear M.
          pose proof (munch_refl [(addr! (AddrUS.d_fabsent + 8), addr! (AddrUS.d_fabsent + 16))] mcp) as MU5.
          pose proof (wmono_refl psegsUS mcp) as WM5.
          lstep. lstep.
          lstep. lstep. lstep. lstep. lstep. lstep.
          release_frame FR3 ST3 (bv_unsigned sp).
          apply evt_done. unfold sys_post.
          do 15 eexists. split; [reflexivity |].
          split; [exact MUt' |]. split; [exact WMt' |]. split; [exact MIm |]. split; [exact ST3 |].
          eapply (sys_cells_fs psegsUS AddrUS.d_fabsent _ m _ s _ n WF' (magree_of_munch psegsUS _ m _ MU3t' WMt')).
          all: lazymatch goal with
            | |- sys_cells _ _ _ _ => exact SC0
            | |- rw_cells _ _ _ [C1 _] => exact CA3
            | |- rw_cells _ _ _ [C8 _] => exact CSZ3
            | |- rw_cells _ _ _ [CB _ _] =>
                match type of MU5 with munch ?W5 ?ma ?mb =>
                  refine (rw_cells_magree psegsUS _ ma mb _ _ (magree_of_munch psegsUS W5 ma mb MU5 WM5) (proj1 MK) _)
                end;
                intros a Ha; match type of Ha with context [cells_size ?cs] => change (cells_size cs) with (1048576 + 0)%nat in Ha end;
                rewrite Nat.add_0_r, of_nat_1M in Ha; cbn [outside]; repeat split; try exact I; lia
            | |- forall a, _ =>
                intros a Ha H1 H2 H3; unfold PLAN_TAB, SYS_END, FBYTES in *; cbn [outside];
                repeat split; try exact I; destruct SEP; lia
            end. }
      lstep. if_cases KS; zify_cond KS.
      -  
        assert (SZ0 : s_size s = 0)
          by (first [exact KS | rewrite <- (Z.mod_small (s_size s) (2 ^ 64)) by exact SZR;
                                rewrite <- Z.land_ones by lia; exact KS]).
        assert (EB1 : fs_b1 s = s_bytes s)
          by (unfold fs_b1, file_truncate; cbv zeta; cbn [with_absent s_size]; rewrite SZ0; reflexivity).
        eapply CONT60; [exact MU | exact MU3 | exact WM | exact MI | exact ST | exact FR | exact CA' | exact CSZ' |].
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
        destruct (rw_cells_CB_split2 psegsUS _ _ 1048576 bj (Z.to_nat nt) (nat_1M_le nt ltac:(lia)) (proj1 CBYK)) as [CB1 CB2].
        clear CBYK.
        lstep. lstep. if_cases K4; zify_cond K4;
          [ replace (Z_to_bv 64 (s_size s)) with (Z_to_bv 64 nt)
              by (f_equal; unfold nt, zmin, FILE_MAX; replace (s_size s <? 1048576) with true
                    by (symmetry; apply Z.ltb_lt; lia); reflexivity)
          | lstep; replace (Z_to_bv 64 1048576) with (Z_to_bv 64 nt)
              by (f_equal; unfold nt, zmin, FILE_MAX; replace (s_size s <? 1048576) with false
                    by (symmetry; apply Z.ltb_ge; lia); reflexivity) ].
        all: lstep; lstep; lstep; lstep.
        all: eapply (memset_ZnPS _ _ F fc) with (D := AddrUS.d_fbytes) (n := nt) (junk := firstn (Z.to_nat nt) bj);
               [lia | lia | exact CB1 | exact MI | ].
        all: intros t0' t1' t2' a1' a2' a3' a4'' a5' a6' a7' t3' t4' t5' t6' m' MUm WMm MIm DC.
        all: fix_ret.
        all: pose proof (magree_of_munch psegsUS _ _ _ MUm WMm) as MG.
        all: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CA') as CA2;
             specialize (CA2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [lia | exact I])).
        all: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CSZ') as CSZ2;
             specialize (CSZ2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [lia | exact I])).
        all: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG FR) as FR2;
             specialize (FR2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; split; [destruct SEP; lia | exact I])).
        all: pose proof (rw_cells_magree psegsUS _ _ m' _ _ MG CB2) as CB22;
             specialize (CB22 ltac:(intros x Hx; destruct Hx as [Hx _]; cbn [outside]; split; [lia | exact I])).
        all: assert (ST2 : stk psegsUS m' lo (bv_unsigned sp + -32))
               by (eapply stk_transport_mrd; [exact ST | exact MUm | exact WMm |];
                   intros x Hx; destruct (Z_lt_le_dec x AddrUS.d_fbytes) as [L1 | L1];
                   [left; cbn [outside]; split; [lia | exact I] |];
                   destruct (Z_lt_le_dec x (AddrUS.d_fbytes + nt)) as [L2 | L2];
                   [right; apply (rw_cells_mrd m' _ _ x DC); cbn [cells_size csize]; lia |
                    left; cbn [outside]; split; [lia | exact I]]).
        all: match type of MU with munch ?W ?ma ?mb => match type of MUm with munch _ _ ?mc =>
               assert (MUw : munch W mb mc)
                 by (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *;
                     split; [lia | exact I])
             end end.
        all: match type of MU3 with munch ?W ?ma ?mb => match type of MUm with munch _ _ ?mc =>
               assert (MU3w : munch W mb mc)
                 by (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *;
                     split; [lia | exact I])
             end end.
        all: pose proof (munch_trans _ _ _ _ MU MUw) as MUt.
        all: pose proof (munch_trans _ _ _ _ MU3 MU3w) as MU3t.
        all: pose proof (wmono_trans psegsUS _ _ _ WM WMm) as WMt.
        all: pose proof (rw_cells_CB_merge2 psegsUS m' AddrUS.d_fbytes _ _ _ _ DC CB22) as M.
        all: pose proof (nat_1M_le nt ltac:(lia)) as HNn.
        all: replace (Z.to_nat nt + (1048576 - Z.to_nat nt))%nat with 1048576%nat in M by lia.
        all: assert (LB' : length (s_bytes s) = 1048576%nat) by (rewrite LB; unfold FILE_MAX; exact to_nat_1M).
        all: unfold bj in M; rewrite <- (fs_trunc_bytes (s_bytes s) (Z.to_nat nt) ltac:(lia)) in M.
        all: rewrite <- EB1 in M.
        all: eapply CONT60; [exact MUt | exact MU3t | exact WMt | exact MIm | exact ST2 | exact FR2 | exact CA2 | exact CSZ2 | exact M]. }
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
        apply evt_done. unfold sys_post.
        do 15 eexists. split; [reflexivity |].
        split; [exact MU |]. split; [exact WM |]. split; [exact MI |]. split; [exact ST |].
        apply (sys_cells_magree psegsUS _ _ m _ _ (magree_of_munch psegsUS _ m _ MU2 WM)); [| exact (proj1 SCK)].
        intros ? Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP; lia.
      * exact (CONT30 (or_intror KN)).
Qed.
