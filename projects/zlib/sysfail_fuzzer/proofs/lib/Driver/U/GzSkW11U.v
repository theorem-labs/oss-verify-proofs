(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS GzSeekM GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzSkW4U GzSkW6U GzSkW8U GzSkW10U.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSkArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzErrorWalkSU.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SysCellsP.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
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
Local Ltac brc :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let H := fresh "C" in
      first [assert (H : c = true) by (vm_compute; reflexivity) | assert (H : c = false) by (vm_compute; reflexivity)];
      rewrite H; cbv iota; clear H
  end.



Definition CP_GROUPS : list nat := [1; 2; 1; 1; 7; 1; 1; 1; 1; 2; 4; 1; 1; 1; 1; 1; 1; 4]%nat.
Ltac split_groups H ns0 :=
  let ns := eval cbv delta [CP_GROUPS] in ns0 in
  lazymatch ns with
  | (?n :: ?r)%list =>
      lazymatch r with
      | nil => idtac
      | _ =>
          lazymatch type of H with
          | rw_cells ?segs ?m ?A ?cs =>
              let K := fresh "K" in let R := fresh "R" in
              change cs with (firstn n cs ++ skipn n cs) in H;
              destruct (proj1 (rw_cells_app segs m A (firstn n cs) (skipn n cs)) H) as [K R]; clear H;
              cbn [firstn skipn] in K, R;
              cbn [cells_size csize Nat.add] in R;
              repeat match type of R with context [Z.of_nat ?k] =>
                let v := eval vm_compute in (Z.of_nat k) in change (Z.of_nat k) with v in R end;
              repeat match type of R with context [Z.add (Z.add ?B ?x) ?y] =>
                is_Zlit x; is_Zlit y; let v := eval vm_compute in (x + y)%Z in
                replace (Z.add (Z.add B x) y) with (Z.add B v) in R by lia end;
              split_groups R r
          end
      end
  end.
Ltac join_one :=
  lazymatch goal with
  | |- rw_cells ?segs ?m ?A ?cs =>
      first [ match goal with K : rw_cells segs m ?A' ?cs' |- _ =>
                unify cs cs'; apply (rwc_at segs m A' A cs); [lia| exact K] end
            | idtac "JOINFAIL" A cs; fail 1 ]
  end.
Ltac join_groups ns0 :=
  let ns := eval cbv delta [CP_GROUPS] in ns0 in
  lazymatch ns with
  | (?n :: ?r)%list =>
      lazymatch r with
      | nil => join_one
      | _ =>
          lazymatch goal with
          | |- rw_cells ?segs ?m ?A ?cs =>
              change cs with (firstn n cs ++ skipn n cs);
              apply (proj2 (rw_cells_app segs m A (firstn n cs) (skipn n cs))); cbn [firstn skipn]; split;
              [ join_one
              | cbn [cells_size csize Nat.add];
                repeat match goal with |- context [Z.of_nat ?k] =>
                  let v := eval vm_compute in (Z.of_nat k) in change (Z.of_nat k) with v end;
                join_groups r ]
          end
      end
  end.
Ltac split_goal_at n :=
  lazymatch goal with
  | |- rw_cells ?segs ?m ?A ?cs =>
      change cs with (firstn n cs ++ skipn n cs);
      apply (proj2 (rw_cells_app segs m A (firstn n cs) (skipn n cs))); cbn [firstn skipn]; split;
      [ | cbn [cells_size csize Nat.add];
          repeat match goal with |- context [Z.of_nat ?k] =>
            let v := eval vm_compute in (Z.of_nat k) in change (Z.of_nat k) with v end ]
  end.
Local Ltac br_eq_f K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K;
      [ exfalso; unfold bv_eqb in K; rewrite ?unsigned_lit_wrap in K; apply Z.eqb_eq in K; lia | clear K ]
  end.



Definition seek_c1_cells (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    : list cell :=
  [C4 (Z_to_bv 64 0); CB 4 pad1; C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 (gz_pos g));
   C4 (Z_to_bv 64 (gz_mode g)); C4 (Z_to_bv 64 (gz_fd g)); C8 (Z_to_bv 64 pa); C4 (Z_to_bv 64 (gz_size g));
   C4 (Z_to_bv 64 (gz_want g)); C8 (Z_to_bv 64 ia); C8 (Z_to_bv 64 oa); C4 (Z_to_bv 64 (gz_direct g));
   C4 (Z_to_bv 64 (pick (gz_rd g) (gz_junk g) jk)); C4 (Z_to_bv 64 1); C4 (Z_to_bv 64 (gz_again g));
   C8 (Z_to_bv 64 (pick (gz_rd g) (gz_start g) st0)); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
   C4 (Z_to_bv 64 (gz_level g)); C4 (Z_to_bv 64 (gz_strategy g));
   C4 (Z_to_bv 64 (pick (negb (gz_rd g)) (gz_reset g) rs)); C4 (Z_to_bv 64 (pick (negb (gz_rd g)) (gz_finish g) fn));
   C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 (gz_err g)); CB 4 pad2; C8 (Z_to_bv 64 ma);
   C8 (Z_to_bv 64 (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g))); C4 (Z_to_bv 64 (gz_avail_in g));
   CB 12 zr1; C8 (Z_to_bv 64 (if gz_has_def g then gz_ptr_val oa (gz_next_out g) else no));
   C4 (Z_to_bv 64 (pick (gz_has_def g) (gz_avail_out g) ao)); CB 76 zr2].



Lemma seek_copy_ok_to_err : forall (ra gp tp t0 t1 t2 s0 a2 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (pos lo : Z) (spe : word) (j : list byte) (s1o s0o rao : word)
    (s : SysState.sysS) (e r : Z) (s' : SysState.sysS) (P : machine_state -> Prop),
  tramp_sys_lseek_stmt psegsUS AddrUS.d_fabsent AddrUS.f_tramp_sys_lseek ->
  0 < p -> p + 248 <= 2^47 -> gz_mode g = GZ_READ -> gz_rd g = true -> gz_how g = COPY ->
  -2^31 <= gz_fd g < 2^31 -> 0 <= gz_have g < 2^32 -> -2^63 <= gz_pos g < 2^63 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  rw_cells psegsUS m (bv_unsigned spe + -32) [CB 8 j; C8 s1o; C8 s0o; C8 rao] ->
  stk psegsUS m lo (bv_unsigned spe + -32) -> 0 <= lo -> lo + 48 <= bv_unsigned spe -> bv_unsigned spe <= 2^47 ->
  p + 248 <= bv_unsigned spe - 48 ->
  p + 248 <= PLAN_TAB AddrUS.d_fabsent \/ SYS_END AddrUS.d_fabsent <= p ->
  p + 248 <= errno_addr tp \/ errno_addr tp + 4 <= p ->
  sys_cells psegsUS AddrUS.d_fabsent m s -> rw_cells psegsUS m (errno_addr tp) [C4 (Z_to_bv 64 e)] -> mem_inv psegsUS m ->
  errno_addr tp + 4 <= bv_unsigned spe - 48 \/ bv_unsigned spe <= errno_addr tp ->
  SYS_END AddrUS.d_fabsent <= bv_unsigned spe - 48 \/ bv_unsigned spe <= PLAN_TAB AddrUS.d_fabsent ->
  SYS_END AddrUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrUS.d_fabsent ->
  164 <= bv_unsigned tp ->
  SysState.sys_lseek s e (gz_fd g) (SysState.s64 (pos - SysState.s64 (gz_pos g + gz_have g))) SysState.SEEK_CUR
    = (r, e, s') -> r <> -1 -> 0 <= r < 2^63 ->
  0 <= pos <= GzSeekM.GZ_OFF_MAX -> (gz_pos g < 0 -> pos <= GzSeekM.GZ_OFF_MAX + gz_pos g) ->    
  -2^63 <= pos - (gz_pos g + gz_have g) ->                                                        
  (forall (t0' t1' t2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m2 : mem) (e2 : Z),
     munch [(bv_unsigned spe + -32 - LSEEK_DEPTH, bv_unsigned spe + -32); (PLAN_TAB AddrUS.d_fabsent, SYS_END AddrUS.d_fabsent);
            (errno_addr tp, errno_addr tp + 4); (p, p + 152); (p + 160, p + 176)] m m2 ->
     wmono psegsUS m m2 -> mem_inv psegsUS m2 -> stk psegsUS m2 lo (bv_unsigned spe + -32) ->
     rw_cells psegsUS m2 (bv_unsigned spe + -32) [CB 8 j; C8 s1o; C8 s0o; C8 rao] ->
     sys_cells psegsUS AddrUS.d_fabsent m2 s' ->
     Z_to_bv 64 e2 = Z_to_bv 64 e -> rw_cells psegsUS m2 (errno_addr tp) [C4 (Z_to_bv 64 e2)] ->
     rw_cells psegsUS m2 p (seek_c1_cells g pa ma ia oa (if gz_next_live g then oa + gz_next g else nx) st0 jk hw ef
                             rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzseek64 + 364)) (Z_to_bv 64 (bv_unsigned spe + -32)) gp tp t0' t1' t2'
                (Z_to_bv 64 p) (Z_to_bv 64 pos) (Z_to_bv 64 p) (Z_to_bv 64 0) (Z_to_bv 64 0) a3' a4' a5' a6' a7'
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6') F (Z_to_bv 64 AddrUS.f_gz_error) fc None m2
             (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -32)) gp tp t0 t1 t2 s0 (Z_to_bv 64 pos) (Z_to_bv 64 p)
                        (Z_to_bv 64 (gz_pos g)) a2 (Z_to_bv 64 (-1)) (Z_to_bv 64 (gz_mode g)) a5 a6 a7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrUS.f_gzseek64 + 248)) fc None m
                  (seg_rom psegsUS)).
Proof.
  intros until P. intros LS Hp HPH Hm Hrd Hhow Hfd Hhv Hxp Hc L1 L2 L3 L4 FR ST LO0 LOSP SPHI PSP PSY PER SC ERR MI
    SE1 SE2 SE3 TP HL HR HRr Hpos P3 P4 HP.
  assert (Hpr : -2^63 <= pos < 2^63) by (unfold GzSeekM.GZ_OFF_MAX in Hpos; lia).
  assert (Hd : -2^63 <= pos - gz_pos g < 2^63).
  { unfold GzSeekM.GZ_OFF_MAX in *. destruct (Z.ltb_spec (gz_pos g) 0) as [L|L]; [specialize (P3 L)|]; lia. }
  unfold gz_cells, c4, c8 in Hc.
  replace (pick (gz_rd g) (gz_how g) hw) with 1 in Hc by (unfold pick; rewrite Hrd, Hhow; reflexivity).
  pose proof (munch_refl [(bv_unsigned spe + -32 - LSEEK_DEPTH, bv_unsigned spe + -32)] m) as MUf.
  rewrite Hm. unfold GZ_READ.
   
  zstep. zstep. zstep. brc.
   
  zstep. zstep. zstep. brc.
   
  zstep. zstep. zstep. zstep.
  rewrite (GzSkW10U.subtrap1_ok pos (gz_pos g) ltac:(lia) Hxp Hd). cbv iota.
   
  zstep. rewrite (GzSkW8U.zx32_small (gz_have g) Hhv).
  zstep. zstep. zstep. zstep.
  rewrite (GzSkW10U.subtrap2_ok pos (gz_pos g) (gz_have g) Hpr Hxp Hd Hhv ltac:(lia)). cbv iota.
   
  zstep. rewrite (sx32_small (gz_fd g)) by (clear - Hfd; lia).
  zstep. zstep. zstep. zstep.
  assert (EA1 : Z_to_bv 64 (pos + - (gz_pos g mod 18446744073709551616) + - gz_have g)
                = Z_to_bv 64 (SysState.s64 (pos - SysState.s64 (gz_pos g + gz_have g)))).
  { apply GzSkW4U.Z_to_bv_cong. rewrite GzSkW4U.s64_mod64.
    rewrite Zminus_mod, GzSkW4U.s64_mod64, <- Zminus_mod.
    replace (pos - (gz_pos g + gz_have g)) with ((pos - gz_pos g) + - gz_have g) by lia.
    apply GzSkW4U.mod_add_cong. symmetry. apply GzSkW6U.sub_mod_r. }
  rewrite EA1.
  assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned spe + -32)) = bv_unsigned spe + -32)
    by (rewrite unsigned_lit by lia; lia).
  eapply evt_cut.
  { eapply GzSkW10U.lseek_cur_ok_call;
      [ exact LS | exact SC | exact ERR | rewrite USP; exact ST | unfold LSEEK_DEPTH; rewrite USP; lia
      | reflexivity | exact Hfd | reflexivity | apply GzSkW4U.s64_rng | reflexivity | exact MI
      | unfold LSEEK_DEPTH; rewrite USP; lia | unfold LSEEK_DEPTH; rewrite USP; lia | exact SE3 | exact TP | exact HL
      | exact HR ]. }
  cbv beta. intros ms2 (e2 & He2 & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6'
                        & m2 & E2 & MU2 & WM2 & MI2 & ST2 & SC' & ERR2).
  subst ms2. rewrite USP in MU2, ST2.
  assert (FR2 : rw_cells psegsUS m2 (bv_unsigned spe + -32) [CB 8 j; C8 s1o; C8 s0o; C8 rao]).
  { eapply rw_cells_transport; [exact FR| exact MU2| exact WM2|]. cbn [disjoint_from]. simpl_sizes.
    unfold LSEEK_DEPTH. lia. }
  clear FR.
  assert (Hc2 : rw_cells psegsUS m2 p _) by (eapply rw_cells_transport; [exact Hc| exact MU2| exact WM2|
                cbn [disjoint_from]; simpl_sizes; rewrite ?L1, ?L2, ?L3, ?L4; cbn; unfold LSEEK_DEPTH; lia]).
  clear Hc.
   
  assert (MUc : munch [(bv_unsigned spe + -32 - LSEEK_DEPTH, bv_unsigned spe + -32);
                       (PLAN_TAB AddrUS.d_fabsent, SYS_END AddrUS.d_fabsent);
                       (errno_addr tp, errno_addr tp + 4); (p, p + 152); (p + 160, p + 176)] m m2).
  { eapply munch_weaken; [| exact MU2]. unfold sub_fp. intros x Hx. cbn [outside] in Hx |- *.
    destruct Hx as (H1 & H2 & H3 & _). exact (conj H1 (conj H2 (conj H3 I))). }
  clear MU2 MUf.
  pose proof (munch_refl [(p, p + 152); (p + 160, p + 176)] m2) as MUh.
  pose proof (wmono_refl psegsUS m2) as WMh.
  match goal with |- context [ret_pc (Z_to_bv 64 ?x)] =>
    replace (ret_pc (Z_to_bv 64 x)) with (Z_to_bv 64 x) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
   
  zstep. zstep. br_eq_f B5.
   
  split_groups Hc2 CP_GROUPS.
  match goal with K : rw_cells _ _ (p + 88) [C4 _; C4 _] |- _ => apply GzSkW10U.rw_cells_C4C4_merge in K end.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  match goal with K : rw_cells _ _ (p + 88) [C8 (Z_to_bv 64 0)] |- _ => apply GzSkW10U.rw_cells_C8_zero_split in K end.
  apply evt_done. eapply HP.
  - exact MUc.
  - exact WM2.
  - exact MI2.
  - exact ST2.
  - exact FR2.
  - eapply sys_cells_magree; [apply (magree_of_munch _ _ _ _ MUh WMh)
                             | intros ?a ?Ha; cbn [outside]; split; [lia| split; [lia| exact I]]
                             | exact SC'].
  - exact He2.
  - exact ERR2.
  - clear HP. unfold seek_c1_cells.
    split_goal_at 12%nat.
    + join_groups [1; 2; 1; 1; 7]%nat.
    + join_groups [1; 1; 1; 1; 2; 4; 1; 1; 1; 1; 1; 1; 4]%nat.
Qed.

 
Definition seek_c2_cells (g : gzst) (pa ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte)
    : list cell :=
  [C4 (Z_to_bv 64 0); CB 4 pad1; C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 (gz_pos g));
   C4 (Z_to_bv 64 (gz_mode g)); C4 (Z_to_bv 64 (gz_fd g)); C8 (Z_to_bv 64 pa); C4 (Z_to_bv 64 (gz_size g));
   C4 (Z_to_bv 64 (gz_want g)); C8 (Z_to_bv 64 ia); C8 (Z_to_bv 64 oa); C4 (Z_to_bv 64 (gz_direct g));
   C4 (Z_to_bv 64 (pick (gz_rd g) (gz_junk g) jk)); C4 (Z_to_bv 64 1); C4 (Z_to_bv 64 (gz_again g));
   C8 (Z_to_bv 64 (pick (gz_rd g) (gz_start g) st0)); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
   C4 (Z_to_bv 64 (gz_level g)); C4 (Z_to_bv 64 (gz_strategy g));
   C4 (Z_to_bv 64 (pick (negb (gz_rd g)) (gz_reset g) rs)); C4 (Z_to_bv 64 (pick (negb (gz_rd g)) (gz_finish g) fn));
   C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 4 pad2; C8 (Z_to_bv 64 0);
   C8 (Z_to_bv 64 (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g))); C4 (Z_to_bv 64 (gz_avail_in g));
   CB 12 zr1; C8 (Z_to_bv 64 (if gz_has_def g then gz_ptr_val oa (gz_next_out g) else no));
   C4 (Z_to_bv 64 (pick (gz_has_def g) (gz_avail_out g) ao)); CB 76 zr2].

 
Lemma seek_copy_ok_from_err : forall (gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (pos lo : Z) (spe : word) (j : list byte) (s1o s0o rao : word)
    (P : machine_state -> Prop),
  0 < p -> p + 248 <= bv_unsigned spe - 48 -> gz_mode g = GZ_READ -> gz_rd g = true -> gz_how g = COPY ->
  rw_cells psegsUS m p (seek_c2_cells g pa ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  rw_cells psegsUS m (bv_unsigned spe + -32) [CB 8 j; C8 s1o; C8 s0o; C8 rao] ->
  stk psegsUS m lo (bv_unsigned spe + -32) -> 0 <= lo -> lo + 48 <= bv_unsigned spe -> bv_unsigned spe <= 2^47 ->
  mem_inv psegsUS m ->
  (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
     munch [(p, p + 152); (p + 160, p + 176)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     stk psegsUS m' lo (bv_unsigned spe) ->
     rw_cells psegsUS m' p (gz_cells (GzSeekM.gz_seek_copy g pos) pa 0 ia oa nx st0 jk hw ef rs fn
                             (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)) no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR rao spe gp tp t0' t1' t2' s0o s1o (Z_to_bv 64 pos) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 t3' t4' t5' t6') F (ret_pc rao) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzseek64 + 364)) (Z_to_bv 64 (bv_unsigned spe + -32)) gp tp t0 t1 t2
                        (Z_to_bv 64 p) (Z_to_bv 64 pos) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                        t3 t4 t5 t6) F (Z_to_bv 64 (AddrUS.f_gzseek64 + 364)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hp PSP Hm Hrd Hhow Hc L1 L2 L3 L4 FR ST LO0 LOSP SPHI MI HP.
  unfold seek_c2_cells in Hc.
  pose proof (munch_refl [(p, p + 152); (p + 160, p + 176)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  split_groups Hc CP_GROUPS.
   
  zstep. zstep. zstep.
   
  zstep. zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned spe). zstep.
  apply evt_done. eapply HP.
  - exact MU.
  - exact WM.
  - exact MI.
  - exact ST.
  - clear HP.
    unfold GzSeekM.gz_seek_copy, gz_cells, c4, c8, pick, gz_next_live, gz_rd, gz_has_def.
    unfold gz_set_errmsg.
    cbn [gz_set_pos gz_set_avail_in gz_set_msg gz_set_err gz_set_skip gz_set_past gz_set_eof gz_set_have gz_have gz_next
         gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_junk gz_how gz_again gz_start gz_eof gz_past gz_level
         gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in gz_avail_out gz_next_in gz_next_out gz_strm gz_msg
         gz_in gz_out gz_self gz_path gz_path_blk gz_bufs].
    unfold pick, gz_rd, gz_has_def in *.
    rewrite ?Hm, ?Z.eqb_refl in *. cbn [negb Z.ltb Z.eqb Z.compare Pos.compare] in *.
    rewrite Hhow. unfold COPY.
    split_goal_at 12%nat.
    + join_groups [1; 2; 1; 1; 7]%nat.
    + join_groups [1; 1; 1; 1; 2; 4; 1; 1; 1; 1; 1; 1; 4]%nat.
Qed.

 
Local Ltac move_cells mo mn MU WM :=
  repeat match goal with
         | K : rw_cells psegsUS mo ?A ?cs |- _ =>
             let K' := fresh "T" in
             assert (K' : rw_cells psegsUS mn A cs)
               by (eapply rw_cells_transport; [exact K| exact MU| exact WM| cbn [disjoint_from]; simpl_sizes; lia]);
             clear K
         end.

Local Ltac fp_weaken :=
  unfold sub_fp; intros ?x ?Hx; cbn [outside] in Hx |- *; repeat split; lia.

 
Lemma seek_copy_err_nomsg : forall (gp tp t0 t1 t2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (pos lo : Z) (spe : word) (j : list byte) (s1o s0o rao : word)
    (P : machine_state -> Prop),
  0 < p -> p mod 8 = 0 -> p + 248 <= lo ->
  rw_cells psegsUS m p (seek_c1_cells g pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  rw_cells psegsUS m (bv_unsigned spe + -32) [CB 8 j; C8 s1o; C8 s0o; C8 rao] ->
  stk psegsUS m lo (bv_unsigned spe + -32) -> lo + 80 <= bv_unsigned spe -> bv_unsigned spe <= 2^47 ->
  mem_inv psegsUS m ->
  (forall (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
     munch [(bv_unsigned spe + -80, bv_unsigned spe + -32); (p + 120, p + 124)] m m' -> wmono psegsUS m m' ->
     mem_inv psegsUS m' -> stk psegsUS m' lo (bv_unsigned spe + -32) ->
     rw_cells psegsUS m' (bv_unsigned spe + -32) [CB 8 j; C8 s1o; C8 s0o; C8 rao] ->
     rw_cells psegsUS m' p (seek_c2_cells g pa ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzseek64 + 364)) (Z_to_bv 64 (bv_unsigned spe + -32)) gp tp t0' t1' t2'
                (Z_to_bv 64 p) (Z_to_bv 64 pos) a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3' t4' t5' t6') F (Z_to_bv 64 (AddrUS.f_gzseek64 + 364)) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzseek64 + 364)) (Z_to_bv 64 (bv_unsigned spe + -32)) gp tp t0 t1 t2
                        (Z_to_bv 64 p) (Z_to_bv 64 pos) (Z_to_bv 64 p) (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 AddrUS.f_gz_error) fc None m
                  (seg_rom psegsUS)).
Proof.
  intros until P. intros Hp PA PLO Hc L1 L2 L3 L4 FR ST LOSP SPHI MI HP.
  unfold seek_c1_cells in Hc. split_groups Hc CP_GROUPS.
  match goal with K : rw_cells _ _ (p + 128) [C8 _] |- _ => rename K into K128 end.
   
  eapply (GzErrorWalkSU.ge_pro_nomsg P p 0 0 (bv_unsigned spe + -32) lo m F fc);
    [lia| lia| exact PA| exact MI| exact ST| lia| left; lia| exact K128| ].
  intros m1 j1 MU1 WM1 MI1 ST1 FR1.
  move_cells m m1 MU1 WM1.
  match goal with K : rw_cells _ m1 (p + 120) [C4 _] |- _ => rename K into K120 end.
   
  eapply (GzErrorWalkSU.ge_set_null P p 0 _ m1 F fc); [lia| lia| lia| lia| exact MI1| exact K120| ].
  intros m2 MU2 WM2 MI2 K120b.
  clear K120.
  assert (ST2 : stk psegsUS m2 lo (bv_unsigned spe + -32 + -48))
    by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| cbn [disjoint_from]; lia]).
  move_cells m1 m2 MU2 WM2.
  match goal with K : rw_cells _ m2 (bv_unsigned spe + -32 + -48) _ |- _ => rename K into FR2 end.
   
  eapply (GzErrorWalkSU.ge_epi P (bv_unsigned spe + -32) lo j1 (Z_to_bv 64 (AddrUS.f_gzseek64 + 364)) (Z_to_bv 64 p)
            (Z_to_bv 64 pos) s2 s3 m2 F fc); [exact MI2| exact ST2| lia| exact FR2| ].
  intros ST3.
  rewrite ret_pc_even by lia.
  apply evt_done. eapply HP.
  - eapply munch_trans; [eapply munch_weaken; [| exact MU1] | eapply munch_weaken; [| exact MU2]]; fp_weaken.
  - eapply wmono_trans; [exact WM1| exact WM2].
  - exact MI2.
  - exact ST3.
  - match goal with K : rw_cells _ m2 (bv_unsigned spe + -32) _ |- _ => exact K end.
  - clear HP. unfold seek_c2_cells.
    split_goal_at 12%nat.
    + join_groups [1; 2; 1; 1; 7]%nat.
    + join_groups [1; 1; 1; 1; 2; 4; 1; 1; 1; 1; 1; 1; 4]%nat.
Qed.



Lemma seek_copy_err_to_free : forall (gp tp t0 t1 t2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (pos lo : Z) (spe : word) (j : list byte) (s1o s0o rao : word)
    (P : machine_state -> Prop),
  0 < p -> p mod 8 = 0 -> p + 248 <= lo -> 0 < ma < 2^64 -> -2^31 <= gz_err g < 2^31 -> gz_err g <> -4 ->
  rw_cells psegsUS m p (seek_c1_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  rw_cells psegsUS m (bv_unsigned spe + -32) [CB 8 j; C8 s1o; C8 s0o; C8 rao] ->
  stk psegsUS m lo (bv_unsigned spe + -32) -> lo + 80 <= bv_unsigned spe -> bv_unsigned spe <= 2^47 ->
  mem_inv psegsUS m ->
  (forall (m1 : mem) (j1 : list byte),
     munch [(bv_unsigned spe + -80, bv_unsigned spe + -32)] m m1 -> wmono psegsUS m m1 -> mem_inv psegsUS m1 ->
     stk psegsUS m1 lo (bv_unsigned spe + -80) ->
     rw_cells psegsUS m1 (bv_unsigned spe + -80)
       [CB 8 j1; C8 s3; C8 s2; C8 (Z_to_bv 64 pos); C8 (Z_to_bv 64 p); C8 (Z_to_bv 64 (AddrUS.f_gzseek64 + 364))] ->
     rw_cells psegsUS m1 (bv_unsigned spe + -32) [CB 8 j; C8 s1o; C8 s0o; C8 rao] ->
     rw_cells psegsUS m1 p (seek_c1_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR (Z_to_bv 64 (AddrUS.f_gz_error + 72)) (Z_to_bv 64 (bv_unsigned spe + -80)) gp tp t0 t1 t2
                (Z_to_bv 64 0) (Z_to_bv 64 p) (Z_to_bv 64 ma) (Z_to_bv 64 0) (Z_to_bv 64 (gz_err g)) (Z_to_bv 64 (-4))
                a4 a5 a6 a7 (Z_to_bv 64 0) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
           (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RFREE_SYM) fc None m1 (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzseek64 + 364)) (Z_to_bv 64 (bv_unsigned spe + -32)) gp tp t0 t1 t2
                        (Z_to_bv 64 p) (Z_to_bv 64 pos) (Z_to_bv 64 p) (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4 a5 a6 a7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 AddrUS.f_gz_error) fc None m
                  (seg_rom psegsUS)).
Proof.
  intros until P. intros Hp PA PLO Hma Her Hen Hc L1 L2 L3 L4 FR ST LOSP SPHI MI HP.
  unfold seek_c1_cells in Hc. split_groups Hc CP_GROUPS.
  match goal with K : rw_cells _ _ (p + 128) [C8 _] |- _ => rename K into K128 end.
  match goal with K : rw_cells _ _ (p + 120) [C4 _] |- _ => rename K into K120 end.
   
  eapply (GzErrorWalkSU.ge_pro_free P p 0 0 ma (gz_err g) (bv_unsigned spe + -32) lo m F fc);
    [lia| lia| exact PA| exact Hma| exact Her| exact Hen| exact MI| exact ST| lia| left; lia| exact K128| exact K120| ].
  intros m1 j1 MU1 WM1 MI1 ST1 FR1.
  move_cells m m1 MU1 WM1.
   
  unfold GzErrorWalkSU.GZE_44. zstep.
  replace (bv_unsigned spe + -32 + -48) with (bv_unsigned spe + -80) in * by lia.
  apply evt_done. eapply HP.
  - eapply munch_weaken; [| exact MU1]. fp_weaken.
  - exact WM1.
  - exact MI1.
  - exact ST1.
  - match goal with K : rw_cells _ m1 (bv_unsigned spe + -80) _ |- _ => exact K end.
  - match goal with K : rw_cells _ m1 (bv_unsigned spe + -32) _ |- _ => exact K end.
  - clear HP. unfold seek_c1_cells.
    split_goal_at 12%nat.
    + join_groups [1; 2; 1; 1; 7]%nat.
    + join_groups [1; 1; 1; 1; 2; 4; 1; 1; 1; 1; 1; 1; 4]%nat.
Qed.

 
Lemma seek_copy_err_from_free : forall (ra0 gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (pos lo : Z) (spe : word) (j j1 : list byte) (s1o s0o rao s2o s3o : word)
    (P : machine_state -> Prop),
  0 < p -> p + 248 <= lo ->
  rw_cells psegsUS m p (seek_c1_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  rw_cells psegsUS m (bv_unsigned spe + -32) [CB 8 j; C8 s1o; C8 s0o; C8 rao] ->
  rw_cells psegsUS m (bv_unsigned spe + -80)
    [CB 8 j1; C8 s3o; C8 s2o; C8 (Z_to_bv 64 pos); C8 (Z_to_bv 64 p); C8 (Z_to_bv 64 (AddrUS.f_gzseek64 + 364))] ->
  stk psegsUS m lo (bv_unsigned spe + -80) -> lo + 80 <= bv_unsigned spe -> bv_unsigned spe <= 2^47 ->
  mem_inv psegsUS m ->
  (forall (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
     munch [(bv_unsigned spe + -80, bv_unsigned spe + -32); (p + 120, p + 124); (p + 128, p + 136)] m m' ->
     wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (bv_unsigned spe + -32) ->
     rw_cells psegsUS m' (bv_unsigned spe + -32) [CB 8 j; C8 s1o; C8 s0o; C8 rao] ->
     rw_cells psegsUS m' p (seek_c2_cells g pa ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzseek64 + 364)) (Z_to_bv 64 (bv_unsigned spe + -32)) gp tp t0' t1' t2'
                (Z_to_bv 64 p) (Z_to_bv 64 pos) a0' a1' a2' a3' a4' a5' a6' a7' s2o s3o s4 s5 s6 s7 s8 s9 s10 s11
                t3' t4' t5' t6') F (Z_to_bv 64 (AddrUS.f_gzseek64 + 364)) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra0 (Z_to_bv 64 (bv_unsigned spe + -80)) gp tp t0 t1 t2 (Z_to_bv 64 0) (Z_to_bv 64 p)
                        a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 0) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F
                  (Z_to_bv 64 (AddrUS.f_gz_error + 72)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hp PLO Hc L1 L2 L3 L4 FR FRE ST LOSP SPHI MI HP.
  replace (bv_unsigned spe + -80) with (bv_unsigned spe + -32 + -48) in * by lia.
  change (Z_to_bv 64 (AddrUS.f_gz_error + 72)) with (Z_to_bv 64 GzErrorWalkSU.GZE_48).
  unfold seek_c1_cells in Hc. split_groups Hc CP_GROUPS.
  match goal with K : rw_cells _ _ (p + 128) [C8 _] |- _ => rename K into K128 end.
   
  eapply GzErrorWalkSU.ge_afree.
   
  eapply (GzErrorWalkSU.ge_clr P p _ m F fc); [lia| lia| exact MI| exact K128| ].
  intros m1 MU1 WM1 MI1 K128b.
  clear K128.
  assert (ST1 : stk psegsUS m1 lo (bv_unsigned spe + -32 + -48))
    by (eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1| cbn [disjoint_from]; lia]).
  move_cells m m1 MU1 WM1.
  match goal with K : rw_cells _ m1 (p + 120) [C4 _] |- _ => rename K into K120 end.
   
  eapply (GzErrorWalkSU.ge_set_null P p 0 _ m1 F fc); [lia| lia| lia| lia| exact MI1| exact K120| ].
  intros m2 MU2 WM2 MI2 K120b.
  clear K120.
  assert (ST2 : stk psegsUS m2 lo (bv_unsigned spe + -32 + -48))
    by (eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2| cbn [disjoint_from]; lia]).
  move_cells m1 m2 MU2 WM2.
  match goal with K : rw_cells _ m2 (bv_unsigned spe + -32 + -48) _ |- _ => rename K into FR2 end.
   
  eapply (GzErrorWalkSU.ge_epi P (bv_unsigned spe + -32) lo j1 (Z_to_bv 64 (AddrUS.f_gzseek64 + 364)) (Z_to_bv 64 p)
            (Z_to_bv 64 pos) s2o s3o m2 F fc); [exact MI2| exact ST2| lia| exact FR2| ].
  intros ST3.
  rewrite ret_pc_even by lia.
  apply evt_done. eapply HP.
  - eapply munch_trans; [eapply munch_weaken; [| exact MU1] | eapply munch_weaken; [| exact MU2]]; fp_weaken.
  - eapply wmono_trans; [exact WM1| exact WM2].
  - exact MI2.
  - exact ST3.
  - match goal with K : rw_cells _ m2 (bv_unsigned spe + -32) _ |- _ => exact K end.
  - clear HP. unfold seek_c2_cells.
    split_goal_at 12%nat.
    + join_groups [1; 2; 1; 1; 7]%nat.
    + join_groups [1; 1; 1; 1; 2; 4; 1; 1; 1; 1; 1; 1; 4]%nat.
Qed.
