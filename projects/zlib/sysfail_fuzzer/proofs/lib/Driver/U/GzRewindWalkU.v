(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS GzSeekM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_iface GzHandleSU.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SysCellsP.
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
Local Ltac bf K := first [br_f K; try clear K | idtac].
Local Ltac bt K := first [br_t K; try clear K | idtac].
Local Ltac brc :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let H := fresh "C" in
      first [assert (H : c = true) by (vm_compute; reflexivity) | assert (H : c = false) by (vm_compute; reflexivity)];
      rewrite H; cbv iota; clear H
  end.

Local Ltac br_eq_f K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K;
      [ exfalso; unfold bv_eqb in K; rewrite ?unsigned_lit_wrap in K; apply Z.eqb_eq in K; lia | clear K ]
  end.

 
Local Ltac br_ne_t K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K;
      [ clear K
      | exfalso; apply negb_false_iff in K; unfold bv_eqb in K; rewrite ?unsigned_lit_wrap in K; apply Z.eqb_eq in K; lia ]
  end.

 
Local Ltac brtac := Z.div_mod_to_equations; lia.
 
Local Ltac and7 p L7 :=
  try (rewrite (Z.mod_small p 18446744073709551616) by lia); try (rewrite (unsigned_lit p) by lia); try rewrite L7.
 
Local Ltac trap_nt := brc.


 
 
 
 
Lemma sys_lseek_fail_any_e : forall s e e2 fd off wh e' s',
  SysState.sys_lseek s e fd off wh = (-1, e', s') -> SysState.sys_lseek s e2 fd off wh = (-1, e', s').
Proof.
  intros s e e2 fd off wh e' s'. unfold SysState.sys_lseek.
  destruct (SysState.tick s SysState.K_LSEEK) as [en s1]. cbv zeta.
  destruct (SysState.desc_of s1 fd) as [dd|]; [|tauto].
  repeat match goal with
         | |- context [if ?c then _ else _] => destruct c eqn:?
         | |- context [match ?x with Some _ => _ | None => _ end] => destruct x eqn:?
         end;
  intros H; first [exact H | injection H as H1 H2 H3;
                   match goal with Hn : (_ <? 0) = false |- _ => apply Z.ltb_ge in Hn end; lia].
Qed.

 
Lemma lseek_fail_call : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (s : SysState.sysS) (e e' : Z) (s' : SysState.sysS) (fd off lo : Z),
  tramp_sys_lseek_stmt psegsUS AddrUS.d_fabsent AddrUS.f_tramp_sys_lseek ->
  sys_cells psegsUS AddrUS.d_fabsent m s -> rw_cells psegsUS m (errno_addr tp) [C4 (Z_to_bv 64 e)] ->
  stk psegsUS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - LSEEK_DEPTH ->
  a0 = Z_to_bv 64 fd -> -2^31 <= fd < 2^31 -> a1 = Z_to_bv 64 off -> -2^63 <= off < 2^63 -> a2 = Z_to_bv 64 0 ->
  mem_inv psegsUS m ->
  errno_addr tp + 4 <= bv_unsigned sp - LSEEK_DEPTH \/ bv_unsigned sp <= errno_addr tp ->
  SYS_END AddrUS.d_fabsent <= bv_unsigned sp - LSEEK_DEPTH \/ bv_unsigned sp <= PLAN_TAB AddrUS.d_fabsent ->
  SYS_END AddrUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrUS.d_fabsent ->
  164 <= bv_unsigned tp ->
  SysState.sys_lseek s e fd off SysState.SEEK_SET = (-1, e', s') ->
  evt psegsUS (tramp_sys_lseek_post psegsUS AddrUS.d_fabsent ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m (-1) e' s')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrUS.f_tramp_sys_lseek) fc None m (seg_rom psegsUS)).
Proof.
  intros until lo. intros LS SC ERR ST LO E0 FD E1 OFF E2 MI SP1 SP2 SP3 TP HL.
  pose proof (LS ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s
                (Z_to_bv 64 e) fd off 0 lo SC ERR ST LO E0 FD E1 OFF E2 ltac:(lia) MI SP1 SP2 SP3 TP) as H.
  rewrite (sys_lseek_fail_any_e s e (bv_unsigned (Z_to_bv 64 e)) fd off SysState.SEEK_SET e' s' HL) in H.
  exact H.
Qed.



Lemma rewind_lsfail_machine : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (s : SysState.sysS) (e e' : Z) (s' : SysState.sysS) (lo : Z)
    (P : machine_state -> Prop),
  tramp_sys_lseek_stmt psegsUS AddrUS.d_fabsent AddrUS.f_tramp_sys_lseek ->
  bv_unsigned a0 = p -> 0 < p -> gz_mode g = GZ_READ -> gz_rd g = true -> gz_err g = 0 \/ gz_err g = -5 ->
  -2^31 <= gz_fd g < 2^31 -> -2^63 <= gz_start g < 2^63 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  stk psegsUS m lo (bv_unsigned sp) -> 0 <= lo -> lo + 32 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 ->
  bv_unsigned sp mod 16 = 0 ->
  p + 248 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= p ->
  sys_cells psegsUS AddrUS.d_fabsent m s -> rw_cells psegsUS m (errno_addr tp) [C4 (Z_to_bv 64 e)] -> mem_inv psegsUS m ->
  errno_addr tp + 4 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= errno_addr tp ->
  SYS_END AddrUS.d_fabsent <= bv_unsigned sp - 32 \/ bv_unsigned sp <= PLAN_TAB AddrUS.d_fabsent ->
  SYS_END AddrUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrUS.d_fabsent ->
  164 <= bv_unsigned tp ->
  SysState.sys_lseek s e (gz_fd g) (gz_start g) SysState.SEEK_SET = (-1, e', s') ->
  (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
     munch [(bv_unsigned sp - 32, bv_unsigned sp); (PLAN_TAB AddrUS.d_fabsent, SYS_END AddrUS.d_fabsent);
            (errno_addr tp, errno_addr tp + 4)] m m' ->
     wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (bv_unsigned sp) ->
     sys_cells psegsUS AddrUS.d_fabsent m' s' -> rw_cells psegsUS m' (errno_addr tp) [C4 (Z_to_bv 64 e')] ->
     P (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (-1)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3' t4' t5' t6') F (ret_pc ra) fc None m' (seg_rom psegsUS))) ->
  GzHandleSU.gz_ptrU p ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 AddrUS.f_gzrewind) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros LS Ha0 Hp Hmode Hrd Herr Hfd Hst Hc L1 L2 L3 L4 ST LO0 LOSP SPHI SP16 PSP SC ERR MI SE1 SE2 SE3 TP HL HP HAL.
  destruct HAL as [_ HA].
  assert (Ha0' : a0 = Z_to_bv 64 p) by (rewrite <- Ha0; symmetry; apply Z_to_bv_bv_unsigned).
  assert (PR : 0 <= p < 2^64).
  { pose proof (bv_unsigned_in_range 64 a0) as Hx. unfold bv_modulus in Hx. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Hx. lia. }
  assert (L7 : Z.land p 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; exact HA).
  unfold gz_cells, c4, c8, pick in Hc. rewrite Hmode, Hrd in Hc. unfold GZ_READ in Hc. subst a0.
   
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MUf.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp); (PLAN_TAB AddrUS.d_fabsent, SYS_END AddrUS.d_fabsent);
                          (errno_addr tp, errno_addr tp + 4)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
   
  zstep. carve_frame 16%nat ST. zstep. zstep.
   
  zstep. zstep. zstep. bf B0.
  zstep. and7 p L7. zstep. trap_nt.
   
  zstep. zstep. zstep. zstep. brc.
  zstep. rewrite (sx32_small (gz_err g)) by lia.
   
  Local Ltac rw_head :=
    zstep; rewrite (sx32_small (gz_fd _)) by lia;
    zstep; zstep; zstep; zstep.
   
  Local Ltac rw_call LS SC MUf ERR ST MI SE1 SE2 SE3 TP HL FR MU WM HP sp lo :=
    let USP := fresh "USP" in
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -16)) = bv_unsigned sp - 16) by (rewrite unsigned_lit by lia; lia);
    eapply evt_cut;
    [ eapply lseek_fail_call;
      [ exact LS
      | eapply sys_cells_magree; [apply (magree_of_munch _ _ _ _ MUf WM)
                                 | intros ?a ?Ha; cbn [outside]; split; [first [lia| fail 2 "T_magree"]| exact I]
                                 | exact SC]
      | exact ERR | rewrite USP; exact ST | unfold LSEEK_DEPTH; rewrite USP; first [lia| fail 1 "T_lo"]
      | reflexivity | first [lia| fail 1 "T_fd"] | reflexivity | first [lia| fail 1 "T_off"] | reflexivity | exact MI
      | unfold LSEEK_DEPTH; rewrite USP; first [lia| (match goal with |- ?G => idtac "T_sep1 GOAL:" G end; fail 1)]
      | unfold LSEEK_DEPTH; rewrite USP; first [lia| fail 1 "T_sep2"]
      | first [exact SE3| lia| fail 1 "T_sep3"] | exact TP | exact HL ]
    | cbv beta; intros ?ms2 (?t0' & ?t1' & ?t2' & ?a1' & ?a2' & ?a3' & ?a4' & ?a5' & ?a6' & ?a7' & ?t3' & ?t4' & ?t5' & ?t6'
                             & ?m2 & ?E2 & ?MU2 & ?WM2 & ?MI2 & ?ST2 & ?SC' & ?ERR2) ].
   
  Local Ltac rw_after HP :=
    match goal with
    | E2 : ?ms2 = MS _ _ _ _ _ _ _, MU2 : munch _ ?m1 ?m2, WM2 : wmono _ ?m1 ?m2, ST2 : stk _ ?m2 _ _,
      USP : bv_unsigned (Z_to_bv 64 (bv_unsigned ?sp + -16)) = _, FR : rw_cells _ ?m1 ?A ?cs |- _ =>
        subst ms2; rewrite USP in MU2, ST2; unfold LSEEK_DEPTH in MU2;
        let FR2 := fresh "FR2" in
        assert (FR2 : rw_cells psegsUS m2 A cs)
          by (eapply rw_cells_transport; [exact FR| exact MU2| exact WM2| cbn [disjoint_from]; simpl_sizes; lia]);
        clear FR;
        match goal with |- context [ret_pc (Z_to_bv 64 ?x)] =>
          replace (ret_pc (Z_to_bv 64 x)) with (Z_to_bv 64 x) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end;
        zstep; zstep; zstep; brc; zstep; zstep; zstep;
        release_frame FR2 ST2 (bv_unsigned sp);
        zstep; apply evt_done; apply HP
    end.
  destruct Herr as [E0|E5].
  - rewrite E0. zstep. brc. rw_head.
    rw_call LS SC MUf ERR ST MI SE1 SE2 SE3 TP HL FR MU WM HP sp lo.
    rw_after HP.
    + eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MU2]].
      unfold sub_fp. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & H3 & _).
      refine (conj _ (conj H2 (conj H3 I))). intro Hk. apply H1. clear - Hk. lia.
    + eapply wmono_trans; [exact WM| exact WM2].
    + exact MI2.
    + exact ST2.
    + exact SC'.
    + exact ERR2.
  - rewrite E5. zstep. brc. zstep. zstep. brc. rw_head.
    rw_call LS SC MUf ERR ST MI SE1 SE2 SE3 TP HL FR MU WM HP sp lo.
    rw_after HP.
    + eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MU2]].
      unfold sub_fp. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (H1 & H2 & H3 & _).
      refine (conj _ (conj H2 (conj H3 I))). intro Hk. apply H1. clear - Hk. lia.
    + eapply wmono_trans; [exact WM| exact WM2].
    + exact MI2.
    + exact ST2.
    + exact SC'.
    + exact ERR2.
Qed.

 
Lemma sys_lseek_ok_any_e : forall s e e2 fd off wh r e' s',
  SysState.sys_lseek s e fd off wh = (r, e', s') -> r <> -1 -> SysState.sys_lseek s e2 fd off wh = (r, e2, s') /\ e' = e.
Proof.
  intros s e e2 fd off wh r e' s'. unfold SysState.sys_lseek.
  destruct (SysState.tick s SysState.K_LSEEK) as [en s1]. cbv zeta.
  destruct (SysState.desc_of s1 fd) as [dd|]; [| intros H; injection H as <- _ _; tauto].
  repeat match goal with
         | |- context [if ?c then _ else _] => destruct c eqn:?
         | |- context [match ?x with Some _ => _ | None => _ end] => destruct x eqn:?
         end;
  intros H; injection H as H1 H2 H3; subst; intros HN; first [exfalso; apply HN; reflexivity | split; reflexivity].
Qed.

 
Lemma lseek_ok_call : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (s : SysState.sysS) (e r : Z) (s' : SysState.sysS) (fd off lo : Z),
  tramp_sys_lseek_stmt psegsUS AddrUS.d_fabsent AddrUS.f_tramp_sys_lseek ->
  sys_cells psegsUS AddrUS.d_fabsent m s -> rw_cells psegsUS m (errno_addr tp) [C4 (Z_to_bv 64 e)] ->
  stk psegsUS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - LSEEK_DEPTH ->
  a0 = Z_to_bv 64 fd -> -2^31 <= fd < 2^31 -> a1 = Z_to_bv 64 off -> -2^63 <= off < 2^63 -> a2 = Z_to_bv 64 0 ->
  mem_inv psegsUS m ->
  errno_addr tp + 4 <= bv_unsigned sp - LSEEK_DEPTH \/ bv_unsigned sp <= errno_addr tp ->
  SYS_END AddrUS.d_fabsent <= bv_unsigned sp - LSEEK_DEPTH \/ bv_unsigned sp <= PLAN_TAB AddrUS.d_fabsent ->
  SYS_END AddrUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrUS.d_fabsent ->
  164 <= bv_unsigned tp ->
  SysState.sys_lseek s e fd off SysState.SEEK_SET = (r, e, s') -> r <> -1 ->
  evt psegsUS (fun ms => exists e2, Z_to_bv 64 e2 = Z_to_bv 64 e /\
                 tramp_sys_lseek_post psegsUS AddrUS.d_fabsent ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m r e2 s' ms)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrUS.f_tramp_sys_lseek) fc None m (seg_rom psegsUS)).
Proof.
  intros until lo. intros LS SC ERR ST LO E0 FD E1 OFF E2 MI SP1 SP2 SP3 TP HL HR.
  pose proof (LS ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s
                (Z_to_bv 64 e) fd off 0 lo SC ERR ST LO E0 FD E1 OFF E2 ltac:(lia) MI SP1 SP2 SP3 TP) as H.
  destruct (sys_lseek_ok_any_e s e (bv_unsigned (Z_to_bv 64 e)) fd off SysState.SEEK_SET r e s' HL HR) as [HL2 _].
  rewrite HL2 in H. eapply evt_cut; [exact H|]. intros ms Hms.
  apply evt_done. exists (bv_unsigned (Z_to_bv 64 e)). split; [| exact Hms].
  rewrite (unsigned_lit_wrap e). apply Z_to_bv_mod64.
Qed.

 
Ltac split_cells H :=
  lazymatch type of H with
  | rw_cells ?segs ?m ?A (?c :: ?c2 :: ?cs) =>
      let K := fresh "K" in let R := fresh "R" in
      destruct (proj1 (rw_cells_app segs m A [c] (c2 :: cs)) H) as [K R]; clear H;
      cbn [cells_size csize Nat.add] in R;
      repeat match type of R with context [Z.of_nat ?n] =>
        let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v in R end;
      repeat match type of R with context [Z.add (Z.add ?B ?x) ?y] =>
        is_Zlit x; is_Zlit y; let v := eval vm_compute in (x + y)%Z in
        replace (Z.add (Z.add B x) y) with (Z.add B v) in R by lia end;
      split_cells R
  | _ => idtac
  end.

 
Ltac join_one :=
  lazymatch goal with
  | |- rw_cells ?segs ?m ?A ?cs =>
      first [ match goal with K : rw_cells segs m ?A' ?cs' |- _ =>
                unify cs cs'; apply (rwc_at segs m A' A cs); [lia| exact K] end
            | idtac "JOINFAIL" A cs; fail 1 ]
  end.
Ltac join_cells :=
  lazymatch goal with
  | |- rw_cells ?segs ?m ?A (?c :: ?c2 :: ?cs) =>
      apply (proj2 (rw_cells_app segs m A [c] (c2 :: cs))); split;
      [ join_one
      | cbn [cells_size csize Nat.add];
        repeat match goal with |- context [Z.of_nat ?n] =>
          let v := eval vm_compute in (Z.of_nat n) in change (Z.of_nat n) with v end;
        join_cells ]
  | |- rw_cells _ _ _ [_] => join_one
  end.

 
Definition RW_GROUPS : list nat := [1; 2; 1; 1; 7; 1; 1; 1; 1; 1; 1; 4; 1; 1; 1; 1; 1; 1; 4]%nat.
Ltac split_groups H ns0 :=
  let ns := eval cbv delta [RW_GROUPS] in ns0 in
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

 
Ltac join_groups ns0 :=
  let ns := eval cbv delta [RW_GROUPS] in ns0 in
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







Lemma rewind_ok_body : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (s : SysState.sysS) (e r : Z) (s' : SysState.sysS) (lo : Z)
    (P : machine_state -> Prop) (m1 : mem),
  tramp_sys_lseek_stmt psegsUS AddrUS.d_fabsent AddrUS.f_tramp_sys_lseek ->
  0 < p -> gz_mode g = GZ_READ -> gz_rd g = true ->
  -2^31 <= gz_fd g < 2^31 -> -2^63 <= gz_start g < 2^63 -> ma = 0 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  stk psegsUS m lo (bv_unsigned sp) -> 0 <= lo -> lo + 32 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 ->
  bv_unsigned sp mod 16 = 0 ->
  p + 248 <= bv_unsigned sp - 32 ->
  p + 248 <= PLAN_TAB AddrUS.d_fabsent \/ SYS_END AddrUS.d_fabsent <= p ->
  p + 248 <= errno_addr tp \/ errno_addr tp + 4 <= p ->
  sys_cells psegsUS AddrUS.d_fabsent m s -> rw_cells psegsUS m (errno_addr tp) [C4 (Z_to_bv 64 e)] -> mem_inv psegsUS m ->
  errno_addr tp + 4 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= errno_addr tp ->
  SYS_END AddrUS.d_fabsent <= bv_unsigned sp - 32 \/ bv_unsigned sp <= PLAN_TAB AddrUS.d_fabsent ->
  SYS_END AddrUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrUS.d_fabsent ->
  164 <= bv_unsigned tp ->
  SysState.sys_lseek s e (gz_fd g) (gz_start g) SysState.SEEK_SET = (r, e, s') -> r <> -1 -> 0 <= r < 2^63 ->
  (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem) (e2 : Z),
     munch [(bv_unsigned sp - 32, bv_unsigned sp); (PLAN_TAB AddrUS.d_fabsent, SYS_END AddrUS.d_fabsent);
            (errno_addr tp, errno_addr tp + 4); (p, p + 152); (p + 160, p + 176)] m m' ->
     wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (bv_unsigned sp) ->
     sys_cells psegsUS AddrUS.d_fabsent m' s' ->
     Z_to_bv 64 e2 = Z_to_bv 64 e -> rw_cells psegsUS m' (errno_addr tp) [C4 (Z_to_bv 64 e2)] ->
     rw_cells psegsUS m' p (gz_cells (gz_reset_m g) pa 0 ia oa (if gz_next_live g then oa + gz_next g else nx) st0 jk hw ef
                             rs fn (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)) no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3' t4' t5' t6') F (ret_pc ra) fc None m' (seg_rom psegsUS))) ->
  munch [(bv_unsigned sp - 16, bv_unsigned sp)] m m1 -> wmono psegsUS m m1 -> mem_inv psegsUS m1 ->
  stk psegsUS m1 lo (bv_unsigned sp - 16) -> rw_cells psegsUS m1 (bv_unsigned sp + -16) [C8 s0; C8 ra] ->
  evt psegsUS P (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -16)) gp tp t0 t1 t2 s0 s1 a0 a1 (Z_to_bv 64 p) a3 a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrUS.f_gzrewind + 64)) fc None m1 (seg_rom psegsUS)).
Proof.
  intros until m1. intros LS Hp Hmode Hrd Hfd Hst Hma Hc L1 L2 L3 L4 ST0 LO0 LOSP SPHI SP16 PSP PSY PER SC0 ERR0 MI0
    SE1 SE2 SE3 TP HL HR HRr HP MU0 WM0 MI ST FR.
  unfold gz_cells, c4, c8, pick in Hc. rewrite Hmode, Hrd, Hma in Hc. unfold GZ_READ in Hc.
   
  assert (Hc1 : rw_cells psegsUS m1 p _) by (eapply rw_cells_transport; [exact Hc| exact MU0| exact WM0|
                cbn [disjoint_from]; simpl_sizes; rewrite ?L1, ?L2, ?L3, ?L4; cbn; lia]).
  assert (ERR : rw_cells psegsUS m1 (errno_addr tp) [C4 (Z_to_bv 64 e)])
    by (eapply rw_cells_transport; [exact ERR0| exact MU0| exact WM0| cbn [disjoint_from]; simpl_sizes; lia]).
  assert (SC : sys_cells psegsUS AddrUS.d_fabsent m1 s)
    by (eapply sys_cells_magree; [apply (magree_of_munch _ _ _ _ MU0 WM0)| intros ?a ?Ha; cbn [outside]; split; [lia| exact I]
                                 | exact SC0]).
  clear Hc ERR0 SC0 MI0 ST0. rename Hc1 into Hc.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m1) as MUf.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp); (PLAN_TAB AddrUS.d_fabsent, SYS_END AddrUS.d_fabsent);
                          (errno_addr tp, errno_addr tp + 4)] m1) as MU.
  pose proof (wmono_refl psegsUS m1) as WM.
   
  zstep. rewrite (sx32_small (gz_fd g)) by lia.
  zstep. zstep. zstep. zstep.
   
  assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -16)) = bv_unsigned sp - 16) by (rewrite unsigned_lit by lia; lia).
  eapply evt_cut.
  { eapply lseek_ok_call;
      [ exact LS
      | eapply sys_cells_magree; [apply (magree_of_munch _ _ _ _ MUf WM)| intros ?a ?Ha; cbn [outside]; split; [lia| exact I]
                                 | exact SC]
      | exact ERR | rewrite USP; exact ST | unfold LSEEK_DEPTH; rewrite USP; lia
      | reflexivity | lia | reflexivity | lia | reflexivity | exact MI
      | unfold LSEEK_DEPTH; rewrite USP; lia | unfold LSEEK_DEPTH; rewrite USP; lia
      | first [exact SE3| lia] | exact TP | exact HL | exact HR ]. }
  cbv beta. intros ms2 (e2 & He2 & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6'
                        & m2 & E2 & MU2 & WM2 & MI2 & ST2 & SC' & ERR2).
  subst ms2. rewrite USP in MU2, ST2. unfold LSEEK_DEPTH in MU2.
  assert (FR2 : rw_cells psegsUS m2 (bv_unsigned sp + -16) [C8 s0; C8 ra]).
  { eapply rw_cells_transport; [exact FR| exact MU2| exact WM2|]. cbn [disjoint_from]. simpl_sizes. lia. }
  clear FR.
  assert (Hc2 : rw_cells psegsUS m2 p _) by (eapply rw_cells_transport; [exact Hc| exact MU2| exact WM2|
                cbn [disjoint_from]; simpl_sizes; rewrite ?L1, ?L2, ?L3, ?L4; cbn; lia]).
  clear Hc.
   
  assert (MUc : munch [(bv_unsigned sp - 32, bv_unsigned sp); (PLAN_TAB AddrUS.d_fabsent, SYS_END AddrUS.d_fabsent);
                       (errno_addr tp, errno_addr tp + 4); (p, p + 152); (p + 160, p + 176)] m m2).
  { eapply munch_trans; [eapply munch_weaken; [| exact MU0] |].
    - unfold sub_fp. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (H1 & _).
      refine (conj _ I). intro Hk. apply H1. clear - Hk. lia.
    - eapply munch_trans; [eapply munch_weaken; [| exact MU]| eapply munch_weaken; [| exact MU2]];
        unfold sub_fp; intros x Hx; cbn [outside] in Hx |- *; destruct Hx as (H1 & H2 & H3 & H4 & H5 & _).
      + exact (conj H1 (conj H2 (conj H3 I))).
      + refine (conj _ (conj H2 (conj H3 I))). intro Hk. apply H1. clear - Hk. lia. }
  assert (WMc : wmono psegsUS m m2) by (eapply wmono_trans; [exact WM0| eapply wmono_trans; [exact WM| exact WM2]]).
  clear MU MUf MU2 WM WM2 MU0 WM0.
   
  pose proof (munch_refl [(p, p + 152); (p + 160, p + 176)] m2) as MUh.
  pose proof (wmono_refl psegsUS m2) as WMh.
  match goal with |- context [ret_pc (Z_to_bv 64 ?x)] =>
    replace (ret_pc (Z_to_bv 64 x)) with (Z_to_bv 64 x) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
  zstep. zstep. zstep. br_eq_f B5.
   
  split_groups Hc2 RW_GROUPS.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. brc.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. brc.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  release_frame FR2 ST2 (bv_unsigned sp).
  zstep. apply evt_done. eapply HP.
  - exact MUc.
  - exact WMc.
  - exact MI2.
  - exact ST2.
  - eapply sys_cells_magree; [apply (magree_of_munch _ _ _ _ MUh WMh)
                             | intros ?a ?Ha; cbn [outside]; split; [lia| split; [lia| exact I]]
                             | exact SC'].
  - exact He2.
  - exact ERR2.
  - rewrite gz_reset_m_eq, Hmode, Z.eqb_refl. unfold gz_cells, c4, c8, pick, gz_next_live, gz_rd, gz_has_def.
    unfold gz_next_live, gz_rd, gz_has_def in *.
    cbn [gz_set_avail_in gz_set_err gz_set_msg gz_set_pos gz_set_skip gz_set_again gz_set_junk gz_set_how gz_set_eof
         gz_set_past gz_set_have gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_junk gz_how gz_again
         gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in gz_avail_out
         gz_next_in gz_next_out gz_strm gz_msg gz_in gz_out gz_self gz_path gz_path_blk].
    rewrite ?Hmode, ?Z.eqb_refl. rewrite ?Hmode, ?Z.eqb_refl in *. cbn [Z.ltb Z.eqb Z.compare Pos.compare negb].
    split_goal_at 12%nat.
    + join_groups [1; 2; 1; 1; 7]%nat.
    + split_goal_at 10%nat.
      * join_groups [1; 1; 1; 1; 1; 1; 4]%nat.
      * join_groups [1; 1; 1; 1; 1; 1; 4]%nat.
Qed.



Lemma rewind_ok_nomsg_machine : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (s : SysState.sysS) (e r : Z) (s' : SysState.sysS) (lo : Z)
    (P : machine_state -> Prop),
  tramp_sys_lseek_stmt psegsUS AddrUS.d_fabsent AddrUS.f_tramp_sys_lseek ->
  a0 = Z_to_bv 64 p -> 0 < p -> gz_mode g = GZ_READ -> gz_rd g = true -> gz_err g = 0 \/ gz_err g = -5 ->
  -2^31 <= gz_fd g < 2^31 -> -2^63 <= gz_start g < 2^63 -> ma = 0 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  stk psegsUS m lo (bv_unsigned sp) -> 0 <= lo -> lo + 32 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 ->
  bv_unsigned sp mod 16 = 0 ->
  p + 248 <= bv_unsigned sp - 32 ->
  p + 248 <= PLAN_TAB AddrUS.d_fabsent \/ SYS_END AddrUS.d_fabsent <= p ->
  p + 248 <= errno_addr tp \/ errno_addr tp + 4 <= p ->
  sys_cells psegsUS AddrUS.d_fabsent m s -> rw_cells psegsUS m (errno_addr tp) [C4 (Z_to_bv 64 e)] -> mem_inv psegsUS m ->
  errno_addr tp + 4 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= errno_addr tp ->
  SYS_END AddrUS.d_fabsent <= bv_unsigned sp - 32 \/ bv_unsigned sp <= PLAN_TAB AddrUS.d_fabsent ->
  SYS_END AddrUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrUS.d_fabsent ->
  164 <= bv_unsigned tp ->
  SysState.sys_lseek s e (gz_fd g) (gz_start g) SysState.SEEK_SET = (r, e, s') -> r <> -1 -> 0 <= r < 2^63 ->
  (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem) (e2 : Z),
     munch [(bv_unsigned sp - 32, bv_unsigned sp); (PLAN_TAB AddrUS.d_fabsent, SYS_END AddrUS.d_fabsent);
            (errno_addr tp, errno_addr tp + 4); (p, p + 152); (p + 160, p + 176)] m m' ->
     wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (bv_unsigned sp) ->
     sys_cells psegsUS AddrUS.d_fabsent m' s' ->
     Z_to_bv 64 e2 = Z_to_bv 64 e -> rw_cells psegsUS m' (errno_addr tp) [C4 (Z_to_bv 64 e2)] ->
     rw_cells psegsUS m' p (gz_cells (gz_reset_m g) pa 0 ia oa (if gz_next_live g then oa + gz_next g else nx) st0 jk hw ef
                             rs fn (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)) no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3' t4' t5' t6') F (ret_pc ra) fc None m' (seg_rom psegsUS))) ->
  GzHandleSU.gz_ptrU p ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 AddrUS.f_gzrewind) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros LS Ha0 Hp Hmode Hrd Herr Hfd Hst Hma Hc L1 L2 L3 L4 ST LO0 LOSP SPHI SP16 PSP PSY PER SC ERR MI
    SE1 SE2 SE3 TP HL HR HRr HP HAL.
  destruct HAL as [_ HA].
  assert (L7 : Z.land p 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; exact HA).
   
  pose proof (conj Hc (conj ERR (conj SC (conj MI ST)))) as KEEP.
  unfold gz_cells, c4, c8, pick in Hc. rewrite Hmode, Hrd, Hma in Hc. unfold GZ_READ in Hc. subst a0.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)] m) as MU0.
  pose proof (wmono_refl psegsUS m) as WM0.
  destruct Herr as [E|E]; rewrite E in Hc.
  - zstep. carve_frame 16%nat ST. zstep. zstep.
    zstep. zstep. zstep. bf B0. zstep. and7 p L7. zstep. trap_nt.
    zstep. zstep. zstep. zstep. brc. zstep. zstep. brc.
    clear Hc. destruct KEEP as (Hc0 & ERR0 & SC0 & MI0 & ST0).
    eapply rewind_ok_body;
      [ exact LS | exact Hp | exact Hmode | exact Hrd | exact Hfd | exact Hst | exact Hma | exact Hc0
      | exact L1 | exact L2 | exact L3 | exact L4 | exact ST0 | exact LO0 | exact LOSP | exact SPHI | exact SP16
      | exact PSP | exact PSY | exact PER | exact SC0 | exact ERR0 | exact MI0 | exact SE1 | exact SE2 | exact SE3
      | exact TP | exact HL | exact HR | exact HRr | exact HP | exact MU0 | exact WM0 | exact MI | exact ST | exact FR ].
  - zstep. carve_frame 16%nat ST. zstep. zstep.
    zstep. zstep. zstep. bf B0. zstep. and7 p L7. zstep. trap_nt.
    zstep. zstep. zstep. zstep. brc. zstep. zstep. brc. zstep. zstep. brc.
    clear Hc. destruct KEEP as (Hc0 & ERR0 & SC0 & MI0 & ST0).
    eapply rewind_ok_body;
      [ exact LS | exact Hp | exact Hmode | exact Hrd | exact Hfd | exact Hst | exact Hma | exact Hc0
      | exact L1 | exact L2 | exact L3 | exact L4 | exact ST0 | exact LO0 | exact LOSP | exact SPHI | exact SP16
      | exact PSP | exact PSY | exact PER | exact SC0 | exact ERR0 | exact MI0 | exact SE1 | exact SE2 | exact SE3
      | exact TP | exact HL | exact HR | exact HRr | exact HP | exact MU0 | exact WM0 | exact MI | exact ST | exact FR ].
Qed.

 
Definition gz_s1 (g : gzst) : gzst :=
  gz_set_skip 0 (gz_set_again 0 (gz_set_junk (-1) (gz_set_how LOOK (gz_set_eof 0 (gz_set_past 0 (gz_set_have 0 g)))))).

 
Definition s1_cells (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) : list cell :=
  [C4 (Z_to_bv 64 0); CB 4 pad1; C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 (gz_pos g));
   C4 (Z_to_bv 64 (gz_mode g)); C4 (Z_to_bv 64 (gz_fd g)); C8 (Z_to_bv 64 pa); C4 (Z_to_bv 64 (gz_size g));
   C4 (Z_to_bv 64 (gz_want g)); C8 (Z_to_bv 64 ia); C8 (Z_to_bv 64 oa); C4 (Z_to_bv 64 (gz_direct g));
   C4 (Z_to_bv 64 (-1)); C4 (Z_to_bv 64 LOOK); C4 (Z_to_bv 64 0);
   C8 (Z_to_bv 64 (gz_start g)); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
   C4 (Z_to_bv 64 (gz_level g)); C4 (Z_to_bv 64 (gz_strategy g)); C4 (Z_to_bv 64 rs); C4 (Z_to_bv 64 fn);
   C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 (gz_err g)); CB 4 pad2; C8 (Z_to_bv 64 ma);
   C8 (Z_to_bv 64 (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g))); C4 (Z_to_bv 64 (gz_avail_in g));
   CB 12 zr1; C8 (Z_to_bv 64 (if gz_has_def g then gz_ptr_val oa (gz_next_out g) else no));
   C4 (Z_to_bv 64 (if gz_has_def g then gz_avail_out g else ao)); CB 76 zr2].


 
Lemma rewind_msg_to_free : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (s : SysState.sysS) (e r : Z) (s' : SysState.sysS) (lo : Z)
    (P : machine_state -> Prop) (m1 : mem),
  tramp_sys_lseek_stmt psegsUS AddrUS.d_fabsent AddrUS.f_tramp_sys_lseek ->
  0 < p -> gz_mode g = GZ_READ -> gz_rd g = true -> gz_err g = 0 \/ gz_err g = -5 ->
  -2^31 <= gz_fd g < 2^31 -> -2^63 <= gz_start g < 2^63 -> 0 < ma < 2^64 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  stk psegsUS m lo (bv_unsigned sp) -> 0 <= lo -> lo + 32 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 ->
  bv_unsigned sp mod 16 = 0 ->
  p + 248 <= bv_unsigned sp - 32 ->
  p + 248 <= PLAN_TAB AddrUS.d_fabsent \/ SYS_END AddrUS.d_fabsent <= p ->
  p + 248 <= errno_addr tp \/ errno_addr tp + 4 <= p ->
  sys_cells psegsUS AddrUS.d_fabsent m s -> rw_cells psegsUS m (errno_addr tp) [C4 (Z_to_bv 64 e)] -> mem_inv psegsUS m ->
  errno_addr tp + 4 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= errno_addr tp ->
  SYS_END AddrUS.d_fabsent <= bv_unsigned sp - 32 \/ bv_unsigned sp <= PLAN_TAB AddrUS.d_fabsent ->
  SYS_END AddrUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrUS.d_fabsent ->
  164 <= bv_unsigned tp ->
  SysState.sys_lseek s e (gz_fd g) (gz_start g) SysState.SEEK_SET = (r, e, s') -> r <> -1 -> 0 <= r < 2^63 ->
  (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m2 : mem) (e2 : Z),
     munch [(bv_unsigned sp - 32, bv_unsigned sp); (PLAN_TAB AddrUS.d_fabsent, SYS_END AddrUS.d_fabsent);
            (errno_addr tp, errno_addr tp + 4); (p, p + 152); (p + 160, p + 176)] m m2 ->
     wmono psegsUS m m2 -> mem_inv psegsUS m2 -> stk psegsUS m2 lo (bv_unsigned sp - 16) ->
     rw_cells psegsUS m2 (bv_unsigned sp + -16) [C8 s0; C8 ra] ->
     sys_cells psegsUS AddrUS.d_fabsent m2 s' ->
     Z_to_bv 64 e2 = Z_to_bv 64 e -> rw_cells psegsUS m2 (errno_addr tp) [C4 (Z_to_bv 64 e2)] ->
     rw_cells psegsUS m2 p (s1_cells g pa ma ia oa (if gz_next_live g then oa + gz_next g else nx) st0 jk hw ef
                             rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzrewind + 204)) (Z_to_bv 64 (bv_unsigned sp + -16)) gp tp t0' t1' t2'
                (Z_to_bv 64 p) s1 (Z_to_bv 64 ma) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3' t4' t5' t6') F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RFREE_SYM) fc None m2 (seg_rom psegsUS))) ->
  munch [(bv_unsigned sp - 16, bv_unsigned sp)] m m1 -> wmono psegsUS m m1 -> mem_inv psegsUS m1 ->
  stk psegsUS m1 lo (bv_unsigned sp - 16) -> rw_cells psegsUS m1 (bv_unsigned sp + -16) [C8 s0; C8 ra] ->
  evt psegsUS P (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -16)) gp tp t0 t1 t2 s0 s1 a0 a1 (Z_to_bv 64 p) a3 a4 a5 a6 a7
                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrUS.f_gzrewind + 64)) fc None m1 (seg_rom psegsUS)).
Proof.
  intros until m1. intros LS Hp Hmode Hrd Herr Hfd Hst Hma Hc L1 L2 L3 L4 ST0 LO0 LOSP SPHI SP16 PSP PSY PER SC0 ERR0 MI0
    SE1 SE2 SE3 TP HL HR HRr HP MU0 WM0 MI ST FR.
  unfold gz_cells, c4, c8, pick in Hc. rewrite Hmode, Hrd in Hc. unfold GZ_READ in Hc.
   
  assert (Hc1 : rw_cells psegsUS m1 p _) by (eapply rw_cells_transport; [exact Hc| exact MU0| exact WM0|
                cbn [disjoint_from]; simpl_sizes; rewrite ?L1, ?L2, ?L3, ?L4; cbn; lia]).
  assert (ERR : rw_cells psegsUS m1 (errno_addr tp) [C4 (Z_to_bv 64 e)])
    by (eapply rw_cells_transport; [exact ERR0| exact MU0| exact WM0| cbn [disjoint_from]; simpl_sizes; lia]).
  assert (SC : sys_cells psegsUS AddrUS.d_fabsent m1 s)
    by (eapply sys_cells_magree; [apply (magree_of_munch _ _ _ _ MU0 WM0)| intros ?a ?Ha; cbn [outside]; split; [lia| exact I]
                                 | exact SC0]).
  clear Hc ERR0 SC0 MI0 ST0. rename Hc1 into Hc.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m1) as MUf.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp); (PLAN_TAB AddrUS.d_fabsent, SYS_END AddrUS.d_fabsent);
                          (errno_addr tp, errno_addr tp + 4)] m1) as MU.
  pose proof (wmono_refl psegsUS m1) as WM.
   
  zstep. rewrite (sx32_small (gz_fd g)) by lia.
  zstep. zstep. zstep. zstep.
  assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -16)) = bv_unsigned sp - 16) by (rewrite unsigned_lit by lia; lia).
  eapply evt_cut.
  { eapply lseek_ok_call;
      [ exact LS
      | eapply sys_cells_magree; [apply (magree_of_munch _ _ _ _ MUf WM)| intros ?a ?Ha; cbn [outside]; split; [lia| exact I]
                                 | exact SC]
      | exact ERR | rewrite USP; exact ST | unfold LSEEK_DEPTH; rewrite USP; lia
      | reflexivity | lia | reflexivity | lia | reflexivity | exact MI
      | unfold LSEEK_DEPTH; rewrite USP; lia | unfold LSEEK_DEPTH; rewrite USP; lia
      | first [exact SE3| lia] | exact TP | exact HL | exact HR ]. }
  cbv beta. intros ms2 (e2 & He2 & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6'
                        & m2 & E2 & MU2 & WM2 & MI2 & ST2 & SC' & ERR2).
  subst ms2. rewrite USP in MU2, ST2. unfold LSEEK_DEPTH in MU2.
  assert (FR2 : rw_cells psegsUS m2 (bv_unsigned sp + -16) [C8 s0; C8 ra]).
  { eapply rw_cells_transport; [exact FR| exact MU2| exact WM2|]. cbn [disjoint_from]. simpl_sizes. lia. }
  clear FR.
  assert (Hc2 : rw_cells psegsUS m2 p _) by (eapply rw_cells_transport; [exact Hc| exact MU2| exact WM2|
                cbn [disjoint_from]; simpl_sizes; rewrite ?L1, ?L2, ?L3, ?L4; cbn; lia]).
  clear Hc.
  assert (MUc : munch [(bv_unsigned sp - 32, bv_unsigned sp); (PLAN_TAB AddrUS.d_fabsent, SYS_END AddrUS.d_fabsent);
                       (errno_addr tp, errno_addr tp + 4); (p, p + 152); (p + 160, p + 176)] m m2).
  { eapply munch_trans; [eapply munch_weaken; [| exact MU0] |].
    - unfold sub_fp. intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (H1 & _).
      refine (conj _ I). intro Hk. apply H1. clear - Hk. lia.
    - eapply munch_trans; [eapply munch_weaken; [| exact MU]| eapply munch_weaken; [| exact MU2]];
        unfold sub_fp; intros x Hx; cbn [outside] in Hx |- *; destruct Hx as (H1 & H2 & H3 & H4 & H5 & _).
      + exact (conj H1 (conj H2 (conj H3 I))).
      + refine (conj _ (conj H2 (conj H3 I))). intro Hk. apply H1. clear - Hk. lia. }
  assert (WMc : wmono psegsUS m m2) by (eapply wmono_trans; [exact WM0| eapply wmono_trans; [exact WM| exact WM2]]).
  clear MU MUf MU2 WM WM2 MU0 WM0.
  pose proof (munch_refl [(p, p + 152); (p + 160, p + 176)] m2) as MUh.
  pose proof (wmono_refl psegsUS m2) as WMh.
  match goal with |- context [ret_pc (Z_to_bv 64 ?x)] =>
    replace (ret_pc (Z_to_bv 64 x)) with (Z_to_bv 64 x) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
  zstep. zstep. zstep. br_eq_f B5.
  split_groups Hc2 RW_GROUPS.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. brc.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. br_eq_f B6.
   
  zstep. rewrite (sx32_small (gz_err g)) by (destruct Herr as [E|E]; rewrite E; lia).
  zstep. zstep. br_eq_f B7.
  zstep.
  apply evt_done. eapply HP.
  - exact MUc.
  - exact WMc.
  - exact MI2.
  - exact ST2.
  - exact FR2.
  - eapply sys_cells_magree; [apply (magree_of_munch _ _ _ _ MUh WMh)
                             | intros ?a ?Ha; cbn [outside]; split; [lia| split; [lia| exact I]]
                             | exact SC'].
  - exact He2.
  - exact ERR2.
  - unfold s1_cells. rewrite Hmode.
    split_goal_at 12%nat.
    + join_groups [1; 2; 1; 1; 7]%nat.
    + split_goal_at 10%nat.
      * join_groups [1; 1; 1; 1; 1; 1; 4]%nat.
      * join_groups [1; 1; 1; 1; 1; 1; 4]%nat.
Qed.



Lemma rewind_msg_from_free : forall (sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (ra0 s00 : word) (lo : Z) (P : machine_state -> Prop),
  0 < p -> p + 248 <= bv_unsigned sp - 32 -> gz_mode g = GZ_READ -> gz_rd g = true ->
  rw_cells psegsUS m p (s1_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  stk psegsUS m lo (bv_unsigned sp - 16) -> rw_cells psegsUS m (bv_unsigned sp + -16) [C8 s00; C8 ra0] ->
  0 <= lo -> lo + 32 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 -> bv_unsigned sp mod 16 = 0 -> mem_inv psegsUS m ->
  (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
     munch [(p, p + 152); (p + 160, p + 176)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (bv_unsigned sp) ->
     rw_cells psegsUS m' p (gz_cells (gz_reset_m g) pa 0 ia oa nx st0 jk hw ef rs fn
                             (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g)) no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR ra0 sp gp tp t0' t1' t2' s00 s1 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3' t4' t5' t6') F (ret_pc ra0) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzrewind + 204)) (Z_to_bv 64 (bv_unsigned sp + -16)) gp tp t0 t1 t2
                        (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrUS.f_gzrewind + 204)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hp PSP Hmode Hrd Hc L1 L2 L3 L4 ST FR LO0 LOSP SPHI SP16 MI HP.
  assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -16)) = bv_unsigned sp - 16) by (rewrite unsigned_lit by lia; lia).
  unfold s1_cells in Hc. rewrite Hmode in Hc.
  pose proof (munch_refl [(p, p + 152); (p + 160, p + 176)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  split_groups Hc RW_GROUPS.
   
  zstep. zstep. zstep. zstep. zstep. zstep.
   
  zstep. zstep. zstep.
  release_frame FR ST (bv_unsigned sp).
  zstep. apply evt_done. eapply HP.
  - exact MU.
  - exact WM.
  - exact MI.
  - exact ST.
  - rewrite gz_reset_m_eq, Hmode, Z.eqb_refl. unfold gz_cells, c4, c8, pick, gz_next_live, gz_rd, gz_has_def.
    unfold gz_next_live, gz_rd, gz_has_def in *.
    cbn [gz_set_avail_in gz_set_err gz_set_msg gz_set_pos gz_set_skip gz_set_again gz_set_junk gz_set_how gz_set_eof
         gz_set_past gz_set_have gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_junk gz_how gz_again
         gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in gz_avail_out
         gz_next_in gz_next_out gz_strm gz_msg gz_in gz_out gz_self gz_path gz_path_blk].
    rewrite ?Hmode, ?Z.eqb_refl. rewrite ?Hmode, ?Z.eqb_refl in *. cbn [Z.ltb Z.eqb Z.compare Pos.compare negb andb].
    split_goal_at 12%nat.
    + join_groups [1; 2; 1; 1; 7]%nat.
    + split_goal_at 10%nat.
      * join_groups [1; 1; 1; 1; 1; 1; 4]%nat.
      * join_groups [1; 1; 1; 1; 1; 1; 4]%nat.
Qed.



Lemma rewind_msg_entry_to_free : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (s : SysState.sysS) (e r : Z) (s' : SysState.sysS) (lo : Z)
    (P : machine_state -> Prop),
  tramp_sys_lseek_stmt psegsUS AddrUS.d_fabsent AddrUS.f_tramp_sys_lseek ->
  a0 = Z_to_bv 64 p -> 0 < p -> gz_mode g = GZ_READ -> gz_rd g = true -> gz_err g = 0 \/ gz_err g = -5 ->
  -2^31 <= gz_fd g < 2^31 -> -2^63 <= gz_start g < 2^63 -> 0 < ma < 2^64 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  stk psegsUS m lo (bv_unsigned sp) -> 0 <= lo -> lo + 32 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 ->
  bv_unsigned sp mod 16 = 0 ->
  p + 248 <= bv_unsigned sp - 32 ->
  p + 248 <= PLAN_TAB AddrUS.d_fabsent \/ SYS_END AddrUS.d_fabsent <= p ->
  p + 248 <= errno_addr tp \/ errno_addr tp + 4 <= p ->
  sys_cells psegsUS AddrUS.d_fabsent m s -> rw_cells psegsUS m (errno_addr tp) [C4 (Z_to_bv 64 e)] -> mem_inv psegsUS m ->
  errno_addr tp + 4 <= bv_unsigned sp - 32 \/ bv_unsigned sp <= errno_addr tp ->
  SYS_END AddrUS.d_fabsent <= bv_unsigned sp - 32 \/ bv_unsigned sp <= PLAN_TAB AddrUS.d_fabsent ->
  SYS_END AddrUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrUS.d_fabsent ->
  164 <= bv_unsigned tp ->
  SysState.sys_lseek s e (gz_fd g) (gz_start g) SysState.SEEK_SET = (r, e, s') -> r <> -1 -> 0 <= r < 2^63 ->
  (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m2 : mem) (e2 : Z),
     munch [(bv_unsigned sp - 32, bv_unsigned sp); (PLAN_TAB AddrUS.d_fabsent, SYS_END AddrUS.d_fabsent);
            (errno_addr tp, errno_addr tp + 4); (p, p + 152); (p + 160, p + 176)] m m2 ->
     wmono psegsUS m m2 -> mem_inv psegsUS m2 -> stk psegsUS m2 lo (bv_unsigned sp - 16) ->
     rw_cells psegsUS m2 (bv_unsigned sp + -16) [C8 s0; C8 ra] ->
     sys_cells psegsUS AddrUS.d_fabsent m2 s' ->
     Z_to_bv 64 e2 = Z_to_bv 64 e -> rw_cells psegsUS m2 (errno_addr tp) [C4 (Z_to_bv 64 e2)] ->
     rw_cells psegsUS m2 p (s1_cells g pa ma ia oa (if gz_next_live g then oa + gz_next g else nx) st0 jk hw ef
                             rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzrewind + 204)) (Z_to_bv 64 (bv_unsigned sp + -16)) gp tp t0' t1' t2'
                (Z_to_bv 64 p) s1 (Z_to_bv 64 ma) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3' t4' t5' t6') F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RFREE_SYM) fc None m2 (seg_rom psegsUS))) ->
  GzHandleSU.gz_ptrU p ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 AddrUS.f_gzrewind) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros LS Ha0 Hp Hmode Hrd Herr Hfd Hst Hma Hc L1 L2 L3 L4 ST LO0 LOSP SPHI SP16 PSP PSY PER SC ERR MI
    SE1 SE2 SE3 TP HL HR HRr HP HAL.
  destruct HAL as [_ HA].
  assert (L7 : Z.land p 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; exact HA).
  pose proof (conj Hc (conj ERR (conj SC (conj MI ST)))) as KEEP.
  unfold gz_cells, c4, c8, pick in Hc. rewrite Hmode, Hrd in Hc. unfold GZ_READ in Hc. subst a0.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)] m) as MU0.
  pose proof (wmono_refl psegsUS m) as WM0.
  destruct Herr as [E|E]; rewrite E in Hc.
  - zstep. carve_frame 16%nat ST. zstep. zstep.
    zstep. zstep. zstep. bf B0. zstep. and7 p L7. zstep. trap_nt.
    zstep. zstep. zstep. zstep. brc. zstep. zstep. brc.
    clear Hc. destruct KEEP as (Hc0 & ERR0 & SC0 & MI0 & ST0).
    eapply rewind_msg_to_free;
      [ exact LS | exact Hp | exact Hmode | exact Hrd | left; exact E | exact Hfd | exact Hst | exact Hma | exact Hc0
      | exact L1 | exact L2 | exact L3 | exact L4 | exact ST0 | exact LO0 | exact LOSP | exact SPHI | exact SP16
      | exact PSP | exact PSY | exact PER | exact SC0 | exact ERR0 | exact MI0 | exact SE1 | exact SE2 | exact SE3
      | exact TP | exact HL | exact HR | exact HRr | exact HP | exact MU0 | exact WM0 | exact MI | exact ST | exact FR ].
  - zstep. carve_frame 16%nat ST. zstep. zstep.
    zstep. zstep. zstep. bf B0. zstep. and7 p L7. zstep. trap_nt.
    zstep. zstep. zstep. zstep. brc. zstep. zstep. brc. zstep. zstep. brc.
    clear Hc. destruct KEEP as (Hc0 & ERR0 & SC0 & MI0 & ST0).
    eapply rewind_msg_to_free;
      [ exact LS | exact Hp | exact Hmode | exact Hrd | right; exact E | exact Hfd | exact Hst | exact Hma | exact Hc0
      | exact L1 | exact L2 | exact L3 | exact L4 | exact ST0 | exact LO0 | exact LOSP | exact SPHI | exact SP16
      | exact PSP | exact PSY | exact PER | exact SC0 | exact ERR0 | exact MI0 | exact SE1 | exact SE2 | exact SE3
      | exact TP | exact HL | exact HR | exact HRr | exact HP | exact MU0 | exact WM0 | exact MI | exact ST | exact FR ].
Qed.



Lemma rewind_refuse_machine : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (lo : Z) (P : machine_state -> Prop),
  a0 = Z_to_bv 64 p -> 0 < p -> p + 248 <= 2^47 -> GzSeekM.gzrewind_ok g = false ->
  -2^31 <= gz_mode g < 2^31 -> -2^31 <= gz_err g < 2^31 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  stk psegsUS m lo (bv_unsigned sp) -> 0 <= lo -> lo + 16 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 ->
  bv_unsigned sp mod 16 = 0 -> p + 248 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= p -> mem_inv psegsUS m ->
  (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
     munch [(bv_unsigned sp - 16, bv_unsigned sp)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     stk psegsUS m' lo (bv_unsigned sp) ->
     P (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (-1)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3' t4' t5' t6') F (ret_pc ra) fc None m' (seg_rom psegsUS))) ->
  GzHandleSU.gz_ptrU p ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 AddrUS.f_gzrewind) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Ha0 Hp HPH HOK HMr HEr Hc L1 L2 L3 L4 ST LO0 LOSP SPHI SP16 PSP MI HP HAL.
  destruct HAL as [_ HA].
  assert (L7 : Z.land p 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; exact HA).
  unfold gz_cells, c4, c8 in Hc. subst a0.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  unfold GzSeekM.gzrewind_ok, GzSeekM.Z_BUF_ERROR in HOK.
   
  zstep. carve_frame 16%nat ST. zstep. zstep.
  zstep. zstep. zstep. bf B0. zstep. and7 p L7. zstep. trap_nt.
  destruct (gz_mode g =? GZ_READ) eqn:EM.
  -  
    apply Z.eqb_eq in EM. cbn [andb] in HOK. apply orb_false_iff in HOK. destruct HOK as [E0 E5].
    apply Z.eqb_neq in E0. apply Z.eqb_neq in E5. unfold Z_OK in E0. rewrite EM in Hc. unfold GZ_READ in Hc.
    zstep. zstep. zstep. zstep. brc.
    zstep. rewrite (sx32_small (gz_err g)) by lia.
    zstep. br_eq_f B1. zstep. zstep. br_ne_t B2.
     
    zstep. zstep. zstep. release_frame FR ST (bv_unsigned sp).
    zstep. apply evt_done. apply HP; [exact MU| exact WM| exact MI| exact ST].
  -  
    apply Z.eqb_neq in EM. unfold GZ_READ in EM.
    zstep. rewrite (sx32_small (gz_mode g)) by lia.
    zstep. zstep. zstep. br_ne_t B1.
    zstep. zstep. zstep. release_frame FR ST (bv_unsigned sp).
    zstep. apply evt_done. apply HP; [exact MU| exact WM| exact MI| exact ST].
Qed.
