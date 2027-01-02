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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzSkW4U GzSkW6U GzSkW8U GzSkW10U.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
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

 
Lemma lseek_cur_fail_call : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (s : SysState.sysS) (e e' : Z) (s' : SysState.sysS) (fd off lo : Z),
  tramp_sys_lseek_stmt psegsUS AddrUS.d_fabsent AddrUS.f_tramp_sys_lseek ->
  sys_cells psegsUS AddrUS.d_fabsent m s -> rw_cells psegsUS m (errno_addr tp) [C4 (Z_to_bv 64 e)] ->
  stk psegsUS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - LSEEK_DEPTH ->
  a0 = Z_to_bv 64 fd -> -2^31 <= fd < 2^31 -> a1 = Z_to_bv 64 off -> -2^63 <= off < 2^63 -> a2 = Z_to_bv 64 1 ->
  mem_inv psegsUS m ->
  errno_addr tp + 4 <= bv_unsigned sp - LSEEK_DEPTH \/ bv_unsigned sp <= errno_addr tp ->
  SYS_END AddrUS.d_fabsent <= bv_unsigned sp - LSEEK_DEPTH \/ bv_unsigned sp <= PLAN_TAB AddrUS.d_fabsent ->
  SYS_END AddrUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrUS.d_fabsent ->
  164 <= bv_unsigned tp ->
  SysState.sys_lseek s e fd off SysState.SEEK_CUR = (-1, e', s') ->
  evt psegsUS (tramp_sys_lseek_post psegsUS AddrUS.d_fabsent ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m (-1) e' s')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrUS.f_tramp_sys_lseek) fc None m (seg_rom psegsUS)).
Proof.
  intros until lo. intros LS SC ERR ST LO E0 FD E1 OFF E2 MI SP1 SP2 SP3 TP HL.
  pose proof (LS ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s
                (Z_to_bv 64 e) fd off 1 lo SC ERR ST LO E0 FD E1 OFF E2 ltac:(lia) MI SP1 SP2 SP3 TP) as H.
  rewrite (sys_lseek_fail_any_e s e (bv_unsigned (Z_to_bv 64 e)) fd off SysState.SEEK_CUR e' s' HL) in H.
  exact H.
Qed.



Lemma seek_copy_fail_machine : forall (ra gp tp t0 t1 t2 s0 a2 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (pos lo : Z) (spe : word) (j : list byte) (s1o s0o rao : word)
    (s : SysState.sysS) (e e' : Z) (s' : SysState.sysS) (P : machine_state -> Prop),
  tramp_sys_lseek_stmt psegsUS AddrUS.d_fabsent AddrUS.f_tramp_sys_lseek ->
  0 < p -> p + 248 <= 2^47 -> gz_mode g = GZ_READ -> gz_rd g = true -> gz_how g = COPY ->
  -2^31 <= gz_fd g < 2^31 -> 0 <= gz_have g < 2^32 -> -2^63 <= gz_pos g < 2^63 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  rw_cells psegsUS m (bv_unsigned spe + -32) [CB 8 j; C8 s1o; C8 s0o; C8 rao] ->
  stk psegsUS m lo (bv_unsigned spe + -32) -> 0 <= lo -> lo + 48 <= bv_unsigned spe -> bv_unsigned spe <= 2^47 ->
  p + 248 <= bv_unsigned spe + -32 \/ bv_unsigned spe <= p ->
  sys_cells psegsUS AddrUS.d_fabsent m s -> rw_cells psegsUS m (errno_addr tp) [C4 (Z_to_bv 64 e)] -> mem_inv psegsUS m ->
  errno_addr tp + 4 <= bv_unsigned spe - 48 \/ bv_unsigned spe <= errno_addr tp ->
  SYS_END AddrUS.d_fabsent <= bv_unsigned spe - 48 \/ bv_unsigned spe <= PLAN_TAB AddrUS.d_fabsent ->
  SYS_END AddrUS.d_fabsent <= errno_addr tp \/ errno_addr tp + 4 <= PLAN_TAB AddrUS.d_fabsent ->
  164 <= bv_unsigned tp ->
  SysState.sys_lseek s e (gz_fd g) (SysState.s64 (pos - SysState.s64 (gz_pos g + gz_have g))) SysState.SEEK_CUR
    = (-1, e', s') ->
  0 <= pos <= GzSeekM.GZ_OFF_MAX -> (gz_pos g < 0 -> pos <= GzSeekM.GZ_OFF_MAX + gz_pos g) ->    
  -2^63 <= pos - (gz_pos g + gz_have g) ->                                                        
  (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
     munch [(bv_unsigned spe + -32 - LSEEK_DEPTH, bv_unsigned spe + -32); (PLAN_TAB AddrUS.d_fabsent, SYS_END AddrUS.d_fabsent);
            (errno_addr tp, errno_addr tp + 4)] m m' ->
     wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (bv_unsigned spe) ->
     sys_cells psegsUS AddrUS.d_fabsent m' s' -> rw_cells psegsUS m' (errno_addr tp) [C4 (Z_to_bv 64 e')] ->
     P (MS (mkR rao spe gp tp t0' t1' t2' s0o s1o (Z_to_bv 64 (-1)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9
                s10 s11 t3' t4' t5' t6') F (ret_pc rao) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -32)) gp tp t0 t1 t2 s0 (Z_to_bv 64 pos) (Z_to_bv 64 p)
                        (Z_to_bv 64 (gz_pos g)) a2 (Z_to_bv 64 (-1)) (Z_to_bv 64 (gz_mode g)) a5 a6 a7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrUS.f_gzseek64 + 248)) fc None m
                  (seg_rom psegsUS)).
Proof.
  intros until P. intros LS Hp HPH Hm Hrd Hhow Hfd Hhv Hxp Hc L1 L2 L3 L4 FR ST LO0 LOSP SPHI PSP SC ERR MI
    SE1 SE2 SE3 TP HL Hpos P3 P4 HP.
  assert (Hpr : -2^63 <= pos < 2^63) by (unfold GzSeekM.GZ_OFF_MAX in Hpos; lia).
  assert (Hd : -2^63 <= pos - gz_pos g < 2^63).
  { unfold GzSeekM.GZ_OFF_MAX in *. destruct (Z.ltb_spec (gz_pos g) 0) as [L|L]; [specialize (P3 L)|]; lia. }
  unfold gz_cells, c4, c8 in Hc.
  replace (pick (gz_rd g) (gz_how g) hw) with 1 in Hc by (unfold pick; rewrite Hrd, Hhow; reflexivity).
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
  { eapply lseek_cur_fail_call;
      [ exact LS | exact SC | exact ERR | rewrite USP; exact ST | unfold LSEEK_DEPTH; rewrite USP; lia
      | reflexivity | exact Hfd | reflexivity | apply GzSkW4U.s64_rng | reflexivity | exact MI
      | unfold LSEEK_DEPTH; rewrite USP; lia | unfold LSEEK_DEPTH; rewrite USP; lia | exact SE3 | exact TP | exact HL ]. }
  cbv beta. intros ms2 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6'
                        & m2 & E2 & MU2 & WM2 & MI2 & ST2 & SC' & ERR2).
  subst ms2. rewrite USP in MU2, ST2.
  assert (FR2 : rw_cells psegsUS m2 (bv_unsigned spe + -32) [CB 8 j; C8 s1o; C8 s0o; C8 rao]).
  { eapply rw_cells_transport; [exact FR| exact MU2| exact WM2|]. cbn [disjoint_from]. simpl_sizes.
    unfold LSEEK_DEPTH. rewrite ?L1. lia. }
  clear FR.
  match goal with |- context [ret_pc (Z_to_bv 64 ?x)] =>
    replace (ret_pc (Z_to_bv 64 x)) with (Z_to_bv 64 x) by (symmetry; apply ret_pc_even; [lia| reflexivity]) end.
   
  zstep. zstep. brc.
   
  zstep. zstep. zstep. zstep. zstep. release_frame FR2 ST2 (bv_unsigned spe). zstep.
  apply evt_done. apply HP; [exact MU2 | exact WM2 | exact MI2 | exact ST2 | exact SC' | exact ERR2].
Qed.
