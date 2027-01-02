(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSeekM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysStateBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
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

 
 
 
Local Lemma shr3_off : forall x k r, x mod 8 = 0 -> 0 <= x -> 0 <= k -> 0 <= r < 8 ->
  Z.shiftr (x + (8 * k + r)) 3 = Z.shiftr x 3 + k.
Proof.
  intros x k r Hm Hx Hk Hr. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia.
Qed.

Local Lemma zeros_nth : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.



Local Ltac vsh x c SV ESV :=
  let k := eval vm_compute in (c / 8) in
  let r := eval vm_compute in (c mod 8) in
  replace (Z.shiftr (x + c) 3) with (Z.shiftr x 3 + k) by (rewrite <- (shr3_off x k r) by lia; reflexivity);
  replace (Z.shiftr x 3 + k + SHB) with (SV + k) by (unfold id in ESV; lia).

 
Local Ltac shz_rd H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (zeros_nth n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

 
 
 
Local Lemma rwc_atA : forall segs m A' A cs, A' = A -> rw_cells segs m A' cs -> rw_cells segs m A cs.
Proof. intros segs m A' A cs E H. subst A'. exact H. Qed.



Definition RW_GROUPS : list nat := [1; 2; 1; 1; 7; 1; 1; 1; 1; 1; 1; 4; 1; 1; 1; 1; 1; 1; 4]%nat.

Local Ltac join_one :=
  lazymatch goal with
  | |- rw_cells ?segs ?m ?A ?cs =>
      first [ match goal with K : rw_cells segs m ?A' ?cs' |- _ =>
                unify cs cs'; apply (rwc_atA segs m A' A cs); [lia| exact K] end
            | idtac "JOINFAIL" A cs; fail 1 ]
  end.
Local Ltac split_groups H ns0 :=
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
              destruct (proj1 (Startup_kit.rw_cells_app segs m A (firstn n cs) (skipn n cs)) H) as [K R]; clear H;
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
Local Ltac join_groups ns0 :=
  let ns := eval cbv delta [RW_GROUPS] in ns0 in
  lazymatch ns with
  | (?n :: ?r)%list =>
      lazymatch r with
      | nil => join_one
      | _ =>
          lazymatch goal with
          | |- rw_cells ?segs ?m ?A ?cs =>
              change cs with (firstn n cs ++ skipn n cs);
              apply (proj2 (Startup_kit.rw_cells_app segs m A (firstn n cs) (skipn n cs))); cbn [firstn skipn]; split;
              [ join_one
              | cbn [cells_size csize Nat.add];
                repeat match goal with |- context [Z.of_nat ?k] =>
                  let v := eval vm_compute in (Z.of_nat k) in change (Z.of_nat k) with v end;
                join_groups r ]
          end
      end
  end.
Local Ltac split_goal_at n :=
  lazymatch goal with
  | |- rw_cells ?segs ?m ?A ?cs =>
      change cs with (firstn n cs ++ skipn n cs);
      apply (proj2 (Startup_kit.rw_cells_app segs m A (firstn n cs) (skipn n cs))); cbn [firstn skipn]; split;
      [ | cbn [cells_size csize Nat.add];
          repeat match goal with |- context [Z.of_nat ?k] =>
            let v := eval vm_compute in (Z.of_nat k) in change (Z.of_nat k) with v end ]
  end.

 
 
 
Local Lemma disjoint_from_sub : forall W a n a' n', disjoint_from W a n -> a <= a' -> a' + n' <= a + n -> disjoint_from W a' n'.
Proof.
  induction W as [| [lo hi] W IH]; cbn; [auto|]. intros a n a' n' [H1 H2] Ha Hb. split; [lia | eapply IH; eauto].
Qed.
Local Lemma cells_size_mapC4 : forall l : list Z, cells_size (map (fun v => C4 (Z_to_bv 64 v)) l) = (4 * length l)%nat.
Proof. induction l as [| v l IH]; cbn [map cells_size csize length]; [reflexivity | rewrite IH; lia]. Qed.
Local Lemma cells_size_desc : forall l, cells_size (concat (map TrampSysStmt.desc_cells l)) = (24 * length l)%nat.
Proof.
  induction l as [| d l IH]; cbn [map concat length]; [reflexivity |].
  rewrite cells_size_app, IH. unfold TrampSysStmt.desc_cells. cbn [cells_size csize]. lia.
Qed.
Local Lemma cells_size_CB1 : forall n bs, cells_size [CB n bs] = n.
Proof. intros n bs. cbn [cells_size csize]. lia. Qed.
Local Lemma Z_of_nat_1M : Z.of_nat 1048576 = 1048576.
Proof. vm_compute. reflexivity. Qed.
Local Lemma Z_of_nat_4K : Z.of_nat 4096 = 4096.
Proof. vm_compute. reflexivity. Qed.
Local Lemma Z_of_nat_1536 : Z.of_nat 1536 = 1536.
Proof. vm_compute. reflexivity. Qed.
Local Lemma sys_cells_munch : forall segs B W m m' s,
  TrampSysStmt.sys_cells segs B m s -> munch W m m' -> wmono segs m m' ->
  disjoint_from W (TrampSysStmt.PLAN_TAB B) (TrampSysStmt.SYS_END B - TrampSysStmt.PLAN_TAB B) ->
  TrampSysStmt.sys_cells segs B m' s.
Proof.
  intros segs B W m m' s SC MU WM D. unfold TrampSysStmt.sys_cells in *.
  destruct SC as (C1 & C2 & C3 & C4 & (j & C5) & WF).
  pose proof WF as (L0 & _ & L2 & L3 & _ & L4 & L5 & L6 & _).
  unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, TrampSysStmt.FBYTES, TrampSysStmt.SINK in *.
  split; [| split; [| split; [| split; [| split]]]].
  - eapply rw_cells_transport; [exact C1 | exact MU | exact WM |]. eapply disjoint_from_sub; [exact D | |]; cbn; lia.
  - eapply rw_cells_transport; [exact C2 | exact MU | exact WM |]. eapply disjoint_from_sub; [exact D | |];
      rewrite ?cells_size_app; cbn [cells_size csize]; rewrite ?cells_size_app, ?cells_size_mapC4, ?cells_size_desc;
      rewrite ?L4, ?L5, ?L6, ?L2; unfold SysState.NFD; cbn; lia.
  - eapply rw_cells_transport; [exact C3 | exact MU | exact WM |]. eapply disjoint_from_sub; [exact D | lia |].
    rewrite cells_size_CB1, Z_of_nat_1536. lia.
  - eapply rw_cells_transport; [exact C4 | exact MU | exact WM |]. eapply disjoint_from_sub; [exact D | lia |].
    rewrite cells_size_CB1, Z_of_nat_1M. lia.
  - exists j. eapply rw_cells_transport; [exact C5 | exact MU | exact WM |]. eapply disjoint_from_sub; [exact D | lia |].
    rewrite cells_size_CB1, Z_of_nat_4K. lia.
  - exact WF.
Qed.

Local Lemma land7_mod8U : forall p, 0 <= p -> p mod 8 = 0 -> Z.land p 7 = 0.
Proof. intros p H0 H8. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. exact H8. Qed.

Section GzRewindWalkAU.
  Context {rc : runConstT}.

   
  

   
  Lemma gzrw_refuse_machineAU : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte),
    a0 = Z_to_bv 64 p -> 0 < p -> p + 248 <= 2 ^ 64 ->
    GzSeekM.gzrewind_ok g = false ->
    - 2 ^ 31 <= gz_mode g < 2 ^ 31 -> - 2 ^ 31 <= gz_err g < 2 ^ 31 ->
    rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp) -> lo + 64 <= bv_unsigned sp -> ATOP <= lo ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    shbase_ok psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= bv_unsigned sp - 64 \/ bv_unsigned sp <= p) ->
    (forall (a1' a2' a3' : word) (m' : mem),
       munch [(bv_unsigned sp - 64, bv_unsigned sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       stk psegsAUS m' lo (bv_unsigned sp) ->
       evtF psegsAUS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-1)) a1' a2' a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzrewind) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until zr2. intros Ha0 Hp Hp2 HOK HmR HeR Hc MI ST LO LOA FSTK FIMG (GOT & SHV) (AL & SZ & RV) (FP & FPS) SEP K.
    subst a0. pose proof (@ATOP_lo rc) as ALO. pose proof ST as (LO0 & SPH & _).
    pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    unfold A_SHGOT, A_SHVAR in GOT, SHV.
    assert (L7 : Z.land p 7 = 0) by (apply land7_mod8U; lia).
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned sp - 64).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8 in Hc.
    unfold GzSeekM.gzrewind_ok, GzSeekM.Z_BUF_ERROR in HOK.
    destruct (gz_mode g =? GZ_READ) eqn:EM.
    -  
      apply Z.eqb_eq in EM. cbn [andb] in HOK. apply orb_false_iff in HOK. destruct HOK as [E0 E5].
      apply Z.eqb_neq in E0. apply Z.eqb_neq in E5. unfold Z_OK in E0. unfold GZ_READ in EM.
       
      zstep. carve_frame 64%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. brF_f B0. clear B0.
      zstep. zstep. brF_f B0. clear B0.
      split_groups Hc RW_GROUPS.
      zstep. zstep. zstep.
       
      zstep. zstep. zstep. vsh p 24 SV ESV. shz_rd SZ 3. zstep. zstep. if_false.
       
      zstep. rewrite (sx32_small (gz_mode g)) by lia || idtac.
      zstep. zstep. zstep. brF_f B0. clear B0.
       
      zstep. zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15. zstep. zstep. if_false.
       
      zstep. rewrite (sx32_small (gz_err g)) by lia || idtac.
      zstep. brF_f B0. clear B0.
      zstep. zstep. brF_t B0. clear B0.
       
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned sp). zstep. zstep.
      eapply K; [exact MU | exact WM | exact MI | exact ST].
    -  
      apply Z.eqb_neq in EM. unfold GZ_READ in EM. clear HOK.
      zstep. carve_frame 64%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. brF_f B0. clear B0.
      zstep. zstep. brF_f B0. clear B0.
      split_groups Hc RW_GROUPS.
      zstep. zstep. zstep.
      zstep. zstep. zstep. vsh p 24 SV ESV. shz_rd SZ 3. zstep. zstep. if_false.
      zstep. rewrite (sx32_small (gz_mode g)) by lia || idtac.
      zstep. zstep. zstep. brF_t B0. clear B0.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned sp). zstep. zstep.
      eapply K; [exact MU | exact WM | exact MI | exact ST].
  Qed.

   
  

   
  Section W.
    Hypothesis LSEEK : TrampSysStmtSAU.tramp_sys_lseekSAU_stmt.

    Lemma gzrw_entry_callAU : forall (RNG : footprint) (Q : machine_state -> Prop)
        (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
        (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
        (pad1 pad2 zr1 zr2 : list byte) (s : SysState.sysS) (errv : word),
      a0 = Z_to_bv 64 p -> 0 < p -> p + 248 <= 2 ^ 64 ->
      GzSeekM.gzrewind_ok g = true ->
      - 2 ^ 31 <= gz_mode g < 2 ^ 31 -> - 2 ^ 31 <= gz_err g < 2 ^ 31 ->
      - 2 ^ 31 <= gz_fd g < 2 ^ 31 -> - 2 ^ 63 <= gz_start g < 2 ^ 63 ->
      rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
      mem_inv psegsAUS m ->
      TrampSysStmt.sys_cells psegsAUS AddrAUS.d_fabsent m s ->
      rw_cells psegsAUS m (errno_addr tp) [C4 errv] ->
      stk psegsAUS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 80 -> ATOP <= lo ->
      rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
      rng RNG (errno_addr tp) 4 -> amem_rng (errno_addr tp) 4 ->
      164 <= bv_unsigned tp ->
      (errno_addr tp + 4 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= errno_addr tp) ->
      (TrampSysStmt.SYS_END AddrAUS.d_fabsent <= bv_unsigned sp - 80
       \/ bv_unsigned sp <= TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent) ->
      (TrampSysStmt.SYS_END AddrAUS.d_fabsent <= errno_addr tp
       \/ errno_addr tp + 4 <= TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent) ->
      shbase_ok psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
      (p + 248 <= bv_unsigned sp - 80 \/ bv_unsigned sp <= p) ->
      (p + 248 <= TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent \/ TrampSysStmt.SYS_END AddrAUS.d_fabsent <= p) ->
      (p + 248 <= errno_addr tp \/ errno_addr tp + 4 <= p) ->
      (forall (m2 : mem) (r e' : Z) (s' : SysState.sysS)
              (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
         SysState.sys_lseek s (bv_unsigned errv) (gz_fd g) (gz_start g) SysState.SEEK_SET = (r, e', s') ->
         munch [(bv_unsigned sp - 80, bv_unsigned sp);
                (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent, TrampSysStmt.SYS_END AddrAUS.d_fabsent);
                (errno_addr tp, errno_addr tp + 4)] m m2 ->
         wmono psegsAUS m m2 -> mem_inv psegsAUS m2 -> stk psegsAUS m2 lo (bv_unsigned sp - 64) ->
         rw_cells psegsAUS m2 (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
         rw_cells psegsAUS m2 p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
         u8ro psegsAUS m2 (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) ->
         TrampSysStmt.sys_cells psegsAUS AddrAUS.d_fabsent m2 s' ->
         rw_cells psegsAUS m2 (errno_addr tp) [C4 (Z_to_bv 64 e')] ->
         evtF psegsAUS RNG Q
           (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzrewind + 200)) (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp y5 y6 y7
                    (Z_to_bv 64 (p + 120)) (Z_to_bv 64 (p + 24)) (Z_to_bv 64 r) y11 y12 y13 y14 y15 y16 y17
                    (Z_to_bv 64 SHB) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15)) (Z_to_bv 64 p)
                    (Z_to_bv 64 (Z.shiftr p 3 + SHB + 3)) (Z_to_bv 64 (Z.land p 7)) s7 s8 s9 s10 s11 y28 y29 y30 y31)
               F (Z_to_bv 64 (AddrAUS.f_gzrewind + 200)) fc None m2 (seg_rom psegsAUS))) ->
      evtF psegsAUS RNG Q
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrAUS.f_gzrewind) fc None m (seg_rom psegsAUS)).
    Proof.
      unfold TrampSysStmtSAU.tramp_sys_lseekSAU_stmt, TrampSysStmtF.tramp_sys_lseek_stmtF in LSEEK.
      intros until errv. intros Ha0 Hp Hp2 HOK HmR HeR HfR HsR Hc MI SC ER ST SL LOA FSTK FIMG FERR RERR TP S1 S2 S3
        (GOT & SHV) (AL & SZ & RV) (FP & FPS) S4a S4b S4c K.
      subst a0. pose proof (@ATOP_lo rc) as ALO. pose proof ST as (LO0 & SPH & _).
      pose proof (munch_refl [(bv_unsigned sp - 80, bv_unsigned sp);
                              (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent, TrampSysStmt.SYS_END AddrAUS.d_fabsent);
                              (errno_addr tp, errno_addr tp + 4)] m) as MUC.
      pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp)] m) as MUN.
      pose proof (wmono_refl psegsAUS m) as WM.
      unfold A_SHGOT, A_SHVAR in GOT, SHV.
      assert (L7 : Z.land p 7 = 0) by (apply land7_mod8U; lia).
      pose proof (nshz_248 p ltac:(lia) AL) as N31.
      unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
      rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
      assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
      assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned sp - 80).
      { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
       
      assert (SVS : TrampSysStmt.SYS_END AddrAUS.d_fabsent <= Z.shiftr p 3 + SHB).
      { unfold TrampSysStmt.SYS_END, SHB. rewrite Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations. lia. }
      assert (SVE : Z.shiftr p 3 + SHB + 31 <= errno_addr tp \/ errno_addr tp + 4 <= Z.shiftr p 3 + SHB).
      { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
      unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8 in Hc.
      unfold GzSeekM.gzrewind_ok, GzSeekM.Z_BUF_ERROR in HOK. apply andb_true_iff in HOK. destruct HOK as [EM EE].
      apply Z.eqb_eq in EM.
      assert (HRd : GzStateP.gz_rd g = true) by (unfold GzStateP.gz_rd; rewrite EM; apply Z.eqb_refl).
      rewrite HRd in Hc. cbv beta iota delta [GzStateP.pick] in Hc.
      unfold GZ_READ in EM.
      assert (EE' : gz_err g = 0 \/ gz_err g = -5)
        by (apply orb_true_iff in EE; destruct EE as [E|E]; apply Z.eqb_eq in E; unfold Z_OK in E; [left | right]; exact E).
      clear EE.
       
      zstep. carve_frame 64%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. brF_f B0. clear B0.
      zstep. zstep. brF_f B0. clear B0.
      split_groups Hc RW_GROUPS.
      zstep. zstep. zstep.
       
      zstep. zstep. zstep. vsh p 24 SV ESV. shz_rd SZ 3. zstep. zstep. if_false.
       
      zstep. rewrite (sx32_small (gz_mode g)) by lia || idtac.
      zstep. zstep. zstep. brF_f B0. clear B0.
       
      zstep. zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15. zstep. zstep. if_false.
      zstep. rewrite (sx32_small (gz_err g)) by lia || idtac.
       
      lazymatch goal with
      | |- evtF _ _ _ (MS _ ?F0 _ ?fc0 ?rv0 ?mf ?ro0) =>
          assert (J : forall y12 y13 : word,
            evtF psegsAUS RNG Q
              (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp t0 t1 t2 (Z_to_bv 64 (p + 120))
                       (Z_to_bv 64 (p + 24)) (Z_to_bv 64 p) (Z_to_bv 64 (-1)) y12 y13 a4 a5 a6 a7 (Z_to_bv 64 SHB)
                       (Z_to_bv 64 (SV + 15)) s4 (Z_to_bv 64 (SV + 3)) (Z_to_bv 64 (Z.land p 7)) s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F0 (Z_to_bv 64 (addr! (AddrAUS.f_gzrewind + 136))) fc0 rv0 mf ro0))
      end.
      { intros y12 y13.
         
        zstep. zstep. zstep. vsh p 28 SV ESV. shz_rd SZ 3. zstep. zstep. if_false.
         
        zstep. zstep. zstep. zstep. vsh p 80 SV ESV. shz_rd SZ 10. zstep. zstep. if_false.
         
        zstep. rewrite (sx32_small (gz_fd g)) by lia || idtac. zstep. zstep. zstep. zstep.
        destruct (SysState.sys_lseek s (bv_unsigned errv) (gz_fd g) (gz_start g) SysState.SEEK_SET) as [[r e'] s'] eqn:LS.
         
        lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) =>
          assert (SCf : TrampSysStmt.sys_cells psegsAUS AddrAUS.d_fabsent mf s)
            by (eapply sys_cells_munch; [exact SC | exact MUN | exact WM |]; cbn; split; [| exact I]; lia)
        end.
        lazymatch goal with
        | |- evtF _ _ _ (MS _ ?F0 _ ?fc0 _ ?mc _) =>
            pose proof (LSEEK RNG (Z_to_bv 64 (addr! (AddrAUS.f_gzrewind + 200))) (Z_to_bv 64 (bv_unsigned sp + -64))
                          gp tp t0 t1 t2 (Z_to_bv 64 (p + 120)) (Z_to_bv 64 (p + 24)) (Z_to_bv 64 (gz_fd g))
                          (Z_to_bv 64 (gz_start g)) (Z_to_bv 64 0) y13 a4 a5 a6 a7 (Z_to_bv 64 SHB)
                          (Z_to_bv 64 (SV + 15)) (Z_to_bv 64 p) (Z_to_bv 64 (SV + 3)) (Z_to_bv 64 (Z.land p 7)) s7 s8 s9 s10 s11 t3 t4 t5 t6
                          F0 fc0 mc s errv (gz_fd g) (gz_start g) SysState.SEEK_SET lo) as L1
        end.
        rewrite LS in L1. cbv beta iota in L1.
        rewrite (unsigned_lit (bv_unsigned sp + -64)) in L1 by lia.
        unfold TrampSysStmt.LSEEK_DEPTH in L1.
        eapply evtF_cut.
        { apply L1; [exact SCf | exact ER | exact ST | lia | reflexivity | exact HfR | reflexivity | exact HsR
                   | reflexivity | unfold SysState.SEEK_SET; lia | exact MI | lia | lia | lia | exact TP | exact FIMG
                   | eapply rng_sub; [exact FSTK | lia | lia] | exact FERR]. }
        intros ms' POST. unfold TrampSysStmt.tramp_sys_lseek_post in POST.
        destruct POST as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2
                          & WM2 & MI2 & ST2 & SC' & ER').
        rewrite (unsigned_lit (bv_unsigned sp + -64)) in MU2, ST2 by lia.
        unfold TrampSysStmt.LSEEK_DEPTH in MU2.
        rewrite (ret_pc_even (addr! (AddrAUS.f_gzrewind + 200))) by lia.
         
        lazymatch type of FR with rw_cells _ _ ?A ?cs =>
          assert (FR2 : rw_cells psegsAUS m2 A cs)
            by (eapply rw_cells_transport; [exact FR | exact MU2 | exact WM2 |]; cbn [disjoint_from cells_size csize]; lia)
        end.
        assert (SZ2 : u8ro psegsAUS m2 SV (repeat (Z_to_bv 8 0) 31)).
        { eapply bytes_at_munch_out; [exact SZ | exact MU2 |].
          intros i Hi. rewrite repeat_length in Hi. cbn [outside]. lia. }
        assert (MUT : munch [(bv_unsigned sp - 80, bv_unsigned sp);
                             (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent, TrampSysStmt.SYS_END AddrAUS.d_fabsent);
                             (errno_addr tp, errno_addr tp + 4)] m m2).
        { eapply munch_trans; [exact MUC |]. eapply munch_weaken; [| exact MU2]. unfold sub_fp. cbn [outside].
          intros a Ha. lia. }
        assert (WMT : wmono psegsAUS m m2) by (eapply wmono_trans; eassumption).
        clear FR ER SZ SCf SC MUC MUN WM MI ST.
        do 3 try match goal with
        | H : rw_cells psegsAUS ?mm ?A ?cs |- _ =>
            lazymatch mm with m2 => fail | _ => idtac end;
            let T := fresh "T" in
            assert (T : rw_cells psegsAUS m2 A cs)
              by (eapply rw_cells_transport; [exact H | exact MU2 | exact WM2 |];
                  cbn [disjoint_from cells_size csize]; lia);
            clear H
        end.
        do 3 try match goal with
        | H : rw_cells psegsAUS ?mm ?A ?cs |- _ =>
            lazymatch mm with m2 => fail | _ => idtac end;
            let T := fresh "T" in
            assert (T : rw_cells psegsAUS m2 A cs)
              by (eapply rw_cells_transport; [exact H | exact MU2 | exact WM2 |];
                  cbn [disjoint_from cells_size csize]; lia);
            clear H
        end.
        do 3 try match goal with
        | H : rw_cells psegsAUS ?mm ?A ?cs |- _ =>
            lazymatch mm with m2 => fail | _ => idtac end;
            let T := fresh "T" in
            assert (T : rw_cells psegsAUS m2 A cs)
              by (eapply rw_cells_transport; [exact H | exact MU2 | exact WM2 |];
                  cbn [disjoint_from cells_size csize]; lia);
            clear H
        end.
        do 3 try match goal with
        | H : rw_cells psegsAUS ?mm ?A ?cs |- _ =>
            lazymatch mm with m2 => fail | _ => idtac end;
            let T := fresh "T" in
            assert (T : rw_cells psegsAUS m2 A cs)
              by (eapply rw_cells_transport; [exact H | exact MU2 | exact WM2 |];
                  cbn [disjoint_from cells_size csize]; lia);
            clear H
        end.
        repeat match goal with
        | H : rw_cells psegsAUS ?mm ?A ?cs |- _ =>
            lazymatch mm with m2 => fail | _ => idtac end;
            let T := fresh "T" in
            assert (T : rw_cells psegsAUS m2 A cs)
              by (eapply rw_cells_transport; [exact H | exact MU2 | exact WM2 |];
                  cbn [disjoint_from cells_size csize]; lia);
            clear H
        end.
        unfold id in ESV. subst SV.
        replace (bv_unsigned sp + -64 - 16) with (bv_unsigned sp - 80) in * by lia.
        replace (bv_unsigned sp + -64) with (bv_unsigned sp - 64) in ST2 by lia.
        eapply K; [reflexivity | exact MUT | exact WMT | exact MI2 | exact ST2 | exact FR2 | | exact SZ2 | exact SC' | exact ER'].
        unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8.
        rewrite HRd. cbv beta iota delta [GzStateP.pick].
        split_goal_at 12%nat; [ join_groups [1; 2; 1; 1; 7]%nat | ].
        split_goal_at 10%nat; [ join_groups [1; 1; 1; 1; 1; 1; 4]%nat | ].
        join_groups [1; 1; 1; 1; 1; 1; 4]%nat. }
       
      zstep. destruct EE' as [E0 | E5].
      - brF_t B0. clear B0. apply J.
      - brF_f B0. clear B0. zstep. zstep. brF_f B0. clear B0. apply J.
    Qed.
  End W.

   
  

   
  Lemma gzrw_lsfail_tailAU : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (x1 x8 x9 x18 x19 x20 x21 x22 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp - 64) ->
    rw_cells psegsAUS m (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    lo + 64 <= bv_unsigned sp -> ATOP <= lo -> bv_unsigned sp <= 2 ^ 47 ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (forall a1' : word,
       stk psegsAUS m lo (bv_unsigned sp) ->
       evtF psegsAUS RNG Q
         (MS (mkR ra sp gp tp y5 y6 y7 s0 s1 (Z_to_bv 64 (-1)) a1' y12 y13 y14 y15 y16 y17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  y28 y29 y30 y31)
             F (ret_pc ra) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp y5 y6 y7 x8 x9 (Z_to_bv 64 (-1)) y11 y12 y13 y14 y15 y16 y17
               x18 x19 x20 x21 x22 s7 s8 s9 s10 s11 y28 y29 y30 y31)
          F (Z_to_bv 64 (AddrAUS.f_gzrewind + 200)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until lo. intros MI ST FR LO LOA SPHI FSTK FIMG K.
    pose proof (@ATOP_lo rc) as ALO.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp - 64)
      by (rewrite unsigned_lit by lia; lia).
    replace (bv_unsigned sp - 64) with (bv_unsigned sp + -64) in ST by lia.
     
    zstep. zstep. if_true.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned sp). zstep. zstep.
    eapply K. exact ST.
  Qed.

   
  

   
  Lemma gzrw_ok_nomsg_tailAU : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (x1 x22 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p r : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte),
    0 < p -> p + 248 <= 2 ^ 64 -> gz_mode g = GZ_READ -> ma = 0 ->
    r <> -1 -> - 2 ^ 63 <= r < 2 ^ 63 ->
    rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp - 64) ->
    rw_cells psegsAUS m (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    lo + 64 <= bv_unsigned sp -> ATOP <= lo -> bv_unsigned sp <= 2 ^ 47 ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    p mod 8 = 0 -> u8ro psegsAUS m (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) -> amem_rng p 248 ->
    gz_fpA RNG p ->
    (p + 248 <= bv_unsigned sp - 64 \/ bv_unsigned sp <= p) ->
    (forall (a1' a2' a3' a4' : word) (m' : mem),
       munch [(p, p + 148)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       stk psegsAUS m' lo (bv_unsigned sp) ->
       rw_cells psegsAUS m' p
         (GzStateP.gz_cells (gz_reset_m g) pa 0 ia oa
            (if GzStateP.gz_next_live g then oa + gz_next g else nx) st0 jk hw ef rs fn
            (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g)) no ao pad1 pad2 zr1 zr2) ->
       evtF psegsAUS RNG Q
         (MS (mkR ra sp gp tp y5 y6 y7 s0 s1 (Z_to_bv 64 0) a1' a2' a3' a4' y15 y16 y17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  y28 y29 y30 y31)
             F (ret_pc ra) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp y5 y6 y7 (Z_to_bv 64 (p + 120)) (Z_to_bv 64 (p + 24))
               (Z_to_bv 64 r) y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 SHB) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15))
               (Z_to_bv 64 p) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 3)) x22 s7 s8 s9 s10 s11 y28 y29 y30 y31)
          F (Z_to_bv 64 (AddrAUS.f_gzrewind + 200)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until zr2. intros Hp Hp2 HR M0 Rn1 RR Hc MI ST FR LO LOA SPHI FSTK FIMG AL SZ RV (FP & FPS) SEP K.
    subst ma. pose proof (@ATOP_lo rc) as ALO.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp - 64)
      by (rewrite unsigned_lit by lia; lia).
    pose proof (munch_refl [(p, p + 148)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned sp - 64).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
     
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (bv_unsigned sp - 64) with (bv_unsigned sp + -64) in ST by lia.
    assert (HRd : GzStateP.gz_rd g = true) by (unfold GzStateP.gz_rd; rewrite HR; apply Z.eqb_refl).
    unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8, GzStateP.pick in Hc. rewrite HR, HRd in Hc.
    unfold GZ_READ in Hc.
    split_groups Hc RW_GROUPS.
     
    zstep. zstep. brF_f_by B0 ltac:(clear - B0 RR Rn1; Z.div_mod_to_equations; lia). clear B0.
     
    zstep. zstep. zstep. replace (Z.shiftr p 3 + SHB) with (SV + 0) by (unfold id in ESV; lia).
    shz_rd SZ 0. zstep. zstep. if_false. zstep.
     
    zstep. zstep. zstep. vsh p 92 SV ESV. shz_rd SZ 11. zstep. zstep. if_false. zstep.
     
    shz_rd SZ 3. zstep. zstep. if_false.
    zstep. zstep. zstep. zstep. if_false.
     
    zstep. zstep. zstep. vsh p 88 SV ESV. shz_rd SZ 11. zstep. zstep. if_false. zstep.
     
    zstep. zstep. zstep. zstep.
     
    zstep. zstep. zstep. vsh p 72 SV ESV. shz_rd SZ 9. zstep. zstep. if_false. zstep.
     
    zstep. zstep. zstep. vsh p 68 SV ESV. shz_rd SZ 8. zstep. zstep. if_false. zstep.
     
    zstep. zstep. zstep. vsh p 76 SV ESV. shz_rd SZ 9. zstep. zstep. if_false. zstep.
     
    zstep. zstep. zstep. vsh p 112 SV ESV. shz_rd SZ 14. zstep. zstep. if_false. zstep.
     
    zstep. zstep. zstep. vsh p 128 SV ESV. shz_rd SZ 16. zstep. zstep. if_false. zstep. zstep. if_true.
     
    shz_rd SZ 15. zstep. zstep. if_false. zstep.
     
    zstep. zstep. zstep. vsh p 16 SV ESV. shz_rd SZ 2. zstep. zstep. if_false. zstep.
     
    zstep. zstep. zstep. vsh p 144 SV ESV. shz_rd SZ 18. zstep. zstep. if_false. zstep. zstep.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned sp). zstep. zstep.
    eapply K; [exact MU | exact WM | exact MI | exact ST |].
    unfold gz_reset_m.
    unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8, GzStateP.pick, GzStateP.gz_rd, GzStateP.gz_next_live,
      GzStateP.gz_has_def.
    unfold GzStateP.gz_next_live, GzStateP.gz_rd, GzStateP.gz_has_def in *.
    cbn [gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_junk gz_how gz_again gz_start gz_eof gz_past
         gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in gz_avail_out gz_next_in gz_next_out gz_strm
         gz_msg gz_in gz_out gz_self gz_path gz_path_blk].
    rewrite ?HR, ?Z.eqb_refl. rewrite ?HR, ?Z.eqb_refl in *. unfold GZ_READ, LOOK, Z_OK in *.
    cbn [Z.ltb Z.eqb Z.compare Pos.compare negb andb].
    split_goal_at 12%nat; [ join_groups [1; 2; 1; 1; 7]%nat | ].
    split_goal_at 10%nat; [ join_groups [1; 1; 1; 1; 1; 1; 4]%nat | ].
    join_groups [1; 1; 1; 1; 1; 1; 4]%nat.
  Qed.

   
  

   
  

  Definition gzrw_mid_cellsAU (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte) : list cell :=
    [C4 (Z_to_bv 64 0); CB 4 pad1; C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 (gz_pos g));
     C4 (Z_to_bv 64 (gz_mode g)); C4 (Z_to_bv 64 (gz_fd g)); C8 (Z_to_bv 64 pa); C4 (Z_to_bv 64 (gz_size g));
     C4 (Z_to_bv 64 (gz_want g)); C8 (Z_to_bv 64 ia); C8 (Z_to_bv 64 oa); C4 (Z_to_bv 64 (gz_direct g));
     C4 (Z_to_bv 64 (-1)); C4 (Z_to_bv 64 LOOK); C4 (Z_to_bv 64 0);
     C8 (Z_to_bv 64 (gz_start g)); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
     C4 (Z_to_bv 64 (gz_level g)); C4 (Z_to_bv 64 (gz_strategy g)); C4 (Z_to_bv 64 rs); C4 (Z_to_bv 64 fn);
     C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 (gz_err g)); CB 4 pad2; C8 (Z_to_bv 64 ma);
     C8 (Z_to_bv 64 (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g)));
     C4 (Z_to_bv 64 (gz_avail_in g)); CB 12 zr1;
     C8 (Z_to_bv 64 (if GzStateP.gz_has_def g then GzStateP.gz_ptr_val oa (gz_next_out g) else no));
     C4 (Z_to_bv 64 (if GzStateP.gz_has_def g then gz_avail_out g else ao)); CB 76 zr2].

  Lemma gzrw_ok_to_freeAU : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (x1 x22 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p r : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte),
    0 < p -> p + 248 <= 2 ^ 64 -> gz_mode g = GZ_READ -> 0 < ma < 2 ^ 64 ->
    gz_err g <> Z_MEM_ERROR -> - 2 ^ 31 <= gz_err g < 2 ^ 31 ->
    r <> -1 -> - 2 ^ 63 <= r < 2 ^ 63 ->
    rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp - 64) ->
    rw_cells psegsAUS m (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    lo + 64 <= bv_unsigned sp -> ATOP <= lo -> bv_unsigned sp <= 2 ^ 47 ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    p mod 8 = 0 -> u8ro psegsAUS m (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) -> amem_rng p 248 ->
    gz_fpA RNG p ->
    (p + 248 <= bv_unsigned sp - 64 \/ bv_unsigned sp <= p) ->
    (forall (a2' a3' a4' : word) (m2 : mem),
       munch [(p, p + 120)] m m2 -> wmono psegsAUS m m2 -> mem_inv psegsAUS m2 ->
       stk psegsAUS m2 lo (bv_unsigned sp - 64) ->
       rw_cells psegsAUS m2 (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
       rw_cells psegsAUS m2 p
         (gzrw_mid_cellsAU g pa ma ia oa (if GzStateP.gz_next_live g then oa + gz_next g else nx)
            st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       u8ro psegsAUS m2 (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) ->
       evtF psegsAUS RNG Q
         (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzrewind + 484)) (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp y5 y6 y7
                  (Z_to_bv 64 (p + 120)) (Z_to_bv 64 (p + 128)) (Z_to_bv 64 ma) (Z_to_bv 64 ma) a2' a3' a4' y15 y16 y17
                  (Z_to_bv 64 SHB) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15)) (Z_to_bv 64 p)
                  (Z_to_bv 64 (Z.shiftr p 3 + SHB + 16)) x22 s7 s8 s9 s10 s11 y28 y29 y30 y31)
             F (Z_to_bv 64 AddrAUS.f___interceptor_trampoline_free) fc None m2 (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp y5 y6 y7 (Z_to_bv 64 (p + 120)) (Z_to_bv 64 (p + 24))
               (Z_to_bv 64 r) y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 SHB) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15))
               (Z_to_bv 64 p) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 3)) x22 s7 s8 s9 s10 s11 y28 y29 y30 y31)
          F (Z_to_bv 64 (AddrAUS.f_gzrewind + 200)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until zr2. intros Hp Hp2 HR Hma Herr Her Rn1 RR Hc MI ST FR LO LOA SPHI FSTK FIMG AL SZ RV (FP & FPS) SEP K.
    unfold Z_MEM_ERROR in Herr. pose proof (@ATOP_lo rc) as ALO.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp - 64)
      by (rewrite unsigned_lit by lia; lia).
    pose proof (munch_refl [(p, p + 120)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned sp - 64).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (bv_unsigned sp - 64) with (bv_unsigned sp + -64) in ST by lia.
    assert (HRd : GzStateP.gz_rd g = true) by (unfold GzStateP.gz_rd; rewrite HR; apply Z.eqb_refl).
    unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8, GzStateP.pick in Hc. rewrite HR, HRd in Hc.
    unfold GZ_READ in Hc.
    split_groups Hc RW_GROUPS.
     
    zstep. zstep. brF_f_by B0 ltac:(clear - B0 RR Rn1; Z.div_mod_to_equations; lia). clear B0.
     
    zstep. zstep. zstep. replace (Z.shiftr p 3 + SHB) with (SV + 0) by (unfold id in ESV; lia).
    shz_rd SZ 0. zstep. zstep. if_false. zstep.
    zstep. zstep. zstep. vsh p 92 SV ESV. shz_rd SZ 11. zstep. zstep. if_false. zstep.
    shz_rd SZ 3. zstep. zstep. if_false.
    zstep. zstep. zstep. zstep. if_false.
    zstep. zstep. zstep. vsh p 88 SV ESV. shz_rd SZ 11. zstep. zstep. if_false. zstep.
    zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. vsh p 72 SV ESV. shz_rd SZ 9. zstep. zstep. if_false. zstep.
    zstep. zstep. zstep. vsh p 68 SV ESV. shz_rd SZ 8. zstep. zstep. if_false. zstep.
    zstep. zstep. zstep. vsh p 76 SV ESV. shz_rd SZ 9. zstep. zstep. if_false. zstep.
    zstep. zstep. zstep. vsh p 112 SV ESV. shz_rd SZ 14. zstep. zstep. if_false. zstep.
     
    zstep. zstep. zstep. vsh p 128 SV ESV. shz_rd SZ 16. zstep. zstep. if_false. zstep. zstep.
    brF_f B0. clear B0.
     
    shz_rd SZ 15. zstep. zstep. if_false.
    zstep. rewrite (sx32_small (gz_err g)) by lia || idtac. zstep. zstep. brF_f B0. clear B0.
    zstep. zstep.
    unfold id in ESV. subst SV.
    replace (bv_unsigned sp + -64) with (bv_unsigned sp - 64) in ST by lia.
    eapply K; [exact MU | exact WM | exact MI | exact ST | exact FR | | exact SZ].
    unfold gzrw_mid_cellsAU. rewrite HR. unfold GZ_READ, LOOK.
    split_goal_at 12%nat; [ join_groups [1; 2; 1; 1; 7]%nat | ].
    split_goal_at 10%nat; [ join_groups [1; 1; 1; 1; 1; 1; 4]%nat | ].
    join_groups [1; 1; 1; 1; 1; 1; 4]%nat.
  Qed.

   
  

   
  Lemma gzrw_from_freeAU : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (x1 x22 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte),
    0 < p -> p + 248 <= 2 ^ 64 -> gz_mode g = GZ_READ ->
    rw_cells psegsAUS m p (gzrw_mid_cellsAU g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp - 64) ->
    rw_cells psegsAUS m (bv_unsigned sp + -64) [C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    lo + 64 <= bv_unsigned sp -> ATOP <= lo -> bv_unsigned sp <= 2 ^ 47 ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    p mod 8 = 0 -> u8ro psegsAUS m (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) -> amem_rng p 248 ->
    gz_fpA RNG p ->
    (p + 248 <= bv_unsigned sp - 64 \/ bv_unsigned sp <= p) ->
    (forall (a1' a2' : word) (m' : mem),
       munch [(p + 16, p + 148)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       stk psegsAUS m' lo (bv_unsigned sp) ->
       rw_cells psegsAUS m' p
         (GzStateP.gz_cells (gz_reset_m g) pa 0 ia oa nx st0 jk hw ef rs fn
            (if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g)) no ao pad1 pad2 zr1 zr2) ->
       evtF psegsAUS RNG Q
         (MS (mkR ra sp gp tp y5 y6 y7 s0 s1 (Z_to_bv 64 0) a1' a2' y13 y14 y15 y16 y17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  y28 y29 y30 y31)
             F (ret_pc ra) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -64)) gp tp y5 y6 y7 (Z_to_bv 64 (p + 120)) (Z_to_bv 64 (p + 128))
               y10 y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 SHB) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 15))
               (Z_to_bv 64 p) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 16)) x22 s7 s8 s9 s10 s11 y28 y29 y30 y31)
          F (Z_to_bv 64 (AddrAUS.f_gzrewind + 484)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until zr2. intros Hp Hp2 HR Hc MI ST FR LO LOA SPHI FSTK FIMG AL SZ RV (FP & FPS) SEP K.
    pose proof (@ATOP_lo rc) as ALO.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -64)) = bv_unsigned sp - 64)
      by (rewrite unsigned_lit by lia; lia).
    pose proof (munch_refl [(p + 16, p + 148)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned sp - 64).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (bv_unsigned sp - 64) with (bv_unsigned sp + -64) in ST by lia.
    unfold gzrw_mid_cellsAU in Hc. unfold LOOK in Hc.
    split_groups Hc RW_GROUPS.
     
    zstep. shz_rd SZ 16. zstep. zstep. if_false. zstep.
     
    shz_rd SZ 15. zstep. zstep. if_false. zstep.
     
    zstep. zstep. zstep. vsh p 16 SV ESV. shz_rd SZ 2. zstep. zstep. if_false. zstep.
     
    zstep. zstep. zstep. vsh p 144 SV ESV. shz_rd SZ 18. zstep. zstep. if_false. zstep. zstep.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned sp). zstep. zstep.
    eapply K; [exact MU | exact WM | exact MI | exact ST |].
    unfold gz_reset_m.
    unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8, GzStateP.pick, GzStateP.gz_rd, GzStateP.gz_next_live,
      GzStateP.gz_has_def.
    unfold GzStateP.gz_next_live, GzStateP.gz_rd, GzStateP.gz_has_def in *.
    cbn [gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_junk gz_how gz_again gz_start gz_eof gz_past
         gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in gz_avail_out gz_next_in gz_next_out gz_strm
         gz_msg gz_in gz_out gz_self gz_path gz_path_blk].
    rewrite ?HR, ?Z.eqb_refl. rewrite ?HR, ?Z.eqb_refl in *. unfold GZ_READ, LOOK, Z_OK in *.
    cbn [Z.ltb Z.eqb Z.compare Pos.compare negb andb].
    split_goal_at 12%nat; [ join_groups [1; 2; 1; 1; 7]%nat | ].
    split_goal_at 10%nat; [ join_groups [1; 1; 1; 1; 1; 1; 4]%nat | ].
    join_groups [1; 1; 1; 1; 1; 1; 4]%nat.
  Qed.
End GzRewindWalkAU.
