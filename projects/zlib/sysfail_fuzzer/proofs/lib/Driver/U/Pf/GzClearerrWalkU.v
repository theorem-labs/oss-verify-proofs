(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate GzClearerrWalkU to the zlib scripted driver library from projects/zlib/checksum_fuzzer/proofs/lib/asan_ca_sound/AsanW/ABytes.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_iface.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import CellBridge.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SysCellsP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqLocalsP.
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
 
Local Ltac br_eq_fs K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K;
      [ exfalso; unfold bv_eqb in K; rewrite ?Z_to_bv_unsigned in K; apply Z.eqb_eq in K;
        unfold bv_wrap, bv_modulus in K; change (2 ^ Z.of_N 64) with 18446744073709551616 in K;
        Z.div_mod_to_equations; lia
      | clear K ]
  end.
Local Ltac br_ne_ts K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K;
      [ clear K
      | exfalso; apply negb_false_iff in K; unfold bv_eqb in K; rewrite ?Z_to_bv_unsigned in K; apply Z.eqb_eq in K;
        unfold bv_wrap, bv_modulus in K; change (2 ^ Z.of_N 64) with 18446744073709551616 in K;
        Z.div_mod_to_equations; lia ]
  end.
Local Ltac br_ne_t K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K;
      [ clear K
      | exfalso; apply negb_false_iff in K; unfold bv_eqb in K; rewrite ?unsigned_lit_wrap in K; apply Z.eqb_eq in K; lia ]
  end.


Definition CL_GROUPS : list nat := [1; 2; 1; 1; 7; 1; 1; 1; 1; 2; 4; 1; 1; 1; 1; 1; 1; 4]%nat.

Local Ltac join_one :=
  lazymatch goal with
  | |- rw_cells ?segs ?m ?A ?cs =>
      first [ match goal with K : rw_cells segs m ?A' ?cs' |- _ =>
                unify cs cs'; apply (rwc_at segs m A' A cs); [lia| exact K] end
            | idtac "JOINFAIL" A cs; fail 1 ]
  end.
Local Ltac split_groups H ns0 :=
  let ns := eval cbv delta [CL_GROUPS] in ns0 in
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
Local Ltac join_groups ns0 :=
  let ns := eval cbv delta [CL_GROUPS] in ns0 in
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
Local Ltac split_goal_at n :=
  lazymatch goal with
  | |- rw_cells ?segs ?m ?A ?cs =>
      change cs with (firstn n cs ++ skipn n cs);
      apply (proj2 (rw_cells_app segs m A (firstn n cs) (skipn n cs))); cbn [firstn skipn]; split;
      [ | cbn [cells_size csize Nat.add];
          repeat match goal with |- context [Z.of_nat ?k] =>
            let v := eval vm_compute in (Z.of_nat k) in change (Z.of_nat k) with v end ]
  end.

 
 
 
Lemma rw_cells_C4C4_C8 : forall m A a b, rw_cells psegsUS m A [C4 a; C4 b] -> exists w, rw_cells psegsUS m A [C8 w].
Proof.
  intros m A a b [[Hwf Hb] Hw].
  exists (Z_to_bv 64 (bytes_le_to_Z (le4 a ++ le4 b))). split; [split; [cbn; tauto|]|].
  - cbn [cells_bytes cbytes] in *. rewrite app_nil_r in *. rewrite le8_Z_to_bv.
    replace 8%nat with (length (le4 a ++ le4 b)) by (rewrite length_app, !length_le4; reflexivity).
    rewrite GzqLocalsP.le_bytes_roundtrip. exact Hb.
  - cbn [cells_size csize Nat.add] in *. exact Hw.
Qed.

Lemma rw_cells_C8zero_C4C4 : forall m A, rw_cells psegsUS m A [C8 (Z_to_bv 64 0)] ->
  rw_cells psegsUS m A [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)].
Proof.
  intros m A [[Hwf Hb] Hw]. split; [split; [cbn; tauto|]|].
  - cbn [cells_bytes cbytes] in *. rewrite app_nil_r in *.
    replace (le4 (Z_to_bv 64 0) ++ le4 (Z_to_bv 64 0)) with (le8 (Z_to_bv 64 0)) by (vm_compute; reflexivity). exact Hb.
  - cbn [cells_size csize Nat.add] in *. exact Hw.
Qed.

 
 
 
Lemma gzc_bad_machine : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  a0 = Z_to_bv 64 p -> 0 < p -> Z.land p 7 = 0 -> p + 248 <= 2^64 -> gz_mode g <> GZ_READ -> gz_mode g <> GZ_WRITE -> -2^31 <= gz_mode g < 2^31 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  (forall a1' a2' : word,
     P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (ret_pc ra) fc None m (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 AddrUS.f_gzclearerr) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Ha0 Hp L7 Hp2 HnR HnW HmR Hc HP.
  subst a0. unfold gz_cells, c4, c8 in Hc. unfold GZ_READ, GZ_WRITE in HnR, HnW.
  split_groups Hc CL_GROUPS.
   
  zstep. bf B0. zstep. zstep. br_f BA. try clear BA. zstep. first [rewrite (sx32_small (gz_mode g)) by lia | idtac].
  zstep. zstep. zstep. br_eq_fs B1.
  zstep. zstep. zstep. br_ne_ts B2.
   
  zstep. apply evt_done. apply HP.
Qed.

 
Definition gzc_after (g : gzst) : gzst := gz_set_errmsg Z_OK GzNoMsg (GzqS.gz_clearerr_eof g).

 
 
 
Lemma gzc_nofree_machine : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  a0 = Z_to_bv 64 p -> 0 < p -> Z.land p 7 = 0 -> p + 248 <= 2^64 -> (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) ->
  (ma = 0 \/ gz_err g = Z_MEM_ERROR) -> 0 <= ma < 2^64 -> -2^31 <= gz_err g < 2^31 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) -> mem_inv psegsUS m ->
  (forall (a1' a2' a3' : word) (m' : mem),
     munch [(p + 88, p + 96); (p + 120, p + 136)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     rw_cells psegsUS m' p (gz_cells (gzc_after g) pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (ret_pc ra) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 AddrUS.f_gzclearerr) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Ha0 Hp L7 Hp2 Hmode Hcase Hma Her Hc MI HP.
  subst a0.
  pose proof (munch_refl [(p + 88, p + 96); (p + 120, p + 136)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  destruct Hmode as [HR|HW].
  -  
    assert (HRd : gz_rd g = true) by (unfold gz_rd; rewrite HR; apply Z.eqb_refl).
    unfold gz_cells, c4, c8, pick in Hc. rewrite HR, HRd in Hc. unfold GZ_READ in Hc.
    split_groups Hc CL_GROUPS.
    lazymatch goal with K : rw_cells _ _ (p + 88) [C4 _; C4 _] |- _ =>
      destruct (rw_cells_C4C4_C8 _ _ _ _ K) as (w8 & KEP); clear K end.
     
    zstep. bf B0. zstep. zstep. br_f BA. try clear BA. zstep. zstep. zstep. zstep. brc. zstep. zstep. zstep. brc.
     
    zstep. zstep. zstep.
    destruct (Z.eq_dec ma 0) as [M0|M0].
    +  
      subst ma. brc. zstep. zstep. apply evt_done. eapply HP; [exact MU| exact WM| exact MI|].
      pose proof (rw_cells_C8zero_C4C4 _ _ KEP) as KEP2. clear KEP.
      unfold gzc_after, GzqS.gz_clearerr_eof. rewrite HR, Z.eqb_refl. cbv iota.
      unfold gz_cells, c4, c8, pick, gz_rd, gz_next_live, gz_has_def.
      unfold gz_next_live, gz_rd, gz_has_def in *.
      cbn [gz_set_errmsg gz_set_err gz_set_msg gz_set_eof gz_set_past gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want
           gz_direct gz_junk gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err
           gz_avail_in gz_avail_out gz_next_in gz_next_out gz_strm gz_msg gz_in gz_out gz_self gz_path gz_path_blk].
      rewrite ?HR, ?Z.eqb_refl. rewrite ?HR, ?Z.eqb_refl in *. unfold GZ_READ in *. cbn [Z.ltb Z.eqb Z.compare Pos.compare negb andb].
      split_goal_at 12%nat.
      * join_groups [1; 2; 1; 1; 7]%nat.
      * split_goal_at 10%nat.
        -- join_groups [1; 1; 1; 1; 2; 4]%nat.
        -- join_groups [1; 1; 1; 1; 1; 1; 4]%nat.
    +  
      destruct Hcase as [E|E]; [contradiction|]. rewrite E in *. unfold Z_MEM_ERROR in *.
      bf B1. zstep. zstep. zstep. brc. zstep. zstep. zstep. apply evt_done. eapply HP; [exact MU| exact WM| exact MI|].
      pose proof (rw_cells_C8zero_C4C4 _ _ KEP) as KEP2. clear KEP.
      unfold gzc_after, GzqS.gz_clearerr_eof. rewrite HR, Z.eqb_refl. cbv iota.
      unfold gz_cells, c4, c8, pick, gz_rd, gz_next_live, gz_has_def.
      unfold gz_next_live, gz_rd, gz_has_def in *.
      cbn [gz_set_errmsg gz_set_err gz_set_msg gz_set_eof gz_set_past gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want
           gz_direct gz_junk gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err
           gz_avail_in gz_avail_out gz_next_in gz_next_out gz_strm gz_msg gz_in gz_out gz_self gz_path gz_path_blk].
      rewrite ?HR, ?Z.eqb_refl. rewrite ?HR, ?Z.eqb_refl in *. unfold GZ_READ in *. cbn [Z.ltb Z.eqb Z.compare Pos.compare negb andb].
      split_goal_at 12%nat.
      * join_groups [1; 2; 1; 1; 7]%nat.
      * split_goal_at 10%nat.
        -- join_groups [1; 1; 1; 1; 2; 4]%nat.
        -- join_groups [1; 1; 1; 1; 1; 1; 4]%nat.
  -  
    assert (HRd : gz_rd g = false) by (unfold gz_rd; rewrite HW; reflexivity).
    unfold gz_cells, c4, c8, pick in Hc. rewrite HW, HRd in Hc. unfold GZ_WRITE in Hc.
    split_groups Hc CL_GROUPS.
     
    zstep. bf B0. zstep. zstep. br_f BA. try clear BA. zstep. zstep. zstep. zstep. brc. zstep. zstep.
    destruct (Z.eq_dec ma 0) as [M0|M0].
    + subst ma. brc. zstep. zstep. apply evt_done. eapply HP; [exact MU| exact WM| exact MI|].
      unfold gzc_after, GzqS.gz_clearerr_eof. rewrite HW. unfold GZ_WRITE, GZ_READ. cbn [Z.eqb Pos.eqb]. cbv iota.
      unfold gz_cells, c4, c8, pick, gz_rd, gz_next_live, gz_has_def.
      unfold gz_next_live, gz_rd, gz_has_def in *.
      cbn [gz_set_errmsg gz_set_err gz_set_msg gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want
           gz_direct gz_junk gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err
           gz_avail_in gz_avail_out gz_next_in gz_next_out gz_strm gz_msg gz_in gz_out gz_self gz_path gz_path_blk].
      rewrite ?HW. rewrite ?HW in *. unfold GZ_WRITE, GZ_READ in *. cbn [Z.ltb Z.eqb Z.compare Pos.compare Pos.eqb negb andb].
      split_goal_at 12%nat.
      * join_groups [1; 2; 1; 1; 7]%nat.
      * split_goal_at 10%nat.
        -- join_groups [1; 1; 1; 1; 2; 4]%nat.
        -- join_groups [1; 1; 1; 1; 1; 1; 4]%nat.
    + destruct Hcase as [E|E]; [contradiction|]. rewrite E in *. unfold Z_MEM_ERROR in *.
      bf B1. zstep. zstep. zstep. brc. zstep. zstep. zstep. apply evt_done. eapply HP; [exact MU| exact WM| exact MI|].
      unfold gzc_after, GzqS.gz_clearerr_eof. rewrite HW. unfold GZ_WRITE, GZ_READ. cbn [Z.eqb Pos.eqb]. cbv iota.
      unfold gz_cells, c4, c8, pick, gz_rd, gz_next_live, gz_has_def.
      unfold gz_next_live, gz_rd, gz_has_def in *.
      cbn [gz_set_errmsg gz_set_err gz_set_msg gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want
           gz_direct gz_junk gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err
           gz_avail_in gz_avail_out gz_next_in gz_next_out gz_strm gz_msg gz_in gz_out gz_self gz_path gz_path_blk].
      rewrite ?HW. rewrite ?HW in *. unfold GZ_WRITE, GZ_READ in *. cbn [Z.ltb Z.eqb Z.compare Pos.compare Pos.eqb negb andb].
      split_goal_at 12%nat.
      * join_groups [1; 2; 1; 1; 7]%nat.
      * split_goal_at 10%nat.
        -- join_groups [1; 1; 1; 1; 2; 4]%nat.
        -- join_groups [1; 1; 1; 1; 1; 1; 4]%nat.
Qed.

 
 
 
Lemma gzc_entry_to_free : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (lo : Z) (P : machine_state -> Prop),
  a0 = Z_to_bv 64 p -> 0 < p -> Z.land p 7 = 0 -> p + 248 <= 2^64 -> (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) ->
  0 < ma < 2^64 -> gz_err g <> Z_MEM_ERROR -> -2^31 <= gz_err g < 2^31 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) -> mem_inv psegsUS m ->
  stk psegsUS m lo (bv_unsigned sp) -> 0 <= lo -> lo + 16 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 ->
  bv_unsigned sp mod 16 = 0 -> p + 248 <= bv_unsigned sp - 16 ->
  (forall (a2' a3' : word) (m2 : mem),
     munch [(bv_unsigned sp - 16, bv_unsigned sp); (p + 88, p + 96); (p + 120, p + 136)] m m2 -> wmono psegsUS m m2 ->
     mem_inv psegsUS m2 -> stk psegsUS m2 lo (bv_unsigned sp - 16) -> rw_cells psegsUS m2 (bv_unsigned sp + -16) [C8 s0; C8 ra] ->
     rw_cells psegsUS m2 p (gz_cells (GzqS.gz_clearerr_eof g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzclearerr + 88)) (Z_to_bv 64 (bv_unsigned sp + -16)) gp tp t0 t1 t2 (Z_to_bv 64 p) s1
                (Z_to_bv 64 ma) (Z_to_bv 64 ma) a2' a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 RMalloc_iface.RFREE_SYM) fc None m2 (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 AddrUS.f_gzclearerr) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Ha0 Hp L7 Hp2 Hmode Hma Herr Her Hc MI ST LO0 LOSP SPHI SP16 PSP HP.
  subst a0. unfold Z_MEM_ERROR in Herr.
  pose proof (munch_refl [(bv_unsigned sp - 16, bv_unsigned sp); (p + 88, p + 96); (p + 120, p + 136)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  destruct Hmode as [HR|HW].
  - assert (HRd : gz_rd g = true) by (unfold gz_rd; rewrite HR; apply Z.eqb_refl).
    unfold gz_cells, c4, c8, pick in Hc. rewrite HR, HRd in Hc. unfold GZ_READ in Hc.
    split_groups Hc CL_GROUPS.
    lazymatch goal with K : rw_cells _ _ (p + 88) [C4 _; C4 _] |- _ =>
      destruct (rw_cells_C4C4_C8 _ _ _ _ K) as (w8 & KEP); clear K end.
    zstep. bf B0. zstep. zstep. br_f BA. try clear BA. zstep. zstep. zstep. zstep. brc. zstep. zstep. zstep. brc.
     
    zstep. zstep. zstep. bf B1. zstep. first [rewrite (sx32_small (gz_err g)) by lia | idtac].
    zstep. zstep. br_eq_fs B2.
     
    zstep. carve_frame 16%nat ST. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. eapply HP; [exact MU| exact WM| exact MI| exact ST| exact FR|].
    pose proof (rw_cells_C8zero_C4C4 _ _ KEP) as KEP2. clear KEP.
    unfold GzqS.gz_clearerr_eof. rewrite HR, Z.eqb_refl. cbv iota.
    unfold gz_cells, c4, c8, pick, gz_rd, gz_next_live, gz_has_def.
    unfold gz_next_live, gz_rd, gz_has_def in *.
    cbn [gz_set_eof gz_set_past gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want
         gz_direct gz_junk gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err
         gz_avail_in gz_avail_out gz_next_in gz_next_out gz_strm gz_msg gz_in gz_out gz_self gz_path gz_path_blk].
    rewrite ?HR, ?Z.eqb_refl. rewrite ?HR, ?Z.eqb_refl in *. unfold GZ_READ in *. cbn [Z.ltb Z.eqb Z.compare Pos.compare negb andb].
    split_goal_at 12%nat.
    + join_groups [1; 2; 1; 1; 7]%nat.
    + split_goal_at 10%nat.
      * join_groups [1; 1; 1; 1; 2; 4]%nat.
      * join_groups [1; 1; 1; 1; 1; 1; 4]%nat.
  - assert (HRd : gz_rd g = false) by (unfold gz_rd; rewrite HW; reflexivity).
    unfold gz_cells, c4, c8, pick in Hc. rewrite HW, HRd in Hc. unfold GZ_WRITE in Hc.
    split_groups Hc CL_GROUPS.
    zstep. bf B0. zstep. zstep. br_f BA. try clear BA. zstep. zstep. zstep. zstep. brc.
    zstep. zstep. bf B1. zstep. first [rewrite (sx32_small (gz_err g)) by lia | idtac].
    zstep. zstep. br_eq_fs B2.
    zstep. carve_frame 16%nat ST. zstep. zstep. zstep. zstep. zstep.
    apply evt_done. eapply HP; [exact MU| exact WM| exact MI| exact ST| exact FR|].
    unfold GzqS.gz_clearerr_eof. rewrite HW. unfold GZ_WRITE, GZ_READ. cbn [Z.eqb Pos.eqb]. cbv iota.
    unfold gz_cells, c4, c8, pick, gz_rd, gz_next_live, gz_has_def.
    unfold gz_next_live, gz_rd, gz_has_def in *.
    rewrite ?HW. rewrite ?HW in *. unfold GZ_WRITE, GZ_READ in *. cbn [Z.ltb Z.eqb Z.compare Pos.compare Pos.eqb negb andb].
    split_goal_at 12%nat.
    + join_groups [1; 2; 1; 1; 7]%nat.
    + split_goal_at 10%nat.
      * join_groups [1; 1; 1; 1; 2; 4]%nat.
      * join_groups [1; 1; 1; 1; 1; 1; 4]%nat.
Qed.

 


 
Lemma gzc_from_free : forall (sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (ra0 s00 : word) (lo : Z) (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^64 -> (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) ->
  rw_cells psegsUS m p (gz_cells (GzqS.gz_clearerr_eof g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  mem_inv psegsUS m -> stk psegsUS m lo (bv_unsigned sp - 16) -> rw_cells psegsUS m (bv_unsigned sp + -16) [C8 s00; C8 ra0] ->
  0 <= lo -> lo + 16 <= bv_unsigned sp -> bv_unsigned sp <= 2^47 -> bv_unsigned sp mod 16 = 0 ->
  p + 248 <= bv_unsigned sp - 16 ->
  (forall (m' : mem),
     munch [(p + 88, p + 96); (p + 120, p + 136)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (bv_unsigned sp) ->
     rw_cells psegsUS m' p (gz_cells (gzc_after g) pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR ra0 sp gp tp t0 t1 t2 s00 s1 (Z_to_bv 64 p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (ret_pc ra0) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS P (MS (mkR (Z_to_bv 64 (AddrUS.f_gzclearerr + 88)) (Z_to_bv 64 (bv_unsigned sp + -16)) gp tp t0 t1 t2
                        (Z_to_bv 64 p) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 (AddrUS.f_gzclearerr + 88)) fc None m (seg_rom psegsUS)).
Proof.
  intros until P. intros Hp Hp2 Hmode Hc MI ST FR LO0 LOSP SPHI SP16 PSP HP.
  assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -16)) = bv_unsigned sp - 16) by (rewrite unsigned_lit by lia; lia).
  pose proof (munch_refl [(p + 88, p + 96); (p + 120, p + 136)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  destruct Hmode as [HR|HW].
  - unfold GzqS.gz_clearerr_eof in Hc. rewrite HR, Z.eqb_refl in Hc. cbv iota in Hc.
    unfold gz_cells, c4, c8, pick, gz_rd, gz_next_live, gz_has_def in Hc.
    cbn [gz_set_eof gz_set_past gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want
         gz_direct gz_junk gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err
         gz_avail_in gz_avail_out gz_next_in gz_next_out gz_strm gz_msg gz_in gz_out gz_self gz_path gz_path_blk] in Hc.
    rewrite ?HR, ?Z.eqb_refl in Hc. unfold GZ_READ in Hc. cbn [Z.ltb Z.eqb Z.compare Pos.compare negb andb] in Hc.
    split_groups Hc CL_GROUPS.
     
    zstep. zstep. zstep. zstep.
    release_frame FR ST (bv_unsigned sp).
     
    zstep. zstep. zstep. apply evt_done. eapply HP; [exact MU| exact WM| exact MI| exact ST|].
    unfold gzc_after, GzqS.gz_clearerr_eof. rewrite HR, Z.eqb_refl. cbv iota.
    unfold gz_cells, c4, c8, pick, gz_rd, gz_next_live, gz_has_def.
    cbn [gz_set_errmsg gz_set_err gz_set_msg gz_set_eof gz_set_past gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want
         gz_direct gz_junk gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err
         gz_avail_in gz_avail_out gz_next_in gz_next_out gz_strm gz_msg gz_in gz_out gz_self gz_path gz_path_blk].
    rewrite ?HR, ?Z.eqb_refl. unfold GZ_READ. cbn [Z.ltb Z.eqb Z.compare Pos.compare negb andb].
    split_goal_at 12%nat.
    + join_groups [1; 2; 1; 1; 7]%nat.
    + split_goal_at 10%nat.
      * join_groups [1; 1; 1; 1; 2; 4]%nat.
      * join_groups [1; 1; 1; 1; 1; 1; 4]%nat.
  - unfold GzqS.gz_clearerr_eof in Hc. rewrite HW in Hc. unfold GZ_WRITE, GZ_READ in Hc. cbn [Z.eqb Pos.eqb] in Hc.
    cbv iota in Hc.
    unfold gz_cells, c4, c8, pick, gz_rd, gz_next_live, gz_has_def in Hc.
    rewrite ?HW in Hc. unfold GZ_WRITE, GZ_READ in Hc. cbn [Z.ltb Z.eqb Z.compare Pos.compare Pos.eqb negb andb] in Hc.
    split_groups Hc CL_GROUPS.
    zstep. zstep. zstep. zstep.
    release_frame FR ST (bv_unsigned sp).
    zstep. zstep. zstep. apply evt_done. eapply HP; [exact MU| exact WM| exact MI| exact ST|].
    unfold gzc_after, GzqS.gz_clearerr_eof. rewrite HW. unfold GZ_WRITE, GZ_READ. cbn [Z.eqb Pos.eqb]. cbv iota.
    unfold gz_cells, c4, c8, pick, gz_rd, gz_next_live, gz_has_def.
    cbn [gz_set_errmsg gz_set_err gz_set_msg gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want
         gz_direct gz_junk gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err
         gz_avail_in gz_avail_out gz_next_in gz_next_out gz_strm gz_msg gz_in gz_out gz_self gz_path gz_path_blk].
    rewrite ?HW. unfold GZ_WRITE, GZ_READ. cbn [Z.ltb Z.eqb Z.compare Pos.compare Pos.eqb negb andb].
    split_goal_at 12%nat.
    + join_groups [1; 2; 1; 1; 7]%nat.
    + split_goal_at 10%nat.
      * join_groups [1; 1; 1; 1; 2; 4]%nat.
      * join_groups [1; 1; 1; 1; 1; 1; 4]%nat.
Qed.
