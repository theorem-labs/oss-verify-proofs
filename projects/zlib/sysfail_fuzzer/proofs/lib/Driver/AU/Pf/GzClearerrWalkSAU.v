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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqS.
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



Definition CL_GROUPS : list nat := [1; 2; 1; 1; 7; 1; 1; 1; 1; 1; 1; 4; 1; 1; 1; 1; 1; 1; 4]%nat.

Local Ltac join_one :=
  lazymatch goal with
  | |- rw_cells ?segs ?m ?A ?cs =>
      first [ match goal with K : rw_cells segs m ?A' ?cs' |- _ =>
                unify cs cs'; apply (rwc_atA segs m A' A cs); [lia| exact K] end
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
  let ns := eval cbv delta [CL_GROUPS] in ns0 in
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

 
Definition gzc_afterAU (g : gzst) : gzst := gz_set_errmsg Z_OK GzNoMsg (GzqS.gz_clearerr_eof g).

 
Local Lemma land7_mod8U : forall p, 0 <= p -> p mod 8 = 0 -> Z.land p 7 = 0.
Proof. intros p H0 H8. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. exact H8. Qed.

Section GzClearerrWalkSAU.
  Context {rc : runConstT}.

   
   
   
  Lemma gzc_bad_machineAU : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte),
    a0 = Z_to_bv 64 p -> 0 < p -> p + 248 <= 2 ^ 64 ->
    gz_mode g <> GZ_READ -> gz_mode g <> GZ_WRITE -> - 2 ^ 31 <= gz_mode g < 2 ^ 31 ->
    rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp) -> lo + 48 <= bv_unsigned sp -> ATOP <= lo ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    shbase_ok psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= p) ->
    (forall (a1' a2' : word) (m' : mem),
       munch [(bv_unsigned sp - 48, bv_unsigned sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       stk psegsAUS m' lo (bv_unsigned sp) ->
       evtF psegsAUS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzclearerr) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until zr2. intros Ha0 Hp Hp2 HnR HnW HmR Hc MI ST LO LOA FSTK FIMG (GOT & SHV) (AL & SZ & RV) (FP & FPS) SEP K.
    subst a0. pose proof (@ATOP_lo rc) as ALO. pose proof ST as (LO0 & SPH & _).
    pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    unfold A_SHGOT, A_SHVAR in GOT, SHV.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned sp - 48).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    assert (L7 : Z.land p 7 = 0) by (apply land7_mod8U; lia).
    unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8 in Hc. unfold GZ_READ, GZ_WRITE in HnR, HnW.
     
    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. brF_f B0. clear B0.
      zstep. zstep. brF_f B0. clear B0.
    split_groups Hc CL_GROUPS.
    zstep. zstep. zstep.
     
    zstep. zstep. zstep. vsh p 24 SV ESV. shz_rd SZ 3. zstep. zstep. if_false.
     
    zstep. rewrite (sx32_small (gz_mode g)) by lia || idtac.
    zstep. zstep. zstep. brF_f B0. clear B0.
    zstep. zstep. zstep. brF_t B0. clear B0.
     
    zstep. zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned sp). zstep. zstep.
    eapply K; [exact MU | exact WM | exact MI | exact ST].
  Qed.

   
   
   
   
  Local Ltac gzc_cells_done :=
    cbn [gz_set_errmsg gz_set_err gz_set_msg gz_set_eof gz_set_past gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want
         gz_direct gz_junk gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err
         gz_avail_in gz_avail_out gz_next_in gz_next_out gz_strm gz_msg gz_in gz_out gz_self gz_path gz_path_blk];
    split_goal_at 12%nat;
    [ join_groups [1; 2; 1; 1; 7]%nat
    | split_goal_at 10%nat;
      [ join_groups [1; 1; 1; 1; 1; 1; 4]%nat
      | join_groups [1; 1; 1; 1; 1; 1; 4]%nat ] ].

  Lemma gzc_nofree_rd0A : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte),
    a0 = Z_to_bv 64 p -> 0 < p -> p + 248 <= 2 ^ 64 -> gz_mode g = GZ_READ ->
    ma = 0 -> 0 <= ma < 2 ^ 64 -> - 2 ^ 31 <= gz_err g < 2 ^ 31 ->
    rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp) -> lo + 48 <= bv_unsigned sp -> ATOP <= lo ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    shbase_ok psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= p) ->
    (forall (a0' a1' a2' : word) (m' : mem),
       munch [(bv_unsigned sp - 48, bv_unsigned sp); (p + 88, p + 96); (p + 120, p + 136)] m m' ->
       wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo (bv_unsigned sp) ->
       rw_cells psegsAUS m' p
         (GzStateP.gz_cells (gzc_afterAU g) pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       evtF psegsAUS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzclearerr) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until zr2. intros Ha0 Hp Hp2 HR M0 Hma Her Hc MI ST LO LOA FSTK FIMG (GOT & SHV) (AL & SZ & RV)
      (FP & FPS) SEP K.
    subst a0. pose proof (@ATOP_lo rc) as ALO. pose proof ST as (LO0 & SPH & _).
    pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (p + 88, p + 96); (p + 120, p + 136)] m) as MU.
    pose proof (wmono_refl psegsAUS m) as WM.
    unfold A_SHGOT, A_SHVAR in GOT, SHV.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned sp - 48).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
     
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    assert (L7 : Z.land p 7 = 0) by (apply land7_mod8U; lia).
    assert (HRd : GzStateP.gz_rd g = true) by (unfold GzStateP.gz_rd; rewrite HR; apply Z.eqb_refl).
    unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8, GzStateP.pick in Hc. rewrite HR, HRd in Hc.
    unfold GZ_READ in Hc.
     
    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. brF_f B0. clear B0.
      zstep. zstep. brF_f B0. clear B0.
    split_groups Hc CL_GROUPS.
    zstep. zstep. zstep.
     
    zstep. zstep. zstep. vsh p 24 SV ESV. shz_rd SZ 3. zstep. zstep. if_false.
     
    zstep. zstep. zstep. zstep. if_false. zstep. zstep. zstep. if_false.
     
    zstep. zstep. zstep. vsh p 88 SV ESV. shz_rd SZ 11. zstep. zstep. if_false.
    clear GOT SHV. zstep.
     
    zstep. zstep. zstep. vsh p 92 SV ESV. shz_rd SZ 11. zstep. zstep. if_false. zstep.
     
    zstep. zstep. zstep. vsh p 128 SV ESV. shz_rd SZ 16. zstep. zstep. if_false. zstep. zstep. zstep.
       
      subst ma. if_true.
      zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15. zstep. zstep. if_false. zstep.
      zstep. zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned sp). zstep. zstep.
      eapply K; [exact MU | exact WM | exact MI | exact ST |].
      unfold gzc_afterAU, GzqS.gz_clearerr_eof. rewrite HR, Z.eqb_refl. cbv iota.
      unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8, GzStateP.pick, GzStateP.gz_rd, GzStateP.gz_next_live,
        GzStateP.gz_has_def.
      unfold GzStateP.gz_next_live, GzStateP.gz_rd, GzStateP.gz_has_def in *.
      cbn [gz_set_errmsg gz_set_err gz_set_msg gz_set_eof gz_set_past gz_mode].
      rewrite ?HR, ?Z.eqb_refl. rewrite ?HR, ?Z.eqb_refl in *. unfold GZ_READ in *.
      cbn [Z.ltb Z.eqb Z.compare Pos.compare negb andb].
      gzc_cells_done.
  Qed.

  Lemma gzc_nofree_rdmAU : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte),
    a0 = Z_to_bv 64 p -> 0 < p -> p + 248 <= 2 ^ 64 -> gz_mode g = GZ_READ ->
    ma <> 0 -> gz_err g = Z_MEM_ERROR -> 0 <= ma < 2 ^ 64 -> - 2 ^ 31 <= gz_err g < 2 ^ 31 ->
    rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp) -> lo + 48 <= bv_unsigned sp -> ATOP <= lo ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    shbase_ok psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= p) ->
    (forall (a0' a1' a2' : word) (m' : mem),
       munch [(bv_unsigned sp - 48, bv_unsigned sp); (p + 88, p + 96); (p + 120, p + 136)] m m' ->
       wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo (bv_unsigned sp) ->
       rw_cells psegsAUS m' p
         (GzStateP.gz_cells (gzc_afterAU g) pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       evtF psegsAUS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzclearerr) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until zr2. intros Ha0 Hp Hp2 HR M0 E Hma Her Hc MI ST LO LOA FSTK FIMG (GOT & SHV) (AL & SZ & RV)
      (FP & FPS) SEP K.
    subst a0. pose proof (@ATOP_lo rc) as ALO. pose proof ST as (LO0 & SPH & _).
    pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (p + 88, p + 96); (p + 120, p + 136)] m) as MU.
    pose proof (wmono_refl psegsAUS m) as WM.
    unfold A_SHGOT, A_SHVAR in GOT, SHV.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned sp - 48).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
     
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    assert (L7 : Z.land p 7 = 0) by (apply land7_mod8U; lia).
    assert (HRd : GzStateP.gz_rd g = true) by (unfold GzStateP.gz_rd; rewrite HR; apply Z.eqb_refl).
    unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8, GzStateP.pick in Hc. rewrite HR, HRd in Hc.
    unfold GZ_READ in Hc.
     
    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. brF_f B0. clear B0.
      zstep. zstep. brF_f B0. clear B0.
    split_groups Hc CL_GROUPS.
    zstep. zstep. zstep.
     
    zstep. zstep. zstep. vsh p 24 SV ESV. shz_rd SZ 3. zstep. zstep. if_false.
     
    zstep. zstep. zstep. zstep. if_false. zstep. zstep. zstep. if_false.
     
    zstep. zstep. zstep. vsh p 88 SV ESV. shz_rd SZ 11. zstep. zstep. if_false.
    clear GOT SHV. zstep.
     
    zstep. zstep. zstep. vsh p 92 SV ESV. shz_rd SZ 11. zstep. zstep. if_false. zstep.
     
    zstep. zstep. zstep. vsh p 128 SV ESV. shz_rd SZ 16. zstep. zstep. if_false. zstep. zstep. zstep.
      

      rewrite E in *. unfold Z_MEM_ERROR in *.
      brF_f B0. clear B0.
      zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15. zstep. zstep. if_false.
      zstep. zstep. zstep. if_true.
      zstep. zstep. if_false. zstep.
      zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15. zstep. zstep. if_false. zstep.
      zstep. zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned sp). zstep. zstep.
      eapply K; [exact MU | exact WM | exact MI | exact ST |].
      unfold gzc_afterAU, GzqS.gz_clearerr_eof. rewrite HR, Z.eqb_refl. cbv iota.
      unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8, GzStateP.pick, GzStateP.gz_rd, GzStateP.gz_next_live,
        GzStateP.gz_has_def.
      unfold GzStateP.gz_next_live, GzStateP.gz_rd, GzStateP.gz_has_def in *.
      cbn [gz_set_errmsg gz_set_err gz_set_msg gz_set_eof gz_set_past gz_mode].
      rewrite ?HR, ?Z.eqb_refl. rewrite ?HR, ?Z.eqb_refl in *. unfold GZ_READ in *.
      cbn [Z.ltb Z.eqb Z.compare Pos.compare negb andb].
      gzc_cells_done.
  Qed.

  Lemma gzc_nofree_wr0A : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte),
    a0 = Z_to_bv 64 p -> 0 < p -> p + 248 <= 2 ^ 64 -> gz_mode g = GZ_WRITE ->
    ma = 0 -> 0 <= ma < 2 ^ 64 -> - 2 ^ 31 <= gz_err g < 2 ^ 31 ->
    rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp) -> lo + 48 <= bv_unsigned sp -> ATOP <= lo ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    shbase_ok psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= p) ->
    (forall (a0' a1' a2' : word) (m' : mem),
       munch [(bv_unsigned sp - 48, bv_unsigned sp); (p + 88, p + 96); (p + 120, p + 136)] m m' ->
       wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo (bv_unsigned sp) ->
       rw_cells psegsAUS m' p
         (GzStateP.gz_cells (gzc_afterAU g) pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       evtF psegsAUS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzclearerr) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until zr2. intros Ha0 Hp Hp2 HW M0 Hma Her Hc MI ST LO LOA FSTK FIMG (GOT & SHV) (AL & SZ & RV)
      (FP & FPS) SEP K.
    subst a0. pose proof (@ATOP_lo rc) as ALO. pose proof ST as (LO0 & SPH & _).
    pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (p + 88, p + 96); (p + 120, p + 136)] m) as MU.
    pose proof (wmono_refl psegsAUS m) as WM.
    unfold A_SHGOT, A_SHVAR in GOT, SHV.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned sp - 48).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
     
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    assert (L7 : Z.land p 7 = 0) by (apply land7_mod8U; lia).
    assert (HRd : GzStateP.gz_rd g = false) by (unfold GzStateP.gz_rd; rewrite HW; reflexivity).
    unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8, GzStateP.pick in Hc. rewrite HW, HRd in Hc.
    unfold GZ_WRITE in Hc.
    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. brF_f B0. clear B0.
      zstep. zstep. brF_f B0. clear B0.
    split_groups Hc CL_GROUPS.
    zstep. zstep. zstep.
    zstep. zstep. zstep. vsh p 24 SV ESV. shz_rd SZ 3. zstep. zstep. if_false.
     
    zstep. zstep. zstep. zstep. if_true.
    clear GOT SHV.
    zstep. zstep. zstep. vsh p 128 SV ESV. shz_rd SZ 16. zstep. zstep. if_false. zstep. zstep. zstep.
      subst ma. if_true.
      zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15. zstep. zstep. if_false. zstep.
      zstep. zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned sp). zstep. zstep.
      eapply K; [exact MU | exact WM | exact MI | exact ST |].
      unfold gzc_afterAU, GzqS.gz_clearerr_eof. rewrite HW. unfold GZ_WRITE, GZ_READ. cbn [Z.eqb Pos.eqb]. cbv iota.
      unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8, GzStateP.pick, GzStateP.gz_rd, GzStateP.gz_next_live,
        GzStateP.gz_has_def.
      unfold GzStateP.gz_next_live, GzStateP.gz_rd, GzStateP.gz_has_def in *.
      cbn [gz_set_errmsg gz_set_err gz_set_msg gz_mode].
      rewrite ?HW. rewrite ?HW in *. unfold GZ_WRITE, GZ_READ in *.
      cbn [Z.ltb Z.eqb Z.compare Pos.compare Pos.eqb negb andb].
      gzc_cells_done.
  Qed.

  Lemma gzc_nofree_wrmAU : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte),
    a0 = Z_to_bv 64 p -> 0 < p -> p + 248 <= 2 ^ 64 -> gz_mode g = GZ_WRITE ->
    ma <> 0 -> gz_err g = Z_MEM_ERROR -> 0 <= ma < 2 ^ 64 -> - 2 ^ 31 <= gz_err g < 2 ^ 31 ->
    rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp) -> lo + 48 <= bv_unsigned sp -> ATOP <= lo ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    shbase_ok psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= p) ->
    (forall (a0' a1' a2' : word) (m' : mem),
       munch [(bv_unsigned sp - 48, bv_unsigned sp); (p + 88, p + 96); (p + 120, p + 136)] m m' ->
       wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo (bv_unsigned sp) ->
       rw_cells psegsAUS m' p
         (GzStateP.gz_cells (gzc_afterAU g) pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       evtF psegsAUS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzclearerr) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until zr2. intros Ha0 Hp Hp2 HW M0 E Hma Her Hc MI ST LO LOA FSTK FIMG (GOT & SHV) (AL & SZ & RV)
      (FP & FPS) SEP K.
    subst a0. pose proof (@ATOP_lo rc) as ALO. pose proof ST as (LO0 & SPH & _).
    pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (p + 88, p + 96); (p + 120, p + 136)] m) as MU.
    pose proof (wmono_refl psegsAUS m) as WM.
    unfold A_SHGOT, A_SHVAR in GOT, SHV.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned sp - 48).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
     
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    assert (L7 : Z.land p 7 = 0) by (apply land7_mod8U; lia).
    assert (HRd : GzStateP.gz_rd g = false) by (unfold GzStateP.gz_rd; rewrite HW; reflexivity).
    unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8, GzStateP.pick in Hc. rewrite HW, HRd in Hc.
    unfold GZ_WRITE in Hc.
    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. brF_f B0. clear B0.
      zstep. zstep. brF_f B0. clear B0.
    split_groups Hc CL_GROUPS.
    zstep. zstep. zstep.
    zstep. zstep. zstep. vsh p 24 SV ESV. shz_rd SZ 3. zstep. zstep. if_false.
     
    zstep. zstep. zstep. zstep. if_true.
    clear GOT SHV.
    zstep. zstep. zstep. vsh p 128 SV ESV. shz_rd SZ 16. zstep. zstep. if_false. zstep. zstep. zstep.
      rewrite E in *. unfold Z_MEM_ERROR in *.
      brF_f B0. clear B0.
      zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15. zstep. zstep. if_false.
      zstep. zstep. zstep. if_true.
      zstep. zstep. if_false. zstep.
      zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15. zstep. zstep. if_false. zstep.
      zstep. zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned sp). zstep. zstep.
      eapply K; [exact MU | exact WM | exact MI | exact ST |].
      unfold gzc_afterAU, GzqS.gz_clearerr_eof. rewrite HW. unfold GZ_WRITE, GZ_READ. cbn [Z.eqb Pos.eqb]. cbv iota.
      unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8, GzStateP.pick, GzStateP.gz_rd, GzStateP.gz_next_live,
        GzStateP.gz_has_def.
      unfold GzStateP.gz_next_live, GzStateP.gz_rd, GzStateP.gz_has_def in *.
      cbn [gz_set_errmsg gz_set_err gz_set_msg gz_mode].
      rewrite ?HW. rewrite ?HW in *. unfold GZ_WRITE, GZ_READ in *.
      cbn [Z.ltb Z.eqb Z.compare Pos.compare Pos.eqb negb andb].
      gzc_cells_done.
  Qed.

  Lemma gzc_nofree_machineAU : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte),
    a0 = Z_to_bv 64 p -> 0 < p -> p + 248 <= 2 ^ 64 -> (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) ->
    (ma = 0 \/ gz_err g = Z_MEM_ERROR) -> 0 <= ma < 2 ^ 64 -> - 2 ^ 31 <= gz_err g < 2 ^ 31 ->
    rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp) -> lo + 48 <= bv_unsigned sp -> ATOP <= lo ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    shbase_ok psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= p) ->
    (forall (a0' a1' a2' : word) (m' : mem),
       munch [(bv_unsigned sp - 48, bv_unsigned sp); (p + 88, p + 96); (p + 120, p + 136)] m m' ->
       wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo (bv_unsigned sp) ->
       rw_cells psegsAUS m' p
         (GzStateP.gz_cells (gzc_afterAU g) pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       evtF psegsAUS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzclearerr) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until zr2. intros Ha0 Hp Hp2 Hmode Hcase Hma Her Hc MI ST LO LOA FSTK FIMG SB BL FPA SEP K.
    destruct Hmode as [HR|HW]; destruct (Z.eq_dec ma 0) as [M0|M0].
    - eapply gzc_nofree_rd0A; eassumption.
    - eapply gzc_nofree_rdmAU; try eassumption. destruct Hcase as [E|E]; [contradiction | exact E].
    - eapply gzc_nofree_wr0A; eassumption.
    - eapply gzc_nofree_wrmAU; try eassumption. destruct Hcase as [E|E]; [contradiction | exact E].
  Qed.

   
  

   
  Lemma gzc_entry_to_free_rdAU : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte),
    a0 = Z_to_bv 64 p -> 0 < p -> p + 248 <= 2 ^ 64 -> gz_mode g = GZ_READ ->
    0 < ma < 2 ^ 64 -> gz_err g <> Z_MEM_ERROR -> - 2 ^ 31 <= gz_err g < 2 ^ 31 ->
    rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp) -> lo + 48 <= bv_unsigned sp -> ATOP <= lo ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    shbase_ok psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= p) ->
    (forall (m2 : mem) (j8 : list byte),
       munch [(bv_unsigned sp - 48, bv_unsigned sp); (p + 88, p + 96); (p + 120, p + 136)] m m2 ->
       wmono psegsAUS m m2 -> mem_inv psegsAUS m2 -> stk psegsAUS m2 lo (bv_unsigned sp - 48) ->
       rw_cells psegsAUS m2 (bv_unsigned sp + -48) [CB 8 j8; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
       rw_cells psegsAUS m2 p
         (GzStateP.gz_cells (GzqS.gz_clearerr_eof g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       evtF psegsAUS RNG Q
         (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzclearerr + 212)) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2
                  (Z_to_bv 64 (p + 120)) (Z_to_bv 64 (p + 128)) (Z_to_bv 64 ma) (Z_to_bv 64 ma) (Z_to_bv 64 (-4)) a3
                  a4 a5 a6 a7 (Z_to_bv 64 SHB) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 16)) s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6)
             F (Z_to_bv 64 AddrAUS.f___interceptor_trampoline_free) fc None m2 (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzclearerr) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until zr2. intros Ha0 Hp Hp2 HR Hma Herr Her Hc MI ST LO LOA FSTK FIMG (GOT & SHV) (AL & SZ & RV)
      (FP & FPS) SEP K.
    subst a0. unfold Z_MEM_ERROR in Herr. pose proof (@ATOP_lo rc) as ALO. pose proof ST as (LO0 & SPH & _).
    pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (p + 88, p + 96); (p + 120, p + 136)] m) as MU.
    pose proof (wmono_refl psegsAUS m) as WM.
    unfold A_SHGOT, A_SHVAR in GOT, SHV.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned sp - 48).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    assert (L7 : Z.land p 7 = 0) by (apply land7_mod8U; lia).
    assert (HRd : GzStateP.gz_rd g = true) by (unfold GzStateP.gz_rd; rewrite HR; apply Z.eqb_refl).
    unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8, GzStateP.pick in Hc. rewrite HR, HRd in Hc.
    unfold GZ_READ in Hc.
    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. brF_f B0. clear B0.
      zstep. zstep. brF_f B0. clear B0.
    split_groups Hc CL_GROUPS.
    zstep. zstep. zstep.
    zstep. zstep. zstep. vsh p 24 SV ESV. shz_rd SZ 3. zstep. zstep. if_false.
    zstep. zstep. zstep. zstep. if_false. zstep. zstep. zstep. if_false.
    zstep. zstep. zstep. vsh p 88 SV ESV. shz_rd SZ 11. zstep. zstep. if_false.
    clear GOT SHV. zstep.
    zstep. zstep. zstep. vsh p 92 SV ESV. shz_rd SZ 11. zstep. zstep. if_false. zstep.
     
    zstep. zstep. zstep. vsh p 128 SV ESV. shz_rd SZ 16. zstep. zstep. if_false. zstep. zstep. zstep.
    brF_f B0. clear B0.
     
    zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15. zstep. zstep. if_false.
    zstep. rewrite (sx32_small (gz_err g)) by lia || idtac. zstep. zstep. brF_f B0. clear B0.
    zstep. zstep.
    unfold id in ESV. subst SV.
    replace (bv_unsigned sp + -48) with (bv_unsigned sp - 48) in ST by lia.
    eapply K; [exact MU | exact WM | exact MI | exact ST | exact FR |].
    unfold GzqS.gz_clearerr_eof. rewrite HR, Z.eqb_refl. cbv iota.
    unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8, GzStateP.pick, GzStateP.gz_rd, GzStateP.gz_next_live,
      GzStateP.gz_has_def.
    unfold GzStateP.gz_next_live, GzStateP.gz_rd, GzStateP.gz_has_def in *.
    cbn [gz_set_eof gz_set_past gz_mode].
    rewrite ?HR, ?Z.eqb_refl. rewrite ?HR, ?Z.eqb_refl in *. unfold GZ_READ in *.
    cbn [Z.ltb Z.eqb Z.compare Pos.compare negb andb].
    gzc_cells_done.
  Qed.

  Lemma gzc_entry_to_free_wrAU : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte),
    a0 = Z_to_bv 64 p -> 0 < p -> p + 248 <= 2 ^ 64 -> gz_mode g = GZ_WRITE ->
    0 < ma < 2 ^ 64 -> gz_err g <> Z_MEM_ERROR -> - 2 ^ 31 <= gz_err g < 2 ^ 31 ->
    rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp) -> lo + 48 <= bv_unsigned sp -> ATOP <= lo ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    shbase_ok psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= p) ->
    (forall (m2 : mem) (j8 : list byte),
       munch [(bv_unsigned sp - 48, bv_unsigned sp); (p + 88, p + 96); (p + 120, p + 136)] m m2 ->
       wmono psegsAUS m m2 -> mem_inv psegsAUS m2 -> stk psegsAUS m2 lo (bv_unsigned sp - 48) ->
       rw_cells psegsAUS m2 (bv_unsigned sp + -48) [CB 8 j8; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
       rw_cells psegsAUS m2 p
         (GzStateP.gz_cells (GzqS.gz_clearerr_eof g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       evtF psegsAUS RNG Q
         (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzclearerr + 212)) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2
                  (Z_to_bv 64 (p + 120)) (Z_to_bv 64 (p + 128)) (Z_to_bv 64 ma) (Z_to_bv 64 ma) (Z_to_bv 64 (-4)) a3
                  a4 a5 a6 a7 (Z_to_bv 64 SHB) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 16)) s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6)
             F (Z_to_bv 64 AddrAUS.f___interceptor_trampoline_free) fc None m2 (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzclearerr) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until zr2. intros Ha0 Hp Hp2 HW Hma Herr Her Hc MI ST LO LOA FSTK FIMG (GOT & SHV) (AL & SZ & RV)
      (FP & FPS) SEP K.
    subst a0. unfold Z_MEM_ERROR in Herr. pose proof (@ATOP_lo rc) as ALO. pose proof ST as (LO0 & SPH & _).
    pose proof (munch_refl [(bv_unsigned sp - 48, bv_unsigned sp); (p + 88, p + 96); (p + 120, p + 136)] m) as MU.
    pose proof (wmono_refl psegsAUS m) as WM.
    unfold A_SHGOT, A_SHVAR in GOT, SHV.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned sp - 48).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    assert (L7 : Z.land p 7 = 0) by (apply land7_mod8U; lia).
    assert (HRd : GzStateP.gz_rd g = false) by (unfold GzStateP.gz_rd; rewrite HW; reflexivity).
    unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8, GzStateP.pick in Hc. rewrite HW, HRd in Hc.
    unfold GZ_WRITE in Hc.
    zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. brF_f B0. clear B0.
      zstep. zstep. brF_f B0. clear B0.
    split_groups Hc CL_GROUPS.
    zstep. zstep. zstep.
    zstep. zstep. zstep. vsh p 24 SV ESV. shz_rd SZ 3. zstep. zstep. if_false.
    zstep. zstep. zstep. zstep. if_true.
    clear GOT SHV.
    zstep. zstep. zstep. vsh p 128 SV ESV. shz_rd SZ 16. zstep. zstep. if_false. zstep. zstep. zstep.
    brF_f B0. clear B0.
    zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15. zstep. zstep. if_false.
    zstep. rewrite (sx32_small (gz_err g)) by lia || idtac. zstep. zstep. brF_f B0. clear B0.
    zstep. zstep.
    unfold id in ESV. subst SV.
    replace (bv_unsigned sp + -48) with (bv_unsigned sp - 48) in ST by lia.
    eapply K; [exact MU | exact WM | exact MI | exact ST | exact FR |].
    unfold GzqS.gz_clearerr_eof. rewrite HW. unfold GZ_WRITE, GZ_READ. cbn [Z.eqb Pos.eqb]. cbv iota.
    unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8, GzStateP.pick, GzStateP.gz_rd, GzStateP.gz_next_live,
      GzStateP.gz_has_def.
    unfold GzStateP.gz_next_live, GzStateP.gz_rd, GzStateP.gz_has_def in *.
    rewrite ?HW. rewrite ?HW in *. unfold GZ_WRITE, GZ_READ in *.
    cbn [Z.ltb Z.eqb Z.compare Pos.compare Pos.eqb negb andb].
    gzc_cells_done.
  Qed.

  Lemma gzc_entry_to_freeAU : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte),
    a0 = Z_to_bv 64 p -> 0 < p -> p + 248 <= 2 ^ 64 -> (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) ->
    0 < ma < 2 ^ 64 -> gz_err g <> Z_MEM_ERROR -> - 2 ^ 31 <= gz_err g < 2 ^ 31 ->
    rw_cells psegsAUS m p (GzStateP.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp) -> lo + 48 <= bv_unsigned sp -> ATOP <= lo ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    shbase_ok psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= p) ->
    (forall (m2 : mem) (j8 : list byte),
       munch [(bv_unsigned sp - 48, bv_unsigned sp); (p + 88, p + 96); (p + 120, p + 136)] m m2 ->
       wmono psegsAUS m m2 -> mem_inv psegsAUS m2 -> stk psegsAUS m2 lo (bv_unsigned sp - 48) ->
       rw_cells psegsAUS m2 (bv_unsigned sp + -48) [CB 8 j8; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
       rw_cells psegsAUS m2 p
         (GzStateP.gz_cells (GzqS.gz_clearerr_eof g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       evtF psegsAUS RNG Q
         (MS (mkR (Z_to_bv 64 (AddrAUS.f_gzclearerr + 212)) (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2
                  (Z_to_bv 64 (p + 120)) (Z_to_bv 64 (p + 128)) (Z_to_bv 64 ma) (Z_to_bv 64 ma) (Z_to_bv 64 (-4)) a3
                  a4 a5 a6 a7 (Z_to_bv 64 SHB) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 16)) s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6)
             F (Z_to_bv 64 AddrAUS.f___interceptor_trampoline_free) fc None m2 (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrAUS.f_gzclearerr) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until zr2. intros Ha0 Hp Hp2 Hmode Hma Herr Her Hc MI ST LO LOA FSTK FIMG SB BL FPA SEP K.
    destruct Hmode as [HR|HW].
    - eapply gzc_entry_to_free_rdAU; eassumption.
    - eapply gzc_entry_to_free_wrAU; eassumption.
  Qed.

   
  

   
  Lemma gzc_from_freeAU : forall (RNG : footprint) (Q : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (ra0 s00 sv1 s20 s30 : word) (j8 : list byte)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
      (pad1 pad2 zr1 zr2 : list byte),
    0 < p -> p + 248 <= 2 ^ 64 -> (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) ->
    rw_cells psegsAUS m p
      (GzStateP.gz_cells (GzqS.gz_clearerr_eof g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (bv_unsigned sp - 48) ->
    rw_cells psegsAUS m (bv_unsigned sp + -48) [CB 8 j8; C8 s30; C8 s20; C8 sv1; C8 s00; C8 ra0] ->
    lo + 48 <= bv_unsigned sp -> ATOP <= lo -> bv_unsigned sp <= 2 ^ 47 ->
    rng RNG lo (bv_unsigned sp - lo) -> rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= p) ->
    (forall (a0' : word) (m' : mem),
       munch [(p + 120, p + 136)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
       stk psegsAUS m' lo (bv_unsigned sp) ->
       rw_cells psegsAUS m' p
         (GzStateP.gz_cells (gzc_afterAU g) pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       evtF psegsAUS RNG Q
         (MS (mkR ra0 sp gp tp t0 t1 t2 s00 sv1 a0' a1 a2 a3 a4 a5 a6 a7 s20 s30 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra0) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 (p + 120)) (Z_to_bv 64 (p + 128))
               a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 SHB) (Z_to_bv 64 (Z.shiftr p 3 + SHB + 16)) s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (AddrAUS.f_gzclearerr + 212)) fc None m (seg_rom psegsAUS)).
  Proof.
    intros until zr2. intros Hp Hp2 Hmode Hc MI ST FR LO LOA SPHI FSTK FIMG (AL & SZ & RV) (FP & FPS) SEP K.
    pose proof (@ATOP_lo rc) as ALO.
    assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -48)) = bv_unsigned sp - 48)
      by (rewrite unsigned_lit by lia; lia).
    pose proof (munch_refl [(p + 120, p + 136)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned sp - 48).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    assert (L7 : Z.land p 7 = 0) by (apply land7_mod8U; lia).
    replace (bv_unsigned sp - 48) with (bv_unsigned sp + -48) in ST by lia.
    destruct Hmode as [HR|HW].
    - unfold GzqS.gz_clearerr_eof in Hc. rewrite HR, Z.eqb_refl in Hc. cbv iota in Hc.
      unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8, GzStateP.pick, GzStateP.gz_rd, GzStateP.gz_next_live,
        GzStateP.gz_has_def in Hc.
      cbn [gz_set_eof gz_set_past gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want
           gz_direct gz_junk gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err
           gz_avail_in gz_avail_out gz_next_in gz_next_out gz_strm gz_msg gz_in gz_out gz_self gz_path gz_path_blk] in Hc.
      rewrite ?HR, ?Z.eqb_refl in Hc. unfold GZ_READ in Hc. cbn [Z.ltb Z.eqb Z.compare Pos.compare negb andb] in Hc.
      split_groups Hc CL_GROUPS.
       
      shz_rd SZ 16. zstep. zstep. if_false. zstep.
       
      zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15. zstep. zstep. if_false. zstep.
       
      zstep. zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned sp). zstep. zstep.
      eapply K; [exact MU | exact WM | exact MI | exact ST |].
      unfold gzc_afterAU, GzqS.gz_clearerr_eof. rewrite HR, Z.eqb_refl. cbv iota.
      unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8, GzStateP.pick, GzStateP.gz_rd, GzStateP.gz_next_live,
        GzStateP.gz_has_def.
      cbn [gz_set_errmsg gz_set_err gz_set_msg gz_set_eof gz_set_past gz_mode].
      rewrite ?HR, ?Z.eqb_refl. unfold GZ_READ. cbn [Z.ltb Z.eqb Z.compare Pos.compare negb andb].
      gzc_cells_done.
    - unfold GzqS.gz_clearerr_eof in Hc. rewrite HW in Hc. unfold GZ_WRITE, GZ_READ in Hc. cbn [Z.eqb Pos.eqb] in Hc.
      cbv iota in Hc.
      unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8, GzStateP.pick, GzStateP.gz_rd, GzStateP.gz_next_live,
        GzStateP.gz_has_def in Hc.
      rewrite ?HW in Hc. unfold GZ_WRITE, GZ_READ in Hc.
      cbn [Z.ltb Z.eqb Z.compare Pos.compare Pos.eqb negb andb] in Hc.
      split_groups Hc CL_GROUPS.
      shz_rd SZ 16. zstep. zstep. if_false. zstep.
      zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15. zstep. zstep. if_false. zstep.
      zstep. zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned sp). zstep. zstep.
      eapply K; [exact MU | exact WM | exact MI | exact ST |].
      unfold gzc_afterAU, GzqS.gz_clearerr_eof. rewrite HW. unfold GZ_WRITE, GZ_READ. cbn [Z.eqb Pos.eqb]. cbv iota.
      unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8, GzStateP.pick, GzStateP.gz_rd, GzStateP.gz_next_live,
        GzStateP.gz_has_def.
      cbn [gz_set_errmsg gz_set_err gz_set_msg gz_mode].
      rewrite ?HW. unfold GZ_WRITE, GZ_READ. cbn [Z.ltb Z.eqb Z.compare Pos.compare Pos.eqb negb andb].
      gzc_cells_done.
  Qed.
End GzClearerrWalkSAU.
