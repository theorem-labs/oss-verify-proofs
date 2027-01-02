(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS GzSeekM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzSkW4 GzSkW6.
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
Local Ltac br_ne_t K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K;
      [ clear K
      | exfalso; apply negb_false_iff in K; unfold bv_eqb in K; rewrite ?unsigned_lit_wrap in K; apply Z.eqb_eq in K; lia ]
  end.

Lemma zx32_small : forall e, 0 <= e < 2^32 -> zx32 (Z_to_bv 64 e) = Z_to_bv 64 e.
Proof.
  intros e He. unfold zx32. rewrite unsigned_lit_wrap.
  rewrite (Z.mod_small e (2^64)) by lia. rewrite Z.mod_small by lia. reflexivity.
Qed.

Lemma sub_mod_rl : forall a b, (a + - (b mod 18446744073709551616)) mod 18446744073709551616 = (a - b) mod 18446744073709551616.
Proof.
  intros a b. rewrite Z.add_opp_r.
  rewrite (Zminus_mod a b), (Zminus_mod a (b mod 18446744073709551616)), Z.mod_mod by lia. reflexivity.
Qed.

 
Lemma le4_cong : forall a b, a mod 2^32 = b mod 2^32 -> le4 (Z_to_bv 64 a) = le4 (Z_to_bv 64 b).
Proof.
  intros a b H. unfold le4. rewrite !unsigned_lit_wrap.
  rewrite (Z_to_le_bytes_mod 4 a 64), (Z_to_le_bytes_mod 4 b 64) by lia.
  rewrite <- (Z_to_le_bytes_mod 4 a 32), <- (Z_to_le_bytes_mod 4 b 32) by lia. rewrite H. reflexivity.
Qed.

Lemma rw_cells_C4_head : forall m A x y cs, le4 x = le4 y -> rw_cells psegsS m A (C4 x :: cs) -> rw_cells psegsS m A (C4 y :: cs).
Proof.
  intros m A x y cs E [[Hwf Hb] Hw]. split; [split|].
  - exact Hwf.
  - cbn [cells_bytes cbytes] in Hb |- *. rewrite <- E. exact Hb.
  - exact Hw.
Qed.

Lemma swrap32_mod : forall z, bv_swrap 32 z mod 2^32 = z mod 2^32.
Proof.
  intros z. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648. change (2^32) with 4294967296.
  Z.div_mod_to_equations. lia.
Qed.

Lemma bv_negmod : forall a b c, Z_to_bv 64 (a + - (b mod 18446744073709551616) + c) = Z_to_bv 64 (a - b + c).
Proof. intros a b c. apply GzSkW4.Z_to_bv_cong. change (2^64) with 18446744073709551616. Z.div_mod_to_equations. lia. Qed.

Lemma mod64_mod32 : forall z, (z mod 18446744073709551616) mod 2^32 = z mod 2^32.
Proof. intros z. change (2^32) with 4294967296. Z.div_mod_to_equations. lia. Qed.

Lemma seek_read_tail_machine : forall (ra gp tp t0 t1 t2 s0 a1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (pos lo : Z) (spe : word) (j : list byte) (s1o s0o rao : word)
    (P : machine_state -> Prop),
  0 < p -> p + 248 <= 2^47 -> gz_mode g = GZ_READ -> gz_rd g = true -> -2^31 <= gz_how g < 2^31 -> gz_how g <> COPY ->
  -2^63 <= pos <= GzSeekM.GZ_OFF_MAX -> -2^63 <= gz_pos g <= pos -> pos - gz_pos g <= GzSeekM.GZ_OFF_MAX ->
  0 <= gz_have g < 2^32 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  rw_cells psegsS m (bv_unsigned spe + -32) [CB 8 j; C8 s1o; C8 s0o; C8 rao] ->
  stk psegsS m lo (bv_unsigned spe + -32) -> 0 <= lo -> lo + 32 <= bv_unsigned spe -> bv_unsigned spe <= 2^47 ->
  p + 248 <= bv_unsigned spe + -32 \/ bv_unsigned spe <= p -> mem_inv psegsS m ->
  (forall (m' : mem) (a1' a2' a4' a5' a6' : word) (nx' : Z),
     munch [(p, p + 152); (p + 160, p + 176)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     stk psegsS m' lo (bv_unsigned spe) ->
     rw_cells psegsS m' p (gz_cells (snd (GzSeekM.gz_seek_tail g pos)) pa ma ia oa nx' st0 jk hw ef rs fn ni no ao
                             pad1 pad2 zr1 zr2) ->
     P (MS (mkR rao spe gp tp t0 t1 t2 s0o s1o (Z_to_bv 64 pos) a1' a2' (Z_to_bv 64 pos) a4' a5' a6' a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc rao) fc None m' (seg_rom psegsS))) ->
  evt psegsS P (MS (mkR ra (Z_to_bv 64 (bv_unsigned spe + -32)) gp tp t0 t1 t2 s0 (Z_to_bv 64 pos) (Z_to_bv 64 p) a1
                        (Z_to_bv 64 (gz_pos g)) (Z_to_bv 64 (-1)) (Z_to_bv 64 (gz_mode g)) a5 a6 a7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrPS.f_gzseek64 + 172)) fc None m
                  (seg_rom psegsS)).
Proof.
  intros until P. intros Hp HPH Hm Hrd Hhr Hhc Hpos Hxp Hoff Hhv Hc L1 L2 L3 L4 FR ST LO0 LOSP SPHI PSP MI HP.
  pose proof (munch_refl [(p, p + 152); (p + 160, p + 176)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  unfold gz_cells, c4, c8 in Hc.
  replace (pick (gz_rd g) (gz_how g) hw) with (gz_how g) in Hc by (unfold pick; rewrite Hrd; reflexivity).
  rewrite Hm. unfold GZ_READ. unfold COPY in Hhc.
   
  zstep. zstep. zstep. brc.
   
  zstep. rewrite (sx32_small (gz_how g)) by (clear - Hhr; lia). zstep. zstep. br_ne_t K1.
   
  zstep.
  rewrite GzSkW4.bv_lts_s64, (GzSeekM.s64_id pos), (GzSeekM.s64_id (gz_pos g))
    by (unfold GzSeekM.GZ_OFF_MAX in *; lia).
  rewrite (proj2 (Z.ltb_ge pos (gz_pos g)) ltac:(lia)). brc.
   
  assert (EOFF : (pos + - (gz_pos g mod 18446744073709551616)) mod 18446744073709551616 = pos - gz_pos g).
  { rewrite sub_mod_rl. apply Z.mod_small. unfold GzSeekM.GZ_OFF_MAX in *. lia. }
   
  zstep. zstep. rewrite (zx32_small (gz_have g) Hhv). zstep. zstep.
  rewrite GzSkW4.bv_lts_s64, (GzSeekM.s64_id (gz_have g)) by lia.
  rewrite (GzSkW4.s64_mod_eq (pos + - (gz_pos g mod 18446744073709551616)) (pos - gz_pos g))
    by (change (2^64) with 18446744073709551616; rewrite sub_mod_rl; reflexivity).
  rewrite (GzSeekM.s64_id (pos - gz_pos g)) by (unfold GzSeekM.GZ_OFF_MAX in *; lia).
  destruct (pos - gz_pos g <? gz_have g) eqn:KN.
  -  
    apply Z.ltb_lt in KN.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned spe). zstep.
    apply evt_done.
    eapply (HP _ _ _ _ _ _ ((if gz_next_live g then oa + gz_next g else nx) + (pos - gz_pos g)));
      [exact MU | exact WM | exact MI | exact ST |].
     
    rewrite EOFF in Hc. rewrite (Z.mod_small (pos - gz_pos g) 4294967296) in Hc by lia.
    rewrite bv_negmod in Hc.
    replace (pos - gz_pos g + gz_pos g) with pos in Hc by ring.
    replace (pos - gz_pos g + - (pos - gz_pos g)) with 0 in Hc by ring.
     
    unfold GzSeekM.gz_seek_tail, GzSeekM.gz_seek_skip. rewrite Hm, Z.eqb_refl. cbv zeta.
    rewrite (GzSeekM.s64_id (pos - gz_pos g)) by (unfold GzSeekM.GZ_OFF_MAX in *; lia).
    rewrite (proj2 (Z.gtb_lt (gz_have g) (pos - gz_pos g)) KN).
    replace (gz_pos g + (pos - gz_pos g)) with pos by ring.
    replace (pos - gz_pos g - (pos - gz_pos g)) with 0 by ring.
    rewrite (GzSeekM.s64_id pos) by (unfold GzSeekM.GZ_OFF_MAX in *; lia).
    change (SysState.s64 0) with 0. cbn [snd].
    unfold gz_cells, c4, c8, pick, gz_next_live, gz_rd, gz_has_def in *.
    cbn [gz_set_skip gz_set_pos gz_set_next gz_set_have gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want gz_direct
         gz_junk gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in
         gz_avail_out gz_next_in gz_next_out gz_strm gz_msg gz_in gz_out gz_self gz_path gz_path_blk gz_bufs] in *.
    rewrite Hm in Hc |- *. rewrite Z.eqb_refl in Hc |- *. cbn [negb] in Hc |- *.
    rewrite (proj2 (Z.ltb_lt 0 (gz_have g)) ltac:(lia)) in Hc |- *.
    rewrite (proj2 (Z.ltb_lt 0 (gz_have g - (pos - gz_pos g))) ltac:(lia)).
    replace (oa + (gz_next g + (pos - gz_pos g))) with (oa + gz_next g + (pos - gz_pos g)) by ring.
    eapply rw_cells_C4_head; [| exact Hc].
    apply le4_cong. apply swrap32_mod.
  -  
    apply Z.ltb_ge in KN.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned spe). zstep.
    apply evt_done.
    eapply (HP _ _ _ _ _ _ ((if gz_next_live g then oa + gz_next g else nx) + gz_have g));
      [exact MU | exact WM | exact MI | exact ST |].
     
    rewrite (Z.mod_small (gz_have g) 4294967296) in Hc by lia.
    rewrite bv_negmod in Hc.
    replace (gz_have g + gz_pos g) with (gz_pos g + gz_have g) in Hc by ring.
    replace (pos - gz_pos g + - gz_have g) with (pos - gz_pos g - gz_have g) in Hc by ring.
     
    unfold GzSeekM.gz_seek_tail, GzSeekM.gz_seek_skip. rewrite Hm, Z.eqb_refl. cbv zeta.
    rewrite (GzSeekM.s64_id (pos - gz_pos g)) by (unfold GzSeekM.GZ_OFF_MAX in *; lia).
    rewrite Z.gtb_ltb, (proj2 (Z.ltb_ge (pos - gz_pos g) (gz_have g)) KN).
    rewrite Z.sub_diag.
    rewrite (GzSeekM.s64_id (gz_pos g + gz_have g)) by (unfold GzSeekM.GZ_OFF_MAX in *; lia).
    rewrite (GzSeekM.s64_id (pos - gz_pos g - gz_have g)) by (unfold GzSeekM.GZ_OFF_MAX in *; lia).
    cbn [snd].
    unfold gz_cells, c4, c8, pick, gz_next_live, gz_rd, gz_has_def in *.
    cbn [gz_set_skip gz_set_pos gz_set_next gz_set_have gz_have gz_next gz_pos gz_mode gz_fd gz_size gz_want gz_direct
         gz_junk gz_how gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in
         gz_avail_out gz_next_in gz_next_out gz_strm gz_msg gz_in gz_out gz_self gz_path gz_path_blk gz_bufs] in *.
    rewrite Hm in Hc |- *. rewrite Z.eqb_refl in Hc |- *. cbn [negb] in Hc |- *.
    eapply rw_cells_C4_head; [| exact Hc].
    apply le4_cong. rewrite swrap32_mod, Z.sub_diag. reflexivity.
Qed.
