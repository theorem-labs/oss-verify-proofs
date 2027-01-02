(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysStateBody.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require TrampSysStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzqStmtSAU.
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

 
Local Lemma gzt_v0 : forall p mode past pos skip, p <> 0 -> gz_mode_ok mode = true -> past = 0 ->
  gztell_val p mode past pos skip = pos + skip.
Proof.
  intros p mode past pos skip H0 H1 H2. unfold gztell_val. destruct (Z.eqb_spec p 0); [lia|]. rewrite H1, H2.
  reflexivity.
Qed.
Local Lemma gzt_vp : forall p mode past pos skip, p <> 0 -> gz_mode_ok mode = true -> past <> 0 ->
  gztell_val p mode past pos skip = pos.
Proof.
  intros p mode past pos skip H0 H1 H2. unfold gztell_val. destruct (Z.eqb_spec p 0); [lia|]. rewrite H1.
  destruct (Z.eqb_spec past 0); [lia|]. cbn. lia.
Qed.
Local Lemma gzt_vbad : forall p mode past pos skip, gz_mode_ok mode = false -> gztell_val p mode past pos skip = -1.
Proof. intros p mode past pos skip H. unfold gztell_val. rewrite H. destruct (p =? 0); reflexivity. Qed.

 
 
 
 
Local Lemma sxb_small : forall k, 0 <= k < 128 -> sxb (Z_to_bv 8 k) = Z_to_bv 64 k.
Proof.
  intros k Hk. unfold sxb. f_equal. unfold bv_signed. rewrite Z_to_bv_unsigned.
  unfold bv_wrap. change (bv_modulus 8) with 256. rewrite Z.mod_small by lia.
  apply bv_swrap_small. change (bv_half_modulus 8) with 128. lia.
Qed.

 
Local Lemma lts_land7_3 : forall x k, 0 <= x < 2 ^ 64 -> 1 <= k <= 7 -> x mod 8 + 3 < k ->
  bv_lts (Z_to_bv 64 (Z.land x 7 + 3)) (Z_to_bv 64 k) = true.
Proof.
  intros x k Hx Hk Hm. unfold bv_lts.
  assert (E : Z.land x 7 = x mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
  rewrite E.
  assert (U1 : bv_unsigned (Z_to_bv 64 (x mod 8 + 3)) = x mod 8 + 3)
    by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64); apply Z.mod_small; Z.div_mod_to_equations; lia).
  assert (U2 : bv_unsigned (Z_to_bv 64 k) = k)
    by (rewrite Z_to_bv_unsigned; unfold bv_wrap; change (bv_modulus 64) with (2 ^ 64); apply Z.mod_small; lia).
  rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.bv_signed_small by (rewrite ?U1, ?U2; Z.div_mod_to_equations; lia).
  rewrite U1, U2. apply Z.ltb_lt. lia.
Qed.

 
Local Lemma shz4_first : forall segs m q, 0 <= q -> shz segs m q 4 ->
  exists k, mrd segs m (wa (shadow_of q)) = Some (Z_to_bv 8 k) /\ (k = 0 \/ (1 <= k <= 7 /\ q mod 8 + 3 < k)).
Proof.
  intros segs m q Hq (r & Hr & Hu). destruct Hu as (_ & _ & Hu).
  assert (Hil : (0 < length (shz_bytes q 4 r))%nat) by (unfold shz_bytes; rewrite length_app; cbn [length]; lia).
  specialize (Hu 0%nat Hil). change (Z.of_nat 0) with 0 in Hu. rewrite Z.add_0_r in Hu.
  unfold shz_bytes in Hu.
  destruct (Nat.pred (nshz q 4)) as [|n] eqn:E.
  - cbn in Hu. exists r. split; [exact Hu|].
    destruct Hr as [->|(R1 & R2)]; [left; reflexivity|right; split; [exact R1|]].
    unfold nshz in E. rewrite !Z.shiftr_div_pow2 in E by lia. change (2 ^ 3) with 8 in E.
    Z.div_mod_to_equations. lia.
  - cbn in Hu. exists 0. split; [exact Hu| left; reflexivity].
Qed.

 
Local Lemma shz4_first_u8ro : forall segs m q, 0 <= q -> shz segs m q 4 ->
  exists k, u8ro segs m (shadow_of q) [Z_to_bv 8 k] /\ (k = 0 \/ (1 <= k <= 7 /\ q mod 8 + 3 < k)).
Proof.
  intros segs m q Hq SZ. destruct (shz4_first segs m q Hq SZ) as (k & RD & OK).
  destruct SZ as (r & _ & (B0 & B1 & _)).
  assert (Hil : 1 <= Z.of_nat (length (shz_bytes q 4 r))) by (unfold shz_bytes; rewrite length_app; cbn [length]; lia).
  exists k. split; [| exact OK].
  split; [exact B0|]. split; [cbn [length]; lia|].
  intros i Hi. destruct i as [|i]; [| cbn [length] in Hi; lia].
  change (Z.of_nat 0) with 0. rewrite Z.add_0_r. exact RD.
Qed.

Local Lemma gze_r4 : forall a b p mode err msg, p <> 0 -> gz_mode_ok mode = true -> err = -4 ->
  gzerror_ret a b p mode err msg = a.
Proof. intros a b p mode err msg H0 H1 H2. unfold gzerror_ret. destruct (Z.eqb_spec p 0); [lia|]. rewrite H1, H2. reflexivity. Qed.
Local Lemma gze_r0 : forall a b p mode err msg, p <> 0 -> gz_mode_ok mode = true -> err <> -4 -> msg = 0 ->
  gzerror_ret a b p mode err msg = b.
Proof.
  intros a b p mode err msg H0 H1 H2 H3. unfold gzerror_ret. destruct (Z.eqb_spec p 0); [lia|]. rewrite H1.
  destruct (Z.eqb_spec err (-4)); [lia|]. rewrite H3. reflexivity.
Qed.
Local Lemma gze_rm : forall a b p mode err msg, p <> 0 -> gz_mode_ok mode = true -> err <> -4 -> msg <> 0 ->
  gzerror_ret a b p mode err msg = msg.
Proof.
  intros a b p mode err msg H0 H1 H2 H3. unfold gzerror_ret. destruct (Z.eqb_spec p 0); [lia|]. rewrite H1.
  destruct (Z.eqb_spec err (-4)); [lia|]. destruct (Z.eqb_spec msg 0); [lia|]. reflexivity.
Qed.
Local Lemma gze_rbad : forall a b p mode err msg, gz_mode_ok mode = false -> gzerror_ret a b p mode err msg = 0.
Proof. intros a b p mode err msg H. unfold gzerror_ret. rewrite H. destruct (p =? 0); reflexivity. Qed.
Local Lemma gze_st_q0 : forall p mode, gzerror_stores p mode 0 = false.
Proof. intros p mode. unfold gzerror_stores. apply Bool.andb_false_r. Qed.
Local Lemma gze_st_bad : forall p mode q, gz_mode_ok mode = false -> gzerror_stores p mode q = false.
Proof. intros p mode q H. unfold gzerror_stores. rewrite H, Bool.andb_false_r. reflexivity. Qed.
Local Lemma gze_st_yes : forall p mode q, p <> 0 -> gz_mode_ok mode = true -> q <> 0 -> gzerror_stores p mode q = true.
Proof.
  intros p mode q H0 H1 H2. unfold gzerror_stores. rewrite H1.
  rewrite (proj2 (Z.eqb_neq p 0)) by exact H0. rewrite (proj2 (Z.eqb_neq q 0)) by exact H2. reflexivity.
Qed.

 
 
 
Local Ltac brtac := unfold gz_s32 in *; Z.div_mod_to_equations; lia.
Local Lemma zx32_u32 : forall v, 0 <= v < 2 ^ 32 -> bv_unsigned (zx32 (Z_to_bv 64 v)) = v.
Proof.
  intros v H. unfold zx32. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. Z.div_mod_to_equations. lia.
Qed.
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
Local Lemma land3_mod4U : forall q, 0 <= q -> q mod 4 = 0 -> Z.land q 3 = 0.
Proof. intros q H0 H4. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. exact H4. Qed.
Local Lemma lxs64 : forall a, - 2 ^ 63 <= a < 2 ^ 63 ->
  Z.lxor (a mod 18446744073709551616) 9223372036854775808 = a + 9223372036854775808.
Proof.
  intros a Ha. change 18446744073709551616 with (2 ^ 64). change 9223372036854775808 with (2 ^ 63).
  rewrite zb_lxor_sign by (apply Z.mod_pos_bound; lia). rewrite Zplus_mod_idemp_l. apply Z.mod_small. lia.
Qed.
Local Lemma lxs64p : forall a, 0 <= a < 2 ^ 63 -> Z.lxor a 9223372036854775808 = a + 9223372036854775808.
Proof. intros a Ha. change 9223372036854775808 with (2 ^ 63). apply zb_lxor_pow2_small; lia. Qed.
Local Lemma ovf_same64 : forall pos skip,
  (pos + skip + 9223372036854775808 <? pos + 9223372036854775808) = (skip + 9223372036854775808 <? 9223372036854775808).
Proof.
  intros pos skip. destruct (Z.ltb_spec (pos + skip + 9223372036854775808) (pos + 9223372036854775808));
    destruct (Z.ltb_spec (skip + 9223372036854775808) 9223372036854775808); lia.
Qed.
Local Lemma ovf_sub64 : forall r a,
  (9223372036854775808 <? a + 9223372036854775808) = (r + - a + 9223372036854775808 <? r + 9223372036854775808).
Proof.
  intros r a. destruct (Z.ltb_spec 9223372036854775808 (a + 9223372036854775808));
    destruct (Z.ltb_spec (r + - a + 9223372036854775808) (r + 9223372036854775808)); lia.
Qed.

Section GzqLeafPfAU.
  Context {rc : runConstT}.

   
   
   
  Theorem gzeof_stmtSAU_proof : GzqStmtSAU.gzeof_stmtSAU.
  Proof.
    unfold GzqStmtSAU.gzeof_stmtSAU. intros RNG Q p mode past lo m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16
      x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 MI ST LO LOA FSTK FIMG PRE K.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof ST as (LO0 & SPH & _).
    pose proof (munch_refl [(bv_unsigned x2 - 16, bv_unsigned x2)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    destruct PRE as [P0|((P1 & P2 & MO & PA & CM & CP) & (GOT & SHV) & (AL & SZ & RV) & (FP & FPS) & SEP)].
    -  
      subst p. change (gzeof_val 0 mode past) with 0 in K.
      zstep. carve_frame 16%nat ST. zstep. zstep. if_true.
      zstep. release_frame FR ST (bv_unsigned x2). zstep. zstep.
      eapply K; [exact MU | exact WM | exact MI | exact ST].
    - unfold gz_s32 in MO, PA. unfold A_SHGOT, A_SHVAR in GOT, SHV.
      pose proof (nshz_248 p ltac:(lia) AL) as N31.
      unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
      rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
      assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
      assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned x2 - 16).
      { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
      set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
      assert (L7 : Z.land p 7 = 0) by (apply land7_mod8U; lia).
      

      zstep. carve_frame 16%nat ST. zstep. zstep. brF_f B0. clear B0.
      zstep. zstep. brF_f B0. clear B0.
      zstep. zstep. zstep.
       
      zstep. zstep. zstep. vsh p 24 SV ESV. shz_rd SZ 3. zstep. zstep. if_false.
       
      zstep. rewrite (sx32_small mode) by lia || idtac.
      zstep. zstep. zstep.
      destruct (Z.eq_dec mode GZ_READ) as [MR|MNR].
      + assert (GV : gzeof_val p mode past = past)
          by (unfold gzeof_val; destruct (Z.eqb_spec p 0); [lia|]; rewrite MR; reflexivity).
        rewrite GV in K. unfold GZ_READ in MR. brF_f B2. clear B2.
         
        zstep. zstep. zstep. vsh p 92 SV ESV. shz_rd SZ 11. zstep. zstep. if_false.
        zstep. rewrite (sx32_small past) by lia || idtac.
        zstep. release_frame FR ST (bv_unsigned x2). zstep. zstep.
        eapply K; [exact MU | exact WM | exact MI | exact ST].
      + assert (GV : gzeof_val p mode past = 0)
          by (unfold gzeof_val; destruct (Z.eqb_spec p 0); [lia|]; destruct (Z.eqb_spec mode GZ_READ); [contradiction| reflexivity]).
        rewrite GV in K. unfold GZ_READ in MNR. brF_t B2. clear B2.
         
        zstep. zstep. release_frame FR ST (bv_unsigned x2). zstep. zstep.
        eapply K; [exact MU | exact WM | exact MI | exact ST].
  Qed.

   
   
   
  Theorem gztell_stmtSAU_proof : GzqStmtSAU.gztell_stmtSAU.
  Proof.
    unfold GzqStmtSAU.gztell_stmtSAU. intros RNG Q p mode past pos skip lo m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14
      x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 MI ST LO LOA FSTK FIMG PRE K.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof ST as (LO0 & SPH & _).
    pose proof (munch_refl [(bv_unsigned x2 - 16, bv_unsigned x2)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    destruct PRE as [P0|((P1 & P2 & MO & PA & POS & SKP & CPOS & CM & CP & CS) & (GOT & SHV) & (AL & SZ & RV)
                         & (FP & FPS) & SEP & B1 & B2)].
    -  
      subst p. change (gztell_val 0 mode past pos skip) with (-1) in K.
      zstep. carve_frame 16%nat ST. zstep. zstep. zstep. if_true.
      zstep. zstep. release_frame FR ST (bv_unsigned x2). zstep. zstep.
      eapply K; [exact MU | exact WM | exact MI | exact ST].
    - unfold gz_s32 in MO, PA. unfold A_SHGOT, A_SHVAR in GOT, SHV.
      pose proof (nshz_248 p ltac:(lia) AL) as N31.
      unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
      rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
      assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
      assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned x2 - 16).
      { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
      set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
      unfold GzBoundS.GZ_OFF_MAX in B1.
      assert (L7 : Z.land p 7 = 0) by (apply land7_mod8U; lia).
      

      zstep. carve_frame 16%nat ST. zstep. zstep. zstep. brF_f B0. clear B0.
      zstep. zstep. brF_f B0. clear B0.
      zstep. zstep. zstep.
       
      zstep. zstep. zstep. vsh p 24 SV ESV. shz_rd SZ 3. zstep. zstep. if_false.
       
      lazymatch goal with
      | |- evtF _ _ _ (MS _ ?F0 _ ?fc0 ?rv0 ?mf ?ro0) =>
          assert (J : forall y12 y14 : word, gz_mode_ok mode = true ->
            evtF psegsAUS RNG Q
              (MS (mkR x1 (Z_to_bv 64 (bv_unsigned x2 + -16)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) (Z_to_bv 64 (-1)) y12
                       (Z_to_bv 64 SHB) y14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F0 (Z_to_bv 64 (addr! (AddrAUS.f_gztell + 84))) fc0 rv0 mf ro0))
      end.
      { intros y12 y14 MOK.
         
        zstep. zstep. zstep. vsh p 16 SV ESV. shz_rd SZ 2. zstep. zstep. if_false.
         
        zstep. zstep. zstep. vsh p 92 SV ESV. shz_rd SZ 11. zstep. zstep. zstep. if_false.
        zstep. rewrite (sx32_small past) by lia || idtac. zstep.
        destruct (Z.eq_dec past 0) as [PZ|PNZ].
        - rewrite (gzt_v0 p mode past pos skip) in K by (assumption || lia).
          brF_t B0. clear B0.
          

          zstep. zstep. zstep. vsh p 112 SV ESV. shz_rd SZ 14. zstep. zstep. if_false.
          zstep. zstep. zstep. zstep. zstep.
          rewrite !lxs64 by lia. rewrite ovf_same64.
          brF_t B0. clear B0.
          zstep. zstep. release_frame FR ST (bv_unsigned x2). zstep. zstep.
          eapply K; [exact MU | exact WM | exact MI | exact ST].
        - rewrite (gzt_vp p mode past pos skip) in K by (assumption || lia).
          brF_f B0. clear B0.
           
          zstep. zstep. zstep. zstep.
          rewrite !Z.ltb_irrefl.
          brF_f B0. clear B0.
          zstep. zstep. release_frame FR ST (bv_unsigned x2). zstep. zstep.
          eapply K; [exact MU | exact WM | exact MI | exact ST]. }
       
      zstep. rewrite (sx32_small mode) by lia || idtac.
      zstep. zstep. zstep.
      destruct (Z.eq_dec mode GZ_WRITE) as [MW|MNW].
      + unfold GZ_WRITE in MW. brF_t B0. clear B0. apply J. rewrite MW. reflexivity.
      + destruct (Z.eq_dec mode GZ_READ) as [MR|MNR].
        * unfold GZ_WRITE in MNW. unfold GZ_READ in MR. brF_f B0. clear B0.
          zstep. zstep. zstep. brF_f B0. clear B0. apply J. rewrite MR. reflexivity.
        * assert (MOK : gz_mode_ok mode = false)
            by (unfold gz_mode_ok; destruct (Z.eqb_spec mode GZ_READ); [contradiction|];
                destruct (Z.eqb_spec mode GZ_WRITE); [contradiction|]; reflexivity).
          rewrite (gzt_vbad p mode past pos skip MOK) in K.
          unfold GZ_WRITE in MNW. unfold GZ_READ in MNR. brF_f B0. clear B0.
           
          zstep. zstep. zstep. brF_t B0. clear B0.
          zstep. zstep. release_frame FR ST (bv_unsigned x2). zstep. zstep.
          eapply K; [exact MU | exact WM | exact MI | exact ST].
  Qed.

   
   
   
  

  Local Lemma gzerror_tailAU : forall (RNG : footprint) (Q : machine_state -> Prop) (p mode err msg : Z) (M : mem)
      (F : bvmap 5 word) (fc : bv 32) (j8 : list byte)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 a1 a4 a5 a6 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2 ^ 64 -> p mod 8 = 0 -> gz_mode_ok mode = true ->
    gz_s32 err -> 0 <= msg < 2 ^ 64 -> 16 <= bv_unsigned x2 ->
    rw_cells psegsAUS M (p + 120) [C4 (Z_to_bv 64 err)] -> rw_cells psegsAUS M (p + 128) [C8 (Z_to_bv 64 msg)] ->
    u8ro psegsAUS M (Z.shiftr p 3 + SHB) (repeat (Z_to_bv 8 0) 31) ->
    rw_cells psegsAUS M (bv_unsigned x2 + -16) [CB 8 j8; C8 x1] ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (bv_unsigned x2 + -16) 16 ->
    rng RNG p 248 -> rng RNG (Z.shiftr p 3 + SHB) 31 ->
    (forall y11 y12 y13 y14 y15 y16 : word,
       evtF psegsAUS RNG Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9
                  (Z_to_bv 64 (gzerror_ret AddrAUS.d_gzlib____str__1 AddrAUS.d_gzlib____str__2 p mode err msg))
                  y11 y12 y13 y14 y15 y16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc x1) fc None M (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned x2 + -16)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) a1 (Z_to_bv 64 (p + 120))
               (Z_to_bv 64 SHB) a4 a5 a6 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrAUS.f_gzerror + 136))) fc None M (seg_rom psegsAUS)).
  Proof.
    intros RNG Q p mode err msg M F fc j8 x1 x2 x3 x4 x5 x6 x7 x8 x9 a1 a4 a5 a6 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
      P1 P2 AL MOK ER MS0 SP16 CE CMSG SZ FR FIMG FFR FP FPS K.
    unfold gz_s32 in ER. assert (PN : p <> 0) by lia.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15. zstep. zstep. if_false.
    zstep. rewrite (sx32_small err) by lia || idtac. zstep. zstep.
    destruct (Z.eq_dec err (-4)) as [E4|NE4].
    - rewrite (gze_r4 _ _ p mode err msg PN MOK E4) in K. brF_f B0. clear B0.
      zstep. zstep. zstep. zstep. zstep. apply K.
    - brF_t B0. clear B0.
      zstep. zstep. zstep. vsh p 128 SV ESV. shz_rd SZ 16. zstep. zstep. if_false.
      zstep. zstep.
      destruct (Z.eq_dec msg 0) as [M0|MN0].
      + rewrite (gze_r0 _ _ p mode err msg PN MOK NE4 M0) in K. brF_f B0. clear B0.
        zstep. zstep. zstep. zstep. zstep. apply K.
      + rewrite (gze_rm _ _ p mode err msg PN MOK NE4 MN0) in K. brF_t B0. clear B0.
        zstep. zstep. zstep. apply K.
  Qed.

  Theorem gzerror_stmtSAU_proof : GzqStmtSAU.gzerror_stmtSAU.
  Proof.
    unfold GzqStmtSAU.gzerror_stmtSAU. intros RNG Q p q mode err msg lo m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16
      x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 MI ST LO LOA FSTK FIMG PRE PREQ KN KS.
    pose proof (@ATOP_lo rc) as ALO.
    pose proof ST as (LO0 & SPH & _).
    pose proof (munch_refl [(bv_unsigned x2 - 16, bv_unsigned x2)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    destruct PRE as [P0|((P1 & P2 & MO & ER & MS0 & CM & CE & CMSG) & (GOT & SHV) & (AL & SZ & RV) & (FP & FPS) & SEP)].
    -  
      subst p. clear PREQ KS.
      zstep. carve_frame 16%nat ST. zstep. zstep. if_true.
      zstep. release_frame FR ST (bv_unsigned x2). zstep. zstep.
      eapply KN; [reflexivity | exact MU | exact WM | exact MI | exact ST].
    - unfold gz_s32 in MO, ER. unfold A_SHGOT, A_SHVAR in GOT, SHV.
      assert (PN : p <> 0) by lia.
      pose proof (nshz_248 p ltac:(lia) AL) as N31.
      unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
      rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
      assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
      assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned x2 - 16).
      { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
      assert (L7 : Z.land p 7 = 0) by (apply land7_mod8U; lia).
      destruct PREQ as [Q0|(Q1 & Q2 & (w & CQ) & Q4 & SZQ & RQ & FQ & FQS & SEPQP & SEPQF)].
      +  
        subst q.
        set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
        

        zstep. carve_frame 16%nat ST. zstep. zstep. brF_f B0. clear B0.
        zstep. zstep. brF_f B0. clear B0.
        zstep. zstep. zstep.
         
        zstep. zstep. zstep. vsh p 24 SV ESV. shz_rd SZ 3. zstep. zstep. if_false.
         
        lazymatch goal with
        | |- evtF _ _ _ (MS _ ?F0 _ ?fc0 ?rv0 ?mf ?ro0) =>
            assert (J : forall y12 y14 : word, gz_mode_ok mode = true ->
              evtF psegsAUS RNG Q
                (MS (mkR x1 (Z_to_bv 64 (bv_unsigned x2 + -16)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) (Z_to_bv 64 0) y12
                         (Z_to_bv 64 SHB) y14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F0 (Z_to_bv 64 (addr! (AddrAUS.f_gzerror + 80))) fc0 rv0 mf ro0))
        end.
        { intros y12 y14 MOK.
          zstep. zstep. if_true.
          unfold id in ESV. subst SV.
          pose proof FR as FRK. pose proof ST as STK. release_frame FRK STK (bv_unsigned x2).
          eapply (gzerror_tailAU RNG Q p mode err msg); try eassumption; try lia;
            [ eapply rng_sub; [exact FSTK | lia | lia]
            | intros y11' y12' y13' y14' y15' y16'; eapply KN; [exact (gze_st_q0 p mode) | exact MU | exact WM | exact MI | exact STK] ]. }
         
        zstep. rewrite (sx32_small mode) by lia || idtac.
        zstep. zstep. zstep.
        destruct (Z.eq_dec mode GZ_WRITE) as [MW|MNW].
        * unfold GZ_WRITE in MW. brF_t B0. clear B0. apply J. rewrite MW. reflexivity.
        * destruct (Z.eq_dec mode GZ_READ) as [MR|MNR].
          -- unfold GZ_WRITE in MNW. unfold GZ_READ in MR. brF_f B0. clear B0.
             zstep. zstep. zstep. brF_f B0. clear B0. apply J. rewrite MR. reflexivity.
          -- assert (MOK : gz_mode_ok mode = false)
               by (unfold gz_mode_ok; destruct (Z.eqb_spec mode GZ_READ); [contradiction|];
                   destruct (Z.eqb_spec mode GZ_WRITE); [contradiction|]; reflexivity).
             rewrite (gze_rbad _ _ p mode err msg MOK) in KN.
             unfold GZ_WRITE in MNW. unfold GZ_READ in MNR. brF_f B0. clear B0.
              
             zstep. zstep. zstep. brF_t B0. clear B0.
             zstep. zstep. release_frame FR ST (bv_unsigned x2). zstep. zstep.
             eapply KN; [exact (gze_st_bad p mode 0 MOK) | exact MU | exact WM | exact MI | exact ST].
      +  
        assert (QN : q <> 0) by lia.
        pose proof (munch_refl [(q, q + 4); (bv_unsigned x2 - 16, bv_unsigned x2)] m) as MUS.
        pose proof (nshz_pos q 4 ltac:(lia) ltac:(lia)) as NQ1.
        destruct (shz4_first_u8ro psegsAUS m q ltac:(lia) SZQ) as (ks & SZQ1 & AOK). clear SZQ.
        unfold shadow_of in SZQ1, FQS.
        assert (SQ0 : 0 <= Z.shiftr q 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
        assert (SQ1 : Z.shiftr q 3 + SHB + 1 <= bv_unsigned x2 - 16).
        { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          Z.div_mod_to_equations. lia. }
         
        assert (SVQ : Z.shiftr p 3 + SHB + 31 <= q \/ q + 4 <= Z.shiftr p 3 + SHB).
        { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          Z.div_mod_to_equations. lia. }
        assert (SQQ : Z.shiftr q 3 + SHB + 1 <= q \/ q + 4 <= Z.shiftr q 3 + SHB).
        { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          Z.div_mod_to_equations. lia. }
        set (NQ := Z.of_nat (nshz q 4)) in *. assert (NQ1' : 1 <= NQ) by (subst NQ; lia). clearbody NQ. clear NQ1.
        set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
        set (SQB := Z.shiftr q 3 + SHB) in *. assert (EQB : id (SQB = Z.shiftr q 3 + SHB)) by reflexivity. clearbody SQB.
        

        zstep. carve_frame 16%nat ST. zstep. zstep. brF_f B0. clear B0.
        zstep. zstep. brF_f B0. clear B0.
        zstep. zstep. zstep.
         
        zstep. zstep. zstep. vsh p 24 SV ESV. shz_rd SZ 3. zstep. zstep. if_false.
         
        lazymatch goal with
        | |- evtF _ _ _ (MS _ ?F0 _ ?fc0 ?rv0 ?mf ?ro0) =>
            assert (J : forall y12 y14 : word, gz_mode_ok mode = true ->
              evtF psegsAUS RNG Q
                (MS (mkR x1 (Z_to_bv 64 (bv_unsigned x2 + -16)) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 p) (Z_to_bv 64 q) y12
                         (Z_to_bv 64 SHB) y14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F0 (Z_to_bv 64 (addr! (AddrAUS.f_gzerror + 80))) fc0 rv0 mf ro0))
        end.
        { intros y12 y14 MOK.
          

          assert (L3 : Z.land q 3 = 0) by (apply land3_mod4U; lia).
          zstep. zstep. brF_f B0. clear B0.
          zstep. zstep. brF_f B0. clear B0.
          zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15. zstep. zstep. if_false.
           
          zstep. zstep.
          replace (Z.shiftr q 3 + SHB) with SQB by (unfold id in EQB; lia).
          lazymatch type of SZQ1 with u8ro ?segs ?mc ?B ?bs =>
            pose proof (u8ro_read segs mc B bs 0 (Z_to_bv 8 ks) (wa (B + 0)) SZQ1 eq_refl ltac:(lia) eq_refl) as RDQ
          end.
          rewrite Z.add_0_r in RDQ.
          zstep.
           
          destruct (Z.eqb_spec ks 0) as [K0|KN0].
          - subst ks. zstep. rewrite (sx32_small err) by lia || idtac. zstep. if_false.
            clear MU GOT SHV. zstep.
            unfold id in ESV. subst SV.
            pose proof FR as FRK. pose proof ST as STK. release_frame FRK STK (bv_unsigned x2).
            eapply (gzerror_tailAU RNG Q p mode err msg); try eassumption; try lia;
              [ eapply rng_sub; [exact FSTK | lia | lia]
              | intros y11' y12' y13' y14' y15' y16'; eapply KS; [exact (gze_st_yes p mode q PN MOK QN) | eassumption | exact MUS | exact WM | exact MI | exact STK] ].
          - assert (KR : 1 <= ks <= 7) by (destruct AOK as [? | (? & ?)]; lia).
            rewrite (sxb_small ks) by lia. zstep. rewrite (sx32_small err) by lia || idtac. zstep.
            brF_t B0. clear B0. zstep. zstep. zstep.
            rewrite (lts_land7_3 q ks) by (destruct AOK as [? | (? & ?)]; lia).
            clear MU GOT SHV. zstep.
            unfold id in ESV. subst SV.
            pose proof FR as FRK. pose proof ST as STK. release_frame FRK STK (bv_unsigned x2).
            eapply (gzerror_tailAU RNG Q p mode err msg); try eassumption; try lia;
              [ eapply rng_sub; [exact FSTK | lia | lia]
              | intros y11' y12' y13' y14' y15' y16'; eapply KS; [exact (gze_st_yes p mode q PN MOK QN) | eassumption | exact MUS | exact WM | exact MI | exact STK] ]. }
         
        zstep. rewrite (sx32_small mode) by lia || idtac.
        zstep. zstep. zstep.
        destruct (Z.eq_dec mode GZ_WRITE) as [MW|MNW].
        * unfold GZ_WRITE in MW. brF_t B0. clear B0. apply J. rewrite MW. reflexivity.
        * destruct (Z.eq_dec mode GZ_READ) as [MR|MNR].
          -- unfold GZ_WRITE in MNW. unfold GZ_READ in MR. brF_f B0. clear B0.
             zstep. zstep. zstep. brF_f B0. clear B0. apply J. rewrite MR. reflexivity.
          -- assert (MOK : gz_mode_ok mode = false)
               by (unfold gz_mode_ok; destruct (Z.eqb_spec mode GZ_READ); [contradiction|];
                   destruct (Z.eqb_spec mode GZ_WRITE); [contradiction|]; reflexivity).
             rewrite (gze_rbad _ _ p mode err msg MOK) in KN.
             unfold GZ_WRITE in MNW. unfold GZ_READ in MNR. brF_f B0. clear B0.
             zstep. zstep. zstep. brF_t B0. clear B0.
             zstep. zstep. release_frame FR ST (bv_unsigned x2). zstep. zstep.
             eapply KN; [exact (gze_st_bad p mode q MOK) | exact MU | exact WM | exact MI | exact ST].
  Qed.

   
   
   
  Section W.
    Hypothesis LSEEK : TrampSysStmtSAU.tramp_sys_lseekSAU_stmt.

    Local Theorem gzoffset_walkAU : GzqStmtSAU.gzoffset_stmtSAU.
    Proof.
      unfold TrampSysStmtSAU.tramp_sys_lseekSAU_stmt, TrampSysStmtF.tramp_sys_lseek_stmtF in LSEEK.
      unfold GzqStmtSAU.gzoffset_stmtSAU. intros RNG Q p mode fd avail m F fc s errv lo x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13
        x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
        MI HP SC ER ST SL LOA FSTK FIMG FERR RERR TP S1 S2 S3 S4 KN KC.
      unfold GzqStmtSAU.GZOFF_DEPTH_A in *.
      pose proof (@ATOP_lo rc) as ALO.
      pose proof ST as (LO0 & SPH & _).
      pose proof (munch_refl [(bv_unsigned x2 - 64, bv_unsigned x2);
                              (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent, TrampSysStmt.SYS_END AddrAUS.d_fabsent);
                              (errno_addr x4, errno_addr x4 + 4)] m) as MUC.
      pose proof (munch_refl [(bv_unsigned x2 - 48, bv_unsigned x2)] m) as MUN.
      pose proof (wmono_refl psegsAUS m) as WM.
      destruct HP as [-> | ((P0 & P1 & IM & IF & IA & CM & CA) & (GOT & SHV) & (AL & SZ & RV) & (FP & FPS))].
      {  
        zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep.
        zstep. zstep. zstep. if_true.
        zstep. zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned x2). zstep. zstep.
        eapply KN; [reflexivity | exact MUN | exact WM | exact MI | exact ST]. }
      destruct S4 as [S4|(S4a & S4b & S4c)]; [lia|].
      unfold gz_s32 in IM, IF. unfold A_SHGOT, A_SHVAR in GOT, SHV.
      pose proof (nshz_248 p ltac:(lia) AL) as N31.
      unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
      rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
      assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
      assert (SV1 : Z.shiftr p 3 + SHB + 31 <= bv_unsigned x2 - 64).
      { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
       
      assert (SVS : TrampSysStmt.SYS_END AddrAUS.d_fabsent <= Z.shiftr p 3 + SHB).
      { unfold TrampSysStmt.SYS_END, SHB. rewrite Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations. lia. }
      assert (SVE : Z.shiftr p 3 + SHB + 31 <= errno_addr x4 \/ errno_addr x4 + 4 <= Z.shiftr p 3 + SHB).
      { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        Z.div_mod_to_equations. lia. }
      set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
      assert (L7 : Z.land p 7 = 0) by (apply land7_mod8U; lia).
      

      zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep.
      zstep. zstep. zstep. brF_f B0. clear B0.
      zstep. zstep. brF_f B0. clear B0.
      zstep. zstep. zstep.
       
      zstep. zstep. zstep. vsh p 24 SV ESV. shz_rd SZ 3. zstep. zstep. if_false.
       
      lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mf _) =>
        assert (SCf : TrampSysStmt.sys_cells psegsAUS AddrAUS.d_fabsent mf s)
          by (eapply sys_cells_munch; [exact SC | exact MUN | exact WM |]; cbn; split; [| exact I]; lia)
      end.
       
      lazymatch goal with
      | |- evtF _ _ _ (MS _ ?F0 _ ?fc0 ?rv0 ?mf ?ro0) =>
          assert (J : forall y11 y12 : word, gz_mode_ok mode = true ->
            evtF psegsAUS RNG Q
              (MS (mkR x1 (Z_to_bv 64 (bv_unsigned x2 + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 p) (Z_to_bv 64 (p + 24))
                       (Z_to_bv 64 (-1)) y11 y12 x13 x14 x15 x16 x17 (Z_to_bv 64 SHB) (Z_to_bv 64 (SV + 3))
                       x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F0 (Z_to_bv 64 (addr! (AddrAUS.f_gzoffset + 104))) fc0 rv0 mf ro0))
      end.
      { intros y11 y12 OK.
         
        zstep. zstep. zstep. vsh p 28 SV ESV. shz_rd SZ 3. zstep. zstep. if_false.
        zstep. rewrite (sx32_small fd) by lia || idtac. zstep. zstep. zstep.
        destruct (SysState.sys_lseek s (bv_unsigned errv) fd 0 1) as [[r e'] s'] eqn:LS.
        pose proof (sys_lseek_r_range s (bv_unsigned errv) fd 0 1) as RR. rewrite LS in RR. cbn [fst] in RR.
        lazymatch goal with
        | |- evtF _ _ _ (MS _ ?F0 _ ?fc0 _ ?mc _) =>
            pose proof (LSEEK RNG (Z_to_bv 64 (addr! (AddrAUS.f_gzoffset + 140))) (Z_to_bv 64 (bv_unsigned x2 + -48))
                          x3 x4 x5 x6 x7 (Z_to_bv 64 p) (Z_to_bv 64 (p + 24)) (Z_to_bv 64 fd) (Z_to_bv 64 0)
                          (Z_to_bv 64 1) x13 x14 x15 x16 x17 (Z_to_bv 64 SHB) (Z_to_bv 64 (SV + 3))
                          x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F0 fc0 mc s errv fd 0 1 lo) as L1
        end.
        rewrite LS in L1. cbv beta iota in L1.
        rewrite (unsigned_lit (bv_unsigned x2 + -48)) in L1 by lia.
        unfold TrampSysStmt.LSEEK_DEPTH in L1.
        eapply evtF_cut.
        { apply L1; [exact SCf | exact ER | exact ST | lia | reflexivity | exact IF | reflexivity | lia
                   | reflexivity | lia | exact MI | lia | lia | lia | exact TP | exact FIMG
                   | eapply rng_sub; [exact FSTK | lia | lia] | exact FERR]. }
        intros ms' POST. unfold TrampSysStmt.tramp_sys_lseek_post in POST.
        destruct POST as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & -> & MU2 & WM2 & MI2 &
                          ST2 & SC' & ER').
        rewrite (unsigned_lit (bv_unsigned x2 + -48)) in MU2, ST2 by lia.
        unfold TrampSysStmt.LSEEK_DEPTH in MU2.
        rewrite (ret_pc_even (addr! (AddrAUS.f_gzoffset + 140))) by lia.
         
        lazymatch type of FR with rw_cells _ _ ?A ?cs =>
          assert (FR2 : rw_cells psegsAUS m2 A cs)
            by (eapply rw_cells_transport; [exact FR | exact MU2 | exact WM2 |]; cbn [disjoint_from cells_size csize]; lia)
        end.
        assert (CM2 : rw_cells psegsAUS m2 (p + 24) [C4 (Z_to_bv 64 mode); C4 (Z_to_bv 64 fd)]).
        { eapply rw_cells_transport; [eassumption | exact MU2 | exact WM2 |]. cbn [disjoint_from cells_size csize]. lia. }
        assert (CA2 : rw_cells psegsAUS m2 (p + 144) [C4 (Z_to_bv 64 avail)]).
        { eapply rw_cells_transport; [eassumption | exact MU2 | exact WM2 |]. cbn [disjoint_from cells_size csize]. lia. }
        assert (SZ2 : u8ro psegsAUS m2 SV (repeat (Z_to_bv 8 0) 31)).
        { eapply bytes_at_munch_out; [exact SZ | exact MU2 |].
          intros i Hi. rewrite repeat_length in Hi. cbn [outside]. lia. }
        assert (MUT : munch [(bv_unsigned x2 - 64, bv_unsigned x2);
                             (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent, TrampSysStmt.SYS_END AddrAUS.d_fabsent);
                             (errno_addr x4, errno_addr x4 + 4)] m m2).
        { eapply munch_trans; [exact MUC |]. eapply munch_weaken; [| exact MU2]. unfold sub_fp. cbn [outside].
          intros a Ha. lia. }
        assert (WMT : wmono psegsAUS m m2) by (eapply wmono_trans; eassumption).
        assert (STT : stk psegsAUS m2 lo (bv_unsigned x2)).
        { eapply stk_merge; [exact ST2 | | lia].
          lazymatch type of FR2 with rw_cells _ _ ?A ?cs =>
            pose proof (stk_of_rw_cells psegsAUS m2 A cs FR2) as SF;
            replace (A + Z.of_nat (cells_size cs)) with (bv_unsigned x2) in SF by (cbn [cells_size csize]; lia)
          end.
          exact SF. }
        try rewrite LS in KC. cbv beta iota in KC.
        assert (CALLS : gzoffset_calls p mode = true)
          by (unfold gzoffset_calls; rewrite (proj2 (Z.eqb_neq p 0)) by lia; rewrite OK; reflexivity).
        clear FR CM CA SZ SCf ER MUC MUN WM MI ST KN.
         
        zstep. zstep. zstep.
        destruct (Z.eqb_spec r (-1)) as [R1 | R1].
        - brF_t_by Br4 ltac:(clear - Br4 RR R1; Z.div_mod_to_equations; lia).
          zstep. zstep. zstep. zstep. zstep. zstep. zstep.
          replace (Z_to_bv 64 (-1)) with (Z_to_bv 64 (gzoffset_val p mode avail r))
            by (f_equal; unfold gzoffset_val; rewrite (proj2 (Z.eqb_neq p 0)) by lia; rewrite OK, R1; reflexivity).
          eapply KC; [exact CALLS | exact MUT | exact WMT | exact MI2 | exact STT | exact SC' | exact ER'].
        - brF_f_by Br4 ltac:(clear - Br4 RR R1; Z.div_mod_to_equations; lia).
           
          shz_rd SZ2 3. zstep. zstep. if_false.
          zstep. rewrite (sx32_small mode) by lia || idtac. zstep. zstep. zstep. zstep.
          destruct (Z.eq_dec mode GZ_READ) as [ER7 | ER7].
          + unfold GZ_READ in ER7. brF_f_by Br5 ltac:(clear - Br5 ER7 IM; first [lia | Z.div_mod_to_equations; lia]).
            

            zstep. zstep. zstep. vsh p 144 SV ESV. shz_rd SZ2 18. zstep. zstep. if_false.
            zstep. zstep. zstep. zstep. zstep.
            rewrite (zx32_u32 avail IA). rewrite (lxs64 (r + - avail)) by lia.
            rewrite (lxs64p r) by lia. rewrite (lxs64p avail) by lia. rewrite <- (ovf_sub64 r avail).
            brF_f_by Br6 ltac:(clear - Br6 RR R1 IA; Z.div_mod_to_equations; lia).
            zstep. zstep. zstep. zstep. zstep. zstep. zstep.
            replace (Z_to_bv 64 (r + - avail)) with (Z_to_bv 64 (gzoffset_val p mode avail r))
              by (f_equal; unfold gzoffset_val; rewrite (proj2 (Z.eqb_neq p 0)) by lia; rewrite OK;
                  rewrite (proj2 (Z.eqb_neq r (-1))) by exact R1; unfold GZ_READ;
                  rewrite (proj2 (Z.eqb_eq mode 7247)) by exact ER7; reflexivity).
            eapply KC; [exact CALLS | exact MUT | exact WMT | exact MI2 | exact STT | exact SC' | exact ER'].
          + unfold GZ_READ in ER7. brF_t_by Br5 ltac:(clear - Br5 ER7 IM; first [lia | Z.div_mod_to_equations; lia]).
            zstep. zstep. zstep. zstep. zstep. zstep. zstep.
            replace (Z_to_bv 64 r) with (Z_to_bv 64 (gzoffset_val p mode avail r))
              by (f_equal; unfold gzoffset_val; rewrite (proj2 (Z.eqb_neq p 0)) by lia; rewrite OK;
                  rewrite (proj2 (Z.eqb_neq r (-1))) by exact R1; unfold GZ_READ;
                  rewrite (proj2 (Z.eqb_neq mode 7247)) by exact ER7; reflexivity).
            eapply KC; [exact CALLS | exact MUT | exact WMT | exact MI2 | exact STT | exact SC' | exact ER']. }
       
      zstep. rewrite (sx32_small mode) by lia || idtac. zstep. zstep. zstep.
      destruct (Z.eq_dec mode GZ_WRITE) as [EW | EW].
      - unfold GZ_WRITE in EW. brF_t B0. clear B0. apply J. rewrite EW. reflexivity.
      - unfold GZ_WRITE in EW. brF_f B0. clear B0. zstep. zstep. zstep.
        destruct (Z.eq_dec mode GZ_READ) as [ER7 | ER7].
        + unfold GZ_READ in ER7. brF_f B0. clear B0. apply J. rewrite ER7. reflexivity.
        +  
          unfold GZ_READ in ER7. brF_t B0. clear B0.
          zstep. zstep. zstep. zstep. zstep. release_frame FR ST (bv_unsigned x2). zstep. zstep.
          assert (NO : gz_mode_ok mode = false)
            by (unfold gz_mode_ok, GZ_READ, GZ_WRITE; rewrite (proj2 (Z.eqb_neq mode 7247)) by exact ER7;
                rewrite (proj2 (Z.eqb_neq mode 31153)) by exact EW; reflexivity).
          eapply KN; [unfold gzoffset_calls; rewrite NO; apply Bool.andb_false_r | exact MUN | exact WM | exact MI | exact ST].
    Qed.
  End W.

   
  Theorem gzoffset_stmtSAU_of_lseek : TrampSysStmtSAU.tramp_sys_lseekSAU_stmt -> GzqStmtSAU.gzoffset_stmtSAU.
  Proof. exact gzoffset_walkAU. Qed.
End GzqLeafPfAU.
