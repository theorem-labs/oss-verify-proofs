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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import TrampSysStmt2SAU TrampSysStmt4SAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import WriteKitP ReadKitP F_tramp_sysm_get.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StrwF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Lemma land64 : forall x c, 0 <= c < 2 ^ 64 -> Z.land (Z.land x 18446744073709551615) c = Z.land x c.
Proof.
  intros x c Hc. rewrite <- Z.land_assoc. f_equal.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_comm, Z.land_ones by lia. apply Z.mod_small. lia.
Qed.

Lemma land_bit : forall x n, 0 <= n -> Z.land x (2 ^ n) = if Z.testbit x n then 2 ^ n else 0.
Proof.
  intros x n Hn. apply Z.bits_inj'. intros i Hi.
  rewrite Z.land_spec, (Z.pow2_bits_eqb n i Hn).
  destruct (Z.testbit x n) eqn:E.
  - rewrite (Z.pow2_bits_eqb n i Hn). destruct (Z.eqb_spec n i) as [<- | NE]; [rewrite E; reflexivity | apply andb_false_r].
  - rewrite Z.bits_0. destruct (Z.eqb_spec n i) as [<- | NE]; [rewrite E; reflexivity | apply andb_false_r].
Qed.

Lemma land_64 : forall x, Z.land x 64 = if Z.testbit x 6 then 64 else 0.
Proof. intros x. exact (land_bit x 6 ltac:(lia)). Qed.
Lemma land_128 : forall x, Z.land x 128 = if Z.testbit x 7 then 128 else 0.
Proof. intros x. exact (land_bit x 7 ltac:(lia)). Qed.
Lemma land_192 : forall x, Z.land x 192 = Z.lor (Z.land x 64) (Z.land x 128).
Proof. intros x. change 192 with (Z.lor 64 128). apply Z.land_lor_distr_r. Qed.

Lemma lor_small : forall x y, 0 <= x < 2 ^ 31 -> 0 <= y < 2 ^ 31 -> 0 <= Z.lor x y < 2 ^ 31.
Proof.
  intros x y Hx Hy. split; [apply Z.lor_nonneg; lia |].
  assert (E : Z.lor x y = Z.land (Z.lor x y) (Z.ones 31)).
  { rewrite Z.land_lor_distr_l, !Z.land_ones by lia. rewrite !Z.mod_small by lia. reflexivity. }
  rewrite E, Z.land_ones by lia. apply Z.mod_pos_bound. lia.
Qed.

Lemma land_int_range : forall a b, - 2 ^ 31 <= a < 2 ^ 31 -> - 2 ^ 31 <= b < 2 ^ 31 -> - 2 ^ 31 <= Z.land a b < 2 ^ 31.
Proof.
  intros a b Ha Hb.
  destruct (Z_lt_le_dec b 0) as [Bn | Bp].
  - destruct (Z_lt_le_dec a 0) as [An | Ap].
    + assert (E : Z.land a b = - Z.lor (Z.lnot a) (Z.lnot b) - 1)
        by (rewrite <- Z.lnot_land, Z.lnot_eq_pred_opp; lia).
      rewrite !Z.lnot_eq_pred_opp in E.
      pose proof (lor_small (- a - 1) (- b - 1) ltac:(lia) ltac:(lia)). lia.
    + rewrite Z.land_comm. pose proof (land_mask_range b a ltac:(lia)). lia.
  - pose proof (land_mask_range a b ltac:(lia)). lia.
Qed.

 
Lemma open_mask_test : forall flags, - 2 ^ 31 <= flags < 2 ^ 31 ->
  (Z.land (Z.land flags 18446744073709551615) 18446744073708990524 = 0 <-> Z.land flags (Z.lnot OPEN_OK_BITS) = 0).
Proof.
  intros flags FL.
  rewrite land64 by lia.
  replace 18446744073708990524 with (Z.land (Z.lnot OPEN_OK_BITS) (Z.ones 64)) by reflexivity.
  rewrite Z.land_assoc, Z.land_ones by lia.
  assert (N : (- 2 ^ 31 <=? Z.lnot OPEN_OK_BITS) && (Z.lnot OPEN_OK_BITS <? 2 ^ 31) = true) by reflexivity.
  apply andb_prop in N as [N1 N2]. apply Z.leb_le in N1. apply Z.ltb_lt in N2.
  pose proof (land_int_range flags (Z.lnot OPEN_OK_BITS) FL (conj N1 N2)) as R.
  revert R. generalize (Z.land flags (Z.lnot OPEN_OK_BITS)). intros L R.
  split; intro H; [| rewrite H; reflexivity].
  Z.div_mod_to_equations. lia.
Qed.

Lemma oc_cnt_range : forall ds, 0 <= cnt_used ds <= Z.of_nat (length ds).
Proof.
  intros ds. unfold cnt_used. pose proof (List.filter_length_le (fun d => negb (d_used d =? 0)) ds) as H. lia.
Qed.

 
Lemma oc_tail : forall s flags,
  Z.land flags (Z.lnot OPEN_OK_BITS) = 0 -> Z.land flags 3 <> 3 -> nfds_open s <= 63 ->
  (Z.land flags 64 <> 0 \/ s_absent s = false) ->
  Z.land (Z.land (Z.land (Z.lor (Z.b2z (0 <? Z.land (Z.land (Z.land flags 18446744073709551615) 192 + -192)
                                                18446744073709551615))
                                (bv_unsigned (Z_to_bv 8 (b2z (s_absent s))))) 1 + -1) 18446744073709551615) 17
  = open_check s flags.
Proof.
  intros s flags M A N P.
  unfold open_check, O_ACCMODE, O_CREAT, O_EXCL, NFD.
  rewrite M. replace (Z.land flags 3 =? 3) with false by (symmetry; apply Z.eqb_neq; exact A).
  replace (nfds_open s >=? 64) with false by (symmetry; rewrite Z.geb_leb; apply Z.leb_gt; lia).
  rewrite !land64 by lia. rewrite land_192, land_64, land_128. rewrite land_64 in P.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  revert P. destruct (Z.testbit flags 6), (Z.testbit flags 7), (s_absent s); intros P; try reflexivity.
  all: exfalso; destruct P as [P | P]; [apply P; reflexivity | discriminate P].
Qed.

 
 
Lemma sok_asan_win_sub : forall (m : word -> option byte) P n P' n',
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m P n -> P <= P' -> 0 <= n' -> P' + n' <= P + n ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m P' n'.
Proof.
  intros m P n P' n' (AR & NB & RLO & RHI & A1 & A2 & A3 & A4 & SW) H1 H2 H3.
  split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng in *; lia|]. split; [lia|].
  exists RLO, RHI. split; [exact A1|]. split; [exact A2|]. split; [lia|]. split; [lia| exact SW].
Qed.

 
Lemma sok_win_shad_rng_sub : forall (RNG : footprint) P n P' n',
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG P n -> 0 <= P -> P <= P' -> 0 <= n' -> P' + n' <= P + n ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG P' n'.
Proof.
  intros RNG P n P' n' H HP H1 H2 H3. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng in *.
  eapply rng_sub; [exact H | |];
    rewrite !OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.shad_div; Z.div_mod_to_equations; lia.
Qed.

 
Local Ltac fix_ret :=
  match goal with |- context [ret_pc (Z_to_bv 64 ?x)] =>
    replace (ret_pc (Z_to_bv 64 x)) with (Z_to_bv 64 x) by (symmetry; apply ret_pc_even; [lia | reflexivity])
  end.

Section FP1.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
Variable RNG : footprint.
Hypothesis RIMG : rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo).
 
Variables (slo SP : Z).
Hypothesis IHI : AddrAUS.img_hi <= slo.
Hypothesis LOS : slo <= SP - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK.
Hypothesis HMLS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= SP - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK.
Hypothesis S47S : SP <= 2 ^ 47.
Hypothesis RSTKS : rng RNG (SP - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK.

Lemma oc_loop : forall (Q : machine_state -> Prop) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
    s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (ds : list desc) (d : desc)
    (acc A : Z) (a5 : word),
  A + 24 * Z.of_nat (length (d :: ds)) = addr! (AddrAUS.d_fabsent + 1624) -> 0 <= A ->
  0 <= acc -> acc + Z.of_nat (length (d :: ds)) <= 64 ->
  Forall (fun x => - 2 ^ 31 <= d_used x < 2 ^ 31) (d :: ds) ->
  rw_cells psegsAUS m A (concat (map desc_cells (d :: ds))) ->
  mem_inv psegsAUS m ->
  (forall a5', evtF psegsAUS RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (Z_to_bv 64 (acc + cnt_used (d :: ds)))
                                   (Z_to_bv 64 (addr! (AddrAUS.d_fabsent + 1624)))
                                   (Z_to_bv 64 (addr! (AddrAUS.d_fabsent + 1624)))
                                   a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                              F (Z_to_bv 64 (addr! (AddrAUS.f_open_check + 0x48))) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 (Z_to_bv 64 acc) (Z_to_bv 64 A)
                        (Z_to_bv 64 (addr! (AddrAUS.d_fabsent + 1624)))
                        a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 (addr! (AddrAUS.f_open_check + 0x34))) fc None m (seg_rom psegsAUS)).
Proof.
  intros Q ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m ds.
  induction ds as [| d' ds IH]; intros d acc A a5 HL HA H0 HC HF CS MI K;
    pose proof (Forall_inv HF) as HU; pose proof (Forall_inv_tail HF) as HF'; cbv beta in HU;
    cbn [map concat] in CS; apply rw_cells_app in CS as [CD CR];
    rewrite desc_cells_size in CR; change (Z.of_nat 24) with 24 in CR; unfold desc_cells in CD;
    cbn [length] in HL, HC.
  - lstep. lstep. lstep. lstep. lstep.
    if_cases KC; zify_cond KC.
    + exfalso. lia.
    + rewrite (snez_used _ HU). rewrite (swrap_small (acc + _)) by (destruct (d_used d =? 0); lia).
      replace (A + 24) with (addr! (AddrAUS.d_fabsent + 1624)) by lia.
      replace (acc + (if d_used d =? 0 then 0 else 1)) with (acc + cnt_used [d])
        by (rewrite cnt_used_cons; unfold cnt_used; cbn [List.filter length]; lia).
      apply K.
  - lstep. lstep. lstep. lstep. lstep.
    if_cases KC; zify_cond KC.
    + rewrite (snez_used _ HU). rewrite (swrap_small (acc + _)) by (destruct (d_used d =? 0); lia).
      apply (IH d' (acc + (if d_used d =? 0 then 0 else 1)) (A + 24)).
      * cbn [length]. lia.
      * lia.
      * destruct (d_used d =? 0); lia.
      * cbn [length]. destruct (d_used d =? 0); lia.
      * exact HF'.
      * exact CR.
      * exact MI.
      * intros a5'. replace (acc + (if d_used d =? 0 then 0 else 1) + cnt_used (d' :: ds))
                      with (acc + cnt_used (d :: d' :: ds)) by (rewrite (cnt_used_cons d); lia).
        apply K.
    + exfalso. lia.
Qed.

Lemma open_check_walk : forall (Q : machine_state -> Prop) ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte)
    (s : sysS) (flags : Z),
  sys_cells psegsAUS AddrAUS.d_fabsent m s -> mem_inv psegsAUS m -> - 2 ^ 31 <= flags < 2 ^ 31 ->
  (forall a1' a2' a3' a4' a5',
     evtF psegsAUS RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (open_check s flags)) a1' a2' a3' a4' a5' a6 a7
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (ret_pc ra) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 flags) a1 a2 a3 a4 a5 a6 a7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (Z_to_bv 64 AddrAUS.f_open_check) fc None m (seg_rom psegsAUS)).
Proof.
  intros Q ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s flags
    SC MI FL K.
  assert (K' : forall v a1' a2' a3' a4' a5', v = open_check s flags ->
     evtF psegsAUS RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 v) a1' a2' a3' a4' a5' a6 a7
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (ret_pc ra) fc None m (seg_rom psegsAUS)))
    by (intros v a1' a2' a3' a4' a5' ->; apply K).
  clear K.
  pose proof (sys_cells_fds _ _ _ _ SC) as FD.
  pose proof (sys_cells_wf _ _ _ _ SC) as WF.
  destruct SC as (CA & _).
  pose proof WF as WF0. destruct WF0 as (_ & _ & LF & _ & _ & _ & _ & _ & _ & _ & _ & _ & FR0).
  assert (FU : Forall (fun x => - 2 ^ 31 <= d_used x < 2 ^ 31) (s_fds s))
    by (eapply Forall_impl; [| exact FR0]; intros x Hx; exact (proj1 Hx)).
  assert (EN : cnt_used (s_fds s) = nfds_open s)
    by (unfold nfds_open; rewrite firstn_all2 by (rewrite LF; unfold NFD; lia); reflexivity).
  lstep. lstep. lstep. lstep. lstep.
  if_cases K1; zify_cond K1.
  -  
    lstep. lstep. eapply K'.
    assert (M : Z.land flags (Z.lnot OPEN_OK_BITS) <> 0)
      by (intro E; apply K1; apply (proj2 (open_mask_test flags FL)); exact E).
    unfold open_check. rewrite (proj2 (Z.eqb_neq _ _) M). reflexivity.
  - apply (proj1 (open_mask_test flags FL)) in K1.
    lstep. lstep. lstep. if_cases K2; zify_cond K2.
    +  
      rewrite land64 in K2 by lia.
      lstep. lstep. eapply K'. unfold open_check, O_ACCMODE. rewrite K1, K2. reflexivity.
    + lstep. lstep. lstep. lstep. lstep.
      remember (s_fds s) as fds eqn:EF.
      destruct fds as [| d ds]; [cbn in LF; unfold NFD in LF; discriminate |].
      pose proof (oc_cnt_range (d :: ds)) as CRg. rewrite LF in CRg. unfold NFD in CRg.
      eapply oc_loop with (ds := ds) (d := d) (acc := 0) (A := addr! (AddrAUS.d_fabsent + 88)).
      * rewrite LF. unfold NFD. reflexivity.
      * lia.
      * lia.
      * rewrite LF. unfold NFD. lia.
      * exact FU.
      * exact FD.
      * exact MI.
      * intros a5'. rewrite Z.add_0_l, EN.
        rewrite land64 in K2 by lia.
        lstep. lstep. if_cases K3; zify_cond K3.
        --  
           lstep. lstep. lstep. if_cases K4; zify_cond K4; rewrite land64 in K4 by lia.
           ++  
              lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. eapply K'.
              apply oc_tail; [exact K1 | exact K2 | exact K3 | left; exact K4].
           ++ lstep. lstep. if_cases K5; zify_cond K5.
              **  
                 assert (AB : s_absent s = false).
                 { revert K5. destruct (s_absent s); intro K5; [exfalso; vm_compute in K5; discriminate K5 | reflexivity]. }
                 lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. eapply K'.
                 apply oc_tail; [exact K1 | exact K2 | exact K3 | right; exact AB].
              **  
                 assert (AB : s_absent s = true).
                 { revert K5. destruct (s_absent s); intro K5; [reflexivity | exfalso; apply K5; vm_compute; reflexivity]. }
                 lstep. lstep. lstep. lstep. eapply K'.
                 unfold open_check, O_ACCMODE, O_CREAT, NFD. rewrite K1, AB, K4.
                 replace (Z.land flags 3 =? 3) with false by (symmetry; apply Z.eqb_neq; exact K2).
                 replace (nfds_open s >=? 64) with false by (symmetry; rewrite Z.geb_leb; apply Z.leb_gt; lia).
                 reflexivity.
        --  
           lstep. lstep. lstep. lstep. eapply K'.
           unfold open_check, O_ACCMODE. rewrite K1.
           replace (Z.land flags 3 =? 3) with false by (symmetry; apply Z.eqb_neq; exact K2).
           replace (nfds_open s >=? NFD) with true by (symmetry; rewrite Z.geb_leb; apply Z.leb_le; unfold NFD; lia).
           reflexivity.
Qed.

 
Lemma sys_cells_afb : forall segs B P m m' s ab z b,
  sys_wf (with_absent (with_size (with_bytes s b) z) ab) ->
  magree segs P m m' ->
  (forall a, PLAN_TAB B <= a < SYS_END B -> ~ (B <= a < B + 1) -> ~ (B + 8 <= a < B + 16) ->
             ~ (FBYTES B <= a < FBYTES B + 1048576) -> P a) ->
  sys_cells segs B m s ->
  rw_cells segs m' B [C1 (Z_to_bv 8 (b2z ab))] ->
  rw_cells segs m' (B + 8) [C8 (Z_to_bv 64 z)] ->
  rw_cells segs m' (FBYTES B) [CB 1048576 (map (Z_to_bv 8) b)] ->
  sys_cells segs B m' (with_absent (with_size (with_bytes s b) z) ab).
Proof.
  intros segs B P m m' s ab z b WF' HM HP SC HA HSZ HB.
  pose proof (sys_cells_wf _ _ _ _ SC) as WF.
  assert (H0 : 0 <= 0 < NFD) by (unfold NFD; lia).
  apply (proj1 (sys_cells_slot segs B m s 0 WF H0)) in SC.
  destruct SC as (_ & _ & CL & CP & CC & CPRE & CD & CPOST & CT & _ & (sj & CS) & _).
  apply (proj2 (sys_cells_slot segs B m' (with_absent (with_size (with_bytes s b) z) ab) 0 WF' H0)).
  cbn [with_absent with_bytes with_size s_absent s_size s_len s_pos s_calls s_fds s_tab s_bytes].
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

Lemma trunc0_eq : forall s,
  file_truncate s 0 = with_absent (with_size (with_bytes s (s_bytes (file_truncate s 0))) 0) (s_absent s).
Proof.
  intros [ab sz bs fd tb ln ps cl]. unfold file_truncate, with_size, with_bytes, with_absent. cbn.
  destruct (0 <? zmin sz FILE_MAX); reflexivity.
Qed.

 
Lemma oc_sz : forall (Q : machine_state -> Prop) ra sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS)
    (lo hi : Z),
  sys_cells psegsAUS AddrAUS.d_fabsent m s -> mem_inv psegsAUS m -> stk psegsAUS m lo hi -> s_size s = 0 ->
  (forall m', munch [(addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624))] m m' ->
     wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo hi ->
     sys_cells psegsAUS AddrAUS.d_fabsent m' (file_truncate s 0) ->
     evtF psegsAUS RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 AddrAUS.d_fabsent) a0 a1 a2 a3 a4 a5 a6 a7
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 (addr! (AddrAUS.f_open_commit + 0x64))) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 AddrAUS.d_fabsent) a0 a1 a2 a3 a4 a5 a6 a7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (Z_to_bv 64 (addr! (AddrAUS.f_open_commit + 0x60))) fc None m (seg_rom psegsAUS)).
Proof.
  intros Q ra sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s lo hi
    SC MI ST SZ0 K.
  pose proof (sys_cells_wf _ _ _ _ SC) as WF.
  pose proof (conj SC I) as SCK.
  destruct SC as (CA & C1 & CT & CBY & CS & _).
  apply rw_cells_app in C1 as [CSZ _].
  pose proof (conj CA (conj CBY I)) as KEEP. clear CA CBY CT CS.
  match type of CSZ with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CSZ end.
  pose proof (munch_refl [(addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624))] m) as MU.
  pose proof (munch_refl [(AddrAUS.d_fabsent, AddrAUS.d_fabsent + 1); (AddrAUS.d_fabsent + 8, AddrAUS.d_fabsent + 16);
                          (addr! (AddrAUS.d_fabsent - 1052672), addr! (AddrAUS.d_fabsent - 1052672 + 1048576))]%Z m) as MU3.
  pose proof (munch_refl [(AddrAUS.d_fabsent + 8, AddrAUS.d_fabsent + 16)]%Z m) as MU2.
  pose proof (wmono_refl psegsAUS m) as WM.
  lstep.
  apply K; [exact MU | exact WM | exact MI | exact ST |].
  rewrite trunc0_eq.
  assert (WF' : sys_wf (with_absent (with_size (with_bytes s (s_bytes (file_truncate s 0))) 0) (s_absent s)))
    by (rewrite <- trunc0_eq; apply sys_wf_truncate; [exact WF | lia]).
  replace (s_bytes (file_truncate s 0)) with (s_bytes s) in *
    by (unfold file_truncate; rewrite SZ0; reflexivity).
  destruct KEEP as (CA & CBY & _).
  eapply (sys_cells_afb psegsAUS AddrAUS.d_fabsent _ m _ s (s_absent s) 0 _ WF' (magree_of_munch psegsAUS _ m _ MU3 WM)).
  - intros a Ha H1 H2 H3. unfold PLAN_TAB, SYS_END, FBYTES in *. cbn [outside]. repeat split; try exact I; lia.
  - exact (proj1 SCK).
  - refine (rw_cells_magree psegsAUS _ m _ _ _ (magree_of_munch psegsAUS _ m _ MU2 WM) CA _).
    intros a Ha. cbn [cells_size csize] in Ha. cbn [outside]. split; [lia | exact I].
  - exact CSZ.
  - refine (rw_cells_magree psegsAUS _ m _ _ _ (magree_of_munch psegsAUS _ m _ MU2 WM) CBY _).
    intros a Ha. change (cells_size [CB 1048576 (map (Z_to_bv 8) (s_bytes s))]) with (1048576 + 0)%nat in Ha.
    rewrite Nat.add_0_r, of_nat_1M in Ha. unfold FBYTES in Ha. cbn [outside]. split; [lia | exact I].
Qed.

 

 
Lemma oc_bytes_eq : forall (b : list Z) k, (k <= length b)%nat ->
  map (Z_to_bv 8) (upd_range b 0 (repeat 0 k)) = repeat (Z_to_bv 8 0) k ++ skipn k (map (Z_to_bv 8) b).
Proof.
  intros b k Hk. unfold upd_range. change (Z.to_nat 0) with 0%nat.
  assert (E : firstn (length b - 0) (repeat 0%Z k) = repeat 0%Z k)
    by (apply firstn_all2; rewrite repeat_length, Nat.sub_0_r; exact Hk).
  rewrite E, repeat_length, firstn_O. cbn [app Nat.add]. rewrite map_app, map_repeat, map_skipn'. reflexivity.
Qed.

 
Lemma oc_fb : forall (Q : machine_state -> Prop) ra gp tp t0 t1 t2 s0 a0 a1 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (s : sysS),
  sys_cells psegsAUS AddrAUS.d_fabsent m s -> mem_inv psegsAUS m -> stk psegsAUS m slo SP -> s_size s <> 0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS m SP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots m -> sys_asanA m RNG ->
  (forall ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m',
     munch [(addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624)); (SP - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, SP)] m m' ->
     wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' slo SP ->
     sys_cells psegsAUS AddrAUS.d_fabsent m' (file_truncate s 0) ->
     evtF psegsAUS RNG Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0' t1' t2' s0 (Z_to_bv 64 AddrAUS.d_fabsent) a0' a1' a2' a3' a4' a5' a6' a7'
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      F (Z_to_bv 64 (addr! (AddrAUS.f_open_commit + 0x64))) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 s0 (Z_to_bv 64 AddrAUS.d_fabsent) a0 a1 (Z_to_bv 64 (s_size s)) a3 a4 a5 a6 a7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (Z_to_bv 64 (addr! (AddrAUS.f_open_commit + 0x44))) fc None m (seg_rom psegsAUS)).
Proof.
  intros Q ra gp tp t0 t1 t2 s0 a0 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s
    SC MI ST SZN SZKs RTs RTIs SAS K.
  pose proof LOS as LOS'; pose proof HMLS as HMLS'.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in LOS', HMLS'.
  pose proof (sys_cells_wf _ _ _ _ SC) as WF.
  pose proof WF as WF0. destruct WF0 as (_ & _ & _ & _ & _ & _ & _ & _ & SZR & _).
  pose proof (conj SC I) as SCK.
  destruct SC as (CA & C1 & CT & CBY & CS & _).
  apply rw_cells_app in C1 as [CSZ _].
  clear CT CS.
  match type of CSZ with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CSZ end.
  match type of CBY with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CBY end.
  pose proof (munch_refl [(addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624)); (SP - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, SP)] m) as MU.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MU.
  pose proof (munch_refl [(AddrAUS.d_fabsent, AddrAUS.d_fabsent + 1); (AddrAUS.d_fabsent + 8, AddrAUS.d_fabsent + 16);
                          (addr! (AddrAUS.d_fabsent - 1052672), addr! (AddrAUS.d_fabsent - 1052672 + 1048576));
                          (SP - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, SP)]%Z m) as MU3.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MU3.
  pose proof (wmono_refl psegsAUS m) as WM.
  pose proof (conj CA (conj CSZ I)) as KEEP. clear CA CSZ.
  set (n := zmin (s_size s) FILE_MAX).
  assert (HN : 0 < n <= 1048576) by (unfold n, zmin, FILE_MAX; destruct (s_size s <? 1048576) eqn:E;
                                     [apply Z.ltb_lt in E | apply Z.ltb_ge in E]; lia).
  set (bj := map (Z_to_bv 8) (s_bytes s)) in CBY.
  destruct (rw_cells_CB_split2 psegsAUS _ _ 1048576 bj (Z.to_nat n) (nat_1M_le n ltac:(lia)) CBY) as [CB1 CB2].
  clear CBY.
  lstep. lstep. if_cases K4; zify_cond K4;
    [ replace (Z_to_bv 64 (s_size s)) with (Z_to_bv 64 n)
        by (f_equal; unfold n, zmin, FILE_MAX; replace (s_size s <? 1048576) with true
              by (symmetry; apply Z.ltb_lt; lia); reflexivity)
    | lstep; replace (Z_to_bv 64 1048576) with (Z_to_bv 64 n)
        by (f_equal; unfold n, zmin, FILE_MAX; replace (s_size s <? 1048576) with false
              by (symmetry; apply Z.ltb_ge; lia); reflexivity) ].
  all: lstep; lstep; lstep; lstep.
  all: assert (MAPS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m (SP - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK)
         by (eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.stk_mapped m slo SP); [exact ST | exact IHI | exact LOS | lia]).
  all: pose proof SAS as (SZS1 & AWS1 & WSS1); unfold PLAN_TAB, SYS_END in SZS1, AWS1, WSS1.
  all: lazymatch type of CB1 with rw_cells _ ?mc ?DST _ =>
         assert (SZD1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz psegsAUS mc DST n)
           by (apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0_shz psegsAUS); [lia | lia |];
               lazymatch type of SZS1 with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 _ _ ?P ?LEN =>
                 eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS mc P LEN DST n); [lia | lia | lia | lia | lia | exact SZS1] end);
         assert (AWD1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win mc DST n)
           by (eapply (sok_asan_win_sub mc _ _ DST n AWS1); lia);
         assert (WSD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG DST n)
           by (eapply (sok_win_shad_rng_sub RNG _ _ DST n WSS1); lia);
         assert (RND : rng RNG DST n)
           by (eapply rng_sub; [exact RIMG | lia | lia])
       end.
        
  all: lazymatch type of CB1 with rw_cells _ ?mc ?DST [CB _ ?junk] =>
         eapply evtF_cut;
         [ eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_imemsetXF.imemsetA_spec RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc mc slo
                     SP DST 0 (Z.to_nat n) junk);
           rewrite ?Z2Nat.id by lia;
           first [ exact ST | exact IHI | exact CB1 | exact SZD1 | exact AWD1 | exact RTs | exact RTIs | exact MI
                 | exact SZKs | exact MAPS | exact RIMG | exact RND | exact WSD | reflexivity
                 | (f_equal; lia) | exact RSTKS
                 | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO; lia) | lia ]
         | ]
       end.
  all: cbv beta; intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m'
                             & EMS & MUm & WMm & MIm & DC & SZK2 & ST2); subst ms1.
  all: fix_ret.
  all: change (0 mod 256) with 0 in DC.
  all: pose proof (magree_of_munch psegsAUS _ _ _ MUm WMm) as MG.
  all: destruct KEEP as (CA & CSZ & _).
  all: pose proof (rw_cells_magree psegsAUS _ _ m' _ _ MG CA) as CA2;
       specialize (CA2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; repeat split; try exact I; lia)).
  all: pose proof (rw_cells_magree psegsAUS _ _ m' _ _ MG CSZ) as CSZ2;
       specialize (CSZ2 ltac:(intros x Hx; cbn [cells_size csize] in Hx; cbn [outside]; repeat split; try exact I; lia)).
  all: pose proof (rw_cells_magree psegsAUS _ _ m' _ _ MG CB2) as CB22;
       specialize (CB22 ltac:(intros x Hx; cbn [cells_size csize] in Hx;
                       rewrite Nat.add_0_r, Nat2Z.inj_sub, of_nat_1M in Hx by (exact (nat_1M_le n ltac:(lia)));
                       cbn [outside]; repeat split; try exact I; lia)).
  all: match type of MU with munch ?W ?ma ?mb => match type of MUm with munch _ _ ?mc =>
         assert (MUw : munch W mb mc)
           by (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *; repeat split; try exact I; lia)
       end end.
  all: match type of MU3 with munch ?W ?ma ?mb => match type of MUm with munch _ _ ?mc =>
         assert (MU3w : munch W mb mc)
           by (refine (munch_weaken _ _ _ _ _ MUm); intros x Hx; cbn [outside] in Hx |- *; repeat split; try exact I; lia)
       end end.
  all: pose proof (munch_trans _ _ _ _ MU MUw) as MUt.
  all: pose proof (munch_trans _ _ _ _ MU3 MU3w) as MU3t.
  all: pose proof (wmono_trans psegsAUS _ _ _ WM WMm) as WMt.
  all: pose proof (rw_cells_CB_merge2 psegsAUS m' AddrAUS.d_fbytes _ _ _ _ DC CB22) as M.
  all: assert (LB' : length (s_bytes s) = 1048576%nat)
         by (destruct WF as (LB & _); rewrite LB; unfold FILE_MAX; exact to_nat_1M).
  all: pose proof (nat_1M_le n ltac:(lia)) as HNn.
  all: replace (Z.to_nat n + (1048576 - Z.to_nat n))%nat with 1048576%nat in M by lia.
  all: unfold bj in M; rewrite <- (oc_bytes_eq (s_bytes s) (Z.to_nat n) ltac:(lia)) in M.
  all: clear MUm WMm MG MU MU3 MUw MU3w WM CA CSZ CB1 CB2 CB22 DC ST.
  all: pose proof (conj M (conj CA2 I)) as MK; clear M CA2.
  all: pose proof (munch_refl [(AddrAUS.d_fabsent + 8, AddrAUS.d_fabsent + 16)]%Z m') as MU5;
       pose proof (wmono_refl psegsAUS m') as WM5.
  all: lstep.
  all: apply K; [exact MUt | exact WMt | exact MIm | exact ST2 |].
  all: set (b := upd_range (s_bytes s) 0 (repeat 0 (Z.to_nat n))) in MK.
  all: assert (TB : s_bytes (file_truncate s 0) = b)
         by (unfold file_truncate; fold n; replace (0 <? n) with true by (symmetry; apply Z.ltb_lt; lia);
             rewrite Z.sub_0_r; reflexivity).
  all: rewrite trunc0_eq, TB.
  all: assert (WF' : sys_wf (with_absent (with_size (with_bytes s b) 0) (s_absent s)))
         by (rewrite <- TB, <- trunc0_eq; apply sys_wf_truncate; [exact WF | lia]).
  all: destruct MK as (M & CA2 & _).
  all: eapply (sys_cells_afb psegsAUS AddrAUS.d_fabsent _ m _ s (s_absent s) 0 b WF' (magree_of_munch psegsAUS _ m _ MU3t WMt)).
  all: lazymatch goal with
    | |- forall a, _ =>
        intros a Ha H1 H2 H3; unfold PLAN_TAB, SYS_END, FBYTES in *; cbn [outside]; repeat split; try exact I; lia
    | |- sys_cells _ _ _ _ => exact (proj1 SCK)
    | |- rw_cells _ _ _ [C1 _] =>
        refine (rw_cells_magree psegsAUS _ m' _ _ _ (magree_of_munch psegsAUS _ m' _ MU5 WM5) CA2 _);
        intros a Ha; cbn [cells_size csize] in Ha; cbn [outside]; repeat split; try exact I; lia
    | |- rw_cells _ _ _ [C8 _] => exact CSZ2
    | |- rw_cells _ _ _ [CB _ _] =>
        refine (rw_cells_magree psegsAUS _ m' _ _ _ (magree_of_munch psegsAUS _ m' _ MU5 WM5) M _);
        intros a Ha;
        match type of Ha with context [cells_size ?cs] => change (cells_size cs) with (1048576 + 0)%nat in Ha end;
        rewrite Nat.add_0_r, of_nat_1M in Ha; cbn [outside]; repeat split; try exact I; lia
    end.
Qed.

 
Definition oc_s1 (s : sysS) (flags : Z) : sysS :=
  if s_absent s then file_truncate (with_absent s false) 0
  else if negb (Z.land flags O_TRUNC =? 0) then file_truncate s 0 else s.

Lemma land_ones64_id : forall x, 0 <= x < 2 ^ 64 -> Z.land x 18446744073709551615 = x.
Proof. intros x Hx. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. exact Hx. Qed.

Lemma oc_trunc : forall (Q : machine_state -> Prop) ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte)
    (s : sysS) (flags : Z),
  sys_cells psegsAUS AddrAUS.d_fabsent m s -> mem_inv psegsAUS m -> stk psegsAUS m slo SP -> - 2 ^ 31 <= flags < 2 ^ 31 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS m SP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots m -> sys_asanA m RNG ->
  (forall ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m',
     munch [(addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624)); (SP - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, SP)] m m' ->
     wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' slo SP ->
     sys_cells psegsAUS AddrAUS.d_fabsent m' (oc_s1 s flags) ->
     evtF psegsAUS RNG Q (MS (mkR ra' (Z_to_bv 64 SP) gp tp t0' t1' t2' (Z_to_bv 64 flags) (Z_to_bv 64 AddrAUS.d_fabsent)
                           a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      F (Z_to_bv 64 (addr! (AddrAUS.f_open_commit + 0x64))) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 flags) a1 a2 a3 a4 a5 a6 a7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (Z_to_bv 64 (addr! (AddrAUS.f_open_commit + 0x10))) fc None m (seg_rom psegsAUS)).
Proof.
  intros Q ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s flags
    SC MI ST FL SZKs RTs RTIs SAS K.
  pose proof LOS as LOS'; pose proof HMLS as HMLS'.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in LOS', HMLS'.
  pose proof (sys_cells_wf _ _ _ _ SC) as WF.
  pose proof WF as WF0. destruct WF0 as (_ & _ & _ & _ & _ & _ & _ & _ & SZR & _).
  pose proof (conj SC I) as SCK.
  destruct SC as (CA & C1 & CT & CBY & CS & _).
  apply rw_cells_app in C1 as [CSZ _].
  clear CT CS.
  match type of CSZ with rw_cells _ _ ?A _ => let v := eval vm_compute in A in change A with v in CSZ end.
  pose proof (conj CBY I) as KEEP. clear CBY.
  lstep. lstep. lstep. lstep. lstep.
  if_cases KA; zify_cond KA.
  -  
    assert (AB : s_absent s = false).
    { revert KA. destruct (s_absent s); intro KA; [exfalso; vm_compute in KA; discriminate KA | reflexivity]. }
    lstep. lstep. if_cases KT; zify_cond KT.
    +  
      rewrite land64 in KT by lia.
      apply K; [apply munch_refl | apply wmono_refl | exact MI | exact ST |].
      unfold oc_s1. rewrite AB. unfold O_TRUNC. rewrite KT. exact (proj1 SCK).
    + rewrite land64 in KT by lia.
      assert (E1 : oc_s1 s flags = file_truncate s 0)
        by (unfold oc_s1, O_TRUNC; rewrite AB; replace (Z.land flags 512 =? 0) with false
              by (symmetry; apply Z.eqb_neq; exact KT); reflexivity).
      lstep. lstep. if_cases KZ; zify_cond KZ; try rewrite land_ones64_id in KZ by exact SZR.
      *  
        eapply oc_sz; [exact (proj1 SCK) | exact MI | exact ST | exact KZ |].
        intros m' MU' WM' MI' ST' SC'. rewrite <- E1 in SC'.
        apply K; [refine (munch_weaken _ _ _ _ _ MU'); intros x Hx; exact (conj (proj1 Hx) I)
                 | assumption | assumption | assumption | assumption].
      *  
        eapply oc_fb; [exact (proj1 SCK) | exact MI | exact ST | exact KZ | exact SZKs | exact RTs | exact RTIs | exact SAS |].
        intros ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MU' WM' MI' ST' SC'.
        rewrite <- E1 in SC'. apply K; assumption.
  -  
    assert (AB : s_absent s = true).
    { revert KA. destruct (s_absent s); intro KA; [reflexivity | exfalso; apply KA; vm_compute; reflexivity]. }
    assert (E1 : oc_s1 s flags = file_truncate (with_absent s false) 0) by (unfold oc_s1; rewrite AB; reflexivity).
    pose proof (munch_refl [(addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624)); (SP - OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, SP)] m) as MU.
    pose proof (munch_refl [(AddrAUS.d_fabsent, AddrAUS.d_fabsent + 1)]%Z m) as MUa.
    pose proof (wmono_refl psegsAUS m) as WM.
    lstep. lstep.
    assert (WFa : sys_wf (with_absent (with_size (with_bytes s (s_bytes s)) (s_size s)) false))
      by (replace (with_size (with_bytes s (s_bytes s)) (s_size s)) with s by (destruct s; reflexivity);
          apply sys_wf_absent; exact WF).
    assert (SC1 : sys_cells psegsAUS AddrAUS.d_fabsent m0 (with_absent s false)).
    { replace (with_absent s false) with (with_absent (with_size (with_bytes s (s_bytes s)) (s_size s)) false)
        by (destruct s; reflexivity).
      eapply (sys_cells_afb psegsAUS AddrAUS.d_fabsent _ m _ s false (s_size s) (s_bytes s) WFa
                (magree_of_munch psegsAUS _ m _ MUa WM)).
      - intros a Ha H1 H2 H3. cbn [outside]. repeat split; try exact I; lia.
      - exact (proj1 SCK).
      - exact CA.
      - exact CSZ.
      - refine (rw_cells_magree psegsAUS _ m _ _ _ (magree_of_munch psegsAUS _ m _ MUa WM) (proj1 KEEP) _).
        intros a Ha. change (cells_size [CB 1048576 (map (Z_to_bv 8) (s_bytes s))]) with (1048576 + 0)%nat in Ha.
        rewrite Nat.add_0_r, of_nat_1M in Ha. unfold FBYTES in Ha. cbn [outside]. split; [lia | exact I]. }
     
    lazymatch type of MUa with munch ?W0 ?m0 ?mc =>
      assert (OUTWa : forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO -> outside W0 x)
        by (intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx;
            cbn [outside]; repeat split; try exact I; clear - Hx; lia);
      assert (SZKa : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS mc SP OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK)
        by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in SZKs |- *;
            eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W0 m0 mc); [lia | lia | lia | exact OUTWa | exact SZKs | exact MUa]);
      assert (RTa : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA mc)
        by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeRangesAU.rt_cellsA_munch; [exact RTs | exact MUa | exact WM |];
            intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeRangesAU.A_rt_pages in Hx; cbn [outside]; repeat split; try exact I; clear - Hx; lia);
      pose proof RTIs as RTI1; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots in RTI1;
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in RTI1;
      destruct RTI1 as (RI1 & RI2 & RI3);
      pose proof (rw_cells_magree psegsAUS _ m0 mc _ _ (magree_of_munch psegsAUS W0 m0 mc MUa WM) RI1) as RJ1;
      pose proof (rw_cells_magree psegsAUS _ m0 mc _ _ (magree_of_munch psegsAUS W0 m0 mc MUa WM) RI2) as RJ2;
      pose proof (rw_cells_magree psegsAUS _ m0 mc _ _ (magree_of_munch psegsAUS W0 m0 mc MUa WM) RI3) as RJ3;
      specialize (RJ1 ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I; clear - Hx; lia));
      specialize (RJ2 ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I; clear - Hx; lia));
      specialize (RJ3 ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside]; repeat split; try exact I; clear - Hx; lia));
      assert (RTIa : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots mc)
        by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots; change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS;
            exact (conj RJ1 (conj RJ2 RJ3)));
      assert (SASa : sys_asanA mc RNG)
        by (destruct SAS as (SZS & AWS & WSS); unfold sys_asanA; unfold PLAN_TAB, SYS_END in SZS, AWS, WSS |- *;
            split; [| split; [| exact WSS]];
            [ eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W0 m0 mc); [lia | lia | lia | exact OUTWa | exact SZS | exact MUa]
            | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefXF.asan_win_wmonoX; [exact AWS | exact WM] ])
    end.
    clear CA CSZ KEEP MUa.
    lstep. if_cases KZ; zify_cond KZ; try rewrite land_ones64_id in KZ by exact SZR.
    +  
      eapply oc_fb with (s := with_absent s false);
        [exact SC1 | exact MI | exact ST | exact KZ | exact SZKa | exact RTa | exact RTIa | exact SASa |].
      intros ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m' MU' WM' MI' ST' SC'.
      rewrite <- E1 in SC'. apply K; [exact (munch_trans _ _ _ _ MU MU') | exact (wmono_trans psegsAUS _ _ _ WM WM') |
                                     exact MI' | exact ST' | exact SC'].
    +  
      lstep.
      eapply oc_sz with (s := with_absent s false); [exact SC1 | exact MI | exact ST | exact KZ |].
      intros m' MU' WM' MI' ST' SC'.
      rewrite <- E1 in SC'. apply K; [refine (munch_trans _ _ _ _ MU (munch_weaken _ _ _ _ _ MU'));
                                      intros x Hx; exact (conj (proj1 Hx) I) | exact (wmono_trans psegsAUS _ _ _ WM WM') |
                                     exact MI' | exact ST' | exact SC'].
Qed.

 
Lemma oc_sx32_zero : forall u, - 2 ^ 31 <= u < 2 ^ 31 -> bv_unsigned (sx32 (Z_to_bv 64 u)) = 0 -> u = 0.
Proof.
  intros u Hu H. unfold sx32 in H. rewrite Z_to_bv_unsigned, Z_to_bv_unsigned in H.
  rewrite swrap32_eqL in H. unfold bv_wrap, bv_modulus in H. change (2 ^ Z.of_N 64) with (2 ^ 64) in H.
  Z.div_mod_to_equations. lia.
Qed.

 
Lemma ff_loop : forall (Q : machine_state -> Prop) ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
    s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (ds : list desc) (d : desc)
    (i A : Z) (a3 : word),
  0 <= i -> i + Z.of_nat (length (d :: ds)) = 64 -> A = addr! (AddrAUS.d_fabsent + 88) + 24 * i ->
  Forall (fun x => - 2 ^ 31 <= d_used x < 2 ^ 31) (d :: ds) ->
  rw_cells psegsAUS m A (concat (map desc_cells (d :: ds))) ->
  mem_inv psegsAUS m ->
  (forall j A' a2' a3', first_free (d :: ds) i = Some j -> A' = addr! (AddrAUS.d_fabsent + 88) + 24 * j ->
     evtF psegsAUS RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (3 + j)) (Z_to_bv 64 A')
                           a2' a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 (addr! (AddrAUS.f_open_commit + 0x90))) fc None m (seg_rom psegsAUS))) ->
  (forall a0' a1' a2' a3', first_free (d :: ds) i = None ->
     evtF psegsAUS RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3' a4 a5 a6 a7
                           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 (addr! (AddrAUS.f_open_commit + 0x88))) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (3 + i)) (Z_to_bv 64 A) (Z_to_bv 64 (64 - i))
                        a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (Z_to_bv 64 (addr! (AddrAUS.f_open_commit + 0x70))) fc None m (seg_rom psegsAUS)).
Proof.
  intros Q ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m ds.
  induction ds as [| d' ds IH]; intros d i A a3 HI HL HA HF CS MI KF KN;
    pose proof (Forall_inv HF) as HU; pose proof (Forall_inv_tail HF) as HF'; cbv beta in HU;
    cbn [map concat] in CS; apply rw_cells_app in CS as [CD CR];
    rewrite desc_cells_size in CR; change (Z.of_nat 24) with 24 in CR; unfold desc_cells in CD;
    cbn [length] in HL.
  -  
    lstep. lstep. if_cases KU; zify_cond KU.
    + apply (KF i A); [| exact HA].
      cbn [first_free]. replace (d_used d =? 0) with true by (symmetry; apply Z.eqb_eq; exact (oc_sx32_zero _ HU KU)).
      reflexivity.
    + assert (UN : d_used d <> 0) by (intro E; apply KU; rewrite E; reflexivity).
      lstep. lstep. lstep. lstep. if_cases KN'; zify_cond KN'.
      * exfalso. lia.
      * apply KN. cbn [first_free]. replace (d_used d =? 0) with false by (symmetry; apply Z.eqb_neq; exact UN).
        reflexivity.
  -  
    lstep. lstep. if_cases KU; zify_cond KU.
    + apply (KF i A); [| exact HA].
      cbn [first_free]. replace (d_used d =? 0) with true by (symmetry; apply Z.eqb_eq; exact (oc_sx32_zero _ HU KU)).
      reflexivity.
    + assert (UN : d_used d <> 0) by (intro E; apply KU; rewrite E; reflexivity).
      lstep. lstep. lstep. lstep. if_cases KN'; zify_cond KN'.
      * rewrite (swrap_small (3 + i + 1)) by (cbn [length] in HL; lia).
        replace (3 + i + 1) with (3 + (i + 1)) by lia.
        replace (64 - i + -1) with (64 - (i + 1)) by lia.
        apply (IH d' (i + 1) (A + 24)).
        -- lia.
        -- cbn [length] in HL |- *. lia.
        -- lia.
        -- exact HF'.
        -- exact CR.
        -- exact MI.
        -- intros j A' a2' a3' FF HA'. apply (KF j A'); [| exact HA'].
           cbn [first_free]. replace (d_used d =? 0) with false by (symmetry; apply Z.eqb_neq; exact UN). exact FF.
        -- intros a0' a1' a2' a3' FF. apply KN.
           cbn [first_free]. replace (d_used d =? 0) with false by (symmetry; apply Z.eqb_neq; exact UN). exact FF.
      * exfalso. cbn [length] in HL. lia.
Qed.

 
Definition oc_slot_res (s : sysS) (flags : Z) : Z * sysS :=
  match first_free (firstn (Z.to_nat NFD) (s_fds s)) 0 with
  | Some i => (FD_BASE + i, set_slot s i (mkDesc 1 (Z.land flags O_ACCMODE) (Z.land flags OPEN_STATUS_BITS)
                                                (b2z (negb (Z.land flags O_CLOEXEC =? 0))) 0))
  | None => (-1, s)
  end.

Lemma land_ones64_mod : forall x, Z.land x 18446744073709551615 = x mod 2 ^ 64.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). apply Z.land_ones. lia. Qed.

 
Lemma cloexec_bit : forall x,
  Z.shiftr (Z.land (Z.shiftl (Z.land x 18446744073709551615) 44) 18446744073709551615) 63
  = b2z (negb (Z.land x O_CLOEXEC =? 0)).
Proof.
  intros x.
  set (y := Z.land (Z.shiftl (Z.land x 18446744073709551615) 44) 18446744073709551615).
  assert (Y : 0 <= y < 2 ^ 64) by (unfold y; rewrite (land_ones64_mod (Z.shiftl _ 44)); apply Z.mod_pos_bound; lia).
  assert (B : Z.testbit y 63 = Z.testbit x 19).
  { unfold y. rewrite !land_ones64_mod. rewrite Z.mod_pow2_bits_low by lia. rewrite Z.shiftl_spec by lia.
    replace (63 - 44) with 19 by lia. rewrite Z.mod_pow2_bits_low by lia. reflexivity. }
  assert (S : Z.shiftr y 63 = Z.b2z (Z.testbit y 63)).
  { rewrite Z.testbit_spec' by lia. rewrite Z.shiftr_div_pow2 by lia. symmetry. apply Z.mod_small.
    split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
  rewrite S, B. replace O_CLOEXEC with (2 ^ 19) by reflexivity. rewrite (land_bit x 19) by lia.
  destruct (Z.testbit x 19); reflexivity.
Qed.

Lemma open_commit_split : forall s flags, open_commit s flags = oc_slot_res (oc_s1 s flags) flags.
Proof. intros s flags. reflexivity. Qed.

Lemma oc_slot : forall (Q : machine_state -> Prop) ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte)
    (s : sysS) (flags lo hi : Z),
  sys_cells psegsAUS AddrAUS.d_fabsent m s -> mem_inv psegsAUS m -> stk psegsAUS m lo hi -> - 2 ^ 31 <= flags < 2 ^ 31 ->
  (forall s0' a1' a2' a3' a4' m',
     munch [(addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624))] m m' ->
     wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo hi ->
     sys_cells psegsAUS AddrAUS.d_fabsent m' (snd (oc_slot_res s flags)) ->
     evtF psegsAUS RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0' (Z_to_bv 64 AddrAUS.d_fabsent) (Z_to_bv 64 (fst (oc_slot_res s flags)))
                           a1' a2' a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 (addr! (AddrAUS.f_open_commit + 0xc0))) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 flags) (Z_to_bv 64 AddrAUS.d_fabsent) a0 a1 a2 a3 a4 a5 a6 a7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (Z_to_bv 64 (addr! (AddrAUS.f_open_commit + 0x64))) fc None m (seg_rom psegsAUS)).
Proof.
  intros Q ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s flags lo hi
    SC MI ST FL K.
  pose proof (sys_cells_wf _ _ _ _ SC) as WF.
  pose proof (sys_cells_fds _ _ _ _ SC) as FD.
  pose proof (conj SC I) as SCK. clear SC.
  pose proof WF as WF0. destruct WF0 as (_ & _ & LF & _ & _ & _ & _ & _ & _ & _ & _ & _ & FR0).
  assert (FU : Forall (fun x => - 2 ^ 31 <= d_used x < 2 ^ 31) (s_fds s))
    by (eapply Forall_impl; [| exact FR0]; intros x Hx; exact (proj1 Hx)).
  assert (FN : firstn (Z.to_nat NFD) (s_fds s) = s_fds s) by (apply firstn_all2; rewrite LF; lia).
  lstep. lstep. lstep.
  remember (s_fds s) as fds eqn:EF.
  destruct fds as [| d ds]; [cbn in LF; unfold NFD in LF; discriminate |].
  eapply ff_loop with (ds := ds) (d := d) (i := 0) (A := addr! (AddrAUS.d_fabsent + 88)).
  - lia.
  - rewrite LF. reflexivity.
  - reflexivity.
  - exact FU.
  - exact FD.
  - exact MI.
  -  
    intros j A' a2' a3' FF HA'.
    assert (Hj : 0 <= j < NFD).
    { pose proof (first_free_range _ _ _ FF) as R. rewrite LF in R. unfold NFD in *.
      change (Z.of_nat (Z.to_nat 64)) with 64 in R. lia. }
    pose proof (proj1 (sys_cells_slot psegsAUS AddrAUS.d_fabsent m s j WF Hj) (proj1 SCK)) as SL.
    destruct SL as (_ & _ & _ & _ & _ & _ & CDj & _).
    unfold desc_cells in CDj.
    match type of CDj with rw_cells _ _ ?X _ => replace X with A' in CDj by lia end.
    set (d' := mkDesc 1 (Z.land flags O_ACCMODE) (Z.land flags OPEN_STATUS_BITS)
                      (b2z (negb (Z.land flags O_CLOEXEC =? 0))) 0).
    assert (OR : oc_slot_res s flags = (3 + j, set_slot s j d'))
      by (unfold oc_slot_res; rewrite <- EF, FN, FF; reflexivity).
    rewrite OR in K. cbn [fst snd] in K.
    clear FD.
    assert (Hj' : 0 <= j < 64) by (unfold NFD in Hj; lia).
    pose proof (munch_refl [(addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624))] m) as MU.
    pose proof (munch_refl [(A', A' + 24)] m) as MUs.
    pose proof (wmono_refl psegsAUS m) as WM.
    lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep. lstep.
    rewrite !land64 in CDj by lia. rewrite cloexec_bit in CDj.
    apply K; [exact MU | exact WM | exact MI | exact ST |].
    refine (sys_cells_set_slot psegsAUS AddrAUS.d_fabsent _ m _ s j d' WF Hj _ (magree_of_munch psegsAUS _ m _ MUs WM) _
              (proj1 SCK) _).
    + unfold desc_ok, d'. cbn [d_used d_acc d_status d_cloexec d_off].
      unfold O_ACCMODE, OPEN_STATUS_BITS, O_APPEND, O_NONBLOCK. change (Z.lor 1024 2048) with 3072.
      pose proof (land_mask_range flags 3 ltac:(lia)). pose proof (land_mask_range flags 3072 ltac:(lia)).
      pose proof (b2z_range (negb (Z.land flags O_CLOEXEC =? 0))). repeat split; lia.
    + intros a Ha Hn. cbn [outside]. split; [lia | exact I].
    + refine (rwc_at _ _ _ _ _ _ CDj). lia.
  -  
    intros a0' a1' a2' a3' FF.
    lstep. lstep.
    assert (OR : oc_slot_res s flags = (-1, s)) by (unfold oc_slot_res; rewrite <- EF, FN, FF; reflexivity).
    rewrite OR in K. cbn [fst snd] in K.
    apply K; [apply munch_refl | apply wmono_refl | exact MI | exact ST | exact (proj1 SCK)].
Qed.

End FP1.

Section FP2.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
Variable RNG : footprint.
Hypothesis RIMG : rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo).

Lemma open_commit_walk : forall (Q : machine_state -> Prop) ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte)
    (s : sysS) (flags lo : Z),
  sys_cells psegsAUS AddrAUS.d_fabsent m s -> mem_inv psegsAUS m -> - 2 ^ 31 <= flags < 2 ^ 31 ->
  stk psegsAUS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - (32 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK) ->
  (addr! (AddrAUS.d_fabsent + 1624) <= bv_unsigned sp - (32 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK) \/ bv_unsigned sp <= addr! (AddrAUS.d_fabsent - 1054208)) ->
  AddrAUS.img_hi <= lo -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= bv_unsigned sp - (32 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK) -> bv_unsigned sp <= 2 ^ 47 ->
  bv_unsigned sp mod 16 = 0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS m (bv_unsigned sp) (32 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots m -> sys_asanA m RNG ->
  rng RNG lo (bv_unsigned sp - lo) ->
  (forall t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m',
     munch [(bv_unsigned sp - (32 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK), bv_unsigned sp);
            (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624))] m m' ->
     wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo (bv_unsigned sp) ->
     sys_cells psegsAUS AddrAUS.d_fabsent m' (snd (open_commit s flags)) ->
     evtF psegsAUS RNG Q (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (fst (open_commit s flags)))
                           a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                      F (ret_pc ra) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 flags) a1 a2 a3 a4 a5 a6 a7
                        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   F (Z_to_bv 64 AddrAUS.f_open_commit) fc None m (seg_rom psegsAUS)).
Proof.
  intros Q ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m s
    flags lo SC MI FL ST LO SEP IHI HML S47 S16 SZK RT RTI SAS RSTK K.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in LO, SEP, HML, SZK.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in HML.
  destruct SAS as (SZS & AWS & WSS).
  rewrite open_commit_split in K.
  pose proof (munch_refl [(bv_unsigned sp - (32 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK), bv_unsigned sp);
                          (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624))] m) as MU.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MU.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)] m) as MU2.
  pose proof (wmono_refl psegsAUS m) as WM.
  pose proof (conj SC I) as SCK. clear SC.
  carve_frame 32%nat ST.
  lstep. lstep. lstep. lstep.
  match goal with |- context [MS _ _ _ _ _ ?m1 _] =>
    assert (SC1 : sys_cells psegsAUS AddrAUS.d_fabsent m1 s)
      by (apply (sys_cells_magree psegsAUS _ _ m _ _ (magree_of_munch psegsAUS _ m _ MU2 WM)); [| exact (proj1 SCK)];
          intros ? Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP; lia)
  end.
   
  lazymatch type of MU2 with munch ?W0 ?m0 ?mc => lazymatch type of HML with _ <= _ - (32 + ?K) =>
    assert (OUTW : forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO -> outside W0 x)
      by (intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx;
          cbn [outside]; repeat split; try exact I; clear - Hx HML; lia);
    assert (SZKA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS mc (bv_unsigned sp) (32 + K))
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZK |- *;
          eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W0 m0 mc); [lia | lia | lia | exact OUTW | exact SZK | exact MU2]);
    assert (SZK1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS mc (bv_unsigned sp + -32) K)
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZKA |- *;
          eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS mc (bv_unsigned sp - (32 + K)) (32 + K));
          [lia | lia | lia | lia | lia | exact SZKA]);
    assert (RT1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA mc)
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeRangesAU.rt_cellsA_munch; [exact RT | exact MU2 | exact WM |];
          intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeRangesAU.A_rt_pages in Hx; cbn [outside]; repeat split; try exact I; lia);
    pose proof RTI as RTI1; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots in RTI1;
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in RTI1;
    destruct RTI1 as (RI1 & RI2 & RI3);
    pose proof (rw_cells_magree psegsAUS _ m0 mc _ _ (magree_of_munch psegsAUS W0 m0 mc MU2 WM) RI1) as RJ1;
    pose proof (rw_cells_magree psegsAUS _ m0 mc _ _ (magree_of_munch psegsAUS W0 m0 mc MU2 WM) RI2) as RJ2;
    pose proof (rw_cells_magree psegsAUS _ m0 mc _ _ (magree_of_munch psegsAUS W0 m0 mc MU2 WM) RI3) as RJ3;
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
          [ eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W0 m0 mc); [lia | lia | lia | exact OUTW | exact SZS | exact MU2]
          | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefXF.asan_win_wmonoX; [exact AWS | exact WM] ])
  end end.
  eapply (oc_trunc RNG RIMG lo (bv_unsigned sp + -32));
    [ exact IHI | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK; lia) | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO; lia) | lia
    | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK; eapply rng_sub; [exact RSTK | lia | lia])
    | exact SC1 | exact MI | exact ST | exact FL | exact SZK1 | exact RT1 | exact RTI2 | exact SAS1 |].
  intros ra' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m2 MUa WMa MIa STa SCa.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MUa.
  eapply (oc_slot RNG RIMG); [exact SCa | exact MIa | exact STa | exact FL |].
  intros s0' b1 b2 b3 b4 m3 MUb WMb MIb STb SCb.
   
  pose proof (rw_cells_magree psegsAUS _ _ _ _ _ (magree_of_munch psegsAUS _ _ _ MUa WMa) FR) as FR2.
  specialize (FR2 ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside];
                        repeat split; try exact I; destruct SEP; lia)).
  pose proof (rw_cells_magree psegsAUS _ _ _ _ _ (magree_of_munch psegsAUS _ _ _ MUb WMb) FR2) as FR3.
  specialize (FR3 ltac:(intros x Hx; cbn [cells_size csize Nat.add] in Hx; cbn [outside];
                        repeat split; try exact I; destruct SEP; lia)).
  clear FR FR2 ST STa SC1 SCa MIa.
  match type of MU with munch ?W _ ?m1 =>
    assert (MUa' : munch W m1 m2)
      by (refine (munch_weaken _ _ _ _ _ MUa); intros x Hx; cbn [outside] in Hx |- *; repeat split; try exact I; lia);
    assert (MUb' : munch W m2 m3)
      by (refine (munch_weaken _ _ _ _ _ MUb); intros x Hx; cbn [outside] in Hx |- *; repeat split; try exact I; lia)
  end.
  pose proof (munch_trans _ _ _ _ (munch_trans _ _ _ _ MU MUa') MUb') as MUt.
  pose proof (wmono_trans psegsAUS _ _ _ (wmono_trans psegsAUS _ _ _ WM WMa) WMb) as WMt.
  clear MU MU2 MUa MUb MUa' MUb' WM WMa WMb.
  lstep. lstep. lstep. lstep. lstep.
  release_frame FR3 STb (bv_unsigned sp).
  apply K; [exact MUt | exact WMt | exact MIb | exact STb | exact SCb].
Qed.

Lemma oc_range : forall s flags, 0 <= open_check s flags <= 24.
Proof.
  intros s flags. unfold open_check, EINVAL, EMFILE, ENOENT, EEXIST.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; lia.
Qed.

End FP2.

Section SoIcpt.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

Lemma tramp_sysm_openSAU_walk : TrampSysStmt4SAU.tramp_sysm_openSAU_stmt4.
Proof.
  unfold TrampSysStmt4SAU.tramp_sysm_openSAU_stmt4. intros until lo. intros PRE EPRE -> FL ICP EAM RIMG RSTK RERR.
  unfold SYSM_OPEN_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in PRE, EPRE, ICP.
  destruct ICP as (IHI & HML & S47 & S16 & SZK & RT & RTI & (SZS & AWS & WSS)).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in HML.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in EAM.
  destruct PRE as (SC & ST & LO & MI & SEP & TP).
  destruct EPRE as (ERR & SEP1 & SEP3).
  unfold SYS_END, PLAN_TAB in SEP, SEP3.
  destruct (sysm_open s (bv_unsigned errv) flags) as [[r e'] s'] eqn:MODEL.
  pose proof (munch_refl [(bv_unsigned sp - SYSM_OPEN_DEPTH_A, bv_unsigned sp);
                          (addr! (AddrAUS.d_fabsent - 1054208), addr! (AddrAUS.d_fabsent + 1624));
                          stk_shadow_ivlA sp SYSM_OPEN_DEPTH_A;
                          (errno_addr tp, errno_addr tp + 4)]%Z m) as MU.
  unfold stk_shadow_ivlA, SYSM_OPEN_DEPTH_A, SYS_ICPT_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MU.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m) as MUF.
  pose proof (munch_refl [(bv_unsigned sp - 32, bv_unsigned sp); (errno_addr tp, errno_addr tp + 4)]%Z m) as MU2.
  pose proof (wmono_refl psegsAUS m) as WM.
  pose proof (conj SC I) as SCK. clear SC.
  unfold entry_ms.
  carve_frame 32%nat ST.
  lstep. lstep. lstep. lstep. lstep. lstep.
  match goal with |- context [MS _ _ _ _ _ ?m1 _] =>
    assert (SC1 : sys_cells psegsAUS AddrAUS.d_fabsent m1 s)
      by (apply (sys_cells_magree psegsAUS _ _ m _ _ (magree_of_munch psegsAUS _ m _ MU2 WM)); [| exact (proj1 SCK)];
          intros ? Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I;
          destruct SEP, SEP1, SEP3; lia)
  end.
   
  lazymatch type of MUF with munch ?W0 ?m0 ?mc => lazymatch type of HML with _ <= _ - (32 + ?K) =>
    assert (OUTW : forall x, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB <= x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO -> outside W0 x)
      by (intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx;
          cbn [outside]; repeat split; try exact I; clear - Hx HML; lia);
    assert (SZKA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS mc (bv_unsigned sp) (32 + K))
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZK |- *;
          eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W0 m0 mc); [lia | lia | lia | exact OUTW | exact SZK | exact MUF]);
    assert (SZK1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 psegsAUS mc (bv_unsigned sp + -32) K)
      by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZKA |- *;
          eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ShadowKitA.shz0_sub psegsAUS mc (bv_unsigned sp - (32 + K)) (32 + K));
          [lia | lia | lia | lia | lia | exact SZKA]);
    assert (RT1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA mc)
      by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeRangesAU.rt_cellsA_munch; [exact RT | exact MUF | exact WM |];
          intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeRangesAU.A_rt_pages in Hx; cbn [outside]; repeat split; try exact I; lia);
    pose proof RTI as RTI1; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeIF6a.rt_imem_slots in RTI1;
    change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in RTI1;
    destruct RTI1 as (RI1 & RI2 & RI3);
    pose proof (rw_cells_magree psegsAUS _ m0 mc _ _ (magree_of_munch psegsAUS W0 m0 mc MUF WM) RI1) as RJ1;
    pose proof (rw_cells_magree psegsAUS _ m0 mc _ _ (magree_of_munch psegsAUS W0 m0 mc MUF WM) RI2) as RJ2;
    pose proof (rw_cells_magree psegsAUS _ m0 mc _ _ (magree_of_munch psegsAUS W0 m0 mc MUF WM) RI3) as RJ3;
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
          [ eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W0 m0 mc); [lia | lia | lia | exact OUTW | exact SZS | exact MUF]
          | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_aefXF.asan_win_wmonoX; [exact AWS | exact WM] ])
  end end.
  clear MUF.
  eapply (open_check_walk RNG RIMG); [exact SC1 | exact MI | exact FL |].
  intros a1' a2' a3' a4' a5'.
  fix_ret.
  lstep. if_cases KC; zify_cond KC.
  -  
    assert (OC0 : open_check s flags = 0)
      by (rewrite land_ones64_id in KC by (pose proof (oc_range s flags); lia); exact KC).
    unfold sysm_open in MODEL. cbv zeta in MODEL. rewrite OC0 in MODEL. cbn [Z.eqb negb] in MODEL.
    destruct (open_commit s flags) as [fd sc] eqn:OCM. injection MODEL as <- <- <-.
    lstep. lstep. lstep. lstep. lstep. lstep.
    release_frame FR ST (bv_unsigned sp).
    eapply (open_commit_walk RNG RIMG);
      [ exact SC1 | exact MI | exact FL | exact ST | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK; lia) | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK; lia)
      | exact IHI | (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO; lia) | lia | exact S16 | exact SZKA | exact RT1 | exact RTI2 | exact SAS1
      | exact RSTK |].
    intros t0' t1' t2' b1 b2 b3 b4 b5 b6 b7 t3' t4' t5' t6' m' MUc WMc MIc STc SCc.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in MUc.
    rewrite OCM in SCc |- *. cbn [fst snd] in SCc |- *.
    match type of MU with munch ?W _ ?m1 =>
      assert (MUc' : munch W m1 m')
        by (refine (munch_weaken _ _ _ _ _ MUc); intros x Hx; cbn [outside] in Hx |- *; repeat split; try exact I; lia)
    end.
    apply evtF_done. unfold sys_postA.
    do 15 eexists. split; [reflexivity |].
    split; [exact (munch_trans _ _ _ _ MU MUc') |].
    split; [exact (wmono_trans psegsAUS _ _ _ WM WMc) |].
    split; [exact MIc |]. split; [exact STc |].
    split; [ unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZKA |- *;
             lazymatch type of MUc with munch ?W4 ?m4 ?mf =>
               refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W4 m4 mf _ _ _ _ _ _ SZKA MUc);
               [ lia | lia | lia
               | intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx; cbn [outside];
                 repeat split; try exact I; clear - Hx HML; lia ]
             end |].
    split; [exact SCc |].
    try rewrite Z_to_bv_unsigned_id.
    refine (rw_cells_magree psegsAUS _ _ m' _ _ (magree_of_munch psegsAUS _ _ m' MUc WMc) ERR _).
    intros a Ha. cbn [cells_size csize] in Ha. cbn [outside]. repeat split; try exact I; destruct SEP1, SEP3; lia.
  -  
    assert (OCN : open_check s flags <> 0) by (intro E; apply KC; rewrite E; reflexivity).
    unfold sysm_open in MODEL. cbv zeta in MODEL.
    replace (open_check s flags =? 0) with false in MODEL by (symmetry; apply Z.eqb_neq; exact OCN).
    cbn [negb] in MODEL. injection MODEL as <- <- <-.
    repeat lstep.
    release_frame FR ST (bv_unsigned sp).
    apply evtF_done. unfold sys_postA.
    do 15 eexists. split; [reflexivity |].
    split; [exact MU |]. split; [exact WM |]. split; [exact MI |]. split; [exact ST |].
    split; [ unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 in SZK |- *;
             lazymatch type of MU2 with munch ?W4 ?m4 ?mf =>
               refine (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_u32.shz0_munch psegsAUS W4 m4 mf _ _ _ _ _ _ SZK MU2);
               [ lia | lia | lia
               | intros x Hx; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO in Hx; cbn [outside];
                 repeat split; try exact I; clear - Hx HML EAM; lia ]
             end |].
    split; [| exact ERR].
    apply (sys_cells_magree psegsAUS _ _ m _ _ (magree_of_munch psegsAUS _ m _ MU2 WM)); [| exact (proj1 SCK)].
    intros ? Ha; unfold PLAN_TAB, SYS_END in Ha; cbn [outside]; repeat split; try exact I; destruct SEP, SEP1, SEP3; lia.
Qed.

End SoIcpt.

Theorem tramp_sysm_openSAU_spec : forall (rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT), TrampSysStmt4SAU.tramp_sysm_openSAU_stmt4.
Proof. intros rc. exact (@tramp_sysm_openSAU_walk rc). Qed.
