(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition SU_T1_ENTRY : Z := (addr! (AddrUS.f_target_run + 0xb8)).

Lemma u_rw_eqaSU : forall m a b cs, rw_cells psegsUS m a cs -> a = b -> rw_cells psegsUS m b cs.
Proof. intros m a b cs H E. subst b. exact H. Qed.

 
Definition band_ofSU (zs : list Z) : list cell :=
  [C8 (Z_to_bv 64 (nth 0 zs 0)); C8 (Z_to_bv 64 (nth 1 zs 0)); C8 (Z_to_bv 64 (nth 2 zs 0)); C8 (Z_to_bv 64 (nth 3 zs 0));
   C8 (Z_to_bv 64 (nth 4 zs 0)); C8 (Z_to_bv 64 (nth 5 zs 0)); C8 (Z_to_bv 64 (nth 6 zs 0)); C8 (Z_to_bv 64 (nth 7 zs 0));
   C8 (Z_to_bv 64 (nth 8 zs 0)); C8 (Z_to_bv 64 (nth 9 zs 0)); C8 (Z_to_bv 64 (nth 10 zs 0)); C8 (Z_to_bv 64 (nth 11 zs 0));
   C8 (Z_to_bv 64 (nth 12 zs 0)); C8 (Z_to_bv 64 (nth 13 zs 0)); C8 (Z_to_bv 64 (nth 14 zs 0)); C8 (Z_to_bv 64 (nth 15 zs 0))].

Lemma band_ofSU_zcells : forall zs, length zs = 16%nat -> zcells zs = band_ofSU zs.
Proof. intros zs L. do 17 (destruct zs as [|? zs]; [cbn in L; try lia|]); [| cbn in L; lia]. reflexivity. Qed.

 
Definition t0_bandSU (zs : list Z) (payA PL seed L : Z) : list Z :=
  [nth 0 zs 0; nth 1 zs 0; nth 2 zs 0; nth 3 zs 0; nth 4 zs 0; nth 5 zs 0; nth 6 zs 0; nth 7 zs 0; nth 8 zs 0;
   payA; PL; seed; nth 12 zs 0; L; nth 14 zs 0; nth 15 zs 0].

 
Lemma frame_recastSU : forall m A junk, rw_cells psegsUS m A [CB 1184 junk] ->
  exists (scr : list byte) (zs : list Z) (line vjunk : list byte) (svj : list Z),
    rw_cells psegsUS m A [CB 64 scr] /\ rw_cells psegsUS m (A + 64) (band_ofSU zs) /\ length zs = 16%nat
    /\ rw_cells psegsUS m (A + 192) [CB 240 line] /\ rw_cells psegsUS m (A + 432) [CB 648 vjunk]
    /\ rw_cells psegsUS m (A + 1080) (zcells svj) /\ length svj = 13%nat.
Proof.
  intros m A junk H.
  assert (L : length junk = 1184%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  set (s1 := skipn 64 junk). set (s2 := skipn 128 s1). set (s3 := skipn 240 s2). set (s4 := skipn 648 s3).
  assert (R : rw_cells psegsUS m A ([CB 64 (firstn 64 junk)] ++ CB (8 * 16) (firstn 128 s1) ::
              ([CB 240 (firstn 240 s2); CB 648 (firstn 648 s3)] ++ CB (8 * 13) s4 :: []))).
  { eapply rw_cells_recast; [exact H| | | reflexivity].
    - subst s1 s2 s3 s4. cbn. rewrite !length_firstn, !length_skipn. repeat split; lia.
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r.
      subst s4. rewrite (firstn_skipn 648 s3).
      subst s3. rewrite (firstn_skipn 240 s2).
      subst s2. rewrite (firstn_skipn 128 s1).
      subst s1. rewrite (firstn_skipn 64 junk). reflexivity. }
  apply rw_cells_cb_wordsSU in R.
  rewrite (app_assoc [CB 64 (firstn 64 junk)] (zcells (zjunks 16 (firstn 128 s1)))) in R.
  rewrite (app_assoc ([CB 64 (firstn 64 junk)] ++ zcells (zjunks 16 (firstn 128 s1))) [_; _]) in R.
  apply rw_cells_cb_wordsSU in R. rewrite app_nil_r in R.
  apply (proj1 (rw_cells_app psegsUS m A _ _)) in R. destruct R as [R R5].
  apply (proj1 (rw_cells_app psegsUS m A _ _)) in R. destruct R as [R R34].
  apply (proj1 (rw_cells_app psegsUS m A _ _)) in R. destruct R as [R1 R2].
  rewrite ?cells_size_app, ?zcells_size, ?zjunks_length in R5. rewrite ?cells_size_app, ?zcells_size, ?zjunks_length in R34.
  rewrite ?cells_size_app, ?zcells_size, ?zjunks_length in R2.
  cbn [cells_size csize app length Nat.mul Nat.add] in R5, R34, R2.
  apply (proj1 (rw_cells_app psegsUS m _ [_] [_])) in R34. destruct R34 as [R3 R4]. cbn [cells_size csize Nat.add] in R4.
  exists (firstn 64 junk), (zjunks 16 (firstn 128 s1)), (firstn 240 s2), (firstn 648 s3), (zjunks 13 s4).
  split; [exact R1|]. split; [rewrite <- band_ofSU_zcells by apply zjunks_length; eapply u_rw_eqaSU; [exact R2| lia]|].
  split; [apply zjunks_length|].
  split; [eapply u_rw_eqaSU; [exact R3| lia]|].
  split; [eapply u_rw_eqaSU; [exact R4| lia]|].
  split; [eapply u_rw_eqaSU; [exact R5| lia]| apply zjunks_length].
Qed.

 
Definition t0_c0SU (L : Z) (cfg : list byte) : Z := if L =? 0 then 0 else zbyte_at cfg 0.
Definition t0_seedSU (L : Z) (cfg : list byte) : Z := if L <? 2 then SU_RNG_XOR else Z.lxor (zbyte_at cfg 1) SU_RNG_XOR.

Lemma t0_c0SU_range : forall L cfg, 0 <= t0_c0SU L cfg < 256.
Proof. intros. unfold t0_c0SU. destruct (L =? 0); [lia| apply zbyte_at_range]. Qed.

 
Lemma tr_T0SU : forall (Q : machine_state -> Prop) (psp lo cfgA L payA PL : Z) (cfg : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  AddrUS.img_hi + 1184 <= psp -> psp <= 2^47 -> psp mod 16 = 0 -> stk psegsUS m lo psp -> lo + 1184 <= psp ->
  0 < cfgA -> cfgA + L < 2^64 -> 0 <= L -> 0 <= payA < 2^64 -> 0 <= PL < 2^64 ->
  u8ro psegsUS m cfgA cfg -> Z.of_nat (length cfg) = L -> (cfgA + L <= lo \/ psp <= cfgA) -> mem_inv psegsUS m ->
  (forall (m' : word -> option byte) (scr : list byte) (zs : list Z) (line vjunk : list byte) (y12 y13 : word),
     length zs = 16%nat ->
     rw_cells psegsUS m' (psp - 1184) [CB 64 scr] ->
     rw_cells psegsUS m' (psp - 1184 + 64) (band_ofSU (t0_bandSU zs payA PL (t0_seedSU L cfg) L)) ->
     rw_cells psegsUS m' (psp - 1184 + 192) [CB 240 line] ->
     rw_cells psegsUS m' (psp - 1184 + 432) [CB 648 vjunk] ->
     rw_cells psegsUS m' (psp - 1184 + 1080) (saves_cells s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
     stk psegsUS m' lo (psp - 1184) -> u8ro psegsUS m' cfgA cfg ->
     munch [(psp - 1184, psp)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR (Z_to_bv 64 SU_T1_ENTRY) (Z_to_bv 64 (psp - 1184)) gp tp t0 t1 t2 (Z_to_bv 64 (t0_c0SU L cfg)) s1
                        (Z_to_bv 64 (if L <? 3 then 0 else cfgA + 2)) (Z_to_bv 64 (if L <? 3 then 0 else L - 2)) y12 y13 a4 a5 a6 a7
                        s2 s3 (Z_to_bv 64 cfgA) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 SU_AEF_EXTEND) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR ra (Z_to_bv 64 psp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 cfgA) (Z_to_bv 64 L) (Z_to_bv 64 payA) (Z_to_bv 64 PL) a4 a5 a6 a7
                     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 SU_TARGET_RUN) fc None m (seg_rom psegsUS)).
Proof.
  intros until t6. intros SP0 SPB SP16 ST LO CA0 CB0 LR PR PLR PB PLEN SEP MI K. unfold SU_TARGET_RUN, SU_AEF_EXTEND, SU_T1_ENTRY in *.
  pose proof (munch_refl [(psp - 1184, psp)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
   
  zstep. carve_frame 1184%nat ST.
  destruct (frame_recastSU m _ junk FR) as (scr & zs & line & vjunk & svj & SC & BD & ZL & LN & VJ & SV & SVL). clear FR.
  do 14 (destruct svj as [|? svj]; [cbn in SVL; try lia|]); [| cbn in SVL; lia]. unfold zcells in SV. unfold band_ofSU in BD.
  replace (psp + -1184 + 64) with (psp + -1120) in BD by lia. replace (psp + -1184 + 192) with (psp + -992) in LN by lia.
  replace (psp + -1184 + 432) with (psp + -752) in VJ by lia. replace (psp + -1184 + 1080) with (psp + -104) in SV by lia.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
   
  assert (TAIL : forall (mA : word -> option byte) (c0v seed : Z) (y10 y11 y12 y13 : word),
    c0v = t0_c0SU L cfg -> seed = t0_seedSU L cfg ->
    rw_cells psegsUS mA (psp + -1120) (band_ofSU (t0_bandSU zs payA PL seed L)) ->
    rw_cells psegsUS mA (psp + -104) [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    stk psegsUS mA lo (psp + -1184) -> u8ro psegsUS mA cfgA cfg -> munch [(psp - 1184, psp)] m mA -> wmono psegsUS m mA -> mem_inv psegsUS mA ->
    rw_cells psegsUS mA (psp + -1184) [CB 64 scr] -> rw_cells psegsUS mA (psp + -992) [CB 240 line] ->
    rw_cells psegsUS mA (psp + -752) [CB 648 vjunk] ->
    evt psegsUS Q (MS (mkR ra (Z_to_bv 64 (psp + -1184)) gp tp t0 t1 t2 (Z_to_bv 64 c0v) s1 y10 y11 y12 y13 a4 a5 a6 a7
                       s2 s3 (Z_to_bv 64 cfgA) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrUS.f_target_run + 0x8c))) fc None mA (seg_rom psegsUS))).
  { intros mA c0v seed y10 y11 y12 y13 -> -> BD1 SV1 ST1 PB1 MU1 WM1 MI1 SC1 LN1 VJ1.
    pose proof (t0_c0SU_range L cfg) as C0R.
    assert (KM :
      evt psegsUS Q (MS (mkR (Z_to_bv 64 (addr! (AddrUS.f_target_run + 0xb8))) (Z_to_bv 64 (psp + -1184)) gp tp t0 t1 t2 (Z_to_bv 64 (t0_c0SU L cfg)) s1
                        (Z_to_bv 64 (if L <? 3 then 0 else cfgA + 2)) (Z_to_bv 64 (if L <? 3 then 0 else L - 2)) y12 y13 a4 a5 a6 a7
                        s2 s3 (Z_to_bv 64 cfgA) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrUS.f_tramp_alloc_extend) fc None mA (seg_rom psegsUS))).
    { replace (psp + -1184) with (psp - 1184) by lia.
      eapply (K mA scr zs line vjunk y12 y13 ZL);
        [ replace (psp - 1184) with (psp + -1184) by lia; exact SC1
        | replace (psp - 1184 + 64) with (psp + -1120) by lia; exact BD1
        | replace (psp - 1184 + 192) with (psp + -992) by lia; exact LN1
        | replace (psp - 1184 + 432) with (psp + -752) by lia; exact VJ1
        | replace (psp - 1184 + 1080) with (psp + -104) by lia; unfold saves_cells; exact SV1
        | replace (psp - 1184) with (psp + -1184) by lia; exact ST1| exact PB1| exact MU1| exact WM1| exact MI1]. }
    unfold band_ofSU, t0_bandSU in BD1. cbn [nth] in BD1.
     
    zstep. zstep. zstep.
    destruct (Z.ltb_spec L 3) as [L3|L3].
    - br_t Br. clear Br.   zstep. zstep. zstep. apply KM.
    - br_f Br. clear Br.   zstep. zstep.
      br_f Br. clear Br.   zstep. zstep. zstep. zstep.
      replace (L + -2) with (L - 2) by lia. apply KM. }
   
  zstep.
  destruct (Z.eq_dec L 0) as [L0|L0].
  - br_t Br. clear Br.   zstep.
    eapply (TAIL _ 0 SU_RNG_XOR); [unfold t0_c0SU; rewrite (proj2 (Z.eqb_eq _ _) L0); reflexivity| unfold t0_seedSU; rewrite (proj2 (Z.ltb_lt L 2) ltac:(lia)); reflexivity
      | unfold band_ofSU, t0_bandSU, SU_RNG_XOR; cbn [nth]; exact BD| exact SV| exact ST| exact PB| exact MU| exact WM| exact MI| exact SC| exact LN| exact VJ].
  - br_f Br. clear Br.
     
    zstep. br_f Br. clear Br.
     
    destruct (nth_error_in cfg 0 ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
    pose proof (u8ro_read psegsUS _ cfgA cfg 0 b0 (wa (cfgA + 0)) PB NB0 ltac:(lia) eq_refl) as RD0.
    replace (wa (cfgA + 0)) with (wa cfgA) in RD0 by (f_equal; lia).
    zstep.
     
    zstep. zstep. zstep.
    destruct (Z.eq_dec L 1) as [L1|L1].
    + br_t Br. clear Br.
      eapply (TAIL _ (bv_unsigned b0) SU_RNG_XOR); [unfold t0_c0SU; rewrite (proj2 (Z.eqb_neq _ _) L0), ZB0; reflexivity| unfold t0_seedSU; rewrite (proj2 (Z.ltb_lt L 2) ltac:(lia)); reflexivity
        | unfold band_ofSU, t0_bandSU, SU_RNG_XOR; cbn [nth]; exact BD| exact SV| exact ST| exact PB| exact MU| exact WM| exact MI| exact SC| exact LN| exact VJ].
    + br_f Br. clear Br.
       
      zstep. zstep. br_f Br. clear Br.
       
      destruct (nth_error_in cfg 1 ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
      pose proof (u8ro_read psegsUS _ cfgA cfg 1 b1 (wa (cfgA + 1)) PB NB1 ltac:(lia) eq_refl) as RD1.
      zstep. zstep. zstep. zstep. zstep.
      eapply (TAIL _ (bv_unsigned b0) (Z.lxor (bv_unsigned b1) SU_RNG_XOR));
        [unfold t0_c0SU; rewrite (proj2 (Z.eqb_neq _ _) L0), ZB0; reflexivity| unfold t0_seedSU; rewrite (proj2 (Z.ltb_ge L 2) ltac:(lia)), ZB1; reflexivity
        | unfold band_ofSU, t0_bandSU, SU_RNG_XOR; cbn [nth]; exact BD| exact SV| exact ST| exact PB| exact MU| exact WM| exact MI| exact SC| exact LN| exact VJ].
Qed.

 
 
 



Definition t1_kSU (c0 cfgA : Z) (zs : list Z) : suconst := SUCONST c0 cfgA (nth 13 zs 0) (nth 9 zs 0) (nth 10 zs 0) (nth 11 zs 0).

 
Lemma lxor_ones_lnotSU : forall x, Z_to_bv 64 (Z.lxor x 18446744073709551615) = Z_to_bv 64 (Z.lnot x).
Proof.
  intros x. apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
  rewrite <- !Z.land_ones by lia. rewrite <- Z.lxor_m1_r. change 18446744073709551615 with (Z.ones 64).
  apply Z.bits_inj'. intros n Hn. rewrite !Z.land_spec, !Z.lxor_spec, (Z.bits_m1 n Hn).
  destruct (Z.ltb_spec n 64) as [Hl|Hl].
  - rewrite !Z.ones_spec_low by lia. reflexivity.
  - rewrite !Z.ones_spec_high by lia. rewrite !Bool.andb_false_r. reflexivity.
Qed.



Lemma tr_T1_tailSU : forall (Q : machine_state -> Prop) (SPF c0 cfgA : Z) (zs : list Z) (stc : list cell)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SPF -> SPF + 1184 <= 2^64 -> SPF mod 16 = 0 -> 0 <= c0 < 256 -> 0 <= cfgA < 2^64 ->
  nth 12 zs 0 = Z.land c0 3 ->
  rw_cells psegsUS m (SPF + 64) (band_ofSU zs) ->
  rw_cells psegsUS m PDSL_STATICS stc -> cells_size stc = 88%nat ->
  stdout_ptr_cells m -> mem_inv psegsUS m ->
  (forall (m' : word -> option byte) (y11 y12 y13 y14 y15 : word),
     rw_cells psegsUS m' (SPF + 64) (const_cellsSU SPF (t1_kSU c0 cfgA zs) 0) ->
     rw_cells psegsUS m' PDSL_STATICS stc ->
     stdout_ptr_cells m' ->
     munch [(SPF + 64, SPF + 192)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 1008)) (Z_to_bv 64 (SPF + 624)) (Z_to_bv 64 0)
                y11 y12 y13 y14 y15 x16 x17 (Z_to_bv 64 SU_FNV_BASIS) (Z_to_bv 64 255) (Z_to_bv 64 cfgA) (Z_to_bv 64 16)
                (Z_to_bv 64 SU_FNV_PRIME) (Z_to_bv 64 1) (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_REPEAT_HEAD) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 (Z.shiftr c0 2)) x9 x10
                       (Z_to_bv 64 (Z.land (Z.shiftr c0 2) 6)) (Z_to_bv 64 1024) x13 x14 x15 x16 x17 x18 x19
                       (Z_to_bv 64 cfgA) x21 x22 x23 (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (addr! (AddrUS.f_target_run + 0xe8))) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB SP16 C0 CA Z12 BD ST STS SO MI K.
  pose proof (munch_refl [(SPF + 64, SPF + 192)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  destruct SO as [GOT SOP]. unfold PGOT_STDOUT, PSTDOUT_CONST, MallocRep.wz in GOT, SOP. unfold PDSL_STATICS, SU_REPEAT_HEAD in *.
  unfold band_ofSU in BD.
   
  zstep. zstep. rewrite Z12 in BD. zstep. zstep. zstep. zstep. zstep. zstep.
  first [ rewrite (Z.mod_small (Z.land (Z.shiftr c0 2) 6) 64) by (pose proof (cfg_scale2_cases c0 C0) as CC; unfold cfg_scale2 in CC; lia)
        | replace (Z.land (Z.land (Z.shiftr c0 2) 6) 63) with (Z.land (Z.shiftr c0 2) 6)
            by (pose proof (cfg_scale2_cases c0 C0) as CC; unfold cfg_scale2 in CC; destruct CC as [E|[E|[E|E]]]; rewrite E; reflexivity) ].
  change (Z.shiftl 1024 (Z.land (Z.shiftr c0 2) 6)) with (cfg_step_max c0).
   
  zstep.
  

  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  

  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  eapply K; [ | exact ST| split; [exact GOT| exact SOP]| exact MU| exact WM| exact MI].
  rewrite ?lxor_ones_lnotSU in BD.
  unfold const_cellsSU, t1_kSU, cfg_repeats, cfg_terse, SU_IHDR, PDSL_STATICS, SU_FMT_SHORT, SU_FMT_SNAP, SU_FMT_ALLOCS, SU_RSTDOUT, SU_VH_OFF.
  cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed]. exact BD.
Qed.

 
Definition t1_bandSU (zs : list Z) (c0 : Z) : list Z :=
  [nth 0 zs 0; nth 1 zs 0; nth 2 zs 0; nth 3 zs 0; nth 4 zs 0; nth 5 zs 0; nth 6 zs 0; nth 7 zs 0; nth 8 zs 0; nth 9 zs 0; nth 10 zs 0;
   nth 11 zs 0; Z.land c0 3; nth 13 zs 0; nth 14 zs 0; nth 15 zs 0].

Lemma tr_T1SU : forall (Q : machine_state -> Prop) (SPF c0 cfgA : Z) (zs : list Z) (armed far scin scout scdict scwin : Z) (pad1 pad2 ihdr : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  AddrUS.img_hi <= SPF -> SPF + 1184 <= 2^64 -> SPF mod 16 = 0 -> 0 <= c0 < 256 -> 0 <= cfgA < 2^64 -> 0 <= armed < 256 -> 0 <= far < 256 ->
  length pad1 = 3%nat -> length pad2 = 3%nat -> length ihdr = 48%nat ->
  rw_cells psegsUS m (SPF + 64) (band_ofSU zs) ->
  rw_cells psegsUS m PDSL_STATICS (statics_cells armed far pad1 pad2 scin scout scdict scwin ihdr) ->
  stdout_ptr_cells m -> mem_inv psegsUS m ->
  (forall (m' : word -> option byte) (y11 y12 y13 y14 y15 : word),
     rw_cells psegsUS m' (SPF + 64) (const_cellsSU SPF (t1_kSU c0 cfgA zs) 0) ->
     rw_cells psegsUS m' PDSL_STATICS (statics_cells (if armed =? 0 then armed else 0) (if armed =? 0 then far else 1) pad1 pad2 scin scout scdict scwin ihdr) ->
     stdout_ptr_cells m' ->
     munch [(SPF + 64, SPF + 192); (PDSL_STATICS, PDSL_STATICS + 8)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
     evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 (SPF + 1008)) (Z_to_bv 64 (SPF + 624)) (Z_to_bv 64 0)
                y11 y12 y13 y14 y15 x16 x17 (Z_to_bv 64 SU_FNV_BASIS) (Z_to_bv 64 255) (Z_to_bv 64 cfgA) (Z_to_bv 64 16)
                (Z_to_bv 64 SU_FNV_PRIME) (Z_to_bv 64 1) (Z_to_bv 64 PDSL_STATICS) x25 x26 x27 x28 x29 x30 x31)
           F (Z_to_bv 64 SU_REPEAT_HEAD) fc None m' (seg_rom psegsUS))) ->
  evt psegsUS Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 c0) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
                       (Z_to_bv 64 cfgA) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 SU_T1_ENTRY) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros SP0 SPB SP16 C0 CA AR FR L1 L2 L3 BD ST SO MI K.
  pose proof (munch_refl [(SPF + 64, SPF + 192); (PDSL_STATICS, PDSL_STATICS + 8)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  pose proof SO as [GOT SOP]. unfold PGOT_STDOUT, PSTDOUT_CONST, MallocRep.wz in GOT, SOP. unfold PDSL_STATICS, SU_T1_ENTRY in *.
  unfold band_ofSU in BD. unfold statics_cells in ST.
   
  zstep. zstep. zstep. cbv beta. rewrite (unsigned_lit8 armed) by lia. zstep. zstep. zstep. zstep. zstep. zstep.
  destruct (Z.eqb_spec armed 0) as [A0|A1].
  - br_t B. clear B. subst armed.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      eapply (tr_T1_tailSU Q SPF c0 cfgA (t1_bandSU zs c0) _ mx) end;
      [lia| lia| lia| lia| lia| reflexivity| unfold band_ofSU, t1_bandSU; cbn [nth]; exact BD| exact ST| reflexivity| split; assumption| exact MI|].
    intros m' y11 y12 y13 y14 y15 BD' ST' SO' MU' WM' MI'.
    eapply K; [unfold t1_kSU, t1_bandSU in *; cbn [nth] in *; exact BD'| exact ST'| exact SO'| | eapply wmono_trans; [exact WM| exact WM']| exact MI'].
    eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU']. unfold sub_fp; cbn [outside]; intros; lia.
  - br_f B. clear B.
     
    zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      eapply (tr_T1_tailSU Q SPF c0 cfgA (t1_bandSU zs c0) _ mx) end;
      [lia| lia| lia| lia| lia| reflexivity| unfold band_ofSU, t1_bandSU; cbn [nth]; exact BD| exact ST| reflexivity| split; assumption| exact MI|].
    intros m' y11 y12 y13 y14 y15 BD' ST' SO' MU' WM' MI'.
    replace (armed =? 0) with false in K by (symmetry; apply Z.eqb_neq; exact A1).
    eapply K; [unfold t1_kSU, t1_bandSU in *; cbn [nth] in *; exact BD'| exact ST'| exact SO'| | eapply wmono_trans; [exact WM| exact WM']| exact MI'].
    eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU']. unfold sub_fp; cbn [outside]; intros; lia.
Qed.
