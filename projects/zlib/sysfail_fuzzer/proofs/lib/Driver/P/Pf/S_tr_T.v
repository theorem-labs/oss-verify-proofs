(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition S_T1_ENTRY : Z := (addr! (AddrPS.f_target_run + 0xa0)).

 
Definition band_ofS (zs : list Z) : list cell :=
  [C8 (Z_to_bv 64 (nth 0 zs 0)); C8 (Z_to_bv 64 (nth 1 zs 0)); C8 (Z_to_bv 64 (nth 2 zs 0)); C8 (Z_to_bv 64 (nth 3 zs 0));
   C8 (Z_to_bv 64 (nth 4 zs 0)); C8 (Z_to_bv 64 (nth 5 zs 0)); C8 (Z_to_bv 64 (nth 6 zs 0)); C8 (Z_to_bv 64 (nth 7 zs 0));
   C8 (Z_to_bv 64 (nth 8 zs 0)); C8 (Z_to_bv 64 (nth 9 zs 0)); C8 (Z_to_bv 64 (nth 10 zs 0)); C8 (Z_to_bv 64 (nth 11 zs 0));
   C8 (Z_to_bv 64 (nth 12 zs 0)); C8 (Z_to_bv 64 (nth 13 zs 0)); C8 (Z_to_bv 64 (nth 14 zs 0)); C8 (Z_to_bv 64 (nth 15 zs 0));
   C8 (Z_to_bv 64 (nth 16 zs 0)); C8 (Z_to_bv 64 (nth 17 zs 0)); C8 (Z_to_bv 64 (nth 18 zs 0)); C8 (Z_to_bv 64 (nth 19 zs 0));
   C8 (Z_to_bv 64 (nth 20 zs 0))].

Lemma band_ofS_zcells : forall zs, length zs = 21%nat -> zcells zs = band_ofS zs.
Proof. intros zs L. do 22 (destruct zs as [|? zs]; [cbn in L; try lia|]); [| cbn in L; lia]. reflexivity. Qed.

 
Definition t0_bandS (zs : list Z) (payA PL seed : Z) : list Z :=
  [nth 0 zs 0; nth 1 zs 0; nth 2 zs 0; nth 3 zs 0; nth 4 zs 0; nth 5 zs 0; nth 6 zs 0; nth 7 zs 0; nth 8 zs 0; nth 9 zs 0; nth 10 zs 0;
   nth 11 zs 0; payA; PL; seed; nth 15 zs 0; nth 16 zs 0; nth 17 zs 0; nth 18 zs 0; nth 19 zs 0; nth 20 zs 0].

 
Lemma frame_recastS : forall m A junk, rw_cells psegsS m A [CB 1232 junk] ->
  exists (scr : list byte) (zs : list Z) (line vjunk : list byte) (svj : list Z),
    rw_cells psegsS m A [CB 72 scr] /\ rw_cells psegsS m (A + 72) (band_ofS zs) /\ length zs = 21%nat
    /\ rw_cells psegsS m (A + 240) [CB 240 line] /\ rw_cells psegsS m (A + 480) [CB 648 vjunk]
    /\ rw_cells psegsS m (A + 1128) (zcells svj) /\ length svj = 13%nat.
Proof.
  intros m A junk H.
  assert (L : length junk = 1232%nat) by (destruct H as [[W _] _]; cbn in W; tauto).
  set (s1 := skipn 72 junk). set (s2 := skipn 168 s1). set (s3 := skipn 240 s2). set (s4 := skipn 648 s3).
  assert (R : rw_cells psegsS m A ([CB 72 (firstn 72 junk)] ++ CB (8 * 21) (firstn 168 s1) ::
              ([CB 240 (firstn 240 s2); CB 648 (firstn 648 s3)] ++ CB (8 * 13) s4 :: []))).
  { eapply rw_cells_recast; [exact H| | | reflexivity].
    - subst s1 s2 s3 s4. cbn. rewrite !length_firstn, !length_skipn. repeat split; lia.
    - cbn [cells_bytes cbytes app]. rewrite !app_nil_r.
      subst s4. rewrite (firstn_skipn 648 s3).
      subst s3. rewrite (firstn_skipn 240 s2).
      subst s2. rewrite (firstn_skipn 168 s1).
      subst s1. rewrite (firstn_skipn 72 junk). reflexivity. }
  apply rw_cells_cb_wordsS in R.
  rewrite (app_assoc [CB 72 (firstn 72 junk)] (zcells (zjunks 21 (firstn 168 s1)))) in R.
  rewrite (app_assoc ([CB 72 (firstn 72 junk)] ++ zcells (zjunks 21 (firstn 168 s1))) [_; _]) in R.
  apply rw_cells_cb_wordsS in R. rewrite app_nil_r in R.
  apply (proj1 (rw_cells_app psegsS m A _ _)) in R. destruct R as [R R5].
  apply (proj1 (rw_cells_app psegsS m A _ _)) in R. destruct R as [R R34].
  apply (proj1 (rw_cells_app psegsS m A _ _)) in R. destruct R as [R1 R2].
  rewrite ?cells_size_app, ?zcells_size, ?zjunks_length in R5. rewrite ?cells_size_app, ?zcells_size, ?zjunks_length in R34.
  rewrite ?cells_size_app, ?zcells_size, ?zjunks_length in R2.
  cbn [cells_size csize app length Nat.mul Nat.add] in R5, R34, R2.
  apply (proj1 (rw_cells_app psegsS m _ [_] [_])) in R34. destruct R34 as [R3 R4]. cbn [cells_size csize Nat.add] in R4.
  exists (firstn 72 junk), (zjunks 21 (firstn 168 s1)), (firstn 240 s2), (firstn 648 s3), (zjunks 13 s4).
  split; [exact R1|]. split; [rewrite <- band_ofS_zcells by apply zjunks_length; replace (A + 72) with (A + Z.of_nat 72) by lia; exact R2|].
  split; [apply zjunks_length|].
  split; [replace (A + 240) with (A + Z.of_nat 240) by lia; exact R3|].
  split; [replace (A + 480) with (A + Z.of_nat 240 + Z.of_nat 240) by lia; exact R4|].
  split; [replace (A + 1128) with (A + Z.of_nat 1128) by lia; exact R5| apply zjunks_length].
Qed.

 
Definition t0_c0S (L : Z) (cfg : list byte) : Z := if L =? 0 then 0 else zbyte_at cfg 0.
Definition t0_seedS (L : Z) (cfg : list byte) : Z := if L <? 2 then S_RNG_XOR else Z.lxor (zbyte_at cfg 1) S_RNG_XOR.

Lemma t0_c0S_range : forall L cfg, 0 <= t0_c0S L cfg < 256.
Proof. intros. unfold t0_c0S. destruct (L =? 0); [lia| apply zbyte_at_range]. Qed.

 
Lemma tr_T0S : forall (Q : machine_state -> Prop) (psp lo cfgA L payA PL : Z) (cfg : list byte) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (ra gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  AddrPS.img_hi + 1232 <= psp -> psp <= 2^47 -> psp mod 16 = 0 -> stk psegsS m lo psp -> lo + 1232 <= psp ->
  0 < cfgA -> cfgA + L < 2^64 -> 0 <= L -> 0 <= payA < 2^64 -> 0 <= PL < 2^64 ->
  u8ro psegsS m cfgA cfg -> Z.of_nat (length cfg) = L -> (cfgA + L <= lo \/ psp <= cfgA) -> mem_inv psegsS m ->
  (forall (m' : word -> option byte) (scr : list byte) (zs : list Z) (line vjunk : list byte) (y12 : word),
     length zs = 21%nat ->
     rw_cells psegsS m' (psp - 1232) [CB 72 scr] ->
     rw_cells psegsS m' (psp - 1232 + 72) (band_ofS (t0_bandS zs payA PL (t0_seedS L cfg))) ->
     rw_cells psegsS m' (psp - 1232 + 240) [CB 240 line] ->
     rw_cells psegsS m' (psp - 1232 + 480) [CB 648 vjunk] ->
     rw_cells psegsS m' (psp - 1232 + 1128) (saves_cells s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra) ->
     stk psegsS m' lo (psp - 1232) -> u8ro psegsS m' cfgA cfg ->
     munch [(psp - 1232, psp)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR (Z_to_bv 64 S_T1_ENTRY) (Z_to_bv 64 (psp - 1232)) gp tp t0 t1 t2 (Z_to_bv 64 (t0_c0S L cfg)) s1
                        (Z_to_bv 64 (if L <? 3 then 0 else cfgA + 2)) (Z_to_bv 64 (if L <? 3 then 0 else L - 2)) y12 (Z_to_bv 64 PL) a4 a5 a6 a7
                        (Z_to_bv 64 (Z.shiftr (t0_c0S L cfg) 2)) s3 (Z_to_bv 64 L) s5 s6 s7 s8 (Z_to_bv 64 cfgA) s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 S_AEF_EXTEND) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR ra (Z_to_bv 64 psp) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 cfgA) (Z_to_bv 64 L) (Z_to_bv 64 payA) (Z_to_bv 64 PL) a4 a5 a6 a7
                     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  F (Z_to_bv 64 S_TARGET_RUN) fc None m (seg_rom psegsS)).
Proof.
  intros until t6. intros SP0 SPB SP16 ST LO CA0 CB0 LR PR PLR PB PLEN SEP MI K. unfold S_TARGET_RUN, S_AEF_EXTEND, S_T1_ENTRY in *.
  pose proof (munch_refl [(psp - 1232, psp)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
   
  zstep. carve_frame 1232%nat ST.
  destruct (frame_recastS m _ junk FR) as (scr & zs & line & vjunk & svj & SC & BD & ZL & LN & VJ & SV & SVL). clear FR.
  do 14 (destruct svj as [|? svj]; [cbn in SVL; try lia|]); [| cbn in SVL; lia]. unfold zcells in SV. unfold band_ofS in BD.
  replace (psp + -1232 + 72) with (psp + -1160) in BD by lia. replace (psp + -1232 + 240) with (psp + -992) in LN by lia.
  replace (psp + -1232 + 480) with (psp + -752) in VJ by lia. replace (psp + -1232 + 1128) with (psp + -104) in SV by lia.
   
  do 5 zstep. do 4 zstep. do 4 zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  assert (TAIL : forall (mA : word -> option byte) (c0v seed : Z) (y10 y11 y12 : word),
    c0v = t0_c0S L cfg -> seed = t0_seedS L cfg ->
    rw_cells psegsS mA (psp + -1160) (band_ofS (t0_bandS zs payA PL seed)) ->
    rw_cells psegsS mA (psp + -104) [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    stk psegsS mA lo (psp + -1232) -> u8ro psegsS mA cfgA cfg -> munch [(psp - 1232, psp)] m mA -> wmono psegsS m mA -> mem_inv psegsS mA ->
    rw_cells psegsS mA (psp + -1232) [CB 72 scr] -> rw_cells psegsS mA (psp + -992) [CB 240 line] ->
    rw_cells psegsS mA (psp + -752) [CB 648 vjunk] ->
    evt psegsS Q (MS (mkR ra (Z_to_bv 64 (psp + -1232)) gp tp t0 t1 t2 (Z_to_bv 64 c0v) s1 y10 y11 y12 (Z_to_bv 64 PL) a4 a5 a6 a7
                       s2 s3 (Z_to_bv 64 L) s5 s6 s7 s8 (Z_to_bv 64 cfgA) s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0x7c))) fc None mA (seg_rom psegsS))).
  { intros mA c0v seed y10 y11 y12 -> -> BD1 SV1 ST1 PB1 MU1 WM1 MI1 SC1 LN1 VJ1.
    pose proof (t0_c0S_range L cfg) as C0R.
    assert (KM : forall y12' : word,
      evt psegsS Q (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0xa0))) (Z_to_bv 64 (psp + -1232)) gp tp t0 t1 t2 (Z_to_bv 64 (t0_c0S L cfg)) s1
                        (Z_to_bv 64 (if L <? 3 then 0 else cfgA + 2)) (Z_to_bv 64 (if L <? 3 then 0 else L - 2)) y12' (Z_to_bv 64 PL) a4 a5 a6 a7
                        (Z_to_bv 64 (Z.shiftr (t0_c0S L cfg) 2)) s3 (Z_to_bv 64 L) s5 s6 s7 s8 (Z_to_bv 64 cfgA) s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrPS.f_tramp_alloc_extend) fc None mA (seg_rom psegsS))).
    { intros y12'. replace (psp + -1232) with (psp - 1232) by lia.
      eapply (K mA scr zs line vjunk y12' ZL);
        [ replace (psp - 1232) with (psp + -1232) by lia; exact SC1
        | replace (psp - 1232 + 72) with (psp + -1160) by lia; exact BD1
        | replace (psp - 1232 + 240) with (psp + -992) by lia; exact LN1
        | replace (psp - 1232 + 480) with (psp + -752) by lia; exact VJ1
        | replace (psp - 1232 + 1128) with (psp + -104) by lia; unfold saves_cells; exact SV1
        | replace (psp - 1232) with (psp + -1232) by lia; exact ST1| exact PB1| exact MU1| exact WM1| exact MI1]. }
     
    zstep. zstep. zstep.
    destruct (Z.ltb_spec L 3) as [L3|L3].
    - br_t Br. clear Br.   zstep. zstep. zstep. apply KM.
    - br_f Br. clear Br.   zstep. zstep. zstep. zstep.
      replace (L + -2) with (L - 2) by lia. apply KM. }
   
  zstep.
  destruct (Z.eq_dec L 0) as [L0|L0].
  - br_t Br. clear Br.   zstep.
    eapply (TAIL _ 0 S_RNG_XOR); [unfold t0_c0S; rewrite (proj2 (Z.eqb_eq _ _) L0); reflexivity| unfold t0_seedS; rewrite (proj2 (Z.ltb_lt L 2) ltac:(lia)); reflexivity
      | unfold band_ofS, t0_bandS, S_RNG_XOR; cbn [nth]; exact BD| exact SV| exact ST| exact PB| exact MU| exact WM| exact MI| exact SC| exact LN| exact VJ].
  - br_f Br. clear Br.
     
    destruct (nth_error_in cfg 0 ltac:(lia) ltac:(lia)) as (b0 & NB0 & ZB0).
    pose proof (u8ro_read psegsS _ cfgA cfg 0 b0 (wa (cfgA + 0)) PB NB0 ltac:(lia) eq_refl) as RD0.
    replace (wa (cfgA + 0)) with (wa cfgA) in RD0 by (f_equal; lia).
    zstep.
     
    zstep. zstep.
    destruct (Z.eq_dec L 1) as [L1|L1].
    + br_t Br. clear Br.
      eapply (TAIL _ (bv_unsigned b0) S_RNG_XOR); [unfold t0_c0S; rewrite (proj2 (Z.eqb_neq _ _) L0), ZB0; reflexivity| unfold t0_seedS; rewrite (proj2 (Z.ltb_lt L 2) ltac:(lia)); reflexivity
        | unfold band_ofS, t0_bandS, S_RNG_XOR; cbn [nth]; exact BD| exact SV| exact ST| exact PB| exact MU| exact WM| exact MI| exact SC| exact LN| exact VJ].
    + br_f Br. clear Br.
       
      destruct (nth_error_in cfg 1 ltac:(lia) ltac:(lia)) as (b1 & NB1 & ZB1).
      pose proof (u8ro_read psegsS _ cfgA cfg 1 b1 (wa (cfgA + 1)) PB NB1 ltac:(lia) eq_refl) as RD1.
      zstep. zstep. zstep. zstep. zstep.
      eapply (TAIL _ (bv_unsigned b0) (Z.lxor (bv_unsigned b1) S_RNG_XOR));
        [unfold t0_c0S; rewrite (proj2 (Z.eqb_neq _ _) L0), ZB0; reflexivity| unfold t0_seedS; rewrite (proj2 (Z.ltb_ge L 2) ltac:(lia)), ZB1; reflexivity
        | unfold band_ofS, t0_bandS, S_RNG_XOR; cbn [nth]; exact BD| exact SV| exact ST| exact PB| exact MU| exact WM| exact MI| exact SC| exact LN| exact VJ].
Qed.

 
 
 

 
Definition t1_kS (c0 cfgA L : Z) (zs : list Z) : sconst := SCONST c0 cfgA L (nth 12 zs 0) (nth 13 zs 0) (nth 14 zs 0).



Lemma tr_T1_tailS : forall (Q : machine_state -> Prop) (SPF c0 cfgA L : Z) (zs : list Z) (stc : list cell)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SPF -> SPF + 1232 <= 2^64 -> SPF mod 16 = 0 -> 0 <= c0 < 256 -> 0 <= cfgA < 2^64 -> 0 <= L < 2^64 ->
  nth 15 zs 0 = Z.land c0 3 ->
  rw_cells psegsS m (SPF + 72) (band_ofS zs) ->
  rw_cells psegsS m PDSL_STATICS stc -> cells_size stc = 88%nat ->
  stdout_ptr_cells m -> mem_inv psegsS m ->
  (forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 : word),
     rw_cells psegsS m' (SPF + 72) (const_cellsS (t1_kS c0 cfgA L zs) 0 (nth 18 zs 0)) ->
     rw_cells psegsS m' PDSL_STATICS stc ->
     stdout_ptr_cells m' ->
     munch [(SPF + 72, SPF + 240)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 y5 y6 y7 (Z_to_bv 64 0x4010) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 0)
                y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (SPF + 1056)) (Z_to_bv 64 1) (Z_to_bv 64 L) (Z_to_bv 64 16)
                (Z_to_bv 64 S_FNV_PRIME) (Z_to_bv 64 255) (Z_to_bv 64 S_FNV_BASIS) (Z_to_bv 64 cfgA) x26 (Z_to_bv 64 (SPF + 672))
                x28 x29 x30 x31)
           F (Z_to_bv 64 S_REPEAT_HEAD) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 (Z.land c0 3)) (Z_to_bv 64 PDSL_STATICS) x10
                       (Z_to_bv 64 (Z.land (Z.shiftr c0 2) 6)) (Z_to_bv 64 1024) x13 x14 x15 x16 x17 (Z_to_bv 64 (Z.shiftr c0 2)) x19
                       (Z_to_bv 64 L) x21 x22 x23 x24 (Z_to_bv 64 cfgA) x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 (addr! (AddrPS.f_target_run + 0xcc))) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB SP16 C0 CA LR Z15 BD ST STS SO MI K.
  pose proof (munch_refl [(SPF + 72, SPF + 240)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  destruct SO as [GOT SOP]. unfold PGOT_STDOUT, PSTDOUT_CONST, MallocRep.wz in GOT, SOP. unfold PDSL_STATICS, S_REPEAT_HEAD in *.
  unfold band_ofS in BD.
   
  zstep. zstep. rewrite Z15 in BD. zstep. zstep. zstep. zstep. zstep. zstep.
  first [ rewrite (Z.mod_small (Z.land (Z.shiftr c0 2) 6) 64) by (pose proof (cfg_scale2_cases c0 C0) as CC; unfold cfg_scale2 in CC; lia)
        | replace (Z.land (Z.land (Z.shiftr c0 2) 6) 63) with (Z.land (Z.shiftr c0 2) 6)
            by (pose proof (cfg_scale2_cases c0 C0) as CC; unfold cfg_scale2 in CC; destruct CC as [E|[E|[E|E]]]; rewrite E; reflexivity) ].
  change (Z.shiftl 1024 (Z.land (Z.shiftr c0 2) 6)) with (cfg_step_max c0).
   
  zstep.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  

  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  eapply K; [ | exact ST| split; [exact GOT| exact SOP]| exact MU| exact WM| exact MI].
  unfold const_cellsS, t1_kS, cfg_repeats, cfg_terse, ZCAP_4010, ZCAP_2010, ZCAP_8010, ZCAP_CMP, S_IHDR, PDSL_STATICS, S_FMT_SHORT, S_RSTDOUT.
  cbn [pk_c0 pk_cfg pk_cfg_len pk_pay pk_pay_len pk_seed]. exact BD.
Qed.

 
Definition t1_bandS (zs : list Z) (c0 : Z) : list Z :=
  [nth 0 zs 0; nth 1 zs 0; nth 2 zs 0; nth 3 zs 0; nth 4 zs 0; nth 5 zs 0; nth 6 zs 0; nth 7 zs 0; nth 8 zs 0; nth 9 zs 0; nth 10 zs 0;
   nth 11 zs 0; nth 12 zs 0; nth 13 zs 0; nth 14 zs 0; Z.land c0 3; nth 16 zs 0; nth 17 zs 0; nth 18 zs 0; nth 19 zs 0; nth 20 zs 0].

Lemma tr_T1S : forall (Q : machine_state -> Prop) (SPF c0 cfgA L : Z) (zs : list Z) (armed far scin scout scdict scwin : Z) (pad1 pad2 ihdr : list byte)
    (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word),
  AddrPS.img_hi <= SPF -> SPF + 1232 <= 2^64 -> SPF mod 16 = 0 -> 0 <= c0 < 256 -> 0 <= cfgA < 2^64 -> 0 <= L < 2^64 -> 0 <= armed < 256 -> 0 <= far < 256 ->
  length pad1 = 3%nat -> length pad2 = 3%nat -> length ihdr = 48%nat ->
  rw_cells psegsS m (SPF + 72) (band_ofS zs) ->
  rw_cells psegsS m PDSL_STATICS (statics_cells armed far pad1 pad2 scin scout scdict scwin ihdr) ->
  stdout_ptr_cells m -> mem_inv psegsS m ->
  (forall (m' : word -> option byte) (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 : word),
     rw_cells psegsS m' (SPF + 72) (const_cellsS (t1_kS c0 cfgA L zs) 0 (nth 18 zs 0)) ->
     rw_cells psegsS m' PDSL_STATICS (statics_cells (if armed =? 0 then armed else 0) (if armed =? 0 then far else 1) pad1 pad2 scin scout scdict scwin ihdr) ->
     stdout_ptr_cells m' ->
     munch [(SPF + 72, SPF + 240); (PDSL_STATICS, PDSL_STATICS + 8)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 y5 y6 y7 (Z_to_bv 64 0x4010) (Z_to_bv 64 PDSL_STATICS) (Z_to_bv 64 0)
                y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 (SPF + 1056)) (Z_to_bv 64 1) (Z_to_bv 64 L) (Z_to_bv 64 16)
                (Z_to_bv 64 S_FNV_PRIME) (Z_to_bv 64 255) (Z_to_bv 64 S_FNV_BASIS) (Z_to_bv 64 cfgA) x26 (Z_to_bv 64 (SPF + 672))
                x28 x29 x30 x31)
           F (Z_to_bv 64 S_REPEAT_HEAD) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SPF) x3 x4 x5 x6 x7 (Z_to_bv 64 c0) x9 x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 (Z.shiftr c0 2)) x19
                       (Z_to_bv 64 L) x21 x22 x23 x24 (Z_to_bv 64 cfgA) x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 S_T1_ENTRY) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros SP0 SPB SP16 C0 CA LR AR FR L1 L2 L3 BD ST SO MI K.
  pose proof (munch_refl [(SPF + 72, SPF + 240); (PDSL_STATICS, PDSL_STATICS + 8)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  pose proof SO as [GOT SOP]. unfold PGOT_STDOUT, PSTDOUT_CONST, MallocRep.wz in GOT, SOP. unfold PDSL_STATICS, S_T1_ENTRY in *.
  unfold band_ofS in BD. unfold statics_cells in ST.
   
  zstep. zstep. zstep. cbv beta. rewrite (unsigned_lit8 armed) by lia. zstep. zstep. zstep. zstep. zstep.
  destruct (Z.eqb_spec armed 0) as [A0|A1].
  - br_t B. clear B. subst armed.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      eapply (tr_T1_tailS Q SPF c0 cfgA L (t1_bandS zs c0) _ mx) end;
      [lia| lia| lia| lia| lia| lia| reflexivity| unfold band_ofS, t1_bandS; cbn [nth]; exact BD| exact ST| reflexivity| split; assumption| exact MI|].
    intros m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 BD' ST' SO' MU' WM' MI'.
    eapply K; [unfold t1_kS, t1_bandS in *; cbn [nth] in *; exact BD'| exact ST'| exact SO'| | eapply wmono_trans; [exact WM| exact WM']| exact MI'].
    eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU']. unfold sub_fp; cbn [outside]; intros; lia.
  - br_f B. clear B.
     
    zstep. zstep. zstep.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
      eapply (tr_T1_tailS Q SPF c0 cfgA L (t1_bandS zs c0) _ mx) end;
      [lia| lia| lia| lia| lia| lia| reflexivity| unfold band_ofS, t1_bandS; cbn [nth]; exact BD| exact ST| reflexivity| split; assumption| exact MI|].
    intros m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 BD' ST' SO' MU' WM' MI'.
    replace (armed =? 0) with false in K by (symmetry; apply Z.eqb_neq; exact A1).
    eapply K; [unfold t1_kS, t1_bandS in *; cbn [nth] in *; exact BD'| exact ST'| exact SO'| | eapply wmono_trans; [exact WM| exact WM']| exact MI'].
    eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU']. unfold sub_fp; cbn [outside]; intros; lia.
Qed.
