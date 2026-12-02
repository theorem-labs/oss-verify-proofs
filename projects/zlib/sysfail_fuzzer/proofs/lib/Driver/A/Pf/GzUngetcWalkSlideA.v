(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzRdOpsNrLeafPfA GzUngetcCutsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzUngetcFrameA GzUngetcCellsA GzUngetcShadowA
  GzUngetcWalkSlideSegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng.
#[local] Abbreviation rng_sub := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub.
#[local] Abbreviation evtF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF.
#[local] Abbreviation wz := (Z_to_bv 64).

 
Lemma gzua_sl_nth_o : forall {A} (o : list A) (j i : nat) (d : A), (i < j)%nat -> nth i (firstn j o) d = nth i o d.
Proof.
  intros A o j i d Hi. destruct (Nat.le_gt_cases j (length o)) as [L|L].
  - rewrite <- (firstn_skipn j o) at 2. rewrite app_nth1 by (rewrite length_firstn; lia). reflexivity.
  - rewrite firstn_all2 by lia. reflexivity.
Qed.

Lemma gzua_sl_nth : forall {A} (o : list A) (w n k : nat) (d : A), length o = w -> (k < n)%nat -> (n < w)%nat ->
  nth (n - k - 1) (firstn (w - k) o ++ skipn (n - k) (firstn n o)) d = nth (n - k - 1) o d.
Proof.
  intros A o w n k d Hl Hk Hn. rewrite app_nth1 by (rewrite length_firstn; lia). apply gzua_sl_nth_o. lia.
Qed.

Lemma gzua_sl_step : forall {A} (o : list A) (w n k : nat) (d : A), length o = w -> (k < n)%nat -> (n < w)%nat ->
  firstn (w - k - 1) (firstn (w - k) o ++ skipn (n - k) (firstn n o)) ++ nth (n - k - 1) o d
    :: skipn (S (w - k - 1)) (firstn (w - k) o ++ skipn (n - k) (firstn n o))
  = firstn (w - S k) o ++ skipn (n - S k) (firstn n o).
Proof.
  intros A o w n k d Hl Hk Hn.
  assert (L1 : length (firstn (w - k) o) = (w - k)%nat) by (rewrite length_firstn; lia).
  rewrite firstn_app, L1. replace (w - k - 1 - (w - k))%nat with 0%nat by lia. rewrite firstn_O, app_nil_r.
  rewrite firstn_firstn. replace (Nat.min (w - k - 1) (w - k)) with (w - S k)%nat by lia.
  rewrite skipn_app, L1. replace (S (w - k - 1) - (w - k))%nat with 0%nat by lia. rewrite skipn_O.
  rewrite skipn_all2 by lia. cbn [app]. f_equal.
  replace (n - S k)%nat with (n - k - 1)%nat by lia.
  rewrite (gzua_skipn_nth_cons (firstn n o) (n - k - 1) d) by (rewrite length_firstn; lia).
  rewrite gzua_sl_nth_o by lia. replace (S (n - k - 1)) with (n - k)%nat by lia. reflexivity.
Qed.

Local Lemma zeros_nthL : forall (n : nat) i, (i < n)%nat -> nth_error (repeat (Z_to_bv 8 0) n) i = Some (Z_to_bv 8 0).
Proof. intros n i H. apply nth_error_repeat. exact H. Qed.

 
Local Lemma le1_ZL : forall z, le1 (Z_to_bv 64 z) = [Z_to_bv 8 z].
Proof.
  intros z. unfold le1. cbn. f_equal. apply bv_eq.
  rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. cbn.
  Z.div_mod_to_equations. lia.
Qed.

 
Local Lemma byte_idL : forall b : byte, Z_to_bv 8 (bv_unsigned b) = b.
Proof.
  intros b. apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap. apply Z.mod_small.
  pose proof (bv_unsigned_in_range _ b) as R. exact R.
Qed.

Local Ltac shz_rdL H k :=
  lazymatch type of H with u8ro ?segs ?m ?B (repeat (Z_to_bv 8 0) ?n) =>
    let RD := fresh "RD" in
    pose proof (u8ro_read segs m B (repeat (Z_to_bv 8 0) n) k (Z_to_bv 8 0) (wa (B + k)) H
                  (zeros_nthL n (Z.to_nat k) ltac:(lia)) ltac:(lia) eq_refl) as RD
  end.

Local Ltac pgoal := match goal with |- ?G => idtac G end.
Local Ltac ppc :=
  match goal with |- context [MS _ _ ?PC _ _ _ _] => idtac PC | _ => idtac "no machine state" end.
Local Ltac pmem :=
  match goal with |- context [MS _ _ _ _ _ ?M _] => idtac M | _ => idtac "no machine state" end.
Local Ltac pcellat a :=
  match goal with H : rw_cells _ ?m a ?cs |- _ => idtac m cs | _ => idtac "no cell" end.
Local Ltac pu8 :=
  repeat match goal with H : u8ro _ ?m ?a _ |- _ => idtac "U8RO at" m a; revert H end; intros.
Local Ltac brtac B :=
  first [ lia | (Z.div_mod_to_equations; lia) | (match type of B with ?T => idtac "BRANCH" T end; fail 1) ].
Local Ltac shdiv :=
  unfold amem_rng, shadow_of, SHB, HIGHMEM_LO in *; rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8 in *;
  Z.div_mod_to_equations; lia.

Section GzUngetcWalkSlideA.
  Context {rc : runConstT}.

  Lemma gzua_slide_loop : forall (j : nat) (Q : machine_state -> Prop) (RNG : footprint) (spz lo p r : Z) (g : gzst)
      (m mI : mem) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (fb : list byte)
      (o : list byte) (w n k : nat)
      (ra sp gp tp t0 s0 a0 a2 a3 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32),
    j = (n - k)%nat -> (k < n)%nat -> (n < w)%nat -> length o = w ->
    0 <= spz < 2 ^ 64 -> 0 < p -> 0 < oa -> amem_rng oa (Z.of_nat w) ->
    (oa + Z.of_nat w <= p \/ p + 248 <= oa) -> (oa + Z.of_nat w <= spz - 192 \/ spz <= oa) ->
    mem_inv psegsAS m -> stk psegsAS m lo (spz + -192) -> rw_cells psegsAS m (spz + -192) [CB 192 fb] ->
    nrl_geoA 192 spz lo -> nrl_fpA RNG 192 spz -> (p + 248 <= spz - 192 \/ spz <= p) ->
    gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    rw_cells psegsAS m oa [CB w (firstn (w - k) o ++ skipn (n - k) (firstn n o))] ->
    rng RNG oa (Z.of_nat w) ->
    shz_last_ok oa (Z.of_nat w) r -> u8ro psegsAS m (shadow_of oa) (shz_bytes oa (Z.of_nat w) r) ->
    rng RNG (shadow_of oa) (Z.of_nat (nshz oa (Z.of_nat w))) ->
    munch [(oa, oa + Z.of_nat w)] mI m -> wmono psegsAS mI m ->
    (forall (m' : mem) (u3 u4 u5 : word),
       munch [(oa, oa + Z.of_nat w)] mI m' -> wmono psegsAS mI m' -> mem_inv psegsAS m' ->
       stk psegsAS m' lo (spz + -192) -> rw_cells psegsAS m' (spz + -192) [CB 192 fb] ->
       gz_blkA m' p ->
       rw_cells psegsAS m' p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       rw_cells psegsAS m' oa [CB w (firstn (w - n) o ++ firstn n o)] ->
       u8ro psegsAS m' (shadow_of oa) (shz_bytes oa (Z.of_nat w) r) ->
       evtF psegsAS RNG Q
         (MS (mkR ra sp gp tp t0 (wz (oa + Z.of_nat w - 1)) (wz (oa + Z.of_nat n - 1)) s0 (wz p) a0 (wz (p + 56)) a2 a3
                  (wz (Z.shiftr p 3 + SHB + 7)) (wz (oa + Z.of_nat w)) (wz (oa + Z.of_nat n)) (wz (- Z.of_nat n))
                  (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 t6)
             F (wz GZUA_SL_DONE) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra sp gp tp t0 (wz (oa + Z.of_nat w - 1)) (wz (oa + Z.of_nat n - 1)) s0 (wz p) a0 (wz (p + 56)) a2 a3
               (wz (Z.shiftr p 3 + SHB + 7)) (wz (oa + Z.of_nat w)) (wz (oa + Z.of_nat n)) (wz (- Z.of_nat k))
               (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz GZUA_SLIDE_HEAD) fc None m (seg_rom psegsAS)).
  Proof.
    intros j. induction j as [|j IH];
      intros Q RNG spz lo p r g m mI pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 fb o w n k
             ra sp gp tp t0 s0 a0 a2 a3 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
             Hj Hk Hnw Hlo SPR P0 OA0 OAM APO APF MI ST FR GEO FP APART BK FPH Hc C FOB HR SHO FSH MU WM K; [lia|].
    pose proof GEO as (LO & SP16 & SPH & SPL & IL). pose proof FP as (RIMG & RSTK).
    pose proof BK as (AL & SZ & RV). pose proof FPH as (FPB & FPS).
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (P24 : 0 < p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
    assert (OAR : 0 < oa /\ oa + Z.of_nat w <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in OAM; lia).
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB) by shdiv.
    assert (SVO : Z.shiftr p 3 + SHB + 31 <= oa \/ oa + Z.of_nat w <= Z.shiftr p 3 + SHB) by shdiv.
     
    assert (NSE : Z.of_nat (nshz oa (Z.of_nat w)) = Z.shiftr (oa + Z.of_nat w - 1) 3 - Z.shiftr oa 3 + 1).
    { unfold nshz. rewrite Z2Nat.id; [reflexivity|].
      rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. Z.div_mod_to_equations. lia. }
    assert (HSB : Z.of_nat (length (shz_bytes oa (Z.of_nat w) r)) = Z.of_nat (nshz oa (Z.of_nat w))).
    { unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
      pose proof (nshz_pos oa (Z.of_nat w) ltac:(lia) ltac:(lia)). lia. }
    remember (shz_bytes oa (Z.of_nat w) r) as SB eqn:ESB.
    remember (Z.of_nat (nshz oa (Z.of_nat w))) as NS eqn:ENS.
    assert (SBO : (Z.shiftr oa 3 + SHB + NS <= oa \/ oa + Z.of_nat w <= Z.shiftr oa 3 + SHB)
                  /\ 0 <= Z.shiftr oa 3 + SHB /\ Z.shiftr oa 3 + SHB + NS <= 2 ^ 63 /\ 0 < NS) by (rewrite NSE; shdiv).
    destruct SBO as (SBO1 & SBO2 & SBO3 & SBO4).
     
    remember (oa + Z.of_nat (n - k - 1)) as SA eqn:ESA.
    remember (oa + Z.of_nat (w - k - 1)) as DA eqn:EDA.
    assert (HSZ : shz psegsAS m oa (Z.of_nat w)) by (exists r; split; [exact HR| rewrite <- ESB; exact SHO]).
    destruct (gzua_shz_one psegsAS m oa (Z.of_nat w) SA ltac:(lia) ltac:(lia) ltac:(lia) HSZ ltac:(lia))
      as (ks & SOS & AOS).
    destruct (gzua_shz_one psegsAS m oa (Z.of_nat w) DA ltac:(lia) ltac:(lia) ltac:(lia) HSZ ltac:(lia))
      as (kd & SOD & AOD).
    assert (FSS : rng RNG (shadow_of SA) 1).
    { apply (rng_sub RNG (shadow_of oa) NS); [exact FSH| shdiv | rewrite NSE; shdiv]. }
    assert (FSD : rng RNG (shadow_of DA) 1).
    { apply (rng_sub RNG (shadow_of oa) NS); [exact FSH| shdiv | rewrite NSE; shdiv]. }
     
    unfold shadow_of in SHO.
    assert (FBS : rng RNG SA 1) by (apply (rng_sub RNG oa (Z.of_nat w)); [exact FOB| lia| lia]).
     
    destruct (gzua_cells_three psegsAS m oa w _ (n - k - 1) C ltac:(lia)) as (_ & LD & _).
    remember (nth (n - k - 1) (firstn (w - k) o ++ skipn (n - k) (firstn n o)) (Z_to_bv 8 0)) as bt eqn:Ebt.
    rewrite <- ESA in LD.
     
    first [ eapply (gzua_sl_src Q RNG SA (oa + Z.of_nat n - 1) (oa + Z.of_nat n) (- Z.of_nat k) ks m);
            [lia | lia | lia | exact MI | exact RIMG | exact SOS | exact AOS | exact FSS |]
          | idtac "LOOP_SRC"; pgoal; fail 1 ].
    intros u4 u5.
     
    first [ replace (oa + Z.of_nat n + - Z.of_nat k) with (SA + 1) by lia | idtac "LOOP_T3"; pgoal; fail 1 ].
    first [ eapply (gzua_sl_dst Q RNG SA DA (oa + Z.of_nat w - 1) (- Z.of_nat k) kd bt m);
            [lia | lia | lia | lia | lia | exact MI | exact RIMG | exact SOD | exact AOD | exact FSD | exact LD
             | exact FBS |]
          | idtac "LOOP_DST"; pgoal; fail 1 ].
    intros u4' u5'. clear SOS SOD HSZ.
     
    destruct (gzua_cells_three psegsAS m oa w _ (w - k - 1) C ltac:(lia)) as (P1 & P2 & P3).
    clear C LD. rewrite <- EDA in P2, P3.
    unfold gz_cells, c4, c8 in Hc.
    unfold GZUA_SL_STORE, GZUA_SLIDE_HEAD, GZUA_SL_DONE in *.
    zstep.
    first [ replace (oa + Z.of_nat w + - Z.of_nat k) with (DA + 1) by lia | idtac "LOOP_T4"; pgoal; fail 1 ].
    first [ zstep | idtac "LOOP_SB"; ppc; fail 1 ].
    first [ (rewrite le1_ZL; mem_after_store) | idtac "LOOP_MAS"; pmem; fail 1 ].
    rewrite ?byte_idL in P2.
     
    first [ shz_rdL SZ 7 | idtac "LOOP_SZ_LOST"; pu8; fail 1 ].
    first [ (zstep; zstep; if_false) | idtac "LOOP_SH56"; ppc; fail 1 ].
    first [ zstep | idtac "LOOP_LD_OUT"; ppc; fail 1 ].
    zstep. zstep. zstep.
    match goal with |- context [MS _ _ _ _ _ ?m1 _] => rename m1 into mS end.
    assert (C1 : rw_cells psegsAS mS oa [CB w (firstn (w - S k) o ++ skipn (n - S k) (firstn n o))]).
    { rewrite <- (gzua_sl_step o w n k (Z_to_bv 8 0)) by lia. rewrite <- (gzua_sl_nth o w n k (Z_to_bv 8 0)) by lia.
      rewrite <- Ebt.
      first [ apply (gzua_cells_glue3 psegsAS mS oa w _ _ _ (w - k - 1));
              [lia | exact P1 | subst DA; exact P2 | subst DA; exact P3]
            | idtac "LOOP_GLUE"; pcellat oa; pcellat DA; pgoal; fail 1 ]. }
    clear P1 P2 P3.
    assert (Hcf : rw_cells psegsAS mS p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2))
      by (unfold gz_cells, c4, c8; exact Hc).
    clear Hc.
    assert (BK' : gz_blkA mS p).
    { split; [exact AL|]. split; [| exact RV]. unfold shz0. rewrite N31. unfold shadow_of. exact SZ. }
    assert (SHO' : u8ro psegsAS mS (shadow_of oa) SB).
    { first [ exact SHO | idtac "LOOP_SHO_LOST"; pu8; fail 1 ]. }
    destruct (Nat.eq_dec j 0) as [J0|J0].
    -  
      brF_f_by B ltac:(brtac B). try clear B.
      zstep.
      replace (- Z.of_nat k + -1) with (- Z.of_nat n) by lia.
      replace (firstn (w - S k) o ++ skipn (n - S k) (firstn n o)) with (firstn (w - n) o ++ firstn n o) in C1
        by (replace (S k) with n by lia; rewrite Nat.sub_diag; reflexivity).
      first [ eapply K; [exact MU | exact WM | exact MI | exact ST | exact FR | exact BK' | exact Hcf | exact C1
                         | exact SHO']
            | idtac "LOOP_EXIT"; pgoal; fail 1 ].
    -  
      brF_t_by B ltac:(brtac B). try clear B.
      replace (- Z.of_nat k + -1) with (- Z.of_nat (S k)) by lia.
      clear SHO. rewrite ENS in FSH. subst SB.
      first [ eapply (IH Q RNG spz lo p r g mS mI pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 fb
                         o w n (S k));
              try eassumption; try lia
            | idtac "LOOP_IH"; pgoal; fail 1 ].
  Qed.

  Lemma gzua_slide_done : forall (Q : machine_state -> Prop) (RNG : footprint) (spz lo p A5 A7 v : Z) (g : gzst)
      (m : mem) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (fb : list byte)
      (ra sp gp tp t0 t1 t2 s0 a1 a2 a4 a6 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32),
    gz_mode g = GZ_READ -> 0 < gz_have g -> A5 + A7 = oa + v ->
    0 <= spz < 2 ^ 64 -> 0 < p ->
    mem_inv psegsAS m -> stk psegsAS m lo (spz + -192) -> rw_cells psegsAS m (spz + -192) [CB 192 fb] ->
    nrl_geoA 192 spz lo -> nrl_fpA RNG 192 spz -> (p + 248 <= spz - 192 \/ spz <= p) ->
    gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
    (forall (m' : mem) (u1 : word),
       munch [(p + 8, p + 16)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo (spz + -192) ->
       rw_cells psegsAS m' (spz + -192) [CB 192 fb] ->
       rw_cells psegsAS m' p (gz_cells (gz_set_next v g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
       evtF psegsAS RNG Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz p) (wz (p + 8)) u1 a2 (wz (Z.shiftr p 3 + SHB + 1)) a4 (wz (oa + v)) a6
                  (wz A7) (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz GZUA_INS) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 (wz p) (wz (p + 8)) a1 a2 (wz (Z.shiftr p 3 + SHB + 1)) a4 (wz A5) a6 (wz A7)
               (wz SHB) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz GZUA_SL_DONE) fc None m (seg_rom psegsAS)).
  Proof.
    intros Q RNG spz lo p A5 A7 v g m pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 fb
           ra sp gp tp t0 t1 t2 s0 a1 a2 a4 a6 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc
           Hmode HV0 EV SPR P0 MI ST FR GEO FP APART (AL & SZ & RV) (FPB & FPS) Hc K.
    assert (NL : gz_next_live g = true).
    { unfold gz_next_live, gz_rd. rewrite Hmode, Z.eqb_refl. apply Z.ltb_lt. lia. }
    destruct GEO as (LO & SP16 & SPH & SPL & IL). destruct FP as (RIMG & RSTK).
    pose proof (munch_refl [(p + 8, p + 16)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    unfold gz_cells, c4, c8 in Hc. rewrite Hmode, NL in Hc. unfold GZ_READ in Hc. cbv iota in Hc.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (P24 : 0 < p /\ p + 248 <= 2 ^ 47) by (unfold amem_rng, HIGHMEM_LO, SHB in RV; lia).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= spz - 192) by shdiv.
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SVP : Z.shiftr p 3 + SHB + 31 <= p \/ p + 248 <= Z.shiftr p 3 + SHB) by shdiv.
    unfold HIGHMEM_LO in SPL. unfold GZUA_SL_DONE, GZUA_INS in *.
     
    zstep.
    first [ replace (A5 + A7) with (oa + v) by lia | idtac "DONE_A5"; pgoal; fail 1 ].
    shz_rdL SZ 1.
    first [ (zstep; zstep; if_false) | idtac "DONE_SH8"; ppc; fail 1 ].
    first [ zstep | idtac "DONE_SD"; ppc; fail 1 ].
    first [ eapply K; [exact MU| exact WM| exact MI| exact ST| exact FR|] | idtac "DONE_END"; pgoal; fail 1 ].
    assert (Hm' : gz_mode (gz_set_next v g) = GZ_READ) by exact Hmode.
    assert (Hnl : gz_next_live (gz_set_next v g) = true) by exact NL.
    unfold gz_cells, c4, c8. rewrite Hnl, Hm'. unfold GZ_READ.
    change (gz_next (gz_set_next v g)) with v.
    first [ exact Hc | idtac "DONE_CELLS"; pcellat p; pgoal; fail 1 ].
  Qed.
End GzUngetcWalkSlideA.
