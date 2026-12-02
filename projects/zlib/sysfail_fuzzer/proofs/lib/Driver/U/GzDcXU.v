(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step Frame Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzDpostSeqP GzReadLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzDecompWalkU GzAvailPfU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).

 
Lemma cells_fieldX : forall m A cs n, rw_cells psegsUS m A cs ->
  rw_cells psegsUS m (A + Z.of_nat (cells_size (firstn n cs))) (firstn 1 (skipn n cs)).
Proof.
  intros m A cs n H. rewrite <- (firstn_skipn n cs) in H.
  destruct (GzAvailPfU.rw_cells_split2 m A _ _ H) as [_ H2].
  rewrite <- (firstn_skipn 1 (skipn n cs)) in H2.
  destruct (GzAvailPfU.rw_cells_split2 m _ _ _ H2) as [H3 _]. exact H3.
Qed.

 
Lemma cells_keepX : forall (iv : list (Z * Z)) m m' A cs, rw_cells psegsUS m A cs -> munch iv m m' -> wmono psegsUS m m' ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> outside iv a) -> rw_cells psegsUS m' A cs.
Proof.
  intros iv m m' A cs C MU WM HO.
  exact (DrvAgree.rw_cells_magree psegsUS _ m m' _ _ (DrvAgree.magree_of_munch psegsUS _ m m' MU WM) C HO).
Qed.

 
Lemma join_hd3 : forall m p n pad1 b0 rest,
  rw_cells psegsUS m p [C4 (Z_to_bv 64 n)] -> rw_cells psegsUS m (p + 4) [CB 4 pad1] ->
  rw_cells psegsUS m (p + 8) [C8 (Z_to_bv 64 b0)] -> rw_cells psegsUS m (p + 16) rest ->
  rw_cells psegsUS m p (C4 (Z_to_bv 64 n) :: CB 4 pad1 :: C8 (Z_to_bv 64 b0) :: rest).
Proof.
  intros m p n pad1 b0 rest H0 H1 H2 H3.
  apply (GzAvailPfU.rw_cells_join2 m p [C4 (Z_to_bv 64 n)] (CB 4 pad1 :: C8 (Z_to_bv 64 b0) :: rest)); [exact H0 |].
  replace (p + Z.of_nat (cells_size [C4 (Z_to_bv 64 n)])) with (p + 4) by (cbn [cells_size csize Nat.add]; lia).
  apply (GzAvailPfU.rw_cells_join2 m (p + 4) [CB 4 pad1] (C8 (Z_to_bv 64 b0) :: rest)); [exact H1 |].
  replace (p + 4 + Z.of_nat (cells_size [CB 4 pad1])) with (p + 8) by (cbn [cells_size csize Nat.add]; lia).
  apply (GzAvailPfU.rw_cells_join2 m (p + 8) [C8 (Z_to_bv 64 b0)] rest); [exact H2 |].
  replace (p + 8 + Z.of_nat (cells_size [C8 (Z_to_bv 64 b0)])) with (p + 16) by (cbn [cells_size csize Nat.add]; lia).
  exact H3.
Qed.

 
Lemma join_mid2 : forall m A r1 w1 w2 r2,
  rw_cells psegsUS m A r1 -> rw_cells psegsUS m (A + Z.of_nat (cells_size r1)) [C4 w1] ->
  rw_cells psegsUS m (A + Z.of_nat (cells_size r1) + 4) [C4 w2] ->
  rw_cells psegsUS m (A + Z.of_nat (cells_size r1) + 8) r2 ->
  rw_cells psegsUS m A (r1 ++ [C4 w1; C4 w2] ++ r2).
Proof.
  intros m A r1 w1 w2 r2 H0 H1 H2 H3.
  apply (GzAvailPfU.rw_cells_join2 m A r1 ([C4 w1; C4 w2] ++ r2)); [exact H0 |].
  apply (GzAvailPfU.rw_cells_join2 m _ [C4 w1] (C4 w2 :: r2)); [exact H1 |].
  replace (A + Z.of_nat (cells_size r1) + Z.of_nat (cells_size [C4 w1])) with (A + Z.of_nat (cells_size r1) + 4)
    by (cbn [cells_size csize Nat.add]; lia).
  apply (GzAvailPfU.rw_cells_join2 m _ [C4 w2] r2); [exact H2 |].
  replace (A + Z.of_nat (cells_size r1) + 4 + Z.of_nat (cells_size [C4 w2])) with (A + Z.of_nat (cells_size r1) + 8)
    by (cbn [cells_size csize Nat.add]; lia).
  exact H3.
Qed.

Section DcExitU.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Hypothesis GZ_RHEAP_HSTORE : GzCallP.GZ_RHEAP_HSTORE psegsUS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RPRES_X : GzCallP.GZ_RPRES_X psegsUS rpresS.
  Hypothesis GZ_RAUXV_HSTORE : GzCallP.GZ_RAUXV_HSTORE psegsUS RHEAP rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME psegsUS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_HEAP_APART_XSYS : GzCallP.GZ_HEAP_APART_XSYS AddrUS.d_fabsent RHEAP sched_fp RATPS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis GZ_RPRES_SHIFT : GzDpostSeqP.GZ_RPRES_SHIFT rpresS.
  Hypothesis GZ_RPRES_SHRINK : GzReadLawsP.GZ_RPRES_SHRINK rpresS rclientS.

  #[local] Abbreviation cpre := (@GzCallP.gz_call_pre rc psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS
                                   RATPS prelro0S).
  #[local] Abbreviation cpost := (GzCallP.gz_call_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep
                                    sched_fp rauxv_okS).

   
  Lemma cpost_shrinkU : forall (sp tp : word) (LB LBL : list block) (Xk X : Z -> Prop) (lo : Z) (m : mem) (st' : PState)
      (d' : DS) (m' : mem) (LBL' : list block) (fc' : bv 32) (B : Z),
    cpost sp tp LB LBL Xk lo m st' d' m' LBL' fc' B ->
    (forall a, Xk a -> X a \/ (~ rclientS (LB ++ LBL) (bv_unsigned sp) a /\ ~ GzCallP.gz_in_blks LBL a)) ->
    cpost sp tp LB LBL X lo m st' d' m' LBL' fc' B.
  Proof using GZ_RPRES_SHRINK GZ_RPRES_WEAKEN.
    intros sp tp LB LBL Xk X lo m st' d' m' LBL' fc' B (DP & XP & ND & IDS) HX.
    destruct DP as (U1 & U2 & U3 & U4 & U5 & URP & U7 & U8 & U9 & UKP).
    refine (conj (conj U1 (conj U2 (conj U3 (conj U4 (conj U5 (conj _ (conj U7 (conj U8 (conj U9 _)))))))))
              (conj XP (conj ND IDS))).
    - apply (GZ_RPRES_SHRINK _ _ _ Xk).
      + apply (GZ_RPRES_WEAKEN _ _ _ _ _ _ m m' URP); [clear; lia | intros k Hk; exact Hk |].
        intros a [Ia | Ia]; [right; exact Ia | left; right; exact Ia].
      + intros a Xa. destruct (HX a Xa) as [Wa | (NR & _)]; [left; left; exact Wa | right; exact NR].
    - intros k Ik. destruct (UKP k Ik) as [I4 | Wk]; [left; exact I4 | right].
      intros a Ra. destruct (HX a (Wk a Ra)) as [Wa | (_ & NB)]; [exact Wa |].
      exfalso. apply NB. exists k. exact (conj Ik Ra).
  Qed.

   
  Variables (Dz Tz : Z) (m0 : mem) (st0 : PState) (d0 : DS) (LB LBL0 : list block) (ra sp gp tp : word) (fc0 : bv 32)
            (lo B p : Z) (g0 : gzst) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (j : list byte) (m1 : mem)
            (W : Z -> Prop).
  Hypothesis PRE0 : cpre Dz Tz m0 st0 d0 LB LBL0 ra sp tp fc0 lo B.
  Hypothesis HDz : 96 <= Dz.
  Hypothesis HPB : 0 < p /\ p + 248 <= 2^47.
  Hypothesis MU1 : munch [(bv_unsigned sp - 96, bv_unsigned sp)] m0 m1.
  Hypothesis WM1 : wmono psegsUS m0 m1.

  #[local] Notation spk := (Z_to_bv 64 (bv_unsigned sp + -96)).
   
  Definition frxU : list cell :=
    [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
   
  Definition XWU (a : Z) : Prop := gzfp (bmapS (DState.d_blocks d0) LBL0) p g0 a \/ W a.
   
  Definition xresU (ret : Z) : Z := if ret =? 1 then 0 else if ret =? 0 then 0 else -1.
   
  Definition xgU (ret : Z) (g : gzst) : gzst := if ret =? 1 then gz_set_how LOOK (gz_set_junk 0 g) else g.

  Lemma spk_vU : bv_unsigned spk = bv_unsigned sp + -96 /\ ATOP <= lo /\ lo <= bv_unsigned sp - Dz.
  Proof using PRE0 HDz.
    pose proof PRE0 as ((_ & _ & _ & _ & _ & HSYS & _ & _ & HAT & _) & (_ & _ & _ & _ & HB47 & _)).
    destruct HSYS as (_ & _ & HLO & _).
    pose proof (@ATOP_lo rc) as AL.
    pose proof (bv_unsigned_in_range _ sp) as HSR. unfold bv_modulus in HSR. change (2 ^ Z.of_N 64) with (2 ^ 64) in HSR.
    split; [rewrite unsigned_lit by (clear - HLO HAT AL HDz HSR; lia); reflexivity |].
    split; [exact HAT | clear - HLO HDz; lia].
  Qed.

  

  Lemma dexitU : forall (ret had b0 : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block)
      (fc : bv 32) (Xk : Z -> Prop) (pa ma ia oa nx st' jk hw ef rs fn ni : Z) (pad1 pad2 zr1 zr2 : list byte)
      (ra' t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (P : machine_state -> Prop),
    cpost spk tp LB LBL0 Xk lo m1 st d m LBL fc B ->
    (forall a, Xk a -> XWU a \/ (~ rclientS (LB ++ LBL0) (bv_unsigned spk) a /\ ~ GzCallP.gz_in_blks LBL0 a)) ->
    rw_cells psegsUS m (bv_unsigned sp + -96) frxU ->
    rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni (b0 + Z.of_nat (length acc))
                            (had - Z.of_nat (length acc)) pad1 pad2 zr1 zr2) ->
    gz_has_def g = false -> gz_rd g = true ->
    0 <= Z.of_nat (length acc) <= had -> had < 2^31 -> -2^31 <= ret < 2^31 ->
    0 < b0 -> b0 + Z.of_nat (length acc) < 2^64 ->
    (forall a, p <= a < p + 248 -> GzCallP.gz_in_blks LBL a) ->
    (forall (m' : mem) (a1' a2' a3' : word),
       cpost sp tp LB LBL0 XWU lo m0 st d m' LBL fc B ->
       (forall x : word, ~ (p <= bv_unsigned x < p + 76) -> m' x = m x) -> wmono psegsUS m m' ->
       rw_cells psegsUS m' p (C4 (Z_to_bv 64 (Z.of_nat (length acc))) :: CB 4 pad1 :: C8 (Z_to_bv 64 b0)
                             :: skipn 3 (gz_cells (xgU ret g) pa ma ia oa nx st' jk hw ef rs fn ni
                                           (b0 + Z.of_nat (length acc)) (had - Z.of_nat (length acc)) pad1 pad2 zr1 zr2)) ->
       P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (xresU ret)) a1' a2' a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                  s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS P (MS (mkR ra' spk gp tp t0 t1 t2 (Z_to_bv 64 p) (Z_to_bv 64 ret) a0 a1 a2 a3 a4 a5 a6 a7
                          (Z_to_bv 64 (p + 136)) (Z_to_bv 64 had) (Z_to_bv 64 (-1)) (Z_to_bv 64 (-3)) (Z_to_bv 64 (-4))
                          (Z_to_bv 64 1) (Z_to_bv 64 (-2)) (Z_to_bv 64 2) s10 s11 t3 t4 t5 t6)
                    F (Z_to_bv 64 GzDecompWalkU.GD_140) fc None m (seg_rom psegsUS)).
  Proof using PRE0 HDz HPB MU1 WM1 GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME
    GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_SHIFT GZ_RPRES_SHRINK.
    intros ret had b0 acc g m st d LBL fc Xk pa ma ia oa nx st' jk hw ef rs fn ni pad1 pad2 zr1 zr2 ra' t0 t1 t2 a0 a1 a2
      a3 a4 a5 a6 a7 t3 t4 t5 t6 F P CP HXk FR Hc HD HRD HA HH HR HB0 HO SB HP.
    destruct spk_vU as (Espk & HAT & Hlo).
    pose proof (@ATOP_lo rc) as AL.
    pose proof CP as ((MIF & STF & _ & RHF & _) & _).
    set (n := Z.of_nat (length acc)) in *.
     
    assert (PAT : p + 248 <= ATOP).
    { destruct (SB (p + 247) ltac:(clear - HPB; lia)) as (k & Hk & Ha).
      destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k RHF (in_or_app _ _ _ (or_intror Hk))) as (_ & _ & H2).
      clear - Ha H2. lia. }
     
    assert (CA : rw_cells psegsUS m (p + 168) [C4 (Z_to_bv 64 (had - n))]).
    { pose proof (cells_fieldX m p _ 30 Hc) as C. unfold gz_cells in C. cbn [firstn skipn] in C. rewrite HD in C.
      exact C. }
    assert (CO : rw_cells psegsUS m (p + 160) [C8 (Z_to_bv 64 (b0 + n))]).
    { pose proof (cells_fieldX m p _ 29 Hc) as C. unfold gz_cells in C. cbn [firstn skipn] in C. rewrite HD in C.
      exact C. }
    assert (C0 : rw_cells psegsUS m p [C4 (Z_to_bv 64 (gz_have g))]).
    { pose proof (cells_fieldX m p _ 0 Hc) as C. cbn [firstn cells_size Z.of_nat] in C. rewrite Z.add_0_r in C.
      exact C. }
    pose proof (cells_fieldX m p _ 2 Hc) as HN8. unfold gz_cells in HN8. cbn [firstn skipn] in HN8.
    pose proof (cells_fieldX m p _ 12 Hc) as HJ68. unfold gz_cells in HJ68. cbn [firstn skipn] in HJ68.
    pose proof (cells_fieldX m p _ 13 Hc) as HH72. unfold gz_cells in HH72. cbn [firstn skipn] in HH72.
    assert (PAD : rw_cells psegsUS m (p + 4) [CB 4 pad1]) by exact (cells_fieldX m p _ 1 Hc).
    assert (REST : rw_cells psegsUS m (p + 16)
                     (skipn 3 (gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni (b0 + n) (had - n) pad1 pad2 zr1 zr2))).
    { pose proof Hc as Hc'. rewrite <- (firstn_skipn 3 (gz_cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) in Hc'.
      destruct (GzAvailPfU.rw_cells_split2 m p _ _ Hc') as [_ H2]. exact H2. }
     
    assert (POST : forall m' : mem, (forall x : word, ~ (p <= bv_unsigned x < p + 76) -> m' x = m x) ->
                   wmono psegsUS m m' -> mem_inv psegsUS m' -> rw_cells psegsUS m' (bv_unsigned sp + -96) frxU ->
                   cpost sp tp LB LBL0 XWU lo m0 st d m' LBL fc B).
    { intros m' HM WM MI' FR'.
      apply (GzDpostSeqP.gz_call_post_seq_wf psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
               RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME GZ_SCHED_BELOW
               GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_SHIFT
               Dz Tz m0 st0 d0 LB LBL0 ra sp spk tp fc0 fc lo B m1 m m' XWU XWU st d LBL PRE0).
      - rewrite Espk. clear - HDz Hlo HAT AL. lia.
      - intros x Hx _. apply MU1. cbn [outside]. rewrite Espk in Hx. split; [clear - Hx; lia | exact I].
      - exact WM1.
      - exact (cpost_shrinkU spk tp LB LBL0 Xk XWU lo m1 st d m LBL fc B CP HXk).
      - intros x _ Hn. apply HM. intros Hx. apply Hn. split.
        + unfold XWU, gzfp. left. left. clear - Hx. lia.
        + destruct (SB (bv_unsigned x) ltac:(clear - Hx; lia)) as (k & Hk & Ha).
          exists k. split; [apply in_or_app; right; exact Hk | exact Ha].
      - exact WM.
      - exact MI'.
      - pose proof (Frame.stk_of_rw_cells _ _ _ _ FR') as STK.
        rewrite Espk.
        replace (bv_unsigned sp + -96 + Z.of_nat (cells_size frxU)) with (bv_unsigned sp) in STK
          by (unfold frxU; cbn [cells_size csize]; lia).
        exact STK.
      - intros a Ha. left. exact Ha. }
    assert (C8' : rw_cells psegsUS m (p + 8) [C8 (Z_to_bv 64 (if gz_next_live g then oa + gz_next g else nx))])
      by exact HN8.
    assert (C68' : rw_cells psegsUS m (p + 68) [C4 (Z_to_bv 64 (pick (gz_rd g) (gz_junk g) jk))]) by exact HJ68.
    assert (C72' : rw_cells psegsUS m (p + 72) [C4 (Z_to_bv 64 (pick (gz_rd g) (gz_how g) hw))]) by exact HH72.
    clear HN8 HJ68 HH72.
    rewrite Espk in STF.
     
    set (CS := gz_cells g pa ma ia oa nx st' jk hw ef rs fn ni (b0 + n) (had - n) pad1 pad2 zr1 zr2) in *.
    assert (RS : rw_cells psegsUS m (p + 16) (firstn 9 (skipn 3 CS))
                 /\ rw_cells psegsUS m (p + 76) (skipn 2 (skipn 9 (skipn 3 CS)))).
    { pose proof REST as R. rewrite <- (firstn_skipn 9 (skipn 3 CS)) in R.
      destruct (GzAvailPfU.rw_cells_split2 m _ _ _ R) as [R1 R2].
      rewrite <- (firstn_skipn 2 (skipn 9 (skipn 3 CS))) in R2.
      destruct (GzAvailPfU.rw_cells_split2 m _ _ _ R2) as [_ R3].
      split; [exact R1 |].
      replace (p + 76) with (p + 16 + Z.of_nat (cells_size (firstn 9 (skipn 3 CS)))
                             + Z.of_nat (cells_size (firstn 2 (skipn 9 (skipn 3 CS)))))
        by (unfold CS, gz_cells; cbn [firstn skipn cells_size csize c4 c8 Nat.add]; lia).
      exact R3. }
    destruct RS as (R1 & R2).
    assert (SZR1 : Z.of_nat (cells_size (firstn 9 (skipn 3 CS))) = 52)
      by (unfold CS, gz_cells; cbn [firstn skipn cells_size csize c4 c8 Nat.add]; lia).
    assert (SZR2 : Z.of_nat (cells_size (skipn 2 (skipn 9 (skipn 3 CS)))) = 172)
      by (unfold CS, gz_cells; cbn [firstn skipn cells_size csize c4 c8 Nat.add]; lia).
    destruct (Z.eq_dec ret 1) as [E1 | N1]; [| destruct (Z.eq_dec ret 0) as [E0 | N0]].
    -  
      subst ret.
      eapply (GzDecompWalkU.gd_tend _ p had (had - n) (b0 + n));
        [clear - HPB; lia | clear - HPB; lia | clear - HA; lia | exact HH | clear - HA HB0 HO; lia | exact MIF
        | exact CA | exact CO | exact C0 | exact C8' | exact C68' | exact C72' |].
      intros m' y12 y13 MU WM MI' Chv Cnx C68n C72n.
      assert (HM : forall x : word, ~ (p <= bv_unsigned x < p + 76) -> m' x = m x).
      { intros x Hx. apply MU. cbn [outside]. repeat split; clear - Hx; lia. }
      assert (FR' : rw_cells psegsUS m' (bv_unsigned sp + -96) frxU).
      { apply (cells_keepX _ m m' _ _ FR MU WM). intros a Ha. unfold frxU in Ha.
        cbn [cells_size csize Nat.add] in Ha. cbn [outside]. repeat split; clear - Ha PAT HAT Hlo HDz; lia. }
      assert (ST' : stk psegsUS m' lo (bv_unsigned sp + -96)).
      { apply (Frame.stk_transport_disjoint psegsUS _ m m' lo _ STF MU WM).
        cbn [disjoint_from]. repeat split; clear - PAT HAT Hlo HDz; lia. }
      apply (GzDecompWalkU.gd_epi _ (bv_unsigned sp) lo j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 m' F fc);
        [exact MI' | exact ST' | clear - Hlo HDz; lia | exact FR' |].
      intros STf. rewrite Z_to_bv_bv_unsigned. apply evt_done.
      replace (had - (had - n)) with n in Chv, Cnx by (clear; lia).
      replace (b0 + n - n) with b0 in Cnx by (clear; lia).
      apply (HP m' (Z_to_bv 64 1) y12 y13 (POST m' HM WM MI' FR') HM WM).
      assert (EQR : skipn 3 (gz_cells (xgU 1 g) pa ma ia oa nx st' jk hw ef rs fn ni (b0 + n) (had - n) pad1 pad2 zr1 zr2)
                    = firstn 9 (skipn 3 CS) ++ [C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)] ++ skipn 2 (skipn 9 (skipn 3 CS))).
      { unfold xgU. rewrite Z.eqb_refl. unfold CS, gz_cells. cbn [skipn firstn app].
        change (gz_rd (gz_set_how LOOK (gz_set_junk 0 g))) with (gz_rd g). rewrite HRD. reflexivity. }
      rewrite EQR.
      apply join_hd3; [exact Chv | | exact Cnx |].
      + apply (cells_keepX _ m m' _ _ PAD MU WM). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
        cbn [outside]. repeat split; clear - Ha; lia.
      + apply join_mid2.
        * apply (cells_keepX _ m m' _ _ R1 MU WM). intros a Ha. rewrite SZR1 in Ha.
          cbn [outside]. repeat split; clear - Ha; lia.
        * rewrite SZR1. replace (p + 16 + 52) with (p + 68) by (clear; lia). exact C68n.
        * rewrite SZR1. replace (p + 16 + 52 + 4) with (p + 72) by (clear; lia). exact C72n.
        * rewrite SZR1. replace (p + 16 + 52 + 8) with (p + 76) by (clear; lia).
          apply (cells_keepX _ m m' _ _ R2 MU WM). intros a Ha. rewrite SZR2 in Ha.
          cbn [outside]. repeat split; clear - Ha; lia.
    -  
      subst ret.
      eapply (GzDecompWalkU.gd_tok0 _ p had (had - n) (b0 + n));
        [clear - HPB; lia | clear - HPB; lia | clear - HA; lia | exact HH | clear - HA HB0 HO; lia | exact MIF
        | exact CA | exact CO | exact C0 | exact C8' |].
      intros m' y12 y13 MU WM MI' Chv Cnx.
      assert (HM : forall x : word, ~ (p <= bv_unsigned x < p + 76) -> m' x = m x).
      { intros x Hx. apply MU. cbn [outside]. repeat split; clear - Hx; lia. }
      assert (FR' : rw_cells psegsUS m' (bv_unsigned sp + -96) frxU).
      { apply (cells_keepX _ m m' _ _ FR MU WM). intros a Ha. unfold frxU in Ha.
        cbn [cells_size csize Nat.add] in Ha. cbn [outside]. repeat split; clear - Ha PAT HAT Hlo HDz; lia. }
      assert (ST' : stk psegsUS m' lo (bv_unsigned sp + -96)).
      { apply (Frame.stk_transport_disjoint psegsUS _ m m' lo _ STF MU WM).
        cbn [disjoint_from]. repeat split; clear - PAT HAT Hlo HDz; lia. }
      apply (GzDecompWalkU.gd_epi _ (bv_unsigned sp) lo j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 m' F fc);
        [exact MI' | exact ST' | clear - Hlo HDz; lia | exact FR' |].
      intros STf. rewrite Z_to_bv_bv_unsigned. apply evt_done.
      replace (had - (had - n)) with n in Chv, Cnx by (clear; lia).
      replace (b0 + n - n) with b0 in Cnx by (clear; lia).
      apply (HP m' (Z_to_bv 64 1) y12 y13 (POST m' HM WM MI' FR') HM WM).
      unfold xgU. cbn [Z.eqb Pos.eqb]. fold CS.
      apply join_hd3; [exact Chv | | exact Cnx |].
      + apply (cells_keepX _ m m' _ _ PAD MU WM). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
        cbn [outside]. repeat split; clear - Ha; lia.
      + apply (cells_keepX _ m m' _ _ REST MU WM). intros a Ha.
        assert (SZ : Z.of_nat (cells_size (skipn 3 CS)) = 232)
          by (unfold CS, gz_cells; cbn [firstn skipn cells_size csize c4 c8 Nat.add]; lia).
        rewrite SZ in Ha. cbn [outside]. repeat split; clear - Ha; lia.
    -  
      eapply (GzDecompWalkU.gd_terr _ p ret had (had - n) (b0 + n));
        [exact HR | exact N0 | exact N1 | clear - HPB; lia | clear - HPB; lia | clear - HA; lia | exact HH
        | clear - HA HB0 HO; lia | exact MIF | exact CA | exact CO | exact C0 | exact C8' |].
      intros m' y12 y13 MU WM MI' Chv Cnx.
      assert (HM : forall x : word, ~ (p <= bv_unsigned x < p + 76) -> m' x = m x).
      { intros x Hx. apply MU. cbn [outside]. repeat split; clear - Hx; lia. }
      assert (FR' : rw_cells psegsUS m' (bv_unsigned sp + -96) frxU).
      { apply (cells_keepX _ m m' _ _ FR MU WM). intros a Ha. unfold frxU in Ha.
        cbn [cells_size csize Nat.add] in Ha. cbn [outside]. repeat split; clear - Ha PAT HAT Hlo HDz; lia. }
      assert (ST' : stk psegsUS m' lo (bv_unsigned sp + -96)).
      { apply (Frame.stk_transport_disjoint psegsUS _ m m' lo _ STF MU WM).
        cbn [disjoint_from]. repeat split; clear - PAT HAT Hlo HDz; lia. }
      apply (GzDecompWalkU.gd_epi _ (bv_unsigned sp) lo j ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 m' F fc);
        [exact MI' | exact ST' | clear - Hlo HDz; lia | exact FR' |].
      intros STf. rewrite Z_to_bv_bv_unsigned. apply evt_done.
      replace (had - (had - n)) with n in Chv, Cnx by (clear; lia).
      replace (b0 + n - n) with b0 in Cnx by (clear; lia).
      assert (XR : xresU ret = -1)
        by (unfold xresU; rewrite (proj2 (Z.eqb_neq ret 1) N1), (proj2 (Z.eqb_neq ret 0) N0); reflexivity).
      assert (XG : xgU ret g = g) by (unfold xgU; rewrite (proj2 (Z.eqb_neq ret 1) N1); reflexivity).
      pose proof (HP m' (Z_to_bv 64 1) y12 y13 (POST m' HM WM MI' FR') HM WM) as HP'.
      rewrite XR, XG in HP'. fold CS in HP'.
      apply HP'.
      apply join_hd3; [exact Chv | | exact Cnx |].
      + apply (cells_keepX _ m m' _ _ PAD MU WM). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
        cbn [outside]. repeat split; clear - Ha; lia.
      + apply (cells_keepX _ m m' _ _ REST MU WM). intros a Ha.
        assert (SZ : Z.of_nat (cells_size (skipn 3 CS)) = 232)
          by (unfold CS, gz_cells; cbn [firstn skipn cells_size csize c4 c8 Nat.add]; lia).
        rewrite SZ in Ha. cbn [outside]. repeat split; clear - Ha; lia.
  Qed.
End DcExitU.
