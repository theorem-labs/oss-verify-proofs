(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require GzipOutputLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDecompStaticOutputA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage
  InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require Callee6i InfcLlU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.J6U Require Import InflA_ClS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputCtxA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputMemA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputStateA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputArmsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputFactsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflA_Tab2a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflA_Ll1a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflA_Ll2a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflA_Ll3a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import InflA_Ll5a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputRegistersA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputTemporaryFrameA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputLlLibA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.J6A Require Import GzipOutputLlR1aA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Lemma ill_A_eq : ill_A = pca_arm LENLENS.
Proof. vm_compute. reflexivity. Qed.

Section LL.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v). Local Abbreviation R0 := (ca_R0 v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation TOT0 := (ca_TOT0 v). Local Abbreviation WB := (ca_WB v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).

  Local Ltac zg := cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
  Local Ltac wo :=
    repeat (apply cell_write_other; [| lia | zg | lia | rewrite ?length_Z_to_le_bytes'; zg
                                    | rewrite ?length_Z_to_le_bytes'; zg]);
    first [assumption | apply cell_write_same; [lia | zg]].

   
  Lemma ll_loop : forall (k : nat) (w0 : iw) (M0 : word -> option byte) (w : iw) (R : bvmap 5 word)
                         (M : word -> option byte),
    llr v w0 M0 w R M -> is_ncode (w_s w) - is_have (w_s w) <= Z.of_nat k ->
    match lenlens_while1 k w with
    | ARun _ w1 => exists R' M', mstepsF s6a_segs RNG (mkst R (zw ill_H) M s6a_rom) (mkst R' (zw ill_Z) M' s6a_rom)
                                 /\ llz v w0 M0 w1 R' M'
    | ALeave wl => exists R' M', mstepsF s6a_segs RNG (mkst R (zw ill_H) M s6a_rom) (mkst R' (zw pca_leave) M' s6a_rom)
                                 /\ leave_postA v w0 M0 wl R' M'
    | ARet _ _ => False
    end.
  Proof using C FP.
    induction k as [|k IH]; intros w0 M0 [s c r] R M HL Hk.
    { destruct HL as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hlt) & _).
      cbn [w_s] in Hlt, Hk. lia. }
    destruct HL as (HL0 & PI). pose proof HL0 as HL0'.
    destruct HL0 as (HM & MF & HX & RG & KP & HF & G26 & G19 & G24 & G30 & G21n & G16 & G14 & G11 & G15 & G13 & G6 & G21
                     & C504 & Hm & Hlt).
     
    unfold llmem, LMEMAN in HM. destruct HM as (n0 & HM).
    cbn [w_s w_r w_c wset_r] in *.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
     
    assert (AFTER : forall r1 R1 M1, NEEDBITS 3 (mkW s c r) = ARun tt (mkW s c r1) -> 3 <= ir_bits r1 ->
              llr0 v w0 M0 (mkW s c r1) R1 M1 ->
              mstepsF s6a_segs RNG (mkst R (zw ill_H) M s6a_rom) (mkst R1 (zw ill_B) M1 s6a_rom) ->
              match lenlens_while1 (Datatypes.S k) (mkW s c r) with
              | ARun _ w1 => exists R' M', mstepsF s6a_segs RNG (mkst R (zw ill_H) M s6a_rom)
                                             (mkst R' (zw ill_Z) M' s6a_rom) /\ llz v w0 M0 w1 R' M'
              | ALeave wl => exists R' M', mstepsF s6a_segs RNG (mkst R (zw ill_H) M s6a_rom)
                                             (mkst R' (zw pca_leave) M' s6a_rom) /\ leave_postA v w0 M0 wl R' M'
              | ARet _ _ => False
              end).
    { intros r1 R1 M1 HN Hb3 HB1 MS1. rewrite (ll1_step_run k s c r r1 Hlt HN).
      destruct (ll_body v C RNG FP w0 M0 s c r r1 R1 M1 PI HN Hb3 HB1)
        as (R2 & M2 & [(Hl2 & MS2 & HL2) | (Hg2 & MS2 & HZ2)]).
      - pose proof (llA_of_pinv _ _ _ _ _ PI Hm) as (_ & QH & _). cbn [w_s] in QH.
        assert (Ehv : is_have (ll1_s s (ir_hold r1)) = is_have s + 1)
          by (unfold ll1_s; cbn [is_have iset_have]; apply wrap32_id; lia).
        assert (Enc : is_ncode (ll1_s s (ir_hold r1)) = is_ncode s) by reflexivity.
        assert (Hk' : is_ncode (w_s (mkW (ll1_s s (ir_hold r1)) c (cdrop r1 3)))
                      - is_have (w_s (mkW (ll1_s s (ir_hold r1)) c (cdrop r1 3))) <= Z.of_nat k)
          by (cbn [w_s]; rewrite Ehv, Enc; lia).
        pose proof (IH w0 M0 _ R2 M2 HL2 Hk') as P.
        destruct (lenlens_while1 k (mkW (ll1_s s (ir_hold r1)) c (cdrop r1 3))) as [u w1|wl|rc wl]; [| | exact P].
        + destruct P as (R3 & M3 & MS3 & P3). exists R3, M3.
          split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3)) | exact P3].
        + destruct P as (R3 & M3 & MS3 & P3). exists R3, M3.
          split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3)) | exact P3].
      - rewrite (ll1_done k _ c (cdrop r1 3) Hg2). exists R2, M2.
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2) | exact HZ2]. }
    destruct (Z_lt_le_dec (ir_bits r) 3) as [Hb|Hb].
    - destruct (Z.eq_dec (ir_have r) 0) as [H0|H0].
      +  
        assert (HN : NEEDBITS 3 (mkW s c r) = ALeave (mkW s c r)) by (exact (nb_leave 7 3 (mkW s c r) Hb H0)).
        rewrite (ll1_step_leave k s c r _ Hlt HN).
        assert (G24' : getr R 27 = zw 0) by (rewrite G24, H0; reflexivity).
        destruct (ill_dry RNG M R (ir_bits r) G19 G24' ltac:(lia)) as (R1 & MS1 & FR1).
        pose proof (la_retc _ _ _ HM) as C296. cbn [w_r ir_ret irset_next] in C296.
        pose proof (cell_mod s6a_segs M (FA + 288) 8 _ (ir_ret r mod 2 ^ 64) C296
                      ltac:(change (8 * Z.of_nat 8) with 64; apply Z.mod_mod; lia)) as C296'.
        assert (Hrt : 0 <= ir_ret r mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
        pose proof (ia_fs v _ _ 360 _ HM ltac:(unfold ia_fslots; ia_inl)) as C368.
        rewrite ShadowSym.shadow_of_div in C368.
        pose proof (la_sh _ _ _ HM) as (_ & Zz & _).
         
        pose proof (ia_leave_ll M R1 FA S ZP (ir_ret r mod 2 ^ 64)) as W. iaA_feed W.
        specialize (W (I0 + ir_next r)). iaA_feed W.
        destruct W as (R2 & MS2 & R2_21 & R2_27 & FR2).
        exists R2, M. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
        destruct KP as (K1 & K2 & K3 & K4 & K5 & K6).
        unfold leave_postA, loop_postA. split; [| rewrite <- K1; exact MF].
        split; [exact (LMEMANS_of v _ M (ex_intro _ n0 HM))|]. split; [exact HX|]. split; [exact K6|].
        cbv beta iota zeta delta [LREGA_leave LFIXLA LVARSA].
        split; [iaA_keepr; repeat split; assumption|].
        split; [split; [exact R2_21|]; split; [iaA_keepr; exact G24|]; split; [iaA_keepr; exact G26|];
                split; [iaA_keepr; exact G19 | iaA_keepr; exact G30]|].
        rewrite R2_27. apply zw_neg_mod.
      +  
        destruct (RGA_pull1 v C (mkW s c r) RG ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia))
          as (RG1 & Ehold & Ebits & Ehave & Enext & Hbyte).
        set (r1 := w_r (pull1 (mkW s c r))).
        assert (Ep : pull1 (mkW s c r) = mkW s c r1) by reflexivity.
        assert (HN : NEEDBITS 3 (mkW s c r) = ARun tt (mkW s c r1)).
        { rewrite <- Ep. apply (nb_pull 7 3 (mkW s c r));
            [cbn [w_r]; lia | cbn [w_r]; exact H0 | rewrite Ebits; cbn [w_r]; lia]. }
         
        assert (Cb : cell s6a_segs M (I0 + ir_next r) 1 (arr_get (ic_input c) (ir_next r))).
        { pose proof (la_in _ _ _ HM (ir_next r) ltac:(cbn [w_c w_r] in Hbyte; lia)) as Cb0. cbn [w_c] in Cb0.
          replace (I0 + ir_next r) with (I0 + 1 * ir_next r) by lia. exact Cb0. }
        pose proof (la_sh _ _ _ HM) as (_ & _ & Zi & _). specialize (Zi ltac:(lia)). assert (AmI4 : LayoutA.amem_rng (I0+4) (NI-4)) by (unfold LayoutA.amem_rng in *; lia).
        pose proof (ia_fpI4 v RNG FP C ltac:(lia)) as FpI4. pose proof (ia_fpIs4 v RNG FP C ltac:(lia)) as FpIs4.
        pose proof Hbyte as Hbyte'. cbn [w_c w_r] in Hbyte'.
        pose proof (ill_byte M R FA (I0 + ir_next r) (ir_hold r) (ir_bits r) (ir_have r)
                      (arr_get (ic_input c) (ir_next r)) (I0+4) (NI-4)) as W. iaA_feed W.
        destruct W as (R1 & MS1 & R1_26 & R1_19 & R1_24 & R1_nx & FR1).
        assert (Enx : I0 + ir_next r + 1 = I0 + ir_next r1) by (unfold r1; rewrite Enext; cbn [w_r]; lia).
        rewrite Enx in R1_nx.
         
        assert (HM1' : llmem v w0 (mkW s c r1) M).
        { unfold llmem, LMEMAN. exists n0. cbn [w_s w_c w_r wset_r].
          apply (lmemA_rset v (mkW s c (irset_next r n0)) (irset_next r1 n0));
            [exact HM | reflexivity | reflexivity | reflexivity | reflexivity]. }
        assert (KP1 : clkeep w0 (mkW s c r1))
          by (exact (clkeep_rset w0 (mkW s c r) r1 KP eq_refl eq_refl eq_refl eq_refl)).
        apply (AFTER r1 R1 M HN ltac:(unfold r1; rewrite Ebits; cbn [w_r]; lia)); [| exact MS1].
        unfold llr0. cbv zeta. cbn [w_s w_c w_r].
        split; [exact HM1'|]. split; [exact MF|].
        split; [exact (LXA_rset v (mkW s c r) r1 HX eq_refl eq_refl eq_refl eq_refl)|]. split; [exact RG1|].
        split; [exact KP1|]. split; [unfold LFIXAL; iaA_keepr; repeat split; assumption|].
        split; [rewrite R1_26; unfold r1; rewrite Ehold; reflexivity|].
        split; [rewrite R1_19; unfold r1; rewrite Ebits; reflexivity|].
        split; [rewrite R1_24; unfold r1; rewrite Ehave; reflexivity|].
        split; [iaA_keepr; exact G30|]. split; [exact R1_nx|].
        split; [iaA_keepr; exact G16|]. split; [iaA_keepr; exact G14|].
        split; [iaA_keepr; exact G11|]. split; [iaA_keepr; exact G15|]. split; [iaA_keepr; exact G13|].
        split; [iaA_keepr; exact G6|]. split; [iaA_keepr; exact G21|].
        split; [wo|]. split; [exact Hm | exact Hlt].
    -  
      assert (HN : NEEDBITS 3 (mkW s c r) = ARun tt (mkW s c r)) by (exact (needbits_k_done 8 3 (mkW s c r) Hb)).
      destruct (ill_skip RNG M R (ir_bits r) G19 ltac:(lia)) as (R1 & MS1 & FR1).
      apply (AFTER r R1 M HN Hb); [| exact MS1].
      unfold llr0. cbv zeta. cbn [w_s w_c w_r].
      split; [exists n0; exact HM|]. split; [exact MF|]. split; [exact HX|]. split; [exact RG|]. split; [exact KP|].
      split; [unfold LFIXAL; iaA_keepr; repeat split; assumption|].
      split; [iaA_keepr; exact G26|]. split; [iaA_keepr; exact G19|]. split; [iaA_keepr; exact G24|].
      split; [iaA_keepr; exact G30|]. split; [iaA_keepr; exact G21n|].
      split; [iaA_keepr; exact G16|]. split; [iaA_keepr; exact G14|].
      split; [iaA_keepr; exact G11|]. split; [iaA_keepr; exact G15|]. split; [iaA_keepr; exact G13|].
      split; [iaA_keepr; exact G6|]. split; [iaA_keepr; exact G21|].
      split; [exact C504|]. split; [exact Hm | exact Hlt].
  Qed.

   
  Lemma ll_go : forall (s : inflate_state) (c : icall) (r : iregs) (R : bvmap 5 word) (M : word -> option byte),
    LMEMAn v (mkW s c r) M -> LXA v (mkW s c r) -> LFIXA v R -> LVARSA v (mkW s c r) R ->
    pinvc NI NO WN TOT0 (mkW s c r) -> is_mode s = LENLENS ->
    4 <= ir_next r ->    
    exists R' M',
      (is_have s < is_ncode s
       /\ mstepsF s6a_segs RNG (mkst R (zw (pca_arm LENLENS)) M s6a_rom) (mkst R' (zw ill_H) M' s6a_rom)
       /\ llr v (mkW s c r) M (mkW s c r) R' M')
      \/ (is_ncode s <= is_have s
          /\ mstepsF s6a_segs RNG (mkst R (zw (pca_arm LENLENS)) M s6a_rom) (mkst R' (zw ill_Z) M' s6a_rom)
          /\ llz v (mkW s c r) M (mkW s c r) R' M').
  Proof using C FP.
    intros s c r R M HMn HX HF HV PI Hm N4.
    pose proof (RGA_of_pinvc v _ PI N4) as RG.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (llA_of_pinv _ _ _ _ _ PI Hm) as (QC & QH & _). cbn [w_s] in QC, QH.
    destruct (lmemAn_open v _ M HMn) as (r0 & HM0 & _).
    pose proof (lmemAn_504 v _ _ HMn) as C504.
     
    pose proof (lmemAn_N v _ _ HMn) as HM1.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                & HI0 & I47 & HNI & AmI).
    pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (la_sh _ _ _ HM0) as (Zs & _).
    pose proof (ia_fs v _ _ 128 _ HM0 ltac:(unfold ia_fslots; ia_inl)) as C104.
    pose proof (ia_fs v _ _ 208 _ HM0 ltac:(unfold ia_fslots; ia_inl)) as C216.
    assert (Cnc : cell s6a_segs M (S + 144) 4 (is_ncode s))
      by exact (isl_ncode s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM0)).
    assert (Chv : cell s6a_segs M (S + 156) 4 (is_have s))
      by exact (isl_have s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM0)).
    pose proof (ia_fs v _ _ 400 _ HM0 ltac:(unfold ia_fslots; ia_inl)) as C400.
    pose proof HF as (F2 & F8 & F9 & F18 & F25 & F23 & F20 & F7 & F22 & F28 & F29 & F31 & F3 & F4 & F10).
    pose proof HV as (V21 & V24 & V26 & V19 & V30). cbn [w_r] in V21, V24, V26, V19, V30.
    set (M1 := M).
    assert (MF1 : MFRAMEA0 v (ir_put r) (ir_put r) M M1) by (unfold M1; apply mfa0_refl).
    assert (C504' : cell s6a_segs M1 (FA + 488) 8 (Z.shiftr (S + 108) 3)) by (unfold M1; exact C504).
    assert (KP : clkeep (mkW s c r) (mkW s c r)) by (unfold clkeep; repeat split; reflexivity).
    destruct (Z_lt_le_dec (is_have s) (is_ncode s)) as [Hlt|Hge].
    - pose proof (ill_go_loop M R FA S (I0 + ir_next r) (is_have s) (is_ncode s)) as W. iaA_feed W.
      destruct W as (R1 & MS1 & R1_16 & R1_14 & R1_11 & R1_15 & R1_13 & R1_6 & R1_21 & R1_7 & FR1).
      exists R1, M1. left. split; [exact Hlt|]. split; [rewrite <- ill_A_eq; exact MS1|].
      split; [| exact PI].
      unfold llr0. cbv zeta. cbn [w_s w_c w_r].
      split; [exact HM1|]. split; [exact MF1|]. split; [exact HX|]. split; [exact RG|]. split; [exact KP|].
      split; [unfold LFIXAL; iaA_keepr; repeat split; assumption|].
      split; [iaA_keepr; exact V26|]. split; [iaA_keepr; exact V19|]. split; [iaA_keepr; exact V24|].
      split; [iaA_keepr; exact V30|]. split; [iaA_keepr; exact V21|].
      split; [exact R1_16|]. split; [exact R1_14|]. split; [exact R1_11|].
      split; [exact R1_15|]. split; [exact R1_13|]. split; [exact R1_6|]. split; [exact R1_21|].
      split; [exact C504'|]. split; [exact Hm | exact Hlt].
    - pose proof (ill_go_exit M R FA S (I0 + ir_next r) (is_have s) (is_ncode s)) as W. iaA_feed W.
      destruct W as (R1 & MS1 & R1_16 & R1_13 & R1_6 & R1_21 & R1_7 & FR1).
      exists R1, M1. right. split; [exact Hge|]. split; [rewrite <- ill_A_eq; exact MS1|].
      unfold llz. cbv zeta. cbn [w_s w_c w_r].
      split; [exact HM1|]. split; [exact MF1|]. split; [exact HX|]. split; [exact RG|]. split; [exact KP|].
      split; [unfold LFIXAL; iaA_keepr; repeat split; assumption|].
      split; [iaA_keepr; exact V26|]. split; [iaA_keepr; exact V19|]. split; [iaA_keepr; exact V24|].
      split; [iaA_keepr; exact V30|]. split; [iaA_keepr; exact V21|].
      split; [exact R1_16|]. split; [exact R1_6|]. split; [exact R1_21|].
      split; [exact C504'|]. split; [exact Hm|]. split; [exact Hge | exact PI].
  Qed.
End LL.
End FXG.
