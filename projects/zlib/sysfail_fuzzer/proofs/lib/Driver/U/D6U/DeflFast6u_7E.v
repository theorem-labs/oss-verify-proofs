(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: relocated for the zlib 1.4 build, ported to the model, comments removed. *)
(* Modified by Theorem Labs, 2026-11: relocate DeflFast6u_7E to the zlib scripted driver library from projects/zlib/example_flush_fuzzer/proofs/lib/example_flush_fuzzer_ubsan/D6U/DeflSlow6u_9.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
 
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free DeflSlow6_3_free DeflSlow6_4_free DeflSlow6_5_free DeflSlow6_5b_free DeflSlow6_6_free DeflSlow6_7_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import Segs6u DS6u Callee6u TreesRod6u TreesApi6u TrApi6u Lmatch6u_run FillWin6uA FillWin6uD DeflBlkApi6u DeflBlkApi6uE DeflKit6u DeflKit6uE FlushPend6u DeflCall6u DeflFast6u_M DeflFast6u_ME DeflFast6u_S DeflFast6u_1 DeflFast6u_1E DeflFast6u_4 DeflFast6u_4E DeflFast6u_5 DeflFast6u_5E DeflFast6u_6 DeflFast6u_6E.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require DeflSlow6_11p.    
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Import DeflFast6u_7.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp : Z).
Local Abbreviation W := (p_window p).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation lbs := (ds_lit_bufsize ds).
Local Abbreviation SP := (sp - 112).
Hypothesis HH : DKHE ROM mem S p zp ds flush ra sp DFAST_FRAME6u DFAST_FR6u.
Hypothesis MEMCPY : memcpy_run6u.
Hypothesis MEMSET : memset_run6u.
Hypothesis ADLER : adler32_run6u ROM.
Hypothesis TFBITS : tr_flush_bits_run6u.
Variable FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop.
Hypothesis TFB : tr_flush_block_run6u FBSAFE.
Local Abbreviation DIE := (DeflKit6uE.DIE ROM mem S p zp ds sp DFAST_FRAME6u DFAST_FR6u).

Let HL : ZRH6uE DFAST_FRAME6u mem S sp p zp ds := dsh_LE _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wfE _ _ _ _ _ _ _ _ _ _ _ HH.
Local Abbreviation HREGSE := (DeflFast6u_1E.HREGSE S flush sp).
Local Abbreviation KEEPE := DeflFast6u_6E.KEEPE.
Local Abbreviation KEEP_viaE := DeflFast6u_6E.KEEP_viaE.
Local Abbreviation EXITSE := (DeflFast6u_6E.EXITSE S flush sp).
Local Abbreviation tripE := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflFast6u_6E.tripE ROM mem S p zp ds flush ra sp HH MEMCPY MEMSET TFBITS FBSAFE TFB).
Local Abbreviation from_fbtE := (DeflFast6u_6E.from_fbtE ROM mem S p zp ds flush ra sp HH MEMCPY MEMSET TFBITS FBSAFE TFB).
Local Abbreviation from_finE := (DeflFast6u_6E.from_finE ROM mem S p zp ds flush ra sp HH MEMCPY MEMSET TFBITS FBSAFE TFB).
Local Abbreviation brk_blkE := (DeflFast6u_5E.brk_blkE ROM mem S p zp ds flush ra sp HH).
Local Abbreviation ret1_blkE := (DeflFast6u_4E.ret1_blkE ROM mem S p zp ds flush ra sp HH).
Local Abbreviation FRME := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflFast6u_5E.FRME sp).
Local Abbreviation FRM_keepE := (DeflFast6u_5E.FRM_keepE ROM mem S p zp ds flush ra sp HH).
Local Abbreviation pro_blkE := (DeflFast6u_5E.pro_blkE ROM mem S p zp ds flush ra sp HH).
Local Abbreviation epi_blkE := (DeflFast6u_5E.epi_blkE ROM mem S p zp ds flush ra sp HH).

Local Ltac keep_via HK Hfr := apply (KEEP_viaE _ _ _ _ HK Hfr); reflexivity.

 
 
 

Definition LEXITE (regs : bvmap 5 word) (pc : word) (m : word -> option byte)
           (R : bvmap 5 word) (M : word -> option byte) (r : deflate_state * option block_state) : Prop :=
  match snd r with
  | None => HREGSE R /\ 0 <= ds_wrap (fst r) < 2 ^ 31
            /\ msteps s6u_segs (mkst regs pc m s6u_rom) (mkst R ((waddr! (AddrUS.f_deflate_fast + 0x5f8)) : word) M s6u_rom)
  | Some bs => getr R 10 = zw (bs_code bs) /\ getr R 2 = zw SP
               /\ msteps s6u_segs (mkst regs pc m s6u_rom) (mkst R ((waddr! (AddrUS.f_deflate_fast + 0x74c)) : word) M s6u_rom)
  end.

Lemma loop_runE : forall n regs0 regs m1 m X,
  DIE m1 m X -> HREGSE regs -> KEEPE regs0 regs -> floop_ok FBSAFE ws hs n X flush ->
  exists R M, DIE m1 M (fst (deflate_fast_loop n X flush)) /\ KEEPE regs0 R
    /\ LEXITE regs ((waddr! (AddrUS.f_deflate_fast + 0x80)) : word) m R M (deflate_fast_loop n X flush).
Proof.
  induction n as [|n IH]; intros regs0 regs m1 m X HDI HRG HK HLO; [destruct HLO|].
  rewrite floop_ok_S in HLO. destruct HLO as [HTO HLO]. rewrite floop_step.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U.DeflFast6u_7E.FXG.Walk.tripE regs0 regs m1 m X HDI HRG HK HTO) as (R1 & M1 & HDI1 & HK1 & HX1).
   
  pose proof (fbrk_wrap _ _ _ _ _ HTO) as Hbw.
  unfold DeflFast6u_6E.EXITSE in HX1. revert HLO HDI1 HX1 Hbw. generalize (fst (f_body X flush)). intros X' HLO HDI1 HX1 Hbw.
  destruct (snd (f_body X flush)) as [| |bs].
  - destruct HX1 as (HRG1 & Hms1).
    destruct (IH regs0 R1 m1 M1 X' HDI1 HRG1 HK1 HLO) as (R & M & HDI' & HK' & HX').
    exists R, M. split; [exact HDI'|]. split; [exact HK'|].
    unfold LEXITE in *. destruct (snd (deflate_fast_loop n X' flush)) as [bs|].
    + destruct HX' as (A & B & C). split; [exact A|]. split; [exact B|]. eapply msteps_trans; [exact Hms1 | exact C].
    + destruct HX' as (A & W & C). split; [exact A|]. split; [exact W|]. eapply msteps_trans; [exact Hms1 | exact C].
  - exists R1, M1. split; [exact HDI1|]. split; [exact HK1|]. unfold LEXITE. cbn [fst snd].
    destruct HX1 as (A & C). split; [exact A|]. split; [exact (Hbw eq_refl) | exact C].
  - exists R1, M1. split; [exact HDI1|]. split; [exact HK1|]. exact HX1.
Qed.

 
 
 

Lemma tail_runE : forall regs0 regs m1 m X,
  DIE m1 m X -> HREGSE regs -> KEEPE regs0 regs -> 0 <= ds_wrap X < 2 ^ 31 -> ftail_ok FBSAFE X flush ->
  exists R M, DIE m1 M (fst (deflate_tail (tail_st X) flush)) /\ KEEPE regs0 R
    /\ msteps s6u_segs (mkst regs ((waddr! (AddrUS.f_deflate_fast + 0x5f8)) : word) m s6u_rom) (mkst R ((waddr! (AddrUS.f_deflate_fast + 0x74c)) : word) M s6u_rom)
    /\ getr R 10 = zw (bs_code (snd (deflate_tail (tail_st X) flush))) /\ getr R 2 = zw SP.
Proof.
  intros regs0 regs m1 m X HDI HRG HK HWX (Hstr & Hbs & Hsn & HFIN & HFBT).
  destruct (brk_blkE regs m1 m X HDI HRG Hstr Hbs Hsn) as (R1 & M1 & Hms1 & HDI1 & HRG1 & Hfin & Hnf & A2 & Hfr1).
  assert (HK1 : KEEPE regs0 R1) by (keep_via HK Hfr1).
  unfold DeflFast6u_5E.brk_pcE in Hms1.
  revert Hms1. destruct (Z.eqb_spec flush 4) as [F4|F4]; intros Hms1.
  - rewrite (ftl_fin (tail_st X) flush F4).
    destruct (Hfin F4) as (A10 & A11 & A12 & A13 & A1).
    destruct (from_fbtE regs0 R1 m1 M1 (tail_st X) HDI1 HRG1 HK1 A10 A11 A12 A13 A1 HWX (HFIN F4))
      as (R & M & HDI' & HK' & Hms' & B10 & B2).
    revert HDI' B10. generalize (flush_block (tail_st X) 1). intros [X9 o] HDI' B10. cbn [fst snd] in HDI', B10 |- *.
    exists R, M. split; [exact HDI'|]. split; [exact HK'|]. split; [eapply msteps_trans; [exact Hms1 | exact Hms']|].
    split; [| exact B2].
    destruct o as [bs|]; [revert B10; destruct (negb _ || negb _); intros B10|]; exact B10.
  - revert Hms1. destruct (Z.eqb_spec (ds_sym_next X) 0) as [N0|N0]; intros Hms1.
    + rewrite (ftl_none (tail_st X) flush F4 N0). cbn [fst snd bs_code].
      destruct (ret1_blkE R1 M1 HRG1) as (R4 & Hms4 & HRG4 & Z1 & Hfr4).
      exists R4, M1. split; [exact HDI1|]. split; [keep_via HK1 Hfr4|].
      split; [eapply msteps_trans; [exact Hms1 | exact Hms4]|].
      split; [exact Z1 | destruct HRG4 as (_ & W2 & _); exact W2].
    + rewrite (ftl_fbt (tail_st X) flush F4 N0).
      destruct (Hnf F4 N0) as (A10 & A11 & A12 & A13 & A1).
      destruct (from_finE regs0 R1 m1 M1 (tail_st X) HDI1 HRG1 HK1 A10 A11 A12 A13 A1 (HFBT F4 N0))
        as (R & M & HDI' & HK' & Hms' & B10 & B2).
      revert HDI' B10. generalize (flush_block (tail_st X) 0). intros [X9 o] HDI' B10. cbn [fst snd] in HDI', B10 |- *.
      exists R, M. split; [exact HDI'|]. split; [exact HK'|].
      split; [eapply msteps_trans; [exact Hms1 | exact Hms']|].
      split; [exact (fcode_blk _ _ B10) | exact B2].
Qed.

 
 
 

Lemma DI_finE : forall m1 m X, DIE m1 m X -> agree_out [(sp - 112, 112)] mem m1 ->
  ZR6u m S p zp X /\ agree_out (ZRFo DFAST_FRAME6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m /\ rod6u m /\ ROM m
  /\ (forall x, mem x <> None -> m x <> None)
  /\ lzk ds X.
Proof.
  intros m1 m X (HB & HR & HS3) Hag1.
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & Hlens & Hpend & HagF & MS & MP & HGR0).
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  assert (HagO : agree_out (ZRFo DFAST_FRAME6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m).
  { eapply agree_out_trans.
    - eapply agree_out_weaken; [exact Hag1|]. unfold ZRFo, DFAST_FRAME6u. cbn [in_franges]. intros x Hx. lia.
    - eapply agree_out_weaken; [exact HAG|]. unfold DeflKit6uE.GDoE, ZRFo, DFAST_FRAME6u, DFAST_FR6u, ds6_SIZE, zsl_SIZE. cbn [in_franges]. intros x Hx. lia. }
  split; [| split; [exact HagO | split; [exact HRC | split; [exact HRD | split; [exact HGR0|]]]]].
  - unfold ZR6u, ds6u_windowA, ds6u_prevA, ds6u_headA, ds6u_arrays. repeat (split; [assumption|]). exact Zo.
  - destruct HS3 as (E1 & E2 & E3). destruct HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
    pose proof HB as (_ & _ & _ & _ & Epbl & _). unfold lzk.
    repeat (split; [first [assumption | lia]|]). exact Hol.
Qed.

Lemma bvneq'E : forall (r k : reg) (z : Z), (bv_unsigned r =? bv_unsigned k) = false -> bv_unsigned k = z -> bv_unsigned r <> z.
Proof. intros r k z H <-. apply Z.eqb_neq. exact H. Qed.

Local Ltac bvlits :=
  repeat match goal with H : (_ || _)%bool = false |- _ => apply Bool.orb_false_elim in H; destruct H end;
  repeat match goal with H : (bv_unsigned ?r =? bv_unsigned ?k) = false |- _ =>
    let z := eval vm_compute in (bv_unsigned k) in pose proof (bvneq'E r k z H eq_refl); clear H end.

Lemma reg_frame_finE : forall (R4 R3 regs : bvmap 5 word),
  getr R4 2 = getr regs 2 ->
  (forall r : reg, reg_in r [1; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = true -> getr R4 r = getr regs r) ->
  (forall r : reg, reg_in r [1; 2; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false -> getr R4 r = getr R3 r) ->
  KEEPE regs R3 ->
  forall r : reg, reg_in r LZ_CLOB = false -> getr R4 r = getr regs r.
Proof.
  intros R4 R3 regs H2 Hrest Hfr [K3 K4] r Hr.
  pose proof (u5_range r) as Ur.
  destruct (reg_in r [1; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv) eqn:E1; [exact (Hrest r E1)|].
  destruct (bv_eqb r 2) eqn:E2.
  { assert (Er : r = 2%bv) by (apply bv_eq; unfold bv_eqb in E2; apply Z.eqb_eq in E2; exact E2). subst r. exact H2. }
  assert (E3 : reg_in r [1; 2; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false).
  { cbn [reg_in] in E1 |- *. rewrite E2. rewrite Bool.orb_false_l. exact E1. }
  rewrite (Hfr r E3).
  destruct (bv_eqb r 0) eqn:E0.
  { assert (Er : r = 0%bv) by (apply bv_eq; unfold bv_eqb in E0; apply Z.eqb_eq in E0; exact E0). subst r. reflexivity. }
  destruct (bv_eqb r 3) eqn:E3'.
  { assert (Er : r = 3%bv) by (apply bv_eq; unfold bv_eqb in E3'; apply Z.eqb_eq in E3'; exact E3'). subst r. exact K3. }
  destruct (bv_eqb r 4) eqn:E4'.
  { assert (Er : r = 4%bv) by (apply bv_eq; unfold bv_eqb in E4'; apply Z.eqb_eq in E4'; exact E4'). subst r. exact K4. }
  exfalso. unfold LZ_CLOB in Hr. cbn [reg_in] in Hr, E1, E3. unfold bv_eqb in *.
  bvlits. lia.
Qed.

Theorem deflate_fast_runE : forall regs,
  fast_safe6u FBSAFE ds flush ->
  getr regs 10 = zw S -> getr regs 11 = zw flush -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrUS.f_deflate_fast) : word) mem s6u_rom) (mkst R ra m' s6u_rom)
    /\ ZR6u m' S p zp (fst (deflate_fast ds flush))
    /\ getr R 10 = zw (bs_code (snd (deflate_fast ds flush)))
    /\ getr R 2 = zw sp
    /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R r = getr regs r)
    /\ agree_out (ZRFo DFAST_FRAME6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_fast ds flush))))))) mem m'
    /\ rod6u m'
    /\ ROM m'
    /\ (forall x, mem x <> None -> m' x <> None)
    /\ lzk ds (fst (deflate_fast ds flush)).
Proof.
  intros regs (HLO & HTL) P10 P11 P2 P1.
  rewrite deflate_fast_eq.
  revert HLO HTL. generalize (lz_fuel ds). intros n HLO HTL.
  destruct (pro_blkE regs P10 P11 P2 P1) as (R0 & M0 & Hms0 & HDI0 & HFRM & HRG0 & Hfr0 & Hag0).
  assert (HK0 : KEEPE regs R0) by (apply (KEEP_viaE regs regs R0 _ (DeflFast6u_6E.KEEP_reflE regs) Hfr0); reflexivity).
  destruct (loop_runE n regs R0 M0 M0 ds HDI0 HRG0 HK0 HLO) as (R3 & M3 & HDI3 & HK3 & HX3).
  unfold LEXITE in HX3.
  revert HTL HDI3 HX3. generalize (fst (deflate_fast_loop n ds flush)). intros XL HTL HDI3 HX3.
  assert (FIN : forall R M X (code : Z),
            DIE M0 M X -> KEEPE regs R -> getr R 10 = zw code -> getr R 2 = zw SP ->
            msteps s6u_segs (mkst regs ((waddr! AddrUS.f_deflate_fast) : word) mem s6u_rom) (mkst R ((waddr! (AddrUS.f_deflate_fast + 0x74c)) : word) M s6u_rom) ->
            exists R' m',
              msteps s6u_segs (mkst regs ((waddr! AddrUS.f_deflate_fast) : word) mem s6u_rom) (mkst R' ra m' s6u_rom)
              /\ ZR6u m' S p zp X /\ getr R' 10 = zw code /\ getr R' 2 = zw sp
              /\ (forall r : reg, reg_in r LZ_CLOB = false -> getr R' r = getr regs r)
              /\ agree_out (ZRFo DFAST_FRAME6u S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m' /\ rod6u m' /\ ROM m'
              /\ (forall x, mem x <> None -> m' x <> None)
              /\ lzk ds X).
  { intros R M X code HDI HK A10 A2 Hms.
    destruct (epi_blkE R regs M0 M X HDI (FRM_keepE M0 M X regs HDI HFRM) P1 A2)
      as (R9 & Hms9 & B2 & B10 & Hrest & Hfr9).
    destruct (DI_finE M0 M X HDI Hag0) as (HZ & Hag & Hrc & Hrd & Hgr & Hk).
    exists R9, M. split; [eapply msteps_trans; [exact Hms | exact Hms9]|].
    split; [exact HZ|]. split; [rewrite B10; exact A10|]. split; [exact B2|].
    split; [apply (reg_frame_finE R9 R regs); [rewrite B2, P2; reflexivity | exact Hrest | exact Hfr9 | exact HK]|].
    split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr | exact Hk]. }
  destruct (snd (deflate_fast_loop n ds flush)) as [bs|].
  - destruct HX3 as (A10 & A2 & Hms3). cbn [fst snd].
    exact (FIN R3 M3 XL (bs_code bs) HDI3 HK3 A10 A2 ltac:(eapply msteps_trans; [exact Hms0 | exact Hms3])).
  - destruct HX3 as (HRG3 & HW3 & Hms3).
    destruct (tail_runE regs R3 M0 M3 XL HDI3 HRG3 HK3 HW3 HTL) as (R4 & M4 & HDI4 & HK4 & Hms4 & A10 & A2).
    exact (FIN R4 M4 _ _ HDI4 HK4 A10 A2 ltac:(eapply msteps_trans; [exact Hms0|]; eapply msteps_trans; [exact Hms3 | exact Hms4])).
Qed.

End Walk.

 
 
 

Theorem deflate_fast_run6u_okE :
  forall (ROM : (word -> option byte) -> Prop) (FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop),
    memcpy_run6u -> memset_run6u -> adler32_run6u ROM -> tr_flush_bits_run6u -> tr_flush_block_run6u FBSAFE ->
    rom_local6u ROM ->
    deflate_fast_run6uE ROM (fun ds flush => DWF ds /\ fast_safe6u FBSAFE ds flush).
Proof.
  intros ROM FBSAFE MEMCPY MEMSET ADLER TFBITS TFB HRL.
  unfold deflate_fast_run6uE, lz_contract6uE.
  intros mem S p zp ds flush ra sp regs HL Hret HZR HROM [HWF HSAFE] Hfl P10 P11 P2 P1.
  assert (HKK : 0 <= DFAST_FR6u <= DFAST_FRAME6u) by (unfold DFAST_FRAME6u, DFAST_FR6u; lia).
  destruct (deflate_fast_runE ROM mem S p zp ds flush ra sp
              {| dsh_LE := HL; dsh_retE := Hret; dsh_zrE := HZR; dsh_flushE := Hfl; dsh_wfE := HWF; dsh_romE := HROM; dsh_romlE := HRL;
                 dsh_KE := HKK |}
              MEMCPY MEMSET TFBITS FBSAFE TFB
              regs HSAFE P10 P11 P2 P1)
    as (R & m' & Hms & HZ & A10 & A2 & Hfr & Hag & Hrc & Hrd & Hgr & Hk).
  exists R, m'. unfold A6U_DEFLATE_FAST. replace (zw AddrUS.f_deflate_fast) with ((waddr! AddrUS.f_deflate_fast) : word) by (apply bv_eq; reflexivity).
  split; [exact Hms|]. split; [exact HZ|]. split; [exact A10|]. split; [exact A2|]. split; [exact Hfr|].
  split; [exact Hag|]. split; [exact Hrc|]. split; [exact Hrd|]. split; [exact Hgr | exact Hk].
Qed.
End FXG.
