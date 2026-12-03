                                                                                                                   
                                                                                                                                                                                                                 
                                                                                                                   
                        
                                                                                                                                                                                                                
                                                                                                            
                                                                                                                               
                                                                                
                                                                                                                   
                                                                                                                     
                                                                                                     
                                                                                                                 
                                                                                                                     
                                                                                                               
                                                                                                              
                                                           
                                                                                                          
                                                                                                                 
                                                                   
                                                                                                                                                                                                    
                                                                                                                    
                                                                                                                    
                                                                                                                     
                                                                    
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InftreesCoverage InflateFast InflateArms Inflate InflateGarbBase InflateInv InflateInvTab InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Callee6i. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InfcLlU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import InflA_ClS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Tab2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Ll1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Ll2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Ll3a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Ll5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LlR1a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Lemma ill_A_eq : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Ll1a.ill_A = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LENLENS.
Proof. vm_compute. reflexivity. Qed.

Section LL.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v). Local Abbreviation R0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_R0 v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v). Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v).
  Local Abbreviation TOT0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_TOT0 v). Local Abbreviation WB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WB v).
  Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).

  Local Ltac zg := cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
  Local Ltac wo :=
    repeat (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_other; [| lia | zg | lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.length_Z_to_le_bytes'; zg
                                    | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.length_Z_to_le_bytes'; zg]);
    first [assumption | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_same; [lia | zg]].

                                                  
  Lemma ll_loop : forall (k : nat) (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M0 : word -> option byte) (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (R : bvmap 5 word)
                         (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LlR1a.llr v w0 M0 w R M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_ncode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) <= Z.of_nat k ->
    match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.lenlens_while1 k w with
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun _ w1 => exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Ll1a.ill_H) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Ll1a.ill_Z) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                                 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LlR1a.llz v w0 M0 w1 R' M'
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ALeave wl => exists R' M', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Ll1a.ill_H) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_leave) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                                 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_ClR1a.leave_postA v w0 M0 wl R' M'
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARet _ _ => False
    end.
  Proof using C FP.
    induction k as [|k IH]; intros w0 M0 [s c r] R M HL Hk.
    { destruct HL as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hlt) & _).
      cbn [w_s] in Hlt, Hk. lia. }
    destruct HL as (HL0 & PI). pose proof HL0 as HL0'.
    destruct HL0 as (HM & MF & HX & RG & KP & HF & G23 & G5 & G20 & G26 & G10 & G12 & G13 & G14 & G15 & G16 & C512
                     & Hm & Hlt).
                                                                                    
    unfold llmem, LMEMAN in HM. destruct HM as (n0 & HM).
    cbn [w_s w_r w_c wset_r] in *.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS6 & AmF6 & AmS & HZ & HZa & Z47 & DZS & DZF6
                                & AmZ & HI0 & I47 & HNI & AmI).
    assert (DS : S + 7176 <= FA \/ FA + 544 <= S) by lia.
    assert (DZF : ZP + 112 <= FA \/ FA + 544 <= ZP) by lia.
    assert (AmF : LayoutA.amem_rng FA 544) by (unfold LayoutA.amem_rng, SHB in *; lia).
    assert (FpF : rng RNG FA 544) by (apply (rng_sub RNG FA 672); [exact (ia_fpF v RNG FP C) | lia | lia]).
    pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_fpZ v RNG FP) as FpZ. pose proof (ia_fpZs v RNG FP C) as FpZs.
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F3 & F4 & F1).
                                                                                 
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
        assert (G20' : getr R 20 = zw 0) by (rewrite G20, H0; reflexivity).
        destruct (ill_dry RNG M R (ir_bits r) G5 G20' ltac:(lia)) as (R1 & MS1 & FR1).
        pose proof (la_retc _ _ _ HM) as C264. cbn [w_r ir_ret irset_next] in C264.
        pose proof (cell_mod s6a_segs M (FA + 264) 8 _ (ir_ret r mod 2 ^ 64) C264
                      ltac:(change (8 * Z.of_nat 8) with 64; apply Z.mod_mod; lia)) as C264'.
        assert (Hrt : 0 <= ir_ret r mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
        pose proof (ia_fs v _ _ 416 _ HM ltac:(unfold ia_fslots; ia_inl)) as C416.
        pose proof (la_sh _ _ _ HM) as (_ & Zz & _).
        assert (W536 : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> M y <> None)
          by (intros y Hy; apply (la_map_f _ _ _ HM); lia).
        assert (Hx64 : 0 <= I0 + ir_next r < 2 ^ 64) by lia.
                                                                                                        
        pose proof (ia_leave_ll M R1 FA ZP (ir_ret r mod 2 ^ 64)) as W. iaA_feedq W.
        specialize (W (I0 + ir_next r)). iaA_feedq W.
        destruct W as (R2 & MS2 & R2_17 & R2_26 & FR2).
        exists R2, (wbytes M (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r))).
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
        pose proof (lmemA_next v (mkW s c (irset_next r n0)) r M C HM eq_refl eq_refl eq_refl eq_refl Rput) as HM'.
        cbn [wset_r] in HM'.
        assert (MF' : MFRAMEA0 v (ir_put r) (ir_put r) M0
                        (wbytes M (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r))))
          by (apply (mfa0_F v C); [exact MF | lia | rewrite length_Z_to_le_bytes'; cbn; lia]).
        destruct KP as (K1 & K2 & K3 & K4 & K5 & K6).
        unfold leave_postA, loop_postA. split; [| rewrite <- K1; exact MF'].
        split; [exists (ir_ret r); destruct r; exact HM'|]. split; [exact HX|]. split; [exact K6|].
        cbv beta iota zeta delta [LREGA_leave LFIXLA LVARSA].
        split; [iaA_keepr; repeat split; assumption|].
        split; [split; [rewrite R2_17; cbn [w_r w_s w_c]; rewrite H0; reflexivity|];
                split; [iaA_keepr; exact G23 | iaA_keepr; exact G5]|].
        rewrite R2_26. apply zw_mod.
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
        pose proof (la_sh _ _ _ HM) as (_ & _ & Zi & _). specialize (Zi ltac:(lia)).
        assert (AmI4 : LayoutA.amem_rng I0 NI) by (unfold LayoutA.amem_rng in *; lia).
        pose proof (ia_fpI4 v RNG FP C ltac:(lia)) as FpI4. pose proof (ia_fpIs4 v RNG FP C ltac:(lia)) as FpIs4.
        pose proof Hbyte as Hbyte'. cbn [w_c w_r] in Hbyte'.
        pose proof (ia_fs v _ _ 432 _ HM ltac:(unfold ia_fslots; ia_inl)) as C432.
        assert (Hhv1 : 0 < ir_have r < 2 ^ 31) by lia.
                                                                          
        pose proof (ill_byte M R FA S (I0 + ir_next r) (ir_hold r) (ir_bits r) (ir_have r)
                      (arr_get (ic_input c) (ir_next r)) I0 NI) as W. iaA_feedq W.
        destruct W as (R1 & MS1 & R1_23 & R1_5 & R1_20 & R1_26 & R1_10 & FR1).
        assert (Enx : I0 + ir_next r + 1 = I0 + ir_next r1) by (unfold r1; rewrite Enext; cbn [w_r]; lia).
        rewrite Enx in R1_26.
                                                               
        assert (HM1' : llmem v w0 (mkW s c r1) M).
        { unfold llmem, LMEMAN. exists n0. cbn [w_s w_c w_r wset_r].
          apply (lmemA_rset v (mkW s c (irset_next r n0)) (irset_next r1 n0));
            [exact HM | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity]. }
        assert (KP1 : clkeep w0 (mkW s c r1))
          by (exact (clkeep_rset w0 (mkW s c r) r1 KP eq_refl eq_refl eq_refl eq_refl)).
        apply (AFTER r1 R1 M HN ltac:(unfold r1; rewrite Ebits; cbn [w_r]; lia)); [| exact MS1].
        unfold llr0. cbv zeta. cbn [w_s w_c w_r].
        split; [exact HM1'|]. split; [exact MF|].
        split; [exact (LXA_rset v (mkW s c r) r1 HX eq_refl eq_refl eq_refl eq_refl)|]. split; [exact RG1|].
        split; [exact KP1|]. split; [unfold LFIXAL; iaA_keepr; repeat split; assumption|].
        split; [rewrite R1_23; unfold r1; rewrite Ehold; reflexivity|].
        split; [rewrite R1_5; unfold r1; rewrite Ebits; reflexivity|].
        split; [rewrite R1_20; unfold r1; rewrite Ehave; reflexivity|].
        split; [exact R1_26|]. split; [exact R1_10|].
        split; [iaA_keepr; exact G12|]. split; [iaA_keepr; exact G13|]. split; [iaA_keepr; exact G14|].
        split; [iaA_keepr; exact G15|]. split; [iaA_keepr; exact G16|].
        split; [exact C512|]. split; [exact Hm | exact Hlt].
    -                  
      assert (HN : NEEDBITS 3 (mkW s c r) = ARun tt (mkW s c r)) by (exact (needbits_k_done 8 3 (mkW s c r) Hb)).
      destruct (ill_skip RNG M R (ir_bits r) G5 ltac:(lia)) as (R1 & MS1 & FR1).
      apply (AFTER r R1 M HN Hb); [| exact MS1].
      unfold llr0. cbv zeta. cbn [w_s w_c w_r].
      split; [exists n0; exact HM|]. split; [exact MF|]. split; [exact HX|]. split; [exact RG|]. split; [exact KP|].
      split; [unfold LFIXAL; iaA_keepr; repeat split; assumption|].
      split; [iaA_keepr; exact G23|]. split; [iaA_keepr; exact G5|]. split; [iaA_keepr; exact G20|].
      split; [iaA_keepr; exact G26|]. split; [iaA_keepr; exact G10|].
      split; [iaA_keepr; exact G12|]. split; [iaA_keepr; exact G13|]. split; [iaA_keepr; exact G14|].
      split; [iaA_keepr; exact G15|]. split; [iaA_keepr; exact G16|].
      split; [exact C512|]. split; [exact Hm | exact Hlt].
  Qed.

                                                                                                                   
                                                                                                               
  Lemma ll_go : forall (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (R : bvmap 5 word) (M : word -> option byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 512) 8 (Z.shiftr (S + 108) 3) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LVARSA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) R ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvC.pinvc NI NO WN TOT0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LENLENS ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r ->                                    
    exists R' M',
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have s < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_ncode s
       /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LENLENS)) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Ll1a.ill_H) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
       /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LlR1a.llr v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) R' M')
      \/ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_ncode s <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_have s
          /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LENLENS)) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Ll1a.ill_Z) M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
          /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LlR1a.llz v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) R' M').
  Proof using C FP.
    intros s c r R M HM C512 HX HF HV PI Hm N4.
    pose proof (RGA_of_pinvc v _ PI N4) as RG.
    pose proof RG as (Rn & Rh & Rnh & Rb & Rhold & Rlf & Rput & Rin).
    cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb, Rhold, Rlf, Rput, Rin.
    pose proof (llA_of_pinv _ _ _ _ _ PI Hm) as (QC & QH & _). cbn [w_s] in QC, QH.
    pose proof (LMEMAN_of v _ _ HM) as HM1.
    pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS6 & AmF6 & AmS & HZ & HZa & Z47 & DZS & DZF
                                & AmZ & HI0 & I47 & HNI & AmI).
    assert (DS : S + 7176 <= FA \/ FA + 544 <= S) by lia.
    assert (AmF : LayoutA.amem_rng FA 544) by (unfold LayoutA.amem_rng, SHB in *; lia).
    assert (FpF : rng RNG FA 544) by (apply (rng_sub RNG FA 672); [exact (ia_fpF v RNG FP C) | lia | lia]).
    pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (la_sh _ _ _ HM) as (Zs & _).
    pose proof (ia_fs v _ _ 120 _ HM ltac:(unfold ia_fslots; ia_inl)) as C120.
    pose proof (ia_fs v _ _ 432 _ HM ltac:(unfold ia_fslots; ia_inl)) as C432.
    pose proof (la_nextc _ _ _ HM) as C536. cbn [w_r] in C536.
    assert (Cnc : cell s6a_segs M (S + 144) 4 (is_ncode s))
      by exact (isl_ncode s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM)).
    assert (Chv : cell s6a_segs M (S + 156) 4 (is_have s))
      by exact (isl_have s6a_segs IA_LENFIX IA_DISTFIX M S _ _ (la_sc _ _ _ HM)).
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
    pose proof HV as (V17 & V23 & V5). cbn [w_r] in V17, V23, V5.
    assert (Hx64 : 0 <= I0 + ir_next r < 2 ^ 64) by lia.
    assert (Hhv : 0 <= is_have s < 2 ^ 31) by lia.
    assert (Hnc : 0 <= is_ncode s < 2 ^ 31) by lia.
    assert (Hhave : 0 <= ir_have r < 2 ^ 64) by lia.
                                                     
    pose proof (ill_arm M R FA S (I0 + ir_next r) (is_have s) (is_ncode s)) as W. iaA_feedq W.
    specialize (W (ir_have r)). iaA_feedq W.
    destruct W as (R1 & MS1 & R1_10 & R1_11 & R1_26 & R1_20 & R1_15 & FR1).
    assert (MF1 : MFRAMEA0 v (ir_put r) (ir_put r) M M) by apply mfa0_refl.
    assert (KP : clkeep (mkW s c r) (mkW s c r)) by (unfold clkeep; repeat split; reflexivity).
    destruct (Z_lt_le_dec (is_have s) (is_ncode s)) as [Hlt|Hge].
    - pose proof (ill_go_loop M R1 FA S (I0 + ir_next r) (is_have s) (is_ncode s)) as W. iaA_feedq W.
      destruct W as (R2 & MS2 & R2_12 & R2_14 & R2_15 & R2_13 & R2_16 & FR2).
      exists R2, M. left. split; [exact Hlt|].
      split; [rewrite <- ill_A_eq; exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
      split; [| exact PI].
      unfold llr0. cbv zeta. cbn [w_s w_c w_r].
      split; [exact HM1|]. split; [exact MF1|]. split; [exact HX|]. split; [exact RG|]. split; [exact KP|].
      split; [unfold LFIXAL; iaA_keepr; repeat split; assumption|].
      split; [iaA_keepr; exact V23|]. split; [iaA_keepr; exact V5|]. split; [iaA_keepr; exact R1_20|].
      split; [iaA_keepr; exact R1_26|]. split; [iaA_keepr; exact R1_10|].
      split; [exact R2_12|]. split; [rewrite R2_13, Z.max_r by lia; reflexivity|]. split; [exact R2_14|].
      split; [exact R2_15|]. split; [exact R2_16|].
      split; [exact C512|]. split; [exact Hm | exact Hlt].
    - pose proof (ill_go_exit M R1 FA S (I0 + ir_next r) (is_have s) (is_ncode s)) as W. iaA_feedq W.
      destruct W as (R2 & MS2 & R2_15 & R2_12 & FR2).
      exists R2, M. right. split; [exact Hge|].
      split; [rewrite <- ill_A_eq; exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
      unfold llz. cbv zeta. cbn [w_s w_c w_r].
      split; [exact HM1|]. split; [exact MF1|]. split; [exact HX|]. split; [exact RG|]. split; [exact KP|].
      split; [unfold LFIXAL; iaA_keepr; repeat split; assumption|].
      split; [iaA_keepr; exact V23|]. split; [iaA_keepr; exact V5|]. split; [iaA_keepr; exact R1_20|].
      split; [iaA_keepr; exact R1_26|]. split; [iaA_keepr; exact R1_10|].
      split; [exact R2_12|].
      split; [exact C512|]. split; [exact Hm|]. split; [exact Hge | exact PI].
  Qed.
End LL.
End FXG.
