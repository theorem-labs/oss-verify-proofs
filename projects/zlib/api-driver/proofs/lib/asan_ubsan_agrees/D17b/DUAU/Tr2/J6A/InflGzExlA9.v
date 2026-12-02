(* AU inflate library text. *)                                                                                                  
                                                                                                                   
                                                                                                                                                                                                                 
                                                                                                                   
                        
                                                                                                                                                                                                                 
                                                                                                             
                                                                                                                   
                                                                                                                      
                                                                                                        
                                                                                                                    
                                                                                                                
                                                                                                                     
                                      
                                                                                                                      
                                             
                                                                                                                
                                                                                                                     
                                                                                                          
                                                                                                                    
                                                                                                         
                                                                                                           
(*                    driver (unpadded) world, fourth pass: input lower bounds 4 -> 0 (3 next, 1 index) *)
(*                    driver (unpadded) world, mechanical part: the InflateNoUnder Require dropped *)
                                                                                                                                                                                                    
(* ASan inflate(), H2 (              ,           ): EXLEN's code entered from OS (no record):
   - exl_tailG: InflGzExlA7.exl_tail from the loop's exit for any arm entry w0 / M0 before it (same_blocksA, MFRAMEA);
   - exl_fromN / exl_fromP: arm_postA over arm_EXLEN from FEXTRA clear / the NEEDBITS loop's entry. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateInvRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21 Require Import Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMono6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzExlM. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflGzLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflGzExlA4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4Sa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR8a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LlLib. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_StkA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LvR0a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzHdA13. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzExlA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzExlA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzExlA3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzExlA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflGzExlA6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflArmN6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6A Require InflNb6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Local Ltac ar_prune :=
  repeat match goal with
  | H : ?T |- _ =>
      lazymatch type of T with
      | Prop => lazymatch T with
                | context [ Z.le _ _ ] => fail
                | context [ Z.lt _ _ ] => fail
                | context [ @eq Z _ _ ] => fail
                | _ => clear H
                end
      end
  end.
Local Ltac lia_ar := first [ solve [ ar_prune; lia ] | lia ].
Local Ltac ia_feed1 W :=
  match type of W with
  | forall _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint, _ => match goal with R_ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint |- _ => specialize (W R_) end
  | ?P -> _ => let H := fresh "Hfeed" in
               assert (H : P) by first [iaA_sa | (iaA_keepr; iaA_sa) | iaA_arith | (iaA_keepr; iaA_arith)
                                       | eassumption | (iaA_keepr; eassumption)];
               specialize (W H); clear H
  end.

Section P11.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v). Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v).
  Local Abbreviation TOT0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_TOT0 v). Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FK := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_FK v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).

  Section X.
    Hypothesis XC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzExlA5.arm_EXTRA_coreAT.

    (** InflGzExlA7.exl_tail from the loop's exit iex_L (+0x1ed8), for any arm entry w0 / M0 *)
    Lemma exl_tailG : forall (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M0 : word -> option byte) s c r1 R1 Mb,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.EXLEN ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 (Z.shiftr (S + 108) 3) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzExlA3.exe v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_flags s mod 2 ^ 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) R1 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvC.pinvc NI NO WN TOT0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzExlM.el_s1 s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.EXTRA) c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_hold r1 0) 0)) ->
      0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_check s < 2 ^ 64 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.same_blocksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w0) s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r1) M0 Mb -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0) ->
      0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r1 ->   (* HNE-2 A7: next past the pad *)
      exists R' M' pc',
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzExlA1.iex_L) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v w0 M0
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_EXTRA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzExlM.el_s1 s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.EXTRA) c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_bits (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_hold r1 0) 0)))
             R' M' pc'.
    Proof using C FP XC.
      intros w0 M0 s c r1 R1 Mb T HD0 Hm HM C512 HX HH PIe Hck SB0 MF0 Hp0 N4.
      pose proof HX as (X1 & _). cbn [w_s] in X1.
      pose proof HH as (HF & G25 & G23 & G12 & G29 & RG & B16).
      cbn [w_r] in G25, G23, B16.
      pose proof RG as (Rn & Rh & Rnh & Rb' & Rhold & Rlf & Rput & Rin).
      cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb', Rhold, Rlf, Rput, Rin.
      pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                  & HI0 & I47 & HNI & AmI).
      pose proof (ia_sep_facts v C)
        as (DZF' & DSF' & DZS' & DNF & DNZ & DNS & Fa1 & Fa2 & Fa3 & Csp & CZ1 & CZ2 & CZ3 & CS1 & CS2 & CS3 & AmFr).
      pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_NF v C) as (CN1 & CN2 & CN3).
      pose proof (ia_am v C) as (Am_C & Am_F & Am_N & _). unfold IA_NFR in *.
      pose proof (ia_fp_facts v RNG C FP) as (Rfr & Rz & Rs & Rnf & Rcs & Rimg & Rzsh & Rsh & Rns).
      pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
      pose proof (ia_FK v C) as HFK.
      assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
        by (clear - Rb' Rhold; pose proof (Z.pow_lt_mono_r 2 (ir_bits r1) 64 ltac:(lia) ltac:(lia)); lia).
      assert (Hput1 : 0 <= ir_put r1 <= NO) by lia.
      assert (Hw : 0 <= is_wrap s < 8) by first [ solve [ clear - X1; lia ] | lia_ar ].
      assert (G29' : getr R1 29 = zw ((S + 56) / 2 ^ 3)) by (rewrite <- Z.shiftr_div_pow2 by lia; exact G29).
      assert (D48 : 0 <= (S + 56) / 2 ^ 3 < 2 ^ 44).
      { pose proof AmS as AmS2.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, SHB,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in AmS2.
        split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
      assert (C512' : cell s6a_segs Mb (FA + 512) 8 ((S + 108) / 2 ^ 3))
        by (rewrite <- Z.shiftr_div_pow2 by lia; exact C512).
      pose proof (ia_fs v _ _ 520 _ HM ltac:(unfold ia_fslots; ia_inl)) as C520.
      pose proof (ia_fs v _ _ 528 _ HM ltac:(unfold ia_fslots; ia_inl)) as C528.
      pose proof (la_sc _ _ _ HM) as Sc.
      pose proof (isl_head s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ Sc) as C48. cbn [is_head iset_head w_s] in C48.
      rewrite HD0 in C48.
      pose proof (la_sh _ _ _ HM) as (Zs & _).
      pose proof (la_map_S _ _ _ HM) as MS. unfold mapped in MS.
      assert (W108 : forall y : word, S + 108 <= bv_unsigned y < S + 112 -> Mb y <> None)
        by (intros y Hy; apply MS; lia).
      pose proof (ia_fpF v RNG FP C) as FpF. pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
      (* length := hold; a7 := have *)
      assert (Hhv64 : 0 <= ir_have r1 < 2 ^ 64) by first [ solve [ clear - Rn Rh Rnh HNI; lia ] | lia_ar ]. pose proof (iex_len0 Mb R1 FA S (ir_hold r1) (ir_have r1)) as W. do 5 (try ia_feed1 W). do 5 (try ia_feed1 W). do 5 (try ia_feed1 W). do 5 (try ia_feed1 W). repeat ia_feed1 W.
      destruct W as (R2 & MS2 & A17 & FR2).
      pose proof (lmemA_upd_length v (mkW s c r1) Mb (wrap32 (ir_hold r1)) C HM ltac:(cbn [w_r]; lia)) as HM1.
      cbn [wset_s w_s] in HM1.
      assert (EB : Z_to_le_bytes 4 (wrap32 (ir_hold r1)) = Z_to_le_bytes 4 (ir_hold r1)).
      { unfold wrap32. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Mem.Z_to_le_bytes_mod. lia. }
      rewrite EB in HM1.
      set (M1 := wbytes Mb (zw (S + 108)) (Z_to_le_bytes 4 (ir_hold r1))) in HM1, MS2.
      pose proof (ck_tabs_w v C Mb (S + 108) (Z_to_le_bytes 4 (ir_hold r1)) T ltac:(lia) ltac:(cbn; lia)
                    ltac:(intros x Hx; cbn in Hx; right; right; right; lia)) as T1.
      fold M1 in T1.
      assert (C512_1 : cell s6a_segs M1 (FA + 512) 8 (Z.shiftr (S + 108) 3))
        by (unfold M1; apply cell_write_other; [exact C512 | lia | cbn; lia | lia | cbn; lia | cbn; lia]).
      assert (MF1 : MFRAMEA v (ir_put r1) (ir_put r1) Mb M1)
        by (apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; right; right; right; left; lia]).
      assert (L512 : Z.land (is_flags s mod 2 ^ 32) 512 = Z.land (is_flags s) 512)
        by (apply land_mod32; [lia | reflexivity]).
      assert (Hf32 : 0 <= is_flags s mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
      pose proof (la_sh _ _ _ HM1) as (Zs1 & _).
      pose proof (la_sc _ _ _ HM1) as Sc1.
      pose proof (isl_wrap s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ Sc1) as CW4.
      cbn [is_wrap iset_head iset_length w_s] in CW4.
      assert (Cw1 : cell s6a_segs M1 (S + 16) 1 (is_wrap s)).
      { unfold cell in *. rewrite (rdn_firstn s6a_segs M1 4 (zw (S + 16)) _ 1 CW4) by lia.
        rewrite firstn_Z_to_le_bytes by lia. reflexivity. }
      pose proof (ia_fs v _ _ 400 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C400.
      assert (LV : forall (Rx : bvmap 5 word), getr Rx 17 = zw (ir_have r1) -> getr Rx 23 = zw 0 -> getr Rx 5 = zw 0 ->
                   forall s', LVARSA v (mkW s' c (irset_bits (irset_hold r1 0) 0)) Rx).
      { intros Rx A1 A2 A3 s'. unfold LVARSA. cbn [w_r ir_have ir_hold ir_bits irset_bits irset_hold].
        repeat split; assumption. }
      clear X1 DZF' DSF' DZS' DNZ DZS DZF.
      destruct (Z.eq_dec (Z.land (is_flags s) 512) 0) as [H512|H512];
        [| destruct (Z.eq_dec (Z.land (is_wrap s) 4) 0) as [H4|H4]].
      3: {
        set (c1 := icrc32_upd (is_check s) [wrap8 (ir_hold r1); wrap8 (Z.shiftr (ir_hold r1) 8)]).
        assert (Eel : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzExlM.el_s1 s (ir_hold r1) = iset_check (iset_length s (wrap32 (ir_hold r1))) c1)
          by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzExlM.el_s1, hcrc_on;
              rewrite (proj2 (Z.eqb_neq _ _) H512), (proj2 (Z.eqb_neq _ _) H4); reflexivity).
        rewrite Eel. rewrite Eel in PIe.
        assert (W8 : forall z, 0 <= wrap8 z < 256)
          by (intros z; rewrite wrap8_mod; change 256 with (2 ^ 8); apply Z.mod_pos_bound; lia).
        assert (Hc1 : 0 <= c1 < 2 ^ 64)
          by (unfold c1; apply InflateInvRun.icrc32_upd_range; constructor; [apply W8 | constructor; [apply W8 | constructor]]).
        pose proof (isl_check s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ Sc1) as Cck.
        cbn [is_check iset_length w_s] in Cck.
        pose proof (ia_fs v _ _ 352 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C352.
        pose proof (ia_fs v _ _ 160 _ HM1 ltac:(unfold ia_fslots; ia_inl)) as C160.
        pose proof (la_map_N _ _ _ HM1) as MN1. unfold mapped, IA_NFR in MN1.
        assert (WN1 : forall y : word, NF + 32 <= bv_unsigned y < NF + 34 -> M1 y <> None)
          by (intros y Hy; apply MN1; lia).
        assert (H512' : Z.land (is_flags s mod 2 ^ 32) 512 <> 0) by (rewrite L512; exact H512).
        (* hbuf := hold's two bytes, the call's arguments *)
        pose proof (iex_hc_on M1 R2 FA S (is_flags s mod 2 ^ 32) (is_wrap s)) as W. iaA_feed W.
        specialize (W NF (ir_hold r1) ((S + 56) / 2 ^ 3) (is_check s)). iaA_feed W.
        destruct W as (R3 & MS3 & K1 & K10 & K11 & K12 & K20 & K19 & K22 & FR3).
        set (d := Z_to_le_bytes 1 (ir_hold r1) ++ Z_to_le_bytes 1 (ir_hold r1 / 2 ^ 8)).
        pose proof (lmemA_hole v C _ _ (NF + 32) (Z_to_le_bytes 1 (ir_hold r1)) HM1 ltac:(lia) ltac:(cbn; lia) Hput1)
          as K2b.
        pose proof (lmemA_hole v C _ _ (NF + 33) (Z_to_le_bytes 1 (ir_hold r1 / 2 ^ 8)) K2b ltac:(lia) ltac:(cbn; lia)
                      Hput1) as HM2.
        set (M2 := wbytes (wbytes M1 (zw (NF + 32)) (Z_to_le_bytes 1 (ir_hold r1))) (zw (NF + 33))
                          (Z_to_le_bytes 1 (ir_hold r1 / 2 ^ 8)))
          in HM2, MS3.
        assert (T2 : ck_tabs_shz0 M2).
        { unfold M2.
          apply (ck_tabs_w v C); [| lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia].
          apply (ck_tabs_w v C); [exact T1 | lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia]. }
        assert (Hrdn : rdn s6a_segs M2 (zw (NF + 32)) 2 = Some d).
        { unfold d. apply rdn2_cellsA; [lia | lia | |].
          - unfold M2. apply cell_write_other; [apply cell_write_same; [lia | cbn; lia] | lia | cbn; lia | lia | cbn; lia
                                               | left; cbn; lia].
          - unfold M2. replace (NF + 32 + 1) with (NF + 33) by lia. apply cell_write_same; [lia | cbn; lia]. }
        (* crc32(check, hbuf, 2) *)
        destruct (gz_crc_callA2 v C RNG FP _ R3 M2 d iex_K (is_check s) T2 HM2 Hput1
                    ltac:(apply ret_ok_even; reflexivity) Hck ltac:(unfold d; cbn; lia) Hrdn K1 ltac:(iaA_keepr; exact F2)
                    K10 K11 K12)
          as (R4 & M3 & MS4 & A10 & A2 & FR4 & HM3 & MF3 & T3 & AG).
        assert (A10' : getr R4 10 = zw c1).
        { rewrite A10. unfold c1, d. do 2 f_equal. rewrite !wrap8_mod, Z.shiftr_div_pow2 by lia.
          exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzLib.bytes2_val _ _). }
        pose proof (la_sh _ _ _ HM3) as (Zs3 & _).
        pose proof (ia_fs v _ _ 408 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C408.
        pose proof (ia_fs v _ _ 480 _ HM3 ltac:(unfold ia_fslots; ia_inl)) as C480.
        pose proof (la_map_S _ _ _ HM3) as MS3'. unfold mapped in MS3'.
        assert (WS3 : forall y : word, S + 40 <= bv_unsigned y < S + 48 -> M3 y <> None)
          by (intros y Hy; apply MS3'; lia).
        (* check := c1, INITBITS, the reloads (ra, a5, a7, t4) *)
        pose proof (iex_hc_ret M3 R4 FA S FK c1 ((S + 56) / 2 ^ 3) (ir_have r1)) as W. iaA_feed W.
        destruct W as (R5 & MS5 & B23 & B5 & B1 & B15 & B17 & B29 & FR5).
        pose proof (lmemA_upd_check v _ M3 c1 C HM3 Hput1) as HM4. cbn [wset_s w_s] in HM4.
        pose proof (lmemA_rset v (mkW (iset_check (iset_length s (wrap32 (ir_hold r1))) c1) c r1)
                      (irset_bits (irset_hold r1 0) 0) _ HM4 eq_refl eq_refl eq_refl eq_refl eq_refl)
          as HMf.
        cbn [wset_r] in HMf.
        pose proof (ck_tabs_w v C M3 (S + 40) (Z_to_le_bytes 8 c1) T3 ltac:(lia) ltac:(cbn; lia)
                      ltac:(intros x' Hx'; cbn in Hx'; right; right; right; lia)) as T4.
        assert (C512_4 : cell s6a_segs (wbytes M3 (zw (S + 40)) (Z_to_le_bytes 8 c1)) (FA + 512) 8
                           (Z.shiftr (S + 108) 3)).
        { apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
          apply (frame_cell_call v C M2 M3 512 8%nat _ AG ltac:(lia) ltac:(lia)). unfold M2.
          apply cell_write_other; [| lia | cbn; lia | lia | cbn; lia | cbn; lia].
          apply cell_write_other; [exact C512_1 | lia | cbn; lia | lia | cbn; lia | cbn; lia]. }
        assert (MF4 : MFRAMEA v (ir_put r1) (ir_put r1) Mb (wbytes M3 (zw (S + 40)) (Z_to_le_bytes 8 c1))).
        { eapply MFRAMEA_trans;
            [| apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; right; right; left; lia]].
          eapply MFRAMEA_trans; [| exact (MF3 (ir_put r1))].
          eapply MFRAMEA_trans; [exact MF1 |]. unfold M2.
          eapply MFRAMEA_trans; [| apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia]].
          apply MFRAMEA_w; [lia | cbn; lia | intros x' Hx'; cbn in Hx'; right; left; lia]. }
        destruct (exl_X v C RNG FP XC w0 M0 (iset_check (iset_length s (wrap32 (ir_hold r1))) c1) c
                    (irset_bits (irset_hold r1 0) 0) R5 _ T4 HD0 HMf C512_4
                    (LXA_exlX v s c r1 _ _ HX Hm eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)
                    ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                    (LV R5 B17 B23 B5 _)
                    ltac:(rewrite Z.shiftr_div_pow2 by lia; exact B29)
                    PIe
                    ltac:(eapply sbA_trans; [exact SB0 |]; unfold same_blocksA;
                          cbn [iset_check iset_length is_self_blk is_window_blk is_wbits]; repeat split; reflexivity)
                    ltac:(cbn [ir_put irset_bits irset_hold]; eapply MFRAMEA_trans; [exact MF0 | exact MF4])
                    ltac:(cbn [ir_put irset_bits irset_hold]; lia) ltac:(cbn [ir_next irset_bits irset_hold]; lia))
          as (R6 & M6 & pc6 & MS6 & POST).
        exists R6, M6, pc6. split; [| exact POST].
        exact (mstepsF_trans s6a_segs RNG _ _ _ MS2
                 (mstepsF_trans s6a_segs RNG _ _ _ MS3 (mstepsF_trans s6a_segs RNG _ _ _ MS4
                   (mstepsF_trans s6a_segs RNG _ _ _ MS5 MS6)))). }
      all: assert (Eel : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzExlM.el_s1 s (ir_hold r1) = iset_length s (wrap32 (ir_hold r1)))
             by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzExlM.el_s1, hcrc_on;
                 first [rewrite (proj2 (Z.eqb_eq _ _) H512) | rewrite (proj2 (Z.eqb_eq _ _) H4), andb_false_r];
                 reflexivity).
      all: assert (MS3 : exists R3, mstepsF s6a_segs RNG (mkst R2 (zw iex_C) M1 s6a_rom) (mkst R3 (zw iex_D) M1 s6a_rom)
                           /\ getr R3 23 = zw 0 /\ getr R3 5 = zw 0
                           /\ (forall q, reg_in q [5; 10; 11; 23]%bv = false -> getr R3 q = getr R2 q)).
      1: { assert (H512' : Z.land (is_flags s mod 2 ^ 32) 512 = 0) by (rewrite L512; exact H512).
           pose proof (iex_hc_off M1 R2 S (is_flags s mod 2 ^ 32) (is_wrap s)) as W. iaA_feed W.
           destruct W as (R3 & MS3 & A23 & A5 & FR3).
           exists R3. split; [exact MS3|]. split; [exact A23|]. split; [exact A5|].
           intros q Hq. apply FR3. eapply reg_in_sub; [| exact Hq]; reflexivity. }
      2: { assert (H512' : Z.land (is_flags s mod 2 ^ 32) 512 <> 0) by (rewrite L512; exact H512).
           pose proof (iex_hc_w0 M1 R2 FA S (is_flags s mod 2 ^ 32) (is_wrap s)) as W. iaA_feed W. exact W. }
      all: destruct MS3 as (R3 & MS3 & A23 & A5 & FR3).
      all: rewrite Eel; rewrite Eel in PIe.
      all: pose proof (lmemA_rset v (mkW (iset_length s (wrap32 (ir_hold r1))) c r1)
                         (irset_bits (irset_hold r1 0) 0) M1 HM1 eq_refl eq_refl eq_refl eq_refl eq_refl) as HMf.
      all: cbn [wset_r] in HMf.
      all: destruct (exl_X v C RNG FP XC w0 M0 (iset_length s (wrap32 (ir_hold r1))) c
                       (irset_bits (irset_hold r1 0) 0) R3 M1 T1 HD0 HMf C512_1
                       (LXA_exlX v s c r1 _ _ HX Hm eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)
                       ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                       (LV R3 ltac:(iaA_keepr; exact A17) A23 A5 _)
                       ltac:(iaA_keepr; exact G29)
                       PIe
                       ltac:(eapply sbA_trans; [exact SB0 |]; unfold same_blocksA;
                             cbn [iset_length is_self_blk is_window_blk is_wbits]; repeat split; reflexivity)
                       ltac:(cbn [ir_put irset_bits irset_hold]; eapply MFRAMEA_trans; [exact MF0 | exact MF1])
                       ltac:(cbn [ir_put irset_bits irset_hold]; lia) ltac:(cbn [ir_next irset_bits irset_hold]; lia))
             as (R4 & M4 & pc4 & MS4 & POST).
      all: exists R4, M4, pc4.
      all: split; [| exact POST].
      all: exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 (mstepsF_trans s6a_segs RNG _ _ _ MS3 MS4)).
    Qed.

    (** FEXTRA clear, from OS's mode store (+0xc10) *)
    Lemma exl_fromN : forall (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M0 : word -> option byte) s c r Rb Mb,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.EXLEN ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 (Z.shiftr (S + 108) 3) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v Rb ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.shiftr (S + 56) 3) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvC.pinvc NI NO WN TOT0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_flags s) 1024 = 0 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.same_blocksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w0) s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r) M0 Mb ->
      0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r ->   (* HNE-2 A7: next past the pad *)
      exists R' M' pc',
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzExlA1.iex_N) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v w0 M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_EXLEN (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r)) R' M' pc'.
    Proof using C FP XC.
      intros w0 M0 s c r Rb Mb T HD0 Hm HM C512 HX HF H25 H23 H5 H29 PI Hf SB0 MF0 N4.
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzExlM.arm_EXLEN_skip_run s c r Hf).
      pose proof (RGA_of_pinvc v _ PI N4) as RG.
      pose proof RG as (Rn & Rh & Rnh & Rb' & Rhold & Rlf & Rput & Rin).
      cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb', Rhold, Rlf, Rput, Rin.
      pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                  & HI0 & I47 & HNI & AmI).
      pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
      pose proof (la_sh _ _ _ HM) as (Zs & _).
      pose proof (isl_head s6a_segs IA_LENFIX IA_DISTFIX _ S _ _ (la_sc _ _ _ HM)) as C48.
      cbn [is_head iset_head w_s] in C48. rewrite HD0 in C48.
      pose proof (ia_fs v _ _ 528 _ HM ltac:(unfold ia_fslots; ia_inl)) as C528.
      pose proof (ia_fpF v RNG FP C) as FpF.
      pose proof (ia_fpS v RNG FP) as FpS. pose proof (ia_fpSs v RNG FP C) as FpSs.
      assert (H29' : getr Rb 29 = zw ((S + 56) / 2 ^ 3)) by (rewrite <- Z.shiftr_div_pow2 by lia; exact H29).
      pose proof (iex_noext0 Mb Rb FA S (ir_have r)) as W. iaA_feed W.
      destruct W as (R2 & MS2 & B17 & FR2).
      pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
      assert (NI32 : 0 <= NI < 2 ^ 32) by lia. assert (NO32 : 0 <= NO < 2 ^ 32) by lia.
      destruct (exl_X v C RNG FP XC w0 M0 s c r R2 Mb T HD0 HM C512
                  (LXA_exlX v s c r s r HX Hm eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)
                  ltac:(unfold LFIXA; iaA_keepr; repeat split; assumption)
                  ltac:(unfold LVARSA; cbn [w_r]; split; [exact B17|]; iaA_keepr; split; assumption)
                  ltac:(iaA_keepr; exact H29)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzExlA4.pinvc_exl_skip NI NO WN TOT0 NI32 NO32 s c r PI Hm Hf)
                  SB0 MF0 ltac:(lia) N4)
        as (R3 & M3 & pc3 & MS3 & POST).
      exists R3, M3, pc3. split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3) | exact POST].
    Qed.

    (** FEXTRA set, from OS's mode store (+0x111c, bits <= 15): the loop set-up, NEEDBITS(16), then exl_tailG or the
        leave *)
    Lemma exl_fromP : forall (w0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M0 : word -> option byte) s c r Rb Mb,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AUB21.Ck6aStmt.ck_tabs_shz0 Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.EXLEN ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 (Z.shiftr (S + 108) 3) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v Rb ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.shiftr (S + 56) 3) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_flags s mod 2 ^ 32) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvC.pinvc NI NO WN TOT0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_flags s) 1024 <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r <= 15 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.same_blocksA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w0) s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.MFRAMEA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r) M0 Mb -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w0) ->
      0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r ->   (* HNE-2 A7: next past the pad *)
      exists R' M' pc',
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzExlA1.iex_P) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v w0 M0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_EXLEN (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r)) R' M' pc'.
    Proof using C FP XC.
      intros w0 M0 s c r Rb Mb T HD0 Hm HM C512 HX HF H25 H23 H5 H29 H12 PI Hf B15 SB0 MF0 Hp0 N4.
      pose proof (RGA_of_pinvc v _ PI N4) as RG.
      pose proof RG as (Rn & Rh & Rnh & Rb' & Rhold & Rlf & Rput & Rin).
      cbn [w_s w_c w_r] in Rn, Rh, Rnh, Rb', Rhold, Rlf, Rput, Rin.
      pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS & AmF & AmS & HZ & HZa & Z47 & DZS & DZF & AmZ
                                  & HI0 & I47 & HNI & AmI).
      pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
      pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
      assert (NI32 : 0 <= NI < 2 ^ 32) by lia. assert (NO32 : 0 <= NO < 2 ^ 32) by lia.
      pose proof (la_nextc _ _ _ HM) as C536. cbn [w_r] in C536.
      pose proof (ia_fpF v RNG FP C) as FpF.
      assert (Rf : rng RNG (FA + 536) 8) by (eapply rng_sub; [exact FpF | lia | lia]).
      destruct (iex_pre RNG Mb Rb FA (I0 + ir_next r) (ir_bits r) (ir_have r) F9 H5 H25 HFA ltac:(lia) ltac:(lia)
                  ltac:(lia) C536 Rf) as (R1 & MS1 & A11 & A15 & A7 & A17 & A13 & FR1).
      assert (HT1 : exh v (is_flags s mod 2 ^ 32) (ir_have r) (ir_bits r) (mkW s c r) R1).
      { unfold exh. cbv zeta. cbn [w_r].
        split; [unfold LFIXcp; iaA_keepr; repeat split; assumption|].
        split; [exact A13|]. split; [iaA_keepr; exact H23|].
        split; [exact A11|]. split; [exact A15|]. split; [exact A17|].
        split; [iaA_keepr; exact H12|]. split; [iaA_keepr; exact H25|]. split; [exact A7|].
        split; [iaA_keepr; exact H29|].
        split; [lia|]. split; [lia|]. split; [lia|]. split; [exact RG | exact B15]. }
      destruct (iex_loop v C RNG FP _ s c r R1 Mb HM HT1)
        as (R2 & r1 & [(HN & MS2 & HE2) | (HN & MS2 & LR)] & HMw & Ep & Eo & Er & Ei & El).
      - rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzExlM.arm_EXLEN_run s c r r1 Hf HN).
        assert (Hck : 0 <= is_check s < 2 ^ 64).
        { pose proof PI as PI'. unfold pinvc in PI'. destruct PI' as (_ & PL & _).
          pose proof (proj1 (LRNGq_iff _ _ _ _ _ _ _) PL) as (SR & _).
          unfold SRNGq in SR. cbn [w_s] in SR. destruct SR as (_ & _ & _ & _ & _ & _ & HC & _). exact HC. }
        set (Mw := wbytes Mb (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r1))) in *.
        assert (Tw : ck_tabs_shz0 Mw)
          by (unfold Mw; apply (ck_tabs_w v C); [exact T | lia | cbn; lia | intros x Hx; cbn in Hx; left; lia]).
        assert (C512w : cell s6a_segs Mw (FA + 512) 8 (Z.shiftr (S + 108) 3))
          by (unfold Mw; apply cell_write_other; [exact C512 | lia | cbn; lia | lia | cbn; lia | cbn; lia]).
        assert (MFw : MFRAMEA v (ir_put (w_r w0)) (ir_put r1) M0 Mw).
        { rewrite Ep. eapply MFRAMEA_trans; [exact MF0|]. unfold Mw.
          apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; left; lia]. }
        destruct (exl_tailG w0 M0 s c r1 R2 Mw Tw HD0 Hm HMw C512w (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El) HE2
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflGzExlA4.pinvc_exl_run NI NO WN TOT0 NI32 NO32 s c r r1 PI Hm Hf HN) Hck SB0 MFw Hp0
                    ltac:(InflNb6a.a7nb_in HE2))
          as (R3 & M3 & pc3 & MS3 & POST).
        exists R3, M3, pc3. split; [| exact POST].
        exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 (mstepsF_trans s6a_segs RNG _ _ _ MS2 MS3)).
      - rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflGzExlM.arm_EXLEN_leave s c r (mkW s c r1) Hf HN).
        exists R2, (wbytes Mb (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r1))), pca_leave.
        split; [exact (mstepsF_trans s6a_segs RNG _ _ _ MS1 MS2)|].
        cbn [arm_postA]. split; [reflexivity|].
        split.
        + unfold loop_postA.
          split; [exists (ir_ret r1); cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U.InflCallC.lfix w_r];
                  assert (Eta : forall r', LMEMA v (mkW s c r') (wbytes Mb (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r1)))
                                   -> LMEMA v (mkW s c (irset_ret r' (ir_ret r')))
                                            (wbytes Mb (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r1))))
                    by (intros [] H; exact H);
                  exact (Eta r1 HMw)|].
          split; [exact (LXA_rset v (mkW s c r) r1 HX Ei Er Eo El)|].
          split; [exact SB0 | exact LR].
        + cbn [w_r]. rewrite Ep. eapply MFRAMEA_trans; [exact MF0|].
          apply MFRAMEA_w; [lia | cbn; lia | intros x Hx; cbn in Hx; left; lia].
    Qed.
  End X.
End P11.
End FXG.
