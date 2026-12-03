                                                                                                                   
                                                                                                                                                                                                                 
                                                                                                                   
                        
                                                                                                                                                                                                                                                                                                      
                                                                                                                    
                                                                                                                     
                                                                                                                 
                                                                                                                     
                                                                                                                 
                                                                                                 
                                                                                                                  
                                                                                             
                                                                            
                                                                                                                    
                                                                                             
                                                                                                                
                                                                                                                
                                                                                                              
                                                                                       
                                                                                                                   
                                                                                                          
                                                                                  
                                                                                                                    
                               
                                                                                               
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees InflateArms Inflate
  InflateInv InflateInvC InflateInvRun InflateInvTab InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflCtx6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflArmLib6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_Dist3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_Distext3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflOpen6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_De1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_DeA1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Di1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Di2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Di3a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require MsgA.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module DF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist3.
Module DX := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Distext3.InflA_Distext2.

                            
Local Definition mhd (P : Prop) : Prop := P.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac fsl FS := apply FS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots; cbn [In]; repeat (first [left; reflexivity | right]).
Local Ltac mfw := apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.MFRAMEAN_w; [lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia |
                  let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes in Hy;
                  cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy; lia].
                                                             
Local Ltac cwo :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes _ _ _) _ _ _ =>
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_other; [cwo | lia | lia | lia | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia
                              | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes;
                                first [ lia | match goal with H : mhd ?P |- _ =>
                                                let A := fresh in assert (A : P) by exact H; lia end ] ]
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell _ _ _ _ _ => assumption
  end.
                                                                        
Local Ltac cwo1 :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes _ _ _) _ _ _ =>
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_other; [idtac | lia | lia | lia | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia
                              | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes;
                                first [ lia | match goal with H : mhd ?P |- _ =>
                                                let A := fresh in assert (A : P) by exact H; lia end ] ]
  end.

Section TailA.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v).
  Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).

                                                                                                                
                                                                                         
  Local Ltac feed H FS HM :=
    repeat match type of H with
      | ?P -> _ =>
          specialize (H ltac:(solve [ assumption | fsl FS
                                    | let x := fresh "x" in let Hx := fresh "Hx" in
                                      intros x Hx; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.la_map_f _ _ _ HM); lia
                                    | let x := fresh "x" in let Hx := fresh "Hx" in
                                      intros x Hx; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.la_map_S _ _ _ HM); lia
                                    | let x := fresh "x" in let Hx := fresh "Hx" in
                                      intros x Hx; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.la_map_Z _ _ _ HM); lia
                                    | lia ]))
    end.

  Lemma dist_tailA : forall s c r R R0 M BK t,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DIST -> DF.dist_facts (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.iaU v) s c -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.RINV NI NO r ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.term_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DISTS 15 t = true -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.swrap32 BK)) c r) M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v R0 ->
    (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 22; 23; 25; 26; 28; 29; 30; 31]%bv = false ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R0 q) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 512) 8 (Z.shiftr (S + 108) 3) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 26 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w t / 2 ^ 8) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op t) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w t) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r) ->
    - 2 ^ 31 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.swrap32 BK + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t < 2 ^ 31 ->                                                        
    exists R' M' pc', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di2a.idi_T) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M (DF.dist_res t BK s c r) R' M' pc'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.res_frameN v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M (DF.dist_res t BK s c r) M'.
  Proof using C FP.
    intros s c r R R0 M BK t Hm HD RI Hterm Hhb HM HX HF0 Hfr0 C512 G26 G25 G13 G12 G14 G19 G23 Hub.
    pose proof HD as HD0.
    destruct HD0 as (Hsane & Hlen & Hback & Hwh & Hwn & Hwl & Hws & Hwb & CI & _ & _).
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.cv_WN (iaU v)) with WN in Hwl, Hws, Hwb.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.cv_NI (iaU v)) with NI in CI. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.cv_NO (iaU v)) with NO in CI.
    pose proof (ia_open v RNG _ M C FP HM) as OP.
    destruct OP as [[FA0 FA1] [S0 S1] [Z0 Z1] DSF DZF DZS AmF AmS AmZ ZS ZZ FS WW Rf Rs Rsh Rz Rzsh].
    let hide H := (let T := type of H in change (mhd T) in H) in hide DSF; hide DZF; hide DZS; hide Hws.
    pose proof HF0 as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
    pose proof RI as RI0. OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.open_rinv RI0. OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.open_cinv CI.
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    assert (Hput : 0 <= ir_put r <= NO) by lia.
                           
    unfold term_ok in Hterm. cbv beta iota zeta in Hterm.
    pose proof (code_bits_range t) as Rcb. pose proof (code_val_range t) as Rcv. pose proof (code_op_range t) as
      Rco.
    assert (Hhb1 : 1 <= code_bits t <= 15)
      by (apply andb_prop in Hterm as [Hb' _]; apply andb_prop in Hb' as [Hb1 Hb2];
          apply Z.leb_le in Hb1; apply Z.leb_le in Hb2; lia).
    pose proof (la_sc _ _ _ HM) as Msc. cbn [w_s] in Msc.
    pose proof (isl_back s6a_segs IA_LENFIX IA_DISTFIX M S _ _ Msc) as CBK. cbn [iset_head is_back iset_back] in CBK.
    assert (Hsw : - 2 ^ 31 <= swrap32 BK < 2 ^ 31) by (unfold swrap32, two31; rewrite wrap32_mod;
      Z.div_mod_to_equations; lia).
    assert (CBK' : cell s6a_segs M (S + 7164) 4 (swrap32 BK mod 2 ^ 32)).
    { apply (cell_mod s6a_segs M _ 4 (swrap32 BK)); [exact CBK|]. change (8 * Z.of_nat 4) with 32. apply Z.mod_mod. lia.
      }
    assert (Hbm : 0 <= swrap32 BK mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
    assert (Hbk : - 2 ^ 31 <= szwrap 32 (swrap32 BK mod 2 ^ 32) + code_bits t < 2 ^ 31)
      by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.szwrap32_of_mod32 by lia; exact Hub).
    assert (H9 : getr R 9 = zw FA) by (rewrite Hfr0 by reflexivity; exact F9).
    assert (H21 : getr R 21 = zw SHB) by (rewrite Hfr0 by reflexivity; exact F21).
    assert (HS2 : 0 < S < 2 ^ 47) by lia.
    assert (HZ2 : 0 < ZP < 2 ^ 47) by lia.
    assert (Hb2 : code_bits t <= ir_bits r /\ ir_bits r < 64) by lia.
    assert (Hh2 : 0 <= ir_hold r < 2 ^ 64) by lia.
    assert (Hhv2 : 0 <= ir_have r < 2 ^ 31) by lia.
                                          
    set (bk' := swrap32 (BK + code_bits t)).
    assert (Ebk : Z_to_le_bytes 4 (szwrap 32 (swrap32 BK mod 2 ^ 32) + code_bits t) = Z_to_le_bytes 4 bk').
    { rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.szwrap32_of_mod32 by lia. subst bk'.
      rewrite <- DF.swrap32_add_l. rewrite DX.le4_swrap32. reflexivity. }
    set (r' := DF.rdrop r (code_bits t)).
    destruct (InflateInvRun.RINV_drop NI NO ltac:(lia) ltac:(lia) r (code_bits t) RI ltac:(lia)) as (EW & RId).
    assert (RI' : RINV NI NO r') by (subst r'; unfold DF.rdrop; rewrite EW; exact RId).
    assert (Eh' : ir_hold r' = Z.shiftr (ir_hold r) (code_bits t)) by reflexivity.
    assert (Eb' : ir_bits r' = ir_bits r - code_bits t) by (subst r'; cbn [DF.rdrop ir_bits irset_bits irset_hold];
      exact EW).
    pose proof (proj1 (LXA_U v _) HX) as HXu.
    pose proof HXu as X5. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.LX in X5. cbn [w_s w_c w_r] in X5.
    destruct X5 as (_ & _ & _ & _ & _ & Xret & Xmsg & _).
    unfold DF.dist_res. fold r'. fold bk'.
    destruct (Z.eqb_spec (Z.land (code_op t) 64) 0) as [E64|N64]; cbn [negb].
    -                                   
      apply andb_prop in Hterm as [_ Hd]. apply orb_prop in Hd as [Hd|Hd].
      2:{ exfalso. apply andb_prop in Hd as [Hd _]. apply andb_prop in Hd as [Hd _]. cbn [negb] in Hd.
          first [discriminate Hd | apply negb_true_iff in Hd; rewrite (proj2 (Z.eqb_eq _ _) E64) in Hd; discriminate
            Hd]. }
      apply andb_prop in Hd as [Hd Hv2]. apply andb_prop in Hd as [Hd Hv1]. apply andb_prop in Hd as [Ho1 Ho2].
      apply Z.leb_le in Ho1, Ho2, Hv1, Hv2. rewrite Z.shiftl_1_l in Hv2.
      assert (Eex : Z.land (code_op t) 15 = code_op t - 16).
      { change 15 with (Z.ones 4). rewrite Z.land_ones by lia. change (2 ^ 4) with 16. Z.div_mod_to_equations. lia. }
      assert (Eex4 : code_op t mod 2 ^ 4 = Z.land (code_op t) 15)
        by (change 15 with (Z.ones 4); rewrite Z.land_ones by lia; reflexivity).
      pose proof (idtail_dx M R FA S ZP t (ir_hold r) (ir_bits r) (ir_have r) (swrap32 BK mod 2 ^ 32) RNG) as TX.
      feed TX FS HM.
      destruct TX as (R1 & Ms1 & T23 & T5 & T17 & T12 & Tfr).
      unfold idtail_dx_mem in Ms1. rewrite Ebk, Eex4 in Ms1. replace (BAD + -6) with DISTEXT in Ms1 by (unfold DISTEXT,
        BAD; reflexivity).
                                       
      set (s1 := iset_back s bk').
      set (s2 := iset_mode (iset_extra (iset_offset s1 (code_val t)) (Z.land (code_op t) 15)) DISTEXT).
      pose proof (lmemA_upd_back v (mkW (iset_back s (swrap32 BK)) c r) M bk' C HM
                    ltac:(cbn [w_r]; lia)) as K1.
      cbn [wset_s w_s w_c w_r] in K1. rewrite DF.iset_back_back in K1. fold s1 in K1.
      pose proof (lmemA_upd_offset v (mkW s1 c r) _ (code_val t) C K1 ltac:(cbn [w_r]; lia)) as K2.
      cbn [wset_s w_s w_c w_r] in K2.
      pose proof (lmemA_upd_extra v (mkW (iset_offset s1 (code_val t)) c r) _ (Z.land (code_op t) 15) C K2
                    ltac:(cbn [w_r]; lia)) as K3.
      cbn [wset_s w_s w_c w_r] in K3.
      pose proof (lmemA_upd_mode v (mkW (iset_extra (iset_offset s1 (code_val t)) (Z.land (code_op t) 15)) c r) _
                    DISTEXT C K3 ltac:(cbn [w_r]; lia)) as K4.
      cbn [wset_s w_s w_c w_r] in K4. fold s2 in K4.
      set (M1 := wbytes (wbytes (wbytes (wbytes M (zw (S + 7164)) (Z_to_le_bytes 4 bk')) (zw (S + 112))
                                        (Z_to_le_bytes 4 (code_val t)))
                                (zw (S + 116)) (Z_to_le_bytes 4 (Z.land (code_op t) 15)))
                        (zw (S + 8)) (Z_to_le_bytes 4 DISTEXT)) in *.
      assert (HM1 : LMEMA v (mkW s2 c r') M1)
        by exact (lmemA_rset v (mkW s2 c r) r' M1 K4 eq_refl eq_refl eq_refl eq_refl eq_refl).
      assert (HX1 : LXA v (mkW s2 c r')).
      { apply LXA_U. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.LX_step0 (iaU v) s c r _ c r' HXu); subst s2 s1 r';
          cbn [is_mode iset_mode iset_back iset_offset iset_extra is_wrap is_wbits is_flags is_havedict is_back ir_in
               ir_ret DF.rdrop irset_bits irset_hold];
          try reflexivity; rewrite ?Hm.
        all: first [ reflexivity | exact Xret | exact Xmsg | unfold DIST, HEAD; discriminate
                   | unfold DIST, BAD; discriminate | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.live_mode, DISTEXT, SYNC; discriminate
                   | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.bk_ok, DISTEXT, LENEXT, DIST; split; intros Hc; discriminate Hc ]. }
      assert (HF1 : LFIXLA v R1).
      { unfold LFIXLA. repeat split.
        all: rewrite Tfr by reflexivity; rewrite Hfr0 by reflexivity; assumption. }
      assert (HV1 : LVARSA v (mkW s2 c r') R1).
      { unfold LVARSA. cbn [w_r]. rewrite Eh', Eb'.
        split; [exact T17|]. split; [rewrite T23, Z.shiftr_div_pow2 by lia; reflexivity|]. exact T5. }
      assert (C512' : cell s6a_segs M1 (FA + 512) 8 (Z.shiftr (S + 108) 3)).
      { subst M1. cwo1. cwo1. cwo1. cwo1. assumption. }
      assert (HD2 : DX.distext_facts (iaU v) s2 c r').
      { unfold DX.distext_facts. subst s2 s1. cbn [is_sane is_length is_offset is_extra is_back is_whave is_wsize
                                                    is_wnext is_window iset_mode iset_extra iset_offset iset_back].
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.cv_WN (iaU v)) with WN. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.cv_NI (iaU v)) with NI.
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.cv_NO (iaU v)) with NO.
        assert (Hws' : is_wsize s = 0 \/ is_wsize s = WN) by exact Hws.
        assert (Hsw2 : - 2 ^ 31 <= bk' < 2 ^ 31)
          by (subst bk'; unfold swrap32, two31; rewrite wrap32_mod; Z.div_mod_to_equations; lia).
        rewrite Z.shiftl_1_l, Eex.
        split; [exact Hsane|]. split; [exact Hlen|]. split; [lia|]. split; [lia|]. split; [lia|].
        split; [exact Hsw2|]. split; [exact Hwh|]. split; [exact Hwn|]. split; [exact Hwl|]. split; [exact Hws'|].
        split; [exact Hwb|]. split; [exact RI' | exact CI]. }
      destruct (de_bodyA v C RNG FP s2 c r' R1 M1 eq_refl HD2 HM1 HX1 HF1 HV1 C512'
                  ltac:(rewrite T12, Eex4; reflexivity)
                  ltac:(subst r'; cbn [DF.rdrop ir_next irset_bits irset_hold]; lia))
        as (R' & M' & pc' & Ms2 & HPOST & HFR).
      assert (MFN : MFRAMEAN v (ir_put r) (ir_put r) M M1).
      { subst M1.
        apply (MFRAMEAN_trans v _ (ir_put r) _ _
                 (wbytes (wbytes (wbytes M (zw (S + 7164)) (Z_to_le_bytes 4 bk')) (zw (S + 112))
                                 (Z_to_le_bytes 4 (code_val t)))
                         (zw (S + 116)) (Z_to_le_bytes 4 (Z.land (code_op t) 15)))); [|mfw].
        apply (MFRAMEAN_trans v _ (ir_put r) _ _
                 (wbytes (wbytes M (zw (S + 7164)) (Z_to_le_bytes 4 bk')) (zw (S + 112))
                         (Z_to_le_bytes 4 (code_val t)))); [|mfw].
        apply (MFRAMEAN_trans v _ (ir_put r) _ _ (wbytes M (zw (S + 7164)) (Z_to_le_bytes 4 bk'))); mfw. }
      exists R', M', pc'. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|].
      split.
      + apply (arm_postA_chainD v (mkW s c r) (mkW s2 c r') M M1 _ R' M' pc' HPOST);
          [subst s2 s1; split; [reflexivity | split; reflexivity] |].
        cbn [w_r]. subst r'. cbn [DF.rdrop ir_put irset_bits irset_hold]. exact (MFRAMEAN_of v _ _ _ _ MFN).
      + apply (res_frameN_chain v (mkW s c r) (mkW s2 c r') M M1 _ M' HFR).
        cbn [w_r]. subst r'. cbn [DF.rdrop ir_put irset_bits irset_hold]. exact MFN.
    -                                     
      pose proof (idtail_bad M R FA S ZP t (ir_hold r) (ir_bits r) (ir_have r) (swrap32 BK mod 2 ^ 32) RNG) as TB.
      feed TB FS HM.
      destruct TB as (R1 & Ms1 & T23 & T5 & T17 & T15 & Tfr).
      unfold idtail_bad_mem in Ms1. rewrite Ebk in Ms1.
      set (s1 := iset_back s bk').
      pose proof (lmemA_upd_back v (mkW (iset_back s (swrap32 BK)) c r) M bk' C HM
                    ltac:(cbn [w_r]; lia)) as K1.
      cbn [wset_s w_s w_c w_r] in K1. rewrite DF.iset_back_back in K1. fold s1 in K1.
      pose proof (lmemA_rset v (mkW s1 c r) r' _ K1 eq_refl eq_refl eq_refl eq_refl eq_refl) as K2.
      cbn [wset_r w_s w_c w_r] in K2.
      pose proof (lmemA_msg v (mkW s1 c r') _ MSG_invalid_distance_code IA_MSG_DC C K2
                    ltac:(cbn [w_r]; subst r'; cbn [DF.rdrop ir_put irset_bits irset_hold]; lia)
                    ltac:(right; vm_compute; left; reflexivity)) as K3.
      cbn [wset_c w_s w_c w_r] in K3.
      pose proof (lmemA_upd_mode v (mkW s1 (icset_msg c MSG_invalid_distance_code) r') _ BAD C K3
                    ltac:(cbn [w_r]; subst r'; cbn [DF.rdrop ir_put irset_bits irset_hold]; lia)) as K4.
      cbn [wset_s w_s w_c w_r] in K4.
      assert (HX1 : LXA v (mkW (iset_mode s1 BAD) (icset_msg c MSG_invalid_distance_code) r')).
      { apply LXA_U. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.LX_step0 (iaU v) s c r _ _ r' HXu); subst s1 r';
          cbn [is_mode iset_mode iset_back is_wrap is_wbits is_flags is_havedict is_back ir_in ir_ret ic_msg icset_msg
               DF.rdrop irset_bits irset_hold];
          try reflexivity; rewrite ?Hm.
        all: first [ reflexivity | exact Xret
                   | lazymatch goal with |- (-1 <= _ <= 27) => unfold MSG_invalid_distance_code; lia end
                   | unfold DIST, HEAD; discriminate | unfold DIST, BAD; discriminate
                   | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.live_mode, BAD, SYNC; discriminate
                   | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.bk_ok, BAD, LENEXT, DIST; split; intros Hc; discriminate Hc ]. }
      assert (HF1 : LFIXA v R1).
      { unfold LFIXA. repeat split.
        all: first [ exact T15 | rewrite Tfr by reflexivity; rewrite Hfr0 by reflexivity; assumption ]. }
      destruct (ia_head_entryN v C RNG (mkW (iset_mode s1 BAD) (icset_msg c MSG_invalid_distance_code) r') R1 _ FP K4
                  HX1 HF1
                  ltac:(cbn [w_r]; exact T17)
                  ltac:(cbn [w_r]; rewrite Eh', T23, Z.shiftr_div_pow2 by lia; reflexivity)
                  ltac:(cbn [w_r]; rewrite Eb'; exact T5)
                  ltac:(cbn [w_s is_mode iset_mode]; unfold HEAD, BAD, MEM; lia)
                  ltac:(cbn [w_r]; subst r'; cbn [DF.rdrop ir_put irset_bits irset_hold]; lia)
                  ltac:(cbn [w_r]; subst r'; cbn [DF.rdrop ir_next irset_bits irset_hold]; lia))
        as (R2 & M2 & Ms2 & HE2 & MF2).
      assert (MFN : MFRAMEAN v (ir_put r) (ir_put r) M M2).
      { eapply MFRAMEAN_trans; [| exact MF2]. cbn [w_r]. subst r'. cbn [DF.rdrop ir_put irset_bits irset_hold].
        apply (MFRAMEAN_trans v _ (ir_put r) _ _
                 (wbytes (wbytes M (zw (S + 7164)) (Z_to_le_bytes 4 bk')) (zw (ZP + 48))
                         (Z_to_le_bytes 8 IA_MSG_DC))); [|mfw].
        apply (MFRAMEAN_trans v _ (ir_put r) _ _ (wbytes M (zw (S + 7164)) (Z_to_le_bytes 4 bk'))); mfw. }
      exists R2, M2, (pca_arm (is_mode (iset_mode s1 BAD))).
      split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|].
      split.
      + cbn [arm_postA w_s w_r]. split; [reflexivity|]. split; [exact HE2|].
        split; [subst s1; split; [reflexivity | split; reflexivity]|].
        subst r'. cbn [DF.rdrop ir_put irset_bits irset_hold]. exact (MFRAMEAN_of v _ _ _ _ MFN).
      + cbn [res_frameN w_r]. subst r'. cbn [DF.rdrop ir_put irset_bits irset_hold]. exact MFN.
  Qed.
End TailA.
End FXG.
