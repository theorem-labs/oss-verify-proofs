                                                                                                                   
                                                                                                                                                                                                                 
                                                                                                                   
                        
                                                                                                                                                                                                                                                                                                      
                                                                                                                  
                                                                                                                  
                                                                                                                  
                                                                                                                
                                                                                                             
                                                          
                        
                                                                                                                    
                                                                                                              
                                                                                                               
                                               
                                                                                                                 
                                                                                                                 
                                                                                            
                                                                                                                 
                                                                                                      
                                                                                                      
                                                                                                          
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms
  Inflate InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbPull6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_ClMa.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflCtx6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflArmLib6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflArms6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_Distext3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_Dist3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_Lenext3.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenWa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_G4La. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_DeA1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_DiA4a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenXa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Lx1a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6A Require Import IvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflArmN6a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module DX := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Distext3.InflA_Distext2.
Module DF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist3.
Module LX := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Lenext3.InflA_Lenext2.

                            
Local Definition mhd (P : Prop) : Prop := P.

                                                                                                        
Local Ltac lxfeed W :=
  repeat (let T := type of W in
          lazymatch T with
          | ?A -> ?B => let HA := fresh "HA" in
              assert (HA : A) by (first [ iaA_sa | (iaA_keepr; iaA_sa) | iaA_arith | (iaA_keepr; iaA_arith)
                                        | eassumption | (iaA_keepr; eassumption)
                                        | idtac "FEED-LEFT" A; fail 1 ]);
              specialize (W HA); clear HA
          end).

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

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
                                                                            
Local Ltac lfk H := let H' := fresh "HL" in pose proof H as H'; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXLA in H' |- *; iaA_keepr; exact H'.
                                                           
Local Ltac lx_side Xret Xmsg :=
  first [ reflexivity | exact Xret | exact Xmsg | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LENEXT, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.HEAD; discriminate
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LENEXT, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.BAD; discriminate | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.live_mode, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DIST, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.SYNC; discriminate ].

Section LxA.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v).
  Local Abbreviation WB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WB v). Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).

                                                                                                     
  Local Ltac lx_open HM Mx :=
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS6 & AmF6 & AmS & HZ & HZa & Z47 & DZS & DZF6
                                & AmZ & HI0 & I47 & HNI & AmI);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_I0 v C) as (CI1 & CI2 & CI3);
    assert (AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 544) by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in *; lia);
    assert (DSF : S + 7176 <= FA \/ FA + 544 <= S) by lia;
    assert (Rf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 544) by (apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_sub RNG FA 672); [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fpF v RNG FP C) | lia | lia]);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fpS v RNG FP) as Rs; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fpSs v RNG FP C) as Rsh;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fpZ v RNG FP) as Rz; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fpZs v RNG FP C) as Rzsh.
  Local Ltac lx_open_b HM Mx DS6 DZS DZF6 DSF :=
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.la_sh _ _ _ HM) as (ZS & ZZ & Zi & _);
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fs v _ _ 72 _ HM ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots; ia_inl)) as C72;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fs v _ _ 216 _ HM ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots; ia_inl)) as C216;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fs v _ _ 416 _ HM ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots; ia_inl)) as C416;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fs v _ _ 480 _ HM ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots; ia_inl)) as C480;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fs v _ _ 488 _ HM ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots; ia_inl)) as C488;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fs v _ _ 504 _ HM ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots; ia_inl)) as C504;
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_G4La.ia_fs v _ _ 520 _ HM ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots; ia_inl)) as C520;
    assert (W8 : forall y : word, S + 8 <= bv_unsigned y < S + 12 -> Mx y <> None)
      by (intros y Hy; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.la_map_S _ _ _ HM); lia);
    assert (W92 : forall y : word, S + 108 <= bv_unsigned y < S + 112 -> Mx y <> None)
      by (intros y Hy; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.la_map_S _ _ _ HM); lia);
    assert (W7148 : forall y : word, S + 7164 <= bv_unsigned y < S + 7168 -> Mx y <> None)
      by (intros y Hy; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.la_map_S _ _ _ HM); lia);
    assert (W7152 : forall y : word, S + 7168 <= bv_unsigned y < S + 7172 -> Mx y <> None)
      by (intros y Hy; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.la_map_S _ _ _ HM); lia);
    assert (W536 : forall y : word, FA + 536 <= bv_unsigned y < FA + 544 -> Mx y <> None)
      by (intros y Hy; apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.la_map_f _ _ _ HM); lia);
    let hide H := (let T := type of H in change (mhd T) in H) in hide DS6; hide DZS; hide DZF6; hide DSF.

                                                                                                       
  Lemma lx_finA : forall s c r1 Rb Mb,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LENEXT -> LX.lenext_facts (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.iaU v) s c -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.RINV NI NO r1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_extra s <> 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_extra s <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r1 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMAN v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXLA v Rb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 (Z.shiftr (S + 108) 3) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r1) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_extra s) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r1 ->
    exists R' M' pc', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lx1a.ilx_B) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_DIST OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (LX.lx_s s r1) c (LX.lx_r s r1))) R' M' pc'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.res_frameN v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r1) Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_DIST OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (LX.lx_s s r1) c (LX.lx_r s r1))) M'.
  Proof using C FP.
    intros s c r1 Rb Mb Hm HD RI E0 Hbx HMN HX HF C512 G14 G12 G15 G13 G23 N4.
    pose proof HD as (Hlen3 & Hex & Hle & HDD).
    pose proof HDD as (Hsane & Hlen & Hback & Hwh & Hwn & Hwl & Hws & Hwb & CI & _).
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.cv_NI (iaU v)) with NI in CI. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.cv_NO (iaU v)) with NO in CI.
    rewrite Z.shiftl_1_l in Hle.
    pose proof HMN as (n0 & HM0).
    assert (HM : LMEMA v (mkW s c (irset_next r1 n0)) Mb) by exact HM0. clear HM0.
    lx_open HM Mb. lx_open_b HM Mb DS6 DZS DZF6 DSF.
    let hide H := (let T := type of H in change (mhd T) in H) in hide Hws.
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F3 & F4 & F1).
    pose proof RI as RI0. OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.open_rinv RI0.
    pose proof CI as CI0. OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.open_cinv CI0.
    assert (Hput : 0 <= ir_put r1 <= NO) by lia.
    assert (Hex1 : 1 <= is_extra s <= 15) by lia.
    assert (P2e : 0 < 2 ^ is_extra s <= 2 ^ 15) by (split; [apply Z.pow_pos_nonneg; lia | apply Z.pow_le_mono_r; lia]).
    pose proof (Z.mod_pos_bound (ir_hold r1) (2 ^ is_extra s) ltac:(lia)) as Hv1.
    pose proof (la_sc _ _ _ HM) as Msc. cbn [w_s] in Msc.
    pose proof (isl_length s6a_segs IA_LENFIX IA_DISTFIX Mb S _ _ Msc) as CL. cbn [iset_head is_length] in CL.
    pose proof (isl_back s6a_segs IA_LENFIX IA_DISTFIX Mb S _ _ Msc) as CBK. cbn [iset_head is_back] in CBK.
    assert (CBK' : cell s6a_segs Mb (S + 7164) 4 (is_back s mod 2 ^ 32)).
    { apply (cell_mod s6a_segs Mb _ 4 (is_back s)); [exact CBK|]. change (8 * Z.of_nat 4) with 32. apply Z.mod_mod. lia. }
    assert (Hbm : 0 <= is_back s mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
    assert (Hln : 0 <= is_length s /\ is_length s + 2 ^ is_extra s <= 2 ^ 31) by lia.
    assert (Hnx : 0 <= I0 + ir_next r1 < 2 ^ 64) by lia.
    pose proof (proj1 (LXA_U v _) HX) as HXu.
    pose proof HXu as X5. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.LX in X5. cbn [w_s w_c w_r] in X5.
    destruct X5 as (_ & _ & _ & _ & _ & Xret & Xmsg & _ & Xbk & _).
    assert (Hbk : 0 <= is_back s <= 64) by (destruct Xbk as [XL _]; exact (XL Hm)).
                                                                                   
    pose proof (ilx_body Mb Rb FA S (I0 + ir_next r1) (ir_have r1) (ir_bits r1) (ir_hold r1) (is_extra s) (is_length s)
                  (is_back s mod 2 ^ 32) RNG) as W. lxfeed W.
    destruct W as (R2 & Ms2 & T23 & T5 & T15 & T17 & Tfr).
                                                                                             
    set (L1 := LX.lx_len s r1).
    set (x2 := swrap32 (is_back s + is_extra s)).
    pose proof (lmemA_upd_length v (mkW s c (irset_next r1 n0)) Mb L1 C HM ltac:(cbn [w_r ir_put irset_next]; lia))
      as K1.
    cbn [wset_s w_s w_c w_r] in K1.
    pose proof (lmemA_upd_back v (mkW (iset_length s L1) c (irset_next r1 n0)) _ x2 C K1
                  ltac:(cbn [w_r ir_put irset_next]; lia)) as K2.
    cbn [wset_s w_s w_c w_r] in K2.
    pose proof (lmemA_upd_was v (mkW (iset_back (iset_length s L1) x2) c (irset_next r1 n0)) _ L1 C K2
                  ltac:(cbn [w_r ir_put irset_next]; lia)) as K3.
    cbn [wset_s w_s w_c w_r] in K3.
    pose proof (lmemA_upd_mode v (mkW (iset_was (iset_back (iset_length s L1) x2) L1) c (irset_next r1 n0)) _ DIST C K3
                  ltac:(cbn [w_r ir_put irset_next]; lia)) as K4.
    cbn [wset_s w_s w_c w_r] in K4.
    set (M4 := wbytes (wbytes (wbytes (wbytes Mb (zw (S + 108)) (Z_to_le_bytes 4 L1)) (zw (S + 7164))
                                      (Z_to_le_bytes 4 x2))
                              (zw (S + 7168)) (Z_to_le_bytes 4 L1))
                      (zw (S + 8)) (Z_to_le_bytes 4 DIST)) in K4.
    pose proof (lmemA_next v (mkW (iset_mode (iset_was (iset_back (iset_length s L1) x2) L1) DIST) c
                                  (irset_next r1 n0))
                  (LX.lx_r s r1) M4 C K4 ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity) ltac:(reflexivity)
                  ltac:(cbn [w_r ir_put irset_next]; lia)) as K5.
    cbn [wset_r w_s w_c w_r] in K5.
    set (M5 := wbytes M4 (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r1))).
    assert (EM : lx_body_mem Mb FA S (I0 + ir_next r1) (ir_hold r1) (is_extra s) (is_length s) (is_back s mod 2 ^ 32)
                 = M5).
    { unfold lx_body_mem, M5, M4, L1, x2, LX.lx_len. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.szwrap32_of_mod32 by lia.
      rewrite (DX.le4_swrap32 (is_back s + is_extra s)).
      replace (BAD + -7) with DIST by (unfold DIST, BAD; reflexivity).
      reflexivity. }
    rewrite EM in Ms2. rewrite ilx_D_eq in Ms2.
    assert (Es4 : LX.lx_s s r1 = iset_mode (iset_was (iset_back (iset_length s L1) x2) L1) DIST) by reflexivity.
    assert (HM5 : LMEMA v (mkW (LX.lx_s s r1) c (LX.lx_r s r1)) M5) by (rewrite Es4; exact K5).
    assert (HX4 : LXA v (mkW (LX.lx_s s r1) c (LX.lx_r s r1))).
    { apply LXA_U. rewrite Es4.
      apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.LX_step0 (iaU v) s c r1 _ c (LX.lx_r s r1) HXu);
        cbn [is_mode iset_mode iset_was iset_back iset_length is_wrap is_wbits is_flags is_havedict is_back ir_in ir_ret
             LX.lx_r irset_bits irset_hold];
        try reflexivity; rewrite ?Hm.
      all: first [ lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.bk_ok] => fail | |- _ => lx_side Xret Xmsg end
                 | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.bk_ok, x2; rewrite DF.swrap32_smallv by lia; unfold LENEXT, DIST;
                   split; intros Hc; [discriminate Hc | lia] | lx_side Xret Xmsg ]. }
    assert (HF4 : LFIXA v R2) by (assert (HL4 : LFIXLA v R2) by (lfk HF); destruct HL4 as (A2 & A8 & A9 & A18 & A21 & A27 & A24 & A3 & A4 & A1); unfold LFIXA; repeat split; first [assumption | exact T15]).
    assert (HV4 : LVARSA v (mkW (LX.lx_s s r1) c (LX.lx_r s r1)) R2).
    { unfold LVARSA. cbn [w_r LX.lx_r ir_next ir_have ir_hold ir_bits ir_left irset_bits irset_hold].
      split; [exact T17|]. split; [exact T23 | exact T5]. }
    assert (C512' : cell s6a_segs M5 (FA + 512) 8 (Z.shiftr (S + 108) 3)) by (subst M5 M4; cwo).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.hold_drop (ir_hold r1) (ir_bits r1) (is_extra s) ltac:(lia) Rhold) as HDr.
    assert (RI4 : RINV NI NO (LX.lx_r s r1)).
    { unfold RINV. cbn [LX.lx_r ir_next ir_have ir_put ir_left ir_in ir_out ir_bits ir_hold irset_bits irset_hold].
      repeat split; lia. }
    assert (HD4 : DF.dist_facts (iaU v) (LX.lx_s s r1) c).
    { unfold LX.lx_s. apply LX.dist_facts_lx; [exact HDD|]. unfold LX.lx_len. lia. }
    destruct (dist_coreA v C RNG FP (LX.lx_s s r1) c (LX.lx_r s r1) R2 M5 ltac:(rewrite Es4; reflexivity) HD4 RI4 HM5
                HX4 HF4 HV4 C512' ltac:(cbn [LX.lx_r ir_next irset_bits irset_hold]; exact N4))
      as (R' & M' & pc' & Ms3 & HPOST & HFR).
    assert (MFN : MFRAMEAN v (ir_put r1) (ir_put r1) Mb M5).
    { subst M5 M4.
      eapply MFRAMEAN_trans; [| mfw]. eapply MFRAMEAN_trans; [| mfw]. eapply MFRAMEAN_trans; [| mfw].
      eapply MFRAMEAN_trans; [| mfw]. mfw. }
    exists R', M', pc'. split; [eapply mstepsF_trans; [exact Ms2 | exact Ms3]|].
    split.
    - apply (arm_postA_chainD v (mkW s c r1) (mkW (LX.lx_s s r1) c (LX.lx_r s r1)) Mb M5 _ R' M' pc' HPOST);
        [cbn [w_s]; rewrite Es4; split; [reflexivity | split; reflexivity] |].
      cbn [w_r LX.lx_r ir_put irset_bits irset_hold]. exact (MFRAMEAN_of v _ _ _ _ MFN).
    - apply (res_frameN_chain v (mkW s c r1) (mkW (LX.lx_s s r1) c (LX.lx_r s r1)) Mb M5 _ M' HFR).
      cbn [w_r LX.lx_r ir_put irset_bits irset_hold]. exact MFN.
  Qed.

                                                                                                           
  Lemma lx_nzA : forall s c r Rb Mb,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LENEXT -> LX.lenext_facts (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.iaU v) s c -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.RINV NI NO r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_extra s <> 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXLA v Rb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LVARSA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Rb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 (Z.shiftr (S + 108) 3) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_extra s) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r ->
    exists R' M' pc', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lx1a.ilx_X) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_LENEXT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r)) R' M' pc'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.res_frameN v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_LENEXT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r)) M'.
  Proof using C FP.
    intros s c r Rb Mb Hm HD RI E0 HM HX HF HV C512 G13 N4.
    pose proof HD as (Hlen3 & Hex & Hle & HDD).
    pose proof HDD as (Hsane & Hlen & Hback & Hwh & Hwn & Hwl & Hws & Hwb & CI & _).
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.cv_NI (iaU v)) with NI in CI. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.cv_NO (iaU v)) with NO in CI.
    rewrite Z.shiftl_1_l in Hle.
    lx_open HM Mb. lx_open_b HM Mb DS6 DZS DZF6 DSF.
    let hide H := (let T := type of H in change (mhd T) in H) in hide Hws.
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F3 & F4 & F1).
    pose proof HV as (V17 & V23 & V5). cbn [w_r] in V17, V23, V5.
    pose proof RI as RI0. pose proof CI as CI0.
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.open_rinv RI0. OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.open_cinv CI0.
    assert (Hput : 0 <= ir_put r <= NO) by lia.
    pose proof (la_nextc _ _ _ HM) as C536. cbn [w_r] in C536.
    assert (Hex1 : 1 <= is_extra s <= 15) by lia.
    assert (P2e : 0 < 2 ^ is_extra s <= 2 ^ 15) by (split; [apply Z.pow_pos_nonneg; lia | apply Z.pow_le_mono_r; lia]).
    assert (Hnx64 : 0 <= I0 + ir_next r < 2 ^ 64) by lia.
    destruct (Z_le_gt_dec (is_extra s) (ir_bits r)) as [GE|LT].
    -                            
      assert (HN : NEEDBITS (is_extra s) (mkW s c r) = ARun tt (mkW s c r))
        by (unfold NEEDBITS; apply needbits_k_done; cbn [w_r]; exact GE).
      iv16; rewrite (LX.arm_LENEXT_run s c r c r ltac:(lia) ltac:(lia) ltac:(lia) HN ltac:(lia) Rhold).
                                                                       
      pose proof (ilx_skip Mb Rb FA (I0 + ir_next r) (ir_have r) (ir_bits r) (is_extra s) RNG) as W. lxfeed W.
      destruct W as (R1 & Ms1 & K14 & K12 & K15 & Kfr).
      destruct (lx_finA s c r R1 Mb Hm HD RI E0 GE (LMEMAN_of v _ _ HM) HX ltac:(lfk HF) C512 K14 K12 K15
                  ltac:(iaA_keepr; exact G13) ltac:(iaA_keepr; exact V23) N4)
        as (R' & M' & pc' & Ms2 & HPOST & HFR).
      exists R', M', pc'. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2] | split; [exact HPOST | exact HFR]].
    -                    
      pose proof (ilx_head Mb Rb FA (I0 + ir_next r) (ir_have r) (ir_bits r) (is_extra s) RNG) as W. lxfeed W.
      destruct W as (R1 & Ms1 & Q11 & Q5 & Q16 & Q15 & Q12 & Q17 & Q28 & Q7 & Qfr).
      assert (C264 : cell s6a_segs Mb (FA + 264) 8 (ir_ret r mod 2 ^ 64)).
      { apply (cell_mod s6a_segs Mb _ 8 (ir_ret r)); [exact (la_retc _ _ _ HM) |].
        change (8 * Z.of_nat 8) with 64. apply Z.mod_mod. lia. }
      assert (Hret : 0 <= ir_ret r mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
      destruct (Z.eq_dec (ir_have r) 0) as [H0|H0].
      +                                                                         
        assert (HN : NEEDBITS (is_extra s) (mkW s c r) = ALeave (mkW s c r))
          by (unfold NEEDBITS; exact (nb_leave 7 (is_extra s) (mkW s c r) ltac:(cbn [w_r]; lia) H0)).
        iv16; rewrite (LX.arm_LENEXT_leave s c r _ E0 HN).
        assert (Q12' : getr R1 12 = zw 0) by (rewrite Q12, H0; reflexivity).
        assert (Hnx : 0 <= I0 + ir_next r /\ I0 + ir_next r + ir_have r < 2 ^ 63) by lia.
                                                                              
        pose proof (ilx_dry Mb R1 FA ZP (I0 + ir_next r) (ir_bits r) (ir_have r) (ir_ret r mod 2 ^ 64) RNG) as W.
        lxfeed W.
        destruct W as (R2 & Ms2 & D5 & D17 & D26 & Dfr).
        unfold lx_dry_mem in Ms2.
        replace (I0 + ir_next r + ir_have r) with (I0 + ir_next r) in Ms2 by lia.
        pose proof (lmemA_next v (mkW s c r) r Mb C HM eq_refl eq_refl eq_refl eq_refl Hput) as K1.
        cbn [wset_r w_s w_c w_r] in K1.
        set (M2 := wbytes Mb (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r))) in *.
        assert (MFN : MFRAMEAN v (ir_put r) (ir_put r) Mb M2) by (subst M2; mfw).
        destruct (de_leaveA v s c r r R2 Mb M2 K1 HX ltac:(lfk HF)
                    ltac:(unfold LVARSA; cbn [w_r];
                          split; [rewrite D17, H0; reflexivity|];
                          split; [iaA_keepr; exact V23|];
                          rewrite D5, H0, Z.mul_0_r, Z.add_0_r; reflexivity)
                    ltac:(rewrite D26; apply zw_neg_mod) eq_refl MFN)
          as (HPOST & HFR).
        exists R2, M2, pca_leave. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2] | split; [exact HPOST | exact HFR]].
      +                     
        specialize (Zi ltac:(lia)).
        pose proof (ia_fpI4 v RNG FP C ltac:(lia)) as FpI. pose proof (ia_fpIs4 v RNG FP C ltac:(lia)) as FpIs.
        pose proof (la_in _ _ _ HM (ir_next r) ltac:(lia)) as Cb0. cbn [w_c] in Cb0.
        replace (I0 + 1 * ir_next r) with (I0 + ir_next r) in Cb0 by lia.
        assert (RG : RGA v (mkW s c r)).
        { unfold RGA. cbv zeta. cbn [w_r w_c]. refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ Cinb))))))); lia. }
        destruct (RGA_pull1 v C (mkW s c r) RG ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia))
          as (RG1 & Ehold & Ebits & Ehave & Enext & Hbyte).
        cbn [w_r w_c] in Ehold, Ebits, Ehave, Enext, Hbyte.
        set (r1 := w_r (pull1 (mkW s c r))) in *.
        assert (Ep : pull1 (mkW s c r) = mkW s c r1) by reflexivity.
        rewrite Ep in RG1.
        pose proof RG1 as (Gn1 & Ghv1 & Gnh1 & Gb1 & Gh1 & _). cbn [w_r w_c] in Gn1, Ghv1, Gnh1, Gb1, Gh1.
        assert (RI1 : RINV NI NO r1) by (exact (rinv_pull1 v (mkW s c r) RI ltac:(rewrite Ep; exact RG1))).
        assert (HMN1 : LMEMAN v (mkW s c r1) Mb)
          by (exact (lmemAN_of_rset v s c r r1 Mb HM eq_refl eq_refl eq_refl eq_refl)).
        assert (HX1 : LXA v (mkW s c r1)) by (exact (LXA_rset v (mkW s c r) r1 HX eq_refl eq_refl eq_refl eq_refl)).
        destruct (Z_lt_le_dec (ir_bits r + 8) (is_extra s)) as [B8|B8].
        *                       
                                                                                 
          pose proof (ilx_step_h Mb R1 (I0 + ir_next r) (ir_hold r) (ir_bits r) (ir_have r) (is_extra s)
                        (arr_get (ic_input c) (ir_next r)) I0 NI RNG) as W. lxfeed W.
          destruct W as (R2 & Ms2 & S11 & S5 & S14 & S16 & S15 & S12 & S23 & Sfr).
          destruct (Z.eq_dec (ir_have r1) 0) as [H1|H1].
          --                                      
             assert (HN : NEEDBITS (is_extra s) (mkW s c r) = ALeave (mkW s c r1)).
             { unfold NEEDBITS.
               rewrite (needbits_k_pull 7 (is_extra s) (mkW s c r) ltac:(cbn [w_r]; lia)
                          ltac:(cbn [w_r]; lia)), Ep.
               exact (nb_leave 6 (is_extra s) (mkW s c r1) ltac:(cbn [w_r]; lia) H1). }
             iv16; rewrite (LX.arm_LENEXT_leave s c r _ E0 HN).
             assert (S12' : getr R2 12 = zw 0) by (rewrite S12; f_equal; lia).
             assert (Hnx : 0 <= I0 + ir_next r /\ I0 + ir_next r + ir_have r < 2 ^ 63) by lia.
             pose proof (ilx_dry Mb R2 FA ZP (I0 + ir_next r) (ir_bits r) (ir_have r) (ir_ret r mod 2 ^ 64) RNG) as W.
             lxfeed W.
             destruct W as (R3 & Ms3 & D5 & D17 & D26 & Dfr).
             unfold lx_dry_mem in Ms3.
             replace (I0 + ir_next r + ir_have r) with (I0 + ir_next r1) in Ms3 by lia.
             pose proof (lmemA_next v (mkW s c r) r1 Mb C HM eq_refl eq_refl eq_refl eq_refl Hput) as K1.
             cbn [wset_r w_s w_c w_r] in K1.
             set (M2 := wbytes Mb (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r1))) in *.
             assert (MFN : MFRAMEAN v (ir_put r) (ir_put r) Mb M2) by (subst M2; mfw).
             destruct (de_leaveA v s c r r1 R3 Mb M2 K1 HX1 ltac:(lfk HF)
                         ltac:(unfold LVARSA; cbn [w_r];
                               split; [rewrite D17, H1; reflexivity|];
                               split; [iaA_keepr; rewrite S23, Ehold; reflexivity|];
                               rewrite D5, Ebits; f_equal; lia)
                         ltac:(rewrite D26; apply zw_neg_mod) eq_refl MFN)
               as (HPOST & HFR).
             exists R3, M2, pca_leave.
             split; [eapply mstepsF_trans; [exact Ms1 | eapply mstepsF_trans; [exact Ms2 | exact Ms3]]|].
             split; [exact HPOST | exact HFR].
          --                                     
             pose proof (la_in _ _ _ HM (ir_next r + 1) ltac:(lia)) as Cb1. cbn [w_c] in Cb1.
             replace (I0 + 1 * (ir_next r + 1)) with (I0 + ir_next r1) in Cb1 by lia.
             rewrite <- Enext in Cb1.
             destruct (RGA_pull1 v C (mkW s c r1) RG1 ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia))
               as (RG2 & Ehold2 & Ebits2 & Ehave2 & Enext2 & Hbyte2).
             cbn [w_r w_c] in Ehold2, Ebits2, Ehave2, Enext2, Hbyte2.
             set (r2 := w_r (pull1 (mkW s c r1))) in *.
             assert (Ep2 : pull1 (mkW s c r1) = mkW s c r2) by reflexivity.
             rewrite Ep2 in RG2.
             assert (S11' : getr R2 11 = zw (I0 + ir_next r1)) by (rewrite S11, Enext; f_equal; lia).
             assert (S5' : getr R2 5 = zw (I0 + ir_next r1)) by (rewrite S5, Enext; f_equal; lia).
             assert (S16' : getr R2 16 = zw (ir_bits r1)) by (rewrite S16, Ebits; reflexivity).
             assert (S15' : getr R2 15 = zw (ir_bits r1)) by (rewrite S15, Ebits; reflexivity).
             assert (S12' : getr R2 12 = zw (ir_have r1)) by (rewrite S12, Ehave; reflexivity).
             assert (S23' : getr R2 23 = zw (ir_hold r1)) by (rewrite S23, Ehold; reflexivity).
             pose proof (ilx_step_e Mb R2 (I0 + ir_next r1) (ir_hold r1) (ir_bits r1) (ir_have r1) (is_extra s)
                           (arr_get (ic_input c) (ir_next r1)) I0 NI RNG) as W. lxfeed W.
             destruct W as (R3 & Ms3 & T11 & T5 & T14 & T16 & T15 & T12 & T23 & Tfr).
             assert (RI2 : RINV NI NO r2) by (exact (rinv_pull1 v (mkW s c r1) RI1 ltac:(rewrite Ep2; exact RG2))).
             assert (HN : NEEDBITS (is_extra s) (mkW s c r) = ARun tt (mkW s c r2)).
             { unfold NEEDBITS.
               rewrite (needbits_k_pull 7 (is_extra s) (mkW s c r) ltac:(cbn [w_r]; lia)
                          ltac:(cbn [w_r]; lia)), Ep.
               rewrite <- Ep2.
               apply (nb_pull 6 (is_extra s) (mkW s c r1)); cbn [w_r];
                 [lia | exact H1 | rewrite Ep2; cbn [w_r]; lia]. }
             pose proof RG2 as (_ & _ & _ & Gb2 & Gh2 & _). cbn [w_r] in Gb2, Gh2.
             iv16; rewrite (LX.arm_LENEXT_run s c r c r2 ltac:(lia) ltac:(lia) ltac:(lia) HN ltac:(lia) Gh2).
             destruct (lx_finA s c r2 R3 Mb Hm HD RI2 E0 ltac:(lia)
                         (lmemAN_of_rset v s c r r2 Mb HM eq_refl eq_refl eq_refl eq_refl)
                         (LXA_rset v (mkW s c r) r2 HX eq_refl eq_refl eq_refl eq_refl)
                         ltac:(lfk HF) C512
                         ltac:(rewrite T14, Enext2; f_equal; lia) ltac:(rewrite T12, Ehave2; reflexivity)
                         ltac:(rewrite T15, Ebits2; reflexivity)
                         ltac:(iaA_keepr; exact G13) ltac:(rewrite T23, Ehold2; reflexivity) ltac:(lia))
               as (R' & M' & pc' & Ms4 & HPOST & HFR).
             exists R', M', pc'.
             split; [eapply mstepsF_trans; [exact Ms1 | eapply mstepsF_trans; [exact Ms2 |
                       eapply mstepsF_trans; [exact Ms3 | exact Ms4]]]|].
             split.
             ++ apply (arm_postA_chainD v (mkW s c r) (mkW s c r2) Mb Mb _ R' M' pc' HPOST);
                  [exact (same_blocksA_refl s) | exact (MFRAMEA_refl v _ Mb)].
             ++ exact (res_frameN_chain v (mkW s c r) (mkW s c r2) Mb Mb _ M' HFR (MFRAMEAN_refl v _ Mb)).
        *                                         
          pose proof (ilx_step_e Mb R1 (I0 + ir_next r) (ir_hold r) (ir_bits r) (ir_have r) (is_extra s)
                        (arr_get (ic_input c) (ir_next r)) I0 NI RNG) as W. lxfeed W.
          destruct W as (R2 & Ms2 & S11 & S5 & S14 & S16 & S15 & S12 & S23 & Sfr).
          assert (HN : NEEDBITS (is_extra s) (mkW s c r) = ARun tt (mkW s c r1)).
          { unfold NEEDBITS. rewrite <- Ep.
            apply (nb_pull 7 (is_extra s) (mkW s c r)); cbn [w_r]; [lia | exact H0 | rewrite Ep; cbn [w_r]; lia]. }
          iv16; rewrite (LX.arm_LENEXT_run s c r c r1 ltac:(lia) ltac:(lia) ltac:(lia) HN ltac:(lia) Gh1).
          destruct (lx_finA s c r1 R2 Mb Hm HD RI1 E0 ltac:(lia) HMN1 HX1 ltac:(lfk HF) C512
                      ltac:(rewrite S14, Enext; f_equal; lia) ltac:(rewrite S12, Ehave; reflexivity)
                      ltac:(rewrite S15, Ebits; reflexivity)
                      ltac:(iaA_keepr; exact G13) ltac:(rewrite S23, Ehold; reflexivity) ltac:(lia))
            as (R' & M' & pc' & Ms3 & HPOST & HFR).
          exists R', M', pc'.
          split; [eapply mstepsF_trans; [exact Ms1 | eapply mstepsF_trans; [exact Ms2 | exact Ms3]]|].
          split.
          -- apply (arm_postA_chainD v (mkW s c r) (mkW s c r1) Mb Mb _ R' M' pc' HPOST);
               [exact (same_blocksA_refl s) | exact (MFRAMEA_refl v _ Mb)].
          -- exact (res_frameN_chain v (mkW s c r) (mkW s c r1) Mb Mb _ M' HFR (MFRAMEAN_refl v _ Mb)).
  Qed.

                                                                                                                  
  Lemma lx_ztailA : forall s c r Rb Mb,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LENEXT -> LX.lenext_facts (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.iaU v) s c -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.RINV NI NO r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_extra s = 0 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v Rb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LVARSA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Rb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 (Z.shiftr (S + 108) 3) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r ->
    exists R' M' pc', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Lx1a.ilx_Z) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_LENEXT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r)) R' M' pc'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.res_frameN v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_LENEXT OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r)) M'.
  Proof using C FP.
    intros s c r Rb Mb Hm HD RI E0 HM HX HF HV C512 N4.
    iv16; rewrite (LX.arm_LENEXT_zero s c r E0).
    pose proof HD as (Hlen3 & Hex & Hle & HDD).
    pose proof HDD as (Hsane & Hlen & Hback & Hwh & Hwn & Hwl & Hws & Hwb & CI & _).
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.cv_NI (iaU v)) with NI in CI. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.cv_NO (iaU v)) with NO in CI.
    lx_open HM Mb. lx_open_b HM Mb DS6 DZS DZF6 DSF.
    let hide H := (let T := type of H in change (mhd T) in H) in hide Hws.
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
    pose proof HV as (V17 & V23 & V5). cbn [w_r] in V17, V23, V5.
    pose proof RI as RI0. pose proof CI as CI0.
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.open_rinv RI0. OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.open_cinv CI0.
    assert (Hput : 0 <= ir_put r <= NO) by lia.
    pose proof (la_nextc _ _ _ HM) as C536. cbn [w_r] in C536.
    pose proof (la_sc _ _ _ HM) as Msc. cbn [w_s] in Msc.
    pose proof (isl_length s6a_segs IA_LENFIX IA_DISTFIX Mb S _ _ Msc) as CL. cbn [iset_head is_length] in CL.
    assert (Hnx64 : 0 <= I0 + ir_next r < 2 ^ 64) by lia.
    pose proof (proj1 (LXA_U v _) HX) as HXu.
    pose proof HXu as X5. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.LX in X5. cbn [w_s w_c w_r] in X5.
    destruct X5 as (_ & _ & _ & _ & _ & Xret & Xmsg & _ & Xbk & _).
    assert (Hbk : 0 <= is_back s <= 64) by (destruct Xbk as [XL _]; exact (XL Hm)).
                                                                  
    pose proof (ilx_ztail Mb Rb FA S (I0 + ir_next r) (ir_have r) (is_length s) RNG) as W. lxfeed W.
    destruct W as (R1 & Ms1 & Z17 & Zfr).
    unfold lx_ztail_mem in Ms1. replace (BAD + -7) with DIST in Ms1 by (unfold DIST, BAD; reflexivity).
    rewrite ilx_D_eq in Ms1.
    pose proof (lmemA_upd_was v (mkW s c r) Mb (is_length s) C HM Hput) as K1.
    cbn [wset_s w_s w_c w_r] in K1.
    pose proof (lmemA_upd_mode v (mkW (iset_was s (is_length s)) c r) _ DIST C K1 Hput) as K2.
    cbn [wset_s w_s w_c w_r] in K2.
    set (s2 := iset_mode (iset_was s (is_length s)) DIST) in *.
    pose proof (lmemA_next v (mkW s2 c r) r _ C K2 eq_refl eq_refl eq_refl eq_refl Hput) as K3.
    cbn [wset_r w_s w_c w_r] in K3.
    set (M2 := wbytes (wbytes (wbytes Mb (zw (S + 7168)) (Z_to_le_bytes 4 (is_length s))) (zw (S + 8))
                              (Z_to_le_bytes 4 DIST))
                      (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r))) in *.
    assert (HX2 : LXA v (mkW s2 c r)).
    { apply LXA_U. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.LX_step0 (iaU v) s c r _ c r HXu); subst s2;
        cbn [is_mode iset_mode iset_was is_wrap is_wbits is_flags is_havedict is_back ir_in ir_ret];
        try reflexivity; rewrite ?Hm.
      all: first [ lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.bk_ok] => fail | |- _ => lx_side Xret Xmsg end
                 | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.bk_ok, LENEXT, DIST; split; intros Hc; [discriminate Hc | lia] | lx_side Xret Xmsg ]. }
    assert (HF2 : LFIXA v R1) by (unfold LFIXA; rewrite !Zfr by reflexivity; exact HF).
    assert (HV2 : LVARSA v (mkW s2 c r) R1).
    { unfold LVARSA. cbn [w_r]. split; [exact Z17|].
      split; [rewrite Zfr by reflexivity; exact V23 | rewrite Zfr by reflexivity; exact V5]. }
    assert (C512' : cell s6a_segs M2 (FA + 512) 8 (Z.shiftr (S + 108) 3)) by (subst M2; cwo).
    assert (HD2 : DF.dist_facts (iaU v) s2 c) by (subst s2; exact (LX.dist_facts_lz (iaU v) s c (is_length s) HDD)).
    destruct (dist_coreA v C RNG FP s2 c r R1 M2 eq_refl HD2 RI K3 HX2 HF2 HV2 C512' N4)
      as (R' & M' & pc' & Ms2 & HPOST & HFR).
    assert (MFN : MFRAMEAN v (ir_put r) (ir_put r) Mb M2).
    { subst M2. eapply MFRAMEAN_trans; [| mfw]. eapply MFRAMEAN_trans; [| mfw]. mfw. }
    exists R', M', pc'. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|].
    split.
    - apply (arm_postA_chainD v (mkW s c r) (mkW s2 c r) Mb M2 _ R' M' pc' HPOST);
        [subst s2; split; [reflexivity | split; reflexivity] | exact (MFRAMEAN_of v _ _ _ _ MFN)].
    - exact (res_frameN_chain v (mkW s c r) (mkW s2 c r) Mb M2 _ M' HFR MFN).
  Qed.
End LxA.

                                   
Theorem lenext_nzA_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenXa.lenext_nzA.
Proof.
  intros v RNG s c r Rb Mb C FP Hm HD RI E0 HL G13 N4.
  destruct HL as (HM & HX & HF & HV & C512).
  exact (lx_nzA v C RNG FP s c r Rb Mb Hm HD RI E0 HM HX (LFIXLA_of v Rb HF) HV C512 G13 N4).
Qed.

Theorem lenext_ztailA_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenXa.lenext_ztailA.
Proof.
  intros v RNG s c r Rb Mb C FP Hm HD RI E0 HL N4.
  destruct HL as (HM & HX & HF & HV & C512).
  exact (lx_ztailA v C RNG FP s c r Rb Mb Hm HD RI E0 HM HX HF HV C512 N4).
Qed.

              
Theorem lenext_armA_L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenWa.arm_stmtA_LN OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LENEXT.
Proof.
  intros v RNG w Rb Mb NPw C FP Hm HE HP. pose proof (NPw : 0 <= ir_next (w_r w)) as N4.
  destruct w as [s c r]. cbn [w_s] in Hm. cbn [w_r] in N4.
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.dispatch_eq. cbn [w_s]. rewrite Hm.
  change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.arm_for ivar_16 (ca_flush v) LENEXT) with (arm_LENEXT ivar_16).
  pose proof (LX.lenext_facts_of_pinv (iaU v) s c r Hm HP) as HD.
  pose proof HP as HP0. OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.open_pinv HP0.
  destruct HE as (HM & HX & HF & HV & C512).
  pose proof (ia_lay v C) as (HFA & HFAa & HFsp & HS & HSa & S47 & DS6 & AmF6 & AmS & HZ & HZa & Z47 & DZS & DZF6
                              & AmZ & HI0 & I47 & HNI & AmI).
  assert (AmF : LayoutA.amem_rng (fa_ofA (ca_sp v)) 544) by (unfold LayoutA.amem_rng, SHB in *; lia).
  assert (DSF : ca_S v + 7176 <= fa_ofA (ca_sp v) \/ fa_ofA (ca_sp v) + 544 <= ca_S v) by lia.
  assert (Rf : rng RNG (fa_ofA (ca_sp v)) 544)
    by (apply (rng_sub RNG (fa_ofA (ca_sp v)) 672); [exact (ia_fpF v RNG FP C) | lia | lia]).
  pose proof (ia_fpS v RNG FP) as Rs. pose proof (ia_fpSs v RNG FP C) as Rsh.
  pose proof (la_sh _ _ _ HM) as (ZS & _).
  pose proof (ia_fs v _ _ 168 _ HM ltac:(unfold ia_fslots; ia_inl)) as C168.
  pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
  pose proof HD as (_ & Hex & _).
  assert (Hex31 : 0 <= is_extra s < 2 ^ 31) by lia.
  pose proof (la_sc _ _ _ HM) as Msc. cbn [w_s] in Msc.
  pose proof (isl_extra s6a_segs IA_LENFIX IA_DISTFIX Mb (ca_S v) _ _ Msc) as CEX. cbn [iset_head is_extra] in CEX.
                                                         
  pose proof (ilx_entry Mb Rb (fa_ofA (ca_sp v)) (ca_S v) (is_extra s) RNG) as W. lxfeed W.
  destruct (Z.eq_dec (is_extra s) 0) as [E0|E0].
  - destruct (W false E0) as (R1 & Ms1 & G13 & Gfr).
    destruct (lx_ztailA v C RNG FP s c r R1 Mb Hm HD RI E0 HM HX
                ltac:(unfold LFIXA; rewrite !Gfr by reflexivity; exact HF)
                ltac:(unfold LVARSA; cbn [w_r]; rewrite !Gfr by reflexivity; exact HV) C512 N4)
      as (R' & M' & pc' & Ms2 & HPOST & HFR).
    exists R', M', pc'. split; [| split; [exact HPOST | exact HFR]].
    rewrite <- ilx_A_eq. eapply mstepsF_trans; [exact Ms1 | exact Ms2].
  - destruct (W true E0) as (R1 & Ms1 & G13 & Gfr).
    destruct (lx_nzA v C RNG FP s c r R1 Mb Hm HD RI E0 HM HX
                (LFIXLA_of v R1 ltac:(unfold LFIXA; rewrite !Gfr by reflexivity; exact HF))
                ltac:(unfold LVARSA; cbn [w_r]; rewrite !Gfr by reflexivity; exact HV) C512 G13 N4)
      as (R' & M' & pc' & Ms2 & HPOST & HFR).
    exists R', M', pc'. split; [| split; [exact HPOST | exact HFR]].
    rewrite <- ilx_A_eq. eapply mstepsF_trans; [exact Ms1 | exact Ms2].
Qed.

Theorem lenext_armA_N : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmN6a.arm_stmtAN OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LENEXT.
Proof. exact (arm_stmtAN_of_LN LENEXT lenext_armA_L). Qed.
Theorem lenext_armA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_stmtA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LENEXT.
Proof. exact (InflArmN6a.arm_stmtA_of_N LENEXT lenext_armA_N). Qed.
End FXG.
