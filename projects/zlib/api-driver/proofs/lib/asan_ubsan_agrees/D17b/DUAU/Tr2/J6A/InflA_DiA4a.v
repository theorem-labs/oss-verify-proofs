                                                                                                                   
                                                                                                                                                                                                                 
                                                                                                                   
                        
                                                                                                                                                                                                                 
                                                                                                                  
                                                                                                          
                                                                                                                  
                                                                                            
                                                                                                           
                             
                                                                                                       
                                                                                                               
                                                                                                                
                                                                                            
                                           
                                                                                                                    
                                                                                                                
                                                                                             
                                                                                                                
                                                                                                                  
                                                                                                               
                                                                                                              
                                                                                                                 
                                                                                                                
                                                                                                                   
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbA_LenSym2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflCtx6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflArmLib6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflNeed6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflDec6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_Dist3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_Dist6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflCallC.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflOpen6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflTab6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflTab6b. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenWa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_ClR1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_DeA1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Di1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Di2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_DiA1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_DiA2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_DiA3a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6A Require Import IvA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflArmN6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_ClR8a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Abbreviation pull1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflNeed6.pull1.

                                                                                                            
                             
Local Ltac feed W tac :=
  repeat (let T := type of W in
          lazymatch T with
          | ?A -> ?B =>
              let HA := fresh "HA" in
              assert (HA : A) by (first [tac | idtac "FEED-LEFT" A; fail 1]);
              specialize (W HA); clear HA
          end).
Local Ltac sd :=
  first [ eassumption | lia | apply Z.mod_pos_bound; lia ].
Local Ltac fsl FS := apply FS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots; cbn [In]; repeat (first [left; reflexivity | right]).
Local Ltac mfw := apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.MFRAMEAN_w; [lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia |
                  let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes in Hy;
                  cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy; lia].
                                     
Local Ltac cwo :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes _ _ _) _ _ _ =>
      apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_other; [cwo | lia | lia | lia | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia
                              | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; lia]
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell _ _ _ _ _ => eassumption
  end.

                                                    
Lemma term_dists_op16 : forall m e, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.term_ok OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DISTS m e = true -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.is_linkop (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op e) = false -> 16 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op e.
Proof.
  intros m e T NL. apply is_linkop_false in NL. pose proof (code_op_range e) as Ro.
  destruct (Z.eq_dec (code_op e) 0) as [E0|E0]; [|lia].
  exfalso. unfold term_ok in T. cbv beta iota zeta in T. rewrite E0 in T.
  apply andb_prop in T as [_ T]. apply orb_prop in T as [T|T]; cbn in T; [discriminate T|].
  apply andb_prop in T as [T _]. apply andb_prop in T as [T _]. discriminate T.
Qed.

                                                      
Lemma term_ok_15 : forall ty m e, m <= 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.term_ok ty m e = true -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.term_ok ty 15 e = true.
Proof.
  intros ty m e Hm T. unfold term_ok in *. cbv beta zeta in *.
  apply andb_prop in T as [T1 T2]. apply andb_prop in T1 as [T1a T1b].
  rewrite T1a, T2. apply Z.leb_le in T1b. rewrite (proj2 (Z.leb_le _ _)) by lia. reflexivity.
Qed.

Section DCore.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).

                                                                                                                 
                                                                                                                 
  Definition dist4_MI (s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall) (r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (lc : Z) (Mb : word -> option byte)
      (r2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (M2 : word -> option byte) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r2) M2 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M2 (FA + 320) 8 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val lc)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M2 (FA + 512) 8 (Z.shiftr (S + 108) 3)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.MFRAMEAN v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r) Mb M2.

  Lemma dist_coreA : forall s c r Rb Mb,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DIST -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist3.dist_facts (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.iaU v) s c -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.RINV NI NO r ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v Rb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LVARSA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Rb ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb (FA + 512) 8 (Z.shiftr (S + 108) 3) ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r ->
    exists R' M' pc', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DIST)) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_DIST OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r)) R' M' pc'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.res_frameN v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_DIST OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r)) M'.
  Proof using C FP.
    intros s c r Rb Mb Hm HD RI HM HX HF HV C512 N4.
    pose proof HD as HD0.
    destruct HD0 as (Hsane & Hlen & Hback & Hwh & Hwn & Hwl & Hws & Hwb & CI & (extD & TD & HextD) & Hdofs).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.cv_NI OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.cv_NO OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.cv_WN iaU] in CI, Hwl, Hws, Hwb.
    pose proof RI as (R1' & R2' & R3' & R4' & R5' & R6' & R7' & R8' & R9' & R10' & R11').
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_am v C) as (_ & _ & _ & _ & _ & Am_I & _).
    assert (HI47 : I0 + NI <= 2 ^ 47) by (clear - Am_I; unfold amem_rng, SHB, HIGHMEM_LO in Am_I; lia).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). try unfold IA_SAVE in Fa1, Fa2.
    pose proof (ia_open v RNG (mkW s c r) Mb C FP HM) as OP.
    destruct OP as [[FA0 FA1] [S0 S1] ZPb DSF _ _ AmF AmS AmZ ZS ZZ FS WW Rf Rs Rsh Rz Rzsh].
    pose proof (tab_ok_root _ _ _ _ TD) as (Rt1 & Rt2 & Rt3).
    assert (Hn0 : 0 < cext (is_distcode s))
      by (pose proof (Z.pow_pos_nonneg 2 (is_distbits s) ltac:(lia) ltac:(lia)); lia).
    pose proof (ctab6a_cells v (mkW s c r) Mb (is_distcode s) HM Hdofs) as TAB. cbn [w_s] in TAB.
    pose proof (ia_tab_sh v C RNG (mkW s c r) Mb (is_distcode s) FP HM Hdofs Hn0)
      as (A0 & An & AmA & ZA & RA & RAsh & DAF & DAB).
    assert (TABc : cells s6a_segs Mb (ctab6a v (is_distcode s)) 4 4 (cext (is_distcode s))
                     (code_at s (is_distcode s))) by (intros i Hi; rewrite code_at_cat; exact (TAB i Hi)).
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
    pose proof HV as (V17 & V23 & V5). cbn [w_r] in V17, V23, V5.
    pose proof HX as (HXw & HXb & HXl & HXf & HXi & HXr & HXm & HXh & HXk & HXg).
    cbn [w_s w_r w_c] in HXk, HXr. unfold bk_okA in HXk. destruct HXk as (_ & HBK). specialize (HBK Hm).
                                                                                               
    clear HXw HXb HXl HXf HXi HXm HXh HXg.
    assert (Hput : 0 <= ir_put r <= NO) by lia.
    assert (HNI0 : 0 < NI) by lia.
    assert (HI0 : 0 < I0 /\ I0 + NI <= 2 ^ 47) by lia.
    assert (HZ : 0 < ZP < 2 ^ 47) by lia.
    assert (W536 : forall x : word, FA + 536 <= bv_unsigned x < FA + 544 -> Mb x <> None)
      by (intros x Hx; apply WW; left; lia).
    assert (W320 : forall x : word, FA + 320 <= bv_unsigned x < FA + 328 -> Mb x <> None)
      by (intros x Hx; apply WW; left; lia).
    pose proof (fa_in v RNG FP) as RIn.
    assert (RIsh : 0 < NI -> rng RNG (shadow_of I0) (Z.of_nat (nshz I0 NI)))
      by (intros H4; apply (fa_sh v RNG FP); right; left; split; [reflexivity | exact H4]).
    pose proof (dist1A v C RNG FP s c r Rb Mb Hm HD RI HM HX HF HV N4) as D1.
    iv16; rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist6.InflA_Dist5.arm_DIST_dec1 s c r).
    destruct (DECODE1 (is_distcode s) (is_distbits s) (mkW s c r)) as [lc w1 | w1 | rc w1]; [| | contradiction].
    2: {                                           
      destruct D1 as (R1 & Ms1 & LP & Ep).
      exists R1, (di_dry_mem Mb FA (I0 + ir_next r) (ir_have r)), pca_leave. split; [exact Ms1|].
      assert (MF0 : MFRAMEAN v (ir_put r) (ir_put r) Mb (di_dry_mem Mb FA (I0 + ir_next r) (ir_have r)))
        by (unfold di_dry_mem; mfw).
      split.
      - cbn [arm_postA]. split; [reflexivity|]. split; [exact LP|]. rewrite Ep. exact (MFRAMEAN_of v _ _ _ _ MF0).
      - cbn [res_frameN]. rewrite Ep. exact MF0. }
    destruct D1 as (r1 & R1 & -> & Ms1 & DR & Elc & Hcb & RI1 & S5 & T5 & N41).
    destruct DR as (Q7 & Q11 & Q30 & Q5 & Q6 & Q17 & Q14 & Q23 & Q29 & Q12 & Q28 & Q15 & Q16 & Q31 & Qf).
    pose proof S5 as (S5a & S5b & S5c & S5d & S5e).
    pose proof RI1 as (W1 & W2 & W3 & W4 & W5 & W6 & W7 & W8 & W9 & W10 & W11).
    assert (Hh64 : 0 <= ir_hold r1 < 2 ^ 64)
      by (split; [lia|]; apply (Z.lt_le_trans _ (2 ^ ir_bits r1)); [lia | apply Z.pow_le_mono_r; lia]).
    set (idx := BITSv (ir_hold r1) (is_distbits s)) in *.
    assert (Hidx : 0 <= idx < 2 ^ is_distbits s) by (subst idx; apply BITSv_bound; lia).
    pose proof (code_bits_range lc) as Rbl. pose proof (code_op_range lc) as Rol. pose proof (code_val_range lc) as Rvl.
    assert (HX1 : LXA v (mkW s c r1)) by exact (LXA_rset v (mkW s c r) r1 HX S5c S5e S5d S5b).
    assert (G9 : getr R1 9 = zw FA) by (rewrite Qf by reflexivity; exact F9).
    assert (G21 : getr R1 21 = zw SHB) by (rewrite Qf by reflexivity; exact F21).
    pose proof (tab_root_entry DISTS _ _ _ idx TD Hidx) as (Bb & _ & Bext & ENT).
    rewrite <- code_at_cat in Bb, ENT. rewrite <- Elc in Bb, ENT.
    assert (Hi : 0 <= idx < cext (is_distcode s)) by lia.
    assert (Hnp : 0 <= I0 + ir_next r1 <= 2 ^ 47) by lia.
    assert (Hput1 : 0 <= ir_put r1 <= NO) by lia.
    destruct ENT as [(NL & TM) | (Lop & Lb & Lv & Lx & SUB)].
    -                         
      assert (Hop16 : 16 <= code_op lc) by exact (term_dists_op16 _ _ TM NL).
      assert (E240 : (Z.land (code_op lc) 240 =? 0) = false)
        by (rewrite <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist3.op_lt16_240 by lia; apply Z.ltb_ge; lia).
      rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist6.InflA_Dist5.dist_after1_term s lc c r1 E240).
      pose proof (@idterm fx Mb R1 FA (ctab6a v (is_distcode s)) (cext (is_distcode s)) idx (ir_hold r1) (ir_bits r1)
                    (I0 + ir_next r1) (ir_have r1) (code_at s (is_distcode s)) RNG) as TMW.
      unfold di_term_mem in TMW. rewrite <- Elc in TMW. feed TMW sd.
      destruct TMW as (R2 & Ms2 & T25 & T26 & T19 & T13 & Tfr).
      set (M2 := wbytes Mb (zw (FA + 536)) (Z_to_le_bytes 8 (I0 + ir_next r1))) in *.
      assert (HM2 : LMEMA v (mkW (iset_back s (swrap32 (is_back s))) c r1) M2).
      { rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist3.swrap32_smallv (is_back s)) by lia. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist3.iset_back_self.
        exact (lmemA_next v (mkW s c r) r1 Mb C HM S5a S5d S5e S5b Hput). }
      assert (C512t : cell s6a_segs M2 (FA + 512) 8 (Z.shiftr (S + 108) 3)) by (subst M2; cwo).
      assert (MF2 : MFRAMEAN v (ir_put r) (ir_put r) Mb M2) by (subst M2; mfw).
      assert (TM15 : term_ok DISTS 15 lc = true) by exact (term_ok_15 DISTS (is_distbits s) lc ltac:(lia) TM).
      assert (HfrT : forall q, reg_in q [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 22; 23; 25; 26; 28; 29; 30;
                                        31]%bv = false -> getr R2 q = getr Rb q).
      { intros q Hq. rewrite Tfr by (eapply reg_in_sub; [| exact Hq]; reflexivity).
        apply Qf. eapply reg_in_sub; [| exact Hq]; reflexivity. }
      assert (G12 : getr R2 12 = zw (here_w lc)) by (rewrite Tfr by reflexivity; exact Q12).
      assert (G14 : getr R2 14 = zw (ir_bits r1)) by (rewrite Tfr by reflexivity; exact Q14).
      assert (G23 : getr R2 23 = zw (ir_hold r1)) by (rewrite Tfr by reflexivity; exact Q23).
      assert (Hub : - 2 ^ 31 <= swrap32 (is_back s) + code_bits lc < 2 ^ 31)
        by (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist3.swrap32_smallv (is_back s)) by lia; lia).
      destruct (dist_tailA v C RNG FP s c r1 R2 Rb M2 (is_back s) lc Hm HD RI1 TM15 Hcb HM2 HX1 HF HfrT C512t
                  T26 T25 T13 G12 G14 T19 G23 Hub) as (R' & M' & pc' & Ms3 & HPOST & HFR).
      exists R', M', pc'.
      split; [eapply mstepsF_trans; [exact Ms1 | eapply mstepsF_trans; [exact Ms2 | exact Ms3]]|].
      split.
      + apply (arm_postA_chainD v (mkW s c r) (mkW s c r1) Mb M2 _ R' M' pc' HPOST);
          [exact (same_blocksA_refl s) | cbn [w_r]; rewrite S5a; exact (MFRAMEAN_of v _ _ _ _ MF2)].
      + apply (res_frameN_chain v (mkW s c r) (mkW s c r1) Mb M2 _ M' HFR).
        cbn [w_r]. rewrite S5a. exact MF2.
    -                                       
      rewrite ?Z.shiftl_1_l in Lv, Lx.
      assert (Hop : 1 <= code_op lc <= 15) by lia.
      assert (E240 : (Z.land (code_op lc) 240 =? 0) = true)
        by (rewrite <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist3.op_lt16_240 by lia; apply Z.ltb_lt; lia).
      assert (HNEED2 : forall h, 0 <= h -> code_bits (code_at s (is_distcode s) (ls_idx2 lc h)) <= 15).
      { intros h Hh. unfold ls_idx2. rewrite Lb.
        pose proof (shiftr_BITSv_sub h (is_distbits s) (code_op lc) ltac:(lia) ltac:(lia)) as J.
        destruct (SUB (Z.shiftr (BITSv h (is_distbits s + code_op lc)) (is_distbits s)) J) as (_ & TS).
        rewrite <- code_at_cat in TS. unfold term_ok in TS. cbv beta zeta in TS.
        apply andb_prop in TS as [TS _]. apply andb_prop in TS as [_ TS]. apply Z.leb_le in TS. lia. }
      assert (HIX2 : forall h, 0 <= h -> ls_idx2 lc h < cext (is_distcode s)).
      { intros h Hh. unfold ls_idx2. rewrite Lb.
        pose proof (shiftr_BITSv_sub h (is_distbits s) (code_op lc) ltac:(lia) ltac:(lia)) as J. lia. }
      assert (TERM2 : forall h, 0 <= h -> term_ok DISTS 15 (code_at s (is_distcode s) (ls_idx2 lc h)) = true
                                 /\ is_linkop (code_op (code_at s (is_distcode s) (ls_idx2 lc h))) = false).
      { intros h Hh. unfold ls_idx2. rewrite Lb.
        pose proof (shiftr_BITSv_sub h (is_distbits s) (code_op lc) ltac:(lia) ltac:(lia)) as J.
        destruct (SUB (Z.shiftr (BITSv h (is_distbits s + code_op lc)) (is_distbits s)) J) as (NL2 & TS).
        rewrite <- code_at_cat in NL2, TS.
        split; [exact (term_ok_15 DISTS (15 - is_distbits s) _ ltac:(lia) TS) | exact NL2]. }
      assert (Hbo : 1 <= code_bits lc + code_op lc <= 15) by lia.
      assert (Hix1 : ls_idx2 lc (ir_hold r1) < cext (is_distcode s)) by (apply HIX2; lia).
      pose proof (ls_idx2_nonneg lc (ir_hold r1)) as Hix0.
      pose proof (@idlink fx Mb R1 FA (ctab6a v (is_distcode s)) (cext (is_distcode s)) idx (ir_hold r1) (ir_bits r1)
                    (I0 + ir_next r1) (ir_have r1) (code_at s (is_distcode s)) RNG) as LK.
      unfold di_link_mem in LK. rewrite <- Elc in LK. feed LK sd.
      set (ML := wbytes (wbytes Mb (zw (FA + 320)) (Z_to_le_bytes 8 (code_val lc))) (zw (FA + 536))
                   (Z_to_le_bytes 8 (I0 + ir_next r1))) in *.
      assert (HMt : LMEMA v (mkW s c r) (wbytes Mb (zw (FA + 320)) (Z_to_le_bytes 8 (code_val lc))))
        by exact (InflA_ClR8a.lmemA_tmp v C (mkW s c r) Mb 320 (code_val lc) HM ltac:(lia) ltac:(lia) Hput).
      assert (HML : LMEMA v (mkW s c r1) ML) by exact (lmemA_next v (mkW s c r) r1 _ C HMt S5a S5d S5e S5b Hput).
      assert (C320L : cell s6a_segs ML (FA + 320) 8 (code_val lc)).
      { subst ML. apply cell_write_other; [apply cell_write_same; lia | lia | lia | lia
                                           | rewrite length_Z_to_le_bytes; lia | rewrite length_Z_to_le_bytes; lia]. }
      assert (C512L : cell s6a_segs ML (FA + 512) 8 (Z.shiftr (S + 108) 3)) by (subst ML; cwo).
      assert (MFL : MFRAMEAN v (ir_put r) (ir_put r) Mb ML).
      { subst ML. apply (MFRAMEAN_trans v (ir_put r) (ir_put r) (ir_put r) Mb
                           (wbytes Mb (zw (FA + 320)) (Z_to_le_bytes 8 (code_val lc))) _); mfw. }
      assert (HMI0 : dist4_MI s c r lc Mb r1 ML).
      { unfold dist4_MI. split; [exact HML|]. split; [exact S5e|]. split; [exact C320L|].
        split; [exact C512L | exact MFL]. }
                                                                                                            
      assert (END : forall r2 R3 M3, RINV NI NO r2 -> same5 r1 r2 ->
                code_bits lc + code_bits (code_at s (is_distcode s) (ls_idx2 lc (ir_hold r2))) <= ir_bits r2 ->
                dist4_MI s c r lc Mb r2 M3 ->
                getr R3 12 = zw (here_w (code_at s (is_distcode s) (ls_idx2 lc (ir_hold r2)))) ->
                getr R3 25 = zw (code_bits (code_at s (is_distcode s) (ls_idx2 lc (ir_hold r2)))) ->
                getr R3 26 = zw (here_w (code_at s (is_distcode s) (ls_idx2 lc (ir_hold r2))) / 2 ^ 8) ->
                getr R3 31 = zw (code_bits lc + ir_bits r1 - ir_bits r2) ->
                getr R3 23 = zw (ir_hold r2) -> getr R3 19 = zw (ir_have r2) ->
                (forall q, reg_in q [10; 11; 12; 13; 19; 20; 22; 23; 25; 26; 30; 31]%bv = false ->
                   getr R3 q = getr R1 q) ->
                exists R' M' pc', mstepsF s6a_segs RNG (mkst R3 (zw idi_C2) M3 s6a_rom) (mkst R' (zw pc') M' s6a_rom)
                  /\ arm_postA v (mkW s c r) Mb
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist3.dist_res (code_at s (is_distcode s) (ls_idx2 lc (ir_hold r2)))
                          (is_back s + code_bits lc) s c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist3.rdrop r2 (code_bits lc))) R' M' pc'
                  /\ res_frameN v (mkW s c r) Mb
                       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist3.dist_res (code_at s (is_distcode s) (ls_idx2 lc (ir_hold r2)))
                          (is_back s + code_bits lc) s c (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist3.rdrop r2 (code_bits lc))) M').
      { intros r2 R3 M3 RI2 S52 HIT2 HMI H12 H25 H26 H31 H23 H19 Hfr3.
        destruct HMI as (HM3 & Er3 & C320_3 & C512_3 & MF3).
        pose proof S52 as (S2a & S2b & S2c & S2d & S2e).
        pose proof RI2 as (U1 & U2 & U3 & U4 & U5 & U6 & U7 & U8 & U9 & U10 & U11).
        assert (Hh2 : 0 <= ir_hold r2 < 2 ^ 64)
          by (split; [lia|]; apply (Z.lt_le_trans _ (2 ^ ir_bits r2)); [lia | apply Z.pow_le_mono_r; lia]).
        pose proof (TERM2 (ir_hold r2) ltac:(lia)) as (TM2 & NL2).
        pose proof (code_bits_range (code_at s (is_distcode s) (ls_idx2 lc (ir_hold r2)))) as Rb2.
        pose proof (ia_open v RNG (mkW s c r2) M3 C FP HM3) as OP3.
        destruct OP3 as [_ _ _ _ _ _ _ _ _ ZS3 _ FS3 WW3 _ _ _ _ _].
        assert (C216 : cell s6a_segs M3 (FA + 216) 8 (S + 7164)) by fsl FS3.
        pose proof (la_sc _ _ _ HM3) as Msc. cbn [w_s] in Msc.
        pose proof (isl_back s6a_segs IA_LENFIX IA_DISTFIX M3 S _ _ Msc) as CBK. cbn [iset_head is_back] in CBK.
        assert (CBK' : cell s6a_segs M3 (S + 7164) 4 (is_back s mod 2 ^ 32)).
        { apply (cell_mod s6a_segs M3 _ 4 (is_back s)); [exact CBK|]. change (8 * Z.of_nat 4) with 32.
          apply Z.mod_mod. lia. }
        assert (K29 : getr R3 29 = zw (code_bits lc)) by (rewrite Hfr3 by reflexivity; exact Q29).
        assert (K28 : getr R3 28 = zw (here_w lc / 2 ^ 8)) by (rewrite Hfr3 by reflexivity; exact Q28).
        assert (K14 : getr R3 14 = zw (ir_bits r1)) by (rewrite Hfr3 by reflexivity; exact Q14).
        assert (K31 : getr R3 31 = zw (code_bits lc + ir_bits r1 - ir_bits r2 + 64 + -64))
          by (rewrite H31; f_equal; lia).
        assert (K9 : getr R3 9 = zw FA) by (rewrite Hfr3 by reflexivity; exact G9).
        assert (K21 : getr R3 21 = zw SHB) by (rewrite Hfr3 by reflexivity; exact G21).
        assert (Hbm : 0 <= is_back s mod 2 ^ 32 < 2 ^ 32) by (apply Z.mod_pos_bound; lia).
        assert (Hbk : - 2 ^ 31 <= szwrap 32 (is_back s mod 2 ^ 32) + code_bits lc < 2 ^ 31)
          by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.szwrap32_of_mod32 by lia; lia).
        assert (W7148 : forall x : word, S + 7164 <= bv_unsigned x < S + 7168 -> M3 x <> None)
          by (intros x Hx; apply WW3; right; left; lia).
        pose proof (@idend2 fx M3 R3 FA S lc (code_at s (is_distcode s) (ls_idx2 lc (ir_hold r2))) (ir_hold r2)
                      (ir_bits r1) (code_bits lc + ir_bits r1 - ir_bits r2 + 64) (is_back s mod 2 ^ 32) RNG) as E2.
        unfold idend2_mem in E2. feed E2 sd.
        destruct E2 as (R4 & Ms4 & E14 & E13 & E23 & Efr).
        rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.szwrap32_of_mod32 in Ms4 by lia.
        set (M4 := wbytes M3 (zw (S + 7164)) (Z_to_le_bytes 4 (is_back s + code_bits lc))) in *.
        set (r' := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist3.rdrop r2 (code_bits lc)).
        destruct (InflateInvRun.RINV_drop NI NO ltac:(lia) ltac:(lia) r2 (code_bits lc) RI2 ltac:(lia)) as (EW & RId).
        assert (RI' : RINV NI NO r') by (subst r'; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist3.rdrop; rewrite EW; exact RId).
        pose proof (lmemA_upd_back v (mkW s c r2) M3 (is_back s + code_bits lc) C HM3 ltac:(cbn [w_r]; lia)) as KB.
        cbn [wset_s w_s w_c w_r] in KB.
        assert (HM4 : LMEMA v (mkW (iset_back s (swrap32 (is_back s + code_bits lc))) c r') M4).
        { rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist3.swrap32_smallv (is_back s + code_bits lc)) by lia.
          exact (lmemA_rset v (mkW (iset_back s (is_back s + code_bits lc)) c r2) r' _ KB
                   ltac:(subst r'; cbn; lia) ltac:(subst r'; cbn; lia) ltac:(subst r'; cbn; lia)
                   ltac:(subst r'; cbn; lia) ltac:(subst r'; cbn; lia)). }
        assert (HX' : LXA v (mkW s c r'))
          by (exact (LXA_rset v (mkW s c r) r' HX ltac:(subst r'; cbn; lia) ltac:(subst r'; cbn; lia)
                       ltac:(subst r'; cbn; lia) ltac:(subst r'; cbn; lia))).
        assert (HfrT : forall q, reg_in q [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 22; 23; 25; 26; 28; 29; 30;
                                          31]%bv = false -> getr R4 q = getr Rb q).
        { intros q Hq. rewrite Efr by (eapply reg_in_sub; [| exact Hq]; reflexivity).
          rewrite Hfr3 by (eapply reg_in_sub; [| exact Hq]; reflexivity).
          apply Qf. eapply reg_in_sub; [| exact Hq]; reflexivity. }
        assert (C512_4 : cell s6a_segs M4 (FA + 512) 8 (Z.shiftr (S + 108) 3)) by (subst M4; cwo).
        assert (MF4 : MFRAMEAN v (ir_put r) (ir_put r) Mb M4)
          by (subst M4; apply (MFRAMEAN_trans v _ _ _ _ _ _ MF3); mfw).
        destruct (dist_tailA v C RNG FP s c r' R4 Rb M4 (is_back s + code_bits lc)
                    (code_at s (is_distcode s) (ls_idx2 lc (ir_hold r2))) Hm HD RI' TM2
                    ltac:(subst r'; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist3.rdrop ir_bits irset_bits irset_hold]; rewrite EW; lia)
                    HM4 HX' HF HfrT C512_4
                    ltac:(rewrite Efr by reflexivity; exact H26)
                    ltac:(rewrite Efr by reflexivity; exact H25)
                    E13
                    ltac:(rewrite Efr by reflexivity; exact H12)
                    ltac:(rewrite E14; subst r'; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist3.rdrop ir_bits irset_bits irset_hold]; rewrite EW;
                          f_equal; lia)
                    ltac:(rewrite Efr by reflexivity; exact H19)
                    ltac:(rewrite E23; subst r'; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist3.rdrop ir_hold irset_bits irset_hold];
                          rewrite Z.shiftr_div_pow2 by lia; reflexivity)
                    ltac:(rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist3.swrap32_smallv (is_back s + code_bits lc)) by lia; lia))
          as (R' & M' & pc' & Ms5 & HPOST & HFR).
        exists R', M', pc'. split; [eapply mstepsF_trans; [exact Ms4 | exact Ms5]|].
        split.
        - apply (arm_postA_chainD v (mkW s c r) (mkW s c r') Mb M4 _ R' M' pc' HPOST);
            [exact (same_blocksA_refl s) |].
          cbn [w_r]. subst r'. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist3.rdrop ir_put irset_bits irset_hold]. rewrite S2a, S5a.
          exact (MFRAMEAN_of v _ _ _ _ MF4).
        - apply (res_frameN_chain v (mkW s c r) (mkW s c r') Mb M4 _ M' HFR).
          cbn [w_r]. subst r'. cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist3.rdrop ir_put irset_bits irset_hold]. rewrite S2a, S5a. exact MF4. }
                                           
      pose proof (code_bits_range (code_at s (is_distcode s) (ls_idx2 lc (ir_hold r1)))) as Rb2.
      pose proof (HNEED2 (ir_hold r1) ltac:(lia)) as N2.
      assert (EDEC : DECODE2 (is_distcode s) lc (mkW s c r1)
                     = if code_bits lc + code_bits (code_at s (is_distcode s) (ls_idx2 lc (ir_hold r1))) <=? ir_bits r1
                       then ARun (code_at s (is_distcode s) (ls_idx2 lc (ir_hold r1))) (mkW s c r1)
                       else (PULLBYTE ;; DECODE_k 7 (is_distcode s) (ls_idx2 lc)
                               (fun here => wrap32 (code_bits lc + code_bits here)))%am (mkW s c r1)).
      { unfold DECODE2. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflDec6.DECODE_k_S. cbv beta.
        change (code_val lc + Z.shiftr (BITSv (ir_hold r1) (code_bits lc + code_op lc)) (code_bits lc))
          with (ls_idx2 lc (ir_hold r1)).
        rewrite wrap32_id by lia. reflexivity. }
      destruct (Z.leb_spec (code_bits lc + code_bits (code_at s (is_distcode s) (ls_idx2 lc (ir_hold r1))))
                           (ir_bits r1)) as [HIT|MISS].
      +                                     
        assert (HD2 : DECODE2 (is_distcode s) lc (mkW s c r1)
                      = ARun (code_at s (is_distcode s) (ls_idx2 lc (ir_hold r1))) (mkW s c r1))
          by (rewrite EDEC; try rewrite (proj2 (Z.leb_le _ _) HIT); reflexivity).
        rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist6.InflA_Dist5.dist_after1_link s lc c r1 _ r1 E240 HD2).
        specialize (LK true HIT). cbv iota in LK.
        destruct LK as (R2 & Ms2 & L12 & L25 & L26 & L20 & L31 & L22 & L19 & Lfr).
        destruct (END r1 R2 ML RI1 (same5_refl r1) HIT HMI0 L12 L25 L26
                    ltac:(rewrite L31; f_equal; lia)
                    ltac:(rewrite Lfr by reflexivity; exact Q23) L19
                    ltac:(intros q Hq; apply Lfr; eapply reg_in_sub; [| exact Hq]; reflexivity))
          as (R' & M' & pc' & Ms3 & HPOST & HFR).
        exists R', M', pc'.
        split; [eapply mstepsF_trans; [exact Ms1 | eapply mstepsF_trans; [exact Ms2 | exact Ms3]]|].
        split; [exact HPOST | exact HFR].
      +                      
        specialize (LK false MISS). cbv iota in LK.
        destruct LK as (R2 & Ms2 & L12 & L25 & L26 & L20 & L31 & L22 & L19 & Lfr).
        assert (K29 : getr R2 29 = zw (code_bits lc)) by (rewrite Lfr by reflexivity; exact Q29).
        assert (K15 : getr R2 15 = zw (ctab6a v (is_distcode s))) by (rewrite Lfr by reflexivity; exact Q15).
        assert (K16 : getr R2 16 = zw 1) by (rewrite Lfr by reflexivity; exact Q16).
        assert (K9 : getr R2 9 = zw FA) by (rewrite Lfr by reflexivity; exact G9).
        assert (K21 : getr R2 21 = zw SHB) by (rewrite Lfr by reflexivity; exact G21).
                                                                                                                      
                                               
        assert (K7 : getr R2 7 = zw (I0 + ir_next r1)) by (rewrite Lfr by reflexivity; exact Q7).
        assert (K5 : getr R2 5 = zw (ir_have r1)) by (rewrite Lfr by reflexivity; exact Q5).
        assert (K6 : getr R2 6 = zw (8 * ir_have r1)) by (rewrite Lfr by reflexivity; exact Q6).
        assert (K17 : getr R2 17 = zw (ir_bits r1)) by (rewrite Lfr by reflexivity; exact Q17).
        assert (Hnx1 : 0 <= I0 + ir_next r1 /\ I0 + ir_next r1 + ir_have r1 < 2 ^ 63) by lia.
        pose proof (@id_dist2_loop fx RNG R2 FA ZP (ctab6a v (is_distcode s)) (cext (is_distcode s)) idx I0 NI NO
                      (I0 + ir_next r1) (ir_have r1) (ir_bits r1) (ir_ret r mod 2 ^ 64) s (is_distcode s) c
                      (dist4_MI s c r lc Mb)) as LP.
        rewrite <- Elc in LP. feed LP sd.
        lazymatch type of LP with ?A -> _ => assert (MIF : A) end.
        { intros r2 M2 (HMm & Erm & C320m & C512m & MFm). unfold mid2_facts. rewrite <- ?Elc.
          pose proof (ia_open v RNG (mkW s c r2) M2 C FP HMm) as OPm.
          destruct OPm as [_ _ _ _ _ _ _ _ _ _ ZZm FSm WWm _ _ _ _ _].
          pose proof (ctab6a_cells v (mkW s c r2) M2 (is_distcode s) HMm Hdofs) as TABm. cbn [w_s] in TABm.
          pose proof (ia_tab_sh v C RNG (mkW s c r2) M2 (is_distcode s) FP HMm Hdofs Hn0)
            as (_ & _ & _ & ZAm & _ & _ & _ & _).
          pose proof (la_in _ _ _ HMm) as INm. cbn [w_c] in INm.
          pose proof (la_sh _ _ _ HMm) as (_ & _ & ZIm & _).
          pose proof (la_nextc _ _ _ HMm) as CNm. cbn [w_r] in CNm.
          pose proof (la_retc _ _ _ HMm) as CRm. cbn [w_r] in CRm. rewrite Erm in CRm.
          split; [intros j Hj; rewrite code_at_cat; exact (TABm j Hj)|]. split; [exact ZAm|].
          split; [exact INm|]. split; [exact (ZIm HNI0)|].
          split; [exact CNm|].
          split; [intros x Hx; apply WWm; left; lia|]. split; [exact ZZm|].
          split; [apply (cell_mod s6a_segs M2 _ 8 (ir_ret r)); [exact CRm | change (8 * Z.of_nat 8) with 64;
                                                                   apply Z.mod_mod; lia]|].
          split; [fsl FSm | exact C320m]. }
        specialize (LP MIF).
        lazymatch type of LP with ?A -> _ => assert (MIS : A) end.
        { intros r2 M2 (HMm & Erm & C320m & C512m & MFm) RIr Hhr.
          pose proof RIr as (r1' & r2' & r3' & r4' & r5' & r6' & _).
          unfold dist4_MI.
          split.
          { pose proof (lmemA_next v (mkW s c r2) (pull1 c r2) M2 C HMm eq_refl eq_refl eq_refl eq_refl
                          ltac:(cbn [w_r]; lia)) as K.
            cbn [wset_r w_s w_c w_r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflNeed6.pull1 ir_next] in K.
            replace (I0 + ir_next r2 + 1) with (I0 + (ir_next r2 + 1)) by lia. exact K. }
          split; [exact Erm|]. split; [cwo|]. split; [cwo|].
          apply (MFRAMEAN_trans v _ _ _ _ _ _ MFm). mfw. }
        specialize (LP MIS).
        specialize (LP 7%nat r1 R2 ML).
        lazymatch type of LP with ?A -> _ => assert (IJS0 : A) end.
        { unfold IDJS2, id2_frame. rewrite <- ?Elc. split; [reflexivity|]. split; [exact L19|].
          split; [rewrite Lfr by reflexivity; exact Q11|]. split; [exact L22|].
          split; [rewrite Lfr by reflexivity; exact Q23|]. split; [rewrite L31; f_equal; lia|].
          split; [intros q _; reflexivity | exact HMI0]. }
        specialize (LP IJS0 RI1
                      ltac:(cbv beta; rewrite wrap32_id by lia; exact MISS)
                      ltac:(cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia)).
        destruct ((PULLBYTE ;; DECODE_k 7 (is_distcode s) (ls_idx2 lc)
                     (fun here => wrap32 (code_bits lc + code_bits here)))%am (mkW s c r1)) as [here w2 | w2 | rc w2]
          eqn:EL; [| | contradiction].
        * destruct LP as (r2 & R3 & M3 & -> & Ms3 & JE & RI2 & S52 & T52 & Eh2 & B2).
          destruct JE as (N42 & J19 & J11 & J22 & J23 & J31 & J12 & J25 & J26 & JF & JMI). unfold id2_frame in JF.
          rewrite <- ?Elc in J31, J12, J25, J26.
          assert (HD2 : DECODE2 (is_distcode s) lc (mkW s c r1) = ARun here (mkW s c r2)).
          { rewrite EDEC; try rewrite (proj2 (Z.leb_gt _ _) MISS); first [exact EL | reflexivity]. }
          rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist6.InflA_Dist5.dist_after1_link s lc c r1 here r2 E240 HD2). subst here.
          cbv beta in B2. rewrite wrap32_id in B2
            by (pose proof (code_bits_range (code_at s (is_distcode s) (ls_idx2 lc (ir_hold r2)))); lia).
          destruct (END r2 R3 M3 RI2 S52 ltac:(lia) JMI J12 J25 J26 J31 J23 J19
                      ltac:(intros q Hq; rewrite JF by (eapply reg_in_sub; [| exact Hq]; reflexivity);
                            apply Lfr; eapply reg_in_sub; [| exact Hq]; reflexivity))
            as (R' & M' & pc' & Ms4 & HPOST & HFR).
          exists R', M', pc'.
          split; [eapply mstepsF_trans; [exact Ms1 | eapply mstepsF_trans; [exact Ms2 |
                    eapply mstepsF_trans; [exact Ms3 | exact Ms4]]]|].
          split; [exact HPOST | exact HFR].
        *                                            
          destruct LP as (r2 & R3 & M3 & -> & Ms3 & JD & RI2 & S52 & T52 & Hz & B2).
          destruct JD as (D5 & D17 & D26 & D23 & DFr & (Md & DMI & ->)).
          destruct DMI as (HMd & Erd & _ & _ & MFd).
          assert (HD2 : DECODE2 (is_distcode s) lc (mkW s c r1) = ALeave (mkW s c r2)).
          { rewrite EDEC; try rewrite (proj2 (Z.leb_gt _ _) MISS); first [exact EL | reflexivity]. }
          rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist6.InflA_Dist5.dist_after1_leave2 s lc c r1 _ E240 HD2).
          pose proof S52 as (S2a & S2b & S2c & S2d & S2e). unfold tcons in T52.
          pose proof RI2 as (U1 & U2 & U3 & U4 & U5 & U6 & U7 & U8 & U9 & U10 & U11).
          assert (EN : I0 + ir_next r1 + ir_have r1 = I0 + ir_next r2) by lia.
          pose proof (lmemA_next v (mkW s c r2) r2 Md C HMd eq_refl eq_refl eq_refl eq_refl ltac:(cbn [w_r]; lia))
            as HML2.
          cbn [wset_r w_s w_c w_r] in HML2.
          assert (HMD : LMEMA v (mkW s c r2) (di_dry2_mem Md FA (I0 + ir_next r1) (ir_have r1)))
            by (unfold di_dry2_mem; rewrite EN; exact HML2).
          assert (MFD : MFRAMEAN v (ir_put r) (ir_put r) Mb (di_dry2_mem Md FA (I0 + ir_next r1) (ir_have r1)))
            by (unfold di_dry2_mem; apply (MFRAMEAN_trans v _ _ _ _ _ _ MFd); mfw).
          destruct (de_leaveA v s c r r2 R3 Mb (di_dry2_mem Md FA (I0 + ir_next r1) (ir_have r1)) HMD
                      (LXA_rset v (mkW s c r) r2 HX ltac:(cbn [w_r]; congruence) ltac:(cbn [w_r]; congruence)
                         ltac:(cbn [w_r]; congruence) ltac:(cbn [w_r]; congruence))
                      ltac:(unfold LFIXLA; repeat split; rewrite DFr, Lfr, Qf by reflexivity; assumption)
                      ltac:(unfold LVARSA; cbn [w_r];
                            split; [rewrite D17, Hz; reflexivity|]; split; [exact D23 | exact D5])
                      ltac:(rewrite D26, S2e, S5e; exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw_mod _)) ltac:(congruence) MFD)
            as (HPOST & HFR).
          exists R3, (di_dry2_mem Md FA (I0 + ir_next r1) (ir_have r1)), pca_leave.
          split; [eapply mstepsF_trans; [exact Ms1 | eapply mstepsF_trans; [exact Ms2 | exact Ms3]]|].
          split; [exact HPOST | exact HFR].
  Qed.
End DCore.

Theorem dist_armA_L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenWa.arm_stmtA_LN OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DIST.
Proof.
  intros v RNG w Rb Mb NPw C FP Hm HE HP.
  pose proof (NPw : 0 <= ir_next (w_r w)) as N4.
  destruct w as [s c r]. cbn [w_s] in Hm. cbn [w_r] in N4.
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.dispatch_eq. cbn [w_s]. rewrite Hm.
  change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.arm_for ivar_16 (ca_flush v) DIST) with (arm_DIST ivar_16).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Dist3.dist_facts_of_pinv (iaU v) s c r Hm HP) as HD.
  pose proof HP as HP0. OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.open_pinv HP0.
  destruct HE as (HM & HX & HF & HV & C512).
  exact (dist_coreA v C RNG FP s c r Rb Mb Hm HD RI HM HX HF HV C512 N4).
Qed.

Theorem dist_armA_N : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflArmN6a.arm_stmtAN OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DIST.
Proof. exact (arm_stmtAN_of_LN DIST dist_armA_L). Qed.
Theorem dist_armA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_stmtA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.DIST.
Proof. exact (InflArmN6a.arm_stmtA_of_N DIST dist_armA_N). Qed.
End FXG.
