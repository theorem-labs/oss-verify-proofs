                                                                                                                   
                                                                                                                                                                                                                 
                                                                                                                   
                        
                                                                                                                                                                                                                 
                                                                                                                    
                                                                                                                     
                                                                                     
                                                                                                                    
                                                                                                                 
                                    
                                                                                                                
                                                                                                                  
                       
                                                                                                                   
                                                                                                             
                                                                                                                   
                                                        
                                                                                                                  
                                                     
                                                                                                
                                                                                                  
                                                                                                                     
                                                                           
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflCtx6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflArmLib6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflArms6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_Match2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_Match3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflOpen6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenWa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Mt1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Mt2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_MtA1a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require MsgA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6A Require Import IvA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

                            
Local Definition mhd (P : Prop) : Prop := P.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac fsl FS := apply FS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots; cbn [In]; repeat (first [left; reflexivity | right]).
Local Ltac mfw := apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.MFRAMEAN_w; [lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia |
                  let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes in Hy;
                  cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy; lia].

Section MtArm.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v).
  Local Abbreviation WB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WB v). Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v).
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

  Lemma match_coreA : forall s c r R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.MATCH -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LVARSA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) R ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 512) 8 (Z.shiftr (S + 108) 3) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Match3.match_facts (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.iaU v) s c r ->
    exists R' M' pc', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.MATCH)) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_MATCH OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r)) R' M' pc'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.res_frameN v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.arm_MATCH OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ivar_16 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r)) M'.
  Proof using C FP.
    intros s c r R M Hm HM HX HF HV C512 HD.
    pose proof HD as HD0. destruct HD0 as (Hsane & Hlen & Hoff & Hwh & Hwn & Hwl & Hws & Hwb & RI & CI).
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.cv_WN (iaU v)) with WN in Hwl, Hws, Hwb.
    pose proof (ia_open v RNG _ M C FP HM) as OP.
    destruct OP as [[FA0 FA1] [S0 S1] [Z0 Z1] DSF DZF DZS AmF AmS AmZ ZS ZZ FS WW Rf Rs Rsh Rz Rzsh].
    let hide H := (let T := type of H in change (mhd T) in H) in hide DSF; hide DZF; hide DZS; hide Hws.
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
    pose proof HV as (V17 & V23 & V5). cbn [w_r] in V17, V23, V5.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.cv_NI (iaU v)) with NI in RI, CI. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.cv_NO (iaU v)) with NO in RI, CI.
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.open_rinv RI. OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.open_cinv CI.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & _ & Csp4).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_WB v C) as (CW1 & CW2 & CW3).
    pose proof (ia_am v C) as (_ & _ & _ & _ & _ & _ & Am_P & Am_W & _).
    assert (HWB47 : 0 <= WB < 2 ^ 47).
    { destruct (Z.eq_dec WN 0) as [E|E]; [clear - CW3 E; lia|].
      assert (W1 : 0 < WN) by (clear - CW3 E; lia). specialize (Am_W W1).
      clear - Am_W CW1 W1. unfold amem_rng, SHB, HIGHMEM_LO in Am_W. lia. }
    assert (HWNb : WN < 2 ^ 31) by (clear - CW3; lia).
    assert (HWB0 : WN <> 0 -> 0 < WB) by (clear - CW3; lia).
    clear CW3 Am_W.
    pose proof (la_sc _ _ _ HM) as Msc. cbn [w_s] in Msc.
    pose proof (isl_length s6a_segs IA_LENFIX IA_DISTFIX M S _ _ Msc) as CL. cbn [iset_head is_length] in CL.
    pose proof (isl_offset s6a_segs IA_LENFIX IA_DISTFIX M S _ _ Msc) as COF. cbn [iset_head is_offset] in COF.
    pose proof (isl_whave s6a_segs IA_LENFIX IA_DISTFIX M S _ _ Msc) as CWH. cbn [iset_head is_whave] in CWH.
    pose proof (isl_wnext s6a_segs IA_LENFIX IA_DISTFIX M S _ _ Msc) as CWN. cbn [iset_head is_wnext] in CWN.
    pose proof (isl_wsize s6a_segs IA_LENFIX IA_DISTFIX M S _ _ Msc) as CWS. cbn [iset_head is_wsize] in CWS.
    pose proof (isl_sane s6a_segs IA_LENFIX IA_DISTFIX M S _ _ Msc) as CSN. cbn [iset_head is_sane] in CSN.
    rewrite Hsane in CSN.
    pose proof (isl_window s6a_segs IA_LENFIX IA_DISTFIX M S _ _ Msc) as CWB. cbn [q_window] in CWB.
    pose proof (la_putc _ _ _ HM) as C464. cbn [w_r] in C464.
    pose proof (la_outc _ _ _ HM) as C424. cbn [w_r] in C424.
    pose proof (la_leftc _ _ _ HM) as C496. cbn [w_r] in C496.
    assert (C264 : cell s6a_segs M (FA + 264) 8 (ir_ret r mod 2 ^ 64)).
    { apply (cell_mod s6a_segs M _ 8 (ir_ret r)); [exact (la_retc _ _ _ HM) |].
      change (8 * Z.of_nat 8) with 64. apply Z.mod_mod. lia. }
    assert (Hret : 0 <= ir_ret r mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
    pose proof (proj1 (LXA_U v _) HX) as HXu.
    pose proof HXu as X5. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.LX in X5. cbn [w_s w_c w_r] in X5.
    destruct X5 as (_ & _ & _ & _ & _ & Xret & Xmsg & _).
    iv16; rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Match2.arm_MATCH_eq s c r Hsane) by lia.
    destruct (Z.eq_dec (ir_left r) 0) as [L0|L0].
    -                                                         
      rewrite (proj2 (Z.eqb_eq _ _) L0).
      assert (Hl0 : 0 <= ir_left r < 2 ^ 31) by lia.
      assert (HZ0 : 0 < ZP < 2 ^ 47) by lia.
      pose proof (iamt_leave M R FA ZP (ir_left r) (ir_ret r mod 2 ^ 64) RNG) as LV. feed LV FS HM.
      destruct LV as (R' & Ms & G26 & Gf).
      assert (HML : LMEMA v (mkW s c r) (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 0))).
      { pose proof (lmemA_left v (mkW s c r) r M C HM eq_refl eq_refl eq_refl eq_refl ltac:(cbn [w_r]; lia)) as K.
        cbn [wset_r w_r] in K. rewrite L0 in K. exact K. }
      assert (MFL : MFRAMEAN v (ir_put r) (ir_put r) M (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 0))) by mfw.
      unfold mtl_mem in Ms.
      exists R', (wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 0)), pca_leave. split; [exact Ms|].
      split.
      + cbn [arm_postA]. split; [reflexivity|]. split.
        * unfold loop_postA. split; [exists (ir_ret r); destruct r; exact HML|]. split; [exact HX|].
          split; [exact (same_blocksA_refl s)|].
          unfold LREGA_leave. split; [apply LFIXLA_of; unfold LFIXA; rewrite !Gf by reflexivity; exact HF|].
          split; [unfold LVARSA; cbn [w_r]; rewrite !Gf by reflexivity; exact HV|].
          cbn [w_r]. rewrite G26. apply zw_neg_mod.
        * exact (MFRAMEAN_of v _ _ _ _ MFL).
      + cbn [res_frameN]. exact MFL.
    - rewrite (proj2 (Z.eqb_neq _ _) L0).
      assert (HNO : 0 < NO) by lia.
      assert (HS2 : 0 < S < 2 ^ 47) by lia.
      assert (HZ2 : 0 < ZP < 2 ^ 47) by lia.
      assert (HFA2 : 0 < FA < 2 ^ 59) by lia.
      assert (Hout : 0 <= ir_out r - ir_left r < 2 ^ 31 /\ ir_out r < 2 ^ 32) by lia.
      assert (Hl2 : 1 <= ir_left r < 2 ^ 31) by lia.
      assert (Hpp : is_offset s < P0 + ir_put r < 2 ^ 63) by (pose proof (ia_o_P v C HNO); lia).
      assert (Hlen2 : 0 <= is_length s < 2 ^ 31) by lia.
      assert (Hwin : 0 <= is_whave s <= is_wsize s /\ 0 <= is_wnext s <= is_wsize s /\ is_wsize s < 2 ^ 31).
      { assert (X : is_wsize s = 0 \/ is_wsize s = WN) by exact Hws. lia. }
      assert (Hbits : 0 <= ir_bits r < 64) by lia.
      assert (Hhave : 0 <= ir_have r < 2 ^ 31) by lia.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Match2.msel. cbv zeta.
      destruct (Z.ltb_spec (ir_out r - ir_left r) (is_offset s)) as [LT|GE].
      + destruct (Z.ltb_spec (is_whave s) (is_offset s - (ir_out r - ir_left r))) as [BW|BW].
        *                                                                           
          pose proof (iamt_pre_bad M R FA S ZP (is_offset s) (ir_out r) (P0 + ir_put r) (ir_left r)
                        (is_length s) (is_whave s) (is_wnext s) (is_wsize s) WB (ir_have r) (ir_bits r) RNG) as PB.
          feed PB FS HM.
          destruct PB as (R1 & Ms1 & Bfr).
          unfold mt_bad_mem in Ms1.
          cbv beta iota.
          pose proof (lmemA_msg v (mkW s c r) _ MSG_invalid_distance_too_far_back IA_MSG_FB C HM
                        ltac:(cbn [w_r]; lia) ltac:(right; vm_compute; left; reflexivity)) as K2.
          cbn [wset_c w_s w_c w_r] in K2.
          pose proof (lmemA_upd_mode v (mkW s (icset_msg c MSG_invalid_distance_too_far_back) r) _ BAD C K2
                        ltac:(cbn [w_r]; lia)) as K3.
          cbn [wset_s w_s w_c w_r] in K3.
          assert (HX1 : LXA v (mkW (iset_mode s BAD) (icset_msg c MSG_invalid_distance_too_far_back) r)).
          { apply LXA_U. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.LX_step0 (iaU v) s c r _ _ r HXu);
              cbn [is_mode is_wrap is_wbits is_flags is_havedict is_back iset_mode ic_msg icset_msg];
              try reflexivity; rewrite ?Hm.
            all: first [ reflexivity | exact Xret
                       | lazymatch goal with |- (-1 <= _ <= 27) => unfold MSG_invalid_distance_too_far_back; lia end
                       | unfold MATCH, HEAD; discriminate | unfold MATCH, BAD; discriminate
                       | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.live_mode, BAD, SYNC; discriminate
                       | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.bk_ok, BAD, LENEXT, DIST; split; intros Hc; discriminate Hc ]. }
          assert (HF1 : LFIXA v R1).
          { unfold LFIXA. repeat split.
            all: rewrite Bfr by reflexivity; assumption. }
          destruct (ia_head_entryN v C RNG (mkW (iset_mode s BAD) (icset_msg c MSG_invalid_distance_too_far_back) r)
                      R1 _ FP K3 HX1 HF1
                      ltac:(cbn [w_r]; rewrite Bfr by reflexivity; exact V17)
                      ltac:(cbn [w_r]; rewrite Bfr by reflexivity; exact V23)
                      ltac:(cbn [w_r]; rewrite Bfr by reflexivity; exact V5)
                      ltac:(cbn [w_s is_mode iset_mode]; unfold HEAD, BAD, MEM; lia)
                      ltac:(cbn [w_r]; lia) ltac:(cbn [w_r]; lia))
            as (R2 & M2 & Ms2 & HE2 & MF2).
          assert (MFN : MFRAMEAN v (ir_put r) (ir_put r) M M2).
          { eapply MFRAMEAN_trans; [| exact MF2].
            apply (MFRAMEAN_trans v _ (ir_put r) _ _
                     (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 IA_MSG_FB))); mfw. }
          exists R2, M2, (pca_arm (is_mode (iset_mode s BAD))).
          split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2]|].
          split.
          -- cbn [arm_postA w_s w_r]. split; [reflexivity|]. split; [exact HE2|].
             split; [split; [reflexivity | split; reflexivity]|]. exact (MFRAMEAN_of v _ _ _ _ MFN).
          -- cbn [res_frameN w_r]. exact MFN.
        *                      
          assert (HWS : is_wsize s = WN).
          { assert (X : is_wsize s = 0 \/ is_wsize s = WN) by exact Hws. clear - X Hwin BW LT. lia. }
          assert (WB0 : 0 < WB) by (apply HWB0; lia).
          pose proof (iamt_pre_win M R FA S ZP (is_offset s) (ir_out r) (P0 + ir_put r) (ir_left r)
                        (is_length s) (is_whave s) (is_wnext s) (is_wsize s) WB (ir_have r) (ir_bits r) RNG) as PW.
          feed PW FS HM.
          destruct PW as (R1 & Ms1 & W13 & W14 & W15 & W28 & W7 & Wfr).
          unfold mt_wsel, mt_clamp in W13, W14.
          destruct (Z.ltb_spec (is_wnext s) (is_offset s - (ir_out r - ir_left r))) as [WR|NW];
            cbn [fst snd] in W13, W14; cbv beta iota.
          -- set (cw := is_offset s - (ir_out r - ir_left r) - is_wnext s) in *.
             set (c0 := if is_length s <? cw then is_length s else cw) in *.
             pose proof (mt_tailA v C RNG FP s c r R M R1 (FWin (is_wsize s - cw)) c0 Hm HD HM HX HF HV L0
                           ltac:(subst c0; destruct (Z.ltb_spec (is_length s) cw); subst cw; lia)
                           ltac:(cbn [ffitsA]; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Match2.mclamp; destruct (Z.ltb_spec (ir_left r) c0); subst c0;
                                 destruct (Z.ltb_spec (is_length s) cw); subst cw; lia)
                           Wfr W13 W14 W15 W28 W7) as T.
             cbv zeta in T.
             destruct (match_copy (is_window s) (ic_outbuf c, ir_put r, FWin (is_wsize s - cw), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Match2.mclamp r c0))
               as [[[ob put'] fr'] c'] eqn:EM.
             destruct T as (R' & M' & pc' & Ms2 & HPOST & HFR).
             exists R', M', pc'. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2] | split; [exact HPOST | exact HFR]].
          -- set (cw := is_offset s - (ir_out r - ir_left r)) in *.
             set (c0 := if is_length s <? cw then is_length s else cw) in *.
             pose proof (mt_tailA v C RNG FP s c r R M R1 (FWin (is_wnext s - cw)) c0 Hm HD HM HX HF HV L0
                           ltac:(subst c0; destruct (Z.ltb_spec (is_length s) cw); subst cw; lia)
                           ltac:(cbn [ffitsA]; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Match2.mclamp; destruct (Z.ltb_spec (ir_left r) c0); subst c0;
                                 destruct (Z.ltb_spec (is_length s) cw); subst cw; lia)
                           Wfr W13 W14 W15 W28 W7) as T.
             cbv zeta in T.
             destruct (match_copy (is_window s) (ic_outbuf c, ir_put r, FWin (is_wnext s - cw), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Match2.mclamp r c0))
               as [[[ob put'] fr'] c'] eqn:EM.
             destruct T as (R' & M' & pc' & Ms2 & HPOST & HFR).
             exists R', M', pc'. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2] | split; [exact HPOST | exact HFR]].
      +                      
        pose proof (iamt_pre_out M R FA S ZP (is_offset s) (ir_out r) (P0 + ir_put r) (ir_left r)
                      (is_length s) (is_whave s) (is_wnext s) (is_wsize s) WB (ir_have r) (ir_bits r) RNG) as PO.
        feed PO FS HM.
        destruct PO as (R1 & Ms1 & O13 & O14 & O15 & O28 & O7 & Ofr).
        cbv beta iota.
        pose proof (mt_tailA v C RNG FP s c r R M R1 (FOut (ir_put r - is_offset s)) (is_length s) Hm HD HM HX HF HV
                      L0 ltac:(lia) ltac:(cbn [ffitsA]; lia) Ofr O13
                      ltac:(rewrite O14; cbn [faddrA]; f_equal; lia) O15 O28 O7) as T.
        cbv zeta in T.
        destruct (match_copy (is_window s) (ic_outbuf c, ir_put r, FOut (ir_put r - is_offset s),
                              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Match2.mclamp r (is_length s)))
          as [[[ob put'] fr'] c'] eqn:EM.
        destruct T as (R' & M' & pc' & Ms2 & HPOST & HFR).
        exists R', M', pc'. split; [eapply mstepsF_trans; [exact Ms1 | exact Ms2] | split; [exact HPOST | exact HFR]].
  Qed.
End MtArm.

Theorem match_armA_L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenWa.arm_stmtA_L OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.MATCH.
Proof.
  intros v RNG w R M C FP Hm HE HP. destruct w as [s c r]. cbn [w_s] in Hm.
  rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.dispatch_eq. cbn [w_s]. rewrite Hm.
  change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.arm_for ivar_16 (ca_flush v) MATCH) with (arm_MATCH ivar_16).
  destruct HE as (HM & HX & HF & HV & C512).
  exact (match_coreA v C RNG FP s c r R M Hm HM HX HF HV C512
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Match3.match_facts_of_pinv (iaU v) s c r Hm HP)).
Qed.

Theorem match_armA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_stmtA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.MATCH.
Proof. exact (arm_stmtA_of_L MATCH match_armA_L). Qed.
End FXG.
