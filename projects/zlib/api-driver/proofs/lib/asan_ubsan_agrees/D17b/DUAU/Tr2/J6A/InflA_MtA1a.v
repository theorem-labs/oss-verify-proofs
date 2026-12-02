                                                                                                                   
                                                                                                                                                                                                                 
                                                                                                                   
                        
                                                                                                                                                                                                                 
                                                                                                                                                                                                                                                                                                                                                              
                                                                                                                                                                                                    
                                                                                                                 
                                                                                                                 
                                                                                                                
                                                                                                               
                                                                                                                  
                                                                                                                   
                                                                           
                                                                                                               
                                                                                                             
                                                                                    
                                                                                                               
                                                                                                             
                                                                                                                 
                     
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateArms Inflate InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflCtx6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflArmLib6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflArms6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_Match2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_Match3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflOpen6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflHead6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Mt1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Mt2a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

                                                                                                        
Local Definition mhd (P : Prop) : Prop := P.
Local Ltac liah := first [ lia | match goal with H : mhd ?P |- _ => let A := fresh in assert (A : P) by exact H; lia end ].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section TailA.
  Variable v : icvA.
  Hypothesis C : ictxA v.
  Variable RNG : footprint.
  Hypothesis FP : IAFP v RNG.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v). Local Abbreviation NF := (ca_NF v).
  Local Abbreviation WB := (ca_WB v). Local Abbreviation WN := (ca_WN v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

  Local Ltac zg := cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia.
  Local Ltac mfw := apply MFRAMEAN_w; [lia | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia |
                    let y := fresh "y" in let Hy := fresh "Hy" in intros y Hy; rewrite ?length_Z_to_le_bytes in Hy;
                    cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy; lia].
                                          
  Local Ltac cwo :=
    lazymatch goal with
    | |- cell _ (wbytes _ _ _) _ _ _ =>
        apply cell_write_other; [cwo | lia | lia | lia | rewrite length_Z_to_le_bytes; lia
                                | rewrite length_Z_to_le_bytes; liah]
    | |- cell _ _ _ _ _ => assumption
    end.

                                                                                                              
  Lemma ia_rd_r_mt : forall p n, 0 <= p -> 0 <= n -> p + n <= NO -> forall a k, ia_rd_r v a k ->
    disj_franges [(P0 + p, n); (FA + 464, 8)] a k.
  Proof using C.
    intros p n Hp Hn Hpn. pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & _ & _ & _ & Am_P & _).
    assert (Am_F' : amem_rng FA (sp - FA)) by exact Am_F.
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    intros a k H x Hx Hin. cbn [in_franges] in Hin.
    destruct Hin as [Hin|[Hin|[]]].
    - assert (Ho : P0 <= x < P0 + NO) by lia. clear Hin.
      assert (HNO : 0 < NO) by lia.
      pose proof (ia_o_P v C HNO) as OP. specialize (Am_P HNO).
      unfold ia_rd_r, ia_frd_v in H.
      destruct H as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]].
      + lia.
      + exact (proj1 (proj2 (ia_d_sP v C x Ho)) ltac:(lia)).
      + pose proof (ia_d_ZO v C) as D. unfold sep in D. lia.
      + pose proof (ia_d_SP v C ltac:(lia)) as D. unfold sep in D. lia.
      + pose proof (ia_d_IP v C) as D. unfold sep in D. lia.
      + destruct H.
      + pose proof (ia_d_PW v C ltac:(lia)) as D. unfold sep in D. lia.
      + destruct H as (P & len & HinP & HL & -> & ->).
        exact (no_shadow_inS P0 NO P len x Am_P (ia_shz_am v C P len HinP HL) HL Ho Hx).
      + destruct H as [-> ->].
        exact (no_shadow_inS P0 NO NF IA_NFR x Am_P Am_N ltac:(unfold IA_NFR; lia) Ho
                 ltac:(rewrite (ia_nfr8 v C); exact Hx)).
    - assert (Hf : FA <= x < sp /\ FA + 464 <= x < FA + 472) by lia. clear Hin.
      unfold ia_rd_r, ia_frd_v in H.
      destruct H as [H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]].
      + lia.
      + lia.
      + exact (proj1 (proj2 (ia_d_sZ v C x ltac:(lia))) ltac:(lia)).
      + exact (proj1 (proj2 (ia_d_sS v C x ltac:(lia))) ltac:(lia)).
      + exact (proj1 (proj2 (ia_d_sI v C x ltac:(lia))) ltac:(lia)).
      + destruct H.
      + exact (proj1 (proj2 (ia_d_sW v C x ltac:(lia))) ltac:(lia)).
      + destruct H as (P & len & HinP & HL & -> & ->).
        exact (no_shadow_inS FA (sp - FA) P len x Am_F' (ia_shz_am v C P len HinP HL) HL ltac:(lia) Hx).
      + destruct H as [-> ->].
        exact (no_shadow_inS FA (sp - FA) NF IA_NFR x Am_F' Am_N ltac:(unfold IA_NFR; lia) ltac:(lia)
                 ltac:(rewrite (ia_nfr8 v C); exact Hx)).
  Qed.

                                                          
  Lemma MFRAMEAN_agree : forall p n M M', 0 <= p -> 0 <= n -> agree_out [(P0 + p, n)] M M' ->
    (forall x : word, M x <> None -> M' x <> None) -> MFRAMEAN v p (p + n) M M'.
  Proof.
    intros p n M M' Hp Hn HA HG. split; [lia|]. split; [exact HG|].
    intros x _ _ _ _ _ _ X7. apply HA. cbn [in_franges]. intros [Hx|[]]. apply X7. lia.
  Qed.

  Lemma mt_tailA : forall s c r R M R1 from c0,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.MATCH ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Match3.match_facts (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.iaU v) s c r ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LFIXA v R -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LVARSA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) R ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r <> 0 -> 1 <= c0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length s ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Mt2a.ffitsA WN from (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Match2.mclamp r c0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r) ->
    (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [7; 10; 11; 12; 13; 14; 15; 28]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Mt1a.mt_cp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r) c0) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 14 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Mt2a.faddrA P0 WB from) ->
                                                                                         
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 108) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r) ->
    let cpy := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Match2.mclamp r c0 in
    let '(ob, put', _, _) := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.match_copy (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_outbuf c, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r, from, cpy) in
    let s1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_length s (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length s - cpy) in
    exists R' M' pc',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Mt1a.ia_MJOIN) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.arm_postA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun tt (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length s - cpy =? 0 then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode s1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LEN else s1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icset_outbuf c ob)
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_left r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r - cpy)) put'))) R' M' pc'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.res_frameN v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) M
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun tt (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (if OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_length s - cpy =? 0 then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_mode s1 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LEN else s1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icset_outbuf c ob)
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.irset_left r (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r - cpy)) put'))) M'.
  Proof using C FP.
    intros s c r R M R1 from c0 Hmode HD HM HX HF HV L0 Hc0 HFF Hfr1 A13 A14 A15 A28 A7. cbv zeta.
    destruct HD as (Hsane & Hlen & Hoff & Hwh & Hwn & Hwl & Hws & Hwb & RI & CI).
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.cv_WN (iaU v)) with WN in Hwl, Hws, Hwb.
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.cv_NI (iaU v)) with NI in RI, CI. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.cv_NO (iaU v)) with NO in RI, CI.
    pose proof (ia_open v RNG _ M C FP HM) as OP.
    destruct OP as [[FA0 FA1] [S0 S1] [Z0 Z1] DSF DZF DZS AmF AmS AmZ ZS ZZ FS WW Rf Rs Rsh Rz Rzsh].
                                                                       
    let hide H := (let T := type of H in change (mhd T) in H) in hide DSF; hide DZF; hide DZS.
    pose proof HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
    pose proof HV as (V17 & V23 & V5). cbn [w_r] in V17, V23, V5.
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.open_rinv RI. OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.open_cinv CI.
    clear Hws.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & _ & Csp4).
    pose proof (ia_P0 v C) as (CP1 & CP2 & CP3). pose proof (ia_I0 v C) as (CI1 & CI2 & CI3).
    pose proof (ia_WB v C) as (CW1 & CW2 & CW3).
    assert (HWN : 0 <= WN) by (clear - CW3; lia).
    assert (HWB : WN <> 0 -> 0 < WB) by (clear - CW3; lia).
    clear CW3.
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    assert (HNO : 0 < NO) by lia.
    pose proof (ia_am v C) as (Am_C & Am_F & Am_N & _ & _ & _ & Am_P & Am_W & _). specialize (Am_P HNO).
    assert (Am_F' : amem_rng FA (sp - FA)) by exact Am_F.
    assert (P47 : P0 + NO <= 2 ^ 47) by (clear - Am_P; unfold amem_rng, SHB, HIGHMEM_LO in Am_P; lia).
    assert (DPF : P0 + NO <= FA \/ sp <= P0).
    { pose proof (ptw_iv P0 NO FA (sp - FA) HNO ltac:(lia)
                    (fun x Hx Hc => proj1 (proj2 (ia_d_sP v C x Hx)) ltac:(clear - Hc; lia))) as X. clear - X. lia. }
    assert (DPS : P0 + NO <= S \/ S + 7176 <= P0) by (pose proof (ia_d_SP v C HNO) as D; unfold sep in D; lia).
    set (cpy := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Match2.mclamp r c0) in *.
    assert (Hcpy : 1 <= cpy <= c0 /\ cpy <= ir_left r)
      by (subst cpy; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Match2.mclamp; destruct (Z.ltb_spec (ir_left r) c0); lia).
    assert (Ecp : mt_cp (ir_left r) c0 = cpy)
      by (subst cpy; unfold mt_cp, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Match2.mclamp;
          destruct (Z.ltb_spec c0 (ir_left r)); destruct (Z.ltb_spec (ir_left r) c0); lia).
    assert (Hfa : 0 <= faddrA P0 WB from /\ faddrA P0 WB from + cpy <= P0 + NO \/
                  0 < WN /\ WB <= faddrA P0 WB from /\ faddrA P0 WB from + cpy <= WB + WN).
    { destruct from as [i|i]; cbn [faddrA ffitsA] in HFF |- *; [right; lia | left; lia]. }
    assert (Hfa2 : 0 <= faddrA P0 WB from < 2 ^ 63) by (clear - Hfa Hcpy CP2 CW1 CW2; lia).
    let hide H := (let T := type of H in change (mhd T) in H) in hide DPF; hide DPS; hide Hfa.
                                                                                      
    set (r1 := irset_left r (ir_left r - cpy)).
    set (M1 := wbytes M (zw (FA + 496)) (Z_to_le_bytes 8 (ir_left r - cpy))).
    assert (HM1 : LMEMA v (mkW s c r1) M1)
      by (exact (lmemA_left v (mkW s c r) r1 M C HM eq_refl eq_refl eq_refl eq_refl ltac:(cbn [w_r]; lia))).
    set (s2 := iset_length s (is_length s - cpy)).
    set (M2 := wbytes M1 (zw (S + 108)) (Z_to_le_bytes 4 (is_length s - cpy))).
    assert (HM2 : LMEMA v (mkW s2 c r1) M2)
      by (exact (lmemA_upd_length v (mkW s c r1) M1 _ C HM1 ltac:(cbn [w_r]; subst r1; cbn [ir_put irset_left]; lia))).
    pose proof (la_sc _ _ _ HM) as Msc0. cbn [w_s] in Msc0.
    pose proof (isl_length s6a_segs IA_LENFIX IA_DISTFIX M S _ _ Msc0) as CL0. cbn [iset_head is_length] in CL0.
    assert (C520 : cell s6a_segs M (FA + 520) 8 (S + 108)) by (apply FS; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right])).
    pose proof (la_leftc _ _ _ HM) as C496. cbn [w_r] in C496.
    pose proof (la_putc _ _ _ HM) as C464. cbn [w_r] in C464.
    rewrite Ecp in A13.
                                                               
    destruct (iamt_join M R1 FA S (faddrA P0 WB from) (P0 + ir_put r) (ir_left r) cpy (is_length s) RNG
                ltac:(rewrite Hfr1 by reflexivity; exact F9) A13 A14
                ltac:(lia) ltac:(lia) Hfa2 ltac:(lia) ltac:(lia) ltac:(lia) DSF C520 C496 C464 CL0
                ltac:(intros x Hx; apply (la_map_S _ _ _ HM); lia)
                ltac:(intros x Hx; apply (la_map_f _ _ _ HM); lia) Rf Rs)
      as (R2 & Ms2 & J12 & J14 & J11 & J16 & J13 & Jfr).
    unfold mt_join_mem in Ms2. fold M1 in Ms2. fold M2 in Ms2.
                  
    assert (HML : mlA P0 NO WB WN (is_window s) M2 (ic_outbuf c) (ir_put r)).
    { pose proof (la_sh _ _ _ HM2) as (_ & _ & _ & ShP & ShW & _).
      constructor.
      - exact Col.
      - exact (la_out _ _ _ HM2).
      - exact Coutb.
      - intros HW. exact (la_win _ _ _ HM2 HW).
      - exact Hwb.
      - exact (ShP HNO).
      - intros HW. apply ShW. lia.
      - exact (la_map_P _ _ _ HM2). }
    assert (Rps : rng RNG (P0 / 2 ^ 3 + 2147450880) (Z.of_nat (nshz P0 NO))).
    { rewrite <- shadow_of_div. exact (fa_sh v RNG FP _ _ ltac:(right; right; left; split; [reflexivity | exact HNO])). }
    destruct (match_copy (is_window s) (ic_outbuf c, ir_put r, from, cpy)) as [[[ob put'] fr'] c'] eqn:EM.
    destruct (iamt_loop P0 NO WB WN (is_window s) RNG Am_P CP1 ltac:(clear - HNO CP3; lia)
                ltac:(intros HW; apply Am_W; clear - HW HWN; lia) HWN HWB
                ltac:(intros HW; pose proof (ia_d_PW v C HNO) as D; unfold sep in D; clear - D HW HWN HNO; lia)
                (fa_out v RNG FP HNO) Rps ltac:(intros HW; apply (fa_win v RNG FP); clear - HW HWN; lia)
                ltac:(intros HW; rewrite <- shadow_of_div;
                      exact (fa_sh v RNG FP _ _ ltac:(right; right; right; split; [reflexivity | clear - HW HWN; lia])))
                (Z.to_nat cpy) M2 R2 (ic_outbuf c) (ir_put r) from cpy ltac:(apply Z2Nat.id; clear - Hcpy; lia)
                ltac:(clear - Hcpy; lia)
                ltac:(rewrite Jfr by reflexivity; rewrite Hfr1 by reflexivity; exact F21) J12 J14 J11 J16 J13
                ltac:(clear - Rpt0; lia) ltac:(clear - Hcpy Rpl; lia) HFF HML ob put' fr' c' EM)
      as (R3 & M3 & Ms3 & HL3 & Eput & L10 & Lfr & LA & LG).
                  
    assert (ZS3 : shz0 s6a_segs M3 S 7176).
    { pose proof (la_sh _ _ _ HM2) as (ZS2 & _).
      eapply shz0_agree; [exact LA | | exact ZS2].
      intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      exact (no_shadow_inS P0 NO S 7176 y Am_P AmS ltac:(lia) ltac:(lia) Hy). }
                                                                                              
    assert (C520' : cell s6a_segs M3 (FA + 520) 8 (S + 108)).
    { eapply cell_agree_out; [exact LA | | lia | lia |].
      - intros y Hy Hin. cbn [in_franges] in Hin. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy. liah.
      - subst M2 M1. cwo. }
    assert (C480 : cell s6a_segs M3 (FA + 480) 8 (S + 8)).
    { eapply cell_agree_out; [exact LA | | lia | lia |].
      - intros y Hy Hin. cbn [in_franges] in Hin. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy. liah.
      - subst M2 M1.
        assert (X : cell s6a_segs M (FA + 480) 8 (S + 8)) by (apply FS; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right])).
        cwo. }
    assert (C504 : cell s6a_segs M3 (FA + 504) 8 (shadow_of (S + 8))).
    { eapply cell_agree_out; [exact LA | | lia | lia |].
      - intros y Hy Hin. cbn [in_franges] in Hin. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy. liah.
      - subst M2 M1.
        assert (X : cell s6a_segs M (FA + 504) 8 (shadow_of (S + 8))) by (apply FS; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right])).
        cwo. }
    assert (C488 : cell s6a_segs M3 (FA + 488) 8 BAD).
    { eapply cell_agree_out; [exact LA | | lia | lia |].
      - intros y Hy Hin. cbn [in_franges] in Hin. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy. liah.
      - subst M2 M1.
        assert (X : cell s6a_segs M (FA + 488) 8 BAD) by (apply FS; unfold ia_fslots; cbn [In]; repeat (first [left; reflexivity | right])).
        cwo. }
    assert (CL3 : cell s6a_segs M3 (S + 108) 4 (is_length s - cpy)).
    { eapply cell_agree_out; [exact LA | | lia | lia |].
      - intros y Hy Hin. cbn [in_franges] in Hin. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy. liah.
      - subst M2. apply cell_write_same; lia. }
    assert (G3 : forall x : word, M x <> None -> M3 x <> None)
      by (intros x Hx; apply LG; subst M2 M1; apply wbytes_grows, wbytes_grows, Hx).
                                                                                                             
    destruct (iamt_post M3 R3 FA S P0 put' (ir_have r) (ir_bits r) (is_length s - cpy) RNG
                ltac:(rewrite Lfr by reflexivity; rewrite Jfr by reflexivity; rewrite Hfr1 by reflexivity; exact F9)
                L10
                ltac:(rewrite Lfr by reflexivity; rewrite Jfr by reflexivity; exact A15)
                ltac:(rewrite Lfr by reflexivity; rewrite Jfr by reflexivity; exact A7)
                ltac:(rewrite Lfr by reflexivity; rewrite Jfr by reflexivity; exact A28)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) DSF AmF AmS ZS3 C520' C480 C504 C488 CL3
                ltac:(intros x Hx; apply G3, (la_map_f _ _ _ HM); lia)
                ltac:(intros x Hx; apply G3, (la_map_S _ _ _ HM); lia) Rf Rs Rsh)
      as (R4 & Ms4 & P15 & P17 & P5 & Pfr).
                                              
    assert (Gall : forall q, reg_in q [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28]%bv = false -> getr R4 q = getr R q).
    { intros q Hq.
      rewrite (Pfr q ltac:(eapply reg_in_sub; [| exact Hq]; reflexivity)).
      rewrite (Lfr q ltac:(eapply reg_in_sub; [| exact Hq]; reflexivity)).
      rewrite (Jfr q ltac:(eapply reg_in_sub; [| exact Hq]; reflexivity)).
      exact (Hfr1 q ltac:(eapply reg_in_sub; [| exact Hq]; reflexivity)). }
                                              
    set (r' := irset_put r1 put').
    set (c'' := icset_outbuf c ob).
    set (M4 := wbytes M3 (zw (FA + 464)) (Z_to_le_bytes 8 (P0 + put'))).
    assert (HA : agree_out [(P0 + ir_put r, cpy); (FA + 464, 8)] M2 M4).
    { subst M4. apply agree_out_wbytes; [| lia | rewrite length_Z_to_le_bytes; zg |].
      - eapply agree_out_weaken; [exact LA|]. intros x Hx. cbn [in_franges] in Hx |- *. tauto.
      - intros y Hy. rewrite length_Z_to_le_bytes in Hy. cbn [in_franges]. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy.
        lia. }
    assert (HG4 : forall x : word, M2 x <> None -> M4 x <> None) by (intros x Hx; subst M4; apply wbytes_grows, LG, Hx).
    assert (HM4 : LMEMA v (mkW s2 c'' r') M4).
    { apply (lmemA_rgen v (mkW s2 c r1) (mkW s2 c'' r') M2 M4 _ C HM2 HA HG4); cbn [w_s w_c w_r].
      - subst M4. apply mem_inv_wbytes; [| lia | rewrite length_Z_to_le_bytes; zg |].
        + apply (mem_inv_agree [(P0 + ir_put r, cpy)] M2 M3 LA); [| exact (la_inv _ _ _ HM2)].
          intros x Hx. cbn [in_franges] in Hx. apply (la_map_P _ _ _ HM2). lia.
        + intros y Hy. rewrite length_Z_to_le_bytes in Hy. apply LG, (la_map_f _ _ _ HM2).
          cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy. lia.
      - exact (ia_rd_r_mt (ir_put r) cpy ltac:(lia) ltac:(lia) ltac:(lia)).
      - pose proof (la_sh _ _ _ HM2) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Stk).
        eapply stk_shz0_agree; [exact HA | | exact Stk].
        intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[Hin|[]]].
        + exact (no_shadow_inS P0 NO CS IA_CSTK y Am_P Am_C ltac:(unfold IA_CSTK; lia) ltac:(lia) Hy).
        + exact (no_shadow_inS FA (sp - FA) CS IA_CSTK y Am_F' Am_C ltac:(unfold IA_CSTK; lia) ltac:(lia) Hy).
      - reflexivity.
      - subst c''. destruct c; reflexivity.
      - intros M0 H. subst c''. destruct c; exact H.
      - subst r' c''. cbn [ir_put irset_left irset_put].
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.icset_outbuf_facts c ob) as (_ & _ & _ & _ & _ & Eob & _). rewrite Eob.
        subst M4. eapply cells_write_other; [exact (ml_out _ _ _ _ _ _ _ _ HL3) | lia | lia | lia | lia
                                             | rewrite length_Z_to_le_bytes; zg | ].
        rewrite length_Z_to_le_bytes. cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. liah.
      - subst r' M4. cbn [ir_put irset_left irset_put]. apply cell_write_same; [lia | zg].
      - subst r' M4. cbn [ir_next irset_left irset_put].
        apply cell_write_other; [| lia | zg | lia | rewrite length_Z_to_le_bytes; zg | rewrite length_Z_to_le_bytes; zg].
        eapply cell_agree_out; [exact LA | | lia | zg | exact (la_nextc _ _ _ HM2)].
        intros y Hy Hin. cbn [in_franges] in Hin. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy. liah.
      - subst r' M4. cbn [ir_out irset_left irset_put].
        apply cell_write_other; [| lia | zg | lia | rewrite length_Z_to_le_bytes; zg | rewrite length_Z_to_le_bytes; zg].
        eapply cell_agree_out; [exact LA | | lia | zg | exact (la_outc _ _ _ HM2)].
        intros y Hy Hin. cbn [in_franges] in Hin. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy. liah.
      - subst r' M4. cbn [ir_ret irset_left irset_put].
        apply cell_write_other; [| lia | zg | lia | rewrite length_Z_to_le_bytes; zg | rewrite length_Z_to_le_bytes; zg].
        eapply cell_agree_out; [exact LA | | lia | zg | exact (la_retc _ _ _ HM2)].
        intros y Hy Hin. cbn [in_franges] in Hin. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy. liah.
      -                                                                 
        subst r' r1 M4. cbn [ir_left irset_left irset_put].
        apply cell_write_other; [| lia | zg | lia | rewrite length_Z_to_le_bytes; zg | rewrite length_Z_to_le_bytes; zg].
        eapply cell_agree_out; [exact LA | | lia | zg | exact (la_leftc _ _ _ HM2)].
        intros y Hy Hin. cbn [in_franges] in Hin. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hy. liah. }
                            
    assert (MF4 : MFRAMEAN v (ir_put r) put' M M4).
    { apply (MFRAMEAN_trans v _ put' _ _ M3); [| subst M4; mfw].
      apply (MFRAMEAN_trans v _ (ir_put r) _ _ M2); [| rewrite Eput; exact (MFRAMEAN_agree (ir_put r) cpy M2 M3 ltac:(lia) ltac:(lia) LA LG)].
      apply (MFRAMEAN_trans v _ (ir_put r) _ _ M1); [subst M1; mfw | subst M2; mfw]. }
    pose proof (proj1 (LXA_U v _) HX) as HXu.
    pose proof HXu as X5. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.LX in X5. cbn [w_s w_c w_r] in X5.
    destruct X5 as (_ & _ & _ & _ & _ & Xret & Xmsg & _).
    assert (HF4 : LFIXA v R4).
    { unfold LFIXA. repeat split.
      all: first [ exact P15 | rewrite Gall by reflexivity; assumption ]. }
    assert (Hput' : 0 <= put' <= NO) by lia.
    unfold mt_post_mem in Ms4. cbv zeta in Ms4. fold M4 in Ms4. fold s2.
    destruct (Z.eqb_spec (is_length s - cpy) 0) as [E0|N0].
    -                            
      try rewrite (proj2 (Z.eqb_eq _ _) E0) in Ms4. replace (BAD + -9) with LEN in Ms4 by (unfold LEN, BAD; reflexivity).
      pose proof (lmemA_upd_mode v (mkW s2 c'' r') M4 LEN C HM4 ltac:(cbn [w_r]; subst r' r1; cbn [ir_put irset_left irset_put]; lia))
        as HM5.
      cbn [wset_s w_s w_c w_r] in HM5.
      set (M5 := wbytes M4 (zw (S + 8)) (Z_to_le_bytes 4 LEN)) in *.
      assert (HX5 : LXA v (mkW (iset_mode s2 LEN) c'' r')).
      { apply LXA_U.
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.LX_step0 (iaU v) s c r _ c'' r' HXu); subst c'' r' r1 s2;
          cbn [is_mode iset_mode iset_length is_wrap is_wbits is_flags is_havedict is_back ir_in ir_ret irset_left
               irset_put];
          try reflexivity; rewrite ?Hmode.
        all: first [ reflexivity | exact Xret | exact Xmsg | unfold MATCH, HEAD; discriminate
                   | unfold MATCH, BAD; discriminate | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.live_mode, LEN, SYNC; discriminate
                   | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.bk_ok, LEN, LENEXT, DIST; split; intros Hc; discriminate Hc ]. }
      destruct (ia_head_entryN v C RNG (mkW (iset_mode s2 LEN) c'' r') R4 M5 FP HM5 HX5 HF4
                  ltac:(cbn [w_r]; subst r' r1; cbn [ir_have irset_left irset_put]; exact P17)
                  ltac:(cbn [w_r]; subst r' r1; cbn [ir_hold irset_left irset_put]; rewrite Gall by reflexivity; exact V23)
                  ltac:(cbn [w_r]; subst r' r1; cbn [ir_bits irset_left irset_put]; exact P5)
                  ltac:(cbn [w_s is_mode iset_mode]; unfold HEAD, LEN, MEM; lia)
                  ltac:(cbn [w_r]; subst r' r1; cbn [ir_put irset_left irset_put]; lia)
                  ltac:(cbn [w_r]; subst r' r1; cbn [ir_next irset_left irset_put]; lia))
        as (R' & M' & Ms5 & HE & MF5).
      assert (MFN : MFRAMEAN v (ir_put r) put' M M').
      { eapply MFRAMEAN_trans; [| exact MF5]. apply (MFRAMEAN_trans v _ put' _ _ M4); [exact MF4 | subst M5; mfw]. }
      exists R', M', (pca_arm (is_mode (w_s (mkW (iset_mode s2 LEN) c'' r')))).
      split; [eapply mstepsF_trans; [exact Ms2 | eapply mstepsF_trans; [exact Ms3 | eapply mstepsF_trans;
                                                                       [exact Ms4 | exact Ms5]]]|].
      split.
      + cbn [arm_postA]. split; [reflexivity|]. split; [exact HE|].
        split; [cbn [w_s]; subst s2; split; [reflexivity | split; reflexivity]|].
        cbn [w_r]. subst r'. cbn [ir_put irset_left irset_put]. exact (MFRAMEAN_of v _ _ _ _ MFN).
      + cbn [res_frameN w_r]. subst r'. cbn [ir_put irset_left irset_put]. exact MFN.
    -                                    
      try rewrite (proj2 (Z.eqb_neq _ _) N0) in Ms4.
      assert (HX5 : LXA v (mkW s2 c'' r')).
      { apply LXA_U.
        apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.LX_step0 (iaU v) s c r _ c'' r' HXu); subst c'' r' r1 s2;
          cbn [is_mode iset_mode iset_length is_wrap is_wbits is_flags is_havedict is_back ir_in ir_ret irset_left
               irset_put];
          try reflexivity; rewrite ?Hmode.
        all: first [ reflexivity | exact Xret | exact Xmsg | unfold MATCH, HEAD; discriminate
                   | unfold MATCH, BAD; discriminate | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.live_mode, MATCH, SYNC; discriminate
                   | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.bk_ok, MATCH, LENEXT, DIST; split; intros Hc; discriminate Hc ]. }
      destruct (ia_head_entryN v C RNG (mkW s2 c'' r') R4 M4 FP HM4 HX5 HF4
                  ltac:(cbn [w_r]; subst r' r1; cbn [ir_have irset_left irset_put]; exact P17)
                  ltac:(cbn [w_r]; subst r' r1; cbn [ir_hold irset_left irset_put]; rewrite Gall by reflexivity; exact V23)
                  ltac:(cbn [w_r]; subst r' r1; cbn [ir_bits irset_left irset_put]; exact P5)
                  ltac:(cbn [w_s]; subst s2; cbn [is_mode iset_length]; rewrite Hmode; unfold HEAD, MATCH, MEM; lia)
                  ltac:(cbn [w_r]; subst r' r1; cbn [ir_put irset_left irset_put]; lia)
                  ltac:(cbn [w_r]; subst r' r1; cbn [ir_next irset_left irset_put]; lia))
        as (R' & M' & Ms5 & HE & MF5).
      assert (MFN : MFRAMEAN v (ir_put r) put' M M') by (eapply MFRAMEAN_trans; [exact MF4 | exact MF5]).
      exists R', M', (pca_arm (is_mode (w_s (mkW s2 c'' r')))).
      split; [eapply mstepsF_trans; [exact Ms2 | eapply mstepsF_trans; [exact Ms3 | eapply mstepsF_trans;
                                                                       [exact Ms4 | exact Ms5]]]|].
      split.
      + cbn [arm_postA]. split; [reflexivity|]. split; [exact HE|].
        split; [cbn [w_s]; subst s2; split; [reflexivity | split; reflexivity]|].
        cbn [w_r]. subst r'. cbn [ir_put irset_left irset_put]. exact (MFRAMEAN_of v _ _ _ _ MFN).
      + cbn [res_frameN w_r]. subst r'. cbn [ir_put irset_left irset_put]. exact MFN.
  Qed.
End TailA.
End FXG.
