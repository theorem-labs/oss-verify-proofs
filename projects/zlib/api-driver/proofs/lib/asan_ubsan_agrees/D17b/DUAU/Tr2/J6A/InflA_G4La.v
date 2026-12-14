                                                                                                                   
                                                                                                                                                                                                               
                                                                                                                   
                        
                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                
                                                                                                                                                                                                                                                                                                                                                                                                     
                                                                                                                      
                                                                                                                      
                                                                                                                
                                              
                                                                                                                   
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbIn6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMemS6a.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_InflA_G4La () := KReplay.lz_vm "##eDI<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr23J6A9InflCtx6a5ictxA00C!t'ya_spI47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2le!sB<3addK!sz+7Numbers7BinNums1Z02!sD=8positive!sKI1!sKG3!vZx7IA_SAVE!w_yca_sp!wD>t!wD=pow!x@82eq00I!w^?!x]=6modulo!xD@1!v$x6fa_ofA!t&x4ca_S!vJ9or00C;!tBh7LayoutA8amem_rng!yH|ZP!t%|I0!t%|NI!xKyia_S!#64{!w1{i!w1}ia_am!#3=<sub!}wyca_CSP!#7&{CSTK!zZ}F!v2yIA_NFR!u,}O!t%|P!~g}WN!t%}B!t%x9IA_LENFIX!t,x:IA_DIST!t-{8IA_ORDER!#;0jShadowA7A_SHGOT!s}wVA!|EtMem6a=!#?N$_bounds!#5};>pow_pos_nonneg!#>{74True!#B'=:pow!sf&K!sf19Datatypes4list01I4!sj&9micromega:ZM!s1';!t#%!uy$!#Ca-!sr80K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F6!sJF5!sJF3!sJF4K!v8L!u177EnvRing5PExpr!t@8!sI22!sIE1!tbD3Op203K!wQA!t~F7!#JS=N!#OL-!t/26option02!yC<8B!vU&!sH6!|4-CZ!sT$Checker_soundK!#M7:1!z:=bool00K!sFA1!tZA=!tZ0!sR6!}&&4find!}g@3!sD@!#NJj4J6BA6IbIn6a6ptw_iv!yOI5!y/E4C!wK75proj1!sA83not!sZ=2!#E8xia_d_sS!t'~sZ!t'~ZSC9!t'Z2E16SymAux3sep!zj69SatDivModCZ_mod!#:r%!#:yH!#4R6!#:y:2!z2D5Psatz!#7|7!sO8!#3}<3nat!sEC1!u2N1!#VDq:HIGHMEM_LO!#B=q3SHB!#5n73a!#<C9!vy84!~X>3Pol!#`B>1Z!#5-7!#3f51".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

                                                           
Ltac ia_inl := cbn [In]; repeat (first [left; reflexivity | right]).

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Lib.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v).
  Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v). Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation P0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_P0 v).
  Local Abbreviation WB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WB v). Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v).
  Local Abbreviation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_WN v). Local Abbreviation NF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NF v). Local Abbreviation CSP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_CSP v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).

                                                                                                                     
                                                                                                                     
           
  Definition LMEMAn (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M : word -> option byte) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMAN v w M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 512) 8 (Z.shiftr (S + 108) 3).

  Lemma lmemAn_N : forall w M, LMEMAn w M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMAN v w M.
  Proof. intros w M H. exact (proj1 H). Qed.
  Lemma lmemAn_504 : forall w M, LMEMAn w M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 512) 8 (Z.shiftr (S + 108) 3).
  Proof. intros w M H. exact (proj2 H). Qed.

  Lemma lmemAn_of : forall w M, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 512) 8 (Z.shiftr (S + 108) 3) -> LMEMAn w M.
  Proof. intros w M H C5. split; [| exact C5]. exists (ir_next (w_r w)). destruct w as [s c r]. destruct r. exact H. Qed.

                                                                                                              
  Lemma lmemAn_open : forall w M, LMEMAn w M ->
    exists r0, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.wset_r w r0) M /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r0 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r0 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)
               /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r0 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r0 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w).
  Proof.
    intros w M ((n & H) & _). exists (irset_next (w_r w) n). split; [exact H|].
    destruct w as [s c r]. destruct r. cbn. repeat split.
  Qed.

                                                           
  Lemma lmemAn_next : forall w M, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> LMEMAn w M -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) <= NO ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 536)) (Z_to_le_bytes 8 (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w)))).
  Proof.
    intros w M C ((n & HM) & _) Hp.
    pose proof (lmemA_next v (wset_r w (irset_next (w_r w) n)) (w_r w) M C HM eq_refl eq_refl eq_refl eq_refl Hp) as H.
    destruct w as [s c r]. destruct r. exact H.
  Qed.

                                                                                                              
                  
  Lemma lmemAn_rset : forall w r' M, LMEMAn w M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) -> LMEMAn (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.wset_r w r') M.
  Proof.
    intros w r' M ((n & HM) & C5) Ep Eo Er El. split; [exists n | exact C5].
    apply (lmemA_rset v (wset_r w (irset_next (w_r w) n)) (irset_next r' n) M HM);
      destruct w as [s c r]; destruct r; destruct r'; cbn in *; congruence.
  Qed.

                                                     
  Lemma c504_S : forall M a bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 512) 8 (Z.shiftr (S + 108) 3) -> S <= a ->
    a + Z.of_nat (length bs) <= S + 7176 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs) (FA + 512) 8 (Z.shiftr (S + 108) 3).
  Proof.
    intros M a bs C C5 H1 H2.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (ia_S v C) as (CS1 & CS2 & CS3).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    assert (DSF : S + 7176 <= FA \/ FA + (sp - FA) <= S).
    { apply (ptw_iv S 7176 FA (sp - FA)); [lia | lia |].
      intros x Hx Hc. apply (proj1 (proj2 (ia_d_sS v C x Hx))). lia. }
    apply cell_write_other; [exact C5 | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | lia | lia |].
    cbn [Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
  Qed.

                                       
  Lemma lmemAn_sw : forall (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (s' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (M : word -> option byte) (a : Z) (bs : list byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> LMEMAn w M -> S <= a -> a + Z.of_nat (length bs) <= S + 7176 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.isl_scalars OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_LENFIX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_DISTFIX (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs) S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.ISP ZP WB) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_head s' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs) (S + 168) 2 2 320 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lens s')) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs) (S + 808) 2 2 288 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_work s')) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs) (S + 1384) 4 4 1444 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_codes s')) ->
    (WN <> 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w)) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) <= NO ->
    LMEMAn (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.wset_s w s') (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs).
  Proof.
    intros w s' M a bs C ((n & HM) & C5) H1 H2 Csc Cl Cw Ct Hwin Hput. split; [exists n | exact (c504_S M a bs C C5 H1 H2)].
    exact (lmemA_sw v (wset_r w (irset_next (w_r w) n)) s' M a bs C HM H1 H2 Csc Cl Cw Ct Hwin Hput).
  Qed.

                                      
  Lemma lmemAn_sfield : forall (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (s' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (M : word -> option byte) (o : Z) (bs : list byte),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> LMEMAn w M ->
    (0 <= o /\ o + Z.of_nat (length bs) <= 168 \/ 7160 <= o /\ o + Z.of_nat (length bs) <= 7176) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.isl_scalars OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_LENFIX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_DISTFIX (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + o)) bs) S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.ISP ZP WB) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_head s' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_hd v)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lens s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lens (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_work s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_work (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_codes s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_codes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) <= NO ->
    LMEMAn (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.wset_s w s') (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + o)) bs).
  Proof.
    intros w s' M o bs C ((n & HM) & C5) Ho Csc El Ew Ec Ewin Hput.
    pose proof (ia_S v C) as (CS1 & CS2 & CS3).
    split; [exists n | apply (c504_S M (S + o) bs C C5); lia].
    exact (lmemA_sfield v (wset_r w (irset_next (w_r w) n)) s' M o bs C HM Ho Csc El Ew Ec Ewin Hput).
  Qed.

                                                                   
  Lemma lmemAn_agree : forall (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (M M' : word -> option byte) (F : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.franges),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> LMEMAn w M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out F M M' -> (forall x : word, M x <> None -> M' x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' ->
    (forall a n, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflMem6a.ia_rd v a n -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges F a n) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.disj_franges F (FA + 512) (Z.of_nat 8) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' CSP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IA_CSTK -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) <= NO -> LMEMAn w M'.
  Proof.
    intros w M M' F C ((n & HM) & C5) HA HG Hinv DJ DJ5 Hstk Hput.
    pose proof (ia_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
    split; [exists n | apply (cell_agree_out s6a_segs F M M' _ _ _ HA DJ5); [lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact C5]].
    exact (lmemA_agree v (wset_r w (irset_next (w_r w) n)) M M' F C HM HA HG Hinv DJ Hstk Hput).
  Qed.

                           
  Lemma ia_fs : forall w M o c, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w M -> In (o, c) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots v) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + o) 8 c.
  Proof. intros w M o c HM Hin. exact (proj2 (la_fr _ _ _ HM) o c Hin). Qed.

  Section Fp.
    Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
    Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.
    Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.

    Lemma ia_fpF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 672.
    Proof using FP C.
      pose proof (fa_ofA_bounds sp) as (Fa1 & Fa2). unfold IA_SAVE in *.
      apply (rng_sub RNG FA (sp - FA)); [apply (fa_obj _ _ FP); unfold ia_objs; ia_inl | lia | lia].
    Qed.

    Lemma ia_fpS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
    Proof using FP. apply (fa_obj _ _ FP). unfold ia_objs. ia_inl. Qed.

    Lemma ia_fpSs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.
    Proof using FP C.
      pose proof (ia_S v C) as (CS1 & CS2 & CS3).
      pose proof (sh_rng_div RNG S 7176 (fa_sh _ _ FP S 7176 ltac:(left; unfold ia_objs; ia_inl))) as H.
      unfold shlo, shln in H.
      replace ((S + 7176 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1) with 897 in H; [exact H|].
      change (2 ^ 3) with 8. Z.to_euclidean_division_equations; lia.
    Qed.

    Lemma ia_fpZ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ZP 112.
    Proof using FP. apply (fa_obj _ _ FP). unfold ia_objs. ia_inl. Qed.

    Lemma ia_fpZs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (ZP / 2 ^ 3 + 2147450880) 14.
    Proof using FP C.
      pose proof (ia_ZP v C) as (CZ1 & CZ2 & CZ3).
      pose proof (sh_rng_div RNG ZP 112 (fa_sh _ _ FP ZP 112 ltac:(left; unfold ia_objs; ia_inl))) as H.
      unfold shlo, shln in H.
      replace ((ZP + 112 - 1) / 2 ^ 3 - ZP / 2 ^ 3 + 1) with 14 in H; [exact H|].
      change (2 ^ 3) with 8. Z.to_euclidean_division_equations; lia.
    Qed.

    Lemma ia_fpI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG I0 NI.
    Proof using FP C. pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). exact (fa_in _ _ FP ltac:(lia)). Qed.

    Lemma ia_fpIs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (I0 / 2 ^ 3 + 2147450880) ((I0 + NI - 1) / 2 ^ 3 - I0 / 2 ^ 3 + 1).
    Proof using FP C.
      pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). assert (HNI : 0 < NI) by lia.
      exact (sh_rng_div RNG I0 NI (fa_sh _ _ FP I0 NI (or_intror (or_introl (conj eq_refl HNI))))).
    Qed.

                                                                                                                    
                                                                                                                  
                              
    Lemma ia_fpI4 : 0 < NI -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG I0 NI.
    Proof using FP C. intros _. exact ia_fpI. Qed.

    Lemma ia_fpIs4 : 0 < NI -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (I0 / 2 ^ 3 + 2147450880) ((I0 + NI - 1) / 2 ^ 3 - I0 / 2 ^ 3 + 1).
    Proof using FP C. intros _. exact ia_fpIs. Qed.

    Lemma ia_fpIsh4 : 0 < NI -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of I0) (Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.nshz I0 NI)).
    Proof using FP C.
      intros HNI. exact (fa_sh _ _ FP I0 NI (or_intror (or_introl (conj eq_refl HNI)))).
    Qed.

    Lemma ia_in4 : forall w M, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w M -> 0 < NI ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M I0 NI /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng I0 NI /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG I0 NI
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (I0 / 2 ^ 3 + 2147450880) ((I0 + NI - 1) / 2 ^ 3 - I0 / 2 ^ 3 + 1).
    Proof using FP C.
      intros w M HM H0. pose proof (ia_am v C) as (_ & _ & _ & _ & _ & Am_I & _).
      split; [exact (proj1 (proj2 (proj2 (la_sh _ _ _ HM))) H0)|].
      split; [first [exact Am_I | unfold LayoutA.amem_rng in *; lia]|].
      split; [exact ia_fpI | exact ia_fpIs].
    Qed.
  End Fp.

                                        
  Lemma ia_lay : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v ->
    0 < FA < 2 ^ 59 /\ FA mod 32 = 0 /\ FA + 672 <= sp /\ 0 < S < 2 ^ 47 /\ S mod 16 = 0 /\ S + 7176 <= 2 ^ 47
    /\ (S + 7176 <= FA \/ FA + 672 <= S) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 672 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176
    /\ 0 < ZP < 2 ^ 47 /\ ZP mod 8 = 0 /\ ZP + 112 <= 2 ^ 47 /\ (ZP + 112 <= S \/ S + 7176 <= ZP)
    /\ (ZP + 112 <= FA \/ FA + 672 <= ZP) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ZP 112
    /\ 0 < I0 /\ I0 + NI <= 2 ^ 47 /\ 4 <= NI < 2 ^ 31 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng I0 NI.
  Proof.
    ltac2:(KReplay.run1z (kr_t_InflA_G4La ()) [] "#%Rrp%1p%2p%3p%4p%5p'2g0000p,1vO1g001Mp,1vf0O2g002hS10g003CS11g003_S12Q12g004<S13g004ZS14Q!s%Cg005?S15Q15!s7$5Q!s2,!s%%5g005dS16O1O1S17O1!s$KS18g006IS19O2Q13!tL4!sy&:O1S1;O1S1<O1S1=O1S1>!u]$7fS1?!ux%O2S1@Q!uk$9AS1AQ!s?'g009]S1B!t/'!s{&C!s6$5!s%1!sB&D!s,%EO1S1FO1S1GO2S1HO2S1I!t1%::S1Jg00:TS1Kg00;2S1L!tA+!t%$!tz$MO2S1Ng00;RS1OO3S1PQ11!sO-BQ!tX6!tt,Q!vH'RO1S1SO2S1TO2S1UO2S1VO2S1WO2Q10Q1@Q1W!s/$0Q1AQ1Og00<0!t7+O1S1XO2S1Y!sD$X!tG44Q1DO1S1Z!sR%[!vo%\O2S1]O2S1^!t#$JQ1KQ1L!sg$>O2S1_Q!uL%`!sE$1Q12!sB$!x95!t1%Q!xq5aO2S1bQ!x5/c!u>2=LS1d!sE,e!s?$!s7&Q!v-%fO2S1g!tr1!sH+!wK$h!tx&i!tx-d!wu-!tx2!s%/Z!tz'j!u33kO2S1l!tR&m!y1%>fS1n!t0$lQ!w:%o!s4$b!t>+O2O2S1p!sU%?@S1q!vS$!v$$r!tm$q!tj-!t2$s!v12@XS1t!v1,u!s?$t!v10vO2S1w!v11t!ug-!|_$xO2S1y!v9&z!v9-!sP/jO1S1{O2S1|!t&&}!sP$!u\%|!uN-!um't!u_/~!sS1XO2S20!v1'!sP/21!us'!tL+{O2S22!up/B3S23!up+24!u&,!s='g00CNS25!sK,6!u,%27!vd'!uN%:O1S28Q!sP/9Q1A!s7+!|3-EO1S2:O2S2;O2S2<O2S2=Q1q!tC+!sl0>O2S2?O2S2@O2S2AO2S2BO2S2CO2S2DO2S2EO2S2FO2S2GO2S2HO2S2IO2S2JO2S2KO2S2LO2S2MO2S2NO2S2OO2S2Pf!~I/IQ1VQ!s:%!s1$10Q1PQ1U!s:&PQ1Ug00Dip,1vf=!#3/%e!vl'lQ1!tE$QQ1iO2S2R!sG+2R!sh&!s1$10Q!sJ$!s:%!s1$g00FC!s|$F!s[&u!s|'|!s|&SQ1zO2S2T!sG+2T!s|&!s1$10Q!sJ$!s|&SQ1zg00G^!s|$O!s[%!xL&AQ26!s|&UQ2=O2S2V!sG+2!ux&!s1%10Q!sJ$!s:&UQ2=g00I9!s|$X!tY&qg00JTS2Wg00K1S2X!yN+LMS2YO2S2ZQ!s-%[!sW%Q1XQ2W!#7],!{'$\O2S2]!sy+MjS2^!sq+OES2_O2S2`!tc$!tH%!}}$2>!vJ'Og00PaS2a!yQ'!so%R<!yj'!s?+pB100!~`0SWS2b!s^1U2!s^'b!s^6qg00VM!#7B64Q1=O1O1S2c!#51'2d!s~%!s_&WlQ13Q!sF$!s;,YL!st'!#9:$:!#5q'!sJ,ZjQ1x!to'\A!s3$!s$/S2eO2S2fO2S2gO2S2hO2S2!zN$j!xR&[Q2j!x>&!s1$10Q2]Q2!zN'!s1$10Q2`Q2h!s:&!s1$!w=%2g!s:&!s1$!wK%2f!zH&!s1$!wY%2e!sN&>Q2eg00]X!#<',!s^$0Q11Q2W!xw19O2S2kQ2:O2!y+$Q11!yC$k!uS%lQ1`!u=&lQ1`!t1&lQ1`g00_;S2mQ1CQ1SO2S2n!xJ%Q1CO2S2!#9'$O!sB$!s?'T!x?'!s+%S2p!sK'!sY$qg00_cS2rg00`?S2s!t&%f1O3pB0000i202HapB0120S2tQ2qQ2r!si'!t'/!sF$up-0p-0Q1Kg00`cS2vg00aCS2w!{G$aoS2xQ!s3&bOS2yQ1Kf1O2S2zg00bmS2{Q1K!sE$cKS2|g00coS2}!s;'dZS2~g00e9S30Q30g00eYS31g00f9S32Q!sQ&Q2~Q!sG$Q!sB%]S33!sB:gAS34!sB7f3O6S35g00geS36!se:hIS37!uf%i4S38!s1&WS39Q1KQ16O2S3:g00j:S3;!s9$kO2S3<O3S3=g00j]S3>Q!sA&!|w8!s%>5!s%@F!#?b0!s$IS3?O2S3@O4g00kDS3AO7O7Q!v^9Q!vY:4O6S3BQ!vT9Q!vO$Q3=Q3>g00kdS3C!s7$!uz%CO2S3Dg00lGS3EQ1RO1O3S3FO4Q3AO7S3GO7O7g00leS3HQ30O1Q3GO8g00mG!t>+31O2S3Ig00mif0f2g00n[g00o5S3Jg00oUS3KO2Q1JQ3Jg0105f0f2O2Q3KO3dg010a!t\$Of1O3O4S3Li214__ffpB2121i228__varmap!s8$2i235__wit!s5$3i244__x1!|I$4i254__p!s4%5i264__p2!s4$6!|B+Q1nQ10f1!#@'$f0!yA&MQ3?O2!~q$f2Q11Q3M!#@'$3N!s=%!sT$!#C}%3!}M%S3P!}P-4!s+$5!s+$6f!#@['!z%n!s%5!s\$2d!z/E!s$ES3Q!#D_2O!s7-S3R!s4+f=O4i277__arith!wQ$7i286__sat0!s6$8i29!s6%1!s6$9Q1mQ2nQ2pQ2tQ!#4r,Q2vQ2wO1Q!#4c%Q2zQ!#4O%Q2|!{A9!#417!|L<5!|1B8!s+$:!|%'{O2S3SO3S3TQ3>Q3@!{z&!}V>!};C!so%!|k,U!st%!|f'UO8Q3IQ3L!{\%!{P%!{G%!{?%!{7%!{/D!u0$V!{/4V!zk&W!{/1!sT$X!sB&Y!{/A3Q!#J0,!y2'!#LV+3Z!s4+fBO4!y#%!xu%!xk'}!xk9!xn5g011@S3[!sA$yQ1Kf2O2S3\f!s@$^S3]!w,$O4S3^!y?rB!y?K!#9l$!#Ud%2S3_O3S3`!yDK!#7t85O6!tMB`!y\2a!y\1a!y\Ci2:4__x!#5g$:!yj:!ym'!y?'0f!uX$b!yl-3!y$$b!yP&c!yl/f!s2$!s>$d!yh4:!yn8!#PC+!yn&!s7-!#OW'!s:'f;O5!yt627g012<S3e!#TN-Q1XQ2\!#3f3!yW&!yR+!w;A!~r%OO2S3fg013VS3gQ3<!wK&!w7;!#DG&kO2f!#5f$7!{W<Q!{-F!zoZ_Q3>g014=S3hQ!#5;/aO2S3iO3!zl-!y^'!sx@fQ3gQ!ss,_!sh,!#4qF!z3&S3j!z,-!z&%f1Q2Wf0!th$!yh%!v`$2W!yk%!#G&/!ye0S3kf!#Ix7!uY$l!#Ix+S3mQ1!#J[+f5!#4W&!tT%!z<$!#;#&0!tO$f0Q1l!{\&!sE$Xf!ze$Af!#_7&2\O2S3nO2O2S3og014`S3pg015;S3q!s],!uG%f2!#_5,O2O1S3rQ!sM+!#QZ&!sS-2!s;+Q2_!#NX%1S3sg015TS3t!sc-Z!s],!#S>&!sU'uQ10Q3rQ3sO2S3vg015op,1vf|f2f1O4O3!wQ'!zZ6[!xY$\f1!#73%3O2S3wO4!zq[!yt@:Q3>Q3_!#58'x!{FEg!#7=,!zU%!#7C$5!#7C'yQ3:O3!{Q8!tr:!tEIy!sw+!{bIi2;4__x!s:%;!w9,!x/$!#6f$!yq'f0Q2Wf2f0!xb&!z?&f!y2,f3!{z>;f!#h/+f3!zu%!{R&S3zO4i2<2Hc!tV$<Q3qQ3oO1S3{ei2=2Hx!s>$=i2>1!s1%>O7Q1nQ!#d\$3n!#d\/Q3e!#aK-!#6pg!#3i$S!#6`I{!#6`+Q3jQ!~k$!~G26!~G6t!~G4|!uF%oQ3p!|;%Q3tQ3uQ!|?$7L!|?$}!|?+3zO4!v_'{e!vQ%!vL/!#dw$3n!#dw/g018!#a&${!s3$:F!v[1!#h%,4Q!#W$%GO2S3|Q!#Vu+G!#5r'1H!#Vu13}!#V8%!#V`%G!#V`+!tj$0S3~!#VZ0H!#VZ140!#C,-g01;MS41!#mm'4!#D&'!#YH&O!s?$!s1'_!t_243!u=&2:O2S44!u=,!#7<$!#81$;!s\35!u=02:!u=446!u=0!sh0!sF$7Q4!xS,Q1xO2S48Q3Z!tw'x!u&,y!tL39!sb$!#nc/4:Q3R!sW'!s7$;!s4'h!se3<!se$?!se0=!sT'!#8L'Q!sh,N!sh3>!#Bm$!s%+!#31,!s%&g01<>S4?Q2wg01<^S4@g01=JS4A!sD%>3S4B!s1&\S4CQ!s%Cg01?;S4!#v_$4E!#Oy%4FO1S4GO1S4HO1S4IO1S4JO1S4KO1S4LO1S4MO2Q!tE$Q!t@$Q4K!s73JO2S4N!s4'DO2S4OO3S4PO3O3g01?ZS4QO2S4RQ!uI$Q4@!sg'N!sp1FO2S4S!s4'CQ!t~$2S4TO3O3Q!sk%U!sk'R!s/4!sAk@!td1CQ4M!xB%!s</LO2Q!uY%!tg&V!sw4!s/>V!s/4!s\P!v_5SQ!w;%W!t^+X!t$OX!s/4!s\P!wIt!sA~!sAO!vb~!vb4!yV~!yV4!vb~!vb,!#>e%O3!s$~!s$~!s$'!#GR2!s+-!#GY$6O2f4!#A;&O4f2!s>&5O2O4f1Q!#GuG2!#GuU!#G?$!#G6$;O2S4YQ3SO3S4ZQ3>!s?'7O2S4[!#BL'!swE4[Q3<O3S4\Q3>Q4Y!#G~4!u:n!ty&:!tnN!#J$2:O2S4]!#I{%S4^!u+~!u++\!u+N!t`&[!t`M!vOF!#[l&!sra\!srQ!#^-O8!#^-C!#Ot$!x9$4]Q!#WT8!#a/h!tp99!tpC!v>&_!te-!#RTVy!xn0!t\;:O6!up~!up1;!upDZ!upnY!upB<!upx!#Q:B!}v-S4_!}yG!v,i!tD-`!tDH!}U'!#3Ac!#T$$!wU-!sre!{;'S4a!sua8!s+-!#Y2$8O2!~r$!s6'>O2O3S4b!yi$]!u:3!y3Q!x^C!#9_+iO3S4c!xl0S4d!xo=!xBDc!xB4O8!s$9!#eFK;i2?4__x!s:%?i2@4__x!#li$@i2A4__x6!s4$A!s+$!#m'%i2B4__p!sv%Bi2C4__p!sj%Ci2D4__p!sP%D!#QfC!$>d&2f5!#ZP$4!#T-%2f4!#jC$5!#]|$!sM'6!sM%!#m'&2!#gD$4f1O2O2f6!sS4kO2f!#nE+2Q2Wf5!#g]$!sS'!s?$8!s}$Q1T!s8/k!s8+0f;Q11f5Q2Wf8!#hX,nQ10f!#Tr$2f:!t<%7!#_},8f:O2f>!sS-@!sS&<!u>%8!sS-9f<O2fA!sS,!#U^$f8!tb-2Wf;!s[%S4ef9!sd-:!sN'4e!u'$!sA%AQ1Of>O2S4fQ4f!sm%!s%$!u<%!#Z[%gf>!tB2<!tB+<!#jN$4hf=!t<->!sH'4h!t<+!#WR-!s+b!#c<1!s+$?!s+$@!s+$A!#s7-!s+$B!s+$C!s+$Df0Q1}Q3ZQ1mQ3RQ3m!#[8,!#Z]'!$P;'1@Fg01A`Q1Xf;f<f=f?f@fBfKfOfWfmfvp+01DOG!#aa$i2E7__sat4!#sj$Ei2F!s7&9!s7$Fi2G!s7%5!#b]$Gi2H!s7&!}E%Hi2I!s7&!}P%Ii2J!s7&3!s7$Ji2K!s7&!#c$$Ki2L!s7&!#u=$Li2M!s7&6!s7$Mi2N!s7&!#uY$NQ1reQ1rg01C3S4iQ1^Q2OQ4iQ1YQ1]!}E,!#N5%!#Wb1E!#W]+TQ4OO!#WU&!#N[+S4j!#tXe!#6L?h!s+-_!#6R%k!#7~%2:O2O3!#Gu1B!#FWbb!#7X/!#uRO!#=5+l!#7+O5!#uI-Q!#t^&f!#tW%4m!u`$f0!#4w+4gf!~;,!}/5!#u]1!$37%XQ3lO2!$FO-f9fz!#{{'!x|,j!#yu~!#yu%:Q3>Q4k!#:j'S4n!#>D`_!#KV8!tTDgQ!$:[%DQ3EQ1[O1!#zV,!x2[!#zU$0Q4m!#7O$oQ11f!#9A&Af2Q1\!w{F3m!ws2q!ws'O4!}|$`Q2NQ!}v4g01CN!s-%D7!s-&X!#uI%Q4TO3!~'$!~%2!$5yN!vqAg01E6Q3f!{r+p!wS+4p!voCS4q!v`$JQ1Kf0Q1OO3!s3&1!s3$!vL/S4rf0Q1_f8O!sj%7!v3$cQ2M!$&/^!zG-4d!xoY!x^$!$5a%a!}l%!xUN!#tA'4iQ1gQ2L!s/$eQ1fQ!$:qW4l!uG,l!wGEs!u;$AQ1O!#uX%!$Az$!u80S4tf0!$%I+m!wG+!$<bXG!}eP!$4T'4u!uDC!s\$N!#|%%TO2S4v!u=/!u:/7O2S4w!|m0iQ2KQ4qQ!y~%hfh!y~0mQ2J!ufeG!u9J!$D=0Q!tx'!tX$pQ2IQ3|Q3}Q3~Q!#wN0Q42Q43Q44Q45Q46Q47Q48Q49Q4:Q4<Q4=Q4>!#Hf2!#>M8GO2Q4WO3S4x!#m<%y!sP'!s/7!#f@1!#d88!#c~$!#c|'4O2S4z!#d#~!#d#%4[!#ct%{Q!#ayM=Q!#_sQ!#aUV{!#?e1!#PzE_!#AW&y!$64$3S4|!ty~!ty'!v-%!#R:,}!uQB|!#Wj1~O!#anq6!#anC!#>d$!vL+!#an-S50!t\C!#WPD!#6j,!#ES]!$2]&S51!#WLB!w;C!y9,i!#GQ1S52!#V?2!#V5L!s+$?!#A/3!#U#03!$0Q%!#F2$3M!$3_$!sF,4!sF%!#TK13!#TK$S53f4!sV12!$S$$54f3!sY+3!#US$!t$$S5!#U/%Q10f7Q11f4Q2Wf5!#T]'S56!#:n%7!#:x'5!#Gx'8O2S57!t=,7!#T|$!#T'-1a!#U5$S58!#RLQ!#R-<!#>A&t!#QM1Q1X!#:<+<f=f>fCfnfwp+01EO<!#8N$!s+$E!s+$F!s+$!#QZ$H!s+$I!s+$J!s+$K!s+$!xJ%M!s+$NQ4iQ1rQ2Hf0!s1$sQ2GfA!s1$wQ2F!s/$uQ1vQ4sQ!#>-$!$50&d!#>-aU!#?w+!#=YHWQ!#=O4!t['6O2S5!#T#$!#=O&zQ2E!#=O+yf_!#=O/}Q2D!u/d!$S_D!u/&!$R]0Q!tx'!tX$~Q2C!#=O^Q!#FbZ!#8=WT!#8=05:!#4$J<!#4$1O7S5;!vh+5;!#4#H!#3d/3V!#a7&3O!$@Y$!s?'Xf!~G$<Q11Q5!#aL%!}<5!#D$,!y`,<O!#Yr$!|dd21Q2B!#Bp~!#Bp$IO2Q4x!#O1&!sJ9H!#C<%!#C9$5=!sM&!s//!#C0A\f!s1'4zf3!$$:+!#B~y!y|%!#}5$!u%$>!#AAM5>!$#f$5?!z/2!#A6Y5:Q!#@4G!u_V!tq&!#CoH!#Aq$!v%+!t`E!#@ZE!#@8`!#^0$!wc-!t^B!#@WC5:Q!#?w~1Q3V!#>u/!$Y6$!#3@&!#36%3!#36$!#nR/kO2!s_'55!#nK%!#?-'4!#?-'8O2Q!#>|1!#lM%Q!#>kud!#>k6t!#>k~4iQ22Q2AfE!s1$4Q2@!#>W'!$_%'[!#<W-27Q2?Q!#:A[!#H:+!$b]D!#8p/3cQ!$aX6f0!$a&55!#8A&!u#$=Q2>!s/$9Q2<!y\&!#>dU!#i^V!#iG$8O2!#Hr1@Q35!|m-5@!v%H!{i+!#gt$8f0!#v0+28!#Zl2!yp+2<!vA+fV!#;S'!u~s!$pBB!#ek4E!#ek,S5!#3u-5A!v-Rf1!$TB$2;!~G%Af1!$OJ2!v--9!v-6O4f=O4!s$Ei2O3Am!|w%Oi2P3DZS!s3$Pi2Q3DZ!s@%Qi2R3DS!s3%Ri2S3I4!}_%Si2T3Z!s3&Ti2U3S!s3&UQ2Pei2V3Fa!$k7$Vi2W3Fa!$z;$Wf1f0O2n200100001012!s/$00i2X1!~L%Xi2Y2_H!sW$Yi2Z4Am_I!s4$Z!se+1!se3!sF$Xi2[4Am_S!s4$[!sTE\4Am_Z!s4$\!sTE]4Am_N!s4$]!sTE^4Am_F!s4$^!sTE_4Am_C!s4$_!sT?!v>%`3CI!yZ%`i2a3CI!w2%a!v}=!t6'b3CI!wR%b!t5Ec3CZ!t5%ci2d3CZ!t5%d!t5Ee3CZ!t5%e!sS?!t5%f3CS!t5%fi2g3CS!t5%g!t5Eh3CS!t5%h!uDEi4Cs!$+7%ii2j4Cs!$+S%j!t7Ek4Cs!%&1%k!sTEl4Cs!%&m%l!sT'1!tf<m1!xf%mo").
Qed.
End Lib.
End FXG.
