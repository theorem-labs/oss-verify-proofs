                                                                                                                   
                                                                                                                                                                                                                   
                                                                                                                   
                        
                                                                                                                                                                                                                 
                                                                                                                   
                                                                                                                   
                                                                                                                 
                                                                                                                 
                                                                                                                  
                                                                                                      
                                                                                                                  
                                                                                                                   
                                                                                                                 
                                                                                                                  
                                                                                                                 
                                                                                            
                                                                                                             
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflCtx6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflArmLib6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflNeed6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflDec6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_Len3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflCallC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenWa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflOpen6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflTab6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflTab6b. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenS1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenS2a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_LenS3a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflMemS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_Di1a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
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

Section L1.
  Variable v : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.icvA.
  Hypothesis C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v.
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis FP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.IAFP v RNG.
  Local Abbreviation sp := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v). Local Abbreviation ZP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_ZP v). Local Abbreviation S := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_S v).
  Local Abbreviation I0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_I0 v). Local Abbreviation NI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NI v). Local Abbreviation NO := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_NO v).
  Local Abbreviation FA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.fa_ofA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ca_sp v)).

  Hypothesis KBACK : forall (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (Mb : word -> option byte) (x : Z), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w Mb ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) <= NO ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.wset_s w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_s w) x)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 7164)) (Z_to_le_bytes 4 x)).
                                                         
  Hypothesis KTMP : forall (w : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iw) (Mb : word -> option byte) (x : Z), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ictxA v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w Mb ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w) <= NO ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v w (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes Mb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 320)) (Z_to_le_bytes 8 x)).

                                                                                           
  Definition L1REG (s1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) (r1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs) (here : Z) (Rb R1 : bvmap 5 word) : Prop :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r1)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 31 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (8 * OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r1)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w here)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w here / 2 ^ 8)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflTab6a.ctab6a v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lencode s1)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 17 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 1
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.ones (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s1))
    /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 22; 23; 28; 29; 30; 31]%bv = false ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R1 q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr Rb q).

  Lemma cell8_mod : forall (Mb : word -> option byte) a x,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb a 8 x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs Mb a 8 (x mod 2 ^ 64).
  Proof. intros Mb a x H. unfold cell in *. rewrite Z_to_le_bytes_mod64 by lia. exact H. Qed.

  Local Ltac fsl FS := apply FS; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.ia_fslots; cbn [In]; repeat (first [left; reflexivity | right]).

  Lemma len1A : forall s c r Rb Mb,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LEN -> (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r < 6 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_left r < 258 \/ 8 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflA_Len3.len_facts (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflFr6a.iaU v) s c ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.RINV NI NO r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LMEMA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Mb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LXA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenWa.LFIXA7 v Rb -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.LVARSA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) Rb ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r ->
    match OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.DECODE1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lencode s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back s 0) c r) with
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARun here w1 => exists r1 R1, w1 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back s 0) c r1
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LEN)) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
             (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS1a.ials_B) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS1a.ials_mem Mb FA S) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        /\ L1REG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back s 0) r1 here Rb R1
        /\ here = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_at (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_back s 0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lencode s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_hold r1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s))
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits here <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_bits r1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInv.RINV NI NO r1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvRun.same5 r r1 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateInvRun.tcons r r1
        /\ 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r1
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ALeave w1 => exists R1,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst Rb (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_arm OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.LEN)) Mb OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.pca_leave) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS2a.iap_dry_mem (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS1a.ials_mem Mb FA S) FA (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflCtx6a.loop_postA v (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.mkW s c r) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.SLeave w1 R1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS2a.iap_dry_mem (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_LenS1a.ials_mem Mb FA S) FA (I0 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_next r) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_have r))
        /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.w_r w1) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_put r
    | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ARet _ _ => False
    end.
  Proof using C FP KBACK KTMP.
    intros s c r Rb Mb Hmode Hslow HD RI HM HX HF HV N4.
    destruct HD as (Hsane & Hwh & Hwn & Hwl & Hws & Hwb & CI & (extL & TL & HextL) & Hlofs & _).
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.cv_NI OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.cv_NO OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.cv_WN iaU] in *.
    pose proof RI as (R1' & R2' & R3' & R4' & R5' & R6' & R7' & R8' & R9' & R10' & R11').
    pose proof (ia_I0 v C) as (CI1 & CI2 & CI3). pose proof (ia_P0 v C) as (CP1 & CP2 & CP3).
    pose proof (ia_am v C) as (_ & _ & _ & _ & _ & Am_I & _).
    assert (HI47 : I0 + NI <= 2 ^ 47) by (clear - Am_I; unfold amem_rng, SHB, HIGHMEM_LO in Am_I; lia).
    pose proof (ia_open v RNG (mkW s c r) Mb C FP HM) as OP.
    destruct OP as [[FA0 FA1] [S0 S1] ZPb DSF _ _ AmF AmS AmZ ZS _ FS WW Rf Rs Rsh Rz Rzsh].
    pose proof (tab_ok_root _ _ _ _ TL) as (Rt1 & Rt2 & Rt3).
    assert (Hn0 : 0 < cext (is_lencode s)) by (pose proof (Z.pow_pos_nonneg 2 (is_lenbits s) ltac:(lia) ltac:(lia)); lia).
    pose proof (ctab6a_cells v (mkW s c r) Mb (is_lencode s) HM Hlofs) as TAB. cbn [w_s] in TAB.
    pose proof (ia_tab_sh v C RNG (mkW s c r) Mb (is_lencode s) FP HM Hlofs Hn0)
      as (A0 & An & AmA & ZA & RA & RAsh & DAF & DAB).
    unfold LFIXA7 in HF.
    destruct HF as (F2 & F8 & F9 & F18 & F21 & F27 & F24 & F15 & F3 & F4 & F1).
    destruct HV as (V17 & V23 & V5). cbn [w_r] in V17, V23, V5.
    assert (C216 : cell s6a_segs Mb (FA + 216) 8 (S + 7164)) by fsl FS.
    assert (C200 : cell s6a_segs Mb (FA + 200) 8 (S + 120)) by fsl FS.
    assert (C192 : cell s6a_segs Mb (FA + 192) 8 (S + 136)) by fsl FS.
    pose proof (la_nextc _ _ _ HM) as C536. pose proof (la_leftc _ _ _ HM) as C496. cbn [w_r] in C536, C496.
    pose proof (isl_lencode s6a_segs IA_LENFIX IA_DISTFIX Mb S _ _ (la_sc _ _ _ HM)) as C104.
    pose proof (isl_lenbits s6a_segs IA_LENFIX IA_DISTFIX Mb S _ _ (la_sc _ _ _ HM)) as C120.
    cbn [is_lencode is_lenbits iset_head w_s] in C104, C120.
    assert (WB : forall x : word, S + 7164 <= bv_unsigned x < S + 7168 -> Mb x <> None)
      by (intros x Hx; apply WW; right; left; lia).
    assert (W320 : forall x : word, FA + 320 <= bv_unsigned x < FA + 328 -> Mb x <> None)
      by (intros x Hx; apply WW; left; lia).
    assert (Hix : BITSv (ir_hold r) (is_lenbits s) < cext (is_lencode s))
      by (pose proof (BITSv_bound (ir_hold r) (is_lenbits s) ltac:(lia)); lia).
    assert (Hh64 : 0 <= ir_hold r < 2 ^ 64)
      by (split; [lia|]; apply (Z.lt_le_trans _ (2 ^ ir_bits r)); [lia | apply Z.pow_le_mono_r; lia]).
    pose proof (ials_slow RNG Mb Rb FA (ir_have r) (ir_left r) (ir_bits r)) as SL. feed SL sd.
    destruct SL as (R0 & Ms0 & Fr0).
    assert (G : forall q, reg_in q [10; 11]%bv = false -> getr R0 q = getr Rb q) by exact Fr0.
    assert (H9 : getr R0 9 = zw FA) by (rewrite G by reflexivity; exact F9).
    assert (H23 : getr R0 23 = zw (ir_hold r)) by (rewrite G by reflexivity; exact V23).
    assert (H5 : getr R0 5 = zw (ir_bits r)) by (rewrite G by reflexivity; exact V5).
    assert (H17 : getr R0 17 = zw (ir_have r)) by (rewrite G by reflexivity; exact V17).
    assert (H21 : getr R0 21 = zw SHB) by (rewrite G by reflexivity; exact F21).
    pose proof (KBACK (mkW s c r) Mb 0 C HM ltac:(cbn [w_r]; lia)) as HMb. cbn [wset_s w_s] in HMb.
    assert (Rput : 0 <= ir_put r <= NO) by lia.
    pose proof (KTMP (mkW (iset_back s 0) c r) (wbytes Mb (zw (S + 7164)) (Z_to_le_bytes 4 0))
                  ((S + 7164) / 2 ^ 3 + 2147450880) C HMb Rput) as HM1.
    unfold DECODE1. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflDec6.DECODE_k_S.
    cbv beta.
    assert (TABc : cells s6a_segs Mb (ctab6a v (is_lencode s)) 4 4 (cext (is_lencode s))
                     (code_at (iset_back s 0) (is_lencode s))) by (intros i Hi; rewrite code_at_cat; exact (TAB i Hi)).
    assert (Hlb : 1 <= is_lenbits s <= 15) by lia.
    destruct (Z.leb_spec (code_bits (code_at (iset_back s 0) (is_lencode s) (BITSv (ir_hold r) (is_lenbits s))))
                         (ir_bits r)) as [Hcb|Hcb].
    -                              
      pose proof (@ials_entry_hit fx Mb R0 FA S (ctab6a v (is_lencode s)) (cext (is_lencode s)) (ir_hold r)
                    (ir_bits r) (is_lenbits s) (I0 + ir_next r) (ir_have r)
                    (code_at (iset_back s 0) (is_lencode s)) RNG) as EH.
      feed EH sd.
      destruct EH as (R1 & Ms1 & Q16 & Q19 & Q5 & Q15 & Q31 & Q6 & Q28 & Q11 & Q17 & Q7 & Q22 & Q14 & Q20 & Q30
                      & Q12 & Q29 & Qf).
      exists r, R1. split; [reflexivity|]. split; [eapply mstepsF_trans; [exact Ms0 | exact Ms1]|].
      split.
      + unfold L1REG, InflA_Di1a.here_w; cbn [is_lencode is_lenbits iset_back].
        split; [exact Q28|]. split; [exact Q11|]. split; [exact Q31|]. split; [exact Q6|]. split; [exact Q7|].
        split; [exact Q5|]. split; [exact Q15|]. split; [rewrite Qf by reflexivity; exact H23|].
        split; [exact Q30|]. split; [exact Q12|]. split; [exact Q29|]. split; [exact Q16|]. split; [exact Q17|].
        split; [rewrite Q19; apply ia_mask_ones; lia|].
        intros q Hq. rewrite Qf by (eapply reg_in_sub; [| exact Hq]; reflexivity).
        apply G. eapply reg_in_sub; [| exact Hq]; reflexivity.
      + split; [reflexivity|]. split; [exact Hcb|]. split; [exact RI|].
        split; [apply same5_refl | split; [apply tcons_refl | exact N4]].
    -                          
      pose proof (@ials_entry_miss fx Mb R0 FA S (ctab6a v (is_lencode s)) (cext (is_lencode s)) (ir_hold r)
                    (ir_bits r) (is_lenbits s) (I0 + ir_next r) (ir_have r)
                    (code_at (iset_back s 0) (is_lencode s)) RNG) as EM.
      feed EM sd.
      destruct EM as (R1 & Ms1 & Q16 & Q19 & Q5 & Q15 & Q31 & Q6 & Q28 & Q11 & Q17 & Q7 & Q22 & Q14 & Q20 & Qf).
      unfold ials_mem in *.
      set (M1 := wbytes (wbytes Mb (zw (S + 7164)) (Z_to_le_bytes 4 0)) (zw (FA + 320))
                   (Z_to_le_bytes 8 ((S + 7164) / 2 ^ 3 + 2147450880))) in *.
      set (s1 := iset_back s 0) in *.
      pose proof (ia_open v RNG (mkW s1 c r) M1 C FP HM1) as OP1.
      destruct OP1 as [_ _ _ _ _ _ _ _ _ _ ZZ1 FS1 WW1 _ _ _ _ _].
      assert (C416 : cell s6a_segs M1 (FA + 416) 8 (shadow_of (ZP + 24))) by fsl FS1.
      pose proof (cell8_mod _ _ _ (la_retc _ _ _ HM1)) as C264. cbn [w_r] in C264.
      pose proof (la_nextc _ _ _ HM1) as C536m. cbn [w_r] in C536m.
      assert (W536 : forall x : word, FA + 536 <= bv_unsigned x < FA + 544 -> M1 x <> None)
        by (intros x Hx; apply WW1; left; lia).
      pose proof (ctab6a_cells v (mkW s1 c r) M1 (is_lencode s) HM1 Hlofs) as TAB1. cbn [w_s] in TAB1.
      assert (TAB1c : cells s6a_segs M1 (ctab6a v (is_lencode s)) 4 4 (cext (is_lencode s)) (code_at s1 (is_lencode s)))
        by (intros i Hi; rewrite code_at_cat; exact (TAB1 i Hi)).
      pose proof (ia_tab_sh v C RNG (mkW s1 c r) M1 (is_lencode s) FP HM1 Hlofs Hn0)
        as (_ & _ & AmA1 & ZA1 & _ & _ & _ & _).
      pose proof (la_in _ _ _ HM1) as IN1. cbn [w_c] in IN1.
      pose proof (la_sh _ _ _ HM1) as (_ & _ & ZI1 & _).
      pose proof (fa_in v RNG FP) as RIn.
      assert (RIsh : 0 < NI -> rng RNG (shadow_of I0) (Z.of_nat (nshz I0 NI)))
        by (intros H4; apply (fa_sh v RNG FP); right; left; split; [reflexivity | exact H4]).
      assert (HNEED : forall i, 0 <= i < 2 ^ is_lenbits s -> code_bits (code_at s1 (is_lencode s) i) <= 15).
      { intros i Hi. rewrite code_at_cat. subst s1. cbn [iset_back is_codes].
        pose proof (tab_root_entry LENS _ _ _ i TL Hi) as (B & _). lia. }
      assert (K9 : getr R1 9 = zw FA) by (rewrite Qf by reflexivity; exact H9).
      assert (K21 : getr R1 21 = zw SHB) by (rewrite Qf by reflexivity; exact H21).
      assert (K19 : getr R1 19 = zw (Z.ones (is_lenbits s))) by (rewrite Q19; apply ia_mask_ones; lia).
      assert (Hn2 : 2 ^ is_lenbits s <= cext (is_lencode s)) by lia.
      assert (HI0 : 0 < I0 /\ I0 + NI <= 2 ^ 47) by lia.
      assert (Hnx0 : 0 <= I0 + ir_next r /\ I0 + ir_next r + ir_have r < 2 ^ 63) by lia.
      assert (IJS0 : IJS R1 I0 (ir_bits r) (ir_have r) r R1).
      { unfold IJS, ia_frame. split; [reflexivity|]. split; [exact Q28|]. split; [exact Q11|]. split; [exact Q31|].
        split; [exact Q6|]. split; [exact Q7|]. split; [exact Q5|]. split; [exact Q15|].
        split; [rewrite Qf by reflexivity; exact H23|]. intros q _. reflexivity. }
      pose proof (@ia_len1_loop fx M1 RNG R1 FA ZP (ctab6a v (is_lencode s)) (cext (is_lencode s)) (is_lenbits s)
                    I0 NI NO (I0 + ir_next r) (ir_bits r) (ir_have r) (ir_ret r mod 2 ^ 64) s1 (is_lencode s) c)
        as LP.
      feed LP sd.
      specialize (LP 7%nat r R1 IJS0 RI Hcb ltac:(cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia)).
      destruct ((PULLBYTE ;; DECODE_k 7 (is_lencode s) (fun hold => BITSv hold (is_lenbits s)) code_bits)%am
                  (mkW s1 c r)) as [here w1 | w1 | rc w1]; [| | exact LP].
      + destruct LP as (r1 & R2 & -> & Ms2 & HJE & RI1 & S5 & T5 & Eh & Hb1).
        destruct HJE as (N41 & E28 & E11 & E31 & E6 & E7 & E5 & E15 & E23 & E30 & E12 & E29 & EF).
        unfold ia_frame in EF.
        pose proof RI1 as (Q1'' & _).
        exists r1, R2. split; [reflexivity|].
        split; [eapply mstepsF_trans; [exact Ms0 | eapply mstepsF_trans; [exact Ms1 | exact Ms2]]|].
        split.
        * unfold L1REG; subst s1; cbn [is_lencode is_lenbits iset_back].
          split; [exact E28|]. split; [exact E11|]. split; [exact E31|]. split; [exact E6|]. split; [exact E7|].
          split; [exact E5|]. split; [exact E15|]. split; [exact E23|].
          split; [rewrite Eh; exact E30|]. split; [rewrite Eh; exact E12|]. split; [rewrite Eh; exact E29|].
          split; [rewrite EF by reflexivity; exact Q16|]. split; [rewrite EF by reflexivity; exact Q17|].
          split; [rewrite EF by reflexivity; exact K19|].
          intros q Hq. rewrite EF by (eapply reg_in_sub; [| exact Hq]; reflexivity).
          rewrite Qf by (eapply reg_in_sub; [| exact Hq]; reflexivity).
          apply G. eapply reg_in_sub; [| exact Hq]; reflexivity.
        * split; [exact Eh|]. split; [lia|]. split; [exact RI1|]. split; [exact S5 | split; [exact T5 | exact Q1'']].
      + destruct LP as (r1 & R2 & -> & Ms2 & HJD & RI1 & S5 & T5 & Hz & Hb1).
        destruct HJD as (D5 & D17 & D26 & D23 & DF).
        pose proof RI1 as (Q1'' & Q2'' & Q3'' & Q4'' & Q5'' & Q6'' & Q7'' & Q8'' & Q9'' & Q10'' & Q11'').
        destruct S5 as (S5a & S5b & S5c & S5d & S5e). unfold tcons in T5.
        exists R2.
        split; [eapply mstepsF_trans; [exact Ms0 | eapply mstepsF_trans; [exact Ms1 | exact Ms2]]|].
        split; [|cbn [w_r]; exact S5a].
        pose proof HX as HX'. destruct HX as (HXw & HXb & HXl & HXf & HXi & HXr & HXm & HXh & HXk & HXg).
        cbn [w_s w_r w_c] in HXw, HXb, HXl, HXf, HXi, HXr, HXm, HXh, HXk, HXg.
        unfold loop_postA, InflCallC.lfix. split; [|split; [|split]].
        * assert (EN : I0 + ir_next r + ir_have r = I0 + ir_next r1) by lia.
          pose proof (InflMemS6a.lmemA_next v (mkW s1 c r) r1 M1 C HM1 S5a S5d S5e S5b ltac:(cbn [w_r]; lia)) as HML.
          cbn [wset_r w_s w_c w_r] in HML |- *.
          exists (ir_ret r1). unfold iap_dry_mem. rewrite EN. destruct r1; exact HML.
        * apply LXA_U.
          apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflArmLib6.LX_step0 (iaU v) s c r s1 c r1 HX'); subst s1; cbn [is_mode is_wrap is_wbits is_flags
                   is_havedict is_back iset_back]; try reflexivity; rewrite ?Hmode.
          all: first [ exact S5c | rewrite S5e; exact HXr | exact HXm | unfold LEN, HEAD; discriminate
                     | unfold LEN, BAD; discriminate | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.live_mode, LEN, SYNC; discriminate
                     | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.bk_ok, LEN, LENEXT, DIST; split; intros Hc; discriminate Hc ].
        * subst s1. split; [reflexivity | split; reflexivity].
        * unfold LREGA_leave, LFIXLA, LVARSA; cbn [w_r].
          assert (KP : forall q, reg_in q [5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 22; 23; 26; 28; 29; 30;
                                           31]%bv = false -> getr R2 q = getr Rb q).
          { intros q Hq. rewrite DF by (eapply reg_in_sub; [| exact Hq]; reflexivity).
            rewrite Qf by (eapply reg_in_sub; [| exact Hq]; reflexivity).
            apply G. eapply reg_in_sub; [| exact Hq]; reflexivity. }
          split; [|split].
          -- split; [rewrite KP by reflexivity; exact F2|]. split; [rewrite KP by reflexivity; exact F8|].
             split; [rewrite KP by reflexivity; exact F9|]. split; [rewrite KP by reflexivity; exact F18|].
             split; [rewrite KP by reflexivity; exact F21|]. split; [rewrite KP by reflexivity; exact F27|].
             split; [rewrite KP by reflexivity; exact F24|]. split; [rewrite KP by reflexivity; exact F3|].
             split; [rewrite KP by reflexivity; exact F4 | rewrite KP by reflexivity; exact F1].
          -- split; [rewrite D17, Hz; reflexivity|]. split; [exact D23 | exact D5].
          -- rewrite D26, S5e. apply zw_eqm. rewrite Zmod_mod. reflexivity.
  Qed.
End L1.
End FXG.
