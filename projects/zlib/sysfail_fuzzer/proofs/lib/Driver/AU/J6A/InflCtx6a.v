(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate
  InflateInv InflateInvC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA Require Import IbCtx6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require MsgA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflCallC.    
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.

 
Definition pca_inflate : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate.
Definition pca_disp : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0x4c4)).     
Definition pca_leave : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0x5640)).   
Definition pca_ret : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0x59fc)).     
Definition pca_default : Z := (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0x5c10)).   
 
Definition pca_arm (m : Z) : Z :=
  if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.HEAD then (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0x520))
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.FLAGS then (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0x85c))
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.TIME then (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0x8e4))
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.OS then (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0x6e8))
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.EXLEN then (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0xbe8))
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.EXTRA then (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0x250c))
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.NAME then (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0x2d28))
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.COMMENT then (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0x300c))
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.HCRC then (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0x32c8))
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.DICTID then (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0xb64))
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.DICT then (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0xf68))
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.TYPE then (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0x100c))
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.TYPEDO then (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0x101c))
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.STORED then (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0xc60))
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.COPY_ then (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0x1218))
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.COPY then (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0x1234))
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.TABLE then (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0xcf4))
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.LENLENS then (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0x5d8))
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.CODELENS then (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0x17b0))
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.LEN_ then (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0x3608))
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.LEN then (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0x3624))
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.LENEXT then (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0x624))
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.DIST then (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0x3c74))
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.DISTEXT then (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0x604))
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.MATCH then (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0x41f0))
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.LIT then (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0xad8))
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.CHECK then (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0xd7c))
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.LENGTH then (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0x2924))
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.DONE then (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0x5b2c))
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.BAD then (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0x5630))
  else if m =? OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.MEM then (addr! (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_inflate + 0x5c08))
  else pca_default.

 
Definition IA_SAVE : Z := 672.
 
Notation IA_SLOTS := (544)%Z (only parsing).
Definition ia_saved : list (Z * Z) :=
  [(1, 664); (8, 656); (9, 648); (18, 640); (19, 632); (20, 624); (21, 616); (22, 608); (23, 600);
   (24, 592); (25, 584); (26, 576); (27, 568)].
Definition fa_ofA (sp : Z) : Z := Z.land (sp - IA_SAVE) (-32).
 
Definition IA_NFR : Z := 64.
Definition IA_CSTK : Z := 16384.
 
Definition IA_LENFIX : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_lenfix.
Definition IA_DISTFIX : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_distfix.
Definition IA_ORDER : Z := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_inflate__order.
 
Definition ia_hbuf_sh : list byte :=
  map (Z_to_bv 8) [0xf1; 0xf1; 0xf1; 0xf1; 4; 0xf3; 0xf3; 0xf3].

Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Record icvA : Type := ICVA {
  ca_sp : Z;               
  ca_R0 : bvmap 5 word;    
  ca_ZP : Z;               
  ca_S : Z;                
  ca_I0 : Z;               
  ca_P0 : Z;               
  ca_WB : Z;               
  ca_NI : Z;               
  ca_NO : Z;               
  ca_WN : Z;               
  ca_flush : Z;
  ca_TOT0 : Z;
  ca_fa : Z; ca_ff : Z; ca_opq : Z;    
  ca_NF : Z;               
  ca_CSP : Z;              
  ca_SCR : list (Z * Z);   
  ca_FK : Z;               
   
  ca_L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout;
  ca_LB : list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock;
   
  ca_hd : Z }.

Section Ctx.
  Variable v : icvA.
  Local Abbreviation sp := (ca_sp v). Local Abbreviation R0 := (ca_R0 v). Local Abbreviation ZP := (ca_ZP v).
  Local Abbreviation S := (ca_S v). Local Abbreviation I0 := (ca_I0 v). Local Abbreviation P0 := (ca_P0 v).
  Local Abbreviation WB := (ca_WB v). Local Abbreviation NI := (ca_NI v). Local Abbreviation NO := (ca_NO v).
  Local Abbreviation WN := (ca_WN v). Local Abbreviation flush := (ca_flush v). Local Abbreviation TOT0 := (ca_TOT0 v).
  Local Abbreviation ZA := (ca_fa v). Local Abbreviation ZF := (ca_ff v). Local Abbreviation OPQ := (ca_opq v).
  Local Abbreviation NF := (ca_NF v). Local Abbreviation CSP := (ca_CSP v). Local Abbreviation FK := (ca_FK v).
  Local Abbreviation FA := (fa_ofA (ca_sp v)).
  Local Abbreviation CS := (ca_CSP v - IA_CSTK).

   
  Record ictxA : Prop := ICTXA {
    ia_ret : bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R0 1) mod 2 = 0;
    ia_sp : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi + IA_SAVE + 32 <= sp /\ sp < 2 ^ 63 /\ sp mod 16 = 0 /\ sp <= 2 ^ 47;
    ia_NF : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= NF /\ NF + IA_NFR <= 2 ^ 47 /\ NF mod 32 = 0;
    ia_CSP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi + IA_CSTK <= CSP /\ CSP <= 2 ^ 47 /\ CSP mod 16 = 0;
    ia_ZP : 0 < ZP /\ ZP + 112 < 2 ^ 63 /\ ZP mod 8 = 0;
    ia_S : 0 < S /\ S + 7176 < 2 ^ 63 /\ S mod 16 = 0;
    ia_I0 : 0 < I0 /\ I0 + NI < 2 ^ 63 /\ 4 <= NI < 2 ^ 31;    
    ia_P0 : 0 < P0 /\ P0 + NO < 2 ^ 63 /\ 0 <= NO < 2 ^ 31;
    ia_WB : 0 <= WB /\ WB + WN < 2 ^ 63 /\ (WN = 0 /\ WB = 0 \/ 0 < WN <= 2 ^ 23 /\ 0 < WB /\ WB mod 16 = 0);
    ia_flush : 0 <= flush <= 6;
    ia_TOT0 : 0 <= TOT0 < 2 ^ 64;
    ia_hooks : 0 <= ZA < 2 ^ 64 /\ 0 <= ZF < 2 ^ 64 /\ 0 <= OPQ < 2 ^ 64;
     
    ia_d_fN : NF + IA_NFR <= FA \/ sp <= NF;
    ia_d_fC : CSP <= FA \/ sp <= CS;
    ia_d_NC : NF + IA_NFR <= CS \/ CSP <= NF;
     
    ia_d_sZ : forall x, ZP <= x < ZP + 112 -> ~ (CS <= x < CSP) /\ ~ (FA <= x < sp) /\ ~ (NF <= x < NF + IA_NFR);
    ia_d_sS : forall x, S <= x < S + 7176 -> ~ (CS <= x < CSP) /\ ~ (FA <= x < sp) /\ ~ (NF <= x < NF + IA_NFR);
    ia_d_sI : forall x, I0 <= x < I0 + NI -> ~ (CS <= x < CSP) /\ ~ (FA <= x < sp) /\ ~ (NF <= x < NF + IA_NFR);
    ia_d_sP : forall x, P0 <= x < P0 + NO -> ~ (CS <= x < CSP) /\ ~ (FA <= x < sp) /\ ~ (NF <= x < NF + IA_NFR);
    ia_d_sW : forall x, WB <= x < WB + WN -> ~ (CS <= x < CSP) /\ ~ (FA <= x < sp) /\ ~ (NF <= x < NF + IA_NFR);
    ia_d_ZS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.sep ZP 112 S 7176;
    ia_d_ZI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.sep ZP 112 I0 NI;
    ia_d_ZO : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.sep ZP 112 P0 NO;
    ia_d_ZW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.sep ZP 112 WB WN;
    ia_d_SI : 0 < NI -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.sep S 7176 I0 NI;
    ia_d_SP : 0 < NO -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.sep S 7176 P0 NO;
    ia_d_SW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.sep S 7176 WB WN;
    ia_d_IP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.sep I0 NI P0 NO;
    ia_d_IW : 0 < NI -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.sep I0 NI WB WN;
    ia_d_PW : 0 < NO -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymAux.sep P0 NO WB WN;
     
    ia_o_Z : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= ZP;
    ia_o_S : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= S;
    ia_o_I : 0 < NI -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= I0;
    ia_o_P : 0 < NO -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= P0;
    ia_o_W : 0 < WN -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.img_hi <= WB;
     
    ia_am : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng CS IA_CSTK /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng FA (sp - FA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng NF IA_NFR /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng ZP 112 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng S 7176
            /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng I0 NI /\ (0 < NO -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng P0 NO) /\ (0 < WN -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng WB WN) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng IA_LENFIX 2048
            /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng IA_DISTFIX 128 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng IA_ORDER 38 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHGOT 8 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.amem_rng OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.A_SHVAR 8;
     
    ia_sh_CN : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of CS + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz CS IA_CSTK) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of NF \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of NF + 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of CS;
    ia_sh_Cx : forall P len, (P, len) = (ZP, 112) \/ (P, len) = (S, 7176) \/ (P, len) = (I0, NI) \/ (P, len) = (P0, NO)
                             \/ (P, len) = (WB, WN) \/ (P, len) = (IA_LENFIX, 2048) \/ (P, len) = (IA_DISTFIX, 128)
                             \/ (P, len) = (IA_ORDER, 38) ->
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of CS + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz CS IA_CSTK) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz P len) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of CS;
    ia_CShi : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LayoutA.HIGHMEM_LO <= CS;
    ia_W8 : (WB + WN) mod 8 = 0;
     
    ia_FK : 0 <= FK < 2 ^ 63 }.

   
  Definition ia_fslots : list (Z * Z) :=
    

    [(24, ZP + 32); (32, S + 32); (40, S + 68); (48, S + 680); (160, NF + 32); (72, S + 7168); (88, S + 1384);
     (96, S + 808); (104, S + 160); (112, S + 24); (120, S + 144); (144, S + 152); (152, S + 148); (64, S + 88);
     (80, S + 7160); (56, S + 80); (136, S + 76); (208, S + 128); (176, flush - 5); (192, S + 136); (128, S + 140);
     (200, S + 120); (168, S + 116); (184, S + 112); (432, S + 156); (224, ZP + 48); (368, flush); (216, S + 7164);
     (248, S + 72); (240, ZP + 40); (256, S + 96); (312, ZP + 24); (392, ZP + 8); (272, S + 48);
     (280, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (ZP + 32)); (288, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (ZP + 8)); (296, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 96)); (304, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of ZP);
     (336, S + 12); (344, NI - 4); (328, ZP + 96); (416, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (ZP + 24)); (376, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 104)); (384, S + 104);
     (400, S + 16); (472, S + 168); (352, S + 40); (480, S + 8); (448, S + 28); (504, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of (S + 8));
     (440, -16180); (520, S + 108); (528, S + 56); (488, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.BAD); (560, NF); (408, FK); (360, S); (456, - (S + 168) - 1)].
  

  Definition iframeA (M : word -> option byte) : Prop :=
    (forall r o, In (r, o) ia_saved -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (sp - IA_SAVE + o) 8 (bv_unsigned (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R0 (Z_to_bv 5 r))))
    /\ (forall o c, In (o, c) ia_fslots -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + o) 8 c).

   
  Definition izsA (M : word -> option byte) (c : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.icall) : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (ZP + 0) 8 (I0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_next_in c) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (ZP + 8) 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_avail_in c)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (ZP + 16) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_total_in c)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (ZP + 24) 8 (P0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_next_out c) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (ZP + 32) 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_avail_out c)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (ZP + 40) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_total_out c)
    /\ (exists ma, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (ZP + 48) 8 ma /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.MsgA.msgA_ok (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_msg c) ma)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (ZP + 56) 8 S
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (ZP + 64) 8 ZA /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (ZP + 72) 8 ZF /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (ZP + 80) 8 OPQ
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (ZP + 96) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_adler c)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (ZP + 88) 4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_data_type c).

   
  Definition iashA (M : word -> option byte) : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M S 7176 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M ZP 112
    /\ (0 < NI -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M I0 NI) /\ (0 < NO -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M P0 NO) /\ (0 < WN -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M WB WN)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M IA_LENFIX 2048 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M IA_DISTFIX 128 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M IA_ORDER 38
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Arr.u8ro OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of NF) ia_hbuf_sh
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.StackA.stk_shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M CSP IA_CSTK.

   
  Record LMEMA (w : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iw) (M : word -> option byte) : Prop := LMA {
    la_rod : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6BA.IbCtx6a.roda_clear M;
    la_sc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.ISLayout.isl_scalars OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs IA_LENFIX IA_DISTFIX M S (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S.ISLayout.ISP ZP WB) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iset_head (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w) (ca_hd v));    
    la_lens : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (S + 168) 2 2 320 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_lens (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w)));
    la_work : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (S + 808) 2 2 288 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_work (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w)));
    la_codes : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (S + 1384) 4 4 1444 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_codes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w)));
    la_win : WN <> 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M WB 1 1 WN (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w)));
    la_in : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M I0 1 1 NI (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_input (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_c w)));
    la_out : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M P0 1 1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_outbuf (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_c w)));
    la_zs : izsA M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_c w);
    la_fr : iframeA M;
     
    la_putc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 464) 8 (P0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w));
    la_nextc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 536) 8 (I0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_next (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w));
    la_outc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 424) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_out (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w));
    la_retc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 264) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_ret (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w));
    la_leftc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 496) 8 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_left (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w));
    la_sh : iashA M;
    la_rt : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA M;
    la_inv : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M;
    la_awin : (0 < WN -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win M WB WN) /\ (0 < NI -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win M I0 NI)
              /\ (0 < NO -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win M P0 NO);
    la_map_f : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped M FA (sp - FA);
    la_map_N : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped M NF IA_NFR;
    la_map_Z : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped M ZP 112;
    la_map_S : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped M S 7176;
    la_map_P : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped M P0 NO;
    la_map_W : WN <> 0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped M WB WN;
    la_map_cs : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped M CS IA_CSTK }.

   
  Definition live_modeA (m : Z) : Prop := m <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.SYNC.
  Definition bk_okA (m bk : Z) : Prop := (m = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.LENEXT -> 0 <= bk <= 64) /\ (m = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.DIST -> 0 <= bk <= 128).
  Definition LXA (w : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iw) : Prop :=
    let s := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w in let c := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_c w in let r := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w in
    (((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wrap s = 5 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wrap s = 1) \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wrap s = 0 /\ 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wbits s))
     \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wrap s = 2 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wrap s = 3 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wrap s = 6 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wrap s = 7))
    /\ (((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wbits s = 0 /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.HEAD \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.BAD)) \/ 8 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wbits s <= 23)
        /\ (WN = 0 \/ (1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wbits s /\ WN = 2 ^ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wbits s))) /\ live_modeA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_mode s)
    /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_flags s = 0 \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_flags s = -1 /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.HEAD \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.BAD) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_out r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_left r)
        \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_flags s = -1 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wrap s = 0)
        \/ ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wrap s = 2 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wrap s = 3 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wrap s = 6 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wrap s = 7) /\ - 2 ^ 31 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_flags s < 2 ^ 31))
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_in r = NI /\ - 2 ^ 31 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_ret r < 2 ^ 31
    /\ - 1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_msg c <= 27
    /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_havedict s = 0 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_havedict s = 1)
    /\ bk_okA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_mode s) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_back s)
    /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_mode s = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.FLAGS -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wrap s = 2 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wrap s = 3 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wrap s = 6 \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wrap s = 7).

   
  Definition LFIXA (R : bvmap 5 word) : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw CSP /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 8 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sp /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ZP /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 27 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw NF /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of NF)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 15 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (S + 8)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 3 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R0 3 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 4 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R0 4 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FK.
  

  #[using="v"]
  Definition LVARSA (w : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iw) (R : bvmap 5 word) : Prop :=
    let r := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w in
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 17 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_have r) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 23 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_hold r) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 5 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_bits r).
  

  Definition LREGA_arm (w : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iw) (R : bvmap 5 word) : Prop :=
    LFIXA R /\ LVARSA w R /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 26 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (-3) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 10 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.shiftr (S + 108) 3).
  

  Definition LFIXLA (R : bvmap 5 word) : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 2 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw CSP /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 8 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sp /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 18 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw ZP /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 21 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.SHB
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 27 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw NF /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of NF)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 3 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R0 3 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 4 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R0 4 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FK.
  Lemma LFIXLA_of : forall R, LFIXA R -> LFIXLA R.
  Proof.
    intros R (A2 & A8 & A9 & A18 & A21 & A27 & A24 & A15 & A3 & A4 & A1).
    repeat split; assumption.
  Qed.
   
  Definition LREGA_leave (w : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iw) (R : bvmap 5 word) : Prop :=
    LFIXLA R /\ LVARSA w R /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 26 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_ret (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w)).
   
  Definition LREGA_ret (rc : Z) (R : bvmap 5 word) : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 8 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw sp /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 9 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FA /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 24 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of NF) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 27 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw NF
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 26 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw rc /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 3 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R0 3 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 4 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R0 4 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 1 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw FK.

   
  Definition same_blocksA (s s' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.inflate_state) : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_self_blk s' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_self_blk s /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window_blk s' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_window_blk s /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wbits s * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wbits s' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wbits s * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_wbits s.

  

  Definition fk_metaA (a : Z) : Prop :=
    (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake (ca_L v) + 88 <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_fake (ca_L v) + 97)
    \/ (exists c pos, 0 <= c < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.FK_NCLS /\ 0 <= pos < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_nframes c
                      /\ a = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.fk_flag (ca_L v) c pos).
  Definition keepA (a : Z) : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_block (ca_LB v) a \/ (exists a', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_fake (ca_LB v) a' /\ a = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of a') \/ fk_metaA a.
  Definition scr_keepA (a : Z) : Prop := ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges (ca_SCR v) a \/ keepA a.

  

  Definition MFRAMEA (put0 put1 : Z) (M M' : word -> option byte) : Prop :=
    put0 <= put1
    /\ (forall x : word, M x <> None -> M' x <> None)
    /\ (forall x : word,
          ~ (FA <= bv_unsigned x < sp) -> ~ (NF + 32 <= bv_unsigned x < NF + 36) -> ~ (CS <= bv_unsigned x < CSP)
          -> ~ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of CS <= bv_unsigned x < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of CS + Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz CS IA_CSTK))
          -> ~ (S <= bv_unsigned x < S + 7176) -> ~ (ZP <= bv_unsigned x < ZP + 112)
          -> ~ (P0 + put0 <= bv_unsigned x < P0 + put1) -> scr_keepA (bv_unsigned x)
          -> M' x = M x).

   
  Definition ENTRYA (w : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iw) (R : bvmap 5 word) (M : word -> option byte) : Prop :=
    LMEMA w M /\ LXA w /\ LREGA_arm w R /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs M (FA + 512) 8 (Z.shiftr (S + 108) 3)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.getr R 29 = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (Z.shiftr (S + 56) 3).

  

  Definition LMEMAN (w : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iw) (M : word -> option byte) : Prop :=
    exists n0, LMEMA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.wset_r w (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.irset_next (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w) n0)) M.
  Lemma LMEMAN_of : forall w M, LMEMA w M -> LMEMAN w M.
  Proof. intros [s c r] M H. exists (ir_next r). destruct r; exact H. Qed.
  

  Definition LMEMANS (w : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iw) (M : word -> option byte) : Prop :=
    exists n0 rt, LMEMA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.wset_r w (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.irset_ret (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.irset_next (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w) n0) rt)) M.
  Lemma LMEMANS_of : forall w M, LMEMAN w M -> LMEMANS w M.
  Proof. intros [s c r] M (n0 & H). exists n0, (ir_ret r). destruct r; exact H. Qed.
  

  Definition loop_postA (w0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iw) (stop : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.istop) (w' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iw) (R' : bvmap 5 word) (M' : word -> option byte) : Prop :=
    (match stop with
     | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.SLeave => exists rt, LMEMA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.wset_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U.InflCallC.lfix stop w') (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.irset_ret (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U.InflCallC.lfix stop w')) rt)) M'
     | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.SRet _ => LMEMANS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U.InflCallC.lfix stop w') M'
     end) /\ LXA w' /\ same_blocksA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w')
    /\ match stop with
       | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.SLeave => LREGA_leave w' R'
       | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.SRet rc => LREGA_ret rc R' /\ rc <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.Z_OK /\ - 2 ^ 31 <= rc < 2 ^ 31
                    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ic_next_out (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_c w') = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w')
       end.
  Definition stop_pcA (stop : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.istop) : Z := match stop with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.SLeave => pca_leave | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.SRet _ => pca_ret end.

  Definition arm_postA (w : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iw) (M : word -> option byte) (res : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ares unit)
             (R' : bvmap 5 word) (M' : word -> option byte) (pc' : Z) : Prop :=
    match res with
    | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ARun _ w' => pc' = pca_arm (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w')) /\ ENTRYA w' R' M'
                   /\ same_blocksA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w') /\ MFRAMEA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w')) M M'
    | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ALeave w' => pc' = pca_leave /\ loop_postA w OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.SLeave w' R' M' /\ MFRAMEA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w')) M M'
    | OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ARet rc w' => pc' = pca_ret /\ loop_postA w (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.SRet rc) w' R' M' /\ MFRAMEA (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w')) M M'
    end.
End Ctx.
#[global] Coercion LMEMANS_of : LMEMAN >-> LMEMANS.

 
Section Fp.
  Variable v : icvA.
  Definition ia_objs : list (Z * Z) :=
    [(fa_ofA (ca_sp v), ca_sp v - fa_ofA (ca_sp v)); (ca_NF v, IA_NFR); (ca_ZP v, 112); (ca_S v, 7176);
     (ca_CSP v - IA_CSTK, IA_CSTK)].
  Record IAFP (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) : Prop := IAF {
    fa_obj : forall P L, In (P, L) ia_objs -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG P L;
    fa_in : 0 < ca_NI v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (ca_I0 v) (ca_NI v);
    fa_out : 0 < ca_NO v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (ca_P0 v) (ca_NO v);
    fa_win : 0 < ca_WN v -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (ca_WB v) (ca_WN v);
    fa_img : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo);
    fa_sh : forall P L, (In (P, L) ia_objs \/ ((P, L) = (ca_I0 v, ca_NI v) /\ 0 < ca_NI v)
                          \/ ((P, L) = (ca_P0 v, ca_NO v) /\ 0 < ca_NO v) \/ ((P, L) = (ca_WB v, ca_WN v) /\ 0 < ca_WN v)) ->
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of P) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz P L));
    fa_shimg : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shadow_of AddrAUS.img_lo) (Z.of_nat (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.nshz AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo)));
    

    fa_wsh_in : forall P n, ca_I0 v <= P -> P + n <= ca_I0 v + ca_NI v -> 0 < n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG P n;
    fa_wsh_out : forall P n, ca_P0 v <= P -> P + n <= ca_P0 v + ca_NO v -> 0 < n -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng RNG P n }.
End Fp.

 
Section Stmts.
  Definition arm_stmtA (m : Z) : Prop :=
    forall (v : icvA) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (w : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iw) (R : bvmap 5 word) (M : word -> option byte),
      ictxA v -> IAFP v RNG ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w) = m ->
      ENTRYA v w R M ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInvC.pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
      exists R' M' pc',
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (pca_arm m)) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
        /\ arm_postA v w M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.dispatch OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ivar_16 (ca_flush v) w) R' M' pc'.

  

  Definition arm_stmtA0 (m : Z) : Prop :=
    forall (v : icvA) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (w : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iw) (R : bvmap 5 word) (M : word -> option byte),
      ca_hd v = 0 ->
      ictxA v -> IAFP v RNG ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w) = m ->
      ENTRYA v w R M ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInvC.pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
      exists R' M' pc',
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (pca_arm m)) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw pc') M' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
        /\ arm_postA v w M (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.dispatch OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ivar_16 (ca_flush v) w) R' M' pc'.

  Lemma arm_stmtA0_of : forall m, arm_stmtA m -> arm_stmtA0 m.
  Proof. intros m H. unfold arm_stmtA0. intros v RNG w R M _. exact (H v RNG w R M). Qed.

  Definition loop_stmtA : Prop :=
    forall (v : icvA) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (w : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.iw) (R : bvmap 5 word) (M : word -> option byte),
      ca_hd v = 0 ->    
      ictxA v -> IAFP v RNG ->
      ENTRYA v w R M ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInvC.pinvc (ca_NI v) (ca_NO v) (ca_WN v) (ca_TOT0 v) w ->
      let '(stop, w') := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateArms.inf_loop OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ivar_16 (ca_flush v) w in
      exists R' M',
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (pca_arm (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.is_mode (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_s w)))) M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.mkst R' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.SymEx2Expr.zw (stop_pcA stop)) M' OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_rom)
        /\ loop_postA v w stop w' R' M'
        /\ MFRAMEA v (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.ir_put (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateState.w_r w')) M M'.
End Stmts.
End FXG.
