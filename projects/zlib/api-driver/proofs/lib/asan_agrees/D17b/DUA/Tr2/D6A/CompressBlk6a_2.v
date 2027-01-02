(* reloc14 dafd00bfa393508e962baf09a46d66b2 *)
(* unit-d            (ASan trees.c): compress_block on the dsl ASan image, part 2: the literal site, the symbol read
   and the back edge. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 RomRead TreesRod BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab CompressModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require Import CompressBlk6u_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a DS6a TreesApi6a TrApi6a ShadowE1 ShadowSym TrSmall6a TreesRod6a TreesRodA6a TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require TrAlign6a CompressBlk6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_CompressBlk6a_2 () := KReplay.lz_vm "#$~;C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tP/!vP4Z00C<!tLT4D17b3DUA3Tr23D6A?CompressBlk6a_12CI!um25Logic3and00C9!t@T2E17BitsLib2BR!u%g6Segs6a8s6a_segs!ym>Z02!t@g;TreesRodA6a@trees_rod_clearA!wLw4PURE!w3Y6MemRel9!s7$_out!y<xGI!s}w3GIFC56Stdlib6ZArith6BinInt1Z2le!xX@1!s`>t!sB<3add!sC=pow!u^w6KREGSA!|w82ex00I!xiU4LibA5ExecF7mstepsF00C8!#4NTPropExec4mkstK!#5|C!#79,!u<-4True01!~Mn7s6a_rom!#7;;4bool00!x;=ltbC!#7Vq;ds_sym_next!x<:q!#64Z9SymEx2Tac6reg_in!zHw5CLOBIK!vrA2!y]`getr!w>f=!u0'Model3PBB!s{f9Send!sw$4BINV!#=er7tree_id00!tzf6ZIface3arrC!tvxfc!s~ydl!s~s>ds_lit_bufsize!v{m7arr_len!u#wpending_buf!#45vbi_valid!t&s9!t&%!u+v:!v3,!#E-`3BRH!shY8DSLayout8dsl_SIZE!snb=p!xV/!#8a8or!#8aZ!#Cb%;sub_franges!vXa6BR_out!ukb;dsl_scalars!sqb:dsl_arrays!#8,fTreeM!s0$tree_len!toc9dsl!xQ$A!x1`6mappedC!#N%7notK!#Q1B2!u>b<!wz$!#@I%!uA`4cell!t~<3nat!#T@-!sE71!z>hym_buf!vp86eq_ind!|:a8BR_cells!vL`5!si%!#:Ppget!#RErBlength_code!um%A!t1s:trodA_ok6a!xoZ!ss'>tr_!t~-!twg:!t&'6a3R6a!#;Br=!v}/a!#WJsdist!x%0!v~a<tr_!sy+!#@Kt!t{+!v#tBextra_lbits!v%i>tr_!s{-!y-t!u#/!v,ubase!|8+!v,k!s{-!v,t!u#/!y4{d!y4wd!y4~d!y4y@!w3$!}D%!#3<j!sy+!#3<s!t{,a!#`1wSHM_of!t%w<!sN$_GIF_!#duySHMC;!s~a7ShadowA4shz0!ssk3shz!#]\wEREGS!zmY:!#_M$Expr2zw!#at<div!sC=sub!uNw8amem_bndC>!t't23FXG4Walk4HAS5!xQd!#HY$A:HIGHMEM_LO!#4NlApiF6a:CB_FRAME6a!wP<8ltb_spec!#gM;8BoolSpec00!#K\+5Lists7ListDef6Forall02I!#I`X!yh%8sideco!#v5\!sn+c_deno!#NdY!#gm+3mkEC!#NG;app!#g,<lis!#O+>!sF%1!toc6NoVa!#M3W!yN&6U!{K0u_13cbF!vVdF0'K!xxi5K!#4Rb4expr0:!snj3!snj2!snj1!w-j1K!$,m?5Instr;branch_!sX$2!#ojA!sxU5!#5Vf9!#<$$Sym6sh0_rdC4!#5P%9micromega9SatDivModCZ_mod_nonneg!s,&!#6%;6modulo!sF<>pow_pos!sn&I!#x5<!#vr<:pow!tV'!u/Bdiv!u/1I!sW5:ZM!s1';!t8%!vu$!$0x=!#4H$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4ki!{_%!t|D5!sJF4K!uHL!tA77EnvRing5PE!~5%!stC3Op203!spE!}]>!v>$!uvG3!wI<8B!sJ&C!z:@CZ!sT$Checker_sound!$%<72eq01!srA=!sr0C!zH<4find!{,@!w'J5!w'E!wNF7!#~Q^3rdn!#H{ded!#jCC1!$?D:?!s<26BvBase=bytes_le_to_Z!#>vb=symex_read_le!#hg78!#hg$_r!x&I!$4Q<3mul!#88<of_na!$4r<9mod_small!z>6;ZifyClasses;rew_iff_rev!sQB9and_morph!sOB6eq_iff!sLB5mkrel!vb9!t_%f!u3C6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#o]?!#KFC1!#JV_9scs!#JWh=!t^%_o!xg$!#5@73and!#Iwd7pins_ok!#;K<prod!$:}W!#ED60K!t6A1C!wg:3nthK!#7}?!#@,/2!~<D5Psatz06!sOK2!tLN1!#9+?3!uZ,7!zz&?Relation!~T,flexivity!sTEBPreOrder_R!s]&e!#4#;;le_preorder!xb<:comparison!wx>!sL/2!#:^D4!#9vdvv!{Uc8vb_goa!#x]g;LmatchModel8wb_range!s~sp!s~m!#gL$TabA!#u`-bound!t+o?!#sc+!t&tA!#qb-!t+u!#oa-!u2{d!u2y?!#kc+!t&%!|{c3vf!#9Sc8f!||'!#:Dbrg!so$!#aT_6region00K!slg!#DG<7div_mo!$QZ<=mod_po!xt'!sM@neg!sM25!#AT$PreOmega1Z;div_0_r_ext!sL>mod!sL'!#;:J4!#7|=3P!#ZA$!#:;'!$U543!t6K5!sOK7!#PzE7!#:%D5!#YP75False!#gaa7flat_ok!#ft<s!}S[!z?'sok!t/@fs!#EUc8!|~&!}oW!$W|,6acc_in!ska<rng_acc_litZ!#qL~k4HRS!#rV~!t0%'!wcY7!wc%F7accs_ok!sla8run_accsC=!uezcbCA!zEc;entry!$jx$!{V<6!$/-%!v-`<symexF!#\G%!}U_9sym!$lz%1!#:M`s!ut$!#N9Z!t]5!#5/`3run!$oB=N00C!$bW?;bv_unsigned!sPA5bv_eq!#7+`reg!|3]!wG+_reg!#@Jdchanged!sndsr_pi!$L|Z!uJ&5sr_i!#9vainv!vyc4s_pc!sh`9mem!#Ya^!v-+_log!zNA4BvWf!#h;9x!#WX-!#bD1tra!wtb6s!$JG$!yPb:!$h[$_sub".
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*      step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Opaque length_code_a dist_code_a extra_lbits_a base_length_a extra_dbits_a base_dist_a
             static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl bl_order_a extra_blbits_a.
Local Ltac symex_read_hook ::= sh_rd.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(* the sites' stops: the loop head, END_BLOCK, the literal and match entries, after each bi_valid store, and the
   distance code's table index *)
Definition cbCA : cfg :=
  CFG FBc [] [EVar 1%nat]
      [(addr! (AddrA.f_compress_block + 0xc8)); (addr! (AddrA.f_compress_block + 0x9ec));
       (addr! (AddrA.f_compress_block + 0x26c)); (addr! (AddrA.f_compress_block + 0x148));
       (addr! (AddrA.f_compress_block + 0x740)); (addr! (AddrA.f_compress_block + 0x384));
       (addr! (AddrA.f_compress_block + 0x4c8)); (addr! (AddrA.f_compress_block + 0x4dc));
       (addr! (AddrA.f_compress_block + 0x60c))] [].

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (LT DT : Z) (lfc ldl dfc ddl : arr) (RNG : footprint).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation LB := (ds_lit_bufsize ds).
Local Abbreviation sn := (ds_sym_next ds).
Local Abbreviation SP := (sp - 128).
Local Abbreviation BRm := (BR6a F mem0 S p PBL).

Hypothesis HH : CompressBlk6a_1.CBHa F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG.

Let HLb : BRH F S p PBL := CompressBlk6a_1.cba_L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HCF : call_frame F mem S PB PBL sp CB_FRAME6a := CompressBlk6a_1.cba_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HT := CompressBlk6a_1.cba_T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLT : 0 <= LT /\ LT + 1144 <= 2 ^ 63 := CompressBlk6a_1.cba_LT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HDT : 0 <= DT /\ DT + 120 <= 2 ^ 63 := CompressBlk6a_1.cba_DT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsn : 0 <= sn /\ sn + 3 < 2 ^ 31 := CompressBlk6a_1.cba_sn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLBr : 0 <= LB < 2 ^ 32 := CompressBlk6a_1.cba_LB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HPBL : 0 < PBL := CompressBlk6a_1.cba_PBL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HS8 : S mod 8 = 0 := CompressBlk6a_1.cba_al _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HPB0 : 0 < PB := CompressBlk6a_1.cba_pb0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLT0 : 0 < LT /\ LT mod 2 = 0 := CompressBlk6a_1.cba_lt0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HDT0 : 0 < DT /\ DT mod 2 = 0 := CompressBlk6a_1.cba_dt0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hlfc15 : forall i, 0 <= i < 286 -> 0 <= arr_get lfc i < 2 ^ 15 :=
  CompressBlk6a_1.cba_lfc15 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hdfc15 : forall i, 0 <= i < 30 -> 0 <= arr_get dfc i < 2 ^ 15 :=
  CompressBlk6a_1.cba_dfc15 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HSPH : HIGHMEM_LO + CB_FRAME6a <= sp := CompressBlk6a_1.cba_SPH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HSP47 : sp <= 2 ^ 47 := CompressBlk6a_1.cba_SP47 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAS : amem_rng S dsl_SIZE := CompressBlk6a_1.cba_AS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HAP : amem_rng PB PBL := CompressBlk6a_1.cba_AP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HALT : amem_rng LT 1144 := CompressBlk6a_1.cba_ALT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HADT : amem_rng DT 120 := CompressBlk6a_1.cba_ADT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRI : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) := CompressBlk6a_1.cba_RI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRF : rng RNG (sp - CB_FRAME6a) CB_FRAME6a := CompressBlk6a_1.cba_RF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRS : rng RNG S dsl_SIZE := CompressBlk6a_1.cba_RS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRSs : rng RNG (shadow_of S) (Z.of_nat (nshz S dsl_SIZE)) := CompressBlk6a_1.cba_RSs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRP : rng RNG PB PBL := CompressBlk6a_1.cba_RP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRPs : rng RNG (shadow_of PB) (Z.of_nat (nshz PB PBL)) := CompressBlk6a_1.cba_RPs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRTAB : rng RNG TAB_SH_LO (TAB_SH_HI - TAB_SH_LO) := CompressBlk6a_1.cba_RTAB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRLTs : rng RNG (shadow_of LT) (Z.of_nat (nshz LT 1144)) := CompressBlk6a_1.cba_RLTs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRDTs : rng RNG (shadow_of DT) (Z.of_nat (nshz DT 120)) := CompressBlk6a_1.cba_RDTs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRLT : rng RNG LT 1144 := CompressBlk6a_1.cba_RLT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRDT : rng RNG DT 120 := CompressBlk6a_1.cba_RDT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.

Local Abbreviation PURE := (CompressBlk6a_1.PURE PBL ds).
Local Abbreviation GI := (CompressBlk6a_1.GI S p PBL).
Local Abbreviation GIF := (CompressBlk6a_1.GIF S p PBL sp).
Local Abbreviation CI := (CompressBlk6a_1.CI F mem0 S p PBL ds).
Local Abbreviation KREGSA := (CompressBlk6a_1.KREGSA S sp LT DT).
Local Abbreviation SHM := (CompressBlk6a_1.SHM S p PBL LT DT).
Local Abbreviation cbF := (CompressBlk6u_1.cbF lfc ldl dfc ddl).
Local Abbreviation SHM_of := (CompressBlk6a_1.SHM_of F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG HH).
Local Abbreviation agree_GIF_GI := (CompressBlk6a_1.agree_GIF_GI F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG HH).
Local Abbreviation PURE_send := (CompressBlk6a_1.PURE_send F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl RNG HH).

(* the footprint: each object, and each object's shadow in the division form the checks compute *)
Lemma HRF' : rng RNG (sp - 128) 128.
Proof. exact HRF. Qed.
Lemma HRS' : rng RNG S 5968.
Proof. exact HRS. Qed.
Lemma HRSd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof. pose proof HLb as (HS' & _). unfold dsl_SIZE in HS'. apply TrAlign6a.shz_rng_divA; [lia | lia | exact HRSs]. Qed.
Lemma HRPd : rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof. pose proof HLb as (_ & HPB & _). apply TrAlign6a.shz_rng_divA; [lia | lia | exact HRPs]. Qed.
Lemma HRLTd : rng RNG (LT / 2 ^ 3 + 2147450880) ((LT + 1144 - 1) / 2 ^ 3 - LT / 2 ^ 3 + 1).
Proof. apply TrAlign6a.shz_rng_divA; [lia | lia | exact HRLTs]. Qed.
Lemma HRDTd : rng RNG (DT / 2 ^ 3 + 2147450880) ((DT + 120 - 1) / 2 ^ 3 - DT / 2 ^ 3 + 1).
Proof. apply TrAlign6a.shz_rng_divA; [lia | lia | exact HRDTs]. Qed.
Lemma HRTABd : rng RNG (addr! (shadow_of AddrA.d__dist_code)) 425.
Proof. exact HRTAB. Qed.
Lemma HAS5 : amem_rng S 5968.
Proof. exact HAS. Qed.
(* the frame, in high memory *)
Lemma HAF : amem_rng (sp - 128) 128.
Proof. pose proof HSPH. pose proof HSP47. unfold amem_rng, SHB, HIGHMEM_LO, CB_FRAME6a in *. lia. Qed.
(* the static tables, _dist_code through base_dist's redzone *)
Lemma HATAB : amem_rng AddrA.d__dist_code 3392.
Proof. unfold amem_rng, SHB, HIGHMEM_LO. lia. Qed.
(* symex folds a table's shadow address (A + 4 i) / 8 into (A / 4 + i) / 2: back to the division by 8 *)
Lemma div2_as_div8 : forall X, X / 2 ^ 1 = (X * 4) / 2 ^ 3.
Proof. intros X. change (2 ^ 1) with 2. change (2 ^ 3) with (2 * 4). rewrite Z.div_mul_cancel_r by lia. reflexivity. Qed.
Lemma div4_as_div8 : forall X, X / 2 ^ 2 = (X * 2) / 2 ^ 3.
Proof. intros X. change (2 ^ 2) with 4. change (2 ^ 3) with (4 * 2). rewrite Z.div_mul_cancel_r by lia. reflexivity. Qed.

Local Ltac nf := cbn [CompressBlk6u_1.cbF].
(*          (    , proof only; the keep_arith idea of            's                ): keep only the Z-arithmetic
   facts before a whole-context Z.div_mod_to_equations. The 11-15 tactics stay as the fallback of each first [..]. *)
Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithZ T then fail else clear H
         end.
Local Ltac div_lia0 :=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac acc_div H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | div_lia0].
Local Ltac symexF_acc_hook0 ::=
  nf; rewrite ?div2_as_div8, ?div4_as_div8; lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_pending_buf p] => acc_div HRPd
      | context [LT] => acc_div HRLTd
      | context [DT] => acc_div HRDTd
      | context [S] => acc_div HRSd
      | _ => nf; acc_div HRTABd
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by HRF'
      | context [p_pending_buf p] => acc_by HRP
      | context [LT] => acc_by HRLT
      | context [DT] => acc_by HRDT
      | context [S] => acc_by HRS'
      | _ => nf; acc_by HRI
      end
  end.

Local Ltac umod1 := first [ rewrite zmod64_neg by lia; lia | rewrite Z.mod_small by lia; lia ].
Local Ltac umod := first [ umod1 | match goal with Hc : _ \/ _ = _ |- _ => destruct Hc; umod1 end
                         | match goal with Hc : _ < _ \/ _ |- _ => destruct Hc; umod1 end ].
Local Ltac zc :=
  change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *;
  repeat (rewrite (szwrap_small 32) by lia);
  rewrite ?srlw_not_zero by lia; rewrite ?srlw_not_zero_mod by lia;
  first [ lazymatch goal with
          | |- _ mod _ = 0 => keep_mod_facts; Z.to_euclidean_division_equations; lia
          end
        | zcond_close
        | umod ].

(* a shadow byte of one object apart from a store into another (sh_sep's match cannot take one range twice) *)
Local Ltac sepA :=
  first [ apply (sh_apart_sub S 5968 S 5968 _ _ _ HAS5 HAS5); lia
        | apply (sh_apart_sub (p_pending_buf p) PBL S 5968 _ _ _ HAP HAS5); lia
        | apply (sh_apart_sub S 5968 (p_pending_buf p) PBL _ _ _ HAS5 HAP); lia
        | apply (sh_apart_sub (p_pending_buf p) PBL (p_pending_buf p) PBL _ _ _ HAP HAP); lia
        | apply (sh_apart_sub LT 1144 S 5968 _ _ _ HALT HAS5); lia
        | apply (sh_apart_sub LT 1144 (p_pending_buf p) PBL _ _ _ HALT HAP); lia
        | apply (sh_apart_sub DT 120 S 5968 _ _ _ HADT HAS5); lia
        | apply (sh_apart_sub DT 120 (p_pending_buf p) PBL _ _ _ HADT HAP); lia
        | apply (sh_apart_sub AddrA.d__dist_code 3392 S 5968 _ _ _ HATAB HAS5); lia
        | apply (sh_apart_sub AddrA.d__dist_code 3392 (p_pending_buf p) PBL _ _ _ HATAB HAP); lia
        | apply (sh_apart_sub S 5968 (sp - 128) 128 _ _ _ HAS5 HAF); lia ].

(* by the goal's shape: an access, a shadow read, a cell read, a pin, a shadow byte apart from a store, a bound *)
Local Ltac side_closer :=
  try solve [ lazymatch goal with
    | |- acc_in _ _ => symexF_acc
    | |- exists bs, rdn _ _ (zw (_ / 2 ^ 3 + 2147450880)) 1 = Some bs /\ _ => nf; sh_rd
    | |- exists bs, rdn _ _ (zw (_ / 2 ^ 1 + 2147450880)) 1 = Some bs /\ _ => rewrite div2_as_div8; nf; sh_rd
    | |- exists bs, rdn _ _ (zw (_ / 2 ^ 2 + 2147450880)) 1 = Some bs /\ _ => rewrite div4_as_div8; nf; sh_rd
    | |- exists bs, rdn _ _ _ _ = Some bs /\ _ => first [ nf; cb_read | nf; symex_read_auto ]
    | |- getr ?rs ?r = zw _ =>
        match goal with H : getr rs r = zw _ |- _ =>
          rewrite H; first [ reflexivity | f_equal; nf; lia
                           | lazymatch goal with |- zw ?a = zw ?b =>
                               lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                 apply bv_eq; vm_compute; reflexivity end end end ] end
    | |- _ / 2 ^ 3 + 2147450881 <= _ \/ _ => sepA
    | |- _ <= _ / 2 ^ 3 + 2147450880 \/ _ => sh_sep
    | |- context [_ / 2 ^ 3] => nf; first [ lia | div_lia0 ]
    | |- context [_ / 2 ^ 1] => nf; first [ lia | div_lia0 ]
    | |- context [_ / 2 ^ 2] => nf; first [ lia | div_lia0 ]
    | |- _ => first [ assumption
                    | nf; first [ assumption | lia
                                | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); lia ]
                    | nf; symex_store_auto
                    | nf; symex_sok_auto
                    | nf; zc
                    | intros; nf; tab_range ]
    end ].

Local Ltac run fuel dirs rds pins pv A :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs cbCA fuel dirs rdv pinsv vbv NoRegions pv NoVals (cbF A) F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_dbg fuel dirs rds pins pv :=
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symex_dbg s6a_segs cbCA fuel dirs rdv pinsv vbv NoRegions pv (mkst regs pc m s6a_rom)
  end.

(* U's open_br, with the shadow facts (SHM) and every cell in rdn form (the read hook is sh_rd) *)
Local Ltac open_br HB HRC HP HAG HAG0 :=
  let P1 := fresh "Ppb" in let P2 := fresh "Pbinv" in let P3 := fresh "Pfc" in let P4 := fresh "Pdl" in
  let P5 := fresh "PLB" in let P6 := fresh "Psn" in let P7 := fresh "Plen" in
  pose proof HP as HP'; destruct HP' as (P1 & P2 & P3 & P4 & P5 & P6 & P7); unfold PBB in P1;
  let Hbv := fresh "Hbv" in let Hbb := fresh "Hbb" in let Hpd := fresh "Hpd" in
  pose proof P2 as HBI'; destruct HBI' as (Hbv & Hbb & Hpd);
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let Csn := fresh "Csn" in let Csb := fresh "Csb" in
  pose proof (dsl_sym_next _ _ _ _ _ _ _ _ Hsc) as Csn; pose proof (dsl_sym_buf _ _ _ _ _ _ _ _ Hsc) as Csb;
  dsred in Csn; dsred in Csb; try rewrite P6 in Csn; try rewrite P5 in Csb; clear Hsc;
  let C40 := fresh "C40" in let C16 := fresh "C16" in let C5936 := fresh "C5936" in let C5940 := fresh "C5940" in
  let Cpb := fresh "Cpb" in
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HB) as (C40 & C16 & C5936 & C5940 & Cpb); dsred in C40; dsred in C5936; dsred in C5940; dsred in Cpb;
  unfold cell in Csn, Csb, C40, C16, C5936, C5940;
  let TL1 := fresh "TL1" in let TL2 := fresh "TL2" in let TD1 := fresh "TD1" in let TD2 := fresh "TD2" in
  destruct (HT _ _ HB P3 P4 HRC) as (TL1 & TL2 & TD1 & TD2);
  let HLT' := fresh "HLT'" in pose proof HLT as HLT';
  let HDT' := fresh "HDT'" in pose proof HDT as HDT';
  let Tlc := fresh "Tlc" in let Tdc := fresh "Tdc" in let Txl := fresh "Txl" in let Tbl := fresh "Tbl" in
  let Txd := fresh "Txd" in let Tbd := fresh "Tbd" in
  pose proof (length_code_cellsA _ _ trodA_ok6a HRC) as Tlc; pose proof (dist_code_cellsA _ _ trodA_ok6a HRC) as Tdc;
  pose proof (extra_lbits_cellsA _ _ trodA_ok6a HRC) as Txl; pose proof (base_length_cellsA _ _ trodA_ok6a HRC) as Tbl;
  pose proof (extra_dbits_cellsA _ _ trodA_ok6a HRC) as Txd; pose proof (base_dist_cellsA _ _ trodA_ok6a HRC) as Tbd;
  cbn [tr_length_code tr_dist_code tr_extra_lbits tr_base_length tr_extra_dbits tr_base_dist R6a] in Tlc, Tdc, Txl, Tbl, Txd, Tbd;
  let SH := fresh "SH" in pose proof (SHM_of _ (agree_GIF_GI _ _ HAG0 HAG)) as SH;
  let S1 := fresh "SH" in let S2 := fresh "SH" in let S3 := fresh "SH" in let S4 := fresh "SH" in
  let S5 := fresh "SH" in let S6 := fresh "SH" in let S7 := fresh "SH" in let S8 := fresh "SH" in
  let S9 := fresh "SH" in let S10 := fresh "SH" in let S11 := fresh "SH" in
  destruct SH as (S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11).

Local Ltac wr_tower MS MP :=
  repeat (apply wr_ok_wbytes;
          [ | let x := fresh "x" in let Hx := fresh "Hx" in
              intros x Hx; rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
              first [ apply MS; lia | apply MP; lia ]
            | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
  apply wr_ok_refl.
Local Ltac ag_tower HAG :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold CompressBlk6a_1.GI;
              first [ apply sub_franges_here; cbn; lia | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
  exact HAG.

Local Ltac kregs HR Hfr :=
  unfold CompressBlk6a_1.KREGSA, CompressBlk6a_1.EREGS; repeat split;
  lazymatch goal with |- getr ?R ?r = _ =>
    first [ rewrite (Hfr r eq_refl); assumption
          | let A := fresh "A" in symex_reg HR r as A; rewrite A;
            first [ reflexivity | f_equal; lia
                  | lazymatch goal with |- zw ?a = zw ?b =>
                      lazymatch isZcst a with true => lazymatch isZcst b with true =>
                        apply bv_eq; vm_compute; reflexivity end end end ] ]
  end.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [reflexivity | f_equal; lia | f_equal; f_equal; lia | f_equal; repeat (rewrite (szwrap_small 32) by lia); lia
                  | rewrite zw_u; assumption ] end
        | idtac ].
Local Ltac regs_of HR Hfr := repeat split; reg1 HR Hfr.

Local Ltac vcongr := first [ reflexivity | apply pb_mod16 | apply szwrap32_mod16 | rewrite szwrap32_mod16; reflexivity
                           | rewrite Z.mod_mod by lia; reflexivity
                           | rewrite szwrap32_mod16, wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity ].
Local Ltac vwrap := first [ reflexivity | apply pb_wrap16 | symmetry; apply wrap16_id; lia
                          | rewrite wrap16_mod'; reflexivity | rewrite wrap16_mod', szwrap32_mod16; reflexivity
                          | rewrite wrap16_mod', wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity ].
Local Ltac vrange := first [ apply pb_range | lia | apply Z.mod_pos_bound; lia ].
Local Ltac rbm := first [ assumption | apply szwrap16_mod; assumption | apply szwrap16_mod; lia ].
Local Ltac st_flush vnorm :=
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); st_eq;
  [ vnorm; f_equal;
    [ f_equal; [lia | apply byte0_eq; unfold sb_nb; eapply nb_eqm2; [lia | rbm | vnorm; vcongr]]
    | lia
    | apply byte1_eq2; unfold sb_nb; eapply nb_eqm2; [lia | rbm | vnorm; vcongr] ]
  | lia
  | first [reflexivity | vnorm; apply srl_eq64'; [vrange | vwrap | lia]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia] ].
Local Ltac st_keep vnorm :=
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); st_eq;
  [ reflexivity
  | reflexivity
  | first [reflexivity | vnorm; unfold sb_nb; eapply nb_eqm2; [lia | rbm | vnorm; vcongr]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); lia] ].
(* the ASan forms: subw's shift amount is sign-extended (szwrap 32), so strip it before srl_eq64' (apply would otherwise
   unfold szwrap trying to match 0 - bv + 16) *)
Local Ltac st_flushA :=
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); st_eq;
  [ nf; f_equal;
    [ f_equal; [lia | apply byte0_eq; unfold sb_nb; eapply nb_eqm2; [lia | rbm | nf; vcongr]]
    | lia
    | apply byte1_eq2; unfold sb_nb; eapply nb_eqm2; [lia | rbm | nf; vcongr] ]
  | lia
  | nf; rewrite (szwrap_small 32 (0 - ds_bi_valid _ + 16)) by lia; apply srl_eq64'; [vrange | vwrap | lia]
  | nf; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia ].
Local Ltac bv_flush r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia.
Local Ltac bv_keep r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); lia.
Local Ltac pure_fin HP := first [exact HP | apply PURE_send; [exact HP | lia | unfold sb_room, Buf_size; intros; lia]].

Local Ltac site_fin Hms HR Hfr HB HRC HP HAG MS MP tst tregs :=
  lazymatch type of Hms with
  | mstepsF _ _ _ (mkst ?R _ ?M _) =>
      br_fwd HB M;
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [eapply BR_eqst; [exact HB2|]; clear HB2; tst
                        | split; [ apply (trees_rod_clearA_wr _ _ HRC); wr_tower MS MP
                                 | split; [pure_fin HP | ag_tower HAG] ] ]
                 | tregs ]
      end
  end.

(* ---- the literal: send_bits (lfc[lc], ldl[lc]), from +0x26c to the bi_valid store's successor at +0x740 ---- *)
Lemma lit_siteA : forall regs m0 m s sx lc,
  CI m0 m s -> agree_out GIF mem m0 -> 0 <= lc < 256 -> 0 <= sx /\ sx + 3 < 2 ^ 31 ->
  sb_room PBL s (arr_get ldl lc) -> 0 <= arr_get ldl lc <= 15 ->
  KREGSA regs sx -> getr regs 25 = zw lc ->
  let s2 := send_bits s (arr_get lfc lc) (arr_get ldl lc) in
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_compress_block + 0x26c)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_compress_block + 0x740)) : word) m' s6a_rom)
    /\ CI m0 m' s2
    /\ (KREGSA R sx /\ (forall r : reg, reg_in r CompressBlk6a_1.CLOBI = false -> getr R r = getr regs r)).
Proof.
  intros regs m0 m s sx lc (HB & HRC & HP & HAG) HAG0 Hlc Hsx Hroom Vdl HK P25. cbv zeta.
  open_br HB HRC HP HAG HAG0.
  destruct HK as ((P11 & P10 & P15 & P13 & P16 & P28 & P2) & P12 & P5 & P30 & P18 & P19 & P20 & P22 & P9 & P31 & P23
                  & P17 & P29).
  assert (Edl : pb ldl lc = arr_get ldl lc) by (apply pb_small; lia).
  pose proof (Hlfc15 lc ltac:(lia)) as Vfc.
  assert (Efc : pb lfc lc = arr_get lfc lc) by (apply pb_small; lia).
  pose proof HLT0 as (HLTa & HLTb). pose proof HPB0 as HPB0'.
  pose proof (CompressBlk6a_1.amem_bnd _ _ HAS5) as BS. pose proof (CompressBlk6a_1.amem_bnd _ _ HAP) as BP.
  pose proof (CompressBlk6a_1.amem_bnd _ _ HALT) as BL.
  pose proof HSPH as HSPH'. unfold HIGHMEM_LO, CB_FRAME6a in HSPH'.
  unfold sb_room, Buf_size in Hroom.
  destruct (Z.ltb_spec (16 - arr_get ldl lc) (ds_bi_valid s)) as [CF|CF];
    [specialize (Hroom ltac:(unfold Buf_size; lia))|].
  - Time run 160%nat [false; false; false; false; false; false; false; false; false; false; false; true]
        [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 2 (EVar 39)); RVal (ELit 0); RVal (EVar 36); RVal (ELit 0);
         RVal (EApp1 1 (EVar 39)); RVal (EVar 47);
         RVal (ELit 0); RVal (ELit 0); RVal (EVar 34); RVal (EVar 33); RVal (ELit 0); RVal (ELit 0); RVal (EVar 33);
         RVal (ELit 0); RVal (ELit 0); RVal (EVar 36); RVal (ELit 0)]
        (CompressBlk6a_1.KPA ++ [(25, EVar 39)])
        [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; lc; 0; sx; sn; 0; SP; 0; 0; ds_bi_buf s] (ds_pending_buf s).
    site_fin Hms HR Hfr HB HRC HP HAG MS MP ltac:(st_flushA) ltac:(split; [kregs HR Hfr | fr_weak Hfr]).
  - Time run 160%nat [false; false; false; false; true; true]
        [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 2 (EVar 39)); RVal (ELit 0); RVal (EVar 36); RVal (ELit 0);
         RVal (EApp1 1 (EVar 39)); RVal (EVar 47); RVal (ELit 0)]
        (CompressBlk6a_1.KPA ++ [(25, EVar 39)])
        [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; lc; 0; sx; sn; 0; SP; 0; 0; ds_bi_buf s] (ds_pending_buf s).
    site_fin Hms HR Hfr HB HRC HP HAG MS MP ltac:(st_keep nf) ltac:(split; [kregs HR Hfr | fr_weak Hfr]).
Qed.

(* ---- the back edge at +0x740: sym_next's shadow check, reload, sx += 3, to the loop head or END_BLOCK ---- *)
Lemma lt_blkA : forall regs m0 m s sx,
  CI m0 m s -> agree_out GIF mem m0 -> 0 <= sx /\ sx + 3 < 2 ^ 31 -> KREGSA regs sx ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_compress_block + 0x740)) : word) m s6a_rom)
           (mkst R (if sx + 3 <? sn then ((waddr! (AddrA.f_compress_block + 0xc8)) : word)
                    else ((waddr! (AddrA.f_compress_block + 0x9ec)) : word)) m s6a_rom)
    /\ KREGSA R (sx + 3) /\ (forall r : reg, reg_in r CompressBlk6a_1.CLOBI = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_CompressBlk6a_2 ()) [] "#2wgp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p'2p'3p'4g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005NS1Cg005lp,1Fp,4mem0p,1Sp,1pp,3PBLp,2dsf3f2f1O9g007CS1Dg007^S1Eg008_S1Fg00:3S1G!u641!s+1!s//!s5+!s8%!u`&HO1S1IO1S1JO1!s$,S1K!s,%L!s</!s9%MQ!tG91Q!sT7NQ!tu<!s/%K!sZ3!s^%O!v@<f3f2O;Q!v4$:QS1Pf3O1!s5%<2S1Q!vf/2O3g00=KS1Rg00>R!sp1O3S1Sf4f3O3O2O2Q!sK$?i!wW4spO4S1Tp,3memf5O3!t<%AAS1Ug00A]S1Vf3O2S1Wg00B;S1Xg00BWS1Yf3!uv$!w7,ZO2g00C4S1[!v8'!s@&\!sP'!s%+!s?&]O1S1^O1S1_O1S1`O2S1aO2!so%QS1b!u#%2spp,2LTp,2DTf8f4O6g00DlS1cQ1>!s%$Dg00EFS1dQ1Fp,3RNGg00FNS1ep,2fxf:g00GOS1fQ1<!w~7!yx2!z%8!|v$gO1S1h!x:'i!s,%j!xX7O1S1kg00H2S1lO3S1mf8g00HNS1nO5Q!th'0g00IaS1o!},%JAS1pQ1Yf6Q1ZO2S1qg00J^S1r!xf$O1O2Q!u<6!u,/!u?2i!tk9!to%sQ!tj%t!s{4!|s81Q!ub=u!sq&vn010!s#$20000f8Q1nO5O4Q1DQ!x@90Q1qO6Q16Q15O1S1wg00L:S1xQ1og00LTS1y!vF$M[S1z!y4$O5S1{O3S1|Q1x!vX%OUS1}f2f1O2S1~Q1}f<f1O2O3!#4^$i201rpB1120O2O2i211RpB0121O2!sH%!s+/f0Q1EQ1FQ1MQ1NQ!}k?5f4!}k$Q1Pf6!}f$Q!}a1!|e$RQ1Sf7f6!}G'!sU$7!sU76!sU+8f7O3!}t$Q!}Z+9!}Z$Q1UQ1Vf7O2Q1XQ1Yf7!yD$Q!|L%!w,:<f8O6Q!|B-Q!|=-!zN+>Q1mf<Q!zb1Q!z]$Q!zX%:!zX%20Q!zS0tQ!xi4<!xiF20O6Q1wQ!x8'Q!x&%@!x&/!w},!wxAPf9!vp79!vp+;f:!vp%!sI3:!sI+<f;!s2&!w9'=!w9/;O2S21!w<&;!w<F@f<!w<FBQ1mf@!w<?>!w<&2!w<D@!w<G2!w<8D!w<W!vg0<!vg+?f>!vg2@!vg/>!zz%2!v]BCf?O6f4!t42A!#:H&PVS23fB!#;m&QkS24!}N&B!xV$g00S=S25Q1xg00TWS26g00UeS27fCf0O2Q27!sz%0O2S28O3i221t!ur$!y>$!sa$Q!s\$W=S29!s\'9!s\-:!vQ$!sW&1xQ1Cg00XUS2;!ti$2;!ww'3!sG+Q1r!u,%r!sB-!s`&Z4S2<!s1%[FS2=fBO1O2!#=p&O2!s$'!ylDGQ1mfE!yl?C!yl&>!ylDE!ylG>!yl8I!ylAf0Q23fD!}p%!x,+EO!wE0Q27fF!w@%8!w4/!sF,9!sF'!wT5Q2;fE!wO>E!wO7Q!wJ$Q2=fE!wE;!t}-F!t}5G!t}BG!t}?F!t}>F!t}AF!t}7!yBDKQ1mfI!yB?G!yB&?!yBDI!yBG?!yB8M!yBE!w9'H!w95J!w9BJ!w9?I!w9>I!w9AI!w99!tk1K!tkBK!tk?J!tk>J!tkAJ!tk5!x|DOQ1mfM!x|?K!x|&@!x|DM!x|G@!x|8Q!x|E!w#-M!w#BN!w#?M!w#>M!w#AM!w#7!tI1O!tI?N!tI>N!tIAN!tI3!xHDSQ1mfQ!xH?O!xH&A!xHDQ!xHGA!xH8U!xHN9fQ!v]?Q!v]>Q!v]AQ!v]5!t#-R!t#>R!t#AR!t#1!w\DWQ1mfU!w\?S!w\&B!w\DU!w\GB!w\8Y!w\D!v;+T!v;>U!v;AU!v;3!sa-V!saAV!sa/!vtD[Q1mfY!vt?W!vt&C!vtDY!vtGC!vt8]!vtJ1rfX!uuAY!uu/fA!#;R+Z!ve&!#H+%g00\eS2Df[!uF%UQ!s2%Q1GQ19O1S2E!{T+!sY,^AS2F!sY'XQ!s2%Q1[Q1\Q2EO2S2G!s\+!sY&_[S2H!t4-!s2$!to&!#9`H`Q1mf^!wj?\!wj&I!wjD^!wjGI!wj8b!wjE!ul&Q2Df]!vu-]O1Q!vm5Q2Ff^!vh-^O1Q!v]2Q2H!sI'U!s2&!vX1!st1_!st-_!st9_!st-_!st/!wLDdQ1mfb!wL?`!wL&J!wLDb!wLGJ!wL8f!wLNFfa!v0-a!v09b!v0-b!v0/p,3HLbg00a6!#Zy$!#Zr-!u2&!sn&p,1SO2S2K!s5$Yp,1Sg00b8S2LO2S2M!|0&!#cj%_O1S2NO1S2OO2S2PO2O2S2Q!sw/g00c@S2Rp,1pO1O2S2S!t%%Q!s:'!tv'S2TQ!si'U!#R+$dM!uE$M!sR+!uV&T!tu%O2S2V!sP&gS2Wp,1F!u'&!#ah04O1S2XO1S2YO1O1S2!xL$!#f9$8O1S2\!#7{$!si>!#a\-!s2%gO1S2]O1S2^O1S2_!#aR%2`!#a]'2aO2S2bQ1!t,B1Q!s[/cO2S2d!sE$7O1S2eO3!s`'!vQ2!#B^%S2fO2S2gO2S2h!{dDiQ1mfg!{d?e!{d&i!{dDg!{dGi!{d8k!#AJDQQ2h!vU$UQ2g!uNDmQ1mfk!uN?i!uN&j!uNDk!uNGj!uN8o!uNE!uE%DQ2VQ2f!uNDqQ1mfo!uN?m!uN&k!uNDo!uNGk!uN8s!uNEVQ2fg!#^e$!#grFqfpfkO<!}v%g5S2l!s^/fq!sU'fpO8!sK%h@S2mQ1F!sB%fp!u?$g00iJS2nfp!#^W&jaS2o!sM'p!sM&Q1R!tY-fqO!#_;%kjS2p!sw%Q2L!}^&pfq!|z4!#k?$lnS2q!v7$A!sq'0O1g00mGS2rQ1@O1S2sO3O1S2tQ!sQ'!v\$1Q!s?%!va%i231x!vf$!#Y\,!#7y&!v%2r!v%+q!v%$Q!u|%!s=$fq!uU%2nfq!#\D%o!sC'p!sC'!ur1r!u\+r!um3r!um7Q!u@/t!u@4!u;5!{:DvQ1mft!{:?r!{:&u!{:Dt!{:Gu!{:8x!{:E!wO1t!wO+s!wO/u!wO$t!wO+t!wO/u!sV$t!wO7u!w>+u!wO3u!wODw!wOH!tq'v!tq$u!tq+u!tq/v!tq$u!tq7v!t`+v!tq3v!tqDx!tqD!y@DzQ1mfx!y@?v!y@&v!y@Dx!y@Gv!y@8|!y@E!w,$x!w,$w!w,+x!w,/y!w,$x!w,7y!vt+y!w,3y!w,D{!w,F!t\$y!t\/z!t\$y!t\7z!tK+z!t\3z!t\D|!t\B!xaD~Q1mf|!xa?z!xa&w!xaD|!xaGw!xa7p+01A!xdEnf{!vs/}!vs$|!vs7}!vb+}!vs3}!vsCp+01@!vvD!tS'~!tS$}!tS7~!tB+~!tS3~!tSGA!tS@!xICp+01CQ1m!sp$!xO?~!xO&x!xOC!sp,!xRBx!xR;E!xREoQ1F!t7$p,1p!wQ$!vy6p+01B!vk'!s3$!w#2!s:$!w&GD!w&B!tG6C!t3/C!tG6C!tGGE!tG>!xIGG!xI&!#w'>!xq&!xL$y!xLG!#w1Gy!xL;!#w4D!vj4E!vV/F!vj6F!vjGH!vj@!sq'G!t,6G!t,GI!t,<!woGK!wo&I!woB!#u[&z!woG!#u^Gz!wo;!#uaE!v<$I!vP6J!vPGL!vP>!so'K!soGM!so:!w?GO!w?&M!w?B!#sv&{!w?G!#syG{!w?;Q!w?JM!v:GP!v::g00mi!#O|/+01Op!#Ov&+01NfIO9g00o5S2|!#6n%O!#Xx6!#Yy'2_O1S2}O1S2~!$<I,30O2S31g0107S32Q!s%'g010VS3!$B'$34O1S35O1S36Q1r!tO$O1O5g0115!tv3P!tv/OfJO9Q!tq+P!#[r9!ta17O2S38Q!t\-Q36O1S39O1S3:O1S3;O1S3<!#^U-Q2;!t?$O1O2!th$2@S3=!#jY$!tI$O1Q1C!tY,RQ31Q36f0O5i241z!x0$4f!#k%,ffO6!sV,Q!sV%!yx-5Q!t-%!tG%Q!t-2SQ38Q!tq1f0O2O5!t7+!#p0'fk!t7/R!s_5!#p[,!uR&\!#V2G!tV$!sz$p+01MO<!}r$!tp,2[Q3<Q2H!sI$!uH$!sF1!ws&2EO2S3>!sR$!t`&!sQ42bQ34Q2F!sq;2dQ36Q2D!sF+g013cS3?!sH,!uc'1GQ13O1!xe$3!|N'g014fS3@!#oS$!sl'2O7!#CV/!t>'T!uQ0S!t^4TQ!uE@T!uE0!se7!uE/!sF%!u@+T!u@BQ!u;/S!u;/!#5iFX!#5i%V!#5iAT!#5i$3A!#5iFV!#5iE3A!#5i:Z!#5iD!vW'V!w^0U!vw4W!w^AW!w^0V!sF7!w^-V!w^1W!w^OV!w^1!t2-X!tqAX!tq0W!sF7!tq-W!tq1X!tqOW!tq,!yOG\!yO&Z!yOBX!yO&B!yOGZ!yOGB!yO;^!yOMZ!w<A[!w<0Z!sF7!w<-Z!w<1[!w<OZ!w</!t0-\!tP0[!tP4\!tP0[!tP1\!tPO[!tP'!xdG`!xd&^!xdB!#|6%3C!xdG!#|9F3C!xd;b!xdM^!vs0]!vs4_!vs0^!vs1_!vsO^!vs,!t--`!t-0_!t-1`!t-O_!t-%!wyGd!wy&b!wyB!#|c%3D!wyG!#|fF3D!wy;f!wyMb!vQ0a!vQ1c!vQOb!vQ%p,2HT!v6$!sh$!ws$p+0!sw%Bp!}I$6Q1D!t4,d!uL$Q2eQ34!#E?&!$\T-8O1S3E!#EE+FO1S3G!tJ%p,3lfcO2S3HO7!s|1Q1Y!t#%1\O2S3I!t/&!s`/dlO2S3J!s`3!w#$!t^1^O1S3KO1S3L!se+d!tG%MO7!tD4D!tD'N!tD'!s]-!tD%O!#:L-!sf+e!v&/3GQ!uM4eQ!u@0!u23e!u2/3LQ!tl1eQ!t_0O!#:+Li!{K&g!{KB!#|J%3P!{KG!#|MF3P!{K;!#|PD!un+g!vtCh!vtAh!vt@h!vt:!sg-i!t-Ai!t-@i!t-6!wzGm!wz&k!wzB!#~v%3Q!wzG!#~yF3Q!wz;o!wzMk!vQAl!vQ@l!vQ8!se-m!se@m!se4!w6F21!w6&o!w6B!$$^%3R!w6G!$$aF3R!w6:23!w6Mo!v0?20!v04p,3HLT!te$!$5o$2LTO2S3!$4m%!#6y%!#V5&3F!#7d&TO2Q2PO2S3U!$6x$D!sk0D!sk$V!sk+D!sk/KO1S3W!sn%X!sn+YO2g0168!ty&3g017[S3Z!{B$O4!u;,3g0196g01:DS3[!#:s4!#X4,;O1S3\O1S3]O1S3^!#7d$g01;WO2O7g01=5!s|&4Q!t9%j!t9/4g01>VQ!t4>!t#%_O1S3`!t++?b!t+&A>!so&5!t+&k!t+/5g01Ba!t+%2eQ36!sz$!#\$$!s}$aO1S3bO1S3c!t&+Co!t&&EM!sm&6!t&&l!t&/6g01G0!t&/!sj-H>!sj&I\!sU&7!sj&m!sj/7g01K?!sj0L!sj+LM!sj&Mk!sU&8!sj&n!sj/8g01OL!sj:PX!sj&R4!#YC/3mem!#YI1,2dsp,2ra!|F2!#>x$!#>D$!#=c$!#=2$!~6%p,2HHp+029g01SO!t3~p+02:!t8$!zn$!y`%EOCg01U!%%l4!s~'+029O6Q1Dg01VHS3d!vT&:!#`<6!y0&1Q2^!#`E+!}F'e!#3b$!sh,!#Cz'!#d7%!sE2!~7%3T!s>6DTQ3X!su41!$|P7!tg/!s5/1!$=l$3fO1S3gO1S3h!u&3!u4/iQ3^!t@M!%+X6!t8%j!t3=O1S3kQ3`!t5S!s2'!u7%S3lO1S3m!t-9n!ss0!}u%o!sC'p!uWU!t;%q!t;9rQ!syI!$CS,!u-;s!x_J!sq/!td:t!sq$g01WUS3u!ss+!v9/3b!sS'vO4O2!s$3!#=:F>!#=:$2<!#=:@2!$zv%3w!#=:E2!$zyF3!$&d:2@!#=:D!vz'<!~<$!}i4=!}iA=!}i:=!}i:=Q!|e7=Q!{l7=Q3n!ye5=Q!y{7=Q!yF7=Q!xi&Q!xd+!s{%!xR:!sa->!unA>!un:>!un:>!un8>!un8>!un8>!un8>!un8>!un5>!un;!{@GB!{@&@!{@B!$~z%3!$,RF2!$~}F3!$,R:2D!{@M@!x9AA!x9:A!x9:A!x98A!x98A!x98A!x98A!x98A!x95A!x9=!s_-B!uM:B!uM:B!uM8B!uM8B!uM8B!uM8B!uM8B!uM5B!uM9!z^GF!z^&D!z^BB!z^&!$/dF!ss&!z^B!$/d:2H!z^MD!wp:E!wp:E!wp8E!wp8E!wp8E!wp8E!wp8E!wp5E!wp;!s]-F!u3:F!u38F!u38F!u38F!u38F!u38F!u35F!u37!y{GJ!y{&H!y{BF!y{&!$1pF!ss&!y{B!$1p:2L!y{MH!wV:I!wV8I!wV8I!wV8I!wV8I!wV8I!wV5I!wV9!s[-J!tq8J!tq8J!tq8J!tq8J!tq8J!tq5J!tq5!yGGN!yG&L!yGBJ!yG&!$3xF!ss&!yGB!$3x:2P!yGML!w<8M!w<8M!w<8M!w<8M!w<8M!w<5M!w<7!sY-N!tY8N!tY8N!tY8N!tY8N!tY5N!tY3!xmGR!xm&P!xmBN!xm&|!xmGP!xmG|!xm;T!xmMP!v|8Q!v|8Q!v|8Q!v|8Q!v|5Q!v|5!sW-R!tA8R!tA8R!tA8R!tA5R!tA1!x=GV!x=&T!x=BR!x=&}!x=GT!x=G}!x=;X!x=MT!vd8U!vd8U!vd8U!vd5U!vd3!sU-V!t%8V!t%8V!t%5V!t%/!weGZ!we&X!weBV!we&~!weGX!weG~!we;\!weMX!vL8Y!vL8Y!vL5Y!vL1!sS-Z!si8Z!si5Z!si,!w5G^!w5&\!w5BZ!w5%40!w5G\!w5F40!w5;`!w5M\!v48]!v45]!v4/!sQ-^!sQ5^!sQ'!v]Gb!v]&`!v]B^!v]&1!v]G`!v]G1!v];d!v]M`!ut5a!ut,Dg01XaS42!tP2+02d!tk&!tH%!tE%Q1fQ15Q1GQ1IO1S43!%`,$44O2g01Z;S45!u3$!%7c-!sc74O1S46!sc&7O2Q45Q38O1S48!s_=3L!sW&9!sW$!uS$!t7B3jO1S4:!s^&;!t7%1!%g^1!s%42N!#bx74<O1S4=O1S4>!tDAgO1S4?!tD&@!tD&Yg01[?S4AQ38!%+L&!yF$BO2S4C!#j=?!s%74<!tt7!t|,D!s,%EO2O1S4F!u$@2YO1S4G!u$&H!u$'Q4AQ2dQ!tp%IQ!sr'J!xKAhO1S4K!sr&L!sr0b!sr&M!sr+N!vhAfO1S4O!sr&P!x-/3\!uV%QO1S4R!sl>`!sd&S!sd%2EO1S4T!v,A]O1S4U!s_&V!s_&eO1S4W!t~A!t'$X!s_&Y!{?&!tv$ZO3!{<9c!sT&[!vH/31!vH&\!vH$S4!t`$^O!${J1O!#FaMf!#4u%d!#4uAb!zU&_!#4uFd!#4uF_!#4u:h!#4u@p+02PQ!#4J6f!#4J4g!z@-!}6$!xf'a!#34$,2L!#4E7!s^-2XO1S4b!s^&c!xe&dO1S4d!s_@1^O1S4e!s_&f!s_&bO1S4g!s_A1Q1HO1S4!|B$i!sg&j!yN&>O1S4k!sg=2E!sW&l!t@&[O1S4m!t@@3oO1S4n!s_&o!s_%4!zu$p!z`2!s\+\!sT&q!sT$g01[\S4r!wX$!sy$\O1S4sO2S4tO1S4u!%]f2!s{/hQ44!wW'!#8v8hQ!#8`$8!sA8!#8J+d!sc:;O2Q!#7G6hQ!#71$F!sA8HO2Q!#5/6hQ!#4q$N!sA8PO2Q!#4'6hQ!#3u$T!sA8VO2Q!#3O6hQ!#39$!#312hQ!~{%!~]`j!~]&h!~]Bf!~]&v!~]Gh!~]Gv!~];l!~]B!s>$f0!v&0iQ!~/CjQ!}q%d!sA8!}S$g!sA8!},$k!sA8!|o$m!sA8!|Q$!|I3jQ!|;%!{q@k!tw=k!tw=k!tw=k!tw=k!tw:k!tw5!sa3l!}hDl!}h=l!}h/h!sc:!}h;l!}h=l!}h=l!}h=l!}h=l!}h=l!}h=l!}h:l!}hgn!}h&l!}hBj!}h&!$$1Gl!}hG!$$1:30!}hVm!{M=n!{M=n!{M=n!{M=n!{M:n!{MEo!tZ=o!tZ=o!tZ=o!tZ:o!tZ3!s_230!}#C30!}#<30!}#/l!sc:!}#:30!}#<30!}#<30!}#<30!}#<30!}#<30!}#<30!}#930!}#f32!}#%30!}#Bn!}#&!$%pF!ss&!}#B!$%p:34!}#U31!{0<32!{0<32!{0<32!{0932!{0C3!t==3!t==3!t=:3!t=1!s]34!|ED4!|E=4!|E-30!sc:!|E;4!|E=4!|E=4!|E=4!|E=4!|E=4!|E=4!|E:4!|Eg6!|E&4!|EA32!|E&!$'WF!ss&!|EB!$'W:38!|EV5!zk=6!zk=6!zk:6!zkA7!sx=7!sx:7!sx/!s[38!{cD8!{c=8!{c/4!sc:!{c;8!{c=8!{c=8!{c=8!{c=8!{c=8!{c=8!{c:8!{cg:!{c&8!{cB!&G`%4!$,?F3!&EtF4!$,?:3<!{cV9!zN=:!zN::!zN?;!s[:;!s[,!sY3<!{%D<!{%=<!{%/8!sc:!{%;<!{%=<!{%=<!{%=<!{%=<!{%=<!{%=<!{%:<!{%g!$L9%3!$L9A3!$L9%4!$-yF3!$L9F4!$-y:3@!{%V=!z1:>!z1=?!z1D?!z1=?!z1/;!sc:!z1;?!z1=?!z1=?!z1=?!z1=?!z1=?!z1=?!z1:?!z1E!so1@!w'D@!w'=@!w'/<!sc:!w';@!w'=@!w'=@!w'=@!w'=@!w'=@!w'=@!w':@!w'A!~4G!$O,%3!$O,A3!$O,%4!$4@F3!$O,F4!$4@:3!$O,D!uz/B!yNDC!yN=C!yN/?!sc:!yN;C!yN=C!yN=C!yN=C!yN=C!yN=C!yN=C!yN:C!yNC!sm1D!v_=D!v_/@!v_7D!v_=D!v_=D!v_=D!v_=D!v_=D!v_=D!v_=D!v_:D!v_?!},G!$QT%3!$QTA3!$QT%4!$90F3!$QTF4!$90:3H!},PF!y&=G!y&/C!y&7G!y&=G!y&=G!y&=G!y&=G!y&=G!y&=G!y&=G!y&:G!y&A!sk1H!vB/D!vB7H!vB=H!vB=H!vB=H!vB=H!vB=H!vB=H!vB=H!vB:H!vB=!|DG!$Su%3!$SuA3!$Su%4!$=gF3!$SuF4!$=g:3L!|DPJ!xe/F!xe7K!xe=K!xe=K!xe=K!xe=K!xe=K!xe=K!xe=K!xe:K!xe?!si1L!uv=L!uv=L!uv=L!uv=L!uv=L!uv=L!uv=L!uv:L!uv;!{[G!$V1%3!$V1A3!$V1%5!$B5F3!$V1F5!$B5:3P!{[PN!xA=O!xA=O!xA=O!xA=O!xA=O!xA=O!xA=O!xA:O!xA=!sg1P!uY=P!uY=P!uY=P!uY=P!uY=P!uY=P!uY:P!uY9!zrG!$X6%3!$X6A3!$X6%5!$FJF3!$X6F5!$FJ:3T!zrPR!w|=S!w|=S!w|=S!w|=S!w|=S!w|=S!w|:S!w|;!se1T!u<=T!u<=T!u<=T!u<=T!u<=T!u<:T!u<7!z8G!$Z1%3!$Z1A3!$Z1%52!z8G!$Z1F52!z8;X!z8PV!w_=W!w_=W!w_=W!w_=W!w_=W!w_:W!w_9!sc1X!tw=X!tw=X!tw=X!tw=X!tw:X!tw5!yVG!$[z%3!$[zA3!$[z%53!yVG!$[zF53!yV;\!yVPZ!wB=[!wB=[!wB=[!wB=[!wB:[!wB7!sa1\!tZ=\!tZ=\!tZ=\!tZ:\!tZ3!xtG!$]a%3!$]aA3!$]a%54!xtG!$]aF54!xt;`!xtP^!v}=_!v}=_!v}=_!v}:_!v}5!s_1`!t==`!t==`!t=:`!t=1!x:G!$_>%3!$_>A3!$_>%55!x:G!$_>F55!x:;d!x:Pb!v`=c!v`=c!v`:c!v`3!s]1d!sx=d!sx:d!sx/!wXG!$Uy%3!$UyA3!$Uy%56!wXG!$UyF56!wX;h!wXPf!vC=g!vC:g!vC1!s[1!$NP93!$NP,!vvG!$N:%3!$N:A3!$N:%57!vvG!$N:F57!vv;l!vvPj!u~:k!u~,g01\9S58p!%E0$g01]V!wL%!&iZ-Q3eO2S59!&iU/2]O1S5:O1S5;O2S5<!{f$58!%=a1p,3HAP!sz&S!&hn$Q!sS%p,4HSPH!t6%g01_8g01`KO2!v1$!%[e$sn!vH$UQ1V!v}/S5=!'Ao$!s;,!wL$Q1aO2S5>O2g01af!wh&l!wh&!'3u/g01bHS5@Q1XQ!s@1!t=$!s}+5?O2Q1p!sJ2O3!xo,!%``$!sh1oQ!t$%!sH%!$?b%5A!t5>A!~LH45!zT%43!zT8f!z7;!sV&!z7A!t{$4!vh%!zA:47!zAB1!ul,o!ul&B!w=3lS5Cg01cMS5Dg01dUS5EQ1Fp+042g01e[S5!s3$4g01f_S5G!%[=$g<S5HQ!&I8%!s0$!%tO+!s5&H!u7$!s6,!&6G&!s6'D!sF0!us$!s1+D!s1&Q1V!s/2p+040!s:'r!sy1!sS+4t!se;Q1Vg01g\S5IQ1CO1O3!s$,S5J!s5/!s$'g01h<S5K!s0$iCS5L!%\::!%v}$41O!&6c$jSS5MO4S5NO3S5Og01kWS5Pg01l_S5Qg01mgS5Rg01noS5S!&<d0!s%_<O1S5TO1S5UO1S5VO1S5WO1S5XO1S5YO1S5ZO1S5[O1S5\O1S5]O1S5^O1S5_O1S5`O1S5aO1S5bO1S5cO1S5dO1S5eO1S5fO1S5gO1S5hO1S5iO1S5jO1S5kO1S5lg0207S5mQ30!~}%!}$'oQ4E!tn$3O1Q5mQ1VO1O4S5pQ5HQ5Dg021?S5qQ1{g022G!sI'!sQ/r!sQ%Q5PQ5lQ30Q36Q!vXD!tf%sO1S5tO1S5uO1S5vO1S5wO1S5xO1S5yO1S5zO1S5{O1S5|O1S5}O4S5~!t@'qg0239S60g023YS61Q5RQ5SQ!sW$62!tt$Z!ug$63Q!sb$64Q5IQ5DO1O3S65O3S66O3S67g024K!|s'!#7{%Q31p+01fg025`S68!{v%1\O2S69Q!%l:%V!s7&:!&zP&26QS6;!sR,O!'O3/S6<g0271S6=Q1\Q2OO2S6>!~s$!sp'?!s~&2OO!'Vs$VQ2P!sl3@Q6:g027YS6Ag0285S6B!sw%f1O3pB0000i252HapB0125S6CQ6:Q6A!t''!sx/!sF$DQ!ta%!y/$6EQ!tV+!#7d$!tV$4BO2S6F!tY1G!t#&!tO%1Z!tO,!tI'H!tI0!sk%I!tL1JQ6!#<T$2!uz$K!#<O&V!s7$!s1&6;!sI+!v-3L!u4&5;O2S6M!u4,5;!u4+5<!s\3N!u105;!u15O!u10!sh0!sF$Pg028YS6Q!$yJ'6R!u/'dO2Q6I!ul'I!tK3S!w7'GQ1:O1S6TO2S6U!u1,6T!u1+!#?@$!sH%V!so3W!u<06T!u<5X!u<0!sh0!sF$YQ6Q!$wE'6Z!sN&3!|H$[!u:-\!tI3\Q6Q!${H'6]!up'b!up0M!s\3^!t=$8!s\&_!t='8!s\0C!s\3`!vN'`O2S6a!z_-`!vF,a!s\3b!z\1`!v;5c!v;0!sh0!sF$d!tF&2EO2S6e!tF,2E!}W,G!tF3f!tF02E!tF5g!}G1G!tF3h!{y$2!&/T&6iQ3VQ!#3n&!{r$!sB'!tJ3jp-0Q1CQ5Ig029JS6kO1g02:6S6lQ!s3'VS6mQ1Cf!xS$ng02;4S6oQ1C!sE$;RS6pg02<6S6q!s;'<aS6rg02=@S6sQ6sg02=`S6tg02>@S6uQ!sQ&Q6rQ!sG$Q!sB%dS6v!sB:?HS6wQ1Cg02@3S6!'=4$VO2S6yg02@VS6zg02A=S6{!sA$3O2S6|O4g02A`S6}O7S6~g02B@S70!t27f3O6S71O7S72Q2rQ6sO1Q6~O8g02Bd!sX,tO2S73g02CFf0f2g02D8S74Q1oQ60O2S75Q1!'jE$2DRf0f2O2Q60O3dg02E>!u,%f1O3O4S76i264__ffpB2126i278__varmap!s8$7i285__wit!s5$8i294__x1!y0$9i2:4__p!s4%:S77!x<&!#I_&f!t]$8!x#$79!s:&!s3$:!yW-9!s+$:S7;f0Q1UQ59!%~O$7<p,1Sp+03NO3i2;7__arith!tX$;i2<9__sat5941!s9$<i2=!s9+2!s9$=i2>!s9+3!s9$>i2?!s9+4!s9$?i2@!s9+5!s9$@i2A!s9+6!s9$Ai2B!s9+7!s9$Bi2C!s9+8!s9$Ci2D!s9+9!s9$Di2E!s9'50!s9$Ei2F!s9+!u4%Fi2G!s9+!u4%Gi2H!s9+!u4%Hi2I!s9+!u4%Ii2J!s9+!u4%Ji2K!s9+!u4%Ki2L!s9+!u4%Li2M!s9+!u4%Mi2N!s9+!u4%NQ69Q6<Q6>Q6@Q6CQ6DQ6EQ6GQ6HQ6JQ6KQ6LQ6MQ6NQ6OQ6PQ6RQ6SQ6UQ6WQ6XQ6YQ6ZQ6\Q6]Q6^Q6_Q6`Q6aQ6bQ6cQ6dQ6eQ6fQ6gQ6hQ6iQ6jQ5I!~Z$Q!~b,E]S7=!{f&!~X%Q!}_9Q!}Z$Q!}J$F;S7>Q!}`%3eO2S7?O4Q6}O7Q73Q7!v7%!s+%!v0%8!#5z%3eO2f!wp%;!s+$<!s+$=!s+$>!s+$?!s+$@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!s+$I!s+$J!s+$K!s+$L!s+$M!s+$!w7+!#<a&3WO1S7@O2!#7v+!s4$!#<^-7@O2S7A!#6]0!#7~/7@!#7~2!#7{/!sb0!sC$!x^~!x^2!#8R'!xd0Q6n!xZ,p!xZ9!#7n7Q7!y3Ag02FbS7B!y>$|Q7?O3S7CQ6zg02GES7D!s?$!#8-$\O2S7EQ10Q5:O1O3S7F!yY&O7!#7J+!zH?!t$$Q!s{%!sp%3WO1O3!sm'8!zJ;!#6a$!#6Y$!#6V'f1!wv$Yf0!{8&G!#Yy%!s=&1!s=$!x<3!#6`%f0Q2Kp,1SfMO!#3U$!{D~!{D;i2O!#3h&6!|q%Oi2P!s9+!#5c$P!#3{~!#3{9!z@B!z%9!#43@|!xi$!z#'!#47%0O2S7HO3S7I!xr&S7J!yZBIQ7>Q7C!z9,!yJ@!#<q'f0!yA&!tB$KO2S7LQ1XQ7KQ7G!#Bk%129f0p,1SO!wA%!y%~!y%;O:Q1cQ6l!'>U$7MQ7M!#g0&?Q7MO1S7Ng02GhS7O!#RW%3!%Hb&2HhS7PQ!#\U$5Q5G!x6$!#\KF2!#\KA2!#\KV1Q!#[M8Q5KO3Q!#[CC2O1O5Q5MO4S7QQ5oO2!%H8%!#XH&O4g02IlS7RQ7M!#B=$S!#g;%Cg02JNS7Tf0O1Q7PQ7Q!#XK'2O3O2i2Q2bs!y9$QO2eQ!#`9+Q5NQ5pO4eS7UQ5CQ5DQ5OQ5rQ66Q74!uZ%O2!t4%Q7P!sU$!t$'S7VQ7VO3!sv4r!sv$W!sv-~Q65g02K!#Wd'!&qQ2!s0,p+02Qg02LYS7XQ!#`</1C!tW&!s9+f0O3!uM$4!#3=~!#3=X!~~Ag02M7S7YQ6|!#@$A!~8-xQ1Cf0!uk%!}u%!#em,!}{~!}{AQ6;!wk/[Q1\g02M^S7ZQ2\g02N;S7[!&x_$7\O2S7]O2S7^O2g02N[!sb-7^g02O>Q1DQ!#m3%!sA-O2S7_O2!sC7!#A@%ZQ2\Q2eO2S7`O2S7aO2S7b!t5$OiQ5=Q7_!s+$bg02PRQ5=!s4$4p-0Q5=O2O3g02Q8!w0$C!t/$Cf!#Ag$3!s4%!|x%Q]Q1Xf!&xi$1i2R1y!sJ$R!sP'!{95!|X'!#mN,7^Q7ag02R;S7c!t@'!s%/[!tL0!s19[!sS&!t,$g02RaS7d!tv+SDS7eQ1[!ty&4O2i2S1m!sc$Si2T1n!s1$TQ1\!v\$!tr%\O2Q7]Q7`Q!tf87Z!tfE!sJ$!tf+Q!ta'Q7eQ7Z!t\,!tW%!tR&2\Q2!tR'2!tR$\Q2eg02Shg02TMS7f!tS-[Q7!v>;7f!tE'[f0O1!t5&3Q36Q2e!t/'eO2O<OBOBO<O6!#3@x=!vr$`!#I1/!#[I+7a!#H~>`!#H~@!#[C1!#4T`!#H,O6~!#@<A!#A#01ZO2O3Q7>!#G'/1_!#G',S7g!#Gu-!tEY6|!t24:!t20h!#H<D!t~$DQ7!#Oo$Yf0!#z&,7i!#3}$7:!~X$Q6V!#]e/!#7/1!#{9$O!#Tw$!#75~!#759!s+$O!s+$PO4O3O6O8Q1cQ!#B<-7NQ!#B/2!#>v&lO2Q30!#?`$6O4Q!#?L+Q!#?G0}!#?B$!v]$!#?<6~O4eS7j!#>D+!#o>+f0Q1X!#?5%63O2S7k!#?C&}O2S7l!su564O4eg02TlS7m!sw%O2S7nO6!s$%g02UMS7o!tQ0!#q8$pQ67!#^2$peQ7pg02VTS7q!sB$!t2'3Q7QO3S7!#s/&64!sd'!#r#'!#sJ'p!#qU+O3O3S7sO3S7tf0O4Q!tO+3Q7QQ7tO4S7ueQ7ug02WbS7v!$'L-46Q4!yv$wQ!%Ru<46Q4cO2S7xQ4dO3S7y!sG6fO2S7zQ4gO3S7{!sG6jO2S7|Q4kO3S7}!sG6lO2S7~Q4mO3S80!sG6oO2S81Q4pO3S82!sG6qO2S83Q4uO3S84!sG64O2S85!$s^-S86!sN67O2S87Q48O3S88!sG69O2S89!$a&$42!so%:!sN6;O2S8;Q4>O3S8<!sG6@O2S8=Q4FO3S8>!sG6HO2S8?Q4JO3S8@!sG6LO2S8AQ4NO3S8B!sG6PO2S8CQ4RO3S8D!sG6SO2S8EQ4TO3S8F!sG6VO2S8GQ4WO3S8H!sG6YO2S8IQ4ZO3S8J!sG6[O2S8KQ4^O3S8LQ6AO2S8MO2S8NO2S8OO2S8!tv$QO2S8RO2S8!td$TO2S8UO2S8!tR$WO2S8XO2S8!t@$ZO2S8!t%$\O2S8]O2f|Q7vQ7yQ8]fx!s1${Q8\ft!s1$}Q8[fpQ7vQ80Q8Zfl!s1$2Q8Yfh!s1$4Q8Xfg!s1$6Q8Wfc!s1$8Q8Vf_!s1$:Q8Uf[!s1$<Q8TfW!s1$>Q8SfS!s1$@Q8RfO!s1$BQ8QfK!s1$DQ8PfG!s1$FQ8OfC!s1$HQ8Nf?!s1$JQ8Mf;!s1$LQ6Af:Q1lO4!s$G!w2,!}y$Q!#QE'6!#QEN3!#QEA3!#QEV2!#QE`3!#QE+8^Q5SQ5wO1S8_O2!#4Q07x!un&8^Q5RQ5lQ5mQ2cO1O2S8`!sT4z!sT7a!sT%a!sT4|!sT7EO1S8bO2S8c!sW4~!sW7!$&;$8d!sT381!sT-m!%ji$8e!sL43!sL-!$+`&5|O1S8fO1S8gO1S8h!s\45!s\05xO1S8i!sL47!t~637!t~%j!sT49!sT,62!sD4;!uD1=O1S8k!sL4=!t@1QQ8!%\s$Q8eO2S8l!sW4?!sW4`!sW/m!sW4A!sW4a!sW/n!sW4C!u/1QO1S8o!sL4E!sL,8b!sD4G!sj02eO1S8p!sL4I!sL-!tV5K!u/1o!u#&q!sO&6AO2!s$GS8reQ8reg02X=Q8^!~m&Hg02YES8s!#N[$YeS8tO2S8ug02ZmS8vQ1CQ8tQ4`Q8_O4Q5HQ8uQ!s=,bQ8`!s=6eQ8a!s=6iQ8c!s=52EQ8d!sT6nQ8e!s=51\Q8h!sT63Q8i!s=66Q8j!s=53LQ62!sT6:Q8k!s=6?Q8l!s=6GQ8m!s=6KQ8n!s=6OQ8o!uE6`Q8b!sT6UQ8p!s=6XQ5!t&63cQ8qO4Q5IQ8uO1!#6_6!s$5S8wO3S8xeS8yQ8xQ7vQ!$H'%Xp!&qb6!s%~!s%]3_!&,w'8z!s,%{O1S8|O!&-J=O1S8}O1S8~!sLA!s$CS90O1S91O2S9!$Sh&!$Ji$!'Gf,!sE%3O2S9!#=/$!+7_+p+044O!sF$5!sZ$!s8'!s[&6O2S97!s[1!'T-+S98!s[$!#=3'1GQ8~O1S99O2S9:O2S9;!sc1D!t@-<!sc$!s8'Q4XO2S9=O2S9!#EH$DQ3S!xy$2LT!t^&?O2S9@!sD'V!sD%D!sD'AO2S9B!t?01VO2S9C!#zc&^O2S9DO2S9E!sM&!sB+1GQ!x#$9FO2S9GO2S9H!sq/!#>;$2S9IQ1X!s3$!&$}&2!&6;A!s%+!&4N@!x>%JO2S9KO2S9L!tL&!#`b3GQ!yR$9MO2S9NO2S9O!uC33LO2S9PO2S9!+;Y/Q4tO2S9RQ1XQ4t!vU&SO2S9T!v-612Q90!te%UO2S9!vj$W!t:4`O2S9!x'$Y!vs7|O1S9ZO2S9[O2S9\!t^/g02[MS9]Q1CQ33Q5KQ1VO4S9!wn$_Q1XQ9^Q!tK%!t4$a!uC0!s^&!$F?&!sc'bO2S9c!sc$b!sc&dO2S9e!sc74!s^,fO2S9g!s^$f!s^&hO2S9i!s^75!s^,jO2S9k!s^$j!s^&lO2S9m!s^76!s^,nO2S9o!s^$n!s^&pO2S9q!s^79!s^,rO2S9s!s^$r!s^&!xD$u!s^7:!s^,vO2S9w!s^$v!s^&xO2S9y!s^7;!s^,zO2S9{!s^$z!s^&|O2S9}!s^7<!s^,~O2S:0!s^$~!s^%:1O2S:2!s^65T!s^+:3O2S:4Q1XQ:3!s^&5O2S:6!s^7U!s^,7O2S:8!s^$7!s^&9O2S::!#O?$:;O2S:<O2S:=O2S:>O2S:?O2S:@O2S:!sI$BO2S:CO2S:DO2S:EO2S:FO2S:GO2S:HO2S:IO2S:JO2S:KO2S:LO2S:MO2S:NO2S:OO2S:PO2S:QO2S:RO2S:SO2Q7vQ2KQ92!#qD~!#qD977Q7;f0Q!$8J+Q!$$y~!$$y@!uv~!uv:!$/p~!$/p5!$-[52NO1O3S:T!$$:'S:U!$/PH!#f?$!#g[$9!|K$V!#f:&:W!$/NW7G!+LX&:X!#f3$!s~%Y!$/B=!yJ~!yJGO4Q7vQ94Q:S!|V$SQ93!#zt~!#ztXp!$/3Uy!xL$!#{-'!$Ew-!#k[EX!$D=%Q!$D%0f0!$h4,4HPB0!#k9~!#k9@!~M~!~M=!s%+Q!#wJ15HQ6kg02[iS:Zg02\US:[!#Q,$]>S:\Q1CQ39O2S:]Q!s?$Q!s:&5O2!s1'3O2S:^O3S:_O3g02]gS:`O2!y1'O3!$B@,^SS:a!sm$!s+-!$BR%f5!s6&!$NF$5O2S:bf5!sE'O4O4S:cf2!sF&4O2S:dO4f1!s7&!tV$eO4!#4tZ!$ME87O6S:f!#tzJ!$NS$HO2S:gO3Q6zQ!$=a7!#vHP!|?B6z!tF&2YO2!#5b'h!uG;8O6S:i!t\F!}^E:g!}^4!uPy1!,BX%2S:j!uX+k!uX;9O6S:l!td~!td'2!td+m!td+n!td;:O6S:o!td-:WO8!s$'!#52@i2U4__x!#v>$Ui2V4__x!$4;$Vi2W4__x4!s4$Wi2X4__x!+#,$X!#;5$i2Y4__p!sd%Yi2Z4__p!sd%Zi2[4__p!sd%[!#30>1Df5Q1!$DD$f3O2!$D@'!#ET%!}f%p!,=p'!s7$Q1DQ:pf:!s0+<!sD$f5Q91!$$d0!s+8!#<f&U!s+$V!s+$W!s+$X!#<~$!s+$Y!s+$Z!s+$[f0Q3UQ3YQ7<Q2S!$tf$!'L<%DT!#S>$!#8Y&fMp+03Q!#8`$L!'Us$!'Vf$O!#8T$!#=o~!#=o@7Q:R!s/$5Q96!#GG~!#GGA1U!#XN%H!';q'2!s8-+03U!#G_~!#G_~!#G_Y!|1@!#<>%Q:Z!#;s0:O2S:q!s:16O2S:rQ:_O3O3Q!#;w8Q!#;r4:bf6!#;m/!sn$sf6!#;m-f2Q!#;`%!#;V]:i!#;;G!#5`$8O2S:tQ!#;;l:hQ!#7i]:o!$MJF!#:]'!#;Sht!#;S`!#:n<;O6S:u!t#]!#:1;<O6S:v!#:19!#MbGU!#9{$!#9s$!#9k$i2\4__x6!s4$\!#9y$!#9q$!#9i$!#9a$i2]4__p!#:G$]!|gE1Df6!#9u%4!#9u7!{n$wf8!s:$f:Q1Uf2f5!sJ%X!,Q%'DQ:wf=!s0+?!#:,$6!#:,H!#:3H\!#:9:!s+$]!#:?'!#ZR$!#6K'O2!#:Q+!%5&3!#:Z+!sU'!#:[&+03U!#LB%!#:`/!#6j$!#:`~!#:`@;Q:Q!s/$8Q9:!#:`~!#:`B!#kS-6VO2!s5,p,4HLBr!#[@~!#[@~!#[@~!#[@M7h!$c&J!#ZX/9!#Kq'!#ZRUXf0!$AO%!#ZN%9!$bg998!x]~!x]S!|$&>Q:P!s/$<Q9=!#Cb~!#CbED!#3T%!$}Q$!s5+p+03Z!#d@~!#d@~!#d@~!#d@j!#?f$!{q%2E!{q,!|XV4X!|X_Uf0!,8Q'Xf!#yh$!|X8!#:L%D!#:L+!yD~!yDP!|e&@Q:OQ7vQ3SQ9?!|e~!|eC3U!%Fb%3HLT!#ml~!#ml~!#ml~!#mlk!$oX1TO2!#KC$!#ml,!#FW/!$uY[!++s&O2Q!#m'93S!xc~!xcM!{q&BQ:N!{q$VQ9A!{q~!{qD!+/y$!#En$!{q~!{q~!{q~!{q~X!{q|X!{qEV!xc~!xcM!{q&EQ:M!s/$CQ9Dg02_1S:!$af$Ug02__!s1+`TO3S:y!$%n%zQ74g02a9g02a_O2S:{!sw&HQ:L!sw'GQ:zQ!s@+LQ:K!s/$IQ9K!#L`~!#L`D!%YO$!+s7%:|!%Bb$+04Gp+048!#L_~!#L_~!#L_~!#L_NgO7S:}!#LbUJ!#C0]7iO2S:~!#L^%J!#C+>!xX$!x_~!x_N!|%&OQ:JQ7vQ5=Q9N!|%~!|%C5>!$jY3!{r~!{r~!{r~!{r6!{SXM!{SY!{I+M!{I:5=!x2~!x2R!{E&QQ:I!#8b&P!#8b/TQ:H!s/$RQ9S!$0o~!$0o~!$0o/!#?Q%!#<2$!$P[R1!s%Q!$Oc$!s$_S;0O2!#S/&sO2S;1!#AO$!$3$5!#~4Cg02bES;2!{Q&;1O3S;!%AXJ!#?O$Q1YQ;0!tY$f0O!%_m&4rf1!tm&4!$x:2p,2spfL!$3v~!$3v~!$3vV!ztv!%@r%F!xcP;3Q7>Q!$>]'!xPIf0Q5!$$s$Q;4!#mm0!x>,p,5HSP47!xD~!xDB!#4N%WQ:G!#4h&V!#4h/YQ:F!s@'X!s@0\Q:E!s@'[!s@0aQ:D!s/$_Q9`Q!#H6&Q:yQ9^O4!sN,eQ:C!s/$cQ9d!sN1b!sN/iQ:B!s/$gQ9h!sN1f!sN/mQ:A!s/$kQ9l!sN1j!sN/qQ:@!s/$oQ9p!sN1n!sN/uQ:?!s/$sQ9t!sN1r!sN/yQ:>!s/$wQ9x!sN1v!sN/}Q:=!s/${Q9|!sN1z!sN-:2Q:<!s/$0Q:1!sN1~!sN/6Q:;!s/$4Q:5!sN0:3!sN/:Q6!v6$:8Q:9!sN17!sN'!$t,J!s$3!$PG-g02bhS;5!$t?%7!$t?N4!$t?A4!$t?V3!$t?`4!$t?+;6Q5kO2S;!$4E%;7!~2$O!$Sw0;5Q;6Q5sO2S;8!sO&8!sO>tO2S;9!sO&9!sO>uO2S;:!sO&:!#pD$!sO8vO2S;!%qP%;;!#g;$!sO8wO2S;!#4O&<!tI>xO2S;=!sO&=!sO>yO2S;!-FR%;>Q3^!sO;zO2S;!#|`$Q;?Q9F!sO;{O2S;!%\&%;@!#MN$!sO8|O2S;A!sO&A!#EJ$!sO78fO2S;B!sO&BQ3L!sO;gO2S;C!sO&C!ul=32Q8gO1S;DO2S;!%nv%;EQ9U!sW=;DO1S;FO2S;G!sW&GQ3`!sW>FO1S;HO2S;I!sW&IQ9Z!sW>HO1S;JO2S;K!sW&K!taAJO1S;LO2S;M!sW&M!sWALO1S;NO2S;!%|<%;O!sWANO1S;PO2S;Q!sW&Q!sWAPO1S;RO2S;S!sW&S!sWARO1S;TO2S;U!sW&U!sWATO1S;VO2S;W!sW&W!sWAVO1S;XO2S;Y!sW&Y!sWAXO1S;ZO2S;[!sW&[!sWAZO1S;\O2S;]!sW&]!sWA\O1S;^O2S;_!sW&_!sW'!$y4J!s$3S;`eQ;`eg02clQ;6Q5HQ8sQ7fQ1CO2S;aQ8v!s4%Q5kQ91O4S;bQ5HQ!s@0s!s@&c!s@4t!s@&d!s@4uQ99O4S;e!s@4vQ4XO4S;f!s@4w!st&g!s@4x!s@&h!s@4yQ3^O4S;i!s@4zQ9FO4S;j!s@4{Q9JO4S;k!s@4|Q9MO4S;l!s@38fQ3LO4S;m!s@4g!tj&n!s@3;DQ9UO4S;o!s@4FQ3`O4S;p!s@4HQ9ZO4S;q!s@4J!st&r!s@4L!s@&s!s@4N!s@&t!s@4P!s@&u!s@4R!s@&v!s@4T!s@&w!s@4V!s@&x!s@4X!s@&y!s@4Z!s@&z!s@4\!s@&{!s@4^!s@&|Q5IQ;aO1S;}!#>T6!s$ES;~O2S<0eS<1Q<0Q7vQ1!%y6+!#?7D6O1Q33f0O7S<!~1$XQ<2!#;p%S<!%Xo$!%+M$!s|T!$q`$!t%%4!t%&4!#8s%S<5!t%%S<6!t+Y4!t#%!#A3%<7!t#+8!t#'9!t#Y5!t#%!#@i%<:!t#+;!t#'<!t#Y6!t#%!#@G%<=!t#+>!t#'?!t#Y9!t#%!#?}%<@Q3c!t#%A!t#'B!t#Y:!t#%!#?[%<C!#@+%S<D!t#'E!t#Y;!t#%F!t#&FQ1G!'~G$<G!t/%H!t/'I!t/Y<!t/%J!t/&JQ!+4c+;!#Yv%<K!t9%L!t9'M!t9X5T!t9%N!t9&NQ1G!+t#$<O!t/%P!t/'Q!t/YU!t/%R!t/&R!%#p,!s%>IO1S<S!#\j9<T!ti%U!ti'V!$v4$<WO2S<XO2S<YO2S<ZO2S<[O2S<\O2S<]O2S<^O2S<_O2!$dy$e5!ty,f0O2Q<3epB!%\2$vQ<6Q<_!sO%fMS<`!ue%!sN%5!sN/9Q<^Q1CQ!sI%dl!sI%8!sI/<Q<]!sI+d!sl';!sI/?Q<\!sI,!sl'>!sI/BQ<!$g'%gef0O1Q<A!sE/EQ<Z!sE%iC!sE%D!sE/IQ<Y!sE%j_!sE%H!sE/MQ<X!sE%l=!sE%L!sE/QQ<W!sE%m[!sE%P!sE/VQ6A!sE%o9!sE%U!sE'!#Ri:!yg2g030US<a!#RL%9!#RLN6!#RLA6!#RLV5!#RL`6!#RL+<b!#:E$3S<c!{o&c!#:E%!#:B8<aQ<b!#9{,3S<d!s_&d!#6x%!s_@4!sZ%e!sZ&e!sZG5!sZ%f!sZ&f!sZG6!sZ%g!sZ&g!sZG9!sZ%h!sZ&h!#8?%!sZ@:!sZ%i!sZ&i!#7r%!sZ@;!sZ%j!sZ&jQ<G!sZD<!sZ%k!sZ&kQ!#6f$!sZ?5T!sZ%l!sZ&lQ!#69$!sZ@U!sZ%m!sZ&mQ!#5&$!sZ&!#K/:S<neQ<neg031Z!|5&8!|5O5!|5B5!|5W4!|5a5!|5+Q!#E?133!+c\$!s=3!%5[%9Z!sB64!s=95!s=96!s=99Q3c!s=6:Q3L!s=6;Q<G!s=6<Q<K!s=55TQ<O!s=6UQ<TO4Q!#Go;2S<oeS<pQ<oQ7vg032cS<q!%bF%7Q<bQ8vg033kS<rQ1og0351S<sQ!&XG$!#<b$!+J3%<tO3S<uQ1{O4S<vO4S<wQ1DQ!su3Q!sp$Q<s!&X=%!#tD21Q2}!#=-0xO3S<y!t#&zO4S<{!{2$Q7v!{e&4]O!&3r%Q4\Q<tO2!&gr,;O1S<|O2S<}O2S<~!#p0&!#o|-!#p<-!$gnz!{G$!$g\$!#p<1!$f^-2O2f1!${u73!s<'ef3!$f|/!s40!#q-C!$cwX!&39+!$wG&2XO1O2S=0Q7HO3S=1!$d=J!t8FDQ!%p}+!/<3&O3S=2!t24~O8O8!$dWY!tXF=0!t@&S=3!$e+:5O6!$f&u6!s|1!weL!$>S&4EO2S=4O3S=5!#uh'!$fdU!$fJ&!$f#2!}-$1Yf!%r0%!&Vx+f!&SU1Q1DQ1Wf!+_#%1Wf6!}b&!se$3!&3Q$2!$eQK!$e?%!$e,$!%=#%,2LTQ4\f8p+03S!$Hd%!&JZ$!#wR~!#wR9g0367S=6!&[W'=7!-'-&CQ4BQ1VO3S=8O1S=9!s<&31Q1YQ7ZQ4BQ4\O2Q6;!sd,:!&ow+S=;g036XS=<!sF,=Q6F!#>H+=!#TR%=:!sE$!vx'S=>g037?S=?!s`,@Q1X!t`&2S=A!sk$!s7$!sk%UQ=:!sB$!sk,Bg037fS=C!sk,DQ=8!uS'\!uS$!sS'Eg038LS=F!sS,G!sS,=:Q31!sS,H!sd$!s=$1C!#7IT!#7C-=Q1\Q<|O2S=I!&%Y+<|!v7%1VQ<}!z/1S=J!&%\/<|!&\\3=K!&%_/!sh0!sF$L!$yA_!$y>2!$y3%g0392S=M!s1&!s9&:<!%,^&=NQ:]O3!s\'rg03:!#Ni$3;!s~$2\O2Q:^O3S=O!#Au%!$yqE!#9h&2Q:c!$yM$!%6|=:d!%6r0!#:,~!#:,'7>Q!#8['S=P!#5~+!%1YbhO2S=Q!#9]&:fO7!#9UE!s=8g03;l!t\U=2Q7YQ6y!#7Z&6S=R!#8UH=1Q7Y!#8U$g03<PS=S!sw&6|O3S=TQ=Q!&OH-!#:PY!$~eG=0Q7?!$~Zj=3!$~Z_kQ!%6E/!#=7S!$|y0!$TFM<t!$TF&!#@_+<O3S=U!#=#/!$|k^!#=9/B!$|]+!s+$!$|UB!#9,$:pf6!#4{&Q=8g03=!#7;'V!#7R%1Yf5Q30O2!#:E'f2O2f6!#:8+Q1Df8!#HQ$f5!&UE$!$}H+:w!%7y'w!%7y$!s0$>!#I'&f6!#I&$!#7>2!s+>!$}+B!$|~D7<!%jF$fBQ4BO2fB!#?1%!$|i%fCfGfHfUp+03X!$|Y/!#>s$;i2^7__sat!&e:%^i2_!s7&!&c&$_i2`!s7%!&e6%`i2a!s7&!&G7$ai2b!s7&!$8h$bi2c!s7&!$Fc$ci2d!s7&!&e-$di2e!s7&!&e+$ei2f!s7&!yN%fi2g!s7&!yY%gi2h!s7&!tx%hi2i!s7&!tx%ii2j!s7%!&XK%ji2k!s7&!tx%ki2l!s7&!tx%li2m!s7&!tx%mi2n!s7&!tx%n!s+$0i2o1q!s1$oi2p2H!sT%pi2q2H!sq%qi2r2H!t6%ri2s2H!tS%si2t1!#BP$tQ<~!,VV%!#Dh&Q7PQ<bQ5oO2S=W!#Dt%!#Oj%=W!yf,O2eg03=PS=XQ<bQ<uO2eQ1op-0g03>US=Y!#QG&vO3g03?2S=Z!#Qh,g03@6S=[!sL-S=\O4Q!sv%=\O2!'4|,101eQ<weQ7vQ<{!$76%6[!tf%p,1SQ<x!tg&!$Ow~!$Owq!&rX-!#KOEIO!$OoU!&q@&!&af%0O!&@U1!~4%!%_k/S!$T|~!$T|~!$T|9=IQ=JQ=KQ!#D{E!x7Y!%^sJ!#:g2x!#:g&!#:Y,!$U;NX!#86%1!{e,!xJ8!%^k+!%DV~!%DVA!s+$!&E{'!#3z6lO2S=]!#RW&!#3z%]!uR,O2e!~}&<y!#3u'Q!#3p+zO3Q!#3k/Q!#3f+zO3S=^!#3f+^!#3f5{e!#oc%g03@S!sn/!$1y$!sq$O2S=_Q<vQ5HQ=_Q<zQ5IQ=!&LO$3S=`O4S=aeS=bQ=aQ5CQ8s!s%$tQ1CO2S=cQ7fO2S=dQ=dQ8sQ!s7$p-0f0!sM+p-0f1g03A\S=e!'D9%8vQ1=Q7fQ!&I/'!#gv$?!#gvN<!#gvA<!#gvV;!#gv`<!#gv'f1!$T|$O1f!&Wa%u1si2v1kn200112R00012112u12vi2w1a!s?&w!s?'R12T!|0$wS=fQ8v!v|%Q8v!vw%!#e5$O4!#hb&O4S=g!x6$d!sS7lQ30O4Q36O4S=h!xU$dO1S=iO3S=jg03BaS=k!'Hz&YQ4A!wG$!#T@$lQ4E!#C^$4rQ4AQ4rQ59Q1G!#Pq'm!sO&nQ=lO2!s@,Q4]!#jR'7[!ty+1S=og03Cl!&Ww%=o!#;1~!#;1:!#5r3!&}>P!#Fs$!uz,pQ6zQ=p!#O}&!#5P9!~h$!-&,%!sc+!&}H~!&}HA=6!xV+Q!#\Y&!&24$!#\Z&!x@$!'=l%!xT%q!#II,=<!sf,!#\Q/q!#\Q%q!#\Q/Q=?!t>-!#\<-q!#\<%q!#\</Q=C!sV-!#[]'l!#\2,Q=F!sI7qp,1S!sJ,l!s;%!s+$7Q=;Q==Q=>Q=@Q=BQ=DQ=EQ=GQ!#\P1=6Q!{A&!v:+Q=m!v9-n!#_m$!{f+r!v80!sc+!v70r!v7&r!v73!t:,!v6/r!v6&r!v63!sU,!uj+n!v51!sH6rQ=m!sH,n!s:&!#_3b!#]k]1!#]w=!wP$5UO2!s71T!s723<!s7+=M!s+$NQ:qO3Q!#]e&!#]g'!%Y?7;!su,!%YE']!sv4r!sv7!#^_&!%YT@!#^P/9!#qy%7O2O4f4!#^E+f2!sV@9!sV$9!#_'/1!t6F8!s^$!#_c,!#s%'!sP,!sf&s!t,1!#`$]!#_SD:u!#6\A!%j'&4h!#6\$s!#`]/!#_X\Q!#^hJ!$lB$!#t~-2]O2S=t!#]K$=pO3!#_1'Q!#_+':jO3Q=s!#_%N!va[!#c6LJO2S=u!#:7&!#aV@u!w-~!w-8!v_&tQ7H!vp9mO3Q=u!vp~!vpU<SO2S=v!#g$'v!vF~!vF'=t!v;-TQ=v!#e}d!ufF=!%b_'!#yy9=!#zw]!{$M4!$~w'!tV;>!tV~!tV,7!tVD?!tV1!t?V=5!#}@+:mQ!#}5$w!}tH!y4&w!#4L$!sl+=5!s/&!#5&$:jQ6|!#4q%!y[,!#h7/!#h=c\i2x4__x7!s4$xi2y4__x!s`%yi2z4__x!sh%!-ze$!#hmZ1!#hy2f:Q1Xf9!#B:1!#hr&4rQ1Yf7!#hJ$!#Kl+!#i#'4O2f!#|9,!#C?-!#hl$Xf:!t%:1Yf9!#iu15O2f;!st421f?!se4f;!s],6O2f<!#jT/Q21fA!#j1$21fC!s0+!0+D%!#Y-$9!$'U%xQ1Yf:!s3&y!#Vz+y!ug1!sN$Q4rf;f9!v'/!s$%!tI%!s+V!#k:B!%i@$!/R6$y!s+$z!#Zx$!s+$!#kRA1XfN!#FP$!wY%@O2f@fGfN!#k]1AfHfOfEfFfLfMfSfTp+03e!#kg/!#M:$!#N0$^!s+$_!s+$`!s+$a!s+$b!s+$c!s+$d!s+$e!s+$!'V1$g!s+$!'TB$i!s+$j!s+$k!s+$li2{2r!#i#${i2|2q!s2%|i2}3H1!#]O$}i2~3H1!#iY$~i303H1!sM$30i313H10!s3$1i322H9!s2$2i332r!s>%3i342q!s2%4i352H8!s2$5i362H!}c$36i372H!}u$37i382H5!s2$8i392H4!s2$!#lO$!#Q:$o!s+$!'XQ$!#kY$r!s+$s!s+$tO:Q!#Ze5^!#W'+O2eQ!#[/C:!#[/N7!#[/A7!#[/V6!#[/`7!$M6+=z!'@<8O2S={eQ!s&'5CQ=dQ=fQ=hQ=iQ!#Ya&!us$3e!'>M%7\g03EN!'1x&\!#Xd~!#Xdx!#XT$!%bc%eO2S=|!#X_M2!'V|~!'V|K!%4D~!%4DP!%JN9J!#>DF7IQ=|!#>D%!'MUQ7L!#9&%7K!wY$!'MI~!'MIV!#3f5ZQ36!#4'C=z!'2=3O2S=}eQ!s&'7m!}\%O2!'0b$3G0S=~!sw&=z!#e5%=gQ=jO3S>0O3S>1eS>2Q>1Q74Q6l!#e,$>3Q>0O2S>4Q1xQ>3g03H6S>5Q1Fg03I=S>6Q5_Q6!+&p$oQ1{!s/&60Q5IQ1o!#kH%>7!s>$?Q8tO1Q7RQ8t!'KF+!sA6}!#W<$!s<&!sk'8g03JZS>9Q1kQ8wQ;~g03KfS>:!#7'K8!#7'A8!#7'V7!#7'9O2Q=`O5S>;O7Q!w'%<dQ><g03LFS>=p,2fxQ1FQ!vd%>7Q>8!uN%Q=`p+04<!uKI9!uKB9!uKW8!uK:S>>Q5K!#9QD9O1O5S>?Q5MQ1k!+5@%:Q1ng03MQS>@!xo$sO1S>AQ5H!xe$S!&e1%!s4+!#k-&!s9&8h!sB-5!sP06!sK,j!s=-:!sK0;!s40<!sY,o!s/'`!s/'_!s/'i!s/'c!sa'}!s8'a!s/'d!sA'n!s8'k!s/'l!s/'m!tH,5`!tH,!sX+p!sF-c!tv/5d!s40e!s40f!sp,e!s/'q!s/&63!s8'bQ5I!|X%3!s$aS>BQ5Ig03NZS>CO1Q;JQ!$Y=$!%%d'!%%S'!%%B'!%%1'!%$x'!%$g'!%$V'!%$E'!%$4'!%#{'!%#j'!%#Y'!%#H'!%#7'!$~~'!$~m'!$~\'!$~K'!$~:'!$~%'!$}p'!$}_'!$}N'!$}='!$}+'!$|s';|!s/&!$^c-9U!$^c=U!$^c8U!$^c8U!$^c8!s=79!s=9:!s=9;!s=9<!s=85T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=%!%,#Z!s$cS>DQ5HQ<rQ<u!s/'yQ5IQ<r!#>G&EQ5I!$+&%<rO2O1S>F!sH'Q5HQ8sQ=dQ8tO2S>GQ8v!s4%Q=hQ5}!ug%!s=0g!+>a+Q5IQ>G!t6'HO9S>IQ7t!#Ap%74Q8sg03O`S>JQ6l!'J\$2S>KQ8vQ!s9,Q!s[$O4S>LO2Q1xQ>Kg03PiS>M!#>,+60!#>0%!#@^,Q!#@Y$>>!#>y'NQ!'Kk&8Q>LO3dQ75g03QjS>OQ16f0O1Q16f1O!0iX$xQ16f2O1f1f0O!'g|'3RHS>Pf3f2O2Q!s/$1O2O3S>Q!#Z9&x!tE$P!0p7$!s/%0O2!sh&6f3O1!sA$!$Fk&>RQ>Q!sB&4O1!t$$!sB&g03S2f2!tO%f0n20!$1H&12!s-%0i3:2b2pB013:i3;2b1!s2$;pB012TS>SQ!uR4>RpB113:!s+$!%/n$TS>Tf0Q1<Q1mQ45Q1kO1S>U!'^?&kO!'ie&>P!sK%!uO$Q1<Q>UO2O3dO!$BZ$tS>Vf6f5f4f3f2Q7XQ>3Q>0Q>3Q!#GY'!#UE$=!#UEN:!s6,!#Bs7!sF+!#BsN9!#UE`:!#UE+>Wf0O3i3<1l!wC$<S>Xf1Q>5!z_7NO7f0O6ON!+R4-g03SVS>YQ>Wg03T[S>ZQ>IO1S>[!z:%DQ1w!wI$oQ!0wP$3U_S>\g03VgQ8wg03WoO2S>]Q>[!$8k${O3S>^!sZ$!+Q],?!zl'_!#`+,0!tP%Y2S>`!$7{%;Q>WQ>IO4!+Sv:=!#E\%;Q1nO5S>a!+Sy,!'>r$!uA$Z6S>b!uA&cO2O1g03[8S>dQ>W!se$g03\?S>e!sJ&fO!+T?&!#bR&!+SF$!+UY/>Y!y[&>!y[O;!y[B;!y[W:!y[a;!y[-gQ!x[0!x&5!,VF%S>h!x&2Q!w}+<Q>g!w}@!,Xm%4!,Wx$S>i!w}5gQ!wp%Q>dQ>g!s|&!w^9!+Z7F?!t@&=!t@&j!+Z:-t!s@,!+YyF;!+Yy?!0&W7S>kO!+a?/!yX1@!yXO=!yXB=!yXW<!yXa=!yX-l!yXCB!yX'm!yX<>Q>l!yX@@!x>&>!x>&n!yX5l!yX/l!s|&!yX3!wM0A!wMO>!wMB>!wMW=!wMa>!wM-oQ>[f1!wM6}!#>k$!wS&C!wS'p!wS<?Q>o!wS@A!wS&?!wS&q!wS+!'Tw&>o!wS/o!s|&!wS1!}}G!00P%4!0/^$S>r!}}4A!}}L?!}}@!00&7S>s!}}0!yP+C!yPO@!yPB@!yPW?!yPa@!yP-tQ>[f3!yP86!yP-F!yP'u!yP<B!v=&D!v=OA!v=BA!v=W@!v=aA!v=-v!{r@D!z`&B!z`&w!z`+4!{r'v!{r/v!sS%!{r4!wA47!wA-G!wA'x!wA<C!wA&E!wAOB!wABB!wAWA!wAaB!wA-y!wA@E!wA&C!wA&z!wA+!'a&&>y!wA/y!sS%!wA0!#43F!08:%4!07E$S>{!#433E!#43KC!#43?If1O2S>|!#464}!#?50!yA19!#OY$|O3S>~!y8<F!y8&H!y8OE!y8BE!y8WD!y8aE!y8,?0!y8@H!x$&F!x$%?1!x$+8!y8&?0!y8-?0!sS%!y82!vb-!#PV&I!vbOF!vbBF!vbWE!vbaF!vb-2!vb@I!vb&G!vb&3!vb+!'i|&?2!vb/!&B8$!vb/!|rG!0==%4!0<H$S?4!|r4!0<bF:!,pF:4!0<b7S?5!#=u0!xU'I!xU&K!xUOH!xUBH!xUWG!xUaH!xU-6!xU@L!wG&J!wG&7!wG+<!xU&!v1%L!v1OI!v1BI!v1WH!v1aI!v1-8!zw/8!uu%!zw0!vJ9M!vJ&K!vJ&9!vJ+=Q45!#ui$?:!sH,O4S?;!+;%+!s{-!sa3!w,+M!w,OJ!w,BJ!w,WI!w,aJ!w,-<Q>A!w,+<!v6%5IQ>CO1O3S?=!w5B!,`s%4!,_~$S?>!vR+>Q!w,%!,`@&!~=%!%_{$?;Q>SQ!#b?'tQ?:!#b7&s!#b72t!#b7'?:!#b7/!#3M&!1XR$sQ1lg03]BS??!s7%O2dO3Q?:O3Q7XQ1=Q?:!sV$!u?9P!u?&N!u?&@!u?+@f0!s?,O4i3=1bpB013=S?Af1Q1tf0O6!s~;!0H9%4!0GD$S?B!s~+?!#6;%!0G^&g03]eS?C!#76CQ!sy&O!sy&D!#763O!#76E!#A&$M!&Y`$?E!#7C:S!#7C8F!#7C&f@Q7v!|F1!vY-!t^&N!t^D@!t^&L!t^&GO6S?H!ta1}fB!#HF,R!tg5S?IO2S?Jf0Q7vQ?HQ?I!tk$D!sh,@!+8Z$?K!+8Z-S?L!sK3cO2S?M!+8Z$?N!sD3fO2S?O!+8W$?P!sD3jO2S?Q!+8T$?R!sD3lO2S?S!+8Q$?T!sD3oO2S?U!+8N$?V!sA0qO2S?W!+8H$?XO2S?YO2S?!vM$[O2S?\O2S?]!#Kw%!s_-4O2S?^!+8`/?_!sK37O2S?`!+8]$?a!sD39O2S?bQ45Q?GO1S?cO3S?d!sL3;O2S?e!+8X$?f!sD3@O2S?g!+8U$?h!sD3HO2S?i!+8R$?j!sD3LO2S?k!+8O$?l!sD3PO2S?m!+8L$?n!sD3SO2S?o!+8I$?p!sD3VO2S?q!+8F$?r!sD3!w$$s!+8C$?t!sA0!w9$u!+8=$?vO2S?wO2S?xO2S?yO2S?zO2S?{O2S?|O2S?}O2S?~O2S@0O2S@1!%[;$?LQ?]!#4N%!{>%P!-l0$1=!t<%f0!zh/!#3~$p+01WQ?Kf8Q4aQ!+z8$1yQ4aQ5!|A%fQ15Q<!-~V$!s:&49Q5IQ1w!#v{%@!%da&6!tT$NQ?\!tT3c!tT2d!tM/SQ?Mf8Q4c!tM-cQ!s|2PQ?[!s|3f!s|2g!s|/OQ?Of8Q4f!s|-f!s|3RQ?Z!s|3j!s|2k!s|/KQ?Qf8Q4j!s|-j!s|3TQ?Y!s|3l!s|2m!s|/GQ?Sf8Q4l!s|-l!s|3VQ?X!s|3o!s|2p!s|/CQ?Uf8Q4o!s|-o!s|0!ss1q!ss2u!ss/BQ?Wf8Q4q!ss-q!ss-!%sq/7vQ?_Q@1!t034!zK6D!zK-f}Q?^f8Q44!t4-4!v#3aQ@0!t$37!t$28!sy+yQ?`f8Q47!sy-7!sy3dQ?~g03^?Q1=Q!#4K$!#C%'P!#C%NM!#C%AM!#C%VL!#C%`M!#C%'g03^]Q>BQ49!us$1Q?cf<Q49!+^0%=Q?c!v2$?d!w#&45Q?EO1S@3!x#1!#<Q%!,tj$!x/,!sl&@3O2Q1}fA!t7$f0O6i3>1ApB213>!w7$fQ?}!x23;!x22>!x2+qQ?ef8Q4;!x2-;!x23hQ?|!sy3@!sy2F!sy+mQ?gf8Q4@!sy-@!sy3jQ?{!sy3H!sy2J!sy+iQ?if8Q4H!sy-H!sy3lQ?z!sy3L!sy2N!sy+eQ?kf8Q4L!sy-L!sy3nQ?y!sy3P!sy2R!sy+aQ?mf8Q4P!sy-P!sy3pQ?x!sy3S!sy2T!sy+]Q?of8Q4S!sy-S!sy3rQ?w!sy3V!sy2W!sy+YQ?qf8Q4V!sy-V!sy3tQ?v!sy3Y!sy2Z!sy+UQ?sf8Q4Y!sy-Y!#5e=[!sp2^!sp+TQ?uf8Q4[!sp-[!#5b9!#5n/?He!#E]$f:f1g03_af1Q@2Q1zQ75f0O5O2i3?2Hr!t7$?pB0120O4S@!se$i3@3Hms!|T$!$Q_$ti3A4__rc!s:$A!s\$@i3B4Hinv!s4$B!+f<$n211100001012!$1[%!t+$ti3C3Hf!t?%C!sSED2HR!sR$D!sRC!s+$1!sL'0!sL-123000i3E1e!u-$Ei3F5Hacc!uQ%Fi3G4Hac!uK%Gi3H4Hsok!s4$Hi3I3Hfb!s3$Ii3J3Hv!s3%Ji3K5Hpin!sk%Ki3L4Hsc!$bI$Li3M3Hs!sx%Mi3N2CL!u<$N!$4$$!,Zq/BO2!+u^,!,Q%%!+\;,!,ON+Q1{Q61Q!,O+&@5!$7h'3S@6O3S@7O3S@8Q!+wP1@7Q!+vj1@6Q!+_^-!sp,!&zl$7lQ7k!+_H4@5O4eQ!+_8+Q!+_39@8O3O4S@9eQ@9Q!+_-$!+^v'@5Q7sO3S@:!+^M5@:O4S@;eQ@;Q!+AA$!&D%$!%{a$!%A[$!$VI$!$V6&!$3^25!$V+01{!$V+/@<Q>8Q!$S<+@=dQ@=Q!$S73!sN%!$S70!$QT$!$Q,5Q!$Q$%uO1S@>Q>B!#W'&Q;JQ>DQ>EQ!$?',>HO9S@?Q@:!#Q&%74Q!$=|3!sF$O4S@@O!$=|%Q!$=w1!u@&!$=[-@@!$=[$Q!$9l9!$7+5!sl'!$7+6Q>YQ>WQ>ZQ@?O1S@A!$6z7Q>\Q>]Q@AO!$6f'@BQ!$6O3Q!$6J0@?!#Z51!$607Q>b!tJ&C!#p{'!$5~$Q>e!s@&D!$5yI>gQ!u80@BQ!$3@B!ts5!$2~7!tk-!$2~%!tc:!#h~;!$2d0vp!$2d-!$1g:>l!uF5!$/-A!uF5!$-l7!uF-!$-l%!uF4!tR'oQ@A!$+J,@BQ!$+,B!tR5!$'k7!tR-!$'k%!tR2!vj=r!vj4!$'Q'!$&T4>tQ@A!$$2,@BQ!$#m?>v!u86!#}17!u8-!#}1%!u84!t@+!#|l>>y!t@6!#z07!t@-!#z0%!t@0!vP={!vP4!#yn'!#xn4@BQ!#xZ??0!t~5!#uv8!t~,!#uv&!t~2!#uv/?2!s~6!#s:7!s~-!#s:%!s~-!u|<!#rx0!u|$!#rx'!#r,<?6!td6!#oI4?8!td/!#m#%!td0!sf/!#le2uO1S@Ep!#le-@F!#leJ?<Q@>!#N9$!#j-7!#il/!t4%!#il6@F!#il/vQ@EQ7!#il$uO!#il1v!#il'@E!#il=uQ1lQ!#ig%u!#ig$@E!#ig'@EQ!#hp$v!#hp3!#hV0!wq$!116'!#hQ:!#h70!sZ$!#h7'!#g7L!s^$!#g7'?Jf0Q!#GQ$!#GJ-!#GB-p!#G:Gp!#G3Gp!#G,g!#G$$!#Fw$!#Fo$!#Fg$!#F`$!#FY$!#FP$!#FH$!#FA$p!#F;'n200213=!s}%2!t-$!s'$i3O2b!t,%O!s+$=i3P4Hsn'!s4$Pi3Q5HSPH!s5%Qi3R2BP!s2$Ri3S2BS!s2$Si3T3P!%5Q$3Ti3U3P17!s3$U!#JKDV3P2!#MJ$V!uw7!sS1W3P3!$Ut$W!sSEX2P!ta%X!sREY3P2!$W%$Y!u%EZ3P2!s3$3Z!sSE[3P1!tU%[!sSE\3P18!sS$\!sSE]3P3!tU%]!uWE^2P5!sR$^!t#E_3P1!v'%_!t#E`2P!sR%`i3a3P!$|b$3a!t4+0!s_;b3P16!sS$b!t4Ec3P1!y<%c!sSEd3P1!uc%d!ucEe3P1!vd%e!sSEf3P1!z>%f!tUC!sF=i3g4SH!tC&gi3h3SH!y8%h!s[+!vT<i3SH!w%%i!v#Ej3SH!}?%j!sSEk3SH!wV%k!sSEl3SH!w%%l!sSEm3SH4!sS$m!sSEn3SH!xX%n!sSEo3SH!z<%o!sSEp3SH!x'%p!sSEq3SH!wh%q!x8?r2S!#7+$ri3s3Tbd!s3$si3t3Tx!s3%ti3u3Tbl!s3$ui3v3Tx!s3%vi3w3Td!#Vp$wi3x3Tl!s3%xi3y4HDT!#6v$yi3z4HL!s4&zi3{3TD!um%{i3|3TD!uM%|!yUE}3TL!s`%}!uzE~3TL!t$%~!sS?212wi403CpbpB0140i415C594!so$41!tdD425C593!z;$42!tfD433C!#3@$43!sSE43C!tW&4!u;E53CsbpB2145i463Csn!s3$6!s9%!s2%i473_!za%47i482MP!s2$8!tZE92MS!sR$9!sRE:3_!{A%4:!sSE;3_!{A%4;!sSE<3_!{A%4<!sSE=2_H!sR$=!sRCpB013M!sL'1!w&:!sr%i4>2HD!s2$>!tRE?4HPB'!sT$?!sTE@3HS!sS%@!sS=i4A3HL!|_$4Ai4B3Hpd!sZ$Bi4C3Hb!{0%C!zyED3Hbv!sS$D!sS=i4E4HBI!t=%Ei4F4Plen!s\$Fi4G3Ps!s3%G!t>EH3PLB!sS$H!sSEI3Pdl!sS$I!sSEJ3Pfc!sS$J!sSEK5Pb!#ge%4K!sUEL3P!~{&L!wZ?M3HP!vC%Mi4N2HK!sY$Ni4O3Hsx!s3$Oi4P4HAG!{#%Pi4Q3HAG!s3$Qi4R2H!}C%R!tbES3HRC!sS$S!sSET2H!w<%T!{G+!sR<U2!tz&!%U\$u!s+$Si4V2m!u+%Vi4W4regs!s4$Wo").
Qed.

(* ---- the symbol read at the loop head (+0xc8): sym_buf, three shadow-checked bytes, to the literal (+0x26c) or the
   match (+0x148), with s9 = lc and s8 = dist ---- *)
Lemma head_blkA : forall regs m0 m s sx,
  CI m0 m s -> agree_out GIF mem m0 -> 0 <= sx -> LB + sx + 1 + 1 + 1 <= PBL -> sx + 3 < 2 ^ 31 ->
  KREGSA regs sx ->
  let dist := sym_dist s sx in
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_compress_block + 0xc8)) : word) m s6a_rom)
           (mkst R (if dist =? 0 then ((waddr! (AddrA.f_compress_block + 0x26c)) : word)
                    else ((waddr! (AddrA.f_compress_block + 0x148)) : word)) m s6a_rom)
    /\ KREGSA R sx /\ getr R 25 = zw (sym_lc s sx) /\ getr R 24 = zw dist
    /\ (forall r : reg, reg_in r CompressBlk6a_1.CLOBI = false -> getr R r = getr regs r).
Proof.
  intros regs m0 m s sx (HB & HRC & HP & HAG) HAG0 Hsx Hroom Hsx3 HK. cbv zeta.
  open_br HB HRC HP HAG HAG0.
  destruct HK as ((P11 & P10 & P15 & P13 & P16 & P28 & P2) & P12 & P5 & P30 & P18 & P19 & P20 & P22 & P9 & P31 & P23
                  & P17 & P29).
  pose proof (CompressBlk6a_1.amem_bnd _ _ HAS5) as BS. pose proof (CompressBlk6a_1.amem_bnd _ _ HAP) as BP.
  pose proof HSPH as HSPH'. unfold HIGHMEM_LO, CB_FRAME6a in HSPH'.
  rewrite sym_dist_eq, PLB. rewrite sym_lc_eq by (first [exact Ppb | rewrite ?Plen, ?PLB; lia]). rewrite PLB.
  pose proof (wb_range (ds_pending_buf s) (LB + sx)) as W0.
  pose proof (wb_range (ds_pending_buf s) (LB + sx + 1)) as W1.
  pose proof HPB0 as HPB0'.
  destruct (Z.eqb_spec (wb (ds_pending_buf s) (LB + sx) + wb (ds_pending_buf s) (LB + sx + 1) * 2 ^ 8) 0) as [CD|CD].
  - Time run 60%nat [false; false; false; false; true]
        [RVal (ELit 0); RVal (EAdd (EVar 33) (EVar 35)); RVal (ELit 0); RVal (ELit 0);
         RVal (EApp1 0 (EAdd (EVar 35) (EVar 41))); RVal (ELit 0);
         RVal (EApp1 0 (EAdd (EAdd (EVar 35) (EVar 41)) (ELit 1)));
         RVal (EApp1 0 (EAdd (EAdd (EVar 35) (EVar 41)) (ELit 2)))]
        CompressBlk6a_1.KPA
        [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; 0; 0; sx; sn; 0; SP; 0; 0; 0] (ds_pending_buf s).
    all: try (nf; rewrite lor_shl8 by (first [apply wb_range | lia]); lia).
    all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- ?g => idtac "SIDE" g end).
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|].
    regs_of HR Hfr.
    let A := fresh "A" in symex_reg HR (24%bv : reg) as A; rewrite A; nf.
    rewrite lor_shl8 by (first [apply wb_range | lia]). reflexivity.
  - Time run 60%nat [false; false; false; false; false]
        [RVal (ELit 0); RVal (EAdd (EVar 33) (EVar 35)); RVal (ELit 0); RVal (ELit 0);
         RVal (EApp1 0 (EAdd (EVar 35) (EVar 41))); RVal (ELit 0);
         RVal (EApp1 0 (EAdd (EAdd (EVar 35) (EVar 41)) (ELit 1)));
         RVal (EApp1 0 (EAdd (EAdd (EVar 35) (EVar 41)) (ELit 2)))]
        CompressBlk6a_1.KPA
        [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; 0; 0; sx; sn; 0; SP; 0; 0; 0] (ds_pending_buf s).
    all: try (nf; rewrite lor_shl8 by (first [apply wb_range | lia]); lia).
    all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- ?g => idtac "SIDE" g end).
    exists R. split; [exact Hms|]. split; [kregs HR Hfr|].
    regs_of HR Hfr.
    let A := fresh "A" in symex_reg HR (24%bv : reg) as A; rewrite A; nf.
    rewrite lor_shl8 by (first [apply wb_range | lia]). reflexivity.
Qed.

End Walk.
End FXG.
