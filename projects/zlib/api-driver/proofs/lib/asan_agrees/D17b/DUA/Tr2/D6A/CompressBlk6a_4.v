(* reloc14 640a78567b9df84a90770914fc2de3c7 *)
(* assembled by                *)
(* unit-d            (ASan trees.c): compress_block on the dsl ASan image, part 4: the distance code and its extra bits. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_CompressBlk6a_4 () := KReplay.lz_vm "#$3^C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option!sH/!uH4Z!sf45Logic3and00C56Stdlib6ZArith6BinInt1Z2le!vE>Z01!s`>t!sB<3add!s}@2!sa=powC<9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees4D17b3DUA3Tr23D6A?CompressBlk6a_16KREGSA!vB82eq00C8!tCT8PropExec4getrK!xPD!ye-!tL-4True01C!se@4BvWfC9!tqT2E1:SymEx2Expr2z!vzx5EREGS!xA=div!w>:x00I!uKU4LibA5ExecF7mstepsF00!uOg6Segs6a8s6a_segs!y&`mkst!tcn7s6a_romC>!x/t43FXG4Walk6dc_idx!#48;4bool00!zGY9!zG%Tac6reg_in!zJxCLOBIK!u7A!#4,=sub!uTY7BitsLib3BRH!shY8DSLayout8dsl_SIZE!snb=p_pending_buf!}99or!x=[6MemRel;sub_frangesC;!x?a7!u-%A:HIGHMEM_LO!y:g;TreesApiF6a:CB_FRAME6a!xs<8ltb_spec!{n<8BoolSpec!#<I=3ltb!zF,5Lists7ListDef6Forall02I!wAY!|X%8sidecond!x1\!sn'c_denot!~6c3mkEC!vR;3app!}N=list02C:!#6oTZlibSpec6zmodel<DeflateState>ds_lit_bufsize!t,s;ds_sym_next!uQB1!#62cNoVals!u9V!{v&6U!#6&/u_13cbF!w8w!#3{,!yhdF0'K!|2i1!#8cA1K!#Jz?5Instr;branch_!sx$5K!#Bob4expr03!snj2!uX<3nat!sEC1!tTj1C4!#5h%9micromega9SatDivModCZ_mod_nonneg!s,&!#6A;6modulo!sF<>pow_pos!sn&I!#H,<!#7M<:pow!tV'!u/Bdiv!u/1I!sW5:ZM!s1';!t8%!vh$!#OD=!~~%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4ki!}>%!t|D4K!t|L!su77EnvRing5PE!{~&!stB3Op205!spE!#3J=!ur$!sF=!#Tr&2!t3E3!wF<8B!ul&C!z7@CZ!sT$Checker_sound!#Q172eq!}e8!sr-=!sr0C!zE<4find!#QWded!#AiB1!#@y_9scs!#@zh=!t^%_of_rev!v}83a!{U$!#6Uh:!u#c7pins_ok!}u=prod!#T?W!t~70K!t6A1C!xW:3nth!#3%E5!~3I3!sqF3!}JE7K!|4@!#89/!#3uD5Psatz06!sOK2!tLN!#5f6!#8y+3!sD@!wZ-7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&e!#<w;;le_preorder!zb<:comparison!yx>!sL/!#6oE4!#4fdvv!}Uc8vb_goalsI!#C+?0!#I#e;LmatchModel8wb_range!s~sp!s~m8TreesTabAlength_code_bound!t+o?dist!t&zAextra_lbits!t+vbase_!v;&!u2{d!u2y?!u2$!wA$!t&%!}Bc3vf!#Ssc8f!}C&!sodrg!~4&!#@D^6region!#[,W!#jK,6acc_in!uJY7!tY%F7accs_ok!sla8run_accsC=!uHU!#iEGcbCA!x+c;entry_state!#]n;6!}-%!v-a<symexF!#Hz%!#F``ym!u$%01!z3as!ut$!#D?Z!t]5!#c'`3run!#{F=N00!#v@@;bv_unsigned!sPA5bv_eqC!#IH68eq_ind_r!uA`7reg!|Q]!we+_reg!#4Oc7changed!sndsr_pins!uJ`5sr_id!v5ainv!vyc4s_pc!sh`9mem!#Pu^!v-+_log!#Ti9x!#H}-!zb2tra!wQb6sr_ge!#S+c:!#x8$_sub!#Io;Bdiv_le_lower!#>C$!#I&D5!#q-<mul!t:Bt_upp!t:'C3!~k%7tactics<f_equal_help!#PsH1".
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
        | apply (sh_apart_sub AddrA.d__dist_code 3392 (p_pending_buf p) PBL _ _ _ HATAB HAP); lia ].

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

(* U's distance-code index (D6U/CompressBlk6u_3) *)
Definition dc_idx (d1 : Z) : Z := if d1 <? 256 then d1 else 256 + d1 / 2 ^ 7.

Lemma d_code_idx : forall d1, 0 <= d1 -> d_code d1 = arr_get dist_code_a (dc_idx d1).
Proof.
  intros d1 Hd. clear -d1 Hd. unfold d_code, dc_idx. destruct (d1 <? 256); [reflexivity|].
  rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.
Lemma dc_idx_range : forall d1, 0 <= d1 < 32768 -> 0 <= dc_idx d1 < 512.
Proof.
  intros d1 Hd. clear -d1 Hd. unfold dc_idx. destruct (Z.ltb_spec d1 256); [lia|].
  split; [apply Z.add_nonneg_nonneg; [lia | apply Z.div_pos; lia]|].
  assert (d1 / 2 ^ 7 < 256) by (apply Z.div_lt_upper_bound; lia). lia.
Qed.

(* ---- the distance's table index, from +0x4c8 to +0x4dc: s9 = d1 = dist - 1, t1 = dc_idx d1 ---- *)
Lemma dd_blkA : forall regs m sx d1,
  0 <= sx /\ sx + 3 < 2 ^ 31 -> 0 <= d1 < 32768 ->
  KREGSA regs sx -> getr regs 24 = zw (d1 + 1) ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_compress_block + 0x4c8)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_compress_block + 0x4dc)) : word) m s6a_rom)
    /\ (KREGSA R sx /\ getr R 25 = zw d1 /\ getr R 6 = zw (dc_idx d1)
        /\ (forall r : reg, reg_in r CompressBlk6a_1.CLOBI = false -> getr R r = getr regs r)).
Proof.
  ltac2:(KReplay.run1z (kr_t_CompressBlk6a_4 ()) [] "#/wBp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8O1O1O1pB1!td%3nS1@Q1@g004LS1Ag004gS1Bg005CS1Cf1O2S1Dg005aS1Eg006=S1Ff1g006ZS1GQ11!tb+HO2g0078S1IQ1G!t|/JQ!sP&!s%+!s?&KO1S1LO1S1MO1S1NO2S1OO2O2Q1AQ1DQ1Ef1!sr'!s%;!um$PO1S1QO1S1R!uY%O1S1S!s,%TO1S1UO2S1V!tp%US1Wp,1Sp,2spp,2LTp,2DTf5f3O6g0090S1X!v\%9JS1Yf6g00:KS1ZQ15!t]1!uA,[O1S1\O1S1]O1S1^g00:nS1_g00;JS1`!sa$^O2dO3!tT$;mS1aQ1Ff3!sx$3O1O2O1O3Q!wL$=1S1b!tr1f7O4!v5$XQ1=Q1Yf7Q!t_,!tG$cQ1_O3S1dO2Q1a!uJ$!sx&!s[9!z/$e!s[&f!s[$Q1Fp,1S!w:@!x0%!sc$gO1S1hO1S1iO1S1j!v%%k!wI'O1S1lO2S1mO1S1n!tY>2Q!xu%oO1S1p!ta&q!ta$f5!u;@!t_%!{v$r!t@%s!se&t!uH&!z92!s%8!z=$u!u-,!u8/vO1S1wO1S1x!tV>1Q!tN'y!tN&z!vp'g00>KS1{Q1mQ1IQ1JQ1HO2S1|O2S1}!{FC!s%5v!tv7!u&1~O2O1S20!vWA2!x5%21O1S2!sW$3!u2%24!u2'Q1{!y&51!s+'1Q!xb%O1S25!tL+26O2S27Q!uW$28Q!t\'9!t\AgO1S2:O1S2;!tT&<!tT@2Q!tB/=O2S2>!tB&?!tB+@!tB>rO1S2A!t:&B!yD0P!s{%CO1S2D!si;N!sa&E!sa,9O1S2FO1S2G!tG>hO1S2H!sd&I!sd,7O1S2JO1S2K!z$A8O1S2LO1S2M!sl&N!}u:!wk%!}H/2OO2S2PO1S2QO3!t1<2Q1KO1S2R!s[%S!t6&T!wY/2P!w6&U!w6+VO3O2!s$7g00>hS2WQ1>!s%$Ag00?BS2Xg00@JS2Yp,3RNGg00A^S2Zp,2fxf9!tb$<!|111!uR1!s//!s2'2:O!{}72[!s51\!uK&]f8g00B_S2^O5Q!tK'0!tK4!#35&!sn3_!sn&`f8Q2^O5!#7O%!#9[70f7O6!xJ00!w?1\O1O1!sw&aO2S2bQ1af6!#5[3!s]/[O1S2!#8M%2dO2S2eQ1ag00D2S2f!sc$!se$6Q15O1S2gQ1Xg00EVS2hg00F6S2if0g00G=S2j!ws$HWS2kO3S2l!tA,2f1O2S2mQ1Yf;f1O2O3!#?1$i201rpB1120!x^'i211RpB0121O2f1Q!#:m39!#:m1:!uF-!~i$n!uF&o!#:m&L!#:m4!s[-!#4t$!#92%2!#92$Q2!|a$r!s\=1!|T$!#9%%2!#9%%2>O1S2u!s\>1!w:$O1S2v!sa&w!}702F!{u%x!sj:2F!s]&y!}n622!t%%zO2S2{O1S2|!tY>2Q!}Z'}!sz&~!sz&~O1S30!~B/!s^+J!sQ%31!sQ$g00I7S32!wd$!s{$PO1S33O2S34O1S35!~4/!tX0;Q!#?U?;Q!#??$n!s>5!#=t%9!sZ7!wN$x!s>5zO2Q!#:s3;Q24O2Q!#9U3;Q2<O2Q!#8Q3;Q2BO2Q!#7~3;Q2EO2Q!#7`3;Q2IO2Q!#7:3;Q2NO2Q!#6D0;Q2TO2Q!#5^<Q!#5Y,Q2XQ!#5O&!#3}'=Q2]f<Q!#4912`!s:&!#3b@;!#3b-!#3@$:!w#1!~x$Q2f!s>$1O3Q2gQ!~B+!~9%?!~9/!~41!~/'!sB%f0!uo,<Q!}_@=Q!}I$!}A4=Q!}'$!|{4=Q!|`$!|O4=Q!|A$!{x4=Q!{]$!{U1=Q!{G$!z}>>!te:>!te:>!te:>!te:>!te7>!te5!s[0?!|bA?!|b:?!|b+=!sZ7!|b8?!|b:?!|b:?!|b:?!|b:?!|b:?!|b:?!|b7?!|bdAQ2]f@!|b6@!|bF?!|b5>!|b:>!|b<C!|bW@!z\$S36!z_$S37!vJ0A!zb:A!zb:A!zb:A!zb7A!zbBB!tK:B!tK:B!tK:B!tK7B!tK3!sY0C!|,AC!|,:C!|,+A!sZ7!|,8C!|,:C!|,:C!|,:C!|,:C!|,:C!|,:C!|,7C!|,dEQ2]fD!|,6D!|,FC!|,5B!|,:B!|,<G!|,WD!zB:E!zB:E!zB:E!zB7E!zB@F!t1:F!t1:F!t17F!t11!sW0G!{KAG!{K:G!{K+E!sZ7!{K8G!{K:G!{K:G!{K:G!{K:G!{K:G!{K:G!{K7G!{KdIQ2]fH!{K6H!{KFG!{K5F!{K:F!{K<K!{KWH!z$:I!z$:I!z$7I!z$>J!so:J!so7J!so/!sU0K!zoAK!zo:K!zo+I!sZ7!zo8K!zo:K!zo:K!zo:K!zo:K!zo:K!zo:K!zo7K!zodMQ2]fL!zo6L!zoFK!zo5J!zo:J!zo<O!zoWL!yf:M!yf7M!yf<N!sU7N!sU,!sS0O!z;AO!z;:O!z;+M!sZ7!z;8O!z;:O!z;:O!z;:O!z;:O!z;:O!z;:O!z;7O!z;dQQ2]fP!z;6P!z;FO!z;5N!z;:N!z;<S!z;WP!yL7Q!yL:R!yLAR!yL:R!yL+P!sZ7!yL8R!yL:R!yL:R!yL:R!yL:R!yL:R!yL:R!yL7R!yLD!si/S!v\AS!v\:S!v\+Q!sZ7!v\8S!v\:S!v\:S!v\:S!v\:S!v\:S!v\:S!v\7S!v\A!}$DUQ2]fT!}$6T!}$FS!}$5R!}$:R!}$<W!}$E!|z/U!xoAV!xo:V!xo+!sZ8!xo8V!xo:V!xo:V!xo:V!xo:V!xo:V!xo:V!xo7V!xoB!sg/W!v;:W!v;+U!v;4W!v;:W!v;:W!v;:W!v;:W!v;:W!v;:W!v;:W!v;7W!v;?!|&DYQ2]fX!|&6X!|&FW!|&5V!|&:V!|&<[!|&QY!xN:Z!xN+X!xN4Z!xN:Z!xN:Z!xN:Z!xN:Z!xN:Z!xN:Z!xN:Z!xN7Z!xN@!se/[!uy+Y!uy4[!uy:[!uy:[!uy:[!uy:[!uy:[!uy:[!uy:[!uy7[!uy=!{GD]Q2]f\!{G6\!{GF[!{G5Z!{G:Z!{G<_!{GQ]!x4+[!x44^!x4:^!x4:^!x4:^!x4:^!x4:^!x4:^!x4:^!x47^!x4>!sc/_!u[:_!u[:_!u[:_!u[:_!u[:_!u[:_!u[:_!u[7_!u[;!zgDaQ2]f`!zg6`!zgF_!zg5^!zg:^!zg<c!zgQa!wn:b!wn:b!wn:b!wn:b!wn:b!wn:b!wn:b!wn7b!wn<!sa/c!uA:c!uA:c!uA:c!uA:c!uA:c!uA:c!uA7c!uA9!z/DeQ2]fd!z/6d!z/Fc!z/5b!z/:b!z/<g!z/Qe!wT:f!wT:f!wT:f!wT:f!wT:f!wT:f!wT7f!wT:!s_/g!u#:g!u#:g!u#:g!u#:g!u#:g!u#7g!u#7!ySDiQ2]fh!yS6h!ySFg!yS5f!yS:f!yS<k!ySQi!w::j!w::j!w::j!w::j!w::j!w:7j!w:8!s]/k!te:k!te:k!te:k!te:k!te7k!te5!xwDmQ2]fl!xw6l!xwFk!xw5j!xw:j!xw<o!xwQm!vx:n!vx:n!vx:n!vx:n!vx7n!vx6!s[/o!tK:o!tK:o!tK:o!tK7o!tK3!xCDqQ2]fp!xC6p!xCFo!xC5n!xC:n!xC<s!xCQq!v^:r!v^:r!v^:r!v^7r!v^4!sY/s!t1:s!t1:s!t17s!t11!wgDuQ2]ft!wg6t!wgFs!wg5r!wg:r!wg<w!wgQu!vD:v!vD:v!vD7v!vD2!sW/w!so:w!so7w!so/!w3DyQ2]fx!w36x!w3Fw!w35v!w3:v!w3<{!w3Qy!v&:z!v&7z!v&0!sU/{!sU7{!sU,!vWD}Q2]f|!vW6|!vWF{!vW5z!vW:z!vW;p+01@!vZQ}!uk7~!uk,p,3HLbg00ITp,!$J;$p,1pp,3PBL!uH&AQ1BQ1Cp,1SO2S38!s5$!sQ$g00JVO2S39!$\^&GQ1uO1S3:O2S3;O2O2S3<!sl/g00K^S3=p,1pO1O2S3>!sv%Q!s:'!tJ&2S3?Q!si'@!$Tv$LkQ1BQ39!sR+O2!s7$?!tj%!x_$g00MES3Ap,1FQ2{!ta$8O1S3B!w3%!s@'>Q1J!s817Q2JO3!s5'!t]2!#;/'S3CO2S3D!yECp+01CQ2]p+01B!yK5!s=,!yN@p+01A!yQ4!xw$!yT9!sA'!yW<E!yWH3<Q3D!v;$@Q3C!ubGG!ub&F!ub9F!ubIE!ub8D!ub=D!ub?I!ubI@Q3C!{o$T!{S-2LTO2S3E!{T'2LT!$[e3!$ZC$L!tQ$!s$+S3FO2!zx$S3GO2p,3HD!t#0D!t#$H!t#+D!t#/o!sk'I!sk+JO2p,4HSP!sY&g00NNg00OaO!$SP$O2g00Q<!uh$!sq$QO1S3K!s=%^S3LQ1E!sC%3K!|@&K!s6$!sH$RBS3M!sE,O3Q!s5%J!sT%2hQ!sg+K!sg2K!#9eDp+01Q!y1&P!y19P!y1IO!y18!#~n8hQ1@f2!sF$Q1FQ3KQ1{!s4&!#4V'KO1S3NO2S3OO2O2n010!s#$20000!yj=!$#UEf1!vN&LQ!wL&R_S3Pg00S@S3Qg00THS3RQ2!sw$Og00UNS3S!v&$g00VRS3T!$v'$VoS3UQ1@p,1SQ!s0$!#4F'!s5&1C!s/%g00WOS3Vp,2ds!sD4!z}%!s1'DT!sE3+01M!s1,N!sy+XnS3W!sy9Q34!s83!s/-g00ZJS3XQ!#4V$!s$,S3Y!s5/!s$'g00ZjS3Z!s0$\1S3[p,3lfcp,3ldlp,3d!s2$ddlg00]AS3\!td&O5S3]g00^`S3^O4S3_O3S3`g00_dS3ag00`lS3bg00aLS3cg00b>S3dg00cFS3eg00dNS3fQ!s%~!s%<g00dmS3g!~O%hO1S3iO1S3jO1S3kO1S3lO1S3mO1S3nO1S3oO1S3pO1S3qO1S3rO1S3sO1S3tO1S3uO1S3vO1S3wO1S3xO1S3yO1S3zO1S3{O1S3|O1S3}O1S3~O1S40O1S41O1S42O1S43O1S44O1S45O1S46O1S47O1S48O1S49O1S4:O1S4;O1S4<O1S4=O1S4>O1S4?O1S4@g00eLS4A!|o$3O1O1O2S4BQ4AQ2CO1S4CO4S4DQ3XQ3QO1g00fTS4E!#6\%JO2S4FQ!#6r%C!s7&G!#>w'gES4H!sR,!$1N&!s+%S4Ig00geS4JQ1JQ3:O2S4KQ1E!sp,L!s~&3:O2!s?&3;!sl3MQ4Gg00hMS4Ng00hiS4O!sw%f1O3pB0000i222Ha!~M$2S4PQ4GQ4N!t''!sx/!sF$QQ!ta%1HO2S4RQ!tV+1H!tV+1|!tV3S!s|&!tL%1H!tL,!tF'T!tF01|O2S4U!tI1VQ4E!#3B$BO2S4WQ!#CD%C!s7$!s1&4H!sI+!tS3Xg00iMS4YQ!$ve&4Z!s\&27O2Q4U!s4'8!sa3[!ul'!$i<$hO1S4\O1S4]O2S4^!u|,4]!u|,IQ1J!s7$S4_!sw3`!v/04]!v/5a!v/0!sh0!sF$b!ta-!{/$cO2S4d!tY-c!tY3!sH$e!tY3f!tY1c!tY5g!tY1e!tY3hQ4Y!$u,'4i!vd'P!vr0U!tF3j!s\$!$ys%4k!sN'>!s\0?!s\3lQ4YQ1m!s\&m!yF'm!s\/1}!s\3n!vK'NO2S4o!zt-N!vC,O!s\3p!zt1N!v85q!zt1O!v83r!zq$2D!~n'sQ3HQ!~c'!zj$!sB'!tJ3tQ1@Q3Xg00j>S4uO1g00jjS4vQ!s3&kJS4wQ!#MY$S4xg00khS4yQ1@!sE$lFS4zg00ljS4{!s;'mUS4|g00n4S4}Q4}g00nTS4~g00o4S50Q!sQ&Q4|Q!sG$Q!sB%XS51Q1@g010CS52Q1@Q13O2S53g010fS54g011MS55!u+$KO2S56O4g0120S57O7g012PS58Q4}O1Q!t79Q!t2'32S59Q1@Q53Q!sx%!#7#&2O3S5:Q54!s>&2CO2S5;O4Q57O7O8g013U!t&,~O2S5<g0147f0f2g014iS5=Q2hQ3bO2S5>Q1XQ2hg015Cf0f2O2Q3bO3dg015o!#>:$f1O3O4S5?i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!y@$6!sr$Ef0!#EI%EQ1F!%6b%!uM$S5!uB%!yS-6!#DV$_fBO2i277__arith!t'$7i287__sat48!s7$8i29!s7&9!s7$9i2:!s7%50!s7$:i2;!s7&1!s7$;i2<!s7&2!s7$<i2=!s7&3!s7$=i2>!s7&4!s7$>i2?!s7&5!s7$?i2@!s7&6!s7$@i2A!s7&7!s7$Ai2B!s7&!tx%Bi2C!s7&!tx%Ci2D!s7%6!tx%Di2E!s7&!tx%Ei2F!s7&!tx%Fi2G!s7&!tx%Gi2H!s7&!tx%HQ1Eg016NS5AQ3_Q4BO2Q!s1&CO2O2eQ!#F0+!s<$DO4eg017RS5BQ3QQ3`O2O6g0183S5C!sQ/3UQ3QQ!#>5+O3S5DO4S5EeQ5Eg019:S5F!sj$!t1'PQ!#G6$QQ3T!|/$!#G+HQ!#G#]N!s1,OQ!#E|8Q3ZO3Q3]Q3^O4S5GO3S5HQ5Df0O4Q!uj+PQ5GQ!uW%IeQ5Ig01:HS5J!#Yw'p+01RQ2oO2S5K!$tx:!sK&qO2S5L!$k^$5M!sG6tO2S5NQ2uO3S5O!sG6wO2S5PQ2xO3S5Q!sG6yO2S5RQ2|O3S5S!sG6!~s$TQ30O3S5U!sG53!}F$VQ35O3S5W!sG51dO2S5X!$CI-S5Y!sN6fO2S5ZQ1nO3S5[!sG6!v,$\!#Ob%P!so%]!sN6!v4$^Q1!uk$_!sG6zO2S5`Q2!uJ$a!uk64O2S5bQ29O3S5c!sG6<O2S5dQ2@O3S5e!sG6BO2S5fQ2DO3S5g!sG6EO2S5hQ2!y^$i!sG6IO2S5jQ2KO3S5k!sG6NO2S5lQ2QO3S5m!sG6TO2S5nQ2VO3S5o!u~6!%',$^!%',$5pO2S5qQ!%+W$!{o$1!%Cz-S5rQ4!tB$sO2S5!w'$uO2S5vO2S5!z#$xO2S5!yh$!w$${O2S5|O2S5}O2S5~O2S60O2S61O2S62O2S63O2S64O2S65O2p+01EQ5JQ5MQ65p+01A!s4$OQ64f|!s1$QQ63fx!s1$SQ62ft!s1$UQ61fp!s1$WQ60fo!s1$YQ5~fk!s1$[Q5}fg!s1$]Q5|fc!s1$_Q5{f_!s1$aQ5zf[!s1$cQ5yfW!s1$eQ5xfS!s1$gQ5wfO!s1$iQ5vfK!s1$kQ5ufG!s1$mQ5tfC!s1$oQ5sfB!s1$rQ4Np+01KQ1_O4!s$I!wo,5KQ1aQ5A!#5f%R!#5f~!#5f0O!s1,P!#5fG66Q3eQ4<O1S67!%JC'!u>'L!u>&66Q3d!sO$7O1S68Q4AQ26O!x~$9!s\4N!s\0!sT&=!sT%:!sT4P!sT7FO1S6;O2S6<!sW4R!sW7z!t,%=!sT4T!sT,4A!%4e$6>!sL4V!sz-e!#UH/4?O1S6!s'$@O1S6AO1S6BO1S6C!sl4X!sl04=O1S6D!sL4Z!u661l!u6%E!sT4\!sz0!tW%F!sL4^!u\1wO1S6G!sL4`!tH/g01:cS6HQ6E!#R3$6>O2S6I!s\4b!t~1HQ69!sW/J!sW4d!sW4:!sW/K!sW4f!u4-!vt5h!sD,6;!sD4j!up02JO1S6L!sL4l!yJ7O!w:%M!sT4n!u74M!u7/N!sW4q!tS-B!sD&4N!#bA&!s$CS6OeQ6Oeg01;kS6PQ66!#3=%Ug01=3S6Q!#JP$=SS6RO2S6Sg01>[S6TQ1@Q6RQ2nQ67O4Q3UQ6SQ!s=,pQ69!s=6sQ6:!s=6vQ6<!s=6FQ6=!s=6}Q6>!s=51JQ6C!s=6cQ6D!s=6eQ6E!s=6pQ6F!s=6sQ6G!s=6yQ6I!to63Q6J!s=6;Q6K!s=6AQ4!u-7NQ6;!sT6HQ6L!s=6MQ6M!s=6SQ6N!t&6^Q4BO4Q3XQ6SO1!#7R6!s$7S6UO3S6VeQ6VQ5JQ1AQ38Q1!#[y$1!%UER!s%~!s%'TO1S6W!#p~0!s$3S6XO1S6Y!sLA!s$CS6ZO1S6[O2S6\O2S6!#E<$AQ3>Q1E!#<^+!sH%^O2S6!#E=$!#rF%Q1CO2S6`!#Xx%!sM%aO2S6b!sM0!#=7'O2S6c!t%$!#=I'1GQ6YO1S6dO2S6eO2S6f!sc&!t#+2MO2S6gO2S6h!tp'E!x1$2LT!tE&iO2S6j!sD'H!sD%D!sD'kO2S6l!s~33KO2S6mO2S6n!u#/p+01PO2S6o!#oJ%PQ1UO2S6pO2S6q!sQ3QO2S6r!sQ&Q!#aC&!#v<,!s%B!%\1D6sO2S6tO2S6u!vx1W!vx-v!vx$W!vx/!y<$wO2S6xO2S6y!ux31!uH$zO2S6{!t#14O2S6|!sx$4!vc&}O2S6~!si4!|Q$6Z!tw$70O2S71O2S72!sO7RO1S73O2S74O2S75!sJ66WO1S76O2S77O2S78!tf/g01?;S79Q1@Q3gQ3ZQ1CO4S7:O2S7;Q1EQ7:Q!tS%<O2S7=!uK0!s^&fQ3gO1!sc,>O2S7?!sc$>!sc&@O2S7A!sc7h!s^,BO2S7C!s^$B!s^&DO2S7E!s^7i!s^,FO2S7G!s^$F!s^&HO2S7I!s^7j!s^,JO2S7K!s^$J!s^&LO2S7M!s^7k!s^,NO2S7O!s^$N!s^&PO2S7Q!s^7l!s^,RO2S7S!s^$R!s^&TO2S7U!s^7m!s^,VO2S7W!s^$V!s^&XO2S7Y!s^7n!s^,ZO2S7[!s^$Z!s^&\O2S7]!s^7o!s^,^O2S7_!s^$^!s^&`O2S7a!s^7p!s^,bO2S7c!s^$b!s^&dO2S7e!#Of$7fO2S7gO2S7hO2S7iO2S7jO2S7kO2S7lO2S7mO2S7nO2S7oO2S7pO2S7qO2S7rO2S7sO2S7tO2S7uO2S7vO2S7wO2S7xO2S7yO2S7zO2S7{O2S7|O2S7}O2S7~O2Q5JQ38Q6\Q4FQ4IQ4KQ4MQ4PQ4QQ4RQ4SQ4TQ4VQ4WQ4XQ4ZQ4[Q4^Q4`Q4aQ4bQ4dQ4fQ4gQ4hQ4iQ4jQ4kQ4lQ4mQ4nQ4oQ4pQ4qQ4rQ4sQ4tp-0!v;$XQ4uO1Q!#gt%Q4xQ!#g`%Q4z!#g'81?WS8!#f69!#fM=!#f?&CO2S81g01@;S82Q53!#f2%S83g01@bS84!sk7f3O6S85O7Q!#gb&83O8Q5<Q5?pB212!#a7$!#a+$5!#eB$i2I4__p!#eP$IS86!uk&!y7'f0O2f1O2Q1D!#eF-!s+$IS87f0!sN$!%qI8!#8>'i!#7b388!$-c&89p,1SfQO!tl%!#d9$!#d-$!#c{$:!s+$;!s+$<!s+$=!s+$>!s+$!uP%@!s+$A!s+$B!s+$C!s+$D!s+$E!s+$F!s+$G!s+$H!yX~!yXfQ!yS:85!yVB!#lx088O2O3Q82g01AFS8:!yz-JO2S8;Q10Q1uO1O3S8<!#m0&!yV,!t;A3!#mr+6[O2S8=!zf+>!z6C!z-'?!z-+f1!y`%f0Q!y3+O2!%|N$!t,%@!z@7Af0Q38!yY~!yY<O4Q5JQ6_Q7~Q5JQ3>Q6^!ym~!ym-!yjY!x;@81!x;$!#3p&!#3HM!x+$E!#31%!#3,1f0!$AC,4HPB0O!#nT$!wi&S8!w0%!~G~!~G~!~G1!s%+!v/$!s%-3UQ4ug01AiS8Cg01BUS8D!#T9$C>S8E!sJ$kO2Q!s<$Q!s7&iO2!s1'gO2O3S8FO3g01CgS8GO2!xn'O3!xp'g01DSS8H!sj$H!t-%E1S8I!xa$f2Q!#{G$4O2O4f1!sI%Q!sD'3!s625!sT&5O2S8J!#bx%!#4bY!#:J87O6!#4zJ!#|1$!~a$KO3Q82Q!#4Z'S8L!zk-!tgQ!{vC82!tI'LO2!t>+M!uG;8O6S8N!t\E!}=F8K!t=+O!uS~!uS%!&2>%!uX,P!uX;9O6S8Q!w6~!w6'2!ta3R!ta;:O6S8S!#4^->O8!s$'!#A0BJ4__x!$BY$Ji2K4__x3!s4$Ki2L4__x4!s4$Li2M4__x!s^%M!#:X$i2N4__p!sd%Ni2O4__p!sd%Oi2P4__p!sd%P!~y?1Af5!#;<&f3!#AH'T!$V~%BQ1C!}9%Uf7!$0I&f5!sD%8Uf:!s0+<!#;p$5Q6[!$/B0!s+8!#<,&J!s+$K!s+$L!s+$M!#<E$!s+$N!s+$O!s+$Pf0Q3GQ3JQ89Q3>!$H8$3PBLp,2DT!#mi%!#88%fMfQ!#8<$L!$L0$!$M7$O!#7m$!#=3~!#=34bQ7}!s/$`Q6ag01EOS8V!w@$Bg01F=!s1+G2O3S8W!#Lr$8XQ5=g01GWg01H=O2S8YO4S8Z!sq$fQ7|!s/$cQ6e!#>/~!#>/,86Q!#H:$!#[k-4eO2!s5,p,4HLBr!#A:0S8[!s/$!#Gp~!#Gp~!#Gp~!#Gp@3Q54Q!#GX$!#GM%:O1O3!#GJ^d!#5$'!#GDH!#GA/Ef0!x_$!#G9'd!$4p0!}o%f0Q6c!y&D\!s/$!}4~!}4&hQ7{!}4'gQ8XQ!|U%]!s:$jQ7zQ5JQ3EQ6i!|U~!|U73G!$Uy%3HLT!v<3^!s/$!#Q2~!#Q2~!#Q2~!#Q2N3F!#Q2%Q!#Pg6!#P/J!#P+6!$^c'O2Q!#Oz6f0Q3E!xN>_!s/$!{d~!{d&lQ7y!{G$HQ6k!{G~!{G8J!#=/%3HD!uw4`!s/$!{G~!{G~!{G~!{GSI!{G|I!{GEH!xN>a!s/$!{G~!{G&nQ7x!#8,&m!#8,+b!s:$qQ7w!s/$oQ6p!#A\~!#A\7p+01bQ1U!$8e$bp+01`!#b?~!#b?~!#b?~!#b?S!#@^,1U!#N`,cO7S8d!{e,c!#a7Je!#@t3!s~$2S8fQ1V!#a$6g!#hB%C!xI$!xP~!xPB!{l&uQ7v!s/$rQ6t!#J,~!#J,8!$BL$c!$aH%O!v,%cp+01a!#jp~!#jp~!#jp~!#jpa1HO2O!#J94M!#J9/S8h!#J<Us!#J<QS8i!|I1!#93$!xv+O2S8j!#JJ%s!#JJ6S8k!|X/cO2S8l!yT~!yT@!|[&yQ7u!s/$vQ6x!|[~!|[<!$+X-!vh'!s:,p,3Hsn!#<^2m!s/$!|i~!|i~!|ih!{UWw!#RkX!{9+w!#R]:v!wuCn!s/$!{2~!{2&{Q7t!#AU&z!#AU+o!s:$~Q7s!s/$|Q6}!#s<~!#s<~!#5t&!$g]'2!s%O1!s%RSO1!s$aS8pO2!#I4&3O2S8q!#I7$!#uM4!#hzDg01Hc!{<&8qO3S8r!{6JS8s!vN$BQ1FQ8p!tY$!#v:$!$8r$2f1!tm&t!{J1S8uf0p,2spfI!#vF0!s+$!#4/~!#4/~!#4/'!z_w!#N_$!#=B,4\!#=B,!x^JrQ54Q!$$l'!#{WGBf0Q4_!#kz$8t!#k]0!$n-$!%3o$5HSP47!#{\2v!s/$!#4Q~4Q5JQ72Q7r!#4Q%71!#4Q&!s@$5Q7q!s@'4!s@08Q7p!s@'7!s@0=Q7o!s/$;Q7<Q!#k-&Q8WQ7:O4!sN,AQ7n!s/$?Q7@!sN1>!sN/EQ7m!s/$CQ7D!sN1B!sN/IQ7l!s/$GQ7H!sN1F!sN/MQ7k!s/$KQ7L!sN1J!sN/QQ7j!s/$OQ7P!sN1N!sN/UQ7i!s/$SQ7T!sN1R!sN/YQ7h!s/$WQ7X!sN1V!sN/]Q7g!s/$[Q7\!sN1Z!sN/aQ7f!s/$_Q7`!sN1^!sN/eQ4N!s/$cQ7d!sN1b!sN'!$b7@S8w!sC=!$>F-g01IFS8x!$bJ%S!$bJ~!$bJ0P!s1,Q!$bJG8yQ47O2S8z!}T&z!}T$!#vq%!$@f&8xQ8yQ48O2S8{!sO&{!sO>9O2S8|!sO&|!sO>:O2S8}!sO&}!#m'$!sO8;O2S8~!sO&~Q2M!sO;<O2S90!sO%90!tI>=O2S91!sO&1!sO>>O2S9!#n$$Q92!%Bz$!sO8?O2S93!sO&3!#Th%!sO66!sO$4!sO&4!#L[$!sO8@O2S95!sO&5!#DU$!sO8AO2S96!sO&6Q1p!sO;BO2S9!#|+%97!ul=3fQ6BO1S98O2S99!sW&9Q70!sW=98O1S9:O2S9;!sW&;Q73!sW>:O1S9!wx$=!sW&=Q76!sW><O1S9!wW$?!sW&?!taA>O1S9!ve$A!sW&A!sWA@O1S9!vD$C!sW&C!sWA!vD$DO2S9E!sW&E!sWADO1S9FO2S9G!sW&G!sWAFO1S9HO2S9I!sW&I!sWAHO1S9JO2S9!%'y%9K!sWAJO1S9LO2S9M!sW&M!sWALO1S9NO2S9O!sW&O!sWANO1S9PO2S9Q!sW&Q!sWAPO1S9RO2S9S!sW&S!sW'!$fDL!s$1S9TeQ9Teg01JJS9U!t9$UQ6Qg01KSS9VQ1!y@$WQ6TQ!s4$Q4!|1$4S9XQ3UQ!s@08!s@&Y!s@49!s@&Z!s@4:Q6dO4S9[!s@4;Q2MO4S9\!s@4<!st&]!s@4=!s@&^!s@4>Q3KO4S9_!s@4?Q1UO4S9`!s@36?Q6sO4S9a!s@4@Q6wO4S9b!s@4AQ1pO4S9c!s@4B!tj&d!s@398Q70O4S9e!s@4:Q73O4S9f!s@4<Q76O4S9g!s@4>!st&h!s@4@!s@&i!s@4B!s@&j!s@4D!s@&k!s@4F!s@&l!s@4H!s@&m!s@4J!s@&n!s@4L!s@&o!s@4N!s@&p!s@4P!s@&q!s@4R!s@&rQ3XQ9WO1S9s!#>86!s$ES9tO2S9ueQ9uQ5JQ1!$Qq+Q!%Op<Q!%Ok'Q3gf0O7S9v!}j&v!#;u%S9wi2Q1xpB112!$[Z$!t%T!$_9$!t-%x!t-&x!#8}%S9y!t%%S9z!t+Yh!t#%!#@l%9{!t#+|!t#'}!t#Yi!t#%!#@J%9~!t#':!#Lk$QS:1!t#Yj!t#$:2!t#%:2!t#+3!t#'4!t#Yk!t#%!#?^%:5Q2S!t#%6!t#'7!t#Yl!t#%8!t#&8!#@6%S:9!t#':!t#Ym!t#%!#?\%:;Q2c!t#%<!t#'=!t#Yn!t#%>!t#&>!$k?&1Q1;!#Y=%:?!t9%@!t9'A!t9Yo!t9%B!t9&BQ1GQ2RO1S:C!t/%D!t/'E!t/Yp!t/%F!t/&F!$m[,!s%;]!#\%9:G!ta%H!ta'I!$cU$:JO2S:KO2S:LO2S:MO2S:!s?$OO2S:PO2S:QO2S:RO2!$Mj$L2!tq,f0O2Q9wepB012QQ5JQ9zQ:R!sO%MJS:S!u]%!sN%y!sN/}Q:QQ1@Q!sI%dl!sI%|!sI-:1Q:P!sI+d!sl&:0!sI/4Q:O!sI,!sl&:3!sI/7Q:N!t_%Nbf0O1Q:6!sE/:Q:M!sE%P@!sE%9!sE/=Q:L!sE%Q\!sE%<!sE/AQ:K!sE%S:!sE%@!sE/EQ:J!sE%TX!sE%D!sE/IQ4!ti&V6!sE%H!sE'!#R6:S:T!yb2g01WRS:U!#Qq%U!#Qq~!#Qq0R!s1,S!#QqG:V!#9e$3S:W!{:&W!#9e%!#9]8:UQ:V!#9>,3S:X!s_&X!#6;%!s_@h!sZ%Y!sZ&Y!sZGi!sZ%Z!sZ&Z!sZGj!sZ%[!sZ&[!sZGk!sZ%\!sZ&\!#7Z%!sZ@l!sZ%!%[=%:]!#75%!sZ@m!sZ%^!sZ&^!#6h%!sZ@n!sZ%!#a6%:_Q!#61$!sZ@o!sZ%`!sZ&`Q!#5\$!sZ@p!sZ%a!sZ&aQ!#4U$!sZ&!#JT:S:beQ:beg01XWS:c!{`&T!{`~!{`2Q!{k0!{`G!#G|33gQ3!%/h%!s=0!$y}%76!sB6h!s=9i!s=9j!s=9kQ2S!s=6lQ1p!s=6mQ2c!s=6nQ:?!s=6oQ:C!s=6pQ:GO4Q!#Fb:S:eO2S:feQ:fQ1_g01Y`S:g!%Oz%T!y@$X!#O[$ZiS:hQ2hO2O1S:iO4S:jeQ:jQ5BQ6Q!s%$R!#Oz$:kQ9VO2S:lQ:lQ6QQ!s7$p-0f0!sM+p-0f1g01[oS:m!%v{%6TQ1=!u/$aQ1FQ!%Dm'[!yt~!yt2X!s1,Y!ytInf1!#q:$O1f2O4O2i2R1yi2S1si2T1kn200112R00012112S12Ti2U1ai2V1n!sD&U!sD'R12VpB012UO2g01]4S:o!v<&!v&%V!v&~!v&2S!s1,T!v&IpQ3XQ:lO1S:qO3S:reQ:rQ5=Q4v!s=&sQ:qO2S:tQ1XQ:sg01^:S:uQ2Yg01_AS:vQ4?Q3bQ3U!%`L$Q3XQ2hO1O3S:wQ3XQ1?Q6!'T@$:xg01`^S:yQ2\Q6UQ9tg01ajS:z!v@~!v@/T!s1,U!v@:S:{O2Q:iO5O7Q!v4%|dQ:|g01bJS:}p,2fxQ2YQ!up%:wQ:x!uB%Q:i!zP/!u?~!u4$!s1'V!u?<~Q3Z!xZ%Q2\!&%S%WQ2^g01cUS;0Q4AQ2_O1S;!tP$6RQ3e!%1O%!s4+!#6a$O1S;2!s<&6C!sE-iO1S;3!s7-jO1S;4!sQ'E!s/&4@!sI-mO1S;5!s7-nO1S;6!sQ'!t,'69!s/'7!s/'D!s/'<!sd-t!t~+6:!s/'=!s/'M!s/'G!s/'I!s/'J!sj-{!sj,K!s/'L!t_'B!s/'!u;-41!vD/42!sf,>!s/'N!s/'F!s/';Q3X!{r%3!s$CS;7!sGC8Q3Xg01d^S;9O1Q9!tG$9WQ!#`['!#`J'!#`9'!#`$'!#_o'!#_^'!#_M'!#_<'!#_''!#^r'!#^a'!#^P'!#^?'!#^-'!#]u'!#]d'!#]S'!#]B'!#]1'!#\x'!#\g'!#\V'!#\E'!#\4'!#[{'!#[j'9r!s/&!#>g-70!#>g=0!#>g80!#>g80!#>g8!s=7k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=840!s=9!yU942!s=93!s=94!s=95!s=96!s=%!#cvZ!s$cS;:Q3XQ:hO1!#E'$Q:hQ:!#D~$;;!sA3lQ6R!sA%<O9S;=Q5D!#A?%5=!#Eg$edS;>Q4v!%qT$2S;?Q6TQ!s9,Q!s[$O4S;@O2Q1XQ;?g01fmS;A!#<_+3b!#<b%!#?+,Q!#?#$:~!#=P%S;BQ!%rc&8Q;@O3dQ5>g01gnS;CQ1!#V?$16f1O!#b|$XQ16f2O1f1f!';q&@g01hLS;Df3f2O2Q!s/$!%{/$;E!$1U$!sN%Q;D!'rh$!s/%0O2!sh&6f3O1!sA$!&<u%S;FQ;E!sB&4O1!t$$!sB&g01i6f2!tO%f0n20!&>#&12!s-%0i2W2b!$y;$Wi2X2b!%<7$X!s+$VS;GQ!uR4;FpB112W!s+$X!s+$VS;Hf0Q1<Q2]Q1aQ2\O1S;IQ5=Q1@Q2\!w@%!uM$!sK%!uO$Q1<Q;IO2O3dO4i2Y1HpB212YS;Jf6f5f4f3f2g01iZS;KQ:sQ:q!s+$!#G20Y!#G2~!#G20V!s1,W!#AW:;L!#G50;Mf0O3i2Z1l!vr$Zf1Q:u!z96;BO7f0O6ON!&E--g01j8S;NQ;Mg01k=S;OQ;=O1S;P!yl%AQ2gQ1XQ2hQ!'yV$1lAS;Qg01mIQ6Ug01nQO2S;RQ;PO2O2Q2kO3S;S!%`B%!&Cb'!'135!tM%oTS;T!#Oq%XQ;MQ;=O4!&Fm:Y!#D@%!'3N3!%aO$;Mg020XS;U!u;&VO2O1g021ZS;WQ;M!sb$g022aS;X!sJ&YO3!&GL%!#V|$!ve$1!&HM1;N!x}&Z!x}~!x}2W!s1,X!#M1G;ZQ!w}0!wL5\!~l'[!wO2Q!wJ+YQ;Z!wJ@Z!wJ&Y!vT$S;\!wM5ZQ!w@%Q;WQ;Z!s|&!w-9!&LSF[!t@&Z!t@&]!&LV3Z!&LVHY!&LV7!'7m12e!s>0!&Kp7]!vf'^!vf/!#]V&!yX'f0!yT3\!yT~!yT2Y!s1,Z!yTI_!yTC^!ul'`!yT<[Q;_!yT@!#O:&[!x:&a!yT5_!yT/_!s|&!yT3!vu0]!vu~!vu2Z!s1,[!vuIbQ;Pf1!vu51Y!#=3$S;c!v~&_!s5%d!#5}3!v~,\Q;b!v~@]!v~&!'9k$S;e!v~+1!v~'b!v~/b!s|&!v~1!}LG_!t8&^!&Vy8^!}II]!}I8\!}I:\!}I=a!&]#G!yI+_!yI~!yI2\!s1,]!yIGQ;Pf3!yF86!y7%f!ui&b!s5%g!yF>_!ue&`!ue~!ue2]!s1,^!|0Ih!{8@`!y~&_!{8&i!z%+4!{8'h!{8/h!sS%!{83!vl57!v]%j!vl&c!s5%k!vl>`!vl&a!vl~!vl2^!s1,_!vlIl!vl@a!vl&!'>&$S;m!vl+5!vl'l!vl/l!sS%!vl0!~|Gc!t6&b!~|9b!~|Ia!~|8`!~|:`!~|=e!xK%n!#3#C!y:29!s^%oQ!sa3!y-0!#tP&d!y-~!y-2a!s1,b!y-Ip!y-@d!wv&c!y-&q!wy+8!y-'p!y-/p!sS%!y-1!v2/d!v2&e!v2~!v22b!s1,c!v2Ir!v2@e!v2&!'@5$S;s!v2+9!v2'r!v2/r!sS%!v2-!|8Gg!t4&f!|89f!|8Ie!|88d!|8:d!|8=i!#<6H!xU'f!xU&g!xU~!xU2d!s1,e!#<>H!xR>h!wD&g!xR&t!wG+<!xR&!uV%h!uV~!uV2e!s1,f!{,Iu!zD/u!uE%!zD0!ur9i!ur&!'B$$S;v!ur+=Q1a!#pu%w!sH,O4S;xf!&\]$Q!s{0!sa3!vU+i!vU~!vU2f!s1,g!vUIyQ;1!vU+y!xT&XQ;!+KV$!vZAj!vZ&i!vZ&z!uw+>Q!vR%!s@%O4!|X%ef0O1Q;xQ;GQ!#]c'`Q;w!#][&_!#][2`!#][+w!#][%!#]V&{!#:?&Z!sP$_Q1_Q1`!s2%O2dO3Q;wO3S;|Q;KQ1=Q;w!~A$!u@9l!u@&k!u@&}!u@+@!#3a$!s?%O4i2[1b!xk$[f1Q2`f0O6!s{;k!s{&j!s{&~!s{+?!#5-%!s@%O4g023dS<0!#5~Cm!sy&!'Cu$S<1!#6%3l!#6%Hk!#6%7j!#6%9j!#6%<of1O2S<!#6+?f@Q5J!|:1!w#-!u/&k!u/D!{=$jO6S<!tr-!+DM$aO2S<4!t|&iO1O3S<5!sK3dO2S<6!sK17!uL01YfB!uF%8!uU&n!#8X4S<9O2S<:O2S<;O2f0Q5JQ<3Q<;Q!&;&$!tB/oO2S<<!&Y{-S<=Q1AQ!+FC1@!&Y`$<>!&Y`$<?!sD3wO2S<@!&Y]$<A!sD3yO2S<B!&YZ$<C!sD3~O2S<D!&YW$<E!sA/3!uc$F!&YQ$<GO2S<HO2S<IO2S<JO2S<KO2S<LO2S<M!s}21!vn$N!&Yl/<O!sK3fO2S<P!&Yi$<Q!sD3qO2S<R!y|/S<S!sK3!v7$T!&Yc$<U!sD3zO2S<V!&Y`$<W!uq34O2S<X!&Y]$<Y!sD3<O2S<Z!&YZ$<[!sD3BO2S<\!&YW$<]!sD3EO2S<^!&YT$<_!sD3!v_$`!&YQ$<a!sD3NO2S<b!&YN$<c!sA0TO2S<d!&YH$<eO2S<!v`$gO2S<hO2S<iO2S<jO2S<kO2S<lO2S<mO2S<nO2S<o!&/#$<=Q<L!#5O%!{/%l!+W>%=!t<%f0!zR/!#5#$S<pp+01_Q<<f8Q2oQ!&k_$2iQ2oQ3U!|8$d!s/'aQ3XQ2g!wy%qO3S<r!~S&6Q5JQ37Q<K!tO3q!tO12r!tH,sp!#\;$6f8Q2q!tH-qQ!t#1<?Q<J!t#3t!t#2u!t#,tp+01WQ<>f8Q2t!t#-t!t#3AQ<I!t#3w!t#2x!t#,up+01SQ<@f8Q2w!t#-w!t#3CQ<H!t#3y!t#2|!t#,vp+01OQ<Bf8Q2y!t#-y!t#3EQ<G!t#3~!t#130!t#,wp+01KQ<Df8Q2~!t#-~!t#/!sv1!+dH$!sv-5!sv,xp+01JQ<Ff8Q31!sv,31!sv-!$yC/5JQ<OQ<o!t32!+&^$!zX2D!zX0yp+01FQ<Nf8Q1d!t:,1d!v33QQ<n!t-3f!t-2n!t#,zp+01BQ<Pf8Q1f!t#-f!t#3SQ<m!t#3q!u/4+01k!u//{f}Q<Rf8Q1!{<-1!{<4UQ<l!t'3!{<21!z;-|fyQ<Tf8Q1!{9-1!{94WQ<k!s|3z!z82!y7-}fuQ<Vf8Q1z!s|-z!s|3YQ<j!z534!s|29!s|,~fqQ<Xf8Q24!z2-4!s|3[Q<i!s|3<!s|2@!s|+=0fmQ<Zf8Q2<!s|-<!s|3]Q<h!s|3B!s|2D!s|,1fiQ<\f8Q2B!s|-B!s|3_Q<g!s|3E!s|2G!s|,2feQ<^f8Q2E!s|-E!s|3aQ<f!s|3I!s|2K!s|,3faQ<`f8Q2I!s|-I!s|3cQ<e!s|3N!s|2Q!s|,4f]Q<bf8Q2N!s|-N!#3$<2T!ss2V!ss,5f\Q<df8Q2T!ss-T!~}:!#31/<3e!u5$5Q<:g024>S=6Q1=Q<4!#Mr/l!#Mr~!#Mr0i!s1,j!#MrG=7g024\S=8Q;8Q2a!uh$1!#EV+f<Q2aO1S=9Q5=!va$!#Ep'2S=:O6Q<5!w3'!#AW&Q<{!sS0j!sS%;!wE%!sN-!#B1,eS=<Q!+cg$aO2S==f0O6i2\1!%8Z$\!w-$7Q<9Q!w%&6!w%&=7Q!u2&d!u27dO1S=>Q!tx%7!tx7!tF+dO2S=?f0O!'#|$\!#HD$f:f1g025`S=@f1Q<rQ2jQ5>f0O5O2i2]2Hr!y`$]!s+$0!y4,i2^3Hms!sr$!%q@$Yi2_4__rc!s4$_!sW$^i2`4Hinv!s4$`f1f0O2n211100001012!$0x%!sF$Yi2a3Hf!t@%a!sSEb2H!+}n$b!sRC!s+$1!sL'0!sL-12Q000i2c1e!u-$ci2d5Hacc!uQ%di2e4Hac!uK%ei2f4Hsok!s4$fi2g3Hfb!s3$gi2h3Hv!s3%hi2i5Hpin!sk%ii2j4Hsc!''R$ji2k3Hs!sx%ki2l2CD!tn$l!$3E$!'MQ&L!#Dv$1BQ1J!'Kc%MQ3OO2S=AO2S=BQ1EQ=A!&Zf$=Cg026k!sK'Q1J!%D:x!'Ap$NO2S=D!'8?+3!'8?+!to%E!#Nl'000S=F!'8B/3!'8B4=G!'AX0!sk$H!#OY,2S=I!%E`5!%E]2!&:v%!%Eb'!&7'F!%[g-KO1O3S=J!%Dq%!%Do:Q=Ef!x;%!%IO~!%IO,i2m!'1B%!'3'$mi2n!s7&!~,%nS=K!x`x=DQ=FQ=GQ!wF81!%J$t6!%OP/S=L!%IsGg027WS=MQ1@Q=JQ8;!%P@1!%J'HQ3Kf0O2S=NQ1Bg028:S=O!|]%!&R}$!zP-!'9B%afDO!%OJ~!%OJ3!s+$!%]a$nO5g028W!~T+3KQ!xu~!xu<!%]$\d!%]$N!xL+56O!xFK!s+$!%]''f!%]'$!xB%!$r/'!x@+!s+$I!%eC-a!%kn$ap+01_O!%e@~!%e@3!s+$!xV+!#_{$=BQ=CO2Q3PQ3QQ5HQ3aQ2kQ3cQ4BQ4CO4S=P!$HL&!xu~!xu6Yp!$#~$OO2!v\,`O2Q=!'bq$C!#:`%b!sI$!w=-000!#3R^!~}JQ5;!~m$:!~mN!~c$Q2CQ5@!~W7cfF!~W~!~WBi2o!#8M%!tK%oQ1BQ5AQ5GQ4C!'Bu$5G!'#D$!'Bu-PQ5GQ=PO4eQ!'Bp$5H!#Kk$!'@#/!'Bk$!y`,O3S=QO4S=ReQ=RQ!'Bf1QQ66O3Q=Q!'@q0QQ66Q!s]%SeQ=SQ!'@l1S!#eo$=TQ!'@l=S!'@l$=U!'@l$=V!sG6tO2S=W!#f2$=X!sG6wO2S=Y!#f5$=Z!sG6yO2S=[!#f8$=\!sG6~O2S=]!#f;$=^!sG531O2S=_!#fA$=`!sG51dO2S=a!#e~/=b!sN6fO2S=c!#f%$=d!sG6!v,$!#m&&!wb&f!sN6!v4$g!#f/$=h!sG6zO2S=i!#f2$=j!uk64O2S=k!#f5$=l!sG6<O2S=m!#f8$=n!sG6BO2S=o!#f;$=p!sG6EO2S=q!#f>$=r!sG6IO2S=s!#fA$=t!sG6NO2S=u!#fD$=v!sG6TO2S=w!#fJ$=x!sG55pO2S=yQ!'@^'P!'@^1=z!%3G$={O2S=|O2S=}O2S=~O2S>0O2S>1O2S>2O2S>3O2S>4O2S>5O2S>6O2S>7O2S>8O2S>9O2S>:O2S>;O2S><O2S>=!#9V$FQ5JQ=VQ>=p+01B!s4$XQ><f}!s1$ZQ>;fy!s1$\Q>:fu!s1$^Q>9fq!s1$`Q>8!'@i$=bQ>7fl!s1$dQ>6fh!s1$fQ>5fd!s1$hQ>4f`!s1$jQ>3f\!s1$lQ>2fX!s1$nQ>1fT!s1$pQ>0fP!s1$rQ=~fL!s1$tQ=}fH!s1$vQ=|fD!s1$xQ={!'@i$!vQ$p+01L!'@^W=!'<3&8yQ!'>d4=U!sD-!'>L3=W!sD-!'><3=Y!sD-!'>%3=[!sD-!'=q3=]!sD-!'=i3=_!sD-!'9K3!~X$!sD'!'=93=c!sD-!'=%3!~K$!sD'!'<y3=g!sD-!'<q3=i!sD-!'<Y3=k!sD-!'<F3=m!sD-!'<33=o!sD,!'<34=q!sb-!'<33=s!sD-!'<'3=u!sD-!';s3=w!sD-!';`3!}~%!td&!';`U>>eQ>>eQ6PQ8y!~~%6UO3S>?eQ>?Q5JQ!'2B$!'1~$!'1]$!'0~$!'0h$!'0P$!'08$!'/z'!'/B-UO2S>@O2S>!#y5$A!#Ab+RO2S>B!sQ&RQ6sO2S>CO2S>DQ7vO2S>EO2S>FO2S>GO2S>HO2S>IO2S>JO2S>KO2S>L!&|&~!#D-Dc!#Tg$>MQ8l!#D#2e!sB&N!#D&0S>O!&'e1!&xv%U!#H<~!#H<@!s+$o!v^~!v^5>MQ!v#,?Q!&uD-!v#~!v#I!#s;$6_Q>LQ!&uV~!v;B!&sI~!&sI$!s+$!xr~!xrM!&gr-!&gu6@Q3UQ4uQ8C!&sS0lO2Q8FO3Q!&sA8Q!&s<,!&ra'2!s624Q!&rg$!&sBC6!&sB%6O2!#=Y%!&=1YNQ!&r<]8MQ!&nj~!&nj&2R!&4v'Q!&nG/!t>;!&r/Z!&qM<;O6!vD]!&ph;<!s|0!&pe-!#YQGJ!s+$K!s+$L!s+$Mi2p4__x!sF%p!#Yw%B012N!s+$O!s+$Pi2q4__p!sr%q!{WE1Af6Q!&p@06O2S>Pf8!s:%>Pf!+';'f6!s:+=!s0+!%qN$f6!&pJH!#[[0!&pP:p!#[y$!s+$!&pV/!s+$q!&p\'!#=m$f!#>@%Q!&pl,+01f!&pq<QfUp+01d!&pv6!#50$!#8e~!#8eFbQ>KQ!&p@'>J!s/$!&p@{!#8qA!&ok~B!#8q~!#8qO!&lF~!&lF$!s+$!x\7hQ>IQ!&lG'>HQ!&lG~!u}C!&l/~B!x\~!x\R!&i>~B!x\@lQ>GQ!&iP~!uqC!&i8~B!xP~!xPR!&fG~B!xP@nQ>FQ!&fH$>AQ>E!s;$rQ>@!#Ll~!#Ll@!#Om%>Q!#;a$+01d!#Oq~!#Oq~!#OqdeQ!&d50f!#af$!v5~!v5N!yZ%>D!&dG%>BQ>C!yN~!yNI!&dY'g!&dY0gp+01e!y`~!y`~!y`giQ!&a=0g!v5~!v5T!#4<%!&aL~!&aL$!#7/A!tc%!#9f~!#9f~!#9fK!&^X~B!xP@{Q7tQ!&^Y~!&^Y/!|#HsQ!&Ye+M!#}h~!#}h@!s+$!x|~!x|=!&W'~B!x|<!&Q$JQ8xQ:d!&O1$>R!#U7$>R!&IU9:d!&O1$>!&B8%>S!sO>9O2S>T!sO&T!sO>:O2S>U!sO&U!&O19:d!&O1$>V!sO&V!&O19:d!&O1$>!%~Y%>W!tI>=O2S>!%~I%>X!sO>>O2S>!%~>%>Y!&O19:d!&O1$>!%~3%>Z!&O19:d!&O1$>!%~$%>[!&O19:d!&O1$>!%}u%>\!&O19:d!&O1$>!%}j%>]!&O19:d!&O1$>!%}_%>^!ul=9!xZ$!%}T%>_Q!&HE8:dQ9!x1$!%}I%>`!&Ny9:dQ9!w`$!%}>%>a!&Nq9:dQ9!w7$b!sO&b!tI>!v=$!+[<%>c!sO>!ul$d!sO&d!sO>DO2S>e!sO&e!sO>FO2S>f!sO&f!sO>HO2S>g!sO&g!sO>JO2S>h!sO&h!sO>LO2S>i!sO&i!sO>NO2S>j!sO&j!sO>PO2S>k!sO&k!sO>RO2S>l!sO&lQ!&Mqb>meQ>meQ9U!t+$tO2S>neQ>nQ!&3i3Q:UQ:p!&1r&>o!tR&o!&1rCp!&1r/>p!s_&p!&0-Cp!&1r&>q!sZ&q!sZG!&1r$>r!sZ&r!sZG!&1r$>s!sZ&s!sZG!&1r$>t!sZ&t!&1rCp!&1r&>u!sZ&u!&1rCp!&1r&>!&Hj%>v!&1rCp!&1r&>w!sZ&w!&1rCp!&1r&>!&Hr%>x!&1rCp!&1r&>y!sZ&y!&1rI>zeQ>zeQ:cQ:VQ:eO2S>{eQ>{Q1_Q!&+c'!t1$:iO4S>|eQ>|Q5BQ!&+8CQ!&+3=;_f!&&A1!&&26!&&$>!%ao2W!$`m%:{!%4<0:qO3S>}eQ>}Q!&$1&!%`A2!&$#$2kQ!&$#+>~!%`T&!sh%?0dQ?0Q!%}s3!sN%!%}s-YQ;L!%|D5XQ2^Q;0Q!%|79!%|&4!%{z'!%{r4!+B^$4@!$X0$?1Q4AQ3KO1O!sk'!%|&'!%{zX?1Q!%ySC?2!%1s&Q9>Q!%lu,!%le,;<O9S?3Q=Q!wq&5=Q!%l@3!sF$O4S?4O!%l@%Q!%l;1!w&%!%l;4;L!%l;&?5!%l;,?4!%l;$Q!%hG-Q!%hB7;Zf!$o;&!%fH5!tF%?5!%fH6Q;NQ;ZQ;OQ?3O1S?6!%f>7Q;QQ;RQ?!#=u$2kO3S?7Q!%aEB?3!%5_1!%a'9U!tJ&8O!%a32X!s@&9!%eCI:nQ!u80?7Q!%_R0!ts0Z!sV$!ts4]!ts4:nQ!tk,:n!sb%!tc:!%CB;!%]J/!%1w$[!%4$HZ!%4$7!,pR1!,06$!,0%-Y!$Ob%!sN$!%1j$!%_i0!#6;&!vl'!%bW-;b!vh4!t6&mQ!%\YD!vs5e!xh5b!vs-!%\?&!vs4Q!%`?-^!$oa~!$oa0[!s1,\!$oaG?:Q?6!%`?,!vO+!%`6'`f!%o26!vX,]Q?:!vX5!%:i,^!#7%%]!v@$!vo+!%`0&?:!vo-?:!sy&9!%`0H!%Xn,!z\'_!z\I^!z\8]!z\C]!z\5!yw,!%]21!zg6;NQ;hQ?6!%^1,!w8,fQ!%Z-A;l!za6!%Wz+!%[h'l!za/!%Wz%!vp3!tK3!%[_&d!x]Ba!{;&b!{;~!{;2_!s1,`!{;I;!zO@b!zO&a!zO1!%[Y&?;!zO/;!sP%!v]0!zM=q!zM4c!zMIb!zM8a!zMCa!zM>!x>%ff1O2S?<O!%[RE!x|,oQ!sX3!xs0dQ;r!zI6!%V1+!%Y='r!zI/!%V1%!vj1!s~/e!ys&f!ys~!ys2c!s1,d!ysI=!ys@f!ys&e!ys1!%Y:&?=!ys/=!sP%!v/-!yq=t!yq4g!yqIf!yq8e!yq=>N!yg?j!%Y%PgQ;u!yA6!%SI+!%Vx&;y!yA/!%QW%!v80!sf/!%Q8+=!%Q81S?>!%Td8!sY/!tA%!z'%j!z'~!z'2g!s1,h!z'I?!%Td,??!u^%!%Td?!%Q3,!%TJ&!%Q3&!wy%!%TJ$?>Q;{Q!%S:=!%Q$,!%Rx%!%Q#&!vz$!%Rs9!%OU,?!%OU2!%RTEn!|K&m!|K1!{W'm!{WIl!{W8k!#6JBk!$Q2$?@O2S?AO1S?B!{j:20!{jC!%Rg4!vn/!%TpK!y@$kO6S?!%OQ,!%R]'!%M]$?D!sA-6!uK3j!uK&!$[x%S?F!uH0<8Q!%U$2S?GO2S?HO2S?I!%RT&?CQ?IQ5JQ!%P'$!%Od$!%OL-!%OB'!w,$S?JQ<mO2S?KO2S?L!%Kr:m!%Kr$!%KU$`!%KUF!,#N$:CQ1_O3Q<qO3O3S?M!wD&!%KX9m!%KX$!%KB$\!%KB7!si1!%KB4m!%KB$!%K+$X!%K+7!si2!%K+3m!%K+$!%Jn$T!%Jn7!si2!%Jn3m!%Jn$!%JX$P!%JX7!si2!%JX3m!%JX$!%JB$L!%JB7!si-!s`131O2Q!%J+$K!%J+7!s`,!#rG/5JQ<OQ?!xj31dO2Q!%Ig$G!%Ig7!uB2QQ?!xF31fO2Q!%IQ$C!%IQ7!si1!zU$!si3!%IQ7lO!%IQ+?Nf~!%IQ7!tn2!%IQ3m!%IQ$<|fz!%I;7!sf2!%I;3m!%I;$<}fv!%H}7!sf2!%H}3m!%H}$<~fr!%Hg7!sf2!%Hg3!,}j%=0fn!%HQ7!sf2!%HQ3m!%HQ$=1fj!%H;7!sf2!%H;3m!%H;$=2ff!%G}7!sf2!%G}3m!%G}$=3fb!%Gg7!sf2!%Gg3m!%Gg$=4f^!%GQ7!|7<2TO2Q=5f]!%G;7!|49!|@0?Ce!zn$DQ?HQ!%G67m!#@D~!#@D0j!s1,k!#@DHOQ=8Q?2!%G12jO1Q=9Q=;O6Q?D!vR'!#9,&Q?!v|$!s9/!#bq$!sK0!#9\,eQ!%F`$pB!%F[&?FQ?G!%F[2!t\,!%F[+Q1FQ?E!#qh$1S?PQ=>!tJ&?P!x>$!#<>'?PO3!tx+!s]$!,M<%?QO1S?RQ!#3A/!#<j/l!#N[,!#3Q$g029C!v}$!st%aQ?QQ?A!tI$@Q1=!#<v$Q1aO2!$+R~!$+R34Yp+02=!%0g02=!%0g32?!%0gZ!'vUI6O3g029`!s9'6Q53!'`-,!%<JCX!s+$F!,Nl'F!%<Z%O3pB!+\1%!u?%@!u?%!,Km$!$:p~!$:p@8!z#&?RQ?B!{8$!%MR7Q=@f1Q?M!%MM-!ul$!%MG3!s`$!%M@%!s+$!%M8%!s+$`!%L/Ga!sLH!%L{c!tl$!%Ke$d!s+$!%M0$!,TS$g!s+$!,S9$i!s+$j!s+$ki2r2Hq!s2$!%O#$lf0O1n200212[!t1%2!t:$!s'$i2s2b!t9%!%M;$[!&,{FM!#KM%L!#KM8L!#KMHK!#KM7!-z39!sA'!#S};!-z9Eei2t5HSPH'!ua$ti2u4HDT!s4%ui2v4HL!s4&vi2w2_H!s`$wi2x4HPB'!s4$x!wx7!xF/i2y3HS!sS%y!sS=i2z3HL!t<%zi2{3P29!sZ${i2|3P17!s3$|!%T,D}3P2!#6=$}!tiE~3P3!&^s$~!sSD302P!ta$30!sRE13P2!w/$31!u%D323P2!s3$32!sSE33P1!tU%3!sSE43P18!sS$4!sSE53P3!tU%5!uWE62P5!sR$6!t#E73P1!v'%7!t#E82P!sR%8i393P2!u5%9!t4+0!s_;:3P16!sS$:!t4E;3P1!y<$3;!sSE<3P1!uc%<!ucE=3P1!vd%=!sSE>3P1!z>$3>!tUC!sF=i3?3P24!sm$?i3@2HK!s2$@i3A3Hd!t-%Ai3B3Hsx!s3$Bi3C2!s?&Ci3D2!s>&Di3E1m!s1$Ei3F4regs!s4$Fo").
Qed.

(* ---- the distance code: send_bits (dfc[dc], ddl[dc]) with dc = _dist_code[idx], from +0x4dc to after the bi_valid
   store (+0x60c), with s10 = dc, s8 = 4 dc and s11 = the new bi_valid ---- *)
Lemma dcode_siteA : forall regs m0 m s sx idx d1,
  CI m0 m s -> agree_out GIF mem m0 -> 0 <= idx < 512 -> 0 <= sx /\ sx + 3 < 2 ^ 31 -> 0 <= d1 < 32768 ->
  let dc := arr_get dist_code_a idx in
  sb_room PBL s (arr_get ddl dc) -> 0 <= arr_get ddl dc <= 15 ->
  KREGSA regs sx -> getr regs 25 = zw d1 -> getr regs 6 = zw idx ->
  let s2 := send_bits s (arr_get dfc dc) (arr_get ddl dc) in
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_compress_block + 0x4dc)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_compress_block + 0x60c)) : word) m' s6a_rom)
    /\ CI m0 m' s2
    /\ (KREGSA R sx /\ getr R 25 = zw d1 /\ getr R 26 = zw dc /\ getr R 24 = zw (dc * 4)
        /\ getr R 27 = zw (ds_bi_valid s2)
        /\ (forall r : reg, reg_in r CompressBlk6a_1.CLOBI = false -> getr R r = getr regs r)).
Proof.
  intros regs m0 m s sx idx d1 (HB & HRC & HP & HAG) HAG0 Hidx Hsx Hd1. cbv zeta. intros Hroom Vdl HK P25 P6.
  open_br HB HRC HP HAG HAG0.
  destruct HK as ((P11 & P10 & P15 & P13 & P16 & P28 & P2) & P12 & P5 & P30 & P18 & P19 & P20 & P22 & P9 & P31 & P23
                  & P17 & P29).
  pose proof (dist_code_bound idx) as Hdc.
  assert (Edl : pb ddl (arr_get dist_code_a idx) = arr_get ddl (arr_get dist_code_a idx)) by (apply pb_small; lia).
  pose proof (Hdfc15 (arr_get dist_code_a idx) ltac:(lia)) as Vfc.
  assert (Efc : pb dfc (arr_get dist_code_a idx) = arr_get dfc (arr_get dist_code_a idx)) by (apply pb_small; lia).
  pose proof HDT0 as (HDTa & HDTb). pose proof HPB0 as HPB0'.
  pose proof (CompressBlk6a_1.amem_bnd _ _ HAS5) as BS. pose proof (CompressBlk6a_1.amem_bnd _ _ HAP) as BP.
  pose proof (CompressBlk6a_1.amem_bnd _ _ HADT) as BD.
  pose proof HSPH as HSPH'. unfold HIGHMEM_LO, CB_FRAME6a in HSPH'.
  unfold sb_room, Buf_size in Hroom.
  destruct (Z.ltb_spec (16 - arr_get ddl (arr_get dist_code_a idx)) (ds_bi_valid s)) as [CF|CF];
    [specialize (Hroom ltac:(unfold Buf_size; lia))|].
  - Time run 160%nat [false; false; false; false; false; false; false; false; false; false; false; false; false]
        [RVal (ELit 0); RVal (EApp1 6 (EVar 46)); RVal (ELit 0); RVal (ELit 0); RVal (EApp1 4 (EApp1 6 (EVar 46)));
         RVal (ELit 0); RVal (EVar 36); RVal (ELit 0); RVal (EApp1 3 (EApp1 6 (EVar 46))); RVal (EVar 47);
         RVal (ELit 0); RVal (ELit 0); RVal (EVar 34); RVal (EVar 33); RVal (ELit 0); RVal (ELit 0); RVal (EVar 33);
         RVal (ELit 0); RVal (ELit 0); RVal (EVar 36); RVal (ELit 0)]
        (CompressBlk6a_1.KPA ++ [(25, EVar 40); (6, EVar 46)])
        [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; 0; d1; sx; sn; 0; SP; 0; idx; ds_bi_buf s] (ds_pending_buf s).
    all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- ?g => idtac "SIDE" g end).
    site_fin Hms HR Hfr HB HRC HP HAG MS MP ltac:(st_flushA)
      ltac:(split; [kregs HR Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|];
            split; [bv_flush (27%bv : reg) HR nf|]; fr_weak Hfr).
  - Time run 160%nat [false; false; false; false; false; true; false]
        [RVal (ELit 0); RVal (EApp1 6 (EVar 46)); RVal (ELit 0); RVal (ELit 0); RVal (EApp1 4 (EApp1 6 (EVar 46)));
         RVal (ELit 0); RVal (EVar 36); RVal (ELit 0); RVal (EApp1 3 (EApp1 6 (EVar 46))); RVal (EVar 47);
         RVal (ELit 0)]
        (CompressBlk6a_1.KPA ++ [(25, EVar 40); (6, EVar 46)])
        [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; 0; d1; sx; sn; 0; SP; 0; idx; ds_bi_buf s] (ds_pending_buf s).
    all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- ?g => idtac "SIDE" g end).
    site_fin Hms HR Hfr HB HRC HP HAG MS MP ltac:(st_keep nf)
      ltac:(split; [kregs HR Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|];
            split; [bv_keep (27%bv : reg) HR nf|]; fr_weak Hfr).
Qed.

(* ---- the distance's extra bits, from +0x60c to +0x740: for dc >= 4, send_bits (wrap32 (d1 - base_dist[dc]),
   extra_dbits[dc]) with s11 = bi_valid, then bi_valid's store ---- *)
Lemma dextra_siteA : forall regs m0 m s sx dc d1,
  CI m0 m s -> agree_out GIF mem m0 -> 0 <= dc < 30 -> 0 <= sx /\ sx + 3 < 2 ^ 31 -> 0 <= d1 < 32768 ->
  let extra := arr_get extra_dbits_a dc in
  (extra <> 0 -> sb_room PBL s extra) -> 0 <= d1 - arr_get base_dist_a dc < 2 ^ 15 ->
  KREGSA regs sx -> getr regs 25 = zw d1 -> getr regs 26 = zw dc -> getr regs 24 = zw (dc * 4) ->
  getr regs 27 = zw (ds_bi_valid s) ->
  let s3 := if extra =? 0 then s else send_bits s (wrap32 (d1 - arr_get base_dist_a dc)) extra in
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_compress_block + 0x60c)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_compress_block + 0x740)) : word) m' s6a_rom)
    /\ CI m0 m' s3
    /\ (KREGSA R sx /\ (forall r : reg, reg_in r CompressBlk6a_1.CLOBI = false -> getr R r = getr regs r)).
Proof.
  intros regs m0 m s sx dc d1 (HB & HRC & HP & HAG) HAG0 Hdc Hsx Hd1. cbv zeta.
  intros Hroom Hbdle HK P25 P26 P24 P27.
  open_br HB HRC HP HAG HAG0.
  destruct HK as ((P11 & P10 & P15 & P13 & P16 & P28 & P2) & P12 & P5 & P30 & P18 & P19 & P20 & P22 & P9 & P31 & P23
                  & P17 & P29).
  pose proof (extra_dbits_bound dc) as Hxd. pose proof (base_dist_bound dc) as Hbd.
  pose proof (extra_dbits_zero_iff dc Hdc) as Hz.
  pose proof HPB0 as HPB0'.
  pose proof (CompressBlk6a_1.amem_bnd _ _ HAS5) as BS. pose proof (CompressBlk6a_1.amem_bnd _ _ HAP) as BP.
  pose proof HSPH as HSPH'. unfold HIGHMEM_LO, CB_FRAME6a in HSPH'.
  destruct (Z.eqb_spec (arr_get extra_dbits_a dc) 0) as [EZ|EZ].
  - (* dc < 4: no extra bits *)
    assert (Hc : dc < 4) by (apply Z.ltb_lt; congruence).
    Time run 20%nat [false; true] [RVal (ELit 0)]
        (CompressBlk6a_1.KPA ++ [(25, EVar 40); (26, EVar 43); (24, EShl (EVar 43) 2); (27, EVar 36)])
        [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; 0; d1; sx; sn; dc; SP; 0; 0; ds_bi_buf s] (ds_pending_buf s).
    all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- ?g => idtac "SIDE" g end).
    exists R, m. split; [exact Hms|]. split; [split; [exact HB | split; [exact HRC | split; [exact HP | exact HAG]]]|].
    split; [kregs HR Hfr | fr_weak Hfr].
  - (* dc >= 4 *)
    specialize (Hroom EZ).
    assert (Hc : 4 <= dc) by (apply Z.ltb_ge; congruence).
    unfold sb_room, Buf_size in Hroom.
    destruct (Z.ltb_spec (16 - arr_get extra_dbits_a dc) (ds_bi_valid s)) as [CF|CF];
      [specialize (Hroom ltac:(unfold Buf_size; lia))|].
    + Time run 160%nat [false; false; false; false; false; false; false; false; false; false; true]
          [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 9 (EVar 43)); RVal (EApp1 10 (EVar 43)); RVal (ELit 0);
           RVal (EVar 47); RVal (ELit 0); RVal (ELit 0); RVal (EVar 34); RVal (EVar 33); RVal (ELit 0); RVal (ELit 0);
           RVal (ELit 0); RVal (EVar 36); RVal (ELit 0)]
          (CompressBlk6a_1.KPA ++ [(25, EVar 40); (26, EVar 43); (24, EShl (EVar 43) 2); (27, EVar 36)])
          [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; 0; d1; sx; sn; dc; SP; 0; 0; ds_bi_buf s] (ds_pending_buf s).
      all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- ?g => idtac "SIDE" g end).
      site_fin Hms HR Hfr HB HRC HP HAG MS MP
        ltac:(rewrite send_bits_flush_eq by (unfold Buf_size; lia); st_eq;
              [ nf; f_equal;
                [ f_equal; [lia | apply byte0_eq; unfold sb_nb; eapply nb_eqm2; [lia | rbm | nf; vcongr]]
                | lia
                | apply byte1_eq2; unfold sb_nb; eapply nb_eqm2; [lia | rbm | nf; vcongr] ]
              | lia
              | nf; rewrite (szwrap_small 32 (0 - ds_bi_valid _ + 16)) by lia;
                rewrite (Z.mod_small (d1 - _) (2 ^ 16)) by lia;
                apply srl_eq64'; [lia | rewrite wrap32_id by lia; symmetry; apply wrap16_id; lia | lia]
              | nf; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia ])
        ltac:(split; [kregs HR Hfr | fr_weak Hfr]).
    + Time run 160%nat [false; false; false; true; false; false]
          [RVal (ELit 0); RVal (ELit 0); RVal (EApp1 9 (EVar 43)); RVal (EApp1 10 (EVar 43)); RVal (ELit 0);
           RVal (EVar 47); RVal (ELit 0)]
          (CompressBlk6a_1.KPA ++ [(25, EVar 40); (26, EVar 43); (24, EShl (EVar 43) 2); (27, EVar 36)])
          [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; 0; d1; sx; sn; dc; SP; 0; 0; ds_bi_buf s] (ds_pending_buf s).
      all: try (lazymatch goal with _ : regs_ok _ _ _ |- _ => fail | |- ?g => idtac "SIDE" g end).
      site_fin Hms HR Hfr HB HRC HP HAG MS MP ltac:(st_keep nf)
        ltac:(split; [kregs HR Hfr | fr_weak Hfr]).
Qed.

End Walk.
End FXG.
