(*            (shared C5               , rules                ):                          ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*             (helper on          's claim;           's helper shape         ): speed edition; the proofs of blk_DCb0a, blk_DCb1a, blk_DCb2a, blk_DCT1a, blk_DCT2a are in
   the NEW helper modules Ifb5dc / Ifb5dct (this file's FILE was over 120 s); every name, statement and Definition body here is
   unchanged. *)
(*        (                ), seat of             ,           ;                   ifbk (my copy of        's                          ) from                   md5          (the BARE form; the laid whole-path edition is md5         , tied by       's verify table)): the Walk section over
   Both/J6BA/IfwCtxA.iff_pre_wA (infback.c's fixed tables, the window free, the footprint in the record), in the
   footprint form (symexF / mstepsF). Top-level definitions stay Both/J6A's. GENERATED. 
   EDITION 4: the access tactic also tries every footprint fact (acc_any). EDITION 5: the zero-step constructor of the footprint form. EDITION 6: the J6BA branch rewrites the goal-pattern form too. *)
(* b2 (                ), seat of             ,             the both twin of              (ASan text md5                                 ), a HAND twin and a walk text whole: the copy from the output, +0x7e0 .. +0x988 (L127325 .. L127431): blk_DC0a, the three byte segments blk_DCb0a / blk_DCb1a / blk_DCb2a, do3_tripA, do3_loopA, the tail blk_DCT1a / blk_DCT2a, with the both registers and the block's 12 trap checks. No split and the template's name: on             's        (A) the template's one top-level definition (SVcopy, the fourth spill list) and its four in_SVcopy lemmas are not defined on the both image, so nothing is left outside the Walk section. sh_bounds comes from If6a_4Wk.v. The preamble (context, facts, local tactics) is If6a_3W.v's. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InffastCtxa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import IfSpeca. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import IfSpec6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import IfShA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import UbChkA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_4Wk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6B Require Import IfwLayout IfBkModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbCtx6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IfwCtxA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IfwShA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IfFpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import Ifb1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import Ifb2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import Ifb3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import Ifb4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Ifb5dc Ifb5dct.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_Ifb5 () := KReplay.lz_vm "#$2|I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!t_G1C<9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees4D17b4DUAU3Tr23J6A6If6a_33KCaC9!s|Z3J6S:InffastCtx6ffx_ofC:!suZ8ZlibSpec6zmodel<InflateState:is_lenbits!t~`8ISLayout<codeptr_addr!vwj4J6BA7IbCtx6a9IB_LENFIX!t+w:IB_DISTFIX!w7~encode!t/y;is_distcode!|x25Logic2eq00C8!tJ[PropExec4getrK!#3\C1!#3\=Z!#37-!tp-4True01C!t'@4BvWf!zr\2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3add!vf83and00!s^<2le!sB>t!t>=pow!y0l6ZIface7arr_len!z0y9ic_outbufC;!}Hh7ShadowA3SHB!u%l;!u%&Fast6x_last!t&x5x_end!{\@3!xk<4lxor!}l:x00I!{U[4LibA5ExecF7mstepsF00!#;=jD6A6Segs6a8s6a_segs!#3eemkst!tpu7s6a_rom!wf@1!}S=sub!#@M;4bool00!#4B^9!#4B$Tac6reg_inK!t;<list!#6>3!sF31K!t{A!sf-5Lists7ListDef6Forall02I!uD^6!uD%8sidecond!v:a!st+c_denot!w-i3mkEC!vC;3app!x=jNoVals!ssi2F!y{j3F0'K!xOo1K!#Hj?5Instr;branch_!sX$5K!#=Yh4expr!{v>3nat!sEC!u4U1!u4p8!stp=!stp!#5j<>pow_pos_nonnegI!#CX<!#Ac<:pow!sf&C4!sJ&9micromega9SatDivModCZ_mod!sP&!sW'!s{;6modulo!#A'x7is_bits!#I;~stbitsK!#I;:1!#:$;:comparison!w;>7!sL%eI!w85:ZM!s1';!s\%!uQ$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN!v;=!#;`$!u@76VarMap1t03!sD@1!sD@2I!sD?!tF75Tauto8GFormula08I!v/C7!sQ'0C!su;5eKind!u|=uni!t\?4ki!#7v$!t|D5!sJF3!sJF4K!ulL!te77EnvRing5PE!#8X%!stB3Op203K!v?A!#Aw<!#]C&2!tZE1!tZI5!spE3!x]<8B!v;&!sH6!|2-CZ!sT$Checker_sou!#Kr-!#DR71!sxA=!sx0!sR6!{b&4find!#T^jed!#5+;8ltb_spec!{a<8BoolSpec!#5r=3ltbC!#6w63not!s?89False_ind!#b,nUbChkA;lxor_lt1_eq!ybI1!#<u75!tr$00!u786eq_i!x|/!#J081!#I:e9scs!#I;n=!tj%_of_rev!#;w73and!u2a!t=,7pins_ok!#6[<prod!#T]]!#B_60K!t<A!#5jE7!}5kvv!vgi8vb_goals!vh<3nat!#SYj8f!t<&!sujrg!u3&!{we6region!u`^!#[$,6acc_in!u\_7!te%F7accs_ok!srg8run_accs!#p}s26fast!#q$]!~<1NoRead!y<j;entry_state!#Vf;6length!w+g<symexF!#=p%!#7Qfym!u4%!#RKq4!stp3!};gs!wr$!#7^`!vU5!#^3f3run!#{[=N00!#p;@;bv_unsigned!sPA5bv_eq!#>_78!#>_$_r!uGf7reg!#3_b!w}+_reg!}ej7changed!stjsr_pins!u\f5sr_id!vMginv!w?i4s_pc!snf9mem!#D<d!vF+_log!#Y&9x!$'rv9KCa_frame!|D<tra!xsh6sr_getC3!}x%7tactics<f_equal_help!#D5D4!{Ci:!#n`$_sub".
(* edition 4 (      ): on the both image a table address can come as `idx * 4 + TABLE + k`: the range is not under
   the leftmost summand, where IfFpTac.acc_fast looks (fp_base). Try every footprint fact of the context. *)
Local Ltac acc_any :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in ?RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (?X / 2 ^ 3 + ?c), ?n) =>
      match goal with
      | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfFpTac.fpsh RNG ?b _ |- _ => solve [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfFpTac.acc_shf RNG b _ c X n H); [reflexivity | reflexivity | lia | lia]]
      end
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in ?RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?E, ?n) =>
      match goal with
      | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG ?b _ |- _ => solve [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfFpTac.acc_base RNG b _ E n H); [lia | lia | lia]]
      end
  end.
Local Ltac symexF_acc ::= first [ acc_fast | acc_any ].
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac symex_auto ::=
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia;
  try solve [ reflexivity | assumption | symex_ret_auto | symex_read_auto | symex_store_auto | symex_sok_auto | lia | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Context {mem : word -> option byte} {sp : Z} {ra : word}
        {s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state} {c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall} {r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs}
        {ZP S I0 P0 WB : Z}.
Context {RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint}.
Variable C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.iff_pre_wA RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_LENFIX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_DISTFIX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.RODA_LO OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.RODA_HI OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.IMG6a_TOP mem sp ra s c r ZP S I0 P0 WB.
Local Notation X := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ffx_of s c r).
Local Notation IN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input c)).
Local Notation ON := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_outbuf c)).
Local Notation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s)).
Local Notation LC := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.codeptr_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_LENFIX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_DISTFIX S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lencode s)).
Local Notation DC := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.codeptr_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_LENFIX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_DISTFIX S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distcode s)).
Local Notation LCN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ctab_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lencode s)).
Local Notation DCN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ctab_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distcode s)).
Variable A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwShA.ffshA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem sp ZP S I0 P0 WB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input c)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_outbuf c)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_LENFIX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_DISTFIX.
Let Hret := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_ret C.
Let Hzin := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_zs_in C. Let Hzain := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_zs_ain C. Let Hzout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_zs_out C. Let Hzaout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_zs_aout C. Let Hzst := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_zs_state C.
Let Hsc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_scalars C. Let Hcodes := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_codes C. Let Hcodes_b := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_codes_b C.
Let Hwin := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_win C. Let Hwin_b := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_win_b C. Let Hinp := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_in C. Let Hinp_b := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_in_b C.
Let Hout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_out C. Let Hout_b := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_out_b C. Let Hrod := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rod C.
Let Hsp0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= sp := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_sp C). Let Hsp1 : sp + 272 < 2 ^ 63 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_sp C).
Let HZP0 : 0 < ZP := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_ZP C). Let HZP1 : ZP + 112 < 2 ^ 63 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_ZP C).
Let HS0 : 0 < S := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_S C). Let HS1 : S + 7176 < 2 ^ 63 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_S C).
Let HI0 : 0 <= I0 := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_I0 C). Let HI1 : I0 + IN < 2 ^ 63 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_I0 C).
Let HP0 : 0 < P0 := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_P0 C). Let HP1 : P0 + ON < 2 ^ 63 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_P0 C).
Let HW0 : 0 <= WB := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_WB C). Let HWN0 : 0 <= WN := proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_WB C)). Let HW1 : WB + WN < 2 ^ 63 := proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_WB C)).
Let Hd_spZ := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_d_spZ C. Let Hd_spS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_d_spS C. Let Hd_spI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_d_spI C. Let Hd_spP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_d_spP C. Let Hd_spW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_d_spW C.
Let Hd_PZ := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_d_PZ C. Let Hd_PS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_d_PS C. Let Hd_PI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_d_PI C. Let Hd_PW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_d_PW C.
Let Hd_ZS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_d_ZS C. Let Hd_ZI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_d_ZI C. Let Hd_ZW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_d_ZW C. Let Hd_SI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_d_SI C. Let Hd_SW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_d_SW C.
Let Hmap_sp := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_map_sp C. Let Hmap_P := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_map_P C. Let Hmap_Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_map_Z C. Let Hmap_S := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_map_S C.
Let Hnin0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_in c := proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_in C)). Let Hnin1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_in c <= IN := proj2 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_in C)).
Let Hain0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_in c := proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_in C)). Let Hain1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_in c < 2 ^ 32 := proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_in C)).
Let Hnout0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out c := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_out C). Let Haout0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_out c := proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_out C)).
Let Hroom : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out c + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_out c <= ON := proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_out C)).
Let Hbeg0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_out c := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_start C). Let Hbeg1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_out c <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out c := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_start C).
Let HON : ON < 2 ^ 32 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_room C.
Let Hhold0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_hold s := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_hold C). Let Hhold1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_hold s < 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_bits s := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_hold C).
Let Hbits0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_bits s := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_bits C). Let Hbits1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_bits s < 64 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_bits C).
Let Hwsize0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize s := proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_w C)). Let Hwsize1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize s < 2 ^ 31 := proj2 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_w C)).
Let Hwhave0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave s := proj1 (proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_w C))). Let Hwhave1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave s < 2 ^ 31 := proj2 (proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_w C))).
Let Hwnext0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wnext s := proj1 (proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_w C))). Let Hwnext1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wnext s < 2 ^ 31 := proj2 (proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_w C))).
Let Hlenbits0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s := proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_lb C)). Let Hlenbits1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s <= 15 := proj2 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_lb C)).
Let Hdistbits0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distbits s := proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_lb C)). Let Hdistbits1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distbits s <= 15 := proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_lb C)).
Let Hsane0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_sane s := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_sane C). Let Hsane1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_sane s < 2 ^ 31 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_sane C).
Let Hlmask0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_lmask X := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ffx_lmask_range C). Let Hlmask1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_lmask X < 65536 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ffx_lmask_range C).
Let Hdmask0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_dmask X := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ffx_dmask_range C). Let Hdmask1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_dmask X < 65536 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ffx_dmask_range C).
Let Hlast0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_last X := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ffx_last_range C). Let Hlast1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_last X <= IN + 2 ^ 32 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ffx_last_range C).
Let Hend0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_end X := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ffx_end_range C). Let Hend1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_end X <= ON + 2 ^ 32 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ffx_end_range C).
Let Hxbeg0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_beg X := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ffx_beg_range C). Let Hxbeg1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_beg X <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out c := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ffx_beg_range C).
Let HLC0 : 0 <= LC := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.lc_bounds C). Let HLCN0 : 0 <= LCN := proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.lc_bounds C)). Let HLC1 : LC + 4 * LCN < 2 ^ 63 := proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.lc_bounds C)).
Let HDC0 : 0 <= DC := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.dc_bounds C). Let HDCN0 : 0 <= DCN := proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.dc_bounds C)). Let HDC1 : DC + 4 * DCN < 2 ^ 63 := proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.dc_bounds C)).
Let Hhold64 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_hold s < 2 ^ 64 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.hold_lt64 C.
Let Hpow_lb0 : 1 <= 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.lenbits_pow C). Let Hpow_lb1 : 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s <= 32768 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.lenbits_pow C).
Let Hpow_db0 : 1 <= 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distbits s := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.distbits_pow C). Let Hpow_db1 : 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distbits s <= 32768 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.distbits_pow C).
Let Hlmask_eq : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_lmask X = 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s - 1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ffx_lmask_eq C. Let Hdmask_eq : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_dmask X = 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distbits s - 1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ffx_dmask_eq C.
Let Hbeg_eq : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_beg X = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out c - (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_out c) := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ffx_beg_eq C.
Let HalZ : ZP mod 8 = 0 := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_align C). Let HalS : S mod 8 = 0 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_align C).
Let HI17 : 0 < I0 := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_hi C).
Let HWpos : 0 < WN -> 0 < WB := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_hi C).
(* the footprint (J6BA/IfwCtxA's record, J6BA/IfwShA's code tables) *)
Let Rgf := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rgf C. Let RgZ := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rgZ C. Let RgS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rgS C. Let RgI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rgI C. Let RgP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rgP C.
Let RgW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rgW C. Let RgL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rgL C. Let RgD := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rgD C. Let Rgimg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rgimg C.
Let RsZ := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rsZ C. Let RsS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rsS C. Let RsI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rsI C. Let RsP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rsP C. Let RsW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rsW C.
Let RsL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rsL C. Let RsD := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_rsD C.
Let Rlc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwShA.lc_rng C. Let Rdc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwShA.dc_rng C. Let Rslc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwShA.lc_rsh C. Let Rsdc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwShA.dc_rsh C.
Let Hrng_f := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwShA.fr_f _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwShA.fr_Z _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_S := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwShA.fr_S _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_I := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwShA.fr_I _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_P := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwShA.fr_P _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_W := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwShA.fr_W _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_L := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwShA.fr_L _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_D := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwShA.fr_D _ _ _ _ _ _ _ _ _ _ _ _ _ A.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia;
    first [ sep_solve
          | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?rs ?i = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _ |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?rs ?i = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _ => rewrite H; f_equal; lia end ]
  end.
Local Ltac mlia := Z.to_euclidean_division_equations; lia.
Local Ltac brc :=
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia;
  rewrite ?Z.mod_small by lia; lia.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac clear_layout :=
  clear Hzin Hzain Hzout Hzaout Hzst Hsc Hcodes Hcodes_b Hwin Hwin_b Hinp Hinp_b Hout Hout_b Hrod
        Hd_spZ Hd_spS Hd_spI Hd_spP Hd_spW Hd_PZ Hd_PS Hd_PI Hd_PW Hd_ZS Hd_ZI Hd_ZW Hd_SI Hd_SW
        Hmap_sp Hmap_P Hmap_Z Hmap_S.
Local Ltac guards :=
  lazymatch goal with
  | |- @ex _ _ => idtac
  | |- _ => first [brc | mlia | progress (rewrite ?Z.lxor_m1_r; unfold Z.lnot); mlia | idtac]
  end.
Local Ltac kra_destr HK :=
  destruct HK as (K2 & K20 & K12 & K22 & K18 & K16 & K17 & K27 & K31 & K21 & K23 & K1 & K8 & K9).
(* the shadow facts on the memory m of a block (IfShA.memi_shf) *)
Local Ltac shf SV m ob HM :=
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwShA.memi_shf _ _ _ _ _ _ _ _ _ _ _ _ _ SV m ob A HM) as (ShZ & ShS & ShI & ShP & ShW & ShL & ShD).

(* a code-table entry byte's shadow read (IfShA.ctab_sh0_rd), at whichever of the entry's 4 bytes the goal names *)
Local Ltac ct0fin := first [ assumption | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_lencode C) | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IfwCtxA.ifp_r_distcode C) | lia ].
Local Ltac ct0 cp i :=
  first [ solve [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.ctab_sh0_rd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_LENFIX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_DISTFIX S cp i 0); ct0fin]
        | solve [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.ctab_sh0_rd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_LENFIX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_DISTFIX S cp i 1); ct0fin]
        | solve [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.ctab_sh0_rd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_LENFIX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_DISTFIX S cp i 2); ct0fin]
        | solve [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.ctab_sh0_rd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_LENFIX OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IB_DISTFIX S cp i 3); ct0fin] ].

Local Notation KRa := (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.If6a_1.KREGSa sp ZP S I0 P0 X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s) LC DC).
Local Notation MEMIa := (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.MEMINV OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem sp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_outbuf c)) ZP S P0).

Local Notation KC := (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.If6a_3.KCa sp ZP S I0 P0 X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s) LC DC).
Local Ltac kca_destr HK := destruct HK as (K2 & K20 & K12 & K22 & K18 & K16 & K17 & K27 & K31 & K21 & K23 & K1 & K8 & K9).

Local Ltac kdirs E := lazymatch type of E with _ = 0 => constr:([false]) | _ => constr:([true; true]) end.
Local Ltac slow1 x k E Ha := first [ pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.addr_slow1 x k ltac:(lia) Ha E) | pose proof I ].
Local Ltac post_bnd := first [ lia | rewrite ?Z.mod_small by lia; lia ].

(** The both copy from the output (L127325 .. L127431). Registers: out's start in s3 (it does not move during the
    copy), from = out - dist in t5, the index i in t0, len in a5; a turn's two byte pointers from + i (t1), from + i
    + 1 (t3) are computed at the loop head +0x800 / +0x804, BEFORE the stop +0x808: so the head's state names them.
    Every pointer step has its trap check (12 in the block). No frame store, no frame load. *)

(** one byte of the copy: two trap checks (`bltu t3,s5`, `bltu t2,s5`: neither pointer + 1 is below 2), the source
    byte's and the destination byte's shadow checks (output buffer: shz), the load, the store. Segment 0 of a turn:
    +0x808 .. +0x840 *)
(*      (           ): TEXT-LOCAL symexF_open = E1/SymEx2F.symexF word for word, except that its six assertions (Hsc, Hpins,
   Hvb, Hfb, Hsok, Hacc) are left OPEN (branch idtac); the main branch finishes in the same sentence. Goals after it: 1 sc,
   2 pins, 3 vb, 4 fb, 5 sok, 6 acc, 7 the main goal. Close them LAST FIRST with the branch tactics word for word:
   6: obF_acc. 5: obF_sok. 4: obF_fb. 3: obF_vb. 2: obF_pins. 1: obF_sc. The engine is unchanged (    (1)). *)
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.
Local Ltac obF_sc :=
  unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac obF_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac obF_vb :=
  cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac obF_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac obF_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac obF_acc :=
  unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn; try symexF_acc.
Lemma blk_DCb0a : forall SV m ob dist fo0 i regs,
  KC regs -> MEMIa SV m ob ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 - dist + i) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 - dist + i + 1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw i ->
  1 <= dist <= fo0 -> 0 <= i -> fo0 + i + 1 <= ON ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x808)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x840)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ MEMIa SV m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set ob (fo0 + i) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastModel.fval (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s) ob (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.FOut (fo0 + i - dist))))
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 + i) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 + i + 1)
   /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [7; 10; 11; 14; 29]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs q).
Proof using A HON HP0 HS0 HZP0 Hbits0 Hdistbits0 Hlenbits0 RgP RsP. (*              the proof is in the helper Ifb5dc *)
  first [ exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.Ifb5dc.blk_DCb0a_h C A) | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.Ifb5dc.blk_DCb0a_h C) | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.Ifb5dc.blk_DCb0a_h) ].
Qed.

(** segment 1: +0x840 .. +0x874 (the second byte of the turn): two trap checks (`beq t3,t6`, `beq t2,t6`: neither
    pointer is -1), the two shadow checks, the load, `add t1,t1,2`, the store *)
Lemma blk_DCb1a : forall SV m ob dist fo0 i regs,
  KC regs -> MEMIa SV m ob ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 - dist + i) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 - dist + i + 1) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 + i) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 + i + 1) ->
  1 <= dist <= fo0 -> 0 <= i -> fo0 + i + 2 <= ON ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x840)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x874)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ MEMIa SV m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set ob (fo0 + i + 1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastModel.fval (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s) ob (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.FOut (fo0 + i + 1 - dist))))
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 - dist + i + 2)
   /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [6; 10; 14; 28]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs q).
Proof using A HON HP0 HS0 HZP0 Hbits0 Hdistbits0 Hlenbits0 RgP RsP. (*              the proof is in the helper Ifb5dc *)
  first [ exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.Ifb5dc.blk_DCb1a_h C A) | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.Ifb5dc.blk_DCb1a_h C) | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.Ifb5dc.blk_DCb1a_h) ].
Qed.

(** segment 2: +0x874 .. +0x808 (another turn: len - 3 > 2; through the loop head +0x800 / +0x804, which sets the
    next turn's two pointers) or +0x900 (the tail): two trap checks (`beq t1,t6`, `beq a1,t6`), the third byte *)
Lemma blk_DCb2a : forall SV m ob dist fo0 i len regs,
  KC regs -> MEMIa SV m ob ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 - dist) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 - dist + i + 2) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 + i) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw i ->
  1 <= dist <= fo0 -> 0 <= i < 2 ^ 31 -> fo0 + i + 3 <= ON -> 3 <= len < 2 ^ 17 ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x874)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if 2 <? len - 3 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x808)) : word) else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x900)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ MEMIa SV m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set ob (fo0 + i + 2) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastModel.fval (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s) ob (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.FOut (fo0 + i + 2 - dist))))
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (len - 3) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (i + 3)
   /\ (2 < len - 3 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 - dist + (i + 3)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 - dist + (i + 3) + 1))
   /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 6; 10; 11; 14; 15; 28]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs q).
Proof using A HON HP0 HS0 HZP0 Hbits0 Hdistbits0 Hlenbits0 RgP RsP. (*              the proof is in the helper Ifb5dc *)
  first [ exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.Ifb5dc.blk_DCb2a_h C A) | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.Ifb5dc.blk_DCb2a_h C) | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.Ifb5dc.blk_DCb2a_h) ].
Qed.

Local Ltac frs Hr := first [ reflexivity | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hr]; reflexivity ].
Local Ltac fr_chain2 Hfr2 Hfr1 :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; rewrite (Hfr2 r), (Hfr1 r); frs Hr.
Local Ltac fr_chain3 Hfr3 Hfr2 Hfr1 :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; rewrite (Hfr3 r), (Hfr2 r), (Hfr1 r); frs Hr.
Local Ltac via1 Ha H :=
  lazymatch type of H with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr _ ?r = _ => rewrite (Ha r eq_refl); exact H end.

(** DC0: +0x7e0 .. +0x808, the copy's setup: two trap checks on `out - dist` (L127325 `bltu s3,t5`: no wrap;
    L127326 .. L127330: null kept), i := 0 (t0), from := out - dist (t5), then the loop head's two pointers
    (t1 := from + i, t3 := t1 + 1). No spill (ASan: t3 to 0(sp)), so no memory premise: the memory does not change. *)
Lemma blk_DC0a : forall m dist fo0 regs,
  KC regs -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw dist -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0) ->
  1 <= dist <= fo0 -> dist < 2 ^ 17 -> fo0 <= ON ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x7e0)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x808)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 - dist)
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 - dist + 0) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 - dist + 0 + 1)
   /\ (forall r, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [5; 6; 10; 11; 28; 30]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HP0 HP1 HS0 HZP0 Hbits0 Hdistbits0 Hlenbits0.
  ltac2:(KReplay.run1z (kr_t_Ifb5 ()) [] "#'T2p%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;Q10Q11Q15O1O1O1pB1000g002]S1;Q1;g003;Q!t?$3gS1<!t6$!t-&=O1S1>Q1:O2S1?g004LS1@p,2spp,2ZPp,1Sp,2I0p,2P0g005bp,1sp,1cp,1rO3S1Ag0071S1Bp,1sO1g008RS1Cg009eS1Dg00;CS1Ep,1Sg00<!sf$O1O4S1FQ1CQ1DQ!sC+>C!sC,Gf0O:S1Hg00?eS1IQ!ud$@?S1Jf1g00AFS1KQ1>g00AiS1L!uL$<!s%'!uU&MO1S1N!s2%Og00BGS1Pg00BcS1QQ1>Q1OO2dO3S1RO2g00CFS1Sf3O1O3Q!tA$Q1Jf2Q!t7$Q1L!t+'!w\$TO1S1UO1S1VQ1PQ!sv&V!sv$O2Q!uG$DPS1W!vY$f3O2O1O3g00DmS1Xg00EHS1Y!s|$3O1f5O2Q1Yf5f4O2!tZ$EdS1Zf6g00F@S1[Q!uY&!uP&\!t]'!y3$]O1S1^O2S1_!sm%!s]$]!xk%H5p,1cO1O2S1`O2f5Q!xP=Q1AQ!x8'Q1FQ1Gf6O:Q1X!v,,7!v,'\Q1PO3S1a!ud$!sx$!vW%!sS7L!{G'!z0$bO1O1!se&c!vK'IUS1d!shF!xM,eO1S1f!sp+g!tW'ZP!smC<!tW&hO1S1i!sh+j!sh&1S!sgC!xl$k!s_+l!s_$Q!x[$I0g00JhQ1AO1O2O1S1m!sr>6!sj+n!sj-!|z$LD!sj-o!sj;^!se&p!se&FO1S1q!t@>!{&%e!#34$!sc&r!sc&GO1S1s!scANO1S1tO1S1u!sd&v!x1'M_S1w!we+x!snAbO1S1y!tQ+z!tQ&\O1S1{!saA!w}$|!sa+}!sa&!sC%!ti$~O1S20O1S2!x7?3!si'22!si&uO1S23!sY>5O1S24!s\&5!uo'N=S26!|?$!uu&2O1S27!#3M-!sk/T!tF+8!tF%26Q1G!sc19O3O2!s$9g00N[S2:Q1?!s%$Xg00O5S2;g00PCS2<p,3RNGg00Q^S2=p,2fxf9!tN$9!|W1!#62-<!#:$0!s;+y!y@%!s$%S2>!s5/!s=,?!uG&@f<g00ReS2AO5Q!tK'0!tK7!tB2<Q!t&;B!t&&Cf<Q2AO5O4!we$H!wk00!v~-=O1S2D!s\&E!wk'T?S2FO1O3S2G!sa9O!sY&HO2S2I!s\&]S2J!}L'f:O2f;O2S2K!#3$3!tO/eO1S2L!st&MO2S2N!~:%Q2KQ2FO2S2O!sg@!v1%M!ux'P!sq&QO2S2R!sq'O!{''!#9R$Q10Q1>O1S2SQ1Ig00U:S2Tg00UZS2Uf0g00VgS2VQ2SQ2EQ!s/&M!s/&!tJ,b!z\&!s?4h!s?12Q!s/'Hg00WGS2WQ2SO1O3!s$,S2X!zn$WgS2YO3S2Z!uf,2f1O2S2[Q1Jf;f1O2O3!#@K$i201rpB1120!{]/i211RpB0121O2f6!so,9Q!#9{?:Q!#9[%Q!#9V5:Q!#9-?:Q!#8c>:Q!#8H$m!s>5nO2Q!#7[3:Q!#7M$q!s>5rO2Q!#6x3:Q!#6Z$x!s>5zO2Q!#5}3:Q1}O2Q!#5J3:Q22O2Q!#5/3:Q25O2Q!#4W0:Q28O2Q!#4/>!sk0;!v}?;!v}A;!v}@;!v}:;!v}:;!v}:;!v}:;!v}:;!v}:;!v}:;!v}:;!v}7;!v}CQ!#8#,Q2;Q!#7u&!#6K'=Q2@f@Q!#6_12C!s:&!#5t-!#5?-2IQ1SQ!#4z,>O2f?O2S2\!w@1!#4Z+\!#4Z%]!sG2!#40']!#4012SQ!~@+!~7%?!~7/!~25!~,+0!v@,=!yg?>!ygA>!yg@>!yg:>!yg:>!yg:>!yg:>!yg:>!yg:>!yg:>!yg:>!yg7>!ygD!si/?!v^A?!v^@?!v^:?!v^:?!v^:?!v^:?!v^:?!v^:?!v^:?!v^:?!v^7?!v^A!}EDAQ2@fD!}E6D!}EQBO2fCO2S2^!}E;^!}E&_!}E;_!}EDC!}EUA!yHAB!yH@B!yH:B!yH:B!yH:B!yH:B!yH:B!yH:B!yH:B!yH:B!yH7B!yHB!sg/C!v=@C!v=:C!v=:C!v=:C!v=:C!v=:C!v=:C!v=:C!v=:C!v=7C!v=?!|]DEQ2@fH!|]6H!|]QFO2fGO2S2`!|];`!|]&a!|];a!|]DG!|]UE!y#@F!y#:F!y#:F!y#:F!y#:F!y#:F!y#:F!y#:F!y#:F!y#7F!y#@!se/G!uu:G!uu:G!uu:G!uu:G!uu:G!uu:G!uu:G!uu:G!uu7G!uu=!{tDIQ2@fL!{t6L!{tQJO2fKO2S2b!{t;b!{t&c!{t;c!{tDK!{tUI!x_:J!x_:J!x_:J!x_:J!x_:J!x_:J!x_:J!x_:J!x_7J!x_>!sc/K!u[:K!u[:K!u[:K!u[:K!u[:K!u[:K!u[:K!u[7K!u[;!{:DMQ2@fP!{:6P!{:QNO2fOO2S2d!{:;d!{:&e!{:;e!{:DO!{:UM!xE:N!xE:N!xE:N!xE:N!xE:N!xE:N!xE:N!xE7N!xE<!sa/O!uA:O!uA:O!uA:O!uA:O!uA:O!uA:O!uA7O!uA9!z^DQQ2@fT!z^6T!z^QRO2fSO2S2f!z^;f!z^&g!z^;g!z^DS!z^UQ!x':R!x':R!x':R!x':R!x':R!x':R!x'7R!x':!s_/S!u#:S!u#:S!u#:S!u#:S!u#:S!u#7S!u#7!z&DUQ2@fX!z&6X!z&QVO2fWO2S2h!z&;h!z&&i!z&;i!z&DW!z&UU!wi:V!wi:V!wi:V!wi:V!wi:V!wi7V!wi8!s]/W!te:W!te:W!te:W!te:W!te7W!te5!yNDYQ2@f\!yN6\!yNQZO2f[O2S2j!yN;j!yN&k!yN;k!yND[!yNUY!wO:Z!wO:Z!wO:Z!wO:Z!wO7Z!wO6!s[/[!tK:[!tK:[!tK:[!tK7[!tK3!xrD]Q2@f`!xr6`!xrQ^O2f_O2S2l!xr;l!xr&m!xr;m!xrD_!xrU]!w5:^!w5:^!w5:^!w57^!w54!sY/_!t1:_!t1:_!t17_!t11!x>DaQ2@fd!x>6d!x>QbO2fcO2S2n!x>;n!x>&o!x>;o!x>Dc!x>Ua!vs:b!vs:b!vs7b!vs2!sW/c!so:c!so7c!so/!wbDeQ2@fh!wb6h!wbQfO2fgO2S2p!wb;p!wb&q!wb;q!wbDg!wbUe!vY:f!vY7f!vY0!sU/g!sU7g!sU,!w-DiQ2@fl!w-6l!w-QjO2fkO2S2r!w-;r!w-&s!w-;s!w-Dk!w-Ui!v?7j!v?,g00XGS2tg00XhS2ug00Z6S2vQ2<fng00[BS2wfkg00\LS2xQ1;Q2VQ1;fm!s-%!uw+lO2S2yQ2WQ1;O1O3!t%$\iS2z!s0$^6S2{g00_?S2|O4S2}O3S2~g00`IS30Q2Yg00aWg00bIS31g00cWS32Q!s%~2Q32g00d6S3!$8O$34O1S35O1S36O1S37O1S38O1S39O1S3:O1S3;O1S3<O1S3=O1S3>O1S3?O1S3@O1S3AO1S3BO1S3CO1S3DO1S3EO1S3FO1S3GO1S3HO1S3IO1S3JO1S3KO1S3LO1S3MO1S3NO1S3OO1S3PO1S3QO1S3RO1S3SO1S3TQ31Q!s6%UO4S3VQ2VQ2uQ!v^'dUg00eGS3Wg00fUS3Xg00gcS3YQ2FO1Q3TO2Q3XQ3WQ3TQ3UO2Q3!$CX'O1S3ZO2S3[O2S3\Q!s[&O4S3]Q2WQ2uO1O3S3^g00i1S3_Q1\!$BZ'O2S3`Q1ZQ2FQ1\O2S3aQ1Y!s4$!sH+!sE'[!s_3bO2!{9%S3c!s/'d!se'!ss$eg00iYS3fg00j5S3g!si/f1O3pB0000i222Ha!{m$2S3hQ3eQ3f!so&!t4,!|G$2S3ig00jYS3jp,1SQ24O2S3k!sT%p,1SO2!s`&!s@%l!s4%g00kJS3m!sZ+!s|-!u/$nQ!v8%20O2S3oQ!v#+20!uy2!sH%p!us,q!s/'r!u0&!u^%20!uX,!uR's!uR1p!uR3t!tT&1LQ1!{,$uO2S3v!t\,3u!t\2!sH%w!t\,x!s/'y!t\03u!t\5z!t\1w!t\3{!t\%g00kjS3|!xh,}!t_-|!y>8!sT/~!tk+4!w5'41!tk1|!y%3!tq&42!tq1~!tq243!vO'^O2S44!tf,1^!t`,_!tO,5!s/'6!tO01^!tI57!tI0!sk,!tI'8!wr-8O1S49O2S4:!tQ,49!v32!sH%;!t\,<!s/'=!t\049!t\5>!t\0!sk,!t\'?!t\'uO2S4@!v#-!yH3!sH%A!tT,B!s/'C!v21!yH54D!tT1A!tT3EQ3jp,2ZP!}4%4F!}N'2ZPO2Q!}D'Q3m!sL,!}@24G!z4+mHS4H!y^+4I!vy-H!z48!sT/J!uW,K!s/'L!w,1H!z4;M!u]1J!u]3Nf1g00njS4Og00oDg00ojQ!#5M%O2Q3aeS4PO1S4QQ4Kf5Q!s3%RQ4Bf8!s3&SQ4<f;!s3&TQ45f>!s3&UQ40fA!s3&VQ3xfD!s3&WQ3qfH!s3&XQ3cp-0Q1;!s%92Vg010KS4Yg0117S4Zg011cS4[Q1;g012LS4\Q1;Q3!zU$]Q!s?$Q!s:&5O2!s1'3O2O3O3S4^g0135S4_O2Q2WQ4YO1O3S4`g013aS4a!s8$g014AS4b!sr$!s+3g014_S4cQ1;O1f8g015=S4dQ1;f8O2S4eO4f8Q!sF&O4f2Q!sC%5O2S4fO4f1!st'!s=$!yz$gf3!t71!sA$6O2!sp08!sD07O2S4h!sG/S4iO4S4jO4O4g015[S4k!sA$g0169S4lg016]S4m!s;'7HS4ng017gS4oQ4og018GS4pg018gS4qQ!sQ&Q4nQ!sG$Q!sB$9KS4r!sB7f:O6S4sg019oS4t!se::SS4u!vg%;>S4v!xZ$3O2S4wg01;aS4xQ!s<&!$Wf%2S4y!uI$<HS4zO7O7g01<hS4{Q4oO1Q4l!t97Q!tP9Q!tK'=JS4|!y|$FO2S4}Q!tF,2Q1fO1O2O4Q4zO7Q!t7^Q!t#0|!sz+S4~!s}mU!tykg01=mS50!v#-!wG%51!u-'52!u-c!t,,eO2S53!t$+4!t$m=!w/,55!s},!sf@wQ4xg01>TS56Q1;Q51Q4yO!tm'O8!s$/g01?7!ss,pO2S57g01?Yf0f2Q4OQ2Tg01@KS58O2S59Q1I!s9&kf0f2O2Q58O3dg01AW!zC%f1O3O4S5:i234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1pB0126i274__x!#NP$7i284__x3!s4$8i294__x4!s4$9i2:4__x5!s4$:i2;4__x6!s4$;i2<4__x7!s4$<i2=4__x8!s4$=i2>4__p!t>%>!#7e>1Xf8Q1!v0$!#Wg$YQ2Ff!v-$;Q!s%%1ZQ2F!$fP$!s0$9O2S5<Q5<Q1Yf7Q1Wf8f9!#<O2!s+D126!s+$7!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>f0Q!$h1+p+01IO2!#<M'!$fg+!#Cm&!$g2%ZPp+01Hp,2P0!s[$p+01Cp,:Hdistbits0p,9Hlen!s2&6H!s/&3HP!s+$S0p,4HZP0O@i2?7__arith!xH$?i2@7__sat82!s7$@i2A!s7%79!s7$Ai2B!s7&7!s7$Bi2C!s7&5!s7$Ci2D!s7&3!s7$Di2E!s7&1!s7$Ei2F!s7%6!s{%Fi2G!s7&6!s7$Gi2H!s7&!s{%H!s='I!s=&!tK%Ii2J!s7&8!s7$J!sv'K!t@&0!s7$K!tF'L!s=&!uT%L!tn'M!s=&4!s7$M!u>'N!s=&!tc%N!s+$Bi2O!s=&!tA%O!s+$Ai2P!vX&!tA%Pi2Q!s7&!ul%Q!s+$@Q1Yg01B6S5=Q2}!#QN$!s1&TO2O2eQ!#W6%!s9$VO4eQ2tQ2uQ2~Q!#QR+g01C@S5>Q2FQ2yO2g01CbS5?!#C_%2y!{b&yQ2F!sD$DFS5@!sA'O3Q!s3%!#Wv&mO2S5AO2Q2TQ!sk+!sC'nO2S5B!sw%5B!sw+cS5CQ1IQ1;Q26Q2TQ1;f1!{5'Q2Fn010!s#$20000S5D!sJ%!tH$6!t'+pO2S5EfqO2S5F!#[Z+S5G!sq>HO2Q2FO3O1f1!t{2oO2S5IO2Q5>Q!sw/!uM&!s90!}4,Q5FO2Q5G!v7&!tm,!tf$JfrO2!s^-!vC,!sO,rO2S5KfsO2S5L!t2:LO2Q!vR/!s?+D!uF3!s~,!sw$MftO2S5N!s~,g01E<S5O!sv8!tx-!s{$g01E[!sx+!sq$PfuQ3`Q3dQ3hQ3iQ3kQ3nQ3oQ3rQ3sQ3tQ3vQ3yQ3zQ3{Q3}Q41Q42Q43Q44Q46Q47Q48Q4:Q4=Q4>Q4?Q4@Q4CQ4DQ4EQ4FQ4GQ4IQ4LQ4MQ4NQ4QQ4KQ4RQ4BQ4SQ4<Q4TQ45Q4UQ40Q4VQ3xQ4WQ3qQ4XQ3c!#7t%!#GU%Q!#GK%!#Ec/2O2S5Qf1!#Ec+Q!#ER%!#=a]!#<t$4wQ51O3S5R!#@q3!#AVD!s[+S5SO8Q57Q5:!~X$!#5c$!#3h$!#;H$!#;@$7!#:Y&!{-&f0f!{g$T!#Z2'1Wf1!#:n$!#9e4f0p+01P!xI%OO!t3%?!#3q$!#4G$!#4d$!#5%$!s+$D!s+$E!s+$F!s+$G!s+$H!s2-I!s+$J!sJ-K!s\-L!sn-M!t$-!#5x%!s+$!#5m%!s+$P!s+$!#5W&!z6~!z6c!#?A%!z64!z0$1O2!yyDq!z8V|!xl$!#5P+UQ4xQ4w!z:+!#Lg83O6!zWQ!sx+!zTH>S5V!#BG&X!#4t,f0O2f1!#B8'1!zR6>S5Wf0Q1Yp+01Q!z]$O2!s2+K!zb~!zblf0O5!#6V%5PfuO3!zs~!zsg!#Wx@Q4YQ4Z!#WP&!#WY18!#WY+4!#WY%5XQ!#WT0!#7#2!s+%!#W6%1!s62!#VV1ef6!#VO0!#V:'5YO4!#Vb-!s+/g!#W,8!s+%hf5!sy9!#XJ$!s4,S5Z!#8c_!#NS%3!#QR,U!}Z%[O3S5\g01G9S5]!#V;,k!sF%^!#R{J!#379s!tgB^Q4xQ5[!#9a'_!#V1ni!#R$,`!s}my!s}-a!s}m]!s}-b!s}C!#UGhy!t?+c!t?D!#Wb,!#7o8;O6!#U?0!#>tH!#Sf$!#S^$!#SV$!#SN$!#SF$!#S>$!#7p$i2R4__p!#TN$R!#34A!#5K$1Wf2f7O2S5df6O3Q1Xf9Q1Yf7!#SQ$e!#8N'!sJ$fQ!s%%!#SV$!s9$gQ!s%$fA!#SKO!#SQ[!s+$Rf0g01G`S5h!#S_1R!#9v,R!#Si?2P0!#Sn'fKp+01L!#SaX!#9W$!#;'~!#;'ci2S2H!sn%SO2i2T2H!#l:$Tf0O1!#L$/NO2!#K,42FO2S5iQ2FO3S5jg01H=Q1;Q5i!yb%p-0f0Q5hQ3fQ5hi2U1zn0112U00030!#O9$!s'$i2V1e!tH$VQ1PQ2Ff0O6Q5hQ5OQ5hf0O2i2W2H!#Tb$Wi2X2H!#[Q$XQ5CQ5jO!sd&!u-$i2Y1bn200212Y!#PD%11000!s'$i2Z2b!#TO$Z!s+$Yi2[1H!se$[!um'5I!uR$Q!#Mu12FQ!#Q0,!#FE~!#FEi1!#>MF!#>9$:O2S5kQ5XO3!#>::!#<:b\Q4xQ4}!#;_a!t1@UQ4xQ!#<j+!#;\F!#;#D!#:JD!#9mf!#9@Ps!#9$~!#e8AYQ5!$`H$!#J717O2S5lQ5eO2Q!#8a'!#8W'@!#8W~!#8W+f0Q5h!#7]$+01M!#8:QG!#8:X!#6Z$!#8:~!#8:cO2!#59+!#5s;!sQ$!#5m%!#5P+!#b{%\!#c-+Y!$5B$2O3O1!#c50]O4eg01HYS5m!#c:$O2O6O6g01I:S5n!sP+!$71%VQ3^!#nA$oeQ5og01JG!s^$!sz$oQ2wflQ!$<7-n!$<7%5A!$<'-Q2zO3Q2{Q2|O4S5p!%@S%uQ3]!t8,!$7<'O3S5qf0O4Q!t_%oQ5pQ5qO4S5reQ5rg01K[S5s!$>A+mQ2HO2S5tQ1Sf!$He1!sE$!%A|%VQ1PO3O2S5uQ1SQ5BO1O3S5vQ3fO2fkQ5sQ!s3$fjQ1PO4!$Af%!sm$!t&$!w#$wfm!ui0o!ui'B!ui>wQ3U!%DV&!sy+!tS%=Q5w!#h&$1O3!tX$O2S5xeQ5xeg01L6Q5!tA$Vg01MDS5y!#zJ$MdS5zO2S5{g01O2S5|!tS$zQ1OQ3UO4Q2VQ5{Q!s=,VQ3TO4Q2WQ5{!w,'}O3S5~eQ5~Q5s!#36%2FfpO2S60Q1ZfpQ1_O2S61!#3U%!sH&Q5IO2S62Q1ZQ5IQ3!sW$3O2S64!u8$Q5sQ60Q6!#<t~!#<tcQ5VQ!#XX,L!#XL$2!s2+F!#XX~!#XXkiO4!w4$4Q3f!s/$2Q63!#gb~!#gbi!#A0C5kQ4^!#@}<!$/C4!z>$5f2!sA1f!#WP1!#W|%1!#Wp/!#Xo/8Q4iO4!~]$!#b,u!#A;%!#Uq&!sSB[!sS$!$&H&!#BuE~!#B/d!#U1Lk!#U1+66!#Tgfw!#ETI!$'G-!t<]!u;%4!u;-!tG,5S!#CGxQ!{d;1XQ5l!#Tr$1O2!#C&-!#Te$4!$%G'8O2S68Q68!#n=+!#UN$69!$%K~!#o0$L!$%8JK!$%8'F!#C<X!#6u$!#p9~!#p9q!#6_-!#6q$!#6e~!#6e6fEQ4PO1!#6iD4`!#6F8!#61&3!$?T0j!#6/C!s6%e!#fk0!#6AG!#5U?1!#3s,5O2S6:!#QUJ!#5^e!#5%a!#zJ'6:O3Q50g01OR!s9$!#sW$\O2Q11Q1~O1O3S6;!#5Qk6!#s}I5RQ50Q!tG+!#5F~!#5F6Yf1f4O2Q!$7_-1Wf4f8O2Q3pO2Q!#5;%ZQ69!$Ul0!#52u!#5,=Q1`!#509D!#50I1!#50BP!#3t,!#QF~!#QFL4!#Lp-!#Il%g01P5S6<Q2wfn!#Lr/p!#Lr&I!#Lr<6=Q3RO2S6>!#:h$6>Q1_O2!#Jw16<Q6=Q3SO2S6?!sO&?!xl$O2!#M3&6@eQ6@eg01Q?Q6=Q2VQ5yg01RNS6AQ1;O2S6BQ5|Q!s4$Q3RQ1_!#M#$!s=0SQ3p!#M#$6BO1S6CO3O3S6DO2S6EeQ6EQ1PQ3feQ3feg01RmQ2wfo!un0q!un'E!un<Q6CO2S6FeQ6FQ1Pg01T<Q2<fsQ2wfp!st0r!st'J!st=2W!ub%UKS6GQ2TO2O1S6HO4S6IeQ6IQ5mQ5y!s%$z!v%&JQ6AO2S6KQ6KQ5yQ!s7$!#f{%!sM&p-0f1g01VW!$mh%5|Q1:!vG$SQ1W!#RV%v!t|0xQ!$jR0wO2S6L!u0<f1O2f0O2O1f2O4O2i2\1yi2]1si2^1kn200112\00012012]12^i2_1ai2`1n!sD&_!sD'\12`pB012_O2g01WbS6M!$or&wfq!tv0s!vt'K!vt@6KO1S6NO3S6OeQ6OQ4OQ4a!s=&PQ6!#k%%6Pg01XnS6QQ2<g01Z;S6RQ3FQ58Q2VQ2TQ2Y!s/-WQ2T!#Ss%6Sg01[TS6Tg01\bS6UQ2?Q5}Q6Dg01^4S6V!u',t!u''M!u'/O2Q6HO5O7Q!tw%WdQ6Wg01^Tp,2fxQ2<Q!t[%6SQ6T!t&%Q6H!uy'fu!s|'P!s|/S6XQ2z!v&%Q2?!%x{%2?!&0#&9Q2?!&0w$6YfvQ2Ag01_eQ3YQ2!|F$Z!}7$zQ31Q33O1!s4-2!s7$!s904!s405!s406!s4,!#]Y$!s4%g01a4!$lR&S6[!sX-9!sf0:!s40;!s4,\!s/'!sb/>!sT0?!s40@!s40A!s40B!s40C!s40D!s4,T!s=-F!sK0G!s40H!s40I!s40J!s40K!s40L!s40M!s4'g01bBQ6[Q3ZO2!sG-O!sU+!v_0QO1Q2WQ5zO!%y//!s$WS6\Q2Wg01cPS6]O!xm%S!tE%!#752L!&$|0!s%88!&#u6O1S6^O1!#7t7!s|H!s%~!s%0!tt$!s$|S6_!u{83!u{&!sE$1S6`!sJ6!}K%Q!sB84!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=%!#C+$!s$cQ2WQ6G!#5R%yQ6GQ6GO2!s6%!s>/KQ5zO2O1O9S6aQ5q!#?J%4O!#Bc$d\S6bQ4a!#nw$2S6c!u#$!s9+Q!s[$O4S6d!#>|%cg01ek!#=?+58!#=B%!#>L,Q!#>G$6X!#>,%S6eQ!#p'&8Q6dO3dQ59g01g2S6fQ10!$%N$0f1O1!#mt&0f2O1f1f0!%/P%;g01gPS6gf3f2O2Q!s/$1O2O3S6h!#MJ$!#sU%6g!&29$!s/%0O2!sh&0f3O1!sA$!%1%%S6iQ6h!sB&4O1!t$$!sB&g01h:f2!tO%f0n2!$+x%0012!s-%0i2a2b!#uL$ai2b2b!$+a$b!s+$`S6jQ!uR46ipB112a!s+$b!s+$`S6kf0Q19Q2@Q1SQ2?O1S6lQ4OQ1;Q2?!$/>'6g!sK%!uO$Q19Q6lO2O3dO!#R6$[f6f5f4f3f2g01h^S6mQ6PQ6N!s+$!#E2,t!#E2/vQ!#G&0u!#hy$!#Lo9nf0O3i2c1l!u[$cf1Q6Q!xz7eO7f0O6ON!%7X-g01i<S6oQ6ng01jGQ6aO1S6p!xR%XQ2SQ1IQ2TQ!&8|$1kQg01l_Q5}g01mmO2Q6!#M\$2YO3S6q!#t4%!%6K$v!%6K4!tA%o6S6rQ2<fwQ6nQ6aO4!%907tQ6Yfw!%902!#u5$6ng020@!t~&sO2O1g021HS6tQ6nfwg022U!sD&uO3!%9a%!%7l0!%:Y/6oQ2wfu!wP0w!wP2v!wP@vQ!vV0!v'2w!v'8Q!u~%xQ6v!u~=uQ2@fx!u~:vQ!ut%Q6tQ6vfxQ!ue:!%=>CvQ2@fy!%=>5y!%=>H6LfxO2S6wO!%=586w!$8K$6xO!%=586x!$R/+O!%=58x!%=5L!xC-w!xC0y!xC2x!xC@y!xC@y!xC?zQ6y!xC=wQ2@fz!xC:y!xC/yfz!xC5!uT,x!uT0z!uT2y!uT@zQ6pf1!uT51J!#7p$Q1Jfz!uZ?{Q6z!uZ=xQ2@f{!uZ11!uZ'z!uZ/zf{!uZ3!zoDzQ2@f}!zo6}!%E/P{O2S6{f|O2S6|!z{;|!z{&}!z{;}!z{D|!z{L!xG%z!xG0|!xG&6{!#Vp<6pf3!x;86!x;'}!x;?~Q2wf{!tD0}!ye2|!ye@~!xy={Q2@f~!ws14!xy'~!xy/~f~!xy4!uH57!uH'~!uH>p+01@Q2wf|!uK0~!uK2}!uK?70!uK=|Q2@!t2&!uN/5!uN&70!uN-70!sP%!uQ0!{JD~!t0&B!{M5!s=,!{PK!tO$!$,b$AO2S71!{S:7!$Hu%72!{S:72!{SC!t2$f1O2S73!{YH!xM29!xM$!sb3!xG0CQ2w!wC&!xJ,!v3&!xM/!ue&!xP>4!xP<!t-&@!t>&!wI/8!xS'4!xS/4!sP%!xS1!u+/D!u+&A!u+3C!u+5B!u+@5!u+@A!u+&!&?l19!u+'5!u+/5!sP%!u+-!zWC!u$&!t1$F!zZ9F!zZTDO2S76p+01EO2S77!z];7!z]&8!z];8!z]GE!#75L!x''F!x'&C!x'3E!x'&76!#7C=!wt>D!vi&G!vi1<!wt&!tD%D!tD3F!yI5E!yI@9!xc/9!t?%!xc0!tl9E!tl&!&<]$S7:!to+=!x3$BO1S7;!sH,O4S7<f0i2d1x!ve$d!t$0!sf3!uW+E!uW3G!uW5F!uW@=Q6Z!uW+=!t`&WQ6!&Qd$!u\AF!u\&I!wJ1>Q!uQ%!s=%O4!yF%ef0O1Q7<Q6jQ!#P;'CQ7;!#P3&B!#P32C!#P3'7;!#P3/!#5K&!#j?$B!#j?,BO2dO3Q7;O3Q6mQ1:Q7;!{%$!u79H!u7&K!wm&>!u:+@!$05$K!u9+012Yf1Q2Cf0O6!sv;G!sv&J!v/1?!~>&!s=%O4g023^!#33CI!ss&L!#338L!#33SJO2S7?!uM$O2S7@O1S7A!#368@!#36%B!#36:B!#36F!&:iGf@Q5s!{T1!wM-!uc&K!uc/!&vwN@O:S7C!u8,1Jf@Q!&iD%!$Mu$3!sC3H!sC&!vZ0IO2S7D!vd+E!s_7M!s_%1WQ7E!v^&!t/8Q!sN,F!ve>1JfB!#C9%!tF$!vk=S7GO2f0Q5sQ7CQ7Gg0248!vCM!{p$f@Q2XQ59p+01Af8O?g025TS7H!u-+!$N;$2D!&}?+2D!|}%2SeS7!v@$J!#4L/H!#4L2J!#8C&D!#4@;g0262S7KQ6\Q7I!uV$1!wr'f<Q7IO1Q4O!tc$!x/&2S7LO!&i?&!tP%!xG&!u3+AQ1R!tt%MO2S7N!tt0I!tt3K!tt'?!#:9<!to&M!to&7Af=Q7M!tj+7AO2!tb,NQ!|v$!t]+B!vj'L!vj-L!vj-OO2S7P!tt0J!tt3L!#884!~5$Q!u'DO!vt-JQ7Q!st$O2O1S7Rf>Q7O!u=,R!u=/PQ7R!u=/C!u='P!u=-P!u=-SO2S7T!u=0K!u=3M!u=5LO2S7U!u=DS!u=,1W!u@$U!sw$O!#H9/S7Vf?Q7S!uJ,V!uJ/TQ7VO3Q!$W+-D!~~$S7W!#3%9D!$WL$7X!#3+4M!#JI$NO2S7YO1S7ZO3S7[!se3!zC$\!~b'Y!#32%]O1O3S7^!sT3QO2S7_!sT'!&gS,S7`!sY%a!#3>2F!#3>,N!#3>4S7bO2S7cO2S7dO2!#;p%!ud&!s1$IQ1:!#YR$!uw%!#;F$Q7LQ7Wf3O6Q5sQ7[Q7d!#<T&Z!s]3!v60N!v6%!{=$e!sv-!wX&ZO2Q7Xf2!s~&^Q7c!s~;1WQ7e!vO&f!sp,g027<S7g!y`$!uA$1SQ7YQ7]!#?D%1:!uw%Q1!zS$h!$S`~!$S`l!%<G85Qf1Q65O4S7i!$Bv+!$>a=g027Y!s`$RQ4yO3S7jQ5]!$@h%7jQ4}O3S7k!$l>'!$>qJ!tw,1!$qs$JQ5Tf2O2S7l!wp$!&/Y%7m!z>$!$=a1!#B@$ip+01h!y@$O3S7n!t:$!$fb~!$fbd8Q7\f1!zk&aQ7b!|O,!~-%!}X-o!|_41WQ7f!#>50!|l'!z}2oQ7`Q!zi~!zi~1Q!zYJ!zC,5UO3!zT-k!s7$!zQd!zD%!w4+!s6$!&6f-!zV6Q!zC~!zCp_!#KQ$SQ2Zf>f1g028<f1Q2X!#CP$f0O5O2i2e2Hr!v;$ei2f2r!%#b$f!$O?&i2g3A2!%S%$gi2h2A!%SL$hi2i3A3!$nk$ii2j2A!%U9$j!s^'k3Hms!s9$k!s+$[i2l4__rc!s4$!#vZ$ki2m4Hinv!s4$mf1f0O2n2111!%#|$12!s/$0!tc%[i2n3Hf!t|%n!sSEo2H!'-I$o!sRC!s+$1!sL'0!sL-12d!sL$212Vi2p5Hacc!uL%pi2q4Hac!uF%qi2r4Hso!ub%ri2s3Hfb!s3$si2t3Hv!s3%ti2u5Hpin!sk%ui2v4Hsc!t0%vi2w3Hs!sx%wi2x2K!$N0$xi2y2K!$NB$y!tu+0!uo;z2K!#}=$z!uI7!sR1{3K2!#3h${!sSE|3K2!t$%|!sSE}3K3!sS%}!sSE~3K!}Z&~!sSD303K1!sS$30!sSE13K1!~b$31!sSE23K1!w,$32!sSE33K22!sS$3!sSE43K1!sS%4!sSE53K2!s3$35!sSE62K!t#%6!sR=i373HK'pB2137i383Hfo!sZ$8i394Hd!vm&9i3:2Hd!s2$:i3;3H1!z?$3;i3<3H3!tb%<i3=2HK!s2$=i3>4regs!s4$>i3?3fo!sM%?i3@4dist!s4$@i3A1m!s1$Ao").
Qed.

(** one turn of the copy: three bytes (the three segments) *)
Lemma do3_tripA : forall SV m ob dist fo0 i len regs,
  KC regs -> MEMIa SV m ob ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 - dist) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 - dist + i) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 - dist + i + 1) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw i -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len ->
  3 <= len < 2 ^ 17 -> 1 <= dist <= fo0 -> 0 <= i < 2 ^ 31 -> fo0 + i + 3 <= ON ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x808)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if 2 <? len - 3 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x808)) : word) else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x900)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ MEMIa SV m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastModel.cblit (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.FOut (fo0 + i - dist)) ob (fo0 + i) 3)
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (i + 3) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (len - 3)
   /\ (2 < len - 3 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 - dist + (i + 3)) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 - dist + (i + 3) + 1))
   /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 6; 7; 10; 11; 14; 15; 28; 29]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs q).
Proof using A HON HP0 HS0 HZP0 Hbits0 Hdistbits0 Hlenbits0 RgP RsP.
  intros SV m ob dist fo0 i len regs HK HM H19 H30 H6 H28 H5 H15 Hlen Hd Hi Hfo.
  destruct (blk_DCb0a SV m ob dist fo0 i regs HK HM H19 H6 H28 H5 Hd ltac:(lia) ltac:(lia))
    as (R1 & m1 & Hms1 & HK1 & HM1 & A11 & A7 & Hfr1).
  destruct (blk_DCb1a SV m1 _ dist fo0 i R1 HK1 HM1 ltac:(via1 Hfr1 H6) ltac:(via1 Hfr1 H28) A11 A7 Hd ltac:(lia) ltac:(lia))
    as (R2 & m2 & Hms2 & HK2 & HM2 & B6 & Hfr2).
  destruct (blk_DCb2a SV m2 _ dist fo0 i len R2 HK2 HM2
              ltac:(rewrite (Hfr2 30%bv eq_refl), (Hfr1 30%bv eq_refl); exact H30)
              B6 ltac:(via1 Hfr2 A11)
              ltac:(rewrite (Hfr2 15%bv eq_refl), (Hfr1 15%bv eq_refl); exact H15)
              ltac:(rewrite (Hfr2 5%bv eq_refl), (Hfr1 5%bv eq_refl); exact H5) Hd Hi ltac:(lia) Hlen)
    as (R3 & m3 & Hms3 & HK3 & HM3 & B15 & B5 & B628 & Hfr3).
  exists R3, m3. split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2 | exact Hms3]|].
  split; [exact HK3|].
  split.
  { replace (cblit (is_window s) (FOut (fo0 + i - dist)) ob (fo0 + i) 3)
      with (arr_set (arr_set (arr_set ob (fo0 + i) (fval (is_window s) ob (FOut (fo0 + i - dist))))
              (fo0 + i + 1) (fval (is_window s) (arr_set ob (fo0 + i) (fval (is_window s) ob (FOut (fo0 + i - dist)))) (FOut (fo0 + i + 1 - dist))))
              (fo0 + i + 2) (fval (is_window s) (arr_set (arr_set ob (fo0 + i) (fval (is_window s) ob (FOut (fo0 + i - dist))))
              (fo0 + i + 1) (fval (is_window s) (arr_set ob (fo0 + i) (fval (is_window s) ob (FOut (fo0 + i - dist)))) (FOut (fo0 + i + 1 - dist))))
              (FOut (fo0 + i + 2 - dist)))); [exact HM3|].
    cbn [cblit from_succ].
    replace (fo0 + i + 1 - dist) with (fo0 + i - dist + 1) by lia.
    replace (fo0 + i + 2 - dist) with (fo0 + i - dist + 1 + 1) by lia.
    replace (fo0 + i + 2) with (fo0 + i + 1 + 1) by lia. reflexivity. }
  split; [exact B5|]. split; [exact B15|]. split; [exact B628|]. fr_chain3 Hfr3 Hfr2 Hfr1.
Qed.

Lemma do3_loopA : forall k SV m ob dist fo0 i rem regs,
  KC regs -> MEMIa SV m ob ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 - dist) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 - dist + i) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 - dist + i + 1) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw i -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (3 * Z.of_nat k + rem) ->
  (1 <= k)%nat -> 0 <= rem <= 2 -> 3 * Z.of_nat k + rem < 2 ^ 17 -> 1 <= dist <= fo0 -> 0 <= i -> i + 3 * Z.of_nat k < 2 ^ 17 ->
  fo0 + i + 3 * Z.of_nat k <= ON ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x808)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x900)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ MEMIa SV m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastModel.cblit (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.FOut (fo0 + i - dist)) ob (fo0 + i) (3 * k))
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (i + 3 * Z.of_nat k) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw rem
   /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 6; 7; 10; 11; 14; 15; 28; 29]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs q).
Proof using A HON HP0 HS0 HZP0 Hbits0 Hdistbits0 Hlenbits0 RgP RsP.
  induction k as [|k IH]; intros SV m ob dist fo0 i rem regs HK HM H19 H30 H6 H28 H5 H15 Hk Hrem Hlen Hd Hi Hik HfoN; [lia|].
  destruct (do3_tripA SV m ob dist fo0 i (3 * Z.of_nat (Datatypes.S k) + rem) regs HK HM H19 H30 H6 H28 H5 H15 ltac:(lia) Hd ltac:(lia) ltac:(lia))
    as (R1 & m1 & Hms1 & HK1 & HM1 & A5 & A15 & A628 & Hfr1).
  destruct k as [|k'].
  - replace (2 <? 3 * Z.of_nat 1 + rem - 3) with false in Hms1 by (symmetry; apply Z.ltb_ge; lia).
    exists R1, m1. split; [exact Hms1|]. split; [exact HK1|]. split; [exact HM1|].
    split; [rewrite A5; f_equal; lia|]. split; [rewrite A15; f_equal; lia| exact Hfr1].
  - replace (2 <? 3 * Z.of_nat (Datatypes.S (Datatypes.S k')) + rem - 3) with true in Hms1 by (symmetry; apply Z.ltb_lt; lia).
    destruct (A628 ltac:(lia)) as [A6 A28].
    destruct (IH SV m1 (cblit (is_window s) (FOut (fo0 + i - dist)) ob (fo0 + i) 3) dist fo0 (i + 3) rem R1 HK1 HM1
                 ltac:(via1 Hfr1 H19) ltac:(via1 Hfr1 H30) A6 A28 A5 ltac:(rewrite A15; f_equal; lia)
                 ltac:(lia) Hrem ltac:(lia) Hd ltac:(lia) ltac:(lia) ltac:(lia))
      as (R2 & m2 & Hms2 & HK2 & HM2 & B5 & B15 & Hfr2).
    exists R2, m2. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
    split; [exact HK2|].
    split; [replace (3 * Datatypes.S (Datatypes.S k'))%nat with (3 + 3 * Datatypes.S k')%nat by lia; rewrite cblit_add, fr_add_out;
            replace (fo0 + i - dist + Z.of_nat 3) with (fo0 + (i + 3) - dist) by lia; replace (fo0 + i + Z.of_nat 3) with (fo0 + (i + 3)) by lia; exact HM2|].
    split; [rewrite B5; f_equal; lia|]. split; [exact B15|]. fr_chain2 Hfr2 Hfr1.
Qed.

(** DCT1: +0x900 .. +0x470 (rem = 0: `beqz a5` L127398 taken; rem = 1: through `mv t1,a0` at +0xa3c, L127476) /
    +0x948 (rem = 2): out := out's start + i into t1, then the tail's first byte with its two trap checks (L127400,
    L127401) and two shadow checks. The loop test +0x470 reads out in t1. No reload (ASan reloaded six registers). *)
Lemma blk_DCT1a : forall SV m ob dist fo0 i rem regs,
  KC regs -> MEMIa SV m ob ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 30 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 - dist) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw i -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 15 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw rem ->
  0 <= rem <= 2 -> 1 <= dist <= fo0 -> dist < 2 ^ 17 -> 0 <= i < 2 ^ 31 -> fo0 + i + rem <= ON ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x900)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if rem =? 2 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x948)) : word) else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x470)) : word)) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ MEMIa SV m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastModel.cblit (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.FOut (fo0 + i - dist)) ob (fo0 + i) (if rem =? 2 then 1%nat else Z.to_nat rem))
   /\ (rem <> 2 -> KRa R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + (fo0 + i + rem)))
   /\ (rem = 2 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 - dist + i) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 + i + 1)
                  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 + i) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 + i))
   /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 6; 7; 10; 11; 14]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs q).
Proof using A HP0 HS0 HZP0 Hbits0 Hd_spP Hdistbits0 Hlenbits0 RgP RsP. (*              the proof is in the helper Ifb5dct *)
  first [ exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.Ifb5dct.blk_DCT1a_h C A) | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.Ifb5dct.blk_DCT1a_h C) | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.Ifb5dct.blk_DCT1a_h) ].
Qed.

(** DCT2: +0x948 .. +0x470, the tail's second byte: two trap checks (L127416, L127417), two shadow checks, the load
    `lbu a0,1(a1)`, the store `sb a0,1(t1)`, then out := out's start + i + 2 into t1 (L127430). No reload. *)
Lemma blk_DCT2a : forall SV m ob dist fo0 i regs,
  KC regs -> MEMIa SV m ob ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 - dist + i) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 + i + 1) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 + i) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + fo0 + i) ->
  1 <= dist <= fo0 -> dist < 2 ^ 17 -> 0 <= i < 2 ^ 31 -> fo0 + i + 2 <= ON ->
  exists R m', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x948)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                               (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x470)) : word) m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KRa R /\ MEMIa SV m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_set ob (fo0 + i + 1) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.InffastModel.fval (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s) ob (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.FOut (fo0 + i + 1 - dist))))
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + (fo0 + i + 2))
   /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 6; 7; 10; 11; 14]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs q).
Proof using A HP0 HS0 HZP0 Hbits0 Hd_spP Hdistbits0 Hlenbits0 RgP RsP. (*              the proof is in the helper Ifb5dct *)
  first [ exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.Ifb5dct.blk_DCT2a_h C A) | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.Ifb5dct.blk_DCT2a_h C) | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.Ifb5dct.blk_DCT2a_h) ].
Qed.
End Walk.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
