(* PROOF-ONLY EDIT e3 (          ,                 ): LiaFastL step 3 + the one-pass keep_arith of the placed ASan twins'          edition; no statement, Definition or Lemma changed *)
(* PROOF-ONLY EDIT e1 (          ,                   ): HIS at numerals for lia (hisN), keep_arith before div_mod_to_equations; no statement, Definition or Lemma changed *)
(* RETARGET     (                            ,                          ): R1 x1 R2 x1 : the 11-15 image's decimal literals -> the AU image by name (         / R2 of              's                ; meanings in the rules file) *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
                   
(*                    (both;           's piece                               section 3): deflate_slow on the BOTH
   image, the composition, part 1 (MIDDLE): _tr_flush_block in the DI form at an anchor as one Section hypothesis
   (FBDI, the template's, unchanged), the small facts (the template's), and flush_pending at deflate_slow's frame.
   What the both code changes: IT CALLS flush_pending (the ASan code inlined it), so the template's fp_copy_tailL
   (the inline copy half) is not carried; di_fkeepL and fp_linvL are new (      's Both/D6A/DFsA6a_31.v on
   deflate_slow's names: the laid FlushPendF6a.call_fpA with LINV carried and the frame kept; 0 < next_out from
   zrh_O,           's        of          ); fp_litL is the literal arm's flush_pending on both: the call (ret
   f + 0xe54, from DSlA6a_11.litfbr_blkL), then DSlA6a_11.lfpr_blkL to the tail f + 0xe68. No contract is changed.
   Template D6A/DSlA6a_23.v. Kit: Both/D6A/DSlA6a_1 edition 5 (                   ). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DeflBlkApi6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflBlkApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_Y. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FlushPendF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DSlA6a_11. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DSlA6a_22.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DeflSlow6_3_free DeflSlow6_5_free DeflSlow6_6_free DeflSlow6_7_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesRodA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DeflSlow6_5b_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel TreesTab.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_DSlA6a_23 () := KReplay.lz_vm "##|,I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I<!t4Z4D17b4DUAU3Tr23D6A:DeflKitA6a4DKHA00C!t'm8DSlA6a_1=DSLOW_FRAME6a!t0w:!t0'!t,p9!v<&6a2DII!y|=Z00!y2<3nat00C9!tcZ2E16MemRel4cell!uSn6Segs6a8s6a_segsC56Stdlib6ZArith6BinInt1Z2le!sB<3sub!}5>Z!|hI1!t-=add!sC<6of_nat!wA25Logic2or!w[4!s@%3and!wWa7BitsLib2BR!z'yF!uj=3mulC!#3lw>ds_lit_bufsize!uPyRZ!u3y9ds_window!t-y7ds_prev!t+}head!t+}strm!|69eq00!wZ~_!yb$!t-x<ds_hash!t1%!#6_d5cells!so_8DSLayout8p!zL&K!#8e?2!sEA1!vVl6ZIface7arr_len!s~xget!vZh6p!|x%!srj!|f$!sr_Z!sr&;zsl_scalars!tkkstrm!tkh9zsl_input!#7^m!||$BlkApi6a:zsl_outA!#B@y6RZmisc!t&x3CST!v6{5rod6a!#4,e9!s7$_o!x1p!uz-GDo!ttf6mappedC!#B87notK!#M:B2!#4'r3arr!#9Wx8cs!|b&!uK<length!tMy:cs_out_!#?]{<cs_avai!~6$!#I<?1C!#Q%w5dka_hI!{UxDKH!#R'o!t%,<region_fact!#ML<3pow!#Mi=!#;rh=p_pending_buf!#9@g6zp_out!srh5zp_in!wKx8apart_ijK!#4864True01I!sB=0C4!wb&9micromega;ZifyClasses;rew_iff!}4$!sm2Peano2lt!siB5mkrel!xr34Znat5Nat2Z6inj_ltK!#Hf:1!#6K;4list01I!tO5:ZM!tZ,!t?$!w8$!#WG=!sr%0K!sr56VarMap1!t89!sD,!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'!wa7!su%5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr!stF3Op205K!u'A1!uj<8B!t\&C!x[@CZ!sT$Checker_sou!vG?bool!#df-!sF81!t@A=!t@0C!y7<4fin!#HP_:FillWinMem5!~T$!}F,5Lists7ListDef3nth!uj=pro!#[>^3D6S@!#D#,_free:zr_!#8\$sK!tGA1!#?&;3app!#Bwe:in_frangesC!#jQ?;bv_unsign!#CM98eq_ind_r!tdf7!ta'!#frotA6a_Y?!uh,_appY!#6F8or!#Sm3!s@,1!uYf>cell!s<%_ou!#bl85False!z<^6Common7RunDraw:atop_!ur$!{7]Lib8RunConst4ATOP!#:I=9is_nonneg!#@b;>pow_po!sND:pow!sJ&!#:~A2K!#:~L2!#7-C5Psatz06!sOK!tLO1!#<+?3!sD@2!#<+E8!sJF5!sJF3!#:oD2!sIE!slF4!#;]H3!u&F6!t<E5!t<I1!t<F2!~pf<disj!#4I&!u4E7!#GGo!#ug$225FKEEP".
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
(* MemRel's cell / cells reads (Lmatch6aA.lma_cells_rd's text): the window's bytes, head's and prev's entries *)
Local Ltac dsl_cells_rd :=
  lazymatch goal with
  | |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn ?sg ?m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell sg m a n _ |- _ =>
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_read_at sg m a n _ v H); rewrite ?Z.mod_small by cells_range_auto;
          first [ lia | reflexivity | cbn [Z.of_nat Z.mul Pos.mul Pos.of_succ_nat]; reflexivity ]
      | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells sg m ?P 1 1%nat ?len ?f |- _ =>
          eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.bytes_read_at sg m P len f (a - P) a v H);
            [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
      | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells sg m ?P 2 2%nat ?len ?f |- _ =>
          first
            [ lazymatch a with
              | ?Q + ?i * 2 ^ 1 =>
                  constr_eq Q P;
                  eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.u16_read_at sg m P len f i a v H);
                    [ lia | cells_range_auto | change (2 ^ 1) with 2; lia | first [reflexivity | f_equal; lia] ]
              | ?Q + ?i * 2 =>
                  constr_eq Q P;
                  eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.u16_read_at sg m P len f i a v H);
                    [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
              end
            | eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.u16_read_at sg m P len f ((a - P) / 2) a v H);
                [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ] ]
      end
  end.
Local Ltac symex_read_hook ::= first [ sh_rd | dsl_cells_rd ].
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DSlA6a_1.
Import OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*      step 3: LAST import, text-local (carried by            from the ASan twins'          edition) *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*      step 3 *)
From Ltac2 Require Ltac2.   (*      the one-pass keep_arith below (Ltac2 module); Required, not Imported *)
(*     (        's edition of the ASan twins, carried by           ;                     finding (1): keep_arith was 19.5
   percent of DSlA6a_15's run): keep_arith's filter in ONE pass (          's form). Newest first, each Prop hypothesis
   that is not Z arithmetic in is_arithZ's sense is cleared unless another one still depends on it; Control.once: no
   backtracking into the filter. *)
Module A3Arith.
  Import Ltac2.Ltac2.
  Ltac2 rec is_arith (t : constr) : bool :=
    lazy_match! t with
    | ?a /\ ?b => if is_arith a then is_arith b else false
    | @eq Z _ _ => true
    | ~ (@eq Z _ _) => true
    | Z.le _ _ => true
    | Z.lt _ _ => true
    | Z.ge _ _ => true
    | Z.gt _ _ => true
    | _ => false
    end.
  Ltac2 run () : unit :=
    Control.once (fun () =>
      Control.enter (fun () =>
        List.iter (fun (p : ident * constr option * constr) =>
                     let (h, _, t) := p in
                     if Constr.equal (Constr.type t) constr:(Prop) then
                       (if is_arith t then ()
                        else Control.once (fun () => Control.plus (fun () => Std.clear [h]) (fun _ => ())))
                     else ())
                  (List.rev (Control.hyps ())))).
End A3Arith.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Local Ltac unfold_frame6 :=
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.DSLOW_FRAME6a,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.DSLOW_FR6a,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in *.

Section Walk.
(* every block lemma takes the whole section (all variables and hypotheses) at the closing, so the composition names
   each as `<file>.<lemma> ROM mem S p zp ds flush ra sp RNG HA HF` *)
Local Set Default Proof Using "All".
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.ds_ptrs) (zp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zs_ptrs) (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint).
Local Abbreviation W := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_window p).
Local Abbreviation PV := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p).
Local Abbreviation HD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p).
Local Abbreviation PB := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p).
Local Abbreviation strm := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p).
Local Abbreviation ws := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_w_size ds).
Local Abbreviation hs := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_hash_size ds).
Local Abbreviation PBL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_lit_bufsize ds * 4).
Local Abbreviation SP := (sp - 368).
Local Abbreviation K := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.DSLOW_FRAME6a.
Local Abbreviation FR := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.DSLOW_FR6a.
Hypothesis HA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitF6a.DKF RNG K S sp p zp ds.
(* the image's shadow: DKF's last conjunct since DeflKitF6a r2 (                ,               ) *)
Let HIS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitF6a.dkf_imgsh _ _ _ _ _ _ _ HF.
Let HH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DKH ROM mem S p zp ds flush ra sp K FR := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.AF6a S p zp ds sp K FR).
Let HL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflBlkApi6a.ZRH6a K mem S sp p zp ds := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.DWF ds := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(** * The footprint facts as the walk's accesses meet them *)
Lemma FRf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - 5104) 5104.
Proof. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo).
Proof. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 5968.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & H & _). exact H. Qed.
Lemma FRw : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG W (2 * ws).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & H & _). exact H. Qed.
Lemma FRv : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG PV (2 * ws).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG HD (2 * hs).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRp : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG PB PBL.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRz : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG strm 112.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRsd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _). unfold ds6_SIZE in HS.
  exact (wsr_divK RNG S 5968 ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRwd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (W / 2 ^ 3 + 2147450880) ((W + 2 * ws - 1) / 2 ^ 3 - W / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & HW & _).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  exact (wsr_divK RNG W (2 * ws) ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRvd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (PV / 2 ^ 3 + 2147450880) ((PV + 2 * ws - 1) / 2 ^ 3 - PV / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & HPV & _).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  exact (wsr_divK RNG PV (2 * ws) ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRhd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (HD / 2 ^ 3 + 2147450880) ((HD + 2 * hs - 1) / 2 ^ 3 - HD / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & HHD & _).
  pose proof (DeflSlow6_1_free.wf_hsz _ HWF) as Whs.
  exact (wsr_divK RNG HD (2 * hs) ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRpd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HP & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  exact (wsr_divK RNG PB PBL ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRzd : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & Hz & _). unfold zsl_SIZE in Hz.
  exact (wsr_divK RNG strm 112 ltac:(lia) ltac:(lia) H).
Qed.

(*            's                 edit (    , proof only; carried by           ): keep only the Z-arithmetic facts before
   a whole-context Z.div_mod_to_equations. The 11-15 tactics stay as the fallback of each first [..]. *)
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
Local Ltac keep_arith := idtac; ltac2:(A3Arith.run ()).   (* the one pass above (Module A3Arith) *)
Local Ltac div_lia0 :=
  first [ (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           keep_arith; Z.div_mod_to_equations; lia)
        | (repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
           Z.div_mod_to_equations; lia) ].
Local Ltac acc_by H :=
  eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | first [lia | rewrite ?Z.mod_small by lia; lia]].
Local Ltac acc_div H := eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | div_lia0].
(* an access by its address: a shadow byte of the pending buffer, the window, prev, head, the z_stream, the state or a
   table of the image; else the frame, the pending buffer, the window, prev, head, the z_stream, the state, the image *)
(*            (proof only): HIS at a numeral type for lia, the numerals computed here by vm_compute (     no
   address literal in the text;               's frisN form) *)
Local Ltac hisN :=
  let a := eval vm_compute in (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) in
  let b := eval vm_compute in (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) in
  constr:(HIS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG a b).
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p] => acc_div FRpd
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_window p] => acc_div FRwd
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p] => acc_div FRvd
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p] => acc_div FRhd
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p] => acc_div FRzd
      | context [S] => acc_div FRsd
      | _ => let F := hisN in acc_div F
      end
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.acc_in _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_pending_buf p] => acc_by FRp
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_window p] => acc_by FRw
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_prev p] => acc_by FRv
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_head p] => acc_by FRh
      | context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.p_strm p] => acc_by FRz
      | context [S] => acc_by FRs
      | _ => acc_by FRi
      end
  end.

(** * AF across a store into the walk's own frame [sp - FR, sp) *)
Lemma AF_wbytes_topS : forall (m : word -> option byte) (b : Z) bs,
  AF m -> sp - FR <= b -> b + Z.of_nat (length bs) <= sp -> AF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw b) bs).
Proof.
  intros m b bs HAF Hb0 Hb1. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold HIGHMEM_LO in HHI.
  apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA [(b, Z.of_nat (length bs))] m); [exact HAF | | | ].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros x [Hx|[]]. cbn in Hx. unfold SHB, HIGHMEM_LO. lia.
  - intros x [Hx|[]] Hi. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi].
    unfold ZRF. cbn [in_franges]. left. lia.
Qed.

(* a separation goal (a shadow byte against a stored range): sh_apartS over the folded amem_rng facts of the two
   regions, chosen by the base each address contains *)
Local Ltac sh_close :=
  lazymatch goal with
  | |- ?a / 2 ^ 3 + 2147450881 <= ?lo \/ ?hi <= ?a / 2 ^ 3 + 2147450880 =>
      (* two nested matches: one match goal never binds two patterns to the same hypothesis, and both addresses are
         often in the same region *)
      match goal with
      | H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ?L _ |- _ =>
          match a with context [L] =>
          match goal with
          | H2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng ?L2 _ |- _ =>
              match lo with context [L2] =>
                eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.sh_apartS a lo hi _ _ _ _ H1);
                  [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE; lia | exact H2 | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE; lia
                  | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE; lia]
              end
          end end
      end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | sh_close
            | first [ lia
                    | repeat (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small 32) by lia); repeat (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | change (2 ^ 3) with 8 in *; zcond_close
            | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?rs ?r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _ |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?rs ?r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?rs ?r = ?w |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?rs ?r = ?w => exact H end
            | symex_read_auto
            | sh_rd
            | rewrite Z.mod_small by lia; sh_rd
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia]
            | symexF_acc
            | lazymatch goal with |- context [_ / _] => div_lia0 end ].

Definition dslVBA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6)].

Local Ltac run_genF pins fuel dirs rds vbx pvx F1 :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dslVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?regs ?pc ?m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom] =>
    symexF s6a_segs dslCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs pc m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_gen pins fuel dirs rds vbx pvx := run_genF pins fuel dirs rds vbx pvx F0.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Lemma cell_write_same_eqS : forall M a b (w : nat) v v',
  b = a -> v' = v -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw b) (Z_to_le_bytes w v')) a w v.
Proof. intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.

(* a stored value against the frame fact's: arithmetic, the alignment of S, the flush values *)
Local Ltac val_eq :=
  first [ reflexivity | lia
        | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.land7_4S by lia; reflexivity
        | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.mod8_offS by assumption; reflexivity
        | repeat (rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | apply bv_eq; vm_compute; reflexivity ].

(* frame cells over a tower of frame stores: the offsets from the frame base decide apartness by computation *)
Lemma cell_wo_offS : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 368) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 368)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 368 <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (B + c1)) bs) (B + c2) w2 v.
Proof.
  intros M B c1 c2 w2 bs v Hc Hb HB0 HB1.
  apply andb_prop in Hb as [Hb H5]. apply andb_prop in Hb as [Hb H4]. apply andb_prop in Hb as [Hb H3].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3, H4.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
  apply Bool.orb_true_iff in H5. destruct H5 as [H5|H5]; apply Z.leb_le in H5; lia.
Qed.

Lemma cell_wo_off0S : forall M (B c2 : Z) (w2 : nat) bs v,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 368) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 368)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 368 <= 2 ^ 64 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw B) bs) (B + c2) w2 v.
Proof.
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_offS; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

Local Ltac frame_cells :=
  repeat (first [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BuildTreeLib.cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqS; [reflexivity | val_eq | lia | cbn; lia]
                | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BuildTreeLib.cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqS; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 368, HB1 : sp - 368 + 368 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offS; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0S; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.apart, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflBlkApi6_free.zr_regions in H; cbn [nth fst snd] in H;
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.DSLOW_FRAME6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.DSLOW_FR6a,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in H.

Lemma wbytes_localS : forall bs (m m' : word -> option byte) (a x : word),
  m x = m' x -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m a bs x = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m' a bs x.
Proof.
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

(* DeflKit6a.DI_st_top for any base memory m1: a store into the walk's own frame, made on both memories *)
Lemma DI_st_topS : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) bs) X.
Proof.
  intros m1 m X a bs (HB & HR & HS3) Ha0 Ha1.
  pose proof (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) as HRL.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  unfold_frame6.
  split; [apply (BR_st_frame _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | unfold DSLOW_FR6a; lia | lia]|].
  split; [| exact HS3]. unfold RZ.
  split; [apartF 0%nat 2%nat A; apply cells_write_other; try lia; exact Cw|].
  split; [apartF 0%nat 3%nat A; apply cells_write_other; try lia; exact Cp|].
  split; [apartF 0%nat 4%nat A; apply cells_write_other; try lia; exact Ch|].
  split; [apartF 0%nat 6%nat A; apply zsl_scalars_frame; unfold zsl_SIZE; try lia; exact Zs|].
  split; [apartF 0%nat 8%nat A; unfold zsl_input in *; rewrite Ein in *; apply cells_write_other; try lia; exact Zi|].
  split; [apartF 0%nat 7%nat A; unfold zsl_outA6a in *; apply cells_write_other; try lia; exact Zo|].
  split; [| exact HC].
  unfold RZmisc.
  split; [apply (trees_rod_clear_wr R6a _ _ HRC); (apply wr_ok_wbytes; [apply wr_ok_refl | intros x Hx; apply MF; lia | lia | lia])|].
  split.
  { refine (rom_agree6a ROM [(a, Z.of_nat (length bs))] m _ HRL HRD _ _).
    - apply agree_out_wbytes; try lia; [apply agree_out_refl | apply sub_franges_here; lia].
    - intros x Hx. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x). unfold ZRF. cbn [in_franges]. lia. }
  split; [intros x Hx; apply wbytes_localS; exact (HAG x Hx)|]. split; [apply mapped_wbytes; exact MF|].
  intros x Hx. apply wbytes_grows. exact (HGR x Hx).
Qed.

(* DI and AF across the stores of a run into the walk's own frame *)
Local Ltac dia_top HDI HAF M :=
  lazymatch M with
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes ?M1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) ?bs =>
      dia_top HDI HAF M1;
      lazymatch goal with
      | H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          pose proof (DI_st_topS mb M1 X a bs H1 ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.DSLOW_FR6a; lia)
                        ltac:(rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topS M1 a bs H1' ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.DSLOW_FR6a; lia)
                        ltac:(rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

(* the DI base after dia_top's frame stores agrees with the old one outside the frame [sp - 368, sp) (the
   composition carries the base's agreement with the entry memory,        's SRA) *)
Local Ltac frame_agree :=
  repeat (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_wbytes;
          [ | lia | rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia
          | let x := fresh "x" in let Hx := fresh "Hx" in
            intros x Hx; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges]; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes in Hx; cbn in Hx; lia ]);
  apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out_refl.

(* the facts a block's reads need, from DI / AF / the spill slots (SPLL, destructed in its order) *)
Local Ltac open_m HDI HAF HSPL :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let MS := fresh "MS" in let MP := fresh "MP" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsLib.BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.DSLayout.dsl_SIZE in MS, MP;
  let Zs := fresh "Zs" in let HC := fresh "HC" in let MF := fresh "MF" in let HGRm := fresh "HGRm" in
  pose proof HRZ as (_ & _ & _ & Zs & _ & _ & (_ & _ & _ & MF & HGRm) & HC); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped in MF;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO in *; unfold_frame6;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowE1.shbase_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHGOT, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.A_SHVAR, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB in G1, G2;
  pose proof HSPL as (L64 & L256 & L248 & L240 & L224 & L232 & L184 & L128 & L168 & L72 & L48 & L16 & L56 & L24
                      & L200 & L8 & L0 & L208 & L88 & L96 & L32 & L40 & L80 & L176 & L120 & L112 & L136 & L104);
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell in L64, L256, L248, L240, L224, L232, L184, L128, L168, L72, L48, L16, L56, L24, L200, L8, L0, L208,
    L88, L96, L32, L40, L80, L176, L120, L112, L136, L104;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrApi6a.ubt_S8 _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.UBT_d _ _ _ _ _ _ _ _ _ _ _ HH)) as US8;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.wf_wsz _ HWF) as Wws; pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.wf_lbs _ HWF) as Wlbs;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.wf_ao _ HWF) as Wao;
  let A01 := fresh "A01" in apartF 0%nat 1%nat A01.

(* a spill read whose value is a shadow address: its bound goes through the division *)
Local Ltac spill_rd :=
  lazymatch goal with
  | |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn ?sg ?m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn sg m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) n = Some (Z_to_le_bytes n _) |- _ =>
          eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.symex_read_le; [exact H |];
          rewrite Z.mod_small; [reflexivity |];
          repeat match goal with H' : context [_ / 2 ^ 3] |- _ => clear H' end;
          change (2 ^ 3) with 8; Z.div_mod_to_equations; lia
      end
  end.


Local Abbreviation FRMSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.FRMSL sp).
Local Abbreviation SPLL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.SPLL S flush sp).
Local Abbreviation HREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.HREGSL S sp).
Local Abbreviation IREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.IREGSL S sp).
Local Abbreviation FRETL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.FRETL S sp).
Local Abbreviation FREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.FREGSL S sp).
Local Abbreviation LREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.LREGSL S sp).
Local Abbreviation LSPL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.LSPL S sp).
Local Abbreviation DREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.DREGSL S sp).
Local Abbreviation CRETL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.CRETL S sp).
Local Abbreviation ILREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.ILREGSL S sp).
Local Abbreviation fp_towerL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.fp_towerL S p zp).
Local Abbreviation FNREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.FNREGSL S sp).
Local Ltac the_DI := match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Abbreviation LTREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.LTREGSL S sp).
Local Abbreviation FLREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.FLREGSL S sp).
Local Abbreviation MAREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.MAREGSL S sp).
Local Abbreviation FBREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.FBREGSL S sp).
Local Abbreviation FFREGSL := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.FFREGSL S sp).

(* a separation goal between two of the kit's regions (an array entry against a state store): one apart fact, posed
   only inside this goal (an apart disjunction in the run's context would slow every failed lia) *)
Local Ltac region_sep :=
  lazymatch goal with
  | |- _ \/ _ =>
      change (2 ^ 1) with 2 in *;
      first [ let A := fresh "Ap" in apartF 1%nat 4%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 3%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 2%nat A; lia
            | let A := fresh "Ap" in apartF 3%nat 4%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 3%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 4%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 5%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 5%nat A; lia
            | let A := fresh "Ap" in apartF 2%nat 5%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 6%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 6%nat A; lia
            | let A := fresh "Ap" in apartF 5%nat 6%nat A; lia
            | change (2 ^ 2) with 4 in *; lia ]
  end.

(* a branch condition over 32-bit values read back as 64-bit (subw / addw / lw, then an unsigned compare) *)
Local Ltac bcond_close :=
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia;
  repeat first [ rewrite (Z.mod_small _ (2 ^ 64)) by lia | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.mod64_negS by lia ];
  lia.

(* the frame facts as cells, for frame_cells across a run's frame stores *)
Local Ltac keep_frame HFRM HSPL :=
  let F := fresh "HFRMc" in pose proof HFRM as F; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.FRMSL in F;
  destruct F as (F360 & F352 & F344 & F336 & F328 & F320 & F312 & F304 & F296 & F288 & F280 & F272 & F264);
  let K := fresh "HSPLc" in pose proof HSPL as K; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.SPLL in K;
  destruct K as (K64 & K256 & K248 & K240 & K224 & K232 & K184 & K128 & K168 & K72 & K48 & K16 & K56 & K24
                 & K200 & K8 & K0 & K208 & K88 & K96 & K32 & K40 & K80 & K176 & K120 & K112 & K136 & K104).

(* D6U/DeflSlow6u_2's value normalisation, DI forwarding over a run's stores (the keys name each store, last one
   first in the run's order: the list is reversed), and the state equation's closer, on DeflKit6a; here KFrame is a
   store into this walk's own frame (DI_st_topS, both memories) *)
Ltac mod_norm :=
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsModel.wrap8_mod', ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.BitsModel.wrap16_mod', ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.wrap32_mod; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.pb, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.LmatchModel.wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.mm16_8 | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.mm32_16 | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.mm32_8 | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.mm16_16 | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.mm8_8 | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.addm16
               | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.addm8 | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.sxaddm16 | rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.sxaddm8 ].
Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].
Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].
Local Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes ?M1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KInsH => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_ins_h ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KBlockStart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_block_start ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_match_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KStrstart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_strstart ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KLookahead => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_lookahead ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KInsert => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_insert ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KSymNext => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_sym_next ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KPrevLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_prev_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KPrevMatch => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_prev_match ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KMatchAvailable => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_match_available ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              (* qualified: E1.BuildTreeLib (imported) has its own KFc *)
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KFc ?t ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_fc ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a t i v v' H1 ltac:(cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.toff]; lia) ltac:(cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreeModel.tsize]; lia) ltac:(mod_side)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KPrev ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_prev ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KHead ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_st_head ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflSlow6_1_free.KFrame => pose proof (DI_st_topS m1 M1 X a bs H1 ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.DSLOW_FR6a; lia)
                            ltac:(rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Local Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.
Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state ?a ?a => reflexivity
  | |- @eq OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.set_tree_fc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.tree_fc]; dsred; st_peel extra.
Local Ltac eq_DI := lazymatch goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI_eqst; [exact H|] end.

(* AF across a run's stores: into this walk's frame, or inside GDo (the state, the arrays, the pending buffer) *)
Local Ltac gdo_sub := unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.GDo; repeat first [ apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_here; cbn; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE in *; lia
                                              | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.sub_franges_later ].
Local Ltac af_fwd_rec HAF M :=
  lazymatch M with
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes ?M1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) ?bs =>
      af_fwd_rec HAF M1;
      lazymatch goal with H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.AF6a _ _ _ _ _ _ _ M1 |- _ =>
        let H2 := fresh "HAF" in
        first [ pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.DSLOW_FR6a; lia)
                              ltac:(rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia)) as H2
              | pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.AF_wbytes ROM mem S p zp ds flush ra sp K FR HA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm ds) M1 a bs H1 ltac:(lia)
                              ltac:(rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; cbn; lia)
                              ltac:(rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.length_Z_to_le_bytes; gdo_sub) ltac:(lia)) as H2 ];
        clear H1
      end
  | _ => let H := fresh "HAF" in pose proof HAF as H
  end.

(* a run's end with frame stores: DI / AF across them, FRMSL / SPLL / the extra cells, the register facts *)
Local Ltac st_fin HDI HAF EXTRA REGS :=
  clear_aparts;
  let HB0 := fresh "HB0" in let HB1 := fresh "HB1" in
  assert (HB0 : 0 <= sp - 368) by lia; assert (HB1 : sp - 368 + 368 <= 2 ^ 64) by lia;
  lazymatch goal with HR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _, Hfr : forall r : reg, _, Hms : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?R _ ?M _) |- _ =>
    dia_top HDI HAF M;
    lazymatch goal with H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M _ |- _ =>
      exists R, mb, M; split; [exact Hms|];
      split; [the_DI|]; split; [the_AF|]; split; [frame_agree|];
      split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.FRMSL; repeat split; frame_cells|];
      split; [unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_1.SPLL; repeat split; frame_cells|];
      EXTRA; REGS HR Hfr
    end
  end.

(* the state and the pending buffer lie on one side of the image *)
Lemma img_SL : S + 5968 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI <= S.
Proof.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _).
  apply img_apartL; [| lia]. intros x Hx Hi.
  exact (zrh_img _ _ _ _ _ _ _ HL x ltac:(unfold ZRF; cbn [in_franges]; right; left; unfold ds6_SIZE; lia) Hi).
Qed.
Lemma img_PBL : PB + PBL <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI <= PB.
Proof.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HPB & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  apply img_apartL; [| lia]. intros x Hx Hi.
  exact (zrh_img _ _ _ _ _ _ _ HL x
           ltac:(unfold ZRF; cbn [in_franges]; right; right; right; right; right; left; lia) Hi).
Qed.

(* a separation goal against the image or its shadow: the state's and the pending buffer's sides of the image, and
   their amem ranges against the shadow *)
Local Ltac img_sep :=
  lazymatch goal with
  | |- _ \/ _ =>
      pose proof img_SL as IS; pose proof img_PBL as IP;
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _ & _ & _ & AS5 & _);
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DKBase6a.IMG6A_HI, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE in IS, IP, AS1, AS5;
      change (2 ^ 3) with 8 in *; change (2 ^ 2) with 4 in *; Z.div_mod_to_equations; lia
  end.

(* a read of one of the two .got slots *)
Local Ltac got_rd :=
  lazymatch goal with |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn ?sg ?m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) 8 = Some bs /\ bytes_le_to_Z bs = ?v =>
    match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell sg m ?a0 8 _ |- _ =>
      replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a0) by (f_equal; lia);
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_read_at sg m a0 8 _ v H); rewrite Z.mod_small by (cbn; lia); reflexivity
    end
  end.

(* a read of a code table's byte at index i, by its cells fact C (the hook's cells_range_auto has no table bound) *)
Local Ltac tab_rd C i :=
  lazymatch goal with |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn ?sg ?m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) 1 = Some bs /\ bytes_le_to_Z bs = ?v =>
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.bytes_read_at sg m _ _ _ i a v C);
      [ lia | first [ pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreesTab.length_code_bound i); lia | pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.TreesTab.dist_code_bound i); lia ]
      | lia | first [ reflexivity | assumption | symmetry; assumption ] ]
  end.

(* a 2-byte tree count read (stride 4: the hook reads strides 1 and 2 only), by its cell fact CF *)
Local Ltac tr_rd CF :=
  lazymatch goal with |- exists bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn ?sg ?m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = ?v =>
    lazymatch type of CF with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell _ _ ?a0 _ _ =>
      replace (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a) with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw a0) by (f_equal; change (2 ^ 2) with 4 in *; lia);
      (* no cbn here: it would unfold a table inside the index *)
      eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_read_at sg m a0 2 _ v CF); rewrite Z.mod_small by (change (8 * Z.of_nat 2) with 16; lia);
      reflexivity
    end
  end.

(* a closer for a run's side goals only, never the main goal (the one with the run's regs_ok): a failing lia on the
   main goal searches the whole open_m context *)
Local Ltac side_only tac := lazymatch goal with _ : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.regs_ok _ _ _ |- _ => idtac | |- _ => tac end.


(** * The heap of lz_contract6aF r2 (DSlA6a_22's), the model's flush_block safety, the callees *)
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
Variable AHEAPa : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate -> list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate) (LB : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock) (CI : list (Z * Z)).
Hypothesis HFRAME : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameHeapA.aheap_frame_a AHEAPa CI.
Hypothesis HATOP : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 + K <= sp.
Hypothesis HLIVE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflBlkApiF6a.lz_live LB S p zp ds.
Hypothesis TFBITS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TrSmallApiF6a.tr_flush_bits_run6aF.
Hypothesis AMEMCPY : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeFk6a.asan_memcpy_run6aFk.

Local Abbreviation LINV := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_22.LINV ROM mem S p zp ds flush ra sp RNG AHEAPa L st LB).
Local Abbreviation FKEEP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_22.FKEEP sp).
Local Abbreviation KEEP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_22.KEEP.
Local Abbreviation linv_step1 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_22.linv_step1 ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                    HFRAME HATOP HLIVE).
Local Abbreviation linv_step := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_22.linv_step ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                   HFRAME HATOP HLIVE).
Local Abbreviation FKEEP_all := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_22.FKEEP_all ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                   HFRAME HATOP HLIVE).
Local Abbreviation SPLL_keep2 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_22.SPLL_keep2 ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                    HFRAME HATOP HLIVE).
Local Abbreviation FRMSL_keep2 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_22.FRMSL_keep2 ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                     HFRAME HATOP HLIVE).
Local Abbreviation KEEP_via := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DSlA6a_22.KEEP_via ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                  HFRAME HATOP HLIVE).
Local Notation olenX X := (Z.of_nat (length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_out_rev (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X)))).

(** * _tr_flush_block at deflate_slow's frame, in the DI form at an anchor: the anchor and the DI base move onto
    build_tree's fake frame (DflA6a_9's re-anchor), the loop state carries. A Section hypothesis here; a shared
    wrapper discharges it from TreesApiF6a.tr_flush_block_run6aF. *)
Variable FBSAFE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state -> option Z -> Z -> Z -> Prop.
Definition FBDI : Prop :=
  forall mem0 m1 m X regs0 regs (ra' : word) (buf : option Z) (bufp len last : Z),
    LINV mem0 m1 m X regs0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok ra' ->
    FBSAFE X buf len last -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.SendModel.BINV PBL X -> 0 <= last <= 1 -> 0 <= len < 2 ^ 32 ->
    (forall j, 0 <= j < 2 * ws -> 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_window X) j < 256) ->
    match buf with
    | None => bufp = 0
    | Some off => bufp = W + off /\ 0 <= off < 2 ^ 32 /\ (len <> 0 -> off + len <= 2 * ws)
    end ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bufp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 13 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw last ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = ra' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A ->
    exists R mem0' m1' m',
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f__tr_flush_block) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ra' m' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ LINV mem0' m1' m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.tr_flush_block X buf len last) regs0
      /\ (forall a (w : nat) v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a w v -> SP <= a -> a + Z.of_nat w <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m' a w v)
      /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_CLOB6a = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).

(** * Small facts *)
Lemma emit_lenL : forall st0 l, length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_out_rev (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_emit st0 l)) = (length l + length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_out_rev st0))%nat.
Proof. intros st0 l. unfold cs_emit. cbn. rewrite List.rev_append_rev, length_app, length_rev. reflexivity. Qed.

(* flush_pending only grows the output (       's DStA6a_E.fp_out_monoA) *)
Lemma fp_out_monoL : forall s, (length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_out_rev (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s)) <= length (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_out_rev (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.flush_pending s))))%nat.
Proof.
  intros s. unfold flush_pending. cbv zeta.
  assert (E : ds_strm (tr_flush_bits s) = ds_strm s)
    by (pose proof (DeflSlow6_1_free.tr_flush_bits_nobits s) as N; unfold DeflSlow6_1_free.ds_nobits in N; congruence).
  destruct (_ =? 0); [rewrite E; lia|].
  destruct (_ =? 0); dsred; cbn [cs_out_rev cset_avail_out cset_total_out]; rewrite emit_lenL, E; lia.
Qed.

Lemma tfb_strmL : forall s, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Trees.tr_flush_bits s) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm s.
Proof.
  intros s. pose proof (DeflSlow6_1_free.tr_flush_bits_nobits s) as N. unfold DeflSlow6_1_free.ds_nobits in N.
  congruence.
Qed.

(* a change outside the frame keeps its cells *)
Lemma fkeep_agree : forall F m M, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out F m M -> (forall x, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges F x -> ~ (sp - 368 <= x < sp)) ->
  forall a (w : nat) v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs m a w v -> sp - 368 <= a -> a + Z.of_nat w <= sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M a w v.
Proof.
  intros F m M Hag HFo a w v Hc Ha1 Ha2.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold_frame6.
  apply (cell_agree_out s6a_segs F m M a w v Hag); [| lia | lia | exact Hc].
  intros x Hx Hin. exact (HFo x Hin ltac:(lia)).
Qed.

(* DI on pointwise-equal memories (FlushPendF6a.DI_ext6a at an anchor) *)
Lemma DI_extL : forall mem0 m1 M M' X, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.DKHA ROM mem0 S p zp ds flush ra sp K FR ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI ROM mem0 S p zp ds sp K FR m1 M X -> (forall x, M' x = M x) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI ROM mem0 S p zp ds sp K FR m1 M' X.
Proof.
  intros mem0 m1 M M' X HA0 HDI E.
  apply (DI_agree6a ROM mem0 S p zp ds flush ra sp K FR HA0 m1 M M' X [] HDI).
  - intros x _. exact (E x).
  - intros x [].
  - intros x [].
  - intros x Hx. rewrite E. exact Hx.
Qed.

Local Ltac apartH HH0 i j H :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH0 i j ltac:(lia) ltac:(lia)) as H;
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.apart, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DeflBlkApi6_free.zr_regions in H; cbn [nth fst snd] in H; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S.DS6.ds6_SIZE, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.ZSLayout.zsl_SIZE in H.

(** * flush_pending at deflate_slow's frame, in the DI form at an anchor. Both image: the both code CALLS
    flush_pending; its contract is the laid FlushPendF6a.call_fpA (DI on the same base, AF, the callee-saved
    registers). di_fkeepL and fp_linvL are       's (Both/D6A/DFsA6a_31.v) on deflate_slow's names. The ASan
    template's fp_copy_tailL (the inline copy half after __asan_memcpy) has no both code and is not carried. *)
(* two DI facts at one anchor on ONE base: the frame's cells are kept (each memory agrees with the base outside
   GDo, and GDo's stack range ends below the frame) *)
Lemma di_fkeepL : forall mem0 m1 m X M X',
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKitA6a.DKHA ROM mem0 S p zp ds flush ra sp K FR ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI ROM mem0 S p zp ds sp K FR m1 m X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI ROM mem0 S p zp ds sp K FR m1 M X' ->
  FKEEP m M.
Proof.
  ltac2:(KReplay.run1z (kr_t_DSlA6a_23 ()) [] "#+t9p%1p%2p%3p%4p%5p%6p%7p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1S1;pB1!t:$<Q!s%$g002]S1=!s4$=g004Cp,3ROMf5p,1Sp,1pp,2zpp,2dsp,5flushp,2rap,2spg005`S1>g007BS1?O;g008aS1@!sl&6!sl72spQ1>Q1?f5f4f3O<Q!sV+7!sVA6f3f2O<g00:9S1Ag00:WS1BQ!s1$;6S1Cg00<>S1Df9f2f1f0O5g00=YS1Eg00>5S1F!u/'>RS1G!v}2?0S1HQ!s%&2Q!w1'IO1S1JO1S1KO1S1LO1!s$%S1MO2S1Nf3O2Q!t0$?US1Of4g00@2S1Pf3O1O2!t@$O2g00@RS1QQ1EQ1Of5Q1Pf4O1O2S1RQ1OQ1NQ!t_1!tT$!xU$SO1S1T!tC'UO1O2O2Q1Qg00@lS1V!sy%!sh4!u;%!u4$W!u&'O1O2f5!t~$Q!tF<!se+!uw&XO1S1Y!si/!tO&Q!tJ?YO1S1Z!tEK!w;%!t8$[!t85E!tx=H!tx/\O1S1]!sb%S1^!tG,!s$%f8!z&,?!z&A>f=f<O<Q1Vg00AGS1_Q1D!vH=!tZ/!s%/!uv,!tb&`!s71!s;%a!t#:!sy%`O1S1b!s\5c!t]=!sT6dg00BN!uk=O6S1ef@!sG'g00CfS1fg00DCS1g!sR$O1!tA$!zS$hO2S1if>f=O;!vD%EhS1j!v|&@!v|A?f>g00G@S1kf=O1g00H`S1l!s2&J>S1m!s2&K\S1nf=O1O?!t4%M:S1o!~Q%MTS1pf=O1Q!t6$dsO1O3!zR$!sG&O4S1q!sG%q!sG-oQ1AQ1g!s?%!uP'O3!z''CQ1Df=f8f7f6O5f0Q!xj&aQ1cQ1dQ1efB!uU'Q1if@f?!uy$Q!ut+C!utABfAQ1kf@O1Q1l!s,%m!s,%nf@!u`&!tt'p!s?%!uV6Q1q!sB%!uQ7@!uQ9!tr-D!trACfBQ1kfA!tr%!s,$m!s,%nfA!tr4A!tr>A!tr;A!tr5!wC&Af<f;f:!wC%!u#'F!u#AEfDQ1kfC!u#%!s,$m!s,%nfC!yU,PWS1rQ1DfEg00Q`S1sp,1pO!{?%3!z1$RnS1tg00SMS1u!s8$SlS1v!u+$kfDO1O2g00UDS1w!s:/O7!um$!t'+V\S1x!t'-!#9G+yQ1t!s%$u!s6%zQ!t+&l!sp%Q!t#&l!t#9WhS1{!t#'yQ!se,m!se1m!se-g00Y4S1|!sj'ZES1}!sj%!vm&1SQ1n!sX$6!sV%[QS1~!sV$!sH$!sD'4!sD%\`S20!sA23!sA%^CS21!w{&G!w{AFfE!sc'<g00__S22!sK$!vt&!uz&!uB&!sQ'!#7v'!{;+!zF'E!zF>E!zF;E!zF<Ef@f?f>O5!#An$f0!wL&GQ!yM3!x='!wQ'kfF!wQ/!s5&!x8/HQ!y4,!x3/lfG!xr1G!s`6!xm:!s`0m!s`0|!s`&!xc7G!xc&Q!x^%H!xC+G!x^&Q20!s<2!vy$!xT+J!xTAIfH!s^'<Q!xO-G!xO%!s,$!t|$!sL'!xO5!uo$I!vQ<H!vQ1H!vQ3I!vQ<!s`0m!s`0|!s`&!vQ7H!vQ1I!v;+H!vQ-!s<1!vQ1K!vQAJfI!s^'!vQ0H!vQ%!s,$!t|$!sL'5!{x:I!{x>I!{x;I!{x<IfDfCfB!{x4K!wa<J!wa1J!wa3L!wa<K!wa1K!wa3L!wa9K!wa1L!wK+K!wa-!s<1!wa1N!waAMfL!s^'!wa0K!wa%!s,$!t|$!sL'5!{27M!um<L!um1L!um3M!um9L!um1M!uW+L!um-!s<1!um1O!umANfM!s^'!um0L!um%!s,$!t|$!sL'5!zN8M!zN>M!zN;M!zN<MfHfGfF!zN4O!v}<N!v}1N!v}3P!v}9O!v}1P!vg+O!v}-!s<1!v}1R!v}AQfP!s^'!v}0O!v}%!s,$m!s,%!sL%!v}1!u1$Q!u19P!u11Q!ts+P!u1-!s<1!u11S!u1ARfQ!s^'!u10P!u1%!s,$m!s,%!sL%5!y-6Q!y->Q!y-;Q!y-<QfLfKfJ!y-/!vA$S!vA9R!vA1T!v'+S!vA-!s<1!vA1V!vAAUfT!s^'!vA0S!vA%!s,$m!s,%!sL%!vA/!ta$U!tK+T!ta-!s<1!ta1W!taAVfU!s^'!ta0T!ta%!s,$m!s,%!sL%5!wz4U!wz>U!wz;U!wz<UfPfOfN!wz/!uq$W!u[+V!uq-X!s<+W!uq4Z!uqAYfX!s^'!uq0W!uq%!s,$m!s,%!sL%!uq+20fY!tF+X!tF4[!tFAZfY!s^'!tF0X!tF%!s,$m!s,%!sL%5!w72Y!w7>Y!w7;Y!w7<YfTfSfR!w7-20f[!uV+Z!uV4^!uVA]f\Q1nf[!uV3[!uV%!s,$m!s,%!sL%!uV&!t-+_!t-A^f]Q1nf\!t-3\!t-%!s,$m!s,%!sL%5!v\0]!v\>]!v\;]!v\<]fXfWfV!v\/!u>'a!u>A`f_Q1nf^!u>$1Vg00a8S23f`O1Q1V!sj&!s3%g00bVS24g00ccS25!t#@Q1nf_O1O8faf`!uW$g00e<S26f`Q!#d%%Q1>O2S27Q1>O3Q19g00fFS28!uh$;fcf0O1g00f_S29Q1:O1S2:O3O1Q!sI+bf1O1Q!s<%!uq%i201xpB1120!#4e%!wc-!u>$l!s,%m!s,%nf`!wc4a!wc>a!wc;a!wc<af\f[fZ!wc'!wi,3fb!w+/c!s3$Q24Q!vzFb!vz$dfc!{}&6fcQ!vh,!v@,ff0!v@+!s<,e!vV4!vQ0!ta+d!taOc!ta$efd!ta+d!ta8g!ta8f!ta>!x2/!ta$l!s,%m!s,%nfd!x24e!x2>e!x2;e!x2<ef`f_f^!x23!vE&f!vEOf!vE$hfg!vE+g!vE8j!vE8i!vE?!tRLg!tR$ifh!tR+h!tR8k!tR8j!tR<!wo/h!wo%!s,$m!s,%nfh!wo4i!wo>i!wo;i!wo<ifdfcfb!|{5!v6Hi!v6$kfj!v6+k!v68n!v68m!v6Hk!v6%!s,$m!s,%nfk!v64l!v6>l!v6;l!v65S2;fh!#n%+p!#8]@oflfkO<!t<$!#h83q!sb'Q1ifmfl!#h81q!t%ApfmQ1k!tq%l!s,%m!s,%nflO1O?Q2;!x5+nfi!|1$!#ii8s!tW/ofn!tW2t!tWAsfpQ1kfo!tW%!s,$m!s,%nfo!#gu3o!wN>o!wN;oO!#iiBu!trAtfqQ1kfp!tr%!s,$m!s,%nfp!tr4p!tr>p!tr;pO!|R;rfm!xu$!#ii/w!u#Avf!{C$r!u#%!s,$m!s,%nfr!u#+rQ1Dft!#c8Es!#Rx-!s5&!#ZH-t!#[&;!s`0l!s`8!#T<9!s`0m!s`0|!s`&!#Nn6s!#Nn0t!#F2's!#J@,!s<1!#FH0x!vxAwft!s^'!#E@/s!w1%!s,$!t|$!sL'!#ha<t!y>>t!y>;t!y><vfqfpfo!#X?3v!xOFu!xO1u!wm3w!xO<v!xO1v!s`6!xO:!s`0m!s`0|!s`&!xO7v!xO1w!x9+v!xO-!s<1!xO1{!xOAzfw!s^'!xO0v!xO%!s,$!t|$!sL'!#ha9x!vQ<w!vQ1w!vQ3x!vQ<!s`0m!s`0|!s`&!vQ7w!vQ1x!v;+w!vQ-!s<1!vQ1|!vQA{fx!s^'!vQ0w!vQ%!s,$!t|$!sL'!#ha:x!{x>x!{x;x!{x<zfuftfs!{x4z!wa<y!wa1y!wa3{!wa<z!wa1z!wa3{!wa9z!wa1{!wK+z!wa-!s<1!wa0p+01!$&0A~f{!sa'!wd0z!wd%!s,$!u#$!sL'!#hd7|!up<{!up1{!up3|!up9{!up1|!uZ+{!up-!s<1!up4A!up@!v:$f|!sd'!us0{!us%!s,$!u&$!sL'!#hj8|!zW>|!zW;|!zW<~fyfxfw!zW4~!w'<}!w'1}!w'2!ua$!w-9~!w-0!yF&!vs&~!w1,!s?5!w44D!w4DC!tV&!sg%!w70~!w7%!s,$m!s,%!sL%!#h|4!xH$!uC8!t,$!uF4A!u,'!sE'!uI-!sB4!uL4E!uLD!t_'!sj+!uO/!s:&Q1l!s0+m!s0+!sX+!#iN5!s{$!ym=!sE+!yp6!sB+!ys7p+01Cf}f|f{!#iZ2!sA$!vw<B!vw4D!v[/C!vw1!sB4!vw4H!vwDG!so$!sj-!vw3C!vw+C!vw+C!vw+CO!#j+4p!x@%!ti,D!u,1!sB4!u,4I!u,DH!so$!sj-!u,3D!u,+D!u,+D!u,+DO!#jP5!sy$!x|AE!x|>E!x|?!w,$Bp!{t$!zN$!#je1!sJ%!v6-F!vR1H!sB/G!vR7L!vRDK!so$!sj-!vR3G!vR+G!vR+G!vR+G!vR/!td%I!td/H!td7M!tdDL!so$!sj-!td3H!td+H!td+H!td+HO!#kO3!sw$!x6AI!x6>I!x6?!vb$Fp!{+$!y^$!#kd-!sG%!v1-J!v17P!v1DOp+01L!sj&K!v16K!v1+K!v1+K!v1+KO!#l&3p+01Q!tFDPp+01M!sl&L!tF6L!tF+L!tF+L!tF+L!#ZP2!su$!wOAM!wO>M!wO?!vB$Jp!zC$!xu$!#lW4p+0!ug$!ukAR!st$!u9&N!#lc%Q23p+01PO!#h[+!s6,!#^xH!s}$O1O8!tU%!sd$!xz%6!s3$!#_+6p+01U!#_/6!tw$!#hp@!wp1P!wp+P!wp+P!wp+P!wp7Q!wpAQ!wp>Q!wp?!ur$Np!~k$!y<$!#ld4!uU$!w22S!w2RR!w2'V!sd%!w2-S!w2;X!w2;U!#l|Hp+01T!tvRS!tv'W!sd%!tv-T!tv;Y!tv;V!#m9H!tv+l!s0+m!s0+n!s0&!y$5U!y$AU!y$>U!y$?!up$!}-$Qp!zL$!#mZ7!uV$!v{RV!v{'Z!t6$!v{/W!v{;\!v{;Y!#mof!tV%!td&[p+01X!td/X!td;]!td;Z!#jqF!t6%!x_'X!x_+X!x_+X!x_7Y!x_AY!x_>Y!x_?!un$!}N$Up!z'$!#nJW!t5&!vi%]!v&$!vi/[!vi;`!vi;]!viK[!vi+[!vi+[!vi+[!vi7\!viA\!vi>\!vi5fb!t`2_!t`+_!t`+_!t`+_!t`2!#bA%!v'$!#Q{$fQ1y!tn-2S2<!ts0!#Z'%!sX-!uB8!#Ry%!sM-q!sM2g00gAS2=g00hUS2>!tp&`O!wA$!s5$!sW&1S2?!t'0OQ1Pg00j4S2@!$[8$jTS2A!sh/O2O1S2Bg00l5S2C!sA/S2DO2!sk%Q!sf$Q!sa%!t<'O2S2EO1S2FQ!s_%!tU,GO2S2H!tZ&Eg00mXS2IQ!sw%EQ2FQ2BO!#Z>'!{O/`p!{T'Zp!zl$5f0!wK6b!vJ$!w9=c!w9Ic!w99Q2=Q!w/+c!w/%!vx5!v30!sO'!vn%JQ!vi+!s<$S2KO2Q!v0,Q2IQ!s9$!v'&J!v'1!uH7d!uHId!uHFd!uHKd!uH,L!uH,!s<$S2M!uH5M!uH,L!xK7dp+01_p+01^p+01]!xK5!ua$f!uaIg!uaFg!uaKg!ua,N!ua,!s<$S2O!ua5O!ua,N!x%>!tw$h!twFh!twKh!tw,P!tw,!s<$S2Q!tw5Q!tw,P!wX5hp+01cp+01bp+01a!wX5!u8$j!u8Fk!u8Kk!u8,R!u8,!s<$S2S!u85S!u8,R!w/2!tN/l!tNKl!tN,T!tN,!s<$S2U!tN5U!tN,T!v^3!zn$gp+01fp+01e!v^'!tg/n!tgKo!tg,V!tg,!s<$S2W!tg5W!tg,V!z>4!t/620!t/,X!t/+!s<%S2Y!t/5Y!t/,X!un0!#TX$k!y1$p+01i!yN/!tH72!tH'!tE,!s9&!tB3!sE'3!sE&!tN%!sx5!sF&!s&$2!sf64!sfB4!sf,!uM,4!w7$!w{$p+01m!uM%!t#16!t#B7!w',ZO2S2[fJ!#?a026!#?a&!s0%m!s0+!t-+!#?a8!t%$!#;<=!sF&!#67B!sM'!~+?!u<%!zs52Z!v#,!sI$S2\!x25!s9$[O!#8P429!w+'23p!xr$!#=u729!u_B:!u_I:!u_F:!}TJ!sO%!xF%]!u{,!s<$S2^!u{5^!|K,]!v%,O!#=u82;!uHI;!uHF;!uHK;!uH,_!uH,!s<$S2`!uH5`!uH,_!xK7=p+028p+027p!{/$!#=u72=!uaI>!uaF>!uaK>!ua,a!ua,!s<$S2b!ua5b!ua,a!x%>!tw$?!twF?!twK?!tw,c!tw,!s<$S2d!tw5d!tw,c!wX5Ap+02<!xD$p!zk$!#=u72A!u8FB!u8KB!u8,e!u8,!s<$S2f!u85f!u8,e!w/2!tN/C!tNKC!tN,g!tN,!s<$S2h!tN5h!tN,g!v^3Ep+02@!wH$p!yF$!#=u42E!tgKF!tg,i!tg,!s<$S2j!tg5j!tg,i!z>4!t/7G!t/,k!t/,!s<$S2l!t/5l!t/,k!un1Ip+02!s0$C!x'%!#=uAIO!#=u3!s9&!#=u:JO!#<4@!sF&O!#=u:K!sfBKO!#=u5Mp+02H!v3$!wA%!#=u5M!t#BN!t#,g00n6!#_Q'2T!#Yu6!%=j2!#jU'2NO<g00oR!sgXO;g010m!sb,U!sbMf0!$Gs%!vs$1>!sA$!uh$!s0$g012OS2mQ1yQ1G!%6j,\O1S2n!yd%oO1S2pO2S2qO2S2rO2S2s!s{,2Ip,1SO2S2t!t2$Op,1S!%<n6!s+%!%>1'!s$'S2uO2S2vQ!t,%wO2S2x!t,%g012lS2yQ2I!$=i'!wu%1O!$=z+2<O2S2z!sf$O2S2{!tj/!$5O'!s^,x!s^0|!s^+}!s^1{!s^3!$-g'!#[U$!#6@'!sc$~!sm'30!sm/g013HS31!sr2!s7'Q1iO2S32!sc+3!tR1!$%/%O2S34!tU'!s:&!w$$^O1S35O2S36!v]%37O2S38!tQ24[S39!yC$!tR/!s8'Q2HO!tP,:!s_/5gS3;!s_,2y!s_$!s8'!#9N%2?!}n$!sg'<O2S3=O2S3>O2S3?O2S3@O2S3AO2S3BO2S3C!~E%2sQ3C!}h,S!|8$!}r+L!}h$!sJ&VQ2xQ3B!sS,Wp+02Rp+02Qp+02P!sS%!sJ%VQ2{Q3A!sS,[p+02V!|I%+02T!sS%!sJ%VQ2}Q3@!sS,_p+02Zp+02Yp+02X!sS%!sJ%VQ30Q3?!sS,cp+02^p+02]p+02\!sS$!sJ&VQ33Q3>!sS,gp+02bp+02ap+02`!sS%!sJ%VQ38Q3=!sS,kp+02fp+02ep+02d!sS%!sJ%VQ3:Q3<!sS,op+02jp+02ip+02h!sS%:Q3<g0172S3D!#3D'36!#3DMQQ1u!$Gb&g018PS3Eg018lS3Fg019HS3Gg01:3S3H!sQ-!yA%2I!$HM&O2S3Ig01:KS3JQ1BQ1AQ3HQ1PQ2yg01;0S3KQ1u!z2%;RS3L!yn$IO2S3M!$I2+!$IB%!sD%!t%-NO<g01;lS3Og01<LS3P!t}$=8S3QQ!s3'XS3RQ1A!s3$>6S3S!s3+TS3Tg01?8S3U!s;'?cS3Vg01@BS3WQ3Wg01@bS3Xg01ABS3YQ1Ag01AmS3Z!tz,[g01BPS3\Q!s<%!tr-]O4g01C7S3^O7g01CWQ!t;&Q3XO2S3_g01D9f0f2Q3Lg01DkS3`g01EKS3aO2Q1oQ!s6%kf0f2O2Q3aO3dg01FW!tO%f1O3O4S3bi214__ffpB2121i228__varmap!s8$2i235__wit!s5$3Q3If0i247__arith!s<$4O4i257liafas!sO%5Q3EQ3FQ3G!x&$!w['t!s%7zO1S3cO1S3dO1S3eO1S3fO1S3gO1S3hO1S3i!#3V%!$N_&GQ1SO1S3jO2S3kQ!y>4Q3K!xx5NQ3iQ3j!y%&!sb%lO<Q3O!xe$Q!xm&Q!xh&Q!xc&Q3T!wD,VQ!xO$Q3XQ!xE$Q3]Q!x0+!sy%mO4Q3^O7Q3_Q3b!vv%!vj%!va'kf0!vV'!vK%O@g01G6S3ng01HCS3og01H_!y+$AO2S3pQ1ug01I?Q1>!}H%2sp!}M1O6S3qg01JX!s]%Q2IQ2IO4S3rO4S3sQ3oQ3p!v4+3qQ3rO4O2Q!~M/7!~MNR!}z$z!xW1uQ1z!~/,yO2S3t!we:uQ2IQ3MQ1zQ1y!}^'!sX$u!w[d[!w[,!sy%v!w[Dt!w[3!uO1zQ!zC+y!xW&w!uO:!uF%u!z+'!yyev!uD$!ynEw!yn5Q3nQ!xj,z!xe:8!xeNSQ1uQ3c!xe33c!#7n/!%Up'3xO2S3y!xrB3cQ3x!}O'!sX$z!xro!sy%{!v_Dy!xr@3c!xr+3x!xr&|!uO9!uF&z!xrm{!xrJ|!xrB3c!xr:9!xrNT!x`$d!xr4d!xr,hO2S3}!xeCdQ1h!~Y'!sX$~!~YphO2S40!vRD}!xeAd!~Y,h!xe%41!xe:!uF%~!xel40!xeI41!xeCd!xe::!xeNU!xS$e!xe4e!~Y0IO1S42O2S43!xmCeQ42!xm&!sX%4!xmo!sy%5!vZD3!xmAe!xm+42!xm&6!xm:!uF$44!xmm5!xmJ6!xmCe!xm:;!xmNV!x[$f!xm4f!xm0XO1S47O2S48!xmCfQ47!xm'!sX$9!xmp!sy$:!vZD8!xmAf!xm,7!xm&;!xm:!uF$49!xmm:!xmJ;!xmCf!xm:<!xmNW!x[$g!xm4g!xm0\O1S4<O2S4=!xmCgQ4<!xm'!sX$>!xmp!sy$?!vZD=!xmAg!xm,<!xm&@!xm:!uF$4>!xmm?!xmJ@!xmCg!xm,g01K8S4AQ3p!$=nH3:O1O8!sRJ8O1O8O3!uf$pO1!$>,$g01KUS4Bf1g01LcS4CQ18f!$I#$1g01MMS4D!$>6$3?f1O1Q1;Q1!$>H%3=f2O1f0O3i261opB0126Q!sV:f0p+03@f2O1O3!sQ&3L!sQ/O2!{]$f1O1p!$Nw$Q4B!uSJ;!v#$!u4%1O2S4EO2S4F!uM$MkS4GQ4GQ1AQ1VQ4BQ!w%$f2f1O3f0O2Q1QQ4Bf3!s`%HQ4B!sB$2O2S4I!$@p$S4J!sL&2!sX$4Bf1!vE%!sv,3f2O!sj&K!s\'LQ4I!sH,4f3O3f2O2!sE%g01O6!%}&%3S4Mf0n20010!s#$12!s-%0!vJ$0i271G!s1$7i281F!s1$8S4NQ!uR+4L!$Bf$!s+$7!s+$8S4Of0!vbJ?O1O8S4P!sUJ=!sU%Q!w<&3O2S4Rg01PZ!ug$PQ4RO2S4S!s4$Q!s4&T!#X'$i291H!{v$9O1i2:3Hin!uH$:Q28Q4FO1eO2O6p+03>!x~&2C!x~%4QQ!xK%Uf1Q4NQ!uW$4P!t1%g01Q4Q4SQ!t7'!t2'!t'-U!t'&i2;2Hx!s?$;!w&%Q24!zd%<!|j%3S4VeQ4Vg01QNQ1Df1!un$!z-$p+03!tn$5p+034f0!yt&1Ep+037!y;$2yf0Q1O!s7$Q1P!sY$!#h5$O2Q4HQ!zT0JQ4LQ4K!y|&4f!yq%!yk$!yG+Q4Mf1!y:=!y5%!y0%!y,-J!y,5!y&AOQ1M!s+$!#li$!$+a$4W!#ly32Q1U!#lo/4X!|C%YQ!$^N&3@!y<%Z!t>>!sU/>!sU%[!}C$4!v'%Q4Zf3!|w&[f!$M:%Q!&&H,!%I;%4YO2S4\f4!wA%4Q1OQ4\Q1F!t0%O2S4]O2S4^!ts%_!sh+p,1S!s\,2v!sF%`!t0-!#n`%!sK-z!sK%a!sK-x!sK4|!sK%b!sK-{!sK4~!sK%c!sK,!#mk&!sK,3!xs$S4d!sp-}!sK46!sK%e!sp-!#m1&f4O2S4f!v6+!#mJ+!#v'33A!#v'+S4gO2O2g01R`S4hO2!s$1!wf$!vf$!vL%!v,%!uf%!uG%!u$%!ta+!tPJ!$&-'!t5&!tH64hf0!u^,4\f5!u}%5Q!xN'i!xN1!sF+!xN'j!xN6!sK,!xN&k!xN6!sK,!xN&l!xN6!sK,!xN&m!xN6!sK+!xN'n!xN6!sK,!xN&o!xN75O2S4p!sO%!v|BB!xN/q!w#;!vz/6!tQ%6!vz+r!vz1!sF+!vz's!vz6!sK,!vz&t!vz6!sK,!vz&u!vz6!sK,!vz&v!vz6!sK+!vz'w!vz6!sK,!vz&x!vz76O2S4y!sO%!vzBC!vz/z!vz8!zy&!vz'7!tQ%7!vz&g01S=S4{p,2r!%T6%1E!#6x6!s%YH!s%:!sA>HQ2oO!#~%1O1S4|!s;5!s$Sg01TPS4}!uc&!#zp$!s5+!ul~!ul&HQ!u<g!yP%~g01U[S50!y%3!$2`%S51O1S5!$,z$IQ1PQ!s7%3O2S54Q50Q2EO1S55!sG&2FO2S56Q52Q!sE$!}p&!se+!~$'2g01V@Q1yQ2pO2S57Q3t!si'p!yr$!s1$q!#?&&!#Ep%58!sp'yO2S59Q3Fg01Vh!so%f!#Hr$000i2<2HapB012<S5:Q!sP$!t-'!s{/!sF$;p-0!s%%Q!#oO$1Ag01WLS5<Q3Pg01WlS5=g01XXS5>!sD%YAS5?!sR$zO2S5@Q!s?$Q!s:&!#y~&S5!s9+uO2S5BO3O3g01YjS5CO2!#O4&O3S5DQ!#x{+ZVS5E!t6%[4S5FQ1Af1O2f3Q!s=$!#O[&f2!s62!sF'!sX%!wj$Gf3!sE'O4!s$%Q!#yr+[RS5H!#P?6g01\6S5I!sB;ZS5J!sB7f5O6!#Q:?g01]>S5K!v2$KO2S5LQ3\g01]aS5M!sG%^DS5N!u>$!sM%!&6,%2S5OQ!sJ$!#ed&MO2S5P!s:04WO2!s1'XO2O3O3S5QO3S5RQ!s{&QQ5PO3O3!#Rd%O7Q29Q3WO1Q!v&9Q!u}9!#Sq@!u1&H!u1+Sg01^gS5TQ5L!tH&S5UQ!ve:6O6S5V!tiE!tRA!uf%O!uf$Q5TQ5S!tH+W!t$,!tP97O6S5XO8S5YO8O8!#V&:i2=4__x!#Kq$=i2>4__x2!s4$>i2?4__x!#S>$?i2@4__p!sP%@i2A4__p!sP%Ai2B4__p!sP%B!}E5Q1Vf3Q2yf!$fc$Ff0Q4YO2Q4!$Ku%!#9g$f2f3!&J{,Ff2!y9$!s;$8!#3N-!~]-=!s+$>!s+$?!s+$@!s+$A!s+$Bf0Q4hQ2yf@!#M%%G!#4s%!&7k$!#8I$\f@O2f@!sE$p,2spf8f?!#<F$9!#Y=$i2C7__sat08!s7$Ci2D!s7&!sH%Di2E5cstr!vu%Ei2F!s5$!w2%Fi2G!s5$!#Z4$Gi2H4cstr!s4$!#QH%!#P:$f0O1S5Z!#@w0!#=C'!#@w%5[!#@w5!sK,!#@w$5\!#@w5!sK,!#@w$5]!#@w5!sK,!#@w$5^!#@w5!sK+!#@w%5_!#@w5!sK,!#@w$5`!#@w67O2S5a!sO%!#@wAD!#;@%!}H$bO!#@w7!vY08!tP%8!vY+c!vY6!sK,!vY&d!vY6!sK,!vY&e!vY6!sK,!vY&f!vY6!sK+!vY'g!vY6!sK,!vY&h!vY78O2S5i!sO%!vYBE!vY/j!vY6!#DP,!vY$9!tP%9!vY&Q!#DL+4~Q!#?W4H!#?W&kO1S5lQ!#?W+!s7$mO2S5nQ55Q56Q5lQ5n!#?D%D!#?D1!&Fv$57Q58Q5:Q5;!#3N0!s%$5<Q3PQ5=!#=K/3eO2S5o!s:1dO2S5p!s:'@Q5BO3S5qO3O3Q5CO2!sq:fO2S5r!s:1cO2S5s!sq-AO3!sn,!#>H'O3S5t!#f]'!#=f%!s+%Gf!#fn'O4S5uf5!#>N9!#>>$4O2S5v!sK+!s;%5O2S5wf5!so/x!#>V0!#;MuJO2S5yQ!#;C-!s^BLQ3\!#=o%5y!#=g%2uO2O3S5z!#=Pb5U!tLNS!u;'!vn${O3S5|!tO+S5}!tRBg01_NS5~!vZV!tN%RQ5QO3S60!v]$y!v]Iz!sS$R!vGL!stA|!st$O!#>{&61!su,YO8S62O8!#>b>!#>Z$!#>R$!#>J&I4__x4!s4$Ii2J4__x5!s4$J!#>^$!}l6!#=z$3!{>$63Q!#Z1%f3!y-%!#>D-!#V{'1O!#>R$S64O2O2S65Q1!&eM%!#>^$4YO2S66!s-&7!|,$68!sH%f5!t$$Q66!t'%!s:$4!sI%9!s|%:!s<$Ff4!#Eb$6;!sD%<f:!#K}/6=!#?dKI!s+$!#d'$@f0Q4h!&\P$!#54%HO1p+03I!#?M&AfKp+03D!#7H$;!#?T$!#?I$!#?>$!#?5$!#?+$!#>{$!#>s96>!#:x5!#7j+!#:x$6?!#:x5!sK,!#:x$6@!#:x5!sK,!#:x$6A!#:x5!sK+!#:x%6B!#:x5!sK,!#:x$6C!#:x69O2S6D!sO%!#:x/5!x#$E!#:_6!uv5:!t:%:!uv+F!uv6!sK,!uv&G!uv6!sK,!uv&H!uv6!sK+!uv'I!uv6!sK,!uv&J!uv7:O2S6K!sO%!#=pAG!#=p,6L!v74!#[@-!v7+;!tS%;!v7&!#=sB!$^a%S6MO1S6NQ!#=s'!s7%OO2S6P!#=s%6NQ6P!#=s%F!#=s1F!#=sE1AQ!#</:!#S32vO4!#<A-f6!sO86Q5wO4S6Q!#Sv36!#<I/6O2S6Rf6!#Sv-S6S!#<I~AQ1YO2S6T!#<IY6Tg01`2S6U!uM$v!s{'[O2O3S6VO3S6W!#<\L!#;RBQ!#;MV!#;?$6T!uSH6W!#;?Q!#:j-!u&:!#S1C8O6S6XO8O8S6Y!#;QR!#;I$!#;A$i2K4__x6!s4$K!#;O<!#;R+5O2S6Z!#;3'3!$`l$f4!#5&+!#;Y%!#gZ'!#;P&[Q1QQ!#;1,!s_%!#;1$!#;8%6:Q6<f;!#:i0\!#:iWK!#:o$S6]!#:r$D!$vS+!%{4,P!#32%p+03K!#;%&CfL!~Y$!#4Y$<!#;%^^!#7d5!#4x+!#7d%_!#7d5!sK,!#7d%`!#7d5!sK+!#7d&a!#7d5!sK,!#7d%b!#7d6;O2S6c!sO%!#:\0mO2S6d!#7K4!uO5<!t8%<!uO+!#Q#6!sK,!uO&!#Q#6!sK+!uO'!#Q#6!sK,!uO&!#Q#7<O2S6i!sO%!#:5AI!#:5-!#Q#2!#:3/!uh'=!tQ%=!uh&!#:3BL!#:3&kO1S6!#Q$,!s7%!w0$!#Q$&6lQ6!#Q$&H!#:31H!#:3`Gf1Q6Q!#9t>vO4f2Q!#9@~!tq$]O2S6o!#9@ZoQ!#8}$p!#8}~!#8}Lo!#8}Hp!#8}:!#7o`!#7gJ4!#Kq/4!#7'%3!{L+!#7L$1EQ67f6!#KJ'6!sN&!%k#$!#7S&!#7?_!#7<$F!&&F,!#7E+P!|;&p+03M!#7<&EfM!{b$!}`%!#7<_q!#4F5!~%,!#4F%r!#4F5!sK+!#4F&s!#4F5!sK,!#4F%t!#4F6=O2S6u!sO%!#4F/!#Er$v!#4,2!u$5>!t6%>!u$+w!u$6!sK+!u$'x!u$6!sK,!u$&y!u$7>O2S6z!sO%!#6HA!%#G,S6{!uA0!#6F/!uA'?!tO%?!uA&!#6FB!%#M%S6|O1S6}!#6F,!s7$~O2S70!#6F&}Q70!#6F%J!#6F1J!#ISe!s+&w!#HT-S71!#u[-!#Ih7!#vP:!sF'6Rf4!#vF:!#71t2nO2S72!#71Y72Q!#IF26!#u`%73!#7D~!#7DK72!uKH73!#7D~!#7D$Q!#Eh&H!%%I+!%%b,P!{G&p+03O!#5R&GfN!zn$!|j%!#5R^74!#3'5!}5+!#3'%75!#3'5!sK,!#3'$76!#3'6?O2S77!sO%!#5,0mO2S78!~j1!tY5@!t4%@!tY+9!tY6!sK,!tY&:!tY7@O2S7;!sO%!#4^AM!#4^,7<!tr-!#4\-!tr+A!tM%A!tr&!#4\BP!#4\%7=O1S7>!#4\+!s7%!vP$@!#4\%7>Q7@!#4\%L!#4\1L!#C|d!s1%71!#V10!#D61!s+&v!sK/!s20!#DH~!#DH%H!'Ob$2S7A!#4BZA!#4B%!sx&TO2Q40!#4B$B!#4B~!#4BLA!#4BHB!#D`~!#D`A!#U@1f4Q1!#?y+!#U$5f6!sG&!#DSnJ!%n-+!%7o,P!|j&p+03Q!#6#&IfO!|9$!~3%!#6#_C!#4#5!~X,!#4#%D!#4#6AO2S7E!sO%!#5Z0~O2S7F!#3f-!t25B!t2%B!t2+G!t27BO2S7H!sO%!#53AO!#53-I!tK+!#Bg/!tK'C!tK%C!tK&!#51BR!#51&JO1S7K!#51,!s7$LO2S7M!#51&KQ7M!#51%N!#511N!#51E!#5-4!#z,=!#4q&!#yl,f5Q!#yn~!#yn%HQ1S!v1%N!#4gZN!$}H&5O2O3S7O!#4\~!#4\LN!#4\HO!#4\;2!#4\c!#wJ9!#wA/3!&C6&!#vx$!#4L,35!#4E,!#uv_!'=S+!z~&R!#45$S!#45&Kf!{=%!}5%!#u{^7P!~\7CO2S7Q!}`%!~\0!#?4$R!~C,!sc6DO2S7SQ2yfD!#3ABQ!#3A+!sy&!#AG/!sy+EO2S7TQ2yf!%Fh17!%tY%!#3OBT!#3O&UO1S7V!#3O,U!s>%W!#3L&VQ7W!#3L%P!#3L1P!sQ%X!#AZD!#3[+!$/s7gO2!s7'!$/y'!$0a'sQ!$0\$!$0`Bh!sk,o!sk-!$0R;7Y!#Pt>FQ1Af7O2S7Z!$G[18O2f9!#Q2-[O4f1Q5wO4f9!#5`+!#sP@9!sk3\!#6$~Q1!$GJ$W!ww%]!#6$/S7^!#6'M]!su'IO2S7_O!#P}~!#P}M]!#8EH!u:+M!v7-\O2!s1'!#8P%`O!#QN2S7a!u4C!tH@3[!sw$!t4%XO2S7b!u$'!s}_!uG&_Q7bO3g01`US7cQ7`!t&J!#uqf;O6O8O8S7d!#9e$!#GGbi2L4__x!$l]$Li2M4__x8!s4$Mi2N4__x!#7V$N!#:A<!#:M01Ef7f8O2S7eQ!$@V%f7f!&y&-Ef2!$,K+!#v=%7!#p6$EQ67f9O2S7g!#:w%9!sf%!sw$h!$2[/2If7O2!%b9%7h!sS$f:O2S7iO3!sd&6f7!$KG/6!$KG$7O2f@!#w,/7j!#;x7!#IKT!$v<$M!s+$N!#<D-N!#9-,2GQ2!&4h&+03[O1!#:>7[!#:>&!#8P%T!#<v$U!#<v&MfQp!&=,&Yp+03!sL$QOA!#=$\Q4h!#:k0!#:0%!#:<7!#:&4!%%DB!{^9g01a<!s?7O5!{vC2O6!{gB!zq$4hf!&>c-!wY&8O2!vH]S7k!$vB,211000!s'$!sI,!sFf1!sF~!sFF1!sF@Q1QQ!$p/$!$om$!$oN$!$o/$!$nh$!$nI$!$n&'!$mqI@!#Bv3!s/%!s$,!s|$r!s+$s!s+$t!s+$u!s+$v!s+$w!s+$!#l~&!$k?&!$t8$!$jl9!$TV$!$T<$!$Su$!$SV$!$S7$!$Rp$!$RQ'!$R@&!$ob9!sR$c!s+$d!s+$e!s+$f!s+$g!s+$!#}g&!$OW&!$lX7!th%!$>K$!$>+$!$=e$!$=F$!$=#$!$<`'!$<O&!$SQ7!sP$F!s+$G!s+$H!s+$I!s+$!$:R&!$:A&!$P`5!tX&!v&$!$'[$!$'<$!$&u$!$&V'!$&E&!$=i5!sN$!u~$!$%M$!$%-$!$$g'!$$V&!$;:3!tH&q!sT$!xd$!#tH$!#t%'!#sp&!$'O3!sL$!xx$!#rx$!#rY'!#rH&!$%?1!t8%!#gl$!#gM$!#g-'!#fu&!#tj1!sJ$9!s+$!#e}&!#el&!#ry/!t$&!wp$!#YN'!#Y=&!#g_/!sH$!#Xd&!#XS&!#f5,!sp&!#MP&!#M?&!#Yo,!s@'!#Lt%!#Xd'!#LL'!#L;&!#Ma&!#8?\!#>J=!#Ih@wf3Q!#IB&!s8$7Z!#Hq-!#IT-!s+$6R!sE/!#If34Q!#IJa!#HeXSO2S7l!#Heo!#FynWO2S7m!#FymlQ7mO3Q!#Ft7!#Eij!s+$L!s+$M!s+$!#EQK!#EH/!#Xw&!#E0$!#D~05!$<F0!#D{$9!#D{+iQ7hO3Q!#DC~!#DC5!#D=&Y!#D=9Y!#D='!#Dn$!#DC;f{p+01@!#D@i!#@v~!#@v~!#@vl!sF9Q4he!vK$:!vQ/Q28Q4HO1e!s5$!%=i%g01a`!%=N$6!w}&5O1O3e!#6y03!wU%9S7nQ3F!$q+6AQ!$z6+!#5X1!s63!#gS3!$'9-!$&Z1!#XVv!#47$!#e-+!$v<F!t6]!$_n+5X!t6y5Q!t6$!$wX&Q6X!#6Qb!$x\$S!$x\+!#7[$3O2S7o!#6\2!w2G!s['!#7+_@!s+$A!s+$!$xH7!#U<%Q2If!ty$pf4!#U/$7p!$;Z$!sD$4Y!$x5$!#6]$6;!+Gp%Q2If4!%+s0!#6PK!$xW22rQ2wQ37!#h}'p!%uN'+038f@fTfXp+034!#hr&i2O;!%yz%_de!%z^$OQ!||>!}#7!s+&Gf2!|_-!}435!#@|24!#qa/!}4g5X!#njEg01c0S7q!tj$vQ11!%6E$3S7r!#@BL!tN96!{FCz!zS$!t6d!#UP99!%-WAQ5{!tNR!#A7FoQ5OO3S7s!}g${!}\P!s[%!wR,8!#Df+!#Amd!}mGAQ1Vf5!#A?%4!#s8$!&5}$Q1Vf7!s?+2u!s?09Q1Ef4!s7+!sK$3f4!#_?+69Q!&=J+7!#Te$!#Aj]!~F31EQ4Y!~6$O2Q2tQ34!~P5!#<D%7!#AC$!~Z-3!$%]/O!s9&!&4Y'!%SI3O5ei2P3Hag!sW$P!s+$8i2Q3A07!s3$Qi2R3A06!s3$Ri2S3A05!s3$Si2T3A0!t9%Ti2U3A03!s3$Ui2V3A0!x=%Vi2W3A0!xP%Wi2X3HI!#Fb$Xi2Y4HOUT!s4$Y!%Z{$!%Sp/!s/&!sF$9i2Z5Hstrm!s5$Z!sU+1!sU;[3HPB!s3$[!sSE\3HHD!s3$\!sSE]3HPV!s3$]!sSE^2HW!s2$^!sRE_2HS!s2$_!sRE`3Hsp!s3$`!sS?2!sS$a3HH!s3%ai2b3_H!|t%bi2c4Hao'!s4$c!wIEd5Eout!sU%d!sUEe3_H!%5{$e!uGEf3_H!%6^$f!sSEg3_H!s3%g!sSEh2_H!s2$h!vHC!v4'i4Hao!sf%i!u]Ej!v4$!s5%j!sUC!v,I!u~I!uwI!uqIi2k3_H!sS%ki2l3HC!xV%li2m3_H!#p6$mi2n4HAG!sA%n!wBEo3_H!#q#$o!sSEp3_H!$hN$p!sSC!w\Eq3_H!$}l$q!sSEr3_H!$~O$r!x/Hb!xU~!xUZ!t`H!xu+1!sL6!{h+ki2s3HC!s_%s!s+$mi2t3HA!%j-$t!u$Ho!sLHp!uNhq!sLH!xJ~!xJ~!xJqhi2u3Ha!#7=$ui2v3Ha!#6u$vi2w2Hc!s2$wi2x1v!s1$xi2y1w!s1$yi2z1!%QP$zg01c!$5;%6f4O3ei2{4HDI!~x%{i2|3HD!#C;$|i2}3HA!tz%}i2~2X!sL%~i301MpB0130i311X!s1$1i321m!s1$2i332m!tm$33i344mem!sm$34o").
Qed.

Lemma fp_linvL : forall mem0 m1 m X regs0 regs (r : word),
  LINV mem0 m1 m X regs0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = r -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Hoare.ret_ok r ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FlushPendF6a.fp_preA ds X ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R r M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ LINV mem0 m1 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.flush_pending X) regs0
    /\ FKEEP m M
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = r
    /\ (forall r' : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r' OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FlushPendF6a.FP_CLOB6a = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r').
Proof.
  intros mem0 m1 m X regs0 regs r HL0 P10 P2 P1 Hret Hpre.
  pose proof HL0 as (HA0 & _ & _ & HDI & HAF & _).
  assert (HK96 : FR + 112 + 4096 <= K) by (unfold_frame6; lia).
  pose proof (zrh_O _ _ _ _ _ _ _ HL) as HAL.
  destruct (FlushPendF6a.call_fpA ROM mem0 S p zp ds flush ra sp K FR RNG HA0 HK96 TFBITS AMEMCPY HF HAL regs m1 m X r
              HDI HAF P10 P2 P1 Hret Hpre)
    as (R & M & Hms & HDI' & HAF' & Q2 & Q1 & Hfr).
  pose proof (di_fkeepL mem0 m1 m X M _ HA0 HDI HDI') as HK.
  exists R, M. split; [exact Hms|].
  split; [exact (linv_step1 mem0 m1 m X regs0 M _ HL0 HDI' HAF' HK ltac:(pose proof (fp_out_monoL X); lia))|].
  split; [exact HK|]. split; [exact Q2|]. split; [exact Q1 | exact Hfr].
Qed.

(** * The literal arm's flush_pending (both): the call from litfbr_blkL (DSlA6a_11, ret f + 0xe54), then
    lfpr_blkL's reloads to the tail f + 0xe68 (the ASan template's fp_litL went through the inline copy) *)
Lemma fp_litL : forall mem0 m1 m X9 regs0 regs,
  LINV mem0 m1 m X9 regs0 -> KEEP regs0 regs ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 1 = ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_slow + 0xe54)) : word) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 172) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 184) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 128) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 172) / 2 ^ 3 + 2147450880) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S / 2 ^ 3) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FlushPendF6a.fp_preA ds X9 ->
  exists R M,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_flush_pending) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_slow + 0xe68)) : word) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ LINV mem0 m1 M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateLz.flush_pending X9) regs0 /\ KEEP regs0 R /\ LTREGSL R.
Proof.
  intros mem0 m1 m X9 regs0 regs HL0 HK P10 P1 P2 P8 P9 P18 P25 P19 P20 Hpre.
  destruct (fp_linvL mem0 m1 m X9 regs0 regs _ HL0 P10 P2 P1 ltac:(apply ret_ok_even; reflexivity) Hpre)
    as (R1 & M1 & Hms1 & HL1 & _ & Q2 & Q1 & Hfr1).
  pose proof HL1 as (HA1 & _ & _ & HDI1 & HAF1 & HSPL1 & _).
  assert (HK1 : KEEP regs0 R1) by (apply (KEEP_via _ _ _ _ HK Hfr1); reflexivity).
  destruct (DSlA6a_11.lfpr_blkL ROM mem0 S p zp ds flush ra sp RNG HA1 HF R1 m1 M1 (flush_pending X9)
              HDI1 HAF1 HSPL1 Q2
              ltac:(rewrite (Hfr1 8%bv eq_refl); exact P8) ltac:(rewrite (Hfr1 9%bv eq_refl); exact P9)
              ltac:(rewrite (Hfr1 18%bv eq_refl); exact P18) ltac:(rewrite (Hfr1 25%bv eq_refl); exact P25)
              ltac:(rewrite (Hfr1 19%bv eq_refl); exact P19) ltac:(rewrite (Hfr1 20%bv eq_refl); exact P20))
    as (R2 & Hms2 & HR2 & Hfr2).
  exists R2, M1. split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
  split; [exact HL1|].
  split; [apply (KEEP_via _ _ _ _ HK1 Hfr2); reflexivity | exact HR2].
Qed.

End Walk.
End FXG.
