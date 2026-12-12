(* RETARGET     (                            ,                           ): R1 x1 R2 x1: the 11-15 image's decimal literals -> the AU image by name (meanings in the rules file) *)
(*            (shared C5               , rules                ):                              ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                             1 border Require(s) re-pointed at the twin's D17b/ texts, 1 line(s) changed; nothing else differs *)
(*        (seat of the Both/ layer): deflate_fast on the both image, the composition: LMDIF (DFsA6a_22's Section hypothesis: longest_match in the DI form at deflate_fast's frame) from longest_match's contract, made by                       from the ASan text D6A/DFsA6a_24.v (      's). The preamble is the laid Both/D6A/DFsA6a_2.v's (            's, my frame-budget edition) with this text's extra Requires. What the both code changes: longest_match's return address (f + 0xa10) and the frame budget's names (the both window is DFAST_FR6a + TreesApiF6a.TFB_FRAME6a). The proof is the ASan text's over the laid Both/D6A/DeflCallLmF6a.call_lm6aF. No contract is changed. The other comments are the ASan text's. *)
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
Ltac2 kr_t_DFsA6a_24 () := KReplay.lz_vm "#$1QI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I!uf=Z!sD/!tt24list00C<!trZ4D17b4DUAU3Tr23D6A9DeflKit6a2DI!s~n8DFsA6a_1=DFAST_FRAME6a!t0w:!t0'6a!vW25Logic3and00C9!tHZ2E17BitsLib2BR!u7n6Segs6a8s6a_segs!{j>Z!{EI1!y/yFdC56Stdlib6ZArith6BinInt1Z3mulC!|@x>ds_lit_bufsize!uPyRZ!u3y9ds_window!t-y7ds_prev!t+}head!t+}strm!}b82eq00!wZ~_!yb$!t-x<ds_hash!t1%!|?;2l!sB=3sub!sC=ad!}==6of_natC!#:|;lengthC8!uoZ7CatExec6wbytes!#6J^:SymEx2Expr2zw!~5x8dsh_roml!#9doKBase6a;rom_local6a!u~_6MemRel5cell!vo`8DSLayout8p!#3z%K!xu;3nat!#9@-!sE71!|+l6ZIface7arr_len!s~xget!vZh6p!#6N$!srjhead!sr`Z!sr&;zsl_scalars!tkkstrm!tkh9zsl_input!|wn<DeflBlkApi6a:zsl_outA!#Dho!#30+6RZmisc!t&x3CST!v6{5rod!#4,g9!s7$_o!x1p!uz-GDo!ttf6mappedC!#IT7notK!#O<B2!#4'r3arr!#?,x8cs!|b&!t,x:cs_out_!#Dk{<cs_avai!}n$!#LA?!#Ktx<region_facts!#B+<pow!#C&=!#9Kh=p_pending_buf!#6qg6zp!}c$!srg5zp_inK!#S9;!wfy;BR_st_fram!#G034Znat5Nat2Z9is_nonneg!wm<>pow_po!sN'!#Jn74True00!sj<:pow!sf&K!#KV:1!#Z,;:comparison!t2>7!sL%eK!#Zt@1I4!sg&9micromega:ZM!s1';!s|%!wM$00K!sR56VarMap1t03!sD@2!sD@!tT7!sD,!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!#^F<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!st8!sI22!sIE1!tbD3Op203K!v=A!t~F3!wG<8B!um&!sH6!zT-CZ!sT$Checker_sou!w|?bool!#fj-!sF81!t@A=!t@0C!zl<4find!#Pmxapart_ij!tK6;ZifyClasses;rew_iff_rev!#@I2Peano2lt!siB5mkrelI!#No?0!#6D=6inj_lt!yfI5!#U,_FillWinMem5!v>$!uh,5Lists7ListDef3nth!y8=pro!#f&^3D6S@!#GO,_free:zr_!#>S$sK!tGA1!#F&eAcells_write_other!#44E5!sJF3!#96A!#3_6!#96:2!y$D5Psatz06!sOK!tLO!#4GE5!sIE7!{<I!#8SF6!#bj8or!#9Y7!uv85!sOK7!#CBgA!#Un,!#B&%!s}g8zsl_SIZE!#N%78eq_ind_r!sD86!sD%!#c&<to_na!#LEy9!#LE$p!#GAaTreesRodBtrees_rod_clear_wr!#9Am:!t5'6a3R!#Tu`7RomRead<wr_ok_!#eud!sw':!sw%reflC!#}U?;bv_unsigne!#<]x;rom!sM%!#X@g@!s7$_out!vLf!sz&>!sz,!vO$!ttfsub_franges_here!szf:in!sy'!#]-z7zrh_img!#6rE2!#6r75False!#>@a3DS68ds6!#4x$!#?2o3ZRFC>!{Ln!$$R$243FXG4Walk=!zT%!#my$S!xef=!#^{$!{T'!#ra[StoreOk<!tn&grows".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
(* MemRel's cell / cells reads (Lmatch6aA.lma_cells_rd's text): the window's bytes, head's and prev's entries *)
Local Ltac dsl_cells_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : cell sg m a n _ |- _ =>
          eapply (cell_read_at sg m a n _ v H); rewrite ?Z.mod_small by cells_range_auto;
          first [ lia | reflexivity | cbn [Z.of_nat Z.mul Pos.mul Pos.of_succ_nat]; reflexivity ]
      | H : cells sg m ?P 1 1%nat ?len ?f |- _ =>
          eapply (bytes_read_at sg m P len f (a - P) a v H);
            [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
      | H : cells sg m ?P 2 2%nat ?len ?f |- _ =>
          first
            [ lazymatch a with
              | ?Q + ?i * 2 ^ 1 =>
                  constr_eq Q P;
                  eapply (u16_read_at sg m P len f i a v H);
                    [ lia | cells_range_auto | change (2 ^ 1) with 2; lia | first [reflexivity | f_equal; lia] ]
              | ?Q + ?i * 2 =>
                  constr_eq Q P;
                  eapply (u16_read_at sg m P len f i a v H);
                    [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
              end
            | eapply (u16_read_at sg m P len f ((a - P) / 2) a v H);
                [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ] ]
      end
  end.
Local Ltac symex_read_hook ::= first [ sh_rd | dsl_cells_rd ].
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require DeflFast6u_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DFsA6a_1.
Import DFsA6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflBlkApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DStA6a_Y.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require LmatchApi6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflCallLmF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DFsA6a_22.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DFsA6a_30.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
(* every block lemma takes the whole section (all variables and hypotheses) at the closing, so the composition names
   each as `<file>.<lemma> ROM mem S p zp ds flush ra sp RNG HA HF` *)
Local Set Default Proof Using "All".
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint).
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation SP := (sp - 320).
Local Abbreviation K := DFAST_FRAME6a.
Local Abbreviation FR := DFAST_FR6a.
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : DKF RNG K S sp p zp ds.
(* the image's shadow: DKF's last conjunct since DeflKitF6a r2 (                ,               ) *)
Let HIS : rng RNG (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) := dkf_imgsh _ _ _ _ _ _ _ HF.
Local Ltac hisN := let a := eval vm_compute in (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) in let b := eval vm_compute in (shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - shadow_of OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo) in constr:(HIS : rng RNG a b).
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(** * The footprint facts as the walk's accesses meet them *)
(*         the window from the name (          's item 3): 320 + 128 + 4608 = 5056 on both *)
Lemma FRf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DFsA6a_1.DFAST_FRAME6a) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DFsA6a_1.DFAST_FRAME6a.
Proof. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_lo).
Proof. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRs : rng RNG S 5968.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & H & _). exact H. Qed.
Lemma FRw : rng RNG W (2 * ws).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & H & _). exact H. Qed.
Lemma FRv : rng RNG PV (2 * ws).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRh : rng RNG HD (2 * hs).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRp : rng RNG PB PBL.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRz : rng RNG strm 112.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRsd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _). unfold ds6_SIZE in HS.
  exact (wsr_divK RNG S 5968 ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRwd : rng RNG (W / 2 ^ 3 + 2147450880) ((W + 2 * ws - 1) / 2 ^ 3 - W / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & HW & _).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  exact (wsr_divK RNG W (2 * ws) ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRvd : rng RNG (PV / 2 ^ 3 + 2147450880) ((PV + 2 * ws - 1) / 2 ^ 3 - PV / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & HPV & _).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  exact (wsr_divK RNG PV (2 * ws) ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRhd : rng RNG (HD / 2 ^ 3 + 2147450880) ((HD + 2 * hs - 1) / 2 ^ 3 - HD / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & HHD & _).
  pose proof (DeflSlow6_1_free.wf_hsz _ HWF) as Whs.
  exact (wsr_divK RNG HD (2 * hs) ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRpd : rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HP & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  exact (wsr_divK RNG PB PBL ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRzd : rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & Hz & _). unfold zsl_SIZE in Hz.
  exact (wsr_divK RNG strm 112 ltac:(lia) ltac:(lia) H).
Qed.

Local Ltac div_lia0 :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  Z.div_mod_to_equations; lia.
Local Ltac acc_by H :=
  eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | first [lia | rewrite ?Z.mod_small by lia; lia]].
Local Ltac acc_div H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | div_lia0].
(*         the frame's range is stated from the names (FRf); this closer wants its numbers *)
Local Ltac acc_frame :=
  let H := fresh "FRfv" in pose proof FRf as H;
  unfold DFAST_FRAME6a, DFAST_FR6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in H; acc_by H.
(* an access by its address: a shadow byte of the pending buffer, the window, prev, head, the z_stream, the state or a
   table of the image; else the frame, the pending buffer, the window, prev, head, the z_stream, the state, the image *)
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_pending_buf p] => acc_div FRpd
      | context [p_window p] => acc_div FRwd
      | context [p_prev p] => acc_div FRvd
      | context [p_head p] => acc_div FRhd
      | context [p_strm p] => acc_div FRzd
      | context [S] => acc_div FRsd
      | _ => let F := hisN in acc_div F
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_frame
      | context [p_pending_buf p] => acc_by FRp
      | context [p_window p] => acc_by FRw
      | context [p_prev p] => acc_by FRv
      | context [p_head p] => acc_by FRh
      | context [p_strm p] => acc_by FRz
      | context [S] => acc_by FRs
      | _ => acc_by FRi
      end
  end.

(** * AF across a store into the walk's own frame [sp - FR, sp) *)
Lemma AF_wbytes_topS : forall (m : word -> option byte) (b : Z) bs,
  AF m -> sp - FR <= b -> b + Z.of_nat (length bs) <= sp -> AF (wbytes m (zw b) bs).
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
      | H1 : amem_rng ?L _ |- _ =>
          match a with context [L] =>
          match goal with
          | H2 : amem_rng ?L2 _ |- _ =>
              match lo with context [L2] =>
                eapply (sh_apartS a lo hi _ _ _ _ H1);
                  [unfold ds6_SIZE, zsl_SIZE; lia | exact H2 | unfold ds6_SIZE, zsl_SIZE; lia
                  | unfold ds6_SIZE, zsl_SIZE; lia]
              end
          end end
      end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | sh_close
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | change (2 ^ 3) with 8 in *; zcond_close
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | symex_read_auto
            | sh_rd
            | rewrite Z.mod_small by lia; sh_rd
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia]
            | symexF_acc
            | lazymatch goal with |- context [_ / _] => div_lia0 end ].

Definition dslVBA : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6)].

Local Ltac run_genF pins fuel dirs rds vbx pvx F1 :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dslVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs dfsCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_gen pins fuel dirs rds vbx pvx := run_genF pins fuel dirs rds vbx pvx F0.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Lemma cell_write_same_eqS : forall M a b (w : nat) v v',
  b = a -> v' = v -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> cell s6a_segs (wbytes M (zw b) (Z_to_le_bytes w v')) a w v.
Proof. intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.

(* a stored value against the frame fact's: arithmetic, the alignment of S, the flush values *)
Local Ltac val_eq :=
  first [ reflexivity | lia
        | rewrite land7_4S by lia; reflexivity
        | rewrite land7_kS by lia; reflexivity
        | rewrite mod8_offS by assumption; reflexivity
        | repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | apply bv_eq; vm_compute; reflexivity ].

(* frame cells over a tower of frame stores: the offsets from the frame base decide apartness by computation *)
Lemma cell_wo_offS : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 320) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 320)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 320 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw (B + c1)) bs) (B + c2) w2 v.
Proof.
  intros M B c1 c2 w2 bs v Hc Hb HB0 HB1.
  apply andb_prop in Hb as [Hb H5]. apply andb_prop in Hb as [Hb H4]. apply andb_prop in Hb as [Hb H3].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3, H4.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
  apply Bool.orb_true_iff in H5. destruct H5 as [H5|H5]; apply Z.leb_le in H5; lia.
Qed.

Lemma cell_wo_off0S : forall M (B c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 320) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 320)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 320 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw B) bs) (B + c2) w2 v.
Proof.
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_offS; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqS; [reflexivity | val_eq | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqS; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 320, HB1 : sp - 320 + 320 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offS; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0S; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE, DFAST_FRAME6a, DFAST_FR6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in H.

Lemma wbytes_localS : forall bs (m m' : word -> option byte) (a x : word),
  m x = m' x -> wbytes m a bs x = wbytes m' a bs x.
Proof.
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

(* DeflKit6a.DI_st_top for any base memory m1: a store into the walk's own frame, made on both memories *)
Lemma DI_st_topS : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m1 (zw a) bs) (wbytes m (zw a) bs) X.
Proof.
  ltac2:(KReplay.run1z (kr_t_DFsA6a_24 ()) [] "#'anp%1p%2p%3p%4p%5p%6p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1S1;pB1!t:$<Q1<g002]g004CS1=g004aS1>Q1:O1g005AS1?p,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006YS1@g008;S1Af4f3f2O<g009ZS1Bg00:5S1Cg00;<S1Dg00<WS1EQ!uU7=5S1F!s7'F!s%7!sA+!u|&GO1!s$3S1H!s;7IQ!tC7!su'HO1S1J!s\5K!s\:FQ!sT7Lg00=ZS1M!vK:Q1@O6S1N!vp1g00?2S1Og00?OS1P!sV$O1!tH$!xT$QO2S1Rf4f3O;Q!vq$A4S1S!wdFQ1@Q1Af5f4g00BLS1Tf3!xM$ClS1U!s2&EJS1V!s2&FhS1Wf3O1O?!t8%HFS1XQ!y6$H`S1Yf3O1Q1Y!tr&O3Q1BQ!sG'J@S1Z!sG%Z!sG-XQ1=Q1P!s?%!uT'O3O2O2O2g00KcS1[g00L?S1\!u,&AO2S1]f3O2Q!sB%\S1^!u<$M9S1_g00MYS1`Q1:f3O2O1O2!s_$O2Q!ztH!v6%g00N9S1af8g00OAS1bf5O1f4O3Q1af7Q!s6,f6O<!|I%!s+%f0Q1CQ1DQ1IQ1KQ1LQ!xC3Q1Rf6f5!ww$Q!wrO8f7Q1Tf6O1Q1U!s,%V!s,%Wf6!w^&!vr'Y!s?%!wT6Q1Z!sB%!wO76!wO7!tvS9f8Q1Tf7!tv%!s,$V!s,%Wf7!tv47!tv>7!tv;7!tv5Q1[Q1]f7!s0&^f8Q1_Q!xw%7!xw\Q1af<Q1bf9O1f8!xm%;!s6-f:!xm5!vIN;f:Q1Tf9!vI%!s,$V!s,%Wf9!vI4:!vI>:!vI;:!vI<:!vI+;!vI,:!vI0g00PK!uEC5flushp,2ra!uR-p,2HHO<g00Qi!sh%O1f4!v<P@f?Q1Tf>!v<%!s,$V!s,%Wf>!#47+SIS1cQ1Df@g00TRS1dp,1pO!#5}$!#4k$U`S1eg00V?S1f!s8$V^S1g!vA$Tf?O1!ua$X6S1h!s:/O7!w&$!t'+YNS1i!t'-2!#9d'jQ1e!s%$f!s6%kQ!t+&U!sp%Q!t#&U!t#9ZZS1l!t#'jQ!se,V!se1V!se-g00[fS1m!sj']7S1n!sj%!vm&1SQ1W!sX$6!sV%^CS1o!sV$!sH$!sD'4!sD%_RS1p!sA23!sA%a5S1q!x#MAf@!sg'<g00bQS1r!sK$!vx&!u~&!uF&!sQ'5!#3u$!#3{&!}[QBQ1bf?O1f>!}[%A!s6-f@O<f0!w5&BQ!y63!w~'!w:'TfA!w:/!s5&!wy/CQ!xu,!wt/UfB!x[1B!s`6!xV:!s`0V!s`0m!s`&!xL7B!xL&Q!xG%C!x++B!xG&Q1p!s<2!#3?$!x=N!tK$!sb%<Q!x8-B!x8%!s,$!u$$!sL'!x82!us'D!vU<C!vU1C!vU3D!vU<!s`0V!s`0m!s`&!vU7C!vU1D!v?+C!vU-!s<1!vUTEfD!sb'!vU0C!vU%!s,$!u$$!sL'5!{e]FQ1bfCO1fB!{e%E!s6-fD!{e-F!wJ<E!wJ1E!wJ3G!wJ<F!wJ1F!wJ3G!wJ9F!wJ1G!w4+F!wJ-!s<1!wJTHfG!sb'!wJ0F!wJ%!s,$!u$$!sL'5!zw7H!uq<G!uq1G!uq3H!uq9G!uq1H!u[+G!uq-!s<1!uqTIfH!sb'!uq0G!uq%!s,$!u$$!sL'5!z;[JQ1bfGO1fF!z;%I!s6-fH!z;-J!vf<I!vf1I!vf3K!vf9J!vf1K!vP+J!vf-!s<1!vfTLfK!sb'!vf0J!vf%!s,$V!s,%!sL%5!yW0!u5$L!u59K!u51L!tw+K!u5-!s<1!u5TMfL!sb'!u50K!u5%!s,$V!s,%!sL%5!xsYNQ1bfKO1fJ!xs%M!s6-fL!xs%!v&$N!v&9M!v&1O!ul+N!v&-!s<1!v&TPfO!sb'!v&0N!v&%!s,$V!s,%!sL%5!x7-!te$P!tO+O!te-!s<1!teTQfP!sb'!te0O!te%!s,$V!s,%!sL%5!wgWRQ1bfOO1fN!wg%Q!s6-fP!wg%!uZ$R!uD+Q!uZ-S!s<+R!uZWTfS!sb'!uZ0R!uZ%!s,$V!s,%!sL%5!w?+pfT!tJ+S!tJWUfT!sb'!tJ0S!tJ%!s,$V!s,%!sL%5!v|UVQ1bfSO1fR!v|%U!s6-fT!v|%pfV!u?+U!u?WXfWQ1WfV!u?3V!u?%!s,$V!s,%!sL%5!va&!t2NYfXQ1WfW!t23W!t2%!s,$V!s,%!sL%5!vISZQ1bfWO1fV!vI%Y!s6-fX!vI%!u#N[fZQ1WfY!u#%Bg00cjS1sf[O1Q1B!sn%!s3&g00eHS1tg00fUS1u!tyBWfZO1O8f\f[O!#Lw%gnS1vf[Q!#\}'@O2S1wQ1@O3Q19g00i8S1xQ1XQ1;!u4%f0O1g00iQS1yQ!#eC$zO3O1S1{Q!sP'f]f1O1Q!s?%!#VH$i201xpB1120!#43&!wS,!uE$U!s,%V!s,%Wf[!wSW^Q1bf[O1fZ!wS%]!s6-f\!#X'&f0Q1sf]!vp/^!s3$Q1tQ!vfF]!vf$_f^!{Z&vf^Q!vT,Q!v$/`!v$4!u{1!tN'_!tNO^!tN$`f_!tN+_!tN;a!tN>!wI/!tN$U!s,%V!s,%Wf_!wIWbQ1bf_O1!v<%afa!s6-f`!wI,!uo&a!uoOa!uo$cfb!uo+b!uo;d!uo@!t?Kb!t?$dfc!t?+c!t?;e!t?<!w-/c!w-%!s,$V!s,%Wfc!w-WfQ1bfcO1!v'%afe!s6-fd!{Q/!u`Hd!u`$ffe!u`+f!u`;h!u`>!s`$g!s`;i!s`:!v@/g!v@%!s,$V!s,%Wfg!v@WjQ1bfgO1ff!v@%i!s6-fh!v@/vfi!u%;l!u%Fj!u%%!s,$V!s,%WfjO1O5f!sN0k!sN%!s,$V!s,%Wfk!uQ%!#d''!#ZT&l!#Jb$OQ1j!#dU,2S1|!wh&!sU/U!sU'!#d~7!#K]&!sJ&Z!sJ2g00j3S1}g00kGS1~Q1W!sQ$1Q!s2$!sT'1S20!s}0^!#e>&=g00lfS21!s`+O2O1S22g00nGS23!s>+S24O2!s`/Q!s[$!t1+O2S25O1S26Q!s\$!tJ-7O2S28!tO&[g00ojS29Q!sw%[Q26Q2!#RJ'!#E#VoQ1bflO1fk!yD%n!s6-fm!#=^$!wh1n!vm%!wV9o!wVFo!wV9Q1}!w@%!sG$1Q!w=<!v[%!sL%!w8%:!vU%!s9%S2;O2Q!vR,Q29Q!s9$!vM&:!vM1!u94p!u9Fp!u9Cp!u9Hp!u9,<!u9&!s9$S2=!u95=!u9,<!x^]sQ1bfpO1fo!x^%r!s6-fq!x^5Ufr!v-Fs!v-Cs!v-Hs!v-,>!v-&!{m&?!v-5?!v-,>!x?>Vft!tkCt!tkHt!tk,@!tk&!s9$S2A!tk5A!tk,@!wq[wQ1bftO1fs!wq%v!s6-fu!wq5Vfv!u`Cw!u`Hw!u`,B!u`&!s9$S2C!u`5C!u`,B!wK3!tE'x!tEHx!tE,D!tE&!s9$S2E!tE5E!tE,D!v}Y{Q1bfxO1fw!v}%z!s6-fy!v}+!u:'z!u:H{!u:,F!u:&!s9$S2G!u:5G!u:,F!z|4!t%4|!t%,H!t%&!s9$S2I!t%5I!t%,H!v;Vp+01@Q1bf|O1f{!v>%~!s6-f}!z=/!ty4~!ty'!tv&!s6&!ts33Q1W!t8$!sE&!u#%!#;j1!sF,!s&$2!sf6A!sfBA!sf,!u~VDQ1b!sl&!t[%3!s?&C!s?4p+01B!v8%!tp1C!tpBD!tp,g010H!trC!#}D?!v@$!vC$1@!sD$!tG$!s0$g011jS2JQ1jQ1E!$6=3!#{N$2KO1S2L!s2%MO1S2NO2S2OO2S2PO2S2Q!t0,29p,1S!uP%1^p,1S!$5h3F!s+1!$7O'!t;&RO1S2S!uv$!s$32Q2OO2O2S2T!t@%g012GS2UQ29!#xO'O2S2V!tM%!#xc,|O2S2W!sf$S2XO2S2Y!u'/!#pN'O2S2Z!sd'i!sd0[!sd&\O2S2]!sd1l!sd,^!sd'!#j3'!#F:$!#7''2S2_O2S2`!sv&aO2S2b!sv/g012cS2c!s{'!sx&!s7'Q1RO2S2d!v++e!t[1n!t[,f!t['!s:&!wS32K!v},S2g!w$&S2hO2S2i!tb246S2j!z4$!t'%k!tf'!s;'Q28O2S2l!sk&mO2S2n!sh/5BS2o!sh-pQ2U!sh$!s;'!#:Y%20O2S2q!t]+rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2z!~m%2QQ2z!~8VI!}w&F!}w%E!~8+H!s?4p+01G!~8$!t;&BQ2TQ2y!tDVM!t'&J!t'%I!tD+L!s?4p+01K!tD%!t;%BQ2YQ2x!tDVQ!t'&N!t'%M!tD+P!s?4p+01O!tD%!t;%BQ2]Q2w!tDVU!t'&R!t'%Q!tD+T!s?4p+01S!tD%!t;%BQ2bQ2v!tDVY!t'&V!t'%U!tD+X!s?4p+01W!tD%!t;%BQ2eQ2u!tDV]!t'&Z!t'%Y!tD+\!s?4p+01[!tD%!t;%BQ2iQ2t!tDVa!t'&^!t'%]!tD+`!s?4p+01_!tD%!t;%BQ2nQ2s!tDVe!t'&b!t'%a!tD+d!s?4p+01c!tD%nQ2sg016MS2{!$AW3!$G;<^!$H38!#90$|O1S2}!#5+-~!sX-7!s9$30!$IS<!#:B'4O1S3!#9|61S32O2O2S33O6!vA1Q1R!un&g!un&e!un%dO3S34p+01f!$CiN33Q2~!sx&h!sx65Q34Q1T!s~%1Q1U!s0+V!s0+W!s0&O?S3!#w1$!#C'$Y!sH+!$>{8!sE+!$>~5!sB+!$?%0S37O2g016h!#@>S!u`$p,2HH!v\$!t/$!ud$!ub$p+01`g018IS38!#Ab2f!w\$2S39O1S3:!#;L&_Q39!s>%;Q!s[&:!v^%2S3<O1S3=!sQ-!s7$>O2S3?Q38Q25O1S3@!sG&26O2S3Ag018nS3BQ1jQ2NO2S3CQ!#?b%jO2S3D!sU'NO2!s?&2OO2!#^m$S3E!s/'F!tF'!s\$Gg019VS3Hg01:2S3I!t,%f1O3pB0000i212HapB0121S3JQ3GQ3H!t9'!t-+pB1!sF$Kf1g01:VS3Lg01;0g01;V!t<'O2Q3DeS3MO1S3NQ3E!x=$=g01<7S3Og01<WS3PO1Q1>Q3PO1g01=CS3Q!sK%=aS3RQ1=f!xZ$S!t8$>?S3TQ1=O1O4S3Ug01>]S3V!s8$g01?;S3Wg01?_S3X!s;'@JS3Yg01@iS3ZQ3Zg01AIS3[g01AiS3\Q!sQ&Q3YQ!sG$Q!sB$BMS3]!tX%C8S3^!s1&[S3_!u>$3O2S3`g01D>S3a!y:$~O2S3bO3S3cg01DaS3dQ!sT&!#EH%2S3eO4g01EHS3fO7Q1yQ3ZO1Q!tU9Q!tP$Q!tK$Q!t;$EhS3g!s4$bQ!s/&!tJ$30O2!s1'2O2O3O3S3hO3S3iQ3dQ3eO4Q3fO7S3jO8g01FK!t>,[O2S3kg01Fmf0f2Q!x:$G_S3lg01H?S3mO2Q1XQ!s6%_f0f!xI$mO3dg01IK!ur$9f1O3O4S3ni224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!z1$5i264__x2!s4$6!yG%Q1[Q1\f0!w#$f!#Ex&\f1Q33O2f2!zS05!s+$6f0p+01l!~M$p!#8Y$i277__arith!tH$7i286__sat5!s6$8i29!s6%4!s6$9!s<':5cstr1!s5$:i2;!s5$0!s5$;i2<4cstr!s4$<!tg%!#3j&O2S3o!~c&eQ3:Q3;Q3=Q3?Q3@Q3AQ3CQ3FQ3JQ3KQ!|--!x2$OQ!|#/Q!{z$Q3Sf1Q!{z%!t'$pO4Q!{c&Q3W!yW9!yn@!yW%`Q3eO3S3qQ!zn,F!zn+r!yP+s!zl,sO8Q3kQ3n!xS%!xG%!x>%!x6%!x-%i2=4__x3!s4$=!uU,!$OY$0f!t/$t!ye$!s9%1f2O2!uS%u!xC5!s+$=f0!#=0%_!#6e+kO2O1S3v!xc%+01`O!x3%7!x3%!x?/!x6%!x,%!w}%OCQ2{Q36Q37Q2{!$8w$Q34!$HtD!#8_&!$Hw+!s8+!$@E,!sq$!$A$8!sg4!s8,O7S3w!sj1!$:W8!sj4V!sj0x!sj$m!sj'!$5N5!sU'6S3y!sS$o!sS%!sJ$!sF-4S3z!sF$p!sC63S3{!sC$q!#?QL!#?8%!sj+<S3|!#qq,!s=&!#?OA5S3}O2S3~O2S40O2S41O2S42O2S43O2g01IjS44!#>b]Q1fQ1kg01KHS45g01L3S46!s<%O2Q3Dg01LKS47g01M0S48Q1=Q46Q1_Q2Ug01MOS49Q1fQ29Q3LQ1=Q29O2S4:!x4$j!s:&1jO2S4;O<!#30G!#3#3!#;\$!~m,!~V@a!tS,<g01N1S4!s<'!tU%>!~S&!~C;Q3Df0!|oN4Q45!v1$k!$WK&!s%2kO1S4?O1S4@O1S4AO1S4BO1S4CO1S4DO1S4E!#@v$!#\&$31O1S4FO2S4GQ47Q!w;1Q49!vz&4;Q4EQ4F!w'&!sX%H!w'~!w'+4>Q!vs+!tE%I!vsC4G!vsQO@g01NXS4Jg01OeS4Kg01PA!x5$=O2S4LQ1fg01PaQ33!{[%2sp!{`1O6S4Mg01R:S4N!s`%Q29Q29O4S4OO4S4PQ4KQ4LQ1kQ4MQ4OO4!|d$RZS4QQ1Dp!#JL$!#6%Fg!#6%3!s8$p!#HM/UQ!#HC4g!#HC%4RO1S4S!#Gp+!s7%TO2S4U!#HF/fO2S4VO1S4W!sT-V!sl%X!|e~!uw'O2S4YQ3dQ4Y!xeC1[!vT,!sc'!xwCS4Z!xz/S4[Q4SQ4UQ4WQ!uV=p-0Q!#?D6RQ1=f!u%$\!#?7Ag01SoS4]!#?ST4<!{v$`!v+&g01TSS4^!sX7f3O6S4_!#GEJ4<Q3d!t$,S4`!#@+Bi2>4__p!#EJ$>!v4&1B!#M]$f0!#E<+29!v5%a!#?s3>f0Q2X!{^+fMO3!wxA!wu/!wrCB!#j@&7O1S4bO2S4cQ!#OX'4b!#OX+JQ1j!s7$S4d!#Oc'4e!s/'f!#N~%!#ON$4b!#ON+!#OH%4g!#OH/!sk,!#OH%4hQ3NQ4ef4Q3MO1S4i!y],1!#O4%U7S4jQ3Pg01UWS4kg01VCS4l!sD%VlS4m!sR$kO2S4nQ!s?$Q!s:&!$h}%2S4o!s9'!}q$pO3S4qO3S4rg01WUS4sO2!zw'O3S4t!#GB2!s+%pf2!}k'O4f!}w+O4S4u!#GRB!{<:!zb:5O6S4v!#H/Hg01XAS4w!uo$>!#H2&4O2S4xO3S4yO3Q3dg01XdS4z!sL&11Q2M!uc%{!{A&O7S4|!{{,!#IiVeg01YGS4}Q4y!#4G&!#Q;H!#JK&!u=&YQ3eO3O3S4~Q3dQ!u,,8O3S50!}C'51O8!#JKH!#JC$!}I1!s%%Bf3!#JQ&!#oF$f!#zM$!#nP%52!#[q$f!$6x%f3O2S53O!s['!s=%!#6X$f!$t+$!{N0!#K+7!~C,V!#]J+!#:l-21!#:l$!~_'PfqO6!~a%i2?!#PW$!~k%?!~q5i2@!sH%!sX%@!sN-!#3/ON!}D0!{{;!#PK&!|%/!|5:!|2Z!yPAh!#Pg,5O2S54!z8'!|j:4O6S55!zX/!{QW^Q1=Q54Q3b!|m$!#8p+!s}+4`!z[P>S56!zX-BQ1[Q33f1!#W'$!#W<%2!#[N$57!#9:,2!z+B>S58f0Q2P!#WV'mfUp+01bO!#WB$!#9LGS59!yFB4cQ4fQ4gQ!#7}&Q!#7v3!y[6Sf!#6c33!yT-!s2-!yV\!#6GC!yS$31O2S5:Q3dQ!#5i,!y;aqQ3dQ5:!#5aP!s[%!#5:&!#57VS5;!#5:6f!#5'&Q3u!#4l&!#4}$<!#4bKS5=!$+1$33!ye$O2S5>!#Y%4oO2O1p+020fXp+01d!#4l&!s+$?!z/:!#4X;S5?!#4[F!uh-!z/+jQ3PQ4k!#>W/4AO2S5@!s:1@O2S5A!s:'nQ4oO3S5BO3S5CO3S5DQ4sO2!sw3!sl3?O2S5EQ4pO3S5FO3Q!#?A15GO3!#6F8RQ1=f4O2S5Hf2!s5&5O2S5I!#6C$!sL%!{s%f3!s\06O2S5Jf6!|:/S5KO4S5L!#HADYnS5M!{CV!#=I$!#gd$!|P$2SO2S5NQ3hO3S5O!s-$!#Gc05P!#>EP!#@\'GO2S5QO3S5RO3S5S!|1$O!#@G+5T!#@GaQ4}Q5R!}_4!#c~\rQ4xO3S5U!ty$N!ux+V!#9mfN!#9m+!#dp'5W!t$+!x=W!#BG$!su+!sSA!uL%!xF-X!#4W$S5Y!#4^Pi2A4__x!s@%Ai2B4__x!sH%Bi2C4__x!sP%CQ!~:4g01ZRS5!$4Q'\f5!#j6$5[!#l&$0!#fx'!#C`&4O2O2Q5[!#C`$\!#C`1!||$]!#C`'4!s7%^f7O2S5_!#<p%8!#<p%`!sD%aQ!tO'f4!#D8-5O2O2f6!tP+6!sl%b!~@%c!#6k3!#6wBA!s+$B!s+$C!#hs'!#Di+!#6z,lO2O1S5dp+01m!#Xq/n!#E'07fnp+0!#}%$bO:!#7G,!#[cB@i2D1A!s3$DQ2{Q3wQ43Q!#d6c4?!#`X&fQ4?!#Q>'!$<|%!$;[$5eO2S5f!#_}9fQ29Q4:Q4?Q5e!#_}%!sX%g!#_}~!#_}'<!#_}+!tE%h!|^+!#Z>95f!#crW4?Q!#c:&5e!#a9$5i!v39!v&%5g!#c2%!#c#~!#c#+5hQ4=Q!#btD5i!#btRQ4JQ!#am'4?!#am+Q!#ah-!#ox<g!#ox3!#a^5Q!#?UG!#fAb3dQ!#j'D1[!u;$j!#`ED!vH/S5j!#`B]!#`8C!#H9;`Q!#_A/!#^lD!#F0&k!#^g+!#LE$!#^g&!#^]6S5lf0Q2\!xV+fI!#^`m!#L7G!#E-1!#\h%g01ZlS5m!s1%[U!sT$jO2S5!#E#$Q4pO3!#DD5o!wA,!#\8D|!#@ze4x!#K[P!#Bw4!#Z>$5p!#Kt/S5q!#Z0c!#Yh+f!#Y]-53!#YQMS5rf0Q2Z!#YT4U!#YT,!yS'Lfm!#Kf`Q59Q!#Kij!#Jp'!y\$Q5nQ5AO3Q5B!yO,5GO3S5s!yJ+!#I\CQ!#GFhQ!xT+t!suC!#FfD!#F-a!z7%!#F-+!#EY+u!z@VA!#EI$!#EA:Q!#DZ+f5O3Q5_Q!#D$05]!#Ct%!#CabS5v!#Cd4!#CR1U!#CR,!{%'7fj!#CRZ!s-$!#CM$xQ42!#CMe@!#CM,@!#CM+QO2S5w!#C@B@Q1Q!$$D&!sX$x!#C@~!#C@6!tE%y!#@ICw!#C@X@!#C@'1Q!#C@%z!#C@9!v&$5x!#C@~!#C@4y!#C@Iz!#C@`@!#C@9!$3N<g!$3N3!#C@5MQ!#A0HQ5kQ!#?+$a!tB+fE!#?+~!#?+5!#>6,!#[R/!#[+%2Q3p!#j`g!#d0B!#YG$!#c}M!#8O,!#>0XQ!#=7$^!$Mj+!xY/!#=7&!w^'Hfi!#=7~!#=7A!#<X,!#o`45If4!#o`;5K!wyE!#;C9!#^iT54O3!#[[$!#^X,!#>5f4!#DY2!#<Qe!#;,,Z!#;,9V!#;,,!xw'7ff!#;,eyQ41!#;,eB!#;,,B!#WT/GO1S5{O2S5|!#;5BBQ5{!#WO&!sX$}!#WO~!#WO7!tE$~!#8>C|!#;5XB!#WO+{!#;5$60!#;59!v&$5}!#;5~!#;54~!#;5H60!#;5`B!$:>/\>!#;7+!$Fs9g!$]s$!#:x+I!$GO$!s\DO6e!#;GP!st,f=!#;GO2fe!#;K_!#Vul_!#6'I!$E3%gO2O3S61!#;<;!ss?!s]%!#wG,!#X/F!#X+'f1!#hb'2gO2S6!#w;'!$Ps%!s=$!$5B2!$7},f!wt,@!wt0!#;[T1!$ug/g01]US63O2S64!tO$eQ59!#Z+$!zH$!s7$?!s\%!s7$Q3>O2S65!sS&!#<LR!#RW'5C!#vZ8AQ!#vA5O3S66!#AmB!#=1$H!#=1-S67O4S68f1Q!$WBF!#uii|O2S69!#ui$6:!#ui4!z%G6:!#=ei!tm%eQ3rO3S6;!t&$9!#=s2!#tE\69!#tE+e!#>r3!vnV!uu%!sr,!sSA;!vw0!#Ud$!#@4TQ!#D$/!#sc,3!#sc$6<!s-&=!#sf&62Q6<!}x'5<f4!$0|'5!$aK$3O2!#V&+3!~>$!sK'5^!$8B$!#V'L!#Am&!#Ac'!~k'7!#AO,7!~u-!#7kB!th%6!$qH%!uH%5!%%p,O2eO>!sR$!#As$zQ40!#AseD!#As,D!#As/5O1S6>O2S6?!#AsBDQ6>!#As%!sX%@!#As~!#As6!tE%A!#>|C?!#AsXD!#As'6>!#As%B!#As9!v&$6@!#As~!#As36A!#AsIB!#As`D!#As/^cQ1}Q20Q1}!$b^%!{^%i!$xe%!#Ap&O3!%/t-!$UQ6f0O2S6C!#VR$!s3%DO7i2E1!$sk$Eg01_A!%@7'!#B?&1S6E!tK+!tH%!t7=6CQ6DO7!sv%p+01EQ20f[O6!se,h!se>2q!#X@%2!tm$FO7!#X|+i!s^A6Fp!$y7'f0!$W`5h!$W`%6GO1S6!$M}&1_Q6G!s>%I!$W]/gO2S6JO1S6K!sQ-J!sQ%LQ!$UK0Q6HQ6IQ6KQ6L!#EYDr!u@,f9!#EZO!t5A!#Y{C!{e4U!#EYY55!#;iAq!|9$!#EC551!$ClN!$Ci-f!~x$3t!#Dp2!$,^,2!$Jp4!#9M0>f0Q2pQ2q!wH-<!$n^/!#E-T!xiH6Q!$E,2nfVp+01c!$E,N!xnYQ5;Q5=f0Q!$?b520!$?b&1fYp+01e!#\ia!v+G!#\`1!#F_9!$=p$!#\N,!$=k85If5!#Fv-M!$FzF!#\uZq!#\_:5Y!#[iZ!v+3!#Bd-4!#B\%N!$7I'S6OQ1[Q3tQ6N!{l-3f4O2S6Pf5!#Bm'6!#Bm$4!#Bm0!|;-4O2O2S6Q!sZ+^f5f6O2S6R!#C,R!#r2$!$x\6mO2O1S6S!{X$!}-18p+0!#:a$cO8!z2-!#;vB@i2F2Zi!s4$FQ6E!#9T$o!#;`+!%5G&f!#;`$eO3S6!%~r'!#8%$1O4e!sg$!#Cl${Q3~!#CleC!#Cl,C!#Cl-2KO1S6UO2S6V!#ClBCQ6U!#Cl&!sX$W!#Cl~!#Cl7!tE$X!#@uCV!#ClXC!#Cl+U!#Cl%Y!#Cl9!v&$6W!#Cl~!#Cl4X!#ClIY!#Cl`C!#rp8!%M&+!#@r24T!v>$K!$0<$_]!&#0$1`=!#@n-Q29O4i2G1ipB012Gp!#_;/AQ!$n[H!#@9+m!t_,!#@9Q!#s6d!s%%!#Xu2EQ4r!#Xu3!#nq=!#9C'!#8t,!s20!#9[7!s+$6M!s[3!#9x/5Q3pO4!$Ya^!$_Y87O6!#`oJ!s/%!$O\$6O2!%2Q,5O1!#a,$ZO3S6[Q!$ZGm!$rC%!#[9$LO2S6\!t#&S6]!#ZRh6\O3Q4}Q6Z!t$+^!#Dq/!#qIa>!z#61Bf5!#;N%0Q6PO!#c1-29!&gI$X!y,$PQ6R!$6j$6Q!$6c6!$-|H>f0Q2kQ27Q!%wT'!#xZ%!$Kh'!#L++!s>%!%d8$!}G+<f]faO9!}K-!#xy~!#xy4!}W8!$Zy%BO2S6_Q5D!}b'!sM26_!#cu8!~$D!$Zc$7O2f8!}R-4!~/H!sh/8!sh2!s2/!#E2,8Q5J!~CI!#E&Y!}R%!#zcM!|rE!|:/Y!|:dCi2H4__x!#U'$Hi2I4__x8!s4$IQ!y+;5ZQ!#F%$!|]$5bO2!#F0,29!$UC$!|]$1^f3!&k/$^f8f9O2!|i&R!&kD&5`!$8{$!#FD&5!#FD-6O2O2!&kn,7!xG$5!#F>;!$9VO!s+$H!s+$If0!}a21nO1O1!#b~1!%kW3n!}n67fZf^p!#cG+=!}x-!#F|CQ1pQ!#FM43!#FM-|Q3}Q2{Q1sQ34O!&<T+!s4$S6`Q1!&6~A!%V=%!%=/'8!%=v$O3S6a!sc$vQ34Q3oQ33O3S6b!&1k1!#]89f1O4!&2$5S6cO2S6dO2S6eO2g01a]g01c5!sb$Q34fxg01dOp!#Z}&g!#@^'dg01e`!t2&!tS$BQ1[!t;$g01foS6fQ18!#MN$g!#EJ%gQ6!$\]$nf1!#QdS!#?s5!$L@'!$Kr,!#r944q!#r97h!#5E1!#qg$!#4Z-p!#r40i!s5/O!$xrw!$r4$!#nFI3eQ4!#=N&5:Q69O3S6j!#?Nh6jQ!$xy7!#?@WcQ!$sc7!v?;j!umM3iQ3hO3!uj+S6k!#qCe!{0$f!$U'$2Uf1Q5<!#T^$lQ1[Q6Pf1O2S6mQ1[Q57!#UT$!%p@&6!#qL$2Uf4Q6=!s\%o!#q&NQ!#T^&!|M%8!&wg%!#q'$!#T`%!#q'MO2i2J2Hx!u\$J!s+$0!#O-G!#^t5lfTp+01a!$|{O6p!t=B!#^wU1n!#^w%1ofW!v1%!$w[`6qO8O5Q2{Q6`Q6eg01gY!#7]%4jQ4LQ!%CZ&p!%jU$!tY-d!#Y[$rO4Q3OQ4LO1S6sO3S6tp!#6A%p+01Xftg01i:Q!s=&p!#6I3jN!sB'O2Q6pQ6qg01k`!t?%6rQ6s!s1+!%XQI!$-r>!|n@`!#~v1!|X?!v5$[f0f0O2!{;%!%[y%O1!wX-!#QfB!%ZsL!#jd>!#atD3q!uKH!~}%!~k'[Q3tQ3t!uV'!}k%f0Q!%Xu%O2!u_MO7O9!#VA$m4S6u!ys6fQ3>O4Q6sO3f0O2g01nBQ33!#^V-!%KB3p,2HL!#<?H!#N92!#;K3!s+0!#Sr%4Q6i!#IQ@!sO,7!#J-0!#I0[!%5wW!#Rt$}O2S6v!#<6Y6v!#Tv+2|!#Tv&w!#9W'g01ob!sr7O!%6fb6w!#<`r6v!sr3!w3:6k!#X]:6O6!$-]Z!s+$!#UB35ZQ6lg020FS6xO2Q6mQ6n!s<$of7!#T{S>f0Q5Z!#EP%,1Sf8!#<j$8!&45%g020cS6yO!#tK$!sQ'!$yO+!sV+2W!sH2i!sH4[!sH2l!sH4`!sH1!&1q&!sH-d!sj2n!sH364!sj2!#L#'!sk,l!sI$6xO2!s$/!#>w&f8!#>o48!#4QLQ!#4E3!#K2%4!#4\2,1SQ6y!s>4!&6~/!sC5i!sC?!$YH&2_!sC5!&5_-!s`5!&5A&6!tw5!&4Y0!#6Z$!s$1f1O2eQ6ug021m!%[&>!sO$O:!#B'-O8Q2{Q6aQ6dQ19Q1xQ6u!#ODIgO1O8Q6gO2O1g023?p!#gW&ip+01j!#O%+f1frf1f0O2O6!#CP/6ae!tM$bQ6cg024k!sW$!wx%!&#a1flO6!#P:$g026<!t:,!t50m!t5&5!uZ04!#Y|&|efj!s4'!s:'6ep+01[!s3$!&,[N35!#AS%fO<ei2K3HIN!t>$Ki2L4HOUT!s4$L!t`%n20010!s#$12!s/&i2M1H!sK$Mi2N5Hstrm!s5$N!sZ+1!sZ3!sU'O3HP!#YZ$O!sSEP3HHD!s3$P!sSEQ3HPV!s3$Q!sSER2HW!s2$R!sRES2HS!s2$S!sRET3Hsp!s3$T!sS?2!sS$U3Hol!sS$Ui2V3Hao!s3$V!w@=!t5'W4Eout!s4$W!sTEX3Ein!s3$X!u8EY2Lh!s2$Y!sREZ2L!uc%Z!sRE[2Lw!s2$[!v7E\2HC!sR$\i2]3HGR!s3$]i2^2MF!s2$^!t?E_3HAG!s3$_!sSE`3HR!z$%`!sSEa3HR!tn%a!sSC!wcEb2Z!xe%b!sRC!s+$F!sxEc2Zs!s2$c!sREd2C!x\%d!umEe2C!x\%e!sREf2C!x\%f!x\Eg3HRL!s3$gi2h3Ha!%c_$hi2i3Ha!sy%ii2j3HS!%|y$ji2k2H!y'%k!uZEl2H!#3x$l!sR'1!sR<m2b!vZ%!#5#$Ei2n1X!s1$ni2o1!s<%oi2p2m!tt%po").
Qed.

(* DI and AF across the stores of a run into the walk's own frame *)
Local Ltac dia_top HDI HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      dia_top HDI HAF M1;
      lazymatch goal with
      | H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          pose proof (DI_st_topS mb M1 X a bs H1 ltac:(unfold DFAST_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topS M1 a bs H1' ltac:(unfold DFAST_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

(* the DI base after dia_top's frame stores agrees with the old one outside the frame [sp - 320, sp) (the
   composition carries the base's agreement with the entry memory,        's SRA) *)
Local Ltac frame_agree :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
          | let x := fresh "x" in let Hx := fresh "Hx" in
            intros x Hx; cbn [in_franges]; rewrite ?length_Z_to_le_bytes in Hx; cbn in Hx; lia ]);
  apply agree_out_refl.

(* the facts a block's reads need, from DI / AF / the spill slots (SPLL, destructed in its order) *)
Local Ltac open_m HDI HAF HSPL :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let MS := fresh "MS" in let MP := fresh "MP" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _); unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  let Zs := fresh "Zs" in let HC := fresh "HC" in let MF := fresh "MF" in let HGRm := fresh "HGRm" in
  pose proof HRZ as (_ & _ & _ & Zs & _ & _ & (_ & _ & _ & MF & HGRm) & HC); unfold mapped in MF;
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF; pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO, DFAST_FRAME6a, DFAST_FR6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a in *;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold amem_rng, SHB, ds6_SIZE, zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (shbase_cells s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2;
  (* both: DFsA6a_1.SPLL's 23 cells, in its order *)
  pose proof HSPL as (L80 & L152 & L184 & L128 & L56 & L72 & L24 & L168 & L144 & L16 & L8 & L160 & L136 & L112
                      & L120 & L48 & L64 & L200 & L208 & L104 & L96 & L88 & L40);
  unfold cell in L80, L152, L184, L128, L56, L72, L24, L168, L144, L16, L8, L160, L136, L112, L120, L48, L64, L200, L208, L104, L96, L88, L40;
  pose proof (ubt_S8 _ _ (UBT_d _ _ _ _ _ _ _ _ _ _ _ HH)) as US8;
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws; pose proof (wf_lbs _ HWF) as Wlbs;
  pose proof (DeflSlow6_1_free.wf_ao _ HWF) as Wao;
  let A01 := fresh "A01" in apartF 0%nat 1%nat A01.

(* a spill read whose value is a shadow address: its bound goes through the division *)
Local Ltac spill_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : rdn sg m (zw a) n = Some (Z_to_le_bytes n _) |- _ =>
          eapply symex_read_le; [exact H |];
          rewrite Z.mod_small; [reflexivity |];
          repeat match goal with H' : context [_ / 2 ^ 3] |- _ => clear H' end;
          change (2 ^ 3) with 8; Z.div_mod_to_equations; lia
      end
  end.


Local Abbreviation FRMSL := (DFsA6a_1.FRMSL sp).
Local Abbreviation SPLL := (DFsA6a_1.SPLL S flush sp).
Local Abbreviation HREGSL := (DFsA6a_1.HREGSL S sp).
Local Abbreviation fp_towerL := (DFsA6a_1.fp_towerL S p zp).
Local Abbreviation IREGSL := (DFsA6a_1.IREGSL S sp).
Local Abbreviation FRETL := (DFsA6a_1.FRETL S sp).
Local Abbreviation FREGSL := (DFsA6a_1.FREGSL S sp).
Local Abbreviation TREGSL := (DFsA6a_1.TREGSL S sp).
Local Abbreviation CREGSL := (DFsA6a_1.CREGSL S sp).
Local Abbreviation MREGSL := (DFsA6a_1.MREGSL S sp).
Local Abbreviation HSPL2 := (DFsA6a_1.HSPL2 S sp).
Local Ltac the_DI := match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.

                      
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
  rewrite ?szwrap32_small by lia;
  repeat first [ rewrite (Z.mod_small _ (2 ^ 64)) by lia | rewrite mod64_negS by lia ];
  lia.

(* the frame facts as cells, for frame_cells across a run's frame stores *)
Local Ltac keep_frame HFRM HSPL :=
  let F := fresh "HFRMc" in pose proof HFRM as F; unfold DFsA6a_1.FRMSL in F;
  destruct F as (F312 & F304 & F296 & F288 & F280 & F272 & F264 & F256 & F248 & F240 & F232 & F224 & F216);
  let K := fresh "HSPLc" in pose proof HSPL as K; unfold DFsA6a_1.SPLL in K;
  destruct K as (K96 & K136 & K128 & K208 & K112 & K120 & K40 & K32 & K24 & K104 & K0 & K8 & K192 & K200
                 & K16 & K144 & K176 & K168 & K160 & K152 & K184 & K88 & K80 & K72 & K64 & K56 & K48).

(* D6U/DeflSlow6u_2's value normalisation, DI forwarding over a run's stores (the keys name each store, last one
   first in the run's order: the list is reversed), and the state equation's closer, on DeflKit6a; here KFrame is a
   store into this walk's own frame (DI_st_topS, both memories) *)
Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16
               | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 ].
Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].
Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].
Local Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KInsH => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_ins_h ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KBlockStart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_block_start ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStrstart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_strstart ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KLookahead => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_lookahead ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KInsert => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_insert ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KSymNext => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_sym_next ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevMatch => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_match ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchAvailable => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_available ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              (* qualified: E1.BuildTreeLib (imported) has its own KFc *)
              | DeflSlow6_1_free.KFc ?t ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_fc ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a t i v v' H1 ltac:(cbn [toff]; lia) ltac:(cbn [tsize]; lia) ltac:(mod_side)) as H2 end
              | KPrev ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_prev ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KHead ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_head ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFrame => pose proof (DI_st_topS m1 M1 X a bs H1 ltac:(unfold DFAST_FR6a; lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Local Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.
Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.
Local Ltac eq_DI := lazymatch goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end.

(* AF across a run's stores: into this walk's frame, or inside GDo (the state, the arrays, the pending buffer) *)
Local Ltac gdo_sub := unfold GDo; repeat first [ apply sub_franges_here; cbn; unfold ds6_SIZE, zsl_SIZE in *; lia
                                              | apply sub_franges_later ].
Local Ltac af_fwd_rec HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      af_fwd_rec HAF M1;
      lazymatch goal with H1 : AF6a _ _ _ _ _ _ _ M1 |- _ =>
        let H2 := fresh "HAF" in
        first [ pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold DFAST_FR6a; lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2
              | pose proof (AF_wbytes ROM mem S p zp ds flush ra sp K FR HA (ds_strm ds) M1 a bs H1 ltac:(lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; gdo_sub) ltac:(lia)) as H2 ];
        clear H1
      end
  | _ => let H := fresh "HAF" in pose proof HAF as H
  end.

(* a run's end with frame stores: DI / AF across them, FRMSL / SPLL / the extra cells, the register facts *)
Local Ltac st_fin HDI HAF EXTRA REGS :=
  clear_aparts;
  let HB0 := fresh "HB0" in let HB1 := fresh "HB1" in
  assert (HB0 : 0 <= sp - 320) by lia; assert (HB1 : sp - 320 + 320 <= 2 ^ 64) by lia;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    dia_top HDI HAF M;
    lazymatch goal with H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M _ |- _ =>
      exists R, mb, M; split; [exact Hms|];
      split; [the_DI|]; split; [the_AF|]; split; [frame_agree|];
      split; [unfold DFsA6a_1.FRMSL; repeat split; frame_cells|];
      split; [unfold DFsA6a_1.SPLL; repeat split; frame_cells|];
      EXTRA; REGS HR Hfr
    end
  end.

(* the state and the pending buffer lie on one side of the image *)
Lemma img_SL : S + 5968 <= IMG6A_LO \/ IMG6A_HI <= S.
Proof.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _).
  apply img_apartL; [| lia]. intros x Hx Hi.
  exact (zrh_img _ _ _ _ _ _ _ HL x ltac:(unfold ZRF; cbn [in_franges]; right; left; unfold ds6_SIZE; lia) Hi).
Qed.
Lemma img_PBL : PB + PBL <= IMG6A_LO \/ IMG6A_HI <= PB.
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
      pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _ & _ & _ & AS5 & _);
      unfold amem_rng, SHB, HIGHMEM_LO, IMG6A_LO, IMG6A_HI, ds6_SIZE in IS, IP, AS1, AS5;
      change (2 ^ 3) with 8 in *; change (2 ^ 2) with 4 in *; Z.div_mod_to_equations; lia
  end.

(* a read of one of the two .got slots *)
Local Ltac got_rd :=
  lazymatch goal with |- exists bs, rdn ?sg ?m (zw ?a) 8 = Some bs /\ bytes_le_to_Z bs = ?v =>
    match goal with H : cell sg m ?a0 8 _ |- _ =>
      replace (zw a) with (zw a0) by (f_equal; lia);
      eapply (cell_read_at sg m a0 8 _ v H); rewrite Z.mod_small by (cbn; lia); reflexivity
    end
  end.

(* a read of a code table's byte at index i, by its cells fact C (the hook's cells_range_auto has no table bound) *)
Local Ltac tab_rd C i :=
  lazymatch goal with |- exists bs, rdn ?sg ?m (zw ?a) 1 = Some bs /\ bytes_le_to_Z bs = ?v =>
    eapply (bytes_read_at sg m _ _ _ i a v C);
      [ lia | first [ pose proof (length_code_bound i); lia | pose proof (dist_code_bound i); lia ]
      | lia | first [ reflexivity | assumption | symmetry; assumption ] ]
  end.

(* a 2-byte tree count read (stride 4: the hook reads strides 1 and 2 only), by its cell fact CF *)
Local Ltac tr_rd CF :=
  lazymatch goal with |- exists bs, rdn ?sg ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = ?v =>
    lazymatch type of CF with cell _ _ ?a0 _ _ =>
      replace (zw a) with (zw a0) by (f_equal; change (2 ^ 2) with 4 in *; lia);
      (* no cbn here: it would unfold a table inside the index *)
      eapply (cell_read_at sg m a0 2 _ v CF); rewrite Z.mod_small by (change (8 * Z.of_nat 2) with 16; lia);
      reflexivity
    end
  end.

(* a closer for a run's side goals only, never the main goal (the one with the run's regs_ok): a failing lia on the
   main goal searches the whole open_m context *)
Local Ltac side_only tac := lazymatch goal with _ : regs_ok _ _ _ |- _ => idtac | |- _ => tac end.

(** * The heap Section (DFsA6a_30's), with longest_match's contract *)
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
Variable AHEAPa : ABase.alayout -> footprint -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate ->
                  list ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : ABase.alayout) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate) (LB : list ABase.ablock)
          (CI : list (Z * Z)).
Hypothesis HFRAME : FrameHeapA.aheap_frame_a AHEAPa CI.
Hypothesis HATOP : RunConst.ATOP + 4096 + K <= sp.
Hypothesis HLIVE : DeflBlkApiF6a.lz_live LB S p zp ds.
Hypothesis LMR : LmatchApi6a.longest_match_run6aF.

Local Abbreviation linv_step1 := (DFsA6a_30.linv_step1 ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                    HFRAME HATOP HLIVE).
Local Abbreviation FKEEP_all := (DFsA6a_30.FKEEP_all ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                   HFRAME HATOP HLIVE).

(** * LMDIF from longest_match's contract (DSlA6a_34.lmdi_okL at deflate_fast's frame) *)
Lemma lmdif_okF : DFsA6a_22.LMDIF ROM mem S p zp ds flush ra sp RNG AHEAPa L st LB.
Proof.
  unfold DFsA6a_22.LMDIF. intros mem0 m1 m X regs0 regs hh HL0 HLO HCR A11.
  pose proof HL0 as (HA0 & _ & _ & HDI & HAF & _).
  pose proof HDI as (_ & _ & (Ews & Ehs & Elbs)).
  destruct HLO as (Hwb & Hpb & Hs0 & Hs258 & Hwm & Hpl & Hnice & Hlook & Hgood & Hchain & _ & Hcur & Hvis & _).
  rewrite Ews in Hwb, Hpb, Hs258, Hwm.
  pose proof HCR as (C10 & C1 & C2 & _).
  destruct (DeflCallLmF6a.call_lm6aF ROM mem0 S p zp ds flush ra sp K FR RNG HA0
              ltac:(unfold DFAST_FRAME6a, DFAST_FR6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.TFB_FRAME6a, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.TreesApiF6a.BT_FRAME6a, LmatchApi6a.LM_FRAME6a; lia) ltac:(unfold DFAST_FR6a; lia)
              LMR HF regs m1 m X hh ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast + 0xa10)) : word) HDI HAF
              ltac:(apply ret_ok_even; reflexivity) Hwb Hpb Hs0 Hs258 Hwm Hpl Hnice Hlook Hgood Hchain Hcur Hvis
              C1 C2 C10 A11)
    as (R & m' & ms & Hms & Ems & HDI' & HAF' & K' & R10 & Hfr).
  exists R, m', ms. split; [exact Hms|]. split; [exact Ems|].
  split; [exact (linv_step1 mem0 m1 m X regs0 m' (set_match_start X ms) HL0 HDI' HAF' (FKEEP_all _ _ K')
                   ltac:(dsred; lia))|].
  split; [exact R10 | exact Hfr].
Qed.

End Walk.
End FXG.
