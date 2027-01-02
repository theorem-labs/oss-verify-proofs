(*                   (zlib 1.4): the P twin of flush's 1.4             (                                ) on the dsl plain 1.4 image, by        's route:
   tablify value mode against a table of AddrP names with flush-1.4 values (                    every deflate function of the driver is
   placed in flush's 1.4 image by content) +                  (6 -> 6p names, s6_segs -> DPImg.psegs, DS6 ->           ). The statements and
   proofs are flush's 1.4 ones. *)
                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table                          md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod BitsLib BuildTreeLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel ScanModel SendModel TreesTab CompressModel
  BuildTreeModel GenBitlenModel RefSendTree3 RefSendTree4 RefFlushBlk9 RefFlushBlk11.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import TreesRod6p Callee6p TreesApi6p FillWin6Dp CompressBlk6_1p CompressBlk6_4p BuildTree6_10p TrFlushBits6p TrStored6p TrInit6p SendTree6_1p SendTree6_5p TFB6_1p TFB6_2p TFB6_3p TFB6_4p TFB6_5p TFB6_6p TFB6_7p TFB6_8p TFB6_9p.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_TFB6_10p () := KReplay.lz_vm "#$@2C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C!t/V4D17b3D6P7TFB6_1p2FI!sniKR!snf8p3KR3!vz25Logic3and!w=4!sA%2eq00C8!w5VPropExec4getrK!xdD!yy>1Z!yr/!tk-4True01C9!tmU2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3add!sC<2le!u-@1!s`>t!tA=pow!wT:x00I!wTV6CatSim6msteps!{F^2DP5DPImg5psegs!y0amkst!{@`6Segs6p7s6p_romC<!sr^8!||%0p3FXG4Walk2ZR!#49;4bool00!z9Z9!z9%Tac6reg_inK!t6<list!{e4!sF31K!tvA2!tvZ7BitsLib2B!#40`:TreesRod6pAtrees_rod_clear6p!tjZ6MemRel9!s7$_out!#6jg3GFB!t_a6mappe!#39<3subC!#7+7notK!#;AB!x8c3BRH!siZ8DSLayout8dsl_SIZE!soc=p_pending_buf!#5H8or!|t\!wW&;sub_franges!v\b6BR!z$$!unb;dsl_scalars!src:dsl_arraysC!#ALe9TreeM!s0$tree_len!tqd9dsl!xW$A!wEb8BR_cells!y#a4cell!|x<3na!#6o>!sE$1C!#EWr:ds!{r'!t&t9ds_bi_buf!t%t;!t%%valid!w[a5!xG%!tof6ZIface7arr_getI!#B~>0!v0t>!x7,!w8$!{XZ!}=$em9!~8%_fcK!tws7!~>$id!{3i!#3>+4toff!syq5tsizeC!uxyfc!wjjdl!tpzdl!xk}2!t%}3!#A9;>pow_pos_nonnegI!#OB<0!sj<:pow!sf+!sJ&9micromega:ZM!s1';!s_%!uQ$!#VZ=!#Go$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!#L\>!uq$1!vX<8B!uJ&C!yI@CZ!sT$Checker_sound!#W#72eq!#N:C1!t:A=!t:0C!yw<4find!#JV78eq_ind_r!#4,s?ds_dyn_l!#45%!t/|d!t/{=ds_bl_!t,^!#Qz1Api6p9TFB_FRAME!sxk:call_fram!#\>,5Lists7ListDef6Forall01I!#BFY!#Vr$8sidecond!#Mm\!so'c_deno!#L|Z!#XR+3mkEC!#H>;app!t0d6NoVa!#E4X!#Ux4tfF!uieF0'!wEa9scs!wFj=!yp%_of_rev!#5?73and!#e?gedK!skd4e!#9F$!soj3!sok1!wPd7pins_ok!#=r<prod00I!u$j0K!t7A1C!#4;93nth!#@}E8!sJF5!#>3H3!sqF!#?lE7!t<I!tc7!#E&:2!syD5Psatz06!sOK2!tLN!#Aj6!#Ej+3!sD@1!vrF6!vrE4!y<,7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&e!#I~;;le_preorder!|E<:comparison!{Z>!sL/2!#5Bevv!~od8vb_goals!uQ<3nat!#Wmh;LmatchModel8pb_range!#E&~!#T'$!#Cy~!t,i8TreesTab>bl_!z#$_bound!y9e3vf!#9'd8f!y:&!sperg!z+&!#@%_6region!#ute;symex!#N?$!#x'rzC!#E,fDirsK!#COaym!$,M%!#IQa6sentry!#>][!t_5!#JAa3run!xre!uK$!t_%!#JD;6length!#fj=N00C!$,[?;bv_unsigned!sPA5bv_eq!v9a7regs_ok!sla6s_reg!~We7changed!soesr_pi!#s9[!uM&5sr_!#mf\!v9&inv!v~d4s_pc!sia9mem!#Nf_!v2+_log!zWA4BvWf!#]?9x!#IC-!#\+1tra!wyc6sr_ge!#QBd:!$/6$_sub".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Local Opaque length_code_a dist_code_a extra_lbits_a base_length_a extra_dbits_a base_dist_a
             static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl bl_order_a extra_blbits_a.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.PropExec.FPState}.
Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (buf : option Z) (bufp len last : Z).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation SP := (sp - 64).
Local Abbreviation BRm := (BR6p F mem0 S p PBL).

Hypothesis HH : FBH F mem0 mem S p PBL ds ra sp buf bufp len last.

Let MEMSET : memset_run6p := fbh_mset _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let MEMCPY : memcpy_run6p := fbh_mcpy _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLb : BRH F S p PBL := fbh_L _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HFS : sub_franges F S dsl_SIZE := fbh_FS _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hret : ret_ok ra := fbh_ret _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HBR0 : BRm mem ds := fbh_br _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hbinv : BINV PBL ds := fbh_binv _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRC0 : trees_rod_clear6p mem := fbh_rod _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hlast : 0 <= last <= 1 := fbh_last _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hlen : 0 <= len < 2 ^ 32 := fbh_len _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hcf : call_frame F mem S PB PBL sp TFB_FRAME := fbh_fr _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HPBL : 0 < PBL := fbh_pbl _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsp : TFB_FRAME <= sp <= 2 ^ 63 := proj1 Hcf.
(* [comment removed for export] *)
Local Abbreviation GFB := (TFB6_1p.GFB S p PBL sp).
Local Abbreviation FI := (TFB6_1p.FI F mem0 mem S p PBL sp).
Local Abbreviation Fmin := TFB6_1p.Fmin.
Local Abbreviation KR := (TFB6_1p.KR S sp last).
Local Abbreviation VB := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.TFB6_1p.VB.
Local Abbreviation FBv := TFB6_1p.FBv.
Local Abbreviation KPN := TFB6_1p.KPN.
Local Abbreviation KR3 := (TFB6_8p.KR3 S bufp len).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac nf := cbn [TFB6_1p.tfF].

(* [comment removed for export] *)
Local Ltac fb_read :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      lazymatch v with
      | pb ?tt ?i =>
          match goal with H : cells sg m ?P 4 2%nat ?len (arr_get tt) |- _ =>
            eapply (pb_read4m sg m P len tt i a H); [lia | lia] end
      | arr_get bl_order_a ?i =>
          match goal with H : cells sg m ?P 1 1%nat _ (arr_get bl_order_a) |- _ =>
            eapply (bytes_read_at sg m P _ (arr_get bl_order_a) i a _ H); [lia | pose proof (bl_order_bound i); lia | lia | reflexivity] end
      end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | rewrite zw_u; reflexivity
            | nf; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | nf; fb_read
            | zcond_close
            | nf; symex_read_auto
            | nf; symex_store_auto
            | nf; symex_sok_auto
            | intros; nf; first [apply pb_range | apply bl_order_bound] ].

(* [comment removed for export] *)
Local Ltac run C fuel dirs rds pins pv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.TFB6_10p.FXG.Walk.VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (TFB6_1p.tfF X) F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
(* [comment removed for export] *)
Local Ltac runv C fuel dirs rds pins pv rv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.TFB6_10p.FXG.Walk.VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs C fuel dirs rdv pinsv vbv NoRegions pv rv (TFB6_1p.tfF X) F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_dbg C fuel dirs rds pins pv :=
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.TFB6_10p.FXG.Walk.VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex_dbg DPImg.psegs C fuel dirs rdv pinsv vbv NoRegions pv (mkst regs pc m s6p_rom)
  end.

(* [comment removed for export] *)
Local Ltac open_br6p HB :=
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let C40 := fresh "C40" in let C16 := fresh "C16" in let C5936 := fresh "C5936" in let C5940 := fresh "C5940" in
  let Cpb := fresh "Cpb" in
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HB) as (C40 & C16 & C5936 & C5940 & Cpb); dsred in C40; dsred in C5940; dsred in C5936; dsred in Cpb;
  let TLc := fresh "TLc" in let TLd := fresh "TLd" in let TDd := fresh "TDd" in let BLc := fresh "BLc" in let BLd := fresh "BLd" in
  pose proof (arrays_fc DPImg.psegs _ _ _ TL Har) as TLc; pose proof (arrays_dl DPImg.psegs _ _ _ TL Har) as TLd;
  pose proof (arrays_dl DPImg.psegs _ _ _ TD Har) as TDd;
  pose proof (arrays_fc DPImg.psegs _ _ _ TB Har) as BLc; pose proof (arrays_dl DPImg.psegs _ _ _ TB Har) as BLd;
  rewrite ?SendTree6_1p.tree_dl_set_bi_buf in TLd; rewrite ?SendTree6_1p.tree_dl_set_bi_buf in TDd;
  rewrite ?SendTree6_1p.tree_fc_set_bi_buf in TLc; rewrite ?SendTree6_1p.tree_fc_set_bi_buf in BLc; rewrite ?SendTree6_1p.tree_dl_set_bi_buf in BLd;
  cbn [toff tsize tree_fc tree_dl] in TLc, TLd, TDd, BLc, BLd;
  replace (S + 212 + 2) with (S + 214) in TLd by lia; replace (S + 2504 + 2) with (S + 2506) in TDd by lia;
  replace (S + 2748 + 2) with (S + 2750) in BLd by lia;
  let Hsp' := fresh "Hsp'" in pose proof Hsp as Hsp'; unfold TFB_FRAME in Hsp';
  let HPBL' := fresh "HPBL'" in pose proof HPBL as HPBL';
  let Hcf' := fresh "Hcf'" in let HfS := fresh "HfS" in let HfP := fresh "HfP" in
  pose proof Hcf as Hcf'; destruct Hcf' as (_ & _ & _ & HfS & HfP); unfold TFB_FRAME, dsl_SIZE in HfS, HfP.

(* [comment removed for export] *)
Local Ltac open_fi HF :=
  let HB := fresh "HB" in let HRC := fresh "HRC" in let HAG := fresh "HAG" in let MF := fresh "MF" in let HGR := fresh "HGR" in
  pose proof HF as HF'; destruct HF' as (HB & HRC & HAG & MF & HGR); unfold mapped in MF; open_br6p HB.

(* [comment removed for export] *)
Local Ltac wr_tower MS MP :=
  repeat (apply wr_ok_wbytes;
          [ | let x := fresh "x" in let Hx := fresh "Hx" in
              intros x Hx; rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
              first [ apply MS; lia | apply MP; lia ]
            | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
  apply wr_ok_refl.

(* [comment removed for export] *)
Local Ltac ag_tower HAG :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold TFB6_1p.GFB;
              first [ apply sub_franges_here; unfold dsl_SIZE; cbn; lia | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
  exact HAG.

(* [comment removed for export] *)
Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [reflexivity | assumption | f_equal; lia | f_equal; f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); lia
                  | rewrite zw_u; assumption
                  | lazymatch goal with |- zw ?a = zw ?b =>
                      lazymatch isZcst a with true => lazymatch isZcst b with true =>
                        apply bv_eq; vm_compute; reflexivity end end end ] end
        | idtac ].
Local Ltac regs_of HR Hfr := repeat split; reg1 HR Hfr.
(* [comment removed for export] *)
Local Ltac cnt_reg HR :=
  lazymatch goal with |- getr ?R ?r = _ =>
    let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
    rewrite ?lxor_ltb1 by lia; rewrite ?Z.eqb_refl;
    try (replace (_ =? _) with false by (symmetry; apply Z.eqb_neq; lia));
    vm_compute; reflexivity
  end.
Local Ltac kregs HR Hfr := unfold TFB6_1p.KR; regs_of HR Hfr.
Local Ltac kd H := destruct H as (K8 & K9 & K21 & K22 & K2).

(* [comment removed for export] *)
Local Ltac vcongr := first [ reflexivity | apply pb_mod16 | apply szwrap32_mod16 | rewrite szwrap32_mod16; reflexivity
                           | rewrite Z.mod_mod by lia; reflexivity
                           | rewrite szwrap32_mod16, wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity
                           | apply mod16_congr; lia
                           | apply mod16_up; lia
                           | rewrite land16_mod; first [apply mod16_congr; lia | apply mod16_up; lia]
                           | rewrite ?szwrap32_mod16, ?Z.mod_mod by lia; first [apply mod16_congr; lia | apply mod16_up; lia] ].
Local Ltac vwrap := first [ reflexivity | apply pb_wrap16 | symmetry; apply wrap16_id; lia
                          | rewrite wrap16_mod'; first [reflexivity | apply mod16_congr; lia | apply mod16_up; lia]
                          | rewrite wrap16_mod', szwrap32_mod16; reflexivity
                          | rewrite wrap16_mod', wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity
                          | apply wrap16_id'; lia
                          | apply land16_wrap16; first [apply mod16_congr; lia | apply mod16_up; lia] ].
Local Ltac vrange := first [ apply pb_range | lia | apply Z.mod_pos_bound; lia | apply land16_range ].
Local Ltac rbm := first [ assumption | apply szwrap16_mod; assumption | apply szwrap16_mod; lia
                        | lazymatch goal with H : SendTree6_1p.RBr _ _ _ |- _ => exact H end
                        | apply Z.mod_small; lia ].

Local Ltac st_flush vnorm :=
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); st_eq;
  [ vnorm; f_equal;
    [ f_equal; [lia | apply byte0_eq; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr]]
    | lia
    | apply byte1_eq2; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr] ]
  | lia
  | first [reflexivity | vnorm; apply srl_eq'; [vrange | vwrap | lia]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia] ].
Local Ltac rb_flush r HR vnorm :=
  unfold SendTree6_1p.RBr; let A := fresh "A" in symex_reg HR r as A; rewrite A, u_zw, mod_pow2_mod_pow2 by lia;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_buf;
  vnorm; apply srl_eq'; [vrange | vwrap | lia].
Local Ltac bv_flush r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia.
Local Ltac st_keep vnorm :=
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); st_eq;
  [ reflexivity
  | reflexivity
  | first [reflexivity | vnorm; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); lia] ].
Local Ltac rb_keep r HR vnorm :=
  unfold SendTree6_1p.RBr; let A := fresh "A" in symex_reg HR r as A; rewrite A, u_zw, mod_pow2_mod_pow2 by lia;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_buf;
  vnorm; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr].
Local Ltac bv_keep r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); lia.
Local Ltac sll_flush r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; f_equal; lia.
Local Ltac sll_keep r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); f_equal; lia.

(* [comment removed for export] *)
Local Ltac site_fin Hms HR Hfr HB HRC HAG MF HGR MS MP tst tregs :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      br_fwd HB M;
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [eapply BR_eqst; [exact HB2|]; clear HB2; tst
                        | split; [ apply (trees_rod_clear_wr R6p _ _ HRC); wr_tower MS MP
                                 | split; [ ag_tower HAG
                                          | split; [ intros x Hx; repeat apply wbytes_grows; apply MF; exact Hx
                                                   | intros x Hx; repeat apply wbytes_grows; apply HGR; exact Hx ] ] ] ]
                 | tregs ]
      end
  end.
(* [comment removed for export] *)
Local Ltac site_finx Hms HR Hfr HB HRC HAG MF HGR MS MP tst tregs :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      br_fwd HB M;
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [eexists; eapply BR_eqst; [exact HB2|]; clear HB2; tst
                        | split; [ apply (trees_rod_clear_wr R6p _ _ HRC); wr_tower MS MP
                                 | split; [ ag_tower HAG
                                          | split; [ intros x Hx; repeat apply wbytes_grows; apply MF; exact Hx
                                                   | intros x Hx; repeat apply wbytes_grows; apply HGR; exact Hx ] ] ] ]
                 | tregs ]
      end
  end.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition X6pof (X : deflate_state) (mb : Z) : deflate_state :=
  set_opt_len X (wrap64 (ds_opt_len X + 3 * (mb + 1) + 5 + 5 + 4)).
Definition OLB (X6 : deflate_state) : Z := Z.shiftr (wrap64 (ds_opt_len X6 + 3 + 7)) 3.
Definition SLB (X6 : deflate_state) : Z := Z.shiftr (wrap64 (ds_static_len X6 + 3 + 7)) 3.
Definition OLB0 (X6 : deflate_state) : Z :=
  if (SLB X6 <=? OLB X6) || (ds_strategy X6 =? Z_FIXED) then SLB X6 else OLB X6.

Lemma opt_len_set_opt_len : forall s v, ds_opt_len (set_opt_len s v) = v. Proof. intros; destruct s; reflexivity. Qed.
Lemma static_len_set_opt_len : forall s v, ds_static_len (set_opt_len s v) = ds_static_len s. Proof. intros; destruct s; reflexivity. Qed.
Lemma strategy_set_opt_len : forall s v, ds_strategy (set_opt_len s v) = ds_strategy s. Proof. intros; destruct s; reflexivity. Qed.

Lemma strategy_X6pof : forall X mb, ds_strategy (X6pof X mb) = ds_strategy X.
Proof using . intros. unfold X6pof. apply strategy_set_opt_len. Qed.

Lemma OLB_eq : forall X mb, 0 <= ds_opt_len X -> 0 <= mb ->
  OLB (X6pof X mb) = ((ds_opt_len X + (mb * 2 ^ 1 + mb) + 27) mod 2 ^ 64) / 2 ^ 3.
Proof using .
  intros X mb H0 Hmb. unfold OLB, X6pof. rewrite opt_len_set_opt_len. rewrite !wrap64_mod. rewrite Z.shiftr_div_pow2 by lia.
  set (A := ds_opt_len X + 3 * (mb + 1) + 5 + 5 + 4). rewrite <- (Z.add_assoc (A mod 2 ^ 64) 3 7).
  rewrite Z.add_mod_idemp_l by lia. f_equal. f_equal. subst A. lia.
Qed.
Lemma SLB_eq : forall X mb, SLB (X6pof X mb) = ((ds_static_len X + 10) mod 2 ^ 64) / 2 ^ 3.
Proof using . intros X mb. unfold SLB, X6pof. rewrite static_len_set_opt_len, wrap64_mod, Z.shiftr_div_pow2 by lia. f_equal. f_equal. lia. Qed.
Lemma OLB_range : forall X6, 0 <= OLB X6 < 2 ^ 61.
Proof using .
  intros X6. unfold OLB. rewrite wrap64_mod, Z.shiftr_div_pow2 by lia.
  pose proof (Z.mod_pos_bound (ds_opt_len X6 + 3 + 7) (2 ^ 64) ltac:(lia)). split; [apply Z.div_pos; lia|].
  apply Z.div_lt_upper_bound; [lia|]. change (2 ^ 3 * 2 ^ 61) with (2 ^ 64). lia.
Qed.
Lemma SLB_range : forall X6, 0 <= SLB X6 < 2 ^ 61.
Proof using .
  intros X6. unfold SLB. rewrite wrap64_mod, Z.shiftr_div_pow2 by lia.
  pose proof (Z.mod_pos_bound (ds_static_len X6 + 3 + 7) (2 ^ 64) ltac:(lia)). split; [apply Z.div_pos; lia|].
  apply Z.div_lt_upper_bound; [lia|]. change (2 ^ 3 * 2 ^ 61) with (2 ^ 64). lia.
Qed.

Definition zC : cfg := CFG FBv [] [EVar 50%nat] [(addr! (AddrP.f__tr_flush_block + 0x4f0)); (addr! (AddrP.f__tr_flush_block + 0x4fc)); (addr! (AddrP.f__tr_flush_block + 0x528)); (addr! (AddrP.f__tr_flush_block + 0x59c))] [].

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition ZR (R : bvmap 5 word) (mb slb olb0 : Z) : Prop :=
  KR R /\ KR3 R /\ getr R 10 = zw mb /\ getr R 11 = zw slb /\ getr R 13 = zw olb0.

Local Ltac szside EO ES mb X := replace (mb * 2 ^ 1 + mb + ds_opt_len X + 27) with (ds_opt_len X + (mb * 2 ^ 1 + mb) + 27) by lia; rewrite <- ?EO, <- ?ES.
Local Ltac sz1_fin Hms HR Hfr HB HRC HAG MF HGR MS MP :=
    lazymatch type of Hms with
    | msteps _ _ (mkst ?R _ ?M _) =>
        lazymatch M with
        | wbytes ?M0 (zw ?a1) (Z_to_le_bytes 8 ?v1) =>
            rewrite (Z_to_le_bytes_eqm 8 v1 (wrap64 v1)) in Hms by (rewrite wrap64_mod; cbn [Z.of_nat Z.mul Pos.mul]; rewrite Z.mod_mod by lia; reflexivity);
            let H1 := fresh "HBR" in
            pose proof (BR_st_opt_len _ _ _ _ F mem0 S p PBL HLb HFS M0 _ (wrap64 v1) HB) as H1;
            exists R, (wbytes M0 (zw a1) (Z_to_le_bytes 8 (wrap64 v1))); split; [exact Hms|]; clear Hms;
            split; [ split; [eapply BR_eqst; [exact H1|]; clear H1; unfold X6pof; f_equal; f_equal; lia
                          | split; [ apply (trees_rod_clear_wr R6p _ _ HRC); wr_tower MS MP
                                   | split; [ ag_tower HAG
                                            | split; [ intros x Hx; repeat apply wbytes_grows; apply MF; exact Hx
                                                     | intros x Hx; repeat apply wbytes_grows; apply HGR; exact Hx ] ] ] ]
                   | ]
        end
    end.

Local Ltac zreg HR Hfr EO ES mb X :=
  lazymatch goal with |- getr ?R ?r = _ =>
    tryif (rewrite (Hfr r) by reflexivity) then assumption
    else (let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal; try (szside EO ES mb X);
          first [reflexivity | lia | symmetry; exact ES | symmetry; exact EO])
  end.
Local Ltac zregs HR Hfr EO ES mb X :=
  split; [ unfold ZR; split; [kregs HR Hfr|]; split; [unfold TFB6_8p.KR3; regs_of HR Hfr|]; repeat split; zreg HR Hfr EO ES mb X
        | fr_weak Hfr ].

Lemma sz1_blk : forall regs m1 m X mb,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 -> getr regs 10 = zw mb -> 0 <= mb <= 18 ->
  0 <= ds_opt_len X < 2 ^ 64 -> 0 <= ds_static_len X < 2 ^ 64 -> 0 <= ds_strategy X <= 4 ->
  let X6 := X6pof X mb in
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f__tr_flush_block + 0x4b0)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f__tr_flush_block + 0x4f0)) : word) m' s6p_rom)
    /\ FI m1 m' X6 /\ ZR R mb (SLB X6) (OLB0 X6)
    /\ (forall r : reg, reg_in r [11; 12; 13; 14]%bv = false -> getr R r = getr regs r).
Proof using HFS HLb HPBL Hlast Hlen Hsp.
  intros regs m1 m X mb HF HK (P18 & P19 & P20) Hbufp P10 Hmb Hol Hsl Hst. cbv zeta.
  open_fi HF. kd HK.
  pose proof (dsl_opt_len _ _ _ _ _ _ _ _ Hsc) as Col. pose proof (dsl_static_len _ _ _ _ _ _ _ _ Hsc) as Csl.
  pose proof (dsl_strategy _ _ _ _ _ _ _ _ Hsc) as Cst.
  pose proof (OLB_eq X mb ltac:(lia) ltac:(lia)) as EO. pose proof (SLB_eq X mb) as ES.
  pose proof (OLB_range (X6pof X mb)) as RO. pose proof (SLB_range (X6pof X mb)) as RS.
  unfold OLB0. rewrite strategy_X6pof. unfold Z_FIXED.
  destruct (Z.leb_spec (SLB (X6pof X mb)) (OLB (X6pof X mb))) as [C1|C1]; cbn [orb].
  - run zC 30%nat [true] [RVal (EVar 45); RVal (EVar 46)]
        (KPN ++ [(18, EVar 38); (19, EVar 39); (20, EAdd (EVar 32) (ELit 2047)); (10, EVar 43)])
        [S; PB; 0; 0; 0; last; len; bufp; SP; 0; 0; mb; 0; ds_opt_len X; ds_static_len X] X.
    all: try (szside EO ES mb X; exact C1).
    sz1_fin Hms HR Hfr HB HRC HAG MF HGR MS MP. zregs HR Hfr EO ES mb X.
  - destruct (Z.eqb_spec (ds_strategy X) 4) as [C2|C2].
    + run zC 30%nat [false; false] [RVal (EVar 45); RVal (EVar 46); RVal (EVar 47)]
          (KPN ++ [(18, EVar 38); (19, EVar 39); (20, EAdd (EVar 32) (ELit 2047)); (10, EVar 43)])
          [S; PB; 0; 0; 0; last; len; bufp; SP; 0; 0; mb; 0; ds_opt_len X; ds_static_len X; ds_strategy X] X.
      all: try (szside EO ES mb X; lia).
      sz1_fin Hms HR Hfr HB HRC HAG MF HGR MS MP. zregs HR Hfr EO ES mb X.
    + run zC 30%nat [false; true] [RVal (EVar 45); RVal (EVar 46); RVal (EVar 47)]
          (KPN ++ [(18, EVar 38); (19, EVar 39); (20, EAdd (EVar 32) (ELit 2047)); (10, EVar 43)])
          [S; PB; 0; 0; 0; last; len; bufp; SP; 0; 0; mb; 0; ds_opt_len X; ds_static_len X; ds_strategy X] X.
      all: try (szside EO ES mb X; lia).
      sz1_fin Hms HR Hfr HB HRC HAG MF HGR MS MP. zregs HR Hfr EO ES mb X.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition SZPC (sto sta : bool) : word :=
  if sto then ((waddr! (AddrP.f__tr_flush_block + 0x4fc)) : word) else if sta then ((waddr! (AddrP.f__tr_flush_block + 0x528)) : word) else ((waddr! (AddrP.f__tr_flush_block + 0x59c)) : word).

Lemma sz2_blk : forall regs m1 m X mb slb olb0,
  FI m1 m X -> ZR regs mb slb olb0 -> (bufp = 0 \/ 0 < bufp < 2 ^ 64) -> 0 <= mb <= 18 ->
  0 <= slb < 2 ^ 61 -> 0 <= olb0 < 2 ^ 61 -> 0 <= ds_bi_valid X <= 16 ->
  let sto := (len + 4 <=? olb0) && negb (bufp =? 0) in
  let sta := slb =? olb0 in
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f__tr_flush_block + 0x4f0)) : word) m s6p_rom) (mkst R (SZPC sto sta) m s6p_rom)
    /\ ZR R mb slb olb0 /\ (sto = false -> getr R 12 = zw (ds_bi_valid X))
    /\ (forall r : reg, reg_in r [12]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL Hlast Hlen Hsp.
  intros regs m1 m X mb slb olb0 HF (HK & (P18 & P19 & P20) & P10 & P11 & P13) Hb Hmb Hslb Holb Hbv. cbv zeta.
  open_fi HF. kd HK. unfold SZPC.
  destruct (Z.eqb_spec bufp 0) as [Eb|Eb]; cbn [negb andb].
  - rewrite Bool.andb_false_r.
    destruct (Z.eqb_spec slb olb0) as [Es|Es].
    + run zC 20%nat [true; false] [RVal (EVar 35)]
          (KPN ++ [(18, EVar 38); (19, EVar 39); (20, EAdd (EVar 32) (ELit 2047)); (10, EVar 43); (11, EVar 45); (13, EVar 46)])
          [S; PB; 0; ds_bi_valid X; 0; last; len; bufp; SP; 0; 0; mb; 0; slb; olb0] X.
      exists R. split; [exact Hms|]. split; [unfold ZR; split; [kregs HR Hfr|]; split; [unfold TFB6_8p.KR3; regs_of HR Hfr|]; regs_of HR Hfr|].
      split; [intros _; reg1 HR Hfr | fr_weak Hfr].
    + run zC 20%nat [true; true] [RVal (EVar 35)]
          (KPN ++ [(18, EVar 38); (19, EVar 39); (20, EAdd (EVar 32) (ELit 2047)); (10, EVar 43); (11, EVar 45); (13, EVar 46)])
          [S; PB; 0; ds_bi_valid X; 0; last; len; bufp; SP; 0; 0; mb; 0; slb; olb0] X.
      exists R. split; [exact Hms|]. split; [unfold ZR; split; [kregs HR Hfr|]; split; [unfold TFB6_8p.KR3; regs_of HR Hfr|]; regs_of HR Hfr|].
      split; [intros _; reg1 HR Hfr | fr_weak Hfr].
  - rewrite Bool.andb_true_r.
    destruct (Z.leb_spec (len + 4) olb0) as [Cl|Cl].
    + run zC 20%nat [false; false] NoReads
          (KPN ++ [(18, EVar 38); (19, EVar 39); (20, EAdd (EVar 32) (ELit 2047)); (10, EVar 43); (11, EVar 45); (13, EVar 46)])
          [S; PB; 0; ds_bi_valid X; 0; last; len; bufp; SP; 0; 0; mb; 0; slb; olb0] X.
      exists R. split; [exact Hms|]. split; [unfold ZR; split; [kregs HR Hfr|]; split; [unfold TFB6_8p.KR3; regs_of HR Hfr|]; regs_of HR Hfr|].
      split; [intros X0; discriminate | fr_weak Hfr].
    + destruct (Z.eqb_spec slb olb0) as [Es|Es].
      * run zC 20%nat [false; true; false] [RVal (EVar 35)]
            (KPN ++ [(18, EVar 38); (19, EVar 39); (20, EAdd (EVar 32) (ELit 2047)); (10, EVar 43); (11, EVar 45); (13, EVar 46)])
            [S; PB; 0; ds_bi_valid X; 0; last; len; bufp; SP; 0; 0; mb; 0; slb; olb0] X.
        exists R. split; [exact Hms|]. split; [unfold ZR; split; [kregs HR Hfr|]; split; [unfold TFB6_8p.KR3; regs_of HR Hfr|]; regs_of HR Hfr|].
        split; [intros _; reg1 HR Hfr | fr_weak Hfr].
      * run zC 20%nat [false; true; true] [RVal (EVar 35)]
            (KPN ++ [(18, EVar 38); (19, EVar 39); (20, EAdd (EVar 32) (ELit 2047)); (10, EVar 43); (11, EVar 45); (13, EVar 46)])
            [S; PB; 0; ds_bi_valid X; 0; last; len; bufp; SP; 0; 0; mb; 0; slb; olb0] X.
        exists R. split; [exact Hms|]. split; [unfold ZR; split; [kregs HR Hfr|]; split; [unfold TFB6_8p.KR3; regs_of HR Hfr|]; regs_of HR Hfr|].
        split; [intros _; reg1 HR Hfr | fr_weak Hfr].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma low_blk : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f__tr_flush_block + 0x16c)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f__tr_flush_block + 0x4f0)) : word) m s6p_rom)
    /\ ZR R 0 (len + 5) (len + 5)
    /\ (forall r : reg, reg_in r [10; 11; 13]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL Hlast Hlen Hsp.
  ltac2:(KReplay.run1z (kr_t_TFB6_10p ()) [] "#'K]p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005OS1Cp,1Fp,4mem0p,3memp,1Sp,1pp,3PBLp,2spf2f1f0O:g006WS1D!sI%2spp,4lastf4O4g007_S1E!sB%4bufpp,3lenf5!sC$8hS1Fg009CS1G!t|%9]S1Hf6g00:_S1IQ!v-$;BS1J!ut$1Q!up%KO1S1LO1S1Mg00;`S1NO3S1OO2g00<<S1P!t7%O1O3Q1FQ!t,$Q1Hf6Q!s{$Q1J!ss$!sn$QO1S1RQ!si%SO2Q1P!t|&!se%!sb7!wS%!wx$TO1S1UO1S1V!sj&W!sj$g00=AS1Xp,1S!t>'!s%>!xG$O1S1Y!s,%Z!s6%!s<'[O2O1S1\O3O2Q!vT$=^S1]g00>:S1^!u#'2S1_g00>XS1`!s:&g00?4S1a!u-'!yX&b!s6$!yJ$cO2S1dO2S1eO2S1fg00?QS1gQ1>!s%$Fg00?kS1hg00@oS1ig00B7S1jp,2fxf9!v6$<!v6-!wp%2!s5:1Q!w9%kO1S1lO1S1m!ub/!ul/n!vp&of7g00C9S1pO5Q!tG'0!tG41!t84!s/+l!t29O1S1q!t4&rf7Q1pO5!yJ$g00DES1sf0Q1^Q1X!yg%!t:$!xe$tO2S1uQ1uO4S1v!|o$5O1S1wQ1Gg00EWS1xg00F7S1yf0g00G?S1zQ1w!y\-TO1!tI&{Q!sB31!t6&|!sJ+}!sJ72!yS,S1~O1S20!sW'21g00G_S22Q1wO1O3O3O3S23!|3$H?S24O3S25!{G,2f1O2S26Q1Hf;f1O2O3!#3&$i201rpB1120O2O2i211RpB0121O2!sH%f0!sm,8Q1O!|T&!}:89Q!|t?9Q!|N%!{P'!s@,:!s^@:!s^,Q1fQ!z|-Q1hQ1i!yL+=Q1of;Q!y`3r!s:&!t{&vQ1wQ!v;+!v2%?!v2/!v,,!v$=<!u$@=!u$0f;Q!#6xI>f=f<O:!zb%H_S27!uU$!}451!{z-!s%/!sJ%~!{o428!s959!~5:1Q28O1S2:!sW3;!tX9!sO5<!uc0!u]/f>f=O;!uV%IaS2=f>O1!s5%K;S2>g00LC!v86O4S2?f?f>!}w'MLS2@f>g00NQS2AQ2A!sN$Q1cO2S2B!tx1L!tk+2S2C!sB12Q20O1S2D!u5,EO3!#:Q$NnS2!zd%A!wz%f0O1g00OGS2GQ1@O1S2HO3O1S2IQ!sP'f@f1O1Q!s?%!|s'21x!yl$2O!s$$!{&>BQ1of@!{&6@!{&CD!{&Af0Q!ye%29Q2;Q!wk?@f?!wk$Q2=fA!wf$Q2>Q2?fBfA!tO%2@fAQ2CQ!vJ&Q!uv/C!uv4!uq1!s}$B!s}/CfB!s}+B!s};D!s}>!vn>FQ1ofD!vn6D!vnCH!vnE=fD!u>/FfE!u>+E!u>;G!u>@!sq'GfF!sq+F!sq;H!sq<!v/>JQ1ofH!v/6H!v/CL!v/E!u2$IfH!u2+I!u2;K!u2>!s`$J!s`;L!s`:!uj>NQ1ofL!uj6L!ujCP!ujE@fL!ty;O!ty:p,3HLbg00Oi!}<%!}5/O4!t\$FQ1]Q1^p,1SO2S2J!s5$Xp,1Sg00PlS2KO2S2LQ1aQ!#Cx%ZO1S2MO2S2NO2O2S2O!so/g00R5S2Pp,1p!#5`$Q!sy%Q!s:'!tM&2S2RQ2NO2S2!tH$T!#6p$SCS2UQ1]Q2L!sX+O2!s7$R!ts%O2S2V!sS&]S2Wp,1FQ!#GL,2Q1U!#7+&X!s8$8O1S2Y!yC&!sV7!#9c-!#Cy-|!#7P$!uh$[!#7^&\!#85-]Q1b!t#A1Q!sX1^!sB$7O1S2_O3!s]'!v;23!#4t$S2`O2S2aO2S2b!z7>SQ1ofQ!z76Q!z7CU!z7EOQ2b!uW$TQ2a!tS>WQ1ofU!tS6U!tSCY!tSE!tJ%FQ2VQ2`!tS>[Q1ofY!tS6Y!tSC]!tSEVQ2`g00Tg!#:~H[fZfJO<!zi%UmS2c!s^/f[!sU'fZO8!sK%W9S2dQ1i!sB%fZ!}Z$g00XDS2efZ!#@R&Y\S2f!sM'p!sM&Q2>!tY-f[!#5r'!sr$Q2K!s7,!z+4!u|$!#?i'!sg%0!#3Y'S2g!#3r+]!#<e?O!#<m-!ue1\!ue+[!ue$Q!u`%!s=$f[!u9&ef[!#;0%f!sC'p!sC+!uV0\!uE+\!uV3\!uV9!u;-^!u;F!y{>`Q1of^!y{6^!y{Cb!y{E!vT1^!vT+]!vT/_!vT$^!vT+^!vT/_!sV$^!vT7_!vC+_!vT3_!vTDa!vTH!tq'`!tq$_!tq+_!tq/`!tq$_!tq7`!t`+`!tq3`!tqDb!tqD!xE>dQ1ofb!xE6b!xECf!xEE!v2$b!v2$a!v2+b!v2/c!v2$b!v27c!uy+c!v23c!v2De!v2F!t\$c!t\/d!t\$c!t\7d!tK+d!t\3d!t\Df!t\B!wf>hQ1off!wf6f!wfCj!wfEefe!uu/g!uu$f!uu7g!ud+g!uu3g!uuDi!uuD!tP'h!tP$g!tP7h!t?+h!tP3h!tPDj!#MNA!wE<lQ1ofj!wE6j!wECn!wEE!ui$j!ui$i!ui7k!uX+k!ui3k!uiDm!#P9D!t;0l!t&+l!t;3l!t;Dn!#POXpQ1ofn!v|6n!v|Cr!#MFE!uT/n!uC+o!uT3o!uTDq!#PeB@fp!s|3p!s|Dr!#PpVtQ1ofr!vP6r!vPCv!#N+Fr!u=3s!u=Du!#P{Bt!siDv!#Q+TxQ1ofv!u~6v!u~Cz!u~Gv!u&Dy!u&:g00Zf!#GQHxfwfg!#GQ&[nS2hQ1ifxQ2Xg00]1S2iQ!s%7g00]PS2j!#NW$kO1S2lO1S2mO1S2nO1S2oO1S2pO1S2qg00]oS2rfwO1O5!wX$!t4&!#Nr,9!#Nc$sQ2q!un+!sS12]Q2kg00_KS2t!sr52^Q2mg00`fS2u!sE%g00bCS2v!sG&!s|&!t=$3O1!u@$j!v|'g00cGS2wg00dZS2xg00e8S2y!sp$2O7!#8v/!tA$yQ2X!t|$rfx!t[1yQ!u>=y!u>%Q2t!s\6^Q2mQ2u!s@&!u/%y!u/BQ2wQ2xQ2y!s\$!tx+!zv>}Q1of{!zv6{!zvBp+01@!zyE!uD${!v<,z!u^1|!v<>|!v<,{!s@4!v<'{!v<-|!v<L{!v<1!s~'}!t\>}!t\,|!s@4!t\'|!t\-}!t\L|!t\,!wp=p+01BQ1o!w>$!wv5!s=,!wyAD!wyI!su%!v+<p+01A!v/+!sS$!sF7!v5&!sF,!v8$!sC&!v;I!sb'!v>+!t0-B!tP0A!tP4B!tP0A!tP1B!tPOA!tP'!wfAF!wf&D!wf9D!wfFH!wfMD!uu0C!uu4E!uu0D!uu1E!uuOD!uu,!t--F!t-0E!t-1F!t-OE!t-%!v{AJ!v{&H!v{9H!v{FL!v{MH!uS0G!uS1I!uSOH!uS%g00fXS2z!si&Jp,1S!sr$g00gaS2{fVO6!t1,J!#f~+i<S2|Q2{!#;[$}Q2_!#;B$jOS2~!s>$!t>%g00kcS30!tp&{O2!tF&m<S31!s~&K!tF'JQ2{fW!tA/KQ1XQ2}Q1bO2!t3%Q!t-3nES32!sd'!t-%Q!t%+L!t%'Kg00o^S33fX!t-/LQ1X!#=|&2|Q33!#gz$!t<033!t<'Q!t7%KQ3!#e]$7Q!vZ+M!t7'Lg0119S34fY!t7/M!t4/4!vU$35!t2-4!t2,!vK$LQ34!uC3N!t2'MQ34fZ!t,/NQ1XQ35!u034!u02M!s|+g012TS36Q1bQ2MO2Q1`Q1^!sf$S37!#kx$!s?/2NO2!zb+000!sH&!sV%8g013<S39g013XS3:!s|%f1O3pB0000i232Ha!{:$3Q38Q39!t0'!s}/!sC$6!#md&:O1S3;O2Q!t]+!s4$!tv&aQ1b!s7$S3<!th2!t-%!tS%3;!tS,!tM6!sb0123Q1Ni246__sat1pB2124i25!s6%2!s6$5i26!s6%3!s6$6i27!s6%4!s6$7S3=Q39!|y$2g014<S3>O1g014hS3?Q!s3&5HS3@Q2xf!xw$Ag015fS3BQ2x!sE$6DS3Cg016hS3D!s;'7SS3Eg0182S3FQ3Fg018RS3Gg0192S3H!{u$19]S3I!s1%:@S3JQ2xQ13O2S3Kg01:cS3L!s9$!$:T'1Q2DO1S3M!#o,%3NO2O3g01;FS3OQ!ss$!s+'KQ!sd02Q!s\,PO2O3!sE'!y+$QO3O4g01;mS3R!z0$<MQ!uE&Q3GO2S3Sg01<of0f2g01=aS3TQ1xg01>;S3UO2S3VQ1G!s9&[f0f2O2Q3UO3dg01?G!t9$^f1O3O4S3Wi284__ff!wN$8i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!y,$;!sr$!sx%Xf0Q3NO2!~y%f0Q3P!~r&O3!y=$;f0p,1SO1i2<7__arith!sz$<i2=;liafast_de!tF%=!s~+!~^$3NO2S3X!#3~,!t,+S3Y!w?$?fS3Z!w6$Y!y^$!~C'Qf0!~:&1!$6`-!s%+8O1S3[!#sY'!w]$\!#5~&1@DS3]p+01P!#8K$i2>1z!us$>f4Q3Xf0!#3W-PQ3X!t;&!sj'Q!se%O!#;_%!{N-!{<$Q!{D&Q3AQ!{0&Q3C!x_,EQ!zt$Q3GQ!zj$!yj:!uM+m!u7%^!u@'_!yw%!zPD!sW+`!sW%!zE$Q3RO7Q3SQ3W!y5%!y%%!xx%!xp9_!xp/`!xp:!xe%!xV8_O2S3a!xV/!sk'S3bO3Q!xQ&b!xQ0S!xQ6Y!uG'c!x:+AeS3dp+01R!wS%!x5&5Q3a!x51RQ3a!x5'!se&Q!s`%Q!x5~!x5%!$7~11Q1TO1S3e!z]/f!s/'g!xLJ!sW+h!xLag!xL/h!xLUgO2S3i!xL/!sk'S3j!xL,j!xL0U!xL0kO1S3k!xB+CFS3lp+01T!xB3i!xB1TQ3i!xB'!se&Q!s`%S!s`&,3HspQ1FQ1]g01DeS3m!$9|$2S3nQ1]!$9a$2NO2S3oO2S3pp,4HPBL!#<L$!#Zm%2p,3Hcfg01F7!#Z?$!$>5&!#[?1!su%3mO7Q1FQ3!tH$!$$L&A!sC+2S3qQ3mO3S3r!sH$@!sw%Q!s=+s!s=$!$'j&3qO2!tz'p!$'f&3t!sG'R!sG0!#Ow+!sL$uO2S3vO2S3wO2S3x!#I<@\!#I<%Z!#I<8Z!#I<E^!#I<C3pQ3x!v>$rQ3w!t_A`!t_&^!t_9^!t_F!#yFD!tV&FQ3sQ3v!t_Ad!t_&b!t_9b!t_F!#u`D!tV&FQ3tQ3u!t_Ah!t_&f!t_9f!t_F!#rYD!tV&!#cT$=!s]'!$LS%2Y!$L9$3yO!$Gm$!}4$3!sU;1J!$U%$3z!s]&{!s]&4last!s`B3eO1S3|!s`&}!s`$!$3o7!#6k&2!#>D/O1S3~O2O1S40!tpA2!$4H&4!$Ng%42!t;%3aO1S43O3!sa9b!sT&4!sT%2BO1S45!$3s&!x9Al!x9&j!x99j!x9F!#sMAp+01e!u/0lQ!w}BmQ!wgEmQ!wQ$!vr7mQ!vW$!vO4mQ!vA$!v9/!s_1n!tFFn!tF=n!tF:n!tF1!wW@20!wW&n!wW9n!wWE22!|jD!tl-20!ukE21!uk<21!uk921!uk3!s]12!sx=2!sx:2!sx/!vcA4!vc%22!vc8!s=&!vcA6!vcP4!uE=5!uE:5!uE1!s[16!s[:6!s[,!uxA8!ux&6!ux96!uxF:!uxP8!u$:9!u$,g01GJg01GkS46g01I4S47!#B5$28g01J;S48!tH$g01K@Q2xQ1zQ2x!#6h$zQ2!#q\-!s5$1^!s/;!{3&!s3'!$`1$!s?&bufp!sv'BQ22Q2x!$^D&!s$/S49g01K]S4:O3S4;g01LeS4<p+027O1g01MnS4=O4S4>O3O2g01O3S4?!uH'Q4>Q22Q46O1O4S4@eQ4@g01P;Q46Q!uo+9Q!uj%;Q4;Q!t'%8O1Q!s~%AO3!si'f0O4Q!t'+9Q4A!t'/BeQ4Bg01QJS4C!wF0<Q3yO2S4D!#6n<2<!~a$S4E!~d1S4F!sP6}O2S4G!{Q$S4H!sG542O2S4I!xx$S4J!sG64O2S4K!y%$S4L!sG51OO2S4M!$a_/S4N!sO6SO2S4O!$_-0S4P!sP6WO2S4QQ1\O3S4RQ39O2S4!se$TO2S4UO2S4VO2S4!sO$XO2f?Q4CQ4FQ4Xf;!s1$HQ4Wf7!s1$JQ4Vf3!s1$LQ4Uf2!s1$NQ4Tp+02!s?%PQ4Sp+01o!s4$RQ39!#7f%NO4!s$1!t},!wl$g01QeS4Y!y/&<!y/,9!y/+Zg01RjS4[Q!#|q9!s%UqO1S4\O1S4]O1S4^O1S4_O1S4`O1S4aO1S4bO1S4cO1S4dO1S4eO1S4fO1S4gO1S4hO1S4iO1S4jO1S4kO1S4lO1S4mO1S4nO1S4oO1S4pO1S4!t<$rO1S4sO1S4tO2!zW1!zJ$Q4YQ4ZQ!u\5!s[%uO1S4vO1S4wO1S4xO1S4yO1S4z!st4G!st+g01T3S4{Q4tg01U<S4|Q3~O1O2S4}!s^4I!tT-{Q4tQ4|Q3_!sT%~!sT4K!u&9!tc$50O1S51O1S52O1S53!sd4M!sd0!sV%4!sL4O!sL1!sw$5!sL4Q!u-61[!u-$56!sT&39!#A<$!s$,S57eQ57eg01VEQ4Z!|J&zg01WNS58!#S1$WnS59O2S5:g01Y7S5;Q2xQ59Q2YQ4tO4Q1zQ5:Q!s=+3zQ4z!s=6|Q4}!s=541Q4~!s=51bQ53!s=6MQ54!s=6RQ55!s=6VQ56O4Q22Q5:!#8A4S5<O3S5=eQ5=Q4CQ1FQ2JQ1`!#I`4!s%~!s%j;!#KI0!#KO%5>!s=7!sI1?!sIC!s$AS5@O1S5AO2S5B!#@g%FQ2QQ1!$I]+Q!sE%CO2S5D!sH&!#o8%^O2S5E!#m~%!sM%FO2S5G!sM&!sB+1JQ3[O1S5HO2S5IO2S5J!sJ65>O1S5KO2S5LO2S5M!t=/!#;2&2S5N!xV$!#>r%bO2S5OO2S5P!sU13lenO2S5Q!sT$!$xF&5?O1S5RO2S5SO2S5T!s['_Q!$|['!yV&5@!vB%UO2S5VO2S5W!uv02BO2S5X!vK$B!uv&YO2S5Z!sM/g01YWS5[Q2xQ2jQ4:Q1^O4S5\O2S5]Q1`Q5\!#QQ6L!wo1!w2$_O2S5`!tS0!t#&!#z^$!t+,aO2S5b!t+$aQ!sc%cO2S5d!sc7k!s^,eO2S5f!s^$eQ1!vE$gO2S5h!s^7l!s^,iO2S5j!s^$iQ!vP%kO2S5l!s^7m!s^,mO2S5n!s^$m!s^&oO2S5p!s^7n!s^,qO2S5r!s^$q!s^&sO2S5t!s^7o!s^,uO2S5v!s^$u!s^&wO2S5x!s^7p!s^,yO2S5z!s^$y!s^&{O2S5|!s^7q!s^,}O2S5~!s^$}!s^%60O2S61!s^64\!s^+62O2S63Q1`Q62!s^&4O2S65!s^7]!s^,6O2S67!s^$6!s^&8O2S69!s^7^!s^,:O2S6;!s^$:!s^&<O2S6=!s^7_!s^,>O2S6?!s^$>!s^&@O2S6A!s^7`!s^,BO2S6C!s^$B!s^&DO2S6E!s^7a!s^,FO2S6G!s^$F!s^&HO2S6I!s^7b!s^,JO2S6K!s^$J!s^&LO2S6M!s^7c!s^,NO2S6O!s^$N!s^&PO2S6Q!#El$6RO2S6SO2S6TO2S6!sG$VO2S6WO2S6XO2S6YO2S6ZO2S6[O2S6\O2S6]O2S6^O2S6_O2S6`O2S6aO2S6bO2S6cO2S6dO2S6eO2S6fO2S6gO2S6hO2S6iO2Q4CQ2JQ5B!#nR$p-0Q!#nU?g01Z3S6j!#nZ6g01ZWS6k!#nv8!#o5?!#n/$!u=$lg01[;S6mQ3K!#m|%S6ng01[bS6o!sk7f3O6S6pO7Q2GQ3FO1Q6nO8!#nY@i2?4__p!#z#$?S6q!up&!x/'f0O2f!$ni%!#h7$!#Ro,;!s+$?S6rf!$&r$!$n=;!$mH$Z!#;t36sO2!$&f$!$,4%[O3!#o_/!wTIQ!wO9Q!wJ:6p!#s\O6sO2S6tO3Q6mg01\FS6u!sG$QQ10Q1ZO1O3S6v!wk&!wE-!t3AKg01\iS6w!t5&5AO2S6x!xZ+y!x&C!wz%!ww+f1!wJ%f0Q!vu+O2Q1`f!#?X$!x#5f0Q2J!w@:O4Q4CQ5DQ6i!|&$QQ5C!#wV%6qQ!x`$2!#qB,+01W!x%:!s%%!x/$!s%'1zQ3>g01]Pg01^<S6z!#H&$^eS6{!sJ$mO2Q!s<$Q!s7&kO2!s1'jO2O3O3g01_NO2S6|!sv%Q6|!y9'O3O3Q!$-o+`:S6}!sr$!s+-!$/%$4O2f2g01`XS6~!#XX$4f4!sC&3O2O4f1Q!s@+!z-Bg01a6!~TV!z,%!$/T$8O2S70Q6tO3S71!z0%aZS72!sJ-~O2S7!$-n&2EO2S74!#z%,!t:?73Q6mQ70!zk5!|Q:!st@6lQ6w!td'7O2S75!tT'!s}B!}P;!#5/86O6!uMG!}:7!tNh7!tNC!#38'75O!tY~3Gf8!v%D1!tN<yO8!s$'!#8dB@4__x!#cs$@i2A4__x3!s4$Ai2B4__x4!s4$B!#42$i2C4__p!sV%Ci2D4__p!sV%D!~`9!#|7$1Xf3!#4[%Af2!{1$O2Q1]f2f!#jU%`Q1^f!#j_$f6Q1]f4!#5-'Ff8!sj'f4!#5F,Ff:!s>&7!#5_25!#5_0!s+;!#5w&@!s+$A!s+$B!#61$!s+$C!s+$Df0Q2JQ!%+8$2E!$$s%p,!%No'!$F8$!#5x%fFfVfWp+01!s'$[O<!#6l5GQ6h!s/$EQ5Fg01b=S76!|k$]g01bk!s1+c`O3S77!#B1$78Q3Tg01dEg01dkO2S79!sw&JQ6g!sw'IQ78Q!s@+MQ6f!s@'L!s@0PQ6e!s/$NQ5O!#8A11]!#P4'!$Hv$O2!s7&p,5Hlast!#=V~!#=VKKQ6m!$14,!tv$!#=5SQ6wQ3Q!s]'!#<zUf0!tL-!#<w%1b!#<w95N!vg@!wb&TQ6d!s/$QQ5S!wb3!#TB&3<O2!s1%p,4Hlen!wZ~!wZPwQ!#Ao/!#\r$!w]X!#Ag$R!xD,!weU`f0!vH$!#AY'R!w`;Q!vk>!w^&WQ6cQ4CQ1_Q5V!w^3e!%ZC&+020!wR~!wR\<!wMaU!wMc1d!wM-U!wM:1_!ve=!wL&ZQ6b!s/$XQ5Y!vyy!#<i@4Q!#Nm-Q!#NJ/!#B#CmQ!#Ck%!$>w'cO2O3S7:!v|Y!#:5$!#O#0Q2Af1!%Nf$7;!w/:3o!%Rn$W!#7q~!#7qP!#MsS7:!{H$x!#7d`!#>w'Q7;!#MY<3n!#>-&Hsp!zV8`Q6a!s/$]Q5_Q!#=h&Q77Q5\O4!#<h+dQ6`!s/$bQ5c!sN1a!sN/hQ6_!s/$fQ5g!sN1e!sN/lQ6^!s/$jQ5k!sN1i!sN/pQ6]!s/$nQ5o!sN1m!sN/tQ6\!s/$rQ5s!sN1q!sN/xQ6[!s/$vQ5w!sN1u!sN/|Q6Z!s/$zQ5{!sN1y!sN-61Q6Y!sN$~Q60!sN1}!sN/5Q6X!s/$3Q64!sN062!sN/9Q6W!s/$7Q68!sN16!sN/=Q6V!s/$;Q6<!sN1:!sN/AQ6U!s/$?Q6@!sN1>!sN/EQ6T!s/$CQ6D!sN1B!sN/IQ6S!s/$GQ6H!sN1F!sN/MQ6R!s/$KQ6L!sN1J!sN/QQ39!s/$OQ6P!sN1N!sN'!#}-4!s$G!#`z-g01eQS7<!#}O%=!#}O+:!#}O&7=Q4sO2S7>!|e&>!|e$!#p6'!#4R$7<Q7=Q4uO2S7?!sO&?!sO>vO2S7@!sO&@!sO>wO2S7A!sO&AQ5H!sO;xO2S7B!sO&BQ5K!sO;yO2S7C!sO&C!$NF$!sO750O2S7D!sO&D!#@I$!sO81O2S7E!sO&E!#<K$!sO82O2S7F!sO&F!ul=2iQ52O1S7GO2S7H!sW&HQ5^!sW=7GO1S7IO2S7J!sW&J!sWAIO1S7KO2S7L!sW&LQ1R!sW>KO1S7MO2S7N!sW&N!uc=2iQ7MO1S7OO2S7P!sW&P!sWAOO1S7QO2S7R!sW&R!sWAQO1S7SO2S7T!sW&T!sWASO1S7UO2S7V!sW&V!sWAUO1S7WO2S7X!sW&X!sWAWO1S7YO2S7Z!sW&Z!sWAYO1S7[O2S7\!sW&\!sWA[O1S7]O2S7^!sW&^!sWA]O1S7_O2S7`!sW&`!sWA_O1S7aO2S7b!sW&b!sWAaO1S7cO2S7d!sW&d!sWAcO1S7eO2S7f!sW&f!sWAeO1S7gO2S7h!sW&h!sW'!$+E4!s$GS7ieQ7ieg01fVQ7=Q1zQ58g01g`S7jQ2xO2S7kQ5;Q!s4$Q4sQ5AO4S7lQ1zQ!s@0u!s@&m!s@4v!s@&n!s@4wQ5HO4S7o!s@4xQ5KO4S7p!s@4yQ1bO4S7q!s@350Q5RO4S7r!s@41Q5UO4S7s!s@42!tj&t!s@37GQ5^O4S7u!s@4I!s@&v!s@4KQ1!tP$w!s@4M!tP&x!s@4O!s@&y!s@4Q!s@&z!s@4S!s@&{!s@4U!s@&|!s@4W!s@&}!s@4Y!s@&~!s@4[!s@%80!s@4]!s@&1!s@4_!s@&2!s@4a!s@&3!s@4c!s@&4!s@4e!s@&5!s@4g!s@&6Q22Q7kO1S87!$292!s$GS88O2S89eQ89Q4CQ2!#sK+!#>E%<Q2jf0O3S8:!}+%8:!#<I%S8!#Gu$!}f$!s_8!$&l$!sd%<!sd&<!sd+=!sd%S8>!sg<k!sb%!#?6%8?!sb+@!sb'A!sb<l!sb%!#>O%8!#>O&S8C!sb'D!sb<m!sb%!#=h%8E!sb+F!sb'G!sb<n!sb%!#=J%8H!#<@%S8I!sb'J!#{{$8KO2S8LO2S8MO2S8NO2!#p_$h?S8Og01iX!sy$!v`$2Q8;epB0122Q4CQ8>Q8NQ2xQ8O!$p3$!sM,=!sM/AQ8M!sM'd!sM0@!sM/DQ8L!sM%g01k9!sO0C!sO/GQ8K!sv'l!sM0F!sM/J!$lP$g01lXf0O1Q8I!sE'!#F10!vd2g01n4S8P!#Ed%?!#Ed+<!#Ed&8Q!zO+!#>`%8R!we&!zL98PQ8Q!zJ1S!s_&S!s_G!zB&!#?D%8T!sZG!z:&U!sZ&U!sZG!z2&!#?{%8V!sZG!z&&W!sZ&W!z&&!sZ&!#;\0S8XeQ8Xeg01o:!w#&>!w#,;!w#&!#3q22jQ5K!s=6!$6$%!sB8k!s=9l!s=9m!s=9nQ1RO4Q!#5-12S8YeQ8YQ1Ng020D!$P&%=!v,$2Q58g021NS8ZQ1xO2O1S8[O4S8\eQ8\g022Up,2fxQ1ig023bS8]Q4gg0254S8^Q22Q1?Q59O1O1S8_Q5<Q88Q8[p+02@Q49Q4:!vL&=!vL$Q1n!$Vq%>Q1pg026<Q4|Q1qO1S8`Q1zQ59Q4[!vH%!s4,!vY%!s9+53!sB-l!sP0m!s40n!s40o!s40p!s4,t!s/'z!s/'|Q1^!sF,{Q54!s:$tO1O2S8a!sm,4_!sM+!s=0a!t:/4b!s40c!s40d!uM,4!s/'5!s/'6!sO'}!s/'~!sa-!vC04k!s40!v504!v504!v504!v504p!s40q!s40rO1!yI$9!$G<4!s$SS8bQ22g027FS8cO1Q7GQ!{6%!#DZ'!#DI'!#D8'!#D#'!#Cn'!#C]'!#CL'!#C;'!#C&'!#Bq'!#B`'!#BO'!#B>'!#B,'!#At'!#Ac'!#AR'!#AA'!#A0'!#@w'!#@f'!#@U'!#@D'!#@3'!#?z'86!s/&!#38/U!#38=U!#388U!#388U!#388!s=7n!s=9o!s=9p!s=9q!s=84\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9!y+94!xh94!xh94!xh94!xh94!xh94!xh94!xh:r!s=%!#H-X!s$cQ22Q8Z!#4W%8Q8ZQ8ZO2!s6%!s>-!s%&9Q2xO2Q7jO2Q59O2O1O9S8dQ!$dc%Q3T!#;g$8MS8eQ3?!$dy$2S8fQ5;Q!s9,Q!sZ,O4S8gO2Q1GQ8fg029WQ1iQ8]Q4gQ3UQ8^Q8_g02:YQ1n!#;v$g02;f!vX$9O2Q8[O5!sr+8Q8gO3dQ3Vg02<FS8hQ16f0O1Q16f1O!$IC$GQ16f2O1f1f0!$jv$2xg02<dS8if3f2O2Q!s/$1O2O3S8j!#lM$!sN%Q8i!&HG$!s/%0O2!$k`%6f3O1!sA$!$lJ%S8kQ8j!sB&4O1!t$$!sB&g02=N!&TB%3f0n20010!s#$12!s-%0i2E2b!$/`$Ei2F2b!$B&$Fi2G1n!s1$GS8lQ!uW48kpB112E!s+$!#Jk$GS8mf0Q1<Q1oQ1PQ1nO1S8nQ3TQ2xQ1n!wC%!uR$!sK%!uT$Q1<Q8nO2O3dO4i2H1HpB212Hf4f3!u1&L!$p<-g02>2S8o!#D#%A!#D#+>!#H$'pg02?8Q8dO1S8qf!$r6&w!vD$xQ!&N9$2@=g02AFQ5<g02BOO2Q8qO2O2Q24O3S8r!$_u%!$pa'C!$pa4!t^%CSS8s!#CF%?Q8pQ8dO4!$r44A!#BA%?!$r43PQ4YQ!u+$DX!u+&tO2O1g02E[S8uQ8p!s_$g02Fc!sG&vO3!$re%!#G<$!wr$1O!$vZ0!vE+B!vE,?!vE+wQ!v;0!uh5D!uh8Q!uc+@Q8w!uc:!%]2%2@!uc:wQ!uY%Q8uQ8w!ss&!uJ9!$v&@C!t7&A!$v&8A!$v&EE!$v&D!vl1D!vl,A!vl+x!vlCF!vlBBQ8x!vl:D!u[&B!vl:x!vl/!wF&!vl4!u90E!u9,B!u9+yQ8qf1!u951H!#4U$!u?&G!u?BCQ8y!u?:E!u?&C!u?11!u?'y!u?/y!ss&!u?1!x}AG!t/&E!x}9E!x}FI!x}D!vd+G!vd,D!#Q,&8qf3!va86!va-J!vaBF!t/&H!t/,E!wm+z!v{:H!ur&F!ur14!v{'z!v{/z!sP%!v{4!u,47!u,-K!u,BG!u,&I!u,,F!u,+{!u,:I!u,&G!u,15!u,'{!u,/{!sP%!u,0!y$AK!t,&I!y$9I!y$FMf1O2S8|!#3&@!vU19!#=T$|!vL>J!vL&L!vL,I!vL+}!vL:L!uE&J!uE18!vL'}!vL/}!sP%!vL2!tQ-K!tQ&M!tQ,J!tQ+~!tQ:M!tQ&K!tQ19!tQ'~!tQ/~!sP%!tQ-!wuAO!t'&M!wu9M!wuFQ!}wE!uv'M!uv&O!uv,L!~#+!us8P!tn&N!tn1<!$wZ&!su$P!su,M!vm'90!v5-90!sj%!v50!t93Q!t9&O!sH$S91!t<+=Q1P!#Z<$92!sH,O3S93f0!#b~&!su$!s[3!tq+Q!tq,N!tq+4Q8`!tq+4!t$%22Q8c!$z@$!tv:R!tv&P!v11>Q!tk%!s=%!wV'ef0O1Q93Q8lQ!#D^'rQ92!#DV&q!#DV2r!#DV'92!#DV%!#DQ$!|{'!&l]$q!#_0$Gg!s4%O2dO3Q92!%Ow$1=Q92!sS$!u33T!u3&R!w'&!u6,@f0!s?,O3i2I1b!vz$If1Q1rf0O6!su5S!su&!&Nw1?!z}&!&Nz&g02HJ!{l>U!sm&S!{l9S!{lFW!{l?f@Q4C!y9'!ui-!t-&R!t-/sf@Q1^Q!&o=&96!t>01HfB!#8p,V!tD5S97!}'$4CQ96Q97!tH$!&xi4@O4S98!t@$!&xj5!sD$!$ns$!tE'@Q1{O2S9:!{s$^O1O3S9;!sI3}O2S9!}T$1uO1S9=O3S9>!sI/21O2S9?Q!sA%@O2S9AO2S9B!$jv$!sP-3yO2S9C!%6K9f@!%6H$9D!%6H19E!sM3!tc$F!%6E$9G!sD242O2S9H!%6B$9I!sA04O2S9J!%6<$9KO2S9LO2S9MO2!{L&!wL%T!%H3%=!sc%f0!u%-!{%&WQ9Cf8Q3yQ3T!#M'$Q3yQ2!#DZ%O6!wu$EQ9M!t#3{!t#5!ua+!t&&SQ9Df8Q3{!t&-{!t&3GQ9L!t&3}!t&140!sy+OQ9Ff8Q3}!sy-}!sy3IQ9K!sy2!%M\$!sy-3!sy+KQ9Hf8Q42!sy,42!sy/!sp24!sp25!sp+JQ9Jf8Q44!sp-4!sp-!#s''98e!tw$9Q9B!yr21OO2S9N!%;>/!{23SO2S9!%;829P!sJ0WO2S9!%;2%9R!y-4!&w'$!x,1!t='!uD%p+02KQ9Nf8Q1O!uG,1O!w43PQ9R!t+3S!y36!tx'!t,,GQ9Of8Q1S!t,-S!w@=!&ug$!s|-\!ss/FQ9Qf8Q1W!ss-W!wC2Q99!w?%;Q9Ag02HdS9SQ1=Q!#3C$!#;['T!#;[+Q!#;['Tg02IBS9UQ8bQ1!%{-$1!#3z&f<Q1{!#]$$1=!#47'2S9VO6Q9;!u@'!s>%!v91!#4b%!u@%Q9V!x5'!sR'!sG'eQ1HfA!tH$f0O6i2J1ApB212J!uI$>Q9@Q!uD&!#?l&9TQ!t}&}!t}&9=f<Q1}!tx+9=O2S9WO6Q9>!#;g&=!tn/9=!ti'S9XQ9W!tl&9!sa$3eS9Y!te&}!te%!t`&!tW&?!tW321!tW/21O1Q!tL%@!tL,9XQ!s|'!#C-$!s|'!|N,6e!#9s$f:f1g02JGf1Q23Q23Q3Vf0O5O2i2K2Hr!u0$K!s+$0!sb%i2L3Hms!sw$L!#>~$i2M4__rc!s4$M!sS$Li2N4Hinv!s4$Nf1f0O2n211100001012!#_#%!sF$Hi2O3Hf!t<%O!sSEP2H!'%X$P!sRC!s+$1!sL'0!sL-122000i2Q1e!u-$Qi2R4Hsok!s4$Ri2S3Hfb!s3$Si2T3Hv!s3%Ti2U5Hpin!uy%Ui2V4Hsc!%k/$Vi2W4Hsc0!s4$Wi2X2K!#>h$Xi2Y3K2!s3%Y!u,+0!uY;Z3K2!#ay$Z!v-E[2K9!s2$[!u`7!sR1\2K8!s2$\!sR=i2]3HfP!sM$]i2^3HfS!s3$^!sZ+!u/<_3_H!u/%_!sSE`3_H!s3%`!sSEa2_!x>%a!sR=i2b4Hcf'!wF$bi2c5HPBL!s5%ci2d4Hsp!s4%di2e3BLd!s3$e!{/'f3TD!s9%f!s9'g3T!sL&g!s9%!sX%i2h3BL!{Z%h!sX-gi2i3T!s?&ii2j3Cp!#Fm$ji2k5C594!uH%k!uhEl5C5936!s5$l!xIEm3C1!sS%m!sSEn3C!tW&n!xw?o1a!u@$oi2p3_H!z~%pi2q2M!y6%q!t9Er2M!yU%r!sRC!s+$_!sLH`!sLHa!tlEs3Ha!#4$$s!sSEt3Hsc!s3$t!sS'!}M7212o!tN%i2u2HD!s2$u!t,Ev4HPB'!s4$v!sTEw3HS!sS%w!x1?x3H!{h&xi2y3HG!#6:$yi2z2MF!s2$z!t;E{3HAG!s3${!sSE|3HRC!s3$|!sSE}2H!$y7$}!vq=i2~3HF!u<%~i305HbufppB0130i313P2!su$31i323P19!s3$2!tJD333P18!sS$3!sSE42HK!sR$4i352H!vY$35i361X!s1$6i371m!s1$7i382m1!s2$8i394regs!s4$9o").
Qed.
End Walk.
End FXG.
