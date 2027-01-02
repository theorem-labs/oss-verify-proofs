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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P Require Import TreesRod6p Callee6p TreesApi6p FillWin6Dp CompressBlk6_1p CompressBlk6_4p BuildTree6_10p TrFlushBits6p TrStored6p TrInit6p SendTree6_1p SendTree6_5p TFB6_1p TFB6_2p TFB6_3p TFB6_4p TFB6_5p TFB6_6p TFB6_7p TFB6_8p TFB6_9p TFB6_10p TFB6_11p TFB6_12p.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_TFB6_13p () := KReplay.lz_vm "#$>DC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tQ/!vQ4Z00C!tMV4D17b3D6P7TFB6_1p2FI!sniKR!vO25Logic2eq00C8!vGVPropExec4getrK!wvD!y3>1Z!y+/!tk-4True01C!t'@4BvWfC9!u8U2E1:SymEx2Expr2zw!v?83and00C56Stdlib6ZArith6BinInt1Z2le!uO@1!s`>t!u+Z7BitsLib2BR!y2\2DP5DPImg5psegs!yz`:TreesRod6pAtrees_rod_clear6p!uZZ6MemRel9!s7$_out!{lh3GFB!t_a6mapped!xD<3subC!y^8notK!#4aB2!}Z:x00I!}ZV6CatSim6msteps!~Fcmks!wLa6Segs6p7s6p_rom!vb=add!#8+;4bool00!x4Z9!~O%Tac6reg_in!wY<4list!#4F3!sF31K!tvA2!~Ab3BRH!siZ8DSLayout8dsl_SIZE!w7=pow!t4c=p_pending_buf!{-9or!x#\!}5&;sub_franges!vyb6BR_out!unc;dsl_scalars!src:dsl_array!#77W!#@J29TreeM!s0$tree_len!tqd9dsl!xW$A!wEb8BR_cells!y#a4cell!};<3na!}z?!sE$1C!#DUr:ds!{r'!t&t9ds_bi_buf!t%t;!t%%valid!w[a5!xG%!tof6ZIface7arr_get!ujt>!wq,!vr$!{:Z!|w$em9!}r%_fcK!tws7!}x$id!zmi!~x,4toff!syq5tsizeC!uxyfc!wjjdl!tpzdl!xk}2!t%}3!#>\;>pow_pos_nonnegI!#Nh<!#M=<:pow!sf&K!#Q=:1!#Cz;:comparison!t2>7!sL%eI4!sG&9micromega:ZM!s1';!s\%!vZ$!#VC=!#Ce$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKin!#GW=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!#HR>!uq$1!vX<8B!uJ&C!yI@CZ!sT$Checker_sound!#InA1!sxA=!sx0C!y]<4find!#P]78eq_ind_r!#4ts?ds_dyn_l!#4|%!t/|d!t/{=ds_bl_!t,^!#X%1Api6p9TFB_FRAME!sxk:call_fram!#\2,5Lists7ListDef6Forall01I!#BoY!#RN$8sidecond!#N>\!so'c_denot!#T-c3mkEC!#Hg;app!#U8dNoVal!#]q`!#\#'tfF!uieF0'!wEa9scs!wFj=!yp%_of_rev!#='73and01!t8Z!#e1-edK!skd4e!#9+$!soj3!sok1!wPd7pins_ok!#=X<prod00I!u$j0K!t7A1C!#4;93nth!#@cE8!sJF5!#=qH3!sqF!#?RE7!t<I!tc7!#Dh:2!syD5Psatz06!sOK2!tLN!#AP6!#EP+3!sD@!xM-7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&e!#Hr;;le_preorderK!#IeF!#DUE4!#4Pevv!}}d8vb_goals!}~<3nat!#xeX!#@}2;LmatchModel8pb_range!#D8~!#T$$!#C/~!t,i8TreesTab>bl_!y|$_bound!y9e3vf!#89d8f!y:&!sperg!z+&!#?7_6region!#p^e;symex!#M3$C<!ssU!#BQ'8!#BQ$3p3FXG4Walk2dC!#D;fDirsK!#B]aym!$+&%!#H_a6sentry!#=k[!t_5!#IOa3run!xre!uK$!t_%!#IR;6length!$/b=N00!$'y@;bv_unsigned!sPA5bv_eq!v9a7regs_ok!sla6s_reg!~We7changed!soesr_pi!#rp[!uM&5sr_!#mE\!v9&inv!v~d4s_pc!sia9mem!#Mt_!v2+_lo!#cn:x!#B_-!#Zo1tra!wVc6s!#p7$!y4c:!$%U$_sub".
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
Local Abbreviation call_st := (TFB6_1p.call_st F mem0 mem S p PBL ds ra sp buf bufp len last HH).
Local Abbreviation call_ib := (TFB6_1p.call_ib F mem0 mem S p PBL ds ra sp buf bufp len last HH).
Local Abbreviation call_cb := (TFB6_1p.call_cb F mem0 mem S p PBL ds ra sp buf bufp len last HH).
Local Abbreviation LPC := (TFB6_11p.LPC last).
Local Abbreviation ibg_blk := (TFB6_11p.ibg_blk F mem0 mem S p PBL ds ra sp buf bufp len last HH).
Local Abbreviation lt_blk := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.TFB6_11p.lt_blk F mem0 mem S p PBL ds ra sp buf bufp len last HH).
Local Abbreviation dynhdr := (TFB6_12p.dynhdr F mem0 mem S p PBL ds ra sp buf bufp len last HH).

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
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.TFB6_13p.FXG.Walk.VB in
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
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.TFB6_13p.FXG.Walk.VB in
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
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.TFB6_13p.FXG.Walk.VB in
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

Definition dC : cfg := CFG FBv [] [EVar 50%nat] [AddrP.f_send_tree; AddrP.f_compress_block; AddrP.f_init_block] [].

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma g1_blk : forall regs m1 m X lmc,
  FI m1 m X -> KR regs -> getr regs 12 = zw lmc -> 0 <= lmc < 600 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f__tr_flush_block + 0x898)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_send_tree) : word) m s6p_rom)
    /\ KR R /\ getr R 10 = zw S /\ getr R 11 = zw (S + 212) /\ getr R 12 = zw lmc /\ getr R 19 = zw (S + 212) /\ getr R 1 = zw (addr! (AddrP.f__tr_flush_block + 0x8a8))
    /\ (forall r : reg, reg_in r [1; 10; 11; 19]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_TFB6_13p ()) [] "#'mtp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005OS1Cg005mS1Dp,1Fp,4mem0p,3memp,1Sp,1pp,3PBLp,2spf3f2f1O:g0075S1E!sI%2spp,4lastf5O4g008=S1F!t_%8WS1Gf6g009YS1HQ!ui$:<S1I!uZ'1!u]+JO1S1KO1S1Lg00:ZS1Mg00;6S1NQ15Q1LO2dO3O2g00;YS1Of2O1O3g00<^S1Pg00=9S1Qg00=US1Rf!sP%>3S1Sf3Q!t?,!tB%1!s/'!v{$TO1S1UO1!s$,S1VO2O2f3Q!v9J7f6f5O:Q!tX$>OS1Wg00?QS1X!tJ4!s+/!s%22Q1K!tU/O1S1Y!s71O1S1Z!sz7!s/%YO1S1[!sW3\!tS:!sO4]!uc0!u]/f7f6O;!uV%@YS1^f7O1!s5%B3S1_g00C;!v86O4S1`f8f7O3!sT%DDS1af7g00EIS1bQ1b!sN$!tp$!{=$cO2S1d!u$1!wc,2S1e!sB1!uA%J!u7%f!uB,gO3!zD%EfS1hQ1FQ1A!x/%f0O1g00F?S1iQ!|0%jO3O1S1kQ!sP'f9f1O1Q!s?%!|M%i201xpB1120O2O2!yw$FaS1lQ1>!s%$Pg00G;S1mQ1Xg00H?S1np,2fxf;Q1HQ1<Q!{_0!zI/!uD2!s%%!zV$oO1S1p!wk/q!wz/!s9%rQ1MO3S1sf9g00IAS1tO5Q!tL'0!tL42!tC=!s;/4O1S1u!t1%v!tD3!tN/w!tN&xf9Q1tO5!x[$Q!#3%50O4S1y!sC$FQ1=Q1G!tl&5!tl$uO1!sp&zO2Q1Op,1SO1O3S1{!sZ<1!tv&|!sb+}!sb$g00JMS1~p,1S!w?1fO1S20!u2&21O2S22O1S23O3S24!t79L!t&%25O2S26Q1Of7O1!u]&!td7oO1S27!s[&8O2Q!t+%9!sW<3!u5'2:!u5$!yB4!s2+!xn52;O1S2<O3S2=Q16Q15O1S2>Q1Fg00JjS2?g00KJS2@f0g00LRS2AQ2>Q2:Q!s/%1z!s/'}!s/&28g00M2S2BQ2>O1O3!s$%S2C!{^$MRS2DO3S2E!uD,2f!vi$FQ1Gf=f1O2O3!|G'11r!|G$1!|G%!s$'i221RpB0122O2f0Q1WQ1XQ1ZQ1\Q!#4:>9f8O;!vh$^f:O1!s0$_Q1`f;f:!wZ&af:Q1eQ!~d&Q!~8/<!~84!~3/!s}&;!s}/<f;!s}+;!s};=!s}>Q!#3',Q!~~$!}S+?Q1sf=Q!}g3x!s:&!tF&!|A%!{k$!z`/!zH%;!zH'!yu%2=!x/$!w`'!wW%A!wW/!wR7!wM/^f=!uu/?f>!uu+>!uu;@!uu@!sq'@f?!sq+?!sq;A!sq<!vf>CQ1sfA!vf6A!vfL?!vfFE!vfO!ui$BfA!ui+B!ui;D!ui>!s`$C!s`;E!s`:!vI>GQ1sfE!vI6E!vILC!vIFI!vIOafE!uX;H!uX:p,3HLbg00N2!#31$!#3&-O!u%%PQ1QQ1Rp,1SO2S2G!s5$~p,1Sg00O5S2HO2S2Ig00P>S2J!#6s&!#Ej$2K!#9W&!s%/3!#6s&L!s,%MO1S2NO2S2OO2O2S2P!tH/g00P[S2Qp,1pO1O2S2R!tR%Q!s:'!t~&2S2SQ2OO2S2TO2S2U!#?6$QiS2VQ1QQ2I!sX+O2!s7$S!uL%O2S2W!sS%RCS2Xp,1FQ!#;=,v!tE%Y!s3$8O1S2Z!x%&!sQ4!#>O4!s2+|!uc%[O1S2\!ux']!#9z'2S2^Q2K!t#A1Q!sX1_!sB$7O1S2`O3!s]'!v623!yB%S2aO2S2bO2S2c!{B>LQ1sfJ!{B6J!{BLH!{BFN!{BN2PQ2c!sp$UQ2b!u2>PQ1sfN!u26N!u2LL!u2FR!u2O!u%%PQ2WQ2a!u2>TQ1sfR!u26R!u2LP!u2FV!u2OWQ2ag00SM!#?<HTfSfJO<!|Y%TSS2d!s^/fT!sU'fSO8!sK%U_S2eQ1X!sB%fSO4!s>%VjS2ffS!#M7&XBS2g!sM'p!sM&Q1_!tY-fT!#8r'!sr$Q2H!s7,!{y4Q1=!#5u'!sg'0!#5z'S2h!#6;+V!#@{?!s$'!w6$!ue1U!ue+T!ue$Q!u`%!s=$fT!u9%2ffT!#>g$!uV%U!sV&!uV6U!uE+U!uV3U!uV8!u;/W!u;F!zZ>YQ1sfW!zZ6W!zZLU!zZF[!zZO!w31W!w3+V!w3/X!w3$W!w3+W!w3/X!sV$W!w37X!vz+X!w33X!w3DZ!w3H!tq'Y!tq$X!tq+X!tq/Y!tq$X!tq7Y!t`+Y!tq3Y!tqD[!tqD!x|>]Q1sf[!x|6[!x|LY!x|F_!x|O!vi$[!vi$Z!vi+[!vi/\!vi$[!vi7\!vX+\!vi3\!viD^!viF!t\$\!t\/]!t\$\!t\7]!tK+]!t\3]!t\D_!t\B!xE>aQ1sf_!xE6_!xEL]!xEFc!xEOff^!vT/`!vT$_!vT7`!vC+`!vT3`!vTDb!vTD!tP'a!tP$`!tP7a!t?+a!tP3a!tPDc!#SYA!w|<eQ1sfc!w|6c!w|La!w|Fg!w|O!vH$c!vH$b!vH7d!v7+d!vH3d!vHDf!#V{D!t;0e!t&+e!t;3e!t;Dg!#W9XiQ1sfg!w[6g!w[Le!w[Fk!#SQO!v3/g!uz+h!v33h!v3Dj!#WOBafi!s|3i!s|Dk!#WZVmQ1sfk!w/6k!w/Li!w/Fo!#T7Pk!ut3l!utDn!#WeBm!siDo!#WnTqQ1sfo!v]6o!v]Lm!v]Fs!v]Qo!uaDr!ua:g00YL!#KrHqfpfg!#Kr&ZTS2iQ1XfqQ2Yg00[WS2jQ!s%7g00\6S2k!#Tm$lO1S2mO1S2nO1S2oO1S2pO1S2qO1S2rg00\US2sfpO1O5!v=$!t4&!#U0,9!#Ty$tQ2r!un+!sS12^Q2lg00^1S2u!sr52_Q2ng00_LS2v!sE%g00`iS2w!sG&!s|&!#jD'2jQ2k!v|'g00amS2xQ1Cg00c@S2y!sk$2O7!we'!t<,rQ2Y!tw$sfq!tV1rQ!u9=r!u9%Q2u!s\6_Q2nQ2v!s@&!u&%r!u&BQ!t}$Q2y!s\$!tx+!{P>vQ1sft!{P6t!{PLr!{PFx!#;mN!ux$t!vp,s!v:1u!vp>u!vp,t!s@4!vp't!vp-u!vpLt!vp1!s~'v!t\>v!t\,u!s@4!t\'u!t\-v!t\Lu!t\,!xL>zQ1sfx!xL6x!xLLv!xLF|!xLTx!vT>y!vT,x!s@4!vT'x!vT-y!vTLx!vT/!s|'z!t>,y!t>1z!t>,y!t>-z!t>Ly!t>'!wj>~Q1sf|!wj6|!wjLz!wjEp+01A!wmT|!v9,{!v91}!v9,|!v9-}!v9L|!v9,!sz'~!sz,}!sz-~!szL}!sz%!w3=p+01CQ1s!v+$!w95!s=,!w<G~!w<IE!w<S!tT%!v%'p+01@!v+,p+01B!v/K!sp$!v2%g00d`S2z!si&Cp,1S!sr$g00eiS2{fVO6!t1,C!#o2+gDS2|Q2{!#<}$}Q2`!#<d$hWS2~!s>$Q!#;k&ikS30!tp&{!uS$7g00kDS31!s~&D!tF'CQ2{fW!tA/DQ1~Q2}Q2KO2!t3%Q!t-3lMS32!sd'!t-%Q!t%+E!t%'Dg00mfS33fX!t-/EQ1~!#?F&2|Q33O1O2!t<233!t<'Q!t7%DQ3!#m=$7Q!vZ+F!t7'Eg00oAS34fY!t7/F!t4/4!vU$35!t2-4!t2,!vK$EQ34!uC3G!t2'FQ34fZ!t,/GQ1~Q35!u034!u02F!s|+g010\S36Q2KQ2NO2S37Q1SQ1R!si$S38!#sV$!sB$!s?'OO2!zo%S39!s/':!sN'!s\$;g011DS3<g011`S3=!t,%f1O3pB0000i232Ha!{C$3S3>Q3;Q3<!si'!t-+!{w$3S3?Q!to%1IQ1:O1S3@O2S3AQ!tl+3@!tl,JQ2K!s7$S3B!tw,C!s/'D!t:&!tb%3@!tb,!t\'E!t\0!sk,!t\'Ff1g012DS3Gg012^S3Hg013D!uu'O2Q38eS3IO1S3JQ3Cf4Q!s3%KQ39!}3$Bg013eS3LO1g014QS3MQ!s3&51S3NQ1Cf!y1$Og015OS3PQ1C!sE%mS3Qg016QS3R!s;'7<S3Sg017[S3TQ3Tg018;S3Ug018[S3V!|/$19FS3W!s1&iS3XQ1CQ13O2S3Yg01:LS3Z!s9$I!#v4&!$3r&3[O2O3g01:oS3\Q!sk$!s+'YQ!s\%21O2O3!s3'!xs$]O3O4g01;VS3^!z$$<6Q!u'&Q3UO2S3_g01<Xf0f2Q3GQ2?g01=JS3`O2S3aQ1F!s9&jf0f!vu$`O3dg01>V!tw$Rf1O3O4S3bi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!x`$7!sr$F!s+$~f0Q3[O2!~l%f0!uM$!xC%3!xm$7f0p,1SO1i287__arith!sz$8i297__sat16!s7$9i2:!s7&4!s7$:i2;!s7&3!s7$;!s='<!s=&5!s7$<!se%!ta+p,1S!tc$S3cQ1~Q2!t_%S3d!wZ$?5S3e!wQ$d!wA$!~h'Jf0!~_&1I!#|B&!$#6-8O1S3!$?^'!xV%g!#6K&1?SS3hp+01I!#8p$i2=1z!vM$=f4Q3cf0!#3|-IQ3c!t;&!sj'Q!se%H!#<c%37Q3:Q3>Q3?Q3AQ3DQ3EQ3FQ!|-$Q!|#-!{m$Q!{u&Q3OQ!{a&Q3Q!yR,SQ!{M$Q3UQ!{C$!zK3!{%+!$9}/!$?t'S3i!s/'j!zt%!{;:!$#&'!sW,k!sW%!{B$Q3^O7Q3_Q3b!z7%!z'%!yz%!yr9j!yr-3k!yr:!yg%!xu%!y:%!yF/!y;>jO2S3l!#:i,!t1+S3mO3Q!y?&m!y?0L!y?5!$,:$O1S3n!y$+A4S3op+01K!xA%!x{&5Q3l!x{1KQ3l!x{'!se&Q!s`%J!x{~!x{G!s%/!s8%uO1S3!$E|-3!$@4%S3r!y0J!sW+s!y0ar!y0/s!y0srO2S3t!y0/!t1'S3u!y0,u!y00N!y00pO1S3v!x~+BUS3wp+01M!x~3t!x~1MQ3t!x~'!se&Q!s`%L!s`&,3HspQ1PQ1Qg01D4S3x!$NC$2S3yQ1Q!$N$$2OO2S3zO2S3{p,4HPBL!#>1$!#^-%2p,3Hcfg01EF!#]X$!$RT&!#^X1!su%3xO7Q1PQ3!#I7$!$2Z%b!sC+2S3|Q3xO3S3}!tj$a!sw%Q!s=+~!s_$!$5<&3|O2!tz'p!$58&40!sG'S!sG0!#R9+!sL$1O2S4!s0$3O2S44!#Kj@U!#Kj%S!#Kj8S!#KjJp+01Q!#KmHW!#KmM3{Q4!t9$3}Q43!uAAY!uA&W!uA9W!uAOU!uAI!$%eN!u8&PQ3~Q42!uAA]!uA&[!uA9[!uAOY!uAI!#~&N!u8&PQ40Q41!uAAa!uA&_!uA9_!uAO]!uAI!#z~N!u8&!t9'!sg&!$QJ%2Z!$QE$45O!$T8-!sU;1I!$WV$46!s]&7!s]&4last!s`B3pO1S48!s`&9!s`$!$?~7!#9i&!$?i&!#9e'4:O2O1S4;!tpA2!$@W&4<!t;&=!t;%3lO1S4>O3!v&9K!sT&?!ti&dO1S4@!$@&&!xsAe!xs&c!xs9c!xsOa!xsI!#{uK!yo$!ui0eQ!x_BfQ!xIEfQ!x3$!wT7fQ!w9$!w14fQ!v{$!vs/!s_1g!tFFg!tF=g!tF:g!tF1!x9Ai!x9&g!x99g!x9Oe!x9I!#|SO!uN-i!vMFj!vM=j!vM:j!vM3!s]1k!sx=k!sx:k!sx/!wEAm!wE&k!wE9k!wEOi!wEIo!wEZm!v#=n!v#:n!v#1!s[1o!s[:o!s[,!vZ@21!vZ&o!vZ9o!vZOm!vZH23!vZY21!ub922!ub,g01FYg01G:S4Ag01HCS4B!#GM$21g01IJS4C!tR$g01JOS4DQ1CQ2AQ!#ei$!s0%!#f^+!s5%1R!s/;!|R&!sN=d!sN&!vh$2BQ1CO!$da'!s$/g01JlS4E!s0$L4S4Fp+020O1g01M=S4GO4S4H!$u=$1NBS4I!uK'Q4HQ2BQ4AO1O4S4JeQ4Jg01OJQ4AQ!ur+2Q!um%4Q!uh~!uh220!uh?Q4EO3Q!u^%1O1Q!uY%KO3!uD'f0O4Q!u^+2Q4K!u^/LeQ4Lg01PYS4M!x|05Q45O2S4N!#:J<25Q47O2S4O!#5^0S4P!sP69O2S4Q!}i$S4R!sG6=O2S4S!zV$S4T!sG6?O2S4U!z_$S4V!sG52!u#$W!|T%21!tY%XQ3<O2S4YO2S4ZO2S4[O2S4\O2f?Q4MQ4PQ4\f;!s1$RQ4[f7!s1$TQ4Zf3!s1$VQ4Yf2!s1$XQ3<!#3R$1MO4!s$,!tZ,!vN$g01Q4S4]!yD&5!yD~!yD41!yDK2!yD+^g01R9S4_Q!$/=9!s%UrO1S4`O1S4aO1S4bO1S4cO1S4dO1S4eO1S4fO1S4gO1S4hO1S4iO1S4jO1S4kO1S4lO1S4mO1S4nO1S4oO1S4pO1S4qO1S4!t,$sO1S4tO1S4uO1S4vO1S4wO1S4xO2!zl1!z_$Q4]Q4^Q!u\5!s[%yO1S4zO1S4{O1S4|O1S4}O1S4~!st4Q!st+g01SBS50Q4xg01TKS51Q4:O1O2S52!s^4S!tT,!sY$Q51Q3j!sT%3!sT4U!u&9!tc$54O1S55O1S56O1S57!sd4W!sd3!sO%8O1S59!sT&3<!#8|-S5:eQ5:eg01UTQ4^!|b&Ag01V]S5;!#YD$W=S5<O2S5=g01XFS5>Q1CQ5<Q2ZQ4xO4Q2AQ5=Q!s=+46Q4~!s=68Q52!s=6<Q53!s=52KQ57!s=51LQ59O4Q2BQ5=!{W1S5?O3S5@eQ5@Q4MQ1PQ2GQ1S!#La4!s%~!s%j;!#NJ0!#NP%5A!s=7!sI1B!sIC!s$AS5CO1S5DO2S5E!#Aj%PQ2RQ!#]@,Q!sE%FO2S5G!sH&!#t>$1RO2S5H!#uD%!sM%IO2S5J!sM&!sB+1IQ3fO1S5KO2S5LO2S5M!sJ65AO1S5NO2S5OO2S5!$lv/!#9u&2S5Q!xV$!#60%!sy$!tX$S!sy7BO1S5TO2S5UO2S5V!sJ612Q5C!v,%WO2S5XO2S5Y!ua1dO2S5Z!sZ$d!ua&[O2S5\!tq0+02!|v$]Q1S!#<{$1VO2S5^O2S5_!sQ/g01XfS5`Q1CQ2kQ4EQ1RO4S5aO2S5bQ1SQ5a!sc&cO2S5d!t]0!s^&!$&'$!sc,eO2S5f!sc$eQ27O2S5gO2S5h!sc7l!s^,iO2S5j!s^$iQ!uz%kO2S5l!s^7m!s^,mO2S5n!s^$m!s^&oO2S5p!s^7n!s^,qO2S5r!s^$q!s^&sO2S5t!s^7o!s^,uO2S5v!s^$u!s^&wO2S5x!s^7p!s^,yO2S5z!s^$y!s^&{O2S5|!s^7q!s^,}O2S5~!s^$}!s^%60O2S61!s^7r!s^+62O2S63Q1SQ62!s^&4O2S65!s^64`!s^,6O2S67!s^$6!s^&8O2S69!s^7a!s^,:O2S6;!s^$:!s^&<O2S6=!s^7b!s^,>O2S6?!s^$>!s^&@O2S6A!s^7c!s^,BO2S6C!s^$B!s^&DO2S6E!s^7d!s^,FO2S6G!s^$F!s^&HO2S6I!s^7e!s^,JO2S6K!s^$J!s^&LO2S6M!s^7f!s^,NO2S6O!s^$N!s^&PO2S6Q!#D`$6RO2S6SO2S6TO2S6UO2S6VO2S6!sQ$XO2S6YO2S6ZO2S6[O2S6\O2S6]O2S6^O2S6_O2S6`O2S6aO2S6bO2S6cO2S6dO2S6eO2S6fO2S6gO2S6hO2S6iO2Q4MQ2GQ5E!#t+Fp-0!yt$!#t/;g01YBS6j!#t46g01YfS6k!#tP8!#tg?!#sa$!v?$lg01ZJS6mQ3Y!#sV%S6ng01[1S6o!sk7f3O6S6pO7Q1iQ3TO1Q6nO8!#t3@i2>4__p!$%?$>S6q!up&!xM'f0O2f!$}O%1Rf1!$/1/7!s+$>S6rf0!sG$!$}$;!$+}$[!#;O36sO2!$1e$!$4?%`O!$%Q$8i2?!$%K$2!$&+$?i2@!s7&!u=%@i2A!s7&!sY%A!s='B!s=&!u_%B!se%!xdhQ!x_9Q!xZ:6p!#zFO6!#y7$6mg01[U!sA$]Q10Q2MO1O3S6t!xu&!xO-!t,AYg01\8S6u!t/&5DO2S6v!yd+w!y4C!y+%!y%+f1!xT%f0Q!x#+O2Q1Sf!#@=$!y15f0Q2G!xJ4!wX%!wu%!x%/!wv/O4Q4MQ5GQ6i!}p$RQ5F!#~vG6qQ!zN$2!$yu,+01\!tKO!yCN!#Q5$3Lg01\_g01]KS6!#{g%^4S6y!sG$lO2Q!s<$Q!s7&!#?%$O2!s6'kO2O!#Y]$^]O2!z@'O3Q!$7}+_IS6z!si$!s+$!$81$2O2f2g01_gS6{!#QT$4f1Q!s2+!zwC!yV@6lQ6uQ!$85%7O2S6|!$$g&!#3g'!{vQ!#4e84O6!|6J6|!|-$Q!{q76wO8!#5DDC4__x!#`O$C!{D1CQ1S!#59%Q1Pf3!{Q&1f2!{P02!{P1!{V1C!{\,!$#{%!zB+f[!zD%5!zDM!{i&JQ6h!s/$HQ5Ig01`ES6}!t~$Qg01a3!s1,hO3S6~!#<t$70Q3GQ3Hg01bMO2S71!su&MQ6g!su'LQ70Q!s@+PQ6f!s@'O!s@0SQ6e!s/$QQ5R!}<P1Q!#JP&!$Jj%O2!s7&p,5Hlast!}Nz!#7k~!#7k0YQ6m!$23,!uZ$!#7PS!|x$]!s]'!#7=Uf0!tL-!#7:%2K!#7:95Q!wK^!y&&VQ6d!yD'U!yD0YQ6c!s@'X!s@0\Q6b!s/$ZQ5[!x;~!x;<!#B\FgO2Q!#BT-Q!#B1/!#60Cmg01c3Q!$8:/cO2O3S72!xNYQ1QQ1g!#Bh0Q1bf1!t#$S73!xT:3z!%`2$\!|q~!|q~!|q3!#A6S72Q6uQ!#@~'!|dZ!#8I'Q73!#@t<3y!$7^%3Hsp!|\V_Q6a!s/$]Q5^!#6`PSp+029Q1VO2!s0$p+025!xa~!xa~!xa1!#F5&1V!#6O'S74!xl-74!xBVSf0!sx%!#5{%!vV$!xA7!|v$!vp$!vw[!xJ&dQ6`!s/$bQ5cQ!#=R&Q6~Q5aO4!#5t+hQ6_!s/$fQ5g!sN1e!sN/lQ6^!s/$jQ5k!sN1i!sN/pQ6]!s/$nQ5o!sN1m!sN/tQ6\!s/$rQ5s!sN1q!sN/xQ6[!s/$vQ5w!sN1u!sN/|Q6Z!s/$zQ5{!sN1y!sN-61Q6Y!sN$~Q60!sN1}!sN/5Q6X!s/$3Q64!sN062!sN/9Q6W!s/$7Q68!sN16!sN/=Q6V!s/$;Q6<!sN1:!sN/AQ6U!s/$?Q6@!sN1>!sN/EQ6T!s/$CQ6D!sN1B!sN/IQ6S!s/$GQ6H!sN1F!sN/MQ6R!s/$KQ6L!sN1J!sN/QQ3<!s/$OQ6P!sN1N!sN'!#vM0!s$K!#[#-g01cVS75!#vr%6!#vr~!#vr22!#vrJ3!#vr&76Q4wO2S77!#7Z%7Q5DO!$1h&!#]J&75Q76Q4yO2S78!sO&8!sO>zO2S79!sO&9!sO>{O2S7:!sO&:Q5K!sO;|O2S7;!sO&;Q5N!sO;}O2S7<!sO&<!$aU&!sO554O2S7=!sO&=Q5T!sO;5O2S7>!sO&!#b_$!sO96O2S7?!sO&?!ul=58O2S7!$do%7@!#6\'!sO42jQ58O1S7AO2S7B!sW&B!sW@7AO1S7CO2S7D!sW&DQ27!sW>CO1S7EO2S7F!sW&F!u[=2jQ7EO1S7GO2S7H!sW&H!sWAGO1S7IO2S7J!sW&J!sWAIO1S7KO2S7L!sW&L!sWAKO1S7MO2S7!$jT%7N!sWAMO1S7OO2S7P!sW&P!sWAOO1S7QO2S7R!sW&R!sWAQO1S7SO2S7T!sW&T!sWASO1S7UO2S7V!sW&V!sWAUO1S7WO2S7X!sW&X!sWAWO1S7YO2S7Z!sW&Z!sWAYO1S7[O2S7\!sW&\!sWA[O1S7]O2S7^!sW&^!sWA]O1S7_O2S7`!sW&`!sW'!#~T0!s$KS7aeQ7aeg01d[!t4$AQ5;g01eeS7bQ1!|$$cQ5>Q!s4$Q4wQ5DO4S7dQ2AQ!s@0y!s@&e!s@4z!s@&f!s@4{Q5KO4S7g!s@4|Q5NO4S7h!s@4}Q2!sZ$i!s@354Q5TO4S7j!s@45Q5WO4S7k!s@46!tj&l!s@48Q1VO4S7m!s@37A!s@&n!s@4CQ27O4S7o!s@4E!tP&p!s@4G!s@&q!s@4I!s@&r!s@4K!s@&s!s@4M!s@&t!s@4O!s@&u!s@4Q!s@&v!s@4S!s@&w!s@4U!s@&x!s@4W!s@&y!s@4Y!s@&z!s@4[!s@&{!s@4]!s@&|!s@4_!s@&}Q2BQ7cO1S7~!#=_6!s$CS80O2S81eQ81Q4MQ1!#n]+!#>=%5Q2kf0O3S8!}P$SQ82!#<A%S8!$d/$0!sY$!s_7!#ea$!sd%4!sd&4!sd+5!sd%S86!sg<l!sb%!#?W%87!sb+8!sb'9!sb<m!sb%!#>p%8:!sb+;!sb'<!sb<n!sb%!#>1%8=!sb+>!sb'?!sb<o!sb%!#=J%8@!#<@%S8A!sb'B!#wS$8CO2S8DO2S8EO2S8FO2!#iS$fDS8Gg01g]!#M,$1f0O2Q83epB0120Q4MQ86Q8FQ1CQ8G!$r'$!sM,5!sM/9Q8E!sM'o!sM08!sM/<Q8D!sM%g01i>!sO0;!sO/?Q8C!sv'w!sM0>!sM/BQ3<!uB%j]f0O1Q8A!sE'!$?'5!vd,g01l9S8H!#G7%8!#G7~!#G724!#G7J5!#G7&8I!|&+!#@;%8J!y@&!|#98HQ8I!{}1K!s_&K!s_G!{u&!#@w%8L!sZG!{m&M!sZ&M!sZG!{e&!#AV%8N!sZG!{]&O!sZ&O!{]&!sZ&!$<e18PeQ8Peg01m?!xZ&7!xZ~!xZ43!xZK4!xZ&Q!#7#12kQ5N!s=6!$4-%!sB8l!s=9m!s=9n!s=9oQ27O4Q!#8<12S8QeQ8QQ1Mg01n!$Lh&6!w`$B!#@c$oSS8RQ2?O2O1S8SO4S8TeQ8Tg020Zp,2fxQ1Xg021gS8UQ2rg0239S8V!vI$?Q5<O1O1S8WQ5?Q80Q8!#^Z%!wv~!wv,5!wv?S8XQ4E!ww&6!ww$Q1r!$WB$27Q1tg024AQ51Q1wO1S8YQ2AQ5<Q4_!ws%!s4%51Q2;!s4,7!sK-m!s=+4_Q2n!s40o!s40p!s40q!s4,x!s/'~!s83!$G<'21O1O2S8Z!s?'9!sq,4d!t#/4e!s40f!s40g!s40h!s40i!s4+!t4+4_Q4!u{-2!s/'3!sF-!uh04!uh04!uh04q!s40r!s40s!s40t!s40u!s40vO1!zt$<!x^9!s$OS8[Q2Bg025KS8\O1Q7AQ!|a%!#I;'!#I&'!#Hq'!#H`'!#HO'!#H>'!#H,'!#Gt'!#Gc'!#GR'!#GA'!#G0'!#Fw'!#Ff'!#FU'!#FD'!#F3'!#Ez'!#Ei'!#EX'!#EG'!#E6'!#D}'!#Dl'!#D['7}!s/&!#4c/W!#4c=W!#4c8W!#4c8W!#4c8!s=7o!s=9p!s=9q!s=9r!s=84`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9!x?94!w{94!w{94!w{94!w{94!w{94!w{94!w{:s!s=9t!s=9u!s=9v!s=%!#LgX!s$cQ2BQ8R!#4W%;Q8RQ8RO2!s6%!s>-!s%&<Q1CO2Q7bO2Q5<O2O1O9S8]Q!$bt%Q3GQ5;g026RS8^Q3M!$c2$2S8_Q5>Q!s9,Q!sZ,O4S8`O2Q1FQ8_g027\Q1XQ8UQ2rQ3`Q8VQ8Wg028^Q1r!#=I$g029kQ1CQ8XO2Q8SO5!sr+8Q8`O3dQ3ag02:KS8aQ16!&1u$6!%h#$!$Y[$6f2O1f1f0!$je%Cg02:iS8bf3f2O2Q!s/$1O2O3S8c!#rX$!sN%Q8b!&NJ$!s/%0O2!sh&6f3O1!sA$!$lC%S8dQ8c!sB&4O1!t$$!sB&g02;Sf2!tO%f0n20010!s#$12!s-%0i2D2b!$3K$Di2E2b!$Au$Ei2F1n!s1$FS8eQ!uW48dpB112D!s+$E!s+$FS8ff0Q1<Q1sQ1OQ1rO1S8gQ3GQ1CQ1r!wC%!uR$!sK%!uT$Q1<Q8gO2O3dO4i2G1HpB212Gf4!&c2$f0OL!$pe-g02<7S8h!#G,%:!#G,~!#G,26!#G,J7!#La'ig02==Q8]O1S8j!xw%PQ2>Q1FQ2?Q!&T|$2>Bg02?KQ5?g02@TO2Q8jO2O2Q2DO3S8k!$`@%!$r5'<!$r54!v9%AXS8l!#FL%8Q8iQ8]O4!$t84:!#Ct%8!$t83OQ4]Q!u+$B]!u+&mO2O1g02C`S8nQ8i!s_$g02Dh!sG&oO3!$ti%!#Ku$!yM$2O!$y@0!wx+;!wx~!wx47!wxK8!wx+pQ!wn0!wC5=!wC8Q!w>+9Q8p!w>:;!w>&9!w>:pQ!w4%Q8nQ8p!ss&!v}9!$ya@<!t7&:!$ya7!s=&!$yaH28O!$yaG>!$yaN!y%1=!y%~!y%49!y%K:!y%+q!y%C?!y%B;Q8q!y%:=!wp&;!y%:q!y%/q!ss&!y%3!vl0>!vl~!vl4:!vlK;!vl+rQ8jf1!vl51G!#;S$!vr&@!vrB<Q8r!vr:>!vr&<!vr11!vr'r!vr/r!ss&!vr1!|mA@!t/&>!|m9>!|mO<!|mIB!|mN!xy+@!xy~!xy4<!xyK=!#[k&8jf3!xv86!xv-C!xvB!#^O&A!ub~!ub4=!ubK>!{]+s!zk:A!yb&?!yb14!zk's!zk/!sP&!zk4!v`47!v`-D!v`B@!v`&B!v`~!v`4>!v`K?!v`+t!v`:B!v`&@!v`15!v`'t!v`/t!sP%!v`0!~KAD!t,&B!~K9B!~KO@!~KIFf1O2S8u!~NJ!xj29!#JW$u!xa>C!xa&E!xa~!xa4A!xaKB!xa+v!xa:E!wZ&C!wZ18!xa'v!xa/v!sP%!xa2!v+-D!v+&F!v+~!v+4B!v+KC!v++w!v+:F!v+&D!v+19!v+'w!v+/w!sP%!v+-!{eAH!t'&F!{e9F!{eOD!{eIJ!#;2N!x3'F!x3&H!x3~!x34D!x3KE!#;:'!x08I!w'&G!w'1<!%0p&!t;$I!uP~!uP4E!uPKF!z]+x!y}/!uM$G!y}1!ul3J!ul&H!sH$S8y!uo+=Q1O!#n=%z!sH,O3S8{f0!#{`&!su$!s[3!vL+J!vL~!vL4F!vLKG!vL+|Q8Y!vL+|!u[%2BQ8\!|2%!vQ:K!vQ&I!y?1>Q!vF%!s=%!|I'e!$#2${Q8eQ!#Z:'xQ8z!#Z2&w!#Z22x!#Z2+z!#Z2%!#Z,$!#9T&!'3K$wQ1MQ1N!s2%O2dO3Q8z!%jX%=Q8z!sQ$!u13M!u1&K!x\&}!u4+@f0!s?,O3i2H1b!xS$Hf1Q1xf0O6!su5L!su&!&s/1?!#4F%!&s2&g02E!#55>N!sm&L!#558L!#55NJ!#55HP!#55Hf!%9L$!{L%!vK-!th&K!th/!'6d4@O4S8~!ts,1Gf@Q1zO2S90!%H=,S91!sJ3}O2S9!'4[%93!sD225O2S94!ug&I!si%5!sK38O2S96!si&7!sD3:O2S98Q2<O3S99!vB01GfB!#F8,O!vH5S9!se$;O2S9<O2S9=O2S9>O2S9?!%d@$MQ8~Q9?Q!%K3,f@!%K0$9@!%K09f@!%K,$9A!%K,19B!sM39O2S9C!%K&$9D!sD3!t\$E!%K#$9F!sA0?O2S9G!%Jy$9HO2S9IO2S9JO2!|F&!uj%M!%`L%=!sc%f!wt/!{{%S9KfWQ9@f8Q45!&+Z$Q2@Q45Q2C!yY&6Q4MQ9BQ9J!t&37!t&5!ud+!}&&SQ9Af8Q47!t&-7!t&3DQ9I!t&39!t&14;!sy+OQ9Cf8Q49!sy-9!sy3FQ9H!sy3=!sy2>!sy+KQ9Ef8Q4=!sy-=!sy/!sp2?!sp2@!sp+JQ9Gf8Q4?!sp-?!sp-!$6;'8~e!tw$1Q9>g02FFS9LQ1=Q90!#9p/M!#9p~!#9p2I!#9pJJ!#9p&9Mg02FdS9NQ8[!~q$O2O1!y|+f<Q1z!#pr$1=!z:,2S9OO6Q91!vv'!s?&Q9KQ9O!{O'!s;'!zq,eQ1GfA!t5$f0O6i2I1!$b=$I!vi$3Q9=Q!vd&2!vd&9MQ!tj&}!tj&23f<Q1}!td+23O2S9PO6Q9!#9k&23!xL/23!|;,QQ9!#7P'3!s@$eS9R!te&}!te%!t`-5Q9<!yR22!}G5!#8<&!t3%p+02FQ94f8Q2!}H-2!}H47Q9;!ue'6!ue328!ue/28O1Q!uZ%7!uZ,9QQ!u2'28!u249Q9:!t,'8!t,4:!t,'<f<Q2:!vl,<O2S9SO6Q99!t8'<!vl0<!u_'Q9S!vi'<!s=$!xM&2:!tZ02>Q2Ef:f1g02Gif1Q2CQ2CQ3af0O5O2i2J2Hr!sx$J!s+$1!$`D2i2K3Hms!su$K!#?h$i2L4__rc!s4$L!s]$Ki2M4Hinv!s4$Mf1f0O2n211100001012!#uE%!sF$Gi2N3Hf!tF%N!sSEO2H!'Eo$O!sRC!s+$2!sL'0!sL-!#vf$i2P1e!u-$Pi2Q4Hsok!s4$Qi2R3Hf!$la$Ri2S3Hv!s3%Si2T5Hpin!uy%Ti2U4Hsc!&-r$Ui2V4Hsc0!s4$Vi2W2K!#>r$Wi2X3K2!s3%X!u,+0!uY;Y3K2!#x?$Y!v-EZ2K9!s2$Z!u`7!sR1[2K8!s2$[!sR=i2\3HfP!sM$\i2]3HfS!s3$]!sZ+!u/<^3_H!u/%^!sSE_3_H!s3%_!sSE`2_H!s2$`!sR=i2a4Hcf'!wF$ai2b5HPBL!s5%bi2c4Hsp!s4%ci2d3BLd!s3$d!{/'e3TD!s3%e!s9'f3T!sL&!&BV$G!sX%i2g3BL!{Z%g!sX-fi2h3T!s?&hi2i3Cp!#GY$ii2j5C594!uH%j!uhEk5C593!$sl$k!xIEl3C1!sS%l!sSEm3C!tW&m!xw?n1a!u@$ni2o3_H!z~%oi2p2M!y6%p!t9Eq2M!yU%q!sRC!s+$^!sLH_!sLH`!tlEr3Ha!#4$$r!sSEs3Hsc!s3$s!sS'!}M7212!$'%$`i2t2HD!s2$t!t,Eu4HPB'!s4$u!sTEv3HS!sS%v!x1?w3H!{h&wi2x3HG!#6:$xi2y2MF!s2$y!t;Ez3HA!vr%z!sSE{3HR!%:X${!sSE|2HB!s2$|!vq=i2}3HF!u<%}i2~4Hlm!wN%~i303P1!zW$30i312HK!s2$1i322H!uV$32i333!sX&33i341X!s1$4i351m!s1$5i362m1!s2$6i374regs!s4$7o").
Qed.

(* [comment removed for export] *)
Lemma g2_blk : forall regs m1 m X dmc,
  FI m1 m X -> KR regs -> getr regs 18 = zw dmc -> getr regs 20 = zw (S + 2047) -> 0 <= dmc < 600 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f__tr_flush_block + 0x8a8)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_send_tree) : word) m s6p_rom)
    /\ KR R /\ getr R 10 = zw S /\ getr R 11 = zw (S + 2504) /\ getr R 12 = zw dmc /\ getr R 20 = zw (S + 2504) /\ getr R 1 = zw (addr! (AddrP.f__tr_flush_block + 0x8bc))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 20]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_TFB6_13p ()) [] "#'sop%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005OS1Cg005mS1Dp,1Fp,4mem0p,3memp,1Sp,1pp,3PBLp,2spf3f2f1O:g0075S1E!sI%2spp,4lastf5O4g008=S1F!t_%8WS1Gf6g009YS1HQ!ui$:<S1I!uW$1Q!uS%JO1S1KO1S1Lg00:ZS1Mg00;6S1NQ15Q1LO2dO3O2g00;YS1Of2O1O3Q!t4$Q1Gf7Q!t&$Q!s}&2Q!v~%PO1S1QO1S1RQ1MQ!ss&R!ss&Q1Og00JMS!u^$S!sc$1!s%@!wV$O1S1T!s,%U!s6%!s<'VO2O1S1WO3g00<^S1Xg00=9S1Yg00=US1Zf4!u:$>3S1[f4!t}-2!t1'K!sy1\O2O2f4Q!wfJ8f7f6O:Q!tH$>OS1]g00?QS1^!t:4!s+/!s%2!sM/!zA&_O1S1`!tj/O1S1a!s71O1S1b!t77!s/%aO1S1c!sW3d!th:!sO4e!ux0!ur/f8f7O;!uk%@YS1ff8O1!s5%B3S1gg00C;!vM6O4S1hf9f8O3!sT%DDS1if8g00EIS1jQ1j!sN$!tp$!}#$kO2S1l!u$1!wx,2S1m!sB1!uA%_!u7%n!uB,oO3!|-%EfS1p!{-$A!xD%f0O1g00F?S1qQ!}r%rO3O1S1sQ!sP'f:f1O1Q!s?%!~7%i201xpB1120O2O2!y|$FaS1tQ1>!s%$Xg00G;S1uQ1^g00H?S1vp,2fxf<!|J$<!u/-1!wV4!s5/!s%%!}h$wO1S1x!wo3y!s51zQ1MO3S1{f:g00IAS1|O5Q!tL'0!tL4!s%5!zW2!~/$}!tD1!tA1~!tA%20f:Q1|O5!xN$Q!#4^50O4S21!sC$!#3Q&0!#3Q,PO1!sp&2O2Q1Op,1SO1O3S23!sZ<1!#4&$24!sb+5!sb$Q!#3l,!v|5!vc+S26!s/'7O2S28O1S29O3S2:!tA<`!t9+;O2S2<Q1Of8!#5w$!sX7R!sS&=O2Q!t%%>!t%<3!t%+?!u<&!#4a4!x^12@O1S2AO3S2BQ16Q15O1S2CQ1Fg00JjS2Dg00KJS2Ef0g00LRS2FQ2CQ2?Q!s/&2!s/'5!s/';!s/'=g00M2S2GQ2CO1O3!s$'S2H!{Y$MRS2IO3S2J!uE,2f1O2S2KQ1Gf>f1O2O3!|B'11r!|B$1!|B%!s$'i221RpB0122O2f0Q1]Q1^Q1bQ1dQ!#45>:f9O;!vi$ff;O!ym%gQ1hf<f;!wS&if;Q1mQ!~_&Q!~3/=!~34!~-/!s}&<!s}/=f<!s}+<!s};>!s}>Q!~~-Q!~y$!}N+@Q1{f>Q!}b220!s:&!tF%!|I%!{s%!z^/!zA%<!zA'!yv%2B!x1$!w`'!wW%B!wc%L!wZ'!wU7!wP/ff>!ux/@f?!ux+?!ux;A!ux@!sq'Af@!sq+@!sq;B!sq<!vi>DQ1{fB!vi6B!viL@!viFF!{B/!vfC!ui$CfB!ui+C!ui;E!ui>!s`$D!s`;F!s`:!vI>HQ1{fF!vI6F!vILD!vIFJ!vIOifF!uX;I!uX:p,3HLbg00N2!#34$!#3,-O4!u%$XQ1YQ1Zp,1SO2S2M!s5$Sp,1Sg00O5S2NO2S2Og00P>S2P!#6w&!#Bn$2Q!s6$UO1S2RO2S2SO2O2S2T!t%/g00P[S2Up,1pO!|u$V!t3%Q!s:'!t_&2S2WQ2!tU$XO2S2Y!#>m$QiS2ZQ1YQ2O!sX+O2!s7$W!u,%O2S2[!sS%RCS2\p,1F!#;--}!tE%]!s3$8O1S2^!wb&!sQ4!#>-4!s2'24!ui%_O1S2!#EY%S2!#EQ+2S2bQ2Q!t#A1Q!sX1c!sB$7O1S2dO3!s]'!v623!x{%S2eO2S2fO2S2g!z{>MQ1{fK!z{6K!z{LI!z{FO!z{N2TQ2g!sp$YQ2f!u2>QQ1{fO!u26O!u2LM!u2FS!u2O!u%%XQ2[Q2e!u2>UQ1{fS!u26S!u2LQ!u2FW!u2O[Q2eg00SM!#>xHUfTfJO<!|Y%TSS2h!s^/fU!sU'fTO8!sK%U_S2iQ1^!sB%fTO4!s>%VjS2jfT!#Ln&XBS2k!sM'p!sM&Q1g!tY-fU!#8S'!sr$Q2N!s7,!{y4Q1=!#5V'!sg'0!#5['S2l!#5t+W!#@_?!s$'!w6$!ue1V!ue+U!ue$Q!u`%!s=$fU!u9%2jfU!#>H$!uV%V!sV&!uV6V!uE+V!uV3V!uV8!u;/X!u;F!zZ>ZQ1{fX!zZ6X!zZLV!zZF\!zZO!w31X!w3+W!w3/Y!w3$X!w3+X!w3/Y!sV$X!w37Y!vz+Y!w33Y!w3D[!w3H!tq'Z!tq$Y!tq+Y!tq/Z!tq$Y!tq7Z!t`+Z!tq3Z!tqD\!tqD!x|>^Q1{f\!x|6\!x|LZ!x|F`!x|O!vi$\!vi$[!vi+\!vi/]!vi$\!vi7]!vX+]!vi3]!viD_!viF!t\$]!t\/^!t\$]!t\7^!tK+^!t\3^!t\D`!t\B!xE>bQ1{f`!xE6`!xEL^!xEFd!xEOjf_!vT/a!vT$`!vT7a!vC+a!vT3a!vTDc!vTD!tP'b!tP$a!tP7b!t?+b!tP3b!tPDd!#S=A!w|<fQ1{fd!w|6d!w|Lb!w|Fh!w|O!vH$d!vH$c!vH7e!v7+e!vH3e!vHDg!#V_D!t;0f!t&+f!t;3f!t;Dh!#VuXjQ1{fh!w[6h!w[Lf!w[Fl!#S2O!v3/h!uz+i!v33i!v3Dk!#W0Bifj!s|3j!s|Dl!#W;VnQ1{fl!w/6l!w/Lj!w/Fp!#SpPl!ut3m!utDo!#WFBn!siDp!#WOTrQ1{fp!v]6p!v]Ln!v]Ft!v]Qp!uaDs!ua:g00YL!#KrHrfqfg!#Kr&ZTS2mQ1^frQ2]g00[WS2nQ!s%7g00\6S2o!#Tm$pO1S2qO1S2rO1S2sO1S2tO1S2uO1S2vg00\US2wfqO1O5!v=$!t4&!#U0,9!#Ty$xQ2v!un+!sS12bQ2pg00^1S2y!sr52cQ2rg00_LS2z!sE%g00`iS2{!sG&!s|&!#j%'2nQ2o!v|'g00amS2|Q1Cg00c@S2}!sk$2O7!we'!t<,sQ2]!tw$wfr!tV1sQ!u9=s!u9%Q2y!s\6cQ2rQ2z!s@&!u&%s!u&BQ!t}$Q2}!s\$!tx+!{P>wQ1{fu!{P6u!{PLs!{PFy!#;mN!ux$u!vp,t!v:1v!vp>v!vp,u!s@4!vp'u!vp-v!vpLu!vp1!s~'w!t\>w!t\,v!s@4!t\'v!t\-w!t\Lv!t\,!xL>{Q1{fy!xL6y!xLLw!xLF}!xLTy!vT>z!vT,y!s@4!vT'y!vT-z!vTLy!vT/!s|'{!t>,z!t>1{!t>,z!t>-{!t>Lz!t>'!wj=p+01@Q1{f}!wm6}!wmL{!wmEp+01B!wpT}!v<,|!v<1~!v<,}!v<-~!v<L}!v<,!sz&!v'%!s}+~!s},!s@&!t$J~!t$%!w<ADQ1{!v2$!w?5!s=,!wBF!ti$!wEIF!wES!tW%!v/'p+01A!v21C!v2K!sp$!v5%g00d`S2~!si&Dp,1S!sr$g00eiS30fVO6!t1,D!#nw+gDS31Q30O1O2S32Q2d!#<p$hWS33!s>$Q!#;w&ikS34!tp%3!#KJ$7g00kDS35!s~&E!tF'DQ30fW!tA/EQ1SQ32Q2QO!t3&Q!t-3lMS36!sd'!t-%Q!t%+F!t%'Eg00mfS37fX!t-/FQ1S!#?R&31Q37O1O!t<47!t<'Q!t7%EQ3!#8L$7Q!vZ+G!t7'Fg00oAS38fY!t7/G!t4/8!vU%9!t2-8!t2,!vK$FQ38!uC3H!t2'GQ38fZ!t,/H!vF$9!u038!u02G!s|+g010\S3:Q2QQ2RO2S3;Q1[Q1Z!si$S3<!#sb$!sB$!s?'SO2!zo%S3=!s/'>!sN'!s\$?g011DS3@g011`S3A!t,%f1O3pB0000i232Ha!{C$3S3BQ3?Q3@!si'!t-+!{w$3S3CQ!to%1IQ1:O1S3DO2S3EQ!tl+3D!tl,PQ2Q!s7$S3F!tw,G!s/'H!t:&!tb%3D!tb,!t\'I!t\0!sk,!t\'Jf1g012DS3Kg012^S3Lg013D!uu'O2Q3<eS3MO1S3NQ3Gf4Q!s3%OQ3=!}3$Gg013eS3PO1g014QS3QQ!s3&51S3RQ1Cf!y1$Sg015OS3TQ1C!sE%mS3Ug016QS3V!s;'7<S3Wg017[S3XQ3Xg018;S3Yg018[S3Z!|/$19FS3[!s1&iS3\Q1CQ13O2S3]g01:LS3^!s9$I!#w;,nO1S3_!#w'%3`O2O3g01:oS3aQ!ss$!s+']Q!sd02Q!s\,bO2O3!sE&!y5%cO3O4g01;VS3d!zB$<6Q!uE&Q3YO2S3eg01<Xf0f2Q3KQ2Dg01=JS3fO2S3gQ1F!s9&jf0f!w7$fO3dg01>V!tS$Zf1O3O4S3hi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!xz$7!sr$F!s+$Sf0Q3`O2!#3-$f0Q3b!#3#%O3!y/$7f0p,1SO1i287__arith!sz$8i297__sat24!s7$9i2:!s7&2!s7$:i2;!s7&1!s7$;!s='<!s=&3!s7$<!se%!ta+!#3N$`O2S3i!#4n-!th'S3j!wu$?5S3k!wl$j!wJ$!#33&Kf0!#3&%1I!#|q&!$C^-8O1S3lO!$7T-3m!#6n&1?SS3np+01J!#9;$i2=1z!vV$=f4Q3if0!#4G-JQ3i!#4?&!sj&Q!se%I!#=1%3;Q3>Q3BQ3CQ3EQ3HQ3IQ3JQ!|Q$Q!|J-!|8$Q!|@&Q3SQ!|+&Q3U!y[,WQ!{p$Q3YQ!{f$!zf:1Q!$<-'3o!zf%!{?:27!sE%!zz$Q3dO7Q3eQ3!xR%!xG%5!yZ%!yR9o!yR-27!yR:!yG%!xU%!xr%!x~/!xs>oO2S3pQ1SQ28!xj&qO3Q!xe&q!xe0M!xe6T!u{'r!xN+A4S3sp+01L!wg%!xI&5Q3p!xI1LQ3p!xI'!se&Q!s`%K!xI~!xIF1!$Kk11Q1PO1S3t!{7/u!s/'v!xm@!#5-+!sW+w!y#av!#3S-w!y#svO2S3x!~t/!t1'S3y!y0,y!y00O!y00xO1S3z!x~+BUS3{p+01N!x~3x!x~1NQ3x!x~'!se&Q!s`%M!s`&,3HspQ1XQ1Yg01D4S3|!$Mw$2S3}Q1Y!$M\$2SO2S3~O2S40p,4HPBL!#=z$!#^'%2p,3Hcfg01EF!#]U$!$RE&!#^U1!su%3|O7Q1XQ40Q1!$2W+j!sC+2S41Q3|O3S4!#b%%!sw%Q!s=+!#IF$!$59&4!$53$!$J>%!$55%44!sG'W!sG0!#R6+!sL$5O2S46O2S47O2S48!#K^@V!#K^%T!#K^8T!#K^NR!#K^HX!#K^M40Q48!vx$2Q4!#MyAZ!uA&X!uA9X!uAOV!uAI!$%bN!u8&XQ43Q46!uAA^!uA&\!uA9\!uAOZ!uAI!#~#N!u8&XQ44Q45!uAAb!uA&`!uA9`!uAO^!uAI!#z{N!u8&!t9'!sg&!$Q+%2^!$Q#$49O!$Sy-!sU;1I!$W2$4:!s]&;!s]&4last!s`B3tO1S4<!s`&=O!$TV>1Q12Q2!$^A24>O2O1S4?!tpA2!$@T&4@!t;&A!t;%3pO1S4BO3!v&9Q!sT&C!ti&lO1S4D!$@#&!xsAf!xs&d!xs9d!xsOb!xsI!#{rK!yo$!ui0fQ!x_BgQ!xIEgQ!x3$!wT7gQ!w9$!w14gQ!v{$!vs/!s_1h!tFFh!tF=h!tF:h!tF1!x9Aj!x9&h!x99h!x9Of!x9I!#|PO!uN-j!vMFk!vM=k!vM:k!vM3!s]1l!sx=l!sx:l!sx/!wEAn!wE&l!wE9l!wEOj!wEH20!wEZn!v#=o!v#:o!v#1!s[020!s[920!s[,!vZ@22!vZ%20!vZ8!s=&!vZJn!vZI4!vZY22!ub:3!ub,g01FYg01G:S4Eg01HCS4F!#GM$22g01IJS4!tR%g01JOS4HQ1CQ2FQ1C!#FF$FQ!#fO-!s5%1Z!s/;!|R&!sN=l!sW3!vq$2GQ1!$dM/!s$/g01JlS4I!s0$L4S4Jp+021O1g01M=S4KO4S4L!$vk$1NBS4M!uV'Q4LQ2GQ4EO1O4S4NeQ4Ng01OJQ4EQ!u}+3Q!ux%5Q!us~!us<1!usAQ4IO3Q!ui%2O1Q!ud%OO3!uO'f0O4Q!ui+3Q4O!ui/PeQ4Pg01PYS4Q!y:06Q49O2S4R!#:`<26Q4;O2S4S!#5t0S4T!sP6=O2S4U!~#$S4V!sG6AO2S4W!zl$S4X!sG6CO2S4Y!zu$S4Z!sG5!#@+%LQ1MO3O2S4[!|u%22!td%\!sY52!td$]Q1WO3S4^Q3@O2S4_O2S4`O2S4aO2S4bO2S4cO2f?Q4QQ4TQ4cf;!s1$VQ4bf7!s1$XQ4af3!s1$ZQ4`f2!s1$\Q4_!#4A%QQ!t-$!#6}%MO4!s$/!th,!w7$g01Q4S4d!z8&6!z8~!z8=2!z8M3!z8+eg01R9S4fQ!$0D9!s%UvO1S4gO1S4hO1S4iO1S4jO1S4kO1S4lO1S4mO1S4nO1S4oO1S4pO1S4qO1S4rO1S4sO1S4tO1S4uO1S4!sv$wO1S4xO1S4yO1S4zO1S4{O1S4|O1S4}O1S4~O1S50O2!{`1!{S$Q4dQ4eQ!u\5!s[%1O1S52O1S53O1S54O1S55O1S56!st4U!st+g01SBS57Q50g01TKS58Q4>O1O2S59!s^4W!tT,!sY$Q58Q3o!sT%:!sT4Y!u&9!tc%;O1S5<O1S5=O1S5>!sd4[!sd6!sR%?O1S5@O1S5A!s\4]!tp61V!tp%B!sT&3@!#:f0S5CeQ5Ceg01UTQ4e!}[&Fg01V]S5D!#[-$W=S5EO2S5Fg01XFS5GQ1CQ5EQ2^Q50O4Q2FQ5FQ!s=+4:Q56!s=6<Q59!s=6@Q5:!s=52QQ5>!s=51LQ5A!s=6RQ5BO4Q2GQ5F!|P3S5HO3S5IeQ5IQ4QQ1XQ2MQ1[!#Nd4!s%~!s%j;!#PM0!#PS%5J!s=7!sI1K!sIC!s$AS5LO1S5MO2S5N!#Cm%XQ2VQ1[!#5n+!sE%OO2S5P!sH&!#v2$1ZO2S5Q!#w8%!sM%RO2S5S!sM&!sB+1IQ3lO1S5TO2S5UO2S5V!sJ65JO1S5WO2S5XO2S5Y!t=/!#;b&2S5Z!xV$!#74%QO2S5[O2S5\!sy7KO1S5]O2S5^O2S5_!sJ612Q5L!v,%`O2S5aO2S5b!ua1lO2S5c!sZ$l!ua&dO2S5e!sv4\O2S5fO2S5g!u50+023O2S5hQ1[!#?+$!sQ%iO2S5j!sQ/g01XfS5kQ1CQ2oQ4IQ1ZO4S5!tR$mQ1[Q5!%33$wO1S5nO2S5oO2S5p!u%0!sf&!$+C$!sk,qO2S5r!sk$qQ!uf%sO2S5t!sc7p!s^,uO2S5v!s^$u!s^&wO2S5x!s^7q!s^,yO2S5z!s^$y!s^&{O2S5|!s^7r!s^,}O2S5~!s^$}!s^%60O2S61!s^7s!s^+62O2S63Q1[Q62!s^&4O2S65!s^7t!s^,6O2S67!s^$6!s^&8O2S69!s^7u!s^,:O2S6;!s^$:!s^&<O2S6=!s^7v!s^,>O2S6?!s^$>!s^&@O2S6A!s^64g!s^,BO2S6C!s^$B!s^&DO2S6E!s^7h!s^,FO2S6G!s^$F!s^&HO2S6I!s^7i!s^,JO2S6K!s^$J!s^&LO2S6M!s^7j!s^,NO2S6O!s^$N!s^&PO2S6Q!s^7k!s^,RO2S6S!s^$R!s^&TO2S6U!s^7l!s^,VO2S6W!s^$V!s^&XO2S6Y!#Ee$6ZO2S6[O2S6\O2S6]O2S6^O2S6_O2S6!sV$aO2S6bO2S6cO2S6dO2S6eO2S6fO2S6gO2S6hO2S6iO2S6jO2S6kO2S6lO2S6mO2S6nO2S6oO2S6pO2S6qO2Q4QQ2MQ5N!#usFp-0!y<$!#uv;g01YBS6r!#u{6g01YfS6s!#v?8!#vV?!#uP$!v?$tg01ZJS6uQ3]!#uE%S6vg01[1S6w!sk7f3O6S6xO7Q1qQ3XO1Q6vO8!#uz@i2>4__p!$&]$>S6y!up&!xM'f0O2f!%#;%1Zf1!$0i/7!s+$>S6zf0!sG$S!#>17!#xZ&2_!#;;36{O2!$3E$!$5w%`O!$&X$8i2?!$&i%6!s7$?!#w9,!#w#%i2@!sI&!uI%@!sO%!xNhQ!xI9Q!xD:6x!#{wO6{O2O3Q6ug01[U!sA$cQ10Q1UO1O3S6|!x_&!x9-!t,A]g01\8S6}!t/&5MO2S6~!yN'70!xvC!xn%!xk+f1!x>%f0Q!wi+O2Q1[f!#?k$!xs5f0Q2M!x44!x%;!wv/O4Q4QQ5PQ6q!}Z$VQ5O!$$OG6yQ!z8$2X!#yu++01\!tKO!yCN!#Qg$3Pg01\_g01]KS71!#I8$^4S72!sG$pO2Q!s<$Q!s7&!#>3$O2!s6'oO2O!#['$^]O2!z@'O3Q!$9G+_IS73!si$!s+$!$9S$2O2f2g01_gS74!#Q}$4f1Q!s2+!zwC!yV@6tQ6}Q!$9W%7O2S75!$&@&!#3Q'!{vQ!#4O84O6!|6J75!|-$Q!{q770O8!#5-DA4__x!#b$$A!{D1C!#DN$!#5,$Xf3!{Q&1f2!{P02!{P1!{V1A!{\,V!$Hu&!zB&f[!zD%5!zDM!{i&SQ6p!s/$QQ5Rg01`ES76!t~$Yg01a3!s1,hO3S77!#<^$78Q3KQ3Lg01bMO2S79!su&VQ6o!su'UQ78Q!s@+YQ6n!s@'X!s@0\Q6m!s/$ZQ5[!}<P1Y!#I~&1!$L4$O2!s7&p,5Hlast!}Nz!#7k~!#7k0]Q6u!$3d,!uZ$!#7PS!|x$c!s]'!#7=Uf0!tL-!#7:%2Q!#7:95Z!wK^!y&&_Q6l!yD'^!yD0bQ6k!s@'a!s@0eQ6j!s/$cQ5d!x;~!x;<!#BFFoO2Q!#B>-Q!#As/!#60Cug01c!#7I$!$9k'kO2O3S7:!xNYQ1YQ1o!#BR0Q1jf1!t#$S7;!xT:3~!%aT$\!|q~!|q~!|q3!#A6S7:Q6}Q!#@~'!|dZ!#8I'Q7;!#@t<3}!$97%3Hsp!|\VgQ6i!|B'f!|B0jQ6h!s/$hQ5i!#6zP[p+02:Q1\O2!s0$p+025!x{~!x{~!x{1!#FO&1\!#6i'S7<!#>K-<!x\V[f0!sx%!#6=%!vV$!x[7!}8$!vp$!vw[!xJ&pQ6g!s/$mQ5oQ!#=l&Q77Q5lO4!xr,tQ6f!s/$rQ5s!sN1q!sN/xQ6e!s/$vQ5w!sN1u!sN/|Q6d!s/$zQ5{!sN1y!sN-61Q6c!sN$~Q60!sN1}!sN/5Q6b!s/$3Q64!sN062!sN/9Q6a!s/$7Q68!sN16!sN/=Q6`!s/$;Q6<!sN1:!sN/AQ6_!s/$?Q6@!sN1>!sN/EQ6^!s/$CQ6D!sN1B!sN/IQ6]!s/$GQ6H!sN1F!sN/MQ6\!s/$KQ6L!sN1J!sN/QQ6[!s/$OQ6P!sN1N!sN/UQ6Z!s/$SQ6T!sN1R!sN/YQ3@!s/$WQ6X!sN1V!sN'!#vs2!s$I!#Z[-g01cVS7=!#w>%7!#w>~!#w>;3!#w>L4!#w>&7>Q4~O2S7?!#7W%?Q5MO!$3>&!#]1&7=Q7>Q51O2S7@!sO&@!sO>2O2S7A!sO&A!sO>3O2S7B!sO&BQ5T!sO;4O2S7C!sO&CQ5W!sO;5O2S7!$dB%7D!$bt&!sO6;O2S7E!sO&EQ5]!sO;<O2S7F!sO&!#bF$!sO9=O2S7G!sO&G!ul>?O2S7H!sO&H!#6?'!sO5@O2S7I!sO&I!sO=2nQ5@O1S7JO2S7K!sW&KQ5n!sW=7JO1S7LO2S7M!sW&M!uS=2nQ7LO1S7NO2S7O!sW&O!sWANO1S7PO2S7Q!sW&Q!sWAPO1S7RO2S7S!sW&S!sWARO1S7TO2S7U!sW&U!sWATO1S7VO2S7W!sW&W!sWAVO1S7XO2S7Y!sW&Y!sWAXO1S7ZO2S7[!sW&[!sWAZO1S7\O2S7]!sW&]!sWA\O1S7^O2S7_!sW&_!sWA^O1S7`O2S7a!sW&a!sWA`O1S7bO2S7c!sW&c!sWAbO1S7dO2S7e!sW&e!sWAdO1S7fO2S7g!sW&g!sW'!#~:2!s$IS7heQ7heg01d[!t4$FQ5Dg01eeS7iQ1CO2S7jQ5GQ!s4$Q4~Q5MO4S7kQ2FQ!s@/51!s@&l!s@42!s@&m!s@43Q5TO4S7n!s@44Q5WO4S7o!s@45Q2QO4S7p!s@4;Q5]O4S7q!s@4<Q5`O4S7r!s@4=!tj&s!s@4?Q1\O4S7t!s@4@!s@&u!s@37JQ5nO4S7v!s@4L!tP&w!s@4N!s@&x!s@4P!s@&y!s@4R!s@&z!s@4T!s@&{!s@4V!s@&|!s@4X!s@&}!s@4Z!s@&~!s@4\!s@%80!s@4^!s@&1!s@4`!s@&2!s@4b!s@&3!s@4d!s@&4!s@4f!s@&5Q2GQ7jO1S86!#=Y8!s$AS87O2S88eQ88Q4QQ1!#n<+!#>5%6Q2of0O3S89!}+%89!#<9%S8:pB!%CP$X!s_9!#eV$!sd%;!sd&;!sd+<!sd%S8=!sg<p!sb%>!sb&>!sb+?!sb'@!sb<q!sb%!#?9%8A!sb+B!sb'C!sb<r!sb%!#>R%8D!sb+E!sb'F!sb<s!sb%!#=k%8G!#<@%S8H!sb'I!#w2$8JO2S8KO2S8LO2S8MO2!#iH$fDS8Ng01g]!sy$!v`$2Q8:epB0120Q4QQ8=Q8MQ1CQ8N!$rw$!sM,<!sM/@Q8L!sM's!sM0?!sM/CQ8K!sM%g01i>!sO0B!sO/FQ8J!sv'{!sM0E!sM/IQ3@!uB%j]f0O1Q8H!sE'!#G_0!vd2g01l9S8O!#G:%9!#G:~!#G:;5!#G:L6!#G:&8P!|5+!#@F%8Q!yK&!|298OQ8P!|01!%+b%8R!s_G!|$&!#A&%8S!sZG!{x&T!sZ&T!sZG!{p&!#Aa%8U!sZG!{h&V!sZ&V!{h&!sZ&!#=B0S8WeQ8Weg01m?!xe&8!xe~!xe=4!xeM5!xe&Q!#7=12oQ5W!s=6!$3C%!sB8p!s=9q!s=9r!s=9sQ5nO4Q!#8R12S8XeQ8XQ1Mg01nI!$N6%7!wk$G!#@y$oSS8YQ2DO2O1S8ZO4S8[eQ8[g020Zp,2fxQ1^g021gS8\Q2vg0239S8]!vK$?Q5EO1O1S8^Q5HQ87Q8!#ZO$Q!x%~!x%66!x%AS8_Q4I!x&&7!x&$Q1z!$Y1%8Q1|g024AQ58Q1~O1S8`Q2FQ5EQ4f!w~%!s4%58Q2@!s4,>!sK-q!s=+4fQ2r!s40s!s40t!s40u!su,0!s/'6!s84!$F/&27O1O2S8a!s?'A!sq,4k!t#/4l!s40m!s40n!s40!uV-!su/!uH,!t=,9!s/':!sO-u!st0v!s40w!s40x!s40y!s40z!s40{!s40|!s40}O1!zz$E!x[;!s$MS8bQ2Gg025KS8cO1Q7JQ!|g%!#IW'!#IF'!#I5'!#H|'!#Hk'!#HZ'!#HI'!#H8'!#H#'!#Gn'!#G]'!#GL'!#G;'!#G&'!#Fq'!#F`'!#FO'!#F>'!#F,'!#Et'!#Ec'!#ER'!#EA'!#E0'!#Dw'85!s/&!#4i/`!#4i=`!#4i8`!#4i8`!#4i8`!#4i8!s=7t!s=9u!s=9v!s=84g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9!wR94!w694!w694!w694!w694!w694!w694!w6:w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=%!#M'X!s$cQ2GQ8Y!#4W%DQ8YQ8YO2!s6%!s>-!s%&EQ1CO2Q7iO2Q5EO2O1O9S8dQ!$dH%Q3KQ5Dg026RS8eQ3Q!$d^$2S8fQ5GQ!s9,Q!sZ,O4S8gO2Q1FQ8fg027\Q1^Q8\Q2vQ3fQ8]Q8^g028^Q1z!#=O$g029kQ1CQ8_O2Q8ZO5!sr+8Q8gO3dQ3gg02:KS8hQ16!&3\$6!%if$!$Y]$6f2O1f1f0!$lO%Cg02:iS8if3f2O2Q!s/$1O2O3S8j!#rO$!sN%Q8i!&Om$!s/%0O2!sh&6f3O1!sA$!$n,%S8kQ8j!sB&4O1!t$$!sB&g02;Sf2!tO%f0n20010!s#$12!s-%0i2B2b!$3\$Bi2C2b!$Ap$Ci2D1n!s1$DS8lQ!uW48kpB112!#PF$C!s+$DS8mf0Q1<Q1{Q1OQ1zO1S8nQ3KQ1CQ1z!wC%!uR$!sK%!uT$Q1<Q8nO2O3dO4i2E1HpB212Ef4!&f:$f0OL!$rO-g02<7S8o!#G>%;!#G>~!#G>;7!#G>L8!#L}'pg02==Q8dO1S8q!y&%XQ2CQ1FQ2DQ!&V]$2>Bg02?KQ5Hg02@TO2Q8qO2O2Q2IO3S8r!$`M%!$t&'=!$t&4!vD%AXS8s!#F]%9Q8pQ8dO4!$v,4;!#Cz%9!$v,2!$aT$!u+$B]!u+&tO2O1g02C`S8uQ8p!s_$g02Dh!sG&vO3!$v^%!#L9$!yX$2O!${50!x'+<!x'~!x'=8!x'M9!x'+wQ!wy0!wN5>!wN8Q!wI+:Q8w!wI:<!wI&:!wI:wQ!w?%Q8uQ8w!ss&!w09!${a@=!t7&;!${a8;!${aM29O!${aG?!${aN!y41>!y4~!y4=:!y4M;!y4+x!y4C@!y4B<Q8x!y4:>!w{&<!y4:x!y4/!yf&!y44!vw0?!vw~!vw=;!vwM<!vw+yQ8qf1!vw51G!#<#$!v}&A!v}B=Q8y!v}:?!v}&=!v}11!v}'y!v}/y!ss&!v}1!}'AA!t/&?!}'9?!}'O=!}'IC!}'N!y++A!y+~!y+==!y+M>!#\P&8qf3!y%86!y%-D!y%B@!um&B!um~!um=>!umM?!{s+z!{%:B!yx&@!yx14!{%'z!{%/z!sP%!{%4!vk47!vk-E!vkBA!vk&C!vk~!vk=?!vkM@!vk+{!vk:C!vk&A!vk15!vk'{!vk/!sP&!vk0!~lAE!t,&C!~l9C!~lOA!~lIGf1O2S8|!~oJ!xu29!#KL$|!xl>D!xl&F!xl~!xl=B!xlMC!xl+}!xl:F!we&D!we18!xl'}!xl/}!sP%!xl2!v7-E!v7&G!v7~!v7=C!v7MD!v7+~!v7:G!v7&E!v719!v7'~!v7/~!sP%!v7-!{{AI!t'&G!{{9G!{{OE!{{IK!#;iN!x>'G!x>&I!x>~!x>=E!x>MF!#;q'!x;8J!w6&H!w61<!%20&!u[$J!u[~!u[=F!u[MG!zs'90!z;-9!yI$H!z;1!uw3K!uw&I!sH$S91!uz+=Q1O!#oY$92!sH,O3S93f0!#}E&!su$!s[3!vW+K!vW~!vW=G!vWMH!vW+4Q8`!vW+4!uf%2GQ8c!|S%!v\:L!v\&J!yU1>Q!vQ%!s=%!|j'ef0O1Q93Q8lQ!#[f&20Q92!#[^&~!#[^120!#[^'92!#[^%!#[Y$!#:3&!'6=$~!'@o&<!sj$dO3Q92!%mn%=Q92!sQ$!u13N!u1&L!xg&!u4,@f0!s?,O3i2F1b!x^$Ff1Q20f0O6!su5M!su&!&vB1?!#4g%!&vE&g02El!#5V=O!sm&M!#5V8M!#5VNK!#5VHQ!#5VHf@Q4Q!{W'!vK-!th&L!th-!'9c5@O4S96!ts,1Gf@Q22O2S97!%K=,S98!sJ35O2S99!'7S$9:!sD3;O2S9;!ug&J!si%<!sK3=O2S9=!si&>!sD3?O2S9?Q2AO3S9@!vB1L!vB&P!vB5S9AO2S9BO2S9CO2S9DO2S9EO2S9F!%gP$QQ96Q9FQ!%N,,f@!%N&$9G!%N&9f@!%N#$9H!%N#19I!sM3!uL$J!%M|$9K!sD3!tk$L!%My$9M!sA0!t|$N!%Ms$9OO2S9PO2S9QO2!|@&!uj%N!%c\%=!sc%f0!u%-!{u%S9RfWQ9Gf8Q49!&/A$Q2EQ49Q2H!yS&6!u}$IQ9Q!t&3;!t&5!ud+!||&SQ9Hf8Q4;!t&-;!t&3KQ9P!t&3=!t&14?!sy+OQ9Jf8Q4=!sy-=!sy3MQ9O!sy3A!sy2B!sy+KQ9Lf8Q4A!sy-A!sy/!sp2C!sp2D!sp+JQ9Nf8Q4C!sp-C!sp-!$7}'9!$^`$98Q9Eg02FFS9SQ1=Q!|Z$!#9u+N!#9u~!#9u;J!#9uLK!#9u'Tg02FdS9UQ8b!~v$O2O1!z/+f<Q22!#rK$1=!zE,2S9VO6Q98!w%'!s?&Q9RQ9V!{Z'!s;'!z|,eQ1GfA!t5$f0O6i2G1ApB212G!vt$:Q9DQ!vo&!#FT&9TQ!tj&5!tj&29f<Q25!td+2!~6$WO6Q9:!t^&29!xW/29!|F,XQ9W!#3j&!#52$eS9Y!te&5!te%!t`-<Q9C!t`';!t`4;!vL,!#5[$f<Q2;!vM/!#5r%2O6Q9<!vK,!wH&!}<1+02L!}:,!sj0KO1!#=8%!se0!#9c+!vw';!u84>Q9B!u8'=!u84=!vr0=O1Q!vg%>!vg,9XQ!v?+=!t,4@Q9A!t,'?!t,4?!t,'Af<Q2?!wy,AO2S9ZO6Q9@!t8'A!wy0A!u~+9Z!wv'A!s=$!ua'?!tZ02CQ2Jf:f1g02Gif1Q2HQ2HQ3gf0O5O2i2H2Hr!sx$H!s+$1!$cI2i2I3Hms!su$I!#@z$i2J4__rc!s4$J!s]$Ii2K4Hinv!s4$Kf1f0O2n211100001012!#x'%!sF$Ei2L3Hf!tF%L!sSEM2H!'Ix$M!sRC!s+$2!sL'0!sL-!#yL$i2N1e!u-$Ni2O4Hsok!s4$Oi2P3Hfb!s3$Pi2Q3Hv!s3%Qi2R5Hpin!uy%Ri2S4Hsc!&3B$Si2T4Hsc0!s4$Ti2U2K!#@+$Ui2V3K2!s3%V!u,+0!uY;W3K2!#z}$W!v-EX2K9!s2$X!u`7!sR1Y2K8!s2$Y!sR=i2Z3HfP!sM$Zi2[3HfS!s3$[!sZ+!u/<\3_H!u/%\!sSE]3_H!s3%]!sSE^2_!zR%^!sR=i2_4Hcf'!wF$_i2`5HPBL!s5%`i2a4Hsp!s4%ai2b3BLd!s3$b!{/'c3TD!s9%c!s9'd3T!sL&!s+%E!sX%i2e3BL!sL%e!sX-di2f3T!s?&fi2g3Cp!#Hk$gi2h5C594!uH%h!uhEi5C593!$vI$i!xIEj3C1!sS%j!sSEk3C!tW&k!xw?l1a!u@$li2m3_H!z~%mi2n2M!y6%n!t9Eo2M!yU%o!sRC!s+$\!sLH]!sLH^!tlEp3Ha!#4$$p!sSEq3Hsc!s3$q!sS'!}M7212l!tN%i2r2HD!s2$r!t,Es4HPB'!s4$s!sTEt3HS!sS%t!x1?u3H!{h&ui2v3HG!#6:$vi2w2MF!s2$w!t;Ex3HAG!s3$x!sSEy3HRC!s3$y!sSEz2HB!s2$z!vq=i2{3HF!u<%{i2|4Hdm!wN%|i2}3P2!st%}i2~3P1!#57$~i302HKpB0130i312H!uc$31i323!se&32i331X!s1$3i341m!s1$4i352m1!s2$5i364regs!s4$6o").
Qed.

(* [comment removed for export] *)
Lemma g3_blk : forall regs m1 m X,
  FI m1 m X -> KR regs -> getr regs 19 = zw (S + 212) -> getr regs 20 = zw (S + 2504) ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f__tr_flush_block + 0x8bc)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_compress_block) : word) m s6p_rom)
    /\ KR R /\ getr R 10 = zw S /\ getr R 11 = zw (S + 212) /\ getr R 12 = zw (S + 2504) /\ getr R 1 = zw (addr! (AddrP.f__tr_flush_block + 0x8cc))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  ltac2:(KReplay.run1z (kr_t_TFB6_13p ()) [] "#'BLp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005mS1Cp,1Fp,4mem0p,3memp,1Sp,1pp,3PBLp,2spf2f1f0O:g0075S1D!sI%2spp,4lastf4O4g008=S1E!tW%8WS1Ff5g009YS1GQ!ua$:<S1HQ11!s%$!uK$IO1S1JO1S1Kg00:ZS1Lg00;6S1MQ15Q1KO2dO3O2g00;YS1Ng00JMS1Op,1SQ1H!vF'1!s+1!vU&P!s,%QO1S1RO1!s4%SO2S1TO1S1UO3Q!t}$Q1Ff6Q!ts$!sz-!wg$VO1S1WO1S1XQ1LQ!td&X!td&Q1NQ!tZ4!tW+!s/%!uS$Y!tL%O1S1Z!s/'[O2S1\O1S1]O3f3Q!wPJ6f5f4!wP$<^S1^g00>OS1_g00?QS1`!tW7!s++!s%2!sJ%PO1S1a!to'!tl'b!s71O1S1c!u[=bO1S1d!sW3e!t[:!sO4f!up0!uj/f6f5O;Q!u^$@YS1gf6O1!s5%B3S1hg00C;!vE6O4S1if7f6O3!sT%DDS1jf6g00EIS1kQ1k!sN$!tp$!|Y$lO2S1m!u$12Q!z_%n!t{+2S1o!sJ1Q!u=,pO3!{c%EfS1q!yr$A!x7%f0O1g00F?S1rQ!}G%sO3O1S1tQ!sP'f8f1O1Q!s?%!}d%i201xpB1120O2O2!{m$FaS1uQ1>!s%$^g00G;S1vQ1`g00H?S1wp,2fxf:!{6$<!wH4!y$/!s>/Y!wX1xO!wi2yQ1LO3S1zf8g00IAS1{O5Q!t<'0!t<4!t92!tE5!|c$|!t51!tA1}!tA&~f8Q1{O5!x9$Q!#4'50O4S20!sC$!~,'0!~,-VO1!sp%21!}i$p,1SO1O3S22!sZ<1!~^%23!sb+4O2Q1UO3S25!s\<a!sT+6O2Q1]O3S27!sT<!t&,8!#3Q%!|<8!wQ329O1S2:O3S2;Q16Q15O1S2<Q1Eg00JjS2=g00KJS2>f0g00LRS2?Q2<Q28Q!s/&1!s/'4!s/'6g00M2S2@Q2<O1O3!s$%S2A!z1$MRS2BO3S2C!u?,2f1O2S2DQ1Ff<f1O2O3!zr'11r!zr$1!zr%!s$%i221RpB0122O2f0Q1_Q1`Q1cQ1eQ!~^?8f7!~^$Q1gf9!~Y$Q1hQ1if:f9!y#&jf9Q1oQ!}5&Q!|a/;!|a4!|\/!s}&:!s}/;f:!s}+:!s};<!s}>Q!}T-Q!}O$!|4+>Q1zf<Q!|H3~!s:&!tF%!{/%!zY%!z%%!yY%2;!wp$!wI'!w@%@!w@/!w;5!w6/gf<!u^/>f=!u^+=!u^;?!u^@!sq'?f>!sq+>!sq;@!sq<!vO>BQ1zf@!vO6@!vO[D!vOM!uR$Af@!uR+A!uR;C!uR>!s`$B!s`;D!s`:!v2>FQ1zfD!v26D!v2[H!v2MjfD!uA;G!uA:p,3HLbg00N2!~D%!~=/O4!uW$^g00=9S2Eg00=US2!sL$O2S2GQ2E!#B@%g00O5S2HO2S2Ig00P>S2J!#61&!#Cw$2K!#7b&!s%/3!#66&L!s,%MO1S2NO2S2OO2O2S2P!tR%Q2EQ2Fg00P[S2Qp,1pO1O2S2R!tR%Q!s:'!u0&2S2SQ2OO2S2TO2S2U!u=%QiS2V!sq$I!sX+O2!s7$S!uL%O2S2W!sS%RCS2Xp,1F!#Dt-|!tE%Y!s3$8O1S2Z!xC&!sQ4!#=Z1!#Bp,2!v0&[O1S2\!ux']!#9='2S2^Q2K!t#A1Q!sX1_!sB$7O1S2`O3!s]'!v623!yL%S2aO2S2bO2S2c!{5>KQ1zfI!{56I!{5[M!{5L2PQ2c!sn$UQ2b!ts>OQ1zfM!ts6M!ts[Q!tsM!tj%^Q2WQ2a!ts>SQ1zfQ!ts6Q!ts[U!tsMWQ2ag00SM!#=lHSfRfJO<!{l%TSS2d!s^/fS!sU'fRO8!sK%U_S2eQ1`!sB%fRO4!s>%VjS2ffR!#J3&XBS2g!sM'p!sM&Q1h!tY-fS!#7x'!sr$Q2H!s7,!{44Q1=!#5:'!sg'0!#5?'S2h!#5X+U!#?S?!s$'!w4$!ue1T!ue+S!ue$Q!u`%!s=$fS!u9%2ffS!#=V$!uV%T!sV&!uV6T!uE+T!uV3T!uV8!u;/V!u;F!zC>XQ1zfV!zC6V!zC[Z!zCM!vt1V!vt+U!vt/W!vt$V!vt+V!vt/W!sV$V!vt7W!vc+W!vt3W!vtDY!vtH!tq'X!tq$W!tq+W!tq/X!tq$W!tq7X!t`+X!tq3X!tqDZ!tqD!xe>\Q1zfZ!xe6Z!xe[^!xeM!vR$Z!vR$Y!vR+Z!vR/[!vR$Z!vR7[!vA+[!vR3[!vRD]!vRF!t\$[!t\/\!t\$[!t\7\!tK+\!t\3\!t\D^!t\B!x->`Q1zf^!x-6^!x-[b!x-Mff]!v=/_!v=$^!v=7_!v++_!v=3_!v=Da!v=D!tP'`!tP$_!tP7`!t?+`!tP3`!tPDb!#QDA!we<dQ1zfb!we6b!we[f!weM!v1$b!v1$a!v17c!ux+c!v13c!v1De!#TOD!t;0d!t&+d!t;3d!t;Df!#TeXhQ1zff!wD6f!wD[j!#Q<M!ut/f!uc+g!ut3g!utDi!#T{Bjfh!s|3h!s|Dj!#U-VlQ1zfj!vp6j!vp[n!#QzNj!u]3k!u]Dm!#U9Bl!siDn!#UBTpQ1zfn!vF6n!vF[r!vFOn!uJDq!uJ:g00YL!#J%Hpfofg!#J%&ZTS2iQ1`fpQ2Yg00[WS2jQ!s%7g00\6S2k!#R7$lO1S2mO1S2nO1S2oO1S2pO1S2qO1S2rg00\US2sfoO1O!vA%!t4&!#RR,9!#RC$tQ2r!un+!sS12^Q2lg00^1S2u!sr52_Q2ng00_LS2v!sE%g00`iS2w!sG&!s|&!#f|'2jQ2k!v|'g00amS2xg005OS2yg00c@S2z!sp$2O7!wj'!tA,qQ2Y!t|$sf!tz2qQ!u>=q!u>%Q2u!s\6_Q2nQ2v!s@&!u/%q!u/BQ2xQ2yQ2z!s\$!tx+!{>>uQ1zfs!{>6s!{>[w!#:nL!ua$s!vY,r!u{1t!vY>t!vY,s!s@4!vY's!vY-t!vYLs!vY1!s~'u!t\>u!t\,t!s@4!t\'t!t\-u!t\Lt!t\,!x5>yQ1zfw!x56w!x5[{!x5Rw!v=>x!v=,w!s@4!v='w!v=-x!v=Lw!v=/!s|'y!t>,x!t>1y!t>,x!t>-y!t>Lx!t>'!wS>}Q1zf{!wS6{!wSZp+01@!wVR{!uz,z!uz1|!uz,{!uz-|!uzL{!uz,!sz'}!sz,|!sz-}!szL|!sz%!vt=p+01BQ1z!v&$!vz5!s=,!v}YD!v}Q!t=%!uj+~!uj,p+01A!umK!sm$!up%g00d`S2{!si&Bp,1S!sr$g00eiS2|fVO6!t1,B!#kR+gDS2}Q2!#h{%~Q2`!#;b$hWS30!s>$!t>%g00ikS31!tp&|!uP$7g00kDS32!s~&C!tF'BQ2|fW!tA/CQ1OQ2~Q2KO2!t3%Q!t-3lMS33!sd'!t-%Q!t%+D!t%'Cg00mfS34fX!t-/DQ1O!#>D&2}Q34!#ku$!t<034!t<'Q!t7%CQ34!t7&!vZ+E!t7'Dg00oAS35fY!t7/E!t4/5!vU$36!t2-5!t2,!vK$DQ35!uC3F!t2'EQ35fZ!t,/FQ1OQ36!u035!u02E!s|+g010\S37Q2KQ2NO2S38g00>3S39Q2F!sn$S3:!#o{$!sG$Q!s?&OO2!zo%S3;!s/'<!sN'!s\$=g011DS3>g011`S3?!t2%f1O3pB0000i232Ha!{E$3S3@Q3=Q3>!si'!t-+!{w$3S3AQ!tt%1HQ1:O1S3BO2S3CQ!tl+3B!tl,JQ2K!s7$S3D!tw,E!s/'F!t:&!tb%3B!tb,!t\'G!t\0!sk,!t\'Hf1g012DS3Ig012^S3Jg013D!uu'O2Q3:eS3KO1S3LQ3Ef4Q!s3%MQ3;!}8$@g013eS3NO1g014QS3OQ!s3&51S3PQ2yf!y6$Qg015OS3RQ2y!sE%mS3Sg016QS3T!s;'7<S3Ug017[S3VQ3Vg018;S3Wg018[S3X!|4$19FS3Y!s1&iS3ZQ2yQ13O2S3[g01:LS3\!s9$H!#sT&!$;8&3]O2O3g01:oS3^Q!sk$!s+'[Q!s\&SO2O3!s3&!xs%_O3O4g01;VS3`!z,$<6Q!u'&Q3WO2S3ag01<Xf0f2Q3IQ2=g01=JS3bO2S3cQ1E!s9&jf0f!vu$bO3dg01>V!t4$Ff1O3O4S3di244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!x`$7!u5$E!s+$Of0Q3]O2!~q%f0!uM$!xC%3!xm$7f0p,1SO1i287__arith!sz$8i297__sat24!s7$9i2:!s7&2!s7$:i2;!s7&1!s7$;!s='<!s=&3!s7$<!se%!ta+p,1S!tc$S3e!tf$T!v~&f!wZ$?5S3g!wQ$f!v3$!~m'If0!~d&1H!$2j,!s%+8O1S3hO!$2v-3i!#6P&1?SS3jp+01H!#8u$i2=1z!vM$=f4Q3ef0!#4%-HQ3e!#3y&!sj&Q!se%G!#<N%38Q3<Q3@Q3AQ3CQ3FQ3GQ3HQ!|-$Q!|#-!{m$Q!{u&Q3QQ!{a&Q3S!yR,UQ!{M$Q3WQ!{C$!zK4!{%+!$Ab&3k!z]%!z|;[!sE%!zq$Q3`O7Q3aQ3d!yf%!yZ%!yQ%!yI9k!yI/[!yI:!y>%!xL%!xi%!xu/!xj>kO2S3l!t/$\!xj&mO3Q!xe&m!xe0K!xe5!$%,$O1S3n!xN+A4S3op+01J!wg%!xI&5Q3l!xI1JQ3l!xI'!se&Q!s`%I!xI~!xIG!$E^11Q1VO1S3p!{7/q!s/'r!xmA!$%#&!sW,s!y#ar!y#-3s!y#srO2S3t!#@F,!t1+S3u!y0,u!y00M!y00YO1S3v!x~+BUS3wp+01L!x~3t!x~1LQ3t!x~'!se&Q!s`%K!s`&,3HspQ1^Q2Eg01D4S3x!$Gw$2S3yQ2E!$G\$2OO2S3zO2S3{p,4HPBL!#=W$!#\W%2p,3Hcfg01EF!#\%$!$L=&!#]%1!su%3xO7Q1^Q3{!tH$!$-M%k!sC+2S3|Q3xO3S3}Q1^Q1j!sw%Q!s=+~!s_$!$1/&3|O2!tz'p!$1'&40!sG'S!sG0!#Q3+!sL$1O2S4!s0$3O2S44!#J{@T!#J{%R!#J{8R!#J{]V!#J{K3{Q44!v^$}Q43!u#AX!u#&V!u#9V!u#^!#~$L!tv&^Q3~Q42!u#A\!u#&Z!u#9Z!u#^!#zBL!tv&^Q40Q41!u#A`!u#&^!u#9^!u#^!#w;L!tv&!$K@+!se$!$KC%2Z!$K>$45O!$L~-!sU;1H!$Re$46!s]&7!s]&4last!s`B3pO1S48!s`&9O!$Y&>!#;6$\!#8Q+O1O1S4:O2O1S4;!tpA2!$;:&4<!t;&=!t;%3lO1S4>O3!v&9K!sT&?!ti&mO1S4@!$:e&!xYAd!xY&b!xY9b!xY^!#x/Ip+01]!uO0dQ!xEBeQ!x/EeQ!wq$!w:7eQ!vw$!vo4eQ!va$!vY/!s_1f!tFFf!tF=f!tF:f!tF1!wwAh!ww&f!ww9f!ww^!#xbM!u4-h!v3Fi!v3=i!v3:i!v33!s]1j!sx=j!sx:j!sx/!w'Al!w'&j!w'9j!w'^n!w'Xl!ue=m!ue:m!ue1!s[1n!s[:n!s[,!v@@20!v@&n!v@9n!v@]22!v@W20!uH921!uH,g01FYg01G:S4Ag01HCS4B!#E,$20g01IJS4C!tP$g01JOQ2yQ2?Q2y!#C{$?!s6$!#cf&!s5&F!s/;!{s&!sN<1mQ2@Q2y!$]A+!s$,S4Dg01JlS4EO3S4Fg01L4S4Gp+01oO1g01M=S4HO4S4I!$mp$1NBS4J!uA'Q4IQ2@Q4AO1O4S4KeQ4Kg01OJQ4AQ!uh+1Q!uc%3Q4FQ!t'$20O1Q!s~%LO3!si'f0O4Q!t'+1Q4L!t'/MeQ4Mg01PYS4N!w?04Q45O2S4O!#7o<24Q47O2S4P!#3E0S4Q!sP69O2S4R!{j$S4S!sG6=O2S4T!xq$S4U!sG6?O2S4V!xz$S4W!sG5!#<y%!#<>$O2S4X!$d^$4Y!sR<X!sR+Z!$d\$4[Q3>O2S4\O2S4]O2S4^O2S4_O2S4`O2f?Q4NQ4QQ4`f;!s1$SQ4_f7!s1$UQ4^f3!s1$WQ4]f2!s1$YQ4\!}S&NQ!t-$!~>%1LO4!s$/!ts,!w;$g01Q4S4a!xV&4!xV,1!xV+bg01R9S4cQ!$$s9!s%UrO1S4dO1S4eO1S4fO1S4gO1S4hO1S4iO1S4jO1S4kO1S4lO1S4mO1S4nO1S4oO1S4pO1S4qO1S4!sq$sO1S4tO1S4uO1S4vO1S4wO1S4xO1S4yO1S4zO1S4{O1S4|O2!y~1!yq$Q4aQ4bQ!u\5!s[%}O1S4~O1S50O1S51O1S52O1S53!st4R!st+g01SBS54Q4|g01TKS55Q4:O1O2S56!s^4T!tT,!sY$Q55Q3k!sT%7!sT4V!u&9!tc%8O1S59O1S5:O1S5;!sd4X!t:6!}5$2S5<!sT4Z!sT7[!sT%=!sT&3>!#7#-O2S5>eQ5>eg01UTQ4b!yu%2?g01V]S5?!#U%$W=S5@O2S5Ag01XFS5BQ2yQ5@Q2ZQ4|O4Q2?Q5AQ!s=+46Q53!s=68Q56!s=6<Q57!s=52KQ5;!s=51KQ5<!s=6XQ5=O4Q2@Q5A!#712S5CO3S5DeQ5DQ4NQ1^Q2GQ39!#Io4!s%~!s%j;!#KX0!#K^%5E!s=7!sI1F!sIC!s$AS5GO1S5HO2S5I!#?n%^Q2RQ39!#<;+!sE%JO2S5K!sH'!#q@$FO2S5!#Z7%!sM&MO2S5N!sM&!sB+1HQ3hO1S5OO2S5PO2S5Q!sJ65EO1S5RO2S5SO2S5T!t=/!#9x&2S5U!xV$!#=Y%KO2S5VO2S5W!sy7FO1S5XO2S5YO2S5Z!sJ612Q5G!v,%[O2S5\O2S5]!ua01mO2S5^Q39Q1m!ua&_O2S5`!sM/g01XfS5aQ2yQ2kQ4EQ2FO4S5bO2S5cQ39Q5b!#QK6n!wZ1dO2S5eO2S5f!tS0!t#&!#}J$!t+,gO2S5h!t+$gQ!sc%iO2S5j!sc7l!s^,kO2S5l!s^$kQ1!ve$!u\$n!s^7m!s^,oO2S5p!s^$oQ!vP%qO2S5r!s^7n!s^,sO2S5t!s^$s!s^&uO2S5v!s^7o!s^,wO2S5x!s^$w!s^&yO2S5z!s^7p!s^,{O2S5|!s^${!s^&}O2S5~!s^7q!s^+60O2S61Q39Q60!s^%62O2S63!s^7r!s^,4O2S65!s^$4!s^&6O2S67!s^64d!s^,8O2S69!s^$8!s^&:O2S6;!s^7e!s^,<O2S6=!s^$<!s^&>O2S6?!s^7f!s^,@O2S6A!s^$@!s^&BO2S6C!s^7g!s^,DO2S6E!s^$D!s^&FO2S6G!s^7h!s^,HO2S6I!s^$H!s^&JO2S6K!s^7i!s^,LO2S6M!s^$L!s^&NO2S6O!s^7j!s^,PO2S6Q!s^$P!s^&RO2S6S!s^7!}\,6TO2S6U!s^$T!s^&VO2S6W!#Da$6XO2S6YO2S6ZO2S6!sG$\O2S6]O2S6^O2S6_O2S6`O2S6aO2S6bO2S6cO2S6dO2S6eO2S6fO2S6gO2S6hO2S6iO2S6jO2S6kO2S6lO2S6mO2S6nO2S6oO2Q4NQ2GQ5I!#pXFp-0!zT$!#p[;g01YBS6p!#p`6g01YfS6q!#p|8!#q;?!#}m$!x|$rg01ZJS6sQ3[!#p&%S6tg01[1S6u!sk7f3O6S6vO7Q1rQ3VO1Q6tO8!#p_@i2>4__p!#}9$>S6w!up&!xM'f0O2f!$un&Ff1!$''/7!s+$>S6xf0Q!$xN'!#>s3!#s?&2[!#;}36yO2!$,_$!$0>%`O!#}4$8i2?!#}E%6!s7$?!#qv,!#qd%i2@!sI&!uI%@!sO%!xNhQ!xI9Q!xD:6v!#v\O6yO2O3Q6sg01[U!sA$_Q10Q2MO1O3S6z!x_&!x9-!t,A[g01\8S6{!t/&5HO2S6|!yN+}!xvC!xn%!xk+f1!x>%f0Q!wi+O2Q39f!#@U$!xs5f0Q2G!x44!x%;!wv/O4Q4NQ5KQ6o!}Z$RQ5J!#{4G6wQ!z8%!$p;,+01\!tKO!yCOyQ2?Q3Ng01\_g01]KS6~!#Iz$^4S7!sJ%lO2Q!s<$Q!s7&!#?K$O2!s6'kO2O3O3g01^]O2!z@'O3Q!$3a+_IS71!si$!s+$!$3m$2O2f2g01_gS72!#YH$4f1Q!s2+!zwC!yV@6rQ6{Q!$3q%7O2S7!#|}'!#3Q'!{vQ!#4O84O6!|6J73!|-$Q!{q76}O8!#5-DA4__x!#_,$A!{D02yQ39!#4{%Q1^f3!{Q&1f2!{P02!{P1!{V1A!{\,R!$C<&!zB&f[!zD%5!zDM!{i&NQ6n!s/$LQ5Mg01`ES74!u%$Eg01a3!s1,hO3S75!#<^$76Q3IQ3Jg01bMO2S77!su&QQ6m!su'PQ76Q!s@+TQ6l!s@'S!s@0WQ6k!s/$UQ5V!}<QE!#Jh&!$FS%O2!s7&p,5Hlast!}N{!#7k~!#7k/[Q6s!$-I,!uZ$!#7PS!|x$_!s]'!#7=Uf0!tL-!#7:%2K!#7:95U!wK^!y&&ZQ6j!yD'Y!yD0]Q6i!s@'\!s@0`Q6h!s/$^Q5_!x;~!x;<!#BFE1pO2Q!#B>-Q!#As/!#60Csg01c3Q!$4P/lO2O3S78!xNYQ2EQ1p!#BR0Q1kf1!t#$S79!xT:3z!%V1$\!|q~!|q~!|q3!#A6S78Q6{Q!#@~'!|dZ!#8I'Q79!#@t<3y!$3t%3Hsp!|\VfQ6g!s/$cQ5eQ!#8-&Q75Q5bO4!|P,jQ6f!s/$hQ5i!sN1g!sN/nQ6e!s/$lQ5m!sN1k!sN/rQ6d!s/$pQ5q!sN1o!sN/vQ6c!s/$tQ5u!sN1s!sN/zQ6b!s/$xQ5y!sN1w!sN/~Q6a!s/$|Q5}!sN1{!sN-63Q6`!s/$1Q62!sN060!sN/7Q6_!s/$5Q66!sN14!sN/;Q6^!s/$9Q6:!sN18!sN/?Q6]!s/$=Q6>!sN1<!sN/CQ6\!s/$AQ6B!sN1@!sN/GQ6[!s/$EQ6F!sN1D!sN/KQ6Z!s/$IQ6J!sN1H!sN/OQ6Y!s/$MQ6N!sN1L!sN/SQ6X!s/$QQ6R!sN1P!sN/WQ3>!s/$UQ6V!sN1T!sN'!#q%2!s$I!#Um-g01cVS7:!#qL%5!#qL+2!#qL&7;Q4{O2S7<!}'&<!}'$!#dl+EQ2FQ7:Q7;Q4}O2S7=!sO&=!sO>~O2S7>!sO&>!sO=50O2S7?!sO&?Q5O!sO;1O2S7@!sO&@Q5R!sO;2O2S7A!sO&A!$Vb&!sO68O2S7!$XY%7BQ5X!sO;9O2S7C!sO&CQ5[!sO;:O2S7D!sO&D!ul=2jQ5:O1S7EO2S7F!sW&FQ5d!sW=7EO1S7GO2S7H!sW&H!sWAGO1S7IO2S7J!sW&JQ1K!sW>IO1S7KO2S7L!sW&L!uc=2jQ7KO1S7MO2S7!$^-%7N!sWAMO1S7OO2S7P!sW&P!sWAOO1S7QO2S7R!sW&R!sWAQO1S7SO2S7T!sW&T!sWASO1S7UO2S7V!sW&V!sWAUO1S7WO2S7X!sW&X!sWAWO1S7YO2S7Z!sW&Z!sWAYO1S7[O2S7\!sW&\!sWA[O1S7]O2S7^!sW&^!sWA]O1S7_O2S7`!sW&`!sWA_O1S7aO2S7b!sW&b!sWAaO1S7cO2S7d!sW&d!sWAcO1S7eO2S7f!sW&f!sW'!#x`2!s$IS7geQ7geg01d[!t4$?Q5?g01eeS7hQ2yO2S7iQ5BQ!s4$Q4{Q5HO4S7jQ2?Q!s@0}!s@&k!s@4~!s@&l!s@350Q5OO4S7m!s@41Q5RO4S7n!s@42Q2KO4S7o!s@48Q5XO4S7p!s@49Q5[O4S7q!s@4:!tj&r!s@37EQ5dO4S7s!s@4G!s@&t!s@4IQ1!tj$u!s@4K!tP&v!s@4M!s@&w!s@4O!s@&x!s@4Q!s@&y!s@4S!s@&z!s@4U!s@&{!s@4W!s@&|!s@4Y!s@&}!s@4[!s@&~!s@4]!s@%80!s@4_!s@&1!s@4a!s@&2!s@4c!s@&3!s@4e!s@&4Q2@Q7iO1S85!$6x4!s$ES86O2S87eQ87Q4NQ!#gx,!#>E%4Q2kf0O3S88!}+%88!#<I%S89pB!%6-$^!s_9!#_:$!sd%:!sd&:!sd+;!sd%S8<!sg<l!sb%!#?6%8=!sb+>!sb'?!sb<m!sb%!#>O%8!#>O&S8A!sb'B!sb<n!sb%!#=h%8C!sb+D!sb'E!sb<o!sb%!#=J%8F!#<@%S8G!sb'H!#pn$8IO2S8JO2S8KO2S8LO2!#c+$fDS8Mg01g]!sy$!v`$2Q89epB0120Q4NQ8<Q8LQ2yQ8M!$g@$!sM,;!sM/?Q8K!sM'o!sM0>!sM/BQ8J!sM%g01i>!sO0A!sO/EQ8I!sv'w!sM0D!sM/HQ3>!uB%j]f0O1Q8G!sE'!#F10!vd2g01l9S8N!#Ed%7!#Ed+4!#Ed&8O!zO+!#>`%8P!we&!zL98NQ8O!zJ1Q!s_&Q!s_G!zB&!#?D%8R!sZG!z:&S!sZ&S!sZG!z2&!#?{%8T!sZG!z&&U!sZ&U!z&&!sZ&!#;\0S8VeQ8Veg01m?!w#&6!w#,3!w#&!#3q22kQ5R!s=6!$&s%!sB8l!s=9m!s=9n!s=9oQ1KO4Q!#5-12S8WeQ8WQ1Lg01nI!$CN%5!v,$@!#=U$oSS8XQ2=O2O1S8YO4S8ZeQ8Zg020Zp,2fxQ1`g021gS8[Q2rg0239S8\Q2@Q1?Q5@O1O1S8]Q5CQ86Q8Yp+028Q4DQ4E!vL&5!vL$Q1y!$JV$26Q1{g024AQ55Q1}O1S8^Q2?Q5@Q4c!vH%!s4%55Q29!s4,;!sK-m!s=+4cQ2n!s40o!s40p!s40q!s4,|!s~'3!s84<!s/'=!sa,4h!so/4i!s40j!s40k!s40l!s40!u/,!t4556!s/'7!sX-r!sf0s!s40t!s40u!s40v!s40w!s40x!s40y!s40zO1!y4$@!$Kf6!s$QS8_Q2@g025KS8`O1Q7EQ!zy%!#DE'!#D4'!#C{'!#Cj'!#CY'!#CH'!#C7'!#B~'!#Bm'!#B\'!#BK'!#B:'!#B%'!#Ap'!#A_'!#AN'!#A='!#A+'!#@s'!#@b'!#@Q'!#@@'!#@/'!#?v'!#?e'8!~{8[!~{>[!~{9[!~{9[!~{9!s=7o!s=9p!s=9q!s=9r!s=84d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9!w;94!vw94!vw94!vw94!vw94!vw94!vw94!vw:s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=%!#GqX!s$cQ2@Q8X!#4W%?Q8XQ8XO2!s6%!s>-!s%&@Q2yO2Q7hO2Q5@O2O1O9S8a!$Wr&Q3IQ5?g026RS8bQ3O!$X0$2S8cQ5BQ!s9,Q!sZ,O4S8dO2Q1EQ8cg027\Q1`Q8[Q2rQ3bQ8\Q8]g028^Q1y!#;a$g029k!vX$DO2Q8YO5!sr+8Q8dO3dQ3cg02:KS8eQ16!%wN$6!%WI$!$Nq$6f2O1f1f0!$]~$2yg02:iS8ff3f2O2Q!s/$1O2O3S8g!#lV$!sN%Q8f!&:Q$!s/%0O2!$^h%6f3O1!sA$!$_Z%S8hQ8g!sB&4O1!t$$!sB&g02;S!&Lz%3f0n20010!s#$12!s-%0i2B2b!$$-$Bi2C2b!$6B$Ci2D1n!s1$DS8iQ!uW48hpB112B!s+$C!s+$DS8jf0Q1<Q1zQ1NQ1yO1S8kQ3IQ2yQ1y!wC%!uR$!sK%!uT$Q1<Q8kO2O3dO4i2E1HpB212Ef4f3!u1&L!$cd-g02<7S8l!#Cj%9!#Cj+6!#Gk'mg02==Q8aO1S8n!wD%^Q2<!tN$=Q!&?P$2>Bg02?KQ5Cg02@TO2Q8nO2O2Q2BO3S8o!$S{%!$cq';!$cq4!t^%AXS8p!#C1%7Q8mQ8aO4!$e\49!#B+%7!$e\3NQ4aQ!u+$B]!u+&qO2O1g02C`S8rQ8m!s_$g02Dh!sG&sO3!$f5%!#G#$!wr$2O!$jJ0!vE+:!vE,7!vE+tQ!v;0!uh5<!uh8Q!uc+8Q8t!uc::!uc&8!uc:tQ!uY%Q8rQ8t!ss&!uJ9!$iR@;!t7&9!$iR7!s=&!$iRX=!$iRL!w41<!w4,9!w4+u!w4C>!w4B:Q8u!w4:<!u{&:!w4:u!w4/u!ss&!w43!u90=!u9,:!u9+vQ8nf1!u951F!#4u$!u?&?!u?B;Q8v!u?:=!u?&;!u?11!u?'v!u?/v!ss&!u?1!yEA?!t/&=!yE9=!yE^A!yEL!w++?!w+,<!#QX&8nf3!w%86!w%-B!w%B>!t/&@!t/,=!x5+w!wC:@!v:&>!v:14!wC'w!wC/w!sP%!wC4!u,47!u,-C!u,B!#Th&A!u,,>!u,+x!u,:A!u,&?!u,15!u,'x!u,/!xs&!u,0!yHAC!t,&A!yH9A!yH^Ef1O2S8y!yKH!vu29!#>\$y!vl>B!vl&D!vl,A!vl+z!vl:D!ue&B!ue18!vl'z!vl/!sP&!vl2!tQ-C!tQ&E!tQ,B!tQ+{!tQ:E!tQ&C!tQ19!tQ'{!tQ/{!sP%!tQ-!x=AG!t'&E!x=9E!x=^I!~_M!v>'E!v>&G!v>,D!~g+!v;8H!u6&F!u61<!$m0&!su$H!su,E!w5+|!vU/|!sj%!vU0!t93I!t9&G!sH$S8}!t<+=Q1N!#[O%~!sH,O3S90f0!#d9&!su$!s[3!tq+I!tq,F!tq'91Q8^!tq'91!t$%2@Q8`!$on$!tv:J!tv&H!v11>Q!tk%!s=%!w^'ef0O1Q90Q8iQ!#F-'~Q8~!#E~&}!#E~2~!#E~+~!#E~%!#Ey$!}C'!&b%$}!&k7&<!sj$dO3Q8~!%GE$1=Q8~!sQ$!u13L!u1&J!w%%92!u4+@f0!s?,O3i2F1b!vx$Ff1Q1~f0O6!su5K!su&!&Kg1?!{C&!&Kj&g02El!|2>M!sm&K!|29K!|2^O!|2Gf@Q4N!te&!v1/!tN&J!tN-!&e55@O4S9!$v4,1Ff@Q21O2S94!&d}-95!sJ34O2S96!%#,$97!sD36O2S98!$~w$99!sD38O2S9:Q2:O3S9!us11FfB!#;K,N!uy5S9<O2S9=O2S9>O2S9?O2S9@!%AQ$NQ93Q9!v1%!t?,45O2S9A!%'69f@!%'3$9B!%'319C!sM39O2S9D!%'0$9E!sD3!ta$F!%',$9G!sA0!tr$H!%'#$9IO2S9JO2S9KO2!{Z&!ue%L!%=w%=!sc%f0!u%-!{7%S9LfWQ9Af8Q45!%`%$Q2>Q45Q2A!y/&6!u}$CQ9K!t&37!t&5!ud+!|>&SQ9Bf8Q47!t&-7!t&3EQ9J!t&39!t&14;!sy+OQ9Df8Q49!sy-9!sy3GQ9I!sy3=!sy2>!sy+KQ9Ff8Q4=!sy-=!sy/!sp2?!sp2@!sp+JQ9Hf8Q4?!sp-?!sp-!#tM'93e!tw$5Q9?g02FFS9MQ1=Q94!#7Q/L!#7Q+I!#7Q'Ng02FdS9OQ8_Q!}{&1!xI+f<Q21!#ZG$1=!x_,2S9PO6Q95!uC'!s?&Q9LQ9P!yt'!s;'!y>,eQ1FfA!t5$f0O6i2G1ApB212G!u6$7Q9>Q!u1&6!u1&9NQ!tj&4!tj'Uf<Q24!td,UO2S9QO6Q97!t^'U!yb0U!vq'Q9Q!tk'U!s=$!t_'4!t_%!tZ-9Q9=!tZ'8!tZ46!tZ']f<Q26!tZ,]O2S9RO6Q99!tZ']!tZ0]!tZ,R!tZ']!s=$!tZ'6!tZ4;Q9<!tZ':!tZ48!tZ&2:f<Q28!tZ+2:O2S9SO6Q9;!tZ&2:!tZ/2:!tZ,S!tZ&2!#5Q$!tZ'8!tZ02<Q2Cf:f1g02Gif1Q2AQ2AQ3cf0O5O2i2H2Hr!sx$H!s+$1!$Bp0i2I3Hms!ss$I!#<i$i2J4__rc!s4$J!s[$Ii2K4Hinv!s4$Kf1f0O2n211100001012!#^:%!sF$Ei2L3Hf!tD%L!sSEM2H!&rm$M!sRC!s+$2!sL'0!sL-!#_[$i2N1e!u-$Ni2O4Hsok!s4$Oi2P3Hfb!s3$Pi2Q3Hv!s3%Qi2R5Hpin!uy%Ri2S4Hsc!%``$Si2T4Hsc0!s4$Ti2U2K!#<5$Ui2V3K2!s3%V!u,+0!uY;W3K2!#a4$W!v-EX2K9!s2$X!u`7!sR1Y2K8!s2$Y!sR=i2Z3HfP!sM$Zi2[3HfS!s3$[!sZ+!u/<\3_H!u/%\!sSE]3_H!s3%]!sSE^2_!zP%^!sR=i2_4Hcf'!wF$_i2`5HPBL!s5%`i2a4Hsp!s4%ai2b3BL!$U#$b!{/'c3TD!s9%c!s9'd3T!sL&!s+%E!sX%i2e3BL!sL%e!sX-di2f3T!s?&fi2g3Cp!#DZ$gi2h5C594!uH%h!uhEi5C593!$V`$i!xIEj3C1!sS%j!sSEk3C!tW&k!xw?l1a!u@$li2m3_H!z~%mi2n2M!y6%n!t9Eo2M!yU%o!sRC!s+$\!sLH]!sLH^!tlEp3Ha!#4$$p!sSEq3Hsc!s3$q!sS'!}M7212l!tN%i2r2HD!s2$r!t,Es4HPB'!s4$s!sTEt3HS!sS%t!x1?u3H!{h&ui2v3HG!#6:$vi2w2MF!s2$w!t;Ex3HAG!s3$x!sSEy3HRC!s3$y!sSEz2HB!s2$z!vq=i2{3HF!u<%{i2|3P2!sf%|i2}3P1!#5U$}i2~2HK!s2$~i302H!uU$30i311X!s1$1i321m!s1$2i332m1!s2$3i344regs!s4$4o").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma dyn_tail : forall regs m1 m X11 lmc dmc,
  FI m1 m X11 -> KR regs -> getr regs 12 = zw lmc -> getr regs 18 = zw dmc -> getr regs 20 = zw (S + 2047) ->
  (0 <= lmc /\ lmc + 1 < 573) -> (0 <= dmc /\ dmc + 1 < 61) -> BINV PBL X11 ->
  let X12 := send_tree X11 TL lmc in
  let X13 := send_tree X12 TD dmc in
  let X14 := compress_block X13 (ds_dyn_ltree_fc X13) (ds_dyn_ltree_dl X13) (ds_dyn_dtree_fc X13) (ds_dyn_dtree_dl X13) in
  ((forall i, 0 <= i <= lmc -> 0 <= Len X11 TL i <= 15) /\ (forall i, 0 <= i < 573 -> 0 <= arr_get (tree_dl X11 TL) i < 65536)
      /\ (forall c, 0 <= c < 39 -> 0 <= arr_get (ds_bl_tree_fc X11) c < 65536) /\ (forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_dl X11) c < 16)
      /\ RefSendTree4.send_tree_safe PBL X11 TL lmc) ->
  ((forall i, 0 <= i <= dmc -> 0 <= Len X12 TD i <= 15) /\ (forall i, 0 <= i < 61 -> 0 <= arr_get (tree_dl X12 TD) i < 65536)
      /\ (forall c, 0 <= c < 39 -> 0 <= arr_get (ds_bl_tree_fc X12) c < 65536) /\ (forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_dl X12) c < 16)
      /\ RefSendTree4.send_tree_safe PBL X12 TD dmc) ->
  (compress_block_ok PBL X13 (ds_dyn_ltree_fc X13) (ds_dyn_ltree_dl X13) (ds_dyn_dtree_fc X13) (ds_dyn_dtree_dl X13)
      /\ (forall i, 0 <= i < 286 -> 0 <= arr_get (ds_dyn_ltree_fc X13) i < 65536)
      /\ (forall i, 0 <= i < 30 -> 0 <= arr_get (ds_dyn_dtree_fc X13) i < 65536)
      /\ (0 <= ds_sym_next X13 /\ ds_sym_next X13 + 3 < 2 ^ 31) /\ (0 <= ds_lit_bufsize X13 < 2 ^ 32)) ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f__tr_flush_block + 0x898)) : word) m s6p_rom) (mkst R LPC m' s6p_rom)
    /\ FI m1 m' (init_block X14) /\ KR R
    /\ (forall r : reg, reg_in r [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 28; 29; 30; 31]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X11 lmc dmc HF HK P12 P18 P20 Hlm Hdm HBI11. cbv zeta.
  intros (HLenL & HdlL & HbcL & HblL & HsafeL) (HLenD & HdlD & HbcD & HblD & HsafeD) (Hcb & Hlfc & Hdfc & Hsn & Hlb).
  pose proof HLb as ((HS1 & HS2) & _). unfold dsl_SIZE in HS2.
  (* [comment removed for export] *)
  destruct (g1_blk regs m1 m X11 lmc HF HK P12 ltac:(lia)) as (R0 & Hms0 & HK0 & A10 & A11 & A12 & A19 & A1 & Hfr0).
  destruct (call_st R0 m1 m X11 TL lmc ((waddr! (AddrP.f__tr_flush_block + 0x8a8)) : word) HF ltac:(apply ret_ok_even; reflexivity)
              ltac:(left; reflexivity) ltac:(change (tsize TL) with 573; lia)
              HLenL ltac:(change (tsize TL) with 573; exact HdlL) HbcL HblL HBI11 HPBL HsafeL
              A10 ltac:(cbn [toff]; exact A11) A12 (proj2 (proj2 (proj2 (proj2 HK0)))) ltac:(rewrite A1; apply bv_eq; reflexivity))
    as (R1 & ma & Hms1 & HF1 & HP1 & _ & Q2a & Hfr1).
  set (X12 := send_tree X11 TL lmc) in *.
  destruct HP1 as (HBI12 & Tfc12 & Tdl12 & Hpl12 & Hlens12).
  assert (HK1 : KR R1 /\ getr R1 18 = zw dmc /\ getr R1 20 = zw (S + 2047)).
  { destruct HK0 as (K8 & K9 & K21 & K22 & K2). unfold KR.
    rewrite !(Hfr1 8%bv eq_refl), !(Hfr1 9%bv eq_refl), !(Hfr1 21%bv eq_refl), !(Hfr1 22%bv eq_refl), Q2a,
            (Hfr1 18%bv eq_refl), (Hfr1 20%bv eq_refl), (Hfr0 18%bv eq_refl), (Hfr0 20%bv eq_refl).
    repeat split; assumption. }
  destruct HK1 as (HK1 & B18 & B20).
  (* [comment removed for export] *)
  destruct (g2_blk R1 m1 ma X12 dmc HF1 HK1 B18 B20 ltac:(lia)) as (R2 & Hms2 & HK2 & C10 & C11 & C12 & C20 & C1 & Hfr2).
  destruct (call_st R2 m1 ma X12 TD dmc ((waddr! (AddrP.f__tr_flush_block + 0x8bc)) : word) HF1 ltac:(apply ret_ok_even; reflexivity)
              ltac:(right; reflexivity) ltac:(change (tsize TD) with 61; lia)
              HLenD ltac:(change (tsize TD) with 61; exact HdlD) HbcD HblD HBI12 HPBL HsafeD
              C10 ltac:(cbn [toff]; exact C11) C12 (proj2 (proj2 (proj2 (proj2 HK2)))) ltac:(rewrite C1; apply bv_eq; reflexivity))
    as (R3 & mb' & Hms3 & HF3 & HP3 & _ & Q2b & Hfr3).
  set (X13 := send_tree X12 TD dmc) in *.
  destruct HP3 as (HBI13 & Tfc13 & Tdl13 & Hpl13 & Hlens13).
  assert (HK3 : KR R3 /\ getr R3 19 = zw (S + 212) /\ getr R3 20 = zw (S + 2504)).
  { destruct HK2 as (K8 & K9 & K21 & K22 & K2). unfold KR.
    rewrite !(Hfr3 8%bv eq_refl), !(Hfr3 9%bv eq_refl), !(Hfr3 21%bv eq_refl), !(Hfr3 22%bv eq_refl), Q2b,
            (Hfr3 19%bv eq_refl), (Hfr3 20%bv eq_refl), (Hfr2 19%bv eq_refl), (Hfr1 19%bv eq_refl).
    repeat split; assumption. }
  destruct HK3 as (HK3 & D19 & D20).
  (* [comment removed for export] *)
  destruct (g3_blk R3 m1 mb' X13 HF3 HK3 D19 D20) as (R4 & Hms4 & HK4 & E10 & E11 & E12 & E1 & Hfr4).
  assert (HT : forall m'' s', BR6p (Fmin S PB PBL SP 48) mb' S p PBL m'' s' ->
     (forall t, tree_fc s' t = tree_fc X13 t) -> (forall t, tree_dl s' t = tree_dl X13 t) -> trees_rod_clear6p m'' ->
     cells DPImg.psegs m'' (S + 212) 4 2 286 (arr_get (ds_dyn_ltree_fc X13)) /\ cells DPImg.psegs m'' (S + 212 + 2) 4 2 286 (arr_get (ds_dyn_ltree_dl X13))
     /\ cells DPImg.psegs m'' (S + 2504) 4 2 30 (arr_get (ds_dyn_dtree_fc X13)) /\ cells DPImg.psegs m'' (S + 2504 + 2) 4 2 30 (arr_get (ds_dyn_dtree_dl X13))).
  { intros m'' s' HB'' Hfc'' Hdl'' _.
    pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB'') as (_ & Har'' & _).
    pose proof (arrays_fc DPImg.psegs _ _ _ TL Har'') as T1. pose proof (arrays_dl DPImg.psegs _ _ _ TL Har'') as T2.
    pose proof (arrays_fc DPImg.psegs _ _ _ TD Har'') as T3. pose proof (arrays_dl DPImg.psegs _ _ _ TD Har'') as T4.
    rewrite Hfc'' in T1, T3. rewrite Hdl'' in T2, T4. cbn [toff tsize tree_fc tree_dl] in T1, T2, T3, T4.
    split; [intros i Hi; apply T1; lia|]. split; [intros i Hi; apply T2; lia|].
    split; [intros i Hi; apply T3; lia|]. intros i Hi; apply T4; lia. }
  destruct (call_cb R4 m1 mb' X13 (S + 212) (S + 2504) (ds_dyn_ltree_fc X13) (ds_dyn_ltree_dl X13) (ds_dyn_dtree_fc X13) (ds_dyn_dtree_dl X13)
              ((waddr! (AddrP.f__tr_flush_block + 0x8cc)) : word) HF3 ltac:(apply ret_ok_even; reflexivity) Hcb HT ltac:(lia) ltac:(lia) Hsn Hlb HPBL
              E10 E11 E12 (proj2 (proj2 (proj2 (proj2 HK4)))) ltac:(rewrite E1; apply bv_eq; reflexivity))
    as (R5 & mc' & Hms5 & HF5 & _ & Q2c & Hfr5).
  assert (HK5 : KR R5).
  { destruct HK4 as (K8 & K9 & K21 & K22 & K2). unfold KR.
    rewrite !(Hfr5 8%bv eq_refl), !(Hfr5 9%bv eq_refl), !(Hfr5 21%bv eq_refl), !(Hfr5 22%bv eq_refl), Q2c. repeat split; assumption. }
  (* [comment removed for export] *)
  destruct (ibg_blk ((waddr! (AddrP.f__tr_flush_block + 0x8cc)) : word) (addr! (AddrP.f__tr_flush_block + 0x8d4)) R5 m1 mc' _ ltac:(right; right; split; reflexivity) HF5 HK5) as (R6p & Hms6 & HK6 & G10 & G1 & Hfr6).
  destruct (call_ib R6p m1 mc' _ ((waddr! (AddrP.f__tr_flush_block + 0x8d4)) : word) HF5 ltac:(apply ret_ok_even; reflexivity) G10 ltac:(rewrite G1; apply bv_eq; reflexivity))
    as (R7 & md' & Hms7 & HF7 & _ & Hfr7).
  assert (HK7 : KR R7).
  { destruct HK6 as (K8 & K9 & K21 & K22 & K2). unfold KR.
    rewrite !(Hfr7 8%bv eq_refl), !(Hfr7 9%bv eq_refl), !(Hfr7 21%bv eq_refl), !(Hfr7 22%bv eq_refl), !(Hfr7 2%bv eq_refl). repeat split; assumption. }
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6P.TFB6_13p.FXG.Walk.lt_blk ((waddr! (AddrP.f__tr_flush_block + 0x8d4)) : word) R7 m1 md' _ ltac:(right; right; reflexivity) HF7 HK7) as (R8 & Hms8 & HK8 & Hfr8).
  exists R8, md'. split.
  { eapply msteps_trans; [exact Hms0|]. eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|].
    eapply msteps_trans; [exact Hms3|]. eapply msteps_trans; [exact Hms4|]. eapply msteps_trans; [exact Hms5|].
    eapply msteps_trans; [exact Hms6|]. eapply msteps_trans; [exact Hms7 | exact Hms8]. }
  split; [exact HF7|]. split; [exact HK8|].
  intros r Hr. rewrite (Hfr8 r eq_refl).
  rewrite (Hfr7 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity). rewrite (Hfr6 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr5 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity). rewrite (Hfr4 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr3 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity). rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr1 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity). apply Hfr0. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma sat_BINV : forall f X b r, 0 <= r -> BINV PBL X -> sat_ok PBL f X b r -> BINV PBL (send_all_trees_loop f X b r).
Proof.
  induction f as [|f IH]; intros X b r Hr HB Hok; [exact HB|].
  rewrite sat_loop_step. rewrite sat_ok_step in Hok. destruct (r <? b); [|exact HB].
  destruct Hok as [Hroom Hok]. apply IH; [lia| |exact Hok].
  apply send_bits_BINV; [exact HB | lia | exact Hroom].
Qed.

Lemma dyn_arm : forall regs m1 m X mb,
  FI m1 m X -> KR regs -> getr regs 10 = zw mb -> getr regs 20 = zw (S + 2047) -> getr regs 12 = zw (ds_bi_valid X) ->
  0 <= mb <= 18 -> dyn_ok PBL last X mb ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f__tr_flush_block + 0x59c)) : word) m s6p_rom) (mkst R LPC m' s6p_rom)
    /\ FI m1 m' (init_block (dyn_res last X mb)) /\ KR R
    /\ (forall r : reg, reg_in r [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 28; 29; 30; 31]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X mb HF HK P10 P20 P12 Hmb HOK.
  destruct HOK as ((HBI & R3 & R8 & R9 & R10 & Rsat) & Hlm & Hdm & Hty & HL & HD & HCB).
  destruct (dynhdr regs m1 m X mb HF HK P10 P20 P12 Hmb ltac:(lia) ltac:(lia) Hty HBI R3 R8 R9 R10 Rsat)
    as (R1 & ma & Hms1 & HF1 & HK1 & A12 & A18 & A20 & Hfr1).
  assert (HBI11 : BINV PBL (send_all_trees_loop 19
     (send_bits (send_bits (send_bits (send_bits X (Z.shiftl DYN_TREES 1 + last) 3) (ds_l_max_code X + 1 - 257) 5) (ds_d_max_code X + 1 - 1) 5) (mb + 1 - 4) 4) (mb + 1) 0)).
  { apply sat_BINV; [lia| |exact Rsat].
    apply send_bits_BINV; [|lia|exact R10]. apply send_bits_BINV; [|lia|exact R9].
    apply send_bits_BINV; [|lia|exact R8]. apply send_bits_BINV; [exact HBI|lia|exact R3]. }
  destruct (dyn_tail R1 m1 ma _ (ds_l_max_code X) (ds_d_max_code X) HF1 HK1 A12 A18 A20 Hlm Hdm HBI11 HL HD HCB)
    as (R2 & mb2 & Hms2 & HF2 & HK2 & Hfr2).
  exists R2, mb2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|].
  split; [unfold dyn_res; exact HF2|]. split; [exact HK2|].
  intros r Hr.
  rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity). apply Hfr1. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

End Walk.
End FXG.
