                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                  *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u DS6u TreesRod6u Callee6u TreesApi6u TrApi6u FillWin6uD
  CompressBlk6u_1 CompressBlk6u_4 BuildTree6u_11 TrSmall6u TrStored6u ScanTree6u SendTree6u_1 SendTree6u_5 TFB6u_1 TFB6u_2 TFB6u_3 TFB6u_4 TFB6u_5 TFB6u_6 TFB6u_7.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_TFB6u_8 () := KReplay.lz_vm "#$AYC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tQ/!vQ4Z00C!tMV4D17b3D6U7TFB6u_12FI!sniKR!vO25Logic2eq00C8!vGVPropExec4getrK!wvD!y3>1Z!y+/!tk-4True01C!t'@4BvWfC9!u8U2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3add!u5@1!vz83and00!s|<2le!sB>t!uIZ7BitsLib2BR!yO`6Segs6u8s6u_segs!ss`:TreesRod6uAtrees_rod_clear6u!u_Z6MemRel9!s7$_out!|6h3GFB!t_a6mapped!yc=subC!yE8notK!#5'B2!}|:x00I!}|V6CatSim6msteps!~hcmkst!z3g7s6u_rom!#81;4bool00!woZ9!~T%Tac6reg_in!w<<4list!#4K3!sF31K!tvA2!~%b3BRH!siZ8DSLayout8dsl_SIZE!zV=pow!t4c=p_pending_buf!zi9or!x#\!|p&;sub_franges!vyb6BR_out!unc;dsl_scalars!src:dsl_array!#6rW!#@O29TreeM!s0$tree_len!tqd9dsl!xW$A!wEb8BR_cells!y#a4cell!};<3na!}z?!sE$1C!#DZr:ds!{r'!t&t9ds_bi_buf!t%t;!t%%valid!w[a5!xG%!tof6ZIface7arr_get!ujt>!wq,!vr$!{:Z!|w$em9!}r%_fcK!tws7!}x$id!zmi!~x,4toff!syq5tsizeC!uxyfc!wjjdl!tpzdl!xk}2!t%}3!#>\;>pow_pos_nonnegI!#Nm<!#L_<:pow!sf+!sJ&9micromega:ZM!s1';!s_%!uQ$!#U?=!#B\$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!#GI>!uq$1!vX<8B!uJ&C!yI@CZ!sT$Checker_sound!#VR72eq!#I#C1!t:A=!t:0C!yw<4find!#OQ78eq_ind_r!#4,s?ds_dyn_l!#45%!t/|d!t/{=ds_bl_!t,^!#U',rApi6u;TFB_FRAME6u!sw`!#Wn$!sz$:call_frame!yd,5Lists7ListDef6Forall02I!#B#Y!#Q^$8sidecond!#MN\!so'c_denot!#S>c3mkEC!#Gw;app!#THdNoVal!#\d`!#Zr'tfF!uieF0'K!x6j1K!#k^?5Instr;branch_!sX$4!tIZ!#cg,4e!#7y$!soj3!sok!#98I5C!t>d2ed!}aC1!|pa9scs!|qj=!t`%_of_rev!#:i73and!u$\!t8,7pins_ok!#@+<prod00I!x_j0K!t7A1C!wk:3nth!#C7E8!sJF5!z3I3!sqF!#A~E7K!#?6?!#Fm/2!thD5Psatz06!sOK2!tLN!}C7!#GU+3!sD@1!vKF6!vKE4!xm,7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&!#q-<;le_preorder!{v<:comparison!{3>!sL/2!#4kevv!~Hd8vb_goals!uQ<3nat!#zXX!#CZ2;LmatchModel8pb_range!#Fm~!#Un$!#Ed~!t,i8TreesTab>bl_!z#$_bound!y9e3vf!#8\d8f!y:&!sperg!z+&!#<B_6region!#rLe;symex!#P&$C<!ssU!#E/283FXG4Walk2dC!#DJ`9sym!$,+%1!vMbsentry!#=E[!t_5!#K<a3run!x%e!uK$!t_%!#K?;6length!$0d=N00!$+{@;bv_unsigned!sPA5bv_eq!v9a7regs_ok!sla6s_reg!}fe7changed!soesr_pi!#sm[!uM&5sr_!#nB\!v9&inv!v~d4s_pc!sia9mem!#J6_!v2+_log!#]n9x!#G`-!#\[1tra!wVc6s!#q4$!y4c:!$&R$_sub!#U4hKRW!#SVS2!u=d6NoDirs".
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require LiaFastL.   (*           step 3,                text-local; every Section proof pinned by Proof using *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 (               ),               *)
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
Local Abbreviation BRm := (BR6u F mem0 S p PBL).

Hypothesis HH : FBHu F mem0 mem S p PBL ds ra sp buf bufp len last.

Let MEMSET : memset_run6u := fbh_mset _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let MEMCPY : memcpy_run6u := fbh_mcpy _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLb : BRH F S p PBL := fbh_L _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HFS : sub_franges F S dsl_SIZE := fbh_FS _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hret : ret_ok ra := fbh_ret _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HBR0 : BRm mem ds := fbh_br _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hbinv : BINV PBL ds := fbh_binv _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRC0 : trees_rod_clear6u mem := fbh_rod _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hlast : 0 <= last <= 1 := fbh_last _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hlen : 0 <= len < 2 ^ 32 := fbh_len _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hcf : call_frame F mem S PB PBL sp TFB_FRAME6u := fbh_fr _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HPBL : 0 < PBL := fbh_pbl _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HUB : UBT S p := fbh_ub _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsp : TFB_FRAME6u <= sp <= 2 ^ 63 := proj1 Hcf.
(* [comment removed for export] *)
Local Abbreviation GFB := (TFB6u_1.GFB S p PBL sp).
Local Abbreviation FI := (TFB6u_1.FI F mem0 mem S p PBL sp).
Local Abbreviation KR := (TFB6u_1.KR S sp last).
Local Abbreviation VB := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.TFB6u_1.VB.
Local Abbreviation FBv := OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.TFB6u_1.FBv.
Local Abbreviation KPN := TFB6u_1.KPN.
Local Abbreviation KRW := (TFB6u_1.KRW S sp last).
Local Abbreviation KPW := TFB6u_1.KPW.
Local Abbreviation KR_W := (TFB6u_1.KR_W S sp last).
Local Abbreviation HS8 := (TFB6u_1.HS8 F mem0 mem S p PBL ds ra sp buf bufp len last HH).
Local Abbreviation RBr := SendTree6u_1.RBr.
Local Abbreviation LR := (TFB6u_6.LR S sp last).
Local Abbreviation LPC := (TFB6u_5.LPC last).
Local Abbreviation KR3 := (TFB6u_4.KR3 bufp len).
Local Abbreviation FRAME := (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.TFB6u_2.FRAME ra sp).
Local Abbreviation ZR := (TFB6u_5.ZR S sp bufp len last).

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

Local Ltac nf := cbn [TFB6u_1.tfF].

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
            | change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
            | nf; change (2 ^ 2) with 4 in *; zcond_close
            | nf; match goal with H : zaluw ALU_SRL _ _ = 0 |- _ => rewrite !H end; zcond_close
            | nf; apply SendTree6u_1.srl_check0u; lia
            | nf; symex_read_auto
            | nf; symex_store_auto
            | nf; symex_sok_auto
            | intros; nf; first [apply pb_range | apply bl_order_bound] ].

(* [comment removed for export] *)
Local Ltac run C fuel dirs rds pins pv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.TFB6u_8.FXG.Walk.VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (TFB6u_1.tfF X) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
(* [comment removed for export] *)
Local Ltac runv C fuel dirs rds pins pv rv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.TFB6u_8.FXG.Walk.VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs C fuel dirs rdv pinsv vbv NoRegions pv rv (TFB6u_1.tfF X) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_dbg C fuel dirs rds pins pv :=
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.TFB6u_8.FXG.Walk.VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_dbg s6u_segs C fuel dirs rdv pinsv vbv NoRegions pv (mkst regs pc m s6u_rom)
  end.

(* [comment removed for export] *)
Local Ltac open_br6 HB :=
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let C40 := fresh "C40" in let C16 := fresh "C16" in let C5936 := fresh "C5936" in let C5940 := fresh "C5940" in
  let Cpb := fresh "Cpb" in
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HB) as (C40 & C16 & C5936 & C5940 & Cpb); dsred in C40; dsred in C5940; dsred in C5936; dsred in Cpb;
  let TLc := fresh "TLc" in let TLd := fresh "TLd" in let TDd := fresh "TDd" in let BLc := fresh "BLc" in let BLd := fresh "BLd" in
  pose proof (arrays_fc s6u_segs _ _ _ TL Har) as TLc; pose proof (arrays_dl s6u_segs _ _ _ TL Har) as TLd;
  pose proof (arrays_dl s6u_segs _ _ _ TD Har) as TDd;
  pose proof (arrays_fc s6u_segs _ _ _ TB Har) as BLc; pose proof (arrays_dl s6u_segs _ _ _ TB Har) as BLd;
  rewrite ?SendTree6u_1.tree_dl_set_bi_buf in TLd; rewrite ?SendTree6u_1.tree_dl_set_bi_buf in TDd;
  rewrite ?SendTree6u_1.tree_fc_set_bi_buf in TLc; rewrite ?SendTree6u_1.tree_fc_set_bi_buf in BLc; rewrite ?SendTree6u_1.tree_dl_set_bi_buf in BLd;
  cbn [toff tsize tree_fc tree_dl] in TLc, TLd, TDd, BLc, BLd;
  replace (S + 212 + 2) with (S + 214) in TLd by lia; replace (S + 2504 + 2) with (S + 2506) in TDd by lia;
  replace (S + 2748 + 2) with (S + 2750) in BLd by lia;
  let Hsp' := fresh "Hsp'" in pose proof Hsp as Hsp'; unfold TFB_FRAME6u in Hsp';
  let HPBL' := fresh "HPBL'" in pose proof HPBL as HPBL';
  let Hcf' := fresh "Hcf'" in let HfS := fresh "HfS" in let HfP := fresh "HfP" in
  pose proof Hcf as Hcf'; destruct Hcf' as (_ & _ & _ & HfS & HfP); unfold TFB_FRAME6u, dsl_SIZE in HfS, HfP.

(* [comment removed for export] *)
Local Ltac open_fi HF :=
  let HB := fresh "HB" in let HRC := fresh "HRC" in let HAG := fresh "HAG" in let MF := fresh "MF" in let HGR := fresh "HGR" in
  pose proof HF as HF'; destruct HF' as (HB & HRC & HAG & MF & HGR); unfold mapped in MF; open_br6 HB.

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
            | rewrite ?length_Z_to_le_bytes; unfold TFB6u_1.GFB;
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
Local Ltac kregs HR Hfr := unfold TFB6u_1.KR; regs_of HR Hfr.
Local Ltac kd H := destruct H as (K8 & K9 & K20 & K21 & K2).
Local Ltac kdw H := destruct H as (K8 & K9 & K2).
Local Ltac kregsw HR Hfr := unfold TFB6u_1.KRW; regs_of HR Hfr.

(* [comment removed for export] *)
Local Ltac vcongr := first [ reflexivity | apply pb_mod16 | apply szwrap32_mod16 | rewrite szwrap32_mod16; reflexivity
                           | rewrite Z.mod_mod by lia; reflexivity
                           | rewrite szwrap32_mod16, wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity
                           | apply mod16_congr; lia
                           | apply mod16_up; lia
                           | rewrite land16_mod; first [apply mod16_congr; lia | apply mod16_up; lia]
                           | rewrite ?szwrap32_mod16, ?Z.mod_mod by lia; first [apply mod16_congr; lia | apply mod16_up; lia]
                           | repeat (rewrite (szwrap_small 16) by lia); first [reflexivity | apply mod16_congr; lia] ].
Local Ltac vwrap := first [ reflexivity | apply pb_wrap16 | symmetry; apply wrap16_id; lia
                          | rewrite wrap16_mod'; first [reflexivity | apply mod16_congr; lia | apply mod16_up; lia]
                          | rewrite wrap16_mod', szwrap32_mod16; reflexivity
                          | rewrite wrap16_mod', wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity
                          | apply wrap16_id'; lia
                          | apply land16_wrap16; first [apply mod16_congr; lia | apply mod16_up; lia] ].
Local Ltac vrange := first [ apply pb_range | lia | apply Z.mod_pos_bound; lia | apply land16_range ].
Local Ltac rbm := first [ assumption | apply szwrap16_mod; assumption | apply szwrap16_mod; lia
                        | lazymatch goal with H : SendTree6u_1.RBr _ _ _ |- _ => exact H end
                        | apply Z.mod_small; lia ].

Local Ltac st_flush vnorm :=
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); st_eq;
  [ vnorm; f_equal;
    [ f_equal; [lia | apply byte0_eq; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr]]
    | lia
    | apply byte1_eq2; unfold sb_nb; first [eapply nb_eqm2 | eapply nb_eqm2']; [lia | rbm | vnorm; vcongr] ]
  | lia
  | first [reflexivity | vnorm; apply SendTree6u_1.srl_eq'u; [vrange | vwrap | lia]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia] ].
Local Ltac rb_flush r HR vnorm :=
  unfold SendTree6u_1.RBr; let A := fresh "A" in symex_reg HR r as A; rewrite A, u_zw, mod_pow2_mod_pow2 by lia;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_buf;
  vnorm; apply SendTree6u_1.srl_eq'u; [vrange | vwrap | lia].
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
  unfold SendTree6u_1.RBr; let A := fresh "A" in symex_reg HR r as A; rewrite A, u_zw, mod_pow2_mod_pow2 by lia;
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
                        | split; [ apply (trees_rod_clear_wr R6u _ _ HRC); wr_tower MS MP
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
                        | split; [ apply (trees_rod_clear_wr R6u _ _ HRC); wr_tower MS MP
                                 | split; [ ag_tower HAG
                                          | split; [ intros x Hx; repeat apply wbytes_grows; apply MF; exact Hx
                                                   | intros x Hx; repeat apply wbytes_grows; apply HGR; exact Hx ] ] ] ]
                 | tregs ]
      end
  end.

Local Abbreviation lmax X := (ds_l_max_code X).
Local Abbreviation dmax X := (ds_d_max_code X).
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition dC : cfg := CFG OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.TFB6u_8.FXG.Walk.FBv [] [EVar 50%nat] [AddrU.f_send_tree; AddrU.f_compress_block; AddrU.f_init_block] [].

(* [comment removed for export] *)
Lemma g1_blk : forall regs m1 m X lmc dmc,
  FI m1 m X -> KR regs -> getr regs 11 = zw (lmc + 1) -> getr regs 18 = zw dmc -> getr regs 22 = zw 0 ->
  0 <= lmc < 600 -> 0 <= dmc < 600 ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x9d0)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_send_tree) : word) m s6u_rom)
    /\ KR R /\ getr R 10 = zw S /\ getr R 11 = zw (S + 212) /\ getr R 12 = zw lmc /\ getr R 19 = zw (S + 212)
    /\ getr R 18 = zw dmc /\ getr R 22 = zw 0 /\ getr R 1 = zw (addr! (AddrU.f__tr_flush_block + 0x9e8))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 19]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL Hlast Hsp.
  ltac2:(KReplay.run1z (kr_t_TFB6u_8 ()) [] "#+2ap%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005OS1CQ1Cg005mS1Dp,1Fp,4mem0p,3memp,1Sp,1pp,3PBLp,2spf4f3f2O:g0075S1E!sI%2spp,4lastf6O4g008=S1F!tb%8WS1Gf7g009YS1HQ!ul$:<S1IQ11Q!v#%JO1S1Kg00:ZS1Lg00;6S1MQ15Q1KO2dO3O2g00;YS1Ng00<^S1Of3Q1I!vA%2O1O3Q!t>$Q1Gf8Q!t4$!sE$2!t2$!v_$PO1S1QO1S1RQ1LQ!t,&R!t,&Q1Nf3!sn19!sn1J!vm%S!sc-S!sc,g00=;S1TO1O3g00=YS1Ug00>4S1VQ1Tf6!u8$>PS1Wf6!sy'2!to'1Q1QO1!s$,S1XO2O2S1YQ1Yf6Q!wbJ;f:f9O:Q!tI%lS1Zg00?nS1[!t@1!tC%!z-51!s/11!z@+\!s,%]!tr1^O1S1_!s:/O1S1`!t:71Q!sO5a!tc:1Q1^!sR1O1S1b!ux0!ur/f;f:O;!uk%A;S1cf;O1!s5%BUS1dg00C]!vM6O4S1ef<f;O3!sT%DfS1ff;g00EkS1gQ1g!sN$!tu$!|~$hO2S1i!u,7!}T$j!u$-2S1k!uV:!{X$lO1S1mO1S1n!uZ,oO3!|B%FHS1p!zH$A!x\%f0O1g00FaS1qQ!~1%rO3O1S1sQ!sP'f=f1O1Q!s?%!~N%i201xpB1120O2O2!zB$GCS1tQ1>!s%$Ug00G]S1uQ1[g00HaS1vp,2fxf?!{d$<!u:-1!s%'!y@5!s/+!uM$w!x&3x!s73yQ1LO3S1zf=g00IcS1{O5Q!tI'0!tI4!t:22!tX1nO1S1|!t21!t</}!t<&~f=Q1{O5!x^$Q!#4j50O4S20!sC$!~c'0!~c-lO1!sp%21!~R$p,1SO1O3S22!sZ9K!sU&!#3%$Q1Op,1S!vp1]O1S24!tx&25O2S26O1S27O3S28!tY<2Q!}J%!t/&9O2S2:Q1Nf;!#4r$!s]:1Q1PO1S2;O1S2<!sc&=O2Q!t>%>!s_9R!sO&?O2S2@Q1Nf:!t4=S!sS&A!uj&T!v@%B!tb<3!u<+C!sY&I!x_1!xY%!yZ32DO1S2EO3S2FQ16Q15O1S2GQ1Fg00JoS2Hg00KOS2If0g00LWS2JQ2GQ2CQ!s/&1!s/'3!s/'9!s/'=g00M7S2KQ2GO1O3!s$'S2L!|R$MWS2MO3S2N!uJ,2f1O2S2OQ1GfAf1O2O3!};'11r!};$1!};%!s$/i221RpB0122O2f0Q1ZQ1[Q1`Q1aQ!#5J>=f<O;!vr$cf>O1!s0$dQ1ef?f>!wa&ff>Q1kQ!#3\%Q!#30-@!#303!#3'-!s}&?!s}/@f?!s}+?!s};A!s}>Q!#3{,Q1u!u\$!~N&CQ1zfAQ!~b3~!s:&!tF%!}N%!|x%!|#/!{]%?!zO'!{&/!zj%>!sA+!zB$2F!xP$!x#'!wv%E!wv/!wq;!wl/cfA!v</CfB!v<+B!v<;D!v<@!sq'DfC!sq+C!sq;E!sq<!w,>GQ1zfE!w,6E!w,LC!w,=B!w,FI!w,S!v0$FfE!v0+F!v0;H!v0>!s`$G!s`;I!s`:!vh>KQ1zfI!vh6I!vhLG!vh=F!vhFM!vhSffI!uw;L!uw:p,3HLbg00N7!#46$!#4/-O4!u,$UQ1VQ1Tp,1SO2S2P!s5$Op,1Sg00O:S2QO2S2Rg00PCS2!#;B'!#E,$2T!#:3&!s%/3!#8/&U!s,%VO1S2WO2S2!#G:$2Y!tH/g00P`S2Zp,1pO1O2S2[!tR%Q!s:'!t~&2S2\Q2XO2S2]O2S2^!#A3$QnS2_Q1VQ2R!sX+O2!s7$\!uL%O2S2`!sS%RHS2ap,1F!#=a1!#A#$2S2b!s8$8O1S2c!x2&!sV7!#@T4!s2%!#K%$2dO1S2e!u}'f!#;;'2S2gQ2T!t#A1Q!sX1h!sB$7O1S2iO3!s]'!v;23!yG%S2jO2S2kO2S2l!{f>PQ1zfN!{f6N!{fLL!{f=K!{fFR!{fR2YQ2l!st$^Q2k!uQ>TQ1zfR!uQ6R!uQLP!uQ=O!uQFV!uQS!uH%UQ2`Q2j!uQ>XQ1zfV!uQ6V!uQLT!uQ=S!uQFZ!uQS`Q2jg00SR!#AKHXfWfJO<!}c%TXS2m!s^/fX!sU'fWO8!sK%UdS2nQ1[!sB%fWO4!s>%VoS2ofW!#PV&XGS2p!sM'p!sM&Q1d!tY-fXO!#:C&!sr$Q2Q!s7,!|~4Q1=!#7#'!sg'0!#7+'S2q!#7E+Z!#C2?!s$'!w:$!ue1Y!ue+X!ue$Q!u`%!s=$fX!u9%2ofX!#@W$!uV%Y!sV&!uV6Y!uE+Y!uV3Y!uV8!u;/[!u;F!zy>]Q1zf[!zy6[!zyLY!zy=X!zyF_!zyS!wR1[!wR+Z!wR/\!wR$[!wR+[!wR/\!sV$[!wR7\!wA+\!wR3\!wRD^!wRH!tq']!tq$\!tq+\!tq/]!tq$\!tq7]!t`+]!tq3]!tqD_!tqD!yC>aQ1zf_!yC6_!yCL]!yC=\!yCFc!yCS!w0$_!w0$^!w0+_!w0/`!w0$_!w07`!vw+`!w03`!w0Db!w0F!t\$`!t\/a!t\$`!t\7a!tK+a!t\3a!t\Dc!t\B!xd>eQ1zfc!xd6c!xdLa!xd=`!xdFg!xdSofb!vs/d!vs$c!vs7d!vb+d!vs3d!vsDf!vsD!tP'e!tP$d!tP7e!t?+e!tP3e!tPDg!#VmA!xC<iQ1zfg!xC6g!xCLe!xC=d!xCFk!xCS!vg$g!vg$f!vg7h!vV+h!vg3h!vgDj!#ZVD!t;0i!t&+i!t;3i!t;Dk!#ZlXmQ1zfk!wz6k!wzLi!wz=h!wzFo!#VeS!vR/k!vA+l!vR3l!vRDn!#[&Bffm!s|3m!s|Do!#[5VqQ1zfo!wN6o!wNLm!wN=l!wNFs!#WKTo!v;3p!v;Dr!#[@Bq!siDs!#[ITuQ1zfs!v|6s!v|Lq!v|=p!v|Fw!v|Us!v$Dv!v$:g00YQ!#NCHuftfg!#NC&ZYS2rQ1[fuQ2bg00[\S2sQ!s%7g00\;S2t!#XC$uO1S2vO1S2wO1S2xO1S2yO1S2zO1S2{g00\ZS2|ftO1O5!vA$!t4&!#X^,9!#XO$}Q2{!un+!sS12gQ2ug00^6S2~!sr52hQ2wg00_QS30!sE%g00`nS31!sG&!s|&!#o-'2sQ2t!v|'g00b2S32!$&@$cES33!sk$2O7!we'!t<,vQ2b!tw$|fu!tV1vQ!u9=v!u9%Q2~!s\6hQ2wQ30!s@&!u&%v!u&BQ!t}$Q33!s\$!tx+!{o>zQ1zfx!{o6x!{oLv!{o=u!{oF|!#=9R!v?$x!w7,w!vY1y!w7>y!w7,x!s@4!w7'x!w7-y!w7Lx!w71!s~'z!t\>z!t\,y!s@4!t\'y!t\-z!t\Ly!t\,!xk>~Q1zf|!xk6|!xkLz!xk=y!xkEp+01A!xnX|!vv>}!vv,|!s@4!vv'|!vv-}!vvL|!vv/!s|'~!t>,}!t>1~!t>,}!t>-~!t>L}!t>'!x4=p+01CQ1z!vj$!x:5!s=,!x=G~!x==}!x=IE!x=W!ts%!vd'p+01@!vg0p+01B!vj+!sT$!vm,!sC&!vpI!sb'!vs&!t--C!t-0B!t-1C!t-OB!t-%!wyAG!wy&E!wy9!#w{K!tl$!w|<!t]'!x#FI!x#[E!vW0D!vW1F!vWOE!vW%g00deS34!si&Gp,1S!sr$g00enS35fVO6!t1,G!#ta+gIS36Q35O1O2S37Q2i!#>`$h\S38!s>$Q!#=g&j0S39!tp%35!uS$7g00kIS3:!s~&H!tF'GQ35fW!tA/HQ1OQ37Q2TO2!t3%Q!t-3lRS3;!sd'!t-%Q!t%+I!t%'Hg00mkS3<fX!t-/IQ1O!#AB&36Q3<O1O2!t<3<!t<'Q!t7%HQ3<!t7'!vZ'J!t7'Ig00oFS3=fY!t7/J!t4/=!vU%>!t2-=!t2,!vK$IQ3=!uC3K!t2'JQ3=fZ!t,/K!vF$>!u03=!u02J!s|+g010aS3?Q2TQ2WO2Q1WQ1T!sf$S3@!#y&$!s?0XO2!zp+000!sH'!sV$Ag011IS3Bg011eS3C!s|%f1O3pB0000i232Ha!{:$3Q3AQ3B!sf'!s}/!sC$!t`$1IQ1:O1S3DO2Q!t]+!s4$!t]&SQ2!s7%S3E!th2!t-%!tS%3D!tS,!tM6!sb0123Q1Li246__sat1pB2124i25!s6%2!s6$5i26!s6%3!s6$6i27!s6%4!s6$7S3F!t-$CQ2Kg012IS3GO1g0135S3HQ!s3'US3IQ1Cf!xw$Jg0143S3KQ1C!sE$4QS3Lg0155S3M!s;'5`S3Ng016?S3OQ3Og016_S3Pg017?S3Q!{u$17jS3R!s1%8MS3SQ1CQ13O2S3Tg0190S3U!s9$I!#{L&!$;[&3VO2O3g019SS3WQ!sk$!s+'TQ!s\%25O2O3!s3'!xj$XO3O4g01::S3Y!yn$:ZQ!u'&Q3PO2S3Zg01;<f0f2g01;nS3[Q2Hg01<HS3\O2S3]Q1F!s9&hf0f2O2Q3\O3dg01=T!t|$Tf1O3O4S3^i284__ff!w4$8i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!xk$;!sr$F!s+$Of0Q3VO2!~_%f0!uR$!uJ$O3!x{$;f0p,1SO1i2<7__arith!sz$<i2=;liafast_de!tF%=!s~+!~D%VO2S3_Q1OQ26!vH&`!v|$>3S3a!vs$`!s+$!}x'Nf0!}o&1I!$=$01Q!$Fp/1S3b!#5S&1>QS3cp+01M!#7x$i2>1z!ub$>f4Q3_f0!#3+-MQ3_!~|'!sj&Q!se%L!#<8%!z{-!zi$Q!zq&Q3JQ!z]&Q3L!xN,NQ!zI$Q3PQ!z?$!yG3!y}+1!$FB02;O1S3d!uI,!$'M&3f!yx%!z?:!sv&2Q!sW,g!sW%!zF$Q3YO7Q3ZQ3^!y6%!y&%!xy%!xq9f!xq-3g!xq:!xf%!xW8fO2S3h!#9=-!sk'S3iO3Q!x[&i!x[0P!x[5!$1=$O1S3j!xL+@2S3kp+01O!we%!xG&5Q3h!xG1OQ3h!xG'!se&Q!s`%N!xG~!xG%!s%+!$J8%S3l!s/'m!x:J!sW+n!x:am!x:/n!x:UmO2S3o!x:/!sk'S3p!x:,p!x:0R!x:/3dO1S3q!x0+ASS3rp+01Q!x03o!x01QQ3o!x0'!se&Q!s`%P!s`&,3HspQ1UQ1Vg01C2S3s!$Se$2S3tQ1V!$SJ$2XO2S3uO2S3vp,4HPBL!#;y$!#]`%2p,3Hcfg01DC!#]2$!$X3&!#^21!su%3sO7Q1UQ3vQ1!$5b+g!sC+2S3wQ3sO3S3x!tj$f!sw%Q!s=+y!s_$!$8I&3wO2!tz'p!$8E&3z!sG'\!sG0!#Q&+!sL${O2S3|O2S3}O2S3~!#Im@Y!#Im%W!#Im8W!#ImNU!#Im?T!#ImH[!#ImQ3vQ3~!wB$xQ3}!ucA]!uc&[!uc9[!ucOY!uc@X!ucI!$+5R!uZ&UQ3yQ3|!ucAa!uc&_!uc9_!ucO]!uc@\!ucI!$$UR!uZ&UQ3zQ3{!ucAe!uc&c!uc9c!ucOa!uc@`!ucI!#}TR!uZ&!t='!sk&!$W>%2c!$W9$40O!$[/-!sU;1I!$YN$4!$Wp%42!s]&4last!s`CwO1S43!s`&4O!$[q8!$D[,!$DI&!s$'S45O2O1S46!t6AmO1S47!t6&8!t64!$HU02V!t119!t1%:O3!vO9T!s~&;!s~&iO1S4<!$E/&!ybAi!yb&g!yb9g!ybOe!yb@d!ybI!#~sO!zb$!v30iQ!yNBjQ!y8EjQ!xz$!xC7jQ!x,$!wS4jQ!wE$!w=/!s_1k!tFFk!tF=k!tF:k!tF1!x[Am!x[&k!x[9k!x[Oi!x[@h!x[I!$#TS!up-m!voFn!vo=n!vo:n!vo3!s]1o!sx=o!sx:o!sx/!wg@21!wg&o!wg9o!wgOm!wg@l!wgH23!wg]21!vI<22!vI922!vI1!s[13!s[:3!s[,!v|A5!v|%23!v|8!s=&!v|I21!v|?20!v|I7!v|^5!v+:6!v+,g01EVg01F7S4=g01G@S4>!#Jz$25g01HGS4?!tV$g01ILS4@Q1CQ2JQ1C!#Is$JQ!#kB-!s5%1T!s/;!}>&!sN=i!sN&!w2$!s1+2Q2!#Pz$!$lY+!s$/g01IiS4A!s0$K1S4Bp+024O1g01L:S4CO4S4DO3S4Eg01M?Q2Mg01NHg01O:S4FQ!$%j9!s%p{O1S4GO1S4HO1S4IO1S4JO1S4KO1S4LO1S4MO1S4NO1S4OO1S4PO1S4QO1S4RO1S4SO1S4TO1S4UO1S4VO1S4WO1S4XO1S4YO1S4ZO1S4[O1S4\O1S4]O1S4^O1S4_O1S4`O1S4aO1S4bO1S4cO1S4dO1S4eO1S4fO1S4gO1S4hg01PCS4iQ!s1$QLS4j!#m3&O1O2S4kO4S4lQ2KQ4=O1!#U{eTg01RUS4m!#UC63!tC%n!#U4NWf0!#T~$!sg+O2!#T~'+025!#U#2Wg01S<S4oQ4DQ4hO2Q!s1&kO2O2eQ!{|,!s<$lO4eg01TAQ4=Q4EO2O6g01TbS4p!sN/2J!sF$!vI+O3S4qO4S4reQ4rg01Uj!sG$!t''6Q!||%8Q!|w~!|w34!}&0!|w?Q4AO3Q!|m%5O1Q!|h%sO3Q4qf0O4Q!ut+6Q4sQ!ua%teQ4tg01W9S4u!#46/9Q40O2S4v!#Bj<29Q42O2S4w!#=\0S4x!sP64O2S4yQ46O3S4z!sG68O2S4{Q4:O3S4|!sG6;O2S4}Q4<O3S4~!sG523O2S50!#Hj%!#9#$!%4U-S51!s[6?O2S52!#8G%4!sN%!u`62AO2S54!$}-,55Q3BO2S56O2S57O2S58O2S59O2S5:O2S5;O2f?Q4uQ4xQ5;f;!s1$zQ5:f7!s1$|Q59f3!s1$~Q58f2Q4uQ51Q57p!#<n$uQ53Q56p+020!s4$5Q3B!#?0%LO4!s$1!u&,!w{$!|2$?!vY&!zo~!zo25!zz0!zoK6!zo'5<Q4FQ4^O1S5=!%9T&!uN+w!uN&!sL&cO1S5>!sL4y!sL-iQ5=Q4jQ4!#zu$5?!sT4{!sT7!$;F$5@!sT4}!tP1fO1S5A!sL3!zB%!sL&k!sD42!sj02sQ4gO1S5BO1S5C!sT44!sT-j!z:%!sI%3B!#?Q2S5DeQ5Deg01WTQ5<!zx&Jg01X]S5E!#cF$Y=S5FO2S5Gg01ZFS5HQ1CQ5FQ2cQ5=O4Q2JQ5GQ!s=+41Q5>!s=63Q5?!s=67Q5@!s=52TQ5A!s=51KQ4k!s=6RQ5C!s=6S!uy+!yr$5G!yr5S5IO3S5JeQ5JQ4uQ1UQ2PQ1W!#Uj4!s%~!s%j;!#WS0!#VN%5K!s=7!sI1L!sIC!s$AS5MO1S5NO2S5O!#I@%UQ2[Q1W!#3<+!sE%PO2S5Q!sH&!#|p$1TO2S5R!#}m%!sM%SO2S5T!sM&!sB+1IQ1jO1S5UO2S5VO2S5W!sJ65KO1S5XO2S5YO2S5Z!t=/!#9o&2S5[!xV$!#4Z%!tS$\O2S5]!sy7LO1S5^O2S5_O2S5`!ti72Q5M!v,%aO2S5bO2S5c!ua1iO2S5d!sZ$i!ua&eO2S5f!tq0+026O2S5gQ1W!s3$Q1!uD$hO2S5i!sQ35O2S5j!sQ&5!sQ&kO2S5l!sQ/g01ZfS5mQ1CQ2tQ4AQ1TO4S5nO2S5oQ1WQ5nQ2<O2S5pO2S5q!u00!s^&!$2m$!sc,rO2S5s!sc$rQ!um%!vy$u!sc7u!s^,vO2S5w!s^$v!s^&xO2S5y!s^7v!s^,zO2S5{!s^$z!s^&|O2S5}!s^7w!s^,~O2S60!s^$~!s^%61O2S62!s^7x!s^+63O2S64Q1WQ63!s^&5O2S66!s^7y!s^,7O2S68!s^$7!s^&9O2S6:!s^7z!s^,;O2S6<!s^$;!s^&=O2S6>!s^7{!s^,?O2S6@!s^$?!s^&AO2S6B!s^64G!s^,CO2S6D!s^$C!s^&EO2S6F!s^7H!s^,GO2S6H!s^$G!s^&IO2S6J!s^7I!s^,KO2S6L!s^$K!s^&MO2S6N!s^7J!s^,OO2S6P!s^$O!s^&QO2S6R!s^7K!s^,SO2S6T!s^$S!s^&UO2S6V!s^7L!s^,WO2S6X!s^$W!s^&YO2S6Z!#CJ$6[O2S6\O2S6]O2S6^O2S6_O2S6`O2S6!sV$bO2S6cO2S6dO2S6eO2S6fO2S6gO2S6hO2S6iO2S6jO2S6kO2S6lO2S6mO2S6nO2S6oO2S6pO2S6qO2S6rO2Q4uQ2PQ5O!#Ne$p-0Q!#Nh?g01[BS6s!#Nm6g01[fS6t!#O18!#OH?!#O4$TO2S6ug01\JS6vQ3T!#O8%S6wg01]1S6x!sk7f3O6S6yO7Q1qQ3OO1Q6wO8!#Om@i2?4__p!$18$?S6z!up&!x/'f0O2f!%2j%1Tf1!$78/;!s+$?S6{f!$9i$!%2>;!$,m$d!#:|36|O2!$9]$!$<'%[O3!#Q$/!wTIQ!wO9Q!wJ:6y!$&lO6|O2S6}O3Q6vg01]!s;$3XQ10!#mw$3S6~!wh&!wB-!#TyAQ4m!t,&5NO2S70!xR'71!wzC!wr%!wo+f1!wB%f0Q!vm+O2Q1Wf!#>X$!ww5f0Q2P!w8:O4Q4uQ5QQ6r!{z$[Q5P!#Wa%6zQ!xX$2!${A,+01W!wy:!s%%!tr$!s%'2JQ3Gg01^8g01^dS7!$'O%_MS73!sG$wO2Q!s<$Q!s7&uO2!s1'tO2O!#]^$`6O2S74!sv%Q74!y1'O3O3Q!$=^+`bS75!sr$!s+$!$=j$2O2f4!s2&3O2O4f1Q!sL54O2f4g01a@S76!#MQ$4f4Q!s2+O4!z:Bg01a^!~`V!z9%!$>W$PO2S77Q6}O3S78!z<%bBS79!sJ-\O2S7:!#3@&oO2S7;!#[I,!t:?7:Q6vQ77!zz5!|]:!st@6u!{9$!td%7O2S7<!tT'!s}B!}\;!#5;86O6!uMG!}I7!tNh7!tNC!#3D'7<O3!tY~Pf8!v%D8!tN;71O8!s$'!#8pB@4__x!#j\$@i2A4__x3!s4$Ai2B4__x4!s4$B!#4F$i2C4__p!sV%Ci2D4__p!sV%D!~t:_!#4o%3!#4o$1gf2!{1$O2Q1Vf2f!#sF%WQ1Tf!#sP$f6Q1Vf4!#5B'Uf8!sj'f4!#5Z,Uf:!s>&7!#5s25!#5s0!s+;!#63&@!s+$A!s+$B!#6E$!s+$C!s+$Df0Q2PQ!%HE%o!$8I%p!%_A+3PBL!#64'fFfVfWp+01!s'$[O<!#7$5TQ6q!s/$RQ5Sg01beS7=!vP$Vg01cS!s1+dHO3S7>!#B=$7?Q3[g01dmg01eSO2S7@!sw&WQ6p!sw'VQ7?Q!s@+ZQ6o!s@'Y!s@0]Q6n!s/$[Q5\!#8U11V!#OH&!#`j'!s7&p,5Hlast!#=b~!#=bKTQ6vQ4n!#=7XX!s]'!#=%U!#ju0!#<~$2T!#<~95[!vZ@!wU&`Q6m!wo'_!wo0cQ6l!s@'b!s@0fQ6k!s/$dQ5e!wJy!#42@;Q!#FB-Q!#Ew/!#9HB6vQ!#;4%!#oQ'hO2O3S7A!w`Y!}V%!#FT0Q1gf1!t#$S7B!wf:3u!%sc$W!{:~!{:R!#EKS7AQ4mQ!#E@'!{:Z!#6@'Q7B!#E6<3t!#5O&Hsp!{28iQ6j!s/$gQ5h!#3a2Wp+028Q1XO2!s0$p+021!wA~!wAO!#I/'1XO2!#I+'C!#<K-C!vzIS7D!v}0Wf0!s{%!#34%1X!#N,77E!#N,%T!v:$!vA=!w0&lQ6i!s/$jQ5k!w087!w0+7p+020!w07Q7DQ!tH17!sY=!tH&qQ6h!s/$oQ5pQ!#:]&Q7>Q5nO4!#4R+uQ6g!s/$sQ5t!sN1r!sN/yQ6f!s/$wQ5x!sN1v!sN/}Q6e!s/${Q5|!sN1z!sN-62Q6d!s/$0Q61!sN1~!sN/6Q6c!s/$4Q65!sN063!sN/:Q6b!s/$8Q69!sN17!sN/>Q6a!s/$<Q6=!sN1;!sN/BQ6`!s/$@Q6A!sN1?!sN/FQ6_!s/$DQ6E!sN1C!sN/JQ6^!s/$HQ6I!sN1G!sN/NQ6]!s/$LQ6M!sN1K!sN/RQ6\!s/$PQ6Q!sN1O!sN/VQ6[!s/$TQ6U!sN1S!sN/ZQ3B!s/$XQ6Y!sN1W!sN'!#vm4!s$G!#]'-g01f9S7F!#w;%:!#w;~!#w;26Q!#wF-!#w;J7!#w;&7GQ4^O2S7H!#7%%HQ5N!#Fi%!#_[+7FQ7GQ4_O2S7I!sO&I!sO>`O2S7J!sO&J!sO>aO2S7K!sO&KQ5U!sO;bO2S7L!sO&LQ5X!sO;cO2S7M!sO&M!$[Y$!sO8dO2S7N!sO&NQ5^!sO;eO2S7O!sO&!#cX$!sO9fO2S7P!sO&P!ul>gO2S7Q!sO&Q!#7H'!sO45BO2S7R!sO&R!sO=2sQ5BO1S7SO2S7T!sW&TQ2<!sW=7SO1S7UO2S7V!sW&V!uS=2sQ7UO1S7WO2S7X!sW&X!sWAWO1S7YO2S7Z!sW&Z!sWAYO1S7[O2S7\!sW&\!sWA[O1S7]O2S7^!sW&^!sWA]O1S7!{-$`!sW&`!sWA_O1S7!ze$b!sW&b!sWAaO1S7!zD$d!sW&d!sWAcO1S7!y{$f!sW&f!sWAeO1S7!yZ$h!sW&h!sWAgO1S7iO2S7j!sW&j!sWAiO1S7kO2S7l!sW&l!sWAkO1S7mO2S7n!sW&n!sWAmO1S7oO2S7p!sW&p!sW'!$%34!s$GS7qeQ7qeg01g>!t4$JQ5Eg01hHS7rQ1CO2S7sQ5HQ!s4$Q4^Q5NO4S7tQ2JQ!s@0_!s@&u!s@4`!s@&v!s@4aQ5UO4S7w!s@4bQ5XO4S7x!s@4cQ2TO4S7y!s@4dQ5^O4S7z!s@4eQ5aO4S7{!s@4f!tj&|!s@4gQ1!tP$}!s@35B!s@&~!s@37SQ2<O4S80!s@4U!tP%81!s@4W!s@&2!s@4Y!s@&3!s@4[!s@&4!s@4]!s@&5!s@4_!s@&6!s@4a!s@&7!s@4c!s@&8!s@4!vp&89!s@4g!s@&:!s@4i!s@&;!s@4k!s@&<!s@4m!s@&=!s@4o!s@&>Q2KQ7sO1S8?!#=Y8!s$AS8@O2S8AeQ8AQ4uQ1!#q++!#>5%9Q2tf0O3S8B!}+%8B!#<9%S8!#\f$0!sY$!s_7!$#5$!sd%!%&x%8D!sd+E!sd%S8F!sg<u!sb%G!sb&G!sb+H!sb'I!sb<v!sb%!#?9%8J!sb+K!sb'L!sb<w!sb%!#>R%8M!sb+N!sb'O!sb<x!sb%!#=k%8P!#<@%S8Q!sb'R!#y\$8SO2S8TO2S8UO2S8VO!#nH%hgS8Wg01j@!sy$!v`$2Q8CepB01!$=Q$8FQ8VQ1CQ8W!$}6$!sM,E!sM/IQ8U!sM'k!sM0H!sM/LQ8T!sM%g01ka!sO0K!sO/OQ8S!sv'r!sM0N!sM/R!$JD$g01m@f0O1Q8Q!sE'!#Ga0!vd2g01n\S8X!#G<%<!#G<~!#G<28!s1,7!#G<L9!#G<&8Y!|7+!#@H%8Z!yM&!|498XQ8Y!|21[!s_&[!s_G!|&&!#A+%8\!sZG!{z&]!sZ&]!sZG!{r&!#Ac%8^!sZG!{j&_!sZ&_!{j&!sZ&!#=D0S8`eQ8`eg01ob!xg&;!xg~!xg47!s1,6!xgM8!xg&Q!#7A12tQ5X!s=6!$5q%!sB8u!s=9v!s=9w!s=9xQ2<O4Q!#8V12S8aeQ8aQ1Lg020l!$Ns%:!wm$KQ5Eg0226S8bQ2HO2O1S8cO4S8deQ8dg023=p,2fxQ1[g024JS8eQ4JQ2JQ2HQ2MQ2KQ2HO1O3S8f!vY$?Q5FO1O1S8gQ5IQ8@Q8cp+02=Q!x9~!x9,9!s1,8!x9AS8hQ4A!x:&:!x:$Q1y!$aI%;Q1{g025[Q4jQ1}O1S8!t3$5FQ4F!x6%!s4&jQ2D!s4+5A!sK-v!sK,FQ2w!s40x!s40y!s40z!su,=!s/'>!s83!$Jy'2!$KO$8j!s?'h!sq,4K!t#/4L!s40M!s40N!s40O!tQ,C!s/&!t/+5?!s/'@!sX'!$Gj$!sf-U!s40V!s40W!s40X!s40Y!s40Z!s40[!s40\!s40]O1!{2$F!x[;!s$MS8kQ2Kg026eS8lO1Q7!zn$7sQ!#Ik'!#IZ'!#II'!#I8'!#I#'!#Hn'!#H]'!#HL'!#H;'!#H&'!#Gq'!#G`'!#GO'!#G>'!#G,'!#Ft'!#Fc'!#FR'!#FA'!#F0'!#Ew'!#Ef'!#EU'!#ED'!#E3'8>!s/&!#4y/a!#4y=a!#4y8a!#4y8a!#4y8!s=7x!s=9y!s=9z!s=9{!s=84G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9!#P+$Q!#M?X!s$cQ2KQ8b!#4W%EQ8bQ8bO2!s6%!s>-!s%&FQ1CO2Q7rO2Q5FO2O1O9S8mQ4qQ3[!#=K$7lS8nQ3H!$h;$2S8oQ5HQ!s9,Q!sU$O4S8pO2Q1FQ8og0296Q1[Q!#=\$3\Q8fQ8gg02:8Q1y!#=G$g02;EQ1CQ8hO2Q8cO5Q!$iH&8Q8pO3dQ3]g02;eS8qQ16!&@{$6!%t\$!$\U$6f2O1f1f0!$t;%Cg02<CS8rf3f2O2Q!s/$1O2O3S8s!#sb$!sN%Q8r!&_c$!s/%0O2!sh&6f3O1!sA$!$uu%S8tQ8s!sB&4O1!t$$!sB&g02<mf2!tO%f0n20010!s#$12!s-%0i2E2b!$2<$Ei2F2b!$Dj$Fi2G1n!s1$GS8uQ!uW48tpB112!#Qp$F!s+$GS8vf0Q1<Q1zQ1NQ1yO1S8wQ3[Q1CQ1y!wC%!uR$!sK%!uT$Q1<Q8wO2O3dO4i2H1HpB212H!&w;$!u1$L!$z]-g02=QS8x!#GF%>!#GF~!#GF2:Q!#B>-!#GFJ;!#M/'yg02>WQ8mO1S8z!y+%UQ2GQ1FQ2HQ!&fU$2?\g02@eQ5Ig02AnO2Q8zO2O2Q2MO3S8{!$cG%!${t'@!${t4!vF%C2S8|!#Fe%<Q8yQ8mO4!$~=4>!#Cr%<!$~=3NQ4oQ!u+$D7!u+&}O2O1g02E:S8~Q8y!s_$g02FB!sG%9!uK${O5!%1f&!yZ$2O!%'g0!x,+?!x,~!x,4;!x80!x,K<!x,'91Q!w{0!wP5A!wP8Q!wK+=Q91!wK:?!wK&=!wK991Q!wA%Q8~Q91!ss&!w29!%'s@@!t7&>!%'s8>!%'sN<O!%'s>!&qm'!%'s@B!%'sR!yX1A!yX~!yX4=!s1,<!yXM>!yX+2!yXCC!yXB?Q92!yX:A!xG&?!yX:2!yX/2!ss&!yX3!vy0B!vy~!vy4>!w+0!vyK?!vy+3Q8zf1!vy51G!#<Q$!w#&D!w#B@Q93!w#:B!w#&@!w#11!w#'3!w#/3!ss&!w#1!}QAD!t/&B!}Q9B!}QO@!}Q@?!}QIF!}QR!yP+D!yP~!yP4@!s1,?!yPMA!#]L&8zf3!yM86!yM-G!yMBC!uo&E!uo~!uo4A!uz0!uoKB!|A+4!{O:E!zF&C!zF1!${w&94!{O/4!sP%!{O4!vm47!vm-H!vmBD!vm&F!vm~!vm4B!vx0!vmKC!vm+5!vm:F!vm&D!vm15!vm'5!vm/5!sP%!vm0!#3<@H!t,&F!#3<8F!#3<ND!#3<?C!#3<HJf1O2S96!#3?M!yA29!yA$!sh3!y80G!y8&I!y8~!y84E!s1,D!y8MF!y8+7!y8:I!x1&G!x118!y8'7!y8/7!sP%!y82!v9-H!v9&J!v9~!v94F!vD0!v9KG!v9+8!v9:J!v9&H!v919!v9'8!v9/8!sP%!v9-!|IAL!t'&J!|I9J!|IOH!|I@G!|IIN!#<_R!xb'J!xb&L!xb~!xb4H!s1,G!xbMI!#<g'!x_8M!wZ&K!wZ1<Q!%<$-M!u]~!u]4I!uh0!u]KJ!{A+9!za/9!uR%!za0!uy3N!uy&L!sH$S9:!u|+=Q1N!#q=$9;!sH,O3S9<f0!$#=&!su$!s[3!vY+N!vY~!vY4J!vd0!vYKK!vY+=Q8i!vY+=!uh%2KQ8!%Y\%!v^:O!v^&M!yY1>Q!vS%!s=%!|t'ef0O1Q9<Q8uQ!#]V'~Q9;!#]N&}!#]N2~!#]N'9;!#]N%!#]I$!#:_&!'Hw$}!'Rs&<!sj$dO3Q9;!%zw%=Q9;!sQ$!u13Q!u1&O!xi&>!u4+@!%NB$!s?%O3i2I1b!x`$If1Q1~f0O6!su5P!su&!'-V1?!#57%!'-Y&g02GF!#5~=R!sm&P!#5~8P!#5~NN!#5~?M!#5~HT!#5~Lf@Q4u!{{'!vm-!u2&O!u2-!'Ll5@O4S9?!tw,1Gf@Q21O2S9@!%N?,S9A!sJ33O2S9B!'Jc$9C!sD39O2S9D!uk/S9E!sK3=O2S9F!si&G!sD3?O2S9H!si&L!si%I!sK3AO2S9JQ!%M3+9K!sI3CO2S9LQ2EO3S9M!w601GfB!#I+,S!w<5S9NO2S9OO2S9PO2S9QO2S9RO2S9SO2S9TO2S9UO2f0Q4uQ9?Q9UQ!%R/,f@!%R+$9V!%R+9f@!%R%$9W!%R%19X!sM34O2S9Y!%Q~$9Z!sD38O2S9[!%Q{$9\!sA0;O2S9]!%Qu$9^O2S9_O2S9`O2!}b&!ut%Q!%oh%!&-G$=f0!u%-!}?%S9afWQ9Vf8Q40Q3[!#fR$Q40Q2L!zS&6!u}$XQ9`!t&32!t&5!ud+!~F&SQ9Wf8Q42!t&-2!t&3ZQ9_!t&34!t&146!sy+OQ9Yf8Q44!sy-4!sy3\Q9^!sy38!sy2:!sy+KQ9[f8Q48!sy-8!sy/!sp2;!sp2<!sp+JQ9]f8Q4;!sp-;!sp-!$;A'9?e!tw$AQ9Tg02G`S9bQ1=Q!}Z$!#;A+Q!#;A~!#;A2M!s1,L!#;ALN!#;A'cg02H>S9dQ8kQ!#55%1!z1+f<Q21O1Q3[!vZ$!zG'2S9eO6Q9A!w''!s?&Q9aQ9e!{\'!s;'!z~,eQ1GfA!t5$f0O6i2J1ApB212J!vv$CQ9SQ!vq&B!#HH&cQ!tj&!#aq$1Q27f<Q23!td+27O2S9fO6Q9C!t^&27!xY/27!|H,gQ9f!tn&27!s@$eS9h!te&3!te%!t`-EQ9R!t`'D!t`49!vL,!#6]$f<Q29!vM/!#6t%2O6Q9E!vK,!wH&!}>1+02O!}<,!sj0NO1!#>\%!se0!#;/+!vw'9!u84GQ9Q!u8'F!u84=!vr0=O1Q!vg%G!vg,9gQ!v?+=!t,4IQ9P!|x22?!#3i3!#9s&!uQ%p!#MT$Hf8Q2?!}&,2?!~o3KQ9O!t'3A!t'3!#9h%!t%,GQ9Jf8Q2A!t%-A!t%3MQ9N!v5'L!v54C!v5'Ef<Q2C!z%,EO2S9iO6Q9M!v@'E!t]/2E!x-+9i!y~'E!s=$!wi'C!vb02GQ2Nf:f1g02ICf1Q2LQ2LQ3]f0O5O2i2K2Hr!sx$K!s+$1!$hs4O4i2L3Hms!sy$L!#DR$i2M4__rc!s4$M!sa$Li2N4Hinv!s4$Nf1f0O2n211100001012!#}K%!sF$Hi2O3Hf!tJ%O!sSEP2H!'_2$P!sRC!s+$2!sL'0!sL-!#~l$i2Q1e!u-$Qi2R4Hsok!s4$Ri2S3Hfb!s3$Si2T3Hv!s3%Ti2U5Hpin!uy%Ui2V4Hsc!%m\$Vi2W4Hsc0!s4$Wi2X2K!#C:$Xi2Y3K2!$#p$Y!u,+0!uY;Z3K2!s3%Z!v-E[2K9!s2$[!u`7!sR1\2K8!s2$\!sR=i2]3HfP!sM$]i2^3HfS!s3$^!sZ+!u/<_3_H!u\%_!sSE`3_H!s3%`!sSEa2_!x>%a!sR=i2b4Hcf'!wF$bi2c5HPBL!s5%ci2d4Hsp!s4%di2e3BLd!s3$e!{/'f3TD!s9%f!s9'g3T!sL&g!s9%!sX%i2h3BL!{Z%h!sX-gi2i3T!s?&ii2j3Cp!#LC$ji2k5C594!uH%k!uhEl5C5936!s5$l!xIEm3C1!sS%m!sSEn3C!tW&n!xw?o1a!u@$oi2p3_H!{3%pi2q2M!y6%q!t9Er2M!yU%r!sRC!s+$_!sLH`!sLHa!tlEs3Ha!#4$$s!sSEt3Hsc!s3$t!sS'!}M7212o!tN%i2u2HD!s2$u!t,Ev4HPB'!s4$v!sTEw3HS!sS%w!x1?x3H!{h&xi2y3HG!#6:$yi2z2MF!s2$z!t;E{3HAG!s3${!sSE|3HRC!s3$|!sSE}2H!%B7$}!vq=i2~3HF!u<%~i302HdpB0130i312Hl!s2$1i323P2!za$32i333P18!s3$3i343P11!s3$4i352HK!s2$5i362H!uz$36i373dm!xL$37i383l!s3&8i391X!s1$9i3:1m!s1$:i3;2m!sz%;i3<4regs!s4$<o").
Qed.

(* [comment removed for export] *)
Lemma g2_blk : forall regs m1 m X dmc,
  FI m1 m X -> KR regs -> getr regs 18 = zw dmc -> getr regs 22 = zw 0 -> getr regs 19 = zw (S + 212) -> 0 <= dmc < 600 ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x9e8)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_send_tree) : word) m s6u_rom)
    /\ KRW R /\ getr R 21 = zw (S + 2047) /\ getr R 10 = zw S /\ getr R 11 = zw (S + 2504) /\ getr R 12 = zw dmc
    /\ getr R 19 = zw (S + 212) /\ getr R 20 = zw (S + 2504) /\ getr R 1 = zw (addr! (AddrU.f__tr_flush_block + 0xa00))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 20]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL Hlast Hsp.
  ltac2:(KReplay.run1z (kr_t_TFB6u_8 ()) [] "#'}4p%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005OS1Cg005mS1Dp,1Fp,4mem0p,3memp,1Sp,1pp,3PBLp,2spf3f2f1O:g0075!sF%2spp,4lastf5O4g008=S1E!t\%8WS1Ff6g009YS1GQ!uf$:<S1H!uT$1Q!uP%IO1S1JO1S1Kg00:ZS1Lg00;6S1MQ15Q1KO2dO3O2g00;YS1Nf2O1O3Q!t4$Q1Ff7Q!t&$Q!s},!v{$O!uu%PQ1LQ!sp&P!sp&Q1Ng00=;S1Q!sq18!sq-1Q!th%RO1S1S!sl-S!sl0<^S1Tp,1S!tN'!tQ%!s+/!x5&U!s,%VO1S1WO1!s4%XO2S1YO1S1ZO3g00=YS1[g00>4S1\Q1Qf5!uo$>PS1]f5!t2-!t%%1Q1J!sq%!sw'^O2O2f5Q!x@J9f8f7O:Q!tC%lS1_g00?nS1`!t:1!uF+2!s;7V!tR1aO1S1b!s:/O1S1c!sx71Q!sO5d!tI:1Q1a!sR1O1S1e!u^0!uX/f9f8O;!uQ%A;S1ff9O1!s5%BUS1gg00C]!v36O4S1hf:f9O3!sT%DfS1if9g00EkS1jQ1j!sN$!tu$!}?$kO2S1l!u,7!}m$m!u$-2S1n!uV:!zu$oO1S1pO1S1q!uZ,rO3!|a%FHS1s!zn$A!xB%f0O1g00FaS1tQ!~J%uO3O1S1vQ!sP'f;f1O1Q!s?%!~g%i201xpB1120O2O2!yz$GCS1wQ1>!s%$[g00G]S1xQ1`g00HaS1yp,2fxf=!|2$<!{U71!y;-!s/2!uM$z!w~/{O!x92O1S1|Q1LO3S1}f;g00IcS1~O5Q!tI'0!tI4!t:22!tR-1Q1qO1S20!t65!t<&21!t<%22f;Q1~O5!x^&2JOS23!#5630O4S24Q1[!#36+0!#36,pO1S25!sx&6!~}$Q!~x-1!s%@3!ta'7!s,%8!tw19O2O1S2:O3S2;!tP<oO!uG'<!tM$p,1SO1O3S2=!sZ<O!sZ+>!u%42!x:7RO1S2?!ti,@!s/'AO2S2BO1S2CO3S2D!tA<2Q!#5a$!tF&EO2S2FQ1Nf9!#73$!s]7S!sS&GO2Q1ZO3S2H!t-<zO1S2I!sW&JO2Q!t_%K!sW<3!tZ+L!uz&H!yd4!s5+!zu72MO1S2NO3S2OQ16Q15O1S2PQ1Eg00JoS2Qg00KOS2Rf0g00LWS2SQ2PQ2LQ!s/&<!s/'>!s/'E!s/'Jg00M7S2TQ2PO1O3!s$'S2U!}m$MWS2VO3S2W!uT,2f1O2S2XQ1Ff?f1O2O3!~V'11r!~V$1!~V%!s$/i221RpB0122O2f0Q1_Q1`Q1cQ1dQ!#6e>;f:O!zT%ff<O1!s0$gQ1hf=f<!x?&if<Q1nQ!#4w%Q!#4K->!#4K3!#4F-!s}&=!s}/>f=!s}+=!s};?!s}>Q!#5>,Q1x!u\$!#3i%AQ1}f?Q!#3}122!s:&!tF%!~d%!}@%!|j%!{U/!{3%=!{3'!zh%!z=%2O!xA$!wp'!wg%C!wg/!wb;!w]/ff?!v,/Af@!v,+@!v,;B!v,@!sq'BfA!sq+A!sq;C!sq<!vv>EQ1}fC!vv6C!vvRA!vvLG!vvS!uy$DfC!uy+D!uy;F!uy>!s`$E!s`;G!s`:!vY>IQ1}fG!vY6G!vYRE!vYLK!vYSifG!uh;J!uh:p,3HLbg00N7!#3a$!#3Z-O!#<V$[Q1\Q1Qp,1SO2S2Y!s5$Tp,1Sg00O:S2ZO2S2[g00PCS2\!#7_&!#H?$2]Q1HQ28O1S2^O2S2_O2O2S2`!t%/g00P`S2ap,1pO1O2S2b!t3%Q!s:'!t_&2S2cQ2_O2S2dO2S2e!#AZ$QnS2fQ1\Q2[!sX+O2!s7$c!u,%O2S2g!sS%RHS2hp,1F!#<T1!#AN$2S2i!s8$!u$$j!wq&!sV72!#:=61Q!#La%2kO1S2l!#::&!#ES+2S2nQ2]!t#A1Q!sX1o!sB$7O1S2pO3!s]'!v;23!y$%S2qO2S2rO2S2s!{8>NQ1}fL!{86L!{8RJ!{8LP!{8R2`Q2s!st$eQ2r!uB>RQ1}fP!uB6P!uBRN!uBLT!uBS!u9%[Q2gQ2q!uB>VQ1}fT!uB6T!uBRR!uBLX!uBSgQ2qg00SR!#@&HVfUfJO<!}6%TXS2t!s^/fV!sU'fUO8!sK%UdS2uQ1`!sB%fUO4!s>%VoS2vfU!#PP&XGS2w!sM'p!sM&Q1g!tY-fV!#9@'!sr$Q2Z!s7,!|Q4Q1=!#63'!sg'0!#68'S2x!#6Q+X!#Ai?!s$'!w:$!ue1W!ue+V!ue$Q!u`%!s=$fV!u9%2vfV!#?E$!uV%W!sV&!uV6W!uE+W!uV3W!uV8!u;/Y!u;F!zj>[Q1}fY!zj6Y!zjRW!zjL]!zjS!wC1Y!wC+X!wC/Z!wC$Y!wC+Y!wC/Z!sV$Y!wC7!w2,Z!wC3Z!wCD\!wCH!tq'[!tq$Z!tq+Z!tq/[!tq$Z!tq7[!t`+[!tq3[!tqD]!tqD!y4>_Q1}f]!y46]!y4R[!y4La!y4S!vy$]!vy$\!vy+]!vy/^!vy$]!vy7^!vh+^!vy3^!vyD`!vyF!t\$^!t\/_!t\$^!t\7_!tK+_!t\3_!t\Da!t\B!xU>cQ1}fa!xU6a!xUR_!xULe!xUSvf`!vd/b!vd$a!vd7b!vS+b!vd3b!vdDd!vdD!tP'c!tP$b!tP7c!t?+c!tP3c!tPDe!#TwA!x4<gQ1}fe!x46e!x4Rc!x4Li!x4S!vX$e!vX$d!vX7f!vG+f!vX3f!vXDh!#XQD!t;0g!t&+g!t;3g!t;Di!#XgXkQ1}fi!wk6i!wkRg!wkLm!#ToS!vC/i!v2+j!vC3j!vCDl!#X}Bifk!s|3k!s|Dm!#Y0VoQ1}fm!w?6m!w?Rk!w?Lq!#UUTm!v+3n!v+Dp!#Y;Bo!siDq!#YDTsQ1}fq!vm6q!vmRo!vmLu!vmUq!uqDt!uq:g00YQ!#M2Hsfrfg!#M2&ZYS2yQ1`fsQ2ig00[\S2zQ!s%7g00\;S2{!#V]$|O1S2}O1S2~O1S30O1S31O1S32O1S33g00\ZS34frO1O5!vA$!t4&!#Vx,9O1O2S35Q33!un+!sS12nQ2|g00^6S36!sr52oQ2~g00_QS37!sE%g00`nS38!sG&!s|&!#l^'2zQ2{!v|'g00b2S39Q1Cg00cES3:!sk$2O7!we'!t<,tQ2iQ33Q34fs!tV1tQ!u9=t!u9%Q36!s\5!u4$Q37!s@&!u&%t!u&BQ!t}$Q3:!s\$!tx+!{`>xQ1}fv!{`6v!{`Rt!{`Lz!#<UR!v0$v!w$,u!vJ1w!w$>w!w$,v!s@4!w$'v!w$-w!w$Lv!w$1!s~'x!t\>x!t\,w!s@4!t\'w!t\-x!t\Lw!t\,!x\>|Q1}fz!x\6z!x\Rx!x\L~!x\Xz!vd>{!vd,z!s@4!vd'z!vd-{!vdLz!vd/!s|'|!t>,{!t>1|!t>,{!t>-|!t>L{!t>'!wz=p+01AQ1}f~!w}6~!w}R|!w}Kp+01C!x$X~!vL,}!vL0p+01@!vO,~!vO,!s@&!vRJ~!vR,!t$-A!t$+!st$!t'1A!t'K!sb'2O7!wXAEQ1}!vB$!w[5!s=,!w^L!tr$!waOG!waW!tg%!vE/B!vE1D!vEOC!vE%g00deS3;!si&Ep,1S!sr$g00enS3<fVO6!t1,E!#q`+gIS3=Q3<!#=}$>Q2p!#=d$h\S3?!s>$Q!#<k&j0S3@!tp%3<!uS$7g00kIS3A!s~&F!tF'EQ3<fW!tA/FQ1TQ3>Q2]O2!t3%Q!t-3lRS3B!sd'!t-%Q!t%+G!t%'Fg00mkS3CfX!t-/GQ1T!#@F&3=Q3!v7$!t<3C!t<'Q!t7%FQ3C!t7'!vZ'H!t7'Gg00oFS3DfY!t7/H!t4/D!vU%E!t2-D!t2,!vK$GQ3D!uC3I!t2'HQ3DfZ!t,/I!vF$E!u03D!u02H!s|+g010aS3FQ2]Q2^O2Q1]Q1Q!sf$S3G!#vH$!s?0_O2!zp+000!sH'!sV$Hg011IS3Ig011eS3J!s|%f1O3pB0000i232Ha!{:$3Q3HQ3I!sf'!s}/!sC$!t`$1HQ1:O1S3KO2Q!t]+!s4$!t]&\Q2]!s7$S3L!th2!t-%!tS%3K!tS,!tM6!sb0123Q1Li246__sat1pB2124i25!s6%2!s6$5i26!s6%3!s6$6i27!s6%4!s6$7S3M!t-$CQ2Tg012IS3NO1g0135S3OQ!s3'US3PQ!#7L$S3Qg0143S3RQ1C!sE$4QS3Sg0155S3T!s;'5`S3Ug016?S3VQ3Vg016_S3Wg017?S3X!{u$17jS3Y!s1%8MS3ZQ1CQ13O2S3[g0190S3\!s9$H!#yY&!$EO&3]O2O3g019SS3^Q!sk$!s+'[Q!s\&XO2O3!s3&!xj%_O3O4g01::S3`!yn$:ZQ!u'&Q3WO2S3ag01;<f0f2g01;nS3bQ2Qg01<HS3cO2S3dQ1E!s9&hf0f2O2Q3cO3dg01=T!tF$Qf1O3O4S3ei284__ff!w4$8i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!xk$;!sr$E!s+$Tf0Q3]O2!~_%f0!uR$!uJ$O3!x{$;f0p,1SO1i2<7__arith!sz$<i2=;liafast_de!tF%=!s~+!~D%!v:$f!t'$Y!vH&g!v|$>3S3h!vs$g!s+$!}x'Lf0!}o&1H!#~B&!$>K'!$D]-1S3i!#5S&1>QS3jp+01K!#7x$i2>1z!ub$>f4Q3ff0!#3+-KQ3f!~|'!sj&Q!se%J!#;~%!z{-!zi$Q!zq&Q3QQ!z]&Q3S!xN,UQ!zI$Q3WQ!z?$!yG4!y}'!$>T'3k!yY%!yx:2A!sE%!ym$Q3`O7Q3aQ3e!x]%!xQ%!xH%!x@9k!x@-2A!x@:!x5%!w~8kO2S3lQ1TQ2B!w~&mO3Q!wy&m!wy0N!wy5!$C4$O1S3n!wj+@2S3op+01M!w'%!we&5Q3l!we1MQ3l!we'!se&Q!s`%L!we~!we$!s%+!$GC&S3p!s/'q!ww@!si&2Q!sW,r!x1aq!x1-3r!x1UqO2S3s!#=o-!sk'S3t!x:,t!x:0P!x:/2?O1S3u!x0+ASS3vp+01O!x03s!x01OQ3s!x0'!se&Q!s`%N!s`&,3HspQ1[Q1\g01C2S3w!$Pp$2S3xQ1\!$PU$2_O2S3yO2S3zp,4HPBL!#;?$!#\&%2p,3Hcfg01DC!#[T$!$T|&!#\T1!su%3wO7Q1[Q3zQ1!$2F+j!sC+2S3{Q3wO3S3|!tj$i!sw%Q!s=+}!s_$!$5,&3{O2!tz'p!$5%&3~!sG'c!sG0!#Om+2O2S40O2S41O2S4!s5$3!#Hy@W!#Hy%U!#Hy8U!#HyTS!#HyNY!#HyQ3zQ4!t'$3|Q4!#O~A[!uQ&Y!uQ9Y!uQUW!uQO!$%1R!uH&[Q3}Q41!uQA_!uQ&]!uQ9]!uQU[!uQO!#}NR!uH&[Q3~Q40!uQAc!uQ&a!uQ9a!uQU_!uQO!#zJR!uH&!tC'!sk&!$RH%2j!$RC$44O!$Us-!sU;1H!$d-$4!$Wy%4!$Wy$!$X[%!s`92JO!$VB>!#;z$l!#@l-O1S47O2O1S48!sx86O2Q2:O3!uI9]!tj&9!tF&lO1S4:!$?u&!xJAg!xJ&e!xJ9e!xJUc!xJO!#z`O!yP$!uy0gQ!x6BhQ!wxEh!wx%!wA7h!wA:hQ!w3$!w'/!s_1i!tFFi!tF=i!tF:i!tF1!xIAk!xI&i!xI9i!xIUg!xIO!#{>S!u^-k!v]Fl!v]=l!v]:l!v]3!s]1m!sx=m!sx:m!sx/!wUAo!wU&m!wU9m!wUUk!wUN21!wU^o!v7<20!v7920!v71!s[11!s[:1!s[,!vj@23!vj%21!vj8!s=&!vjPo!vjO5!vj]23!ur:4!ur,g01EVg01F7S4;g01G@S4<!#H<$23g01HGS4=!tV$g01ILS4>Q1CQ2SQ1C!#G5$S!s6$!#dI&!s5%1Q!s/;!|r&!sN=l!sW3!x1%!#N/$!$ea+!s$/g01IiS4?!s0$K1S4@p+022O1g01L:S4AO4S4BO3S4Cg01M?Q2Vg02KXg01QLS4DQ1QO1Q!s-&O4S4EQ2TQ4;O1Q3b!tZ%O2!v^$Cg01S<S4FQ4B!sW+2S4GQ4GO3eQ!vX,!sG$EO4eg01TAQ4;Q4CO2O6g01TbS4H!sN/2S!sF$!tD+O3S4IO4S4JeQ4Jg01Uj!sG$!t''4Q!wX%6Q!wS~!wS<2!wSAQ4?O3Q!wI%3O1Q!wD%KO3Q4If0O4Q!ur+4Q4KQ!u_%LeQ4Lg01W9S4M!zh07Q44O2S4N!#<f<27Q46O2S4O!#7j0S4P!sP52JO2S4QQ48O3S4R!sG6!sq$S!|B$S4T!t:69O2S4U!|K$S4V!sG5!#CS%KQ1LO3O2S4W!~U%23!td%X!sY<P!sY+YQ1N!yt%3S4Z!tt6GO2S4[!$qO$4\Q3IO2S4]O2S4^O2S4_O2S4`O2S4aO2S4bO2f?Q4MQ4PQ4bf;!s1$RQ4af7!s1$TQ4`f3!s1$VQ4_f2!s1$XQ4^p!#6]$MQ4ZQ4]!#7F$4MQ!tA$p+01nQ1LO4!s$1!t},!w}$Q4F!zo&7!zo~!zo=3!zoM4!zo+cg01O:S4dQ!$1I9!s%T33O1S4eO1S4fO1S4gO1S4hO1S4iO1S4jO1S4kO1S4lO1S4mO1S4nO1S4oO1S4pO1S4qO1S4rO1S4sO1S4tO1S4uO1S4vO1S4wO1S4xO1S4yO1S4zO1S4{O1S4|O1S4}O2!|I1!|<$!wa$cQ!u\5!s[%~O1S50O1S51O1S52O1S53O1S54!st4Q!st+g01PCS55Q4}Q4DQ47O1O2S56!sY4S!tO,!sT+2!$4F$57!sT4U!t}9!t^%8O1S59O1S5:O1S5;!sd4W!sd6!sR%<O1S5=O1S5>!s\4Y!s\-!#8;&!sI2[!u;61X!u;%?!sT&3I!#=E2S5@eQ5@eg01WTQ4c!~3&Sg01X]S5A!#9`$Y=S5BO2S5Cg01ZFS5DQ1CQ5BQ2jQ4}O4Q2SQ5CQ!s=+45Q54!s=52IQ56!s=65Q57!s=6]Q5;!s=51KQ5>!s=6P!#;~+!sB4SQ5?O4Q2TQ5!}46S5EO3S5FeQ5FQ4MQ1[Q2YQ1]!#Q~4!s%~!s%j;!#Sg0!#Sm%5G!s=7!sI1H!sIC!s$AS5IO1S5JO2S5K!#Fz%[Q2bQ1]!#6T+!sE%LO2S5M!sH&!#wD$1QO2S5N!#xA%!sM%OO2S5!#<#$[Q!sB+1HQ1mO1S5!sX$RO2S5S!sJ65GO1S5TO2S5UO2S5V!t=/!#=1&2S5W!xV$!#7r%]O2S5XO2S5Y!sy7HO1S5ZO2S5[O2S5\!ti72Q5I!v,%!ss$^O2S5_!ua1lO2S5`!sZ$l!ua&aO2S5b!sv4!sd$cO2S5d!u50+024O2S5eQ1]!#@N$!sQ%fO2S5g!sQ/g01ZfS5hQ1CQ2{Q4?Q1QO4S5iO2S5jQ1]Q5iQ1SO2S5kO2S5l!ty0!s^&!$,2$!sc,mO2S5n!sc$mQ!u^%oO2S5p!sc7|!s^,qO2S5r!s^$q!s^&sO2S5t!s^7}!s^,uO2S5v!s^$u!s^&wO2S5x!s^7~!s^,yO2S5z!s^$y!s^&{O2S5|!s^630!s^,}O2S5~!s^$}!s^%60O2S61!s^7!v6,62O2S63Q1]Q62!s^&4O2S65!s^72!s^,6O2S67!s^$6!s^&8O2S69!s^73!s^,:O2S6;!s^$:!s^&<O2S6=!s^64e!s^,>O2S6?!s^$>!s^&@O2S6A!s^7f!s^,BO2S6C!s^$B!s^&DO2S6E!s^7g!s^,FO2S6G!s^$F!s^&HO2S6I!s^7h!s^,JO2S6K!s^$J!s^&LO2S6M!s^7i!s^,NO2S6O!s^$N!s^&PO2S6Q!s^7j!s^,RO2S6S!s^$R!s^&TO2S6U!#FS$6VO2S6WO2S6XO2S6YO2S6ZO2S6[O2S6\O2S6!s[$^O2S6_O2S6`O2S6aO2S6bO2S6cO2S6dO2S6eO2S6fO2S6gO2S6hO2S6iO2S6jO2S6kO2S6lO2S6mO2Q4MQ2YQ5K!#xa$p-0Q!#xd?g01[BS6n!#xi6g01[fS6o!#y,8!#yD?!#xP$QO2S6pg01\JS6qQ3[!#xE%S6rg01]1S6s!sk7f3O6S6tO7Q1tQ3VO1Q6rO8!#xz@i2?4__p!$'U$?S6u!up&!x/'f0O2f!%&M%1Qf1!$1U/;!s+$?S6vf!$4-$!%%y;!$$A$k!#:m36wO2!$3z$!$6H%[O3!#z$/!wTIQ!wO9Q!wJ:6t!#}kO6wO2S6xO3Q6qg01]U!sD$_Q10Q28O1O3S6y!wh&!wB-!t0A[g01RUS6z!t2&5!}=${!xW+|!x#C!ww%!wt+f1!wG%f0Q!vr+O2Q1]f!#>N$!w|5f0Q2Y!w=:O4Q4MQ5MQ6m!|#$bQ5L!$%b%6uQ!x]$2d!#{`++01W!w~:!s%%!tr$!s%'2SQ3Ng01^8g01^dS6}!#F}$_MS6~!sG$~O2Q!s<$Q!s7&|O2!s1'{O2O!#[J$`6O2S70!sv%Q70!y6'O3O3Q!$8$+`bS71Q1CQ!s+/!$8:$4O2f2g01a@S72!#PA$4f4!sC&3O2O4f1Q!s@+!z'Bg01a^!~QV!z&%!$8e$8O2S73Q6xO3S74!z,%bBS75!sJ-UO2S76!#31&rO2S77!$+G,!t:?76Q6qQ73!zk5!|N:!st@6pQ6z!td'7O2S78!tT'!s}B!}M;!#5+86O6!uMG!}:7!tNh7!tNC!#35'78O3!tY~Wf8!v%D4!tN<|O8!s$'!#8aB@4__x!#h2$@i2A4__x3!s4$Ai2B4__x4!s4$B!#42$i2C4__p!sV%Ci2D4__p!sV%D!~`:f!#4[%3!#4[$1jf2!{1$O2Q1\f2f!#pP%]Q1Qf!#pZ$f6Q1\f4!#5-'[f8!sj'f4!#5F,[f:!s>&7!#5_25!#5_0!s+;!#5w&@!s+$A!s+$B!#61$!s+$C!s+$Df0Q2YQ!%?q%r!$39%p!%W7+3PBL!#5x'fFfVfWp+01!s'$[O<!#6l5PQ6l!s/$NQ5Og01beS79!vP$\g01cS!s1+dHO3S7:!#B-$7;Q3bg01dmg01eSO2S7<!sw&SQ6k!sw'RQ7;Q!s@+VQ6j!s@'U!s@0YQ6i!s/$WQ5X!#8A11\!#O&&!$R/%O2!s7&p,5Hlast!#=S~!#=SK[Q6q!$;R,!tv$!#=5SQ6zQ3_!s]'!#<zUf0!tL-!#<w%2]!#<w95W!vg@!wb&\Q6h!w|'[!w|0_Q6g!s@'^!s@0bQ6f!s/$`Q5a!wWy!#4?@7Q!#F@-Q!#Eu/!#9UCqQ!#;A%!$@k'kO2O3S7=!w`Y!}c%!#FR0Q1jf1!t#$S7>!wf:3y!%kQ$W!{G~!{GR!#EIS7=Q6zQ!#E9'!{:Z!#6M'Q7>!#E/<3x!#5\&Hsp!{28dQ6e!zp'c!zp0gQ6d!s/$eQ5f!#402]p+026Q1^O2!s0$p+020!w[~!w[P!#IB&1^!#3w'S7?!wf-7?!w<V]f0!sx%!#3K%!ur$!w;7!{4$!v4$!v;=!w&&lQ6c!s/$jQ5kQ!#9\&Q7:Q5iO4!wR,pQ6b!s/$nQ5o!sN1m!sN/tQ6a!s/$rQ5s!sN1q!sN/xQ6`!s/$vQ5w!sN1u!sN/|Q6_!s/$zQ5{!sN1y!sN-61Q6^!sN$~Q60!sN1}!sN/5Q6]!s/$3Q64!sN062!sN/9Q6\!s/$7Q68!sN16!sN/=Q6[!s/$;Q6<!sN1:!sN/AQ6Z!s/$?Q6@!sN1>!sN/EQ6Y!s/$CQ6D!sN1B!sN/IQ6X!s/$GQ6H!sN1F!sN/MQ6W!s/$KQ6L!sN1J!sN/QQ6V!s/$OQ6P!sN1N!sN/UQ3I!s/$SQ6T!sN1R!sN'!#xf4!s$G!#[s-g01f9S7@!#y4%8!#y4~!#y4;4!#y4L5!#y4&7AQ4|O2S7B!#5q%BQ5J!#Ef%!#^I+7@Q7AQ4~O2S7C!sO&C!sO=50O2S7D!sO&D!sO>1O2S7E!sO&EQ5Q!sO;2O2S7F!sO&FQ5T!sO;3O2S7G!sO&G!$UF$!sO88O2S7H!sO&HQ5Z!sO;9O2S7I!sO&IQ5!sx<:O2S7J!sO&J!ul><O2S7!$hO%7K!#5y'!sO5=O2S7L!sO&L!sO=2zQ5=O1S7MO2S7N!sW&NQ!$SU$!sW97MO1S7OO2S7P!sW&P!uS=2zQ7OO1S7QO2S7R!sW&R!sWAQO1S7SO2S7T!sW&T!sWASO1S7UO2S7V!sW&V!sWAUO1S7WO2S7X!sW&X!sWAWO1S7YO2S7Z!sW&Z!sWAYO1S7[O2S7\!sW&\!sWA[O1S7]O2S7!$oX%7^!sWA]O1S7_O2S7`!sW&`!sWA_O1S7aO2S7b!sW&b!sWAaO1S7cO2S7d!sW&d!sWAcO1S7eO2S7f!sW&f!sWAeO1S7gO2S7h!sW&h!sWAgO1S7iO2S7j!sW&j!sW'!$#j4!s$GS7keQ7keg01g>!t4$SQ5Ag01hHS7lQ1CO2S7mQ5DQ!s4$Q4|Q5JO4S7nQ2SQ!s@0~!s@&o!s@350!s@&p!s@41Q5QO4S7q!s@42Q5TO4S7r!s@43Q2]O4S7s!s@48Q5ZO4S7t!s@49Q5!sZ$u!s@4:!tj&v!s@4<Q1^O4S7w!s@4=!s@&x!s@37MQ1SO4S7y!s@4O!tP&z!s@4Q!s@&{!s@4S!s@&|!s@4U!s@&}!s@4W!s@&~!s@4Y!s@%80!s@4[!s@&1!s@4]!s@&2!s@4_!s@&3!s@4a!s@&4!s@4c!s@&5!s@4e!s@&6!s@4g!s@&7!s@4i!s@&8Q2TQ7mO1S89!#=Y8!s$AS8:O2S8;eQ8;Q4MQ1!#or+!#>5%7Q2{f0O3S8<!}+%8<!#<9%S8=pB!%F[$[!s_9!#}{$!sd%>!sd&>!sd+!#\O$0S8@!sg<|!sb%A!sb&A!sb+B!sb'C!sb<}!sb%!#?9%8D!sb+E!sb'F!sb<~!sb%!#>R%8G!sb+H!sb'I!sb;30!sb%!#=k%8J!#<@%S8K!sb'L!#xJ$8MO2S8NO2S8OO2S8PO2!#m1$hgS8Qg01j!sy%!v`$2Q8=epB01!$?V$8@Q8PQ1CQ8Q!$vA$!sM,?!sM/CQ8O!sM'o!sM0B!sM/FQ8N!sM%g01ka!sO0E!sO/IQ8M!sv'v!sM0H!sM/L!$s-$g01m@f0O1Q8K!sE'!#G_0!vd2g01n\S8R!#G:%:!#G:~!#G:;6!#G:L7!#G:&8S!|5+!#@F%8T!yK&!|298RQ8S!|01U!s_&U!s_G!|$&!#A&%8V!sZG!{x&W!sZ&W!sZG!{p&!#Aa%8X!sZF!{h'Y!sZ&Y!{h&!sZ&!#=B0S8ZeQ8Zeg01ob!xe&9!xe~!xe=5!xeM6!xe&Q!#7=12{Q5T!s=6!$4[%!sB8|!s=9}!s=9~!s=830Q1SO4Q!#8R12S8[eQ8[Q1Lg020l!$Ph%8!xG$TQ5Ag0226S8\Q2QO2O1S8]O4S8^eQ8^g023=p,2fxQ1`g024JS8_Q4hQ2SQ2QQ2VQ2TQ2!$NA$8`!vY$?Q5BO1O1S8aQ5EQ8:Q8]p+02;Q!x7~!x767!x7AS8bQ4?!x8&8!x8$Q1|!$]\%9Q1~g025[Q4DQ2!uC$cQ2SQ5BQ4d!x4%!s4&DQ2M!s4+5;!sK-}!sK,dQ2~!s4/30!s401!s402!s4,}!s~'4!s84!$J&'AO1O2S8d!s?'>!sq,4i!t#/4j!s40k!s40l!s40m!uH,!su'5?!s/&!t8,7!sX'!$[b%!sf,s!s40t!s40u!s40v!s40w!s40x!s40y!s40z!s40!wV$T!z6%3!s$aS8eQ2Tg026eS8fO1Q7MQ!|u%!#Ie'!#IT'!#IC'!#I2'!#Hy'!#Hh'!#HW'!#HF'!#H5'!#G|'!#Gk'!#GZ'!#GI'!#G8'!#G#'!#Fn'!#F]'!#FL'!#F;'!#F&'!#Eq'!#E`'!#EO'!#E>'!#E,'88!s/&!#4w/]!#4w=]!#4w8]!#4w8]!#4w8]!#4w7!s=8!tA932!s=93!s=84e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9k!s=9l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9!{4&!#M9X!s$cQ2TQ8\!#4W%AQ8\Q8\O2!s6%!s>-!s%&BQ1CO2Q7lO2Q5BO2O1O9S8gQ4IQ3b!#=I$7lS8hQ3O!$j+$2S8iQ5DQ!s9,Q!sU$O4S8jO2Q1EQ8ig0296Q1`Q!#=Z$3cQ8`Q8ag02:8Q1|!#=E$g02;EQ1CQ8bO2Q8]O5Q!$k9&8Q8jO3dQ3dg02;eS8kQ16!&7s$6!%le$!$[9$6f2O1f1f0!$p`%Cg02<CS8lf3f2O2Q!s/$1O2O3S8m!#r5$!sN%Q8l!&U:$!s/%0O2!sh&6f3O1!sA$!$rB%S8nQ8m!sB&4O1!t$$!sB&g02<mf2!tO%f0n20010!s#$12!s-%0i2E2b!$13$Ei2F2b!$CR$Fi2G1n!s1$GS8oQ!uW48npB112!#PJ$F!s+$GS8pf0Q1<Q1}Q1NQ1|O1S8q!$o|&|!wC%!uR$!sK%!uT$Q1<Q8qO2O3dO4i2H1HpB212Hf4!&nK$f0OL!$vp-g02=QS8r!#GB%<!#GB~!#GB;8!#GBL9!#M%'sg02>WQ8gO1S8t!y&%[Q2PQ1EQ2QQ!&\&$2?\g02@eQ5Eg02AnO2Q8tO2O2Q2VO3S8u!$b%%!$x?'>!$x?4!vD%C2S8v!#Fa%:Q8sQ8gO4!$zN4<!#Cp%:!$zN2!$c0$!u+$D7!u+&wO2O1g02E:S8xQ8s!s_$g02FB!sG&yO3!${#%!#L=$!yX$2O!%#f0!x'+=!x'~!x'=9!x'M:!x'+zQ!wy0!wN5?!wN8Q!wI+;Q8z!wI:=!wI&;!wI:zQ!w?%Q8xQ8z!ss&!w09!%$&@>!t7&<!%$&8<!%$&S2:O!%$&M@!%$&R!yD1?!yD~!yD=;!yDM<!yD+{!yDCA!yDB=Q8{!yD:?!x3&=!yD:{!yD/{!ss&!yD3!vw0@!vw~!vw=<!vwM=!vw+|Q8tf1!vw51F!#<7$!v}&B!v}B>Q8|!v}:@!v}&>!v}11!v}'|!v}/|!ss&!v}1!};AB!t/&@!};9@!};U>!};OD!};R!y<+B!y<~!y<=>!y<M?!#\t&8tf3!y986!y9-E!y9BA!um&C!um~!um=?!umM@!|'+}!{9:C!z0&A!z014!{9'}!{9/!sP&!{94!vk47!vk-F!vkBB!vk&D!vk~!vk=@!vkMA!vk+~!vk:D!vk&B!vk15!vk'~!vk/~!sP%!vk0!~|AF!t,&D!~|9D!~|UB!~|OHf1O2S90!#3#M!y,29!y,$!sh3!x|0E!x|&G!x|~!x|=C!x|MD!x|'91!x|:G!wu&E!wu18!x|&91!x|-91!sP%!x|2!v7-!%4h&H!v7~!v7=D!v7ME!v7+2!v7:H!v7&F!v719!v7'2!v7/!{A$F!v7/!|3AJ!t'&H!|39H!|3UF!|3OL!#<1R!xN'H!xN&J!xN~!xN=F!xNMG!#<9'!xK8K!wF&I!wF1<Q!%<m-K!u[~!u[=G!u[MH!{'+3!zK/3!uP%!zK0!uw3L!uw&J!sH$S94!uz+=Q1N!#p7$95!sH,O3S96f0!#~1&!su$!s[3!vW+L!vW~!vW=H!vWMI!vW+7Q8c!vW+7!uf%2TQ8f!|]%!v\:M!v\&K!yU1>Q!vQ%!s=%!|n'ef0O1Q96Q8oQ!#\N&22Q95!#\F%21!#\F122!#\F'95!#\F%!#\A$!#:C&G!sM$1!'I$&<!sj$dO3Q95!%sV%=Q95!sQ$!u13O!u1&M!xg&8!u4+@f0!s?,O3i2I1b!x^$If1Q22f0O6!su5N!su&!&{q1?!#4w%!&{t&g02GF!#5f=P!sm&N!#5f8N!#5fTL!#5fNR!#5fLf@Q4M!{g'!v[-!tx&M!tx/!'B?4@O4S99!t},1Ff@!%MY$9:!%MY$9;!sD3<O2S9<!%O6,S9=!sJ3>O2S9>!'>E$9?!sD3EO2S9@!v7&K!si%A!sK3GO2S9B!%M8$9C!sD3JO2S9D!t/&E!sD3LO2S9FQ2NO3S9G!w&01FfB!#H6,Q!w05S9HO2S9IO2S9!t5$KO2S9!sy$MO2S9NO2S9OO2f0Q4MQ99Q9OQ!%RT,f@!%RQ$9P!%RQ9f@!%RN$9Q!%RN19R!sJ09O2S9S!%Q^$9TO2!|V&!u-%O!%iC%!%}r$=f0!t;-!|3%S9UfWQ9Pf8Q44Q3b!#d@$Q44Q2U!yY&6!u7$RQ9T!t&36!t&5!tv+!}:&SQ9Qf8Q46!t&-6!t&/!sy29!sy14:!sp+JQ9Sf8Q49!sp-9!sp-O4O4Q99e!t|$;Q9N!t%22!t|22!t%,KQ9:f8Q2!ts-26!uw3=Q9Mg02G`S9VQ1=Q9!#<e0O!#94~!#94;K!#94LL!#94'Wg02H>S9XQ8e!}_$O2O1!y0+f<Q2<O!%^S$=!yF,2S9YO6Q9=!vu'!s?&Q9UQ9Y!zQ'!s;'!y},eQ1FfA!t5$f0O6i2J1ApB212J!vt$?Q9LQ!vo&>!#E{&WQ!tj&>!tj&2Cf<Q2>!td+2CO2S9ZO6Q9?!t^&2C!xK0C!{G,[Q9Z!tn&2C!s@$eS9\!te&>!te%!t`-AQ9K!t`'@!t`4E!vL,!#4D$f<Q2E!vM/!#4[%2O6Q9A!vK,!wH&!|=1+02M!|;,!sj0LO!#<O&!se0!#8t+!vw'E!u84CQ9J!{c3G!}a2Z!tC'p+02FQ9Bf8Q2G!{f-G!{f3EQ9I!v6'D!v64J!wp0JO1Q!we%E!we,9[Q!w=+J!u'4GQ9H!t,'F!t,4L!t,'Nf<Q!v$$!xw&NO2S9]O6Q9G!t8'N!xw0N!v|+9]!xt'N!s=$!v_'L!tZ02PQ2Wf:f1g02ICf1Q2UQ2UQ3df0O5O2i2K2Hr!sx$K!s+$1!$dN6i2L3Hms!sy$L!#A;$i2M4__rc!s4$M!sa$Li2N4Hinv!s4$Nf1f0O2n211100001012!#y+%!sF$Hi2O3Hf!tJ%O!sSEP2H!'PB$P!sRC!s+$2!sL'0!sL-!#zM$i2Q1!$ob$Qi2R4Hsok!s4$Ri2S3Hfb!s3$Si2T3Hv!s3%Ti2U5Hpin!uy%Ui2V4Hsc!&8}$Vi2W4Hsc0!s4$Wi2X2K!#@5$Xi2Y3K2!#{Q$Y!u,+0!uY;Z3K2!s3%Z!v-E[2K9!s2$[!u`7!sR1\2K8!s2$\!sR=i2]3HfP!sM$]i2^3HfS!s3$^!sZ+!u/<_3_H!u\%_!sSE`3_H!s3%`!sSEa2_!x>%a!sR=i2b4Hcf'!wF$bi2c5HPBL!s5%ci2d4Hsp!s4%di2e3BLd!s3$e!{/'f3TD!s9%f!s9'g3T!sL&g!s9%!sX%i2h3BL!{Z%h!sX-gi2i3T!s?&ii2j3Cp!#I+$ji2k5C594!uH%k!uhEl5C5936!s5$l!xIEm3C1!sS%m!sSEn3C!tW&n!xw?o1a!u@$oi2p3_H!{3%pi2q2M!y6%q!t9Er2M!yU%r!sRC!s+$_!sLH`!sLHa!tlEs3Ha!#4$$s!sSEt3Hsc!s3$t!sS'!}M7212o!tN%i2u2HD!s2$u!t,Ev4HPB'!s4$v!sTEw3HS!sS%w!x1?x3H!{h&xi2y3HG!#6:$yi2z2MF!s2$z!t;E{3HAG!s3${!sSE|3HRC!s3$|!sSE}2H!%<g$}!vq=i2~3HF!u<%~i302HdpB0130i313P19!s3$1i323P2!zb$32i333P18!s3$3i342HK!s2$4i352H!un$35i363dm!x@$36i371X!s1$7i381m!s1$8i392m1!s2$9i3:4regs!s4$:o").
Qed.

(* [comment removed for export] *)
Lemma g3_blk : forall regs m1 m X,
  FI m1 m X -> KRW regs -> getr regs 19 = zw (S + 212) -> getr regs 20 = zw (S + 2504) ->
  exists R, msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0xa00)) : word) m s6u_rom) (mkst R ((waddr! AddrU.f_compress_block) : word) m s6u_rom)
    /\ KRW R /\ getr R 10 = zw S /\ getr R 11 = zw (S + 212) /\ getr R 12 = zw (S + 2504) /\ getr R 1 = zw (addr! (AddrU.f__tr_flush_block + 0xa10))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL Hlast Hsp.
  ltac2:(KReplay.run1z (kr_t_TFB6u_8 ()) [] "#'1qp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005mS1Cp,1Fp,4mem0p,3memp,1Sp,1pp,3PBLp,2spf2f1f0O:g02JOS1D!sI%2spp,4lastf4O4g008=S1E!tW%8WS1Ff5g009YS1GQ!ua$:<S1HQ11!s%$!uK$IO1S1JO1S1Kg00:ZS1Lg00;6S1MQ15Q1KO2dO3O2g00;YS1Ng00<^S1Op,1SQ1H!vF'1!s+1!vU&P!s,%QO1S1RO1!s4%SO2S1TO1S1UO3Q!t}$Q1Ff6Q!ts$!sz-!wg$VO1S1WO1S1XQ1LQ!td&X!td&Q1NQ!tZ4!tW+!s/%!uS$Y!tL%O1S1Z!s/'[O2S1\O1S1]O3f3Q!wPJ6f5f4O:g00=YS1^g00>lS1_g00?nS1`!tW1!tZ/!s;5Q!td'!t_%aO1S1b!s:/O1S1c!sx71Q!sO5d!tI:1Q1a!sR1O1S1e!uc0!u]/f6f5O;Q!uQ$A;S1ff6O1!s5%BUS1gg00C]!v86O4S1hf7f6O3!sT%DfS1if6g00EkS1jQ1j!sN$!tu$!|L$kO2S1l!u,7!|z$m!u$-2S1n!sO7V!uD%o!uO,pO3!{h%FHS1q!yw$A!x<%f0O1g00FaS1rQ!}L%sO3O1S1tQ!sP'f8f1O1Q!s?%!}i%i201xpB1120O2O2!{r$GCS1uQ1>!s%$^g00G]S1vQ1`g00HaS1wp,2fxf:!{;$<!|711!wh7!s5+!{R$x!wt3y!s51zQ1LO3S1{f8g00IcS1|O5Q!tD'0!tD7!tM51!s%'!t<2!t91}!t9&~f8Q1|O5!xK$Q!#4050O4S20!sC$!~2'0!~2-VO1!sp%21!}n$p,1SO1O3S22!sZ<1!~c%23!sb+4O2Q1UO3S25!s\<2Q!#4#$!sY&6O2Q1]O3S27!sY<!t/,8!#3[%H!vD4!wI129O1S2:O3S2;Q16Q15O1S2<Q1Eg00JoS2=g00KOS2>f0g00LWS2?Q2<Q28Q!s/&1!s/'4!s/'6g00M7S2@Q2<O1O3!s$%S2A!z1$MWS2BO3S2C!u:,2f1O2S2DQ1Ff<f1O2O3!zr'11r!zr$1!zr%!s$%i221RpB0122O2f0Q1_Q1`Q1cQ1dQ!~p?8f7!~p$Q1ff9!~k$Q1gQ1hf:f9!y#&if9Q1nQ!}5&Q!|a/;!|a4!|\/!s}&:!s}/;f:!s}+:!s};<!s}>Q!}T-Q!}O$!|++>Q1{f<Q!|@3~!s:&!tF%!{/%!zY%!z%%!yT%2;!wp$!wI'!w@%@!w@/!w;5!w6/ff<!u^/>f=!u^+=!u^;?!u^@!sq'?f>!sq+>!sq;@!sq<!vO>BQ1{f@!vO6@!vO[D!vOM!uR$Af@!uR+A!uR;C!uR>!s`$B!s`;D!s`:!v2>FQ1{fD!v26D!v2[H!v2MifD!uA;G!uA:p,3HLbg00N7!~D%!~=/O4!uW$^g00>4S2Eg00=;S2!sL$O2S2GQ2E!#BE%g00O:S2HO2S2Ig00PCS2J!#6+&!#C|$2K!#7b&!s%/!sB&LO1S2M!s2%NO1S2OO2S2PO2O2S2Q!tU%Q2EQ2Fg00P`S2Rp,1pO1O2S2S!tU%Q!s:'!u3&2S2TQ2PO2S2UO2S2V!u@%QnS2W!sq$I!sX+O2!s7$T!uO%O2S2X!sS%RHS2Yp,1F!#D|1WO1!tJ%Z!s8$8O1S2[!xK&!sV72!#<V82!ut&\!#95+]!#9B'2S2^Q2K!s|A1Q!sX1_!sB$7O1S2`O3!s]'!v823!yQ%S2aO2S2bO2S2c!{:>KQ1{fI!{:6I!{:[M!{:L2QQ2c!sn$VQ2b!ts>OQ1{fM!ts6M!ts[Q!tsM!tj%^Q2XQ2a!ts>SQ1{fQ!ts6Q!ts[U!tsMXQ2ag00SR!#=qHSfRfJO<!{n%TXS2d!s^/fS!sU'fRO8!sK%UdS2eQ1`!sB%fRO4!s>%VoS2ffR!#JJ&XGS2g!sM'p!sM&Q1g!tY-fS!#7}'!sr$Q2H!s7,!{44Q1=!#5?'!sg'0!#5D'S2h!#5]+U!#?X?!s$'!w4$!ue1T!ue+S!ue$Q!u`%!s=$fS!u9%2ffS!#=[$!uV%T!sV&!uV6T!uE+T!uV3T!uV8!u;/V!u;F!zC>XQ1{fV!zC6V!zC[Z!zCM!vt1V!vt+U!vt/W!vt$V!vt+V!vt/W!sV$V!vt7W!vc+W!vt3W!vtDY!vtH!tq'X!tq$W!tq+W!tq/X!tq$W!tq7X!t`+X!tq3X!tqDZ!tqD!xe>\Q1{fZ!xe6Z!xe[^!xeM!vR$Z!vR$Y!vR+Z!vR/[!vR$Z!vR7[!vA+[!vR3[!vRD]!vRF!t\$[!t\/\!t\$[!t\7\!tK+\!t\3\!t\D^!t\B!x->`Q1{f^!x-6^!x-[b!x-Mff]!v=/_!v=$^!v=7_!v++_!v=3_!v=Da!v=D!tP'`!tP$_!tP7`!t?+`!tP3`!tPDb!#QIA!we<dQ1{fb!we6b!we[f!weM!v1$b!v1$a!v17c!ux+c!v13c!v1De!#TTD!t;0d!t&+d!t;3d!t;Df!#TjXhQ1{ff!wD6f!wD[j!#QAM!ut/f!uc+g!ut3g!utDi!#U$Bifh!s|3h!s|Dj!#U3VlQ1{fj!vp6j!vp[n!#R#Nj!u]3k!u]Dm!#U>Bl!siDn!#UGTpQ1{fn!vF6n!vF[r!vFOn!uJDq!uJ:g00YQ!#J%Hpfofg!#J%&ZYS2iQ1`fpQ2Zg00[\S2jQ!s%7g00\;S2k!#R7$lO1S2mO1S2nO1S2oO1S2pO1S2qO1S2rg00\ZS2sfoO1O!vA%!t4&!#RR,9!#RC$tQ2r!un+!sS12^Q2lg00^6S2u!sr52_Q2ng00_QS2v!sE%g00`nS2w!sG&!s|&!#f|'2jQ2k!v|'g00b2S2xg005OS2yg00cES2z!sp$2O7!wj'!tA,qQ2Z!t|$sf!tz2qQ!u>=q!u>%Q2u!s\6_Q2nQ2v!s@&!u/%q!u/BQ2xQ2yQ2z!s\$!tx+!{>>uQ1{fs!{>6s!{>[w!#:nL!ua$s!vY,r!u{1t!vY>t!vY,s!s@4!vY's!vY-t!vYLs!vY1!s~'u!t\>u!t\,t!s@4!t\'t!t\-u!t\Lt!t\,!x5>yQ1{fw!x56w!x5[{!x5Rw!v=>x!v=,w!s@4!v='w!v=-x!v=Lw!v=/!s|'y!t>,x!t>1y!t>,x!t>-y!t>Lx!t>'!wS>}Q1{f{!wS6{!wSZp+01@!wVR{!uz,z!uz1|!uz,{!uz-|!uzL{!uz,!sz'}!sz,|!sz-}!szL|!sz%!vt=p+01BQ1{!v&$!vz5!s=,!v}YD!v}Q!t=%!uj+~!uj,p+01A!umK!sm$!up%g00deS2{!si&Bp,1S!sr$g00enS2|fVO6!t1,B!#kW+gIS2}Q2!v`$S2~Q2`!#;b$h\S30!s>$!t>%g00j0S31!tp&|!uP$7g00kIS32!s~&C!tF'BQ2|fW!tA/CQ1OQ2~Q2KO2!t3%Q!t-3lRS33!sd'!t-%Q!t%+D!t%'Cg00mkS34fX!t-/DQ1O!#>D&2}Q34!#kw$!t<034!t<'Q!t7%CQ34!t7&!vZ+E!t7'Dg00oFS35fY!t7/E!t4/5!vU$36!t2-5!t2,!vK$DQ35!uC3F!t2'EQ35fZ!t,/FQ1OQ36!u035!u02E!s|+g010aS37Q2KQ2OO2g00>PS38Q2F!sk$S39!#oz$!sD$Q!s?&PO2!zl+000!sH'!sV$:g011IS3;g011eS3<!t%%f1O3pB0000i232Ha!{<$3Q3:Q3;!sf'!s}/!sC$!te$1HQ1:O1S3=O2Q!t]+!s4%!t]%JQ2K!s7$S3>!th2!t-%!tS%3=!tS,!tM6!sb0123Q1Li246__sat1pB2124i25!s6%2!s6$5i26!s6%3!s6$6i27!s6%4!s6$7S3?!t-$yQ2@g012IS3@O1g0135S3AQ!s3'US3BQ2yf!x|$Cg0143S3DQ2y!sE$4QS3Eg0155S3F!s;'5`S3Gg016?S3HQ3Hg016_S3Ig017?S3J!{z$17jS3K!s1%8MS3LQ2yQ13O2S3Mg0190S3N!s9$H!#s?&!$;0&3OO2O3g019SS3PQ!sk$!s+'MQ!s\&SO2O3!s3&!xj%QO3O4g01::S3R!ys$:ZQ!u'&Q3IO2S3Sg01;<f0f2g01;nS3TQ2=g01<HS3UO2S3VQ1E!s9&hf0f2O2Q3UO3dg01=T!t9$Ff1O3O4S3Wi284__ff!w4$8i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!xk$!w]$1E!s+$Of0Q3OO2!~d%f0!uR$!uJ$O3!x{$;f0p,1SO1i2<7__arith!sz$<i2=;liafast_de!tF%=!s~+!~I$3OO2S3X!t'$T!vH&Y!v|$>3S3Z!vs$Y!uP$!}}'If0!}t&1H!#wt&!#zm'!$9Q-1S3[!#5X&1>QS3\p+01H!#7}$i2>1z!ub$>f4Q3Xf0!#31-HQ3X!#3%&!sj&Q!se%G!#;V%!z{-!zi$Q!zq&Q3CQ!z]&Q3E!xN,GQ!zI$Q3IQ!z?$!yG4!y}+!$@V&3]!yY%!yx;[!sE%!ym$Q3RO7Q3SQ3W!x]%!xQ%!xH%!x@9]!x@/[!x@:!x5%!w~8]O2S3^!si$\!w~&_O3Q!wy&_!wy0K!wy5!$#S$O1S3`!wj+@2S3ap+01J!w'%!we&5Q3^!we1JQ3^!we'!se&Q!s`%I!we~!we%!s%/!$@++3!$C<%S3c!w|A!#~x&!sW,d!x6ac!x6-3d!x6UcO2S3e!#=y,!sk+S3f!x?,f!x?0M!x?0YO1S3g!x5+ASS3hp+01L!x53e!x51LQ3e!x5'!se&Q!s`%K!s`&,3HspQ1^Q2Eg01C2S3i!$Ei$2S3jQ2E!$EN$2PO2S3kO2S3lp,4HPBL!#;D$!#Z2%2p,3Hcfg01D!$J%%!$Iz&!#Z\1!su%3iO7Q1^Q3l!tH$!$+$%j!sC+2S3mQ3iO3S3nQ1^Q1i!sw%Q!s=+o!s_$!$-d&3mO2!tz'p!$-`&3p!sG'T!sG0!#Nf+!sL$qO2S3rO2S3sO2S3t!#HV@T!#HV%R!#HV8R!#HV]V!#HVK3lQ3t!v^$nQ3s!u#AX!u#&V!u#9V!u#^!#{[L!tv&^Q3oQ3r!u#A\!u#&Z!u#9Z!u#^!#wuL!tv&^Q3pQ3q!u#A`!u#&^!u#9^!u#^!#tnL!tv&!$Hs+!se$!$Hv%2[!$Hq$3uO!$J^-!sU;1HQ1IO1S3v!s]&w!s]&4last!s`%!t47K!sU&x!sU$Q1lO1S3y!$Vk$!v_?d!v_&b!v_9b!v_^!#shIp+01]!uK0dQ!vKBeQ!v5BeQ!v#$!uw'!sd1f!sdCf!sd,!v[Ah!v[&f!v[9f!v[^!#s#M!u0-h!uQCi!uQ,g01TAg01F7S3zg01G@S3!#R%&hg01HGS3|!tY$g01ILQ2yQ2?Q2y!#9O$?!s6$!#Vm&!s5&F!s/;!t]&!sN<1lQ2@Q2y!$PM+!s$,S3}g01IiS3~O3S40g01K1S41p+01gO1g01L:S42O4S43!$a%$1TbS44!uA'Q43Q2@Q3zO1O4S45eQ45g01UjQ3zQ!uh+iQ!uc%kQ40Q!t'%hO1Q!s~%6O!si+f0O4Q!t'+iQ46!t'/7eQ47g01W9S48!w?0l!{:$S49!{=>l!x+$S4:!x/1S4;!sP6xO2S4<!x8$S4=!sG5!#3U%!~v%O2S4>!$W$$4?!sR<X!sR+@!$Vy$4AQ3;O2S4BO2S4CO2S4DO2f7Q48Q4;Q4Df3!s1$=Q4Cf2!s1$?Q4Bp!{b$48Q!sf$p!}F$1LO4!s$'!tO,!v,$g01S<S4E!wH&l!wH,i!wH+Fg01O:S4GQ!#rl9!s%UrO1S4HO1S4IO1S4JO1S4KO1S4LO1S4MO1S4NO1S4OO1S4PO1S4QO1S4RO1S4SO1S4TO1S4UO1S4VO1S4WO1S4XO1S4YO1S4ZO1S4[O1S4\O1S4]O1S4^O1S4_O1S4`O2!xp1!xc$Q4EQ4FQ!u\5!s[%aO1S4bO1S4cO1S4dO1S4eO1S4f!st4<!st9!sU%gO1S4hO1S4iO1S4j!sd4>!sd+g01PCS4kQ4`g01QLS4lQ!z{$2S4m!s^4@!tD-kQ4`Q4lQ1[!sT%n!sT&3;!#4t+S4oeQ4oeg01WTQ4!zL&2?g01X]S4p!#H?$Y=S4qO2S4rg01ZFS4sQ2yQ4qQ2[Q4`O4Q2?Q4rQ!s=+3vQ4f!s=52KQ4j!s=51KQ4m!s=6XQ4nO4Q2@Q4r!#4E-S4tO3S4ueQ4uQ4!$>U$GQ38p,!$Mf5!s%~!s%g;!#VM-!#OS'4v!s=7!sI1w!sIC!s$AS4xO1S4yO2S4z!#=8%^Q2SQ38!#9K+!sE%{O2S4|!sH'!#ac$FO2S4}!#a9%!sM%~O2S50!sM&!sB+1HQ1mO1S51O2S52O2S53!sJ64vO1S54O2S55O2S56!t=/!#70&2S57!xV$!#:i%KO2S58O2S59!sy7wO1S5:O2S5;O2S5<!ti72Q4x!v,$5=O2S5>O2S5?!ua01lO2S5@Q38Q1l!ua%5AO2S5B!sM/g01ZfS5CQ2yQ2kQ3~Q2FO4S5DO2S5EQ38Q5D!zZ1!$U?'I!w_25FO2S5GO2S5H!tX0!t+&!#mf$!t1,IO2S5J!t1$IQ!sc%!v7$L!sc7l!s^,MO2S5N!s^$MQ1!sY$OO2S5P!s^7m!s^,QO2S5R!s^$QQ!vU%SO2S5T!s^7n!s^,UO2S5V!s^$U!s^&WO2S5X!s^7o!s^,YO2S5Z!s^$Y!s^&[O2S5\!s^7p!s^,]O2S5^!s^$]!s^&_O2S5`!s^7q!s^,aO2S5b!s^$a!s^&cO2S5d!s^7r!s^,eO2S5f!s^$e!s^&gO2S5h!s^64H!s^,iO2S5j!s^$i!s^&kO2S5l!s^7I!s^,mO2S5n!s^$m!s^&oO2S5p!s^7J!s^,qO2S5r!s^$q!s^&sO2S5t!s^7K!s^,uO2S5v!s^$u!s^&wO2S5x!s^7L!s^,!|@$z!s^$y!s^&{O2S5|!s^7M!s^,}O2S5~!s^$}!s^%60O2S61!s^7N!s^+62O2S63Q38Q62!s^&4O2S65!s^7O!s^,6O2S67!s^$6!s^&8O2S69!#B`$6:O2S6!s0$<O2S6!sG$>O2S6?O2S6@O2S6AO2S6BO2S6CO2S6DO2S6EO2S6FO2S6GO2S6HO2S6IO2S6JO2S6KO2S6LO2S6MO2S6NO2S6OO2S6PO2S6QO2Q48Q2GQ4z!#bP$p-0!z6$!#bS;g01[BS6R!#bX6g01[fS6S!#bt8!#c3?!#m}$!u=$Tg01\JS6UQ3M!#b/%S6Vg01]1S6W!sk7f3O6S6XO7Q1rQ3HO1Q6VO8!#bd@i2?4__p!#mD$?S6Y!up&!x/'f0O2f!$en&Ff1!#sD/;!s+$?S6Zf0Q!$hQ'!#>Z3!#lI&!$e5+!#7''6[O2!#ui$!#x<%SO3!#cj/!wTIQ!wO9Q!wJ:6X!#gZO6[O2S6\O3Q6Ug01]U!sD$QQ10Q2NO1O3S6]!wh&!wB-!t0AMg01RUS6^!t2&4yO2S6_!xW+`!x#C!ww%!wt+f1!wG%f0Q!vr+O2Q38f!#?E$!w|5f0Q2G!w=:O4Q48Q4|Q6Q!|#$SQ4{!#kQ%6YQ!x]%U!#eJ++01O!w~:!s%%!x+$!s%+?Q3@g01^8g01^dS6a!#F|$_MS6b!sG$nO2Q!s<$Q!s7&lO2!s1'kO2O3O3g01`6O2S6c!sv%Q6c!y6'O3O3Q!#yo+`bS6d!sr$!s+$!#y{$2O2f4!s2&3O2O4f1!sF%g01a!#TN$!sF+4O2O4O4!z&Bg01a^!~PV!z%%!#Vs$LO2S6eQ6\O3S6f!z+%bBS6g!sJ,1PO2S6h!#nD&pO2S6i!#n0,!t:?6hQ6UQ6e!zj5!|M:!stATQ6^!td'7O2S6j!tT'!s}B!}L;!#5'86O6!uMH]!uML!tNQ7!tNC!#34'6jO3!tY~If8!v%Df!tN<`O8!s$'!#8`B@4__x!#__$@i2A4__x3!s4$Ai2B4__x4!s4$B!#41$i2C4__p!sV%Ci2D4__p!sV%D!~_:W!#4Z%3!#4Z$1jf2!{1$O2Q2Ef2!}H$!$-v%f!$>v$f6Q2Ef4!#5,&1^f8!sj'f4!#5E+1^f:!s>&7!#5^25!#5^0!s+;!#5v&@!s+$A!s+$B!#60$!s+$C!s+$Df0Q2GQ!${9%p!#tz%p!%61+!$9<$!#5w%f>fNfOp+01!s'$SO<!#6k450Q6PQ48Q4}Q4~g01beS6k!vM$Eg01cS!s1+dHO3S6l!#B,%mQ3Tg01dmg01eSO2S6n!sw&3Q6O!sw&52Q6mQ!s@+6Q6N!s@'5!s@09Q6M!s/$7Q58!#8@2E!#Ox&!$;z%O2!s7&p,5Hlast!#=R~!#=RKMQ6U!#};,!tv$!#=4SQ6^Q3Q!s]'!#<yUf0!tL-!#<v%2K!#<v957!vg@!wb&<Q6L!w|';!w|0?Q6K!s@'>!s@0BQ6J!s/$@Q5A!wWy!#4?@iQ!#F?-Q!#Et/!#9UCUQ!#;A%!$&T'kO2O3S6o!w`Y!}c%!#FQ0Q1jf1!t#$S6p!wf:3k!%J8$O!{G~!{GR!#EHS6oQ6^Q!#E8'!{:Z!#6M'Q6p!#E-<3j!#5\&Hsp!{28HQ6I!s/$EQ5GQ!#5>&Q6lQ5DO4!z~,LQ6H!s/$JQ5K!sN1I!sN/PQ6G!s/$NQ5O!sN1M!sN/TQ6F!s/$RQ5S!sN1Q!sN/XQ6E!s/$VQ5W!sN1U!sN/\Q6D!s/$ZQ5[!sN1Y!sN/`Q6C!s/$^Q5_!sN1]!sN/dQ6B!s/$bQ5c!sN1a!sN/hQ6A!s/$fQ5g!sN1e!sN/lQ6@!s/$jQ5k!sN1i!sN/pQ6?!s/$nQ5o!sN1m!sN/tQ6>!s/$rQ5s!sN1q!sN/xQ6=!s/$vQ5w!sN1u!sN/|Q6<!s/$zQ5{!sN1y!sN-61Q6;!sN$~Q60!sN1}!sN/5Q6:!s/$3Q64!sN062!sN/9Q3!sv$67Q68!sN16!sN'!#r#-!s$M!#XL-g01f9S6q!#rN%m!#rN+j!#rN&6rQ4_O2S6s!|e&s!|e$!#gP+EQ2FQ6qQ6rQ4aO2S6t!sO&t!sO>bO2S6u!sO&u!sO>cO2S6v!sO&vQ51!sO;dO2S6w!sO&wQ54!sO;eO2S6x!sO&x!$9{$!sO8gO2S6y!sO&yQ5:!sO;hO2S6z!sO&zQ5=!sO;iO2S6{!sO&{!ul=2jQ4iO1S6|O2S6}!sW&}Q5F!sW=6|O1S6~O2S70!sW%70!sWA~O1S71O2S7!#60%72Q1K!sW=71O1S73O2S74!sW&4!uc=2jQ73O1S75O2S76!sW&6!sWA5O1S77O2S78!sW&8!sWA7O1S79O2S7:!sW&:!sWA9O1S7;O2S7<!sW&<!sWA;O1S7=O2S7>!sW&>!sWA=O1S7?O2S7@!sW&@!sWA?O1S7AO2S7B!sW&B!sWAAO1S7CO2S7D!sW&D!sWACO1S7EO2S7F!sW&F!sWAEO1S7GO2S7H!sW&H!sWAGO1S7IO2S7J!sW&J!sWAIO1S7KO2S7L!sW&L!sWAKO1S7MO2S7N!sW&N!sW'!#zf-!s$MS7OeQ7Oeg01g>!t4$?Q4pg01hHS7PQ2yO2S7QQ4sQ!s4$Q4_Q4yO4S7RQ2?Q!s@0a!s@&S!s@4b!s@&T!s@4cQ51O4S7U!s@4dQ54O4S7V!s@4eQ2KO4S7W!s@4gQ5:O4S7X!s@4hQ5=O4S7Y!s@4i!tj&Z!s@36|Q5FO4S7[!s@4~!s@&\!s@371Q1!tj$]!s@43!tP&^!s@45!s@&_!s@47!s@&`!s@49!s@&a!s@4;!s@&b!s@4=!s@&c!s@4?!s@&d!s@4A!s@&e!s@4C!s@&f!s@4E!s@&g!s@4G!s@&h!s@4I!s@&i!s@4K!s@&j!s@4M!s@&kQ2@Q7QO1S7l!$6l4!s$ES7mO2S7neQ7nQ48Q!#ju,!#>E%lQ2kf0O3S7o!}+&o!#<I%S7ppB!%%%$^!s_9!#z>$!sd%q!sd&q!sd+!%aR$0S7s!sg<l!sb%!#?6%7t!sb+u!sb'v!sb<m!sb%!#>O%7!#>O&S7!%jf%S7y!sb<n!sb%!#=h%7z!sb+{!sb'|!sb<o!sb%!#=J%7}!#<@%S7~!sb&80!#sM$81O2S82O2S83O2S84O2!#f\$hgS85g01j@!sy$!v`$2Q7pepB0120Q48Q7sQ84Q2yQ85!$[3%!sM+r!sM/vQ83!sM'a!sM0u!sM/yQ82!sM%g01k!sO1x!sO/|Q81!sv'h!sM0{!sM-!uX$!uB%m@f0O1Q7~!sE'!#F10!vd2g01n\S86!#Ed%o!#Ed+l!#Ed&87!zO'8!#>`%88!we&!zL986Q87!zJ089!s_&9!s_G!zB%8!#?D%8:!sZG!z:%8;!sZ&;!sZG!z2%8!#?{%8<!sZG!z&%8!$ja%8=!z&&!sZ&!#;\0S8>eQ8>eg01ob!w#&n!w#,k!w#&!#3q22kQ54!s=6!$,R%!sB8l!s=9m!s=9n!s=9oQ1KO4Q!#5-12S8?eQ8?Q1Lg020l!$CB%m!v,$@Q4pg0226S8@Q2=O2O1S8AO4S8BeQ8Bg023=p,2fxQ1`g024JS8CQ4Kg02LJS8DQ2@Q1?Q4qO1O1S8EQ4tQ7mQ8Ap+020Q3}Q3~!vL&m!vL$Q1z!$JS%nQ1|g025[Q4lQ1}O1S8FQ2?Q4qQ4G!vH%!s4&lQ29!s4,j!sK-m!s=,GQ2n!s40o!s40p!s40q!s4,`!s/'f!s84m!s/'n!sa,4L!so/4M!s40N!s40O!s40P!s40Q!s4,!t48T!sT0U!s40V!s40W!s40X!s40Y!s40Z!s40[!s40\!s40]!s40^O1!y>$q!$Kd6!s$QS8GQ2@g026eS8HO1Q6|Q!{'%!#DO'!#D>'!#D,'!#Ct'!#Cc'!#CR'!#CA'!#C0'!#Bw'!#Bf'!#BU'!#BD'!#B3'!#Az'!#Ai'!#AX'!#AG'!#A6'!#@}'!#@l'!#@['!#@J'!#@9'!#@$'!#?o'7k!s/&!#3,/=!#3,==!#3,8=!#3,8=!#3,8!s=7o!s=9p!s=9q!s=9r!s=84H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=%!#G{X!s$cQ2@Q8@!#4W%pQ8!s4$2!s6%!s>-!s%&qQ2yO2Q7PO2Q4qO2O1O9S8I!$Wp&Q3T!#;\$7lS8JQ3A!$X-$2S8KQ4sQ!s9,Q!sZ,O4S8LO2Q1EQ8Kg0296Q1`Q8CQ4KQ3UQ8DQ8Eg02:8Q1z!#;k$g02;EQ2yQ3}O2Q8AO5!sr+8Q8LO3dQ3Vg02;eS8MQ16!%jS$6!%JN$!$Q%$6f2O1f1f0!$]|$2yg02<CS8Nf3f2O2Q!s/$1O2O3S8O!#lB$!sN%Q8N!&,[$!s/%0O2!$^f%6f3O1!sA$!$_a%S8PQ8O!sB&4O1!t$$!sB&g02<m!&@1%3f0n20010!s#$12!s-%0i2E2b!$#'$Ei2F2b!$9I$Fi2G1n!s1$GS8QQ!uW48PpB112E!s+$F!s+$GS8Rf0Q1<Q1{Q1NQ1zO1S8SQ3TQ2yQ1z!wC%!uR$!sK%!uT$Q1<Q8SO2O3dO4i2H1HpB212Hf4f3!u1&L!$ck-g02=QS8T!#Ct$21!#Ct+n!#Gu'Ug02>WQ8IO1S8V!wD%^Q2<!tN$=Q!&2Z$2?\g02@eQ4tg02AnO2Q8VO2O2Q2BO3S8WQ!$cx023!$cx4!t^%C2S8X!#C;%oQ8UQ8IO4!$ec321!#B6%o!$ec3NQ4EQ!u+$D7!u+&YO2O1g02E:S8ZQ8U!s_$g02FB!sG&[O3!$f<%!#G1$!wr$2O!$jl0!vE+2!vE,o!vE+\Q!v;0!uh54!uh8Q!uc'20Q8\!uc:2!uc%20!uc:\Q!uY%Q8ZQ8\!ss&!uJ9!$iY?23!t7&1!$iY7!s=&!$iYW25!$iYL!w414!w4+21!w4+]!w4C6!w4B2Q8]!w4:4!u{&2!w4:]!w4/]!ss&!w43!u905!u9,2!u9+^Q8Vf1!u951F!#4u$!u?&7!u?B3Q8^!u?:5!u?&3!u?11!u?'^!u?/^!ss&!u?1!yEA7!t/&5!yE95!yE^9!yEL!w++7!w+,4!#Qb&8Vf3!w%86!w%-:!w%B!#Vl%28!t/,5!x5+_!wC:8!v:&6!v:14!wC'_!wC/_!sP%!wC4!u,47!u,-;!u,B7!u,&9!u,,6!u,+`!u,:9!u,&7!u,15!u,'`!u,/!t5&!u,0!yHA;!t,&9!yH99!yH^=f1O2S8a!yKH!vu2!z+$Q!sb3!vl0:!vl&<!vl,9!vl+b!vl:<!ue&:!ue18!vl'b!vl/b!sP%!vl2!tQ-;!tQ&=!tQ,:!tQ+c!tQ:=!tQ&;!tQ19!tQ'c!tQ/c!sP%!tQ-!x=A?!t'&=!x=9=!x=^A!~_M!v>'=!v>&?!v>,<!~g+!v;8@!u6&>!u61!$p^&!su%@!su,=!w5+d!vU/d!sj%!vU0!t93A!t9&?!sH$S8e!t<+=Q1N!#[Y%f!sH,O3S8gf0!#dC&!su$!s[3!tq+A!tq,>!tq+hQ8F!tq+h!t$%2@Q8H!$q~$!tv:!%We%2!%We1>Q!tk%!%We&!w^%ef0O1Q8gQ8QQ!#F-'~Q8f!#E~&}!#E~2~!#E~+f!#E~%!#Ey$!}C'!&U'$}!&^F&<!sj$dO3Q8!%<o%1=Q8f!sQ$!u13D!u1&B!w%&i!u4+@f0!s?,O3i2I1b!vx$If1Q1~f0O6!su5C!su&A!v$1?!{C&!s=%O3g02GF!|2>E!sm&C!|29C!|2^G!|2Gf@Q48!yW'!v1-!tN&B!tN-!&X?5@O4S8jQ1!&VR,@Q21O2S8k!&X/-8l!sJ34O2S8m!%#m$8n!sD36O2S8o!%#_$8p!sD38O2S8qQ2:O3S8r!us01FfB!#;K,F!uy5S8sO2S8tO2S8uO2S8vO2S8wO2f!#n:$jQ8wQ!%'7,f@!%'4$8x!%'49f@!%'1$8y!%'118z!sJ0xO2S8{!%''$8|O2!zl&!tw%D!%4U%=!sY%f0!t;-!zI%S8}fOQ8xf8Q3u!|O$=Q2>Q3uQ2A!xA&6!u7$zQ8|!t&3w!t&5!tv+!{P&KQ8yf8Q3w!t&-w!t&/!sy2x!sy13y!sp+JQ8{f8Q3x!sp-x!sp-O4O4Q8je!t|$lQ8vg02G`S8~Q1=Q!yN$!#4i+D!#4i+A!#4i&90g02H>S91Q8GQ!{;&1!vO+f<Q21!#W_$1=!ve,2S92O6Q8l!u?'!s?&Q8}Q92!wp'!s;'!wD,eQ1FfA!t5$f0O6i2J1ApB212J!u6$nQ8uQ!u1&m!u1&90Q!tj&4!tj'Uf<Q24!td,UO2S93O6Q8n!t^'U!wh0U!vm'Q9!%6t'U!s=$!t_'4!t_%!tZ-pQ8t!tZ'o!tZ46!tZ']f<Q26!tZ,]O2S94O6Q8p!tZ']!tZ0]!tZ,4!tZ']!s=$!tZ'6!tZ4rQ8s!tZ'q!tZ48!tZ&2:f<Q28!tZ+2:O2S95O6Q8r!tZ&2:!tZ/2:!tZ,5!tZ&2:!s=$!tZ'8!tZ0!~{$f:f1g02ICf1Q2AQ2AQ3Vf0O5O2i2K2Hr!sx$K!s+$1!$@:0i2L3Hms!ss$L!#:%$i2M4__rc!s4$M!s[$Li2N4Hinv!s4$Nf1f0O2n211100001012!#[R%!sF$Hi2O3Hf!tD%O!sSEP2H!&c7$P!sRC!#7y%!sL&0!sL-!#\s$i2Q1e!u-$Qi2R4Hsok!s4$Ri2S3Hfb!s3$Si2T3Hv!s3%Ti2U5Hpin!uy%Ui2V4Hsc!%S+$Vi2W4Hsc0!s4$Wi2X2K!#9M$Xi2Y2K9!s2$Y!t^+0!uX;Z2K8!s2$Z!u27!sR%i2[3HfP!sM$[i2\3HfS!s3$\!t-E]3_H!#_S$]!sSE^3_H!s3%^!sSE_2_!w<%_!sR=i2`4Hcf'!vD$`i2a5HPBL!s5%ai2b4Hsp!s4%bi2c3BLd!s3$c!z,'d3TD!s9%d!s9'e3T!sL&!x=%!#`W$ci2f3BL!s_%f!sX-ei2g3T!s?&gi2h3Cp!#@p$hi2i5C594!uH%i!uhEj5C5936!s5$j!wu=!sU'k3C1!sS%k!sSEl3C!tW&l!xw?m1a!u@$mi2n3_H!z1%ni2o2M!y6%o!t9Ep2M!yU%p!sRC!s+$]!sLH^!sLH_!tlEq3Ha!~~%q!sSEr3Hsc!s3$r!sS'!#3#6212m!tN%i2s2HD!s2$s!t,Et4HPB'!s4$t!sTEu3HS!sS%u!x1?v3H!{h&vi2w3HG!#58$wi2x2MF!s2$x!t;Ey3HAG!s3$y!sSEz3HRC!s3$z!sSE{2H!$l'${!vq=i2|3HF!u<%|i2}3P2!sf%}i2~3P1!#5U$~i302HKpB0130i312H!uU$31i321X!s1$2i331!wb$33i342m1!s2$4i354regs!s4$5o").
Qed.

Local Ltac frw a Hr := rewrite (a _) by (eapply reg_in_sub; [|exact Hr]; reflexivity).

Lemma dyn_tail : forall regs m1 m X11 mb lmc dmc,
  FI m1 m X11 -> LR regs mb (mb + 1) X11 -> lmax X11 = lmc -> dmax X11 = dmc ->
  (256 <= lmc /\ lmc + 1 < 573) -> (0 <= dmc /\ dmc + 1 < 61) -> BINV PBL X11 ->
  let X12 := send_tree X11 TL lmc in
  let X13 := send_tree X12 TD dmc in
  let X14 := compress_block X13 (ds_dyn_ltree_fc X13) (ds_dyn_ltree_dl X13) (ds_dyn_dtree_fc X13) (ds_dyn_dtree_dl X13) in
  ((forall i, 0 <= i <= lmc -> 0 <= Len X11 TL i <= 15) /\ (forall i, 0 <= i < 573 -> 0 <= arr_get (tree_dl X11 TL) i < 65536)
      /\ (forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_fc X11) c < 2 ^ 15) /\ (forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_dl X11) c < 16)
      /\ RefSendTree4.send_tree_safe PBL X11 TL lmc) ->
  ((forall i, 0 <= i <= dmc -> 0 <= Len X12 TD i <= 15) /\ (forall i, 0 <= i < 61 -> 0 <= arr_get (tree_dl X12 TD) i < 65536)
      /\ (forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_fc X12) c < 2 ^ 15) /\ (forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_dl X12) c < 16)
      /\ RefSendTree4.send_tree_safe PBL X12 TD dmc) ->
  (compress_block_ok PBL X13 (ds_dyn_ltree_fc X13) (ds_dyn_ltree_dl X13) (ds_dyn_dtree_fc X13) (ds_dyn_dtree_dl X13)
      /\ (forall i, 0 <= i < 286 -> 0 <= arr_get (ds_dyn_ltree_fc X13) i < 2 ^ 15)
      /\ (forall i, 0 <= i < 30 -> 0 <= arr_get (ds_dyn_dtree_fc X13) i < 2 ^ 15)
      /\ (0 <= ds_sym_next X13 /\ ds_sym_next X13 + 3 < 2 ^ 31) /\ (0 <= ds_lit_bufsize X13 < 2 ^ 32)) ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x9d0)) : word) m s6u_rom) (mkst R LPC m' s6u_rom)
    /\ FI m1 m' (init_block X14) /\ KRW R
    /\ (forall r : reg, reg_in r [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 19; 20; 28; 29; 30; 31]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL HUB Hlast Hsp.
  intros regs m1 m X11 mb lmc dmc HF HL El Ed Hlm Hdm HBI11. cbv zeta.
  intros (HLenL & HdlL & HbcL & HblL & HsafeL) (HLenD & HdlD & HbcD & HblD & HsafeD) (Hcb & Hlfc & Hdfc & Hsn & Hlb).
  pose proof HLb as ((HS1 & HS2) & _). unfold dsl_SIZE in HS2. open_ubt HUB.
  destruct HL as (HK & _ & _ & _ & P11 & _ & _ & _ & _ & _ & _ & P18 & P22). rewrite El in P11. rewrite Ed in P18.
  (* [comment removed for export] *)
  destruct (g1_blk regs m1 m X11 lmc dmc HF HK P11 P18 P22 ltac:(lia) ltac:(lia)) as (R0 & Hms0 & HK0 & A10 & A11 & A12 & A19 & A18 & A22 & A1 & Hfr0).
  destruct (call_st _ _ _ _ _ _ _ _ _ _ _ _ _ HH R0 m1 m X11 TL lmc ((waddr! (AddrU.f__tr_flush_block + 0x9e8)) : word) HF ltac:(apply ret_ok_even; reflexivity)
              ltac:(left; reflexivity) ltac:(change (tsize TL) with 573; lia)
              HLenL ltac:(change (tsize TL) with 573; exact HdlL) HbcL HblL HBI11 HPBL HsafeL
              A10 ltac:(cbn [toff]; exact A11) A12 (proj2 (proj2 (proj2 (proj2 HK0)))) ltac:(rewrite A1; apply bv_eq; reflexivity))
    as (R1 & ma & Hms1 & HF1 & HP1 & _ & Q2a & Hfr1).
  set (X12 := send_tree X11 TL lmc) in *.
  destruct HP1 as (HBI12 & Tfc12 & Tdl12 & Hpl12 & Hlens12).
  assert (HK1 : KR R1 /\ getr R1 18 = zw dmc /\ getr R1 22 = zw 0 /\ getr R1 19 = zw (S + 212)).
  { destruct HK0 as (K8 & K9 & K20 & K21 & K2). unfold KR.
    rewrite !(Hfr1 8%bv eq_refl), !(Hfr1 9%bv eq_refl), !(Hfr1 20%bv eq_refl), !(Hfr1 21%bv eq_refl), Q2a,
            (Hfr1 18%bv eq_refl), (Hfr1 22%bv eq_refl), (Hfr1 19%bv eq_refl).
    repeat split; assumption. }
  destruct HK1 as (HK1 & B18 & B22 & B19).
  (* [comment removed for export] *)
  destruct (g2_blk R1 m1 ma X12 dmc HF1 HK1 B18 B22 B19 ltac:(lia)) as (R2 & Hms2 & HK2 & C21 & C10 & C11 & C12 & C19 & C20 & C1 & Hfr2).
  destruct (call_st _ _ _ _ _ _ _ _ _ _ _ _ _ HH R2 m1 ma X12 TD dmc ((waddr! (AddrU.f__tr_flush_block + 0xa00)) : word) HF1 ltac:(apply ret_ok_even; reflexivity)
              ltac:(right; reflexivity) ltac:(change (tsize TD) with 61; lia)
              HLenD ltac:(change (tsize TD) with 61; exact HdlD) HbcD HblD HBI12 HPBL HsafeD
              C10 ltac:(cbn [toff]; exact C11) C12 (proj2 (proj2 HK2)) ltac:(rewrite C1; apply bv_eq; reflexivity))
    as (R3 & mb' & Hms3 & HF3 & HP3 & _ & Q2b & Hfr3).
  set (X13 := send_tree X12 TD dmc) in *.
  destruct HP3 as (HBI13 & Tfc13 & Tdl13 & Hpl13 & Hlens13).
  assert (HK3 : KRW R3 /\ getr R3 19 = zw (S + 212) /\ getr R3 20 = zw (S + 2504)).
  { destruct HK2 as (K8 & K9 & K2). unfold KRW.
    rewrite !(Hfr3 8%bv eq_refl), !(Hfr3 9%bv eq_refl), Q2b, (Hfr3 19%bv eq_refl), (Hfr3 20%bv eq_refl).
    repeat split; assumption. }
  destruct HK3 as (HK3 & D19 & D20).
  (* [comment removed for export] *)
  destruct (g3_blk R3 m1 mb' X13 HF3 HK3 D19 D20) as (R4 & Hms4 & HK4 & E10 & E11 & E12 & E1 & Hfr4).
  assert (HT : forall m'' s', BR6u (Fmin S PB PBL SP 96) mb' S p PBL m'' s' ->
     (forall t, tree_fc s' t = tree_fc X13 t) -> (forall t, tree_dl s' t = tree_dl X13 t) -> trees_rod_clear6u m'' ->
     cells s6u_segs m'' (S + 212) 4 2 286 (arr_get (ds_dyn_ltree_fc X13)) /\ cells s6u_segs m'' (S + 212 + 2) 4 2 286 (arr_get (ds_dyn_ltree_dl X13))
     /\ cells s6u_segs m'' (S + 2504) 4 2 30 (arr_get (ds_dyn_dtree_fc X13)) /\ cells s6u_segs m'' (S + 2504 + 2) 4 2 30 (arr_get (ds_dyn_dtree_dl X13))).
  { intros m'' s' HB'' Hfc'' Hdl'' _.
    pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB'') as (_ & Har'' & _).
    pose proof (arrays_fc s6u_segs _ _ _ TL Har'') as T1. pose proof (arrays_dl s6u_segs _ _ _ TL Har'') as T2.
    pose proof (arrays_fc s6u_segs _ _ _ TD Har'') as T3. pose proof (arrays_dl s6u_segs _ _ _ TD Har'') as T4.
    rewrite Hfc'' in T1, T3. rewrite Hdl'' in T2, T4. cbn [toff tsize tree_fc tree_dl] in T1, T2, T3, T4.
    split; [intros i Hi; apply T1; lia|]. split; [intros i Hi; apply T2; lia|].
    split; [intros i Hi; apply T3; lia|]. intros i Hi; apply T4; lia. }
  destruct (call_cb _ _ _ _ _ _ _ _ _ _ _ _ _ HH R4 m1 mb' X13 (S + 212) (S + 2504) (ds_dyn_ltree_fc X13) (ds_dyn_ltree_dl X13) (ds_dyn_dtree_fc X13) (ds_dyn_dtree_dl X13)
              ((waddr! (AddrU.f__tr_flush_block + 0xa10)) : word) HF3 ltac:(apply ret_ok_even; reflexivity) Hcb HT ltac:(lia) ltac:(lia) Hsn Hlb HPBL
              ltac:(split; [lia | apply SendTree6u_1.mod2_of_mod8; [exact US8 | reflexivity]]) ltac:(split; [lia | apply SendTree6u_1.mod2_of_mod8; [exact US8 | reflexivity]])
              Hlfc Hdfc E10 E11 E12 (proj2 (proj2 HK4)) ltac:(rewrite E1; apply bv_eq; reflexivity))
    as (R5 & mc' & Hms5 & HF5 & _ & Q2c & Hfr5).
  assert (HK5 : KRW R5).
  { destruct HK4 as (K8 & K9 & K2). unfold KRW.
    rewrite !(Hfr5 8%bv eq_refl), !(Hfr5 9%bv eq_refl), Q2c. repeat split; assumption. }
  (* [comment removed for export] *)
  destruct (ibg_blk _ _ _ _ _ _ _ _ _ _ _ _ _ HH ((waddr! (AddrU.f__tr_flush_block + 0xa10)) : word) (addr! (AddrU.f__tr_flush_block + 0xa18)) R5 m1 mc' _ ltac:(right; right; split; reflexivity) HF5 HK5) as (R6' & Hms6 & HK6 & G10 & G1 & Hfr6).
  destruct (call_ib _ _ _ _ _ _ _ _ _ _ _ _ _ HH R6' m1 mc' _ ((waddr! (AddrU.f__tr_flush_block + 0xa18)) : word) HF5 ltac:(apply ret_ok_even; reflexivity) G10 ltac:(rewrite G1; apply bv_eq; reflexivity))
    as (R7 & md' & Hms7 & HF7 & _ & Hfr7).
  assert (HK7 : KRW R7).
  { destruct HK6 as (K8 & K9 & K2). unfold KRW.
    rewrite !(Hfr7 8%bv eq_refl), !(Hfr7 9%bv eq_refl), !(Hfr7 2%bv eq_refl). repeat split; assumption. }
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.TFB6u_5.lt_blk _ _ _ _ _ _ _ _ _ _ _ _ _ HH ((waddr! (AddrU.f__tr_flush_block + 0xa18)) : word) R7 m1 md' _ ltac:(right; right; reflexivity) HF7 HK7) as (R8 & Hms8 & HK8 & Hfr8).
  exists R8, md'. split.
  { eapply msteps_trans; [exact Hms0|]. eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|].
    eapply msteps_trans; [exact Hms3|]. eapply msteps_trans; [exact Hms4|]. eapply msteps_trans; [exact Hms5|].
    eapply msteps_trans; [exact Hms6|]. eapply msteps_trans; [exact Hms7 | exact Hms8]. }
  split; [exact HF7|]. split; [exact HK8|].
  intros r Hr. rewrite (Hfr8 r eq_refl). frw Hfr7 Hr. frw Hfr6 Hr. frw Hfr5 Hr. frw Hfr4 Hr. frw Hfr3 Hr. frw Hfr2 Hr. frw Hfr1 Hr.
  apply Hfr0. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma sat_BINV : forall f X b r, 0 <= r -> BINV PBL X -> sat_ok PBL f X b r -> BINV PBL (send_all_trees_loop f X b r).
Proof using .
  induction f as [|f IH]; intros X b r Hr HB Hok; [exact HB|].
  rewrite sat_loop_step. rewrite sat_ok_step in Hok. destruct (r <? b); [|exact HB].
  destruct Hok as [Hroom Hok]. apply IH; [lia| |exact Hok].
  apply send_bits_BINV; [exact HB | lia | exact Hroom].
Qed.

Lemma sat_tree_dl_TB : forall f X b r, ds_bl_tree_dl (send_all_trees_loop f X b r) = ds_bl_tree_dl X.
Proof using .
  induction f as [|f IH]; intros; [reflexivity|]. rewrite sat_loop_step. destruct (r <? b); [|reflexivity].
  rewrite IH. exact (sb_tree_dl_TB X _ 3).
Qed.

(* [comment removed for export] *)
Lemma fc_projL : forall X, tree_fc X TL = ds_dyn_ltree_fc X. Proof using . intros X. reflexivity. Qed.
Lemma fc_projD : forall X, tree_fc X TD = ds_dyn_dtree_fc X. Proof using . intros X. reflexivity. Qed.
Lemma fc_projB : forall X, tree_fc X TB = ds_bl_tree_fc X. Proof using . intros X. reflexivity. Qed.

Lemma dyn_arm : forall regs m1 m X mb,
  FI m1 m X -> KR regs -> getr regs 10 = zw mb -> getr regs 11 = zw (ds_bi_valid X) ->
  3 <= mb <= 18 -> 256 <= lmax X -> dyn_ok PBL last X mb ->
  (* [comment removed for export] *)
  (forall i, 0 <= i < 286 -> 0 <= arr_get (ds_dyn_ltree_fc X) i < 2 ^ 15) ->
  (forall i, 0 <= i < 30 -> 0 <= arr_get (ds_dyn_dtree_fc X) i < 2 ^ 15) ->
  (forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_fc X) c < 2 ^ 15) ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f__tr_flush_block + 0x464)) : word) m s6u_rom) (mkst R LPC m' s6u_rom)
    /\ FI m1 m' (init_block (dyn_res last X mb)) /\ KRW R
    /\ (forall r : reg, reg_in r [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 22; 28; 29; 30; 31]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL HUB Hlast Hsp.
  intros regs m1 m X mb HF HK P10 P11 Hmb Hl256 HOK Hlfc Hdfc Hbfc.
  destruct HOK as ((HBI & R3 & R8 & R9 & R10 & Rsat) & Hlm & Hdm & Hty & HL & HD & HCB).
  destruct (dynhdr _ _ _ _ _ _ _ _ _ _ _ _ _ HH regs m1 m X mb HF HK P10 P11 Hmb ltac:(lia) ltac:(lia) HBI R3 R8 R9 R10)
    as (R1 & ma & Hms1 & HF1 & HL1 & Hfr1).
  set (X10 := send_bits (send_bits (send_bits (send_bits X _ 3) _ 5) _ 5) _ 4) in *.
  assert (HBI10 : BINV PBL X10).
  { subst X10. apply send_bits_BINV; [|lia|exact R10]. apply send_bits_BINV; [|lia|exact R9].
    apply send_bits_BINV; [|lia|exact R8]. apply send_bits_BINV; [exact HBI|lia|exact R3]. }
  assert (L10 : lmax X10 = lmax X) by (subst X10; rewrite !sb_lmc; reflexivity).
  assert (D10 : dmax X10 = dmax X) by (subst X10; rewrite !sb_dmc; reflexivity).
  assert (Hbl10 : forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_dl X10) c < 16).
  { intros c Hc. destruct HL as (_ & _ & _ & HblL & _). specialize (HblL c Hc).
    rewrite sat_tree_dl_TB in HblL. exact HblL. }
  destruct (hloop _ _ _ _ _ _ _ _ _ _ _ _ _ HH mb ltac:(lia) (Z.to_nat (mb + 1)) 19%nat 0 R1 m1 ma X10 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) HF1 HL1 HBI10 Rsat
              ltac:(rewrite L10; lia) ltac:(rewrite D10; lia) Hbl10)
    as (R2 & mb2 & Hms2 & HF2 & HL2 & Hfr2).
  set (X11 := send_all_trees_loop 19 X10 (mb + 1) 0) in *.
  assert (HBI11 : BINV PBL X11) by (subst X11; apply sat_BINV; [lia | exact HBI10 | exact Rsat]).
  (* [comment removed for export] *)
  assert (HbcL : forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_fc X11) c < 2 ^ 15).
  { intros c Hc. rewrite <- (fc_projB X11). subst X11 X10.
    rewrite sat_tree_fc, !sb_tree_fc. rewrite fc_projB. apply Hbfc. exact Hc. }
  destruct HL as (HL1' & HL2' & _ & HL4' & HL5'). destruct HD as (HD1' & HD2' & _ & HD4' & HD5').
  assert (HbcD : forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_fc (send_tree X11 TL (lmax X))) c < 2 ^ 15).
  { intros c Hc. rewrite <- (fc_projB (send_tree X11 TL (lmax X))). rewrite st_tree_fc, fc_projB. apply HbcL. exact Hc. }
  destruct HCB as (Hcb & _ & _ & Hsn & Hlb).
  assert (Hlfc13 : forall i, 0 <= i < 286 -> 0 <= arr_get (ds_dyn_ltree_fc (send_tree (send_tree X11 TL (lmax X)) TD (dmax X))) i < 2 ^ 15).
  { intros i Hi. rewrite <- (fc_projL (send_tree (send_tree X11 TL (lmax X)) TD (dmax X))).
    rewrite !st_tree_fc. subst X11 X10. rewrite sat_tree_fc, !sb_tree_fc, fc_projL. apply Hlfc. exact Hi. }
  assert (Hdfc13 : forall i, 0 <= i < 30 -> 0 <= arr_get (ds_dyn_dtree_fc (send_tree (send_tree X11 TL (lmax X)) TD (dmax X))) i < 2 ^ 15).
  { intros i Hi. rewrite <- (fc_projD (send_tree (send_tree X11 TL (lmax X)) TD (dmax X))).
    rewrite !st_tree_fc. subst X11 X10. rewrite sat_tree_fc, !sb_tree_fc, fc_projD. apply Hdfc. exact Hi. }
  destruct (dyn_tail R2 m1 mb2 X11 mb (lmax X) (dmax X) HF2 HL2 ltac:(subst X11; rewrite sat_lmc; exact L10) ltac:(subst X11; rewrite sat_dmc; exact D10)
              ltac:(lia) ltac:(lia) HBI11
              (conj HL1' (conj HL2' (conj HbcL (conj HL4' HL5')))) (conj HD1' (conj HD2' (conj HbcD (conj HD4' HD5'))))
              (conj Hcb (conj Hlfc13 (conj Hdfc13 (conj Hsn Hlb)))))
    as (Rq & mc & Hms3 & HF3 & HK3 & Hfr3).
  exists Rq, mc. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms3]|].
  split; [unfold dyn_res; exact HF3|]. split; [exact HK3|].
  intros r Hr. frw Hfr3 Hr. frw Hfr2 Hr. apply Hfr1. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma match_some {A} : forall (o : option Z) off (x y : A), o = Some off -> match o with Some _ => x | None => y end = x.
Proof using . intros o off x y ->. reflexivity. Qed.
Lemma match_none {A} : forall (o : option Z) (x y : A), o = None -> match o with Some _ => x | None => y end = y.
Proof using . intros o x y ->. reflexivity. Qed.

(* [comment removed for export] *)
Lemma bufp_facts :
  0 <= bufp < 2 ^ 64 /\ (bufp = 0 \/ 0 < bufp < 2 ^ 64)
  /\ ((buf = None /\ negb (bufp =? 0) = false) \/ (exists off, buf = Some off /\ negb (bufp =? 0) = true)).
Proof using HH.
  pose proof (fbh_src _ _ _ _ _ _ _ _ _ _ _ _ _ HH) as Hsrc. unfold fb_src6u in Hsrc.
  destruct buf as [off|].
  - destruct Hsrc as (_ & Hb & _). split; [lia|]. split; [lia|]. right. exists off. split; [reflexivity|].
    destruct (Z.eqb_spec bufp 0); [lia | reflexivity].
  - rewrite Hsrc. split; [lia|]. split; [lia|]. left. split; reflexivity.
Qed.

Lemma sb_lmc : forall s v l, ds_l_max_code (send_bits s v l) = ds_l_max_code s.
Proof using . intros. rewrite send_bits_shape. destruct s; reflexivity. Qed.
Lemma sb_dmc : forall s v l, ds_d_max_code (send_bits s v l) = ds_d_max_code s.
Proof using . intros. rewrite send_bits_shape. destruct s; reflexivity. Qed.

(* [comment removed for export] *)
Lemma dyn_res_eq : forall X mb,
  dyn_res last X mb =
   (let s := send_bits X (Z.shiftl DYN_TREES 1 + last) 3 in
    let s := send_all_trees s (ds_l_max_code s + 1) (ds_d_max_code s + 1) (mb + 1) in
    compress_block s (ds_dyn_ltree_fc s) (ds_dyn_ltree_dl s) (ds_dyn_dtree_fc s) (ds_dyn_dtree_dl s)).
Proof using .
  intros X mb. unfold dyn_res, send_all_trees. cbv zeta.
  rewrite !sb_lmc, !sb_dmc.
  replace (ds_l_max_code X + 1 - 1) with (ds_l_max_code X) by lia.
  replace (ds_d_max_code X + 1 - 1) with (ds_d_max_code X) by lia.
  reflexivity.
Qed.

Lemma OLB0_range : forall X6, 0 <= TFB6u_5.OLB0 X6 < 2 ^ 61.
Proof using . intros X6. unfold TFB6u_5.OLB0. destruct (_ || _); [apply TFB6u_5.SLB_range | apply TFB6u_5.OLB_range]. Qed.

Lemma dt_st_eq : forall X,
  TFB6u_3.dt_st X = (if cs_data_type (ds_strm X) =? 2 then set_strm X (cset_data_type (ds_strm X) (detect_data_type X)) else X).
Proof using . intros X. reflexivity. Qed.

Lemma bll_of_tree_dl : forall X,
  (forall k, 0 <= k < 39 -> 0 <= arr_get (tree_dl X TB) k < 65536) ->
  forall k, 0 <= k < 39 -> 0 <= arr_get (ds_bl_tree_dl X) k < 65536.
Proof using . intros X H. exact H. Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma tail_run : forall regs (regs0 : bvmap 5 word) m1 m X7,
  FI m1 m (init_block X7) -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.TFB6u_8.FXG.Walk.FRAME m1 regs0 -> KRW regs -> tail_ok PBL X7 last ->
  exists R m',
    msteps s6u_segs (mkst regs LPC m s6u_rom) (mkst R ra m' s6u_rom)
    /\ FI m1 m' (let X8 := init_block X7 in if negb (last =? 0) then bi_windup X8 else X8)
    /\ getr R 2 = zw sp /\ getr R 1 = ra
    /\ (forall r : reg, reg_in r [8; 9; 18; 19; 20; 21; 22]%bv = true -> getr R r = getr regs0 r)
    /\ (forall r : reg, reg_in r [1; 2; 8; 9; 10; 11; 12; 13; 14; 15; 16; 18; 19; 20; 21; 22]%bv = false -> getr R r = getr regs r).
Proof using HH.
  intros regs regs0 m1 m X7 HF HFR HK (HBI & Hroom). cbv zeta. unfold TFB6u_5.LPC.
  destruct (Z.eqb_spec last 0) as [El|El]; cbn [negb].
  - destruct (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.TFB6u_2.epi_blk _ _ _ _ _ _ _ _ _ _ _ _ _ HH regs regs0 m1 m _ HF (FRAME_fi _ _ _ _ _ _ _ _ _ _ _ _ _ HH m1 m _ regs0 HF HFR) HK)
      as (R & Hms & Q2 & Q1 & Hcs & Hfr).
    exists R, m. split; [exact Hms|]. split; [exact HF|]. split; [exact Q2|]. split; [exact Q1|]. split; [exact Hcs | fr_weak Hfr].
  - destruct (wind_blk _ _ _ _ _ _ _ _ _ _ _ _ _ HH regs regs0 m1 m _ HF (FRAME_fi _ _ _ _ _ _ _ _ _ _ _ _ _ HH m1 m _ regs0 HF HFR) HK HBI (Hroom El))
      as (R & m2 & Hms & HF1 & Q2 & Q1 & Hcs & Hfr).
    exists R, m2. split; [exact Hms|]. split; [exact HF1|]. split; [exact Q2|]. split; [exact Q1|]. split; [exact Hcs | exact Hfr].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition HI_CLOB : list reg := [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 22; 28; 29; 30; 31]%bv.

Lemma hi_run : forall R0 (regs0 : bvmap 5 word) m1 (X0 X1 X2 X3 X4 X5 : deflate_state) (mb : Z) (X6 : deflate_state),
  X0 = TFB6u_3.dt_st ds ->
  X1 = build_tree X0 TL -> X2 = build_tree X1 TD -> X3 = scan_tree X2 TL (ds_l_max_code X2) ->
  X4 = scan_tree X3 TD (ds_d_max_code X3) -> X5 = build_tree X4 TB -> mb = build_bl_tree_loop 17 X5 18 ->
  X6 = set_opt_len X5 (wrap64 (ds_opt_len X5 + 3 * (mb + 1) + 5 + 5 + 4)) ->
  FI m1 m1 ds -> OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.TFB6u_8.FXG.Walk.FRAME m1 regs0 -> KR R0 -> KR3 R0 ->
  cell s6u_segs m1 (p_strm p + 88) 4 (cs_data_type (ds_strm ds)) ->
  - 2 ^ 31 <= cs_data_type (ds_strm ds) < 2 ^ 31 ->
  (cs_data_type (ds_strm ds) = 2 -> forall k, 0 <= k < 573 -> 0 <= arr_get (ds_dyn_ltree_fc ds) k < 65536) ->
  let opt_lenb := Z.shiftr (wrap64 (ds_opt_len X6 + 3 + 7)) 3 in
  let static_lenb := Z.shiftr (wrap64 (ds_static_len X6 + 3 + 7)) 3 in
  let opt_lenb0 := if (static_lenb <=? opt_lenb) || (ds_strategy X6 =? Z_FIXED) then static_lenb else opt_lenb in
  let sto := (len + 4 <=? opt_lenb0) && match buf with Some _ => true | None => false end in
  let sta := static_lenb =? opt_lenb0 in
  let X7 := if sto then tr_stored_block X6 buf len last
            else if sta
            then (let s := send_bits X6 (Z.shiftl STATIC_TREES 1 + last) 3 in
                  compress_block s static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl)
            else (let s := send_bits X6 (Z.shiftl DYN_TREES 1 + last) 3 in
                  let s := send_all_trees s (ds_l_max_code s + 1) (ds_d_max_code s + 1) (mb + 1) in
                  compress_block s (ds_dyn_ltree_fc s) (ds_dyn_ltree_dl s) (ds_dyn_dtree_fc s) (ds_dyn_dtree_dl s)) in
  bt_safe X0 TL -> bt_safe X1 TD ->
  (0 <= ds_l_max_code X2 /\ ds_l_max_code X2 + 1 < 573) -> (forall i, 0 <= i <= ds_l_max_code X2 -> 0 <= Len X2 TL i <= 15) ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (tree_dl X2 TL) i < 65536) ->
  (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc X2) i < 65536) ->
  (0 <= ds_d_max_code X3 /\ ds_d_max_code X3 + 1 < 61) -> (forall i, 0 <= i <= ds_d_max_code X3 -> 0 <= Len X3 TD i <= 15) ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (tree_dl X3 TD) i < 65536) ->
  (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc X3) i < 65536) ->
  bt_safe X4 TB ->
  (forall k, 0 <= k < 39 -> 0 <= arr_get (tree_dl X5 TB) k < 65536) ->
  0 <= ds_opt_len X5 < 2 ^ 64 -> 0 <= ds_static_len X5 < 2 ^ 64 -> 0 <= ds_strategy X5 <= 4 ->
  (if sto then sto_ok PBL ds X6 buf len last else if sta then stat_ok PBL X6 last else dyn_ok PBL last X6 mb) ->
  (* [comment removed for export] *)
  256 <= ds_l_max_code X6 -> 3 <= mb ->
  (forall i, 0 <= i < 286 -> 0 <= arr_get (ds_dyn_ltree_fc X6) i < 2 ^ 15) ->
  (forall i, 0 <= i < 30 -> 0 <= arr_get (ds_dyn_dtree_fc X6) i < 2 ^ 15) ->
  (forall c, 0 <= c < 19 -> 0 <= arr_get (ds_bl_tree_fc X6) c < 2 ^ 15) ->
  exists R mB m',
    msteps s6u_segs (mkst R0 ((waddr! (AddrU.f__tr_flush_block + 0x58)) : word) m1 s6u_rom) (mkst R LPC m' s6u_rom)
    /\ FI mB m' (init_block X7) /\ OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.TFB6u_8.FXG.Walk.FRAME mB regs0
    /\ cell s6u_segs mB (p_strm p + 88) 4 (cs_data_type (ds_strm X0))
    /\ KRW R
    /\ (forall r : reg, reg_in r HI_CLOB = false -> getr R r = getr R0 r).
Proof using HLb HPBL HUB Hlast Hsp.
  intros R0 regs0 m1 X0 X1 X2 X3 X4 X5 mb X6 E0 E1 E2 E3 E4 E5 Emb E6 HF1 HFR HK0 HK30 Cdt Hdt HLF. cbv zeta.
  intros BT1 BT2 Hmcl L1 L2 L3 Hmcd M1 M2 M3 BT3 HBD HOL HSL HSTR HDEC U256 Umb Ulfc Udfc Ubfc.
  pose proof Hsp as Hsp'; unfold TFB_FRAME6u in Hsp'.
  pose proof bufp_facts as (Hbufp & Hbz & Hbcase).
  (* [comment removed for export] *)
  destruct (dt_phase _ _ _ _ _ _ _ _ _ _ _ _ _ HH R0 m1 m1 ds HF1 HK0 Cdt Hdt HLF) as (R1 & mB & Hms1 & HFB & CE1 & CdtB & HK1 & Hfr1).
  rewrite <- E0 in HFB. rewrite <- E0 in CdtB.
  assert (HFRB : OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.TFB6u_8.FXG.Walk.FRAME mB regs0) by (exact (TFB6u_2.FRAME_keep ra sp m1 mB regs0 CE1 HFR)).
  assert (HK31 : KR3 R1).
  { destruct HK30 as (A18 & A19). unfold TFB6u_4.KR3.
    rewrite (Hfr1 18%bv eq_refl), (Hfr1 19%bv eq_refl). split; assumption. }
  (* [comment removed for export] *)
  pose proof (trees_phase _ _ _ _ _ _ _ _ _ _ _ _ _ HH R1 mB mB X0 HFB HK1 HK31 Hbufp) as T. cbv zeta in T.
  rewrite <- E1 in T. rewrite <- E2 in T. rewrite <- E3 in T. rewrite <- E4 in T. rewrite <- E5 in T.
  specialize (T BT1 BT2 Hmcl L1 L2 L3 Hmcd M1 M2 M3 BT3).
  destruct T as (R2 & m2 & Hms2 & HF2 & HK2 & HK32 & Hfr2).
  (* [comment removed for export] *)
  destruct (mb_chain _ _ _ _ _ _ _ _ _ _ _ _ _ HH R2 mB m2 X5 HF2 HK2 HK32 Hbufp (bll_of_tree_dl X5 HBD)) as (R3 & Hms3 & HK3 & HK33 & Q10 & Hfr3).
  rewrite <- (TFB6u_4.mbv_eq X5), <- Emb in Q10.
  pose proof (TFB6u_4.mbv_range X5) as Hmb. rewrite <- (TFB6u_4.mbv_eq X5), <- Emb in Hmb.
  (* [comment removed for export] *)
  destruct (sz1_blk _ _ _ _ _ _ _ _ _ _ _ _ _ HH R3 mB m2 X5 mb HF2 HK3 HK33 Hbufp Q10 ltac:(lia) HOL HSL HSTR) as (R4 & m4 & Hms4 & HF4 & HZ4 & Hfr4).
  assert (EX6 : TFB6u_5.X6of X5 mb = X6) by (rewrite E6; reflexivity).
  rewrite EX6 in HF4. rewrite EX6 in HZ4.
  pose proof (OLB0_range X6) as HO0. pose proof (TFB6u_5.SLB_range X6) as HS0.
  unfold TFB6u_5.OLB0, TFB6u_5.OLB, TFB6u_5.SLB in HZ4, HO0, HS0.
  assert (HBI6 : BINV PBL X6).
  { clear - HDEC. revert HDEC.
    lazymatch goal with |- (if ?b then _ else _) -> _ => destruct b end; [intros H; exact (proj1 H)|].
    lazymatch goal with |- (if ?b then _ else _) -> _ => destruct b end; intros H; [exact (proj1 H) | exact (proj1 (proj1 H))]. }
  assert (Hbv6 : 0 <= ds_bi_valid X6 <= 16) by (destruct HBI6 as (Hbv & _); exact Hbv).
  destruct (sz2_blk _ _ _ _ _ _ _ _ _ _ _ _ _ HH R4 mB m4 X6 mb _ _ HF4 HZ4 Hbz ltac:(lia) HS0 HO0 Hbv6) as (R5 & Hms5 & HZ5 & HQ11 & Hfr5).
  (* [comment removed for export] *)
  assert (Ebuf : negb (bufp =? 0) = match buf with Some _ => true | None => false end).
  { destruct Hbcase as [[Eb En]|(off & Eb & En)]; rewrite En; symmetry; [exact (match_none buf true false Eb) | exact (match_some buf off true false Eb)]. }
  rewrite Ebuf in Hms5. rewrite Ebuf in HQ11. clear Ebuf.
  pose proof HZ5 as (HK5 & HK35 & V10 & V12 & V13).
  (* [comment removed for export] *)
  lazymatch goal with |- exists Ra mBa ma, _ /\ TFB6u_1.FI _ _ _ _ _ _ _ _ _ ?st /\ _ =>
  lazymatch type of Hms5 with context [mkst R5 (TFB6u_5.SZPC ?b1 ?b2) m4] =>
  assert (ARMS : exists R m',
    msteps s6u_segs (mkst R5 (TFB6u_5.SZPC b1 b2) m4 s6u_rom) (mkst R LPC m' s6u_rom)
    /\ FI mB m' st /\ KRW R
    /\ (forall r : reg, reg_in r [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 22; 28; 29; 30; 31]%bv = false -> getr R r = getr R5 r))
  end end.
  { lazymatch goal with |- exists Rq mq, msteps _ (mkst _ (TFB6u_5.SZPC ?b1 _) _ _) _ /\ _ =>
      destruct (Sumbool.sumbool_of_bool b1) as [Hsto|Hsto] end.
    - rewrite Hsto in HQ11, HDEC |- *. unfold TFB6u_5.SZPC. cbv iota beta in HDEC. cbv iota beta.
      (* [comment removed for export] *)
      destruct HDEC as (_ & Hroom6 & EW6).
      assert (Hb : buf <> None).
      { intros En. destruct Hbcase as [[_ Ez]|(off & Eb & _)]; [| rewrite Eb in En; discriminate En].
        rewrite (match_none buf true false En), Bool.andb_false_r in Hsto. discriminate Hsto. }
      destruct (stored_arm _ _ _ _ _ _ _ _ _ _ _ _ _ HH R5 mB m4 X6 mb _ _ HF4 HZ5 Hbufp ltac:(lia) HS0 HO0 HBI6 Hroom6 EW6 (fun _ => Hb))
        as (R6' & m6 & Hms6 & HF6 & HK6 & Hfr6).
      exists R6', m6. split; [exact Hms6|]. split; [exact HF6|]. split; [exact HK6 | fr_weak Hfr6].
    - rewrite Hsto in HQ11, HDEC |- *. unfold TFB6u_5.SZPC. cbv iota beta in HDEC. cbv iota beta.
      lazymatch goal with |- exists Rq mq, msteps _ (mkst _ (if ?b2 then _ else _) _ _) _ /\ _ =>
        destruct (Sumbool.sumbool_of_bool b2) as [Hsta|Hsta] end.
      + rewrite Hsta in HDEC |- *. cbv iota beta in HDEC. cbv iota beta.
        (* [comment removed for export] *)
        destruct (static_arm _ _ _ _ _ _ _ _ _ _ _ _ _ HH R5 mB m4 X6 HF4 HK5 (HQ11 eq_refl) HDEC) as (R6' & m6 & Hms6 & HF6 & HK6 & Hfr6).
        exists R6', m6. split; [exact Hms6|]. split; [exact HF6|]. split; [exact HK6 | fr_weak Hfr6].
      + rewrite Hsta in HDEC |- *. cbv iota beta in HDEC. cbv iota beta.
        (* [comment removed for export] *)
        destruct (dyn_arm R5 mB m4 X6 mb HF4 HK5 V10 (HQ11 eq_refl) ltac:(lia) U256 HDEC Ulfc Udfc Ubfc)
          as (R6' & m6 & Hms6 & HF6 & HK6 & Hfr6).
        rewrite (dyn_res_eq X6 mb) in HF6. cbv zeta in HF6.
        exists R6', m6. split; [exact Hms6|]. split; [exact HF6|]. split; [exact HK6 | exact Hfr6]. }
  destruct ARMS as (R6' & m6 & Hms6 & HF6 & HK6 & Hfr6).
  exists R6', mB, m6. split.
  { eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|]. eapply msteps_trans; [exact Hms3|].
    eapply msteps_trans; [exact Hms4|]. eapply msteps_trans; [exact Hms5 | exact Hms6]. }
  split; [exact HF6|]. split; [exact HFRB|]. split; [exact CdtB|]. split; [exact HK6|].
  unfold HI_CLOB. intros r Hr. frw Hfr6 Hr. frw Hfr5 Hr. frw Hfr4 Hr. frw Hfr3 Hr. frw Hfr2 Hr.
  apply Hfr1. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition LO_CLOB : list reg := [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv.

Lemma lo_run : forall R0 m1,
  FI m1 m1 ds -> KR R0 -> KR3 R0 ->
  match buf with Some _ => sto_ok PBL ds ds buf len last | None => stat_ok PBL ds last end ->
  exists R m',
    msteps s6u_segs (mkst R0 ((waddr! (AddrU.f__tr_flush_block + 0xc0)) : word) m1 s6u_rom) (mkst R LPC m' s6u_rom)
    /\ FI m1 m' (init_block (match buf with
                             | Some _ => tr_stored_block ds buf len last
                             | None => compress_block (send_bits ds (Z.shiftl STATIC_TREES 1 + last) 3)
                                         static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl
                             end))
    /\ KRW R
    /\ (forall r : reg, reg_in r LO_CLOB = false -> getr R r = getr R0 r).
Proof using Hbinv Hlen.
  intros R0 m1 HF1 HK0 HK30 HDEC.
  pose proof bufp_facts as (Hbufp & Hbz & Hbcase). pose proof Hlen as Hln.
  destruct (low_blk _ _ _ _ _ _ _ _ _ _ _ _ _ HH R0 m1 m1 ds HF1 HK0 HK30 Hbufp) as (R1 & Hms1 & HZ1 & Hfr1).
  assert (Hbv : 0 <= ds_bi_valid ds <= 16) by (pose proof Hbinv as (A & _); exact A).
  destruct (sz2_blk _ _ _ _ _ _ _ _ _ _ _ _ _ HH R1 m1 m1 ds 0 (len + 5) (len + 5) HF1 HZ1 Hbz ltac:(lia) ltac:(lia) ltac:(lia) Hbv) as (R2 & Hms2 & HZ2 & HQ11 & Hfr2).
  replace (len + 4 <=? len + 5) with true in Hms2, HQ11 by (symmetry; apply Z.leb_le; lia).
  rewrite Z.eqb_refl in Hms2. cbn [andb] in Hms2, HQ11. unfold TFB6u_5.SZPC in Hms2.
  pose proof HZ2 as (HK2 & HK32 & V10 & V12 & V13).
  destruct Hbcase as [[Eb En]|(off & Eb & En)]; rewrite En in Hms2, HQ11; cbv iota beta in Hms2;
    [rewrite (match_none buf _ _ Eb) in HDEC; rewrite (match_none buf _ _ Eb)
    |rewrite (match_some buf off _ _ Eb) in HDEC; rewrite (match_some buf off _ _ Eb)].
  - (* [comment removed for export] *)
    destruct (static_arm _ _ _ _ _ _ _ _ _ _ _ _ _ HH R2 m1 m1 ds HF1 HK2 (HQ11 eq_refl) HDEC) as (R6' & m6 & Hms6 & HF6 & HK6 & Hfr6).
    exists R6', m6. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms6]|].
    split; [exact HF6|]. split; [exact HK6|].
    unfold LO_CLOB. intros r Hr. frw Hfr6 Hr. frw Hfr2 Hr. apply Hfr1. eapply reg_in_sub; [|exact Hr]; reflexivity.
  - (* [comment removed for export] *)
    destruct HDEC as (HBI & Hroom & EW).
    destruct (stored_arm _ _ _ _ _ _ _ _ _ _ _ _ _ HH R2 m1 m1 ds 0 (len + 5) (len + 5) HF1 HZ2 Hbufp ltac:(lia) ltac:(lia) ltac:(lia) HBI Hroom EW
                ltac:(intros _; rewrite Eb; discriminate))
      as (R6' & m6 & Hms6 & HF6 & HK6 & Hfr6).
    exists R6', m6. split; [eapply msteps_trans; [exact Hms1|]; eapply msteps_trans; [exact Hms2 | exact Hms6]|].
    split; [exact HF6|]. split; [exact HK6|].
    unfold LO_CLOB. intros r Hr. frw Hfr6 Hr. frw Hfr2 Hr. apply Hfr1. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Theorem tr_flush_block_run : forall regs,
  fb_safe ds buf len last -> fb_extra6u ds buf len last ->
  getr regs 10 = zw S -> getr regs 11 = zw bufp -> getr regs 12 = zw len ->
  getr regs 13 = zw last -> getr regs 2 = zw sp -> getr regs 1 = ra ->
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! AddrU.f__tr_flush_block) : word) mem s6u_rom) (mkst R ra m' s6u_rom)
    /\ BRm m' (tr_flush_block ds buf len last)
    /\ cell s6u_segs m' (p_strm p + 88) 4 (cs_data_type (ds_strm (tr_flush_block ds buf len last)))
    /\ trees_rod_clear6u m'
    /\ (forall r : reg, reg_in r TFB_CLOB6u = false -> getr R r = getr regs r).
Proof using HBR0 HLb HPBL HUB Hbinv Hlast Hlen Hsp.
  intros regs HS HX P10 P11 P12 P13 P2 P1.
  pose proof HBR0 as (_ & _ & _ & _ & EPBL & _).
  cbv beta delta [fb_safe] in HS. rewrite EPBL in HS. cbv delta [Z_UNKNOWN] in HS.
  destruct HS as (Hlv & Hdt & _ & Hstrm & HS).
  pose proof (fbh_strm _ _ _ _ _ _ _ _ _ _ _ _ _ HH) as (Cdt0 & Hps0 & Hps1 & HsF & Hsm & HsS & HsP & Hssp).
  unfold TFB_FRAME6u, dsl_SIZE in HsS, HsP, Hssp.
  pose proof Hsp as Hsp'; unfold TFB_FRAME6u in Hsp'. pose proof Hlen as Hln.
  pose proof HLb as ((HS1 & HS2) & (HP1' & HP2') & _). unfold dsl_SIZE in HS2.
  pose proof bufp_facts as (Hbufp & Hbz & Hbcase).
  (* [comment removed for export] *)
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U.TFB6u_2.pro_blk _ _ _ _ _ _ _ _ _ _ _ _ _ HH regs ltac:(lia) P10 P11 P12 P13 P2 P1 Hbufp) as (R0 & m1 & Hms0 & HF0 & HFR0 & CE0 & HK0 & Q18 & Q19 & Hfr0).
  assert (Cdt1 : cell s6u_segs m1 (p_strm p + 88) 4 (cs_data_type (ds_strm ds))) by (apply CE0; [exact Cdt0 | lia | cbn; lia]).
  assert (HK30 : KR3 R0) by (split; [exact Q18 | exact Q19]).
  (* [comment removed for export] *)
  assert (STRM : forall mB m' X, FI mB m' X -> forall v, cell s6u_segs mB (p_strm p + 88) 4 v -> cell s6u_segs m' (p_strm p + 88) 4 v).
  { intros mB m' X (_ & _ & HAG & _) v Hc.
    apply (cell_agree_out s6u_segs GFB mB m' _ 4 v HAG); [| lia | cbn; lia | exact Hc].
    unfold TFB6u_1.GFB. intros x Hx [H|[H|[H|[]]]]; cbn in H; unfold dsl_SIZE in *; lia. }
  destruct (Z_lt_le_dec 0 (ds_level ds)) as [Cl|Cl].
  - (* [comment removed for export] *)
    rewrite (proj2 (Z.ltb_lt 0 _) Cl) in Hms0, HS, Hstrm. cbv iota beta in HS. cbn [andb] in Hstrm.
    destruct HS as (HLF & HS). cbv zeta in HS.
    destruct HS as (BT1 & BT2 & Hmcl & L1 & L2 & L3 & Hmcd & M1 & M2 & M3 & BT3 & HBD & HOL & HSL & HSTR & HDEC & HTAIL).
    rewrite (wrap64_id (len + _)) in HDEC by lia. rewrite (wrap64_id (len + _)) in HTAIL by lia.
    specialize (HX Cl). cbv beta delta [fb_extra6u Z_UNKNOWN] zeta in HX. destruct HX as (U256 & Umb & Ulfc & Udfc & Ubfc).
    pose proof (hi_run R0 regs m1 _ _ _ _ _ _ _ _ (eq_sym (dt_st_eq ds)) eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl
                  HF0 HFR0 HK0 HK30 Cdt1 Hdt HLF) as T.
    cbv zeta in T.
    specialize (T BT1 BT2 Hmcl L1 L2 L3 Hmcd M1 M2 M3 BT3 HBD HOL HSL HSTR HDEC U256 Umb Ulfc Udfc Ubfc).
    destruct T as (R6' & mB & m6 & Hms6 & HF6 & HFRB & CdtB & HK6 & Hfr6).
    destruct (tail_run R6' regs mB m6 _ HF6 HFRB HK6 HTAIL) as (R7 & m7 & Hms7 & HF7 & W2 & W1 & Hcs & Hfr7).
    exists R7, m7. split.
    { eapply msteps_trans; [exact Hms0|]. eapply msteps_trans; [exact Hms6 | exact Hms7]. }
    split.
    { destruct HF7 as (HB7 & _). rewrite (tfb_eq_raw ds buf len last Cl). cbv delta [Z_UNKNOWN].
      change (BL_CODES - 1) with 18. cbv zeta in HB7. cbv zeta.
      rewrite (wrap64_id (len + _)) by lia. exact HB7. }
    split.
    { rewrite Hstrm. apply (STRM mB m7 _ HF7).
      pose proof (TFB6u_3.dt_st_data_type ds) as Edt. rewrite (dt_st_eq ds) in Edt. rewrite Edt in CdtB. exact CdtB. }
    split; [destruct HF7 as (_ & HRC7 & _); exact HRC7|].
    apply (frame_fix R7 regs 1%bv); [rewrite W1, P1; reflexivity|].
    apply (frame_fix R7 regs 2%bv); [rewrite W2, P2; reflexivity|].
    apply (frame_fix R7 regs 8%bv); [exact (Hcs 8%bv eq_refl)|]. apply (frame_fix R7 regs 9%bv); [exact (Hcs 9%bv eq_refl)|].
    apply (frame_fix R7 regs 18%bv); [exact (Hcs 18%bv eq_refl)|]. apply (frame_fix R7 regs 19%bv); [exact (Hcs 19%bv eq_refl)|].
    apply (frame_fix R7 regs 20%bv); [exact (Hcs 20%bv eq_refl)|]. apply (frame_fix R7 regs 21%bv); [exact (Hcs 21%bv eq_refl)|].
    apply (frame_fix R7 regs 22%bv); [exact (Hcs 22%bv eq_refl)|].
    unfold TFB_CLOB6u. intros r Hr. frw Hfr7 Hr. frw Hfr6 Hr. apply Hfr0. eapply reg_in_sub; [|exact Hr]; reflexivity.
  - (* [comment removed for export] *)
    rewrite (proj2 (Z.ltb_ge 0 _) Cl) in Hms0, HS, Hstrm. cbv iota beta in HS. cbn [andb] in Hstrm.
    assert (HDEC : match buf with Some _ => sto_ok PBL ds ds buf len last | None => stat_ok PBL ds last end).
    { destruct Hbcase as [[Eb En]|(off & Eb & En)].
      - rewrite (match_none buf _ _ Eb). rewrite (match_none buf _ _ Eb) in HS. exact (proj1 HS).
      - rewrite (match_some buf off _ _ Eb). rewrite (match_some buf off _ _ Eb) in HS. exact (proj1 HS). }
    assert (HTAIL : tail_ok PBL (match buf with
                                 | Some _ => tr_stored_block ds buf len last
                                 | None => compress_block (send_bits ds (Z.shiftl STATIC_TREES 1 + last) 3)
                                             static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl
                                 end) last).
    { destruct Hbcase as [[Eb En]|(off & Eb & En)].
      - rewrite (match_none buf _ _ Eb). rewrite (match_none buf _ _ Eb) in HS. exact (proj2 HS).
      - rewrite (match_some buf off _ _ Eb). rewrite (match_some buf off _ _ Eb) in HS. exact (proj2 HS). }
    destruct (lo_run R0 m1 HF0 HK0 HK30 HDEC) as (R6' & m6 & Hms6 & HF6 & HK6 & Hfr6).
    destruct (tail_run R6' regs m1 m6 _ HF6 HFR0 HK6 HTAIL) as (R7 & m7 & Hms7 & HF7 & W2 & W1 & Hcs & Hfr7).
    exists R7, m7. split.
    { eapply msteps_trans; [exact Hms0|]. eapply msteps_trans; [exact Hms6 | exact Hms7]. }
    split.
    { destruct HF7 as (HB7 & _). rewrite (tfb_eq_low ds buf len last Cl Hln). cbv zeta in HB7. cbv zeta. exact HB7. }
    split.
    { rewrite Hstrm. apply (STRM m1 m7 _ HF7). exact Cdt1. }
    split; [destruct HF7 as (_ & HRC7 & _); exact HRC7|].
    apply (frame_fix R7 regs 1%bv); [rewrite W1, P1; reflexivity|].
    apply (frame_fix R7 regs 2%bv); [rewrite W2, P2; reflexivity|].
    apply (frame_fix R7 regs 8%bv); [exact (Hcs 8%bv eq_refl)|]. apply (frame_fix R7 regs 9%bv); [exact (Hcs 9%bv eq_refl)|].
    apply (frame_fix R7 regs 18%bv); [exact (Hcs 18%bv eq_refl)|]. apply (frame_fix R7 regs 19%bv); [exact (Hcs 19%bv eq_refl)|].
    apply (frame_fix R7 regs 20%bv); [exact (Hcs 20%bv eq_refl)|]. apply (frame_fix R7 regs 21%bv); [exact (Hcs 21%bv eq_refl)|].
    apply (frame_fix R7 regs 22%bv); [exact (Hcs 22%bv eq_refl)|].
    unfold TFB_CLOB6u. intros r Hr. frw Hfr7 Hr. frw Hfr6 Hr. apply Hfr0. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

End Walk.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Theorem tr_flush_block_run6u_ok : tr_flush_block_run6u FBSAFE6u.
Proof using .
  unfold tr_flush_block_run6u.
  intros F mem0 mem S p PBL ds ra regs sp buf bufp len last MS MC HL HFS Hret HB HBI HRC [HS HX] Hlast Hlen Hcf Hsrc Hstrm HU
         P10 P11 P12 P13 P2 P1.
  assert (HPBL : 0 < PBL).
  { pose proof HB as (_ & _ & _ & _ & EPBL & _). rewrite <- EPBL. destruct HS as (_ & _ & H & _). exact H. }
  pose (HH := {| fbh_mset := MS; fbh_mcpy := MC; fbh_L := HL; fbh_FS := HFS; fbh_ret := Hret; fbh_br := HB; fbh_binv := HBI;
                 fbh_rod := HRC; fbh_last := Hlast; fbh_len := Hlen; fbh_fr := Hcf; fbh_src := Hsrc; fbh_strm := Hstrm; fbh_pbl := HPBL;
                 fbh_ub := HU |}
          : FBHu F mem0 mem S p PBL ds ra sp buf bufp len last).
  destruct (tr_flush_block_run F mem0 mem S p PBL ds ra sp buf bufp len last HH regs HS HX P10 P11 P12 P13 P2 P1)
    as (R & m' & Hms & HB' & Hc & HRC' & Hfr).
  exists R, m'. unfold A6U_TR_FLUSH_BLOCK. replace (zw AddrU.f__tr_flush_block) with ((waddr! AddrU.f__tr_flush_block) : word) by (apply bv_eq; reflexivity).
  split; [exact Hms|]. split; [exact HB'|]. split; [exact Hc|]. split; [exact HRC' | exact Hfr].
Qed.
End FXG.
