(*                   (zlib 1.4): the P twin of flush's 1.4             (                                ) on the dsl plain 1.4 image, by        's route:
   tablify value mode against a table of AddrP names with flush-1.4 values (                    every deflate function of the driver is
   placed in flush's 1.4 image by content) +                  (6 -> 6p names, s6_segs -> DPImg.psegs, DS6 ->           ). The statements and
   proofs are flush's 1.4 ones. *)
                                                  
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table                          md5                                  *)
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod BitsLib BuildTreeLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel ScanModel SendModel TreesTab CompressModel
  BuildTreeModel GenBitlenModel RefSendTree3 RefSendTree4 RefFlushBlk9 RefFlushBlk11.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import TreesRod6p Callee6p TreesApi6p FillWin6Dp CompressBlk6_1p CompressBlk6_4p BuildTree6_10p TrFlushBits6p TrStored6p TrInit6p SendTree6_1p SendTree6_5p TFB6_1p TFB6_2p TFB6_3p TFB6_4p TFB6_5p TFB6_6p TFB6_7p TFB6_8p TFB6_9p TFB6_10p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_TFB6_11p () := KReplay.lz_vm "#$HbI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!t6=Z00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!t=G1!t=,4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00!tV25Logic2or!s@:3and!s[;eq00K!x?D1!x?>Z!wr/!t%-4True01C!t'@4BvWfC!vS[4D17b3D6P7TFB6_1p2FI!ssnKRC9!ssZ2E17BitsLib2BR!tba2DP5DPImg5psegs!uWe:TreesRod6pAtrees_rod_clear6p!ui_6MemRel9!s7$_out!wSm3GFB!tif6mappedC56Stdlib6ZArith6BinInt1Z3subC!|R8notK!~]C2!|r:x00I8!u2Z6CatSim6msteps00C!so[8PropExec4mks!w`f6Segs6p7s6p_rom!tffgetr!xR_:SymEx2Expr2zw!#7S;4bool00!t8_9!t8%Tac6reg_in!y1<4list!#5x3!sF31K!t{A2!#47f3BRH!{_<2le!#82?1!|A=add!tm_8DSLayout8dsl_SIZE!t9=pow!t9h=p_pending_buf!#3^e;sub_franges!wrg6BR_out!uch;dsl_scalars!swh:dsl_array!#:'\!#@~29TreeM!s0$tree_len!t{i9dsl!x[$A!w^g8BR_cells!yJf4cell!~W<3na!#3>>!sE$1C!#EEw:ds!|,'!t/y9ds_bi!}1$!t-x;!t-%valid!wof5!x`%!tyk6ZIface7arr_get!uyy>!x2,!#59b7!}Q$em9!~Q%_fcK!u%x7!~W$id!{=n!#3\+4toff!s~v5tsizeC!v/~fc!x'odl!tz~_dl!y1~_id02!t-~_id03!#?b;>pow_pos_nonneg!#B#=tI!#Rm<0!s^<:pow!t&&I4!sJ&9micromega:ZM!s1';!s_%!ur$!#U+3!#E/20K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!#It>!uq$1!vX<8B!uJ&C!yI@CZ!sT$Checker_sound!#ZR72eq!#KRC1!t:A=!t:0C!yw<4find!#Sq78eq_ind_r!#4Xx?ds_dyn_l!#4`%!t4~yn_d!t4~te=ds_bl_!t2c!#[`1Api6p9TFB_FRAME!s}p:call_fram!#P~,5Lists7ListDef6Forall01I!#CA^!#TP$8sidecond!#UF`!st+c_denot!#V:h3mkEC!#IW;app!#WIiNoVal!#ane!#_r'tfF!uxjF0'!w^f9scs!w_o=!z@%_of_rev!#6$73and01!t=_!#]D-edK!spi4e!#:9$!sto3!stp1!wii7pins_ok!#>t<prod00I!u2o0K!t<A1C!#5%93nth!#B+E8!sJF5!#?:H3!sqF!#@sE7!t<I!tc7!#F1:2!syD5Psatz06!sOK2!tLN!#Bq6!#Fq+3!sD@1!vrF6!vrE4!y<,7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&e!#K,;;le_preorder!|J<:comparison!{Z>!sL/2!#5`jvv!~~i8vb_goals!u[<3nat00!#Bvk;LmatchModel8pb_range!#F@~!#F@&fc!#E2~!#E2$!t2n8TreesTab>bl_!zE$_bound!yWj3vf!#9Xi8f!yX&!sujrg!zO&!#@~d6region!#trj;symex!#O}$C<!sxZ!#DT'8!#DT$1p3FXG4Walk2aC!#FHkDirsK!#D`fym!$/t%!#K,f6sentry!#?U`!ti5!#Kzf3run!y=j!uZ$!ti%!#K};6length!$6W=N00!$22@;bv_unsigned!sPA5bv_eq!vCf7regs_ok!sqf6s_reg!#3;i7changed!stjsr_pi!#vV`!u\&5sr_!#pja!vM&inv!w?i4s_pc!snf9mem!#P[d!vF+_log!#_R9x!#JO-!#^?1tra!woh6s!#sk$!yWh:!$-k$_sub!#8vv3LPC!#F7;8eqb_spec!#CW;7reflect!#k'=3eqb!#\eB2!#9Ue!#\e+1K!$Ds?5Instr;branch_!sX$2!sXT!#K^F7!#nS75False00".
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* [comment removed for export] *)
End FXG.
Local Opaque length_code_a dist_code_a extra_lbits_a base_length_a extra_dbits_a base_dist_a
             static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl bl_order_a extra_blbits_a.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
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
Local Abbreviation VB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.TFB6_1p.VB.
Local Abbreviation FBv := TFB6_1p.FBv.
Local Abbreviation KPN := TFB6_1p.KPN.
Local Abbreviation KR3 := (TFB6_8p.KR3 S bufp len).
Local Abbreviation ZR := (TFB6_10p.ZR S sp bufp len last).
Local Abbreviation call_tsb := (TFB6_1p.call_tsb F mem0 mem S p PBL ds ra sp buf bufp len last HH).
Local Abbreviation call_ib := (TFB6_1p.call_ib F mem0 mem S p PBL ds ra sp buf bufp len last HH).
Local Abbreviation call_cb := (TFB6_1p.call_cb F mem0 mem S p PBL ds ra sp buf bufp len last HH).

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
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.TFB6_11p.FXG.Walk.VB in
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
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.TFB6_11p.FXG.Walk.VB in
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
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.TFB6_11p.FXG.Walk.VB in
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

Definition aC : cfg := CFG FBv [] [EVar 50%nat] [AddrP.f__tr_stored_block; AddrP.f_init_block; AddrP.f_compress_block; (addr! (AddrP.f__tr_flush_block + 0x8d8)); (addr! (AddrP.f__tr_flush_block + 0x94c))] [].

(* [comment removed for export] *)
Definition LPC : word := if last =? 0 then ((waddr! (AddrP.f__tr_flush_block + 0x94c)) : word) else ((waddr! (AddrP.f__tr_flush_block + 0x8d8)) : word).

Lemma cells_prefix : forall m P st w n n' f, cells DPImg.psegs m P st w n f -> n' <= n -> cells DPImg.psegs m P st w n' f.
Proof using . intros m P st w n n' f H Hn i Hi. apply H. lia. Qed.

Local Ltac frc a b := let r := fresh "r" in let Hr := fresh "Hr" in intros r Hr;
  rewrite (a r) by (eapply reg_in_sub; [|exact Hr]; reflexivity); apply b; eapply reg_in_sub; [|exact Hr]; reflexivity.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma stb1_blk : forall regs m1 m X mb slb olb0,
  FI m1 m X -> ZR regs mb slb olb0 -> 0 <= bufp < 2 ^ 64 -> 0 <= mb <= 18 -> 0 <= slb < 2 ^ 61 -> 0 <= olb0 < 2 ^ 61 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f__tr_flush_block + 0x4fc)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f__tr_stored_block) : word) m s6p_rom)
    /\ KR R /\ getr R 10 = zw S /\ getr R 11 = zw bufp /\ getr R 12 = zw len /\ getr R 13 = zw last /\ getr R 1 = zw (addr! (AddrP.f__tr_flush_block + 0x510))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL Hlast Hlen Hsp.
  intros regs m1 m X mb slb olb0 HF (HK & (P18 & P19 & P20) & P10 & P11 & P13) Hbufp Hmb Hslb Holb. open_fi HF. kd HK.
  run aC 12%nat NoDirs NoReads
      (KPN ++ [(18, EVar 38); (19, EVar 39); (20, EAdd (EVar 32) (ELit 2047)); (10, EVar 43); (11, EVar 45); (13, EVar 46)])
      [S; PB; 0; 0; 0; last; len; bufp; SP; 0; 0; mb; 0; slb; olb0] X.
  exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. regs_of HR Hfr.
Qed.

(* [comment removed for export] *)
Lemma ibg_blk : forall (pc : word) (ra' : Z) regs m1 m X,
  (pc = ((waddr! (AddrP.f__tr_flush_block + 0x510)) : word) /\ ra' = (addr! (AddrP.f__tr_flush_block + 0x518))) \/ (pc = ((waddr! (AddrP.f__tr_flush_block + 0x640)) : word) /\ ra' = (addr! (AddrP.f__tr_flush_block + 0x648))) \/ (pc = ((waddr! (AddrP.f__tr_flush_block + 0x8cc)) : word) /\ ra' = (addr! (AddrP.f__tr_flush_block + 0x8d4))) ->
  FI m1 m X -> KR regs ->
  exists R,
    msteps DPImg.psegs (mkst regs pc m s6p_rom) (mkst R ((waddr! AddrP.f_init_block) : word) m s6p_rom)
    /\ KR R /\ getr R 10 = zw S /\ getr R 1 = zw ra'
    /\ (forall r : reg, reg_in r [1; 10]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL Hlast Hsp.
  ltac2:(KReplay.run1z (kr_t_TFB6_11p ()) [] "#+p0p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;g002YQ!sz$3ES1<!sq$!si&=O1S1>Q1:O2S1?Q!s[$3jS1@Q10Q11Q15!sN%AO1S1BpB1!tu$CQ1Cg004Lg0062S1Dg006LS1Eg006gS1FQ1:f5g007AS1GQ19g007dS1H!u?'<Q!tU&!s+/!s5/!s%%!uW$IO1S1JO1S1KO1S1L!t_%MO1!s$%S1N!s1'!s5%Og008BS1Pg008^S1QQ19Q1OO2dO3Q1:eO3Q1FQ1;f4Q!t_0!s+%!ss2RO3O2Q1DQ1EQ!uM&Q!uH$Q!uC3!u12!tn&S1S!sw/O1S1TQ1PQ!td&T!tdG!s/%!sn4U!ti%!tf=!vn22!s>1K!sv3V!s51W!tu-W!tuA!sz+!si2XO3O2O2O2g009AS1Yp,1Fp,4mem0p,3memp,1Sp,1pp,3PBLp,2spf3f2f1O:g00:NS1Z!sI%2spp,4lastf5O4f1Q!ssJ5f4f3O:Q!zY$;[S1[g00<bS1\!vG:!x2/<!vY4<!|G+]!ua/!s9%^!s95_!t47!s/%^O1S1`!sW3a!te:!sO4b!uu0!uo/f5f4O;!uh%=oS1cf5O1!s5%?NS1dg00@[!vJ6O4S1ef6f5O3!sT%AiS1f!}}$C3S1gQ1g!sN$!tp$8O1S1hO2S1i!xw4!}g$j!t{+2S1k!yC7!v`$S1l!uJ,m!yz$g00CPS1n!z#$B!xI%f0O1g00CiS1oQ!#4;$pO3O1S1qQ!sP'f7f1O1Q!s?%!#4X$i201xpB1120!zG+DKS1rQ1?!s%$Eg00DeS1sQ1\g00EnS1tp,2fxf9f;f7g00G5S1uO5Q!s>'0!|u7!|r/!s+5J!x&1!s$1S1vQ1PO3S1wf7Q1uO!wE%Q!{_60O4S1x!~P+g00HFS1y!ta&>!ta'=O1S1zO1!s}&{!ul$IMS1|p,1SO1O3S1}!sl+Q!sg23!s_+~O2S20Q1|f:O1O3Q10Q1>O1S21Q1Fg00JWS22g00K7S23f0g00LDS24Q21Q1~Q!s/&{g00LdS25Q21O1O3O3S26!t`$MDS27O3S28!tW,2f1O2S29Q1yf;f1O2O3!x7'11r!x7$1!x7%O2i221RpB0122O2f0Q1[Q1\Q1_Q1aQ!|+?7f6!|+$Q1cf8!|#$Q1dQ1ef9f8!wA&ff8Q1kQ!zN&Q!yz/:!yz4!yu/!s}&9!s}/:f9!s}+9!s};;!s}>Q!zm-Q!zh$!zK+=f?f;Q!z^3w!s:&!tE&!yH%!x`-!xC%>!xC$21Q!wG+!w>%?!w>/!w91!w4/cf;!u\/=f<!u\+<!u\;>!u\@!sq'>f=!sq+=!sq;?!sq<!vM>AfCf?!vM6?!vMFB!vM:C!vMI!uP$@f?!uP+@!uP;B!uP>!s`$A!s`;C!s`:!v0>EfGfC!v06C!v0FF!v0:G!v0IffC!u?;F!u?:p,3HLbg00Md!~>%!~7/O4!to$Eg00NlS2:g00OHS2;p,1SO2S2<Q!s:%fS2=p,1Sg00PCS2>O2S2?g00QQS2@!#6B&!#={$2A!s6$!#>K1!sB&BO1S2C!s2%DO1S2EO2S2FO2O2S2G!tZ%Q2:Q2;g00QnS2Hp,1pO1O2S2I!s?$=Q!s:'!u8&2S2JQ2FO2S2KO2S2L!sl$D!sS$?!sS+O2!s7$J!uO%O2S2M!um%SAS2Np,1FQ!uX%!#:B,z!#9e%2S2O!s=$5O1S2P!xO%!s[;!#:w1!s2+=O1S2Q!up%RO1S2!#Eq%S2T!#:v'2S2UQ2A!t/A<Q!sX1V!sB$4O1S2WO3!s]+!vC1!#E%%S2XO2S2YO2S2Z!{H>JfLfH!{H6H!{HFK!{H:L!{HH2GQ2Z!uu$LQ2Y!tq>NfPfL!tq6L!tqFO!tq:P!tqI!th%EQ2MQ2X!tq>RfTfP!tq6P!tqFS!tq:T!tqIMQ2Xg00TP!#=uHRfQfJO<!{x%U[S2!#>U/fR!sU'fQO8!sK%VlS2\Q1\!sB%fQO4!s>%X<S2]fQ!#Gb&YYS2^!sM'p!sM&Q1d!tY-fR!#8,'!sr$Q2>!s7,!{-4Q1:!#5I'!sg'0!#5N'S2_!#5g+T!#?\?!s$'!x7$!ue1S!ue+R!ue$Q!u`%!s=$fR!u9%2]fR!#=a$!uV%!sV'!uV6S!uE+S!uV3S!uV8!u;/U!u;F!zA>WfYfU!zA6U!zAFX!zA:Y!zAI!vr1U!vr+T!vr/V!vr$U!vr+U!vr/V!sV$U!vr7V!va+V!vr3V!vrDX!vrH!tq'W!tq$V!tq+V!tq/W!tq$V!tq7W!t`+W!tq3W!tqDY!tqD!xc>[f]fY!xc6Y!xcF\!xc:]!xcI!vP$Y!vP$X!vP+Y!vP/Z!vP$Y!vP7Z!v?+Z!vP3Z!vPD\!vPF!t\$Z!t\/[!t\$Z!t\7[!tK+[!t\3[!t\D]!t\B!x+>_faf]!x+6]!x+F`!x+:a!x+I]f\!v;/^!v;$]!v;7^!v&+^!v;3^!v;D`!v;D!tP'_!tP$^!tP7_!t?+_!tP3_!tPDa!#QGA!wc<cfefa!wc6a!wcFd!wc:e!wcI!v/$a!v/$`!v/7b!uv+b!v/3b!v/Dd!#TPD!t;0c!t&+c!t;3c!t;De!#TfXgfife!wB6e!wBFh!wB:i!#Q?I!ur/e!ua+f!ur3f!urDh!#T|Bffg!s|3g!s|Di!#U/Vkfmfi!vn6i!vnFl!vn:m!#Q}Ji!u[3j!u[Dl!#U:Bk!siDm!#UCTofqfm!vD6m!vDFp!vD:q!vDKm!uHDp!uH:g00Zh!#IsHofnfg!#Is&\5S2`Q1\foQ2Og00]=S2aQ!s%7g00]\S2b!#Q{$cO1S2dO1S2eO1S2fO1S2gO1S2hO1S2ig00^;S2jfnO1O5Q1EQ!t4+!#R>+6!#R/$kQ2i!un+!sS2UQ2cg00_\S2l!sr6VQ2eg00a<S2m!sE%g00b^S2n!sG&!s|&!#f3'2aQ2b!v|'g00cgS2oQ1;g00e?S2p!sk$2O7O!#:9-!t<$pQ2O!tw$jfo!tV1pQ!u9=p!u9%Q2l!s\6VQ2eQ2m!s@&!u&%p!u&BQ!t}$Q2p!s\$!tx+!{7>tfvfr!{76r!{7Fu!{7:v!#:aH!u_$r!vW,q!uy1s!vW>s!vW,r!s@4!vW'r!vW-s!vWLr!vW1!s~'t!t\>t!t\,s!s@4!t\'s!t\-t!t\Ls!t\,!x3>xfzfv!x36v!x3Fy!x3:z!x3Nv!v;>w!v;,v!s@4!v;'v!v;-w!v;Lv!v;/!s|'x!t>,w!t>1x!t>,w!t>-x!t>Lw!t>'!wQ>|f~fz!wQ6z!wQF}!wQ:~!wQNz!uu,y!uu1{!uu,z!uu-{!uuLz!uu,!sz'|!sz,{!sz-|!szL{!sz%!vo=p+01Ap+01Cf~!vu6~!vuEp+01!#n89!s~%!v{M~!ue,}!ue,p+01@!uhL~!uh%g00fdS2q!sf&Ap,1S!so$g00h2S2rfVO6!t-,AQ!#k8'iRS2sQ2r!#;e$tQ2W!#;L$jjS2u!s>$Q!#:S&lCS2v!tm&r!uJ$7g00maS2w!s~&B!tF'AQ2rfW!tA/BQ2=Q2tQ2AO2!t3%Q!t-3noS2x!sd'!t-%Q!t%+C!t%'Bg010MS2yfX!t-/C!t-$!#>-$2sQ2y!#k]$!t<1y!t<'Q!t7%BQ2y!t7'!vZ'D!t7'Cg011mS2zfY!t7/D!t4/!{'$S2{!t2-z!t2,v!tg&z!uC3E!t2'DQ2zfZ!t,/E!u>${!u03z!u02D!s|+g013MS2|Q2AQ2EO2g0145S2}Q2;!sk$S2~!#o[$!sD$Q!s?&FO2!zb+000!sH'AO2S30g014QS31g014mS32!t%%f1O3pB0000i232Ha!{6$3Q30Q31!sf'!s}/123Q!te%1HQ17O1S33O2Q!t]+!s4%!t]%@Q2A!s7$S34!th2!t-%!tS%33!tS,!tM6!sb0123Q1Pi246__sat1pB2124i25!s6%2!s6$5i26!s6%3!s6$6i27!s6%4!s6$7S35Q31!w>$5g015QS36O1g016=S37Q!s3']S38Q1;f1O2S39g017;S3:Q1;!sE$7YS3;g018=S3<!s;'8hS3=g019GS3>Q3>g019gS3?g01:GS3@!{z$1;2S3A!s1&US3BQ1;Q1!vF$Cg01<8S3D!s9$H!#rl,lO1S3E!#r`%3FO2O3g01<[S3GQ!ss$!s+'CQ!sd02Q!s\,HO2O3!sE&!y+%IO3O4g01=BS3J!z5$=bQ!uE&Q3?O2S3Kg01>Df0f2g01?6S3LQ2!s1$PS3MO2S3NQ1F!s9%@0f0f2O2Q3MO3dg01@\!t9$;f1O3O4S3Oi284__ff!wN$8i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!y,$;!uL$F!sx$=f0Q3FO2!~~%f0Q3H!~w&O3!y=$;f0p,1SO1i2<7__arith!sz$<i2=;liafast_de!tF%=!s~+!~c$3FO2S3P!#4',!t,+S3Q!w?$A;S3R!w6$Q!s_$!~H'Hf0!~?&1H!$3e,!s%+5O1S3!$>b/S3T!#6'&1AYS3Up+01G!#8P$i2>1z!us$>f4Q3Pf0!#3\-GQ3P!t;&!sj'Q!se%F!#;y%!{N-!{<$Q!{D&Q39Q!{0&Q3;!x_,=Q!zt$Q3?Q!zj$!yj:!$64-L!u<'!$?;%S3W!y|%!zUD!sW+X!sW%!zJ$Q3JO7Q3KQ3O!y:%!y-%!x}%!xu9W!xu/X!xu:!xj%!x[8WO2S3Y!x[/!sk'S3ZO3Q!xV&Z!xV0J!xV5!$$4$O1S3[!x?+C?S3!sV$I!wX%!x:&5Q3Y!x:1IQ3Y!x:'!se&Q!s`%H!x:~!x:%!$Ay1<Q1zO1S3!$Aq,S3!$Ak%S3_!xLJ!sW+`!xLa_!xL/`!xLU_O2S3a!xL/!sk'S3b!xL,b!xL0L!xL0KO1S3c!xB+DeS3dp+01K!xB3a!xB1KQ3a!xB'!se&Q!s`%J!s`&,3HspQ1EQ2:g01FIS3e!$Cj$2S3fQ2:!$CO$2FO2S3gO2S3hp,4HPBL!#<Q$!#[%%2p,3Hcfg01G`!#ZS$!$H5&!#[S1!su%3eO7Q1EQ3h!tH$!$++$!$Dc&3eO2S3iQ3eO3S3jQ1EQ1f!sw%Q!s=+k!s=$!$/W&3iO2!tz'p!$/S&3l!sG'J!sG0!#Of+!sL$mO2S3nO2S3oO2S3p!#I[@Sp+01Up+01Q!#I^4!s=,!#IaCT!#Ia<U!#IaG3hQ3!w~$3jQ3o!u'AWp+01Y!t&$!u'9U!u'IX!u'=!#|NH!tz&EQ3kQ3n!u'A[p+01]!t&$!u'9Y!u'I\!u'=!#xnH!tz&EQ3lQ3m!u'A_p+01a!t&$!u'9]!u'I`!u'=!#umH!tz&!t#'!sa&!$I4%2P!$I/$3qO2Q!$Ic+!sU;1H!$Nh$3r!s]&s!s]&4last!s`B3]O1S3t!s`&u!s`$!$977!#8K&2!$We23vO2O1S3w!tpA2Q!$9`%3x!t;&y!t;%3YO1S3zO3!v&9A!sT&{!sT%1iO1S3|!$93&!x]Acp+01e!su&!x]7a!x]Id!x]=!#vgEp+01[!uS0cQ!xIBdQ!x3EdQ!wu$!w>7dQ!v{$!vs4dQ!ve$!v]/!s_1e!tFFe!tF=e!tF:e!tF1!w{Agp+01i!s]%!w{8e!w{Ih!w{=!#wHI!u8-g!v7Fh!v7=h!v7:h!v73!s]1i!sx=i!sx:i!sx/!w/Akp+01m!s[%!w/8i!w/Il!w/=m!w/Tk!ui=l!ui:l!ui1!s[1m!s[:m!s[,!vDAop+021!sY%!vD8m!vDH20!vD<21!vDTo!uL920!uL/!$ia+p+023!$^,&O!#6O%}!sb&;p+022Q!$j?4!s\0T!s\&~!s\2!$i20!sY0W!sY%40!sY2X!~dF23p+025!v<$!w=8!s=&!w=D4!w==5!#7aHm!uT04Q!vW13!vW+!sK-5!sK24!sK$!ugA!ub$7!sy&!ug73!ugI6!ug=7!ugES41!z%'!sX$!u?%3RQ1:Q3}!z#$!uK'8!uKF9f2!sm%!uH8!s=%S42!uKD:!uK=;!uK5S43!x74!sE$i2?2pc!s:$?!u?,7!u?%!#OM$1!s+%!uK@Q3}!uL-!u5Bf1O1O3S44Q!td5i2@3ra'!s5$@g01I8S45g01IYS46g01JgS47!#P9$25g01L3S48!tI$g01M=Q1;Q24Q1;!#O/$4!s6$!#mW&!s5&;!s/;!#:g%!sN<1iQ25Q1;O1O3!s$3S49g01MZS4:O3S4;g01NgS4<p!}#%g01P5S4=O4S4>O3O2g01Q?S4?!uA'Q4>Q25Q46O1O4S4@eQ4@g01RLS4AQ46Q!uk+6Q!uf%8Q4;Q!t-%5O1Q!t%%BO3!sl'f0O4Q!t-+6Q4B!t-/CeQ4Cg01S`S4D!wb&!yS%9Q3qO2S4E!#Bj<29Q3sO2S4F!#><0S4G!sP6uO2S4HQ3wO3S4I!sG6yO2S4JQ3zO3S4K!sG6{O2S4LQ3|O3S4MQ31O2S4NO2S4OO2S4PO2fEQ4DQ4GQ4PfA!s1$IQ4Of=!s1$KQ4Nf9!s1$MQ31f8Q1PO4!s$'!t>,!ui$g01T;S4Q!w+&9!w+,6!w++Rg01UES4SQ!$1&9!s%UiO1S4TO1S4UO1S4VO1S4WO1S4XO1S4YO1S4ZO1S4[O1S4\O1S4]O1S4^O1S4_O1S4`O1S4aO1S4bO1S4cO1S4dO1S4eO1S4fO1S4gO1S4hO1S4!t<$jO1S4kO1S4lO2!xT1!xG$Q4QQ4RQ!u\5!s[%mO1S4nO1S4oO1S4pO1S4qO1S4r!st4H!st+g01VSS4sQ4lg01WaS4tQ3vO!x?$u!s^4J!tT-sQ4lQ4tQ3W!sT%v!sT4L!u&9!tc%wO1S4xO1S4yO1S4z!sd&3!#8<'O2S4{eQ4{eg01XoS4|Q4R!xp%24g01Z=S4}!#]a$Z]S4~O2S50g01[kS51Q1;Q4~Q2PQ4lO4Q24Q50Q!s=+3rQ4r!s=6tQ4u!s=6xQ4v!s=52AQ4zO4Q25Q50!#4/-S52O3S53eQ53Q4DQ1EQ2<Q2}!#Qe4!s%~!s%j8!#SN0!#ST%54!s=7!sI15!sIC!s$AS56O1S57O2S58O2S59!yo$EQ2IQ2}!#98+!sH%:O2S5;!sH'!#x=$;O2S5<!#wk%!sM%=O2S5>!sM&!sB+1HQ3SO1S5?O2S5@O2S5A!sJ654O1S5BO2S5CO2S5D!t=/!#6r&2S5E!xY$!#:V%AO2S5FO2S5G!sy75O1S5HO2S5IO2S5J!sJ612Q56!v0%KO2S5LO2S5M!ua01iO2S5NQ2}Q1i!ua&OO2S5P!sM/g01\KS5!#rF$bQ4:Q2;O4S5RO2S5SQ2}Q5R!#YD6j!w]1TO2S5UO2S5V!tS0!t#&!$+8$!t+,WO2S5X!t+$WQ!sc%YO2S5Z!sc7c!s^,[O2S5\!s^$[!td$JO1S5]O2S5^O2S5_!sf7d!sf,`O2S5a!sf$`Q!vX%bO2S5c!s^7e!s^,dO2S5e!s^$d!s^&fO2S5g!s^7f!s^,hO2S5i!s^$h!s^&jO2S5k!s^7g!s^,lO2S5m!s^$l!s^&nO2S5o!s^7h!s^,pO2S5q!s^$p!s^&rO2S5s!s^7i!s^,!za$u!s^$t!s^&vO2S5w!s^64T!s^,xO2S5y!s^$x!s^&zO2S5{!s^7U!s^,|O2S5}!s^$|!s^&~O2S60!s^7V!s^+61O2S62Q2}Q61!s^%63O2S64!s^7W!s^,5O2S66!s^$5!s^&7O2S68!s^7X!s^,9O2S6:!s^$9!s^&;O2S6<!s^7Y!s^,=O2S6>!s^$=!s^&?O2S6@!s^7Z!s^,AO2S6B!s^$A!s^&CO2S6D!s^7[!s^,EO2S6F!s^$E!s^&GO2S6H!#Bc$6IO2S6JO2S6!sB$LO2S6MO2S6NO2S6OO2S6PO2S6QO2S6RO2S6SO2S6TO2S6UO2S6VO2S6WO2S6XO2S6YO2S6ZO2S6[O2S6\O2S6]O2S6^O2S6_O2S6`O2S6aQ4DQ2<Q58!#x0$p-0!z9$!#x3;g01\gS6b!#x86g01]KS6c!#xT8!#xk?!$+C$!x%$dg01]oS6eQ3C!#wZ%S6fg01^VS6g!sk7f3O6S6hO7Q1oQ3>O1Q6fO8!#x7@i2A4__p!$'b$AS6i!up&!x2'f0O2f!$|4&;f1!$1|/;!s+$AS6jf!$4U$!${[;!$z^$R!#;m36kO2!#vX$6lp!$6w%aO3!#y@/!wWIQ!wR9Q!wM:6h!#}=O6kO2S6mO3Q6eg01_:!sD$IQ11Q2DO1O3S6n!wk&!wE-!t0ACg01_]S6o!t2&5!~H$p!xZ+q!x&C!wz'r!wz+f!$6m$=f0Q!vx+O2Q2}f!#?Q$!x&7sf0Q2<!wC:O4Q4DQ5;Q6`!|0$IQ5:!$%:%6iQ!xf%K!#z~++01]!x+:!s%%!tu$!s%'24Q36g01`Dg01a0S6t!#G6$aYS6u!sG$eO2Q!s<$Q!s7&cO2!s1'bO2O3O3g01bBO2S6v!sv%Q6v!y<'O3O3Q!$8X+bnS6w!sr$!s+$!$8d$2O2f4!s2&3O2O4f1!sF%g01cL!x&$!sF+4O2O4O4!z0Bg01cj!~YV!z/%B!uR$!uG$xQ6mO3S6y!z2%dNS6z!sJ,1]O2S6{!$'x&mO2S6|!$'d,!t:?6{Q6eQ6x!zp5!|S:!stAdQ6o!td'4O2S6}!tT'!s}B!}R;!#5486O6!uMHn!uML!tNQ7!tNC!#3:'6}O3!tY~?f8!v%Dy!tN<qO8!s$'!#8iBB4__x!#_0$Bi2C4__x3!s4$Ci2D4__x4!s4$D!#47$i2E4__p!sV%Ei2F4__p!sV%FS6~!~b9!$,u%=f3!#4`$1gf2!{4$O2Q2:f2!}K$!$Eb%f!#qu$f6Q2:f4!#53&1Ef8!sj'f4!#5K+1Ef:!s>&7!#5d25!#5d0!s+;!#5|&B!s+$C!s+$D!#66$!s+$E!s+$FS70f0Q2<Q!%9a$1m!$2\&71p!%Ju+!$P'$!#6$%fLf\f]p!$'e&aO<!#6t5>Q6_!s/$<Q5=g01e1S72!~~$:g01e_!s1+fTO3S73!#BB$74Q3Lg01g9g01g_O2S75O4S76!sq$AQ6^!sz'@Q74Q!sC%7!s:$DQ6]!sC'C!sC,8!s:$GQ6\!s/$EQ5F!#8R2:!#PA&1!$Rr$O2!s7&p,5Hlast!#=j~!#=jKCQ6e!$;%,!tv$!#=LSQ6oQ3I!s]'!#=9G!#=60f0!tL-!#=3%2A!#=36f0Q5E!vg@O4S79!w\$JQ6[!x&'I!x&,:!s:$MQ6Z!sC'L!sC,;!s:$PQ6Y!s/$NQ5O!w`y!#4Z@|Q!#Fc-Q!#F@/!#9pCeQ!#;\%!$@K'hO2O3S7<!wiPS7=!#Fx/1m!#Fx0Q1gf1!t&$S7>!#B#77?f0Q3!$<o$f]!{V~!{VR!#EoS7<Q6oQ!#E_'!{IZ!#6k'Q7>!#ER9f0Q3f!#5t&Hsp!vR1S7@!#5^%VQ6X!s/$SQ5UQ!#5Y&Q73Q5RO!{2%!sE$ZQ6W!s/$XQ5Y!sN1W!sN/_Q6V!s/$\Q5^!sN1[!sN/cQ6U!s/$aQ5b!sN1`!sN/gQ6T!s/$eQ5f!sN1d!sN/kQ6S!s/$iQ5j!sN1h!sN/oQ6R!s/$mQ5n!sN1l!sN/sQ6Q!s/$qQ5r!sN1p!sN/wQ6P!s/$uQ5v!sN1t!sN/{Q6O!s/$yQ5z!sN1x!sN-60Q6N!sN$}Q5~!sN1|!sN/4Q6M!s/$2Q63!sN061!sN/8Q6L!s/$6Q67!sN15!sN/<Q6K!s/$:Q6;!sN19!sN/@Q6J!s/$>Q6?!sN1=!sN/DQ6I!s/$BQ6C!sN1A!sN/HQ31!s/$FQ6G!sN1E!sN'!#r`-!s$;S7A!s;5!#Y#-g01hES7B!#s2%:!#s2+7!#s2&7CQ4kO2S7D!|k&D!|k$!$%S%!#Yo&7BQ7CQ4mO2S7!$b8%7E!sO>nO2S7F!sO&F!sO>oO2S7G!sO&GQ5?!sO;pO2S7H!sO&HQ5B!sO;qO2S7I!sO&I!$O~$!sO8wO2S7J!sO&JQ5H!sO;xO2S7K!sO&KQ5K!sO;yO2S7L!sO&L!ul=2aQ4yO1S7MO2S7N!sW&NQ5T!sW=7MO1S7OO2S7P!sW&P!sWAOO1S7QO2S7R!sW&RQ5]!sW>QO1S7SO2S7T!sW&T!uc=2aQ7SO1S7UO2S7V!sW&V!sWAUO1S7WO2S7X!sW&X!sWAWO1S7YO2S7Z!sW&Z!sWAYO1S7[O2S7\!sW&\!sWA[O1S7]O2S7^!sW&^!sWA]O1S7_O2S7`!sW&`!sWA_O1S7aO2S7b!sW&b!sWAaO1S7cO2S7d!sW&d!sWAcO1S7eO2S7f!sW&f!sWAeO1S7gO2S7h!sW&h!sWAgO1S7iO2S7j!sW&j!sWAiO1S7kO2S7l!sW&l!sWAkO1S7mO2S7n!sW&n!sW'!#{J-!s$MS7oeQ7oeg01iOS7p!t7$4Q4}g01j^S7qQ1;O2S7rQ51Q!s4$Q4kQ57O4S7sQ24Q!s@0m!s@&t!s@4n!s@&u!s@4oQ5?O4S7v!s@4pQ5BO4S7w!s@4qQ2AO4S7x!s@4wQ5HO4S7y!s@4xQ5KO4S7z!s@4y!tj&{!s@37MQ5TO4S7|!s@4O!s@&}!s@4QQ5]O4S7~!s@4S!tP%80!s@4U!s@&1!s@4W!s@&2!s@4Y!s@&3!s@4[!s@&4!s@4]!s@&5!s@4_!s@&6!s@4a!s@&7!s@4c!s@&8!s@4e!s@&9!s@4g!s@&:!s@4i!s@&;!s@4k!s@&<!s@4m!s@&=Q25Q7rO1S8>!$7:4!s$ES8?O2S8@eQ8@Q4!#L>$!}3'!#>H$9Q2bf0O3S8A!}/%8A!#<L%S8!#WN$!#tJ$!s_7!#z|$!sd%C!sd&C!sd+!#X$$0S8E!sg<c!sb%!#>h%8F!sb+G!sb'H!sb<d!sb%!#>%%8I!sb+J!sb'K!sb<e!sb%!#=B%8L!sb+M!sb'N!sb<f!sb%O!sb&O!#<C%S8P!sb'Q!#t'$8RO2S8SO2S8TO2S8UO2!#g-$k=S8Vg01l[S8W!s|$!vc$2Q8BepB0120Q4DQ8EQ8UQ1;Q8V!$qv$!sM,D!sM/HQ8T!sM'\!sM0G!sM/KQ8S!sM%g01nAS8X!sR0J!sR/NQ8R!sy'd!sM0M!sM/Q!$n9$g01oeS8Yf0O1Q8P!sH'!#F@0!vm2g021FS8Z!#Ep%<!#Ep+9!#Ep&8[!zX+!#=b%8\!wn&!zU98ZQ8[!zS1]!s_&]!s_G!zK&!#>F%8^!sZG!zC&_!sZ&_!sZG!z;&!#>}%8`!sZG!z3&a!sZ&a!z3&!sZ&!#;h0S8beQ8beg022QS8c!w&&;!w&,8!w&+d!#4$22bQ5BO!#6_3!$-G&!sB8c!s=9d!s=9e!s=9fQ5]O4Q!#5=0S8eO2S8feQ8fQ1Pg023`S8g!$Cz%:!v9$5Q4}g024oS8hQ22O2O1S8iO4S8jeQ8jg026;S8kp,2fxQ1\g027MS8lQ2ig028dS8mQ25Q1@Q4~O1O1S8nQ52Q8?Q8ip+02=Q49Q4:!vX&:!vX$Q1O!$J-%;Q1ug02:1S8oQ4tQ1vO1S8pQ24Q4~Q4S!vT%!s4&tQ1R!s4,z!sK-d!s=,SQ2e!s40f!s40g!s40h!s4,l!s/'r!s84SQ4V!s]/4W!s40X!s40Y!s40Z!s40[!s40\!s40]!s40^!s40_!s4,u!s/'v!sF-b!sT0c!s40!v904!v904!v904!v904h!s40i!s40jO1!yN$~!$LW6!s$MS8q!s,%rQ25g02;@S8sO1Q7MQ!{D%!#Dw'!#Df'!#DU'!#DD'!#D3'!#Cz'!#Ci'!#CX'!#CG'!#C6'!#B}'!#Bl'!#B['!#BJ'!#B9'!#B$'!#Ao'!#A^'!#AM'!#A<'!#A''!#@r'!#@a'!#@P'!#@?'8=!s/&!#3F/K!#3F=K!#3F8K!#3F8K!#3F8K!#3F8!s=7g!s=9h!s=9i!s=84T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=9_!s=9`!s=9a!s=9!y+94!xh94!xh94!xh94!xh94!xh94!xh94!xh:j!s=%!#HKX!s$cS8tQ25Q8h!#4]%}Q8hQ8h!#;$$u!sA2!s%&~Q1;O2Q7qO2Q4~!sQ%vO9S8w!$Xl&Q3L!#;x$<LS8xQ37!$Y&$2S8yQ51Q!s9,Q!sZ,O4S8zO2Q1FQ8yg02=[S8{Q1\Q8lQ2iQ3MQ8mQ8ng02>bS8|Q1O!#<2$g02@4!vg$9O2S8}Q8iO5!s{+8Q8zO3dQ3Ng02@TS8~Q1!&%|%0!%b,$!$RZ$0f2O1f1f!$g{'g02A2S90f3f2O2Q!s/$1O2O3S9!%b[%!sN%Q90!&E+$!s/%0O2!sh&0f3O1!sA$!$a{%S92Q91!sB&4O1!t$$!sB&g02A\f2!tO%f0n20010!s#$12!s-%0i2G2b!$$7$Gi2H2b!$:^$Hi2I1n!s1$IS93Q!uW49!#CH$!#L\$H!s+$IS94f0Q19Q3}Q1|Q1OO1S95Q3LQ1;Q1O!wL%!uR$!sK%!uT$Q19Q95O2O3dO4i2J1HpB212Jf4!&SX$f0OL!$ch-g02B@S9!$_R&>!#DJ+;!#DJ&97g02CKS98Q8wO1S99!wG%EQ2!vG$22Q!&Ip$2DUS9:g02EcQ52g02G1O2S9;Q99O2O2Q27O3S9<!$Wm%!$fC'@!$fC4!tg%H:S9=!#Ci%<Q97Q8wO4!$ei4>!#Ba%<!$h73|Q4QQ!u5$IDS9>!u5&?O2O1g02JLS9@Q97!sb$g02KYS9A!sJ&BO!$k8&!#Gq$!x%$2O!$nv0!vT+?!vT,<!vT+CQ!vG0!un5A!un8Q!ui+=Q9C!ui:?!ui&=!ui:CQ!u\%Q9@Q9C!ss&!uJ9!$ie@@!t7&>!$l38>!$nUDQ1RO1S9DO3S9E!$l48B!}j'F!v&/!#L4&!wA'f0!w=3A!w=,>!w=+G!w=C!%Yd%S9H!w@<?Q9G!w@:A!v/&?!w@:G!w@/G!ss&!w@3!u<0B!u<,?!u<+IQ99f1!u<51y!#58$S9J!uE&D!s5%K!y_>@Q9I!uE:B!uE&@!uE11!uE'I!uE/I!ss&!uE1!yWAD!t/&B!yW9B!yW:!yA;F!ud%L!${wC!v}+D!v},A!v}+MQ99f3!v}86!t0%N!t?&G!}[BC!t5&E!t5,B!t5+O!w<:E!v3&!&N214!w<'O!w</O!sP%!w<4!u047!u0%P!u0&H!s5%Q!u3>D!u3&F!u3,C!u3+R!u3:F!u3&D!u315!u3'R!u3/R!sP%!u30!yGAH!t,&F!yG9F!yGRJ!u|%S!yGD!vk29!s^%TQ!sa3!v_0G!v_&I!v_,F!v_+U!v_:I!uX&G!uX18!v_'U!v_/U!sP%!v_2!tQ-H!tQ&J!tQ,G!tQ+V!tQ:J!tQ&!&M%19!tQ'V!tQ/V!sP%!tQ-!x0AL!t'&J!x09J!x0RN!}85!~N7!v-'J!v-&L!v-,I!v-+W!v-:M!u%&K!u%1<!$pw&!sx$M!sx,J!sx+X!vH/X!sj%!vH0!t93N!t9&!&O=$S9Y!t<+=Q1|!#[~$9Z!sH,O3S9[f0!#dz&!su$!s[3!tq+N!tq,K!tq+\Q8p!tq+!vB$LQ25Q8s!$s]$!tv:!#]o&M!v11>Q!tk%!s=%!w]'ef0O1Q9[Q93Q!#F4&1wQ9Z!#F+&v!#F+11w!#F++Z!#F+%!#F#$S9]!}<'!%2h$v!&t0,v!&t0$9ZO3S9^!%,q%9Z!sT$!u73Q!u7&O!w/&_!u:+@f0!s?,O3i2K1b!v~$Kf1Q1wf0O6!su5P!su&N!v-1?!{<&!s=%O3g02LbS9`!|->R!sp&P!|-9P!|-R!&SGCf!#rO$!yP%!u|-!t>&O!t>/!&n,4@O4S9aQ!#C['1yf@Q1{O2S9b!%%o,S9c!sJ3~O2S9dQ!#D%$e!u301yfB!#6_$f!u<&S!u<5S9gO2S9hO2S9i!~C$4DQ9aQ9iQ!%'P,f@!%'M$9j!t\0k!t\23sO2S9l!%'M19m!sM3uO2S9n!%'J$9o!sD3yO2S9p!%'G$9q!sA0!v0$r!%'A$9!t;$tO2S9!sv$v!zh&!ua%Q!%I7%!%5e$:f0!u/-!zE%S9wf]Q9jf8Q3qQ3L!#My$Q3qQ26!xH%S9xO6!v-$mQ9u!t,3s!t,5!uj+!t0'yfYQ9lf8Q3s!t0-s!t0-z!t0&oQ9t!t03u!t013w!t#,{fUQ9nf8Q3u!t#-u!t#-|!t#&qQ9s!t#3y!t#2z!t#,}fQQ9pf8Q3y!t#-y!t#-~O6!sv3{!sv2|!sv+:0fPQ9rf8Q3{!sv-{!sv,:1O6!#te'9ae!u'$cQ9hg02M<S:!t$$!{l$!#7$+Q!#7$+N!#7$&:3g02MZS:4Q8r!|J$O2O1!xd+f<Q1{O1S:!#U2$:!x},2S:6O6Q9c!uL'!s?&Q9wQ:6!z='!s;'!y\,eQ1yfA!t8$f0O6S:7i2L1ApB212L!u<$eQ9gQ!u7&d!u7&:3Q!tp&~!tp&9Df<Q1~O1S:8!tj&9DO2S:9O6Q9e!#6~&D!w$/9D!w$'Q:9!tq&9D!s=$!te'~O2S::f0O6!t`&!~y$f:f1g02Ndf1Q26Q26Q3Nf0O5O2i2M2Hr!s{$M!s+$1S:;!#yH+i2N3Hms!sr$N!#9;$i2O4__rc!s4$O!sZ$Ni2P4Hinv!s4$Pf1f0O2n211100001012!#Zj%!sF$Ji2Q3Hf!tC%Q!sSER2H!&y|$R!sRC!#7:%!sL&0!sL-!#\3$i2S1e!u-$Si2T4Hsok!s4$Ti2U3Hfb!s3$Ui2V3Hv!s3%Vi2W5Hpin!uy%Wi2X4Hsc!%i+$Xi2Y4Hsc0!s4$Yp+028!w@%!t[$!s51!u2+0!u29!#]H$!%I[04Q!%IM03!%IM64Q!%I?03!%I?,!su15!su24!su75!su24!su&Q!%EW$!sP-6!su25!su77!sK26!sK$!#Fc@7p+029!sy&!#=]65!#=]9!{x%!%Es'8O!%Es;9!#FwDS:<f!%H@,9!u?%!%H@%~!}M'!uK$:!uKF;!%H@$9!uH9!s=%S:=!uKD<!uK==!#=~5:>!uN5?!sH'!%H=09!u<%!%H=%U!s+$!uH@Q3~!uI-!u2744Q!tO'S:@!tR,!s-$@Q45!%E'/7Q4!%Nq$!%D_'7Q4R!#j=,:AeS:BQ:AQ!%Ee18Q7C!%EK:8Q7C!sj/CeS:DQ:CQ!%EI1;!#@z$:!%EI>;!#@z$:!%EI2:G!sP6uO2S:!%EI%:I!sG6yO2S:!%EI%:K!sG6{O2S:!%EI%:!%EI%:NO2S:OO2S:PO2fGQ4DQ:GQ:Pf!uH$:IQ:Of?!s1$KQ:Nf;!s1$MQ31f:!%EI9!ui$Q4QQ8dQ!%Be4:F!sD-!%B53:H!sD-!%As3:J!sD-!%Ac3:L!sD-!%AC7:QeQ:QeQ4|Q8d!v3%52O3S:ReS:SQ:!$Y$$9Q!%'Q3!$hs'!%#H+cO!$`+5Q6rQ!${S1!sN2!$Xu%!${SM_!t79~Q!$mH,!$m;=Nf^f_p!%oz&c!$m;<!$lK-!$l:-!$l%-!$gN-!$g=-!$g+<Q7=Q!$c\/!uE37@O4Q!$W{BQ7BQ8[!$W\$:!$Q`%:T!$St98[!$W\$:U!sO&U!sO>nO2S:!$R%%:V!sO>oO2S:W!sO&W!$W\98[!$W\$:!$RJ%:XQ!$W\88[!$W\$:Y!sO&Y!$W\98[!$W\$:!$Rk%:Z!$W\98[!$W\$:[!sO&[Q!$N;88[!$W\$:!$<P%:\!ul=7MO2S:!$<@%:]!$V{98[Q7OO2S:!$<5%:^!sO>QO2S:!$<&%:_!$WD98[Q7SO2S:!$;w%:`!uC=7UO2S:!$;l%:a!sO>WO2S:!$T?%:b!sO>YO2S:c!sO&c!sO>[O2S:!$T`%:d!sO>]O2S:e!sO&e!sO>_O2S:!$U%%:f!sO>aO2S:g!sO&g!sO>cO2S:!$UJ%:h!sO>eO2S:i!sO&i!sO>gO2S:!$Uk%:j!sO>iO2S:k!sO&k!sO>!~6$!$V4%:l!sO>!~6$m!sO&mQ!$V+`:neQ:neQ7pQ8[Q8?O2S:oeS:pQ:oQ!$MO7;!$Eu&:q!tR&q!$Je&:!'F+$!$MO9;!$Ez/:s!sd&s!sd+t!sd%S:u!sg<!$F&$:v!sb&v!sb+w!sb'x!sb<!$F2$:y!sb&y!sb+z!sb'{!sb<!$F:$:|!sb&|!sb+}!sb'~!sb<!$FB$;0!sb%;0!$MO&;1!sb&;!x+%S;3O2S;4O2S;5O2S;6O2Q!$KT$!$ME$;!$KT%:r!$KT,:uQ;6Q!$ME-!sM+t!sM/xQ;5Q!$ME-!sM+w!sM/{Q;4!tC'X!sM0z!sM/~Q;3Q!$M@-!sM+}!sM-!uO$!sM$!$M;$;1!$M;GQ8ZQ97!y}';7!vW&7!$JOB97!yx0;8!s_&8!s_G!yp%;9!sZ&9!sZG!yh%;:!sZ&:!sZG!y`%;;!sZ&;!sZG!yX&<!sZ&<!$Lt?;=eQ;=eQ!$Lo'=!#[&+!$I=$O4Q8eO2S;>eS;?Q;>Q1PQ!$J|'!$-9$iO4S;@eS;AQ;@Q!$Je+!$5P%8mQ!$JN1?!$JN/!$,-$Q1T!#L?%=Q1uQ8oQ!$JA=UO1Q!$E/%;B!#l`&Q7MQ!$8\,!$8L,8vO9S;C!$8+-!$7o3;!#Kl-;DO!$7o%Q!$7j6Q8|Q1T!uI'!$7X3;D!$7X$!#mI-3~Q1|Q1TO1S;E!#mQ&TO!$4W1~!#mQ';E!#mQ/!$4R:!#~K+@!x$,=!#`+&;FQ98Q;CO1S;G!$4H7Q9:Q9;Q;GO2O!$44%;HQ!$-+0Q!#w:->Q;FQ;C!#sp6@!x-&!$/w4|Q4QQ;FQ9>!t[&I!#qk&;F!sX%9A!s@&JO!$3dH9GQ!uI0;HQ!$-tB!u+9A!u+&!$-t<!t|,!$-t&!tt:!#T^@B!t7&@!#W%8!s=%S;K!#W%?!{a$S;LO3S;M!#W,2!$/P2S;N!~H'!ve'f!$303C!yN,@!yN+O!v{4!#X:1E!$30%;P!w:<AQ;O!w::C!v%&A!y@:O!w:-;O!ss&!w:3!xw'MQ;G!$2n,!tz+9JQ9!vF$Q!tq<B!sd$!tq8D!tq&!$1S1!$2\'M!y,/M!sP%!tq2!x}AF!t/&D!x}9!s=%S;R!x}5!xg6!$/01S;S!xg696Q9RQ;G!$2<,!vK,!$23&I!xG'T!vT<E!yP&G!yP,D!yP+U!vn:G!ue&E!ue1!$26&;U!xa/U!sP%!vn4!u&2PQ9SO3S;V!ty<F!ty&H!ty,E!ty+W!ty:H!ty&!$0u1!$1|&;W!ty/W!sP%!ty0!xgAJ!t,&H!xg9!s=%S;X!xgG!wz%Lf1O2S;Y!xs3Z!xs6!v_0TQ;YO3S;[!v_<I!v_&K!v_,H!v_+\!v_:K!uX&I!uX1!$1|&;\!v_/!t5&!v_2!tQ-JQ9!wp;L!t7&!$0]1!$1b'!wp/9!wp$J!t7/!wnAN!t'&L!wn9!$-c%;]!wnM!'Vq5S;^!}`7!ur'LQ9!w';O!tm&!$-C1!$1N0O!w},L!w}+_!wE/_!sj%!v40!t93P!t9&!$+7$S;`!t<+=!$/Y%!s@'aO3S;b!$1I1!sV0!tl/P!tl,M!tl+c!$1I,;c!t'%!$1I0S;d!tt7Q!tt&O!v/1!$1L&!$/R%;eO!$1O/;bQ9]Q!$0?BS!t&&!&X4$S;f!t,+!$0?%!s?'g!#xp&!$0==R!ss&!$/K1?!$/K/S;hO3Q!$0;?!#GV&R!z_9!s=%S;i!z_MV!z_7j!z_1!$0A-!u~/!tD&!v#'k!tD%!$0,$!$/g-9dQ!#@M$l!tR0!$/T'!&[M5S;mO2S;nO2S;o!$/T,;o!s/$kQ!$,\1S!$,\$9wf_Q9jQ!$+~<S!$+~$9yf[Q9lQ!$+E<S!$+E$9{fWQ9nQ!$'m<S!$'m$9}fSQ9pQ!$'=3S!$'=$:0fRQ9rQ!$&e2S;p!s~$cQ;nQ!$&c7S!|B,P!|B+qQ:4Q;B!$&^4Q:5Q!$&F&:7pB!$%[&;lQ;m!$%[2!sm,!$%[&;LQ!$%T';LO2S;rO6Q;l!uI&;!$'Y$F!$%T$;L!$%T';r!xD&;L!s=$eQ!$%J/!$$p-!s9$!$$i%!s+$!$$a%!s+$P!$#XGQ!sLH!$$Lc!tl$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Yp+02:!$#p0:!$#pR!#~#/!#~Q05!#~Q&!sK/7!sK26!sK$Q!#|32!sK$!x+%40Q!#|31!sW$!#z<<X!#z<+XQ!#z<D40p!#z<1!#yy5!#yE$!#x_$!#sX$!#b+$!#Vi$!#VOaW!tR&!#VOEX!#VO,s!#VOJt!#VO@t!#VO-u!#VODW!#VO<u!#VO44!#Ou$WO1S;v!#VO&W!#VO140!#VO+v!#VOK!#V5%tO1S;w!#V5?wO!#V5+x!#V5Dt!#V58!wl%!#V5@!t[$y!#V56!s@$zO!#V5L!uI/;x!#V5D!u+8A!u+&!#V5=y!#V53!tt9!#V5B!t7%!#V5%!#UvCXO1S;{O3S;|Q!#UV@;O!v&4!#T}C!v&8C!tq&!#T}=y!#T}3!v&3Q!#T}+w!#T}-xQ!#ToC!tc8D!tc&!#To=y!#To3!tc1!#ToB!t/%!#To%!#TX7|Q!#T8>w!#T8-xQ!#Sy?;U!u^:G!tU&!#S_=y!#S_3!u^3!tQ+!#SQ>;W!tQ:H!tQ&!#S7=y!#S73!tQ/!#S7B!t,%!#S7%!#Rx7|Q!#RL;xQ!#R>?;\!uL:K!tE&!#Q|=y!#Q|3!uL1!#Q|3!t78L!t7&!#Q|=y!#Q|3!t7,!#Q|B!t'%!#Q|%!#Qe7|Q!#Q<F!u28O!t,&!#Q<9;_!vC/!#Pz&!u2/!sw3P!sw&!#P`&}Q!#Pc$~!#Pc2}Q!#Om:!sg%!#Om%!#OV3~!#OVH!sk%!#L<%<0Q!#O@I!s]%!#O@%!#O%F!sW%!#O%%!#Nj7|Q!#NA><0Q!#N&@{O3S<1Q;mO2S<2O2S<3!#MY,<3Q!#K9'<2!#K92!#J0%s!#JwL!t8$!#Jw9s!#Jw,{!#Jw,{O2S<4O6Q<1!#Jw&{!#Jw/{!#Jw'<4!#Jw&{!s=$!#Jw~!#Jw~!#Jw~!#Jw?!tt-2!s/$!s'$!sFCi2Z2K!z;%Zi2[3K2!s3%[!tACi2\3K2!%'o$\!vFCi2]2K9!s2$]!vL7!sR1^2K8!s2$^!sR=i2_3HfP!sM$_i2`3HfS!s3$`!sZ+!u/<a3_H!u/%a!sSEb3_H!s3%b!sSEc2_H!s2$c!sR=i2d4Hcf'!xf$di2e5HPBL!s5%ei2f4Hsp!s4%fi2g3BLd!s3$g!{V%i2h3TD!s9%h!s9'i3T!sL&i!s9%!sX%i2j3BL!$Ue$j!sX-ii2k3T!s?&ki2l3Cp!$g1$li2m5C594!uH%m!uhEn5C593!ze%n!xIEo3C1!sS%o!sSEp3C!tW&p!xw?q1a!u@$qi2r3_H!z~%ri2s2M!y6%s!t9Et2M!yU%t!sRC!s+$a!sLHb!sLHc!tlEu3Ha!$Z3$u!sSEv3Hs!&qg$v!sS'!}M7212q!tN%i2w2H!&8C$w!t,Ex4HPB!&q6$x!sTEy3HS!sS%y!x1?z3H!{h&zi2{3HG!$\E${i2|2MF!s2$|!t;E}3HAG!s3$}!sSE~3HRC!s3$~!sSD302HBpB0130!vq=i313HF!u<$31i322HK!sY$2i332H!u;$33i345Hcase!s5$4i351X!s1$5i361m!s1$6i372m1!s2$7i384regs!s4$!#5l$@!s+$?o").
Qed.

(* [comment removed for export] *)
Lemma lt_blk : forall (pc : word) regs m1 m X,
  (pc = ((waddr! (AddrP.f__tr_flush_block + 0x518)) : word) \/ pc = ((waddr! (AddrP.f__tr_flush_block + 0x648)) : word) \/ pc = ((waddr! (AddrP.f__tr_flush_block + 0x8d4)) : word)) ->
  FI m1 m X -> KR regs ->
  exists R,
    msteps DPImg.psegs (mkst regs pc m s6p_rom) (mkst R LPC m s6p_rom)
    /\ KR R /\ (forall r : reg, reg_in r ([] : list reg) = false -> getr R r = getr regs r).
Proof using HLb HPBL Hlast Hsp.
  ltac2:(KReplay.run1z (kr_t_TFB6_11p ()) [] "#,DKp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002YQ!sr$3ES1;!si$!sa&<O1S1=Q1:O2S1>Q!sS$3jS1?Q10Q11Q15!sN%@O1S1ApB1!tm$BQ1Bg004Lg0062S1Cg006gS1DQ1:f4g007AS1EQ19g007dS1F!u/';!s+';!s5-!s>2;Q!uG%GO1S1HO1S1IO1S1J!tW%KO1!s$5S1Lg008BS1Mg008^S1NQ19Q1LO2dO3Q1:eO3Q1CQ!to&Q!tj$Q!te3!tP/;Q!t8;OQ1MQ!t-&O!t-0!t':!t$2!s;2I!t$,P!t5/Q!s1,R!t@-R!t@-O2O2g009AS1Sp,1Fp,4mem0p,3memp,!s;$pp,3PBLp,2spf3f2f1O:g00:NS1T!sI%2spp,4lastf5O4f1Q!ssJ5f4f3!ss$6LS1Ug00;[S1Vg00<bS1W!uw1;!s+1!s%2!sM/!zV&XO!w?4Y!s95Z!t47!s/%YO1S1[!sW3\!te:!sO4]!uz0!ut/f5f4O;Q!uh$=oS1^f5O1!s5%?NS1_g00@[!vO6O4S1`f6f5O3!sT%AiS1af5g00C3S1bQ1b!sN$!tp$!}t$cO2S1d!y`4!{~$e!t{+2S1f!z+7!v`$S1g!uJ,h!yO$g00CPS1i!zn$A!xN%f0O1g00CiS1jQ!~J%kO3O1S1lQ!sP'f7f1O1Q!s?%!~g%i201xpB1120O2!zL&DKS1mQ1>!s%$Ug00DeS1nQ1Wg00EnS1op,2fxf9f:f7g00G5S1pO5Q!s>'0g02P5S1qf7Q1pO!vK%Q!zj60O4S1rQ10Q1=O1S1sQ1Dg00JWS1tg00K7S1uf0g00LdS1vQ1sO1S1w!tq$MDS1xO3S1y!}j%g00HFS1z!|+$2S1{Q1zf;f1O2O3!u_'11r!u_$1O2O2i221RpB0122O2f0Q1VQ1WQ1ZQ1\Q!yP?7f6!yP$Q1^f8!yK$Q1_Q1`f9f8!u_&af8Q1fQ!wr&Q!wF/:!wF4!wA/!s}&9!s}/:f9!s}+9!s};;!s}>Q!x9-Q!x4$!wo+=f>f;Q!x&1Q1q!s:&!tE&rQ1sQ!w,'Q!vw%?!vw/!vr,!vm/^f;!u=/=f<!u=+<!u=;>!u=@!sq'>f=!sq+=!sq;?!sq<!v->AfBf?!v-6?!v-CC!v-E!u1$@f?!u1+@!u1;B!u1>!s`$A!s`;C!s`:!ui>EfFfC!ui6C!uiCG!uiEafC!tx;F!tx:p,3HLbg00Md!}9%!}2/O4!t\$Ug00NlS1|g00OHS1}p,1SO2S1~Q!s:%fS2!}l$g00PCS21O2S22g00QQS23!#6e&!#:B$24!s6$!#:j1!sB&5O1S26!s2%7O1S28O2S29O2O2S2:!tZ%Q1|Q1}g00QnS2;p,1pO!t>$<Q1|Q20Q!s:'!u8&2S2=Q29O2S2>O2S2?!si$C!sS$2!sS+O2!s7$=!uO%O2S2@!um%SAS2Ap,1FQ!uX%!#9&0<O1S2B!#9I'2C!sE$!u<$D!x8%!sc>2!#=_0!s2%!sx$E!ux%FO1S2G!#9~%2H!#:Z,2IQ24!t/A;Q!sX1J!sB$4O1S2KO3!s]+!vK13!#5l$S2!vV$MO2S2N!{1>JfKfH!{16H!{1CL!{1D2:Q2N!uV$?Q2M!tR>NfOfL!tR6L!tRCP!tRE!tI%UQ2@Q2L!tR>RfSfP!tR6P!tRCT!tRE@Q2Lg00TP!#;sHRfQfJO<!z{%U[S2O!s^/fR!sU'fQO8!sK%VlS2PQ1W!sB%fQ!~R$g00X<S2QfQ!#C+&YYS2R!sM'p!sM&Q1_!tY-fR!#6i'!sr$Q21!s7,!z%4!u|$!#B-'!sg%0!#4Q'S2S!#4j+T!#=Z?!s$'!wp$!ue1S!ue+R!ue$Q!u`%!s=$fR!u9%2QfR!#;~$!uV%!sV'!uV6S!uE+S!uV3S!uV8!u;/U!u;F!yz>WfXfU!yz6U!yzCY!yzE!vS1U!vS+T!vS/V!vS$U!vS+U!vS/V!sV$U!vS7V!vB+V!vS3V!vSDX!vSH!tq'W!tq$V!tq+V!tq/W!tq$V!tq7W!t`+W!tq3W!tqDY!tqD!xD>[f\fY!xD6Y!xDC]!xDE!v1$Y!v1$X!v1+Y!v1/Z!v1$Y!v17Z!ux+Z!v13Z!v1D\!v1F!t\$Z!t\/[!t\$Z!t\7[!tK+[!t\3[!t\D]!t\B!we>_f`f]!we6]!weCa!weEQf\!ut/^!ut$]!ut7^!uc+^!ut3^!utD`!utD!tP'_!tP$^!tP7_!t?+_!tP3_!tPDa!#N@A!wD<cfdfa!wD6a!wDCe!wDE!uh$a!uh$`!uh7b!uW+b!uh3b!uhDd!#Q&D!t;0c!t&+c!t;3c!t;De!#Q@Xgfhfe!v{6e!v{Ci!#N8E!uS/e!uB+f!uS3f!uSDh!#QVBafg!s|3g!s|Di!#QaVkflfi!vO6i!vOCm!#NvFi!u<3j!u<Dl!#QlBk!siDm!#QuTofpfm!u}6m!u}Cq!u}Gm!u%Dp!u%:g00Zh!#GJHofnfg!#GJ&\5S2TQ1WfoQ2Cg00]=S2UQ!s%7g00]\S2V!#NM$WO1S2XO1S2YO1S2ZO1S2[O1S2\O1S2]g00^;S2^fnO1O5Q1UQ!t4+!#Nh+6!#NY$_Q2]!un+!sS2IQ2Wg00_\S2`!sr6JQ2Yg00a<S2a!sE%g00b^S2b!sG&!s|&!t=$3O1!u@$V!v|'g00cgS2cg002;S2dg00e?S2e!sp$2O7!#8r/!tA$pQ2C!t|$^fo!t[1pQ!u>=p!u>%Q2`!s\6JQ2YQ2a!s@&!u/%p!u/BQ2cQ2dQ2e!s\$!tx+!zu>tfufr!zu6r!zuCv!#9BD!u@$r!v8,q!uZ1s!v8>s!v8,r!s@4!v8'r!v8-s!v8Lr!v81!s~'t!t\>t!t\,s!s@4!t\'s!t\-t!t\Ls!t\,!wl>xfyfv!wl6v!wlCz!wlJv!ut>w!ut,v!s@4!ut'v!ut-w!utLv!ut/!s|'x!t>,w!t>1x!t>,w!t>-x!t>Lw!t>'!w2>|f}fz!w26z!w2C~!w2Jz!uV,y!uV1{!uV,z!uV-{!uVLz!uV,!sz'|!sz,{!sz-|!szL{!sz%!vP=p+01Ap+01Bf~!vV6~!vVBp+01C!vYJ~!uC,}!uC,p+01@!uFL~!uF%g00fdS2f!sf&Ap,1S!so$g00h2S2gfVO6!t-,AQ!#fH'iRS2hQ2g!#:C$iQ2K!#:&$jjS2j!s>$!t;%g00lCS2k!tm&gO2!tF&maS2l!s~&B!tF'AQ2gfW!tA/BQ20Q2iQ24O2!t3%Q!t-3noS2m!sd'!t-%Q!t%+C!t%'Bg010MS2nfX!t-/C!t-$!#<d$2hQ2nO1O2!t<3n!t<'Q!t7%BQ2n!t7'!vZ'D!t7'Cg011mS2ofY!t7/D!t4/o!vU%p!t2-o!t2,k!tg&o!uC3E!t2'DQ2ofZ!t,/E!u>$p!u03o!u02D!s|+g013MS2qQ24Q28O2g0145S2rQ1}!sk$S2s!#jk$!sD$Q!s?&9O2!z^+000!sH'!sV$tg014QS2ug014mS2v!t%%f1O3pB0000i232Ha!{6$3Q2tQ2u!sf'!s}/!sC$!te$1FQ17O1S2wO2Q!t],w!t],3!t1$wO2S2x!th2!t-%!tS&w!tS,!tM7x!tM21Mi246__sat1pB2124i25!s6%2!s6$5i26!s6%3!s6$6i27!s6%4!s6$7S2y!tM$dQ1vg015QS2zO1g016=S2{Q!s3']S2|Q2df!x|$}g017;S2~Q2d!sE$7YS30g018=S31!s;'8hS32g019GS33Q33g019gS34g01:GS35!{z$1;2S36!s1&US37!tX$3O2S38g01<8S39!s9$F!#mt,gO1S3:!#mh%3;O2O3g01<[S3<Q!ss$!s+'8Q!sd02Q!s\,=O2O3!sE&!y+$3>O3O4g01=BS3?!z5$=bQ!uE&Q3!sI$@g01>Df0f2g01?6S3AQ1tg01?PS3BO2S3!$3+$tg01@0f0f2O2Q3BO3dg01@\!tX$}f1O3O4S3Di284__ff!wN$8i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!y,$;!sr$D!u3$0f0Q3;O2!~~%f0Q3=!~w&O3!y=$;f!~-$O1i2<7__arith!sz$<i2=;liafast_de!tF%=!s~+!~c$3;O2S3E!#4',!t,+S3F!w?$A;S3G!w6$F!s_$!~H'Hf0!~?&1F!$0=,!s%+5O1S3!#r<+!w]$I!#6'&1AYS3Jp+01G!#8P$i2>1z!us$>f4Q3Ef0!#3\-GQ3E!t;&!sj'Q!se%F!#;W%!{N-!{<$Q!{D&Q2}Q!{0&Q30!x_,2Q!zt$Q34Q!zj$!yj:!$4K-J!u<'!$8L%S3L!y|%!zUD!sW+M!sW%!zJ$Q3?O7Q3@Q3D!y:%!y-%!x}%!xu9L!xu/M!xu:!xj%!x[8LO2S3N!x[/!sk'S3OO3Q!xV&O!xV0J!xV5!#{D$O1S3P!x?+C?S3Qp+01I!wX%!x:&5Q3N!x:1IQ3N!x:'!se&Q!s`%H!x:~!x:%!$9P1;Q2BO1S3R!zb/S!s/'T!xLJ!sW+U!xLaT!xL/U!xLUTO2S3V!xL/!sk'S3W!xL,W!xL0L!xL0IO1S3X!xB+DeS3Yp+01K!xB3V!xB1KQ3V!xB'!se&Q!s`%J!s`&,3HspQ1UQ1|g01FIS3Z!$;A$2S3[Q1|!$:~$29O2S3\O2S3]p,4HPBL!#<Q$!#Y_%2p,3Hcfg01G`!#Y1$!$?i&!#Z11!su%3ZO7Q1UQ3]Q1!$#k'!$<:&3ZO2S3^Q3ZO3S3_!tj$a!sw%Q!s=+`!s=$!$&g&3^O2!tz'p!$&c&3a!sG'=!sG0!#N}+!sL$bO2S3cO2S3dO2S3e!#I9@Sp+01Tp+01Q!#I<4!s=,!#I?@U!#I?C3]Q3e!v@$_Q3d!taA!xW$X!s~$!ta9U!taF!#x6D!tX&UQ3`Q3c!taA[p+01\!s~$!ta9Y!taF!#tSD!tX&UQ3aQ3b!taA_p+01`!s~$!ta9]!taF!#qOD!tX&U!s`'!s]%Q1EQ1=Q2DQ1MO3S3fO2g00IMS3g!#3D$!tE&!sZ61F!$Dl$3h!sb&iO2Q3g!$B1%!s`B3RO1S3j!s`&k!s`$!$2l7!#6x&!$2O&!#6t+lO2O1S3m!tpA2Q!$3=%3n!t;&o!t;%3NO1S3pO3!v/94!sT&q!sT%1dO1S3r!$2h&!x@Acp+01d!su&!x@7a!x@F!#rKAp+01[!u10cQ3f!wH&!x#9dQ!wiEdQ!wS%m!sA8!vY$!vQ3dQ!vC%!v;-!s_1e!tFFe!tF=e!tF:e!tF1!wYAgp+01h!s]%!wY8e!wYF!#s%E!tn-g!umFh!um=h!um:h!um3!s]1i!sx=i!sx:i!sx/!veAkp+01l!s[%!ve8i!veFm!vePk!uG=l!uG:l!uG1!s[1m!s[:m!s[,!uzAop+020!sY%!uz8m!uzE21!uzPo!u&920!u&,g02QM!z$&Q1}O2g02QoS3sQ1DQ2d!s@-3S3tg02RR!sT/S3uO2Q3uQ1tQ3sQ3t!uz@26p+027p+024!uz4tQ1:f2!$]O6!#OX1P!#7x0!#7L$v!#6v%w!$_=6!$]]+3x!sN&yn010!s#$20000!ta,!wFA8!wFB1!uy$!$`r%!uh$!t^'L!tG&zO3S3{!sJ9O!sJ&|!wv'!sD0R!sD&}O3O2S3~!w1A!w+$8p+025!uN$S40!w4-3w!s@,!uhA9!uh7S41!#9I/21!t~,7Q!uZ$42Q3GQ1:Q3z!sv$!tz?9f1!s`%!tw%3!tw4!s@'4!tzA;!tz95!tz,i2?2pc!s4$?g02RoS46g01IYS47g01JgS48!#K0$25g01L3S49!tO$g01M=!#eT$LDS4:!|&$1SQ!s0$!#hS+!s5%1}!s/;!|J'!sN<!#QA$dO1O3!s$3S4;g01MZS4<O3S4=g01NgS4>p+024O1g01P5S4?O4S4@O3S4Ag02SPS4BQ1xg02T^S4Cg01UES4DQ!#}k9!s%d]O1S4EO1S4FO1S4GO1S4HO1S4IO1S4JO1S4KO1S4LO1S4MO1S4NO1S4OO1S4PO1S4QO1S4RO1S4SO1S4TO1S4UO1S4VO1S4WO1S4XO1S4YO1S4ZO1S4[O1S4\O1S4!tK$^O1S4_O1S4`O1S4aO1S4bg01WaS4cQ1}O1O4S4!w-$47O1f2!#5@$g01T;S4eQ4@Q4bO2Q!s1&!sY&2O3S4feQ!y5,!sD$dO4eg01I8S4gQ47Q4AO2S4hO6g01Q?S4i!sT0:!sI$!tI+O3S4jO4S4keQ4kg01RLS4l!sJ$!t4'6Q!z>%8Q4=Q!xY%5O1Q!xT%mO3S4nQ4jf0O4Q!t:+6Q4mQ!t#%oeQ4og01S`S4p!#8Q/9Q3fO2S4q!#D#<29Q3iO2S4r!#?s0S4s!sP6kO2S4tQ3!tc$u!sG6oO2S4vQ3pO3S4w!sG6qO2S4xQ3rO3S4yQ2uO2S4zO2S4{O2S4|O2fEQ4pQ4sQ4|fA!s1$uQ4{f=!s1$wQ4zf9!s1$yQ2uf8Q1MO4!s$'!t>,!ui$!xL$!vx$9!vx,6!vx+}Q4DQ!yj%~O2!v:1!v,$!sf$}!y?$S50!sG2t!sG+g01VSS51Q4~Q4cQ3lO1O2S52!sz4v!sz,!sT,L!sT%3!sT4x!tP-!~%-!{R$54O1S55O1S56O1S57!sd&2u!#H4$O2O2S58eQ58eg01XoS59Q4}!v%&:g01Z=S5:!{x%Z]S5;O2S5<g01[kS5=Q2dQ5;Q2DQ4~O4Q4:Q5<Q!s=+3hQ4b!s=6jQ52!s=6nQ53!s=524Q57O4Q1vQ5<!#5_-S5>O3S5?eS5@Q5?Q4!#[,$~Q2r!#Og4!s%~!s%j8!#@V4O1S5A!s=7!sI1B!sIC!s$AS5CO1S5DO2S5EO2S5F!vf$UQ2<Q2r!#:k+!sH%GO2S5H!sH&!#sE$1}O2S5I!#tB%!sM%JO2S5K!sM&!sB+1FQ3HO1S5LO2S5MO2S5N!sJ65AO1S5OO2S5PO2S5Q!t=/!#4%&2S5R!xY$!#<1$24O2S5SO2S5T!sy7BO1S5UO2S5VO2S5W!sJ612Q5C!v0%XO2S5YO2S5Z!ua1dO2S5[!sZ$d!ua&\O2S5]!sM/g01\KS5^Q2dQ2VQ4<Q1}O4S5_O2S5`Q2rQ5_!#WF6e!w]1aO2S5bO2S5c!tS0!t#&!$$g$!t+,!ti$e!t+$dQ!sc%fO2S5g!sc7W!s^,hO2S5i!s^$h!td$!wh$jO2S5kO2S5l!sf7X!sf,mO2S5n!sf$mQ!vX%oO2S5p!s^7Y!s^,qO2S5r!s^$q!s^&sO2S5t!s^7Z!s^,uO2S5v!s^$u!s^&wO2S5x!s^7[!s^,yO2S5z!s^$y!s^&{O2S5|!s^7\!s^,!{D$~!s^$}!s^%60O2S61!s^7]!s^+62O2S63Q2rQ62!s^&4O2S65!s^64E!s^,6O2S67!s^$6!s^&8O2S69!s^7F!s^,:O2S6;!s^$:!s^&<O2S6=!s^7G!s^,>O2S6?!s^$>!s^&@O2S6A!s^7H!s^,BO2S6C!s^$B!s^&DO2S6E!s^7I!s^,FO2S6G!s^$F!s^&HO2S6I!s^7J!s^,JO2S6K!s^$J!s^&LO2S6M!s^7K!s^,NO2S6O!s^$N!s^&PO2S6Q!s^7L!s^,RO2S6S!s^$R!s^&TO2S6U!#?r$6VO2S6WO2S6!sB$YO2S6ZO2S6[O2S6\O2S6]O2S6^O2S6_O2S6`O2S6aO2S6bO2S6cO2S6dO2S6eO2S6fO2S6gO2S6hO2S6iO2S6jO2S6kO2S6lO2S6mO2S6nQ4pQ1~Q5E!#t_$p-0Q!#tb?g01\gS6o!#tg6g01]KS6p!#u'8!#uB?!#t<$}O2S6qg01]oS6rQ38!#t1%S6sg01^VS6t!sk7f3O6S6uO7Q1jQ33O1Q6sO8!#tf@i2@4__p!$$9$@S6v!up'!x2&f0O2f!$ss%1}f1!$-S/;!s+$@S6wf0Q1|!$s:=!#wF$F!#;m36xO2!#s/$6yp!$3N%aO3!#uo/!wWIQ!wR9Q!wM:6u!#ylO6xO2S6zO3Q6rg01_:!sD$>Q11Q2!#K,$6{!wk&!wE-!t0A8g01_]S6|!t2&5!~H$}!xZ+~!x&C!wz&70!wz+f1!wM%f0Q!vx+O2Q2rf!#?Q$!x&671f0Q1~!wC:O4S72Q4pQ5HQ6mQ4pQ2<Q5G!#}l%6vQ!xi$2>!#wX++01]!sj1S73!x2+!s%%Q2d!s%,4:Q2zg01`DS74g01a0S7!$37%aYS7!wN$2YO2Q!s<$Q!s7&WO2!s1'VO2S77O3O3g01bBS78O2S79!t#%Q79!yK'O3O3Q!$5>+bnS7!x5$!s+%!$5J$2O2f4!s2&3O2S7;O4f1!sI%g01cLS7<!x?$!sL+4O2S7=O4O4!zHBg01cj!~qV!zG%7!tr$5O2S7>Q6zO3S7?!zJ%dNS7@!sJ,1XO2S7A!#3Q&hO2S7B!$$S,!t:?7AQ6rQ7>!{0+S7C!#3R+o!u3U6qQ6|!tg'!vH$D!{E'7E!t$C!}p;!#5R86O6!uSG!}]+S7F!#6#-!tQg7O6S7G!#3^I7DO3!t_2H!t_s8O6S7I!v5B?!tT2J!tT/~O8!s$'!#9>BA4__x!#a<$Ai2B4__x3!s4$Bi2C4__x4!s4$C!#4d$i2D4__p!sV%Di2E4__p!sV%ES7K!#318!$&y%0f3!#55$1bf2!{I$O2Q1|f2f!#q-$2rQ1}f!#q8$f6Q1|f4!#5`&1Uf8!sj'f4!#5x+1Uf:!s>&7!#6925!#690!s+;!#6Q&A!s+$B!s+$C!#6c$!s+$D!s+$ES7Lf0Q1~Q!%1u$1h!$/`&7Mp!%@J+!$M/$!#6R%fLf\f]p+01!s'$aO<!#7I0Q4pQ5KQ6l!s/$IQ5Jg01e1S7N!vS$|g01e_!s1+fTO3S7O!#Bo$7PQ3Ag01g9g01g_O2S7QO4S7R!sq$NQ6k!sz'MQ7PQ!sC%S!s:$QQ6j!sC'P!sC,T!s:$TQ6i!s/$RQ5S!#8|11|!#oE'!$Ov$O2S7U!s:&p,5Hlast!#>B~!#>BK8Q6r!$80,!ty$!#=|SQ6|Q3!#6Q'!#=iG!#=f0f0!tL-!#=c%24!#=c6f0Q5R!vg@O4S7V!w_$WQ6h!x,'V!x,,W!s:$ZQ6g!sC'Y!sC,X!s:$]Q6f!s/$[Q5\!w`y!#4`@BQ!#G;-Q!#Fp/!#:,CrQ!#;t%!$=R'cO2O3S7Y!wiPS7Z!#GP0h!#GP0Q1bf1!t&$S7[!#BW8\f0Q3\!%S'$]!{V~!{VR!#FGS7YQ6|Q!#F7'!{IZ!#6n'Q7[!#F&9f0Q3[!#5w&Hsp!#E=2]!#5a%cQ6e!s/$`Q5bQ!#5\&Q7OQ5_O4!{2$!sE$gQ6d!s/$eQ5f!sN1d!sN/lQ6c!s/$iQ5k!sN1h!sN/pQ6b!s/$nQ5o!sN1m!sN/tQ6a!s/$rQ5s!sN1q!sN/xQ6`!s/$vQ5w!sN1u!sN/|Q6_!s/$zQ5{!sN1y!sN-61Q6^!sN$~Q60!sN1}!sN/5Q6]!s/$3Q64!sN062!sN/9Q6\!s/$7Q68!sN16!sN/=Q6[!s/$;Q6<!sN1:!sN/AQ6Z!s/$?Q6@!sN1>!sN/EQ6Y!s/$CQ6D!sN1B!sN/IQ6X!s/$GQ6H!sN1F!sN/MQ6W!s/$KQ6L!sN1J!sN/QQ6V!s/$OQ6P!sN1N!sN/UQ2u!s/$SQ6T!sN1R!sN'!#pG-!s$;S7^!s73_O!#pw&!#TN%g01hES7`!#py%:!#py+7!#py&7aQ4\O2S7b!|n&b!|n$!$0N%!#ZJ&7`Q7aQ4]O2S7c!sO&c!sO>^O2S7d!sO&d!sO>_O2S7e!sO&eQ5L!sO;`O2S7f!sO&fQ5O!sO;aO2S7g!sO&g!$M0$!sO754O2S7h!sO&hQ5U!sO;5O2S7i!sO&iQ5X!sO;6O2S7j!sO&j!ul=2UQ56O1S7kO2S7l!sW&lQ5a!sW=7kO1S7mO2S7n!sW&n!sWAmO1S7oO2S7p!sW&pQ5j!sW>oO1S7qO2S7r!sW&r!uc=2UQ7qO1S7sO2S7t!sW&t!sWAsO1S7uO2S7v!sW&v!sWAuO1S7wO2S7x!sW&x!sWAwO1S7yO2S7z!sW&z!sWAyO1S7{O2S7|!sW&|!sWA{O1S7}O2S7~!sW&~!sWA}O1S80O2S81!sW%81!sW@80O1S82O2S83!sW&3!sWA2O1S84O2S85!sW&5!sWA4O1S86O2S87!sW&7!sWA6O1S88O2S89!sW&9!sWA8O1S8:O2S8;!sW&;!sWA:O1S8<O2S8=!sW&=!sW'!#|$-!s$MS8>eQ8>eg01iOS8?Q7aQ4:Q5:g01j^S8@Q2dO2S8AQ5=Q!s4$Q4\Q5DO4S8BQ4:Q!s@0]!s@&C!s@4^!s@&D!s@4_Q5LO4S8E!s@4`Q5OO4S8F!s@4aQ24O4S8G!s@354Q5UO4S8H!s@4!x[$4S8I!s@46!tj&J!s@37kQ5aO4S8K!s@4m!s@&L!s@4oQ5jO4S8M!s@4q!tP&N!s@4s!s@&O!s@4u!s@&P!s@4w!s@&Q!s@4y!s@&R!s@4{!s@&S!s@4}!s@&T!s@380!s@&U!s@42!s@&V!s@44!s@&W!s@46!s@&X!s@48!s@&Y!s@4:!s@&Z!s@4<!s@&[Q1vQ8AO1S8\!$9H4!s$ES8]O2S8^eQ8^Q4pQ2!#l'+!#>H%9Q2Vf0O3S8_!}/&_!#<L%S8`pB!%;E$U!s_9!#{W$!sd%a!sd&a!sd+b!sd%S8c!sg<W!sb%!#>h%8d!sb+e!sb'f!sb<X!sb%!#>%%8g!sb+h!sb'i!sb<Y!sb%!#=B%8j!sb+k!sb'l!sb<Z!sb%m!sb&m!#<C%S8n!sb'o!#t^$8pO2S8qO2S8rO2S8sO2!#gO$k=S8tg01l[S8u!s|$!vc$2Q8`epB0120Q4pQ8cQ8s!x{$t!$o$$!sM,b!sM/fQ8r!sM'Q!sM0e!sM/iQ8q!sM%g01nAS8v!sR0h!sR/lQ8p!sy'Y!sM0k!sM/o!$kC$g01oeS8wf0O1Q8n!sH'!#FC0!vm2g021FS8x!#Ep%<!#Ep+9!#Ep&8y!zX+!#=b%8z!wn&!zU98xQ8y!zS1{!s_&{!s_G!zK&!#>F%8|!sZG!zC&}!sZ&}!sZG!z;&!#>}%8~!sZG!z3%90!sZ%90!z3&!sZ&!#;h0S91eQ91eg022QS92!w&&;!w&,8!w&'93!#4$22VQ5OO4!s=4!$-z%!sB8W!s=9X!s=9Y!s=9ZQ5jO4Q!#5=0S94O2S95eS96Q95Q1Mg023`S97!$Ab%:Q8yQ1vQ5:g024oS98Q1tO2O1S99O4S9:eS9;Q9:g026;S9<p,2fxQ1Wg027MS9=Q2]Q4:Q1tQ1xQ1vQ1!$AX$9>!s3$?Q5;O1O1S9?Q5>Q8]Q9!vi$=Q4;Q4<!vl&:!vl$Q1LQ3!$L4$Q1pg02:1S9@Q4cQ3vO1S9AQ4:Q5;Q4D!$2d%!s4+!vy%!s9+57!sB-X!sP0Y!s40Z!s40[!s40\!s4,~!s/'b!sF,4F!sT/4G!s40H!s40I!s40J!s40K!s40L!s40M!s40N!s40O!s40P!uq,2!s/'3!sF-S!sT0T!s40U!s40!vv04W!s40!vh04!vh04!vh04[O1!yi$;!$O'6!s$QS9BQ1vg02;@S9CO1Q7kQ!{_%!#E:'!#E%'!#Dp'!#D_'!#DN'!#D='!#D+'!#Cs'!#Cb'!#CQ'!#C@'!#C/'!#Bv'!#Be'!#BT'!#BC'!#B2'!#Ay'!#Ah'!#AW'!#AF'!#A5'!#@|'!#@k'!#@Z'8[!s/&!#3a/X!#3a=X!#3a8X!#3a8X!#3a8X!#3a8!s=7[!s=9\!s=9]!s=84E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9!yq94!yU94!yU94!yU94!yU94!yU&!#HfX!s$cS9DQ1vQ98!#4Z%:Q98Q98!#;@$E!sA2!s%&;Q2dO2Q8@O2Q5;!sQ%FO9S9GQ4jQ3A!#<3$<LS9HQ2{!$X0$2S9IQ5=Q!s9,Q!sU$O4S9JO2S9KQ1DQ9Ig02=[S9LQ1WQ!#<D$3BQ9>Q9?g02>bS9MQ1L!#<2$g02@4!v`$;O2S9NQ99O5S9OQ!$YL&8Q9JO3dQ3Cg02@TS9PQ1!%{R%0!%^+$!$SO$0f2O1f1f0!$eD$2dg02A2S9Qf3f2O2Q!s/$!$[@$9R!#mG$!sN%Q9Q!&<T$!s/%0O2!$f-%0f3O1!sA$!$bb%S9SQ9R!sB&4O1!t$$!sB&g02A\f2!tO%f0n20!$h`&12!s-%0i2F2b!$$T$Fi2G2b!$;P$Gi2H1n!s1$HS9TQ!uW49SpB112F!s+$G!s+$HS9Uf0Q19Q3zQ3gQ1LO1S9VQ3AQ2dQ1LO2!uR+!sK%!uT$Q19Q9VO2O3dO4i2I1HpB212IS9Wf4!&HX$f0O!&'R/g02B@S9X!#Dd%>!#Dd+;O!#Dd&Yg02CKS9ZQ9GO1S9[!wJ%UQ1s!vJ$tQ!&A,$2DUS9\g02EcQ5>g02G!yh$]Q9[O2O2Q1xO3S9^Q!$g,1@!w|'_!$g0-!tj%H:S9`!#D'%<Q9YQ9GO4!$h`4>!#Bj%<!$hG$9a!$ha-gQ4eQ!u;$IDS9b!u;&cO2O1g02JLS9dQ9Y!se$g02KYS9e!sJ&fO3!$k9%!#H9$!x2$!u@$!$j=,!vZ+?!vZ,<!vZ+gQ!vM0!ut5A!ut'h!ut2Q!uo+=Q9g!uo:?!uo&=!uo&i!uo5gQ!ub%Q9dQ9g!sv&!uP9!$le@@!t:&>!t:&j!$lf3>!$n_EB!uf'k!$lf19lO!$uo/!v{1A!v{,>!v{+m!v{&S9n!v~<!%Vs%S9o!t>/S9p!w%0?Q9m!w%$S9q!up5A!up&!&B6$S9r!w+5m!w+/m!sy&!w+'S9s!%%l-!uK+B!uK,?!uK+tQ9[f1!yH6z!#56$S9u!uQ&D!s5%vO3S9w!yT<@Q9t!yT:B!uN&@!tt&x!uN+1!uN't!uN/t!sv&!yT1!yLAD!t2&B!t2&y!yL4B!yLFF!ua%z!$s439{!yL0!vy+D!vy,A!vy+|Q9[f3!vy86!t/%}!t>&!&D\%S9~!vv<C!t8&E!t8,B!t8':0!w8:E!v+&!&F,$S:1!v++4!w8&:0!w8-:0!sS%!w84!u647!u6$:2!u6&H!s5%3O3S:4!u9<D!u9&F!u9,C!u9+5!u9:F!u9&D!u9&6!u9+5!u9'5!u9/5!sS%!u90!yIAH!t0&F!t0&7!yI4F!yIFJ!uy%8!yI4:9!#3o0!vg19!s]%:Q:8O3S:;!v[<G!v[&I!v[,F!v[+<!v[:I!uQ&G!uQ&=!uQ+8!v['<!v[/<!sS%!v[2!tT-H!tT&J!tT,G!tT+>!tT:J!tT&!&E@$S:?!tT+9!tT'>!tT/!s}$H!tT/!x/A!#Xi&J!t-&@!x/4J!x/FNf!$~]6:A!~O1!v#'J!v#&L!v#,I!v#+B!#8&$:C!tz5M!tz&K!tz&D!tz+<!$t#/M!s~,J!s~+E!vD/E!sm%!vD0!t<3N!t<&!&H-$S:F!t<+=Q3g!#\&$:G!sH,O3S:Hf0!#e:&!su$!s[3!tq+N!tq,K!tq+IQ9A!tq+I!t$&vQ9CO1O3S:J!ty<O!ty&M!ty&K!tD+>Q!tq%!s@%!wh'ef0O1Q:HQ9TQ!#F;'wQ:G!#F3%3v!#F32w!#F3':G!#F3%!#F-%:L!x{'E!sP$v!&h\+3v!&h\$:GO3S:M!%-4%:!s+$!u:4Q!u:&O!u:&N!u:+@f0!s?,O3i2J1b!w+$JS:Of1Q3wf0O6!sx5P!sx&N!sx&P!sx+?!{A&!s@%O3g02LbS:Q!|6>R!ss&!&LX$S:R!|64P!|6F!&Lu7S:S!|6'f@Q4p!yR'!ux-!t1&O!t1/!&cz4@O4S:T!tH1zfB!#5|$U!tQ&S!tQ5S:VO2S:Wf0Q4pQ:TQ:VQ!%$c,f@!%$`$:X!%$`,S:Y!tT$!sJ-iO2S:Z!%$`1:[!sM3kO2S:\!%$]$:]!sD3oO2S:^!%$Z$:_!sA0qO2S:`!%$T$:aO2S:bO2S:cO2S:d!ys&!uZ%Q!%G_$1:!sf%f0!u/-!yP'ef]Q:Xf8Q3fQ3A!#M0$Q3fQ1w!#kr%:fO6!v-$[Q:c!t,3i!t,5!uj+!t0'gfYQ:Zf8Q3i!t0-i!t0-h!t0&]Q:b!t03k!t02m!t#,ifUQ:\f8Q3k!t#-k!t#-j!t#&_Q:a!t#3o!t#2p!t#,kfQQ:^f8Q3o!t#-o!t#-lO6!sv3q!sv2r!sv,mfPQ:`f8Q3q!sv-q!sv-nO6!#t6':Te!zz%f:f1g02Ndf1Q1wQ1wQ3Cf0O5O2i2K2Hr!t,$K!s+$1S:oO4S:pO4O4i2L3HmspB212L!#4M$i2M4__rc!s4$M!sY$Li2N4Hinv!s4$Nf1f0O2n211100001012!#V'%!sF$Ii2O3Hf!tB%O!sSEP2H!&li$P!sRC!~P&!sL&0!sL-!#WL$i2Q1e!u-$Qi2R4Hsok!s4$Ri2S3Hfb!s3$Si2T3Hv!s3%Ti2U5Hpin!uy%Ui2V4Hsc!%af$Vi2W4Hsc0!s4$Wp+028f0O6!t[%!#X2$!%A0,7Q!%@z07Q!%@l%:q!sN08!sN$S:r!s90}O3S:s!%?AAp+02!t&&!#6R$tQ44O3Q!%>T-!%G]&!sW$!t9&u!%@M&|!z6$!t2?;!%@M$9!t/&v!#7[39!#7[E=!#7[8w!tt,!s-$?S:xQ46!%8s/7Q4!v%$y!%9R,f4Q!#<I$50!%30&!%:h,:zeS:{!sh1!%:k$Q!%:f$:yO2S:|O6!%9M+!sJ%jO4S:}eQ:}Q!%:I18Q7aO3S:~!%:/38Q7a!s`%;0eQ;0Q!%:&1;!#8H$;1!%:&=;!#8H$;!%Rw1S;!sP7kO2S;4!#8K$;5!sG6oO2S;6!#8N$;7!sG6qO2S;8!#8T$;9!$'V$;:O2S;;O2S;<O2fGQ4pQ;3Q;<fC!s1$5Q;;f?!s1$7Q;:f;!s1$9Q2uf:!%:&9;!#S]'3Q!%9`4!uc$!sD'b!sD44!sD,!%9H4;6!sD-!%983;8!sD-!%8p7;=eQ;=eQ59Q93!v3%5>O3S;>eS;?Q;>Q4pQ5FQ!$z{3!$_p'!$vr+c!$V~6Q70Q!$r}1!sN2O4S;@!t5$!$r}M_!sj1S;A!t='KQ!$dK,!$d>=Nf^f_p!%e7&c!$d><!$cN-!$c=-!$c+-!$^N-!$^=-!$^+<Q7ZQ!$Z\/!uH2Q7]O4Q!$N{3;BO!$N{1Q7`Q8y!$N\$;C!$+g$;C!$Jt98y!$N\$;D!sO&D!sO>^O2S;E!sO&E!sO>_O2S;F!sO&F!$N\98y!$N\$;G!sO&GQ!$N\88y!$N\$;H!sO&H!$N\98y!$N\$;I!sO&I!$N\98y!$N\$;J!sO&!%,}$!sO96O2S;K!sO&K!ul=7kO2S;L!sO&L!$M{98yQ7mO2S;M!sO&M!sO>oO2S;N!sO&N!$ND98yQ7qO2S;O!sO&O!uC=7sO2S;P!sO&P!sO>uO2S;Q!sO&Q!sO>wO2S;R!sO&R!sO>yO2S;S!sO&S!sO>{O2S;T!sO&T!sO>}O2S;U!sO&U!sO=80O2S;V!sO&V!sO>2O2S;W!sO&W!sO>!y}$X!sO&X!sO>!yT$Y!sO&Y!sO>8O2S;Z!sO&Z!sO>:O2S;[!sO&[!sO><O2S;\!sO&\Q!$M+`;]eQ;]eQ8?!t&$]O2S;^eS;_Q;!$DO9;!$<u&;`!tR&`!$Ae&;apB!$DO<;!$<z/;!$\O%;b!sd+c!sd%S;d!sg<!$=&$;!$[h%;e!sb+f!sb'g!sb<!$=2$;!$[%%;h!sb+i!sb'j!sb<!$=:$;k!sb&k!sb+l!sb'm!sb<!$=B$;!$ZE%;n!$DO&;o!sb'p!#?w%!~M$rO2S;!~-$tO2Q!$BT$!$DE$;!$BT%;a!$BT,;dQ;tQ!$DE-!sM+c!sM/gQ;!$Dl'Q!sM0f!sM/jQ;!$Dl&!$D@$!sM+i!sM/mQ;!$Dl%!$D@%!sM+l!sM/p!&0]%!$D;%;o!$D;GQ8xQ9Y!y}+u!vW&u!$AOB9Y!yx1!$\C%;v!s_G!yp&!&B9%;w!sZG!yh&!$\z%;x!sZG!y`&y!sZ&y!sZG!yX&!$Fu%;z!$Ct?;{eQ;{eQ!$Co'=!#al+!$@%$O4Q94O2S;|eS;}Q;|Q1MQ!$Ay'!#|t$9O4S;~eS<0Q;~Q!$A_+!$+<%9>Q!$A:1?!$A:/!#{f$Q1OQ3|!tR%1p!$,@$Q!$,9&Q!$,46Q9MQ1O!t#'!$+z%<1!$+z5!#bd/|Q3gQ1OO1S<2!$%y&OO!#bl1|!#bl'<2!#bl0<3!$%t:!#sv+@!vd,=!#eR&<4!#z>&<!#K\$sQ9^Q!#{?0S<6Q!#l>->Q<4!#h{$<7!#Q14@!vN&!#|q%<8!#Q2-gQ4e!sd$!#ha'<4!sS%!#z#+<9!$$Z@n!s+$!#{b$!#{O8!tN$!#{O%<:Q!#zx+!sw%!#SA@B!sf&!#yg%<;!#SB3!s@'<!#SE:9v!#S<3<=!#~x>C!w`,@!w`+>!w`+?!w`,!#TQ1E!#xR%<@!ww1A!ww0AQ<!#pu$S<B!ug5C!ug&A!uM&C!ww5!#px-<!tu$A!ww/D!#~x1!#zc$1O3S<E!u139uQ9zO3S<F!u$1G!u$0B!sj$!u$$H!u$5D!u$&!#}F%<I!u$+!#Qs'|!#~R-!sS&!u$-J!#~UFF!t5&!#y<%<K!xx4!s@'L!xx;:3!xx5M!#~L2:5!#~2%S<N!vM4!#~+&I!xX'O!vV1P!vV0E!yg&G!yg,D!yg+Q!vp&R!ua5G!ua&E!uG&S!ua+!#U%&<Q!xr/Q!sS%!vp-T!#~58:2!#zC$<U!u,1V!u,0F!u,&H!u,,E!u,+W!u,&X!u,5H!u,&!#|t%<Y!u,+!#}~&<W!u,/!t;&!u,-Z!#~%DJ!t3&!#z$%<[!xu4!s@'\!#_6@Lf!xn$]!y%5^!#~+;::Q<]O3S<!$9//S<`!v^0I!v^&K!v^,H!v^+a!v^&b!uQ5K!uQ&I!u7&c!uQ+!#Z+&<a!v^/a!sS%!v^-d!#~+&!#zV6L!t,&!#|R%<e!t,+!#}Z'B!#z<-B!sS%!t,-!s0$!wc?N!t1&!#zK%<g!wc4!s@'h!wcA!'Cs7S<i!#}`8LQ:I!vu&j!tc5!#>q&!#z5%<k!tc+!#}F0O!wu,L!wu+l!w7/l!sm%!v0-mO!#{N5P!t?&!#x@%<n!t?+=!#{N%!s@'oO3S<p!#}D1!sV0!to/P!to,M!to+q!#}D,<q!t'&!#}D'<!&vn$S<s!tw7Q!tw&!#{3%<t!tG+!#}G&!s@'uO!#}J/<pQ:LQ!#|:BS!t,&!&IW$S<!#in+!#|:%!s?'w!#qb'<x!#|8=R!sv&!#{C%<!$8#+?!#{C/S<zO3Q!#|6?T!sq&R!sW&{!zg4!s@'|!zgAV!zg9}!#|96!uw/!t4&!ux'~!t4%!#{}1!#{t'!&Lm5S=0O2S=1!#{t'=!s/%YQ!#y|1S!#y|$:ef_Q:XQ!#yF<S!#yF$:gf[Q:ZQ!#xe<S!#xe$:ifWQ:\Q!#x5<S!#x5$:kfSQ:^Q!#w]3S!#w]$:mfRQ:`Q!#w,3:oO4S=2O4!#H#%!#vL%!s+$!#vD%!s+$N!#u;GO!sLH!#v/c!tl$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$Wp+02:!#uS2D!#sm+}O3S=3!#sm&}Q!#r7':yQ4BQ3Bg02UPS=4Q4b!#qt'4S=5!#LL&Q!#qy3=5O4eQ!#qn6:Q47Q!sa,O3S=6O4S=7eQ=7!#r%%:~Q=6!#qq5!sP%8eQ=8Q!#lj$!#[5$!#Or$!#OX9!$j4$3B!$j4,=9!#OkHRQ3}p!#Ok,=6Q3AQ!$VG6!th%:!#Nx$!#P14!t?%9MQ1R!#P11=;!#P1,=:!#P15}Q3gQ1RO1S=<!#P1&R!#P12}!#P1'=<!#P10==!#P1;!#Ob$!#OM$!#O:9!uu$!#O:%=>Q!#Ncd!sw$!#Nc%=?!#NcT!sf$!#NI%=@Q<<O3Q!#M|7!#MU$!#M%$!#Ln9!sr$!#Ln%=AQ!#L?0!#L2$!#Kg$!#KT9!sf$!#KT%=BQ!#J}K!s^$!#Jc%=CQ<LO3Q!#J>1!#J1$!#I]$!#I09!sl$!#I0%=DQ!#HY-!#H6$!#Ga9!s^$!#Ga%=EQ!#G2I!s\$!#Fp%=FQ<\O3Q!#F?1!#Et$!#EG9!sf$!#EG%=GQ!#DpC!sV$!#Dp%=HQ!#DAG!sZ$!#D#%=IQ<hO3Q!#CQ1!#C>9!s`$!#C>%=JQ!#BM;!sN$!#B3%=KQ<oO3S=L!#B61=KQ!#A=;!sg$!#@{%=MQ!#@~2=L!#@~I!sn$!#=k%=NQ!#@h,=O!#@h@!s`$!#@N%=PQ!#@QG!sZ$!#@7%=QQ<|O3Q!#?a8=NQ<~O3Q=1f0Q!#<@~!#<@~!#<@W!tE-2!s/$!s'$!sFCi2X2El!sL$X!#=-$iQ3t!$3c$3{Q!&M27!&Ln0yp!&Ln-!&L=4!&L,C!&Kl0!su$!$3h%=R!$3e1!s-$?!$1l&A!#>[$Q4C!#>V1SQ!&Ei,iQ4fO1!&EF2=SO4eQ4h!#>^-!&E1,!si,O3S=TO4S=UeQ=U!$1a&nQ=T!&DZ5!sP%VeQ=VQ!&<H'!$+J$!%wF7!%vq3!%ji22!%vw%Q74!%vW0Z!%vh2XO2Q!%v]$Q78O2S=W!s`&=WQ!%vX5Q!%vS-7;f2Q7=!%vB+Q!%v=&5!%v=%5O!|Y$!%v:C2VB!%a`T!%t#%!'w0%2S=XQ3<Q6q!%]@&6!%p}B!%uUD!%tu[7GQ!%t0]7IQ!%s5t9O6Q!%r]0!%f3l!%eQ$=X!%f3'!tQ9:O6!%t,9!%t1D!s+$A!s+$B!s+$Ci2Y4__x5!s4$Y!s+$@!s+$D!s+$Ei2Z4__p!%tG$ZS=Y!|=?1DQ2df1Q1}O3g02Vf!#:}$!%tC+5!%tC'4!%tC,4!{I$2Q!%tC$4O2!%t2&f6!%t'54f6O!%tC-!'}y%f9!%tC/1!#t;%f7O2f>!t'$f7!%tTH!s+/!%t`<Y!s+$!%tf/!s+$ZS=Zf0Q7U!$7J:!&D$'!$7Q&7!%tk2!%nV'@!x&$!$7[+!%]r%!%O:%Q!%FO%!%8c$9;Q9:!#Lo4!#L\4!%7]DQ!%7X%xO1S=[Q9B!#[2&Q7kQ!$}I,!$}9,9FO9S=\Q=T!#M;7!s@$O4S=]O2S=^!#M>?!$|1-=]!#M&&W!#uB>9YQ9ZQ=\O1S=_f!$wl6Q9\Q9]Q=_!y3%xO3S=`Q!$wA3Q!$w<0=\!$bE'!$vz7Q9b!tD&a!#n7'!$vp$Q9e!s@&bO!$tA6!#MR2XQ9gQ!u20=`Q!$v:B!tm/!$ux7!te-!$ux%!t]:!#>X5!$u^0yp!$u^-!$u&:9m!u:&S=c!u=-!$tQ0=d!u@0?!s\$\O4S=e!tI'!$t77!uC-!$t7%!uC+S=f!#t=2tQ=_!$su,=`Q!$sRB!vl/!$s87!tO-!$s8%!vl2!vd7y!vd4!$rv'!$rB49|Q=_!$r$,=`Q!$q`?:0!u+/!$q+8!u+,!$q+&!u+4!t:'!$pa?:5!t:0!$p,7!t:-!$p,%!t:0!v>6!$ok0!v>$!$ok'!$o74=`Q!$nx?:<!tr0!$nD7!tr-!$nD%!tr2!$nD/:>!sx0!$mh7!sx-!#q=$!sx/!uj7@!uj4!$h}'!$lu<:B!|4&g!sm'!$lA4:E!t[/!$l#%!t[0!s`%!$ke2xO1S=hp!$ke-=i!$keD:IQ=[!t=$!$k62!$jt/!t$%!$jt6=i!#^'/yQ=h!$jt&xO!#]{1y!#]{+h!#]{1j!#jN&!$jt$x!$jt,x!$jt$=hO3S=k!#L{%=hQ!$j'$y!#S/,!$ii0!w\$!$ii&!#S%5!$iJ0!sT$!$iJ'!$hqF!sX$!$hq':Wf0Q!$_~$!#S7~!#S7~!#S7B!$^~2!$^Y$:rQ!$^97:tQ!#Q63f0Q!$]eC!$]L0!w'$!$]L'!$\s5=l!#ib+!#Qo,4Q1iQ:zO1eS=m!#iR2S!#iR9!#@n$neQ=n!#i?,T!#i?6!sP$oeQ=oQ!$W'1!$V$7!$US'=YQ!#E2R9!$U_2!#E2;!$T%%!$G@&;^eS=p!#j~C!#jkJ!$;X/!#DV$!#D5@!$;D/!#D5'!$:Q@<4!#?e'q!#<0,!$:70=r!#81/>!s\$\O4S=s!y[&!$9u8!#6W+!$9u&!#?e,t!#Cd?!#AC$!#A-$!#@s'<:Q!#@D+!s]%!{76!$9A0!{7$!#iv&u!#is:9XQ<>!v$+v!v$,!$8@1=w!v$0A!s\$!v$$x!tL'!$7~7!v$-!$7~%!v$-y!#Bg2|!#Bg%S=z!tX-!$7p0={!tX0B!s\$!tX$|!tX'!$7V7!#Bp,!$7V%!tX-}!#Bs;!$7<0!vs$!#kW&~!#kT4!$6l$!#Bv$S>0!u;-!$6U0>!#?t0EQ<Q!u;%>2!tF'!$5y7!vm-!$5y%!u;,>3!#C&2!$5k1>4!tC0FQ<W!tC&5!tC'!$577!tC-!s_&!tC-6!#C39!$4u0!vV$!#m'%>7!#m$4!t~&!$430>8!t~0IQ<a!t~&9!t3'!$3W7!t~-!$3W%!t~-:!#C?&!#AR'!$3=8!#AR,!$3=%!sk-;!#C27!$2{0!ui$!#mz%><!#mw4!$2J0!uN%=!sp'!$204<l!uN/!$1n%!ta->!#B-'!$0|/!#B-$!#nG%>?O3S>@!$1TD<q!#C3&!$0}&>A!t-,!$0c-!t-%!#nf%>B!#C90>@Q=jQ!#B%-!$/t$!#B%-!$/Z0!#AS,S>C!#B+7!$/@0!sW$!#n/%>D!#n+;!$-g0!s[$!#oz%>E!#nC~!#nC~!#nC_Q!$'M-!#@i-4BQ1xQ!$'H2>F!$'H'!#@t3>F!$'H?!sa,O3S>GO4S>HeQ>H!#A/+>G!#A/5!sP%IeQ>I!#A/%!#?HE!$SzJ!$'5/=\Q>G!#\x:!tU%JO!$'59!t?%!$&y/>!$T+&!$&-=!#?Y$!#?D$!#?1'=>Q!#>ZV=?!#>ZF=@Q!#>C<!#>6$!#=y$!#=f'=AQ!#=70!#=&$!#<m$!#<Z'=BQ!#<'==CQ!#;l6!#;_$!#;J$!#;7'=DQ!#:`-!#:K$!#:8'=EQ!#9a;=FQ!#9J6!#95$!#8z'=GQ!#8K5=HQ!#7t9=IQ!#7]6!#7J'=JQ!#6s,=KQ!#6\$K!#}z4!#6:,=MQ!#5{3K!#5{2=!#P~3=PQ!#5d9=QQ!#5M==NQ!#56~!#56~!#56a!#|SX!sF$X!sF$10212J121!sH%12Q1112!%aC$J!s+$1!yK6!#9[%p+022p+023p+020Q1!'Qs5!s=&O!$Bk?4!$Bk6!zN,ei2[2K!s5%[i2\3K2!s3%\!wC+0!wC9i2]3K2!%e3$]!wpCi2^2K9!s2$^!wv7!sR1_2K8!s2$_!sR=i2`3HfP!sM$`i2a3HfS!s3$a!sZ+!u/<b3_H!u/%b!sSEc3_H!s3%c!sSEd2_H!s2$d!sR=i2e4Hcf'!xq$ei2f5HPBL!s5%fi2g4Hsp!s4%gi2h3BLd!s3$!'~4$Ii2i3TD!s9%i!s9'j3T!sL&j!s9%!sX%i2k3BL!%;h$k!sX-ji2l3T!s?&li2m3Cp!%HF$mi2n5C594!uH%n!uhEo5C593!|F%o!xIEp3C1!sS%p!sSEq3C!tW&q!xw?r1a!u@$ri2s3_H!z~%si2t2M!y6%t!t9Eu2M!yU%u!sRC!s+$b!sLHc!sLHd!tlEv3Ha!%@6$v!sSEw3Hs!'St$w!sS'!}M7212!sy%di2x2H!#|o$x!t,Ey4HPB'!s4$y!sTEz3HS!sS%z!x1?{3H!{h&{i2|3HG!%BH$|i2}2MF!s2$}!t;E~3HAG!s3$~!sSD303HRCpB0130!sSE12HB!sR$1!vq=i323HF!u<$32i332HK!sY$3i342H!u;$34i355Hcase!s5$5i361X!s1$6i371m!s1$7i382m1!s2$8i394regs!s4$!#6@$?o").
Qed.

Lemma stored_arm : forall regs m1 m X mb slb olb0,
  FI m1 m X -> ZR regs mb slb olb0 -> 0 <= bufp < 2 ^ 64 -> 0 <= mb <= 18 -> 0 <= slb < 2 ^ 61 -> 0 <= olb0 < 2 ^ 61 ->
  BINV PBL X -> ds_pending (tr_stored_block X buf len last) <= PBL -> ds_window X = ds_window ds -> (len <> 0 -> buf <> None) ->
  let X7 := tr_stored_block X buf len last in
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f__tr_flush_block + 0x4fc)) : word) m s6p_rom) (mkst R LPC m' s6p_rom)
    /\ FI m1 m' (init_block X7) /\ KR R
    /\ (forall r : reg, reg_in r [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL Hlast Hlen Hsp.
  intros regs m1 m X mb slb olb0 HF HZ Hbufp Hmb Hslb Holb HBI Hroom EW Hb. cbv zeta.
  destruct (stb1_blk regs m1 m X mb slb olb0 HF HZ Hbufp Hmb Hslb Holb) as (R0 & Hms0 & HK0 & A10 & A11 & A12 & A13 & A1 & Hfr0).
  destruct (call_tsb R0 m1 m X ((waddr! (AddrP.f__tr_flush_block + 0x510)) : word) HF HBI Hroom EW Hb ltac:(apply ret_ok_even; reflexivity)
              A10 A11 A12 A13 (proj2 (proj2 (proj2 (proj2 HK0)))) ltac:(rewrite A1; apply bv_eq; reflexivity))
    as (R1 & ma & Hms1 & HF1 & _ & Hfr1).
  assert (HK1 : KR R1).
  { destruct HK0 as (K8 & K9 & K21 & K22 & K2). unfold KR.
    rewrite !(Hfr1 8%bv eq_refl), !(Hfr1 9%bv eq_refl), !(Hfr1 21%bv eq_refl), !(Hfr1 22%bv eq_refl), !(Hfr1 2%bv eq_refl). repeat split; assumption. }
  destruct (ibg_blk ((waddr! (AddrP.f__tr_flush_block + 0x510)) : word) (addr! (AddrP.f__tr_flush_block + 0x518)) R1 m1 ma _ ltac:(left; split; reflexivity) HF1 HK1) as (R2 & Hms2 & HK2 & B10 & B1 & Hfr2).
  destruct (call_ib R2 m1 ma _ ((waddr! (AddrP.f__tr_flush_block + 0x518)) : word) HF1 ltac:(apply ret_ok_even; reflexivity) B10 ltac:(rewrite B1; apply bv_eq; reflexivity))
    as (R3 & mb' & Hms3 & HF3 & _ & Hfr3).
  assert (HK3 : KR R3).
  { destruct HK2 as (K8 & K9 & K21 & K22 & K2). unfold KR.
    rewrite !(Hfr3 8%bv eq_refl), !(Hfr3 9%bv eq_refl), !(Hfr3 21%bv eq_refl), !(Hfr3 22%bv eq_refl), !(Hfr3 2%bv eq_refl). repeat split; assumption. }
  destruct (lt_blk ((waddr! (AddrP.f__tr_flush_block + 0x518)) : word) R3 m1 mb' _ ltac:(left; reflexivity) HF3 HK3) as (R4 & Hms4 & HK4 & Hfr4).
  exists R4, mb'. split.
  { eapply msteps_trans; [exact Hms0|]. eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|].
    eapply msteps_trans; [exact Hms3 | exact Hms4]. }
  split; [exact HF3|]. split; [exact HK4|].
  intros r Hr. rewrite (Hfr4 r eq_refl).
  rewrite (Hfr3 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity). rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr1 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity). apply Hfr0. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma sta1_blk : forall regs m1 m X,
  FI m1 m X -> KR regs -> getr regs 12 = zw (ds_bi_valid X) -> BINV PBL X -> sb_room PBL X 3 ->
  let X1 := send_bits X (Z.shiftl STATIC_TREES 1 + last) 3 in
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f__tr_flush_block + 0x528)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_compress_block) : word) m' s6p_rom)
    /\ FI m1 m' X1
    /\ (KR R /\ getr R 10 = zw S /\ getr R 11 = zw AddrP.d_static_ltree /\ getr R 12 = zw AddrP.d_static_dtree /\ getr R 1 = zw (addr! (AddrP.f__tr_flush_block + 0x640))
        /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 14]%bv = false -> getr R r = getr regs r)).
Proof using HLb HPBL Hlast Hsp.
  intros regs m1 m X HF HK P12 HBI Hroom. cbv zeta. change (Z.shiftl STATIC_TREES 1 + last) with (2 + last).
  open_fi HF. kd HK. destruct HBI as (Hbv & Hbb & Hpd).
  unfold sb_room, Buf_size in Hroom.
  destruct (Z.ltb_spec (16 - 3) (ds_bi_valid X)) as [CF|CF]; [specialize (Hroom ltac:(unfold Buf_size; lia))|].
  - run aC 60%nat [false] [RVal (EVar 36); RVal (EVar 34); RVal (EVar 33); RVal (EVar 35)] (KPN ++ [(12, EVar 35)])
        [S; PB; ds_pending X; ds_bi_valid X; ds_bi_buf X; last; 0; 0; SP] X.
    site_fin Hms HR Hfr HB HRC HAG MF HGR MS MP ltac:(st_flush nf)
      ltac:(split; [kregs HR Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr | fr_weak Hfr]).
  - run aC 60%nat [true] [RVal (EVar 36)] (KPN ++ [(12, EVar 35)])
        [S; PB; ds_pending X; ds_bi_valid X; ds_bi_buf X; last; 0; 0; SP] X.
    site_fin Hms HR Hfr HB HRC HAG MF HGR MS MP ltac:(st_keep nf)
      ltac:(split; [kregs HR Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr | fr_weak Hfr]).
Qed.

Lemma static_arm : forall regs m1 m X,
  FI m1 m X -> KR regs -> getr regs 12 = zw (ds_bi_valid X) -> stat_ok PBL X last ->
  let X1 := send_bits X (Z.shiftl STATIC_TREES 1 + last) 3 in
  let X7 := compress_block X1 static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl in
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f__tr_flush_block + 0x528)) : word) m s6p_rom) (mkst R LPC m' s6p_rom)
    /\ FI m1 m' (init_block X7) /\ KR R
    /\ (forall r : reg, reg_in r [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL Hlast Hsp.
  intros regs m1 m X HF HK P12 (HBI & Hroom & Hcb & Hsn & HLB). cbv zeta.
  destruct (sta1_blk regs m1 m X HF HK P12 HBI Hroom) as (R0 & ma & Hms0 & HF0 & HK0 & A10 & A11 & A12 & A1 & Hfr0).
  set (X1 := send_bits X _ 3) in *.
  assert (HT : forall m'' s', BR6p (Fmin S PB PBL SP 48) ma S p PBL m'' s' ->
     (forall t, tree_fc s' t = tree_fc X1 t) -> (forall t, tree_dl s' t = tree_dl X1 t) -> trees_rod_clear6p m'' ->
     cells DPImg.psegs m'' AddrP.d_static_ltree 4 2 286 (arr_get static_ltree_fc) /\ cells DPImg.psegs m'' (AddrP.d_static_ltree + 2) 4 2 286 (arr_get static_ltree_dl)
     /\ cells DPImg.psegs m'' AddrP.d_static_dtree 4 2 30 (arr_get static_dtree_fc) /\ cells DPImg.psegs m'' (AddrP.d_static_dtree + 2) 4 2 30 (arr_get static_dtree_dl)).
  { intros m'' s' _ _ _ HRC''.
    destruct (static_ltree_cells R6p _ _ trod_ok6p HRC'') as [L1 L2]. destruct (static_dtree_cells R6p _ _ trod_ok6p HRC'') as [D1 D2].
    cbn [tr_static_ltree tr_static_dtree R6p] in L1, L2, D1, D2.
    split; [eapply cells_prefix; [exact L1 | lia]|]. split; [eapply cells_prefix; [exact L2 | lia]|]. split; [exact D1 | exact D2]. }
  destruct (call_cb R0 m1 ma X1 AddrP.d_static_ltree AddrP.d_static_dtree static_ltree_fc static_ltree_dl static_dtree_fc static_dtree_dl ((waddr! (AddrP.f__tr_flush_block + 0x640)) : word)
              HF0 ltac:(apply ret_ok_even; reflexivity) Hcb HT ltac:(lia) ltac:(lia) Hsn HLB HPBL A10 A11 A12
              (proj2 (proj2 (proj2 (proj2 HK0)))) ltac:(rewrite A1; apply bv_eq; reflexivity))
    as (R1 & mb' & Hms1 & HF1 & _ & Q2 & Hfr1).
  assert (HK1 : KR R1).
  { destruct HK0 as (K8 & K9 & K21 & K22 & K2). unfold KR.
    rewrite !(Hfr1 8%bv eq_refl), !(Hfr1 9%bv eq_refl), !(Hfr1 21%bv eq_refl), !(Hfr1 22%bv eq_refl), Q2. repeat split; assumption. }
  destruct (ibg_blk ((waddr! (AddrP.f__tr_flush_block + 0x640)) : word) (addr! (AddrP.f__tr_flush_block + 0x648)) R1 m1 mb' _ ltac:(right; left; split; reflexivity) HF1 HK1) as (R2 & Hms2 & HK2 & B10 & B1 & Hfr2).
  destruct (call_ib R2 m1 mb' _ ((waddr! (AddrP.f__tr_flush_block + 0x648)) : word) HF1 ltac:(apply ret_ok_even; reflexivity) B10 ltac:(rewrite B1; apply bv_eq; reflexivity))
    as (R3 & mc' & Hms3 & HF3 & _ & Hfr3).
  assert (HK3 : KR R3).
  { destruct HK2 as (K8 & K9 & K21 & K22 & K2). unfold KR.
    rewrite !(Hfr3 8%bv eq_refl), !(Hfr3 9%bv eq_refl), !(Hfr3 21%bv eq_refl), !(Hfr3 22%bv eq_refl), !(Hfr3 2%bv eq_refl). repeat split; assumption. }
  destruct (lt_blk ((waddr! (AddrP.f__tr_flush_block + 0x648)) : word) R3 m1 mc' _ ltac:(right; left; reflexivity) HF3 HK3) as (R4 & Hms4 & HK4 & Hfr4).
  exists R4, mc'. split.
  { eapply msteps_trans; [exact Hms0|]. eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|].
    eapply msteps_trans; [exact Hms3 | exact Hms4]. }
  split; [exact HF3|]. split; [exact HK4|].
  intros r Hr. rewrite (Hfr4 r eq_refl).
  rewrite (Hfr3 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity). rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr1 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity). apply Hfr0. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.
End Walk.
End FXG.
