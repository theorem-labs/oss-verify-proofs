(*                   (zlib 1.4): the P twin of flush's 1.4            (                                ) on the dsl plain 1.4 image, by        's route:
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import TreesRod6p Callee6p TreesApi6p FillWin6Dp CompressBlk6_1p CompressBlk6_4p BuildTree6_10p TrFlushBits6p TrStored6p TrInit6p SendTree6_1p SendTree6_5p TFB6_1p TFB6_2p TFB6_3p TFB6_4p TFB6_5p TFB6_6p TFB6_7p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_TFB6_8p () := KReplay.lz_vm "#$DgI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!t6=Z00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!t=G1!t=,4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00!tV25Logic2or!s@:3and!s[;eq00K!x?D1!x?>Z!wr/!t%-4True01C!t'@4BvWfC!vS[4D17b3D6P7TFB6_1p2FI!ssnKRC<!ssi8p3FXG4Walk3KR3C8!y<[PropExec4getrC9!smZ2E1:SymEx2Expr2zwC56Stdlib6ZArith6BinInt1Z3add!sC<2le!y-@1!s`>t!tA=pow!zj:x00I!vY[6CatSim6msteps00!y>a2DP5DPImg5psegs!x?fmkst!zze6Segs6p7s6p_rom!#4_;4bool00!yX_9!yX%Tac6reg_inK!t;<list!#3+3!sF31K!t{A2!t{_7BitsLib2BR!w'e:TreesRod6pAtrees_rod_clear6p!tt_6MemRel9!s7$_out!#4{l3GFB!tif6mappe!~q=3subC!#9z7notK!#<,B!xQh3BRH!sn_8DSLayout8dsl_SIZE!sth=p_pending_buf!wQf;sub_franges!vVg6BR!z1$!ucg;dsl_scalars!swh:dsl_arraysC!#BAj9TreeM!s0$tree_len!t{i9dsl!x[$A!w^g8BR_cells!yJf4cell!}=<3na!#7M>!sE$1C!#F`w:ds!|,'!t/y9ds_bi!}1$!t-x;!t-%valid!wof5!x`%!tyk6ZIface7arr_get!uyy>!x2,!#59b7!}Q$em9!~Q%_fcK!u%x7!~W$id!{=n!#3\+4toff!s~v5tsizeC!v/~fc!x'odl!tz~_dl!y1~_id02!t-~_id03!#B';>pow_pos_nonnegI!#Sl<0!sj<:pow!sf+!sJ&9micromega:ZM!s1';!s_%!uV$!#V'3!#Hz20K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!#Mg>!uq$1!vX<8B!uJ&C!yI@CZ!sT$Checker_sound!#[Q72eq!#OEC1!t:A=!t:0C!yw<4find!#KH78eq_ind_r!#4<x?ds_dyn_l!#4D%!t4~yn_d!t4~te=ds_bl_!t2c!#S71Api6p9TFB_FRAME!s}p:call_fram!#]%,5Lists7ListDef6Forall01I!#B}^!#XC$8sidecond!#Y9`!st+c_deno!#N:_!#Z,+3mkEC!#I;;app!t5i6NoVa!#Ez]!#WI4tfF!uxjF0'!w^f9scs!w_o=!z@%_of_rev!#6$73and01!t=_!#fW-edK!spi4e!#:9$!sto3!stp1!wii7pins_ok!#>t<prod00I!u2o0K!t<A1C!#5%93nth!#B+E8!sJF5!#?:H3!sqF!#@sE7!t<I!tc7!#F1:2!syD5Psatz06!sOK2!tLN!#Bq6!#Fq+3!sD@1!vrF6!vrE4!y<,7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&e!#K,;;le_preorder!|J<:comparison!{Z>!sL/2!#5`jvv!~~i8vb_goals!u[<3nat!#sd]!#Bv2;LmatchModel8pb_range!#F@~!#F@&fc!#E2~!#E2$!t2n8TreesTab>bl_!zE$_bound!yWj3vf!#9Xi8f!yX&!sujrg!zO&!#@~d6region!#xej;symex!#O}$!$&#u2gC!#FGkDirsK!#D_fym!$0r%!#K+f6sentry!#?T`!ti5!#Kyf3run!y<j!uZ$!ti%!#K|;6length!$7U=N00!$30@;bv_unsigned!sPA5bv_eq!vCf7regs_ok!sqf6s_reg!#3:i7changed!stjsr_pi!#v9`!u\&5sr_!#pMa!vM&inv!w?i4s_pc!snf9mem!#PZd!vF+_log!#_Q9x!#JN-!#^>1tra!woh6s!#sN$3!|V%7tactics<f_equal_hel!#Vdi:!$2z$_sub".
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
Local Abbreviation call_bt := (TFB6_1p.call_bt F mem0 mem S p PBL ds ra sp buf bufp len last HH).
Local Abbreviation s1phase := (TFB6_6p.s1phase F mem0 mem S p PBL ds ra sp buf bufp len last HH).
Local Abbreviation s2phase := (TFB6_7p.s2phase F mem0 mem S p PBL ds ra sp buf bufp len last HH).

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
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.TFB6_8p.FXG.Walk.VB in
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
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.TFB6_8p.FXG.Walk.VB in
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
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.TFB6_8p.FXG.Walk.VB in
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

Definition gC : cfg := CFG FBv [] [EVar 50%nat] [AddrP.f_build_tree] [].

(* [comment removed for export] *)
Definition KR3 (R : bvmap 5 word) : Prop := getr R 18 = zw len /\ getr R 19 = zw bufp /\ getr R 20 = zw (S + 2047).

(* [comment removed for export] *)
Lemma g_blk : forall (pc : word) (off : Z) (ra' : Z) regs m1 m X,
  (pc = ((waddr! (AddrP.f__tr_flush_block + 0x120)) : word) /\ off = 857 /\ ra' = (addr! (AddrP.f__tr_flush_block + 0x12c))) \/ (pc = ((waddr! (AddrP.f__tr_flush_block + 0x12c)) : word) /\ off = 881 /\ ra' = (addr! (AddrP.f__tr_flush_block + 0x138)))
  \/ (pc = ((waddr! (AddrP.f__tr_flush_block + 0x3a8)) : word) /\ off = 905 /\ ra' = (addr! (AddrP.f__tr_flush_block + 0x3b4))) ->
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 ->
  exists R,
    msteps DPImg.psegs (mkst regs pc m s6p_rom) (mkst R ((waddr! AddrP.f_build_tree) : word) m s6p_rom)
    /\ KR R /\ KR3 R /\ getr R 10 = zw S /\ getr R 11 = zw (S + 2047 + off) /\ getr R 1 = zw ra'
    /\ (forall r : reg, reg_in r [1; 10; 11]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL Hlast Hlen Hsp.
  ltac2:(KReplay.run1z (kr_t_TFB6_8p ()) [] "#,v^p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2p'3g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q1;g002YQ!s}$3ES1<!st$!sl&=O1S1>Q1:O2S1?Q!s^$3jS1@Q10Q11Q15!sN%AO1S1BpB1!tx$CQ1Cg004Lg0062S1Dg006LS1Eg006gS1FQ1:f6g007AS1GQ19g007dS1H!uB'<!s%-2!s+'2!sD4!uZ$IO1S1JO1S1K!tZ%LO1!s/%M!s/%!s$,S1Ng008BS1Og008^S1PQ19Q1NO2dO3Q1:eO3Q1EQ1FQ1;f5Q1H!tJ-!t\2<!vB+QO1S1RO1S1SO1S1T!s<%U!tA'VO3!sw&4Q!uX,2!t$1!ty$S1W!t|1XO3O2O2Q1D!td':f6Q!vP$Q1XQ1OQ!u7&X!u7G!u:+R!v43Y!tq8!u^+!td2Z!td'!ta4H!uQ4!sm/<Q1LO1S1[!sq,\!t$1]!uI-]!wZJ!uR2!wZ&^!t#/!s9%_!wN;!sb%!tY2`!u[%O2O2g009AS1ap,1Fp,4mem0p,3memp,1Sp,1pp,3PBLp,2spf3f2f1O:g00:NS1b!sI%2spp,4lastf5O4g00;[S1cf6O1!vc+g00=2S1df7!vk$>!tq'!{D$eO1S1fQ1OO3S1g!t`$>9S1hp,3lenO1!v@,:Q!si2!|#$i!sa&jO2Q1hp,4bufp!s]%!sZ7!v2%!~Y$kO1S1lO1S1m!sj&n!sj$g00?CS1op,1S!wY'!s%8^O1S1p!vr%q!w%1rO2S1sO1S1tO3!yf$g00?`S1ug00@<S1v!tx'2S1wg00@ZS1x!s:&g00A6S1y!u#'!xf&z!s6$8O1S1{O2S1|O2S1}O2S1~g00ASS20Q1?!s%$Eg00AmS21g00C6S22g00DCS23p,2fxf:f=f8g00EJS24O5Q!s>'0!{S4!{M2!~82KO1!s$;S25!vs%26f8Q24O5!x7&!yM50O4S27!sC$cf0!yN-Q1d!ta&!x&%kO1!sz&8!x[&1SO1O3S29!sZ<<!x[%2:!sb+;O2S2<Q1hQ1oQ1sf<O2!y|4!sh/3!s`+=O2S2>Q1hf;!sX%0Q1>O1S2?Q1Fg00F[S2@g00G;S2Af0g00HHS2BQ2?Q2=Q!s/&8!s/';g00HhS2CQ2?O1O3O3O3S2D!{h$IHS2EO3S2F!tb,2f1O2S2GQ1df<f1O2O3!#:2$i201rpB1120!~5'O2O2i211RpB0121O2!sP%f0!su,9Q1g!vd&!|w8:Q!|a?:Q!|;%!{D'!s@,;!s^@;!s^,Q1~Q!zp-Q21Q22!zI+>fAf<Q!z\226!s:&!tz%!yK3!xu/!xP/@!xP3!x3%!w<$!wQ$!w+'!v{%@!v{/!vv5!vq==!uq@>!uq0f;Q!#6tI?f>f=O:!~3%IhS2HQ22!#<\6!#:'-!s%/!sJ%Q!}X5I!s95J!t#7!s/$2IO1S2!~P2S2L!tX9!sO5M!uc0!u]/f?f>O;!uV%JoS2Nf?!x>$g00LNS2Og00M[!v86O4S2Pf@f?!xI$g00NiS2Qf?g00P3S2RQ2R!sN$Q1{O2S2S!tx1e!tk+2S2T!sB1S!u,,UO3!#:`$PPS2V!x<$B!wr%f0O1g00PiS2WQ1AO1S2XO3O1S2YQ!sP'fAf1O1Q!s?%!}d'21x!yl$!yf&!{k>CfFfA!{k6A!{kVE!{k9D!{k:E!{kIf0Q!zN%2JQ2LQ!xT?Af@!xT$Q2NfB!tz&OQ2PfCfB!uA&QfBQ2TQ!w;&Q!vg/D!vg4!vb0!s}%C!s}/DfC!s}+C!s};E!s}>!w_>GfJfE!w_6E!w_VI!w_9H!w_:I!w_MNfE!v//GfF!v/+F!v/;H!v/?!sq+HfG!sq+G!sq;I!sq<!vx>KfNfI!vx6I!vxVM!vx9L!vx:M!vxM!u{$JfI!u{+J!u{;L!u{=!s`%K!s`;M!s`:!v[>OfRfM!v[6M!v[VQ!v[9P!v[:Q!v[MQfM!uj;P!uj:p,3HLbg00QK!#3g$!#3`-O4!ts$EQ1uQ1vp,1SO2S2Z!s5$op,1Sg00RSS2[O2S2\Q1yQ!#Gq%qO1S2]O2S2^O2O2S2_!so/g00SaS2`p,1p!#8t$a!sy%Q!s:'!tM&2S2bQ2^O2S2cO2S2d!si$DQ1uQ2\!sS+O2!s7$b!tn%O2S2e!#:T$U4S2fp,1FQ!#K9,2Q1l!#:;&g!s8$5O1S2h!x2&!sV7!#<r-!#=N-:!#:g$iO1S2j!#:u&k!#;D-lQ1z!t#A<Q!sX1m!sB$4O1S2nO3!s]'!v62!#Ps%S2oO2S2pO2S2q!z{>TfWfR!z{6R!z{VV!z{9U!z{:V!z{M_Q2q!tH$dQ2p!uD>Xf[fV!uD6V!uDVZ!uD9Y!uD:Z!uDM!u;$1EQ2eQ2o!uD>\f_fZ!uD6Z!uDV^!uD9]!uD:^!uDMeQ2og00VC!#?wH\f[fJO<!}<%WNS2r!s^/f\!sU'f[O8!sK%X_S2sQ22!sB%f[O4!s>%YoS2tf[!#F4&[LS2u!sM'p!sM&Q2O!tY-f\!#91'!sr$Q2[!s7,!|W4!v+$!#ES'!sg%0!#6#'S2v!#6@+^!#A^?!s$'!t8$!ue1]!ue+\!ue$Q!u`%!s=$f\!u9&tf\!xK&u!sC'p!sC+!uV0]!uE+]!uV3]!uV9!u;-_!u;F!zl>afdf_!zl6_!zlVc!zl9b!zl:c!zlM!wE1_!wE+^!wE/`!wE$_!wE+_!wE/!vd$!sC+!wE0`!w4+`!wE3`!wEDb!wEG!tq+a!tq$`!tq+`!tq/a!tq$`!tq7a!t`+a!tq3a!tqDc!tqD!y6>efhfc!y66c!y6Vg!y69f!y6:g!y6M!v{$c!v{$b!v{+c!v{/d!v{$c!v{7d!vj+d!v{3d!v{Df!v{E!t\%d!t\/e!t\$d!t\7e!tK+e!t\3e!t\Dg!t\B!xW>iflfg!xW6g!xWVk!xW9j!xW:k!xWMtff!vf/h!vf$g!vf7!#D,&Q!sK$!vf0h!vfDj!vfC!tP+i!tP$h!tP7i!t?+i!tP3i!tPDk!#Tr@!x6=mfpfk!x66k!x6Vo!x69n!x6:o!x6M!vZ$k!vZ$j!vZ7l!vI+l!vZ3l!vZDn!#XND!t;0m!t&+m!t;3m!t;Do!#XdXqftfo!wm6o!wmVs!wm9r!wm:s!#TjM!vE/o!v4+p!vE3p!vEDr!#XzBQfq!s|3q!s|Ds!#Y,Vufxfs!wA6s!wAVw!wA9v!wA:w!#UPNs!v-3t!v-Dv!#Y8Bu!siDw!#YATyf|fw!vo6w!voV{!vo9z!vo:{!voOw!usDz!us:g00\[!#M@Hyfxfg!#M@&]hS2wQ22fyQ2gg00_0S2xQ!s%7g00_OS2y!#Vq$zO1S2{O1S2|O1S2}O1S2~O1S30O1S31g00_nS32fxO1O5!vm$!t4&!#W4,6O1O2S33Q31!un+!sS12lQ2zg00aOS34!sr52mQ2|g00boS35!sE%g00dQS36!sG&!s|&!#xI'2xQ2y!v|'g00eZS37!$2x$g2S38!sk$2O7O!#71-!t<$zQ2gQ31Q32fy!tV1zQ!u9=z!u9%Q34!s\5!u4$Q35!s@&!u&%z!u&BQ!t}$Q38!s\$!tx+!{b>~p+01Bf|!{e6|!{eUp+01A!{h8p+01@!{k9!s[$!{nM!v>$|!w6,{!vX1}!w6>}!w6,|!s@4!w6'|!w6-}!w6L|!w60!s~+~!t\>~!t\,}!s@4!t\'}!t\-~!t\L}!t\,!xj=p+01Cp+01F!wH$!xp5!s=,!xsTE!xs<D!xs=E!xsQ!tm%!v~<!{?$!w%+!zX%!sF6!w/&!sF,!w2$!sC&!w5I!sb'!w8'!t0/C!tP0B!tP4C!tP0B!tP1C!tPOB!tP'!x`AGp+01J!w5$!x`9E!x`YI!x`<H!x`=I!x`UE!vo0D!vo4F!vo0E!vo1F!voOE!vo+!t-/G!t-0F!t-1G!t-OF!t-%!wuAKp+01N!vJ$!wu9I!wuYM!wu<L!wu=M!wuUI!vM0H!vM1J!vMOI!vM%g00hWS39!si&Kp,1S!sr$g00ieS3:fVO6!t1,K!#rv+kES3;Q3:!#?>$<Q2n!#>}$l]S3=!s>$Q!#>+&n6S3>!tp%3:!uS$7g00oTS3?!s~&L!tF'KQ3:fW!tA/LQ1oQ3<Q1zO2!t3%Q!t-210bS3@!sd'!t-%Q!t%+M!t%'Lg012@S3AfX!t-/M!x4$!#A_$3;Q3A!#sw$!t<1A!t<'Q!t7%LQ3A!t7'!vZ'N!t7'Mg013`S3BfY!t7/N!t4/B!vU%C!t2-B!t2,!vK$MQ3B!uC3O!t2'NQ3BfZ!t,/O!vF$C!u03B!u02N!s|+g015@S3DQ1zQ2]O2Q1xQ1v!sf$S3!#wp%!s?/2^O2!zj+000!sH&!sV%Fg015hS3Gg016DS3H!s|%f1O3pB0000i232Ha!{:$3Q3FQ3G!t0'!s}/!sC$D!#y\&7O1S3IO2Q!t]+!s4$!tv&yQ1z!s7$S3J!th2!t-%!tS%3I!tS,!tM6!sb0123Q1Oi246__sat1pB2124i25!s6%2!s6$5i26!s6%3!s6$6i27!s6%4!s6$7S3K!t-$;Q2Cg016hS3LO1g017TS3MQ!s3&84S3NQ1;f!xw$Og018RS3PQ1;!sE$90S3Qg019TS3R!s;':?S3Sg01:^S3TQ3Tg01;>S3Ug01;^S3V!{u%<IS3W!s1&lS3XQ1;Q13O2S3Yg01=OS3Z!s9$HQ1UO1S3[O2O3g01>2S3\Q!sa$!s+'YQ!sR,!#zn$T!#{N%3]O2O3!sE'!xr$^O3O4g01>YS3_!yv$?9Q!u3&Q3UO2S3`g01?[f0f2g01@MS3aQ2@g01@gS3bO2S3cQ1F!s9%AGf0f2O2Q3bO3dg01B3!t9$vf1O3O4S3di284__ff!w<$8i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!xs$;!sr$F!s+$of0Q3[O2!~g%f0Q3]!~`&O3!y'$;f0p,1SO1i2<7__arith!sz$<i2=;liafast_de!tF%=!s~+!~L%[O2S3e!#3l-!t,'S3f!w?$BRS3g!w6$f!s+$!~1'Rf0!~$&1H!$?K65O1S3h!$#D'!w]$i!#5l'C0S3jp+01Q!#89$i2>1z!us$>f4Q3ef0!#3E-QQ3e!#3=&!sj&Q!se%P!#<G%!{<-!{&$Q!{2&Q3OQ!zv&Q3Q!x_,SQ!zb$Q3UQ!zX$!yj:!uM%[O1S3!$%_%S3l!yr%!zKC!sW,m!sW%!z@$Q3_O7Q3`Q3d!y0%!x|%!xs%!xk9l!xk/m!xk:!x`%!xQ8lO2S3n!xQ/!sk'S3oO3Q!xL&o!xL0T!xL6p!uG'p!x5+DVS3qp+01S!wN%!x0&5Q3n!x01SQ3n!x0'!se&Q!s`%R!x0~!x0%!$Fs1<Q1kO1S3r!zX/s!s/'t!xLJ!sW+u!xLat!xL/u!xLUtO2S3v!xL/!sk'S3w!xL,w!xL0V!xL0KO1S3x!xB+F<S3yp+01U!xB3v!xB1UQ3v!xB'!se&Q!s`%T!s`&,3HspQ1EQ1ug01G`S3z!$Hq$2S3{Q1u!$HV$2^O2S3|O2S3}p,4HPBL!#<5$!#^9%2p,3Hcfg01I7!#]c$!$M&&!#^c1!su%3zO7Q1EQ3}Q1!$4i'!$Ij&3!v7$~Q3zO3S40!sH$Q!sw%Q!s=+1!u%$!$7P&3~O2!tz'p!$7L&42!sG'b!sG0!#QT+!sL$3O2S44O2S45O2S46!#Iw@]p+01`p+01[!#Iw8[!#IwX_!#Iw;^!#Iw<_!#IwK3}Q46Q1EQ40Q45!uYAap+0!t-&!uY9_!uYYc!uY<b!uY=!$'\L!uP%1EQ41Q44!uYAep+0!tI%c!uY9c!uYYg!uY<f!uY=!$$#L!uP%1EQ42Q43!uYAip+01l!t-$!uY9g!uYYk!uY<j!uY=!#}%L!uP%!t'+!se&!$`b%2h!$`]$47O!$a{-!sU;1H!$hw$48!s]&9!s]&4last!s`B3rO1S4:!s`&;!s`$!$C=7!#:S&!$C$$S4<!#:R,4=O2O1S4>!tsA2Q2:O1S4?O1S4@!tA&A!tA%3nO1S4BO3!sd9z!sT&C!sT%2SO1S4D!$CG&!y9Amp+020!su%!y98k!y9Yo!y9<n!y9=!#~+Ip+01e!v%0mQ!x}BnQ!xgEnQ!xQ$!wo7nQ!wQ$!wI4nQ!w;$!w3-!s_2o!tFFo!tF=o!tF:o!tF1!xQ@21p+024!s]%!xQ8o!xQX23!xQ;22!xQ<23!~dL!uf-21!veE22!ve<22!ve922!ve2!s]23!sx=3!sx:3!sx/!w]A5p+028!s[%!w]7!s=&!w]T7!w]<6!w]=7!w]X5!v?=6!v?:6!v?0!s[27!s[:7!s[,!vrA9p+02<!sY%!vr87!vrY;!vr<:!vr=;!vrX9!uz::!uz-!%&S,p+02>!$xF&N!#8W%E!ty,;p+02=Q!%'q+!v@$Q!%'F6!sq0X!sq&F!sq5Y!sq2!%&S2!sn0]!sn&G!sn5_!sn2`!#:PG2=p+02@!w#$!xR9;!xRY?!xR<>!xR=?!#:PK!tX&!v?'?Q!wl4>!wl2=!wl-!s`-@!s`5?!s`2>!s`&!vgA?p+02B!t8%!vg8=!vgY!$#T;2!$#T<2!$#TIS4H!|>'!u4$!v&%3gQ1:Q4E!|<$!v6-C!v6$S4I!s9,B!v9$S4J!v<CCf!w|$!#|r8!s=&S4K!v<T!#|u;2!#|u<2!#|u?S4L!z$-!sI$i2?2pc!s:$?!v00B!y@2A!y@'1EQ4IQ4J!v3BQ4E!v4-!uu$!tL/!wb&!t%$E!t9%!#X#$1V!#YG'p+02F!tE$!t:AG!t:&!#{Z8!s=&O3S4M!wHNf2!wE%S4N!wH6!#{]<2!#{]5S4O!~J8!wH&@3off!s;$@!v30X!v3,XQ1;!u{0!uBPQ1VO2S4PO1S4QO3S4R!uI2f1!ua%SQ!tx9i2A3ra'!s5$Ag01JOS4Tg01K0S4Ug01L>S4V!#\3$2Cg01MJS4W!u<$g01NT!u3$BQ1;!#[%$B!s6$!#y3&!s5%1v!s/;!#CO%!s3'3len!s?+bufp!sv'SQ2CQ1;O!%00%!s$/S4Xg01O1S4YO3S4Zg01P>S4[!{N$O1g01QLS4\O4S4]O3O2g01RVS4^!uH'Q4]Q2CQ4UO1O4S4_eQ4_g01ScS4`Q4UQ!ur+DQ!um%FQ4ZQ!t-%CO1Q!t%%aO3!sl'f0O4Q!t-+DQ4a!t-/beQ4bg01U7S4c!wm&!yr%GQ47O2S4d!#L/<2GQ49O2S4e!#G'0S4f!sP6;O2S4gQ4>O3S4h!sG6AO2S4iQ4BO3S4j!sG6CO2S4kQ4DO3S4l!sG51gO2S4mQ!%3F-S4n!sO6jO2S4oQ!%/|/S4p!sP6nO2S4qQ1tO3S4rQ3GO2S4sO2S4tO2S4uO2S4vO2S4wO2S4xO2fIQ4cQ4fQ4xfE!s1$hQ4wfA!s1$jQ4vf=!s1$lQ4uf<!s1$nQ4tp+02!s?%pQ4sp!#BR$cQ!tA$p+028Q1OO4!s$1!t},!wl$g01URS4y!y/&G!y/,D!y/+zg01V\S4{Q!$B>9!s%T3!{S$|O1S4}O1S4~O1S50O1S51O1S52O1S53O1S54O1S55O1S56O1S57O1S58O1S59O1S5:O1S5;O1S5<O1S5=O1S5>O1S5?O1S5@O1S5AO1S5BO1S5CO1S5DO1S5!#:W3!zJ$Q4yQ4zQ!u\5!s[%FO1S5GO1S5HO1S5IO1S5JO1S5K!st4g!st+g01WjS5LQ5Eg01Y8S5MQ4=O1O2S5N!s^4i!tT,!sY$Q5MQ3l!sT%O!sT4k!u&9!tc%PO1S5QO1S5RO1S5S!sd4m!sd0!sV%T!sL4o!sL1!sw$U!sL4q!u-61r!u-%!$uW&3G!#7^-O2O2S5WeQ5Weg01ZFS5XQ4z!z@%2Bg01[TS5Y!#m5$\4S5ZO2S5[g01]BS5\Q1;Q5ZQ2hQ5EO4Q2BQ5[Q!s=+48Q5K!s=6:Q5N!s=6@Q5O!s=51zQ5S!s=6fQ5T!s=6iQ5U!s=6mQ5VO4Q2CQ5[!#8G4S5]O3S5^eQ5^Q4cQ1EQ2ZQ1x!#_|4!s%~!s%j8!#a^+!#ah,5_!s=7!sI1`!sIC!s$AS5aO1S5bO2S5cO2S5!%%+$EQ2aQ1x!#=]+!sH%eO2S5!#9_$!$/k&1vO2S5g!$/n%!sM%hO2S5i!sM&!sB+1HQ3hO1S5jO2S5kO2S5l!sJ65_O1S5mO2S5nO2S5o!t=/!#;8&2S5p!xY$!#>{$1zO2S5qO2S5r!sU13le!sl$s!sT$3len!t2$`O1S5!sm$uO2S5v!s['wQ!%N<'!yY&5a!vE%wO2S5xO2S5y!uv02SO2S5z!vK$S!uv&{O2S5|!sM/g01]bS5}Q1;Q2yQ4YQ1vO4S5~O2S60Q1xQ5~!#gp6e!wr061O2S62O2S63!tS0!t#&!$<N$!t++64O2S65Q1xQ64Q!sc%6O2S67!sc7z!s^,8O2S69!s^$8Q1iO2S6:O2S6;!s^7{!s^,<O2S6=!s^$<Q!vP$6>O2S6?!s^7|!s^,@O2S6A!s^$@!s^&BO2S6C!s^7}!s^,DO2S6E!s^$D!s^&FO2S6G!s^7~!s^,HO2S6I!s^$H!s^&JO2S6K!s^630!s^,LO2S6M!s^$L!s^&NO2S6O!s^7!wN-PO2S6Q!s^$P!s^&RO2S6S!s^64!v6-TO2S6U!s^$T!s^&VO2S6W!s^7!v6-XO2S6Y!s^$X!s^&ZO2S6[!s^7!v6-\O2S6]!s^$\!s^&^O2S6_!s^65!v6-`O2S6a!s^$`!s^&bO2S6c!s^7!v6-dO2S6e!s^$d!s^&fO2S6g!s^72!s^,hO2S6i!s^$h!s^&jO2S6k!s^73!s^,lO2S6m!s^$l!s^&nO2S6o!s^74!s^,pO2S6q!s^$p!s^&rO2S6s!#Er$6tO2S6uO2S6vO2S6!sG$xO2S6yO2S6zO2S6{O2S6|O2S6}O2S6~O2S70O2S71O2S72O2S73O2S74O2S75O2S76O2S77O2S78O2S79O2S7:O2S7;O2S7<O2S7=Q4cQ2ZQ5c!$0\$p-0Q!$0_?g01^>S7>!$0d6g01^bS7?!$1$8!$1??!$09$vO2S7@g01_FS7AQ3Y!$0-%S7Bg01_mS7C!sk7f3O6S7DO7Q2WQ3TO1Q7BO8!$0c@i2B4__p!$<+$BS7E!up&!x2'f0O2f!%<Y%1vf!#T;'!$0t$!s+$BS7Ff!$De$!%<,;!%;8$i!#;z37GO2!$/+$7Hp!$G&%eO3!$1l/!wWIQ!wR9Q!wM:7D!$5iO7GO2S7IO3Q7Ag01`QS7J!sG$^Q11Q1qO1O3S7K!wn&!wH-!t3AYg01a4S7L!t5&5bO2S7M!x]+N!x,C!w}'O!w}+f1!wP%f0Q!v{+O2Q1xf!#?a$!x,7Pf0Q2Z!wF:O4Q4cQ5fQ7<!|3$aQ5e!$9i%7EQ!xi$2c!$3U++01a!x/:!s%%!tu$!s%'2BQ3Lg01a[g01bGS7Q!#H9$c0S7R!sG$|O2Q!s<$Q!s7&zO2!s1'yO2O3O3g01cYO2S7S!sv%Q7S!y?'O3O3Q!$Hk+dES7T!sr$!s+-!$H}$4O2f2g01dcS7U!#Xm$4f4!sC&3O2O4f1Q!s@+!z4Bg01eA!~]V!z3%!$IP$5O2S7VQ7IO3S7W!z6%eeS7X!sJ-QO2S7!zb'2UO2S7Z!$<<,!t:?7YQ7AQ7V!zq5!|W:!stA@Q7L!td'4O2S7[!tT'!s}B!}V;!#5886O6!uMHK!uML!tNQ7!tNC!#3>'7[O3!tY~Uf8!v%DW!tN<NO8!s$'!#8mBC4__x!#cf$Ci2D4__x3!s4$Di2E4__x4!s4$E!#48$i2F4__p!sV%Fi2G4__p!sV%GS7\!~c9!$>M$1of3!#4a%Rf2!{4$O2Q1uf2f!#qh%xQ1vf!#qr$f6Q1uf4!#54'Ef8!sj'f4!#5L,Ef:!s>&7!#5e25!#5e0!s+;!#5}&C!s+$D!s+$E!#67$!s+$F!s+$GS7]f0Q2ZQ!%R2$2U!$C4&7^p,!%qU'3PBL!#6%'fPf`fap!$=q&eO<!#6u5iQ7;!s/$gQ5hg01fHS7_!vS$ug01g6!s1,kO3S7`!#BF$7aQ3ag01hPg01i6O2S7bO4S7c!sq$lQ7:!sz'kQ7aQ!sC%d!s:$oQ79!sC'n!sC,e!s:$rQ78!s/$pQ5q!#8S11u!#PR'!$c+$O2!s7&p,5Hlast!#=n~!#=nK!~~$!$KY+!tv$!#=MSQ7LQ3^!s]'!#=:G!#=70f0!tL-!#=4%1z!#=46f0Q5p!vg@O4S7f!w\$vQ77!s/$sQ5u!we3!#Tc&3JO2!s1%p,4Hlen!w]~!w]PLQ!#B2/7O1!#:i'!w`R!#B&$t!xG,!whUxf0!vH$!#Aq't!wc;s!vk>O4S7g!wX$yQ76Q4cQ1wQ5x!wa3}!#Xw%p+02:!wU~!wU\9!wPaw!wPRS7h!wS41|!wS-w!#FF8if0Q1w!vk=!#6R%|Q75!s/$zQ5{!w#y!#=/@ZQ!#O<-Q!#Nq/!#BECAQ!#D1%!$YP'{O2O3S7j!w&Rk!#OQ/2U!#OQ0Q2Rf1!%x7$7l!w59mf0Q3|!%|B$a!#8'~!#8'P!#NES7j!{T$M!#7v`!#?@'Q7l!#N$9f0Q3{!#>I&Hsp!vR1S7n!z_%63Q7!s/%0Q62Q!#>-&Q7`Q5~O4Q7b!sN&7Q73!s/$5Q66!sN064!sN/;Q72!s/$9Q6:!sN18!sN/?Q71!s/$=Q6>!sN1<!sN/CQ70!s/$AQ6B!sN1@!sN/GQ6~!s/$EQ6F!sN1D!sN/KQ6}!s/$IQ6J!sN1H!sN/OQ6|!s/$MQ6N!sN1L!sN/SQ6{!s/$QQ6R!sN1P!sN/WQ6z!s/$UQ6V!sN1T!sN/[Q6y!s/$YQ6Z!sN1X!sN/_Q6x!s/$]Q6^!sN1\!sN/cQ6w!s/$aQ6b!sN1`!sN/gQ6v!s/$eQ6f!sN1d!sN/kQ6u!s/$iQ6j!sN1h!sN/oQ6t!s/$mQ6n!sN1l!sN/sQ3G!s/$qQ6r!sN1p!sN'!#}g4!s$5S7o!s;5!#aX-g01i\S7p!#~3%H!#~3+E!#~3&7qQ5DO2S7r!|k&r!|k$!$<p%!#bH&7pQ7qQ5FO2S7s!sO&s!sO>GO2S7t!sO&t!sO>HO2S7u!sO&uQ5j!sO;IO2S7v!sO&vQ5m!sO;JO2S7w!sO&w!$i'$!sO8PO2S7x!sO&x!#@^$!sO8QO2S7y!sO&y!#<]$!sO8RO2S7z!sO&z!ul=2xQ5RO1S7{O2S7|!sW&|Q61!sW=7{O1S7}O2S7~!sW&~!sWA}O1S80O2S81!sW%81Q1i!sW=80O1S82O2S83!sW&3!uc=2xQ82O1S84O2S85!sW&5!sWA4O1S86O2S87!sW&7!sWA6O1S88O2S89!sW&9!sWA8O1S8:O2S8;!sW&;!sWA:O1S8<O2S8=!sW&=!sWA<O1S8>O2S8?!sW&?!sWA>O1S8@O2S8A!sW&A!sWA@O1S8BO2S8C!sW&C!sWABO1S8DO2S8E!sW&E!sWADO1S8FO2S8G!sW&G!sWAFO1S8HO2S8!%+x%8I!sWAHO1S8JO2S8K!sW&K!sWAJO1S8LO2S8M!sW&M!sW'!$,%4!s$GS8NeQ8Neg01jfS8O!t7$BQ5Yg01l5S8PQ1;O2S8QQ5\Q!s4$Q5DQ5bO4S8RQ2BQ!s@0F!s@&S!s@4G!s@&T!s@4HQ5jO4S8U!s@4IQ5mO4S8V!s@4JQ1zO4S8W!s@4PQ5tO4S8X!s@4QQ5wO4S8Y!s@4R!tj&Z!s@37{Q61O4S8[!s@4}!s@&\!s@380Q1iO4S8]!s@42!tP&^!s@44!s@&_!s@46!s@&`!s@48!s@&a!s@4:!s@&b!s@4<!s@&c!s@4>!s@&d!s@4@!s@&e!s@4B!s@&f!s@4D!s@&g!s@4F!s@&h!s@4H!s@&i!s@4J!s@&j!s@4L!s@&kQ2CQ8QO1S8l!$2u2!s$GS8mO2S8neQ8nQ4cQ1!#t%+!#>H%GQ2yf0O3S8o!}/&o!#<L%S8ppB112!}i%!s_7!$'M$!sd%q!sd&q!sd+!&Na$2S8s!sg<z!sb%!#>h%8t!sb+u!sb'v!sb<{!sb%!#>%%8w!sb+!&EC%S8y!sb<|!sb%!#=B%8z!sb+{!sb'|!sb<}!sb%}!sb&}!#<C%S8~!sb&90!#|\$91O2S92O2S93O2S94O2!#q4$lTS95g01n2S96!s|$!vc$2Q8pepB0122Q4cQ8sQ94Q1;Q95!%2q$!sM,r!sM/vQ93!sM'q!sM0u!sM/yQ92!sM%g01oXS97!sR0x!sR/|Q91!sy'y!sM0{!sM-!u^$!uH$21<S98f0O1Q8~!sH'!#F@0!vm2g022]S99!#Ep%J!#Ep+G!#Ep&9:!zX'9!#=b%9;!wn&!zU999Q9:!zS09<!s_&<!s_G!zK%9!#>F%9=!sZG!zC%9>!sZ&>!sZG!z;%9!#>}%9?!sZG!z3%9@!sZ&@!z3&!sZ&!#;h0S9AeQ9Aeg023hS9B!w&&I!w&,F!w&+C!#4$22yQ5m!$@0$!s=0!$6p%!sB8z!s=9{!s=9|!s=9!|V$4Q!#5=0S9DO2S9EeQ9EQ1Og0257S9F!$P~%H!v9$CQ5Yg026FS9GQ2@O2O1S9HO4S9IeQ9Ig027RS9Jp,2fxQ22g028dS9KQ4}g02::S9LQ2CQ1@Q5ZO1O1S9MQ5]Q8mQ9Hp+02KQ4XQ4Y!vX&H!vX$Q1N!$ZI%IQ24g02;GS9NQ5MQ25O1S9OQ2BQ5ZQ4{!vT%!s4%5MQ1X!s4,S!sK-{O1S9P!s7-|O1S9Q!s7-}O1S9R!s7-~O1S9!sj-30O1S9T!t+'E!s/'K!s84!$HI'!$}f61<Q4?O1S9U!$+y19VO1O2!t>,50!uA+4{Q51!s402!s403!s404!s405!v/,!u2+U!s/'V!s/'N!s/'!vx-5;!so0<!s40=!s40>!s40?!s40@!s40A!s40B!s40CO1!z+$Z!$Hp4!s$;S9W!sA=XQ2Cg02<VS9YO1Q7{Q!{z%!#EU'!#ED'!#E3'!#Dz'!#Di'!#DX'!#DG'!#D6'!#C}'!#Cl'!#C['!#CJ'!#C9'!#C$'!#Bo'!#B^'!#BM'!#B<'!#B''!#Ar'!#Aa'!#AP'!#A?'!#A-'!#@u'8k!s/&!#3|/w!#3|=w!#3|8w!#3|8w!#3|8!s=7}!s=9~!s=830!s=9!to94!tA94!tA94!tA95!tA95!tA952!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=9:!s=9;!s=9<!s=9=!s=9>!s=9?!s=9@!s=9A!s=9B!s=9C!s=%!#I%X!s$cS9ZQ2CQ9G!#4]%YQ9GQ9G!#;^$[!sA2!s%&ZQ1;O2Q8PO2Q5Z!sQ%\O9S9!$gV'Q3a!#<V$=bS9^Q3M!$fd$2S9_Q5\Q!s9,Q9!$h2-9`O2Q1FQ9_g02?1S9aQ22Q9KQ4}Q3bQ9LQ9Mg02@8S9bQ1N!#<h$g02AJQ1;Q4XO2S9cQ9HO5!s{+8Q9`O3dQ3cg02AjS9dQ1!&J<$10f1!$mV$1FQ10f2O1f1f0!$r\&g02BHS9ef3f2O2Q!s/$1O2O3S9f!#mc$!sN%Q9e!&t&$!s/%0O2!sh&0f3O1!sA$!$o|%S9gQ9f!sB&4O1!t$$!sB&g02C2f2!tO%f0n20010!s#$12!s-%0i2H2b!$1B$Hi2I2b!$Cm$Ii2J1n!s1$JS9hQ!uW49gpB112H!s+$I!s+$JS9if0Q19Q4EQ1hQ1NO1S9jQ3aQ1;Q1N!wL%!uR$!sK%!uT$Q19Q9jO2O3dO4i2K1HpB212Kf4!'%1$f0OL!$qd-g02CVS9k!#E$%L!#E$+I!#E$'lg02DaS9mQ9]O1S9n!wG%EQ2?Q1FQ2@Q!&xy$2EkS9og02G9Q5]g02HGO2S9pQ9nO2O2Q2EO3S9q!$ar%!$tD'N!$tD4!tg%IPS9r!#DG%JQ9lQ9]O4!$vb4L!#C?%J!$vb2!$by$!u5$JZS9s!u5&tO2O1g02KbS9uQ9l!sb$g02LoS9v!sJ&wO!%4#&!#HO$!x%$1!$|]1!vT+M!vT,J!vT+xQ!vG0!un5O!un8Q!ui+KQ9x!ui:M!ui&K!ui:xQ!u\%Q9uQ9x!ss&!uJ9!$z^@!#G;&L!$z^8L!%&;C!$wv3Q1XO1S9yO3S9z!$zE8P!}z'{!v:/!#L~-!wU'f0!wQ3O!wQ,L!wQ+|!wQC!&fx%S9}!wT<MQ9|!wT:O!vC&M!wT:|!wT/|!ss&!wT3!u<0P!u<,M!u<+~Q9nf1!u<51d!#5L$S:0!uE&R!s5%1!ys>NQ9~!uE:P!uE&N!uE11!uE'~!uE/~!ss&!uE1!ykAR!t/&P!yk9P!ykJ!yU;T!ut%!%9lH!w9+R!w9,O!w9':3Q9nf3!w986!t4%4!tC&U!~'BQ!t5&S!t5,P!t5+5!wP:S!vG&Q!vG14!wP&:5!wP-:5!sP%!wP3!u057!u0%6!u0&V!s5%7!u3>R!u3&T!u3,Q!u3+8!u3:T!u3&!&j-15!u3'8!u3/8!sP%!u30!y[AV!t,&T!y[9T!y[bX!v4%9!y[H!w#29!sb%:Q!se3!vs0U!vs&W!vs,T!vs+;!vs:W!ul&U!ul18!vs';!vs/;!sP%!vs1!tQ/V!tQ&X!tQ,U!tQ+<!tQ:X!tQ&!&m019!tQ'<!tQ/<!sP%!tQ-!xDAZ!t'&X!xD9X!xDb\f!%EdJ!vB+X!vB&Z!vB,W!vB+=!vB:[!u=&Y!u=1<!${t&W!sK&!sx'X!sx+>!v\/>!sj%!v\0!t93\!t9&!&o,$S:?!t<+=Q1h!#]T$:@!sH,O3S:Af!%}W$2!su&!s[3!tq+\!tq,Y!tq+BQ9O!tq+B!t$&CQ9!&r&%!tv:]!tv&!%gT1>Q!tk%!%gT&!wa%e!xC$:AQ9hQ!#G+&26Q:@!#F|%25!#F|126!#F|':@!#F|%!#Fw$S:C!}P'G!sP$5!'KK+25!'KK$:@O3S:D!%Ay%:@!yJ$!u73_!u7&]!w/&E!u:+@f0!s?,O3i2L1b!v~$Lf1Q26f0O6!su5^!su&\!v-1?!{P&!s=%O3g02N8S:F!|B>`!sp&^!|B9^!|Bbb!|BGf@Q4c!yd'!v8-!tR&]!tR-!'F|5@O4S:!$uO$cf@!#OV+:Q1df@Q28O2S:H!%8g,S:I!sJ3;O2S:JQ4QO3S:K!sD3=O2S:LQ9yO3S:M!u_01dfB!#7W$N!uh&a!uh5S:OO2S:PO2S:QO2S:RO2S:S!%f$$cQ:GQ:SQ!%:p,f@!%:m$:T!u+0U!tf249O2S:V!%:m1:W!sM3!uS$X!%:j$:Y!sD3AO2S:Z!%:g$:[!sA0CO2S:\!%:a$:]O2S:^O2S:_O2S:`!{V&!uk%_!%at%:!sf%f0!u/-!{3%S:afaQ:Tf8Q47Q3a!#O_$Q47Q2D!xz%S:bO6!v-$WQ:_!t,39!t,5!uj+!t0'cf]Q:Vf8Q49!t0-9!t0-d!t0&YQ:^!t03;!t014>!t#,efYQ:Xf8Q4;!t#-;!t#-f!t#&[Q:]!t#3A!t#2B!t#,gfUQ:Zf8Q4A!t#-A!t#-hO6!sv3C!sv2D!sv,ifTQ:\f8Q4C!sv-C!sv-jO6!#w%':Ge!z5$!|E%:R!zB21gO2S:k!%@00:l!yW21jO2S:m!%@,1:n!sJ0nO2S:o!%@#$:pO2S:q!uL2!'Mb$!xO1!tC'!uT'rp+02UQ:kf8Q1g!uW,1g!uW-s!wP&nQ:p!t23j!y[6!u%'!t3'tp+02QQ:mf8Q1j!t3-j!t3-u!w\4!'Ka$!t&-t!sy,vp+02PQ:of8Q1n!sy-n!sy-w!w_%!wT&!w_$:IQ:Qg02NRS:xQ1:Q:H!#<O/_!#<O+\!#<O'yg02O0S:zQ9XQ28!t,$1!}E+f<Q28O1S:{Q3a!t~$!}^'2S:|O6Q:I!uO'!s?&Q:aQ:|!x<'!s;'!~=,eQ1dfA!t8$f0O6S:}i2M1ApB212M!u<$KQ:PQ!u7&J!#Co&yQ!tp&;!tp+!$z-&9VO2S:~O1S;0f<Q2;O1S;1!t~&;0O2O6!t]&:JQ;0!%Wd';0!wG/4Q!wG'g02P:S;2Q1;!u:%Q1hQ:~Q4P!#^M&:!#7T$Q1hO2S;3!&0ps9VO!&0:?rO2O3S;4!s6'!sU$!$ru'!&03M9VO!&03+1rO2S;5!su&pB!&06:O8!vm&;!vT%!x@';O2S;6f0O6!x;-MQ:O!x;'L!x;4=!x;&9yf<Q2=O1S;7!x#&9yO2S;8O6Q:M!ww&9y!ww/9y!ww'Q;!t`'9y!s=$!t`'=O2S;9!t`-2?Q2Ff:f1g02PWf1Q2DQ2DQ3cf0O5O2i2N2Hr!s{$N!s+$0S;:!$LM0i2O3Hms!sv$O!#C{$i2P4__rc!s4$P!s^$Oi2Q4Hinv!s4$Qf1f0O2n211100001012!s/$0!#G@$Ki2R3Hf!tG%R!sSES2H!'\V$S!sRC!s+$1!sL'0!sL-122000i2T1e!u-$Ti2U4Hsok!s4$Ui2V3Hfb!s3$Vi2W3Hv!s3%Wi2X5Hpin!uy%Xi2Y4Hsc!y7%Yi2Z4Hsc0!s4$Zp+02F!wD%!t[$!s51!td+0!u2:+02C!sU5!ua;!#E<$!%jz0?Q!%jl3>!%jl1=!%jl8?Q!%j^3>!%j^1=!%j^-!tG2@!tG5?!tG2>!tG9@!tG5?!tG2>!tG+Q!%er$!se-A!tG5@!tG2?!tG9B!s`5A!s`2@!s`&!#S\@Ap+02D!t8%!#JB7?!#JBC!tc$!%fE2CO!%fE:BO!%a{;C!#T2HS;;f!%i[,D!v&%!%i[%!#:h$!v6-E!v6$S;<!s9,D!v9$S;=!v<CE!%i[$C!v99!s=%S;>!v<TG!v<<F!v<=G!v<?S;?!v?/@!sL'!%iX3D!y=2C!y='1EQ;<Q;=!v0BQ4F!v1-!ur$!tI/f!%iX,G!t9%!%fK%Y!#:l'p+02H!tE$!t:AI!t:&G!wE9!s=%S;AO3S;B!wH=!%iA7J!w-=K!#OJ5;C!w1/DO!%iD1!s4$@!up0Z!up,!%2/$!u`-!t|?!yF4Q1YO2S;EO1S;FO3S;G!uK$SQ;CO2S;H!|-5!s-$AQ4T!%e|/EQ4z!xW$!%eX'EQ4z!#}T,;IeS;JQ;IQ!%f^1FQ7qO!%fD9FQ7q!sj/KeS;LQ;KQ!%fB1I!#RS$;M!#E3,!ue,!sJ+9O2S;N!#RS1;O!sP6;O2S;P!#RV$;Q!sG6AO2S;R!#RY$;S!sG6!v]$T!#R_$;U!sG51gO2S;V!#M80;W!sO6jO2S;X!#M;1;Y!sP6nO2S;Z!#MA$;[!$Ip$;\O2S;]O2S;^O2S;_O2S;`O2S;aO2f!vh$;OQ;afG!s1$QQ;`fC!s1$SQ;_f?!s1$UQ;^f>!s1$WQ;]p!#;\$cQ;YQ;\p+02;!s4$[!%fB%:!%fB?!wl$Q4yQ9CQ!%c^4!wf$!sD'!%c-3;P!sD-!%bl3;R!sD-!%b\3;T!sD-!%b<3!wQ$!sD'!%b43!wF$!sD'!%b+3;Z!sD-!%at=;beQ;beQ5XQ9C!wz%5]O3S;ceS;dQ;!%1&$dQ!%K&3!$~~'!%Fy+gO!$w+5Q7OQ!%C%1!sN2!$le$!%C%Nc!t79\Q!%4u,!%4h=Rfbfc!sn$!t\%!%4h;!%3x-!%3g-!%3V-!%-{-!%&LR<!u>9hQ!%#24<O!%#2IQ7kQ!${b/!vK37nO4Q!$p%BQ7pQ9:!$ob$;eO2Q1xQ;e!$kz99:!$ob$;f!sO&f!sO>!~_$g!sO&g!sO>HO2S;h!sO&h!$ob99:!$ob$;i!sO&iQ!$ob89:!$ob$;j!sO&j!$ob99:!$ob$;k!sO&k!$ob99:!$ob$;l!sO&!%VI$!sO9RO2S;m!sO&m!ul=7{O2S;n!sO&n!$o%99:Q7}O2S;!$]&%;o!sO=80O2S;p!sO&p!$oJ99:Q8!~m$!$]>%;q!uC=84O2S;!$ug%;r!sO>6O2S;!$ug%;s!sO>8O2S;!$]}%;t!sO>:O2S;!$ug%;u!sO><O2S;!$ug%;v!sO>>O2S;!$^d%;w!sO>@O2S;!$ug%;x!sO>BO2S;!$ug%;y!sO>!|k$!$_K%;z!sO>!|k${!sO&{!sO>!|B$!$v0%;|!sO>!{q$!$`2%;}!sO>LO2S;!$vQ%;~Q!$n2`<0eQ<0eQ8O!t&$mO2S<1eS<2Q<1Q!$eU7I!$]{&<!$vs%<3!$bk&<4pB!$eU<I!$^$/<!$w$%<5!sd+6!sd%S<7!sg<!$^0$<8!sb&8!sb+9!sb':!sb<!$^8$<!$`%%<!$`%&S<<!sb'=!sb<!$^@$<!$^t%<!$^t&S<?!sb'@!sb<!$^H$<!$vJ%<A!$eU&<B!sb'C!#Bc$<DO2S<EO2S<FO2S<GO!$d-%Q!$eK$I!$cZ%<4!$cZ,<7Q<GQ!$eK-!sM+6!sM/:Q<FQ!$eK-!sM+9!sM/=Q<E!tC'7!sM0<!sM/@Q<DQ!$eF-!sM+?!sM/C!#cl%!$eA%<B!$eAGQ99Q9l!y}+H!vW&H!$bUCl!yx1!$xH%<I!s_G!yp&J!sZ&J!sZG!yh&!$y#%<K!sZG!y`&L!sZ&L!sZG!yX&!$y^%<M!$dz?<NeQ<NeQ!$du'K!#l3+!$aC$O4Q9!z%$OeS<PQ<OQ1OQ!$c&'!$Ea$HO4S<QeS<RQ<QQ!$bk+!$Lx%9LQ!$bT1M!$bT/!$DV$Q1X!#SE%KQ24Q9NQ!$bG=ZO!$bG3!$b?'!$b7'!$b/'!$b#'!$aw\!$az&!$ao3<SO1O2Q!$^H=<T!$,%&Q7{Q!$Qu,!$Qe,9\O9S<U!$QE-!$Q03!sE,O4S<VO!$Q0%Q!$Q'6Q9bQ1X!w:'!$Pq3<V!$Pq$!$,j-4FQ9y!#nA&XO!$Mh1F!$Mh+y!$,j/!$Mc:!$?4+N!yi,K!#rv&<WQ9mQ<UO1S<X!$MY7Q9oQ9pQ<XO2!$ME&<YQ!$G,0Q!$7g-LQ<WQ<U!$416N!yo&!$I03!#My$<WQ9s!t[&Z!$2+&<!$Oj%9v!s@&[O!$LuH9|Q!uI0<YQ!$GqB!u+9O!u+&!$Gq<!t|,!$Gq&!tt:!#]M@P!t7&N!#]M8!s=%S<\!#al>!#['$!#Qr$!$LJ%ZO1S<]O3S<^!#]N2!$H]2S<_!#4E-!#`&-!yb1Q!yb,N!yb+`!w74!t7+!#Wn$S!#^_$S<a!wN<OQ<`!wN:Q!v=&O!yT:`!wN-<`!ss&!wN3!u<&:3Q<X!$L#,!tz+:0Q:!tq$b!tq<P!sd$!tq8R!tq&!$Jd1!$Km&:3!tq-:3!sP%!tq2!y9AT!t/&R!y99!s=%S<c!y9E!x{6!$H=1S<d!x{:9kQ:8Q<X!$KM,!v_,!$KD&W!x['e!vh<S!yd&U!yd,R!yd+f!w&:U!uy&S!uy1!$KG&<f!xu/f!sP%!w&3!u&36Q:9O3S<g!ty<T!ty&V!ty,S!ty+h!ty:V!ty&!$J-1!$K5&<h!ty/h!sP%!ty0!x{A!#=>&V!x{9!s=%S<i!x{W!x2%Zf1O2S<j!y/3k!y/:!vs0:Q<jO3S<l!vs<W!vs&Y!vs,V!vs+m!vs:Y!ul&W!ul1!$K5&<m!vs/m!sP%!vs1!tQ/XQ:=!t7:Z!t7&!$In1!$Js'=!~'/=!sP%!t7-!x&A\!t'&Z!x&9!$G`%<n!x&]!+7G5S<o!~0;!v-'ZQ:B!v-:]!u%&!$GT1!$J_0]!x9,Z!x9+p!wY/p!sj%!vH0!t93^!t9&!$EH$S<q!t<+=!$Hj%!s@'rO3S<s!$JZ1!sV0!tl/^!tl,[!tl+t!$JZ,<t!t'&!$JZ/S<u!tt7_!tt&]!v/1!$J]&!$Hc%<vO!$J`/<sQ:CQ!$IPBa!t&&!'1E$S<w!t,+!$IP%!s?'x!$/E&!$IN=`!ss&!$H\1?!$H\/S<yO3Q!$IL?b!sn&`!zs9!s=%S<z!zs]d!zs7{!zs5!$IR-!v:/!tX&!v;'|!tX%!$I>2!$Hx-:JQ;FO3S<}!s:-LQ!#Ag$~!tt0!$H['!'4f5S=0O2S=1O2S=2O2S=3O2S=4!$H[,=4!s/$UQ!$Fc1a!$Fc$:afcQ:TQ!$F,<a!$F,$:cf_Q:VQ!$EL<a!$EL$:ef[Q:XQ!$Dt<a!$Dt$:gfWQ:ZQ!$DD3a!$DD$:ifVQ:\Q!$Cl2S=5Q!$Co+=3!t3$lQ!$Bc1a!$Bc$!$BE$WQ:kQ!$B'<a!$B'$!$Ad$SQ:mQ!$AJ3a!$AJ$!$A4$RQ:oQ!$@r2S=!t+%IQ=2Q!$@p7a!~e,^!~e'=7Q:zQ<T!$@k4Q:{Q!$@S&:}pB!$:S&<}Q=1!$?h2!sm,!$?h4<SO2S=8O1S=9Q!$?a'=9!$?a0=9!$,j'=9!un$F!$:h$;F!~I'Q!$?\1=8Q;EQ!$?Hu<S!$?H0!$?2+Y!$?2Z<SO2Q1oQ;5!sk&!|N$!$?$@=9!us$eQ!$>v2<~Q=0!$>v2!wI,!$>v&<]Q!$>o'<]O2S=:O6Q<~!w,&<]!w,/<]!w,+=!s<&Q<]!s=$eQ!$>e/!$>32!s=$!$>+%!s+$!$=|%!s+$Q!$<sGR!sLH!$=gc!tl$T!s+$U!s+$V!s+$W!s+$X!s+$Y!s+$Zp+02H!$=30H!$=3PE!$=3R!#7+%p!$:F$!$;,2@!$;,1?!$;,+!s`/B!s`5A!s`2@!s`&Q!$7|3G!$7|+G!y1$!sl-E!sl$S=!$3Y,D!so$S=<O2Q!$5W@!tN0C!tN'1EQ=;Q=<!$5WCGp!$5WL_!$2e+_!}9+!x,$!tE$!$5WC!t:$!$5W%;AO3S==Q!$4-G`!tG,`Q!$4-1==Q1!$4-M_O2S=>O1S=?O3S=@Q!$3{=!$3G$!$2a$!$&O$!#ou$!#dZ$!#d@a]!v-&!#d@E`!#d@~!#d@5!'Ei+S=A!#d1B=B!#d1I=C!#d1?!sE,O4S=D!#d1D]!#d1;=D!#d15G!xs$]O1S=E!#d9&]!#d92G!#d9'=E!#d9K!#cw$=CO1S=F!#cw>=FO!#cw'=G!#cwC=C!#cw9!yN$!#cw?!t[%H!#cw5!s@%I!#cwL!uI0=G!#cwC!u+9O!u+&!#cw<!t|,!#cw&!tt:!#cwC!t7$!#cw%!#c`@=@!#3+,!#c`$`O1S=JO3S=KQ!#c@D<`!v>4!#bgB!v>9Q!u,&!#bg<!x<-!#bg%!v>4Q!#bg'=F!#bg,=GQ!#bYB!tc9R!tc&!#bY<!tc,!#bY&!tc2!#bYC!t/$!#bY%!#bB@!ws%=KQ!#azA=F!#az,=GQ!#ac?<f!ur:U!ti&!#aI<!wW-!#aI%!ur3!tQ,!#a;><h!tQ:V!tQ&!#`y<!tQ-!#`y%!tQ0!#`yC!t,$!#`y%!#`b@!wC,!#`6==GQ!#`$?<m!u`:Y!tY&!#_f<!u`-!#_f%!u`1!#_f3!t79Z!t7&!#_f<!{8-!#_f%!t7-!#_fC!t'$!#_f%!#_O@!vo,!#^~H!uF9!#?'&!#^~9<p!vW/!#^d%!uF0!sw3^!sw&!#^J%=LQ<rO3S=M!#^M1=LQ!#]W;!sg$!#]W%!#]@2=M!#]@I!sk$!#Yj%=NQ!#]&J!s]$!#]&%!#\kG!sW$!#\k%!#\T@!wx,!#\'A=NQ!#[lI!#EZ$!$Ox,:LQ!#9s$PQ!#[C$QO2S=RO2S=SO2S=T!#[C-TQ!#X{0SQ!#WL+R!#WL2!#Qx$=B!#W2L=OQ=Q!#W28=B!#W26=AO2S=UO1S=V!#W2,V!#W21V!#W2+V!#S'-=?!#W2;UQ=>!#W2v=A!#W2:_!#W2Z=A!#W2+_!#W2JV!us$!#W24!xu$!#W28=B!#W2+=J!#W2+=JO2S=WO6Q=P!w,'J!w,0J!#W2+W!tO'J!s=$!#W2~!#W2~!#W2~!#W2r!sD-2!s/$!s'$!sFCi2[2K!#3q$[i2\3K2!s3%\!tA+!tp:i2]3K2!%YT$]!tnCi2^2K9!s2$^!v{7!sR1_2K8!s2$_!sR=i2`3Hf!y>%`i2a3HfS!s3$a!vyCi2b3_H!u/%b!sSEc3_H!s3%c!sSEd2_H!s2$d!sR=i2e4Hcf'!y=$ei2f5HPBL!s5%fi2g4Hsp!s4%gi2h3BL!#3#$!+6e$Ki2i3TD!s9%i!s9'j3T!sL&j!s9%!sX%i2k3BL!$wj$k!sX-ji2l3T!s?&li2m3Cp!%;v$mi2n5C594!uH%n!uhEo5C593!ze%o!xIEp3C1!sS%p!sSEq3C!tW&q!xw?r1a!u@$ri2s3_H!z~%si2t2M!y6%t!t9Eu2M!yU%u!sRC!s+$b!sLHc!sLHd!tlEv3Ha!$|8$v!sSEw3Hs!'Yk$w!sS'!}M7212!sy%di2x2HD!s2$x!t,Ey4HPB!'T\$y!sTEz3HS!sS%z!x1?{3H!{h&{i2|3HG!$~J$|i2}2MF!s2$}!t;E~3HAG!s3$~!sSD303HRCpB0130!sSE12HB!sR$1!vq=i323HF!u<$32i335Hbufp!s\$3i343P2!su$34i353P19!s3$5!tJE63P18!sS$6!sSE72H!yl$37i382H!vY$38i395Hcase!s5$9i3:1X!s1$:i3;1m!s1$;i3<2m1!s2$<i3=4regs!s4$=!t'$A!s+$@!s+$?o").
Qed.

Local Ltac frw a Hr := rewrite (a _ ) by (eapply reg_in_sub; [|exact Hr]; reflexivity).

(* [comment removed for export] *)
Lemma trees_phase : forall regs m1 m X,
  FI m1 m X -> KR regs -> KR3 regs -> 0 <= bufp < 2 ^ 64 ->
  let X1 := build_tree X TL in
  let X2 := build_tree X1 TD in
  let mcl := ds_l_max_code X2 in
  let X3 := scan_tree X2 TL mcl in
  let mcd := ds_d_max_code X3 in
  let X4 := scan_tree X3 TD mcd in
  let X5 := build_tree X4 TB in
  bt_safe X TL -> bt_safe X1 TD ->
  (0 <= mcl /\ mcl + 1 < 573) -> (forall i, 0 <= i <= mcl -> 0 <= Len X2 TL i <= 15) ->
  (forall i, 0 <= i < 573 -> 0 <= arr_get (tree_dl X2 TL) i < 65536) ->
  (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc X2) i < 65536) ->
  (0 <= mcd /\ mcd + 1 < 61) -> (forall i, 0 <= i <= mcd -> 0 <= Len X3 TD i <= 15) ->
  (forall i, 0 <= i < 61 -> 0 <= arr_get (tree_dl X3 TD) i < 65536) ->
  (forall i, 0 <= i < 39 -> 0 <= arr_get (ds_bl_tree_fc X3) i < 65536) ->
  bt_safe X4 TB ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f__tr_flush_block + 0x120)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f__tr_flush_block + 0x3b4)) : word) m' s6p_rom)
    /\ FI m1 m' X5 /\ KR R /\ KR3 R
    /\ (forall r : reg, reg_in r [1; 5; 6; 7; 10; 11; 12; 13; 14; 15; 16; 17; 28; 29; 30; 31]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL Hlast Hlen Hsp.
  intros regs m1 m X HF HK HK3 Hbufp. cbv zeta. intros S1 S2 Hmcl Hl15 Hdl1 Hty1 Hmcd Hd15 Hdl2 Hty2 S3.
  (* [comment removed for export] *)
  destruct (g_blk ((waddr! (AddrP.f__tr_flush_block + 0x120)) : word) 857 (addr! (AddrP.f__tr_flush_block + 0x12c)) regs m1 m X ltac:(left; repeat split; reflexivity) HF HK HK3 Hbufp)
    as (R0 & Hms0 & HK0 & HK30 & A10 & A11 & A1 & Hfr0).
  destruct (call_bt R0 m1 m X TL ((waddr! (AddrP.f__tr_flush_block + 0x12c)) : word) HF S1 ltac:(apply ret_ok_even; reflexivity) A10
              ltac:(rewrite A11; f_equal; cbn; lia) (proj2 (proj2 (proj2 (proj2 HK0)))) ltac:(rewrite A1; apply bv_eq; reflexivity))
    as (R1 & ma & Hms1 & HF1 & _ & Q2 & Hfr1).
  assert (HK1 : KR R1 /\ KR3 R1).
  { destruct HK0 as (K8 & K9 & K21 & K22 & K2). destruct HK30 as (K18 & K19 & K20). unfold KR, KR3.
    rewrite !(Hfr1 8%bv eq_refl), !(Hfr1 9%bv eq_refl), !(Hfr1 21%bv eq_refl), !(Hfr1 22%bv eq_refl), Q2,
            !(Hfr1 18%bv eq_refl), !(Hfr1 19%bv eq_refl), !(Hfr1 20%bv eq_refl). repeat split; assumption. }
  destruct HK1 as [HK1 HK31].
  (* [comment removed for export] *)
  destruct (g_blk ((waddr! (AddrP.f__tr_flush_block + 0x12c)) : word) 881 (addr! (AddrP.f__tr_flush_block + 0x138)) R1 m1 ma _ ltac:(right; left; repeat split; reflexivity) HF1 HK1 HK31 Hbufp)
    as (R2 & Hms2 & HK2 & HK32 & B10 & B11 & B1 & Hfr2).
  destruct (call_bt R2 m1 ma _ TD ((waddr! (AddrP.f__tr_flush_block + 0x138)) : word) HF1 S2 ltac:(apply ret_ok_even; reflexivity) B10
              ltac:(rewrite B11; f_equal; cbn; lia) (proj2 (proj2 (proj2 (proj2 HK2)))) ltac:(rewrite B1; apply bv_eq; reflexivity))
    as (R3 & mb & Hms3 & HF3 & _ & Q2' & Hfr3).
  assert (HK3' : KR R3 /\ KR3 R3).
  { destruct HK2 as (K8 & K9 & K21 & K22 & K2). destruct HK32 as (K18 & K19 & K20). unfold KR, KR3.
    rewrite !(Hfr3 8%bv eq_refl), !(Hfr3 9%bv eq_refl), !(Hfr3 21%bv eq_refl), !(Hfr3 22%bv eq_refl), Q2',
            !(Hfr3 18%bv eq_refl), !(Hfr3 19%bv eq_refl), !(Hfr3 20%bv eq_refl). repeat split; assumption. }
  destruct HK3' as [HKa HK3a].
  (* [comment removed for export] *)
  destruct (s1phase R3 m1 mb _ HF3 HKa (proj2 (proj2 HK3a)) Hmcl Hdl1 Hl15 Hty1) as (R4 & mc4 & Hms4 & HF4 & HK4 & Q10 & Hfr4).
  assert (HK34 : KR3 R4).
  { destruct HK3a as (K18 & K19 & K20). unfold KR3. rewrite !(Hfr4 18%bv eq_refl), !(Hfr4 19%bv eq_refl), !(Hfr4 20%bv eq_refl). repeat split; assumption. }
  (* [comment removed for export] *)
  destruct (s2phase R4 m1 mc4 _ HF4 HK4 (proj2 (proj2 HK34)) Q10 Hmcd Hdl2 Hd15 Hty2) as (R5 & md & Hms5 & HF5 & HK5 & _ & Hfr5).
  assert (HK35 : KR3 R5).
  { destruct HK34 as (K18 & K19 & K20). unfold KR3. rewrite !(Hfr5 18%bv eq_refl), !(Hfr5 19%bv eq_refl), !(Hfr5 20%bv eq_refl). repeat split; assumption. }
  (* [comment removed for export] *)
  destruct (g_blk ((waddr! (AddrP.f__tr_flush_block + 0x3a8)) : word) 905 (addr! (AddrP.f__tr_flush_block + 0x3b4)) R5 m1 md _ ltac:(right; right; repeat split; reflexivity) HF5 HK5 HK35 Hbufp)
    as (R6' & Hms6 & HK6 & HK36 & C10 & C11 & C1 & Hfr6).
  destruct (call_bt R6' m1 md _ TB ((waddr! (AddrP.f__tr_flush_block + 0x3b4)) : word) HF5 S3 ltac:(apply ret_ok_even; reflexivity) C10
              ltac:(rewrite C11; f_equal; cbn; lia) (proj2 (proj2 (proj2 (proj2 HK6)))) ltac:(rewrite C1; apply bv_eq; reflexivity))
    as (R7 & me & Hms7 & HF7 & _ & Q2'' & Hfr7).
  exists R7, me. split.
  { eapply msteps_trans; [exact Hms0|]. eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|].
    eapply msteps_trans; [exact Hms3|]. eapply msteps_trans; [exact Hms4|]. eapply msteps_trans; [exact Hms5|].
    eapply msteps_trans; [exact Hms6 | exact Hms7]. }
  split; [exact HF7|].
  split.
  { destruct HK6 as (K8 & K9 & K21 & K22 & K2). unfold KR.
    rewrite !(Hfr7 8%bv eq_refl), !(Hfr7 9%bv eq_refl), !(Hfr7 21%bv eq_refl), !(Hfr7 22%bv eq_refl), Q2''. repeat split; assumption. }
  split.
  { destruct HK36 as (K18 & K19 & K20). unfold KR3. rewrite !(Hfr7 18%bv eq_refl), !(Hfr7 19%bv eq_refl), !(Hfr7 20%bv eq_refl). repeat split; assumption. }
  intros r Hr.
  rewrite (Hfr7 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity). rewrite (Hfr6 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr5 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity). rewrite (Hfr4 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr3 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity). rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
  rewrite (Hfr1 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity). apply Hfr0. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.
End Walk.
End FXG.
