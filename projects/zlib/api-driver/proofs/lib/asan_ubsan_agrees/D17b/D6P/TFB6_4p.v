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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import TreesRod6p Callee6p TreesApi6p FillWin6Dp CompressBlk6_1p CompressBlk6_4p BuildTree6_10p TrFlushBits6p TrStored6p TrInit6p SendTree6_1p SendTree6_5p TFB6_1p TFB6_2p TFB6_3p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_TFB6_4p () := KReplay.lz_vm "#$eZC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tV/!vV4Z00C!tR[4D17b3D6P7TFB6_1p2FI!ssnKR!v^25Logic2eq00C8!vV[PropExec4getrK!x2D!yG>1Z!y@/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zw!sp_8DSLayout6p_strm!w=83and00C56Stdlib6ZArith6BinInt1Z2le!vH@1!s`>t!sB<3powC!|1k6ZIface7arr_getC!}1x?ds_dyn_ltree_fc!uQ=add!sC=mul!sC=sub!x]_7BitsLib2BR!}da2DP5DPImg5psegs!~Ye:TreesRod6pAtrees_rod_clear6p!ui_6MemRel9!s7$_out!#4Ul3GFB!tif6mappedC!}18notK!#9AB2!#6'9x00I!#6'Z6CatSim6msteps!#6tgmks!wCf6Segs6p7s6p_rom!#<V;4bool00C!sF<negb!|w=eq!|w`9!#7H$Tac6reg_in!x3<4list!#9D3!sF31K!u^A2!~tg3BRH!#9Cg8dsl_SIZE!sth=p_pending_buf!{R9or00!}Af;sub_franges!vpg6BR_out!u}h;dsl_scalars!swh:dsl_arrays!#;Wk9TreeM!s0$tree_len!t{i9dsl!xu$A!w^g8BR_cells!yJf4cell!}U<3na!~<?!sE$1!#?vx:ds!|G'!t/y9ds_bi_buf!t-y;!t-%valid!wof5!x`%!tyx>!w2,!v-$!zb_!|Q$em9!}Q%_fcK!u%x7!}W$id!z=n!~\,4toff!s~v5tsizeC!v/~fc!x'odl!tz~_dl!y1~_id02!t-~_id03!#B_;>pow_pos_nonnegI!#Ss<!#QO<:pow!sf+!sJ&9micromega:ZM!s1';!s_%!uV$!#ZY=!#Bi$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!#GV>!uq$1!vX<8B!uJ&C!yI@CZ!sT$Checker_sound!#[X72eq!#I4C1!t:A=!t:0C!yw<4fin!#PU88eq_ind_r!#XH~!#XH&!#5Jz!t4'd!t4~te=ds_bl_!t2c!#X#1Api6p9TFB_FRAME!s}p:call_frame!s~e?CompressBlk6_1p8pb_smal!w4m;LmatchModel2p!#T1<8eqb_spec!#4t;7reflect00!|n,5Lists7ListDef6Forall02I!#Dm^!#Tz$8sidecond!#Pxa!st'c_denot!#Vdh3mkE!#X9;3app!#WsiNoVal!#`}e!#_%'tfF!uxjF0'K!xTo5!st_!#kh,4e!#;D$!sto2!stp1!stp9!stp>!xBp1K!#yi?5Instr;branch_!sX$!w0q;!stp4!#ekd3rdn!#h-C1!#}?:?!s<26BvBase=bytes_le_to_Z!#:2t9pb_read4m!#GuE8!sJF5!#E'H3!sMI5!#J??3!sD@!#GnE5!sIE7!#<C;7add_0_rC!zFi2edK!#F9?!#Mp/2!v^D5Psatz06!sOK4!v&>3Pol!#}ZA3!t6K2!u\N1!z/F6!x2E4!smF!#SE<6modulo!sF<9mod!#C^$!#AqB1!#@{e9scs!#@|n=!tj%_of_rev!#N573and01C3!$&f$7tactics<f_equal_hel!#AIi7pins_ok!#Sr<prod00I!#8Hn0K!t<A1C!xD:3nth!sB,7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&e!z6<;le_preorder!vP<:comparison!u`>!sL/2!#4~jvv!y+i8vb_goals!u[<3nat!$6?]!#Ml>8pb_range!#S$~!#S$$fc!t2l8TreesTab>bl_!y7$_bound!xIj3vf1!xJjf!xJ&!#3Girg!su$!#QYe6regi!|C$!srm1!#;jJ5!sOK7!#9He7flat_ok!#RR<s!yPa!u|'sok!t5@fs!#:ri8!xu&!ylj;symex!#bv$!#T]j3p2dC!yqf9sym!$E6%1!{\gsentry!#<Q`!ti5!#[+f3run!x>j!uZ$!ti%!zL<6length!$I&=N00!$E2@;bv_unsigned!sPA5bv_eq!~&gregs_ok!}eh_reg!#7?jchanged!stjsr_pi!$/4`!u\&5sr_i!#54ginv!w?i4s_pc!snf9mem!#JHd!vF+_log!#qL9x!#GK-!#p91tra!woh6s!$JM$!yWh:!$>G$_sub!#P%E7!#{x75False!$@d3!sC%9!sC$_in!$J{=opp!#f{l8fbh_strm!#ouo7fb!s{a!#F{?<cs_data_typ!$,^zds!u7%!z?bAux8cell_mo!x@=6of_na!$SM<7mod!sg@=mod_pos!#H{d!$D,0strm!#d\o<!vn`!$8Q$<!vn$read_a!~5`!tl-6szwrap!}I85proj2C<!}$i4p3FXG4Walk@!tC%32_u64_is2!tM86!#~u$!ti=1".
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
Local Abbreviation dC := TFB6_3p.dC.
Local Abbreviation dt1 := TFB6_3p.dt1.
Local Abbreviation dt2 := TFB6_3p.dt2.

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
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.TFB6_4p.FXG.Walk.VB in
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
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.TFB6_4p.FXG.Walk.VB in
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
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.TFB6_4p.FXG.Walk.VB in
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

(* [comment removed for export] *)
Fixpoint anynz (X : deflate_state) (n : Z) (k : nat) : bool :=
  match k with
  | O => false
  | Datatypes.S k' => negb (arr_get (ds_dyn_ltree_fc X) n =? 0) || anynz X (n + 1) k'
  end.

Lemma detect_loop2_anynz : forall k X n, n + Z.of_nat k <= 256 ->
  detect_loop2 k X n = if anynz X n k then Some Z_TEXT else None.
Proof.
  induction k as [|k IH]; intros X n Hn; [reflexivity|].
  cbn [detect_loop2 anynz]. unfold Freq, tree_fc, LITERALS.
  replace (n <? 256) with true by (symmetry; apply Z.ltb_lt; lia).
  destruct (arr_get (ds_dyn_ltree_fc X) n =? 0); cbn [negb orb]; [|reflexivity].
  apply IH. lia.
Qed.

Lemma detect_data_type_eq : forall X,
  detect_data_type X = if dt1 X then Z_BINARY else if dt2 X then Z_TEXT else if anynz X 32 224 then Z_TEXT else Z_BINARY.
Proof.
  intros X. unfold detect_data_type, TFB6_3p.dt1, TFB6_3p.dt2. rewrite detect_loop2_anynz by (cbn; lia).
  unfold Freq, tree_fc. cbv -[arr_get anynz Z_TEXT Z_BINARY ds_dyn_ltree_fc Z.eqb].
  replace (1 =? 0) with false by reflexivity. replace (0 =? 0) with true by reflexivity.
  cbn -[arr_get anynz Z_TEXT Z_BINARY ds_dyn_ltree_fc Z.eqb].
  destruct (arr_get (ds_dyn_ltree_fc X) 0 =? 0); cbn -[arr_get anynz Z_TEXT Z_BINARY ds_dyn_ltree_fc Z.eqb]; [|reflexivity].
  destruct (arr_get (ds_dyn_ltree_fc X) 1 =? 0); cbn -[arr_get anynz Z_TEXT Z_BINARY ds_dyn_ltree_fc Z.eqb]; [|reflexivity].
  destruct (arr_get (ds_dyn_ltree_fc X) 2 =? 0); cbn -[arr_get anynz Z_TEXT Z_BINARY ds_dyn_ltree_fc Z.eqb]; [|reflexivity].
  destruct (arr_get (ds_dyn_ltree_fc X) 3 =? 0); cbn -[arr_get anynz Z_TEXT Z_BINARY ds_dyn_ltree_fc Z.eqb]; [|reflexivity].
  destruct (arr_get (ds_dyn_ltree_fc X) 4 =? 0); cbn -[arr_get anynz Z_TEXT Z_BINARY ds_dyn_ltree_fc Z.eqb]; [|reflexivity].
  destruct (arr_get (ds_dyn_ltree_fc X) 5 =? 0); cbn -[arr_get anynz Z_TEXT Z_BINARY ds_dyn_ltree_fc Z.eqb]; [|reflexivity].
  destruct (arr_get (ds_dyn_ltree_fc X) 6 =? 0); cbn -[arr_get anynz Z_TEXT Z_BINARY ds_dyn_ltree_fc Z.eqb]; [|reflexivity].
  destruct (arr_get (ds_dyn_ltree_fc X) 14 =? 0); cbn -[arr_get anynz Z_TEXT Z_BINARY ds_dyn_ltree_fc Z.eqb]; [|reflexivity].
  destruct (arr_get (ds_dyn_ltree_fc X) 15 =? 0); cbn -[arr_get anynz Z_TEXT Z_BINARY ds_dyn_ltree_fc Z.eqb]; [|reflexivity].
  destruct (arr_get (ds_dyn_ltree_fc X) 16 =? 0); cbn -[arr_get anynz Z_TEXT Z_BINARY ds_dyn_ltree_fc Z.eqb]; [|reflexivity].
  destruct (arr_get (ds_dyn_ltree_fc X) 17 =? 0); cbn -[arr_get anynz Z_TEXT Z_BINARY ds_dyn_ltree_fc Z.eqb]; [|reflexivity].
  destruct (arr_get (ds_dyn_ltree_fc X) 18 =? 0); cbn -[arr_get anynz Z_TEXT Z_BINARY ds_dyn_ltree_fc Z.eqb]; [|reflexivity].
  destruct (arr_get (ds_dyn_ltree_fc X) 19 =? 0); cbn -[arr_get anynz Z_TEXT Z_BINARY ds_dyn_ltree_fc Z.eqb]; [|reflexivity].
  destruct (arr_get (ds_dyn_ltree_fc X) 20 =? 0); cbn -[arr_get anynz Z_TEXT Z_BINARY ds_dyn_ltree_fc Z.eqb]; [|reflexivity].
  destruct (arr_get (ds_dyn_ltree_fc X) 21 =? 0); cbn -[arr_get anynz Z_TEXT Z_BINARY ds_dyn_ltree_fc Z.eqb]; [|reflexivity].
  destruct (arr_get (ds_dyn_ltree_fc X) 22 =? 0); cbn -[arr_get anynz Z_TEXT Z_BINARY ds_dyn_ltree_fc Z.eqb]; [|reflexivity].
  destruct (arr_get (ds_dyn_ltree_fc X) 23 =? 0); cbn -[arr_get anynz Z_TEXT Z_BINARY ds_dyn_ltree_fc Z.eqb]; [|reflexivity].
  destruct (arr_get (ds_dyn_ltree_fc X) 24 =? 0); cbn -[arr_get anynz Z_TEXT Z_BINARY ds_dyn_ltree_fc Z.eqb]; [|reflexivity].
  destruct (arr_get (ds_dyn_ltree_fc X) 25 =? 0); cbn -[arr_get anynz Z_TEXT Z_BINARY ds_dyn_ltree_fc Z.eqb]; [|reflexivity].
  destruct (arr_get (ds_dyn_ltree_fc X) 28 =? 0); cbn -[arr_get anynz Z_TEXT Z_BINARY ds_dyn_ltree_fc Z.eqb]; [|reflexivity].
  destruct (arr_get (ds_dyn_ltree_fc X) 29 =? 0); cbn -[arr_get anynz Z_TEXT Z_BINARY ds_dyn_ltree_fc Z.eqb]; [|reflexivity].
  destruct (arr_get (ds_dyn_ltree_fc X) 30 =? 0); cbn -[arr_get anynz Z_TEXT Z_BINARY ds_dyn_ltree_fc Z.eqb]; [|reflexivity].
  destruct (arr_get (ds_dyn_ltree_fc X) 31 =? 0); cbn -[arr_get anynz Z_TEXT Z_BINARY ds_dyn_ltree_fc Z.eqb]; [|reflexivity].
  destruct (arr_get (ds_dyn_ltree_fc X) 9 =? 0); cbn -[arr_get anynz Z_TEXT Z_BINARY ds_dyn_ltree_fc Z.eqb]; [|reflexivity].
  destruct (arr_get (ds_dyn_ltree_fc X) 10 =? 0); cbn -[arr_get anynz Z_TEXT Z_BINARY ds_dyn_ltree_fc Z.eqb]; [|reflexivity].
  destruct (arr_get (ds_dyn_ltree_fc X) 13 =? 0); cbn -[arr_get anynz Z_TEXT Z_BINARY ds_dyn_ltree_fc Z.eqb]; [|reflexivity].
  destruct (anynz X 32 224); reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma dstep : forall regs m1 m X (i : Z),
  FI m1 m X -> KR regs -> getr regs 10 = zw (p_strm p) -> 0 <= p_strm p < 2 ^ 64 ->
  0 <= i < 224 -> 0 <= arr_get (ds_dyn_ltree_fc X) (32 + i) < 65536 ->
  getr regs 12 = zw (S + 340 + 4 * i) -> getr regs 13 = zw (224 - i) ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f__tr_flush_block + 0x99c)) : word) m s6p_rom)
           (mkst R (if negb (arr_get (ds_dyn_ltree_fc X) (32 + i) =? 0) then ((waddr! (AddrP.f__tr_flush_block + 0x98c)) : word)
                    else if i + 1 =? 224 then ((waddr! (AddrP.f__tr_flush_block + 0x11c)) : word) else ((waddr! (AddrP.f__tr_flush_block + 0x99c)) : word)) m s6p_rom)
    /\ KR R /\ getr R 10 = zw (p_strm p)
    /\ (arr_get (ds_dyn_ltree_fc X) (32 + i) = 0 -> getr R 11 = zw 0 /\ getr R 12 = zw (S + 340 + 4 * (i + 1)) /\ getr R 13 = zw (224 - (i + 1)))
    /\ (forall r : reg, reg_in r [11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL Hlast Hsp.
  ltac2:(KReplay.run1z (kr_t_TFB6_4p ()) [] "#0t=p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p%@p%Ap'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005TS1Cg0062S1Dp,1Fp,4mem0p,3memp,1Sp,1pp,3PBLp,2spf3f2f1O:g007?S1E!sI%2spp,4lastf5O4g008LS1F!t_%8fS1Gf6g009mS1HQ!ui$:PS1I!uW$!u|$JO1S1Kg00:nS1Lg00;JS1MQ15Q1KO2dO3O2g00;mS1Ng00=7S1Op,1p!uT%PO3g00>CS1Qg00>^S1Rg00?:S1SQ!sN+2S1Tg00?XS1U!s<+g00@4S1VQ!tZ&!w3&W!s6$!v}$XO2S1YO2S1ZO2Q1QQ1RQ1Sf4O2Q1Uf4!s_'!s%/1!s%$!sq&[O1!s$,S1\O2!sm-g00@QS1]Q!wI$AiS1^f6!td$COS1_!t'$!xX$`f5O2O3S1a!tF$Q1a!tG7!s%2;!tI/!tQ,bO1S1c!tV%FQ1=Q1Gf:Q!w^$!s{-!u8,dO1S1eO1S1fQ1LQ!w\&f!w\&Q1NQ1_Q1_p,1S!sf1!s+%!xH$g!sq%h!tR'iO2S1jg00ClS1k!s]$!{G$lf6O2O2O1O3!tk,;!tk-1Q!t^%mO1S1n!t^-n!t^,g00DIS1oQ1\f7!ss%f7Q!{DJ;f:f9O:Q!ya$DfS1pg00EmS1q!w811!s+1!s%22Q1e!w>3rO!wQ4s!sz7!s/%rO1S1t!sW3u!tS:!sO4v!uc0!u]/f;f:O;!uV%G:S1wf;O1!s5%HYS1xg00If!v86O4S1yf<f;O3!sT%K4S1zf;Q1oQ1o!sI$Q!|<%{!zZ41!xM&|O1S1}!tv+2S1~!sR4mO1S20!u@+2!xy$=g00L>S2!zq%A!x,%f0!|9$LWS23Q1@O1S24O3O1S25Q!sP'f=f1O1Q!s?%!#5V$i201xpB1120!z&$2g00M9S26Q1>!s%$Qg00MSS27Q1qg00N\S28p,2fxf?!zH$<!wK41!x&1!s>2|O1S29O1S2:!wm22!}Y0S2<Q1LO3S2=f=g00OcS2>O5Q!tL'0g00Q4S2?!v-%QTS2@g00R2S2AQ1]Q1CQ1^f<O1!}G$`f;O2O3S2BQ1SO2O1!u2:2Q!tT3C!tT&DQ!t9$Q2AQ1_f;!s`$3O1O2Q1\O2!v%C1!s>-2Q!uq%S2E!t9/!tC/F!tC&GQ2=n010!s#$20000!s401f=Q2>O5!zC$Q!#9t50O4S2H!sC$!#3F&0!#3F&K!t2&IO2Q1PO3S2J!sO'CQ!vF%3!s`01!#4$04O1S2KO1!sm&L!#5T%SO1O3S2M!sa9f!sT&NO2S2O!#6,&jQ1kQ1lQ1_f<!vw,S2P!#5U4!sp+n!sp&QO2S2R!sp$oQ1\Q!s[$1O3O2O2!{I%Q16Q15O1S2SQ1FQ2?g00ROS2T!yZ$S\S2UQ2SQ2LQ!s/&N!s/'Qg00T<S2VQ2SO1S2WO3O3O3S2X!|6$T\S2YO3S2Z!tn,2f!u0$[Q1GfAf1O2O3!|w'11r!|w$1!|w%O2i221RpB0122O2f0Q1pQ1qQ1sQ1uQ!#4b>=f<O;!v~$wf>O1!s0$xQ1yf?f>!wz&zf>Q1~Q!#36%Q!~b/@!~b4!~]/!s}&?!s}/@f?!s}+?!s};A!s}>Q!#3U,Q27Q1q!}}+CQ2=fAQ!~91!|y'@Q!~&/@!~&+?!~&%\!~&'!}S2?!}S3!|VEA!|V-!|?%!{t0\!{t+!{?/!{#8@!{#/]!{#2!zg0]!zg42SQ!yb+!yY%E!yY/!yT1!yO/wfA!ww/CfB!ww+B!ww;D!ww?!sq+DfC!sq+C!sq;E!sq<!xh>GQ2=fE!xhHD!xh+C!xh%^!xh:C!xhUE!xhA^!xhMD!xh/_!xh?_!xhFI!xhI!wk$FfE!wk+F!wk;H!wk=!s`%G!s`;I!s`:!xK>KQ2=fI!xKHH!xK+G!xK%`!xK:G!xKUI!xKA`!xKMH!xK/a!xK?a!xKFM!xKIzfI!wZ;L!wZ:p,3HLbg00U<!#97$!#90-O4!u\$!#N-%p,1SO2S2b!s5$_p,1Sg00VDS2cO2S2dQ1VQ!#Oc%!#@Y'[O1S2e!#@3$fO1S2gO2S2hO2O2S2i!t+/g00WRS2j!#Q#'2k!t6%Q!s:'!tb&2S2lQ2hO2S2mO2S2n!#EJ$XeS2oQ1RQ2d!sX+O2!s7$l!u0%O2S2p!sS%Y?S2qp,1F!#N94J!#B4%2S2r!s=$8O1S2s!xe&!s[:!#CG-!s2'2K!um%tO1S2u!#C0&v!#C='2S2wQ1W!t#A1Q!sX1xQ1lO3!sU'!v82!yZ$O2S2yO2S2zO2S2{!}&>PQ2=fN!}&HM!}&+L!}&%|!}&:L!}&UN!}&A|!}&MM!}&/}!}&?}!}&FR!}&H2iQ2{!tl$nQ2z!w4>TQ2=fR!w4HQ!w4+P!w4%~!w4:P!w4UR!w4A~!w4MQ!w4-30!w4>!sC$!w4CV!w4I!w'$1QQ2pQ2y!w4>XQ2=fV!w4HU!w4+T!w4$31!w4:T!w4UV!w4@!t8%!w4IU!w4/2!w4?2!w4FZ!w4IpQ2yg00ZN!#K-HXfWfJO<!#6a$[YS33!s^/fX!sU'fWO8!sK%\jS34Q1q!sB%fWO4!s>%^:S35fW!#YQ&_WS36!sM'p!sM&Q1x!tY-fXO!#@`&!sr$Q2c!s7,!#6#3!v$$!#X]'!sg%0!#;f'S37!#<#+Z!#Lm?!s$'Q1QQ!ue2Y!ue+X!ue$Q!u`%!s=$fX!u9%35fX!#HW$!uV%Y!sV&!uV6Y!uE+Y!uV3Y!uV8!u;/[!u;F!|\>]Q2=f[!|\HZ!|\+Y!|\%8!|\:Y!|\U[!|\A8!|\MZ!|\/9!|\?9!|\F_!|\H!y52[!y5+Z!y5/\!y5$[!y5+[!y5/\!sV$[!y57\!x|+\!y53\!y5D^!y5G!tq+]!tq$\!tq+\!tq/]!tq$\!tq7]!t`+]!tq3]!tqD_!tqD!z~>aQ2=f_!z~H^!z~+]!z~%:!z~:]!z~U_!z~A:!z~M^!z~/;!z~?;!z~Fc!z~I!xk$_!xk$^!xk+_!xk/`!xk$_!xk7`!xZ+`!xk3`!xkDb!xkE!t\%`!t\/a!t\$`!t\7a!tK+a!t\3a!t\Dc!t\B!zG>eQ2=fc!zGHb!zG+a!zG%<!zG:a!zGUc!zGA<!zGMb!zG/=!zG?=!zGFg!zGI5!v;%!xV'd!xV$c!xV7d!xE+d!xV3d!xVDf!xVC!tP+e!tP$d!tP7e!t?+e!tP3e!tPDg!#eQ@!y~=iQ2=fg!y~Hf!y~+e!y~%>!y~:e!y~Ug!y~A>!y~Mf!y~/?!y~??!y~Fk!y~I!xJ$g!xJ$f!xJ7h!x9+h!xJ3h!xJDj!#juD!t;0i!t&+i!t;3i!t;Dk!#k3XmQ2=fk!y]Hj!y]+i!y]%@!y]:i!y]Uk!y]A@!y]Mj!y]/A!y]?A!y]Fo!#eII!x5/k!w|+l!x53l!x5Dn!#kIBzfm!s|3m!s|Do!#kTVqQ2=fo!y1Hn!y1+m!y1%B!y1:m!y1Uo!y1AB!y1Mn!y1/C!y1?C!y1Fs!#f/Jo!wv3p!wvDr!#k_Bq!siDs!#khTuQ2=fs!x_Hr!x_+q!x_%D!x_:q!x_Us!x_AD!x_Mr!x_/E!x_?E!x_Fw!x_Ks!wcDv!wc:g00`f!#Z$Huftfg!#Z$&b3S3FQ1qfuQ2rg00c;S3GQ!s%7g00cZS3HO1O1S3IO1S3JO1S3KO1S3LO1S3MO1S3NO1S3Og00d9S3PftO1O5Q1QQ!t4'!#i<,9!v}%QQ3O!un+!sS12wQ3Ig00eZS3R!sr52xQ3Kg00g:S3S!sE%g00h\S3T!sG&!s|&!x<'!u@$H!v|'Q!$=u&ieS3U!sf$2O7O!#CH-!t7$vQ2rQ3OQ3Pfu!tQ1vQ!u4=v!u4%Q3R!s\5!u/$Q3S!s@&!t}%v!t}HQ3U!s\$!tx+!}M>zQ2=fx!}MHw!}M+v!}M%V!}M:v!}MUx!}MAV!}MMw!}M/W!}M?W!}MF|!#CpH!wz$x!xr,w!x<1y!xr>y!xr,x!s@4!xr'x!xr-y!xrLx!xr0!s~+z!t\>z!t\,y!s@4!t\'y!t\-z!t\Ly!t\,!zN>~Q2=f|!zNH{!zN+z!zN%X!zN:z!zNU|!zNAX!zNM{!zN/Y!zN?Y!zNEp+01A!zQN|!xY>}!xY,|!s@4!xY'|!xY-}!xYL|!xY-!s|+~!t>,}!t>1~!t>,}!t>-~!t>L}!t>'!yo=p+01CQ2=!v`$!yuGp+01!$7h+~!yx%Z!yx:~!yxT!tV,!y{<Z!y{L!tz$!y~/[!y~?[!y~IE!y~M!uC&!xM&!vX&!xP-p+01B!xS+!sT$!xV,!sC&!xYI!sb'!x\%!t-/C!t-0B!t-1C!t-OB!t-%!ybAG!yb&E!ybK!$8b'!t^$!ye%!$>O9!u$%!yhW!$8k@3\!yhP!$8n-3!$>X>3]!yhII!yhQE!x@0D!x@1F!x@OE!x@%g00kJS3^!si&Gp,1!t%$Fg00lXS3_fVO6!t1,G!$3k+n8S3`Q3_!v&%aQ1l!#EK$oPS3b!s>$!#DW&10iS3c!tp%3!$<C$7g012GS3d!s~&H!tF'GQ3_fW!tA/HQ1_Q3aQ1WO2!t3%Q!t-33US3e!sd'!t-%Q!t%+I!t%'Hg0153S3ffX!t-/I!xU$!#H,$3`Q3f!yv%!t<1f!t<'Q!t7%HQ3f!t7'!vZ'J!t7'Ig016SS3gfY!t7/J!t4/g!vU%h!t2-g!t2,!vK$IQ3g!uC3K!t2'JQ3gfZ!t,/K!vF$h!u03g!u02J!s|+g0183S3iQ1WQ2gO!$_m$S!sf$S3j!$8P$!s?/2h!{1'!{7&!sH%!sV%kg018[S3lg0197S3m!s|%f1O3pB0000i232Ha!{:$3Q3kQ3l!t0'!s}/!sC$!t`$1`O2Q!tU+!s4$!tn&V!sE'S3n!t`2!s~%!tK%1`!tK,!tE6!sb0123Q1Li246__sat1pB2124i25!s6%2!s6$5i26!s6%3!s6$6i27!s6%4!s6$7S3o!t-$CQ2Vg019[S3pO1g01:GS3qQ!s3'gS3rQ1Cf!xo$sg01;ES3tQ1C!sE$;cS3ug01<GS3v!s;'=2S3wg01=QS3xQ3xg01>1S3yg01>QS3z!{m%?<S3{!s1&_S3|Q1CQ13O2S3}g01@BS3~Q!#6C%!$;`&20O1S4!$]3%S41O2O3g01@eS42Q!ss$!s+'}Q!sd02Q!s\,3O2O3S44!sH'WO2S45O3O4g01ALS46!z'$AlQ!uH&Q3yO2S47g01BNf0f2g01C@S48Q2?g01CZS49O2S4:Q!$UB%1D:f0f2O2Q49O3dg01Df!t9$Sf1O3O4S4;i284__ff!wQ$8i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!y0$;!sr$F!s+$_f0Q4!~`$_!s3&3O2S4<!uM$O3!yC$;f0p,1SO1i2<7__arith!s}$<i2=;liafast_de!tI%=!t%+!~\$41O2S4=!#3|,!t0%>!vW&?!wH$EES4@Q1CQ4?!wE$!~D'Nf0!~;&1I!$]/,!s%+8O1S4AO!$\x-4B!#6#'EcS4Cp+01M!#8L$i2>1z!uy$>f4Q4=f0!#3X-MQ4=!t;&!sj'Q!se%L!#>M%!{W-!{E$Q!{M&Q3sQ!{9&Q3u!xe,wQ!z}$Q3yQ!zs$!ys:!uM'!$_C$S4D!u@'EO2O3Q!zYE!sW+F!sW%!zK$Q46O7Q47Q4;!y;%!y/%!x~%!xv9E!xv/F!#8e%!xs3!xh%!xY8EO2S4G!xY/!sk'S4HO3Q!xQ&H!xQ0P!xQ5!$H}$O1S4I!x:+GIS4Jp+01O!wS%!x5&5Q4G!x51OQ4G!x5'!se&Q!s`%N!x5~!x5%!s%+!$p7&4K!s/'L!x:J!sW+M!x:aL!x:/M!x:ULO2S4N!x:/!sk'S4O!x:,O!x:0R!x:/2:O1S4P!x0+HoS4Qp+01Q!x03N!x01QQ4N!x0'!se&Q!s`%P!s`&,3HspQ1QQ1Rg01JSS4R!$oJ$2S4SQ1!s3%!$N`$4TO2S4Up,4HPBL!#<C$!#de%2p,3Hcfg01Kj!#d7$!$s[&!#e71!su%4RO7Q1QQ4UQ1!$ME+o!sC+2S4VQ4RO3S4W!tj$z!sw%Q!s=+X!s_$!$P1&4VO2!tz'p!$P,&4Y!sG'l!sG0!#Tn+!sL$ZO2S4[O2S4\O2S4]!#Kp@Y!#Kp%W!#KpJV!#Kp-U!#;6$^!#Kp<U!#KpWW!#Kp?4^!#KpOV!#Kp,4!$]`>4_!#KpH[!#KpG4UQ4]!y'$WQ4\!wLA]!wL&[!wLKZ!wL/!$@Z$4`!wL=Y!wLX!$@`@4`!wLP!$@c-4!$\a>4a!wLI!$@fH!wC%1QQ4XQ4[!wLAa!wL&_!wLK^!wL/!$=$$4b!wL=]!wLX!$=-@!t>%!wLL!$=1-4c!wL?c!wLI!$=4H!wC%1QQ4YQ4Z!wLAe!wL&c!wLKb!wL/!$:,$4d!wL=a!wLX!$:3@!t>%!wLL!$:6-4e!wL?e!wLI!$:9H!wC%!tl+!sa&!$yy%2s!$yy$4fO2Q1N!#>C$!uI%!sU71I!%%3$4g!s]&h!s]&4last!s`CgO1S4i!s`&jO!%30%p,!$c=2!$c:&!$c$&!s$'S4kO2O1S4l!t6A2!$cn&4m!t;&n!t;%4GO1S4o!w;+!sa2W!sT&p!ti&{O1S4q!wN%!#gnBi!z~&g!z~Kf!z~/!$;,$4r!z~=e!z~X!$;3@!t>%!z~L!$;6-4s!z~?s!z~I!$;9Ep!}q%!wt-iQ!zjBjQ!zTEjQ!z>$!y_7jQ!yD$!y<4jQ!y-$!x~-!s_2k!tFFk!tF=k!tF:k!tF1!zDAm!zD&k!zDKj!zD/!$;l$4t!zD=i!zDX!$;r@!t>%!zDL!$;u-4u!zD?u!zDI!$;xI!wY-m!xXFn!xX=n!xX:n!xX2!s]2o!sx=o!sx:o!sx/!yP@21!yP&o!yPKn!yP/!$<3$4v!yP=m!yPX!$<9@!t>%!yPL!$<<-4w!yP?w!yPH23!yPS21!x2<22!x2922!x20!s[23!s[:3!s[,!xeA5!xe%23!xeJ22!xe-!ue$3S4x!xe<21!xeW!t\&!xe<x!xeO22!xe/y!xe?y!xeI7!xeT5!wm:6!wm,g01MB!w&&4!w&/3O2S4z!|s%!sd%Cg01N]S4{!sU-4zO2!wn0!s;&3!t$$P5S4|!sE05!t1/4!x5%}!x5$g01PWS4~!w3'!s<$3Q2A!s1&2O2!y&36!ss/5O2O3!sO$Q2?Q!sn+!sV/7!sV/6!sV'!zhB=!zh&;!y2$S50!zk6f!zC99!zC2S51!zF7S52!zI5;!zI@!uL/:!uL/9O2S53!uO'!zhJ:!zh-54!zh>!sC$!zhF?!zh;S55!zk-1!uD68!uD/7!wj+S56Q4|!t~&8!t~/7!~>%!x_+!s7%!yO$!sB&O2Q51!y'054!sJ&!xg?A!xg&?!#4Q7f!#3Y7!sV,!x$G>!ub/=O2S58O3S59!x'P>!v'/:!x'?:!x'IC!#3mE!x$+!tQ$!%NO13S5;g01Q:S5<g01Q[S5=g01RiS5>!#e/$2>g01T5S5?p+02@g01U?S5@Q1CQ2UQ1C!#d$$UQ!$/R-!s5%!s>+!s/4!#AJ%!sN={!siD!s/-O!tD/p+02<Q2VQ1C!v_$!s$>g01U\S5A!s0$ViS5B!xJ%1g01X7S5CO4S5DO3S5Eg01YAg01ZOS5FQ5Fg01[]S5!$KT8!s%XOO1S5HO1S5IO1S5JO1S5KO1S5LO1S5MO1S5NO1S5!sN$PO1S5QO1S5RO1S5SO1S5TO1S5UO1S5VO1S5WO1S5XO1S5YO1S5ZO1S5[O1S5\O1S5]O1S5^O1S5_O1S5`g01\kS5aQ1iO1O2g01^9Q!uUP!so%bO1S5cO1S5dO1S5eO1S5fO1S5gO1S5hO1S5iO1S5jO1S5kO1S5lO1S5mO1S5nO1S5oO1S5p!#n5$2S5qQ1SQ3Ig01_GQ3HQ5FQ5aQ1`O1Q5p!sI%rO4S5sQ2UQ!zx$`US5tQ2Yg01acS5uQ5r!sY$SO1O4S5v!sO%Q!sJ$Q5ug01bUQ1X!xB%ccS5w!sU'!t0$!s3$I!#q]0m!#Vl,5!$Fj$2S5y!t5/zQ2VQ5=O1O3S5{O3S5|!#ob%!~s'!zf%!$'-%WO2S5}!sn%~!|X$6Q3q!%]4$60Q60!#3a&?Q60O1S61g01e1S62!}Z&@Q1Nf1O1Q3IO4g01f7S63Q60f0O2S64!#>S,fYS65f0O1Q!{U%?Q3H!#5/+>O2S66!|,$2i2?2bspB012?!#3U%>g01gVS67!~y'Q4>Q4!#?y&=!#5y-<O2S68Q5~ff!#v9Fg01i2S69!#v>6g01iVS6:!#vZ8!#vq?!#u}$SO2S6;g01j:S6<Q3}!#ur%S6=!sfB}g01jaS6>!sq'\O2S6?!sf+@O7S6AQ23Q3xO1Q!trW6;Q6<!#x$&!t3%`O2S6BQ3}O3S6C!#wo&!slACQ!ts+4BO2!s[&O7O8!#xP@S6D!tB$!%na&!yG$EQ1Uf0!ud&FO2S6G!sH+!xQ%f1O2S6HO2Q1UQ6H!tB%!$2J-;S6If0!y;$p!#@z%6J!#y0/!y++!y/5g01kHS6K!v2$rQ1Cf2O2S6Lf!s@$fS6M!#8,$4S6N!#|kO!#|-1!#Ws$6Og01lDS6P!sD$!$21$!%r5%2S6Qg01lgS6R!vz$5!%vo&3!~`$!%]~$6S!#}:+44Q!so&!t2%lO2S6T!sC&6BQ6Q!#9v%!#}6Fi2@4__x!}4%@S6!#;7$!#}J+!#}@$1iO2S6VQ1kf1Q!#3N%6WQ1_Q4<!#?f%6HO2O!#}`'!s+$@S6X!wh',1SO2!wd/O:Q26Q!#4&-61Q!#3u'?!#@m-!~Y$!tE+Y!#43%Q!#3|+Q!#3w/>Q3HQ58!#3j$!#3d&eQ1_Q5~!#J{&mJS6ZQ5~O1O6!tVFg01mkS6[Q!#@2$AQ!#@,~!#@,d=!#@,HQ5AO3!vS'O1Q5CO4S6\Q5qO2S6]!#5,%^!w6=6[Q6\Q5rO2!w11!#C`+Q5DQ5sO4eS6_Q5<Q5=Q5EQ5vQ5{!}U0!s%/2UQ3pg01o5S6`g01oaS6aQ1Cg020JS6b!s1%13S6c!s1&TS6d!|\+eg0222S6fQ1CQ3MO2S6gO3S6hQ!sl$Q!sg$Q6eQ!sH&LO2S6iO3!s6'HO2S6jO3O3g022[S6kO2S6l!te%Q6`!sm'g!s/'iQ!sU%Q!sP%m!sP'!s/+l!s/4!sJ~!#5@&!xiAO3!#;i'!#5[$!s+&Lf6Q!#5l-5O2S6nf3Q!#5g,oO4f!s]1!sR%4O2S6pf6!sR,!ss26O2S6q!sG/S6rO4O4S6!$4P+!#=88!#6zA!#6P$|O2S6tQ42Q6;!#</'u!#<&+!t$W}!su$t!su+v!suBg023GS6w!t9V{!uA,2KO2S6x!uO'7O2S6yO3S6zQ6<g023kS6!sU-1dO2S6|!#8_%2!{m$}O3S6~!#=qH|Q6<Q6x!#=i'S70!vTC!uXc1JO2S71!$8v2!#vz+!$>y$!&##1O1S72O2S73O3S74!u,$!uZO71!x7'75O7S76!y3`6;Q6>Q6y!sz+7!vTw!u]&x!u]Iz!u]0O7S78!tc+!{PG!|G+79O8!s$,!#?'@!#>{$i2A4__x3!s4$Ai2B4__x4!s4$Bi2C4__x5!s4$Ci2D4__x6!s4$DS7:Q!#8T41FQ1Cf!#[6%7;!s6&1f4O3S7<!$9D%1_f7f3O2Q1of4!{_%7=O2Q1Rf4f7O!yA$>!sR-Q!yT%?Q1of5!sV&@!sV%5!sV'A!$<;$f5O2S7B!sc,9!sc&Cf:!sX$Q1_f:f6O2f9!s_%D!tr&6!u&$!#F$'!s+A!#Ab'!s+$A!s+$B!s+$C!s+$DS7Ef0!$=O,1S!#[|/?O1Q66O3S7F!$<`%3PBLQ!#em'!sF&2S7Gf6f:fKfLf\p+01YO<!$A]5!#WH%Q3HQ68!#_T&7He!#>6&[Q5DQ5rO2!s1'!#QH%2S7IO3S7J!#>;3vO4S7Ke!#>;,!#Qq'!#Qg,oQ1S!#O;%Q5xO2S7L!xs,0!tU&M!#P1$!#>w$p-0!yI3!#=82hQ6jO3S7N!#=0$7O!sH&!s/]!#<I8!#<9:5Q!#;r56pf5!#;h,!s2-O4S7P!#;N`!$HL4!#AK$7QO3S7R!~@$!#Pj'7S!#83|71Q6yO3S7T!#7J075O7!tD}6tQ!#8h$U!#8hS!#=y'!tnE!#85yU!#7`/!sSBT!u&R!#V68g024NS7V!sB7f7O6S7WQ6@!t+-!wJG!s+%;Q3}O3!zG&5xO2O3S7X!#9Y1Y!#9YR!#9Q$!#9I$!#9A&E4__p!$[H$E!~s6!#R#&f0!{v/Z!#hi$7[!#8-+5f2!#9?$3!#8g%\!#8g$3!#8X$]O2!sR-!#8Z%^Q!#9e+!sL$_!#WV$!&Gp$S7`!sY&7?f8!#9''8f5O2f!$y:&f:Q1Uf5!#nZ%S7a!#T%,oQ1Sf6!#5i%!#9LnEf!$fv%!#Oa$2S7b!#9Y/!#9A,!sH$f2!#9/,p+029!#9477L!#7P%ceg0252!s7$YO2S7dg025R!s6%!$WOG!{-;!#^If7X!|sIXQ6>Q!#Z4+<O3S7e!}%+!zpC!t>$!#]l1!x?$1!#;&'f!yD%7f!vD$!#]t0Q!#]c0O3S7gO6!#<v0yO2Q!#<f$h!#<f3zO4eg0265S7i!#<h$O2S7jO6O6O6g026VS7k!sX/!#i,%sQ5|O3O4S7leQ7lg027cS7m!sB$!t0'?Q6!|L$n!s['z!s/'!#it's!#hn,7oO3S7pO3S7qf0O4Q!tG+?Q6\Q7qO4S7reQ7rg0297S7s!u]$!$$-&BQ4fO2S7t!$;u<2BQ4hO2S7u!$4~0S7v!sP6jO2S7wQ4lO3S7x!sG6nO2S7yQ4!u-$z!sG6pO2S7{Q4qO3S7|!sG52IO2S7}!&Bl$7~!sG6NO2S80!#]|2>!#]|&81!u5$82!sa6QO2S83!#wq'!}y&!sV%4Q3lO2S85O2S86O2S87O2S88O2S89O2S8:O2fHQ7sQ7vQ8:fD!s1$xQ89f@!s1$zQ88f<!s1$|Q87f;!s1$~Q86p+02!s4$82Q85Q4@!tc$!#y{/!tY'2S8;O1!sF$FQ1=f!u^4?!u^&O1O3i2F1b!|A$Fg029RS8<Q1C!t''NQ8;Q81Q48!s;%!#zJ%1!v^$!#fa?Q!#f8P6O!#e+%6T!#dp%Q42Q6S!#31&!#:<ES8>Q!#9k0Q6V!v8%f1O2O2Q6W!#dO18?!#dO$@!#dO4!sk&!uu$O3eO8Q8!sQ$7O6!wL$4Q3!w7$6Q1LO4!s$1!yL,!|D$Q!#c@'B!#c@~!#c@e>!#c@HS8@!#cC-?!#cC&8AQ5`!$%&&!uy+u!uy&8AQ5GQ5fO1S8B!sL4w!sL-FQ5`Q5aQ4kO1O2S8C!sT4y!sT7E!sT%D!sT4{!tP1iO1S8E!sL4}!sL1nO1S8F!sL3!#3;$!sL&q!sD43!sD-!#y_$\!#y_%S8G!sT&3lO2!s$1S8HeQ8Heg029oS8IQ8A!#3s%Ug02;=S8J!#eA$;]S8KO2S8Lg02<kS8M!zb$KQ2sQ5`O4Q2UQ8LQ!s=+4gQ8B!s=6iQ8C!s=6mQ8D!s=51WQ8E!s=6KQ8F!s=6fQ5q!s=6nQ8GO4Q2VQ8L!yv5S8NO3S8OeS8PQ8OQ7sQ1QQ2bQ1U!$U14!s%~!s%Lb!#^X2!#^h38Q!sIC!s$AS8RO1S8SO2S8TO2S8U!y~$QQ2kQ1U!#39+!sH%VO2S8!$m7$!#A$'!s?$X!%'x%!sM%YO2S8!$Zg$QQ!sB+1IQ4AO1S8[O2S8\O2S8]!sJ4cO2S8^O2S8_!t5/!#>,&2S8`!wt$!#4O$1WO2S8aO2S8b!t=68QO1S8!sy$dO2S8e!sJ612Q8R!v$%fO2S8gO2S8h!uY1{O2S8i!sZ${!uY&jO2S8k!sv9!s%&!$'m$}!w41lO2S8mO2S8n!s`$n!si629O1S8oO2S8!~1$q!sG$!tb+T!sP$!#6T&!u+%rO2S8s!vP0+02?O2S8tQ1U!#<}$!sQ%uO2S8v!sQ/g02=KS8wQ1CQ3HQ5AQ1SO4S8xO2S8yQ1UQ8x!sc&zO2S8{!v<0!s^&!%9t$!sc,|O2S8}!sc$|!sc&~O2S90!sc7I!s^+91O2S92Q1UQ9!uS&93O2S94!s^7J!s^,5O2S96!s^$5!s^&7O2S98!s^7K!s^,9O2S9:!s^$9!s^&;O2S9<!s^7L!s^,=O2S9>!s^$=!s^&?O2S9@!s^7M!s^,AO2S9B!s^$A!s^&CO2S9D!s^7N!s^,EO2S9F!s^$E!s^&GO2S9H!s^7O!s^,IO2S9J!s^$I!s^&KO2S9L!s^65!xk,9MO2S9N!s^$M!s^&OO2S9P!s^7!x--QO2S9R!s^$Q!s^&SO2S9T!#F3$9UO2S9VO2S9WO2S9XO2S9YO2S9ZO2S9[O2S9\O2S9]O2S9^O2S9_O2S9`O2S9aO2S9bO2S9cO2S9dO2S9eO2S9!t5$gO2S9hO2S9iO2S9jO2S9kO2S9!tF$mQ7sQ2bQ8T!#b9/!#QTU!#QI86=Q!#YZ93O6S9n!#Z]-=!#XWGES9o!#X:&QQ6Ef1!#V\%Sf1!#PU0!#UE$S9p!#UH%!$hw$72O2!%#-$9qp!%?2%dO3!#EU/!v%x9n!#cHI73O3S9rQ6<!#T0,0Q2fO1O3S9s!#\2&9t!#]5K}!$4/+8!z6$u!sk+v!w<Kw!w<+f1!vn%f0!vl,O2Q1Uf!#;X$!wK7xf0Q2b!w7:O4S9yQ7sQ8WQ9l!zQ$kQ8V!#LQ%9oQ!x2$2!%s|,+01`!sj1S9z!w~+!s%%Q1!#j?=!$%#$KO2!s71!~v${!#j[$9|!$$g&9}!sf&9}!#j#-!#is:4!#if+!#~|,!#j,$!s4'!y[C!#wFD7!#d$Y!}G;6O6S9~!#gWF!zA,:0!#eVZQ7W!{uJ6yO3!tD21O!urr8O6S:2!#^RA4!tT23!tT-9v!#fLaEi2G4__p!$2i$Gi2H4__p!#yG$H!{9:!#ei&3!#ei$:4Q1of2Q!$Pu$Q1Rf2f!$hW%UQ1S!#fb$Qf6Q1Rf4!}k+Qf8!sm'f4!~'-Qf:Q1RQ7?!~=-5!~=1!#eYTE!s+$G!s+$H!~p$Q!&_8$21!%7T&:5!#e\1!~S+fOf_f`!~Y$!#3J$!#e^/O4Q7sQ8ZQ9k!s/$XQ8Yg02=gS:6!vO$Rg02>U!s1+?JO3S:7!#=6$:8Q48g02?og02@UO2S:9O4S::!sq$]Q9j!sz'\Q:8Q!sC%!#[X$_Q9i!sC'^!sC,<!s:$bQ9h!s/$`Q8a!#4}11R!#H~'!#kc&!s7&p,5Hlast!#:4~!#:4K}Q6<Q7Q!#p}4!#9hE45!s]'!#9ZG!#9W0!#nt-!#9T&1W!#9T6f0Q8`!vZ@O4S:=!wO$eQ9g!wu'd!wu,>!s:$hQ9f!sC'g!sC,?!s:$kQ9e!s/$iQ8j!wSy!#6z@!wP$!$M6'Q!#As/!#liE6!#{h1XO2O3S:@!wiPS:A!#B[+!}n$f0O2!#Bb+Q1of1!'2S$:B!#>H7:Cf0Q4T!'6Y$`!{I~!{IR!#8#'!vtK:@Q6>Q!#B$'!{IZ!#6['Q:B!#As9f0Q4!#5g'Hsp!#A-1:D!#5Q%nQ9d!z|'m!z|,E!sC'cQ!s2&qQ9b!sO'p!sO,F!{j'aQ!{Y&sQ9`Q7sQ1TQ8r!#4m2Z!#St'p+02=!x8~!x8P>Q!#tW,!#GEUf!$TN'S:G!{{KH!xF0Uf0!#u+%!#G:%fO2S:I!{s7Jf0Q1T!vh?!xK&vQ9_!s/$tQ8u!wQ3Up+02AQ1\O2!s0$p+02<!wW~!wW/6@O7S:K!w0+!vSML!vS/6FO2Q!vB9M!#}H-AO2S:N!u\;!vK&{Q9^!s/$yQ8zQ!#>>&Q:7Q8xO4!{U$Q7sQ90Q9]!sN$}Q8~!sN1|!sN/4Q9\!s/$2Q93!sN091!sN/8Q9[!s/$6Q97!sN15!sN/<Q9Z!s/$:Q9;!sN19!sN/@Q9Y!s/$>Q9?!sN1=!sN/DQ9X!s/$BQ9C!sN1A!sN/HQ9W!s/$FQ9G!sN1E!sN/LQ9V!s/$JQ9K!sN1I!sN/PQ9U!s/$NQ9O!sN1M!sN/TQ3l!s/$RQ9S!sN1Q!sN'!#r$4!s$%S:O!s?9!sC%PO!#rR&!#`E+A;S:Q!#rT%C!#rT~!#rTe?Q!$VnS@!#rQ&:RQ5_O2S:S!#98%!#h8$O2!#\{/:QQ:RQ5bO2S:T!sO&T!sO>cO2S:U!sO&U!sO>dO2S:V!sO&VQ8[!sO;eO2S:W!sO&WQ!'Px&!sO5fO2S:X!sO&X!$n#%!sO7gO2S:Y!sO&YQ8!sx<hO2S:Z!sO&Z!#8+$!sO8iO2S:[!sO&[!ul>jO2S:\!sO&\Q8l!sO;kO2S:]!sO&]!sO>lO2S:^!sO&^Q8o!sO;mO2S:!$5}%:_!uC>nO2S:!%s7%:`!sO>oO2S:!'V?%:a!sO=3GQ5oO1S:!y\$c!sW&c!sW@:bO1S:!y;$e!sW&e!sWAdO1S:!xr$!%vr%:g!sWAfO1S:!xQ$i!sW&i!sWAhO1S:!x0$k!sW&k!sWAjO1S:!wg$m!sW&m!sWAlO1S:!wF$o!sW&o!sWAnO1S:pO2S:q!sW&q!sWApO1S:rO2S:s!sW&s!sWArO1S:tO2S:u!sW&u!sWAtO1S:vO2S:w!sW&w!sW'!#|-4!s$GS:xeQ:xeg02BES:yQ:RQ2UQ8Jg02CTS:zQ1CO2S:{Q8MQ!s4$Q5_Q8SO4S:|Q2UQ!s@0b!s@&}!s@4c!s@&~!s@4dQ8[O4S;0!s@4eQ1cO4S;1!s@4fQ1WO4S;2!s@4gQ8!sZ$3!s@4hQ8fO4S;4!s@4i!tj%;5!s@4jQ8lO4S;6!s@4k!s@&7!s@4lQ8oO4S;8!s@4m!tP&9!s@4n!s@&:!s@4o!s@&;!s@3:b!s@&<!s@4d!s@&=!s@4f!s@&>!s@4!v<'?!s@4j!s@&@!s@4l!s@&A!s@4!uF'B!s@4p!s@&C!s@4r!s@&D!s@4t!s@&E!s@4v!s@&FQ2VQ:{O1S;G!#=D@!s$9S;HO2S;IeQ;IQ7sQ1!$x$+!#=p%BQ3Hf0O3S;J!}/%;J!#;t%S;KpB112!#xv$!s_7!#y`$!sd%L!sd&L!sd+M!sd%S;N!sg<I!sb%O!sb&O!sb+P!sb'Q!sb<J!sb%R!sb&R!sb+S!sb'T!sb<K!sb%!#?X%;U!sb+V!sb'W!sb<L!sb%!#>q%;X!#<'%S;Y!sb'Z!#v_$;[O2S;\O2S;]O2S;^O2!$1L$D3S;_!$[7%B!v^$2Q;KepB0120Q7sQ;NQ;^Q1CQ;_!%~:$!sM,M!sM/QQ;]!sM'J!sM0P!sM/TQ;\!sM%g02EQS;`!sR0S!sR/WQ;[!sy'Q!sM0V!sM/Z!$=^$g02G5S;af0O1Q;Y!sH'!#G~0!vh2g02HVS;b!#GS%E!#GS~!#GSeA!#GSTB!#GS&;c!|k+d!yE&d!z%&!|h9;bQ;c!|f1!#@V%;e!s_G!|^&!$Ko%;f!sZG!|V&!#A5%;g!sZG!|N&h!sZ&h!sZG!|F&!#Al%;i!|F&!sZ&!#={0S;jeQ;jeg02IaS;k!yB&D!yB~!yBg@!yBUA!yB+lQ!#8S13HQ1cO!#=l3!$1V&!sB8I!s=9J!s=9K!s=9LQ8oO4Q!#9h0S;mO2S;neS;oQ;nQ7sg02K0S;p!$P'%CQ;cQ8Mg02L>S;qQ2?g02MJQ!%<b$1WO3S;rQ2YO4S;sO4S;tQ3l!%:c5A!$Mk&;u!sA$QQ6E!y`$_!sM0B!sM&Q!&Aq$!$T?%012>S;vQ7s!z;'uO2S;w!sg&;u!sU,S;x!$hiK!%#j$c!s+$dQ17O1O2Q6gO3!#}`0!w`%O2S;y!#}e$;z!#}e&;{!s{&!s/]!$iDN!#~1$f2!s6'n!$i00!$i['!$~$$3O2S;|f5Q6pO4O4S;}!$iNe6QQ7QO3S;~!$i>0<!$zK}71!$zN&4O2S<1O3S<2!#nG,!sB%[O2S<3Q6}O3S<4!#oB&!t,@<3!$wO2<5!u=w!$0Q$!tcP!#qT'O7S<!${hf<!$|d'<7!uZ}!$jYI!x,%!uZ08!$&fY6=Q7W!#tnQ!$VN&S<9!$isd!#hS$!#3u5!$V~&f!%c@,S<:!$ik$<;!$ik-3O2!$i;$7_O2S<!$|H,2!$5/$!${g+!#<8$<=Q!${]-4!sL$!$iU/6O2S<>f4O!#TL&R!$|>%!$|$'!$d<$_f6Q1iO2Q1kf7!#7K&<?!$&{E!$'%B!$i\+9!&}I-!$iK/Cp,1Sf7fPfQfap+0!%m#$f!$iO1!$6L=!#7}3g02NVS<@!s1%O?!sK$lO2S<A!#8&$!#7d+<B!sb&<B!$6K7!#6/D!#5LD!#3WD<!$4fz<!$4[1<CO7S<D!t<Z!$4CB!~1%!#{B6!uLR!$5n89O6S<EQ!$?PM!#:M$SQ45!$7\$!#ws'S<F!~TlB012G!s+$H!z^<<;Q<<Q7`!$58&f6!$512<>!s8-<Q1RQ7^!s8+RQ1_Q<?!#@q,<G!}Rk!s+$!$5[2:5!}dEafbp+01!s'$fO>!#v81!#Br%SO2S<HQ6ZQ;uO1S<IO6!#J^+1_Q6[Q;c!%F#$<JQ!%m#%!uf&J!#D0-S<Keg02OhS<LQ;cQ;rO2S<MeQ2?p-0g02Q3Q;qQ2?Q;sO3S<Ng02QPS<O!#FC,g02RZ!sL0PO4Q!sv%<PO!%kv-101S<QeQ;teQ1LO4g02S7S<R!#G9-2UQ8J!su%O2S<SQ;sQ2VQ<!+0~$<TO4S<UeQ<Ug02TFS<Vp,2fxQ1qg02UXS<WQ5SQ2UQ2?Q2Y!s/-VQ2?!#45$S<XQ2UQ1?Q8KO1Q63Q8K!%1l$2V!s<'!t;%YQ8NQ;HQ<Tp+02FQ!#M_~!#M_^B!#M_HS<ZQ5A!#M`%CO1Q5CQ2<!%l%%DQ2>g02VeS<[Q5aQ2FO1S<\Q2U!v=$!#M\%!s4,!#I3%1S<]!s<&8E!sE-JO1S<^!s7-KO1S<_!s7-LO1S<`!s7-MO1S<a!s7-NO1S<b!s7'!sQ'8B!s/'F!sA'r!s/'FQ5qQ5aQ1lO1O2!s<,8GQ5aQ!%Lu&!sA-GQ5M!uM/5N!s40O!s40P!s40Q!s40R!s40S!s4+8C!s/'D!sF-V!sT0W!s40X!s40Y!s40Z!s40[!s40\!s40]!s40^O1Q2V!{@%3!s$ES<c!sEAdQ2Vg02X4S<eO1Q:!wk$:{Q!#ly'!#lh'!#lW'!#lF'!#l5'!#k|'!#kk'!#kZ'!#kI'!#k8'!#k#'!#jn'!#j]'!#jL'!#j;'!#j&'!#iq'!#i`'!#iO'!#i>'!#i,'!#ht'!#hc'!#hR'!#hA';F!s/&!#Vu-8f!#Vu<!sB8I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=85!uJ95!u-95!u-95!u-95!u-95!u-95!u-95!u-:P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=9[!s=9\!s=9]!s=9^!s=%!#pMX!s$cS<fQ2UQ;qQ;rQ2VQ;q!#<v$gQ2V!#>T%;qO2O1S<h!sF'Q2UQ8J!s%'KQ1CO2S<iQ:zO2S<jQ8KO2S<kQ8MQ!s4$!s/$iQ:zQ8M!sV%!#_Y$O4!%`V$5rO4Q2VQ<k!tJ%lO9S<mQ7qQ48!#{U$Y@S<nQ3q!%1w$2S<o!sz$!s9+Q!sU$O4S<pO2Q1FQ<og02ZOS<qQ1qQ!#@0$49Q<XQ<Yg02[VS<rQ2<!#?S$g02\hS<sQ1CQ<ZO2Q<TO5S<tQ!%38&8Q<pO3dQ4:g02]HS<uQ16f0O1Q16f1O!+AU$FQ16f2O1f1f0!%t++2]fS<vf3f2O2Q!s/$!&8+$<w!#FX$!#S`%<v!+IU$!s/%0!&,/$!sx$3O1!sA$!%<X%S<xQ<w!sB&4O1!t$$!sB&g02^Pf2!tO%f0n20!#D6&12!s-%0i2I2b!#bd$Ii2J2b!%@6$Ji2K1n!s1$KS<yQ!uW4<!+Tw$I!s+$J!s+$KS<zf0Q1<Q2=Q1NQ2<O1S<{!%0#%2<!wO%!uR$!sK%!uT$Q1<Q<{O2O3dO4i2L1HpB212LS<|f4!+cy$f0OL!&-z-g02_4S<}!#k%%G!#k%~!#k%eC!#k%TD!#k%&<~g02`?S=0Q<mO1S=!yb&QQ!+Po&Q!+Pj$2aIS=2g02bWQ8Ng02ceO2S=3Q=!$U-$2YO3S=4!%'K%!&/c'If1O2S=5O3S=6!#Mq,!+&[$2dnS=!%{/&EQ<~Q<mO4!&3A4!'6O%2!'4q$S=8!&3D,!%+[$!u>$f8S=9!u>&:O2O1g02g@S=;Q<~!se$g02hMS=<!sJ&=O!&@/&!#pq$!zM$2!&H01!xu+H!xu~!xugD!xuUE!xu'=>Q!xh0!x75J!#3M%=?!x42Q!x/+FQ=>!x/:H!x/&F!x/&@!x/4=>Q!wz%Q=;Q=>!sv&!wh9!&9^@I!t:&G!t:&A!&9a-G!s@,O!&9HEF!&&M-E!&@p+!&9BIF!#cB,=B!u9$!&9B8=B!&9BHK!&>G;=CO!&F4/!zz1J!zz~!zzgF!zzUG!zz+D!zzCL!#43$EO3S=F!z}<HQ=D!z}:J!yi&H!yi&G!z}5D!z}/D!sv&!z}3!wZ0K!wZ~!wZgG!wZUH!wZ+HQ=1f1!wZ51G!#?w$S=I!wc&M!s5%JO3S=K!wc<IQ=H!wc:K!wc&!+R~$S=L!wc+1!wc'H!wc/H!sv&!wc1!#3Z@M!t2&K!t2&M!#3Z3K!#3ZKJ!#3Z-I!#3ZSJ!#3Z-N!#3Z>N!#3ZHO!wG%O!#3]8P!#3]/!z{+M!z{~!z{gI!z{UJ!z{+QQ=1f3!z{86!vK%R!vZ&P!#;\&S!zx<L!vP&N!vP~!vPgJ!vPUK!vP+T!}R:N!|F&L!|F&U!|F+4!}R'T!}R/T!sS%!}R3!wN57!wN%V!wN&Q!wN'W!wN<M!wN&O!wN~!wNgK!wNUL!wN+X!wN:O!wN&M!wN&Y!wN+5!wN'X!wN/X!sS%!wN0!#5x@Q!t0&O!t0&Z!#5x3O!#5xKN!#5x-M!#5xSN!#5x-!'^+>=!'^+H2S!z'%\!#5x8]!#5x/!zf29!sa%^Q=\O3S=_!z]<P!z]&R!z]~!z]gN!z]UO!z]+`!z]:R!yS&P!yS&a!yS+8!z]'`!z]/!y/$P!z]2!vl/!$g]&S!vl~!vlgO!vlUP!vl+b!vl:S!vl&Q!vl&c!vl+9!vl'b!vl/b!sS%!vl-!~IAU!t-&S!t-&d!~I4S!~ILR!~I/Q!~ITR!~I/!'0Y>=!'0YH2W!#Mw<f!~F0!z%+S!z%&U!z%~!z%gQ!z%UR!z%+g!z%:V!xy&T!xy&h!xy+<Q!%eK-V!v;~!v;gR!v;US!v;+i!|[/i!v,%!|[0!vT3W!vT&U!vT&j!vT+!#c^$FO1S=k!sH,O3S=lf!'`K$0!su&!s[3!w1+W!w1~!w1gS!w1UT!w1+mQ<\!w1+m!v@&VQ<eO1O3S=n!w9<X!w9&!+ik$S=o!v\+>Q!w1%!+j,&!~Y%ef0O1Q=lQ<yQ!#hD'GQ=k!#h<&F!#h<2G!#h<'=k!#h<%!#h7$!#>K&H!sM$F!,Ep&<!sj$dO3Q=k!'S<%=Q=kQ1=!u45Z!u4&X!u4&p!u4+@!%pK$X!u3+012FS=qf1Q2!'XM$!ss4!'OZ%2!'M|$S=r!ss+?!#7e%!'N>&g02iVS=s!#8Z=[!ss&Y!ss&t!#8Z3Y!#8ZKX!#8Z-WO2S=u!#8]QX!#8]-v!#7]$wO1S=x!#8c8vO2S=yO1S=z!#8iD]!#8i<{!#8i&!%y9$!}X&!wl-!v&&X!v&-!,@05@O4S=!%|:/f@!%|7$=!%|7%=~!vY9W!vY/V!#<5'S>0!st0AQ2LO2S>1!uz$!$6+$>2!sI3NO2S>3!w$9W!w$->!&zy'S>5!sh0QO2S>6!w/,>!&{-%S>7O2S>8!w/'S>9!w201GfBf!t%$:!w;&\!w;5S>;O2S><O2S>=O2S>>f0Q7sQ=|Q>=Q!&%p,f@!&%m$>?!&%m,S>@!w#24hO2S>A!&%m1>B!sM3jO2S>C!&%j$>D!sD3nO2S>E!&%g$>F!sA0pO2S>G!&%a$>HO2S>IO2S>JO2S>K!&#+&!ud$Z!'@b%!%~t-!u/'!~9&>Lf`Q>?f8Q4fQ48!#qW$Q4fQ2X!zL%!%{b$>BQ>J!t&3h!t&5!ug+!t,'Mf\Q>Af8Q4h!t,-h!t,3DQ>I!t,3j!t,14l!s|,NfXQ>Cf8Q4j!s|-j!s|3FQ>H!s|3n!s|2o!s|,OfTQ>Ef8Q4n!s|-n!s|/!ss2p!ss2q!ss,PfSQ>Gf8Q4p!ss-p!ss-!$kC'=|eS>Q!z2$~Q><!t32!,Jc$!w,-P!t3,Rp+02SQ=}f8Q2I!t6,2I!t6-S>S!v+$9Q>;Q>!{B$>2Q>8g02j0S>TQ1=Q>1!#>3/[!#>3~!#>3eW!#>3TX!#>3&>Ug02jNS>VQ<dQ2L!#3{$Q1N!sO'Q3HQ=uO3O1S>Wf=Q2LO!&/T$=Q>W!vo%X!}G&>1Q>WO3S>Y!&14+!sl%Y!&vb/XO2S>Z!sy%[!|B1Q!}E1\Q!&0{1!&PF'YO1Q>ZO2S>]Q1SQ!&0y'7:Q!&QG@[!#7s-!sg$^O3S>_!&QT7[O1Q>^O2S>`fRfVfgfh!#=0$5!%Xf18!uy'[!#8K-aeQ1GfB!#8f%bf0O6i2M1A!s[$M!z9$5Q>7Q!z4&!&&:&>UQ!wU&N!wU,1!$gt0W!$gt'lO2O1S>cf=Q2N!wb,c!}X$!td&3Q>c!#A='!ss5X!ss/S>dO1S>e!w_3!#:L3!'d#,S>f!tx%!x%'!w~3>dQ=wQ!&5gpSQ6T!'r:-!&5x-;~!{Z$!$`?%!$ReE!ta&1!&5o'W!v'$Q!&5z,Q<!'3w$!&5x/!#DP$Zp!&sF4!y%+eQ=xO3!xy'NO2f0O6!xq&!xh&6!xh4Q!xh1!&<7&WO2!$Gk'!xe$gf=Q2Q!xe,g!xe/6Q>g!xe3!sp'X!sp/S>hO1S>i!xb3!#?F$f!xH@hQ=y!xH0!%Lg=!xEG!s+%?!&N^-!uh,!&;;$!sI'7R!'wLU!uL%f0!uv/!u`&7Z!xM,!xG&!'wS0!xC,iQ=z!xC,Q!xC/O4S>jO4i2N2_H!tN$N!#Bf$f:f1g02kXS>kf1Q2XQ2XQ4:f0O5O2i2O2Hr!sU$O!s+$1S>l!%#z+i2P3Hms!t0$P!s+$Li2Q4__rc!s4$Q!sZ$Pi2R4Hinv!s4$Rf1f0O2n211100001012!s/$0!#RL$Li2S3Hf!tC%S!sSET2H!,\3$T!sRC!s+$2!sL'0!sL-!$9q$i2U1e!u-$Ui2V4Hsok!s4$Vi2W3Hfb!s3$Wi2X3Hv!s3%Xi2Y5Hpin!uy%Yi2Z4Hsc!wd%Zi2[4Hsc0!s4$[i2\2Ei!tR$\!,7C$2Q5;O1!&`r,!'5E%!&J/,tQ49Q5uQ!'45/>mQ!&JE+>nO3S>oQ!&xx1>n!$w<;1!$fC5!$vy&NO2S>p!&wS,!&wJ,>qQ!$ww8eQ>pO3Q7N!sP+r!sP&!s/,q!s/4!sJ~Q!&wt_!%wg&2!&vp,>sf7!s@'q!%x%4!s_/nf7!&c0,7!$xp/7O2!sD/O4!%x\Cg02liS>t!#4P8!#4gD!$wR%8O2S>uQ7Q!#4Z%!$y=&O6S>!&wCBQ!&x\D!&x/CQ!&urD!%{=f7!$u'Z<E!vkA>uQ6>!$|l,>w!$j5,!&rS0!$iYaDi2]4__x!+/8$]!s+$ES>x!~#<!#98&f3!#A0+Q1\O3g02mMS>y!#S~&z!sQ%f5!#YV%!s3$2f6O3!&qe,f4!$uS/9O2!&`P'7CQ1of6!%y[,6!sF&!%y[$6!&`z-;!$uw$<O!$uw&<!{c$;!sV%Qf>Q1Uf:!'P&&!tZ%!,A#$!#UN'!s+M!$k=BD!s+$]!s+$ES>{f0Q!&`I1Q7Fp!'60$!#H>+7Gf2!&r\1p+029O@!#<k-Q7HeQ7JeQ!&qe/!#7I+!%0i%!&qP$22Q7MO!$L=$>!%ena!~r:7SO!|WD!%f2,!sl;YO6!{/J!$|x&7[Q!z&'Q1Qf2!%w]%!xO-!#@u&!&#v$!&et'!s]+!xD:E!wu$!we$f2!wH%4!wH022Q7cO1eQ7dQ7gO6!s7$hO1!&`l2>mO4eQ!&`\&Q!&`W9>oO3O4S>|eQ>|Q!&`R$!&`B'>mQ7pO3S>}!&_y5>}O4S>~eQ>~Q!&L~'8UQ9mQ!&4R7!&3}3!%5YEi!#=F0JO2S?0!#==/?1!s[&?1!#;N-S?2!#;57>s!&vp,!&3iJ!#9&D!&43~WQ:0O7S?3!$|H\:1O7S?4!#8|\:3O7S?5!u9[!$|b8:O6S?6Q!#9S/!&2}-!$|+ni2^4__p!',@$^!zA?>z!#8O&^Q7\O2Q7]O2S?7!#8E%3O2S?8!$|Z'5!&AX$?9O2S?:!$|`'1_!&rK$!$|T%S?;!$|i+C!s;+<!#8i'9!#3@'Uf7!&?`$?=!#8co!$|z/!s+$^f0Q:N!$}''p!&?X$2A!&3X75!&3Z2p+02<!#8j0O4Q!%nd%!%^D%Q!%UY%!%CB&Q!%B\-;uQ!%Ai$;wQ!%AK,!~sE!#I#+!~|'<!sw$<AQ9{O3!%A:$?>!#3%,?!#3%&?!sr3?0Q?>!sN+@!sN'!s/>!sr/!%ARA!%1VD!#:,9<0O6S?A!||C!%1rE!#4EC!%2<[!%:f@}Q6<Q<!#Un&S?B!%;K0!t[;!%<S]:2O!uAy!%=%$!&7}&S?C!sVBQ!#Ga0?D!tf-<!#Gan!#56&!%23:!#G1'?EQ<<Q!%=%$1QQ!&4;$7O2S?Ff9!#Fn+^!s3$!#G?&7O2f5!#F=%!%/y$f6O2S?G!#Fc$!s:'8O2S?HQ1Uf8!#4q'!%=R,8!%=R'9!&r+&2!#5,O!#53O!%=a$4T!#Fj,!%=d<!%3$$!%=f$p+02>O?!#BE/!%=k=!#3K1!#4,'6iO3Q!&L{'!~~,!#?p2L!#SK';|f4!%Ln%!#32B!~nF!{g[9~Q<C!&Kf^!%;=/!#@+S!|11F!|'b!%;;E?EQ!#=Y$6Q?!{Z$!&IQ%:!&Ic$S?IO2Q7a!%8:%!{0%5!{0+6!%UZ3!z~^!%;%2!|K$!zj$O2Q2bQ:5!{&:!z~&!zy&!#oo04Q<HQ<IO6Q<KeQ<MeQ!%8}-Q!%8G$Q!%8B+Q!%8=749Q!%8='S?JO3S?KQ!%7s3!%5cBQ!%5^%<O1S?LQ<d!$4<&Q:bQ<fQ<gQ!$zd,<lO9S?MQ>}Q48Q!$yI3!s@$O4S?N!#M{$<oQ!$yD1!tq%!$xv/?N!$xv$Q!$t}<Q<}Q<~Q=0Q?MO1S?O!$rA7Q=2Q=3Q?O!#U|$YO3S?PQ!$qk3Q!$qf0?M!$>U'!$qL7Q=9!tD&Q!$7^&!$qB%Q=<!s@&R!$q=I=>Q!u20?PQ!$nLB!tm/!$n27!te,!$n2&!t]:!$G95!$mp0!y&$!$mp'!$kU:=D!u:5!$haA!u:/!$hG7!u:-!$hG%!u:4!tL'HQ?O!$em,?PQ!$eJB!tL/!$e07!tL-!$e0%!tL2!vX7M!vX4!$dn'!$bP4=QQ?O!$_v,?PQ!$_V?=T!u+0!$\b7!u+-!$\b%!u+3!t:,!$\B>=X!t:0!$YN7!t:-!$YN%!t:0!v>7Z!v>4!$Y4'!$Vn4?PQ!$VW?=`!tr0!$Sc7!tr-!$Sc%!tr1!$Sc0=b!sx0!$Po7!sx-!$Po%!sx-!uj7d!uj4!$PU'!$N:<=g!tX0!$KF4=i!tX/!$Hl%!tX0!s`%!$Gu-<{p!$HJ-?S!$HJD=mQ?L!t5%!$E[1!$EA/!t$%!$EA6?SQ<|!#xI%!$DY%<!$DY,<!$DY$<{!#|['<{Q!$Cm$=!$Cm,!$CS0!$Cm,O3Q!$CN4!$C40!$CN,O3Q!$@bF!$Ej,O3Q!$<v0!$5v-!$4~9Q>XQ!$1?'>[Q!$0Z4!$0H1>xQ>{!#?,-ZO2!#fx0>_!s=$!#U;->`fN!$0$1!xL$!#U418Q>aeQ!$/h$!s9$MQ>jO!#YH$NQ!#{n-!sD$!#{g%!s+$!#{_%!s+$R!#zVGS!sLH!#{Jc!tl$U!s+$V!s+$W!s+$X!s+$Y!s+$Z!s+$[!sp$\f0O1n10212F12101021112U1112K!sN$F!s+$1!}t6!+Be7Q49O1Q2DQ!+B/?!+?i-ei2_1!#Fb$_!#|F'6!#|F+!#g%&:!$;>%<!$;>~!$;>e8!$;>T9!$;>&?TO3S?U!$#0,!$##'!+5E-?V!$##,?W!%xL58!%h#&?X!v:$!'}B<<!+3i-!'~\;;!$;q/:O2S?Y!u>$!x5%!+3O'Q!+3J':!+3J/9!$:~-8O2S?ZQ?Xfb!~D&6DQ!+,m&:!}e$!$4d0!sL'UQ!+%Q&:p!+%QQ;Q1!'Gs0!#Tm'!upB:Q3HQ53!uc1eQ1_Q?!,Uv$Q6ZQ?X!+%IB!tN'!$CE'=!{,~!{,g9!{,U:!{,+[Q5q!#r|$!v~>6[Q?[!+%>>:Q?T!+%>$!~j&?UQ!{a,!$/F>!#e74!$-[+?\!sE&!s/]!&#%B!#xJZ6uO6S?]!#VwC!$'4~!$'4~!$'4&!#b~F!'~{'?^!#d90!#{8:9!#{8$!#bhgD!s+$!%yZ7CQ7!#bh-_Q7<Q7>Q7AQ7BQ7!$Uz$RQ1Sf9O2S?`f!%K%'f7!#{t?!s+A!$%XHEf0Q1U!$Jw/;O1Q?YO3S?aQ1c!#Ar2?a!$K#7!s[&2f2f6fGfHfXp+0!&h9$4!%n:0!,s+&!'uZ&9Q3HQ?Z!$\z%O1e!sG,6[!~,$!'u\%?T!'u\+!sO%!~U1?VO4eQ!'_k$?UO2!#~00!sI$!#~0'?WO3O4S?beQ?bQ!'_\1;Q?[O3!sS&?VQ7oO3S?c!#~=0;Q?[Q?cO4S?deQ?dQ!'_31>!$\D$?e!'_3=>!$\D$?f!$\D1?g!sP6jO2S?h!$\G$?i!sG6nO2S?j!$\J$?k!sG6pO2S?l!$\P$?m!sG52IO2S?n!$az$?o!sG6NO2S?p!#;^2:!#>x'!%Y[$?r!sa6QO2S?sQ1!'_3,!+X$%S?t!&HE$?uO2S?vO2S?wO2S?xO2S?yO2S?zO2!'_$$?gQ?z!#K1$?iQ?y!'_$$?kQ?xf8!s1$mQ?wf7!s1$oQ?vp+02!s4%rQ?u!$J`0!'_3,:!u6%{!'_3?;!'_3,!~L$!$Jb3?{Q?q!#KP+8>Q!'\f&<p!'\f:!sZ$!'\f$?pp+023!$]}$!v4$p!+h`$!'\f=!yw$!#>b+>!#>b~!#>be:!#>bT;!#>b'|!'\c5!|K$!~}$|Q!'\[4?h!sD-!'\K3?j!sD-!'\;3?l!sD-!'\33?n!sD-!'\'3!|3%!sD%!'\'4!{n%!sb&!'[s=?}eQ?}eQ8IQ?|!xL%8NO3S?~eQ?~Q!$31$1QQ!'Ue$!'UD$!'T~$!'Th$!'T?$!'Sy$!'Qr$!'S5$!'RV-!'R8-!'Qt4;O2S@!&y&&;Q8fO2S@1O2S@2Q9_O2S@3O2S@4O2S@5O2S@6O2S@7O2S@8O2S@9O2S@:O2S@!sp$<O2S@=O2S@>O2S@?O2Q!'J00!&zD'!'GU+!''|7Q9wQ!'Cl1!sN2!&x'%WQ@?Q!'CiH\O!&{J8!$/L;!$5u,!++~D!#C&D!#B>f!$57D!$4pD!$4Q[?^Q?6O7S@@!sg+!$49z!s+$!$41??_Q?7Q?8Q?:Q?;Q?<Q1QQ?`f>O2Q!$2u~!$2u'1UQ59!#Aw%!$2},Q59!$2{9Kf[!$Db$\!$3$&27!$2{37sQ8ZQ@>Q!'>l'@=Q!'>['@<Q!'>J'@;Q!'9|'@:Q!'9k'@9!'1#&kQ@8!s/$!'9Z+Q:AQ!'62/!{{3!'2^,@7!'2A&nQ@6!'2M+@5Q!'2<'@4!'2<+@3Q!'2<H9!~P8:HQ!'/#69!~U7@2!'/#%@0Q@1!t<3Up+02=!'/#'=p+028!tB9LQ!',#0=!sY=O4Q!'#c>O!'#`1Q!'#['?!#=I~!#=Ie;!#=IT<!#=I&@A!'#[$@BO2Q1UQ@B!&{s9@A!'#[$@C!sO&C!sO>cO2S@D!sO&D!sO>dO2S@E!sO&E!'#[9@A!'#[$@F!sO&FQ!'#[8@A!'#[$@G!sO&G!'#[9@A!'#[$@!+dD%@H!'#[9@A!'#[$@I!sO&!'aU$!sO9iO2S@!&lY%@J!ul>jO2S@K!sO&K!'#29@A!'#[$@!&lm%@L!sO>lO2S@M!sO&M!'#[9@A!'#[$@N!sO&N!uC>nO2S@!&mT%@O!sO>oO2S@P!sO&P!sO=:!yT$Q!sO&Q!sO>!y'$!&n;%@R!sO>!xZ$!'/T%@S!sO>!x1$!'/T%@T!sO>!w`$!&nz%@U!sO>!w7$!'/T%@V!sO>!vf$!'/T%@W!sO>pO2S@!&oa%@X!sO>rO2S@!'/T%@Y!sO>tO2S@!'/T%@Z!sO>vO2S@!'/T%@[Q!&~[`@\eQ@\eQ:yQ@AQ;HO2S@]eQ@]Q!&u{7>!&l6&@!'/Z%@^!&s9&@_pB!&u{<>!&l;/@!'/F%@`!sd+a!sd%S@b!sg<!&lC$@!'/$%@c!sb+d!sb'e!sb<!&lK$@!&m#%@!&m#&S@g!sb'h!sb<!&lS$@!&kw%@i!sb+j!sb'k!sb<!&l[$@l!sb&l!&u{&@m!sb'n!#T\$@!}P$!ym$qO2S@rO2Q!&t,$!#[X$>!&t,%@_!&t,,@bQ@rQ!&uv-!sM+a!sM/eQ@qQ!&uv-!sM+d!sM/hQ@p!sM&!&uq$!sM+g!sM/kQ@oQ!&uq-!sM+j!sM/n!$xF%!&ul%@m!&ulGQ;bQ6\!y}+!'05%@s!&phB6\!yx1t!s_&t!s_G!yp&!'0q%@u!sZG!yh&v!sZ&v!sZG!y`&!'1P%@w!sZG!yX&x!sZ&x!&s5?@yeQ@yeQ;kQ5DQ;mO2S@zeQ@zQ7sQ!&n`'?Q6\Q;sO4S@{!$R\+6Y!tM&!&m}'81!&mk4Q!&mh'6YO!&Q2&6Y!sO,!#OOD!$SFO;y!$SF&@|O!$SF'@!'lC&!s/+!$SF-@!'lk'@~!sN'!s/>!sr/!&mrXr!$t3-of6!$GfJ!#Q{C!$SV~!$SVC?B!$QyG!$S%^<E!t-E!#R^,!u6RC!$`u:;O6!$Ra?!#nygB!#SfN1!+a'&4!#nb0SA0!$r1+6!&il+1Rf4!/pk$!$SL+?Ff:!$SB-!+f--!$SB/?Gf!sj$!#3p%f;O2f?!sA&`fAO!$S709!$K,':!$S7^!#pUO!s+$!#UY4!#4k$1!'I8%!#pt-@!$$m-!/_D$A1Q1cO2SA2!$T11QA!$T42?!$L0%LfMf]f^p+01Z!&`;&29p+02:OC!#R/4!x??!#3k+!$SyD6o!&yi'!#39e!}gE!&iG]!$S]]?^!~MH!sd;6!$TC<!#^G~!#^G2A0!$TW%7!$TW'9Q?I!|L&Hf;!s:%=Q1Uf6!$\n&!&hMx!|#+8tQA!$TI%!{B=!{>&!{9/?!#Yg1!#=`%!$/y%6YO1!&hM-6^!#>-+]!#>W-eQ<LQ6\Q;rO2!&h/%Q<NQ!&gr'?Q6\Q!&gb&!s1%!&gb1eQ@{!$U`&R!s\0TO4SA3eQA3!$Us4?J!$UR2BQ8@!$UR+?!$UR1@!$UR,CO1SA4Q!&_/'!&d2,!&c}4!&cu'!&cm'!&ce'!&c]'!&cUPq!sA'GQ!&_x@!$WADA5Q?c!$WA7!s@$O4SA6O!$WA:!v`$!&QZ,Q!&QU$8@!&QU%!$WZ,A6!$WZG:RQ=0QA5O1SA7!$WZ>A!-fw%YO3SA!%A6&!%`F'!-\Z5Q!$L=-AQ:RQA5!%oE6!-`c%2!-`c3!#s'$:RQ=9!to&9!$K&&:R!sX%=<!s@&:!$X,I;lQ!u]0!u@5F!u@BB!sj$!u@8D!u@&B!u@9;lQ!u8,;l!sP%!u0:!%xk@E!t7&C!t732D!s=,!uZ&!%g4?B!#<u-A!%xhSB!%Oa,A!/Dt>A!/DtEp+02G!%f}:O!$[/7!#gh$F!#gh%<Z!#e[-C!#e[&A<!xaCH!xaBDQA<!xa:F!$c-,!xa6A<!xa-A<!ss&:!$\#8<~QA7!$\#,!tw+=IQ=5!tn>E!sa$5!$a[6!$\2&<~!tW-!$aS&!tW2!$_dC!ys$!$_d:!wU+I!#l?~!#l?eE!#l?TF!yb&QA7!$^a,!wf,RQ=E!wf>HQ=D!wf0!$b@+!$^l'D!wf-!$b@&!wf3!tE3VQ=J!tE>IQ=H!tE0!$b9+!$^w'H!tE/!$b9%!tE0!$b7C!tz$!$b7:!t}0^Q!&F>2Q!$b23!t}/!$b2+!$_&'T!t}/!$b2%!t}1!$ap3!sx/!$ap+!$_&'X!sx/!$ap%!sx-!$anC!uu$!$an:!tX+O!|&&Q!|&~!|&gM!|&UN!|&+5!$d,6!$aY'`!w//!$d,%!w/0!s`%!$cm+!&',$CO1SA=p!&6$'O3SA>!$aa2!s[2!$dJ$A4O!$dJ1!&$S'!tB1!#7u,T!#7u%!/pu1>QA!s=-O!$b2/A>!&$M/DQA=!&$M&CO!&$M1D!&$M'A=!&$M=C!$br,C!$br$A=!$br'A=Q!&$M'!$eb,!%ba%T!tq+012Ff1Q2D!$cA-!$f~+?!zz&!$f~+!$cA4j!{P4!$f-&Q!#?ACT!#?A-S!#?AS!/p:,SA!/Nn>A?!#?AHY!#?AB!$eY/!vv-!up&T!up-!%~~$!%~f:S!up/R!%~f+A@Q1QQ!%~I-!%~?:S!us/!/K+2!%~2-A!/K+,SAB!uS%SAC!uy0!%}~'X!%}~5ADO2SAEO2SAFO2!$h''AFQ7sQ>@Q!%|'1V!%|'$>Lf\!%{g8!0@$'WO3SAG!w%&!%{u9V!%{u$>MfX!%{V7!sf2!%{V3V!%{V$>NfT!%{@7!sf2!%{@3V!%{@$>OfP!%{&7!sf-!s]2pO2Q>PfO!%zl7!s],!#pC'=|e!vx$~QAE!sr22IO2Q!%zS$O!%zS7!u<1ACQADQA@g02mjQABfKf0O1O2i2`2E'!{1$`Q!%h6'Q>kf1QAG!%h1-!sJ$!%h'%!#r6+pB!$k8~!$k8~!$k8<!$jbK2Y!$jbR!s/$_!$l;Ji2a2Ev!s2$ai2b2K!so%bi2c3K2!s3%c!v6+0!v69i2d3K2!%Wr$d!%kmDe2K9!s2$e!vi7!sR1f2K8!s2$f!sR=i2g3Hf!x~%gi2h3HfS!s3$h!sZ+!u/<i3_H!u/%i!sSEj3_H!s3%j!sSC!s+$N!sL=i2k4Hcf'!w@$ki2l5HPBL!s5%li2m4Hsp!s4%mi2n3BLd!s3$n!{m%i2o3TD!s9%o!s9'p3T!sL&!-v/$!|;%ni2q3BL!%q;$q!sX-pi2r3T!s?&ri2s3Cp!,2e$si2t5C594!uB%t!v7Eu5C593!,VM$u!xCEv3C1!sS%v!sSEw3C!tW&w!xq?x1a!u@$xi2y3_H!zx%yi2z2M!y0%z!t9E{2M!yO%{!sRC!s+$i!sLHj!sLHN!tlE|3Ha!%ua$|!sSE}3Hsc!s3$}!sS'!}G7212x!tN%i2~2H!#sx$~!t,D304HPB'pB0130!sTE13HS!sS%1!x1>323H!{h%32i333HGR!sZ$3i342MF!s2$4!t;E53HAG!sS$5!sSE63HRC!sS$6!sSE72HB!sR$7!vq=i383HF!u<%8i393P13!sZ$9i3:3P1!zV$3:i3;2Hv!s2$;i3<2Hi!s2$<i3=5Hstrm!s5$=i3>3P1!tO$3>i3?2HK!s2$?i3@2H!v1%@i3A1!se%Ai3B1X!s1$Bi3C1!sl%Ci3D2m1!s2$Di3E4regs!s4$Eo").
Qed.

Lemma dloop : forall k (i : Z) regs m1 m X,
  i + Z.of_nat k = 224 -> (1 <= k)%nat -> 0 <= i ->
  FI m1 m X -> KR regs -> getr regs 10 = zw (p_strm p) -> 0 <= p_strm p < 2 ^ 64 ->
  (forall n, 0 <= n < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) n < 65536) ->
  getr regs 12 = zw (S + 340 + 4 * i) -> getr regs 13 = zw (224 - i) ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f__tr_flush_block + 0x99c)) : word) m s6p_rom)
           (mkst R (if anynz X (32 + i) k then ((waddr! (AddrP.f__tr_flush_block + 0x98c)) : word) else ((waddr! (AddrP.f__tr_flush_block + 0x11c)) : word)) m s6p_rom)
    /\ KR R /\ getr R 10 = zw (p_strm p)
    /\ (anynz X (32 + i) k = false -> getr R 11 = zw 0)
    /\ (forall r : reg, reg_in r [11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL Hlast Hsp.
  induction k as [|k IH]; intros i regs m1 m X Hik Hk Hi0 HF HK P10 Hstrm Hty P12 P13; [lia|].
  destruct (dstep regs m1 m X i HF HK P10 Hstrm ltac:(lia) (Hty (32 + i) ltac:(lia)) P12 P13) as (R1 & Hms1 & HK1 & Q1 & HZ1 & Hfr1).
  cbn [anynz]. destruct (Z.eqb_spec (arr_get (ds_dyn_ltree_fc X) (32 + i)) 0) as [E|E]; cbn [negb orb] in Hms1 |- *.
  - destruct (HZ1 E) as (Q11 & Q12 & Q13).
    destruct k as [|k'].
    + replace (i + 1 =? 224) with true in Hms1 by (symmetry; apply Z.eqb_eq; lia). cbn [anynz].
      exists R1. split; [exact Hms1|]. split; [exact HK1|]. split; [exact Q1|]. split; [intros _; exact Q11 | exact Hfr1].
    + replace (i + 1 =? 224) with false in Hms1 by (symmetry; apply Z.eqb_neq; lia).
      destruct (IH (i + 1) R1 m1 m X ltac:(lia) ltac:(lia) ltac:(lia) HF HK1 Q1 Hstrm Hty Q12 Q13) as (R2 & Hms2 & HK2 & Q2 & HZ2 & Hfr2).
      replace (32 + (i + 1)) with (32 + i + 1) in Hms2, HZ2 by lia.
      exists R2. split; [eapply msteps_trans; [exact Hms1 | exact Hms2]|]. split; [exact HK2|]. split; [exact Q2|].
      split; [exact HZ2|]. intros r Hr. rewrite (Hfr2 r Hr). exact (Hfr1 r Hr).
  - exists R1. split; [exact Hms1|]. split; [exact HK1|]. split; [exact Q1|]. split; [intros X0; discriminate | exact Hfr1].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma BR_set_strm : forall m X c, BRm m X -> BRm m (set_strm X c).
Proof using . intros m X c H. destruct X. exact H. Qed.

(* [comment removed for export] *)

(* [comment removed for export] *)
Definition DPOST (m : word -> option byte) (X : deflate_state) (v : Z) (R : bvmap 5 word) (regs : bvmap 5 word) (m' : word -> option byte) : Prop :=
  FI m' m' (set_strm X (cset_data_type (ds_strm X) v))
  /\ (forall a w v0, cell DPImg.psegs m a w v0 -> SP <= a -> a + Z.of_nat w <= sp -> cell DPImg.psegs m' a w v0)
  /\ cell DPImg.psegs m' (p_strm p + 88) 4 v
  /\ KR R
  /\ (forall r : reg, reg_in r [11; 12]%bv = false -> getr R r = getr regs r).

Lemma dstore_fin : forall m1 m X v R regs,
  FI m1 m X -> 0 <= v < 2 ^ 32 -> KR R ->
  (forall r : reg, reg_in r [11; 12]%bv = false -> getr R r = getr regs r) ->
  DPOST m X v R regs (wbytes m (zw (p_strm p + 88)) (Z_to_le_bytes 4 v)).
Proof using HLb HPBL Hsp.
  intros m1 m X v R regs HF Hv HK Hfr. open_fi HF.
  pose proof (fbh_strm _ _ _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & Hps0 & Hps1 & HFs & Hmst & HaS & HaP & Hasp). unfold TFB_FRAME, dsl_SIZE in HaS, HaP, Hasp.
  unfold DPOST. split.
  - split.
    { apply BR_set_strm. apply (BR_st_other _ _ _ _ F mem0 S p PBL HLb); [exact HB | lia | rewrite length_Z_to_le_bytes; cbn; lia
        | rewrite length_Z_to_le_bytes; unfold dsl_SIZE; cbn; lia | rewrite length_Z_to_le_bytes; cbn; lia | rewrite length_Z_to_le_bytes; exact HFs]. }
    split.
    { apply (trees_rod_clear_wr R6p _ _ HRC). apply wr_ok_wbytes; [apply wr_ok_refl | | lia | rewrite length_Z_to_le_bytes; cbn; lia].
      intros x Hx. rewrite length_Z_to_le_bytes in Hx. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx. apply HGR. apply Hmst. lia. }
    split; [apply agree_out_refl|].
    split; [intros x Hx; apply wbytes_grows; apply MF; exact Hx|].
    intros x Hx. apply wbytes_grows. apply HGR. exact Hx.
  - split.
    { intros a w v0 Hc Ha1 Ha2. apply cell_write_other; [exact Hc | lia | cbn; lia | lia | |];
        rewrite length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia. }
    split; [apply cell_write_same; [lia | cbn; lia]|].
    split; [exact HK | exact Hfr].
Qed.

Lemma d_li0 : forall regs m1 m X,
  FI m1 m X -> KR regs -> getr regs 10 = zw (p_strm p) ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f__tr_flush_block + 0x118)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f__tr_flush_block + 0x11c)) : word) m s6p_rom)
    /\ KR R /\ getr R 10 = zw (p_strm p) /\ getr R 11 = zw 0
    /\ (forall r : reg, reg_in r [11]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL Hlast Hsp.
  intros regs m1 m X HF HK P10. open_fi HF. kd HK. pose proof (u64_range (getr regs 10)) as U10.
  run dC 8%nat NoDirs NoReads (KPN ++ [(10, EVar 45)]) [S; PB; 0; 0; 0; last; 0; 0; SP; 0; 0; 0; 0; bv_unsigned (getr regs 10)] X.
  exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

Lemma d_li1 : forall regs m1 m X,
  FI m1 m X -> KR regs -> getr regs 10 = zw (p_strm p) ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f__tr_flush_block + 0x98c)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f__tr_flush_block + 0x11c)) : word) m s6p_rom)
    /\ KR R /\ getr R 10 = zw (p_strm p) /\ getr R 11 = zw 1
    /\ (forall r : reg, reg_in r [11]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL Hlast Hsp.
  intros regs m1 m X HF HK P10. open_fi HF. kd HK. pose proof (u64_range (getr regs 10)) as U10.
  run dC 8%nat NoDirs NoReads (KPN ++ [(10, EVar 45)]) [S; PB; 0; 0; 0; last; 0; 0; SP; 0; 0; 0; 0; bv_unsigned (getr regs 10)] X.
  exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. split; [reg1 HR Hfr|]. split; [reg1 HR Hfr | fr_weak Hfr].
Qed.

Lemma dstore : forall regs m1 m X v,
  FI m1 m X -> KR regs -> getr regs 10 = zw (p_strm p) -> getr regs 11 = zw v -> 0 <= v < 2 ->
  exists R m', msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f__tr_flush_block + 0x11c)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f__tr_flush_block + 0x120)) : word) m' s6p_rom) /\ DPOST m X v R regs m'.
Proof using HLb HPBL Hlast Hsp.
  intros regs m1 m X v HF HK P10 P11 Hv. pose proof HF as HF0. open_fi HF. kd HK.
  pose proof (fbh_strm _ _ _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & Hps0 & Hps1 & HFs & Hmst & HaS & HaP & Hasp). unfold TFB_FRAME, dsl_SIZE in HaS, HaP, Hasp.
  assert (MSt : forall x, p_strm p + 88 <= bv_unsigned x < p_strm p + 92 -> m x <> None) by (intros x Hx; apply HGR; apply Hmst; lia).
  run dC 8%nat NoDirs NoReads (KPN ++ [(10, EVar 45); (11, EVar 46)]) [S; PB; 0; 0; 0; last; 0; 0; SP; 0; 0; 0; 0; p_strm p; v] X.
  exists R, (wbytes m (zw (p_strm p + 88)) (Z_to_le_bytes 4 v)). split; [exact Hms|].
  apply (dstore_fin m1 m X v R regs HF0 ltac:(lia)); [kregs HR Hfr | fr_weak Hfr].
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma szwrap32_u64_is2 : forall dt, - 2 ^ 31 <= dt < 2 ^ 31 -> (szwrap 32 (dt mod 2 ^ 32) mod 2 ^ 64 = 2 <-> dt = 2).
Proof.
  intros dt Hdt. unfold szwrap. change (2 ^ (32 - 1)) with 2147483648. change (2 ^ 31) with 2147483648 in Hdt.
  change (2 ^ 32) with 4294967296. change (2 ^ 64) with 18446744073709551616.
  split; intros H; Z.to_euclidean_division_equations; lia.
Qed.

Lemma d0_blk : forall regs m1 m X dt,
  FI m1 m X -> KR regs -> cell DPImg.psegs m (p_strm p + 88) 4 dt -> - 2 ^ 31 <= dt < 2 ^ 31 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f__tr_flush_block + 0x50)) : word) m s6p_rom)
           (mkst R (if dt =? 2 then ((waddr! (AddrP.f__tr_flush_block + 0x60)) : word) else ((waddr! (AddrP.f__tr_flush_block + 0x120)) : word)) m s6p_rom)
    /\ KR R /\ getr R 10 = zw (p_strm p)
    /\ (forall r : reg, reg_in r [10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL Hlast Hsp.
  ltac2:(KReplay.run1z (kr_t_TFB6_4p ()) [] "#,@$p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005TS1Cg0062S1Dp,1Fp,4mem0p,3memp,1Sp,1pp,3PBLp,2spf3f2f1O:g007?S1E!sI%2spp,4lastf5O4g00b3S1Fg00EmS1Gf4g00COS1Hg00=7S1Ip,1pO1g00:PS1J!ue-1Q!v5%KO1S1LO1!u6%MO2S1Ng00c;S1OQ!s%'g00cZS1P!sK%QO1S1RO1S1Sf2O5g00>CS1Tg00>^S1Ug02nIg00@4S1VQ!tC&!v|&W!s6$1!s%-!s?&XO1S1YO1S1ZO1O2S1[O1f3O2g00?XS1\f3Q1[O2O2f3Q!v^J7f6f5O:Q!th$DfS1]Q1GQ!u{3!s+/!s%2!sM/!tu&^O1S1_!vL%!s$'S1`!s71O1S1a!t77!s/%`O1S1b!sW3c!th:!sO4d!us0!um/f7f6O;!uf%G:S1ef7O1!s5%HYS1fg00If!vH6O4S1gf8f7O3!sT%K4S1hf7g00DIS1iQ1i!sN$!tp$!{r$jO2S1k!u$1!t}%!|M$lO1S1m!u'+2S1n!sR7^!uG%o!uR,pO3!|j%L>S1qg008LS1rQ1A!xT%f0!{1$LWS1sQ!|z%tO3O1S1uQ1qQ!sP$f9f1O1Q!s?%!}?%i201xpB1120O2O2!yk$M9S1vQ1>!s%$Tg00MSS1wQ1Gg00N\S1xp,2fxf;g009mS1yQ1<!u9-1!yK=!s>+!u{$z!x+1O1S1{!s51|g00:nS1}O3S1~f9g00OcS20O5Q!tS'0g00Q4S21!v:%R2S22f7Q1WO2Q!th91Q!t5223Q!t0$24!sX=!{s/!wm/zO1S25!sm%6O1!s$7S27!t-&8n010!s#$20000f9Q20O5!yo$Q!#4r50O4S29!sC$r!uT%8fS2:f0!tu$5!tu'4O1S2;O1!t3&<!x1$;mS2=Q!#59&O1S2>O3S2!#79$5O1S2@Q1rQ21g00ROS2A!vg$S\S2BQ2@Q2<Q!s/%!t8,K!t0&!s?4_!s?&g00T<S2CQ2@O1O3O3O3S2D!t\$T\S2EO3S2F!uA%Q2:f2f1O2S2GQ2:f=f1O2O3!zP'11r!zP$1!zP%i221RpB0122O2f0Q!#4Z%aQ1cQ!~P?9f8!~P$Q1ef:!~K$Q1fQ1gf;f:!w;&hf:Q1nQ!|j&Q!|9/<!|94!|4/!s}&;!s}/<f;!s}+;!s};=!s}>Q!}+-Q!}#$!{M+?Q1~f=Q!{a1Q!{\$Q22f;!{W%24Q!y{4=!y{-!yd%2?!xQ$!wR+!wI$A!wI/!wD/!w?/ef=!ug/?f>!ug+>!ug;@!ug@!sq'@f?!sq+?!sq;A!sq<!vX>CQ1~fA!vX<?!vX=A!vXIE!vXG!u[$BfA!u[+B!u[;D!u[>!s`$C!s`;E!s`:!v;>GQ1~fE!v;<C!v;=E!v;II!v;GhfE!uJ;H!uJ:p,3HLbg00U<!~_%!~X/O4!u`$TQ1Ug00?:S2Hp,1SO2S2IQ1UQ1!s5$g00VDS2JO2S2KQ1VQ!#B_+ZO1S2LO1S2MO2S2NO2O2S2O!s|+Q2Hg00WRS2P!#6_%2S2Q!t%%Q!s:'!tZ&2S2RQ2NO2S2!tP$T!#<A$XeS2U!sq$K!sX+O2!s7$R!t{%O2S2V!sS%Y?S2Wp,1F!u1&!#:@+2;!#9]%2S2X!s=$8O1S2Y!w_&!s[91!#=?1!s2%K!#8v$!ur$[!#:Y&\!#:f'2S2]Q1W!t#A1Q!sX1^!sB$7O1S2_O3!s]'!v@23!y$%S2`O2S2aO2S2b!zr>LQ1~fJ!zr<H!zr=J!zrIN!zrF2OQ2b!sh$TQ2a!t|>PQ1~fN!t|<L!t|=N!t|IR!t|G!ts%TQ2VQ2`!t|>TQ1~fR!t|<P!t|=R!t|IV!t|GVQ2`g00ZN!#=~HTfSfJO<!|9%[YS2c!s^/fT!sU'fSO8!sK%\jS2dQ1G!sB%fSO4!s>%^:S2efS!#J7&_WS2f!sM'p!sM&Q1f!tY-fT!#7x'!sr$Q2J!s7,!{O4Q1=!#51'!sg'0!#56'S2g!#5O+V!#?e?!s$'!w-$!ue1U!ue+T!ue$Q!u`%!s=$fT!u9%2efT!#=_$!uV%U!sV&!uV6U!uE+U!uV3U!uV8!u;/W!u;F!zL>YQ1~fW!zL<U!zL=W!zLI[!zLG!v}1W!v}+V!v}/X!v}$W!v}+W!v}/X!sV$W!v}7X!vl+X!v}3X!v}DZ!v}H!tq'Y!tq$X!tq+X!tq/Y!tq$X!tq7Y!t`+Y!tq3Y!tqD[!tqD!xn>]Q1~f[!xn<Y!xn=[!xnI_!xnG!v[$[!v[$Z!v[+[!v[/\!v[$[!v[7\!vJ+\!v[3\!v[D^!v[F!t\$\!t\/]!t\$\!t\7]!tK+]!t\3]!t\D_!t\B!x7>aQ1~f_!x7<]!x7=_!x7Ic!x7Gef^!vF/`!vF$_!vF7`!v5+`!vF3`!vFDb!vFD!tP'a!tP$`!tP7a!t?+a!tP3a!tPDc!#QqA!wn<eQ1~fc!wn<a!wn=c!wnIg!wnG!v:$c!v:$b!v:7d!v%+d!v:3d!v:Df!#U,D!t;0e!t&+e!t;3e!t;Dg!#UCXiQ1~fg!wM<e!wM=g!wMIk!#QiG!u}/g!ul+h!u}3h!u}Dj!#UYBhfi!s|3i!s|Dk!#UdVmQ1~fk!vy<i!vy=k!vyIo!#ROHk!uf3l!ufDn!#UoBm!siDo!#UxTqQ1~fo!vO<m!vO=o!vOIs!vOIo!uSDr!uS:g00`f!#JhHqfpfgO<!u|$FQ1GfqQ2XQ!#rJ,Q1SO1S2hO1S2iO1S2jO1S2kg00d9S2lfpO1O5!se/!#S$,9!#Rq$mQ2k!uB+!sS12]Q1Qg00eZS2n!sr52^Q1Sg00g:S2o!sE%g00h\S2p!sG&!s|&!t=$3O1!u#$P!vP'g00@QS2qQ1Cg00ieS2r!sk$2O7O!#:9,!t<%rQ2X!tw$lfq!tV1rQ!u9=r!u9%Q2n!s\6^Q1SQ2o!s@&!u&%r!u&BQ!t}$Q2r!s\$!tx+!zn>vQ1~ft!zn<r!zn=t!znIx!znG!uj$t!vb,s!v+1u!vb>u!vb,t!s@4!vb't!vb-u!vbLt!vb1!s~'v!t\>v!t\,u!s@4!t\'u!t\-v!t\Lu!t\,!x>>zQ1~fx!x><v!x>=x!x>I|!x>Lx!vF>y!vF,x!s@4!vF'x!vF-y!vFLx!vF/!s|'z!t>,y!t>1z!t>,y!t>-z!t>Ly!t>'!w\>~Q1~f|!w\<z!w\=|!w\Hp+01A!w_L|!v',{!v'1}!v',|!v'-}!v'L|!v',!sz'~!sz,}!sz-~!szL}!sz%!v}=p+01CQ1~!u|$!w'<~!w'<!s^,!w-GE!w-K!s}&!us&p+01@!uv,p+01B!uyK!sp$!u|%g00kJS2s!si&Cp,1S!sr$g00lXS2tfVO6!t1,C!#l'+n8S2uQ2t!#<E$vQ2_!#<+$oPS2w!s>$!t>%g010iS2x!tp&t!uS$7g012GS2y!s~&D!tF'CQ2tfW!tA/DQ1HQ2!#3o&_!z#$!t-23US2z!sd'!t-%Q!t%+E!t%'Dg0153S2{fX!t-/EQ1H!#>f&2uQ2{!#lw$!t<1{!t<'Q!t7%DQ2{!t7'!vZ'F!t7'Eg016SS2|fY!t7/F!t4/!{?$S2}!t2-|!t2,!vK$EQ2|!uC3G!t2'FQ2|fZ!t,/G!vF$}!u03|!u02F!s|+g0183S2~Q1WQ2MO2Q1\Q2!#l,$S30!#pu$!s?/2NO2!zd+00!sH'!sV%1g018[S32g0197S33!s|%f1O3pB0000i232Ha!{:$3Q31Q32!t0'!s}/123Q!t`%1JQ1:O1S34O2Q!t]+!s4$!tv&VQ1W!s7$S35O2S36!tk0!t1%!tV%34!tV,!tP635!tP21}i246__sat1pB2124i25!s6%2!s6$5i26!s6%3!s6$6i27!s6%4!s6$7S37!t-$CQ2Cg019[S38O1g01:GS39Q!s3'gS3:Q1Cf1O2S3;g01;ES3<Q1C!sE$;cS3=g01<GS3>!s;'=2S3?g01=QS3@Q3@g01>1S3Ag01>QS3B!{x%?<S3C!s1&_S3DQ1CQ13O2S3Eg01@BS3F!s9$J!#t8,oO1S3G!#t$%3HO2O3g01@eS3IQ!ss$!s+'EQ!sd02Q!s\,JO2O3!sE'!y/$KO3O4g01ALS3L!z3$AlQ!uE&Q3AO2S3Mg01BNf0f2g01C@S3NQ21g01CZS3OO2S3PQ!$/R%1D:f0f2O2Q3OO3dg01Df!w'$Hf1O3O4S3Qi284__ff!wN$8i298__varmap!s8$9i2:5__wit!s5$:i2;4__x1!y,$;!u,$r!s+$Hf0Q3HO2!~|%f0Q3J!~u&O3!y=$;f0p,1SO1i2<7__arith!sz$<i2=;liafast_de!tF%=!s~+!~a$3HO2S3R!#4%,!t,+S3S!w?$EES3T!w6$S!uY$!~F'Jf0!~=&1J!$5/,!s%+8O1S3UO!$4p-3V!#6%'EcS3Wp+01I!#8N$i2>1z!us$>f4Q3Rf0!#3Z-IQ3R!t;&!sj'Q!se%H!#<3%!{N-!{<$Q!{D&Q3;Q!{0&Q3=!x_,?Q!zt$Q3AQ!zj$!yj:!uM'!$7;$S3X!u@'Y!yw%!zPD!sW+Z!sW%!zE$Q3LO7Q3MQ3Q!y5%!y%%!xx%!xp9Y!xp/Z!xp:!xe%!xV8YO2S3[!xV/!sk'S3\O3Q!xQ&\!xQ0L!xQ6Y!uG']!x:+GIS3^p+01K!wS%!x5&5Q3[!x51KQ3[!x5'!se&Q!s`%J!x5~!x5%!$<q32;O1S3!$E>,S3!$E:%S3a!xLJ!sW+b!xLaa!xL/b!xLUaO2S3c!xL/!sk'S3d!xL,d!xL0N!xL/25O1S3e!xB+HoS3fp+01M!xB3c!xB1MQ3c!xB'!se&Q!s`%L!s`&,3HspQ1!$0U$1JSS3g!$G9$2S3hQ1U!$Fv$2NO2S3iO2S3jp,4HPBL!#<O$!#[-%2p,3Hcfg01Kj!#ZX$!$KZ&!#[X1!su%3gO7Q1TQ3jQ1!$,~+i!sC+2S3kQ3gO3S3l!tj$h!sw%Q!s=+m!s_$!$0j&3kO2!tz'p!$0f&3n!sG'R!sG0!#P%+!sL$oO2S3!ue$qO2S3r!#Ih@U!#Ih%S!#Ih:p+01Q!#Ik?S!#IkKW!#IkE3jQ3r!vj$lQ3q!u3AY!u3&W!u3?U!u3@W!u3L!#}MF!u&&TQ3mQ3p!u3A]!u3&[!u3?Y!u3@[!u3L!#yjF!u&&TQ3nQ3o!u3Aa!u3&_!u3?]!u3@_!u3L!#vfF!u&&!$K<%!s_'!$Ig%2Y!$K,$3sO2Q2=!#57$!#i{%!sU61J!$OR$3t!s]&u!s]&4last!s`B3_O1S3v!s`&w!s`$!$:j7!#8k&!$:U&!#8g+xO2O1S3y!tpALO1S3z!t6&{!t6%3[O1S3|O3!s\9W!sT&}!td&kO1S3~!$:i&!x`Ae!x`&c!x`?a!x`@c!x`L!#wXC!yu&!u[-eQ!xLBfQ!x6EfQ!wx$!wA7fQ!w'$!v{4fQ!vm$!ve/!s_1g!tFFg!tF=g!tF:g!tF1!x'Ai!x'&g!x'?e!x'@g!x'L!#x6G!u@-i!v?Fj!v?=j!v?:j!v?3!s]1k!sx=k!sx:k!sx/!w7Am!w7&k!w7?i!w7@k!w7Lo!w7Rm!uq=n!uq:n!uq1!s[1o!s[:o!s[,!vL@21!vL&o!vL?m!vL@o!vLK23!vLQ21!uT922!uT,g02nf!uD%!#x4-!$i=7dsp,2ra!#Ca%3bufp,4bufpp,3len!{j&p,2HHO?g0309!#EV0!ss0sp!sx$!#ES$!#d]$!#E-$1NQ1Sg031Ng0331!sL%1O1O5S40!sS$!#]\$!$_Q&2S4!$Xq$UQ1!s=,!#:O02Q1X!#:E,42O2!#Gn$4!w<%!#Ft%NQ2_O3S4!$/j$h!t_,!s=%5!sR$!#Fg&1NO2!tC62[O1S46O2S47!#F~'48!sa-R!sa+47!#G#049!sJ%!$iW%!sL,3k!sF%:O2S4;O2S4<O2S4=O2S4>O2S4?O2S4@!ziA6!zi%24!zi>22!zi?!sa&!ziG8!ziF40Q4@Q1TQ41Q4?!u3A:!u3&8!u3?6!u3@8!u3L<!u3G!u&%TQ43Q4>!u3A>!u3&<!u3?:!u3@<!u3L@!u3G!u&%TQ44Q4=!u3AB!u3&@!u3?>!u3@@!u3LD!u3G!u&%TQ45Q4<!u3AF!u3&D!u3?B!u3@D!u3LH!u3G!u&%TQ48Q4;!u3AJ!u3&H!u3?F!u3@H!u3LL!u3G!u&%TQ49Q4:!u3AN!u3&L!u3?J!u3@L!u3LP!u3G9Q4:g034O!#Z/$2N!#9a$!t8$g0252S4A!tE%35O2S4Bp+02I!#[Y%!sA'1VQ1Wg00ClS4CQ2Yg035[S4DQ1S!#7k&EO2S4F!#]P'f0!sc&MQ4E!tt%012>Q3N!s~$FO2Q4AQ4F!sD$g036;!t8%4EQ1}Q32!#`p2g01kfS4G!#`g%!#n;&2li!#`|8!#a;=g01lgS4HQ1CQ3KQ10Q1:O1O3S4IQ3I!#`S%2HO2S4J!#`=%O6!#`?:!ud%Q35Q2HO3g02mM!wV%f0!#k+&?7!#k+%!s7$?O3O6!s\&4AQ4B!ux$Q4FO3eO8!#|1'!wn'Q4BO5g036\!vk%35!v>9Q!v92!#d5@4Jg01jaS4KQ4I!#bqAQ36!uB'!u7'Q!#?v'!xR'!yR%LO2Q1\Q4!yb%!xF$7C!|0$!$;Z&+02P!#AK'+02Op+01hO9!un,P!#yu'!wH$MQ2k!#A++5!#g$eE!#f7,EQ4J!#ejRf0!#e_$2H!}3&!#eZ?!uA$4M!#e;'4M!so$!ud'Sf0!uW1!|5%f1p,1Sf0O6!sQ,R!v4%!v+01=!wQ&1Ng02]fS4NQ1<f0O2S4O!wS&OQ47!}Y%Pp+02>f1f@f1!vg,!vj5g01kHS4Q!vA$:Q1Cf2O2f!yy+O4!}6,1i2S4R!w57g01iVS4S!}UT!#jm3MO2S4TO3S4Ug01j:S4VQ!#xy%!%4D%2S4W!x3&S4X!{aBWQ4K!t23!#F8$YO3S4Z!~Q'7Q1sQ3@O1Q!u;:!t8O4U!#3^&_O2!z0+O7O8!z4Ai2@4__x!#7x$@!wu&!#Im&f0!v;$f1!xX$f1!s9%46O!#W}+!sM$1!vb&[f!s=$\f2Q1HQ4[!t[%2!$#</;!s+$@f0Q!ya%3O2!z/+f!{V$!{H,O2O2i2A2Hx!tm$A!s+$0Q1=Q4P!$hO++02U!$J/:!#3E$RQ35O!zJ$3N!|o$O2!#9;1S!#3W$3g01P5p+02TQ1WO2g01PWS4\!|y&!s>'3!#<V%!sK%O2!s5&!#g~&1Q!sX/V!sX%!#=l?!#fx%2!#fx8f!#=a;!#fmK2!#fmD1!u%,W!u%$S4]g01Q:S4^g01Q[S4_g01RiS4`!#38%Zg01T5S4ap+02\g01U?S4b!zD$B!#4I&!s0$!$6O+!s5&H!s/;!#RL%!sN<1k!siD!sS-I!tD/f5Q2C!#3g$3!s$?g01U\S4c!s0$ViS4dp+02YO1g01X7S4eO4S4fO3S4gg01YAS4hg01[]S4i!$Mz0!s%^2kO1S4jO1S4!s0$lO1S4mO1S4nO1S4oO1S4pO1S4qO1S4rO1S4sO1S4tO1S4uO1S4vO1S4wO1S4xO1S4yO1S4zO1S4{O1S4|O1S4}O1S4~O1S50O1S51O1S52O1S53!va$kQ!uGM!s^%4O1S55O1S56O1S57O1S58O1S59O1S5:O1S5;O1S5<O1S5=O1S5>O1S5?O1S5@O1S5AO4S5BQ2BQ4_Q4hQ5AQ1MQ1S!tX&!sK%CO1S5DO4S5E!sP%g01`US5FQ2Eg01acS5Gg01bUQ1jg038QQ34Q5DO2S5HO2S5Ig01\kS5JQ1WO1S5KO4S5LQ2CQ4_O1O3S5MO3S5N!#<?$!#km$CQ1vQ39!%?7$5OQ5!%%{$rQ1?Q5OO1S5Pg01e1S5Q!|&&\Q2!%5:$2kO4g01f7S5RQ5Of0O2S5S!#\%%Cg01fYS5T!$v>$!#<g&3O2i2B2bs!}T$B!}\&>g039_S5U!}5'!#=G2!#6G+7!#>L%!s@,!#~/'!sI'0!#GY+!#A%iE!#@vGS5V!t\+f0!tU%1!s>$Wf0!%=A,!#@y/4A!uA-VQ1WQ4CQ2YQ4D!|9$O2O2S5XO2g025RS5Y!sT,5X!uVH!#?J8!#?-O4!tS$ZO3Q4VQ!#It-2L!ym%[!#?%&5\!#>9+!tFV4JQ4V!w5,S5]!#?0B5]!x/D4K!u&-<O3S5^!#?',!#?,B!x@$!#>q%!#a=+5_!#I<$f1O2S5`!#IL'!#>e,!%3u$jO2S5a!#>h/!#>n'!y'-fOfS!#>`13O6O8Q4Mg01mJS5b!#rJ%6Q1vQ!}^/5PQ!}Q+[!#w#$g01mkS5cQ!#:^$]Q!#:Y~!#:Ya6!#:YHQ4cO3Q!#:O$ZO1Q4eO4S5dQ53O2!#Jn$!#4>$Q!#4/+Q!#4&%5cQ5dQ5AO2S5eO3!#3y%BO2eQ!#>-+Q4fQ5BO4eS5fQ4^Q4_Q4gQ5EQ5MQ!#4E+!#Pg$f5f5f;!#46$f5Q!~Q+6!#4$35VQ5Wf0f7!~S4f5!#Qs$5Y!s0$!~$_!|$a!#Qz&S5gO7S5h!}#+5h!|%H!{_'0O2S5iQ1\f0!#R1$5j!#Go$5`!#H0$!#R6$!{f1f7f<O2!{]6!{JEQ5eQ1M!xf$1S!xf?DO2!xc@E!xc$k!xc-!#;x'!#Zi/X!uM&l!x_+Q4Ag03:oS5mQ34f0O2Q5aO2Q1WO3i2C3dt'!tD$CS5ng03<!$8j&4AQ!sX$Q5l!sY/!#E|+Y!s6$!vI%!s<,X!sL-!sj,!tk%Y!tk&o!sw/S5p!sj%g03<XS5q!sl$p+02TO2f0O4f5f4!#YH'5c!v,$IO2!s1'KO2O3S5r!vQ4LO4eg0265!vP%O2S5sO6O6O6g026VS5t!sU/!#A&$5BQ5NO3O4S5ueQ5ug027cS5v!si$!t,'[Q5dO3S5w!s['L!s/'E!sm,!#@]'O3S5xO3S5yf0O4Q!tD+[!xf$yO4S5zeQ5zg0297S5{Q1!#u%,^Q3sO2S5|!$%}<2^Q3uO2S5}!#}G0S5~!sP6wO2S60Q3yO3S61!sG6{O2S6!#v[$S6!t:7}O2S64Q3~O3S65Q32O2S66O2S67O2S68O2fhQ5{Q5~Q68fdQ5{Q61Q67f`!s1$3Q66f\!s1$5Q32f[Q1}O4!s$'!t>,!ui$Q!#8l'^!#8l~!#8lb7!#8lT[!#8l&69Q53O2!xG1!x:$Q5cQ69Q4iQ58O1S6:!sL360!sL+g01ZOS6;Q53Q5JQ3xO1O2S6<!sY42!t#,!sT,Y!sT%=!sT44!tU1;O1S6>!sL&32O!s$+S6?eQ6?eg029oQ69!wx%2Bg02;=S6@Q1Cg02;]S6AO2S6Bg02<kS6CQ1CQ6AQ2YQ53O4Q2BQ6BQ!s=+3tQ6:!s=6vQ6<!s=6zQ6=!s=51WQ6>O4Q2CQ6B!wh/S6DO3S6EeS6FQ6EQ5{Q1TQ2IQ1!%5y$!#|X2!s%~!s%g;!$9j0!#~Q%6G!s=7!sI1H!sIC!s$AS6IO1S6JO2S6K!#]+%TQ2QQ1!%9P+Q!sE%LO2S6M!sH&!$^t%HO2S6N!$^J%!sM%OO2S6P!sM&!sB+1JQ3UO1S6QO2S6RO2S6S!sJ66GO1S6TO2S6UO2S6V!t=/!#5u&2S6W!xV$!~r%1WO2S6XO2S6Y!sy7HO1S6ZO2S6[O2S6\!sJ612Q6I!v,%]O2S6^O2S6_!ua01kO2S6`Q1\Q1k!ua&aO2S6b!sv9!s%&!$?<$m!w91cO2S6dO2S6e!s`$e!si7zO1S6fO2S6gO2S6h!sG$!tb'41!tW$!#4w&!u+%iO2S6j!u+/f8O2S6kQ1\f8!sK&lO2S6m!sK/g02=KS6nQ1CQ1PQ4cQ2HO4S6oO2S6pQ1\Q6o!sc&qO2S6r!v60!s^&!$lP$!sc,sO2S6t!sc$s!sc&uO2S6v!sc7Q!s^,wO2S6x!s^$w!s^&yO2S6z!s^7R!s^,{O2S6|!s^${!s^&}O2S6~!s^7S!s^+70O2S7!vk$70!s^%72O2S73!s^62h!s^,4O2S75!s^$4!s^&6O2S77!s^7i!s^,8O2S79!s^$!wX&7:O2S7;!s^7j!s^,<O2S7=!s^$<!s^&>O2S7?!s^7k!s^,@O2S7A!s^$@!s^&BO2S7C!s^64!t>-DO2S7E!s^$D!s^&FO2S7G!s^7!t>-HO2S7I!s^$H!s^&JO2S7K!#?Q$7LO2S7MO2S7NO2S7OO2S7PO2S7QO2S7RO2S7SO2S7TO2S7UO2S7VO2S7WO2S7XO2S7YO2S7ZO2S7[O2S7\O2S7!t5$^O2S7_O2S7`O2S7aO2S7bO2S7cO2Q5{Q2IQ6K!#Lr$p-0Q!#Lupg024NS7d!sE7f3O6S7e!#np,5]!#moDD4__p!$g7$DS7f!u%&1TQ5if1O2Q5`!#m,3DS7gf0Q!%bz'!#;K3!$^;'Z!#8U37h!#Vu&7ip!$r<$2D!#V+0!vZy7e!#[mO7hO2S7j!#[m$!#[Z'O7S7k!v}+!#QIE!ss%6!zY$l!#QT&7m!w]C!wU%!wR+f1Q!#ZU&!v^+O2S7n!#QD$6J!#qr5Df0Q2I!w%:O4Q5{Q6MQ7c!zq$QQ6L!#Te%7fQ!xL$2!$^0,+02@!wj:!s%%!tu$!s%-2BQ38g01o5S7og01oaS7p!#Ce$22S7!$wG$!w$$rQ!s?$Q!s:%1RO2!s71!#8>$O2!s6'!}z$s!#Bz$g022[S7tO2S7u!tB%Q7o!sf'!t$2QO2Q!s_%Q!sX%v!sX'!s/+u!s/4!sJ~!sJ~!sJZ!|x%O3!s$a!$,`+QQ1C!s+0!$#'$4O2f2!$#'+f5!s>&3O2O4f1!sX65O2f5!sX0!s2+!$#k+!~m:g023GS7w!#f>T!$#B%^O2S7xQ4V!#3$&!s=%lO2S7yQ4TO3S7z!#jq'!#3hD7yQ4YO3S7{Q4Vg023kS7|!s?$x!$$x&pO2S7}O3S7~!$#l5!#5L8!uXX!uG/8O2S80Q7jO3S81Q4VQ!uMJ!u?$Q80!tyL!vCI!#ki&!#6z'!ux~E!u{'7O2S82O3S8!tJ$!wF+!uxBx!#lX/!tyy!wZ&!t`O!wZk4JQ4KQ82!wOJ!#<o:!#@C87O6!uBG!#<q,!v|}!#ur,!sS@3!v|R!v0Q8!v0C83!v0R!tNQ9!tND1!tN;7mO8!s$5!#@zE@i2E4__x!#n1$Ei2F4__x4!s4$Fi2G4__x!$:s$G!#AR$i2H4__p!#j%$Hi2I4__p!sd%I!#?}<UQ1Uf2Q1Hf4!#k7$!$W'%f4Q46O2Q1if2Q1p!#]E$!$Vq%!sD$7hO!s]$5!s]15!s]$f4!s9-6!#vX+!sg,3f4!t+%5!t+&Q1Uf5f3!t517!t5&if6!sM-6f!%Gt%\Q2Hf!tt$Tf;Q1Uf8!#D7%!sh,:!sh$f7!t\+7f8O2f:!sg%Tf>!s=&8f9!#Du'Q1Tf@!s>&<!#E6-Q1\f:!#E30!s+Y!$8]'!s+$E!s+$F!s+$G!#F%$!s+$H!s+$If0Q2IQ!&,v%p!$}Y%!#W$'p,!&>u'!%C&$!#Ey%fAfFfRfnf!%Cp$p+0!$9%$<p+02@!#G$$B!#G$5PQ7b!s/$NQ6Og02=gS84!yD$Ug02>U!s1+?JO3S85!#Q4$86Q3Ng02?og02@UO2S87!sw&SQ7a!sw'RQ86Q!s@+VQ7`!s@'U!s@0YQ7_!s/$WQ6X!#HU11U!#\m'!%E{$O2!$aa'5Hlast!#MS~!#MSKEQ4V!%-6,!tv$!~}5!sjDKQ3K!s]'!#M9Uf0!tL-!$@[&W!#M396W!vg@!wb&\Q7^!w|'[!w|0_Q7]!s@'^!s@'S88!s:$bQ7!#n|$`Q6a!wZy!#;{@}!#:n0!#Um/!#>'CVQ!#Ei$!$Gc+jO2O3S89!wcY!~&%f0!$E;&!#co$if1!$,&$8:!wi:3!%/p$!~+$!{M~!{MR!#;?6!#;v@9Q4KQ!#UV'!{@Z!#7;'Q8:!#UI<3h!#5u&Hsp!{88eQ7[!zv'd!zv,;!sC'ZQ!s2&hQ7Y!sO'g!{a3XQ!{P&jQ7WQ5{Q41Q6ifT!$+'^!$6/,!#30F!#YQ$]!#3o'S8<!$'lF5_!#Y+%]O2S8=!vd/!$43-R!$'R1!up%mQ7V!s/$kQ6l!#7Q2\f:Q35O2f:f?!zm~!zm/5g!zC-!uvE!yq55jO2Q!u|1!yb+!#lI$:!uG7!v,&rQ7U!s/$pQ6qQ!#<$&Q85Q6oO4!yG,vQ7T!s/$tQ6u!sN1s!sN/zQ7S!s/$xQ6y!sN1w!sN/~Q7R!s/$|Q6}!sN1{!sN-73Q7Q!s/$1Q72!sN070!sN/7Q7P!s/$5Q76!sN14!sN/;Q7O!s/$9Q7:!sN18!sN/?Q7N!s/$=Q7>!sN1<!sN/CQ7M!s/$AQ7B!sN1@!sN/GQ7L!s/$EQ7F!sN1D!sN/KQ32!s/$IQ7J!sN1H!sN'!$&#-!s$M!#kU-g02A;S8>!$&S%_!$&S~!$&Sb8!$&ST\O!$&S%8?Q52O2S8@!#6v%@Q6J!#GY%!#nZ+8>Q8?Q54O2S8A!sO&A!sO>5O2S8B!sO&B!sO>6O2S8C!sO&CQ6Q!sO;7O2S8D!sO&DQ6T!sO;8O2S8E!sO&E!$W}&!sO69O2S8F!sO&FQ6Z!sO;:O2S8G!sO&G!#74$!sO8;O2S8H!sO&H!ul><O2S8I!sO&IQ6c!sO;=O2S8J!sO&J!sO>>O2S8K!sO&KQ6f!sO;?O2S8!$hK%8L!uC>@O2S8!%`y%8M!sO>CO2S8N!sO&N!sO=1OQ5CO1S8OO2S8P!sW&P!sW@8OO1S8QO2S8R!sW&R!sWAQO1S8SO2S8T!sW&T!sWASO1S8UO2S8V!sW&V!sWAUO1S8WO2S8X!sW&X!sWAWO1S8YO2S8Z!sW&Z!sWAYO1S8[O2S8\!sW&\!sWA[O1S8]O2S8^!sW&^!sWA]O1S8_O2S8`!sW&`!sWA_O1S8aO2S8b!sW&b!sWAaO1S8cO2S8d!sW&d!sW'!$5E-!s$MS8eeQ8eeg02BEQ8?Q2BQ6@g02CTS8fQ1!zE$gQ6CQ!s4$Q52Q6JO4S8hQ2BQ!s@04!s@&i!s@45!s@&j!s@46Q6QO4S8k!s@47Q6TO4S8l!s@48Q1WO4S8m!s@49Q6ZO4S8n!s@4:Q6]O4S8o!s@4;!tj&p!s@4<Q6cO4S8q!s@4=!s@&r!s@4>Q6fO4S8s!s@4?!tP&t!s@4@!s@&u!s@4C!s@&v!s@38O!s@&w!s@4Q!s@&x!s@4S!s@&y!s@4U!s@&z!s@4W!s@&{!s@4Y!s@&|!s@4[!s@&}!s@4]!s@&~!s@4_!s@%90!s@4a!s@&1!s@4c!s@&2Q2CQ8gO1S9!#=??!s$;S94O2S95eS96Q95Q5{Q!#Q1'2H!#=p%^Q1Pf0O3S97!}/%97!#;t%S98pB!&8k$T!s_9!#z#$!sd%9!sd&9!sd+:!sd%S9;!sg<Q!sb%<!sb&<!sb+=!sb'>!sb<R!sb%?!sb&?!sb+@!sb'A!sb<S!sb%!#?X%9B!sb+C!sb'D!sb;2h!sb%!#>q%9E!#<'%S9F!sb'G!$0>$9HO2S9IO2S9JO2S9KO2!#~,$D3S9Lg00Ai!sy$!v`$2Q98epB0120Q5{Q9;Q9KQ1CQ9L!%jM$!sM,:!sM/>Q9J!sM'^!sM0=!sM/AQ9I!sM%g02EQ!sO0@!sO/DQ9H!sv'f!sM0C!sM/G!#R-$g02G5f0O1Q9F!sE'!#Gq0!vd2g02HVS9M!#GL%a!#GL~!#GLb:!#GLT^!#GL&9N!|d+!$~j%9O!yz&!|a99MQ9N!|_1!#A$%9P!s_G!|W&Q!sZ&Q!sZG!|O&!#A_%9R!sZG!|G&S!sZ&S!sZF!|?'!#B>%9T!|?&!sZ&!#=t0S9UeQ9Ueg02Ia!y<&`!y<~!y<d9!y<U]!y<&Q!#8F11!xX$!s=5!$B}%!sB8Q!s=9R!s=9S!s=82hQ6fO4Q!#9[12S9VeS9WQ9VQ5{g02K0S9X!$Y9%_Q9NQ6Cg02L>S9YQ21g02MJS9ZQ!$vB%YO3S9[Q2EO4S9\O4S9]Q1TQ!sh3Q!sc$Q9Z!$uH%46O3S9^!s^&_O4S9`!y:$!$tB1TQ5iQ!$;t+2Y!$]o%S9a!$`Z%>Q!$>w$9a!#]&1!$;k+F!#]$o!$:dK!$&?'!%-5$!%z/$4VQ!$n6+!#]IN7n!u~%f1!u|,!$:XAF!#]O34MQ!$mX-!}x'1HQ5cQ9NQ5!x~$b!$jh$!%Pt&9b!t@,O2eg02OhS9!sV$9[O2eQ21p-0g02Q3S9d!xX'\O3g02QPS9e!xy-g02RZS9f!sL-S9gO4Q!sv&gO2!%+3,101eQ9]eQ5{Q!y6$Q5{!u%'!%Q[+5aO2!#eR_]!#m5N4U!x+JQ1C!z{&2HQ4[!wt1!#eE-X!#eE0!#gm~!#gm&4Z!zGP!uA$_!z>+46!z>6!uH/T!#gg3!z%6AO2S9h!$#;/Q9h!t',O2e!y+'^!y|+Q!yw,_O3Q!yr0Q!ym,_O3S9i!ym,i!ym6`e!#@S%g02S7!sn/2BQ6@!sq%O2S9jQ9\Q2BQ9jQ9_Q2CQ9j!$hE%9kO4S9leS9mQ9lg02TFS9np,2fxQ1Gg02UXS9oQ4mQ2BQ21Q2EQ2CQ21O1O3S9pQ2BQ1?Q6AO1Q5RQ6A!v3$!s<6DO2Q2C!s<'!tK'qQ6DQ94Q9kp+02b!#:H$!#<#~!#<#V;!#<#HS9rQ4c!#<$%_O1Q4eQ1|!%8C%`Q20g02VeS9sQ5JQ23O1S9!t~$6AQ4i!#<#$!s4,!$Fw%!s9'6>!sB-R!sP0S!s4/2h!s40i!s40j!s4+53!s~':!s8'A!s/'H!s/'K!sa,4n!so/4o!s40p!s40q!s40r!s40s!s40t!s40u!ub,<!s/'=!sF-x!sT0y!s40z!s40{!s40|!s40}!s40~!s4/50!s40!wB$C!zk%3!s$aS9uQ2Cg02X4S9vO1Q8OQ!#@g$!#Z`'!#ZO'!#Z>'!#Z,'!#Yt'!#Yc'!#YR'!#YA'!#Y0'!#Xw'!#Xf'!#XU'!#XD'!#X3'!#Wz'!#Wi'!#WX'!#WG'!#W6'!#V}'!#Vl'!#V['!#VJ'!#V9'!#V$'92!s/&!#Di/]!#Di=]!#Di8]!#Di8]!#Di8]!#Di8!s=7i!s=9j!s=9k!s=84!sT94!sT:l!s=9m!s=9n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=850!s=9!zp&!#^4X!s$cS9!}o$9YQ9[!s/'^Q2CQ9Y!#<O&xQ2C!#>H%9YO2O1S9y!sH'Q2BQ6@!s%'A!#h7$9zQ8fO2S9{Q6AO2S9|Q6CQ!s4$!s/$zQ8fQ6!$v4$C!#Lx$O4!%-6%D!v?%!sYB3Q2HO4!%4Q%AO4!t]$|!u#'}O9S9~Q5yQ3N!#i|$Y@S:0Q39!%%a$2S:1Q6CQ!s9,Q!sU$O4S:2O2Q1rQ:1g02ZOS:3Q1GQ!#@K$3OQ9pQ9qg02[VQ1|!#?^$g02\hQ1CQ9rO2Q9kO5S:!t^$!t9$8Q:2O3dQ3Pg02]HS:5Q16!%CJ$6!%QB$!${J$6f2O1f1f0!%-Q+Nf3f2O2!s/%1O2O3S:!&Sy%!sI,!$5e$!s/$0O2!sc&6f3O1!sA$!%/\%S:7Q:!%-X$6f4O1!t$$!sB&g02^Pf2!tJ%f0n20!#DP&12!s-%0i2J2b!#Pu$Ji2K2b!$fk$Ki2L1n!s1$LS:8Q!uR4:7pB112J!s+$K!s+$LS:9f0Q1<Q1~Q2=Q1|O1S::!%ed%1|!wD%!uR$!sK%!uT$Q1<Q::O2O3dO4i2M1HpB212MS:;f4!'iR$f0OL!%SB-g02_4S:<!#YL%c!#YL~!#YLb<!#YLT`!#_b&:=g02`?S:>Q9~O1S:?!yZ%TQ!']H&Q!']C$2aIS:@g02bWQ6Dg02ceO2S:AQ:?O2O2Q2EO3S:B!%0T&!%Uf&e!z9'C!#LT,!'Cv$2dnS:D!#JP%aQ:=Q9~O4!%W[4c!#F>%aQ20O5S:E!%W^-=Q5cQ!u;$f8S:F!u;&GO2O1g02g@S:HQ:=!se$g02hMS:I!sJ&JO3!%W|%!#_3$!zG$!}u$!%Y8,!xo+d!xo~!xod=!xoUa!xo+KQ!xb0!x15f!x1'L!x12Q!x++bQ:K!x+:d!x+&b!x+&M!x+5KQ!ww%Q:HQ:K!sv&!we9!%]u@!&>$%2!&=E$S:N!t:/4!s@,!%]_F!&=_9S:OO!%tE-!y=2f!y=~!y=d?!y=Uc!y=+P!y=Ch!y='Q!y=<dQ:P!y=:f!x%&d!x%&R!y=5P!y=/P!sv&!y=3!wT0g!wT~!wTd@!wTUd!wT+SQ:?f1!wT6:!#>'$!wZ&i!wZ'T!wZ<eQ:S!wZ:g!wZ&e!wZ&U!wZ+1!wZ'S!wZ/S!sv&!wZ1!}iA!&Cf%2!&C'$S:V!}i4!&CEK2!&CE9S:W!}i0!y5+i!y5~!y5dB!y5Uf!y5+XQ:?f3!y586!y5-l!y5'Y!y5<h!vJ&j!vJ~!vJdC!vJUg!vJ+Z!{d:j!zX&h!zX&[!zX+!%D\&:Z!{d/Z!sS%!{d4!wH47!wH-m!wH'\!wH<i!wH&k!wH~!wHdD!wHUh!wH+]!wH:k!wH&i!wH&^!wH+5!wH']!wH/]!sS%!wH0!#4+@!&L[%2!&Kx$S:_!#4+3!&L:K2of1O2S:`!#4/6a!#4//!x~29!x~$:`O3S:b!xu<l!xu&n!xu~!xudG!xuUk!xu+c!xu:n!wk&l!wk&d!wk+8!xu'c!xu/c!sS%!xu2!vi-m!vi&o!vi~!vidH!viUl!vi+e!vi:o!vi&m!vi&f!vi+9!vi'e!vi/e!sS%!vi-!|^@3!&Rm%2!&R2$S:g!|^4!&RLK3!&RL9S:h!#=d0!xD'o!xD%31!xD~!xDdJ!xDUn!xD+i!xD932!w<%30!w<&j!w<+<!%\J-32!v8~!v8dK!v8Uo!v8+k!zs/k!v&%!zs0!vQ33!vQ&1!vQ&l!vQ+=Q2=!#uq$:m!sH,O3S:nf0!$<d&!su$!s[3!w-+3!w-~!w-dL!w-T30!w-+oQ9t!w-+o!v=&CQ9vO1O3S:p!w6<4!w6&2!w6&q!vY+>Q!w-%!s@%!~N'ef0O1Q:nQ:8Q!#a$&24Q:m!#`x%23!#`x124!#`x+m!#`x%!#`s$!#3^%!+>i$23Q1}g00;JS:r!s7%O2dO3Q:m!&@$%=Q:m!sV$!u93!&Y6%3!&XS$S:s!u9+@f0!s?,O3i2N1b!y@$NS:tf1Q24!&@O$!sx35!sx&!ze%S:u!sx+?!#6+$!s@&O3g02iVS:!#6y>7!ss&5!ss&w!#6y2!s@&!#6yF9!#6y:x!#6y&f@Q5{!{n'!v$-!t9&!&[o-!+A`5@O4S:yQ1!%k:+f@Q2<O2S:zQ2>O3S:{!th1:fB!#G\+3!&\L5S:|O2S:}O2S:~f0Q5{Q:yQ:}Q!%n#,f@!%m|$;0!%m|9f@!%my$;1!%my1;2!sM3wO2S;3!%mv$;4!sD3{O2S;5!%ms$;6!sA0}O2S;7!%mm$;8O2S;9O2S;:!$<b%!%n?%36!&rs$1!%tT$=f!u%/!yr%p+01AQ;0f8Q3sQ3N!#f%$Q3sQ2D!#XZ$O6Q5{Q;2Q;:!t&3u!t&5!ud+!t,%f|Q;1f8Q3u!t&-u!t&34Q;9!t&3w!t&13y!sy+xQ;3f8Q3w!sy-w!sy36Q;8!sy3{!sy2|!sy+tQ;5f8Q3{!sy-{!sy/!sp2}!sp2~!sp+sQ;7f8Q3}!sp-}!sp-!$M{':ye!yu${Q:|g02j0Q1=Q:z!#8Q/6!#8Q~!#8QbO!#8QT3!#8Q%g02jNQ9u!}d$O2O1Q2>f<Q2<O1Q3N!w0$>O2S;;O6Q:{!wC'>!z&0>!w9'Q;;!|%'>!s=$eQ2:fA!t&$f0O6i2O1ApB212O!~l%f:f1g02kXf1Q2DQ2DQ3Pf0O5O2i2P2Hr!s}$P!s+$1O4O4S;<O4O4i2Q3Hms!sp$!$<K$Mi2R4__rc!s4$!+Ks$Qi2S4Hinv!s4$Sf1f0O2n211100001012!#u-%!sF$Mi2T3Hf!tA%T!sSEU2H!t5%U!sRC!#6_%!sL&0!sL-!#vO$i2V1e!u-$Vi2W4Hsok!s4$Wi2X3Hfb!s3$Xi2Y3Hv!s3%Yi2Z5Hpin!uy%Zi2[4Hsc!&/'$[i2\4Hsc!&X$$\i2]2Cd!tR$]!#w2$qQ4]O1!&&o,!&A-&!%~D+FQ3OQ5GQ5IQ5KO4S;=!#z_'3S;>O3S;?Q!&1@1;>Q!&'m-!sY,!y%$!&&1+f5!&%{/;@f1g03><Q1Cf6Q5nf0Q5of5O6Q5pg03>X!sf2!&&q%Z!&-p%!&'g6[!&'g7Z!&'g=[!st4!sd&!&'\$Zp+02V!&'\$i2^4Hne!$Bh$^O!#{A$^Q1qQ;@O1eQ1qQ5rO1!&'\2;=O4eQ!&'O&Q!&'J9;?O3O4S;AeQ;AQ!&'E$!&'5';=Q5xO3S;B!&&o5;BO4S;CeQ;CQ!%xf$!$c<$!$Q8$9mQ9lQ!$Az+Q!$Au-3OQ!$Au+;DQ!$A83!$?'BQ!$>~%7O1S;EQ9u!#Dr&Q8OQ9wQ9xQ!$+P,9}O9S;FQ;BQ3NQ!$&X3!s@$O4S;G!#D@$:1Q!$&S1!tq%!$&3/;G!$&3$Q!#~?<Q:<Q:=Q:>Q;FO1S;H!#{^7Q:@Q:AQ;!$Ng$2EO3S;IQ!#{33Q!#{-0;F!#O,'!#zl7Q:F!tD&J!#H<'!#zb$Q:I!s@&K!#z]I:KQ!u20;IQ!#woB!tm/!#wU7!te-!#wU%!t]:!#V+5!#w;08p!#w;-!#vZ::P!u:5!#slA!u:/!#sR7!u:-!#sR%!u:4!tL'SQ;H!#p{,;IQ!#p^B!tL/!#pD7!tL-!#pD%!tL2!vX7V!vX4!#p&'!#oI4:XQ;H!#lr,;IQ!#lU?:Z!u+0!#id7!u+-!#id%!u+4!t:+!#iG>:]!t:0!#fV7!t:-!#fV%!t:0!v>7_!v>4!#f<'!#eX4;IQ!#eD?:c!tr0!#bS7!tr-!#bS%!tr2!#bS/:e!sx0!#_b7!sx-!#_b%!sx-!uj7g!uj4!#_H'!#^g<:i!tX0!#[v4:k!tX/!#YG%!tX0!s`%!#Y,27O1S;Lp!#Y,-;M!#Y,D:oQ;E!t=%!#VA1!#V#/!t$%!#V#6;M!#V#/8Q;L!#V#&7!#V#28!#V#';L!#V#=7Q1}Q!#Uz%7!#Uz$;L!#Uz';LQ!#U1$8!#U1,!#To08p!#To,Q!#Tj4!#TP08!#TP/!#SoF8!#So/:~f0Q!#Fm$!#Ff-!#F^-!s+$S!#EUGT!sLH!#FIc!#FD$!#F<$!#F5$!#F-$!#E}$!#Eu$!#Em$!sp$]f0O1n10212N12101021112V1112L!sN$N!s+$1i2_4Edt'!s4$_!s+$Ci2`3MS!&yq$`i2a5Cstrm!s5$a!vJ-ai2b4H!sb'bi2c3Cd!s\%ci2d4Hasp!t[$di2e3Ha!#K4$e!uZ+0!v$9i2f3HaS!s3$f!v/7!sS1g4Hmst!s4$g!sTEh3HF!&_h$h!sSEi4Hps!#E\$i!sTEj4Hps!s4%j!sTEk2_H!s2$k!sR?!#N>$l2K!{I%li2m3K2!s3%m!yi+!vg<n3K2!u6%n!#N5Do2K9!s2$o!u4Ep2K8!s2$p!sR=i2q3Hf!xc%qi2r3Hf!xC%r!xpEs3_H!u/%s!sSEt3_H!s3%t!sSC!w82!sL4i2u4Hcf!{8%ui2v5HPBL!s5%vi2w4Hsp!s4%wi2x3BLd!s3$x!wp'y3TD!s9%y!s9'z3T!sL&z!|J-xi2{3BL!#S[${!sX-zi2|3T!s?&|i2}3Cp!#dP$}i2~5C594!uB%~!v7D305C5936pB0130!xCD313C1!sS%1!sSE23C!tW%32!xq>331apB2133i343_H!zx$34i352M!y0$35!t9E62M!yO$36!sRCp!yH1!sL?t!sLHk!tlE73Har!tm$7!sSE83Hsc!sS$8!sS'!}G7213!#[>$ki392HD!sX$9!t,E:4HPB'!sT$:!sTE;3HS!sS%;!x1?<3H!{h%3<i3=3HGR!sZ$=i3>2MF!s2$>!t;E?3HAG!sS$?!sSE@3HRC!sS$@!sSEA2HB!sR$A!vq=i3B3HF!u<%Bi3C3Hdt!sZ$Ci3D4Cdt!{1%Di3E2HK!s2$Ei3F2H!uV%Fi3G2!sX&Gi3H1X!s1$Hi3I1m!s1$Ii3J2m1!s2$Ji3K4regs!s4$Ko").
Qed.

(* [comment removed for export] *)
Lemma d71c_blk : forall regs m1 m X,
  FI m1 m X -> KR regs -> getr regs 10 = zw (p_strm p) ->
  exists R, msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f__tr_flush_block + 0x994)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f__tr_flush_block + 0x99c)) : word) m s6p_rom)
    /\ KR R /\ getr R 10 = zw (p_strm p) /\ getr R 12 = zw (S + 340 + 4 * 0) /\ getr R 13 = zw (224 - 0)
    /\ (forall r : reg, reg_in r [12; 13]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL Hlast Hsp.
  intros regs m1 m X HF HK P10. open_fi HF. kd HK. pose proof (u64_range (getr regs 10)) as U10.
  run dC 8%nat NoDirs NoReads (KPN ++ [(10, EVar 45)]) [S; PB; 0; 0; 0; last; 0; 0; SP; 0; 0; 0; 0; bv_unsigned (getr regs 10)] X.
  exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. regs_of HR Hfr.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition dt_st (X : deflate_state) : deflate_state :=
  if cs_data_type (ds_strm X) =? 2 then set_strm X (cset_data_type (ds_strm X) (detect_data_type X)) else X.

Lemma dt_st_data_type : forall X,
  cs_data_type (ds_strm (dt_st X)) = (if cs_data_type (ds_strm X) =? 2 then detect_data_type X else cs_data_type (ds_strm X)).
Proof using . intros X. unfold dt_st. destruct (_ =? 2); [|reflexivity]. destruct X as [st]; cbn. destruct st; reflexivity. Qed.

Local Ltac frc a b := let r := fresh "r" in let Hr := fresh "Hr" in intros r Hr;
  rewrite (a r) by (eapply reg_in_sub; [|exact Hr]; reflexivity); apply b; eapply reg_in_sub; [|exact Hr]; reflexivity.

Lemma dt_phase : forall regs m1 m X,
  FI m1 m X -> KR regs ->
  cell DPImg.psegs m (p_strm p + 88) 4 (cs_data_type (ds_strm X)) -> - 2 ^ 31 <= cs_data_type (ds_strm X) < 2 ^ 31 ->
  (cs_data_type (ds_strm X) = 2 -> forall k, 0 <= k < 573 -> 0 <= arr_get (ds_dyn_ltree_fc X) k < 65536) ->
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f__tr_flush_block + 0x50)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f__tr_flush_block + 0x120)) : word) m' s6p_rom)
    /\ FI m' m' (dt_st X)
    /\ (forall a w v, cell DPImg.psegs m a w v -> SP <= a -> a + Z.of_nat w <= sp -> cell DPImg.psegs m' a w v)
    /\ cell DPImg.psegs m' (p_strm p + 88) 4 (cs_data_type (ds_strm (dt_st X)))
    /\ KR R
    /\ (forall r : reg, reg_in r [10; 11; 12; 13]%bv = false -> getr R r = getr regs r).
Proof using HLb HPBL Hlast Hsp.
  intros regs m1 m X HF HK Cdt Hdt Hty.
  pose proof (fbh_strm _ _ _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & Hps0 & Hps1 & _). 
  assert (Hstrm : 0 <= p_strm p < 2 ^ 64) by lia.
  rewrite dt_st_data_type. unfold dt_st.
  destruct (d0_blk regs m1 m X _ HF HK Cdt Hdt) as (R0 & Hms0 & HK0 & Q0 & Hfr0).
  destruct (Z.eqb_spec (cs_data_type (ds_strm X)) 2) as [Cd|Cd].
  2:{ exists R0, m. split; [exact Hms0|]. split; [exact (FI_self _ _ _ _ _ _ _ m1 m X HF)|].
      split; [intros; assumption|]. split; [exact Cdt|]. split; [exact HK0|]. fr_weak Hfr0. }
  specialize (Hty Cd). rewrite detect_data_type_eq.
  destruct (dt_chain1 _ _ _ _ _ _ _ _ _ _ _ _ _ HH R0 m1 m X HF HK0 Q0 Hstrm Hty) as (R1 & Hms1 & HK1 & Q1 & Hfr1).
  destruct (TFB6_3p.dt1 X).
  - destruct (d_li0 R1 m1 m X HF HK1 Q1) as (R2 & Hms2 & HK2 & Q2 & Z2 & Hfr2).
    destruct (dstore R2 m1 m X 0 HF HK2 Q2 Z2 ltac:(lia)) as (R3 & m3 & Hms3 & (HF3 & HC3 & Cd3 & HK3 & Hfr3)).
    exists R3, m3. split.
    { eapply msteps_trans; [exact Hms0|]. eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2 | exact Hms3]. }
    split; [exact HF3|]. split; [exact HC3|]. split; [exact Cd3|]. split; [exact HK3|].
    intros r Hr. rewrite (Hfr3 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
    rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
    rewrite (Hfr1 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity). apply Hfr0. eapply reg_in_sub; [|exact Hr]; reflexivity.
  - destruct (dt_chain2 _ _ _ _ _ _ _ _ _ _ _ _ _ HH R1 m1 m X HF HK1 Q1 Hstrm Hty) as (R2 & Hms2 & HK2 & Q2 & Hfr2).
    destruct (TFB6_3p.dt2 X).
    + destruct (d_li1 R2 m1 m X HF HK2 Q2) as (R3 & Hms3 & HK3 & Q3 & Z3 & Hfr3).
      destruct (dstore R3 m1 m X 1 HF HK3 Q3 Z3 ltac:(lia)) as (R4 & m4 & Hms4 & (HF4 & HC4 & Cd4 & HK4 & Hfr4)).
      exists R4, m4. split.
      { eapply msteps_trans; [exact Hms0|]. eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|].
        eapply msteps_trans; [exact Hms3 | exact Hms4]. }
      split; [exact HF4|]. split; [exact HC4|]. split; [exact Cd4|]. split; [exact HK4|].
      intros r Hr. rewrite (Hfr4 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
      rewrite (Hfr3 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
      rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
      rewrite (Hfr1 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity). apply Hfr0. eapply reg_in_sub; [|exact Hr]; reflexivity.
    + destruct (d71c_blk R2 m1 m X HF HK2 Q2) as (R3 & Hms3 & HK3 & Q3 & Q12 & Q13 & Hfr3).
      destruct (dloop 224%nat 0 R3 m1 m X ltac:(lia) ltac:(lia) ltac:(lia) HF HK3 Q3 Hstrm Hty Q12 Q13) as (R4 & Hms4 & HK4 & Q4 & Z4 & Hfr4).
      replace (32 + 0) with 32 in Hms4, Z4 by lia.
      destruct (anynz X 32 224).
      * destruct (d_li1 R4 m1 m X HF HK4 Q4) as (R5 & Hms5 & HK5 & Q5 & Z5 & Hfr5).
        destruct (dstore R5 m1 m X 1 HF HK5 Q5 Z5 ltac:(lia)) as (R6' & m6 & Hms6 & (HF6 & HC6 & Cd6 & HK6 & Hfr6)).
        exists R6', m6. split.
        { eapply msteps_trans; [exact Hms0|]. eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|].
          eapply msteps_trans; [exact Hms3|]. eapply msteps_trans; [exact Hms4|]. eapply msteps_trans; [exact Hms5 | exact Hms6]. }
        split; [exact HF6|]. split; [exact HC6|]. split; [exact Cd6|]. split; [exact HK6|].
        intros r Hr. rewrite (Hfr6 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
        rewrite (Hfr5 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
        rewrite (Hfr4 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
        rewrite (Hfr3 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
        rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
        rewrite (Hfr1 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity). apply Hfr0. eapply reg_in_sub; [|exact Hr]; reflexivity.
      * destruct (dstore R4 m1 m X 0 HF HK4 Q4 (Z4 eq_refl) ltac:(lia)) as (R5 & m5 & Hms5 & (HF5 & HC5 & Cd5 & HK5 & Hfr5)).
        exists R5, m5. split.
        { eapply msteps_trans; [exact Hms0|]. eapply msteps_trans; [exact Hms1|]. eapply msteps_trans; [exact Hms2|].
          eapply msteps_trans; [exact Hms3|]. eapply msteps_trans; [exact Hms4 | exact Hms5]. }
        split; [exact HF5|]. split; [exact HC5|]. split; [exact Cd5|]. split; [exact HK5|].
        intros r Hr. rewrite (Hfr5 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
        rewrite (Hfr4 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
        rewrite (Hfr3 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
        rewrite (Hfr2 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity).
        rewrite (Hfr1 r) by (eapply reg_in_sub; [|exact Hr]; reflexivity). apply Hfr0. eapply reg_in_sub; [|exact Hr]; reflexivity.
Qed.
End Walk.
End FXG.
