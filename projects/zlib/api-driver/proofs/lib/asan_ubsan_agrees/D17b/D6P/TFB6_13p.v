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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import TreesRod6p Callee6p TreesApi6p FillWin6Dp CompressBlk6_1p CompressBlk6_4p BuildTree6_10p TrFlushBits6p TrStored6p TrInit6p SendTree6_1p SendTree6_5p TFB6_1p TFB6_2p TFB6_3p TFB6_4p TFB6_5p TFB6_6p TFB6_7p TFB6_8p TFB6_9p TFB6_10p TFB6_11p TFB6_12p.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_TFB6_13p () := KReplay.lz_vm "#$CIC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tV/!vV4Z00C!tR[4D17b3D6P7TFB6_1p2FI!ssnKR!v^25Logic2eq00C8!vV[PropExec4getrK!x2D!yG>1Z!y@/!tp-4True01C!t'@4BvWfC9!u=Z2E1:SymEx2Expr2zw!vI83and00C56Stdlib6ZArith6BinInt1Z2le!uT@1!s`>t!u1_7BitsLib2BR!yFa2DP5DPImg5psegs!z;e:TreesRod6pAtrees_rod_clear6p!ui_6MemRel9!s7$_out!|7m3GFB!tif6mapped!xb<3subC!y|8notK!#5@B2!~&:x00I!~&[6CatSim6msteps!~shmks!w`f6Segs6p7s6p_rom!vq=add!#8r;4bool00!xH_9!#3%$Tac6reg_in!wm<4list!#4}3!sF31K!t{A2!~sg3BRH!sn_8DSLayout8dsl_SIZE!wF=pow!t9h=p_pending_buf!{Q9or!x;a!}]&;sub_franges!w5g6BR_out!u}h;dsl_scalars!swh:dsl_array!#8&\!#A`29TreeM!s0$tree_len!t{i9dsl!xu$A!w^g8BR_cells!yJf4cell!}r<3na!~Y?!sE$1C!#F#w:ds!|G'!t/y9ds_bi_buf!t-y;!t-%valid!wof5!x`%!tyk6ZIface7arr_get!uyy>!x2,!w-$!{b_!}Q$em9!~Q%_fcK!u%x7!~W$id!{=n!#3\+4toff!s~v5tsizeC!v/~fc!x'odl!tz~_dl!y1~_id02!t-~_id03!#?|;>pow_pos_nonnegI!#Pq<!#OA<:pow!sf&K!#SK:1!#EQ;:comparison!t2>7!sL%eI4!sG&9micromega:ZM!s1';!s\%!v_$!#X`=!#E7$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKin!#I-=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr03!sIE2!sIE!tbE3Op2!#I|>!uq$1!vX<8B!uJ&C!yI@CZ!sT$Checker_sound!#K@A1!sxA=!sx0C!y]<4find!#RC78eq_ind_r!#5'x?ds_dyn_l!#53%!t4~yn_d!t4~te=ds_bl_!t2c!#Z21Api6p9TFB_FRAME!s}p:call_fram!#^O,5Lists7ListDef6Forall01I!#Cl^!#T>$8sidecond!#Owa!st'c_denot!#V$h3mkEC!#J&;app!#W7iNoVal!#`@e!#^D'tfF!uxjF0'!w^f9scs!w_o=!z@%_of_rev!#=l73and01!t=_!#g{-edK!spi4e!#9w$!sto3!stp1!wii7pins_ok!#>Z<prod00I!u2o0K!t<A1C!#5%93nth!#AjE8!sJF5!#>xH3!sqF!#@YE7!t<I!tc7!#Eo:2!syD5Psatz06!sOK2!tLN!#BW6!#FW+3!sD@!xM-7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&e!#Iy;;le_preorderK!#JlF!#E\E4!#4njvv!~4i8vb_goals!~5<3nat!#|6]!#B+2;LmatchModel8pb_range!#EN~!#EN&fc!#D@~!#D@$!t2n8TreesTab>bl_!zB$_bound!yWj3vf!#8fi8f!yX&!sujrg!zO&!#@4d6region!#snj;symex!#Nq$C<!sxZ!#Cb'8!#Cb$3p3FXG4Walk2dC!#EVkDirsK!#Cnfym!$07%!#J;f6sentry!#>c`!ti5!#K0f3run!y=j!uZ$!ti%!#K3;6length!$4'=N00!$03@;bv_unsigned!sPA5bv_eq!vCf7regs_ok!sqf6s_reg!#3;i7changed!stjsr_pi!#v7`!u\&5sr_!#pKa!vM&inv!w?i4s_pc!snf9mem!#Oid!vF+_lo!#fL:x!#D6-!#]M1tra!woh6s!#sL$!yWh:!$,g$_sub".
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
Local Abbreviation call_st := (TFB6_1p.call_st F mem0 mem S p PBL ds ra sp buf bufp len last HH).
Local Abbreviation call_ib := (TFB6_1p.call_ib F mem0 mem S p PBL ds ra sp buf bufp len last HH).
Local Abbreviation call_cb := (TFB6_1p.call_cb F mem0 mem S p PBL ds ra sp buf bufp len last HH).
Local Abbreviation LPC := (TFB6_11p.LPC last).
Local Abbreviation ibg_blk := (TFB6_11p.ibg_blk F mem0 mem S p PBL ds ra sp buf bufp len last HH).
Local Abbreviation lt_blk := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.TFB6_11p.lt_blk F mem0 mem S p PBL ds ra sp buf bufp len last HH).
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
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.TFB6_13p.FXG.Walk.VB in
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
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.TFB6_13p.FXG.Walk.VB in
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
  let vbv := eval vm_compute in OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.TFB6_13p.FXG.Walk.VB in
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
  ltac2:(KReplay.run1z (kr_t_TFB6_13p ()) [] "#'mtp%1p%2p%3p%4p%5p%6p%7p%8p%9p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8!sd%@O1S1ApB1000S1BQ1Bg003ng005TS1Cg0062S1Dp,1Fp,4mem0p,3memp,1Sp,1pp,3PBLp,2spf3f2f1O:g007?S1E!sI%2spp,4lastf5O4g008LS1F!t_%8fS1Gf6g009mS1HQ!ui$:PS1I!uZ'1!u]+JO1S1KO1S1Lg00:nS1Mg00;JS1NQ15Q1LO2dO3O2g00;mS1Of2O1O3g00=7S1Pg00=RS1Qg00=nS1Rf!sP%>LS1Sf3Q!t?,!tB%1!s/'!v{$TO1S1UO1!s$,S1VO2O2f3Q!v9J7f6f5O:Q!tX$>hS1Wg00?oS1X!tJ4!s+/!s%22Q1K!tU/O1S1Y!s71O1S1Z!sz7!s/%YO1S1[!sW3\!tS:!sO4]!uc0!u]/f7f6O;!uV%A<S1^f7O1!s5%B[S1_g00Ch!v86O4S1`f8f7O3!sT%E6S1af7g00F@S1bQ1b!sN$!tp$!{=$cO2S1d!u$1!wc,2S1e!sB1!uA%J!u7%f!uB,gO3!zD%F]S1hQ1FQ1A!x/%f0O1g00G6S1iQ!|0%jO3O1S1kQ!sP'f9f1O1Q!s?%!|M%i201xpB1120O2O2!yw$GXS1lQ1>!s%$Pg00H2S1mQ1Xg00I;S1np,2fxf;Q1HQ1<Q!{_0!zI/!uD2!s%%!zV$oO1S1p!wk/q!wz/!s9%rQ1MO3S1sf9g00JBS1tO5Q!tL'0!tL42!tC=!s;/4O1S1u!t1%v!tD3!tN/w!tN&xf9Q1tO5!x[$Q!#3%50O4S1y!sC$FQ1=Q1G!tl&5!tl$uO1!sp&zO2Q1Op,1SO1O3S1{!sZ<1!tv&|!sb+}!sb$g00KSS1~p,1S!w?1fO1S20!u2&21O2S22O1S23O3S24!t79L!t&%25O2S26Q1Of7O1!u]&!td7oO1S27!s[&8O2Q!t+%9!sW<3!u5'2:!u5$!yB4!s2+!xn52;O1S2<O3S2=Q16Q15O1S2>Q1Fg00L0S2?g00LPS2@f0g00M]S2AQ2>Q2:Q!s/%1z!s/'}!s/&28g00N=S2BQ2>O1O3!s$%S2C!{^$N]S2DO3S2E!uD,2f!vi$FQ1Gf=f1O2O3!|G'11r!|G$1!|G%!s$'i221RpB0122O2f0Q1WQ1XQ1ZQ1\Q!#4:>9f8O;!vh$^f:O1!s0$_Q1`f;f:!wZ&af:Q1eQ!~d&Q!~8/<!~84!~3/!s}&;!s}/<f;!s}+;!s};=!s}>Q!#3',Q!~~$!}S+?Q1sf=Q!}g3x!s:&!tF&!|A%!{k$!z`/!zH%;!zH'!yu%2=!x/$!w`'!wW%A!wW/!wR7!wM/^f=!uu/?f>!uu+>!uu;@!uu@!sq'@f?!sq+?!sq;A!sq<!vf>CQ1sfA!vf6A!vfL?!vfFE!vfO!ui$BfA!ui+B!ui;D!ui>!s`$C!s`;E!s`:!vI>GQ1sfE!vI6E!vILC!vIFI!vIOafE!uX;H!uX:p,3HLbg00O=!#31$!#3&-O!u%%PQ1QQ1Rp,1SO2S2G!s5$~p,1Sg00PES2HO2S2Ig00QSS2J!#6s&!#Ej$2K!#9W&!s%/3!#6s&L!s,%MO1S2NO2S2OO2O2S2P!tH/g00R0S2Qp,1pO1O2S2R!tR%Q!s:'!t~&2S2SQ2OO2S2TO2S2U!#?6$SCS2VQ1QQ2I!sX+O2!s7$S!uL%O2S2W!sS&]S2Xp,1FQ!#;=,v!tE%Y!s3$8O1S2Z!x%&!sQ4!#>O4!s2+|!uc%[O1S2\!ux']!#9z'2S2^Q2K!t#A1Q!sX1_!sB$7O1S2`O3!s]'!v623!yB%S2aO2S2bO2S2c!{B>LQ1sfJ!{B6J!{BLH!{BFN!{BN2PQ2c!sp$UQ2b!u2>PQ1sfN!u26N!u2LL!u2FR!u2O!u%%PQ2WQ2a!u2>TQ1sfR!u26R!u2LP!u2FV!u2OWQ2ag00Tl!#?<HTfSfJO<!|Y%V7S2d!s^/fT!sU'fSO8!sK%WHS2eQ1X!sB%fSO4!s>%XXS2ffS!#M7&Z5S2g!sM'p!sM&Q1_!tY-fT!#8r'!sr$Q2H!s7,!{y4Q1=!#5u'!sg'0!#5z'S2h!#6;+V!#@{?!s$'!w6$!ue1U!ue+T!ue$Q!u`%!s=$fT!u9%2ffT!#>g$!uV%U!sV&!uV6U!uE+U!uV3U!uV8!u;/W!u;F!zZ>YQ1sfW!zZ6W!zZLU!zZF[!zZO!w31W!w3+V!w3/X!w3$W!w3+W!w3/X!sV$W!w37X!vz+X!w33X!w3DZ!w3H!tq'Y!tq$X!tq+X!tq/Y!tq$X!tq7Y!t`+Y!tq3Y!tqD[!tqD!x|>]Q1sf[!x|6[!x|LY!x|F_!x|O!vi$[!vi$Z!vi+[!vi/\!vi$[!vi7\!vX+\!vi3\!viD^!viF!t\$\!t\/]!t\$\!t\7]!tK+]!t\3]!t\D_!t\B!xE>aQ1sf_!xE6_!xEL]!xEFc!xEOff^!vT/`!vT$_!vT7`!vC+`!vT3`!vTDb!vTD!tP'a!tP$`!tP7a!t?+a!tP3a!tPDc!#SYA!w|<eQ1sfc!w|6c!w|La!w|Fg!w|O!vH$c!vH$b!vH7d!v7+d!vH3d!vHDf!#V{D!t;0e!t&+e!t;3e!t;Dg!#W9XiQ1sfg!w[6g!w[Le!w[Fk!#SQO!v3/g!uz+h!v33h!v3Dj!#WOBafi!s|3i!s|Dk!#WZVmQ1sfk!w/6k!w/Li!w/Fo!#T7Pk!ut3l!utDn!#WeBm!siDo!#WnTqQ1sfo!v]6o!v]Lm!v]Fs!v]Qo!uaDr!ua:g00[D!#KrHqfpfg!#Kr&\QS2iQ1XfqQ2Yg00]YS2jQ!s%7g00^8S2k!#Tm$lO1S2mO1S2nO1S2oO1S2pO1S2qO1S2rg00^WS2sfpO1O5!v=$!t4&!#U0,9!#Ty$tQ2r!un+!sS12^Q2lg00`8S2u!sr52_Q2ng00aXS2v!sE%g00c:S2w!sG&!s|&!#jD'2jQ2k!v|'g00dCS2xQ1Cg00e[S2y!sk$2O7!we'!t<,rQ2Y!tw$sfq!tV1rQ!u9=r!u9%Q2u!s\6_Q2nQ2v!s@&!u&%r!u&BQ!t}$Q2y!s\$!tx+!{P>vQ1sft!{P6t!{PLr!{PFx!#;mN!ux$t!vp,s!v:1u!vp>u!vp,t!s@4!vp't!vp-u!vpLt!vp1!s~'v!t\>v!t\,u!s@4!t\'u!t\-v!t\Lu!t\,!xL>zQ1sfx!xL6x!xLLv!xLF|!xLTx!vT>y!vT,x!s@4!vT'x!vT-y!vTLx!vT/!s|'z!t>,y!t>1z!t>,y!t>-z!t>Ly!t>'!wj>~Q1sf|!wj6|!wjLz!wjEp+01A!wmT|!v9,{!v91}!v9,|!v9-}!v9L|!v9,!sz'~!sz,}!sz-~!szL}!sz%!w3=p+01CQ1s!v+$!w95!s=,!w<G~!w<IE!w<S!tT%!v%'p+01@!v+,p+01B!v/K!sp$!v2%g00g@S2z!si&Cp,1S!sr$g00hNS2{fVO6!t1,C!#o2+inS2|Q2{!#<}$}Q2`!#<d$kFS2~!s>$Q!#;k&l_S30!tp&{!uS$7g00n=S31!s~&D!tF'CQ2{fW!tA/DQ1~Q2}Q2KO2!t3%Q!t-3oKS32!sd'!t-%Q!t%+E!t%'Dg010iS33fX!t-/EQ1~!#?F&2|Q33O1O2!t<233!t<'Q!t7%DQ3!#m=$7Q!vZ+F!t7'Eg012IS34fY!t7/F!t4/4!vU$35!t2-4!t2,!vK$EQ34!uC3G!t2'FQ34fZ!t,/GQ1~Q35!u034!u02F!s|+g013iS36Q2KQ2NO2S37Q1SQ1R!si$S38!#sV$!sB$!s?'OO2!zo%S39!s/':!sN'!s\$;g014QS3<g014mS3=!t,%f1O3pB0000i232Ha!{C$3S3>Q3;Q3<!si'!t-+!{w$3S3?Q!to%1IQ1:O1S3@O2S3AQ!tl+3@!tl,JQ2K!s7$S3B!tw,C!s/'D!t:&!tb%3@!tb,!t\'E!t\0!sk,!t\'Ff1g015QS3Gg015kS3Hg016!uu+O2Q38eS3IO1S3JQ3Cf4Q!s3%KQ39!}3$Bg0172S3LO1g017^S3MQ!s3&8>S3NQ1Cf!y1$Og018\S3PQ1C!sE$9:S3Qg019^S3R!s;':IS3Sg01:hS3TQ3Tg01;HS3Ug01;hS3V!|/$1<SS3W!s1%=6S3XQ1CQ13O2S3Yg01=YS3Z!s9$I!#v4&!$3r&3[O2O3g01><S3\Q!sk$!s+'YQ!s\%21O2O3!s3'!xs$]O3O4g01>cS3^!z$$?CQ!u'&Q3UO2S3_g01?ef0f2Q3GQ2?g01@WS3`O2S3aQ1F!s9%A7f0f!vu$`O3dg01Ac!tw$Rf1O3O4S3bi244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!x`$7!sr$F!s+$~f0Q3[O2!~l%f0!uM$!xC%3!xm$7f0p,1SO1i287__arith!sz$8i297__sat16!s7$9i2:!s7&4!s7$:i2;!s7&3!s7$;!s='<!s=&5!s7$<!se%!ta+p,1S!tc$S3cQ1~Q2!t_%S3d!wZ$BBS3e!wQ$d!wA$!~h'Jf0!~_&1I!#|B&!$#6-8O1S3!$?^'!xV%g!#6K&1B`S3hp+01I!#8p$i2=1z!vM$=f4Q3cf0!#3|-IQ3c!t;&!sj'Q!se%H!#<c%37Q3:Q3>Q3?Q3AQ3DQ3EQ3FQ!|-$Q!|#-!{m$Q!{u&Q3OQ!{a&Q3Q!yR,SQ!{M$Q3UQ!{C$!zK3!{%+!$9}/!$?t'S3i!s/'j!zt%!{;:!$#&'!sW,k!sW%!{B$Q3^O7Q3_Q3b!z7%!z'%!yz%!yr9j!yr-3k!yr:!yg%!xu%!y:%!yF/!y;>jO2S3l!#:i,!t1+S3mO3Q!y?&m!y?0L!y?5!$,:$O1S3n!y$+DFS3op+01K!xA%!x{&5Q3l!x{1KQ3l!x{'!se&Q!s`%J!x{~!x{G!s%/!s8%uO1S3!$E|-3!$@4%S3r!y0J!sW+s!y0ar!y0/s!y0srO2S3t!y0/!t1'S3u!y0,u!y00N!y00pO1S3v!x~+ElS3wp+01M!x~3t!x~1MQ3t!x~'!se&Q!s`%L!s`&,3HspQ1PQ1Qg01GPS3x!$NC$2S3yQ1Q!$N$$2OO2S3zO2S3{p,4HPBL!#>1$!#^-%2p,3Hcfg01Hg!#]X$!$RT&!#^X1!su%3xO7Q1PQ3!#I7$!$2Z%b!sC+2S3|Q3xO3S3}!tj$a!sw%Q!s=+~!s_$!$5<&3|O2!tz'p!$58&40!sG'S!sG0!#R9+!sL$1O2S4!s0$3O2S44!#Kj@U!#Kj%S!#Kj8S!#KjJp+01Q!#KmHW!#KmM3{Q4!t9$3}Q43!uAAY!uA&W!uA9W!uAOU!uAI!$%eN!u8&PQ3~Q42!uAA]!uA&[!uA9[!uAOY!uAI!#~&N!u8&PQ40Q41!uAAa!uA&_!uA9_!uAO]!uAI!#z~N!u8&!t9'!sg&!$QJ%2Z!$QE$45O!$T8-!sU;1I!$WV$46!s]&7!s]&4last!s`B3pO1S48!s`&9!s`$!$?~7!#9i&!$?i&!#9e'4:O2O1S4;!tpA2!$@W&4<!t;&=!t;%3lO1S4>O3!v&9K!sT&?!ti&dO1S4@!$@&&!xsAe!xs&c!xs9c!xsOa!xsI!#{uK!yo$!ui0eQ!x_BfQ!xIEfQ!x3$!wT7fQ!w9$!w14fQ!v{$!vs/!s_1g!tFFg!tF=g!tF:g!tF1!x9Ai!x9&g!x99g!x9Oe!x9I!#|SO!uN-i!vMFj!vM=j!vM:j!vM3!s]1k!sx=k!sx:k!sx/!wEAm!wE&k!wE9k!wEOi!wEIo!wEZm!v#=n!v#:n!v#1!s[1o!s[:o!s[,!vZ@21!vZ&o!vZ9o!vZOm!vZH23!vZY21!ub922!ub,g01J?g01J`S4Ag01KnS4B!#GM$21g01M:S4C!tR$g01NDS4DQ1CQ2AQ!#ei$!s0%!#f^+!s5%1R!s/;!|R&!sN=d!sN&!vh$2BQ1CO!$da'!s$/g01NaS4E!s0$OnS4Fp+020O1g01Q<S4GO4S4H!$u=$1RFS4I!uK'Q4HQ2BQ4AO1O4S4JeQ4Jg01SSQ4AQ!ur+2Q!um%4Q!uh~!uh220!uh?Q4EO3Q!u^%1O1Q!uY%KO3!uD'f0O4Q!u^+2Q4K!u^/LeQ4Lg01TgS4M!x|05Q45O2S4N!#:J<25Q47O2S4O!#5^0S4P!sP69O2S4Q!}i$S4R!sG6=O2S4S!zV$S4T!sG6?O2S4U!z_$S4V!sG52!u#$W!|T%21!tY%XQ3<O2S4YO2S4ZO2S4[O2S4\O2f?Q4MQ4PQ4\f;!s1$RQ4[f7!s1$TQ4Zf3!s1$VQ4Yf2!s1$XQ3<!#3R$1MO4!s$,!tZ,!vN$g01UBS4]!yD&5!yD~!yD41!yDK2!yD+^g01VLS4_Q!$/=9!s%UrO1S4`O1S4aO1S4bO1S4cO1S4dO1S4eO1S4fO1S4gO1S4hO1S4iO1S4jO1S4kO1S4lO1S4mO1S4nO1S4oO1S4pO1S4qO1S4!t,$sO1S4tO1S4uO1S4vO1S4wO1S4xO2!zl1!z_$Q4]Q4^Q!u\5!s[%yO1S4zO1S4{O1S4|O1S4}O1S4~!st4Q!st+g01WZS50Q4xg01XhS51Q4:O1O2S52!s^4S!tT,!sY$Q51Q3j!sT%3!sT4U!u&9!tc$54O1S55O1S56O1S57!sd4W!sd3!sO%8O1S59!sT&3<!#8|-S5:eQ5:eg01Z6Q4^!|b&Ag01[DS5;!#YD$[dS5<O2S5=g01]2S5>Q1CQ5<Q2ZQ4xO4Q2AQ5=Q!s=+46Q4~!s=68Q52!s=6<Q53!s=52KQ57!s=51LQ59O4Q2BQ5=!{W1S5?O3S5@eQ5@Q4MQ1PQ2GQ1S!#La4!s%~!s%j;!#NJ0!#NP%5A!s=7!sI1B!sIC!s$AS5CO1S5DO2S5E!#Aj%PQ2RQ!#]@,Q!sE%FO2S5G!sH&!#t>$1RO2S5H!#uD%!sM%IO2S5J!sM&!sB+1IQ3fO1S5KO2S5LO2S5M!sJ65AO1S5NO2S5OO2S5!$lv/!#9u&2S5Q!xV$!#60%!sy$!tX$S!sy7BO1S5TO2S5UO2S5V!sJ612Q5C!v,%WO2S5XO2S5Y!ua1dO2S5Z!sZ$d!ua&[O2S5\!tq0+02!|v$]Q1S!#<{$1VO2S5^O2S5_!sQ/g01]RS5`Q1CQ2kQ4EQ1RO4S5aO2S5bQ1SQ5a!sc&cO2S5d!t]0!s^&!$&'$!sc,eO2S5f!sc$eQ27O2S5gO2S5h!sc7l!s^,iO2S5j!s^$iQ!uz%kO2S5l!s^7m!s^,mO2S5n!s^$m!s^&oO2S5p!s^7n!s^,qO2S5r!s^$q!s^&sO2S5t!s^7o!s^,uO2S5v!s^$u!s^&wO2S5x!s^7p!s^,yO2S5z!s^$y!s^&{O2S5|!s^7q!s^,}O2S5~!s^$}!s^%60O2S61!s^7r!s^+62O2S63Q1SQ62!s^&4O2S65!s^64`!s^,6O2S67!s^$6!s^&8O2S69!s^7a!s^,:O2S6;!s^$:!s^&<O2S6=!s^7b!s^,>O2S6?!s^$>!s^&@O2S6A!s^7c!s^,BO2S6C!s^$B!s^&DO2S6E!s^7d!s^,FO2S6G!s^$F!s^&HO2S6I!s^7e!s^,JO2S6K!s^$J!s^&LO2S6M!s^7f!s^,NO2S6O!s^$N!s^&PO2S6Q!#D`$6RO2S6SO2S6TO2S6UO2S6VO2S6!sQ$XO2S6YO2S6ZO2S6[O2S6\O2S6]O2S6^O2S6_O2S6`O2S6aO2S6bO2S6cO2S6dO2S6eO2S6fO2S6gO2S6hO2S6iO2Q4MQ2GQ5E!#t+Fp-0!yt$!#t/;g01]nS6j!#t46g01^RS6k!#tP8!#tg?!#sa$!v?$lg01_6S6mQ3Y!#sV%S6ng01_]S6o!sk7f3O6S6pO7Q1iQ3TO1Q6nO8!#t3@i2>4__p!$%?$>S6q!up&!xM'f0O2f!$}O%1Rf1!$/1/7!s+$>S6rf0!sG$!$}$;!$+}$[!#;O36sO2!$1e$!$4?%`O!$%Q$8i2?!$%K$2!$&+$?i2@!s7&!u=%@i2A!s7&!sY%A!s='B!s=&!u_%B!se%!xdhQ!x_9Q!xZ:6p!#zFO6!#y7$6mg01`A!sA$]Q10Q2MO1O3S6t!xu&!xO-!t,AYg01`dS6u!t/&5DO2S6v!yd+w!y4C!y+%!y%+f1!xT%f0Q!x#+O2Q1Sf!#@=$!y15f0Q2G!xJ4!wX%!wu%!x%/!wv/O4Q4MQ5GQ6i!}p$RQ5F!#~vG6qQ!zN$2!$yu,+01\!tKO!yCN!#Q5$3Lg01aKg01b7S6!#{g%b`S6y!sG$lO2Q!s<$Q!s7&!#?%$O2!s6'kO2O!#Y]$cIO2!z@'O3Q!$7}+d5S6z!si$!s+$!$81$2O2f2g01dSS6{!#QT$4f1Q!s2+!zwC!yV@6lQ6uQ!$85%7O2S6|!$$g&!#3g'!{vQ!#4e84O6!|6J6|!|-$Q!{q76wO8!#5DDC4__x!#`O$C!{D1CQ1S!#59%Q1Pf3!{Q&1f2!{P02!{P1!{V1C!{\,!$#{%!zB+f[!zD%5!zDM!{i&JQ6h!s/$HQ5Ig01e1S6}!t~$Qg01e_!s1+fTO3S6~!#<t$70Q3GQ3Hg01g9O2S71!su&MQ6g!su'LQ70Q!s@+PQ6f!s@'O!s@0SQ6e!s/$QQ5R!}<P1Q!#JP&!$Jj%O2!s7&p,5Hlast!}Nz!#7k~!#7k0YQ6m!$23,!uZ$!#7PS!|x$]!s]'!#7=Uf0!tL-!#7:%2K!#7:95Q!wK^!y&&VQ6d!yD'U!yD0YQ6c!s@'X!s@0\Q6b!s/$ZQ5[!x;~!x;<!#B\FgO2Q!#BT-Q!#B1/!#60Cmg01g_Q!$8:/cO2O3S72!xNYQ1QQ1g!#Bh0Q1bf1!t#$S73!xT:3z!%`2$\!|q~!|q~!|q3!#A6S72Q6uQ!#@~'!|dZ!#8I'Q73!#@t<3y!$7^%3Hsp!|\V_Q6a!s/$]Q5^!#6`PSp+029Q1VO2!s0$p+025!xa~!xa~!xa1!#F5&1V!#6O'S74!xl-74!xBVSf0!sx%!#5{%!vV$!xA7!|v$!vp$!vw[!xJ&dQ6`!s/$bQ5cQ!#=R&Q6~Q5aO4!#5t+hQ6_!s/$fQ5g!sN1e!sN/lQ6^!s/$jQ5k!sN1i!sN/pQ6]!s/$nQ5o!sN1m!sN/tQ6\!s/$rQ5s!sN1q!sN/xQ6[!s/$vQ5w!sN1u!sN/|Q6Z!s/$zQ5{!sN1y!sN-61Q6Y!sN$~Q60!sN1}!sN/5Q6X!s/$3Q64!sN062!sN/9Q6W!s/$7Q68!sN16!sN/=Q6V!s/$;Q6<!sN1:!sN/AQ6U!s/$?Q6@!sN1>!sN/EQ6T!s/$CQ6D!sN1B!sN/IQ6S!s/$GQ6H!sN1F!sN/MQ6R!s/$KQ6L!sN1J!sN/QQ3<!s/$OQ6P!sN1N!sN'!#vM0!s$K!#[#-g01hBS75!#vr%6!#vr~!#vr22!#vrJ3!#vr&76Q4wO2S77!#7Z%7Q5DO!$1h&!#]J&75Q76Q4yO2S78!sO&8!sO>zO2S79!sO&9!sO>{O2S7:!sO&:Q5K!sO;|O2S7;!sO&;Q5N!sO;}O2S7<!sO&<!$aU&!sO554O2S7=!sO&=Q5T!sO;5O2S7>!sO&!#b_$!sO96O2S7?!sO&?!ul=58O2S7!$do%7@!#6\'!sO42jQ58O1S7AO2S7B!sW&B!sW@7AO1S7CO2S7D!sW&DQ27!sW>CO1S7EO2S7F!sW&F!u[=2jQ7EO1S7GO2S7H!sW&H!sWAGO1S7IO2S7J!sW&J!sWAIO1S7KO2S7L!sW&L!sWAKO1S7MO2S7!$jT%7N!sWAMO1S7OO2S7P!sW&P!sWAOO1S7QO2S7R!sW&R!sWAQO1S7SO2S7T!sW&T!sWASO1S7UO2S7V!sW&V!sWAUO1S7WO2S7X!sW&X!sWAWO1S7YO2S7Z!sW&Z!sWAYO1S7[O2S7\!sW&\!sWA[O1S7]O2S7^!sW&^!sWA]O1S7_O2S7`!sW&`!sW'!#~T0!s$KS7aeQ7aeg01iL!t4$AQ5;g01j[S7bQ1!|$$cQ5>Q!s4$Q4wQ5DO4S7dQ2AQ!s@0y!s@&e!s@4z!s@&f!s@4{Q5KO4S7g!s@4|Q5NO4S7h!s@4}Q2!sZ$i!s@354Q5TO4S7j!s@45Q5WO4S7k!s@46!tj&l!s@48Q1VO4S7m!s@37A!s@&n!s@4CQ27O4S7o!s@4E!tP&p!s@4G!s@&q!s@4I!s@&r!s@4K!s@&s!s@4M!s@&t!s@4O!s@&u!s@4Q!s@&v!s@4S!s@&w!s@4U!s@&x!s@4W!s@&y!s@4Y!s@&z!s@4[!s@&{!s@4]!s@&|!s@4_!s@&}Q2BQ7cO1S7~!#=_6!s$CS80O2S81eQ81Q4MQ1!#n]+!#>=%5Q2kf0O3S8!}P$SQ82!#<A%S8!$d/$0!sY$!s_7!#ea$!sd%4!sd&4!sd+5!sd%S86!sg<l!sb%!#?W%87!sb+8!sb'9!sb<m!sb%!#>p%8:!sb+;!sb'<!sb<n!sb%!#>1%8=!sb+>!sb'?!sb<o!sb%!#=J%8@!#<@%S8A!sb'B!#wS$8CO2S8DO2S8EO2S8FO2!#iS$k:S8Gg01lX!#M,$1f0O2Q83epB0120Q4MQ86Q8FQ1CQ8G!$r'$!sM,5!sM/9Q8E!sM'o!sM08!sM/<Q8D!sM%g01n>!sO0;!sO/?Q8C!sv'w!sM0>!sM/BQ3<!uB%obf0O1Q8A!sE'!$?'5!vd,g021CS8H!#G7%8!#G7~!#G724!#G7J5!#G7&8I!|&+!#@;%8J!y@&!|#98HQ8I!{}1K!s_&K!s_G!{u&!#@w%8L!sZG!{m&M!sZ&M!sZG!{e&!#AV%8N!sZG!{]&O!sZ&O!{]&!sZ&!$<e18PeQ8Peg022N!xZ&7!xZ~!xZ43!xZK4!xZ&Q!#7#12kQ5N!s=6!$4-%!sB8l!s=9m!s=9n!s=9oQ27O4Q!#8<12S8QeQ8QQ1Mg023]!$Lh%6!w`$BQ5;g024lS8RQ2?O2O1S8SO4S8TeQ8Tg0268p,2fxQ1Xg027JS8UQ2rg028aS8V!vI$?Q5<O1O1S8WQ5?Q80Q8!#^Z%!wv~!wv,5!wv?S8XQ4E!ww&6!ww$Q1r!$WB$27Q1tg029nQ51Q1wO1S8YQ2AQ5<Q4_!ws%!s4%51Q2;!s4,7!sK-m!s=+4_Q2n!s40o!s40p!s40q!s4,x!s/'~!s83!$G<'21O1O2S8Z!s?'9!sq,4d!t#/4e!s40f!s40g!s40h!s40i!s4+!t4+4_Q4!u{-2!s/'3!sF-!uh04!uh04!uh04q!s40r!s40s!s40t!s40u!s40vO1!zt$<!x^9!s$OS8[Q2Bg02;=S8\O1Q7AQ!|a%!#I;'!#I&'!#Hq'!#H`'!#HO'!#H>'!#H,'!#Gt'!#Gc'!#GR'!#GA'!#G0'!#Fw'!#Ff'!#FU'!#FD'!#F3'!#Ez'!#Ei'!#EX'!#EG'!#E6'!#D}'!#Dl'!#D['7}!s/&!#4c/W!#4c=W!#4c8W!#4c8W!#4c8!s=7o!s=9p!s=9q!s=9r!s=84`!s=9a!s=9b!s=9c!s=9d!s=9e!s=9f!s=9g!s=9h!s=9i!s=9j!s=9!x?94!w{94!w{94!w{94!w{94!w{94!w{94!w{:s!s=9t!s=9u!s=9v!s=%!#LgX!s$cQ2BQ8R!#4W%;Q8RQ8RO2!s6%!s>-!s%&<Q1CO2Q7bO2Q5<O2O1O9S8]Q!$bt%Q3G!#=:$<IS8^Q3M!$c2$2S8_Q5>Q!s9,Q!sZ,O4S8`O2Q1FQ8_g02=XQ1XQ8UQ2rQ3`Q8VQ8Wg02>_Q1r!#=I$g02@1Q1CQ8XO2Q8SO5!sr+8Q8`O3dQ3ag02@QS8aQ16!&1u$6!%h#$!$Y[$6f2O1f1f0!$je%Cg02@oS8bf3f2O2Q!s/$1O2O3S8c!#rX$!sN%Q8b!&NJ$!s/%0O2!sh&6f3O1!sA$!$lC%S8dQ8c!sB&4O1!t$$!sB&g02AYf2!tO%f0n20010!s#$12!s-%0i2D2b!$3K$Di2E2b!$Au$Ei2F1n!s1$FS8eQ!uW48dpB112D!s+$E!s+$FS8ff0Q1<Q1sQ1OQ1rO1S8gQ3GQ1CQ1r!wC%!uR$!sK%!uT$Q1<Q8gO2O3dO4i2G1HpB212Gf4!&c2$f0OL!$pe-g02B=S8h!#G,%:!#G,~!#G,26!#G,J7!#La'ig02CHQ8]O1S8j!xw%PQ2>Q1FQ2?Q!&T|$2DRg02E`Q5?g02FnO2Q8jO2O2Q2DO3S8k!$`@%!$r5'<!$r54!v9%H7S8l!#FL%8Q8iQ8]O4!$t84:!#Ct%8!$t83OQ4]Q!u+$IA!u+&mO2O1g02JIS8nQ8i!s_$g02KV!sG&oO3!$ti%!#Ku$!yM$2O!$y@0!wx+;!wx~!wx47!wxK8!wx+pQ!wn0!wC5=!wC8Q!w>+9Q8p!w>:;!w>&9!w>:pQ!w4%Q8nQ8p!ss&!v}9!$ya@<!t7&:!$ya7!s=&!$yaH28O!$yaG>!$yaN!y%1=!y%~!y%49!y%K:!y%+q!y%C?!y%B;Q8q!y%:=!wp&;!y%:q!y%/q!ss&!y%3!vl0>!vl~!vl4:!vlK;!vl+rQ8jf1!vl51G!#;S$!vr&@!vrB<Q8r!vr:>!vr&<!vr11!vr'r!vr/r!ss&!vr1!|mA@!t/&>!|m9>!|mO<!|mIB!|mN!xy+@!xy~!xy4<!xyK=!#[k&8jf3!xv86!xv-C!xvB?!ub&A!ub~!ub4=!ubK>!{]+s!zk:A!yb&?!yb14!zk's!zk/!sP&!zk4!v`47!v`-D!v`B@!v`&B!v`~!v`4>!v`K?!v`+t!v`:B!v`&@!v`15!v`'t!v`/t!sP%!v`0!~KAD!t,&B!~K9B!~KO@!~KIFf1O2S8u!~NJ!xj29!#JW$u!xa>C!xa&E!xa~!xa4A!xaKB!xa+v!xa:E!wZ&C!wZ18!xa'v!xa/v!sP%!xa2!v+-D!v+&F!v+~!v+4B!v+KC!v++w!v+:F!v+&D!v+19!v+'w!v+/w!sP%!v+-!{eAH!t'&F!{e9F!{eOD!{eIJ!#;2N!x3'F!x3&H!x3~!x34D!x3KE!#;:'!x08I!w'&G!w'1<!%0p&!t;$I!uP~!uP4E!uPKF!z]+x!y}/!uM$G!y}1!ul3J!ul&H!sH$S8y!uo+=Q1O!#n=%z!sH,O3S8{f0!#{`&!su$!s[3!vL+J!vL~!vL4F!vLKG!vL+|Q8Y!vL+|!u[%2BQ8\!|2%!vQ:K!vQ&I!y?1>Q!vF%!s=%!|I'e!$#2${Q8eQ!#Z:'xQ8z!#Z2&w!#Z22x!#Z2+z!#Z2%!#Z,$!#9T&!'3K$wQ1MQ1N!s2%O2dO3Q8z!%jX%=Q8z!sQ$!u13M!u1&K!x\&}!u4+@f0!s?,O3i2H1b!xS$Hf1Q1xf0O6!su5L!su&!&s/1?!#4F%!&s2&g02L_!#55=N!sm&L!#558L!#55NJ!#55HP!#55Hf!%9L$!{L%!vK-!th&K!th/!'6d4@O4S8~!ts,1Gf@Q1zO2S90!%H=,S91!sJ3}O2S9!'4[%93!sD225O2S94!ug&I!si%5!sK38O2S96!si&7!sD3:O2S98Q2<O3S99!vB01GfB!#F8,O!vH5S9!se$;O2S9<O2S9=O2S9>O2S9?!%d@$MQ8~Q9?Q!%K3,f@!%K0$9@!%K09f@!%K,$9A!%K,19B!sM39O2S9C!%K&$9D!sD3!t\$E!%K#$9F!sA0?O2S9G!%Jy$9HO2S9IO2S9JO2!|F&!uj%M!%`L%=!sc%f!wt/!{{%S9KfWQ9@f8Q45!&+Z$Q2@Q45Q2C!yY&6Q4MQ9BQ9J!t&37!t&5!ud+!}&&SQ9Af8Q47!t&-7!t&3DQ9I!t&39!t&14;!sy+OQ9Cf8Q49!sy-9!sy3FQ9H!sy3=!sy2>!sy+KQ9Ef8Q4=!sy-=!sy/!sp2?!sp2@!sp+JQ9Gf8Q4?!sp-?!sp-!$6;'8~e!tw$1Q9>g02M9S9LQ1=Q90!#9p/M!#9p~!#9p2I!#9pJJ!#9p&9Mg02MWS9NQ8[!~q$O2O1!y|+f<Q1z!#pr$1=!z:,2S9OO6Q91!vv'!s?&Q9KQ9O!{O'!s;'!zq,eQ1GfA!t5$f0O6i2I1!$b=$I!vi$3Q9=Q!vd&2!vd&9MQ!tj&}!tj&23f<Q1}!td+23O2S9PO6Q9!#9k&23!xL/23!|;,QQ9!#7P'3!s@$eS9R!te&}!te%!t`-5Q9<!yR22!}G5!#8<&!t3%p+02FQ94f8Q2!}H-2!}H47Q9;!ue'6!ue328!ue/28O1Q!uZ%7!uZ,9QQ!u2'28!u249Q9:!t,'8!t,4:!t,'<f<Q2:!vl,<O2S9SO6Q99!t8'<!vl0<!u_'Q9S!vi'<!s=$!xM&2:!tZ02>Q2Ef:f1g02Naf1Q2CQ2CQ3af0O5O2i2J2Hr!sx$J!s+$1!$`D2i2K3Hms!su$K!#?h$i2L4__rc!s4$L!s]$Ki2M4Hinv!s4$Mf1f0O2n211100001012!#uE%!sF$Gi2N3Hf!tF%N!sSEO2H!'Eo$O!sRC!s+$2!sL'0!sL-!#vf$i2P1e!u-$Pi2Q4Hsok!s4$Qi2R3Hf!$la$Ri2S3Hv!s3%Si2T5Hpin!uy%Ti2U4Hsc!&-r$Ui2V4Hsc0!s4$Vi2W2K!#>r$Wi2X3K2!s3%X!u,+0!uY;Y3K2!#x?$Y!v-EZ2K9!s2$Z!u`7!sR1[2K8!s2$[!sR=i2\3HfP!sM$\i2]3HfS!s3$]!sZ+!u/<^3_H!u/%^!sSE_3_H!s3%_!sSE`2_H!s2$`!sR=i2a4Hcf'!wF$ai2b5HPBL!s5%bi2c4Hsp!s4%ci2d3BLd!s3$d!{/'e3TD!s3%e!s9'f3T!sL&!&BV$G!sX%i2g3BL!{Z%g!sX-fi2h3T!s?&hi2i3Cp!#GY$ii2j5C594!uH%j!uhEk5C593!$sl$k!xIEl3C1!sS%l!sSEm3C!tW&m!xw?n1a!u@$ni2o3_H!z~%oi2p2M!y6%p!t9Eq2M!yU%q!sRC!s+$^!sLH_!sLH`!tlEr3Ha!#4$$r!sSEs3Hsc!s3$s!sS'!}M7212!$'%$`i2t2HD!s2$t!t,Eu4HPB'!s4$u!sTEv3HS!sS%v!x1?w3H!{h&wi2x3HG!#6:$xi2y2MF!s2$y!t;Ez3HA!vr%z!sSE{3HR!%:X${!sSE|2HB!s2$|!vq=i2}3HF!u<%}i2~4Hlm!wN%~i303P1!zW$30i312HK!s2$1i322H!uV$32i333!sX&33i341X!s1$4i351m!s1$5i362m1!s2$6i374regs!s4$7o").
Qed.

(* [comment removed for export] *)
Lemma g2_blk : forall regs m1 m X dmc,
  FI m1 m X -> KR regs -> getr regs 18 = zw dmc -> getr regs 20 = zw (S + 2047) -> 0 <= dmc < 600 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f__tr_flush_block + 0x8a8)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_send_tree) : word) m s6p_rom)
    /\ KR R /\ getr R 10 = zw S /\ getr R 11 = zw (S + 2504) /\ getr R 12 = zw dmc /\ getr R 20 = zw (S + 2504) /\ getr R 1 = zw (addr! (AddrP.f__tr_flush_block + 0x8bc))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 20]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X dmc HF HK P18 P20 Hdmc. open_fi HF. kd HK.
  run dC 8%nat NoDirs NoReads (KPN ++ [(18, EVar 42); (20, EAdd (EVar 32) (ELit 2047))]) [S; PB; 0; 0; 0; last; 0; 0; SP; 0; dmc] X.
  exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. regs_of HR Hfr.
Qed.

(* [comment removed for export] *)
Lemma g3_blk : forall regs m1 m X,
  FI m1 m X -> KR regs -> getr regs 19 = zw (S + 212) -> getr regs 20 = zw (S + 2504) ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f__tr_flush_block + 0x8bc)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f_compress_block) : word) m s6p_rom)
    /\ KR R /\ getr R 10 = zw S /\ getr R 11 = zw (S + 212) /\ getr R 12 = zw (S + 2504) /\ getr R 1 = zw (addr! (AddrP.f__tr_flush_block + 0x8cc))
    /\ (forall r : reg, reg_in r [1; 10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X HF HK P19 P20. open_fi HF. kd HK.
  run dC 8%nat NoDirs NoReads (KPN ++ [(19, EAdd (EVar 32) (ELit 212)); (20, EAdd (EVar 32) (ELit 2504))]) [S; PB; 0; 0; 0; last; 0; 0; SP] X.
  exists R. split; [exact Hms|]. split; [kregs HR Hfr|]. regs_of HR Hfr.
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
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.TFB6_13p.FXG.Walk.lt_blk ((waddr! (AddrP.f__tr_flush_block + 0x8d4)) : word) R7 m1 md' _ ltac:(right; right; reflexivity) HF7 HK7) as (R8 & Hms8 & HK8 & Hfr8).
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
