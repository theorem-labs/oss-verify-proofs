(*                   (zlib 1.4): the P twin of flush's 1.4                    (                                ) on the dsl plain 1.4 image, by        's route:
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
  RomRead TreesRod BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab CompressModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import TreesRod6p Callee6p TreesApi6p CompressBlk6_1p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_CompressBlk6_3p () := KReplay.lz_vm "#$7;C4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tV/!vV4Z!tt45Logic3and00C56Stdlib6ZArith6BinInt1Z2le!wS>Z01!s`>t!sB<3add!s}@2!sa=powC!vk[4D17b3D6P?CompressBlk6_1p5KREGS!v?82eq00C8!x,[PropExec4getrK!yaD!zv-!tR-4True01C!se@4BvWfC9!twZ2E1:SymEx2Expr2z!w'v3RBrC!{nx;ds_bi_valid!yP=sub!xP:x00I!xP[6CatSim6msteps00!vVa2DP5DPImg5psegs!z6fmkst!x:e6Segs6p7s6p_romC<!y3q3p3FXG4Walk6dc_idx!#6Q;4bool00!{O_9!{O%Tac6reg_in!#3WuCLOBIK!u;A2!u;_7BitsLib3BRH!sn_8DSLayout8dsl_SIZE!sth=p_pending_buf!}-9or!x6a6MemRel;sub_frange!|?f9u64_!ss$!#6m@;bv_unsignedC!uU76eq_sym!#78i4zw_u!#52;8ltb_spec!|E<8BoolSpec!#>'=3ltb!sC=div!{6,5Lists7ListDef6Forall02I!x<_!uc%8sidecond!y2b!st'c_denot!#36h3mkEC!w%;3app!~P=list02!#;Fx>ds_lit_bufsize!#<S|sym_next!u]B1!#7DiNoVals!#?pucbF!wP}!#5N,!z4jF0'K!|ho1!#:7A1K!#Nk?5Instr;branch_!sx$5K!#5=iexpr03!stp2!ud<3nat!sEC1!tZp!#MF<>pow_pos_nonnegI!#I~<!#7g<:pow!sf+!sJ&9micromega:ZM!s1';!s_%!uD$!#Qu=!~+%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4ki!{~%!t|D4K!t|L!su77EnvRing5PE!zZ&!stB3Op205!spE!~2>!ur$!sF=!#WK&2!t3E3!wF<8B!ul&C!z7@CZ!sT$Checker_sound!#RQ72eq01!srA=!sr0C!zE<4find!#Rwjed!#A;B1!#@Ee9scs!#@Fn=!tj%_of_rev!w783and!#=Oj7pins_ok!}E=prod00I!#6Yn0K!t<A1C!x#:3nth!~WF5!}aI3!sqF3!|xE7K!{b@!#7g/!#3KD5Psatz06!sOK2!tLN!#5<6!#8O+3!sD@!wZ-7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&e!#;t;;le_preorder!zh<:comparison!yx>!sL/!#6EE4!#4<jvv!}gi8vb_goalsI!#AB?0!#G[k;LmatchModel8wb!#Sw%!t+xp!t+s8TreesTabAlength_code_bound!t2u?dist!t0~abAextra_lbits!t2|base_!vM&!u>~ra_d!u>~b?!u>$!wY$!t0%!}~i3vf!#<hi8f!~#&!sujrg!~v&!#@bd6region!#f9j;symex!#Dp$!#UxwC!#Sye9sym!#wC%1!vagsentry!#Ao`!ti5!#_Of3run!xGj!uZ$!ti%!#_R;6!#3R$!#{7=N00!#f?@5bv_eq!uqf7regs_ok!sqf6s_reg!}sj7changed!stjsr_pins!u\f5sr_id!vMginv!w?i4s_pc!snf9mem!#Nwd!vF+_log!#ms78eq_ind_r!#SC9x!#\X=6modulo!#d/x9!#|y$buf!u-<tra!y]h6sr_ge!#S$i:!#xX$_su!#oi<Bdiv_le_lower!#>?$!#IbD5!#p`<mul!t:Bt_upp!t:+!u_^!#S43:C3!#5s$7tactics<f_equal_help!#RIH1".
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
Variables (LT DT : Z) (lfc ldl dfc ddl : arr).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation LB := (ds_lit_bufsize ds).
Local Abbreviation sn := (ds_sym_next ds).
Local Abbreviation SP := (sp - 48).
Local Abbreviation BRm := (BR6p F mem0 S p PBL).

Hypothesis HH : CBH F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl.

Let Hret : ret_ok ra := cbh_ret _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLb : BRH F S p PBL := cbh_L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hcf : call_frame F mem S PB PBL sp 48 := cbh_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HBR0 : BRm mem ds := cbh_br _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRC0 : trees_rod_clear6p mem := cbh_rod _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hok : compress_block_ok PBL ds lfc ldl dfc ddl := cbh_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HT := cbh_T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLT : 0 <= LT /\ LT + 1144 <= 2 ^ 63 := cbh_LT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HDT : 0 <= DT /\ DT + 120 <= 2 ^ 63 := cbh_DT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsn : 0 <= sn /\ sn + 3 < 2 ^ 31 := cbh_sn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLBr : 0 <= LB < 2 ^ 32 := cbh_LB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HPBL : 0 < PBL := cbh_PBL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsp : 48 <= sp <= 2 ^ 63 := proj1 Hcf.

(* [comment removed for export] *)
Local Abbreviation PURE := (CompressBlk6_1p.PURE PBL ds).
Local Abbreviation GI := (CompressBlk6_1p.GI S p PBL).
Local Abbreviation CI := (CompressBlk6_1p.CI F mem0 S p PBL ds).
Local Abbreviation KREGS := (CompressBlk6_1p.KREGS S sp LT DT).
Local Abbreviation cbF := (CompressBlk6_1p.cbF lfc ldl dfc ddl).
Local Abbreviation PURE_send := (CompressBlk6_1p.PURE_send F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl HH).


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac nf := cbn [CompressBlk6_1p.cbF].

Local Ltac side_closer :=
  try solve [ assumption
            | nf; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia); lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | nf; cb_read
            | nf; symex_read_auto
            | nf; symex_store_auto
            | nf; symex_sok_auto
            | intros; nf; tab_range ].

(* [comment removed for export] *)
Local Ltac run fuel dirs rds pins pv A :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs cbC fuel dirs rdv pinsv vbv NoRegions pv NoVals (cbF A) F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_dbg fuel dirs rds pins pv :=
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex_dbg DPImg.psegs cbC fuel dirs rdv pinsv vbv NoRegions pv (mkst regs pc m s6p_rom)
  end.

(* [comment removed for export] *)
Local Ltac open_br HB HRC HP :=
  let P1 := fresh "Ppb" in let P2 := fresh "Pbinv" in let P3 := fresh "Pfc" in let P4 := fresh "Pdl" in
  let P5 := fresh "PLB" in let P6 := fresh "Psn" in let P7 := fresh "Plen" in
  pose proof HP as HP'; destruct HP' as (P1 & P2 & P3 & P4 & P5 & P6 & P7); unfold PBB in P1;
  let Hbv := fresh "Hbv" in let Hbb := fresh "Hbb" in let Hpd := fresh "Hpd" in
  pose proof P2 as HBI'; destruct HBI' as (Hbv & Hbb & Hpd);
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let Csn := fresh "Csn" in let Csb := fresh "Csb" in
  pose proof (dsl_sym_next _ _ _ _ _ _ _ _ Hsc) as Csn; pose proof (dsl_sym_buf _ _ _ _ _ _ _ _ Hsc) as Csb;
  dsred in Csn; dsred in Csb; try rewrite P6 in Csn; try rewrite P5 in Csb; clear Hsc;
  let C40 := fresh "C40" in let C16 := fresh "C16" in let C5936 := fresh "C5936" in let C5940 := fresh "C5940" in
  let Cpb := fresh "Cpb" in
  destruct (BR_cells _ _ _ _ _ _ _ _ _ _ _ HB) as (C40 & C16 & C5936 & C5940 & Cpb); dsred in C40; dsred in C5936; dsred in C5940; dsred in Cpb;
  let TL1 := fresh "TL1" in let TL2 := fresh "TL2" in let TD1 := fresh "TD1" in let TD2 := fresh "TD2" in
  destruct (HT _ _ HB P3 P4 HRC) as (TL1 & TL2 & TD1 & TD2);
  let Hsp' := fresh "Hsp'" in pose proof Hsp as Hsp';
  let HLT' := fresh "HLT'" in pose proof HLT as HLT';
  let HDT' := fresh "HDT'" in pose proof HDT as HDT';
  let RODS := fresh "RODS" in let RODP := fresh "RODP" in
  pose proof (proj1 (mapped_rod_apart R6p _ _ S 5968 trod_ok6p HRC MS ltac:(lia) ltac:(lia))) as RODS;
  pose proof (proj1 (mapped_rod_apart R6p _ _ (p_pending_buf p) PBL trod_ok6p HRC MP ltac:(lia) ltac:(lia))) as RODP;
  cbn [tr_lo tr_hi R6p] in RODS, RODP;
  let Tlc := fresh "Tlc" in let Tdc := fresh "Tdc" in let Txl := fresh "Txl" in let Tbl := fresh "Tbl" in
  let Txd := fresh "Txd" in let Tbd := fresh "Tbd" in
  pose proof (length_code_cells R6p _ _ trod_ok6p HRC) as Tlc; pose proof (dist_code_cells R6p _ _ trod_ok6p HRC) as Tdc;
  pose proof (extra_lbits_cells R6p _ _ trod_ok6p HRC) as Txl; pose proof (base_length_cells R6p _ _ trod_ok6p HRC) as Tbl;
  pose proof (extra_dbits_cells R6p _ _ trod_ok6p HRC) as Txd; pose proof (base_dist_cells R6p _ _ trod_ok6p HRC) as Tbd;
  cbn [tr_length_code tr_dist_code tr_extra_lbits tr_base_length tr_extra_dbits tr_base_dist R6p] in Tlc, Tdc, Txl, Tbl, Txd, Tbd.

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
            | rewrite ?length_Z_to_le_bytes; unfold GI;
              first [ apply sub_franges_here; cbn; lia | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
  exact HAG.

Local Ltac kregs HR Hfr :=
  unfold KREGS; repeat split;
  lazymatch goal with |- getr ?R ?r = _ =>
    first [ rewrite (Hfr r eq_refl); assumption
          | let A := fresh "A" in symex_reg HR r as A; rewrite A;
            first [ reflexivity | f_equal; lia
                  | lazymatch goal with |- zw ?a = zw ?b =>
                      lazymatch isZcst a with true => lazymatch isZcst b with true =>
                        apply bv_eq; vm_compute; reflexivity end end end ] ]
  end.

(* [comment removed for export] *)
Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [reflexivity | f_equal; lia | f_equal; f_equal; lia | f_equal; repeat (rewrite (szwrap_small 32) by lia); lia
                  | rewrite zw_u; assumption ] end
        | idtac ].
Local Ltac regs_of HR Hfr := repeat split; reg1 HR Hfr.

(* [comment removed for export] *)
Local Ltac vcongr := first [ reflexivity | apply pb_mod16 | apply szwrap32_mod16 | rewrite szwrap32_mod16; reflexivity
                           | rewrite Z.mod_mod by lia; reflexivity
                           | rewrite szwrap32_mod16, wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity ].
Local Ltac vwrap := first [ reflexivity | apply pb_wrap16 | symmetry; apply wrap16_id; lia
                          | rewrite wrap16_mod'; reflexivity | rewrite wrap16_mod', szwrap32_mod16; reflexivity
                          | rewrite wrap16_mod', wrap32_mod, mod_pow2_mod_pow2 by lia; reflexivity ].
Local Ltac vrange := first [ apply pb_range | lia | apply Z.mod_pos_bound; lia ].
(* [comment removed for export] *)
Local Ltac rbm := first [ assumption | apply szwrap16_mod; assumption | apply szwrap16_mod; lia ].

(* [comment removed for export] *)
Local Ltac st_flush vnorm :=
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); st_eq;
  [ vnorm; f_equal;
    [ f_equal; [lia | apply byte0_eq; unfold sb_nb; eapply nb_eqm2; [lia | rbm | vnorm; vcongr]]
    | lia
    | apply byte1_eq2; unfold sb_nb; eapply nb_eqm2; [lia | rbm | vnorm; vcongr] ]
  | lia
  | first [reflexivity | vnorm; apply srl_eq'; [vrange | vwrap | lia]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia] ].
(* [comment removed for export] *)
Local Ltac rb_flush r HR vnorm :=
  unfold RBr; let A := fresh "A" in symex_reg HR r as A; rewrite A, u_zw, mod_pow2_mod_pow2 by lia;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_buf;
  vnorm; apply srl_eq'; [vrange | vwrap | lia].
Local Ltac bv_flush r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia.
(* [comment removed for export] *)
Local Ltac st_keep vnorm :=
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); st_eq;
  [ reflexivity
  | reflexivity
  | first [reflexivity | vnorm; unfold sb_nb; eapply nb_eqm2; [lia | rbm | vnorm; vcongr]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); lia] ].
Local Ltac rb_keep r HR vnorm :=
  unfold RBr; let A := fresh "A" in symex_reg HR r as A; rewrite A, u_zw, mod_pow2_mod_pow2 by lia;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_buf;
  vnorm; unfold sb_nb; eapply nb_eqm2; [lia | rbm | vnorm; vcongr].
Local Ltac bv_keep r HR vnorm :=
  let A := fresh "A" in symex_reg HR r as A; rewrite A; f_equal;
  rewrite send_bits_keep_eq by (unfold Buf_size; lia); rewrite upd4_bi_valid;
  vnorm; repeat (rewrite (szwrap_small 32) by lia); lia.
Local Ltac pure_fin HP := first [exact HP | apply PURE_send; [exact HP | lia | unfold sb_room, Buf_size; intros; lia]].

(* [comment removed for export] *)
Local Ltac site_fin Hms HR Hfr HB HRC HP HAG MS MP tst tregs :=
  lazymatch type of Hms with
  | msteps _ _ (mkst ?R _ ?M _) =>
      br_fwd HB M;
      lazymatch goal with
      | HB2 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|]; clear Hms;
          split; [ split; [eapply BR_eqst; [exact HB2|]; clear HB2; tst
                        | split; [ apply (trees_rod_clear_wr R6p _ _ HRC); wr_tower MS MP
                                 | split; [pure_fin HP | ag_tower HAG] ] ]
                 | tregs ]
      end
  end.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Definition dc_idx (d1 : Z) : Z := if d1 <? 256 then d1 else 256 + d1 / 2 ^ 7.

Lemma d_code_idx : forall d1, 0 <= d1 -> d_code d1 = arr_get dist_code_a (dc_idx d1).
Proof using .
  intros d1 Hd. unfold d_code, dc_idx. destruct (d1 <? 256); [reflexivity|].
  rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.
Lemma dc_idx_range : forall d1, 0 <= d1 < 32768 -> 0 <= dc_idx d1 < 512.
Proof using .
  intros d1 Hd. unfold dc_idx. destruct (Z.ltb_spec d1 256); [lia|].
  split; [apply Z.add_nonneg_nonneg; [lia | apply Z.div_pos; lia]|].
  assert (d1 / 2 ^ 7 < 256) by (apply Z.div_lt_upper_bound; lia). lia.
Qed.

Lemma dd_blk : forall regs m s sx d1,
  0 <= sx /\ sx + 3 < 2 ^ 31 -> 0 <= d1 < 32768 ->
  KREGS regs -> getr regs 14 = zw sx -> RBr 29%bv regs s -> getr regs 30 = zw (ds_bi_valid s) ->
  getr regs 28 = zw (d1 + 1) -> 0 <= ds_bi_valid s <= 16 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_compress_block + 0x26c)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_compress_block + 0x280)) : word) m s6p_rom)
    /\ (KREGS R /\ getr R 14 = zw sx /\ RBr 29%bv R s /\ getr R 30 = zw (ds_bi_valid s)
        /\ getr R 8 = zw (dc_idx d1) /\ getr R 31 = zw d1
        /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r)).
Proof using HDT HLBr HLT HLb HPBL Hsn Hsp.
  ltac2:(KReplay.run1z (kr_t_CompressBlk6_3p ()) [] "#,}8p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p'2g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8O1O1O1pB1!td%3ng005TS1@Q1@g0062S1Ag006MS1Bg006iS1Cf1O2S1Dg007GS1Eg007cS1Ff1g008@S1GQ11!tg+HO2g008^S1IQ1G!u%/JQ!sP&!s%+!s?&KO1S1LO1S1MO1S1NO2S1OO2O2Q1AQ1DQ1Ef1!sr'!s%;!ur$PO1S1QO1S1R!u^%!s$%S1SO1S1TO2S1U!tm$9;S1Vp,1Sp,2spp,2LTp,2DTf6O5g00:SS1W!v\%:mS1Xf7g00<4S1YQ15!tX'!u+$ZO1S1[g00<WS1\g00=3S1]!sL$[O2dO3!t=$=VS1^f4O1O3g00>`S1_Q!sr,1Q1Z!tu%`Q1\Q!se&`!se$S1af8f6O3Q!t_$Q1Xf9Q!tU0!vV$bO1S1c!sd-c!tK&Q1^g00@6S1df7!v+$!sp-:!sp1!tS&e!sm-e!sm,Q1Ff6!sQ$3O1O2!sp%AQ1BQ1CQ1df9O1O2!s5$!s2$!sP$!zY$f!x8+!tF'<!tF1!{]$gO1S1hQ1\O3S1i!t@$p,1S!t5+!sb71!se$!y^,j!s,%k!sl&l!u-'p,1S!yV@!zL%!tV$m!sj%nO1S1o!y[/O1S1pO2O1S1q!tb>mO1S1r!tP&s!u>&2LT!u?@2Q1jO1S1tO1S1u!sc&v!sc'D!scA!xo$w!s[&x!uj&fO1S1y!s\>!uc$z!s\&{!s\&!}U2!s%8!}Y$|!v81!v>'}O1S1~O1S20!tI>jO1S21!tI%22!tI,2!x@'!w^2!s>/!s8%7!tM7!tW-23O1S24!tR;f!tJ&5!|-'AXS26Q1IQ!#4R%;O1O2S27!te'gO1S28!{]%S29!zQA8O1S2:O1S2;!t6&<!v}0P!tq%=O1S2>!sq>KO1S2?!si&@!si,7O1S2AO1S2B!~'/!sa+J!sY&C!sY%26p,2sp!{f-t!tO%DO1S2EO2S2FO1S2GO3O2!s$3g00B5S2HQ1>!s%$Ag00BOS2Ig00CXS2Jg00DeS2Kp,2fxf>!tR$<!|z11!xE1!x?12!vL$L!x+1M!x=3N!uI&Of=g00ElS2PO5Q!tD'0!tD4!yN-!ss5Q!ss&Rf=Q2PO5!wI&!#8]70O5S2S!wi00!w-'[!sn&TO2S2UQ1^f;!}^+!#8,'`!sK&Vf0f<!x[2!sp+c!sK&WO2S2X!xV$df<!t~$!sX:G!y}&Y!s`&ZO2S2[!{3%G=S2\f:!se?!vn']O2S2^Q1^!sU$3Q16Q15O1S2_Q1Wg00H_S2`g00I?S2af0g00JLS2b!y-$KdS2cO3S2d!t/,2f!|F$eQ1Xf@f1O2O3!#?P$i201rpB1120!yw1i211RpB0121O2f5!sq,>Q!#8T>?Q!#8+$q!s>5!#6r>?Q!#6T??Q!#6>$y!s>5{O2Q!#5'3?Q22O2Q!#3o3?Q25O2Q!#3/3?Q!~i$!~T4?Q!~>$!~-1?Q!}x$!}N9!se0@!v'$S2f!v-$S2g!sD3sO2S2h!v4/S2i!sK3vO2S2j!v:/S2k!sK3xO2S2l!v@$S2m!sD3{O2S2n!vF$S2o!sD222O2S2p!vL$S2q!sD35O2S2r!vR$S2s!sD3<O2S2t!vX$S2u!sD3@O2S2v!v^$S2w!sA0CO2S2x!vd$S2yO2S2zO2S2!tx$|O2S2}O2S2~O2S30O2S31O2S32Q!#5H,Q2IQ2J!#3s'BQ2OfAQ!#4/12R!s:&!xH%!#39-!~y%?!~y-!~k$@!xr/!~S+@!}l3!~3$Q2\f>!s@4!}n$>!s;$2_Q!}=+!}4%D!}4/!}/7!}&+0!vN,B!|d:C!|dAC!|dAC!|d:C!|d:C!|d:C!|d:C!|d:C!|d7C!|d=!sc0D!uiAD!uiAD!ui:D!ui:D!ui:D!ui:D!ui:D!ui7D!ui;!{L>FQ2OfE!{L6E!{L@C!{L3D!to/!{L+D!{L<B!{L9B!{L:H!{LWF!xIAG!xIAG!xI:G!xI:G!xI:G!xI:G!xI:G!xI7G!xI<!sa/H!uHAH!uH:H!uH:H!uH:H!uH:H!uH:H!uH7H!uH9!zi>JQ2OfI!zi6I!zi@G!zi3H!tm/!zi+H!zi<F!zi9F!zi:L!ziWJ!x$AK!x$:K!x$:K!x$:K!x$:K!x$:K!x$7K!x$:!s_/L!u#:L!u#:L!u#:L!u#:L!u#:L!u#7L!u#7!z#>NQ2OfM!z#6M!z#@K!z#3LO!z#7L!z#<J!z#9J!z#:P!z#WN!w_:O!w_:O!w_:O!w_:O!w_:O!w_7O!w_8!s]/P!te:P!te:P!te:P!te:P!te7P!te5!yD>RQ2OfQ!yD6Q!yD@O!yD3P!yD8P!yD<N!yD9N!yD:T!yDWR!wE:S!wE:S!wE:S!wE:S!wE7S!wE6!s[/T!tK:T!tK:T!tK:T!tK7T!tK3!xh>VQ2OfU!xh6U!xh@S!xh3T!xh8T!xh<R!xh9R!xh:X!xhWV!w':W!w':W!w':W!w'7W!w'4!sY/X!t1:X!t1:X!t17X!t11!x4>ZQ2OfY!x46Y!x4@W!x43X!x48X!x4<V!x49V!x4:\!x4WZ!vi:[!vi:[!vi7[!vi2!sW/\!so:\!so7\!so/!wX>^Q2Of]!wX6]!wX@[!wX3\!wX8\!wX<Z!wX9Z!wX:`!wXW^!vO:_!vO7_!vO0!sU/`!sU7`!sU,!v|>bQ2Ofa!v|6a!v|@_!v|3`!v|8`!v|<^!v|9^!v|:d!v|Wb!v57c!v5,p,3HLbg00LDp,!#s5$p,1pp,3PBLO4!tj$!#u@%p,1SO2S33!s5$!sQ$g00MLO2S34!#mX,|O1S35O2S36O2O2S37!sl/g00NZS38p,1pO1O2S39!sv%Q!s:'!tJ&2S3:Q36O2S3;O2S3<!#kI$OmQ1BQ34!sU+O2!s7$:!tm%!y+$g00PGS3=p,1F!#uZ,2L!sT$2Y!w:%!sF41!#q64!#u]%S3!#\r$1!t=%J!sgA1Q!sU02AO3!sR'!uZ2!#=e'S3?O2S3@!zd>gQ2Off!zd6f!zd@d!zd3e!zd8e!zd<c!zd9c!zd:i!zdN37Q3@!vh$<Q3?!ur>kQ2Ofj!ur6j!ur@h!ur3i!ur8i!ur<g!ur9g!ur:m!urO<Q3?p,3Hsp!t,$BQ2Ep,2spO2S3AQ1B!#ti$!{g%BO2!}_$TQ!}C,2LTO2S3C!}D'2LT!#t'61Q2:!zK+!{3&DO2!t#&E!t#%D!t#0D!t#$F!t#+D!t#/b!sk'G!sk+!$-u$QVQ1XfpQ1aO2S3IO1Q!~Q-RbS3JQ1<Q3IO2S3KO2Q1EQ3KQ27O!#vj$SLQ1=Q1^Q!sN%1XfqQ2VO2S3LO2O1Q3Lg00ShQ3LO1O4!#4z+q!t?&M!sb,3M!$'&$g00U4fn!u3$QO1S3N!t8$UVS3OQ1EfnQ3N!#3D%Nfn!sB$V:S3P!s?&O3Q3Pfo!sK%2`Q!s[%p!s[/p!#=L?wQ2Ofv!zt6v!zt@t!zt3u!zt8u!zt:`Q1@f2fsQ1FQ3Ng00VWS3Qfs!#7H%2?O2S3RO2O2n010!s#$20000!{O7s!{O:y!{OL1Q1EfqQ!wA&W4S3Sg00WUS3Tg00XcS3UQ2Jfug00YoS3Vfvg00[9S3W!$6S$[VS3XQ1@p,1SQ!s0$!#6B'!s5&1C!s/%g00\6S3Yp,2ds!sD,dft!s3'!|2%!s1'DT!sg2fr!s-&s!sw+][S3Z!sw2!sT&Q2F!t^'!zo'v!zo$O2!sP3!{h$_=S3[Q1@O1O3O3S3\O3!s$=g00_]S3]!s0$`jS3^p,3lfcp,3ldlp,3d!s2$ddlg00b@S3_!yL$5S3`g00ceS3aO4S3bO3S3cg00doS3dg00f=S3eg00f]S3fg00gOS3gg00h]S3hg00ikS3iQ!s%~!s%<g00jJS3!$45$3kO1S3lO1S3mO1S3nO1S3oO1S3pO1S3qO1S3rO1S3sO1S3tO1S3uO1S3vO1S3wO1S3xO1S3yO1S3zO1S3{O1S3|O1S3}O1S3~O1S40O1S41O1S42O1S43O1S44O1S45O1S46O1S47O1S48O1S49O1S4:O1S4;O1S4<O1S4=O1S4>O1S4?O1S4@O1S4AO1S4BO1S4Cg00jiS4DQ1!$8F%1O2S4EQ4DQ2!sa$FO4S4GQ3[Q3TO1g00l7S4HQ1JQ35!#5v$1CQ1JO2S4I!$8z%!s?-36O2!}6+000!sH&!sV%Jg00l_S4Kg00m;S4L!s|%f1O3pB0000i222Ha!}\$2Q4JQ4K!t0'!s}/!sC$H!#C^&!uu$MO2Q!t]+!s4$!tv&IQ1J!s7$S4N!th2!t-%!tS%4M!tS,!tM6!sb0!tM-N!tE/!s4$!tE&O!t:>1N!t:@!sb0122Q1\i236__sat1pB2123i24!s6%2!s6$4i25!s6%3!s6$5i26!s6%4!s6$6i27!s6%5!s6$7i28!s6%6!s6$8S4O!tN$@Q3[g00m_S4P!xi$nKS4QQ!s3'kS4RQ1@f!yH$Sg00oIS4TQ1@!sE$ogS4Ug010KS4V!s;&116S4Wg011US4XQ4Xg0125S4Yg012US4ZQ!sQ&Q4WQ!sG$Q!sB$39S4[Q1@g013dS4\Q1@Q13O2S4]g014GS4^g014nS4_!u+$NO2S4`O4g015QS4aO7g0161S4bQ4XO1Q!t79Q!t2'6SS4cQ1@Q4]Q!sx%!|''2O3S4dQ4^!s>&2=O2S4eO4Q4aO7O8g0176!t&,YO2S4fg017Xf0f2g018JS4gQ2`Q3eO2S4hQ1WQ2`g018df0f2O2Q3eO3dg019P!#7;$f1O3O4S4ii294__ff!wj$9i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x1!yi$<!sr$Ef0!#>U%EQ1F!$H@%!uM$S4j!uB$!z#-<f0ftf2O2S4ki2=7__arith!t'$=i2>;liafast_de!tO%>Q1Eg019oS4lQ3bQ4EO2Q!s1&FO2O2eQ!#<4%!s9$GO4eg01;9S4mQ3TQ3cO2O6g01;ZS4n!sN+3XQ3TQ!#4/+O3S4oO4eQ!sJ+VfvQ3W!xf$!#<qHQ!#<lmQ!#<gO1a!#<g$!#<D?Q3]O3Q3`Q3aO4Q4o!{,$<gS4p!vE$!va$vQ3Vfw!umeu!umK!ue&ft!umUw!#?V'!umG!#?%;Q3_fuO1O5S4q!v9$S4rO3S4sQ4of0O4!y#&vQ4rQ!y8/!vI~!vIv!y8N!u}+t!y;'>;S4u!#K:+xQ1iO2S4v!$<R:x!$9M$4w!$9M$4x!sD3sO2S4y!$9M/4z!sK3vO2S4{!$9M/4|!sK3xO2S4}!$9M$4~!sD3{O2S50!$9M$51!sD222O2S5!#iI$S5!u8325O2S54Q!$K$+!$Jt1!s%~!s%F}!#R30!s$/S55!sC=!s$QS56O1S57O3S58!v?3<O2S59!$<H$5:!sD3@O2S5;Q2BO3S5<!sD3CO2S5=Q2GO3S5>!sD3TO2S5?Q1^!}O$3S5@!sH3VO2S5A!#RR+5AO2S5B!sT%C!sT3WO2S5D!#PG%v!uQ$3S5E!yD3!$F`$e!$F`$5FO2S5G!s[$Fft!#=@,!sc$HQ4KO2S5IO2S5JO2S5!s5$LO2S5MO2S5NO2S5OO2S5PO2S5QO2S5RO2S5SO2S5!uX$UO2fiQ4uQ4xQ5Ufe!s1$zQ5Tfa!s1$|Q5Sf]!s1$~Q5RfYQ4uQ51Q5QfU!s1$3Q5PfQ!s1$8Q5OfM!s1$:Q5NfI!s1$<Q5MfE!s1$>Q5LfD!s1$@Q5Kfp!s1$CQ5Jf6!s1$EQ5Ifn!s1$HQ4KfmQ1\O4!s$?!v^,!~i$Q4lQ3Vfx!#5idv!#5iJ!#5a%fu!#5iK5B!#8}evO1O5S5V!#5~$5WQ3hQ4:O1S5X!$]u,!v8%w!v8&5WQ3gQ5XQ4DQ!#fy%5Y!sT4y!sT-hQ4?O1S5Z!sL4{!sL1@O1S5[!sL4}!sL,4D!$Zv$5\!sL350!sL1~O1S5]!sL42!sL023O1S5^!sL44!sL0!#3B$_!sL49!sL-F!sD4;!t81AO1S5`!sL4=!ux0!#SR-4BO1S5aO1S5bO1S5cO1S5dO1S5e!sl4?!sl0!s[%f!sL4A!t:3!su%gO1S5h!sT4D!wb1>O1S5i!sL4G!u\-E!sD&4K!#\30!s$3S5jeQ5jeg01>VS5kQ5WfxQ3Xg01?dS5l!#K&$@DS5mO2S5ng01ARS5o!{]$mQ1hQ5XO4Q3XQ5nQ!s=,kQ5Y!s=6rQ5Z!s=6uQ5[!s=6wQ5\!s=6zQ5]!s=521Q5^!sT6fQ5_!sT6;Q4F!s=6?Q5`!sk6JQ5e!s=6[Q5f!s=6`Q5h!s=6cQ5i!s=6eQ4EO4Q3[Q5nO1!#3L>O3S5pO3eQ5k!#5j~!#5jh!#DU'x!#DUN!#5U'qfxQ5pO3Q4uQ1AQ33Q1Ep!$jVB!s%~!s%@SO1S5r!#A+BsO1S5t!sLA!s$CS5uO1S5vO2S5wO2S5!#G+$AQ39Q1E!xi,!sH%yO2S5!#G%$!$p$'CO2S5{!#[1%!sM%|O2S5}!sM0!yB+O2S5~!t%$!yT+1GQ5tO1S60O2S61O2S62!t21dfw!s`$63!t6$!s5$Q2;O2S64O2S65!u''C!xD$2LT!tX%66O2S6!#zy&3F!sD%D!sD'8O2S69!sD&!u:+3NO2S6:O2S6;!tU/fuO2S6<Q1EfuQ1TO2S6=O2S6>!sK0!t#$?Q1Efv!yq$1Q12Q!#Fj&S6@O2S6AO2S6B!v>1Z!v>,6C!v>$Z!v>/sO1S6DO2S6EO2S6F!u'31cO2S6GO2S6H!t#02FO2S6IQ1EQ2F!un&JO2S6K!tN1!|l'y!#F5$6LO2S6MO2S6NQ1EQ6M!|7&5u!u?%OO2S6PO2S6Q!tZ4GQ1RO1S6RO2S6SO2S6T!sJ65rO1S6UO2S6!t@$W!t_/g01B2S6!~X%jQ3]Q1CO4S6YO2S6Z!t`$YQ!tS%[O2S6\!uD0!s^&iQ3jO1!sc,]O2S6^!sc$]!sc&_O2S6`!sc7k!s^,aO2S6b!s^$a!s^&!w5$d!s^7l!s^,eO2S6f!s^$e!s^&gO2S6h!s^7m!s^,iO2S6j!s^$i!s^&kO2S6l!s^7n!s^,mO2S6n!s^$m!s^&oO2S6p!#I}$6qO2S6rO2S6sO2S6tO2S6!{;$!y+$wO2S6xO2S6yO2S6zO2S6{O2S6|O2S6}O2S6~O2S70O2S71O2S72O2S73O2S74O2S75O2Q4uQ33Q5wQ4OQ4Kp-0!tr$[Q4PO1Q!#dl%Q4SQ!#dX%Q4U!#c{9BNS!#b&-!#c--!#cE=!#c7&CO2S77g01C2S78Q4]!#c&%S79g01CYS7:!sk7f3O6S7;O7Q!#dZ&79O8Q4fQ4i!#bW$!#bK$!#bB$!#b:$i2?4__p!#bH$?S7<!uk&!wn'f0O2f1O2Q1D!#b>-!s+$?S7=f!#m+$!$-_;!s+%n!#7_37>!#}r&7?p,1SfCO!#ig$=!#bn%!wH`Q!wC:7;!wFB!#g`07>O2O3Q78g01D=S7@!wj-JO2S7AQ10Q1|O1O3S7B!#gp&!wF,!t;A]!#hZ+5vO2S7C!xV+D!w~C!wv'E!wv+f1!wP%f0Q!v{+O2!%0l$!t,%F!x07Gf0Q33!wI7O4Q4uQ5zQ75!|#$9Q5y!w]%Q7<Q!xi$3;!#<R'f?!x/>!#Bu$4Pg01D`g01ELS7H!#Gr$F5S7I!sG$kO2Q!s<$Q!s7&!#5W$O2!s6'jO2O3O3g01F^O2!y+'O3!y-'g01GJS7J!si$J!t,%GhS7K!wH$f2Q!#oY$2O2O4f1Q!s>&O4!yc[!};94O6!y{K!#or$jO2S7L!y~$Q!y[8U!#3OT77Q4^Q7L!st&!~o,DO8!~qE@4__x!$&?$@!z#'M!x9,1Af2!z&'!~z$!z%+Q1Cf!z3&2!z3$!#v7-!z6-@!z<'Nf0Q39!$9a$!ya-p,4HPBLO5!zN6}Q7!s/%{Q5|g01HFS7O!te$Bg01I4!s1,iO3S7P!#9T$7QQ4gg01JNg01K4O2S7RO4S7SQ4uQ62Q73!sz$~Q61!{J2!#Cs/4NO2!s5,p,4HLBr!#4h~!#4hK]!x_$!wf$!#4E%:O1O3!#4B]60O2!#us'!#4<F!#49/Ef0!vL$!#41&60!#tP0!xp%f0Q5~!voBO4S7T!wm$5Q72!s/$3Q64!wm3BQ1dfyO1Q1fO2!s2&fo!wb~!wbO78!#9-&f!vs,!wZV2;!wZRS7U!#8p0f0Q!%=J&Ef!#KM$!#8e6Vf!$'u'!vh$!vq<!}L%67Q71Q4uQ3CQ66!#8t2!#LC$!$>]$!#=}~!#=}Y3D!#=}%!#6}7!#<zJ!#<w6!$@U'O2Q!#<m6f0Q3C!v;<O4S7W!v|$9Q70!v|$FQ68!v|3Hp,2D!sg$D!v|~!v|]G!v||G!v|EF!v;<O4S7X!v|$;Q6~!#9H%6:Q7QQ!#8i$Y!sC$>Q6}!s/$<Q6=!#8i3fwQ1TO2fwfu!#8T~!#8TP!#3p%T!#31'S7ZO7S7[!w<,Z!#3DJ\!#7{3!s~$2S7]Q1U!#3@6^!#3@&fwO2S7_!v:5!#39%BQ6|!s/$?Q6A!#<c41FfxQ1HO2Q1OO2fxfv!{C~!{C[1H!{C$!#<i2M!#<i/S7`!#<lU@!#88Sa!wr1!|3%!v`+O2S7b!#<z%@!#8C8c!x%+x!w8'S7d!x%6FQ6{!s/$CQ6E!x%7!#[F-!tO'!s:,p,3Hsn!x=q!w%WD!#@oX!ve+D!#@a96C!ubAO4S7e!v^$HQ6z!#4%&G!#4%+f!sC$KQ6y!s/$IQ6J!{Uy!#W4E2EO2S7gQ!#W/-Q!#Vd/!#KPB78g01KZ!wE&7gO3S7h!#E0XQ1BQ2E!#W;+!#a[$6f1!tu&i!wX:3!$WR$!$Ws$!#DB~!#DBP!#V2S7hQ4^Q!#V#'!#<&Vf0!#Nn,7i!#Ne0!vR0A!vR<O4S7j!zY$QQ6x!s/$NQ6P!#MP5!#eo&{!#o]%S7kQ27O2!s@/!$8q$S7lf:!#Ma~!#MaZ<!#M\`O!#7nSm!#<b3!$\q$!#3|%O!#7c8n!#I$'7kO2Q!vl5!#7b%TQ6w!#3y&S!#3y&!s@$WQ6v!s@'V!s@0\Q6u!s/$ZQ6[Q!#Su&Q7PQ6YO4!sN,`Q6t!s/$^Q6_!sN1]!sN/dQ6s!s/$bQ6c!sN1a!sN/hQ6r!s/$fQ6g!sN1e!sN/lQ6q!s/$jQ6k!sN1i!sN/pQ4K!s/$nQ6o!sN1m!sN'!$0`4S7oO4!s$=!#lg1L=S7pQ3Vfy!#z/dw!#z/J!#z#%fv!#z/K6M!$0sewO1O5S7!$?s%7rQ4:O2S7s!#3c%sQ5v!zw%!#lg,7pQ7rQ4;O2S7t!sO&t!sO><O2S7u!sO&u!sO>=O2S7v!sO&v!#We$!sO8>O2S7w!sO&w!#SZ$!sO8?O2S7x!sO&x!tI>@O2S7y!sO&y!sO>AO2S7z!sO&z!$fB$!sO8BO2S7{!sO&{!#HC%!sO65aO2S7|!sO&|!#De$!sO8bO2S7}!sO&}!#A3$!sO8cO2S7~!sO&~Q1c!sO;dO2S80!sO%80!ul=5gO2S81!sO&!#4p$!sO83iQ5gO1S82O2S83!sW&3Q6R!sW=82O1S84O2S8!$\h%85Q6U!sW>4O1S86O2S87!sW&7!ta@86O1S88O2S89!sW&9!sWA8O1S8:O2S8;!sW&;!sWA:O1S8<O2S8=!sW&=!sWA<O1S8>O2S8?!sW&?!sWA>O1S8@O2S8A!sW&A!sW'!$5&B!s$1S8BeQ8Beg01MGS8C!t/$XQ5lg01NVS8DQ1!t5$EQ5oQ!s4$Q4:Q5vO4S8FQ3XQ!s@0;!s@&G!s@4<!s@&H!s@4=Q60O4S8I!s@4>Q2;O4S8J!s@4?!st&K!s@4@!s@&L!s@4AQ3NO4S8M!s@4BQ1TO4S8N!s@35aQ6@O4S8O!s@4bQ6DO4S8P!s@4cQ1cO4S8Q!s@4d!tj&R!s@4gQ6OO4S8S!s@382Q6RO4S8T!s@44Q6UO4S8U!s@46!st&V!s@48!s@&W!s@4:!s@&X!s@4<!s@&Y!s@4>!s@&Z!s@4@!s@&[Q3[Q8EO1S8!#:;?!s$3S8]O2eQ8C!#<g~!#<gh!$-&,!$7pM!#<R&8^Q8]!$$8$1!#}<+!#==AyO1Q3jf0O7S8_!~]&_!#9s%S8`i2A1xpB112!#3A$!s~Q!#wL$!t'%a!t'&a!#7$%S8b!s~%S8c!t%Vk!s|%d!s|&d!s|+e!s|'f!s|Vl!s|%g!s|&g!s|+h!s|'i!s|Vm!s|%j!s|&j!s|+k!s|'l!s|Vn!s|%m!s|&mQ1`!s|%n!s|'o!s|Vo!s|%p!s|&p!#=z%S8q!s|'r!s|Vp!s|%!#D'%8sQ21!s|%t!s|'u!s|Vq!s|%!#C^%8!$9M'1!%}^$1O1S8w!t6%!{&&S8y!t6Vr!t6%!#Bz%8zQ1[!s|%{!s|'|!s|Vs!s|%!#BU%8}!$;[+!s%82DO!$@468~!tY$9!#OX$AS91!$5%$9!s<$3O2S94O2S95O2S96O2S97O2S98O2S99O2S9:O2!$%E$O5S9;!tl&f0O2Q8`epB012AQ4uQ8cQ9:!sO%PSS9<!uU%f0O2S9=Q8b!sQ/fQ99Q1@Q!sL%dl!sL%>Q8e!sL/iQ98!sL+d!sr'?Q8h!sL/lQ97!sL,!sr'@Q8k!sL/oQ96!tk%R1S9Af0O1Q8n!sH/rQ95!sH%SUS9B!sH%q!sH/uQ94!sH%U7S9C!sH%t!sH/yQ93!sH%V[S9D!sH%x!sH/|Q9!vl&X?S9E!sH%{!sH-!we$!sH%YcS9F!sH$90!sH'!$ZQ:!yu2g01[ES9GQ3Vf{!#:pdy!#:pJw!s-&x!#:pK7l!#PYeyO!z[$H!#;,$9I!#:O$3S9J!|J%9J!#:O%!#:G89GQ9I!#:',3S9!%7$%9K!#71%!s_@k!sZ%L!sZ&L!sZGl!sZ%!%#H%9M!sZGm!sZ%!$w/%9N!sZGn!sZ%O!sZ&O!#8S%!sZ@o!sZ%P!sZ&P!#81%!sZ@p!sZ%Q!sZ&Q!#7g%!sZ@q!sZ%R!sZ&RQ!#73$!sZ@r!sZ%S!sZ&S!#6i%!sZ@s!sZ%T!sZ&TQ!#5j$!sZ&!#L1:S9UeQ9Ueg01\PS9VQ3Vfz!|Zex!|ZKv!|b1!#DLNz!#dE&9W!|lfx!|l%X!|l&!#Hi33jQ3N!$YD$!s=0!$Jb%6U!sB6k!s=9l!s=9m!s=9nQ1`!s=6oQ1c!s=6pQ21!s=6qQ8w!s=6rQ1[!s=6sQ8~O4Q!#K#:S9ZO2eQ!yC~!yCw!#JiM!xt+[Q9ZO2Q1\g01]_S9\Q2Jfz!|}$[!#U#$^nS9]Q2`O2O1S9^O4eQ!sL'!#:4~!#:4hk!v+I!#9h&_Q9^O4g01`:S9`p,2fxQ2Jg01aLS9aQ4BQ3X!%13$Q3[Q2`O1O3S9bQ3[Q1?Q5!&J8$9cQ5pQ8]Q9^f|!v7_z!v7K!v/&fy!v7L!yL+|!#qJ&9d!vIBS9eQ3]!#3jAz!#3j$fQ3aQ2NQ2Of{Q2Pg01bbS9gQ4DQ2QO1S9hQ3XQ5mQ3h!$WG%!s4+!$I#%1S9i!s<&5e!sE-lO1S9j!s7-mO1S9k!sQ']!s/'^!s/'`!s/&4C!s[-rO1S9l!sI'X!s/'Z!s/'[!s/'Y!s/'f!s/'\!s/'_!t#'F!t#-{O1S9m!s7-|O1S9n!s7-}O1S9o!s7-~O1S9p!s7,40O1S9q!s7-!v+$r!s7-!}@$s!s7-3O1S9t!s7-4O1S9u!s7-5O1S9v!u%'E!u;'!wN'5!w3'4C!~W$m!$jU&S9w!y'?!s$AS9xQ3[g01d1S9yO1Q86Q!#70$!#a='!#a+'!#`s'!#`b'!#`Q'!#`@'!#`/'!#_v'!#_e'!#_T'!#_C'!#_2'!#^y'!#^h'!#^W'!#^F'!#^5'!#]|'!#]k'!#]Z'!#]I'8[!s/&!#<%-6O!#<%=O!#<%8O!#<%8O!#<%8!s=7n!s=9o!s=9p!s=9q!s=9r!s=9s!s=9t!s=9u!s=9v!s=9w!s=9x!s=9y!s=9z!s=9{!s=9|!s=9}!s=9~!s=840!s=9!xh942!s=93!s=94!s=95!s=96!s=97!s=98!s=99!s=%!#eUP!s$cS9zQ3[Q9]O1!#?b$Q9]Q9]!#?]${!sA2!s%&mQ1@O2Q8DO2Q5m!sQ%|O9S9}Q4oQ4g!#@P$e=S9~Q4Q!%D-$2S:0Q5oQ!s9,Q!sU$O4S:1O2Q1WQ:0g01fLS:2Q2JQ!#>7%eQ9bQ9cg01gSS:3Q2N!#=}$g01heS:4Q1@Q9eO2Q9^O5Q!%ED&8Q:1O3dQ4hg01iES:5Q16f0O1Q16f1O!%:J'6f2O1f1f0O!%o#$@Q3Jf3!%IG$Jf3!%\w$S:6!$'|$!sI,!$4r$!s/$0O2!sc&6f3O1!sA$!%]R%S:7Q:6!sB&4O1!t$$!sB&g01icf2!tJ%f0n20!%^n&12!s-%0i2B2b!$Zj$Bi2C2b!$fi$Ci2D1n!s1$DS:8Q!uR4:7pB112B!s+$C!s+$DS:9f0Q1<Q2OQ1^Q2NO1S::Q4gQ1@Q2N!wG%1!#@0&2O!$2E'::O2O3dO4i2E1HpB212ES:;f4f3!u4&L!%c'-g01jGS:<Q3Vf}!#E{d{!#BjJ!#Bb%fzQ!#BjS}!#I8HS:=!#OUF{O1O5S:>!#FY$:?g01kRS:@Q9}O1S:A!z%%AQ2_Q1WQ2`Q!&Z^$1l\S:Bg01mjQ5pg01o8O2S:CQ:A!tj$2cO3S:D!%/G%2eQ1Xp+01@!%dY4!wK$20AS:EQ2Jf|Q:?Q9}O4!%ge1}Q2Of|!%ge2!%0E$:?g021KS:F!u+&GO2O1g022SS:HQ:?f|g023`S:I!sG&JO3!%hD%!#UT$!z\$1!%i61!y+%~!y+e|!y+K!x|&f{!y+U~!%Lml|!y%%K!y%&LQ!xt0!xC5A!#3}&M!xF2Q!xA%}Q:L!xA7~Q2Of}!wN$S:N!xD5LQ!x7%Q:HQ:Lf}Q!w}:!%n3<!z1$Q2Of~!t4&O!%n90~!%n9?|!%7L'!%n9%}!%7[-!%n9'!%HJ$!s@/[Q1^!|g$!s;/^!s;,!%mY3p+01B!vd'P!vd/!#];0!ze'f0!za/!wJ$!zde~!zdK!#Qd%f}!zdT!tx%!zgl~O1O5!zd&Q!zdCC!v~'R!zd8!yA%:Q!zg6!u+&O!yd&!y_$S!zm5Q!zm/Q!sv&!zp3!w{0B!w{d!t4$!w~K!wv&f~!w~XB!w~l!u'&!x%+TQ:Af1!x%51X!#@`$S:U!tR&D!s5%V!#983!x2,AQ:T!x2:B!x2&!&e7$S:W!x2+1!x2'T!x2/T!sv&!x21!#3t@D!t2&C!%{/4!s=,!#3w9!t=$!#3z1!u-$!#3}6!s?%!#4$6!v}'!#4'2!s>,!#4-7F!&'5M!{$+D!{$hB!{$J!u8$!s1,A!{-XD!{-pB!{-+Q:Af3!{'86!zt%X!tO&G!s5%Y!{'>D!v}&E!v}hC!v}NA!s1,B!v}XE!v}pC!#3,,Z!~5:E!}%&D!~5&[!}++!%Q7&:Z!~5/Z!sS%!~53!w~57!wo%\!uP&H!s5%]!w~>E!w~&F!w~hD!w~NB!s1,C!w~XF!w~pD!w~-^!w~:F!w~&!&lx$S:_!w~+5!w~'^!w~/^!sS%!w~0!#73@H!t0&G!#738G!#73BE!#735F!#73:F!#73;D!#739D!#73<J!z&%`!#76I!zw29!sd%aQ!sg3!zk0H!zk&I!zkhG!zkNE!s1,F!zkXI!zkpG!zk-b!zk:I!ya&H!zk&c!yd+8!zk'b!zk/b!sS%!zk1!wD/I!wD&J!wDhH!wDNF!s1,G!wDXJ!wDpH!wD-d!wD:J!wD&!&q@$S:e!wD+!%at&:d!wD/!v2$I!wD/!#3/@L!t-&K!#3/8K!#3/BI!#3/5J!#3/:J!#3/;H!#3/9H!#3/<N!#C<N!z:'K!z:&L!z:hJ!z:NH!s1,I!z:XL!z:pJ!#CD+!z79M!y/&L!z7&f!y2+<!z7&!vh%M!vhhK!vhNI!s1,J!vhXM!vhpK!}|-g!}A/g!v]%!}A0!w+3N!w+&!&uV$S:h!w++=Q1^!#~J$:i!sH,O3S:jf!&9|$!~+'!s[3!wa+N!wahL!waNJ!s1,K!waXN!wapL!wa-kQ9h!wa+k!zx&[Q9y!#3h$!wf:O!wf&N!wf&l!w1+>Q!w^%!s@%!#46&ef0O1Q:jQ:8Q!#l6'RQ:i!#l-&Q!#l-2R!#l-+i!#l-%!#l%&m!#@f&Y!sP$Q!'Uk&<!sm$dO3Q:iO3S:ng024iS:oQ1=Q:iQ1=!u?5Q!u?&P!u?&p!u?+@!#7[$!s?%O3i2F1b!yv$Ff1Q2Rf0O6!su5P!su&O!su&q!su+?!#90%!s@%O3g025GS:r!#9z=R!ss&!&w}$S:s!#9}3Q!#9}BO!#9}5P!#9}:!'Od$:t!#:$7N!#:$9N!#:$<T!#EK$u!#:'Df@Q4u!}m'!wI-!u]&P!u]-!'L{8@O5S:v!tm,!'B@$TO2S:w!tw/S:x!v+,!}F$OO3S:y!s`3WO2S:z!v9,O!#=8$S:{!sP3ZO2S:|!t2&M!sK%}!sK3]O2S:~!sK0;0!vS01XfB!vM$;1!v\&S!#=^4S;2O2S;3O2S;4O2S;5O2S;6O2S;7O2f0Q4uQ:vQ;7Q!&6L-@!&6L$;8Q!&6L+S;9!yJ$gQ3!sy$:Q!|4%!tI%Q!'LO%=!sk%f0!s`-!{i%S;;p+01BQ;8f8Q1!}}$2`Q2aQ1iQ3X!uQ$Z!s/']Q3[Q2_!tF%<O3S;=!xm&6!xe$gQ32!tN3l!tN2q!tH,>f}Q2ff8Q1l!tE-lQ!s|2iQ31!s|3s!uL5!&8m%!t''?fyQ2hf8Q1s!t'-s!t'3kQ30!t'3v!t'6D!t'0@fuQ2jf8Q1v!t'-v!t'3mQ2~!t'3x!t'2y!s|,AfqQ2lf8Q1x!s|-x!s|3oQ2}!s|3{!s|120!s|,BfmQ2nf8Q1{!s|-{!s|3qQ2|!s|2!'^v$!s|-4!s|,CfiQ2pf8Q22!s|,22!s|3sQ2{!s|35!s|29!s|,DfeQ2rf8Q25!s|-5!s|3uQ2z!s|3<!s|2>!s|,EfaQ2tf8Q2<!s|-<!s|3wQ2y!s|3@!s|2B!s|,Ff]Q2vf8Q2@!s|-@!s|/!ss2C!ss2G!ss,Gf\Q2xf8Q2C!ss-C!ss-!$[27:veQ4uQ:xQ;!t<4T!{+4!#9=&!tC'Hp!#Ma$wf8Q2T!tF-T!v92:yQ;5!t-3VO2S;I!t1'@g025a!#>#$f0O2!&u=&fO2O2S;Jg026AS;Kp!#:=%!tS&p+01H!#6Z%!sw$Lf8Q2V!tZ-V!vo0y!uf%{Q;4!t^3W!uf1:t!t2/GQ:zf8Q2W!t$-W!u\3}Q;3g027aS;MQ1=Q:|!#ED/Q!#EDgO!#EDMM!s1,N!#EDQ;I!#E:jO!#E:+;Ng028?S;OQ9xQ2Z!vZ$1!#;T+f<Q2ZO1S;PQ4g!wS$!#;n'2S;QO6Q:!#4h'!#=a&Q;H!sS0N!sS%R!#;=&!sN+!#>;,eS;SQ1XfA!#=L$;Tf0O6i2G1ApB212GQ4uQ;0Q;2Q!x7&~!x7&;NQ!u2&]!u27]O1S;UQ!tx$;0!tx7!tF+]O2S;Vf0O!&]G$G!#>B$f:f1g029IS;Wf1Q;=Q2bQ4hf0O5O2i2H2Hr!zR$H!s+$0!~-3i2I3Hms!sx$I!#GK$i2J4__rc!s4$J!s]$Ii2K4Hinv!s4$Kf1f0O2n211100001012!$6|%!sF$Ei2L3Hf!tF%L!sSEM2H!'dZ$M!sRC!s+$1!sL'0!sL-12A000i2N1e!u-$Ni2O4Hsok!s4$Oi2P3Hfb!s3$Pi2Q3Hv!s3%Qi2R5Hpin!uy%Ri2S4Hsc0!s4$Si2T3Hs!v$%Ti2U2CD!tQ$U!$9#$BQ3Nfq!$zs%BQ1JQ3QfrQ3RO2S;XO2S;YQ1EQ;X!&,s$;Zg02:Z!sH$!'o6$Q4K!%Ce3!%qT%!%Cj+!%K'A!%T12K!#Ab$[!%Kx&!%BX9Q!&/\%RO2f!ud%=i2V7!&]v%!s7$VS;\!%FX%1!%E]V!%DY@`!%Mo/S;]!%E9Gg02;FS;^Q1@Q;[Q7A!%_H$!sn+!%EABQ1@!w~&0O2S;_Q1Bg02;iS;`!w\%!%Mw$!#G`,<Q4!y[%!%D|&5g02<F!x4%3NQ!vB'!%H|\[!%H'N!uq+4`!%Hm+!%TsO]!%Gu$!ug%!$nY'!ue+!s+$?!%X_'tO2ftf!%nX25!$rT$;YQ;ZO2Q3SQ3TQ4sQ3dQ2cQ3fQ4EQ4FO4S;a!$E+&!y`_!y3JQ4e!x{$d!x{N!xq$Q2=Q4j!u~1f0fuf3O2!un/Q1BQ4lQ4rQ4F!&ff$4r!&GJ$!&ff'vQ4rQ;aO4eQ!&fa$4s!#>+$!&`7+!&f\$!v8,O3S;b!&`J-4tQ;bO4Q!&d'-wQ5WO3Q;b!&a,,wQ5WQ!sa/wQ5q!sa&!#O',y!#O'%cQ!&^Q9y!&^Q$;d!&^Q$;e!sD3sO2S;f!#Lb-S;g!sK3vO2S;h!#L&-S;i!sK3xO2S;j!&^Q$;k!sD3{O2S;l!&^Q$;!'q>0y!&^Q$;n!&^Q$;o!sD35O2S;pQ57O3S;q!sD3<O2S;r!&[V$;s!sD3@O2S;t!&[V$;u!sD3CO2S;v!&[V$;w!sD3TO2S;xQ1^fv!uj%!#Ug,6LQ1^Q6!#Td%z!sa3WO2S;{!#V$$fw!#U}%;!&a}0yQ5FO2S;}!sM$Ffu!&[31;~!%&1$<0O2S<1O2S<2O2S<3O2S<4O2S<5O2S<6O2S<7O2S<8O2S<9O2S<:O2S<;O2S<<O2fjQ4uQ;eQ<<ff!s1$gQ<;fb!s1$iQ<:f^!s1$kQ<9fZ!s1$mQ<8fV!s1$oQ<7fR!s1$qQ<6fN!s1$sQ<5fJ!s1$uQ<4fF!s1$wQ<3!&[>$;yQ<2fq!s1$zQ<1f7!s1$|Q<0fo!s1$~Q4Kfn!&[3M!{K$Q4lQ7rQ!&X?4;d!sD-!&X/3!{H$!sD'!&X#3!{A$!sD'!&Ww3;j!sD-!&Wo3;l!sD-!&Wg3;n!sD-!&W_3;p!sD-!&WW3;r!sD,!&WW4;t!sb-!&WO3;v!sD-!&W#3!{:$!sD'!&Vw3!{@%!sD&!&Vg3;{!sD-!&V_3;}!u&-!&V_K<=eQ<=eQ5kQ7rfyQ!&Qy'8^!s4&Q4uQ!&L7$!&Ks$!&KR$!&Js4xO!|5$>Q!&Js$x!&Js&<?O2S<@!s[$7!s+$9!s+$!&J,&!&IV'TO2S<AO2S<!&ID&7_!%uj$6@O2S<CO2S<D!sY$F!s+$H!s+$!&HI09WO2S<EQ1EQ9WQ6OO2S<FO2S<GQ6xO2S<HO2S<IO2S<JO2S<!~C$LO2S<MO2S<NO2S<!s[$PO2S<QO2S<RO2S<S!&Bm3!%bv'!&>p%DO!%bK5Q7EQ!&:r-!sK2O!&:r&<SQ!&:rE@!t19MQ!&4g9@!&4g@<RQ!&3w'<QQ!&/<$<@Q<P!s/$>Q<?!%eY2B!$t;&!&/<&zO1f!%ix7Q7UQ!&'}0z!&'}&!sZ6!%_7%7Q<OQ!&$3'<NQ!%|A'<MQ!%|0$<BQ<L!s;$?Q<!%x64fx!%|0$!%x-9Q7\Q7^Q!%t46<DQ<KQ4uQ7_Q<C!%hJ41Ffy!%y7,yfw!t/9aQ!%uO,y!sP7!uc&FQ<JQ!%qo'<IQ!%q^'<HQ!%j-$!zt$!s/$EQ<F!tb59d!%it1|!%+U&<Tf;!tn9mQ!%fZ,9dO2Q!sR5O4Q!%c'LQ7pQ9Y!%`:$<UO2Q1EQ<U!%Z^99Y!%`:$<V!sO&V!sO><O2S<W!sO&W!sO>=O2S<X!sO&X!%`:99Y!%`:$<Y!sO&Y!%`:99Y!%`:$<Z!sO&Z!tI>@O2S<[!sO&[!sO>AO2S<\!sO&\!%`:99Y!%`:$<]!sO&]!%`:99Y!%`:$<^!sO&^!%`:99Y!%`:$<!%Nh%<_!%`:99Y!%`:$<`!sO&`!%`:99Y!%`:$<!%N]%<a!ul=5gO2S<b!sO&bQ!%\C89YQ8!zs$c!sO&c!%`299YQ84O2S<!%O&%<d!%`&99YQ86O2S<e!sO&e!tI>8O2S<f!sO&f!sO>!{H$!%OO%<g!sO>!zw$h!sO&h!sO>!zN$i!sO&i!sO>!y}$!%Ot%<jQ!%_RX<keQ<keQ8C!sz$!%X2&9[!%U[UzO!%U['<l!tf&l!%U[&<mpB!%<l6!syF!%UV,<n!s~&n!%R\&<o!s~%S<p!t%V!%UV$<q!s|&q!s|+r!s|'s!s|V!%UV$<!%n:%<t!s|+u!s|'v!s|V!%UV$<!%mm%<w!s|+!%QL&<y!s|V!%UV$<!%QL%<z!%UV&<!%QL&<|!s|V!%UV$<!%QL%<}!%UV&<~!s|&=0!s|V!%UV$=!%lV%=1!%UV&=!%C+%S=3!s|V!%UV$=4!s|&4!%E7%S=5!s|'6!s|V!%UD$=!%lo%=7!%UD&=8!s|'9!s|V!%UD$=:!s|&:!%E{%S=;!s|'<!#Q\$==O2S=>O2S=?O2S=@O2S=AO2S=BO2S=CO2S=DO2S=EO2Q1@Q!%Tb$z!%Tb%<m!%P{,<pQ=E!sJ$=Q<o!s?/sQ=D!s?$>Q<r!s?/vQ=C!s?$?Q<u!s?/yQ=B!s?$@Q<!%RQ-<|Q=!v'$!%S|%<!%RL-=0Q=@!sC$!%Sw$<~!sC/3Q=?!sC$!%Sr$=2!sC/6Q=>!sC$!%Sm$=5!sC/9Q==!sC$!%Sh$=8!sC/<!#_&%!%Sc%=;!%ScQQ!%S^$|!$kgd!%=?}<T!%@PHf!#s&$=F!%S:&=G!z@&G!%S:B=F!%S:/=H!s_&H!%QNB=F!%S:&=I!sZ&I!sZG!%S:$=!%U'%=J!sZG!%S:$=!%T~%=K!sZG!%S:$=!%T~%=L!%S:B=F!%S:&=!%T~%=M!%S:B=F!%S:&=!%T~%=N!%S:B=F!%S:&=!%T~%=O!%S:B=F!%S:&=!%T~%=P!%S:B=F!%S:&=!%T~%=Q!%S:I=ReQ=ReQ9VQ9IQ!%L|'9_!%JM&!%Iz%{Q=FQ!%J3-{!|a/9e!z\0!sO$Q!%G~+Q!%Gy-2c!%Gy,=SQ!%Gl-}Q:=Q3]Q:>!%E-+|Q2PQ9gQ!%Dy9!%Dl4!%Dd'!%D\F3gg02=2Q4C!'gp$=TQ4DQ3NO1O2!sm'!%Dnr!%Df'!%D^'!%DV'!%DN'!%DF'!%D>'!%D6'!%D-'!%C~'!%Cv'=TQ!%CM_=U!$Eb&Q86Q!%7N,!%7>,9|O9S=VQ;bQ4gQ!%6a3!s@$O4S=WO!%6a%Q!%6\1!xb%!%6W,Q!%6R$:=!%6R4=W!%6R$Q!%2^<!%+S~!%+Sv!%TkM!%+/&=XQ:@Q=VO1S=Y!%2,7Q:BQ:CQ=Y!t&$2cO3S=ZQ!%+=<=XQ=V!$Su'!%+%5=XQ:F!tA&[O!$Kv%=Xf}Q:I!s=&\O!%18Jp!$s<$!wfc}!wfK!w^&!%%]&!$ObQ@!%%Ul}!$1K+=]Q!x&0=ZQ!%,>0!we,~Q=]!we0O!we5]Q!w]-]f~Q!wU:!$_\5!%%p/!$Ig$@!$LF>!u<$!#ID$!%0T%~!#iP-!%0T'~!$_<7!'w]$Q3Qf|Q!'wM$!sK2^!%1_+!$Ho$!%+M0!#:N0!yz'f!%0M,:T!vx4!t%&eQ!%$7D!w-/W!w-4:T!w--!%#u&!w14!{O0C!$9vgA!{RK!%+y%p!$}/+!{URC!$X9oA!{X-^Q=Y!%,+,!w^+!%+{'Ef!%?26!wg,BQ=^!wg/!$TZ,C!$TZ%B!wO$!w~+!%+u&=^!|-/^!ss&!w~1!|%7[!|%4D!$UIBB!|+2!tl$!|/7!s?%!|2@!yv%!|5<!w#'!$UV3!%$Y2!|C<:<Q:ZQ=Y!%%^,!w],XQ!$|IA:!wT0!$x},!$}}'!w=/!$x}&!w=3!tE3!$}t&I!x|BF!|o&G!|ohE!|oJp!$}f+!x}%!|rWG!|rpE!|r-_!|-:G!|-&F!|-1!$}n&=_!|-/!s|$F!wo1!|+7c!|+4H!|+CF!|+6G!|+;G!|+EE!|+AE!|+7!wJ%Kf1O2S=!$}gM!za,aQ=!$}^>IQ:d!|$0!$ut+!$z:'d!|$/!$ut%!w71!sx/J!{R&K!{RhI!{RNG!s1,H!{RXK!{RpI!{R-a!{R:K!{R&J!{R1!$z7&=a!{R/a!sP%!wA-!{P7f!{P4L!{PCJ!{P6K!{P;K!{PEI!{PAI!{P=O!$z0VLQ:g!{&0!$r++!$vg&:k!{&/!$nz%!vg0!s`%!$n[+=!$n[1S=b!$s;2!sS/!t5%!{`%O!{`hM!{`NK!s1,L!{`XO!{`pM!{`-c!$s;,=c!vp%!$s;9!$oi,!$ry&!$oi&!y#%!$ry$=bQ:mQ:n!$SD%!$qd-!$o^,!$qJ%!$o]&!x$$!$qE3!$mW,?!$mW2!$p~?S!}n&R!}n1!}$'R!}$CP!}$6Q!}$;QO1O1S=d!}'AO!$Q?$=eO2S=fO1S=g!}48O!}4=U!}4I!$q9/!w8-!$sp5!$pw-!$pm'!tP$S=h!uv,!zx$PO3S=!$Dp,:zQ:tO3S=j!s:-|!um3N!um&k!#3u$S=l!sT-~!$Zr-S=m!um0;1Q!$sw2S=nO2S=oO2S=pO2S=qO2S=rO2S=s!$pD,=sQ4uQ;9Q!$os1R!$os$!$oW$C!$oWF5FQ;<O3O3S=t!w'&!$oO9R!$oO$;>f~!$o97!sf2!$o93R!$o9$;?fz!$nt7!sf2!$nt3R!$nt$;@fv!$nW7!sf2!$nW3R!$nW$;Afr!$nA7!sf2!$nA3!+qd%;Bfn!$n'7!sf2!$n'3R!$n'$;Cfj!$mm7!sf2!$mm3R!$mm$;Dff!$mW7!sf2!$mW3R!$mW$;Efb!$mA7!sf2!$mA3R!$mA$;Ff^!$m'7!sf-!s]2CO2Q;Gf]!$lm7!s],!#t<7!$lm%=hQ=r!s~3!$lm7!$k@,S=up+01J!$lm7!ue1=iQ=q!t-3VO2S=v!t1'@Q;JQ!$lL$QO!$lL/IQ!$lB6!t/-=i!u;%jQ=p!t33!$lB1=d!t$/H!$lB7!u12lQ=oQ!$l=7R!#>FgP!#>FMN!s1,O!#>FQ=v!#><jP!#><,wQ;OQ=U!$l8-Q1FQ=k!#x?$1S=xQ!$l:'=x!vs$!#88'=xO3!$jA'!s]$e!$e0$=yO1S=z!z<1!#8d/P!#EX,!x>%g02>!'TD$!st%^Q=yQ=f!tI$@Q1=!#8U$Q1^O2!$]QH!';DH`O3g02>]!s9'`Q4]!$`W'!$cBE!yW$!'CL$NO2!uZ%!%|4$pB!$]M$!uh&Q!uh%1!$Ad/8!vk&=zQ=gO3eQ!$o/$!sD$G!z|$mQ=n!$o&2!w|,!$o&0NO1Q;UQ;RO6Q=m!w`+p!$sz%=uQ!$pu-O!$G|$W!sK1!#>@,eQ!$oE8Q;Wf1Q=t!$o@-!v0$!$o:9!sf$!$o3%!s+$!$o'%!s+$K!$mzGL!sLH!$nnc!tl$N!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$Ti2W2Hq!s2$W!s|$Uf0O1n200212F!s}%2!t-$!s'$i2X2b!t,%X!s+$F!+cR=sQ2Ofr!#F74!s:&!#F49fp!#F11fq!#F-6fq!#P,82\fo!s@4^Q1^!s=$!+bw6u!#OqJei2Y3P!|P&Yi2Z3U!s3&Zi2[4HDT'!s4$[i2\4HL!s4&\i2]4Hsp!s4%]i2^2_!yw%^i2_4HPB'!s4$_!x=7!xc/i2`3HS!sS%`!sS=i2a3HL!t<%ai2b2P!u7%bi2c2P7!s2$c!se+0!t:;d3P1!sS%d!$vhDe3P16!s3$e!sSEf2P!sR%f!sREg2P5!s2$g!sREh3P1!sS%h!viEi3P1!v6%i!sSEj3P1!&1\$j!sSEk3P1!#8Y$k!u&El3P1!s3%l!x@?m3Hb!${j$mi2n3P28!s3$ni2o3P3!sg%oi2p3HRB!s3$pi2q3P14!s3$qi2r2HK!s2$ri2s3Hd!uD%si2t3Hsx!s3$ti2u2!s?&ui2v2!s>&vi2w1s!s1$wi2x1m!s1$xi2y4reg!s?%yo").
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma dcode_site : forall regs m0 m s sx idx d1,
  CI m0 m s -> 0 <= idx < 512 -> 0 <= sx /\ sx + 3 < 2 ^ 31 -> 0 <= d1 < 32768 ->
  let dc := arr_get dist_code_a idx in
  let extra := arr_get extra_dbits_a dc in
  sb_room PBL s (arr_get ddl dc) -> 0 <= arr_get ddl dc <= 15 ->
  KREGS regs -> getr regs 14 = zw sx -> RBr 29%bv regs s -> getr regs 30 = zw (ds_bi_valid s) ->
  getr regs 8 = zw idx -> getr regs 31 = zw d1 ->
  let s2 := send_bits s (arr_get dfc dc) (arr_get ddl dc) in
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_compress_block + 0x280)) : word) m s6p_rom)
           (mkst R (if extra =? 0 then ((waddr! (AddrP.f_compress_block + 0x60)) : word) else ((waddr! (AddrP.f_compress_block + 0x318)) : word)) m' s6p_rom)
    /\ CI m0 m' s2
    /\ (KREGS R /\ getr R 14 = zw sx /\ RBr 29%bv R s2 /\ getr R 28 = zw (ds_bi_valid s2)
        /\ getr R 8 = zw (dc * 4) /\ getr R 31 = zw d1
        /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r)).
Proof using HDT HLBr HLT HLb HPBL HT Hsn Hsp.
  intros regs m0 m s sx idx d1 (HB & HRC & HP & HAG) Hidx Hsx Hd1. cbv zeta. intros Hroom Vdl HK P14 HRB P30 P8 P31.
  open_br HB HRC HP.
  destruct HK as (P10 & P13 & P11 & P12 & P15 & P5 & P6 & P16 & P17 & P7 & P2).
  pose proof (dist_code_bound idx) as Hdc.
  assert (Edl : pb ddl (arr_get dist_code_a idx) = arr_get ddl (arr_get dist_code_a idx)) by (apply pb_small; lia).
  pose proof (extra_dbits_zero_iff (arr_get dist_code_a idx) Hdc) as Hz.
  pose proof (u64_range (getr regs 29)) as U29. unfold RBr in HRB.
  assert (P29 : getr regs 29 = zw (bv_unsigned (getr regs 29))) by (symmetry; apply zw_u).
  unfold sb_room, Buf_size in Hroom.
  destruct (Z.ltb_spec (16 - arr_get ddl (arr_get dist_code_a idx)) (ds_bi_valid s)) as [CF|CF];
    [specialize (Hroom ltac:(unfold Buf_size; lia))|];
    destruct (arr_get extra_dbits_a (arr_get dist_code_a idx) =? 0);
    [ assert (Hc : arr_get dist_code_a idx < 4) by (symmetry in Hz; apply Z.ltb_lt in Hz; lia)
    | assert (Hc : 4 <= arr_get dist_code_a idx) by (symmetry in Hz; apply Z.ltb_ge in Hz; lia)
    | assert (Hc : arr_get dist_code_a idx < 4) by (symmetry in Hz; apply Z.ltb_lt in Hz; lia)
    | assert (Hc : 4 <= arr_get dist_code_a idx) by (symmetry in Hz; apply Z.ltb_ge in Hz; lia) ];
    clear Hz.
  - (* [comment removed for export] *)
    run 80%nat [false; true]
        [RVal (EApp1 6 (EVar 46)); RVal (EApp1 4 (EApp1 6 (EVar 46))); RVal (EApp1 3 (EApp1 6 (EVar 46)));
         RVal (EVar 34); RVal (EVar 33); RVal (EVar 36)]
        (KP ++ [(14, EVar 41); (29, EVar 45); (30, EVar 36); (8, EVar 46); (31, EVar 40)])
        [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; 0; d1; sx; sn; 0; SP; bv_unsigned (getr regs 29); idx; 0] (ds_pending_buf s).
    site_fin Hms HR Hfr HB HRC HP HAG MS MP ltac:(st_flush nf)
      ltac:(split; [kregs HR Hfr|]; split; [reg1 HR Hfr|]; split; [rb_flush (29%bv : reg) HR nf|];
            split; [bv_flush (28%bv : reg) HR nf |]; regs_of HR Hfr).
  - (* [comment removed for export] *)
    run 80%nat [false; false]
        [RVal (EApp1 6 (EVar 46)); RVal (EApp1 4 (EApp1 6 (EVar 46))); RVal (EApp1 3 (EApp1 6 (EVar 46)));
         RVal (EVar 34); RVal (EVar 33); RVal (EVar 36)]
        (KP ++ [(14, EVar 41); (29, EVar 45); (30, EVar 36); (8, EVar 46); (31, EVar 40)])
        [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; 0; d1; sx; sn; 0; SP; bv_unsigned (getr regs 29); idx; 0] (ds_pending_buf s).
    site_fin Hms HR Hfr HB HRC HP HAG MS MP ltac:(st_flush nf)
      ltac:(split; [kregs HR Hfr|]; split; [reg1 HR Hfr|]; split; [rb_flush (29%bv : reg) HR nf|];
            split; [bv_flush (28%bv : reg) HR nf |]; regs_of HR Hfr).
  - (* [comment removed for export] *)
    run 80%nat [true; true]
        [RVal (EApp1 6 (EVar 46)); RVal (EApp1 4 (EApp1 6 (EVar 46))); RVal (EApp1 3 (EApp1 6 (EVar 46)))]
        (KP ++ [(14, EVar 41); (29, EVar 45); (30, EVar 36); (8, EVar 46); (31, EVar 40)])
        [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; 0; d1; sx; sn; 0; SP; bv_unsigned (getr regs 29); idx; 0] (ds_pending_buf s).
    site_fin Hms HR Hfr HB HRC HP HAG MS MP ltac:(st_keep nf)
      ltac:(split; [kregs HR Hfr|]; split; [reg1 HR Hfr|]; split; [rb_keep (29%bv : reg) HR nf|];
            split; [bv_keep (28%bv : reg) HR nf |]; regs_of HR Hfr).
  - (* [comment removed for export] *)
    run 80%nat [true; false]
        [RVal (EApp1 6 (EVar 46)); RVal (EApp1 4 (EApp1 6 (EVar 46))); RVal (EApp1 3 (EApp1 6 (EVar 46)))]
        (KP ++ [(14, EVar 41); (29, EVar 45); (30, EVar 36); (8, EVar 46); (31, EVar 40)])
        [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; 0; d1; sx; sn; 0; SP; bv_unsigned (getr regs 29); idx; 0] (ds_pending_buf s).
    site_fin Hms HR Hfr HB HRC HP HAG MS MP ltac:(st_keep nf)
      ltac:(split; [kregs HR Hfr|]; split; [reg1 HR Hfr|]; split; [rb_keep (29%bv : reg) HR nf|];
            split; [bv_keep (28%bv : reg) HR nf |]; regs_of HR Hfr).
Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma dextra_site : forall regs m0 m s sx dc d1,
  CI m0 m s -> 0 <= dc < 30 -> 0 <= sx /\ sx + 3 < 2 ^ 31 -> 0 <= d1 < 32768 ->
  let extra := arr_get extra_dbits_a dc in
  extra <> 0 -> sb_room PBL s extra ->
  KREGS regs -> getr regs 14 = zw sx -> RBr 29%bv regs s -> getr regs 28 = zw (ds_bi_valid s) ->
  getr regs 8 = zw (dc * 4) -> getr regs 31 = zw d1 ->
  let s2 := send_bits s (wrap32 (d1 - arr_get base_dist_a dc)) extra in
  exists R m',
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_compress_block + 0x318)) : word) m s6p_rom) (mkst R ((waddr! (AddrP.f_compress_block + 0x60)) : word) m' s6p_rom)
    /\ CI m0 m' s2
    /\ (KREGS R /\ getr R 14 = zw sx /\ getr R 28 = zw (ds_bi_valid s2)
        /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r)).
Proof using HDT HLBr HLT HLb HPBL HT Hsn Hsp.
  intros regs m0 m s sx dc d1 (HB & HRC & HP & HAG) Hdc Hsx Hd1. cbv zeta. intros Hxz Hroom HK P14 HRB P28 P8 P31.
  open_br HB HRC HP.
  destruct HK as (P10 & P13 & P11 & P12 & P15 & P5 & P6 & P16 & P17 & P7 & P2).
  pose proof (extra_dbits_bound dc) as Hxd. pose proof (base_dist_bound dc) as Hbd.
  pose proof (u64_range (getr regs 29)) as U29. unfold RBr in HRB.
  assert (P29 : getr regs 29 = zw (bv_unsigned (getr regs 29))) by (symmetry; apply zw_u).
  assert (P8' : getr regs 8 = zw (dc * 2 ^ 2)) by (rewrite P8; f_equal; lia).
  unfold sb_room, Buf_size in Hroom.
  destruct (Z.ltb_spec (16 - arr_get extra_dbits_a dc) (ds_bi_valid s)) as [CF|CF];
    [specialize (Hroom ltac:(unfold Buf_size; lia))|].
  - run 80%nat [false] [RVal (EApp1 10 (EVar 43)); RVal (EApp1 9 (EVar 43)); RVal (EVar 34); RVal (EVar 33); RVal (EVar 36)]
        (KP ++ [(14, EVar 41); (29, EVar 45); (28, EVar 36); (8, EShl (EVar 43) 2); (31, EVar 40)])
        [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; 0; d1; sx; sn; dc; SP; bv_unsigned (getr regs 29); 0; 0] (ds_pending_buf s).
    site_fin Hms HR Hfr HB HRC HP HAG MS MP ltac:(st_flush nf)
      ltac:(split; [kregs HR Hfr|]; split; [reg1 HR Hfr|]; split; [bv_flush (28%bv : reg) HR nf | fr_weak Hfr]).
  - run 80%nat [true] [RVal (EApp1 10 (EVar 43)); RVal (EApp1 9 (EVar 43))]
        (KP ++ [(14, EVar 41); (29, EVar 45); (28, EVar 36); (8, EShl (EVar 43) 2); (31, EVar 40)])
        [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; 0; d1; sx; sn; dc; SP; bv_unsigned (getr regs 29); 0; 0] (ds_pending_buf s).
    site_fin Hms HR Hfr HB HRC HP HAG MS MP ltac:(st_keep nf)
      ltac:(split; [kregs HR Hfr|]; split; [reg1 HR Hfr|]; split; [bv_keep (28%bv : reg) HR nf | fr_weak Hfr]).
Qed.

End Walk.
End FXG.
