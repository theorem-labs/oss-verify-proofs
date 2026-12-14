                                                  
(* [comment removed for export] *)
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
  RomRead TreesRod BitsLib TrSmallModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab CompressModel.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.D6U Require Import Segs6u DS6u TreesRod6u Callee6u TreesApi6u CompressBlk6u_1.

Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_CompressBlk6u_3 () := KReplay.lz_vm "#$4fC4ELinuxProcessSemantics5Riscv7Prelude5bvmapK47Corelib7Numbers7BinNums1N02!sD=8positive01!sKG!spH3I45stdpp9bitvector;definitions2bv00I!sn+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state!tQ/!vQ4Z!to45Logic3and00C56Stdlib6ZArith6BinInt1Z2le!wN>Z01!s`>t!sB<3add!s}@2!sa=powC!vfV4D17b3D6U?CompressBlk6u_15KREGS!v:82eq00C8!w{VPropExec4getrK!yRD!zg-!tM-4True01C!se@4BvWfC9!trU2E1:SymEx2Expr2z!vtq3RBrC!{Us;ds_bi_valid!y7=sub!x<:x00I!x<V6CatSim6msteps00!vG`6Segs6u8s6u_segs!yuamkst!t]g7s6u_romC<!xrm33FXG4Walk6dc_idx!#5w;4bool00!{+Z9!{+%Tac6reg_in!~}qCLOBIK!u1A2!u1Z7BitsLib3BRH!siZ8DSLayout8dsl_SIZE!soc=p_pending_buf!|Y9or!wu\6MemRel;sub_frange!{ja9u64_!sn$!#6#@;bv_unsignedC!uK76eq_sym!#6Jd4zw_u!#4N;8ltb_spec!{u<8BoolSpec!#=-=3ltb!sC=div!zp,5Lists7ListDef6Forall02I!x,Z!u^%8sidecond!xv]!so'c_denot!~\d3mkEC!vr;3app!}{=list02!#:Ns>ds_lit_bufsize!#;Vwsym_next!uSB1!#6[dNoVals!#>dpcbF!w<x!#4o,!yneF0'K!|;j1K!#Lo?5Instr;branch_!sX$5K!#4>dexpr01!sok3!sok2!zr<3nat!sEC1!#=&A!w1U6C4!#6O%9micromega9SatDivModCZ_mod_nonneg!s,&!#7$;6modulo!sF<>pow_pos!sn&I!#Iu<!#8Q<:pow!sf+!u/4:ZM!s1';!s_%!wp$!#Q]=!#3/$0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4ki!}B%!t|D4K!t|L!su77EnvRing5PE!{W&!stB3Op205!spE!{c>!ur$!sF=!#W3&2!t3E3!t}I3!wm<8B!v;&C!z^@CZ!sT$Checker_sound!#Ro72eq01!srA=!sr0C!zl<4find!#S=eed!y\F5!sJF3!#C7B1!#BF`9scs!#BGi=!t`%_of_rev!wp83and!#?Ze7pins_ok!~H=prod00I!#:0i0K!t7A1C!wk:3nth!|_E7K!zz@!#7N/!#32D5Psatz06!sOK2!tLN!#4{6!#86+3!sD@!vC-7Classes?Relation!s6&;reflexivity!sTEBPreOrder_R!s]&e!#;[;;le_preorder!yL<:comparison!xa>!sL/!#6+E4!#3Tevv!|Ad8vb_goals!ut<3nat!#][X!#HE2;LmatchModel8wb!#T4%!t#sp!t#n8TreesTabAlength_code_bound!t,p?dist!t'{Aextra_lbits!t,wbase_!v>&!u4|d!u4z?!u4$!wE$!t'%!}Ld3vf!#:hd8f!}M&!sperg!~?&!#>N_6region!#eLe;symex!#C=$!#UtrC!#T#`9sym!#ur%1!#sv?3!vkbsentry!#?o[!t}5!#_<a3run!xGe!uK$!t_%!#_?;6!#3/$!#yp=N00!#ep@5bv_eq!uga7regs_ok!sla6s_reg!}Ze7changed!soesr_pins!uMa5sr_id!v9binv!v~d4s_pc!sia9mem!#L6_!v2+_log!#lw78eq_ind_r!#Q;9x01!#c;s9!#zy$buf!ta<tra!xwc6sr_ge!#Ohd:!#vg$_su!#nC<Bdiv_le_lower!#<z$!#GkD5!#o:<mul!t:Bt_upp!t:+!uZY!#Oy3:C3!#4j$7tactics<f_equal_help!#XpH1".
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
Variables (LT DT : Z) (lfc ldl dfc ddl : arr).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation LB := (ds_lit_bufsize ds).
Local Abbreviation sn := (ds_sym_next ds).
Local Abbreviation SP := (sp - 96).
Local Abbreviation BRm := (BR6u F mem0 S p PBL).

Hypothesis HH : CBHu F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl.

Let Hret : ret_ok ra := cbh_ret _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLb : BRH F S p PBL := cbh_L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hcf : call_frame F mem S PB PBL sp 96 := cbh_fr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HBR0 : BRm mem ds := cbh_br _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRC0 : trees_rod_clear6u mem := cbh_rod _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hok : compress_block_ok PBL ds lfc ldl dfc ddl := cbh_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HT := cbh_T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLT : 0 <= LT /\ LT + 1144 <= 2 ^ 63 := cbh_LT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HDT : 0 <= DT /\ DT + 120 <= 2 ^ 63 := cbh_DT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsn : 0 <= sn /\ sn + 3 < 2 ^ 31 := cbh_sn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLBr : 0 <= LB < 2 ^ 32 := cbh_LB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HPBL : 0 < PBL := cbh_PBL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HS8 : S mod 8 = 0 := cbh_al _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HPB0 : 0 < PB := cbh_pb0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HLT0 : 0 < LT /\ LT mod 2 = 0 := cbh_lt0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let HDT0 : 0 < DT /\ DT mod 2 = 0 := cbh_dt0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hlfc15 : forall i, 0 <= i < 286 -> 0 <= arr_get lfc i < 2 ^ 15 := cbh_lfc15 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hdfc15 : forall i, 0 <= i < 30 -> 0 <= arr_get dfc i < 2 ^ 15 := cbh_dfc15 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH.
Let Hsp : 96 <= sp <= 2 ^ 63 := proj1 Hcf.

(* [comment removed for export] *)
Local Abbreviation PURE := (CompressBlk6u_1.PURE PBL ds).
Local Abbreviation GI := (CompressBlk6u_1.GI S p PBL).
Local Abbreviation CI := (CompressBlk6u_1.CI F mem0 S p PBL ds).
Local Abbreviation KREGS := (CompressBlk6u_1.KREGS S sp LT DT).
Local Abbreviation cbF := (CompressBlk6u_1.cbF lfc ldl dfc ddl).
Local Abbreviation PURE_send := (CompressBlk6u_1.PURE_send F mem0 mem S p PBL ds ra sp LT DT lfc ldl dfc ddl HH).


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac nf := cbn [CompressBlk6u_1.cbF].

(* [comment removed for export] *)
Local Ltac umod1 := first [ rewrite zmod64_neg by lia; lia | rewrite Z.mod_small by lia; lia ].
Local Ltac umod := first [ umod1 | match goal with Hc : _ \/ _ = _ |- _ => destruct Hc; umod1 end
                         | match goal with Hc : _ < _ \/ _ |- _ => destruct Hc; umod1 end ].

(* [comment removed for export] *)
Local Ltac zc :=
  change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *;
  repeat (rewrite (szwrap_small 32) by lia);
  rewrite ?srlw_not_zero by lia; rewrite ?srlw_not_zero_mod by lia;
  first [ lazymatch goal with
          | |- _ mod _ = 0 => keep_mod_facts; Z.to_euclidean_division_equations; lia
          end
        | zcond_close
        | umod ].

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
            | nf; zc
            | intros; nf; tab_range ].

(* [comment removed for export] *)
Local Ltac run fuel dirs rds pins pv A :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex s6u_segs cbC fuel dirs rdv pinsv vbv NoRegions pv NoVals (cbF A) F0' (mkst regs pc m s6u_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_dbg fuel dirs rds pins pv :=
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in VB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6u_rom] =>
    symex_dbg s6u_segs cbC fuel dirs rdv pinsv vbv NoRegions pv (mkst regs pc m s6u_rom)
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
  let Tlc := fresh "Tlc" in let Tdc := fresh "Tdc" in let Txl := fresh "Txl" in let Tbl := fresh "Tbl" in
  let Txd := fresh "Txd" in let Tbd := fresh "Tbd" in
  pose proof (length_code_cells R6u _ _ trod_ok6u HRC) as Tlc; pose proof (dist_code_cells R6u _ _ trod_ok6u HRC) as Tdc;
  pose proof (extra_lbits_cells R6u _ _ trod_ok6u HRC) as Txl; pose proof (base_length_cells R6u _ _ trod_ok6u HRC) as Tbl;
  pose proof (extra_dbits_cells R6u _ _ trod_ok6u HRC) as Txd; pose proof (base_dist_cells R6u _ _ trod_ok6u HRC) as Tbd;
  cbn [tr_length_code tr_dist_code tr_extra_lbits tr_base_length tr_extra_dbits tr_base_dist R6u] in Tlc, Tdc, Txl, Tbl, Txd, Tbd.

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
  | first [reflexivity | vnorm; apply srl_eq64'; [vrange | vwrap | lia]]
  | first [reflexivity | vnorm; repeat (rewrite (szwrap_small 32) by lia); unfold Buf_size; lia] ].
(* [comment removed for export] *)
Local Ltac rb_flush r HR vnorm :=
  unfold RBr; let A := fresh "A" in symex_reg HR r as A; rewrite A, u_zw, mod_pow2_mod_pow2 by lia;
  rewrite send_bits_flush_eq by (unfold Buf_size; lia); rewrite upd4_bi_buf;
  vnorm; apply srl_eq64'; [vrange | vwrap | lia].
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
                        | split; [ apply (trees_rod_clear_wr R6u _ _ HRC); wr_tower MS MP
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
  intros d1 Hd. clear -d1 Hd. unfold d_code, dc_idx. destruct (d1 <? 256); [reflexivity|].
  rewrite Z.shiftr_div_pow2 by lia. reflexivity.
Qed.
Lemma dc_idx_range : forall d1, 0 <= d1 < 32768 -> 0 <= dc_idx d1 < 512.
Proof using .
  intros d1 Hd. clear -d1 Hd. unfold dc_idx. destruct (Z.ltb_spec d1 256); [lia|].
  split; [apply Z.add_nonneg_nonneg; [lia | apply Z.div_pos; lia]|].
  assert (d1 / 2 ^ 7 < 256) by (apply Z.div_lt_upper_bound; lia). lia.
Qed.

Lemma dd_blk : forall regs m s sx d1,
  0 <= sx /\ sx + 3 < 2 ^ 31 -> 0 <= d1 < 32768 ->
  KREGS regs -> getr regs 14 = zw sx -> RBr 9%bv regs s -> getr regs 19 = zw (ds_bi_valid s) ->
  getr regs 8 = zw (d1 + 1) -> 0 <= ds_bi_valid s <= 16 ->
  exists R,
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_compress_block + 0x46c)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_compress_block + 0x4a0)) : word) m s6u_rom)
    /\ (KREGS R /\ getr R 14 = zw sx /\ RBr 9%bv R s /\ getr R 19 = zw (ds_bi_valid s)
        /\ getr R 8 = zw (dc_idx d1) /\ getr R 18 = zw d1 /\ getr R 20 = zw AddrU.d__dist_code
        /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r)).
Proof using HDT HLBr HLT HLb HPB0 HPBL Hsn Hsp.
  ltac2:(KReplay.run1z (kr_t_CompressBlk6u_3 ()) [] "#/4Hp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000g000\S10g001:S11g001_S12g002DS13O1O1S14O1S15g002iS16Q10Q12!s%4!sR&7O1S18O1S19O1S1:O1S1;O1S1<O1S1=O2S1>Q1=g003LS1?Q!sv&8O1O1O1pB1!td%3ng005OS1@Q1@g005mS1Ag006HS1Bg006dS1Cf1O2S1Dg007BS1Eg007^S1Ff1g008;S1GQ11!tg+HO2g008YS1IQ1G!u%/JQ!sP&!s%+!s?&KO1S1LO1S1MO1S1NO2S1OO2O2Q1AQ1DQ1Ef1!sr'!s%;;!sq%PO1S1Q!u[%!s$%S1RO1S1SO2S1T!tj$96S1Up,1Sp,2spp,2LTp,2DTf6O5g00:IS1V!vY%:cS1Wf7g00;eS1XQ15!tU'!u%$YO1S1Zg00<HS1[g00<dS1\!sL$ZO2dO3!t=$=GS1]f4O1O3g00>LS1^Q!sr,1Q!x9%_O1S1`Q1[Q!sh&`!sh$S1af8f6O3Q!tb$Q1Wf9!sd1!s_$bO1S1c!sd-c!tN&Q1]g00?]S1df7!v/$!sp-:!sp-!ya$e!sh-e!sh,Q1Ff6!sL$3O1O2!sk%AQ1BQ1CQ1df9O1O2!s5$!s2$!sP$!zT$f!x3+!tA'<Q!ve0!{X$gO1S1hQ1[O3S1i!t@$p,1S!t5+!sb71!se$!yY,j!s,%k!sl&l!u-'p,1S!yQ@!zG%!tV$m!sj%nO1S1o!yY/O1S1pO2O1S1q!tb>mO1S1r!tP&s!u>&2LT!u?@2Q1jO1S1tO1S1u!sc&v!sc'D!scA!|B$w!s[&x!uj&G!v3+y!sa;f!sY&z!sY&fO1S1{!w5A!y7$|O1S1}!sd&~!sd&NO1S20!uZAY!t`$21!sa%22!tz,1!s%CMO1S23!wV1!w\&24O1S25O1S26!u4A!tN&7!tN&8!tN,2!t<1!y++2!s5-b!sd%9!tS7O1S2:O1S2;!uxALO1S2<O1S2=!tS&>!u{0!zS5!tV/1!sA7!s%|24!u`9!ud%?!sC=!s$,S2@!s73A!sP;BO1S2C!v]>!xU$D!vU&E!x&0!v1R!td3!s$9S2FO1S2G!ta>jO1S2H!ta&I!ta,PO1S2JO1S2K!sd>KO1S2L!sd&M!sd,7O1S2!|^$O!sd;N!s\&P!s\&SO1S2Q!#7}-!sQ+J!sQ&RO!#8V%A:S2!#;<$!v]-2Q1t!um'TO1S2UO2S2VO1S2WO3O2!s$;g00AWS2XQ1>!s%$Ag00B1S2Yg00C5S2Zg00DBS2[p,2fxf>!td$<!tG1!{I51!sA1gO1S2\!w^,]!wu9^!u`&_f=g00EDS2`O5Q!tI'0!tI4!|~2!s8$!t&;a!t&&bf=Q2`O5!w_&!#?$70O5S2c!x#00!wT'Z!sn&dO2S2eQ1]f;!#8''!#>P'`!sK&ff0f<!xq2!sp+c!sK&gO2S2h!xt$df<!t~$!sX:e!sX&iO2S2j!x{%FPS2kf:!s]?!vN%_O1O!#7_&lO2S2mQ1]!s_$!s]@!x%$n!s`+o!#6qG2Q!#6d6S2p!s,%qO1S2rO3S2sQ16Q15O1S2tQ1Vg00GmS2ug00HMS2vf0g00IUS2w!zg$JhS2xO3S2y!t},2f1O2S2zQ1Wf@f1O2O3!#G=$i201rpB1120!{Z3i211RpB0121O2f5!ss,>Q!#@H>?Q!#?x$q!s>5!#>f>?Q!#>H??Q!#>2$y!s>5zO2Q!#=g3?Q1~O2Q!#=A3?Q22O2Q!#<13?Q28O2Q!#:w3?Q2>O2Q!#7X3?Q2EO2Q!#653?Q2IO2Q!#5g3?Q2MO2Q!#5A3?Q2PO2Q!#5'0?Q2RO2Q!#4A@!sm0@!w;$S2{!w>$S2|!sD3sO2S2}!wD/S2~!sK3vO2S30!wJ/S31!sK3xO2S3!wP%S33!sD3zO2S34!wV$S35!sD3~O2S36!w\$S37!sD222O2S38!wb$S39!sD38O2S3:!wh$S3;!sD3>O2S3<!wn$S3=!sD3EO2S3>!wt$S3?!sD3IO2S3@!wz$S3A!sD3MO2S3B!x$$S3C!sD3PO2S3D!x-$S3E!sA0RO2S3F!x4$S3GO2S3HO2S3!t<$JO2S3KO2S3LO2S3!t2$NO2S3OO2S3!s{$QO2S3!sj$SQ!#9o,Q2YQ2Z!#8='BQ2_fAQ!#8Q12b!s:&!z+%!#7L-!#74$?!#74,2ff0f@!zV/!#6f'@!#6/22jQ1]Q2kf>!s@4mQ1]!s=$!tA%sQ2tQ!#41'!#4$$D!#4$-!#3{8!#3v'0!vj,B!#3X9C!#3X@C!#3X@C!#3X9C!#3X9C!#3X9C!#3X9C!#3X9C!#3X9C!#3X9C!#3X9C!#3X9C!#3X6C!#3XD!sk0D!vyAD!vyAD!vy:D!vy:D!vy:D!vy:D!vy:D!vy:D!vy:D!vy:D!vy:D!vy7D!vyC!}t>FQ2_fE!}t6E!}t@C!}t3D!tw/!}t+D!}t<B!}t9B!}t@H!}tYF!yaAG!yaAG!ya:G!ya:G!ya:G!ya:G!ya:G!ya:G!ya:G!ya:G!ya:G!ya7G!yaD!si/H!vXAH!vX:H!vX:H!vX:H!vX:H!vX:H!vX:H!vX:H!vX:H!vX:H!vX7H!vXA!}9>JQ2_fI!}96I!}9@G!}93H!tu/!}9+H!}9<F!}99F!}9@L!}9YJ!y@AK!y@:K!y@:K!y@:K!y@:K!y@:K!y@:K!y@:K!y@:K!y@:K!y@7K!y@B!sg/L!v7:L!v7:L!v7:L!v7:L!v7:L!v7:L!v7:L!v7:L!v7:L!v77L!v7?!|O>NQ2_fM!|O6M!|O@K!|O3L!ts/!|O+L!|O<J!|O9J!|O@P!|OYN!xw:O!xw:O!xw:O!xw:O!xw:O!xw:O!xw:O!xw:O!xw:O!xw7O!xw@!se/P!uu:P!uu:P!uu:P!uu:P!uu:P!uu:P!uu:P!uu:P!uu7P!uu=!{l>RQ2_fQ!{l6Q!{l@O!{l3P!tq/!{l+P!{l<N!{l9N!{l@T!{lYR!x]:S!x]:S!x]:S!x]:S!x]:S!x]:S!x]:S!x]:S!x]7S!x]>!sc/T!u[:T!u[:T!u[:T!u[:T!u[:T!u[:T!u[:T!u[7T!u[;!{8>VQ2_fU!{86U!{8@S!{83T!to/!{8+T!{8<R!{89R!{8@X!{8YV!xC:W!xC:W!xC:W!xC:W!xC:W!xC:W!xC:W!xC7W!xC<!sa/X!uA:X!uA:X!uA:X!uA:X!uA:X!uA:X!uA7X!uA9!z\>ZQ2_fY!z\6Y!z\@W!z\3X!tm/!z\+X!z\<V!z\9V!z\@\!z\YZ!x%:[!x%:[!x%:[!x%:[!x%:[!x%:[!x%7[!x%:!s_/\!u#:\!u#:\!u#:\!u#:\!u#:\!u#7\!u#7!z$>^Q2_f]!z$6]!z$@[!z$3\!tk/!z$+\!z$<Z!z$9Z!z$@`!z$Y^!wg:_!wg:_!wg:_!wg:_!wg:_!wg7_!wg8!s]/`!te:`!te:`!te:`!te:`!te7`!te5!yL>bQ2_fa!yL6a!yL@_!yL3`O!yL7`!yL<^!yL9^!yL@d!yLYb!wM:c!wM:c!wM:c!wM:c!wM7c!wM6!s[/d!tK:d!tK:d!tK:d!tK7d!tK3!xp>fQ2_fe!xp6e!xp@c!xp3d!xp8d!xp<b!xp9b!xp@h!xpYf!w3:g!w3:g!w3:g!w37g!w34!sY/h!t1:h!t1:h!t17h!t11!x<>jQ2_fi!x<6i!x<@g!x<3h!x<8h!x<<f!x<9f!x<@l!x<Yj!vq:k!vq:k!vq7k!vq2!sW/l!so:l!so7l!so/!w`>nQ2_fm!w`6m!w`@k!w`3l!w`8l!w`<j!w`9j!w`@p!w`Yn!vW:o!vW7o!vW0!sU/p!sU7p!sU,!w+>rQ2_fq!w+6q!w+@o!w+3p!w+8p!w+<n!w+9n!w+@t!w+Yr!v=7s!v=,p,3HLbg00KHp,!$ME$p,1pp,3PBLO4!tr$!$OP%p,1SO2S3T!s5$!sQ$g00LKO2S3UQ1IQ!$U7$23O1S3VO2S3WO2O2S3X!sl/g00MTS3Yp,1pO1O2S3Z!sv%Q!s:'!tJ&2S3[Q!si'\!$?E$NbQ1BQ3U!sR+O2!s7$[!tj%!y1$g00O<S3]p,1F!$Og02!w?%2Q1e!w/%!sK7!$>P-11Q!$Oo&S3!#?l$!sg&J!sgA1Q!sU02NO3!sR'!u\2!#>/'S3_O2S3`!zn>wQ2_fv!zn6v!zn@t!zn3u!zn8u!zn<s!zn9s!zn@y!znP3XQ3`!vp$\Q3_!uz>{Q2_fz!uz6z!uz@x!uz3y!uz8y!uz<w!uz9w!uz@}!uzQ\Q3_p,3Hsp!t5$BQ2Up,2spO2S3aQ1B!$I/$3WO2S3bO2!}q$TQ!}U,2LTO2S3c!}V'2LT!{;1!$BP'|!z[+!{C&dO2!t#&e!t#%D!t#0D!t#$f!t#+D!t#-2<!sk'g!sk+hO2g00PFQ1Wp+01AQ1aO2S3iO1Q!~f-QMS3jQ1<Q3iO2S3kO2Q1EQ3k!#3R+1;!#3%$lO!$K6$R7Q1=Q1]Q!s^%!t+%BQ2fO2S3mO2O1Q3mg00RSQ3mO1O4!#5J'!sO%!tU%n!sh,3n!$]e$g00SZf~Q2J!t6$T<S3oQ1E!s8&!wR$Jf~!sB%`S3p!s?&O3Q3pp+01@!sN%2uQ!s^$!uk%!sa,!s6$!#>0>p+01HQ2_p+01G!{D5!s=,!{G:p+01E!{J2p+01F!{M7!s?%!{P9uQ1@f2p+01DQ1FQ2Jg00U=S3q!s9&!w`$2LO2S3rO2O2n010!s#$20000!|16!s^$!|4?p+01J!|7N1!v~&B!ws'UZS3sg00V;S3tg00WDS3uQ2Z!u]$g00XKS3v!v`$g00YPS3w!$ia$YmS3xQ1@p,1SQ!s0$!#7C'!s5&1C!s/%g00ZMS3yp,2ds!sD,d!w<&!s6%!|~%!s1'DT!sj2p+0!s1/D!t$+[mS3z!t$2!sO&Q2V!tg'!{V-G!{V$O2!sS3!|b$]JS3{Q1@O1O3O3S3|O3!s$=g00]jS3}!s0$_2S3~p,3lfcp,3ldlp,3d!s2$ddlg00`CS40!y~'5S41g00acS42O4S43O3S44g00bhS45Q2xg00d1S46g00dcS47Q2JO1S48g00elS49g00g5S4:g00h>S4;Q!s%~!s%<g00h]S4<O1O1S4=O1S4>O1S4?O1S4@O1S4AO1S4BO1S4CO1S4DO1S4EO1S4FO1S4GO1S4HO1S4IO1S4!uX$KO1S4LO1S4MO1S4NO1S4OO1S4PO1S4QO1S4RO1S4SO1S4TO1S4UO1S4VO1S4WO1S4XO1S4YO1S4ZO1S4[O1S4\O1S4]O1S4^O1S4_O1S4`O1S4aO1S4bO1S4cO1S4dQ47Q1!$g#'4eO2S4fO4S4gQ3xQ3tQ45g00i<S4hg00i\!sV'!$b^=1Q!$`G;4iO1S4jQ4dO4S4kQ3{Q3tO1O3S4lg00jNS4m!#9}%JO2Q!#:8%C!s4$S4n!#8W'k?S4o!sO,O2!~g+!$tS$k_S4pQ1JQ3V!#8r$!sj+q!sx&!s?-3W!sf1Q4ng00lGS4rg00lcS4s!sq%f1O3pB0000i222HapB0122Q4nQ4r!s}'!sr/!sC$m!#Cp$eO2Q!#G/%C!s4%!s1%4o!sF+!tT3p!#:r&:O1S4tO2Q!u4+!s4$!uM&IQ1J!s7$S4u!u?4Q4rQ!u5%4t!u5,!u/6!sb0!sC$!tM%N!tE/!s4$!tE&O!t:>1N!t:@!sb0!vC'2D!xc'fQ!xX'!v<$!s?'!t>21[i237__sat16pB2123i24!s7&7!s7$4i25!s7&8!s7$5i26!s7&9!s7$6i27!s7%20!s7$7i28!s7&1!s7$8i29!s7&2!s7$9i2:!s7&3!s7$:i2;!s7&4!s7$;S4v!uc$@Q3{g00mGS4wO1g00n3S4xQ!s3'SS4yQ1@f1O2S4zg00o1S4!#71$g00oOS4|g0103S4}!s;&10^S4~g011=S50Q50g011]S51g012=S52Q!sQ&Q4~Q!sG$Q!sB%aS53Q1@g013LS54Q1@Q13O2S55g013oS56g014VS57Q!#@$%S58O4g0159S59O7S5:g015YS5;Q50O1Q!t:9Q!t5'6;S5<Q1@Q55Q!s{%!#3k&2O3S5=g016^S5>Q58O4Q59O7O8g017E!s|+51O2S5?g017gf0f2g018YS5@Q2uQ4hO2S5AQ1VQ2ug0193f0f2O2Q4hO3dg019_!#:~$f1O3O4S5Bi2<4__ff!wg$<i2=8__varmap!s8$=i2>5__wit!s5$>i2?4__x1!z{$?!sr$Ef0!v7&C!#FT$!%#H%!uJ$S5D!sC$!{<-?!#B-$Ef2O2S5Ei2@7__arith!t1$@i2A;liafast_de!tU%AQ1Bg01:>S5FQ43Q4fO2Q!s1&8O2O2eQ!#@7+!s<$gO4eQ3sQ3tQ44Q!#6P+Q!zA$p-0!zD%!z2$Q!z:&Q4zQ!y~&Q4|!yI:;CS5G!sB;gS5H!sB7f3O6S5I!y3@!y$$6!y''SO2S5J!xq&S5KO7S5LQ!y{G!sn$>!sn&4iO2S5M!ya+Q5?Q5B!x[%!xO%!xF%!x>%i2B4__p!xL%B!vC&1Af1!xT%!#Uo$S5NQ1Bf1!t&$!xF/!s+$Bf0!#4Q$!#@n$2!s,$p+01CO3S5O!xQ%!xB+!x2'd!x=,j!x=8kO4eg01<KS5P!xB%O2O6O6g01<lS5Q!sS/!#=5%gQ4lO3S5RO4eQ!sH-!#F@%Q3w!xq$!#F6HQ!#F1vQ!#F+R1a!#F+$!#Ea?Q3}O3Q41Q42O4Q5RO4g01>4S5SQ3t!vv,G!v#&H!v#hF!v#ND!s1,E!v#XH!#I,'!v#F!#HX<Q!#HS$FO1O5S5T!vN$S5UO3S5!tD$3tQ4k!s/'g!#Bq+O3S5Wf0O4!yl,GQ5UQ5W!z$0!w#~!w#~!w#&!z$N!vX+X!ux$g01?CS5Y!#V-/IQ1iO2S5Z!$r59!sJ&lO2S5[!$m{$5\!sG6sO2S5]!$m~/5^!sN6vO2S5_!$n%/5`!sN6xO2S5a!$n+$5b!sG6zO2S5c!$n/$5d!sG6~O2S5e!$n2$5f!sG522O2S5g!$n5$5h!sG68O2S5i!$n8$5j!sG6>O2S5kQ2CO3S5l!sG6EO2S5mQ2GO3S5n!sG6IO2S5oQ2KO3S5p!sG6MO2S5qQ2OO3S5r!sG6PO2S5sQ2QO3S5t!sG6RO2S5uQ2WO3S5v!sG6dO2S5w!#Wm%F!wY%x!sN6fO2S5y!#\F+5yO2S5z!sW%{!sW6gO2S5|!#Z-+G!#Z-$S5}!sS6!zD$~!sS$Fp!|-$1!%<:-S60Q4rO2S61O2S62O2S63O2S64O2S65O2S66O2S67O2S68O2S69O2S6:O2S6;O2S6<O2S6=O2S6>O2S6?O2S6@O2S6AO2fyQ5YQ5\Q6Afu!s1$^Q6@fq!s1$`Q6?fm!s1$bQ6>fi!s1$dQ6=fe!s1$fQ6<fa!s1$hQ6;f]!s1$jQ6:fY!s1$lQ69fU!s1$nQ68fQ!s1$pQ67fM!s1$rQ66fI!s1$tQ65fE!s1$vQ64fD!s1$xQ63p+01A!s4${Q62f6!s1$}Q61f~Q5YQ!v>$f}Q1[O4!s$G!wI,!~Z$Q5!#<n&I!#5lgG!#5lME!s1,F!#5lK5z!#9[hGO1O5S6B!#6%$6CQ4:Q4[O1S6D!%CL,!vG%[!vG&6CQ49Q6DQ47Q!#r@%6E!sT4]!sT-:Q4`O1S6F!sL4_!sL1aO1S6G!sL4a!sL-e!sD4c!sD-7!%@8$6H!sL4e!sL1NO1S6I!sL4g!sL025O1S6J!sL4i!sL1:O1S6K!sL4k!sL1BO1S6L!sL4m!sL1FO1S6M!sL4o!sL-8!sD4q!sj1!uR$N!sL4s!ux1SO1S6O!sL4u!wX1!#_4-cO1S6PO1S6QO1S6RO1S6!sl$T!sl4w!sl0!s[%U!sL4y!t:3!su%VO1S6W!sT4|!sT1_O1S6X!sL4~!sL-f!sD&4r!#h80!s$;S6YeQ6Yeg01?^S6ZQ6C!~r&xg01@gS6[!#S4$AGS6\O2S6]g01BPS6^Q1@Q6\Q1hQ6DO4Q3xQ6]Q!s=,kQ6E!s=6rQ6F!s=6uQ6G!s=6wQ4e!s=6fQ6H!s=6}Q6I!s=521Q6J!s=67Q6K!s=6=Q6L!s=6DQ6M!s=6HQ48!s=6LQ6N!to6NQ6O!s=6JQ6T!s=6ZQ6U!s=6`Q6W!s=6cQ6X!s=6eQ4fO4Q3{Q6]O1!#6>>!s$,S6_O3eQ6Z!#8p~!#8pt!#G^-I!#G^N!#8['`!sa%6_O3Q5YQ1AQ3TQ1Ep!%S6B!s%~!s%@RO1S6a!#i?8!#iG'6bO1S6c!sLA!s$CS6dO1S6eO2S6fO2S6gQ1A!v?$ZQ1E!xx,!sH%hO2S6i!sH&!#e#%CO2S6j!#eq%!sM%kO2S6l!sM0!yQ+O2S6m!t%$!yc+1GQ6cO1S6nO2S6oO2S6p!t21!y~$H!sc%q!t9$!s8'Q1}O2S6rO2S6s!u1'c!xJ$2LT!t^&tO2S6u!sD'f!sD%D!sD'vO2S6w!sD&!u@+2JO2S6xO2S6y!t[/!zy$O2S6z!#x%%F!#\8$6{O2S6|!sQ3GO2S6}!sQ&G!#n}+!%Pf&S6~O2S70O2S71!vP1z!vP,7!$#S$z!vP/bO1S73O2S74O2S75!u74=O2S76O2S77!t#02VO2S78Q1EQ2V!uz%79O2S7:!tN1!}+-J!#JS$7;O2S7<O2S7=Q1EQ7!%K+&6d!uB$7>O2S7?O2S7@!t]31GQ1QO1S7AO2S7BO2S7C!sJ66aO1S7DO2S7EO2S7F!tb/g01C0S7GQ1@Q4<Q3}Q1CO4S7HO2S7I!t`$HQ!tS%JO2S7K!uG0!s^&;Q4<O1!sc,LO2S7M!sc$L!sc&NO2S7O!sc7=!s^,PO2S7Q!s^$P!s^&RO2S7S!s^7>!s^,TO2S7U!s^$T!s^&!wW$W!s^7?!s^,XO2S7Y!s^$X!s^&ZO2S7[!s^7@!s^,\O2S7]!s^$\!s^&^O2S7_!s^7A!s^,`O2S7a!s^$`!s^&bO2S7c!s^7B!s^,dO2S7e!s^$d!s^&!yR$g!s^7C!s^,hO2S7i!s^$h!s^&jO2S7k!s^7D!s^,lO2S7m!s^$l!s^&nO2S7o!s^7E!s^,pO2S7q!s^$p!s^&rO2S7s!#QU$7tO2S7uO2S7vO2S7wO2S7xO2S7yO2S7zO2S7{O2S7|O2S7}O2S7~O2S80O2S81O2S82O2S83O2S84O2S85O2S86O2S87O2S88O2S89O2S8:O2S8;O2S8<O2S8=O2Q5YQ3TQ6f!#ji`Q!#jd8!#iQA!#j;$CO2S8>Q5>Q55!#jA&8?Q5IO7!#jA'8?!#idB!#i\$S8@!#i_'!wU%f0O2f1O2Q1D!#iU4S8A!#iX%!$@9;!s+%n!#:k38B!$7<&8Cp,1SfCO3!#j-/!vny!#n4B!#t<08BO2O3Q5>g01CLS8D!w=-JO2S8EQ10Q23O1O3S8F!#mo&7!#nYL!#oI&6eO2S8G!x-+H!wvKI!#nW/BQ1Ff0Q!v{+O2!%tS$!t,%J!x07Kf0Q3T!wI7O4Q5YQ6iQ8=!{M$ZQ6hQ!#zS,!wZT!v'?8>!v'$!{$'!zxN!ut$E!zi&!ze2f0!$FW,4HPB0O2!uY/S8L!z#0!#H0$4wg01Cog01D[S8M!#N<$EDS8NQ1@Q4=O2Q!s<$Q!s7&!#:F$O2!s6'<O2O3O3g01EmO2!vH'O3!vJ'g01FYS8O!si$O!t,%G7S8P!v;$f2Q!#~0$2O2O4f1Q!s>&O4!{[[!#w+84O6!{sK!#~I$jO2S8Q!{v$Q!{S7!xe]8Q!xe4HO8!#wGDC4__x!$<q$C!{w'R!x9,1Af2!{z'f1!{y/Q1Cf!|'&2!|'$!$+c-!|--C!|4'Sf0Q3Z!$M3$!yi+f?!yk%LO5!|F6lQ8<!s/$jQ6kg01GUS8T!te$Bg01HC!s1+I8O3S8U!#;3$8VQ5@g01I]g01JCO2S8WO4S8X!sq$pQ8;!s/$mQ6o!}B&8@Q!#7,$!#Hw-4uO2!s5,p,4HLBr!#6`~!#6`K5!x_$D!xk$EQ10Q1:O1O3!#6:^nO2!#}jI!#}b94u!#6%,n!#}_96m!voBO4S8Y!wd$sQ8:!s/$qQ6r!wm3B!#M%%JO1Q1fO2!s5,p+01@!wk~!wkP!$%k&1f!v|,!wcV1}!wcRS8Z!#:q0f0Q!&'7&Ef!#PT$!#:f6[!$&J&!vn,!vzB!}^&uQ89Q5YQ3cQ6t!ws23ep,2LT!$R1$!#@/~!#@/Y3d!#@/%!#777!#?+J!#?%6!$T%'O2Q!#>w6f0Q3c!v;<O4S8\!v|$wQ88!v|$fQ6v!v|3hp,2D!sg$D!v|~!v|]g!v||g!v|Ef!v;<O4S8]!v|$yQ87!#9Z&xQ8VQ!#8{$^!s:$|Q86!s/$zQ6{!#8{3p!$$i$S!$3\$H!#X{$!wJp!$6`,K!~ZK_!t=&5NQ1T!~E7`!$5i-HO2S8a!u6;!~>%71Q85!u}$}Q70!#;z4!#{A$IQ1HO2!$Db$+01Ip+01G!zQ~!zQ[1H!zQ%!#<11M!#<1/S8b!#<4U~!#7OSc!#<70!{A%!vf+O2S8d!#<B%~!#7Z8e!x;/I!wA1S8f!x;65Q8!s/%2Q74!x;7!#_a-!tX'!s:,p,3Hsn!xFp!w2W73!#@@X!vn'73!#@297!ubBO4S8g!v^$7Q83!#3@%76!#3@+h!sC$:Q82!s/$8Q79!{^z!#X$D2UO2S8i!#X$/!#W}0!#JyC>g01Ji!wE&8iO3S8j!#DYXQ1BQ2U!#X\+BQ1CQ2Sf1!tu&k!wX:3b!&0Z%3Hsp!#Cb~!#CbP!#WSS8jQ56Q!#WH'!#;AVf0!#N?,8k!#N60!vR0a!vR<O4S8l!zY$@Q81!s/$=Q7?!#Ly5!#j2,L!#t8%S8mQ3lO2!sC2!$A6$S8nf:!#M8~!#M8Z<!#M3_7>!#7}So!#7}0f0!vS$!#HN&7>!#7r8p!#HN'8mO2Q!vl5!#7h%CQ80!#4#&B!#4#&!s@$FQ7~!s@'E!s@0KQ7}!s/$IQ7JQ!#SL&Q8UQ7HO4!sN,OQ7|!s/$MQ7N!sN1L!sN/SQ7{!s/$QQ7R!sN1P!sN/WQ7z!s/$UQ7V!sN1T!sN/[Q7y!s/$YQ7Z!sN1X!sN/_Q7x!s/$]Q7^!sN1\!sN/cQ7w!s/$aQ7b!sN1`!sN/gQ7v!s/$eQ7f!sN1d!sN/kQ7u!s/$iQ7j!sN1h!sN/oQ7t!s/$mQ7n!sN1l!sN/sQ4r!s/$qQ7r!sN1p!sN'!$:s>S8q!sC=!%'d0g01KLS8r!$%>%J!$%>gH!$%>MF!s1,G!$%>K7<!$;0hHO1O5S8s!$%S$8tQ4[O2S8u!#6B%uQ6e!}P%!#pN,8rQ8tQ4\O2S8v!sO&v!sO>]O2S8w!sO&w!sO>^O2S8x!sO&x!#Ym$!sO8_O2S8y!sO&y!#UY$!sO8`O2S8z!sO&z!tI>aO2S8{!sO&{!sO>bO2S8|!sO&|!${S$!sO8cO2S8}!sO&}Q!%0u'!sO36PO2S8~!sO&~!#GM$!sO8QO2S90!sO%90!#Cj$!sO8RO2S91!sO&1Q2=!sO;SO2S9!#;v%92!ul=6VO2S93!sO&3!#8B$!ul8;Q6VO1S94O2S95!sW&5Q7A!sW=94O1S96O2S97!sW&7Q7D!sW>6O1S98O2S99!sW&9!ta@98O1S9:O2S9;!sW&;!sWA:O1S9<O2S9=!sW&=!sWA<O1S9>O2S9?!sW&?!sWA>O1S9@O2S9A!sW&A!sWA@O1S9BO2S9C!sW&C!sWABO1S9DO2S9E!sW&E!sWADO1S9FO2S9G!sW&G!sWAFO1S9HO2S9I!sW&I!sWAHO1S9JO2S9K!sW&K!sWAJO1S9LO2S9M!sW&M!sW'!$@LJ!s$3S9NeQ9Neg01LQS9OQ8tQ3xQ6[g01M[S9PQ1!w]$QQ6^Q!s4$Q4[Q6eO4S9RQ3xQ!s@0\!s@&S!s@4]!s@&T!s@4^Q6nO4S9U!s@4_Q1}O4S9V!s@4`!st&W!s@4a!s@&X!s@4bQ2JO4S9Y!s@4cQ1SO4S9Z!s@36PQ6~O4S9[!s@4QQ73O4S9\!s@4RQ2=O4S9]!s@4S!tj&^!s@4VQ7>O4S9_!s@394Q7AO4S9`!s@46Q7DO4S9a!s@48!st&b!s@4:!s@&c!s@4<!s@&d!s@4>!s@&e!s@4@!s@&f!s@4B!s@&g!s@4D!s@&h!s@4F!s@&i!s@4H!s@&j!s@4J!s@&k!s@4L!s@&lQ3{Q9QO1S9m!#>_>!s$=S9nO2eQ9O!#AI~!#AIt!$9[0!$CaM!#A4&9oQ9n!$0@$1!$,v+!#AzDJO1Q4<f0O7S9p!#4U%p!#>X%S9qi2D1xpB112D!s{$!t%T!#~<$!t-%r!t-&r!#;h%S9s!t%%S9t!t+Y=!t#%!#Cx%9u!t#+v!t#'w!t#Y>!t#%!#CV%9x!t#+y!t#'z!t#Y?!t#%!#C4%9{!t#+|!t#'}!t#Y@!t#%!#Bj%9~Q27!t#$:!#Q@$DS:1!t#YA!t#$:2!t#%:2!#Bq%S:3!t#'4!t#YB!t#%!#BG%:5Q2H!t#%6!t#'7!t#YC!t#%8!t#&8!$ED&1!&~o%O1S:9!t9%:!t9';!t9YD!t9%<!t9&<Q1Z!t#%=!t#'>!t#YE!t#%!#Bo%:?!%7W6!s%'2TO!$L>4:@!tW%A!tW'B!$=f$:CO2S:DO2S:EO2S:FO2S:GO2S:HO2S:IO2S:JO2S:KO2!$0K$N:S:L!tj,f0O2Q9qepB012DQ5YQ9tQ:K!sR%OSS:M!uV%f0O2S:NQ9s!sQ/wQ:JQ1@Q!sL%dl!sL%OQ9v!sL/zQ:I!sL+d!sr'PQ9y!sL/}Q:H!sL,!sr'QQ9|!sL-:1Q:G!tk%PlS:Rf0O1Q:0!sH/4Q:F!sH%RKS:S!sH%3!sH/7Q:E!sH%ShS:T!sH%6!sH/;Q:D!sH%UGS:U!sH%:!sH/>Q:C!sH%VfS:V!sH%=!sH/B!$8K$g01XES:W!sH%A!sH'!#V1:!yv2g01YbS:X!#;F%L!#;FgJ!#;FMH!s1,I!#;FK8n!#UihJO1O5S:Y!#;[$:Z!#:z$3S:[!|W&[!#:z%!#:r8:XQ:Z!#:S,3S:\!s_&\!#7P%!s_@=!sZ%]!sZ&]!sZG>!sZ%^!sZ&^!sZG?!sZ%_!sZ&_!sZG@!sZ%`!sZ&`!#8o%!sZ@A!sZ%a!sZ&a!#8J%!sZ@B!sZ%b!sZ&b!#7}%!sZ@C!sZ%c!sZ&cQ!#7F$!sZ@D!sZ%d!sZ&d!#6y%!sZ@E!sZ%e!sZ&eQ!#5|$!sZ&!#NT:S:feQ:feg01ZhS:g!|i&K!|ihI!|iNG!|t4!#E1QK!#l=&:h!|~iI!|~%i!|~&!#Ij34<Q2!$hj%!s=0!$V{%7D!sB6=!s=9>!s=9?!s=9@Q27!s=6AQ2=!s=6BQ2H!s=6CQ:9!s=6DQ1Z!s=6EQ:@O4Q!#L$:S:kO2eQ!yU~!yU~!yU'!#K`M!y'+lQ:kO2Q1[g01\2S:m!%3|%KQ:ZQ3{!#Wd$]<S:nQ2uO2O1S:oO4eQ!sO-!#:j~!#:jtm!v>I!#:C&pQ:oO4g01^CS:qp,2fxQ2Zg01_PS:rQ4cQ3xQ2uQ2x!s/&4hQ3{Q2u!$oU$S:sQ3{Q1?Q6\!#D$$tQ6_Q9nQ:op+01M!vNbK!vNNI!s1,J!vNL!yx/M!#z'&:u!vcBS:vQ3}!#4PDK!#4P$wQ42Q2^!%eD%LQ2`g01`aS:xQ47Q2aO1S:yQ3xQ6\Q4:!$dI%!s4+!$Q:%1S:z!s<&6T!sE->O1S:{!s7-?O1S:|!sQ'M!s@'8!s8'N!s8'd!s8'W!s/'D!s/'F!s/'G!s/'E!s/'U!se'e!s8'H!s/'I!t$4X!s8'7Q2q!uL,7g01akQ11Q!'05$!uf0Q!s40R!s40S!s40T!s40U!s40V!s4+6J!s/'K!s/'L!s/'O!~b$\!$wbJ!s$'S:}!s;7~Q3{g01bIS;0O1Q9!w9$9QQ!#d,'!#ct'!#cc'!#cR'!#cA'!#c0'!#bw'!#bf'!#bU'!#bD'!#b3'!#az'!#ai'!#aX'!#aG'!#a6'!#`}'!#`l'!#`['!#`J'!#`9'!#`$'!#_o'!#_^'!#_M'!#_<'9l!s/&!#<s-7>!#<s=>!#<s8>!#<s8>!#<s8!s=7@!s=9A!s=9B!s=9C!s=9D!s=9E!s=9F!s=9G!s=9H!s=9I!s=9J!s=9K!s=9L!s=9M!s=9N!s=9O!s=9P!s=9Q!s=9R!s=9S!s=9T!s=9U!s=9V!s=9W!s=9X!s=9Y!s=9Z!s=%!#gHZ!s$cS;1Q3{Q:nO!s-$6[Q:nQ:nO2O1S;2!sA2!s%&\Q1@O2Q9PO2Q6\!sQ%3O9S;4Q5WQ5@!#A:$cPS;5Q4x!%N{$2S;6Q6^Q!s9,Q!sU$O4S;7O2Q1VQ;6g01dZS;8Q2ZQ!#>j$4hQ:sQ:tg01e\S;9Q2^!#>M$g01fiS;:Q1@Q:vO2Q:oO5Q!%P9&8Q;7O3dQ5Ag01gIS;;Q16f0O1Q16f1O!':['6f2O1f1f0O!&2y$@Q3jf3f2O2!s/%!%aS$;<!$4s$!sI,!$=o$!s/$0O2!sc&6f3O1!sA$!%xT%S;=Q;<!sB&4O1!t$$!sB&g01ggf2!tJ%f0n20!%y|&12!s-%0i2E2b!$c8$Ei2F2b!%[e$Fi2G1n!s1$GS;>Q!uR4;!#`<$E!s+$F!s+$GS;?f0Q1<Q2_Q1]Q2^O1S;@Q5@Q1@Q2^!wG%!#@L'2_!$;?';@O2O3dO4i2H1HpB212HS;Af4f3!u4&L!%~Q-g01hKS;B!#Fb%N!#FbgL!#C:MJ!s1,KQ!#C:VN!#J4HS;C!#PcILO1O5S;D!#GF$;Eg01iQS;FQ;4O1S;G!z;%AQ2tQ1VQ2uQ!'I0$1jVS;Hg01k_Q6_g01lhO2S;IQ;G!tm$2xO3S;J!%>T%!&#m'!&u`5!w]%mlS;K!#KI%MQ;EQ;4O4!&'H4N!#E&%!&xH3!%?[$!u5$o1S;L!u5&MO2O1g0204S;NQ;E!sb$g021<S;O!sJ&PO3!&+#%!#W$$!zz$1!&+z1!yJ+O!yJhM!yJNK!s1,L!yJXO!%^VoM!yG%Q!yG&RQ!y:0!xa5Q!#4U&S!xd2Q!x_+NQ;R!x_:O!x_&N!wi$S;T!xb5RQ!xU%Q;NQ;R!sv&!xC9!&2=@P!t:&O!t:&U!&2@3O!&2@BM!%G4'!&2@+N!%GF-!&2@-!&vD4j!sm&L!s>2m!s>3!&1]:R!w3'V!w3/!#_H0O!&E]/!{D1Q!{DhO!{DNM!s1,N!{DXQ!{DpOO1O5!{A&W!{ACS!w4'X!{A<PQ;W!{A:Q!z,&P!z,&Y!{A5W!{A/!#6?$!{A5!x/0R!x/hP!x/NN!s1,O!x/XR!x/pP!x/-ZQ;Gf1!x/51W!#As$S;[!tR&T!s5%\!#:93!x8,QQ;Z!x8:R!x8&!'&T$S;]!x8+1!x8'Z!x8/!sv'!x81!#4K@T!t2&S!&?b8S!#4HBQ!#4H5R!#4H:R!#4H;P!#4H9P!#4HBV!&H8O!{6+T!{6hR!{6NP!s1,Q!{6XT!{6pR!{6+Q;Gf3!{386!z|%^!tO&W!s5%_!{3>T!v}&U!v}hS!v}NQ!s1,R!v}XU!v}pS!#35,`!~=:U!}1&T!~=&a!}4+4!~='`!~=/`!sS%!~=3!w~57!wo%b!uP&X!s5%c!w~>U!w~&V!w~hT!w~NR!s1,S!w~XV!w~pT!w~-d!w~:V!w~&!'2Y$S;e!w~+5!w~'d!w~/!v2$U!w~1!#7;@X!t0&W!#7;8W!#7;BU!#7;5V!#7;:V!#7;;T!#7;9T!#7;BZ!z0%f!#7>K!{#29!sf%gQ!si3!zs0!$/E&Y!zshW!zsNU!s1,V!zsXY!zspW!zs-h!zs:Y!yi&X!zs&i!yl+8!zs'h!zs/h!sS%!zs1!wD/Y!wD&Z!wDhX!wDNV!s1,W!wDXZ!wDpX!wD-j!wD:Z!wD&!'76$S;k!wD+9!wD'j!wD/j!sS%!wD-!#37@\!t-&[!#378[!#37BY!#375Z!#37:Z!#37;X!#379X!#37B^!#CLP!zB'[!zB&\!zBhZ!zBNX!s1,Y!zBX\!zBpZ!#CT,!z?8]!y7&\!z?&l!y:+<!z?&!vh%]!vhh[!vhNY!s1,Z!vhX]!vhp[!~+-m!}I/m!v]%!}I0!w+3!$$%&!';S$S;n!w++=Q1]!$$0$;o!sH,O3S;pf!&Sa$D!su&!s[3!wa+^!wah\!waNZ!s1,[!waX^!wap\!wa-qQ:y!wa+q!zx&{Q;!&hW$!wf;_!wf&^!wf&r!w1+>Q!w^%!s@%!#48&ef0O1Q;pQ;>Q!#ma'bQ;o!#mY&a!#mY2b!#mY+o!#mY%!#mT&s!#@n&X!sP$a!+MH&<!sm$dO3Q;oO3S;tg022@S;uQ1=Q;oQ1=!u?5a!u?&`!u?&v!u?+@!#7c$!s?%O3i2I1b!yv$If1Q2bf0O6!su5`!su&_!su&w!su+?!#98%!s@%O3g022^S;x!#:&=b!ss&!'=r$S;y!#:,3a!#:,B_!#:,5`!#:,:`O1O1S;z!#:07^!#:09^!#:0Bd!#EY${!#:3Ff@Q5Y!}u'!wQ-!ue&`!ue-!+>;8@O5S;!+3l22dO2S;}!u#/S;~!v4,!}N$_O3S<0!s`3gO2S<1!vA,_!#=H$S<2!sP3iO2S<3!t2&]!sK%4!sK3lO2S<5!sK16!sK3oO2S<7Q2rO3S<8!vs01WfB!vm$<9!v|&c!#>-4S<:O2S<;O2S<<O2S<=O2S<>O2S<?O2S<@O2f0Q5YQ;|Q<!w7$!tL-1!u>$AQ!&H}+S<B!xM$|Q3SO2S<CQ!|_%!tN%a!+<c%=!sk%f0!s`-!|<%S<Dp+01RQ<Af8Q1iQ!&]H$2vQ1iQ3x!uV$!s/+l!s/'o!s/&!+@]'2\!+@U%Q3{Q2!&NN%O3O3S<E!yY%S<FO6!yV$|Q3S!tt3l!tt2q!tn,Gp!#n~${f8Q1l!tn-lQ!t&,H!t&&~Q3R!t&3s!ux5!&Kl%!t1'Ip+01JQ2}f8Q1s!t1-s!t1-J!t1%31Q3Q!t13v!t16D!t10Kp!$jM$0f8Q1v!t1-v!t1-L!t1&3Q3P!t13x!t12y!t&,Mp+01BQ32f8Q1x!t&-x!t&-N!t&&5Q3O!t&3z!t&2{!t&,Of}Q34f8Q1z!t#-z!t#-P!t#&7Q3N!t#3~!t#120!t#,QfyQ36f8Q1~!t#-~!t#-R!t#&9Q3M!t#222!t#26!t#,SfuQ38f8Q22!t#,22!t#-T!t#&;Q3L!t#38!t#2;!t#,UfqQ3:f8Q28!t#-8!t#-V!t#&=Q3K!t#3>!t#2C!t#,WfmQ3<f8Q2>!t#->!t#-X!t#&?Q3J!t#3E!t#2G!t#,YfiQ3>f8Q2E!t#-E!t#-Z!t#&AQ3I!t#3I!t#2K!t#,[feQ3@f8Q2I!t#-I!t#-\!t#&CQ3H!t#3M!t#2O!t#,]faQ3Bf8Q2M!t#-M!t#-^!t#&EQ3G!t#3P!t#2Q!t#,_f]Q3Df8Q2P!t#-P!t#-`O6!sv3R!sv2W!sv,af\Q3Ff8Q2R!sv-R!sv-bO6!$cK8!$cQ%;|eQ5YQ;~Q<?!tG3d!#3V3!#>l&!tN'cp!#S@$}f8Q2d!tQ-d!tQ-d!vJ%<0Q<>!t13fO2S<e!t4'@Q4o!#CW$!%uR$!'3f$!$Y6$<fg0238S<gp!#?m%!tT&p+01X!#;]%!su$hf8Q2f!t[-f!t[-iO6Q<0!uj$<2Q<=!t_3g!uj1;z!t5/WQ<1f8Q2g!t'-g!t'-j!u`&4Q<<g024SS<kQ1=Q<3!#Jz/a!#Jzg_!#JzM]!s1,^Q!#JzP<e!#Jpj_!#Jp+<lg0251S<mQ:~Q2i!v_$1!#A&+f<Q2iO1S<nQ5@!wV$!#AD'2S<oO6Q<4!x$'!#C7&Q<c!sS0^!sS%p!x:%!sN-!#Ci,eS<qQ1WfA!#Bz%rf0O6i2J1ApB212J!x<$6Q<;Q!x7&!#hB&<lQ!u2&l!u27lO1S<sQ!tx%6!tx7!tF+lO2S<tf0O6!tA-8Q<:!tA'7!tA4o!tA&2rf<Q2oO1S<u!uq&2rO2S<vO6Q<8!tE&2r!{7/2r!{7'Q<v!v9&2r!s=$e!t`&oO2f0O6S<w!t`&2tQ2yf:f1g0266f1Q<EQ2wQ5Af0O5O2i2K2Hr!s{$K!s+$0S<x!#3q4i2L3Hms!sz$L!#Ne$i2M4__rc!s4$M!sb$Li2N4Hinv!s4$Nf1f0O2n211100001012!$?i%!sF$Hi2O3Hf!tK%O!sSEP2H!+[]$P!sRC!s+$1!sL'0!sL-12D000i2Q1e!u-$Qi2R4Hsok!s4$Ri2S3Hfb!s3$Si2T3Hv!s3%Ti2U5Hpin!uy%Ui2V4Hsc!'%x$Vi2W3Hs!v$%Wi2X2CD!tQ$X!$Al$!'@+&B!%,G%BQ1JQ!'>+$CQ3!xc$yO2S<zQ1EQ<y!&D2$<{g027B!sK'!+h7$Q4r!%UR3!&&p%!%UW'!&$qF!%f,-K!#Iz$|!%TG%!%TE:Q!'2X%rO2f!um%@i2Y7!&}f%!s7$YS<}!%XK%1!&0bs58!&8d0<~!%V~Gg027nS=0Q1@Q<|Q8E!%pR$!sn+!&1GGBQ2Jf0O2S=1Q1Bg028QS=2!w\%!%_j$!#N],?Q5E!v>%!s+$AO5g028n!x7+2JQ!vE'!%o5g!%YsD!ut+58!%Z]+!%^rN5N!%Ye$!uj%2!'3`0!%Ym'Q!&~C0O5!$|[$<zQ<{O2!''9%5VQ45Q4hQ46Q48Q4fO4S=!&}p'5Q2xQ46Q6O!s@&4!s@34jQ49g029ZQ4dQ2LO2Q48O2S=5O4S=6!$N_'3S=7O3S=8!zO_!yzJ!zZ$6Q5=!yjN=1Q1EQ2JQ5D!vj1!'Jr%f3O!&8'/Q1EQ5FQ5U!ue$!s1'fO2S=9!'&4/GQ5UQ=3!'/K+5VQ=4Q=7!z1~!z10=!|n$J!y~[BQ5D!%xX$!yw4f0Q6z!v<$p+01DO!%dN01BQ=9!v7&6OO2!v464!v41!yD+!%e2|:!%dUK!%vY'8O3S=:!vc$MO!%iWZ5CO!&8|&1!'S&$!'1J?!#:,&F!#:,$=;O2Q=;!$VK$!w%1!v~%=5!zB,j!w186O4eQ!'1H$5V!'1H$O6!'&51!~9%=3Q=!uj$<!'&C15XQ=<O4Q!'-]1HQ6CO!#38&=6!s/'4!su,!''V,O3S==!''X0HQ6CQ==!t;0HQ6`!s:$Q!'$m1J!#^n$=>Q!'$m<J!'$m$=?!'$m$=@!sG6sO2S=A!#\#-S=B!sN6vO2S=C!#[D-S=D!sN6xO2S=E!'$m$=F!sG6zO2S=G!'$m$=H!sG6~O2S=I!'$m$=J!sG522O2S=K!'$m$=L!sG68O2S=M!'$m$=N!sG6>O2S=O!'$m$=P!sG6EO2S=Q!'$m$=R!sG6IO2S=S!'$m$=T!sG6MO2S=U!'$m$=V!sG6PO2S=W!'$m$=X!sG6RO2S=Y!'$m$=Z!sG6dO2S=[!#Iw%G!wY%!'-@,7;Q1]Q7<!s?%]!sg6gO2S=^!#h1+!+Z:%S=_!sS6!z+$`Q!'$U'F!'$U1=a!%?>$=bO2S=cO2S=!to$eO2S=fO2S=!t=$hO2S=!sr$jO2S=kO2S=!zc$mO2S=nO2S=oO2S=pO2S=qO2S=rO2fzQ5YQ=@Q=rfv!s1$BQ=qfr!s1$DQ=pfn!s1$FQ=ofj!s1$HQ=nff!s1$JQ=mfb!s1$LQ=lf^!s1$NQ=kfZ!s1$PQ=jfV!s1$RQ=ifR!s1$TQ=hfN!s1$VQ=gfJ!s1$XQ=ffF!s1$ZQ=e!'$`$=\Q=!v`$B!s4$]Q=cf7!s1$_Q=bp+01@!s4$aQ4rf~!'$XU!~E$Q5FQ8tQ!&}U4=?!sD-E!sD4A!sD-!&}=3!~2$!sD'!&}53=E!sD,!&}54=G!sb-!&},3=I!sD-!&|}3=K!sD-!&|u3=M!sD-!&|m3=O!sD-!&|e3=Q!sD-!&|]3=S!uH-!&|]3=U!sb-!&|U3=W!sD-!&|M3=Y!sD-!&{}3=[!sD-!&{u3!}b%!sD&!&{e3!}Z%!sD&!&{]3!}K%!uH&f!sD&!&{]K=seQ=seQ6ZQ8t!~I%!&uk'9o!s7,Q5YQ!&or$!&oV$!&o5$!&nV7IO1O2S=tQ!&nV'I!&nV&=uO2S=v!sa$u!s+$w!s+$!&mh&!&m0-SO2S=wO2S=!'6r$AQ8a!&<@'6~O2S=yO2S=zQ1AQ!&l]$!&lG$!&k~1:hO2S={Q1EQ:!&dw%=|O2S=}Q8!tw$~O2S>0O2S>1O2S>2O2S>3O2S>4O2S>5O2S>6O2S>7O2S>8O2S>9O2S>:!&bv3!&&8'!&_S%!#D72!sK&IQ!&[U-!sK2!#>$$6iQ>:Q!&[U'!&Y6&Q8RQ!&S'9@!&S'@>9Q!&R;'>8Q!&MX$=vQ>!#4U$tQ=u!&+L2!&MX&K!&MX0K!&I\$A!uR9ZQ!&JA3K!&JA,!sc9!tt&uQ>6Q!&FO'>5Q!&B]'>4Q!&BL$=xQ>!zI%}Q=w!&-N3!z&$!&BL'!&?E<Q8_Q8`Q!&;B6=zQ>!xF$8aQ=y!&/X4!#;C$J!&@W0J!zS$!t89cQ!&<o0J!sY=!%~v%5Q>1Q!&97'>0Q!&8~'=~Q!&1N$!zz$!s/${Q=|!tt5:u!&194M!%Cz&>;f;!tz9oQ!&,w,:uO2Q!sR5O4Q!&#~LQ8rQ:j!%|~$>!%Xk%><!%wJ9:j!%|~$>!%t]%>=!sO>]O2S>>!sO&>!sO>^O2S>!%Y5%>?!%|~9:j!%|~$>@!sO&@!%|~9:j!%|~$>!%uG%>A!tI>aO2S>B!sO&B!sO>bO2S>!%uh%>C!%|~9:j!%|~$>D!sO&D!%|~9:j!%|~$>!%v1%>E!%|~9:j!%|~$>F!sO&F!%|~9:j!%|~$>!%vR%>G!%|~9:j!%|~$>H!sO&H!ul=6VO2S>!%vs%>!%vs::jQ94O2S>J!sO&J!%|v9:jQ96O2S>!%w<%>K!%|n9:jQ98O2S>L!sO&L!tI>:O2S>!%w]%>M!sO><O2S>!'jq%>N!sO>>O2S>O!sO&O!sO>@O2S>P!sO&P!sO>BO2S>Q!sO&Q!sO>DO2S>R!sO&R!sO>FO2S>S!sO&S!sO>HO2S>T!sO&T!sO>JO2S>U!sO&U!sO>LO2S>!'r-%>VQ!%{nb>WeQ>WeQ9O!t+$!%rr&:l!%p4XKO!%p4'>X!ts&X!%p4&>YpB!%Vr6!s|I!%p/,>Z!t%&Z!%m+&>[!t%%S>\!t+Y!%p/$>!%]#%>!%]#&S>^!t#'_!t#Y!%p/$>!%\<%>`!t#+a!t#'b!t#Y!%p/$>!%[Q%>c!t#+d!t#'e!t#Y!%p/$>f!t#&f!%p/&>g!t#'h!t#Y!%p/$>i!t#&i!%p/&>j!t#'k!t#Y!%p/$>l!t#&l!%p/&>m!t#'n!t#Y!%p/$>o!t#&o!%_U%S>p!t#'q!t#Y!%ou$>!%x7%>r!%ou&>!%x7&>t!t#Y!%ou$>!%x7%>u!%`G%S>!%x7&>w!#W,$>xO2S>yO2S>zO2S>{O2S>|O2S>}O2S>~O2S?0O2S?1O2Q1@Q!%o@'K!%o@%>Y!%kY,>\Q?1!sM$NQ>[!s?/_Q?0!s?$OQ>^!s?/bQ>~!s?$PQ>a!s?/eQ>}!s?$QQ>d!s?/hQ>|!s?$!%nZ$>g!sC/kQ>{!sC$!%nU$>j!sC/nQ>z!sC$!%nP$>m!sC/qQ>y!sC$!%nK$>p!sC/tQ>x!sC$!%nF$>!%qZ-!vi$!sC$!%nA$>v!%nAQQ!%n<'M!$,rg!%W$~!s/$>;!%ZPHw!$,F$?2!%mm&?!&>U%?3!%mmB?2!%mm/?4!s_&4!%l%B?2!%mm&?!%{p%?5!sZG!%mm$?6!sZ&6!sZG!%mm$?!&?p%?7!sZG!%mm$?!%|[%?8!%mmB?2!%mm&?!&@O%?9!%mmB?2!%mm&?:!sZ&:!%mmB?2!%mm&?!&A-%?;!%mmB?2!%mm&?!#K{%?<!%mmB?2!%mm&?!#L-%?=!%mmI?>eQ?>eQ:gQ:ZQ!%gE':p!%d_&!%d1+LQ?2Q!%dE1L!|s2:v!ze0!sU$Q!%b/+Q!%b&-4hQ!%b312xQ!%b3,O3S??Q!%b$1NQ;CQ3}Q;D!%_3/MQ2`Q:xQ!%^~9!%^q4!%^i'!%^aF=5Q!%[07?@!$[;&Q98Q!%NR,!%NB,;3O9S?AQ==Q5@Q!%Me3!s@$O4S?BO!%Me%Q!%M`1!uz%!%M[,Q!%MV$;C!%MV4?B!%MV$Q!%Ib<!%C9~!%C9~!%C9%!%lkM!%Bj&?CQ;FQ?AO1S?D!%I-7Q;HQ;IQ?!#Nr$2xO3S?EQ!%Bx??CQ?A!$i`'!%B^5?CQ;L!tD&FO!$aa%?C!{&&O!s@&G!%H3OP!wxhN!wxNL!s1,M!wxXP!$eYoN!$Ag+?HQ!x<0?EQ!%Cd0!ww0OQ?H!ww0U!ww5HQ!wo-H!s\&G!%GWJ!%@6/!$__$P!$bFB!,=o'!$bF,!+g|/!$bF-O!$uM7!+RJ$!$$8%MQ!+R:$!sN2!$bS&!%HT'!$bS'!%C$0!#8k2!zK'f!%G6,;Z!w=4!t4&zQ!%>fD!wH/]!wH4;Z!wH-!%>L&!wH4!{x0S!{xhQ!{xNO!s1,P!{xXS!{xpQ!{x-IQ?D!%C^,!wa+!%CU'Uf!%Ve6!wj,RQ?I!wj/!$jt,S!#<W%R!wR$!x%+!%CO&?I!|K/I!ss&G!%COB!%9&,!|C'T!|CCR!|C6S!|C;S!|CEQ!|CAQ!|C4!{V,!%?11!|N>;BQ;`Q?D!%@8,!we,^Q!%:{A;d!|H0!%7W+!%<W'd!|H/!up$U!wE4!tE3!%<N&Y!y+BV!|z&W!|zhU!|zNS!s1,T!|zXW!|zpU!|z-J!|6:W!|6&V!|61!$S+&?J!|6/J!sP%!wo0!|47i!|44X!|4CV!|46W!|4;W!|4EU!|4AU!|4=!wP%[f1O2S?KO!%<AM!zi,gQ!s`3!z`0YQ;j!|00!%4N+!%8l'j!|0/!%4N%!w?1!sx/!'vT&[!{ZhY!{ZNW!s1,X!{ZX[!{ZpY!{Z-L!{Z:[!{Z&Z!{Z1!%8i&?L!{Z/L!sP%!wA-!{X7l!{X4\!{XCZ!{X6[!{X;[!{XEY!{XAY!{XC_!%8bX\Q;m!{20!%0^+!%5A&;q!{2/!%,T%!vo0!s`%!%,5+=!%,51S?M!%1m2!sS/!t5%!{h%_!{hh]!{hN[!s1,\!{hX_!{hp]!{h-N!%1m,?N!vp%!%1m9!%-C,!%1S&!%-C&!y%%!%1S$?MQ;sQ;t!$by%!%0>-!%-8,!%/|%!%-7&!x$$!%/w3!%+%,?!%+%2!%/X?c!}v&b!}v1!}0'b!}0C`!}06a!}0;aO1O1S?O!}3A_!$MJ$?PO2S?QO1S?R!}<8_!}<Ce!}<K!%/k/!w@-!%2R5!%/Q-!%/G'!tX$S?S!u~,!{$$`O3S?!$H3,<1Q;zO3S?U!s:-3!uu3^!uu&V!#4,$S?W!sT-5!$jV+O3S?XQ1AQ!%-p1<9Q!%2Y2S?YO2S?ZO2S?[O2S?\O2S?]O2S?^O2S?_!%-^,?_Q5YQ<BQ!%-51b!%-5$!%,q$SQ<AQ!%+k<b!%+k$!%+U$OQ2{Q!%+;<b!%+;$!%'v$KQ2}Q!%'\<b!%'\$!%'?$GQ30Q!%&}<b!%&}$!%&g$CQ32Q!%&M<b!%&M$<Of~Q34Q!%%u<b!%%u$<QfzQ36Q!%%E<b!%%E$<SfvQ38Q!%$m<b!%$m$<UfrQ3:Q!%$=<!,Nb%<WfnQ3<Q!%#e<b!%#e$<YfjQ3>Q!%#5<b!%#5$<[ffQ3@Q!$~]<b!$~]$<]fbQ3BQ!$~,<b!$~,$<_f^Q3DQ!$}U3b!$}U$<af]Q3FQ!$|}J?SQ?^!so3!$|}7!${O,S?`p+01ZQ;}Q!$|c&?TQ?]!so3fO2S?a!sr'@Q<fQ!$|D$aO!$|D/YQ<hQ<iO6Q?T!te%UQ?\!st3!${x1?O!si/XQ<1Q!${^&?WQ?[Q!${Y7b!#<fg`!#<fM^!s1,_!#<fQ?a!#<\j`!#<\,bQ<mQ?@!${T-Q1FQ?V!#u?$1S?cQ!${V'?cO2O6!#6P+?cO3!w_'!s]%P!$rb$?dO1S?e!yO1!#6|/`!#D$,!x#%g02:c!uw$!st%]Q?dQ?Q!tI$@Q1=!#6g$Q1]O2!$j9G!$c<?=:g02;!$cD'8Q55!$mx'!$pfE!{#$1Ff!+s,$!uO%!&:N$pB!$j&$!u]&a!u]%1!$AX/8!v`&?eQ?RO3eQ!$~@$!sD$J!zq$XQ?Z!$~;2!wq,!$~;0^O1Q<sQ<pO6Q?X!wU+p!%'3%?`!%$-/_!$H<$V!sK1!#<M,eQ!$~V5?Y!$~V2!t\,!$~V+Q<uQ!$~D&!$}]'!$}'6!sA$!$||%!s+$!$|t%!s+$N!${kGO!sLH!$|_c!tl$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$Wi2Z2Hq!s2$Z!s|$Xf0O1n200212I!s}%2!t-$!s'$i2[2b!t,%[!s+$I!%`L@D!#Dn%C!#Dn8C!#DnBA!#Dn5B!#Dn:B!#Nx82kp+01!-QY4!#DW&@!#DWBF!#NmLei2\2P!,'@$\i2]2U!s2%]i2^4HDT'!s4$^i2_4HL!s4&_i2`4Hsp!s4%`i2a2_!xP%ai2b4HPB'!s4$b!x^7!y+/i2c3HS!sS%c!sS=i2d3HL!t<%di2e2P!u5%ei2f3P3!&E'$f!zA+0!t;;g2P7!s2$g!tgEh2P6!s2$h!sREi2P5!s2$i!%,zDj3P3!s3%j!sSEk3P29!s3$k!sSEl3P28!s3$l!sSEm3P1!v&%m!uVEn3P1!v'%n!sSEo3P1!v+%o!sSEp3P1!x:%p!sSEq3P1!xZ%q!sSEr3P1!#;7$r!v+Es3P1!s3%s!zD?t3Hb!%4$$ti2u2P!w4%ui2v3P1!wn%vi2w3HRB!s3$wi2x3P14!s3$xi2y2H!%5Y$yi2z3Hd!uC%zi2{3Hsx!s3${i2|2!s?&|i2}2!s>&}i2~1s!s1$~i301mpB0130i314reg!s?$31o").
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
  KREGS regs -> getr regs 14 = zw sx -> RBr 9%bv regs s -> getr regs 19 = zw (ds_bi_valid s) ->
  getr regs 8 = zw idx -> getr regs 18 = zw d1 -> getr regs 20 = zw AddrU.d__dist_code ->
  let s2 := send_bits s (arr_get dfc dc) (arr_get ddl dc) in
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_compress_block + 0x4a0)) : word) m s6u_rom)
           (mkst R (if extra =? 0 then ((waddr! (AddrU.f_compress_block + 0xa0)) : word) else ((waddr! (AddrU.f_compress_block + 0x5cc)) : word)) m' s6u_rom)
    /\ CI m0 m' s2
    /\ (KREGS R /\ getr R 14 = zw sx /\ RBr 22%bv R s2 /\ getr R 19 = zw (ds_bi_valid s2)
        /\ getr R 8 = zw (dc * 4) /\ getr R 20 = zw dc /\ getr R 18 = zw d1 /\ getr R 9 = zw AddrU.d_extra_dbits
        /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r)).
Proof using HDT HDT0 HLBr HLT HLb HPB0 HPBL HT Hdfc15 Hsn Hsp.
  intros regs m0 m s sx idx d1 (HB & HRC & HP & HAG) Hidx Hsx Hd1. cbv zeta. intros Hroom Vdl HK P14 HRB P19 P8 P18 P20.
  open_br HB HRC HP.
  destruct HK as (P10 & P13 & P11 & P12 & P15 & P16 & P17 & P28 & P29 & P30 & P5 & P6 & P7 & P31 & P2).
  pose proof (dist_code_bound idx) as Hdc.
  assert (Edl : pb ddl (arr_get dist_code_a idx) = arr_get ddl (arr_get dist_code_a idx)) by (apply pb_small; lia).
  pose proof (Hdfc15 (arr_get dist_code_a idx) ltac:(lia)) as Vfc.
  assert (Efc : pb dfc (arr_get dist_code_a idx) = arr_get dfc (arr_get dist_code_a idx)) by (apply pb_small; lia).
  pose proof HDT0 as (HDTa & HDTb). pose proof HPB0 as HPB0'.
  pose proof (extra_dbits_zero_iff (arr_get dist_code_a idx) Hdc) as Hz.
  pose proof (u64_range (getr regs 9)) as U9. unfold RBr in HRB.
  assert (P9 : getr regs 9 = zw (bv_unsigned (getr regs 9))) by (symmetry; apply zw_u).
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
    run 120%nat [false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; false; true]
        [RVal (EApp1 6 (EVar 46)); RVal (EApp1 3 (EApp1 6 (EVar 46))); RVal (EApp1 4 (EApp1 6 (EVar 46)));
         RVal (EVar 34); RVal (EVar 33); RVal (EVar 36)]
        (KP ++ [(14, EVar 41); (9, EVar 45); (19, EVar 36); (8, EVar 46); (18, EVar 40); (20, ELit AddrU.d__dist_code)])
        [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; 0; d1; sx; sn; 0; SP; bv_unsigned (getr regs 9); idx; 0] (ds_pending_buf s).
    site_fin Hms HR Hfr HB HRC HP HAG MS MP ltac:(st_flush nf)
      ltac:(split; [kregs HR Hfr|]; split; [reg1 HR Hfr|]; split; [rb_flush (22%bv : reg) HR nf|];
            split; [bv_flush (19%bv : reg) HR nf |]; regs_of HR Hfr).
  - (* [comment removed for export] *)
    run 120%nat [false; false; false; false; false; false; false; false; false; false; false; false; false; false; true; false; false]
        [RVal (EApp1 6 (EVar 46)); RVal (EApp1 3 (EApp1 6 (EVar 46))); RVal (EApp1 4 (EApp1 6 (EVar 46)));
         RVal (EVar 34); RVal (EVar 33); RVal (EVar 36)]
        (KP ++ [(14, EVar 41); (9, EVar 45); (19, EVar 36); (8, EVar 46); (18, EVar 40); (20, ELit AddrU.d__dist_code)])
        [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; 0; d1; sx; sn; 0; SP; bv_unsigned (getr regs 9); idx; 0] (ds_pending_buf s).
    site_fin Hms HR Hfr HB HRC HP HAG MS MP ltac:(st_flush nf)
      ltac:(split; [kregs HR Hfr|]; split; [reg1 HR Hfr|]; split; [rb_flush (22%bv : reg) HR nf|];
            split; [bv_flush (19%bv : reg) HR nf |]; regs_of HR Hfr).
  - (* [comment removed for export] *)
    run 120%nat [false; false; false; false; true; false; false; true]
        [RVal (EApp1 6 (EVar 46)); RVal (EApp1 3 (EApp1 6 (EVar 46))); RVal (EApp1 4 (EApp1 6 (EVar 46)))]
        (KP ++ [(14, EVar 41); (9, EVar 45); (19, EVar 36); (8, EVar 46); (18, EVar 40); (20, ELit AddrU.d__dist_code)])
        [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; 0; d1; sx; sn; 0; SP; bv_unsigned (getr regs 9); idx; 0] (ds_pending_buf s).
    site_fin Hms HR Hfr HB HRC HP HAG MS MP ltac:(st_keep nf)
      ltac:(split; [kregs HR Hfr|]; split; [reg1 HR Hfr|]; split; [rb_keep (22%bv : reg) HR nf|];
            split; [bv_keep (19%bv : reg) HR nf |]; regs_of HR Hfr).
  - (* [comment removed for export] *)
    run 120%nat [false; false; false; false; true; false; false; false]
        [RVal (EApp1 6 (EVar 46)); RVal (EApp1 3 (EApp1 6 (EVar 46))); RVal (EApp1 4 (EApp1 6 (EVar 46)))]
        (KP ++ [(14, EVar 41); (9, EVar 45); (19, EVar 36); (8, EVar 46); (18, EVar 40); (20, ELit AddrU.d__dist_code)])
        [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; 0; d1; sx; sn; 0; SP; bv_unsigned (getr regs 9); idx; 0] (ds_pending_buf s).
    site_fin Hms HR Hfr HB HRC HP HAG MS MP ltac:(st_keep nf)
      ltac:(split; [kregs HR Hfr|]; split; [reg1 HR Hfr|]; split; [rb_keep (22%bv : reg) HR nf|];
            split; [bv_keep (19%bv : reg) HR nf |]; regs_of HR Hfr).
Qed.


(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma dextra_site : forall regs m0 m s sx dc d1,
  CI m0 m s -> 0 <= dc < 30 -> 0 <= sx /\ sx + 3 < 2 ^ 31 -> 0 <= d1 < 32768 ->
  let extra := arr_get extra_dbits_a dc in
  extra <> 0 -> sb_room PBL s extra -> 0 <= d1 - arr_get base_dist_a dc < 2 ^ 15 ->
  KREGS regs -> getr regs 14 = zw sx -> RBr 22%bv regs s -> getr regs 19 = zw (ds_bi_valid s) ->
  getr regs 8 = zw (dc * 4) -> getr regs 20 = zw dc -> getr regs 18 = zw d1 -> getr regs 9 = zw AddrU.d_extra_dbits ->
  let s2 := send_bits s (wrap32 (d1 - arr_get base_dist_a dc)) extra in
  exists R m',
    msteps s6u_segs (mkst regs ((waddr! (AddrU.f_compress_block + 0x5cc)) : word) m s6u_rom) (mkst R ((waddr! (AddrU.f_compress_block + 0xa0)) : word) m' s6u_rom)
    /\ CI m0 m' s2
    /\ (KREGS R /\ getr R 14 = zw sx
        /\ (forall r : reg, reg_in r CLOBI = false -> getr R r = getr regs r)).
Proof using HDT HLBr HLT HLb HPB0 HPBL HT Hsn Hsp.
  intros regs m0 m s sx dc d1 (HB & HRC & HP & HAG) Hdc Hsx Hd1. cbv zeta. intros Hxz Hroom Hbdle HK P14 HRB P19 P8 P20 P18 P9.
  open_br HB HRC HP.
  destruct HK as (P10 & P13 & P11 & P12 & P15 & P16 & P17 & P28 & P29 & P30 & P5 & P6 & P7 & P31 & P2).
  pose proof (extra_dbits_bound dc) as Hxd. pose proof (base_dist_bound dc) as Hbd.
  assert (Hbd2 : (szwrap 32 (d1 - arr_get base_dist_a dc)) mod 2 ^ 16 = d1 - arr_get base_dist_a dc)
    by (rewrite (szwrap_small 32) by (change (2 ^ (32 - 1)) with 2147483648; lia); apply Z.mod_small; lia).
  assert (Hbd3 : (d1 - arr_get base_dist_a dc) mod 2 ^ 16 = d1 - arr_get base_dist_a dc) by (apply Z.mod_small; lia).
  pose proof HPB0 as HPB0'.
  pose proof (u64_range (getr regs 22)) as U22. unfold RBr in HRB.
  assert (P22 : getr regs 22 = zw (bv_unsigned (getr regs 22))) by (symmetry; apply zw_u).
  assert (P8' : getr regs 8 = zw (dc * 2 ^ 2)) by (rewrite P8; f_equal; lia).
  unfold sb_room, Buf_size in Hroom.
  destruct (Z.ltb_spec (16 - arr_get extra_dbits_a dc) (ds_bi_valid s)) as [CF|CF];
    [specialize (Hroom ltac:(unfold Buf_size; lia))|].
  - run 120%nat [false; false; false; false; false; false; false; false; false; false; false; false; false; true]
        [RVal (EApp1 9 (EVar 43)); RVal (EApp1 10 (EVar 43)); RVal (EVar 34); RVal (EVar 33); RVal (EVar 36)]
        (KP ++ [(14, EVar 41); (22, EVar 45); (19, EVar 36); (8, EShl (EVar 43) 2); (20, EVar 43); (18, EVar 40); (9, ELit AddrU.d_extra_dbits)])
        [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; 0; d1; sx; sn; dc; SP; bv_unsigned (getr regs 22); 0; 0] (ds_pending_buf s).
    site_fin Hms HR Hfr HB HRC HP HAG MS MP ltac:(st_flush nf)
      ltac:(split; [kregs HR Hfr|]; split; [reg1 HR Hfr | fr_weak Hfr]).
  - run 120%nat [false; false; true; false; true]
        [RVal (EApp1 9 (EVar 43)); RVal (EApp1 10 (EVar 43))]
        (KP ++ [(14, EVar 41); (22, EVar 45); (19, EVar 36); (8, EShl (EVar 43) 2); (20, EVar 43); (18, EVar 40); (9, ELit AddrU.d_extra_dbits)])
        [S; PB; ds_pending s; LB; ds_bi_valid s; LT; DT; 0; d1; sx; sn; dc; SP; bv_unsigned (getr regs 22); 0; 0] (ds_pending_buf s).
    site_fin Hms HR Hfr HB HRC HP HAG MS MP ltac:(st_keep nf)
      ltac:(split; [kregs HR Hfr|]; split; [reg1 HR Hfr | fr_weak Hfr]).
Qed.

End Walk.
End FXG.
